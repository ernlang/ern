import Ern.ControlFlow.Flow

/-!
# Demands and frontiers (B3.5.2–B3.5.6)

* `Spot`, `Decls.Reached`: the vertices of the flow, a static control with a symbolic state;
* `Decls.sys`: the system of the demands, whose least solution is `Decls.Needed` with `Decls.Arisen` (B3.5.4);
* `Lapses`: the roles whose last required segment ends at an edge (B3.5.5, steps 1 and 2);
* `Ahead`, `Queue`, `Cyclic`: the precedences of a cohort, its order and its obstruction (B3.5.6);
* `Slot`, `Decls.pointOf`: the insertion boundaries of a plan (B3.5.5).

These are the rules. They read the declarations and the skeleton of the plan, and nothing of the forward verification.
The computation is in `Ern.ControlFlow.Designate`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- A vertex of the flow (B3.5.2): a node with one resolution of the names and of the roles. -/
abbrev Spot := Node × Sym

/-! ## The flow and its demands -/

namespace Decls

variable (Γ : Decls) (P : Skel)

/-- The edges out of a vertex (B3.5.2). -/
def next (v : Spot) : List Spot := (P.succ v.1).map fun e => (e.2, Γ.post P v.1 e.1 v.2)

/-- The vertex of the entry. -/
def init : Spot := (P.first, Γ.entry.canon)

/-- The flow of the plan (B3.5.2): the least set of vertices that contains the entry and the end of each of its edges. -/
def Reached (v : Spot) : Prop := Reach (Γ.next P) (Γ.init P) v

/-- The correspondence of the roles along an edge, and the roles that it creates (B3.5.4). -/
def link (v : Spot) (e : Issue × Node) : Link Spot Role :=
  let s' := Γ.post P v.1 e.1 v.2
  let m := v.2.roles.filterMap fun r => (Γ.carry P v.1 e.1 v.2 r).bind fun r' => if s'.Present r' then some (r, r') else none
  { dst := (e.2, s'), map := m, new := s'.roles.filter fun r => decide (s'.Open r) && !decide (r ∈ m.map (·.2)) }

/-- The equations of B3.5.4 on the flow, with the supports of B3.5.3. -/
def sys : Sys Spot Role where
  vert := Γ.Reached P
  need v := Γ.uses P v.1 v.2 ++ Γ.persist P v.2
  sup v := Γ.sups P v.2
  bars v := Γ.bars P v.2
  links v := (P.succ v.1).map (Γ.link P v)

/-- `LiveIn` (B3.5.4): the least solution. -/
def Needed (v : Spot) (r : Role) : Prop := Least (Γ.sys P) (.req v r)

/-- The suspension of the recorded route of `x` by `c` has arisen (B3.5.3, B3.5.4), for the current occurrences of the
two roles. -/
def Arisen (v : Spot) (c x : Role) : Prop := Least (Γ.sys P) (.arisen v c x)

end Decls

/-! ## Frontiers (B3.5.5) -/

/-- The role has an individual end of its own here (B3.5.1): an ordinary alias of the frame, a stored alias with a passive
residual, or an open unit. An authority of the entry has one if the activation may end it. -/
def Decls.Individual (Γ : Decls) (P : Skel) (s : Sym) : Role → Prop
  | .aut a => (pick s.rights a).any (fun y => decide (Γ.classOf P y = .frameAlias ∨ Γ.classOf P y = .storedAlias)) = true ∧
      (a.site = 0 → Role.aut a ∈ Γ.ends)
  | .val _ => True

instance (Γ : Decls) (P : Skel) (s : Sym) (r : Role) : Decidable (Γ.Individual P s r) := by
  cases r <;> unfold Decls.Individual <;> infer_instance

/-- The last required segment of the role `r` ends at the edge `l` (B3.5.5, steps 1 and 2): it is open after the edge,
where nothing requires it any more, and either the edge creates it or it was required before the edge. `before` and
`after` are the demands at the two ends of the edge. -/
def Lapses (Γ : Decls) (P : Skel) (before after : Role → Prop) (l : Link Spot Role) (r : Role) : Prop :=
  l.dst.2.Open r ∧ Γ.Individual P l.dst.2 r ∧ ¬ after r ∧ (r ∈ l.new ∨ ∃ p ∈ l.map, p.2 = r ∧ before p.1)

instance (Γ : Decls) (P : Skel) (b a : Role → Prop) [DecidablePred b] [DecidablePred a] (l : Link Spot Role) (r : Role) :
    Decidable (Lapses Γ P b a l r) := by unfold Lapses; infer_instance

/-- The role is a constituent of the unit `u`: the O12 of `u` ends it (B3.5.1; B3.5.5, step 4). -/
def Decls.Inside (Γ : Decls) (P : Skel) (s : Sym) (u : Ref) : Role → Prop
  | .aut a => (pick s.rights a).any (fun y => y.hold.any fun h => decide (Γ.Part P h u)) = true
  | .val u' => u' ≠ u ∧ Γ.Part P u' u

instance (Γ : Decls) (P : Skel) (s : Sym) (u : Ref) (r : Role) : Decidable (Γ.Inside P s u r) := by
  cases r <;> unfold Decls.Inside <;> infer_instance

/-- The end of the role `r` is requested at the edge `l` (B3.5.5, steps 4 and 5): it is due, and no unit that is due there
subsumes it. -/
def Asked (Γ : Decls) (P : Skel) (before after : Role → Prop) (l : Link Spot Role) (r : Role) : Prop :=
  Lapses Γ P before after l r ∧ ∀ u, Lapses Γ P before after l (.val u) → ¬ Γ.Inside P l.dst.2 u r

/-- The roles that the end of `r` ends (B3.5.1): the role, and the constituents of a unit. -/
def Decls.reach (Γ : Decls) (P : Skel) (s : Sym) (r : Role) : List Role := match r with
  | .aut _ => [r]
  | .val u => r :: s.roles.filter fun r' => decide (s.Open r' ∧ Γ.Inside P s u r')

/-! ## Precedences (B3.5.6) -/

/-- What a role requires to be kept or ended (B3.5.3): itself, its supports and the roles whose recorded route it
suspends, recursively. -/
inductive Leans (Γ : Decls) (P : Skel) (s : Sym) (arisen : Role → Role → Prop) (x : Role) : Role → Prop where
  | refl : Leans Γ P s arisen x x
  | sup {y z : Role} : Leans Γ P s arisen x y → (y, z) ∈ Γ.sups P s → Leans Γ P s arisen x z
  | bar {y z : Role} : Leans Γ P s arisen x y → (y, z) ∈ Γ.bars P s → arisen y z → Leans Γ P s arisen x z

/-- The precedences between the ends of two distinct roles (B3.5.6), in the order of the clause: `a` ends a descendant of an
origin that `b` ends; `a` ends a value that depends on an anchor that `b` ends; `a` requires, through its route and its
chain of supports, something that `b` ends; `a` ends a role that suspends the recorded route of a role that `b` ends; the
declared order puts `a` first. -/
inductive Ahead (Γ : Decls) (P : Skel) (s : Sym) (arisen : Role → Role → Prop) (a b : Role) : Prop where
  | descendant {c o : Ref} : .aut c ∈ Γ.reach P s a → .aut o ∈ Γ.reach P s b → s.Descends c o → Ahead Γ P s arisen a b
  | dependent {q o u : Ref} : (q, o) ∈ s.deps → .val u ∈ Γ.reach P s a → Γ.Part P q u → .aut o ∈ Γ.reach P s b →
      Ahead Γ P s arisen a b
  | requires {x y : Role} : x ∈ Γ.reach P s a → Leans Γ P s arisen x y → y ∈ Γ.reach P s b → Ahead Γ P s arisen a b
  | suspends {c x : Role} : c ∈ Γ.reach P s a → x ∈ Γ.reach P s b → (c, x) ∈ Γ.bars P s → arisen c x →
      Ahead Γ P s arisen a b
  | declared {x y : Ref} : .aut x ∈ Γ.reach P s a → .aut y ∈ Γ.reach P s b → ((x.site, x.ix), (y.site, y.ix)) ∈ Γ.before →
      Ahead Γ P s arisen a b

/-- The creation rank of a role (B3.5.6): that of its structural name for an authority, common positions included, and that
of its open occurrence for a unit. -/
def Sym.rank (s : Sym) : Role → Rank
  | .aut a => (a.site, a.ix, 0, 0)
  | .val u => (pick s.occ u).getD (0, 0, u.site + 1, u.ix)

/-- The structural projection of a role, which separates two occurrences with one creation rank (B3.5.6). -/
def Role.proj : Role → Rank
  | .aut a => (0, a.site, a.ix, a.old.toNat)
  | .val u => (1, u.site, u.ix, u.old.toNat)

/-- The role `a` comes after `b` in the canonical order (B3.5.6): a greater creation rank, or the same one and a greater
projection. -/
def Sym.later (s : Sym) (a b : Role) : Bool :=
  (s.rank b).lt (s.rank a) || (decide (s.rank a = s.rank b) && b.proj.lt a.proj)

/-- `r` has no pending predecessor among `l` (B3.5.6). -/
def Free (before : Role → Role → Prop) (l : List Role) (r : Role) : Prop := ∀ r' ∈ l, r' ≠ r → ¬ before r' r

instance (b : Role → Role → Prop) [∀ x y, Decidable (b x y)] (l : List Role) (r : Role) : Decidable (Free b l r) := by
  unfold Free; infer_instance

/-- The order of a cohort (B3.5.6): at each step, the last one in the canonical order among the requests without a pending
predecessor. -/
inductive Queue (before : Role → Role → Prop) (later : Role → Role → Bool) : List Role → List Role → Prop where
  | nil : Queue before later [] []
  | cons {l q : List Role} {r : Role} : r ∈ l → Free before l r →
      (∀ r' ∈ l, Free before l r' → later r' r = false) → Queue before later (l.filter (decide <| · ≠ r)) q →
      Queue before later l (r :: q)

/-- The precedences of a cohort have a cycle (B3.5.6): some of its requests each wait for another one of them. A cycle of
the supports alone is not one. -/
def Cyclic (before : Role → Role → Prop) (asked : Role → Prop) : Prop :=
  ∃ C : List Role, C ≠ [] ∧ ∀ r ∈ C, asked r ∧ ∃ r' ∈ C, r' ≠ r ∧ before r' r

/-! ## Insertion boundaries (B3.5.5) -/

/-- The boundaries of a plan where an end can be inserted: the entry; after an operation, on one of its issues; the start of
an alternative; the start of a scope whose unit has just been created; after the O13 of a unit, for the edge `w` of its
closing. Inside the body of an action, `v` is the edge of the closing that runs it (B5.6.2). -/
inductive Slot where
  | entry
  | after (i : Nat) (alt : Bool) (v : Option (Option Way))
  | branch (i : Nat) (b : Bool) (v : Option (Option Way))
  | body (i : Nat) (v : Option (Option Way))
  | freed (i : Nat) (w : Option Way) (v : Option (Option Way))
deriving DecidableEq, Repr

/-- The boundary of an edge, if its issue is distinguished by the plan (B3.5.2, B3.5.5). -/
def Decls.pointOf (P : Skel) (n : Node) (e : Issue) : Option Slot :=
  match n.cur with
  | .run i => match P.sub i, e with
    | some (.op _ _ _ _), e => some (.after i (decide (e = .alt)) (wayOf n.kont))
    | some (.cond _ _), .branch b => some (.branch i b (wayOf n.kont))
    | _, _ => none
  | .opening i => if ((P.declAt i).bind (·.unit)).isSome then some (.body i (wayOf n.kont)) else none
  | .close w A [] => match P.sub A.pos with
    | some (.scope _ _) => if A.made then some (.freed A.pos w (wayOf n.kont)) else none
    | _ => none
  | _ => none

/-- The operands of a state that designate a role (B3.2.2): the authority itself, or the place of the unit. -/
def Sym.operands (s : Sym) (r : Role) : List Opd :=
  let hit := fun (t : Ref × Ref) => match r with
    | .aut a => decide (t.1 = a)
    | .val u => decide (t.2 = u)
  s.names.flatMap fun p => if p.1.1 = 0 then match p.2 with
    | .desig a q => if hit (a, q) then [.var p.1.2.1] else []
    | .desigs l => ((List.range l.length).filter fun i => (l[i]?).any hit).map (.nth p.1.2.1)
    | .other => []
  else []

/-- The request of the individual end of a role (B3.5.1, table): O3 for an alias, O12 for a unit. -/
def Role.endBy : Role → Opd → EndOp
  | .aut _, o => .release o
  | .val _, o => .endV o

/-- The operand of an individual end. -/
def EndOp.opd : EndOp → Opd
  | .release o | .endV o => o

/-- The order of the names (B3.5.2): that of the list `N`, then, apart from this list, that of their numbers. -/
def nameLt (N : List Nat) (x y : Nat) : Bool :=
  decide (N.idxOf x < N.idxOf y) || (decide (N.idxOf x = N.idxOf y) && decide (x < y))

/-- The order of the operands: that of the names, then that of the positions. It chooses between the names of one role. -/
def Opd.lt (N : List Nat) : Opd → Opd → Bool
  | .var x, .var y => nameLt N x y
  | .var x, .nth y _ => decide (x = y) || nameLt N x y
  | .nth x _, .var y => nameLt N x y
  | .nth x i, .nth y j => nameLt N x y || (decide (x = y) && decide (i < j))
  | .lit _, _ | _, .lit _ => false

/-- The names that a plan binds, in its order (B1.2, B2.2.1, B2.7.1). -/
def Skel.binders : Skel → List Nat
  | .op _ x p q => x.toList ++ (p.binders ++ q.binders)
  | .seq p q | .cond p q | .edge _ p q => p.binders ++ q.binders
  | .loop p => p.binders
  | .block _ x p => x.toList ++ p.binders
  | .scope d p => d.unit.elim [] (·.parts.map (·.1)) ++ p.binders
  | .intro x _ => [x]
  | .register a p => a.prep.map (·.1) ++ (a.region.unit.elim [] (·.parts.map (·.1)) ++ p.binders)
  | .skip | .exit _ _ | .trap | .call => []

/-- The names of the entry in their declared order, then those of the plan: an order that a renaming keeps (B3.2.1; P26). -/
def Decls.mentions (Γ : Decls) (P : Skel) : List Nat :=
  (Γ.entry.names.filterMap fun p => if p.1.1 = 0 then some p.1.2.1 else none) ++ P.binders

/-- `es` are the ends of the roles `q`, in their order, in the state `s`. -/
inductive Sym.Names (s : Sym) : List EndOp → List Role → Prop where
  | nil : s.Names [] []
  | cons {o : Opd} {r : Role} {es : List EndOp} {q : List Role} : o ∈ s.operands r → s.Names es q →
      s.Names (r.endBy o :: es) (r :: q)

end Ern.ControlFlow
