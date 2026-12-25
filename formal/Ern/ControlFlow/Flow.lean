import Ern.ControlFlow.Graph
import Ern.ControlFlow.Solve

/-!
# The structural flow of the roles (B3.2, B3.5.1, B3.5.2)

* `Ref`, `Role`: the structural names of the places, the authorities and the end units (B3.2.1);
* `Decls`: the resolved declarations that the designation reads (B3.1.1, B3.5.1): places and roles of the entry, end
  classes, declared exercise routes, common interface positions, declared orders. No contract of legality is among them;
* `Sym`: a symbolic state. It gives one value to each name and one description to each role; a role that is absent has
  none (B3.2.1);
* `post`: the announced effect of an edge on a symbolic state (B3.5.2), and `carry`: the correspondence of its roles
  (B3.5.4). They apply whether or not the operation could be legal;
* `uses`, `sups`, `persist`, `bars`: the demands and the supports of a state (B3.5.3).

The flow is the set of the pairs of a node and a symbolic state that the edges reach from the entry
(`Ern.ControlFlow.Demand`). Distinct incoming bindings of a join remain distinct states of one node.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Structural names -/

/-- A structural name of a place or of an authority (B3.2.1): the site that creates it, 0 for the entry and `i + 1` for
the position `i`; its place in the result of this site; and `old` for what earlier executions of the site have
created. An `old` name only keeps a reference: a live role with this name is one role with several instances. -/
structure Ref where
  site : Nat
  ix : Nat
  old : Bool := false
deriving DecidableEq, Repr

/-- An order on the names, for canonical lists. -/
def Ref.lt (a b : Ref) : Bool :=
  decide (a.site < b.site) || (decide (a.site = b.site) &&
    (decide (a.ix < b.ix) || (decide (a.ix = b.ix) && (!a.old && b.old))))

/-- The name after a new execution of the site `i` (B3.2.1): what the site had created becomes `old`. -/
def Ref.age (i : Nat) (r : Ref) : Ref := if r.site = i then { r with old := true } else r

/-- A role (B3.2.1, B3.5.1): an authority, or the end unit of the value of a place. -/
inductive Role where
  | aut (a : Ref)
  | val (u : Ref)
deriving DecidableEq, Repr

/-- The role is that of an earlier execution of its site (B3.2.1). -/
def Role.old : Role → Bool
  | .aut a | .val a => a.old

/-- The role after the renaming `f` of the authorities and `g` of the places. -/
def Role.rename (f g : Ref → Ref) : Role → Role
  | .aut a => .aut (f a)
  | .val u => .val (g u)

/-- A creation rank (B3.5.6): the ordinal of the creation site, the position in its result, then the projection, which is
`(0, 0)` for an authority and `(site + 1, ix)` for the unit of a place. -/
abbrev Rank := Nat × Nat × Nat × Nat

/-- The order of the ranks: the site first, then the position in the result, then the projection. -/
def Rank.lt (a b : Rank) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) &&
    (decide (a.2.2.1 < b.2.2.1) || (decide (a.2.2.1 = b.2.2.1) && decide (a.2.2.2 < b.2.2.2))))))

/-! ## Symbolic states -/

/-- The symbolic value of a name (B3.2.1): a designation by roles, those of the regions of an O2, or a value that
designates nothing. -/
inductive SVal where
  | other
  | desig (a p : Ref)
  | desigs (l : List (Ref × Ref))
deriving DecidableEq, Repr

/-- The description of an authority (B3.2.1, B3.2.3): the place that holds it, none for the frame; the provider of its
holder-entry route; its origin, none for a root; the places of its footprint; and whether no announced effect has ended
it. -/
structure SAuth where
  hold : Option Ref := none
  via : Option Ref := none
  org : Option Ref := none
  foot : List Ref
  on : Bool := true
deriving DecidableEq, Repr

/-- The key of a name: a name of the plan, a captured value, the payload of a transfer, one kept by a closing, or an internal
place of the elaboration, which a literal designates and which is not a source name (B2.1.4). -/
abbrev NKey := Nat × Nat × Nat

def nVar (x : Nat) : NKey := (0, x, 0)
def nCap (r x : Nat) : NKey := (1, r, x)
def nPay : NKey := (2, 0, 0)
def nKept (i : Nat) : NKey := (3, i, 0)
def nLit (a p : Nat) : NKey := (4, a, p)

def NKey.lt (a b : NKey) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 < b.2.2))))

section
variable {K A : Type} [DecidableEq K]

/-- The value of a key. -/
def pick (l : List (K × A)) (k : K) : Option A := (l.find? fun p => decide (p.1 = k)).map (·.2)

/-- The list with the value of a key replaced, or inserted at its place. -/
def upd (lt : K → K → Bool) (k : K) (a : A) : List (K × A) → List (K × A)
  | [] => [(k, a)]
  | p :: l => if k = p.1 then (k, a) :: l else if lt k p.1 then (k, a) :: p :: l else p :: upd lt k a l

/-- The list without the keys that `p` selects. -/
def drop (p : K → Bool) (l : List (K × A)) : List (K × A) := l.filter fun x => !p x.1

/-- The insertion of a key in a sorted list. -/
def ins (lt : K → K → Bool) (k : K) : List K → List K
  | [] => [k]
  | x :: l => if k = x then x :: l else if lt k x then k :: x :: l else x :: ins lt k l

end

/-- A symbolic state (B3.5.2): the bindings, the authorities, the open occurrences of the end units with their ranks, the
established leaves, the dependencies, the owners of the live automatic units, and the pinned places. -/
structure Sym where
  names : List (NKey × SVal) := []
  rights : List (Ref × SAuth) := []
  occ : List (Ref × Rank) := []
  est : List Ref := []
  deps : List (Ref × Ref) := []
  stores : List (Nat × Ref) := []
  pins : List Ref := []
deriving DecidableEq, Repr

def pairLt (a b : Ref × Ref) : Bool := a.1.lt b.1 || (decide (a.1 = b.1) && a.2.lt b.2)
def natLt (a b : Nat) : Bool := decide (a < b)

namespace Sym

/-- The description of an authority after another one with the same name (B3.2.1): it is over only if both are. -/
def merge (y : SAuth) : Option SAuth → SAuth
  | some z => { y with on := y.on || z.on }
  | none => y

/-- The state after the renaming `f` of the authorities and `g` of the places. -/
def rename (f g : Ref → Ref) (s : Sym) : Sym where
  names := s.names.map fun p => (p.1, match p.2 with
    | .desig a q => .desig (f a) (g q)
    | .desigs l => .desigs (l.map fun t => (f t.1, g t.2))
    | .other => .other)
  rights := s.rights.foldl (fun l p => upd Ref.lt (f p.1) (merge { p.2 with
    hold := p.2.hold.map g, via := p.2.via.map f, org := p.2.org.map f, foot := p.2.foot.map g } (pick l (f p.1))) l) []
  occ := s.occ.foldl (fun l p => upd Ref.lt (g p.1) p.2 l) []
  est := s.est.foldl (fun l q => ins Ref.lt (g q) l) []
  deps := s.deps.foldl (fun l p => ins pairLt (g p.1, f p.2) l) []
  stores := s.stores.map fun p => (p.1, g p.2)
  pins := s.pins.foldl (fun l q => ins Ref.lt (g q) l) []

/-- The same state with each list in its canonical order, one entry for each key. -/
def canon (s : Sym) : Sym where
  names := s.names.foldl (fun l p => upd NKey.lt p.1 p.2 l) []
  rights := s.rights.foldl (fun l p => upd Ref.lt p.1 p.2 l) []
  occ := s.occ.foldl (fun l p => upd Ref.lt p.1 p.2 l) []
  est := s.est.foldl (fun l q => ins Ref.lt q l) []
  deps := s.deps.foldl (fun l q => ins pairLt q l) []
  stores := s.stores.foldl (fun l p => upd natLt p.1 p.2 l) []
  pins := s.pins.foldl (fun l q => ins Ref.lt q l) []

/-- The state with a name bound to a value, or without binding (B1.2, table). -/
def name (k : NKey) (v : Option SVal) (s : Sym) : Sym := match v with
  | some v => { s with names := upd NKey.lt k v s.names }
  | none => { s with names := drop (decide <| · = k) s.names }

/-- The value of an operand (B1.1.7). A literal designates no role, except an internal place that the entry declares
(B2.1.4). -/
def eval (s : Sym) : Opd → Option SVal
  | .lit (.desig a p) => some ((pick s.names (nLit a p)).getD .other)
  | .lit _ => some .other
  | .var x => pick s.names (nVar x)
  | .nth x i => match pick s.names (nVar x) with
    | some (.desigs l) => l[i]?.map fun t => .desig t.1 t.2
    | _ => none

/-- The authority and the place that an operand designates, if any. -/
def desig (s : Sym) (o : Opd) : Option (Ref × Ref) := match s.eval o with
  | some (.desig a p) => some (a, p)
  | _ => none

/-- A role is described in the state. -/
def Present (s : Sym) : Role → Prop
  | .aut a => (pick s.rights a).isSome
  | .val u => (pick s.occ u).isSome

instance (s : Sym) (r : Role) : Decidable (s.Present r) := by cases r <;> unfold Present <;> infer_instance

/-- A role is present and no announced effect has ended it. -/
def Open (s : Sym) : Role → Prop
  | .aut a => ((pick s.rights a).map (·.on)) = some true
  | .val u => (pick s.occ u).isSome

instance (s : Sym) (r : Role) : Decidable (s.Open r) := by cases r <;> unfold Open <;> infer_instance

/-- The roles of a state. -/
def roles (s : Sym) : List Role := s.rights.map (.aut ·.1) ++ s.occ.map (.val ·.1)

/-- The origins of an authority, itself first (S1 §43). -/
def lineage (s : Sym) : Nat → Ref → List Ref
  | 0, a => [a]
  | n + 1, a => a :: match (pick s.rights a).bind (·.org) with
    | some o => lineage s n o
    | none => []

/-- `c` derives, directly or not, from `p` (S1 §43). -/
def Descends (s : Sym) (c p : Ref) : Prop := c ≠ p ∧ p ∈ s.lineage s.rights.length c

instance (s : Sym) (c p : Ref) : Decidable (s.Descends c p) := by unfold Descends; infer_instance

end Sym

/-! ## The declarations -/

/-- The resolved declarations that the designation reads (B3.1.1, B3.5.1).

* `places`: the shape of the places of the entry;
* `entry`: the symbolic state of the entry, whose roles have the site 0;
* `ends`: the roles of the entry that this activation may end (B3.5.5, step 1);
* `residual`: a place whose contract admits the passive residual of an ordinary alias (`StoredAliasResidual`);
* `valued`: a place declared as an independently endable value or part (`IndependentValueEnd`);
* `route`: the declared providers through which the operation of a position reaches the holders of its operands
  (B3.2.2);
* `common`: the names that are the explicit common positions of a join, at the position of its block or loop (B3.2.1,
  B3.5.6);
* `before`: the declared order of the constituents of a protocol, given by creation sites and result positions
  (B3.5.6). -/
structure Decls where
  places : UnitShape := []
  entry : Sym := {}
  ends : List Role := []
  residual : Ref → Bool := fun _ => false
  valued : Ref → Bool := fun _ => false
  route : Nat → List Opd := fun _ => []
  common : Nat → List Nat := fun _ => []
  before : List ((Nat × Nat) × (Nat × Nat)) := []

/-- The end classes (B3.5.1). -/
inductive EndClass where
  | frameAlias
  | storedAlias
  | independent
  | structural
deriving DecidableEq, Repr

namespace Decls

variable (Γ : Decls) (P : Skel)

/-- The shape that a site places (S1 §71.1): the frame of the entry, or an automatic unit. -/
def shape (i : Nat) : UnitShape := match i with
  | 0 => Γ.places
  | i + 1 => ((P.declAt i).bind (·.unit)).elim [] (·.shape)

/-- The part that contains directly a part (S1 §40). As in the kernel, only a link to a smaller index is followed (S1 §49). -/
def parent (p : Ref) : Option Ref :=
  (((Γ.shape P p.site)[p.ix]?).bind (·.1)).bind fun j => if j < p.ix then some { p with ix := j } else none

/-- A place with the places that contain it, itself first (S1 §40). -/
def above (p : Ref) : List Ref := go (p.ix + 1) p where
  /-- The chain of the parents. -/
  go : Nat → Ref → List Ref
    | 0, _ => []
    | n + 1, p => p :: match Γ.parent P p with
      | some q => go n q
      | none => []

/-- `p` is the place `q` or one of its parts (S1 §40). -/
def Part (p q : Ref) : Prop := q ∈ Γ.above P p

instance (p q : Ref) : Decidable (Γ.Part P p q) := by unfold Part; infer_instance

/-- The parts of a place, itself included. -/
def parts (p : Ref) : List Ref :=
  ((List.range (Γ.shape P p.site).length).map fun j => { p with ix := j }).filter fun q => decide (Γ.Part P q p)

/-- The direct parts of a place, in their order. -/
def kids (p : Ref) : List Ref :=
  ((List.range (Γ.shape P p.site).length).map fun j => { p with ix := j }).filter fun q => decide (Γ.parent P q = some p)

/-- The leaves of a place (S1 §40). -/
def leaves (p : Ref) : List Ref := (Γ.parts P p).filter fun q => (Γ.kids P q).isEmpty

/-- The part of `dst` in the position that `r` has in `src` (S1 §63.2). -/
def corr (src dst r : Ref) : Option Ref := go (r.ix + 1) r where
  /-- The correspondence of the parents, then the position among the parts. -/
  go : Nat → Ref → Option Ref
    | 0, _ => none
    | n + 1, r => if r = src then some dst else (Γ.parent P r).bind fun q =>
        (go n q).bind fun q' => ((Γ.kids P q).findIdx? (· = r)).bind fun k => (Γ.kids P q')[k]?

/-- The declared units that contain a place. -/
def over (p : Ref) : List Ref := (Γ.above P p).filter Γ.valued

/-- The declared units that share storage with a place: those that contain it, and its parts. -/
def meet (p : Ref) : List Ref := Γ.over P p ++ (Γ.parts P p).filter fun q => decide (q ≠ p) && Γ.valued q

/-- The end class of an authority (B3.5.1): an ordinary derived authority of the frame; then, for one held by a place, the
passive residual if the contract admits it, otherwise the independent value that contains the holder, otherwise none.
The class reads the declarations only. -/
def classOf (y : SAuth) : EndClass := match y.org, y.hold with
  | none, _ => .structural
  | some _, none => .frameAlias
  | some _, some h =>
      if Γ.residual h then .storedAlias else if (Γ.over P h).isEmpty then .structural else .independent

end Decls

/-! ## Announced effects (B3.3.1, B3.5.2) -/

namespace Decls

variable (Γ : Decls) (P : Skel)

/-- The units `us` with an open occurrence: that of an open one is kept with its rank, and a new one takes the rank of
the site `i` (B3.5.5, step 1; B3.5.6). -/
def openAll (i : Nat) (us : List Ref) (s : Sym) : Sym :=
  { s with occ := us.foldl (fun l u => if (pick l u).isSome then l else upd Ref.lt u (i, 0, u.site + 1, u.ix) l) s.occ }

/-- Something that the end of the unit `u` would end is in it (B3.5.5, step 1): an established leaf, a held authority or a
dependency. -/
def Filled (s : Sym) (u : Ref) : Prop :=
  (∃ l ∈ s.est, Γ.Part P l u) ∨ (∃ p ∈ s.rights, p.2.on = true ∧ ∃ h ∈ p.2.hold, Γ.Part P h u) ∨
    ∃ d ∈ s.deps, Γ.Part P d.1 u

instance (s : Sym) (u : Ref) : Decidable (Γ.Filled P s u) := by unfold Filled; infer_instance

/-- The occurrences of the units that contain `p` and have nothing left are closed, without an end (B3.5.5, step 1). -/
def settle (p : Ref) (s : Sym) : Sym :=
  { s with occ := s.occ.filter fun o => !(decide (Γ.Part P p o.1) && !decide (Γ.Filled P s o.1)) }

/-- The effect of a value or of a write on the leaves of `p` (O10, O11). -/
def establish (i : Nat) (p : Ref) (s : Sym) : Sym :=
  openAll i (Γ.meet P p) { s with est := (Γ.leaves P p).foldl (fun l q => ins Ref.lt q l) s.est }

/-- The effect of the end of an authority (O3). -/
def ended (a : Ref) (s : Sym) : Sym :=
  { s with rights := s.rights.map fun p => if p.1 = a then (p.1, { p.2 with on := false }) else p }

/-- The death of the places that `q` selects (S1 §69, §70): their leaves, occurrences, dependencies and pins, and the
authorities that they hold. -/
def erase (q : Ref → Bool) (s : Sym) : Sym where
  names := s.names
  rights := s.rights.map fun p => if p.2.hold.any q then (p.1, { p.2 with on := false }) else p
  occ := s.occ.filter fun o => !q o.1
  est := s.est.filter fun l => !q l
  deps := s.deps.filter fun d => !q d.1
  stores := s.stores
  pins := s.pins.filter fun l => !q l

/-- The places and the roots of the current unit of the site `j`. -/
def ofSite (j : Nat) (r : Ref) : Bool := decide (r.site = j) && !r.old

/-- The death of the unit of the site `j`, with its roots (S1 §70). -/
def raze (j : Nat) (s : Sym) : Sym :=
  erase (ofSite j) { s with
    stores := s.stores.filter fun t => decide (t.1 ≠ j)
    rights := s.rights.map fun p => if ofSite j p.1 then (p.1, { p.2 with on := false }) else p }

/-- The death of the units that the places selected by `q` own, transitively (S1 §69, §70). -/
def bury : Nat → (Ref → Bool) → Sym → Sym
  | 0, _, s => s
  | n + 1, q, s => match s.stores.find? fun t => q t.2 with
    | none => s
    | some t => bury n (fun r => q r || ofSite t.1 r) (raze t.1 s)

/-- The explicit end of a value (O12): what the place holds, the storage that it owns, and the occurrences with nothing
left. -/
def endValue (p : Ref) (s : Sym) : Sym :=
  let q := fun r => decide (Γ.Part P r p)
  Γ.settle P p (bury s.stores.length q (erase q s))

/-- The place where an O4 from `src` to `dst` puts what is at `r` (S1 §63.2). -/
def moved (src dst r : Ref) : Ref := if Γ.Part P r src then (Γ.corr P src dst r).getD r else r

/-- An O4 at the site `i` (B3.2.3, B3.3.1; B3.5.5, step 1): the holders, the owners and the dependencies go to the
corresponding positions, with the declared route of the destination `via`; the occurrence of a transported unit goes to
its position if the destination is a declared unit; a unit that contains the source only stays open while something
remains in it; and the destination is established. -/
def transport (i : Nat) (src dst via : Ref) (s : Sym) : Sym :=
  let f := Γ.moved P src dst
  let s₁ : Sym := { s with
    rights := s.rights.map fun p => match p.2.hold with
      | some h => if Γ.Part P h src then (p.1, { p.2 with hold := some (f h), via := some via }) else p
      | none => p
    est := (Γ.leaves P dst).foldl (fun l q => ins Ref.lt q l) (s.est.filter fun l => !decide (Γ.Part P l src))
    deps := s.deps.foldl (fun l d => ins pairLt (f d.1, d.2) l) []
    stores := s.stores.map fun t => (t.1, f t.2)
    occ := s.occ.foldl (fun l o => if Γ.Part P o.1 src then (if Γ.valued (f o.1) then upd Ref.lt (f o.1) o.2 l else l)
      else upd Ref.lt o.1 o.2 l) [] }
  openAll i (Γ.meet P dst) (Γ.settle P src s₁)

/-- The correspondence of the units by an O4. -/
def carried (src dst u : Ref) : Option Ref :=
  if Γ.Part P u src then (let u' := Γ.moved P src dst u; if Γ.valued u' then some u' else none) else some u

/-- The announced effect of an operation at the position `i` on its normal issue (B3.3.1, B3.5.2). An operand that designates
no role announces no effect on the roles. -/
def effect (i : Nat) (h : SHead) (x : Option Nat) (s : Sym) : Sym :=
  let out := fun (v : SVal) (s : Sym) => match x with
    | some x => s.name (nVar x) (some v)
    | none => s
  match h with
  | .pass | .read _ | .other => out .other s
  | .write d | .cas d => match s.desig d with
    | some (_, p) => out .other (Γ.establish P (i + 1) p s)
    | none => out .other s
  | .endV d | .fin (.endV d) => match s.desig d with
    | some (_, p) => Γ.endValue P p s
    | none => s
  | .release d | .fin (.release d) => match s.desig d with
    | some (a, _) => Decls.ended a s
    | none => s
  | .derive d => match s.desig d with
    | some (a, p) =>
        let f := Ref.age (i + 1)
        let s' := s.rename f f
        out (.desig ⟨i + 1, 0, false⟩ (f p))
          { s' with rights := upd Ref.lt ⟨i + 1, 0, false⟩ { org := some (f a), foot := [f p] } s'.rights }
    | none => out .other s
  | .split d rs => match s.desig d with
    | some (a, p) =>
        let f := Ref.age (i + 1)
        let s' := s.rename f f
        let rs' := (rs.map fun r => r.filterMap fun o => (s.desig o).map fun t => f t.2).zipIdx
        out (.desigs (rs'.map fun r => (⟨i + 1, r.2, false⟩, match r.1 with | [q] => q | _ => f p)))
          { s' with rights := (rs'.foldl (fun l r =>
              upd Ref.lt ⟨i + 1, r.2, false⟩ { org := some (f a), foot := r.1 } l) s'.rights) }
    | none => out .other s
  | .transfer o d => match s.desig o, s.desig d with
    | some (_, p), some (a, q) => Γ.transport P (i + 1) p q a s
    | _, _ => s
  | .depend d y => match s.desig d, s.desig y with
    | some (_, p), some (a, _) => openAll (i + 1) (Γ.over P p) { s with deps := ins pairLt (p, a) s.deps }
    | _, _ => s
  | .install y d => match s.desig y, s.desig d with
    | some (b, _), some (a, p) => Γ.establish P (i + 1) p { s with
        rights := s.rights.map fun r => if r.1 = b then (r.1, { r.2 with hold := some p, via := some a }) else r }
    | _, _ => s
  | .pin d => match s.desig d with
    | some (_, p) => out .other { s with pins := ins Ref.lt p s.pins }
    | none => out .other s
  | .unpin d => match s.desig d with
    | some (_, p) => { s with pins := s.pins.filter fun q => decide (q ≠ p) }
    | none => s

/-- The roots of a shape (S1 §71). -/
def rootsOf (sh : UnitShape) : List Nat := (List.range sh.length).filter fun j => ((sh[j]?).bind (·.1)).isNone

/-- The announced effect of the O14 of the unit of the position `i` (B2.1.4; S1 §71): its places are new, its roots are
held by the owner with the declared route, and nothing of it is established. -/
def allocate (i : Nat) (u : UnitDecl) (s : Sym) : Sym :=
  match s.desig u.owner with
  | some (a, o) =>
      let f := Ref.age (i + 1)
      let s' := s.rename f f
      let s₁ : Sym := { s' with
        rights := ((rootsOf u.shape).zipIdx.foldl (fun l r => upd Ref.lt ⟨i + 1, r.2, false⟩
          { hold := some (f o), via := some (f a), foot := [⟨i + 1, r.1, false⟩] } l) s'.rights)
        stores := upd natLt (i + 1) (f o) s'.stores }
      u.parts.foldl (fun s p => s.name (nVar p.1) (some (.desig ⟨i + 1, 0, false⟩ ⟨i + 1, p.2, false⟩))) s₁
  | none => s

/-- The announced effect of the O13 of the unit of the position `i` (B2.1.5; S1 §70). -/
def deallocate (i : Nat) (s : Sym) : Sym :=
  if (pick s.stores (i + 1)).isSome then bury s.stores.length (ofSite (i + 1)) (raze (i + 1) s) else s

/-- The correspondence of the names at a join with the common positions `xs` (B3.2.1, B3.5.6): the role that a declared name
designates takes its position, and the earlier roles of these positions become `old`. -/
def gather (i : Nat) (xs : List Nat) (s : Sym) (r : Ref) : Ref :=
  match xs.findIdx? fun x => match s.desig (.var x) with
    | some (a, _) => decide (a = r)
    | none => false with
  | some k => ⟨i + 1, k, false⟩
  | none => r.age (i + 1)

/-- The renaming of the arrival at the join of the position `i`: none without a declared position. -/
def arrive (i : Nat) (s : Sym) : Ref → Ref :=
  if (Γ.common i).isEmpty then id else gather i (Γ.common i) s

end Decls

/-! ## The edges -/

namespace Decls

variable (Γ : Decls) (P : Skel)

/-- The names that an edge binds, moves or removes (B1.2, B2.2.1, B2.7.1, B2.8.1), as `tauCur` does. -/
def rebind (n : Node) (s : Sym) : Sym :=
  match n.cur, n.kont with
  | .leave w, .block i :: _ => match P.sub i with
    | some (.block ℓ x _) => if w.target = ℓ then
        (match x, pick s.names nPay with
          | some x, some v => s.name (nVar x) (some v)
          | _, _ => s).name nPay none
      else s
    | _ => s
  | .run i, _ => match P.sub i with
    | some (.exit _ o) => s.name nPay (o.bind s.eval)
    | some (.intro x o) => s.name (nVar x) (s.eval o)
    | some (.register a _) => a.prep.foldl (fun t p => t.name (nCap i p.1) (s.eval p.2)) s
    | _ => s
  | .close _ A (.act r :: _), _ => match P.sub r with
    | some (.register a _) => ((a.prep.foldl (fun t p => match pick s.names (nCap r p.1) with
          | some v => t.name (nVar p.1) (some v)
          | none => t) s).name (nKept A.pos) (pick s.names nPay)).name nPay none
    | _ => s
  | .done, .closing _ A _ _ :: _ => (s.name nPay (pick s.names (nKept A.pos))).name (nKept A.pos) none
  | .close _ A [], _ => if A.made then s else
      { s with names := drop (fun k => decide ((k.1 = 0 ∧ (k.2.1 ∈ A.binds ∨
        k.2.1 ∈ ((P.declAt A.pos).elim [] (·.names)))) ∨ (k.1 = 1 ∧ A.pos ≤ k.2.1 ∧
          k.2.1 < A.pos + ((P.sub A.pos).elim 0 Skel.size)))) s.names }
  | _, _ => s

/-- The join that an edge enters, if any (B3.2.1): the target of the transfers of a block, or the head of a loop. -/
def join (n : Node) : Option Nat := match n.cur, n.kont with
  | .leave w, .block i :: _ => match P.sub i with
    | some (.block ℓ _ _) => if w.target = ℓ then some i else none
    | _ => none
  | .done, .block i :: _ | .done, .loop i :: _ => some i
  | .run i, _ => match P.sub i with
    | some (.loop _) => some i
    | _ => none
  | _, _ => none

/-- The symbolic state after an edge out of the node `n` by the issue `e` (B3.5.2). -/
def post (n : Node) (e : Issue) (s : Sym) : Sym :=
  match n.cur with
  | .run i => match P.sub i with
    | some (.op h x _ _) => if e = .alt then (match x with
        | some x => s.name (nVar x) (some .other)
        | none => s) else Γ.effect P i h x s
    | _ => let t := rebind P n s; (join P n).elim t fun j => t.rename (Γ.arrive j t) id
  | .opening i => match (P.declAt i).bind (·.unit) with
    | some u => allocate i u s
    | none => s
  | .close _ _ (.fin x :: _) => Γ.effect P 0 (.fin x) none s
  | .close _ A [] => if A.made then deallocate A.pos s else rebind P n s
  | _ => let t := rebind P n s; (join P n).elim t fun j => t.rename (Γ.arrive j t) id

/-- The position of a role after an edge, if the edge does not end it (B3.5.4): a transfer is not an end. -/
def carry (n : Node) (e : Issue) (s : Sym) (r : Role) : Option Role :=
  let kept := if (Γ.post P n e s).Open r ∨ ¬ s.Open r then some r else none
  match n.cur with
  | .run i => match P.sub i with
    | some (.op h _ _ _) => if e = .alt then some r else match h with
      | .derive d | .split d _ => if (s.desig d).isSome then some (r.rename (Ref.age (i + 1)) (Ref.age (i + 1))) else some r
      | .transfer o d => match s.desig o, s.desig d with
        | some (_, p), some (_, q) => match r with
          | .aut a => some (.aut a)
          | .val u => match Γ.carried P p q u with
            | some u' => if (Γ.post P n e s).Open (.val u') then some (.val u') else none
            | none => none
        | _, _ => some r
      | _ => kept
    | _ => some ((join P n).elim r fun j => r.rename (Γ.arrive j (rebind P n s)) id)
  | .opening i => match (P.declAt i).bind (·.unit) with
    | some u => if (s.desig u.owner).isSome then some (r.rename (Ref.age (i + 1)) (Ref.age (i + 1))) else some r
    | none => some r
  | .close _ _ (.fin _ :: _) => kept
  | .close _ A [] => if A.made then kept else some r
  | _ => some ((join P n).elim r fun j => r.rename (Γ.arrive j (rebind P n s)) id)

/-! ## Demands and supports (B3.5.3) -/

/-- The units of `us` whose occurrence is open. -/
def opened (s : Sym) (us : List Ref) : List Role := (us.filter fun u => (pick s.occ u).isSome).map .val

/-- The roles that an operand exercises (AuthorityUse): its authority. -/
def right (s : Sym) (o : Opd) : List Role := match s.desig o with
  | some (a, _) => [.aut a]
  | none => []

/-- The open units that contain the place of an operand, or that share storage with it if `all`. -/
def units (all : Bool) (s : Sym) (o : Opd) : List Role := match s.desig o with
  | some (_, p) => opened s (if all then Γ.meet P p else Γ.over P p)
  | none => []

/-- The roles required by an operation (B3.5.3): the authorities that it exercises with their declared routes, the values
that it reads, writes or transports, the anchor or the authority that it installs, and the operand of an explicit end,
which is a use until its request. -/
def usesOf (i : Nat) (h : SHead) (s : Sym) : List Role :=
  (match h with
  | .pass | .other => []
  | .read d | .write d | .cas d | .endV d => right s d ++ Γ.units P true s d
  | .derive d | .split d _ => right s d
  | .release d => right s d
  | .fin (.release d) => right s d
  | .fin (.endV d) => Γ.units P true s d
  | .transfer o d => right s o ++ right s d ++ Γ.units P true s o ++ Γ.units P true s d ++ (match s.desig o with
      | some (_, p) => (s.rights.filter fun r => r.2.on && r.2.hold.any fun h => decide (Γ.Part P h p)).map (.aut ·.1)
      | none => [])
  | .depend d x => right s d ++ right s x ++ Γ.units P false s d
  | .install x d => right s x ++ right s d ++ Γ.units P false s d
  | .pin d | .unpin d => right s d) ++ (Γ.route i).flatMap (right s)

/-- The roles required by the action of a node (B3.5.3). The O14 of a unit exercises its owner, and its O13 the roots of the
unit through the declared route of their owner; the other local steps and the completed plan exercise nothing. -/
def uses (n : Node) (s : Sym) : List Role :=
  match n.cur with
  | .run i => match P.sub i with
    | some (.op h _ _ _) => Γ.usesOf P i h s
    | _ => []
  | .opening i => match (P.declAt i).bind (·.unit) with
    | some u => right s u.prov ++ right s u.owner ++ Γ.units P false s u.owner
    | none => []
  | .close _ _ (.fin x :: _) => Γ.usesOf P 0 (.fin x) s
  | .close _ A [] => if A.made then (s.rights.filter fun r => decide (r.1.site = A.pos + 1) && !r.1.old).flatMap
        fun r => .aut r.1 :: r.2.via.toList.map .aut
      else []
  | _ => []

/-- The lifetime demands of what survives without an individual end (`Persist`; B3.5.3, B3.5.4): the value that owns a live
unit, the anchors of a dependent place outside an open unit, a stored authority of the class `StructuralOrExplicit`, and
a pinned value. -/
def persist (s : Sym) : List Role :=
  (s.stores.flatMap fun t => opened s (Γ.over P t.2)) ++
  (s.deps.filter fun d => (opened s (Γ.over P d.1)).isEmpty).map (.aut ·.2) ++
  (s.rights.filter fun r => r.2.on && r.2.org.isSome && decide (Γ.classOf P r.2 = .structural)).map (.aut ·.1) ++
  s.pins.flatMap fun p => opened s (Γ.meet P p)

/-- `Support_e(x, y)` in a symbolic state (B3.5.3). An authority needs its origin; if a place holds it, the open units
that contain its holder; and, for a stored alias with an O3 of its own, the provider of its holder-entry route. An open unit needs the anchors of its dependencies, the
authorities that its O12 ends, and the open units that contain it. -/
def sups (s : Sym) : List (Role × Role) :=
  (s.rights.filter (·.2.on)).flatMap (fun r =>
    (r.2.org.toList.map fun o => (.aut r.1, .aut o)) ++
    (match r.2.hold with
      | some h => (if Γ.classOf P r.2 = .storedAlias then r.2.via.toList.map fun p => (Role.aut r.1, Role.aut p) else []) ++
          (opened s (Γ.over P h)).map fun u => (.aut r.1, u)
      | none => [])) ++
  s.occ.flatMap fun o =>
    ((s.deps.filter fun d => decide (Γ.Part P d.1 o.1)).map fun d => (.val o.1, .aut d.2)) ++
    ((s.rights.filter fun r => r.2.on && r.2.hold.any (fun h => decide (Γ.Part P h o.1)) &&
      decide (Γ.classOf P r.2 = .independent)).map fun r => (.val o.1, .aut r.1)) ++
    ((opened s (Γ.over P o.1)).filter fun u => decide (u ≠ .val o.1)).map fun u => (.val o.1, u)

/-- The pairs `(c, x)` such that `c` stands on the recorded route of the individual end of `x` (B3.5.3, suspended route): `c`
derives from the provider of the route, and its footprint may contain a leaf of the holder of `x`. -/
def bars (s : Sym) : List (Role × Role) :=
  (s.rights.filter fun x => x.2.on && decide (Γ.classOf P x.2 = .storedAlias)).flatMap fun x => match x.2.hold, x.2.via with
    | some h, some p => (s.rights.filter fun c => c.2.on && decide (c.1 ≠ x.1) && decide (s.Descends c.1 p) &&
        c.2.foot.any fun q => decide (Γ.Part P q h) || decide (Γ.Part P h q)).map fun c => (.aut c.1, .aut x.1)
    | _, _ => []

end Decls

end Ern.ControlFlow
