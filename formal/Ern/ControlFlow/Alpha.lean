import Ern.ControlFlow.Total

/-!
# Admissible renaming of a source (B3.2.1, B3.5.6; P26)

* `Alpha`: an injective renaming of the names, of the registration sites and of the scopes of a source;
* `Skel.succ_ren`: the control graph commutes with it;
* `Decls.post_ren`: so do the symbolic effects of its edges.

The labels of the blocks and the edges of the transfers are kept. The positions of a plan, its roles and its places do not mention a name.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- An admissible renaming of a source (P26). -/
structure Alpha where
  name : Nat → Nat
  site : Nat → Nat
  scope : Nat → Nat
  name_inj : ∀ {x y}, name x = name y → x = y
  site_inj : ∀ {x y}, site x = site y → x = y
  scope_inj : ∀ {x y}, scope x = scope y → x = y

section
variable (f : Alpha)

/-! ## The renamed objects -/

def Opd.ren : Opd → Opd
  | .var x => .var (f.name x)
  | .nth x i => .nth (f.name x) i
  | .lit v => .lit v

def EndOp.ren : EndOp → EndOp
  | .release o => .release (o.ren f)
  | .endV o => .endV (o.ren f)

def SHead.ren : SHead → SHead
  | .pass => .pass
  | .other => .other
  | .read d => .read (d.ren f)
  | .write d => .write (d.ren f)
  | .cas d => .cas (d.ren f)
  | .endV d => .endV (d.ren f)
  | .derive d => .derive (d.ren f)
  | .release d => .release (d.ren f)
  | .split d rs => .split (d.ren f) (rs.map (·.map (·.ren f)))
  | .transfer s d => .transfer (s.ren f) (d.ren f)
  | .depend d x => .depend (d.ren f) (x.ren f)
  | .install x d => .install (x.ren f) (d.ren f)
  | .pin d => .pin (d.ren f)
  | .unpin d => .unpin (d.ren f)
  | .fin e => .fin (e.ren f)

def UnitDecl.ren (u : UnitDecl) : UnitDecl :=
  { u with prov := u.prov.ren f, owner := u.owner.ren f, parts := u.parts.map fun p => (f.name p.1, p.2) }

def Pos.ren : Pos → Pos
  | .after s => .after (f.site s)
  | p => p

def ScopeDecl.ren (d : ScopeDecl) : ScopeDecl :=
  { d with id := f.scope d.id, unit := d.unit.map (·.ren f), names := d.names.map f.name, ends := d.ends.map fun e => ((e.1.1, e.1.2.ren f), e.2.ren f) }

def ActDecl.ren (a : ActDecl) : ActDecl :=
  { a with site := f.site a.site, prep := a.prep.map fun p => (f.name p.1, p.2.ren f), region := a.region.ren f }

/-- The renamed skeleton (P26): the labels of its blocks and the edges of its transfers are kept. -/
def Skel.ren : Skel → Skel
  | .skip => .skip
  | .op h x p q => .op (h.ren f) (x.map f.name) p.ren q.ren
  | .seq p q => .seq p.ren q.ren
  | .cond p q => .cond p.ren q.ren
  | .loop p => .loop p.ren
  | .block ℓ x p => .block ℓ (x.map f.name) p.ren
  | .exit w o => .exit w (o.map (·.ren f))
  | .trap => .trap
  | .call => .call
  | .scope d p => .scope (d.ren f) p.ren
  | .intro x o => .intro (f.name x) (o.ren f)
  | .register a p => .register (a.ren f) p.ren
  | .edge w p q => .edge w p.ren q.ren

/-- The names of an activation, sorted (`Skel.insName`). -/
def sortNames (l : List Nat) : List Nat := l.foldr Skel.insName []

def Frm.ren (A : Frm) : Frm := { A with binds := sortNames (A.binds.map f.name) }

def STodo.ren : STodo → STodo
  | .fin e => .fin (e.ren f)
  | .act r => .act r

def SCur.ren : SCur → SCur
  | .close w A t => .close w (A.ren f) (t.map (·.ren f))
  | c => c

def SKont.ren : SKont → SKont
  | .scope A => .scope (A.ren f)
  | .closing w A r t => .closing w (A.ren f) r (t.map (·.ren f))
  | κ => κ

def Node.ren (n : Node) : Node := ⟨n.cur.ren f, n.kont.map (·.ren f)⟩

end

/-! ## Sorted lists -/

theorem listed_ext {K : Type} {lt : K → K → Bool} (hs : Strict lt) : ∀ {l l' : List K}, l.Pairwise (fun a b => lt a b = true) →
    l'.Pairwise (fun a b => lt a b = true) → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], x :: l', _, _, h => absurd ((h x).2 (.head _)) (List.not_mem_nil)
  | x :: l, [], _, _, h => absurd ((h x).1 (.head _)) (List.not_mem_nil)
  | x :: l, y :: l', h₁, h₂, h => by
    obtain ⟨g₁, g₂⟩ := List.pairwise_cons.1 h₁
    obtain ⟨g₃, g₄⟩ := List.pairwise_cons.1 h₂
    have no : ∀ {a b}, lt a b = true → lt b a = true → False := fun h h' => by have := hs.trans h h'; rw [hs.irrefl] at this; cases this
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (.head _)) with e | hx
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (.head _)) with e | hy
        · exact e.symm
        · exact (no (g₁ y hy) (g₃ x hx)).elim
    subst e
    congr 1
    refine listed_ext hs g₂ g₄ fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · refine (List.mem_cons.1 ((h z).1 (.tail _ hz))).resolve_left fun e => ?_
      have := g₁ z hz; rw [e, hs.irrefl] at this; cases this
    · refine (List.mem_cons.1 ((h z).2 (.tail _ hz))).resolve_left fun e => ?_
      have := g₃ z hz; rw [e, hs.irrefl] at this; cases this

theorem insName_mem_iff {x y : Nat} : ∀ {l : List Nat}, y ∈ Skel.insName x l ↔ y = x ∨ y ∈ l
  | [] => by simp [Skel.insName]
  | z :: l => by
    simp only [Skel.insName]
    split
    · rename_i e; subst e; simp
    · split
      · simp
      · simp only [List.mem_cons, insName_mem_iff (l := l)]; exact ⟨fun h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h => .inr (.inr h),
          fun h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h => .inr (.inr h)⟩

theorem mem_sortNames {y : Nat} : ∀ {l : List Nat}, y ∈ sortNames l ↔ y ∈ l
  | [] => Iff.rfl
  | x :: l => by
    show y ∈ Skel.insName x (sortNames l) ↔ _
    rw [insName_mem_iff, mem_sortNames, List.mem_cons]

theorem sortNames_sorted : ∀ {l : List Nat}, (sortNames l).Pairwise (· < ·)
  | [] => .nil
  | _ :: _ => Skel.insName_sorted sortNames_sorted

theorem names_ext {l l' : List Nat} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·)) (hm : ∀ x, x ∈ l ↔ x ∈ l') : l = l' :=
  listed_ext (lt := fun a b => decide (a < b)) ⟨by simp, fun h h' => by simp only [decide_eq_true_eq] at *; omega, fun h => by simp only [decide_eq_true_eq]; omega⟩
    (h.imp decide_eq_true) (h'.imp decide_eq_true) hm

section
variable {f : Alpha}

theorem insName_ren {x : Nat} {l : List Nat} : Skel.insName (f.name x) (sortNames (l.map f.name)) = sortNames ((Skel.insName x l).map f.name) := by
  refine names_ext (Skel.insName_sorted sortNames_sorted) sortNames_sorted fun y => ?_
  simp only [insName_mem_iff, mem_sortNames, List.mem_map]
  constructor
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨x, .inl rfl, rfl⟩
    · exact ⟨z, .inr hz, rfl⟩
  · rintro ⟨z, rfl | hz, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨z, hz, rfl⟩

/-! ## The control graph -/

namespace Skel

@[simp] theorem size_ren : ∀ {P : Skel}, (P.ren f).size = P.size
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => by simp only [ren, size, size_ren (P := p), size_ren (P := q)]
  | .loop p | .block _ _ p | .scope _ p | .register _ p => by simp only [ren, size, size_ren (P := p)]
  | .skip | .exit _ _ | .trap | .intro _ _ | .call => rfl

theorem sub_ren : ∀ {P : Skel} {i : Nat}, (P.ren f).sub i = (P.sub i).map (·.ren f)
  | P, 0 => by cases P <;> rfl
  | .op _ _ p q, i + 1 | .seq p q, i + 1 | .cond p q, i + 1 | .edge _ p q, i + 1 => by
    simp only [ren, sub, size_ren]; split <;> exact sub_ren
  | .loop p, i + 1 | .block _ _ p, i + 1 | .scope _ p, i + 1 | .register _ p, i + 1 => sub_ren (P := p)
  | .skip, _ + 1 | .exit _ _, _ + 1 | .trap, _ + 1 | .intro _ _, _ + 1 | .call, _ + 1 => rfl

@[simp] theorem called_ren : ∀ {P : Skel}, (P.ren f).called = P.called
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => by
    simp only [ren, called, size_ren, called_ren (P := p), called_ren (P := q)]
  | .loop p | .block _ _ p | .scope _ p | .register _ p => by simp only [ren, called, called_ren (P := p)]
  | .skip | .exit _ _ | .trap | .intro _ _ | .call => rfl

@[simp] theorem next_ren {i : Nat} {o : Option Skel} : next i (o.map (·.ren f)) = next i o := by
  cases o with
  | none => rfl
  | some p => cases p <;> simp [ren, next]

@[simp] theorem hop_ren {v : Option (Option Way)} : ∀ {P : Skel}, (P.ren f).hop v = P.hop v
  | .edge w p q => by simp only [ren, hop, size_ren, hop_ren (P := p), hop_ren (P := q)]
  | .op _ _ _ _ | .seq _ _ | .cond _ _ | .loop _ | .block _ _ _ | .scope _ _ | .register _ _ | .skip | .exit _ _ | .trap | .intro _ _ | .call => rfl

theorem declAt_ren {P : Skel} {i : Nat} : (P.ren f).declAt i = (P.declAt i).map (·.ren f) := by
  unfold declAt; rw [sub_ren]
  cases P.sub i with
  | none => rfl
  | some p => cases p <;> rfl

@[simp] theorem wayOf_ren : ∀ {k : List SKont}, wayOf (k.map (·.ren f)) = wayOf k
  | [] => rfl
  | .closing _ _ _ _ :: _ => rfl
  | .seq _ :: k | .loop _ :: k | .block _ :: k | .scope _ :: k => wayOf_ren (k := k)

theorem goto_ren {P : Skel} {k : List SKont} {i : Nat} : (P.ren f).goto (k.map (·.ren f)) i = (P.goto k i).ren f := by
  have h : (((P.ren f).sub i).map (hop (wayOf (k.map (·.ren f))))).getD 0 = ((P.sub i).map (hop (wayOf k))).getD 0 := by
    rw [sub_ren, wayOf_ren]; cases P.sub i <;> simp
  unfold goto
  simp only [h]
  simp only [sub_ren]
  cases P.sub (i + ((P.sub i).map (hop (wayOf k))).getD 0) with
  | none => rfl
  | some p => cases p <;> rfl

theorem _root_.Ern.ControlFlow.Pos.ren_inj {p q : Pos} (h : p.ren f = q.ren f) : p = q := by
  cases p <;> cases q <;> simp only [Pos.ren, Pos.after.injEq, reduceCtorEq] at h ⊢
  exact f.site_inj h

theorem endsAt_ren {d : ScopeDecl} {w : Option Way} {p : Pos} : (d.ren f).endsAt w (p.ren f) = (d.endsAt w p).map (·.ren f) := by
  simp only [ScopeDecl.endsAt, ScopeDecl.ren, List.filter_map, List.map_map]
  have : (d.ends.filter ((fun e => decide (e.1 = (w, p.ren f))) ∘ fun e => ((e.1.1, e.1.2.ren f), e.2.ren f))) = d.ends.filter fun e => decide (e.1 = (w, p)) := by
    refine List.filter_congr fun e _ => ?_
    simp only [Function.comp, Prod.mk.injEq, decide_eq_decide]
    exact ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ (Pos.ren_inj h₂), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  rw [this]; rfl

theorem agenda_ren {P : Skel} {A : Frm} {w : Option Way} : (P.ren f).agenda (A.ren f) w = (P.agenda A w).map (·.ren f) := by
  unfold agenda
  rw [show (A.ren f).pos = A.pos from rfl, show (A.ren f).acts = A.acts from rfl, show (A.ren f).made = A.made from rfl, declAt_ren]
  cases P.declAt A.pos with
  | none => rfl
  | some d =>
    have e : ∀ p : Pos, ((d.ren f).endsAt w (p.ren f)).map STodo.fin = ((d.endsAt w p).map STodo.fin).map (·.ren f) := fun p => by
      rw [endsAt_ren, List.map_map, List.map_map]; rfl
    simp only [Option.map_some, List.map_append]
    refine congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (e .start)) ?_)) (e .last))) ?_
    · rw [List.map_flatMap]
      refine congrArg (A.acts.flatMap ·) (funext fun r => ?_)
      rw [sub_ren]
      cases P.sub r with
      | none => rfl
      | some p =>
        cases p <;> try rfl
        rename_i a q
        simp only [Option.map_some, ren, List.map_append]
        refine congr (congrArg _ ?_) (e (.after a.site))
        show (if (a.ren f).selected (reasonOf w) = true then _ else _) = _
        rw [show (a.ren f).selected (reasonOf w) = a.selected (reasonOf w) from rfl]
        split <;> rfl
    · split
      · exact e .free
      · rfl

theorem onLex_ren {P : Skel} {g g' : Frm → Option Frm} (hg : ∀ A, g' (A.ren f) = (g A).map (·.ren f)) : ∀ {k : List SKont},
    (P.ren f).onLex g' (k.map (·.ren f)) = (P.onLex g k).map (·.map (·.ren f))
  | [] => rfl
  | .seq i :: k => by
    show Option.map _ ((P.ren f).onLex g' (k.map (·.ren f))) = _
    rw [onLex_ren hg (k := k), onLex]; cases P.onLex g k <;> rfl
  | .loop i :: k => by
    show Option.map _ ((P.ren f).onLex g' (k.map (·.ren f))) = _
    rw [onLex_ren hg (k := k), onLex]; cases P.onLex g k <;> rfl
  | .block i :: k => by
    show Option.map _ ((P.ren f).onLex g' (k.map (·.ren f))) = _
    rw [onLex_ren hg (k := k), onLex]; cases P.onLex g k <;> rfl
  | .closing _ _ _ _ :: _ => rfl
  | .scope A :: k => by
    show (P.ren f).onLex g' (.scope (A.ren f) :: k.map (·.ren f)) = _
    simp only [onLex]
    rw [show (A.ren f).pos = A.pos from rfl, declAt_ren]
    cases P.declAt A.pos with
    | none => rfl
    | some d =>
      show (if d.region = true then _ else _) = Option.map _ (if d.region = true then _ else _)
      split
      · rw [onLex_ren hg (k := k)]; cases P.onLex g k <;> rfl
      · rw [hg]; cases g A <;> rfl

/-- **The control graph commutes with a renaming** (B3.5.2). -/
theorem succ_ren {P : Skel} {n : Node} : (P.ren f).succ (n.ren f) = (P.succ n).map fun e => (e.1, e.2.ren f) := by
  obtain ⟨cur, kont⟩ := n
  have hg : ∀ {κ : SKont} {k : List SKont} {i : Nat}, (P.ren f).goto (κ.ren f :: k.map (·.ren f)) i = (P.goto (κ :: k) i).ren f := goto_ren (k := _ :: _)
  cases cur with
  | done =>
    cases kont with
    | nil => rfl
    | cons κ k =>
      cases κ with
      | seq i =>
        show [(Issue.tau, (⟨(P.ren f).goto (k.map (·.ren f)) (next i ((P.ren f).sub i)), k.map (·.ren f)⟩ : Node))] = _
        rw [sub_ren, next_ren, goto_ren]; rfl
      | loop i =>
        show [(Issue.tau, (⟨(P.ren f).goto ((SKont.loop i).ren f :: k.map (·.ren f)) (i + 1), .loop i :: k.map (·.ren f)⟩ : Node))] = _
        rw [hg]; rfl
      | block i => rfl
      | scope A =>
        show [(Issue.tau, (⟨.close none (A.ren f) ((P.ren f).agenda (A.ren f) none), k.map (·.ren f)⟩ : Node))] = _
        rw [agenda_ren]; rfl
      | closing => rfl
  | run i =>
    have hgo : ∀ {j : Nat}, (P.ren f).goto (kont.map (·.ren f)) j = (P.goto kont j).ren f := goto_ren
    have hk : ∀ {κ : SKont}, κ.ren f = κ → ∀ {j : Nat}, (P.ren f).goto (κ :: kont.map (·.ren f)) j = (P.goto (κ :: kont) j).ren f := fun {κ} e {j} => by
      have := hg (κ := κ) (k := kont) (i := j); rwa [e] at this
    show (match (P.ren f).sub i with | _ => _) = _
    unfold succ
    simp only [Node.ren, SCur.ren]
    rw [sub_ren]
    cases hs : P.sub i with
    | none => rfl
    | some p =>
      cases p with
      | op h x a f' =>
        simp only [Option.map_some, ren, List.map_cons]
        refine congrArg _ ?_
        cases h <;> first | rfl | (simp only [SHead.ren, hgo]; rfl)
      | seq p q => simp only [Option.map_some, ren, List.map_cons, List.map_nil]; rw [hk rfl]; rfl
      | cond p q =>
        have := next_ren (f := f) (i := i) (o := some (.cond p q))
        simp only [Option.map_some, ren] at this
        simp only [Option.map_some, ren, List.map_cons, List.map_nil, hgo, this]; rfl
      | edge w p q =>
        have := next_ren (f := f) (i := i) (o := some (.edge w p q))
        simp only [Option.map_some, ren] at this
        simp only [Option.map_some, ren, List.map_cons, List.map_nil, hgo, this]; rfl
      | loop p => simp only [Option.map_some, ren, List.map_cons, List.map_nil]; rw [hk rfl]; rfl
      | block ℓ x p => simp only [Option.map_some, ren, List.map_cons, List.map_nil]; rw [hk rfl]; rfl
      | intro x o =>
        simp only [Option.map_some, ren]
        rw [onLex_ren (f := f) (g := fun A => some { A with binds := insName x A.binds }) fun A => by
          simp only [Option.map_some, Frm.ren, insName_ren]]
        cases P.onLex (fun A => some { A with binds := insName x A.binds }) kont <;> rfl
      | register a p =>
        simp only [Option.map_some, ren]
        rw [onLex_ren (f := f) (g := enlist i) fun A => by unfold enlist; show (if i ∈ A.acts then _ else _) = _; split <;> rfl]
        cases P.onLex (enlist i) kont <;> rfl
      | _ => rfl
  | leave w =>
    cases kont with
    | nil => rfl
    | cons κ k =>
      cases κ with
      | block i =>
        show (P.ren f).succ ⟨.leave w, .block i :: k.map (·.ren f)⟩ = _
        simp only [succ, sub_ren]
        cases P.sub i with
        | none => rfl
        | some p => cases p <;> try rfl
                    simp only [Option.map_some, ren, List.map_cons, List.map_nil]; split <;> rfl
      | scope A =>
        show [(Issue.tau, (⟨.close (some w) (A.ren f) ((P.ren f).agenda (A.ren f) (some w)), k.map (·.ren f)⟩ : Node))] = _
        rw [agenda_ren]; rfl
      | _ => rfl
  | launch r => rfl
  | opening i =>
    simp only [Node.ren, SCur.ren, succ, declAt_ren]
    cases P.declAt i with
    | none => rfl
    | some d =>
      have hu : (d.ren f).unit.isSome = d.unit.isSome ∧ (d.ren f).unit.isNone = d.unit.isNone := by simp [ScopeDecl.ren]
      simp only [Option.map_some, List.map_cons, List.map_nil, hu.1, hu.2]
      rw [show SKont.scope ⟨i, [], [], d.unit.isSome⟩ = (SKont.scope ⟨i, [], [], d.unit.isSome⟩).ren f from rfl, hg]; rfl
  | close w A t =>
    cases t with
    | nil =>
      simp only [Node.ren, SCur.ren, List.map_nil, succ, show (A.ren f).made = A.made from rfl]
      split
      · rfl
      · cases w <;> rfl
    | cons τ t => cases τ <;> rfl

theorem first_ren {P : Skel} : (P.ren f).first = P.first.ren f := by
  unfold first; rw [show ([] : List SKont) = ([] : List SKont).map (·.ren f) from rfl, goto_ren]; rfl

end Skel

end

/-! ## Association lists -/

section
variable {K A B : Type} [DecidableEq K] {lt : K → K → Bool}

theorem pick_nil {k : K} : pick ([] : List (K × A)) k = none := rfl
theorem pick_step {p : K × A} {l : List (K × A)} {k : K} : pick (p :: l) k = if p.1 = k then some p.2 else pick l k := by
  unfold pick; rw [List.find?_cons]
  by_cases h : p.1 = k <;> simp [h]

theorem pick_upd {k k' : K} {a : A} : ∀ {l : List (K × A)}, pick (upd lt k a l) k' = if k = k' then some a else pick l k'
  | [] => by rw [upd, pick_step]
  | p :: l => by
    rw [upd]
    split
    · rename_i e; rw [pick_step, pick_step, ← e]; split <;> rfl
    · split
      · rw [pick_step]
      · rename_i h _
        rw [pick_step, pick_upd (l := l), pick_step]
        split
        · rename_i e; rw [ite_eq_right (fun e' => h (e'.trans e.symm))]
        · rfl

theorem pick_drop {q : K → Bool} {k : K} : ∀ {l : List (K × A)}, pick (drop q l) k = if q k = true then none else pick l k
  | [] => by simp [drop, pick_nil]
  | p :: l => by
    have ih := pick_drop (q := q) (k := k) (l := l)
    unfold drop at ih ⊢
    rw [List.filter_cons]
    by_cases hp : q p.1 = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, ih, pick_step]
      split
      · rfl
      · rename_i h; rw [ite_eq_right (fun e => h (by rw [← e]; exact hp))]
    · simp only [hp, Bool.not_false, ite_true, pick_step, ih]
      split
      · rename_i e; rw [ite_eq_right (e ▸ hp)]
      · rfl

theorem pick_mapv {g : A → B} {k : K} : ∀ {l : List (K × A)}, pick (l.map fun p => (p.1, g p.2)) k = (pick l k).map g
  | [] => rfl
  | p :: l => by rw [List.map_cons, pick_step, pick_step, pick_mapv (l := l)]; split <;> rfl

theorem pick_keyed (hs : Strict lt) {l : List (K × A)} (h : l.Pairwise fun a b => lt a.1 b.1 = true) {k : K} {a : A} : (k, a) ∈ l ↔ pick l k = some a := by
  induction l with
  | nil => simp [pick_nil]
  | cons p l ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    rw [pick_step, List.mem_cons, ih h₂]
    split
    · rename_i e
      constructor
      · rintro (e' | h')
        · rw [← e']
        · have := h₁ _ ((ih h₂).2 h'); simp only [e, hs.irrefl] at this; cases this
      · intro e'; cases e'; exact .inl (by rw [← e])
    · rename_i e
      exact ⟨fun h => h.resolve_left fun e' => e (by rw [← e']), .inr⟩

theorem assoc_ext (hs : Strict lt) {l l' : List (K × A)} (h : l.Pairwise fun a b => lt a.1 b.1 = true) (h' : l'.Pairwise fun a b => lt a.1 b.1 = true)
    (hp : ∀ k, pick l k = pick l' k) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons q l' => have := hp q.1; simp [pick_nil, pick_step] at this
  | cons p l ih =>
    cases l' with
    | nil => have := hp p.1; simp [pick_nil, pick_step] at this
    | cons q l' =>
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
      obtain ⟨h₃, h₄⟩ := List.pairwise_cons.1 h'
      have m₁ := (pick_keyed hs h').2 ((hp p.1).symm.trans ((pick_keyed hs h).1 (.head _)))
      have m₂ := (pick_keyed hs h).2 ((hp q.1).trans ((pick_keyed hs h').1 (.head _)))
      have e : p = q := by
        rcases List.mem_cons.1 m₁ with e | m₁
        · exact e
        · rcases List.mem_cons.1 m₂ with e | m₂
          · exact e.symm
          · have := hs.trans (h₁ _ m₂) (h₃ _ m₁); rw [hs.irrefl] at this; cases this
      subst e
      refine congrArg _ (ih h₂ h₄ fun k => ?_)
      have := hp k
      rw [pick_step, pick_step] at this
      split at this
      · rename_i e
        have no : ∀ {l : List (K × A)}, (∀ a' ∈ l, lt p.1 a'.1 = true) → (l.Pairwise fun a b => lt a.1 b.1 = true) → pick l k = none := fun {l} g₁ g₂ => by
          cases hk : pick l k with
          | none => rfl
          | some a => have := g₁ _ ((pick_keyed hs g₂).2 hk); simp only [e, hs.irrefl] at this; cases this
        rw [no h₁ h₂, no h₃ h₄]
      · exact this

theorem upd_sorted (hs : Strict lt) {k : K} {a : A} {l : List (K × A)} (h : l.Pairwise fun a b => lt a.1 b.1 = true) :
    (upd lt k a l).Pairwise fun a b => lt a.1 b.1 = true :=
  (Keyed.upd (S := fun _ => True) (T := fun _ => True) hs trivial trivial ⟨h, fun _ _ => ⟨trivial, trivial⟩⟩).1

end

/-! ## The symbolic states -/

section
variable (f : Alpha)

/-- The renamed key: that of a name of the plan, or of a captured value (P26). The other keys do not name the source. -/
def NKey.ren (k : NKey) : NKey := if k.1 = 0 then (0, f.name k.2.1, k.2.2) else if k.1 = 1 then (1, k.2.1, f.name k.2.2) else k

/-- The names of a state, renamed and sorted. -/
def keysRen (l : List (NKey × SVal)) : List (NKey × SVal) := l.foldr (fun p l => upd NKey.lt (p.1.ren f) p.2 l) []

/-- The renamed symbolic state (B3.2.1; P26): its roles are kept. -/
def Sym.ren (s : Sym) : Sym := { s with names := keysRen f s.names }

/-- The renamed declarations (B3.1.1; P26): the names of the entry, the declared providers and the names of the common positions. -/
def Decls.ren (Γ : Decls) : Decls :=
  { Γ with entry := { Γ.entry with names := Γ.entry.names.map fun p => (p.1.ren f, p.2) }, route := fun i => (Γ.route i).map (·.ren f),
           common := fun i => (Γ.common i).map f.name }

end

section
variable {f : Alpha}

theorem NKey.ren_inj {k k' : NKey} (h : k.ren f = k'.ren f) : k = k' := by
  obtain ⟨a, b, c⟩ := k; obtain ⟨a', b', c'⟩ := k'
  have hi : ∀ {x y}, f.name x = f.name y → x = y := f.name_inj
  unfold NKey.ren at h
  grind

theorem keysRen_sorted : ∀ {l : List (NKey × SVal)}, (keysRen f l).Pairwise fun a b => NKey.lt a.1 b.1 = true
  | [] => .nil
  | _ :: _ => upd_sorted NKey.lt_strict keysRen_sorted

theorem keysRen_pick {k : NKey} : ∀ {l : List (NKey × SVal)}, pick (keysRen f l) (k.ren f) = pick l k
  | [] => rfl
  | p :: l => by
    show pick (upd NKey.lt (p.1.ren f) p.2 (keysRen f l)) (k.ren f) = _
    rw [pick_upd, pick_step, keysRen_pick (l := l)]
    by_cases h : p.1 = k
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun e => h (NKey.ren_inj e)]

theorem keysRen_none {k' : NKey} (h : ∀ k, k' ≠ NKey.ren f k) : ∀ {l : List (NKey × SVal)}, pick (keysRen f l) k' = none
  | [] => rfl
  | p :: l => by
    show pick (upd NKey.lt (p.1.ren f) p.2 (keysRen f l)) k' = _
    rw [pick_upd, ite_eq_right fun e => h _ e.symm]; exact keysRen_none h

/-- Two sorted lists of renamed names are equal if they give the same values. -/
theorem keysRen_eq {l : List (NKey × SVal)} {l' : List (NKey × SVal)} (h : l'.Pairwise fun a b => NKey.lt a.1 b.1 = true)
    (hp : ∀ k, pick l' (NKey.ren f k) = pick l k) (hn : ∀ k', (∀ k, k' ≠ NKey.ren f k) → pick l' k' = none) : l' = keysRen f l := by
  refine assoc_ext NKey.lt_strict h keysRen_sorted fun k' => ?_
  by_cases hk : ∃ k, k' = NKey.ren f k
  · obtain ⟨k, rfl⟩ := hk; rw [hp, keysRen_pick]
  · rw [hn k' fun k e => hk ⟨k, e⟩, keysRen_none fun k e => hk ⟨k, e⟩]

theorem keysRen_upd {k : NKey} {v : SVal} {l : List (NKey × SVal)} : keysRen f (upd NKey.lt k v l) = upd NKey.lt (k.ren f) v (keysRen f l) := by
  refine (keysRen_eq (upd_sorted NKey.lt_strict keysRen_sorted) (fun k' => ?_) fun k' h => ?_).symm
  · rw [pick_upd, pick_upd, keysRen_pick]
    by_cases h : k = k'
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun e => h (NKey.ren_inj e)]
  · rw [pick_upd, ite_eq_right fun e => h _ e.symm, keysRen_none h]

theorem keysRen_drop {q q' : NKey → Bool} (hq : ∀ k, q' (NKey.ren f k) = q k) {l : List (NKey × SVal)} :
    keysRen f (drop q l) = drop q' (keysRen f l) := by
  refine (keysRen_eq (keysRen_sorted.sublist List.filter_sublist) (fun k => ?_) fun k h => ?_).symm
  · show pick (drop q' _) _ = _; rw [pick_drop, pick_drop, hq, keysRen_pick]
  · show pick (drop q' _) _ = _; rw [pick_drop, keysRen_none h]; split <;> rfl

theorem keysRen_map {g : SVal → SVal} {l : List (NKey × SVal)} : keysRen f (l.map fun p => (p.1, g p.2)) = (keysRen f l).map fun p => (p.1, g p.2) := by
  have hs : ((keysRen f l).map fun p => (p.1, g p.2)).Pairwise fun a b => NKey.lt a.1 b.1 = true := List.pairwise_map.2 (keysRen_sorted.imp fun h => h)
  refine (keysRen_eq hs (fun k => ?_) fun k h => ?_).symm
  · rw [pick_mapv, pick_mapv, keysRen_pick]
  · rw [pick_mapv, keysRen_none h]; rfl

theorem keysRen_foldl : ∀ {l b : List (NKey × SVal)}, keysRen f (l.foldl (fun l p => upd NKey.lt p.1 p.2 l) b) =
    (l.map fun p => (p.1.ren f, p.2)).foldl (fun l p => upd NKey.lt p.1 p.2 l) (keysRen f b)
  | [], _ => rfl
  | p :: l, b => by simp only [List.foldl_cons, List.map_cons, ← keysRen_upd]; exact keysRen_foldl

namespace Sym
variable {s : Sym}

@[simp] theorem names_ren : (s.ren f).names = keysRen f s.names := rfl

theorem canon_ren : ({ s with names := s.names.map fun p => (p.1.ren f, p.2) } : Sym).canon = s.canon.ren f := by
  simp only [canon, ren, keysRen_foldl]; rfl

theorem name_ren {k : NKey} {v : Option SVal} : (s.name k v).ren f = (s.ren f).name (k.ren f) v := by
  cases v with
  | some v => simp only [name, ren, keysRen_upd]
  | none =>
    simp only [name, ren]
    rw [keysRen_drop (q' := (decide <| · = k.ren f)) fun k' => by simp only [decide_eq_decide]; exact ⟨NKey.ren_inj, fun e => by rw [e]⟩]

theorem rename_ren {g h : Ref → Ref} : (s.rename g h).ren f = (s.ren f).rename g h := by
  simp only [rename, ren]
  exact congrArg (fun N => (Sym.mk N _ _ _ _ _ _)) (keysRen_map (g := fun v => match v with
    | .desig a q => .desig (g a) (h q) | .desigs l => .desigs (l.map fun t => (g t.1, h t.2)) | .other => .other))

theorem eval_ren {o : Opd} : (s.ren f).eval (o.ren f) = s.eval o := by
  have hv : ∀ x, pick (keysRen f s.names) (nVar (f.name x)) = pick s.names (nVar x) := fun x => keysRen_pick (k := nVar x)
  cases o with
  | lit v =>
    cases v with
    | desig a p =>
      have : pick (keysRen f s.names) (nLit a p) = pick s.names (nLit a p) := keysRen_pick (k := nLit a p)
      simp only [Opd.ren, eval, names_ren, this]
    | _ => rfl
  | var x => exact hv x
  | nth x i => simp only [Opd.ren, eval, names_ren, hv]

theorem desig_ren {o : Opd} : (s.ren f).desig (o.ren f) = s.desig o := by unfold desig; rw [eval_ren]

end Sym

/-! ## The declarations -/

namespace Decls
variable {Γ : Decls} {P : Skel}

@[simp] theorem shape_ren : (Γ.ren f).shape (P.ren f) = Γ.shape P := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [shape, Skel.declAt_ren]; cases P.declAt i with
    | none => rfl
    | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u <;> rfl

@[simp] theorem parent_ren : (Γ.ren f).parent (P.ren f) = Γ.parent P := by funext p; simp only [parent, shape_ren]
theorem above_go_ren : ∀ n p, above.go (Γ.ren f) (P.ren f) n p = above.go Γ P n p
  | 0, _ => rfl
  | n + 1, p => by simp only [above.go, parent_ren]; cases Γ.parent P p with
    | none => rfl
    | some q => simp only [above_go_ren n q]
@[simp] theorem above_ren : (Γ.ren f).above (P.ren f) = Γ.above P := by funext p; exact above_go_ren _ _
@[simp] theorem part_ren : (Γ.ren f).Part (P.ren f) = Γ.Part P := by funext p q; simp only [Part, above_ren]
@[simp] theorem parts_ren : (Γ.ren f).parts (P.ren f) = Γ.parts P := by funext p; simp only [parts, shape_ren, part_ren]
@[simp] theorem kids_ren : (Γ.ren f).kids (P.ren f) = Γ.kids P := by funext p; simp only [kids, shape_ren, parent_ren]
@[simp] theorem leaves_ren : (Γ.ren f).leaves (P.ren f) = Γ.leaves P := by funext p; simp only [leaves, parts_ren, kids_ren]
theorem corr_go_ren {a b : Ref} : ∀ n r, corr.go (Γ.ren f) (P.ren f) a b n r = corr.go Γ P a b n r
  | 0, _ => rfl
  | n + 1, r => by simp only [corr.go, parent_ren, kids_ren, corr_go_ren n]
@[simp] theorem corr_ren : (Γ.ren f).corr (P.ren f) = Γ.corr P := by funext a b r; exact corr_go_ren _ _
@[simp] theorem over_ren : (Γ.ren f).over (P.ren f) = Γ.over P := by funext p; simp only [over, above_ren]; rfl
@[simp] theorem meet_ren : (Γ.ren f).meet (P.ren f) = Γ.meet P := by funext p; simp only [meet, over_ren, parts_ren]; rfl
@[simp] theorem classOf_ren : (Γ.ren f).classOf (P.ren f) = Γ.classOf P := by funext y; simp only [classOf, over_ren]; rfl
@[simp] theorem moved_ren : (Γ.ren f).moved (P.ren f) = Γ.moved P := by funext a b r; simp only [moved, part_ren, corr_ren]
@[simp] theorem carried_ren : (Γ.ren f).carried (P.ren f) = Γ.carried P := by funext a b r; simp only [carried, part_ren, moved_ren]; rfl

/-! ## The effects of the edges -/

variable {s : Sym}

theorem openAll_ren {i : Nat} {us : List Ref} : openAll i us (s.ren f) = (openAll i us s).ren f := rfl

theorem filled_ren {u : Ref} : (Γ.ren f).Filled (P.ren f) (s.ren f) u ↔ Γ.Filled P s u := by
  simp only [Filled, part_ren]; exact Iff.rfl

theorem settle_ren {p : Ref} : (Γ.ren f).settle (P.ren f) p (s.ren f) = (Γ.settle P p s).ren f := by
  simp only [settle, part_ren, filled_ren]; rfl

theorem establish_ren {i : Nat} {p : Ref} : (Γ.ren f).establish (P.ren f) i p (s.ren f) = (Γ.establish P i p s).ren f := by
  simp only [establish, meet_ren, leaves_ren]; rfl

theorem ended_ren {a : Ref} : ended a (s.ren f) = (ended a s).ren f := rfl
theorem erase_ren {q : Ref → Bool} : erase q (s.ren f) = (erase q s).ren f := rfl
theorem raze_ren {j : Nat} : raze j (s.ren f) = (raze j s).ren f := rfl

theorem bury_ren : ∀ {n : Nat} {q : Ref → Bool} {s : Sym}, bury n q (s.ren f) = (bury n q s).ren f
  | 0, _, _ => rfl
  | n + 1, q, s => by
    simp only [bury, show (s.ren f).stores = s.stores from rfl]
    split
    · rfl
    · rw [raze_ren, bury_ren]

theorem endValue_ren {p : Ref} : (Γ.ren f).endValue (P.ren f) p (s.ren f) = (Γ.endValue P p s).ren f := by
  simp only [endValue, part_ren, show (s.ren f).stores = s.stores from rfl, erase_ren, bury_ren, settle_ren]

theorem transport_ren {i : Nat} {src dst via : Ref} :
    (Γ.ren f).transport (P.ren f) i src dst via (s.ren f) = (Γ.transport P i src dst via s).ren f := by
  simp only [transport, part_ren, moved_ren, leaves_ren, meet_ren]
  rw [← openAll_ren, ← settle_ren]; rfl

/-- The effect of an operation commutes with a renaming (B3.3.1). -/
theorem effect_ren {i : Nat} {h : SHead} {x : Option Nat} :
    (Γ.ren f).effect (P.ren f) i (h.ren f) (x.map f.name) (s.ren f) = (Γ.effect P i h x s).ren f := by
  cases h with
  | split d rs =>
    have hrs : ∀ g : Ref × Ref → Ref, ((rs.map (·.map (·.ren f))).map fun r => r.filterMap fun o => ((s.ren f).desig o).map g) =
        rs.map fun r => r.filterMap fun o => (s.desig o).map g := fun g => by
      simp only [List.map_map, Function.comp_def, List.filterMap_map, Sym.desig_ren]
    simp only [effect, SHead.ren, Sym.desig_ren, hrs]
    cases s.desig d with
    | none => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
    | some t =>
      simp only [← Sym.rename_ren]
      cases x with
      | none => rfl
      | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl
  | transfer o d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig o with
    | none => rfl
    | some t => cases s.desig d with
      | none => rfl
      | some t' => exact transport_ren
  | depend d y =>
    simp only [effect, SHead.ren, Sym.desig_ren, over_ren]
    cases s.desig d with
    | none => rfl
    | some t => cases s.desig y <;> rfl
  | install y d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig y with
    | none => rfl
    | some t => cases s.desig d with
      | none => rfl
      | some t' =>
        exact establish_ren (s := { s with rights := s.rights.map fun r => if r.1 = t.1 then (r.1, { r.2 with hold := some t'.2, via := some t'.1 }) else r })
  | derive d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d with
    | none => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
    | some t => simp only [← Sym.rename_ren]; (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
  | write d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d with
    | none => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
    | some t => simp only [establish_ren]; (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
  | cas d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d with
    | none => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
    | some t => simp only [establish_ren]; (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
  | endV d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d with
    | none => rfl
    | some t => exact endValue_ren
  | release d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d <;> rfl
  | fin e =>
    cases e with
    | release d =>
      simp only [effect, SHead.ren, EndOp.ren, Sym.desig_ren]
      cases s.desig d <;> rfl
    | endV d =>
      simp only [effect, SHead.ren, EndOp.ren, Sym.desig_ren]
      cases s.desig d with
      | none => rfl
      | some t => exact endValue_ren
  | pin d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d with
    | none => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
    | some t => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)
  | unpin d =>
    simp only [effect, SHead.ren, Sym.desig_ren]
    cases s.desig d <;> rfl
  | pass | read d | other => (cases x with
        | none => rfl
        | some y => show _ = Sym.ren f (Sym.name (nVar y) _ _); rw [Sym.name_ren]; rfl)

theorem allocate_ren {i : Nat} {u : UnitDecl} : allocate i (u.ren f) (s.ren f) = (allocate i u s).ren f := by
  have parts : ∀ (l : List (Nat × Nat)) (s : Sym), (l.map fun p => (f.name p.1, p.2)).foldl (fun s p => s.name (nVar p.1) (some (.desig ⟨i + 1, 0, false⟩ ⟨i + 1, p.2, false⟩))) (s.ren f) =
      (l.foldl (fun s p => s.name (nVar p.1) (some (.desig ⟨i + 1, 0, false⟩ ⟨i + 1, p.2, false⟩))) s).ren f := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons p l ih => intro s; simp only [List.map_cons, List.foldl_cons, ← ih, Sym.name_ren]; rfl
  simp only [allocate, UnitDecl.ren, Sym.desig_ren]
  cases s.desig u.owner with
  | none => rfl
  | some t =>
    simp only [← Sym.rename_ren]
    show _ = Sym.ren f (List.foldl _ _ _); rw [← parts]; rfl

theorem deallocate_ren {i : Nat} : deallocate i (s.ren f) = (deallocate i s).ren f := by
  simp only [deallocate, show (s.ren f).stores = s.stores from rfl]
  split
  · rw [raze_ren, bury_ren]
  · rfl

theorem arrive_ren {i : Nat} : (Γ.ren f).arrive i (s.ren f) = Γ.arrive i s := by
  have hc : (Γ.ren f).common i = (Γ.common i).map f.name := rfl
  unfold arrive
  rw [hc, List.isEmpty_map]
  split
  · rfl
  · funext r
    unfold gather
    rw [List.findIdx?_map]
    refine congrArg (fun o : Option Nat => match o with | some k => (⟨i + 1, k, false⟩ : Ref) | none => r.age (i + 1)) ?_
    refine congrArg (fun p => List.findIdx? p (Γ.common i)) (funext fun x => ?_)
    show (match (s.ren f).desig ((Opd.var x).ren f) with | some (a, _) => decide (a = r) | none => false) = _
    rw [Sym.desig_ren]; rfl

theorem join_ren {n : Node} : join (P.ren f) (n.ren f) = join P n := by
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | done => cases kont with
    | nil => rfl
    | cons κ k => cases κ <;> rfl
  | run i =>
    unfold join; simp only [Node.ren, SCur.ren]; rw [Skel.sub_ren]
    cases P.sub i with
    | none => rfl
    | some p => cases p <;> rfl
  | leave w => cases kont with
    | nil => rfl
    | cons κ k =>
      cases κ with
      | block i =>
        unfold join; simp only [Node.ren, SCur.ren, List.map_cons, SKont.ren]; rw [Skel.sub_ren]
        cases P.sub i with
        | none => rfl
        | some p => cases p <;> rfl
      | _ => rfl
  | _ => rfl

theorem rebind_ren {n : Node} : rebind (P.ren f) (n.ren f) (s.ren f) = (rebind P n s).ren f := by
  have hp : ∀ k, pick (keysRen f s.names) (NKey.ren f k) = pick s.names k := fun k => keysRen_pick
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | done => cases kont with
    | nil => rfl
    | cons κ k =>
      cases κ with
      | closing w A r t =>
        show ((s.ren f).name nPay (pick (keysRen f s.names) (nKept A.pos))).name (nKept A.pos) none = _
        rw [show nKept A.pos = NKey.ren f (nKept A.pos) from rfl, hp, show nPay = NKey.ren f nPay from rfl, ← Sym.name_ren, ← Sym.name_ren]; rfl
      | _ => rfl
  | run i =>
    unfold rebind
    simp only [Node.ren, SCur.ren]
    rw [Skel.sub_ren]
    cases P.sub i with
    | none => rfl
    | some p =>
      cases p with
      | exit w o =>
        cases o with
        | none => exact (Sym.name_ren (k := nPay)).symm
        | some o => show (s.ren f).name nPay ((s.ren f).eval (o.ren f)) = _; rw [Sym.eval_ren]; exact (Sym.name_ren (k := nPay)).symm
      | intro x o => show (s.ren f).name (nVar (f.name x)) ((s.ren f).eval (o.ren f)) = _; rw [Sym.eval_ren]; exact (Sym.name_ren (k := nVar x)).symm
      | register a p =>
        show (a.prep.map fun p => (f.name p.1, p.2.ren f)).foldl (fun t p => t.name (nCap i p.1) ((s.ren f).eval p.2)) (s.ren f) = _
        have : ∀ (l : List (Nat × Opd)) (t : Sym), (l.map fun p => (f.name p.1, p.2.ren f)).foldl (fun t p => t.name (nCap i p.1) ((s.ren f).eval p.2)) (t.ren f) =
            (l.foldl (fun t p => t.name (nCap i p.1) (s.eval p.2)) t).ren f := by
          intro l
          induction l with
          | nil => exact fun _ => rfl
          | cons p l ih => intro t; simp only [List.map_cons, List.foldl_cons, ← ih, Sym.eval_ren]; rw [Sym.name_ren]; rfl
        exact this a.prep s
      | _ => rfl
  | leave w => cases kont with
    | nil => rfl
    | cons κ k =>
      cases κ with
      | block i =>
        unfold rebind
        simp only [Node.ren, SCur.ren, List.map_cons, SKont.ren]
        rw [Skel.sub_ren]
        cases P.sub i with
        | none => rfl
        | some p =>
          cases p with
          | block ℓ x p =>
            simp only [Option.map_some, Skel.ren, Sym.names_ren]
            rw [show pick (keysRen f s.names) nPay = pick s.names nPay from hp nPay]
            split
            · rw [Sym.name_ren (k := nPay)]
              refine congrArg (fun s : Sym => s.name nPay none) ?_
              cases x with
              | none => rfl
              | some x => cases pick s.names nPay with
                | none => rfl
                | some v => exact (Sym.name_ren (k := nVar x)).symm
            · rfl
          | _ => rfl
      | _ => rfl
  | close w A t => cases t with
    | nil =>
      unfold rebind
      simp only [Node.ren, SCur.ren, List.map_nil, show (A.ren f).made = A.made from rfl]
      split
      · rfl
      · have key : ∀ q q' : NKey → Bool, (∀ k, q' (NKey.ren f k) = q k) →
            ({ s.ren f with names := drop q' (s.ren f).names } : Sym) = ({ s with names := drop q s.names } : Sym).ren f := fun q q' h =>
          congrArg (fun N => ({ s with names := N } : Sym)) (keysRen_drop h).symm
        refine key _ _ fun k => ?_
        obtain ⟨a, b, c⟩ := k
        have hb : ∀ {x}, f.name x ∈ (A.ren f).binds ↔ x ∈ A.binds := fun {x} => by
          show f.name x ∈ sortNames (A.binds.map f.name) ↔ _
          rw [mem_sortNames, List.mem_map]
          exact ⟨fun ⟨y, hy, e⟩ => f.name_inj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
        have hd : ∀ {x}, f.name x ∈ (((P.ren f).declAt (A.ren f).pos).elim [] (·.names)) ↔ x ∈ ((P.declAt A.pos).elim [] (·.names)) := fun {x} => by
          rw [show (A.ren f).pos = A.pos from rfl, Skel.declAt_ren]
          cases P.declAt A.pos with
          | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
          | some d => exact List.mem_map.trans ⟨fun ⟨y, hy, e⟩ => f.name_inj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
        have ha : (A.ren f).acts = A.acts := rfl
        by_cases h₀ : a = 0
        · subst h₀; simp [NKey.ren, hb, hd]
        · by_cases h₁ : a = 1
          · subst h₁; simp [NKey.ren, ha]
          · simp [NKey.ren, h₀, h₁]
    | cons τ t => cases τ with
      | fin e => rfl
      | act r =>
        unfold rebind
        simp only [Node.ren, SCur.ren, List.map_cons, STodo.ren]
        rw [Skel.sub_ren]
        cases P.sub r with
        | none => rfl
        | some p =>
          cases p with
          | register a p =>
            have acts : ∀ (l : List (Nat × Opd)) (t : Sym), (l.map fun p => (f.name p.1, p.2.ren f)).foldl (fun t p => match pick (keysRen f s.names) (nCap r p.1) with
                | some v => t.name (nVar p.1) (some v) | none => t) (t.ren f) =
                (l.foldl (fun t p => match pick s.names (nCap r p.1) with | some v => t.name (nVar p.1) (some v) | none => t) t).ren f := by
              intro l
              induction l with
              | nil => exact fun _ => rfl
              | cons p l ih =>
                intro t
                simp only [List.map_cons, List.foldl_cons, ← ih]
                rw [show pick (keysRen f s.names) (nCap r (f.name p.1)) = pick s.names (nCap r p.1) from hp (nCap r p.1)]
                cases pick s.names (nCap r p.1) with
                | none => rfl
                | some v => simp only [Sym.name_ren]; rfl
            simp only [Option.map_some, Skel.ren, ActDecl.ren, Sym.names_ren]
            rw [show pick (keysRen f s.names) nPay = pick s.names nPay from hp nPay, Sym.name_ren (k := nPay), Sym.name_ren (k := nKept A.pos)]
            exact congrArg (fun t : Sym => (t.name (nKept A.pos) (pick s.names nPay)).name nPay none) (acts a.prep s)
          | _ => rfl
  | _ => rfl

/-- **The symbolic effect of an edge commutes with a renaming** (B3.3.1, B3.5.2). -/
theorem post_ren {n : Node} {e : Issue} : (Γ.ren f).post (P.ren f) (n.ren f) e (s.ren f) = (Γ.post P n e s).ren f := by
  have hloc : (let t := rebind (P.ren f) (n.ren f) (s.ren f); (join (P.ren f) (n.ren f)).elim t fun j => t.rename ((Γ.ren f).arrive j t) id) =
      (let t := rebind P n s; (join P n).elim t fun j => t.rename (Γ.arrive j t) id).ren f := by
    simp only [rebind_ren, join_ren]
    cases join P n with
    | none => rfl
    | some j => simp only [Option.elim_some, arrive_ren, ← Sym.rename_ren]
  have hre : rebind (P.ren f) (n.ren f) (s.ren f) = (rebind P n s).ren f := rebind_ren
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | run i =>
    unfold post
    simp only [Node.ren, SCur.ren]
    simp only [Node.ren, SCur.ren] at hloc
    rw [Skel.sub_ren]
    cases hs : P.sub i with
    | none => exact hloc
    | some p =>
      cases p with
      | op h x a b =>
        simp only [Option.map_some, Skel.ren]
        split
        · cases x with
          | none => rfl
          | some y => exact (Sym.name_ren (k := nVar y)).symm
        · exact effect_ren
      | _ => exact hloc
  | opening i =>
    unfold post
    simp only [Node.ren, SCur.ren]
    rw [Skel.declAt_ren]
    cases P.declAt i with
    | none => rfl
    | some d =>
      obtain ⟨_, _, u, _, _⟩ := d
      cases u with
      | none => rfl
      | some u => exact allocate_ren
  | close w A t => cases t with
    | nil =>
      unfold post
      simp only [Node.ren, SCur.ren, List.map_nil, show (A.ren f).made = A.made from rfl, show (A.ren f).pos = A.pos from rfl]
      split
      · exact deallocate_ren
      · exact hre
    | cons τ t => cases τ with
      | fin e => exact effect_ren (h := .fin e) (x := none)
      | act r => exact hloc
  | done => exact hloc
  | leave w => exact hloc
  | launch r => exact hloc

theorem open_ren {r : Role} : (s.ren f).Open r ↔ s.Open r := by cases r <;> exact Iff.rfl
theorem present_ren {r : Role} : (s.ren f).Present r ↔ s.Present r := by cases r <;> exact Iff.rfl

theorem carry_ren {n : Node} {e : Issue} {r : Role} : (Γ.ren f).carry (P.ren f) (n.ren f) e (s.ren f) r = Γ.carry P n e s r := by
  have hloc : (some ((join (P.ren f) (n.ren f)).elim r fun j => r.rename ((Γ.ren f).arrive j (rebind (P.ren f) (n.ren f) (s.ren f))) id)) =
      some ((join P n).elim r fun j => r.rename (Γ.arrive j (rebind P n s)) id) := by
    simp only [rebind_ren, join_ren, arrive_ren]
  have hkept : (if ((Γ.ren f).post (P.ren f) (n.ren f) e (s.ren f)).Open r ∨ ¬ (s.ren f).Open r then some r else none) =
      if (Γ.post P n e s).Open r ∨ ¬ s.Open r then some r else none := by simp only [post_ren, open_ren]
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | run i =>
    unfold carry
    simp only [hkept]
    simp only [Node.ren, SCur.ren] at hloc ⊢
    rw [Skel.sub_ren]
    cases hs : P.sub i with
    | none => exact hloc
    | some p =>
      cases p with
      | op h x a b =>
        simp only [Option.map_some, Skel.ren]
        split
        · rfl
        · cases h with
          | derive d => simp only [SHead.ren, Sym.desig_ren]
          | split d rs => simp only [SHead.ren, Sym.desig_ren]
          | transfer o d =>
            simp only [SHead.ren, Sym.desig_ren, carried_ren]
            have hp : ∀ u, ((Γ.ren f).post (P.ren f) ⟨.run i, kont.map (·.ren f)⟩ e (s.ren f)).Open (.val u) ↔ (Γ.post P ⟨.run i, kont⟩ e s).Open (.val u) := fun u => by
              rw [show (⟨.run i, kont.map (·.ren f)⟩ : Node) = (⟨.run i, kont⟩ : Node).ren f from rfl, post_ren, open_ren]
            simp only [hp]
          | _ => rfl
      | _ => exact hloc
  | opening i =>
    unfold carry
    simp only [Node.ren, SCur.ren]
    rw [Skel.declAt_ren]
    cases P.declAt i with
    | none => rfl
    | some d =>
      obtain ⟨_, _, u, _, _⟩ := d
      cases u with
      | none => rfl
      | some u => simp only [Option.map_some, ScopeDecl.ren, Option.bind_some, UnitDecl.ren, Sym.desig_ren]
  | close w A t => cases t with
    | nil => unfold carry; simp only [hkept]; rfl
    | cons τ t => cases τ with
      | fin e => unfold carry; simp only [hkept]; rfl
      | act r => exact hloc
  | done => exact hloc
  | leave w => exact hloc
  | launch r => exact hloc

theorem link_ren {v : Spot} {e : Issue × Node} : (Γ.ren f).link (P.ren f) (v.1.ren f, v.2.ren f) (e.1, e.2.ren f) =
    ⟨((Γ.link P v e).dst.1.ren f, (Γ.link P v e).dst.2.ren f), (Γ.link P v e).map, (Γ.link P v e).new⟩ := by
  simp only [link, post_ren, carry_ren, present_ren, open_ren]; rfl

/-! ## The demands -/

theorem lineage_ren : ∀ {n : Nat} {a : Ref}, (s.ren f).lineage n a = s.lineage n a
  | 0, _ => rfl
  | n + 1, a => by
    simp only [Sym.lineage, show (s.ren f).rights = s.rights from rfl]
    cases (pick s.rights a).bind (·.org) with
    | none => rfl
    | some o => simp only [lineage_ren]

theorem descends_ren {c p : Ref} : (s.ren f).Descends c p ↔ s.Descends c p := by simp only [Sym.Descends, lineage_ren]; exact Iff.rfl

theorem opened_ren {us : List Ref} : opened (s.ren f) us = opened s us := rfl
theorem right_ren {o : Opd} : right (s.ren f) (o.ren f) = right s o := by simp only [right, Sym.desig_ren]
theorem units_ren {all : Bool} {o : Opd} : (Γ.ren f).units (P.ren f) all (s.ren f) (o.ren f) = Γ.units P all s o := by
  simp only [units, Sym.desig_ren, meet_ren, over_ren, opened_ren]

theorem usesOf_ren {i : Nat} {h : SHead} : (Γ.ren f).usesOf (P.ren f) i (h.ren f) (s.ren f) = Γ.usesOf P i h s := by
  have hr : ((Γ.ren f).route i).flatMap (right (s.ren f)) = (Γ.route i).flatMap (right s) := by
    show ((Γ.route i).map (·.ren f)).flatMap _ = _
    rw [List.flatMap_map]; simp only [right_ren]
  unfold usesOf
  rw [hr]
  refine congrArg (· ++ _) ?_
  cases h with
  | transfer o d => simp only [SHead.ren, right_ren, units_ren, Sym.desig_ren, part_ren]; rfl
  | fin e => cases e <;> simp only [SHead.ren, EndOp.ren, right_ren, units_ren]
  | _ => simp only [SHead.ren, right_ren, units_ren]

theorem uses_ren {n : Node} : (Γ.ren f).uses (P.ren f) (n.ren f) (s.ren f) = Γ.uses P n s := by
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | run i =>
    unfold uses
    simp only [Node.ren, SCur.ren]
    rw [Skel.sub_ren]
    cases P.sub i with
    | none => rfl
    | some p => cases p <;> first | rfl | exact usesOf_ren
  | opening i =>
    unfold uses
    simp only [Node.ren, SCur.ren]
    rw [Skel.declAt_ren]
    cases P.declAt i with
    | none => rfl
    | some d =>
      obtain ⟨_, _, u, _, _⟩ := d
      cases u with
      | none => rfl
      | some u => simp only [Option.map_some, ScopeDecl.ren, Option.bind_some, UnitDecl.ren, right_ren, units_ren]
  | close w A t => cases t with
    | nil => rfl
    | cons τ t => cases τ with
      | fin e => exact usesOf_ren (h := .fin e)
      | act r => rfl
  | _ => rfl

theorem persist_ren : (Γ.ren f).persist (P.ren f) (s.ren f) = Γ.persist P s := by
  simp only [persist, over_ren, meet_ren, classOf_ren, opened_ren]; rfl
theorem sups_ren : (Γ.ren f).sups (P.ren f) (s.ren f) = Γ.sups P s := by
  simp only [sups, over_ren, classOf_ren, part_ren, opened_ren]; rfl
theorem bars_ren : (Γ.ren f).bars (P.ren f) (s.ren f) = Γ.bars P s := by
  simp only [bars, classOf_ren, part_ren, descends_ren]; rfl

end Decls

end

end Ern.ControlFlow
