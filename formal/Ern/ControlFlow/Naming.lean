import Ern.ControlFlow.Accept
import Ern.ControlFlow.Complete
import Ern.ControlFlow.Located

/-!
# Truths of the queries, and the places of a declared shape (B3.6.2, B3.6.3; S1 §40, §63.2)

* `Query.True`, `Eff.tick`: the truth of a query, and the truths after an announced effect;
* `Laid`: the places of a declared shape in a state, with their parts, their leaves and the correspondence of an O4.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Truths of the queries -/

/-- The query is true for the truths `t`, an unknown truth being taken as true. The unknown truths are only those of termination
duties, where it is the conservative one (B3.7.3). -/
def Query.True (φ : Query) (t : Atom → Bool) : Prop := φ.holds true t = true

section
variable {t : Atom → Bool} {φ ψ : Query}

@[simp] theorem Query.true_tt : Query.tt.True t := rfl
@[simp] theorem Query.true_ff : ¬ Query.ff.True t := nofun
@[simp] theorem Query.true_any : Query.any.True t := rfl
@[simp] theorem Query.true_fact {f : Atom} : (Query.fact f).True t ↔ t f = true := Iff.rfl
@[simp] theorem Query.true_not : (Query.not φ).True t ↔ ¬ φ.True t := by
  show (!φ.holds true t) = true ↔ ¬ φ.holds true t = true; cases φ.holds true t <;> simp
@[simp] theorem Query.true_and : (Query.and φ ψ).True t ↔ φ.True t ∧ ψ.True t := by
  simp [True, Query.and, holds]
@[simp] theorem Query.true_or : (Query.or φ ψ).True t ↔ φ.True t ∨ ψ.True t := by
  simp [True, Query.or, holds]
@[simp] theorem Query.true_imp : (Query.imp φ ψ).True t ↔ (φ.True t → ψ.True t) := by
  rw [Query.imp, true_or, true_not]; exact ⟨fun h h' => h.resolve_left (fun hn => hn h'), fun h => Classical.or_iff_not_imp_left.2 fun hn => h (Classical.not_not.1 hn)⟩
@[simp] theorem Query.true_when {p : Prop} [Decidable p] : (Query.when p).True t ↔ p := by
  unfold Query.when; split <;> simp [*]
@[simp] theorem Query.true_all {α : Type} {l : List α} {φ : α → Query} : (Query.all l φ).True t ↔ ∀ a ∈ l, (φ a).True t :=
  Query.holds_all
@[simp] theorem Query.true_ex {α : Type} {l : List α} {φ : α → Query} : (Query.ex l φ).True t ↔ ∃ a ∈ l, (φ a).True t :=
  Query.holds_ex
theorem Query.true_ite {p : Prop} [Decidable p] : (if p then φ else ψ).True t ↔ if p then φ.True t else ψ.True t := by
  split <;> rfl

/-- The truths after an effect (B3.6.3). -/
def Eff.tick (E : Eff) (t : Atom → Bool) : Atom → Bool := fun f => (E.post f).holds true t

theorem Eff.tick_iff {E : Eff} {f : Atom} : E.tick t f = true ↔
    (t f = true ∧ (E.keep f).True t) ∨ ∃ g ∈ E.gain, g.1 = f ∧ g.2.True t := by
  show (E.post f).True t ↔ _
  unfold Eff.post
  rw [Query.true_or, Query.true_and, Query.true_ex, Query.true_fact]
  simp only [List.mem_filter, decide_eq_true_eq, and_assoc]

theorem Query.holds_subst {u : Bool} {σ : Atom → Query} : ∀ {φ : Query},
    (φ.subst σ).holds u t = φ.holds u fun f => (σ f).holds u t
  | .tt | .ff | .any | .fact _ => rfl
  | .not φ => by simp only [subst, holds, holds_subst (φ := φ)]
  | .con φ ψ => by simp only [subst, holds, holds_subst (φ := φ), holds_subst (φ := ψ ())]
  | .dis φ ψ => by simp only [subst, holds, holds_subst (φ := φ), holds_subst (φ := ψ ())]

/-- A query after an effect is read on the truths after it. -/
theorem Query.true_subst {E : Eff} : (φ.subst E.post).True t ↔ φ.True (E.tick t) := by
  unfold True Eff.tick; rw [holds_subst]

theorem Eff.tick_next {E E' : Eff} : (E.next E').tick t = E'.tick (E.tick t) := by
  funext f
  refine Bool.eq_iff_iff.2 ?_
  rw [tick_iff, tick_iff, tick_iff]
  simp only [Eff.next, Query.true_and, Query.true_subst, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨h, h₁, h₂⟩ | ⟨g, ⟨g', hg, rfl⟩ | ⟨g', hg, rfl⟩, rfl, h⟩)
    · exact .inl ⟨.inl ⟨h, h₁⟩, h₂⟩
    · exact .inr ⟨g', hg, rfl, Query.true_subst.1 h⟩
    · rw [Query.true_and, Query.true_subst] at h
      exact .inl ⟨.inr ⟨g', hg, rfl, h.1⟩, h.2⟩
  · rintro (⟨⟨h, h₁⟩ | ⟨g, hg, rfl, h⟩, h₂⟩ | ⟨g, hg, rfl, h⟩)
    · exact .inl ⟨h, h₁, h₂⟩
    · exact .inr ⟨_, .inr ⟨g, hg, rfl⟩, rfl, by rw [Query.true_and, Query.true_subst]; exact ⟨h, h₂⟩⟩
    · exact .inr ⟨_, .inl ⟨g, hg, rfl⟩, rfl, Query.true_subst.2 h⟩

end

/-! ## The places of a shape -/

theorem filter_block {q : Nat → Bool} {b n N : Nat} (h : ∀ r, q r = true → b ≤ r ∧ r < b + n) (hN : b + n ≤ N) :
    (List.range N).filter q = ((List.range n).map (b + ·)).filter q := by
  obtain ⟨k, rfl⟩ : ∃ k, N = b + n + k := ⟨N - (b + n), by omega⟩
  have h₁ : (List.range b).filter q = [] := List.filter_eq_nil_iff.2 fun r hr hq => by
    have := (h r hq).1; have := List.mem_range.1 hr; omega
  have h₂ : ((List.range k).map (b + n + ·)).filter q = [] := List.filter_eq_nil_iff.2 fun r hr hq => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    have := (h _ hq).2; omega
  rw [List.range_add, List.range_add, List.filter_append, List.filter_append, h₁, h₂]
  simp

/-- The places of the shape `sh` have the identities `b`, `b + 1` and so on, and no other place is a part of them (S1 §40, §71). -/
structure Laid (P : List Place) (sh : UnitShape) (b : Nat) : Prop where
  le : b + sh.length ≤ P.length
  parent : ∀ j < sh.length, parentOf P (b + j) = ((sh[j]?).bind (·.1)).map (b + ·)
  closed : ∀ r x, parentOf P r = some x → b ≤ x → x < b + sh.length → b ≤ r ∧ r < b + sh.length
  order : ∀ r x, parentOf P r = some x → x < r

namespace Laid
variable {Γ : Decls} {K : Skel} {P : List Place} {i b : Nat} (h : Laid P (Γ.shape K i) b)
include h

theorem parent_iff {p : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) {x : Nat} :
    parentOf P (b + p.ix) = some x ↔ ∃ q, Γ.parent K p = some q ∧ x = b + q.ix := by
  subst hs
  have hpar := h.parent p.ix hp
  unfold Decls.parent
  constructor
  · intro hx
    have hlt := h.order _ _ hx
    rw [hpar] at hx
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨{ p with ix := j }, by rw [hj]; simp only [Option.bind_some]; rw [ite_eq_left (by omega)], rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, hj, hq⟩ := Option.bind_eq_some_iff.1 hq
    split at hq
    · cases hq; rw [hpar, hj]; rfl
    · cases hq

omit h in
theorem _root_.Ern.ControlFlow.Decls.parent_eq {p q : Ref} (h : Γ.parent K p = some q) :
    q.ix < p.ix ∧ q = { p with ix := q.ix } := by
  unfold Decls.parent at h
  obtain ⟨j, -, hq⟩ := Option.bind_eq_some_iff.1 h
  split at hq
  · cases hq; exact ⟨‹_›, rfl⟩
  · cases hq

omit h in
theorem _root_.Ern.ControlFlow.Decls.above_eq {p q : Ref} (hq : Γ.Part K p q) : q.ix ≤ p.ix ∧ q = { p with ix := q.ix } := by
  have : ∀ (n : Nat) (p : Ref), q ∈ Decls.above.go Γ K n p → q.ix ≤ p.ix ∧ q = { p with ix := q.ix } := by
    intro n
    induction n with
    | zero => intro p h; cases h
    | succ n ih =>
      intro p h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨Nat.le_refl _, rfl⟩
      · split at h
        · rename_i r hr
          obtain ⟨h₁, h₂⟩ := ih r h
          obtain ⟨h₃, h₄⟩ := Decls.parent_eq hr
          refine ⟨by omega, ?_⟩
          rw [h₂, h₄]
        · cases h
  exact this _ _ hq

theorem part_iff {p : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) {x : Nat} :
    partOf P (b + p.ix) x ↔ ∃ q, Γ.Part K p q ∧ x = b + q.ix := by
  have key : ∀ (n : Nat) (p : Ref), p.site = i → p.ix < n → p.ix < (Γ.shape K i).length →
      ((b + p.ix = x ∨ x ∈ Access.chain (parentOf P) (b + p.ix)) ↔ ∃ q ∈ Decls.above.go Γ K n p, x = b + q.ix) := by
    intro n
    induction n with
    | zero => intro p _ h; omega
    | succ n ih =>
      intro p hs hn hp
      have hhead : (∃ q ∈ Decls.above.go Γ K (n + 1) p, x = b + q.ix) ↔
          x = b + p.ix ∨ ∃ r, Γ.parent K p = some r ∧ ∃ q ∈ Decls.above.go Γ K n r, x = b + q.ix := by
        simp only [Decls.above.go, List.mem_cons]
        cases hr : Γ.parent K p with
        | none => simp
        | some r => simp
      rw [hhead]
      cases hr : Γ.parent K p with
      | none =>
        have : parentOf P (b + p.ix) = none := by
          cases hx : parentOf P (b + p.ix) with
          | none => rfl
          | some y => obtain ⟨q, hq, -⟩ := (h.parent_iff hs hp).1 hx; rw [hr] at hq; cases hq
        rw [chain_none this]; simp [eq_comm]
      | some r =>
        obtain ⟨h₁, h₂⟩ := Decls.parent_eq hr
        have hx := (h.parent_iff hs hp).2 ⟨r, hr, rfl⟩
        have hr' := ih r (by rw [h₂]; exact hs) (by omega) (by omega)
        rw [chain_cons hx (h.order _ _ hx), List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact .inl h.symm
          · exact .inr ⟨r, rfl, hr'.1 (.inl h.symm)⟩
          · exact .inr ⟨r, rfl, hr'.1 (.inr h)⟩
        · rintro (h | ⟨r', e, h⟩)
          · exact .inl h.symm
          · cases e
            rcases hr'.2 h with h | h
            · exact .inr (.inl h.symm)
            · exact .inr (.inr h)
  have hlt : b + p.ix < P.length := by have := h.le; subst hs; omega
  unfold partOf
  rw [key (p.ix + 1) p hs (Nat.lt_succ_self _) hp]
  exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩

/-- Two places of the shape. -/
theorem part_iff' {p q : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) (hq : q.site = i) (ho : q.old = p.old) :
    partOf P (b + p.ix) (b + q.ix) ↔ Γ.Part K p q := by
  rw [h.part_iff hs hp]
  constructor
  · rintro ⟨r, hr, e⟩
    obtain ⟨-, h₂⟩ := Decls.above_eq hr
    have : r = q := by rw [h₂]; cases q; cases p; simp only at hs hq ho e ⊢; subst hs hq ho; congr; omega
    exact this ▸ hr
  · exact fun h => ⟨q, h, rfl⟩

/-- What is a part of a place of the shape is in the shape. -/
theorem part_in {r x : Nat} (hr : partOf P r x) (h₁ : b ≤ x) (h₂ : x < b + (Γ.shape K i).length) :
    b ≤ r ∧ r < b + (Γ.shape K i).length := by
  have : ∀ n r, r < n → x ∈ Access.chain (parentOf P) r → b ≤ r ∧ r < b + (Γ.shape K i).length := by
    intro n
    induction n with
    | zero => intro r h; omega
    | succ n ih =>
      intro r hr hx
      obtain ⟨o, ho, hlt, hx⟩ := mem_chain hx
      rcases hx with rfl | hx
      · exact h.closed _ _ ho h₁ h₂
      · obtain ⟨h₃, h₄⟩ := ih o (by omega) hx
        exact h.closed _ _ ho h₃ h₄
  rcases hr.2 with rfl | hx
  · exact ⟨h₁, h₂⟩
  · exact this _ r (Nat.lt_succ_self _) hx

theorem kids_eq {p : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) :
    kids P (b + p.ix) = (Γ.kids K p).map fun q => b + q.ix := by
  unfold kids Decls.kids
  subst hs
  rw [filter_block (b := b) (n := (Γ.shape K p.site).length) (fun r hr => h.closed r _ (of_decide_eq_true hr) (Nat.le_add_right ..)
    (by omega)) h.le, List.filter_map, List.filter_map, List.map_map]
  refine List.map_congr_left (f := _) (g := _) (fun _ _ => rfl) |>.trans ?_
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  simp only [Function.comp]
  refine decide_eq_decide.2 ?_
  have := h.parent_iff (p := { p with ix := j }) rfl hj (x := b + p.ix)
  simp only at this
  rw [this]
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨-, h₂⟩ := Decls.parent_eq hq
    rw [hq, h₂]; simp only at h₂ ⊢; congr 1; cases p; simp only at e ⊢; congr; omega
  · exact fun e => ⟨p, e, rfl⟩

theorem leaf_iff {p : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) :
    isLeaf P (b + p.ix) ↔ (Γ.kids K p).isEmpty = true := by
  rw [← kids_nil_iff, h.kids_eq hs hp]; simp

omit h in
theorem _root_.Ern.ControlFlow.Decls.parts_mem {p q : Ref} : q ∈ Γ.parts K p ↔ q.ix < (Γ.shape K p.site).length ∧ Γ.Part K q p := by
  unfold Decls.parts
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨hj, h⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨-, e⟩ := Decls.above_eq h₂
    refine ⟨⟨q.ix, ?_, ?_⟩, h₂⟩
    · exact h₁
    · rw [e]

/-- The footprint of a place is the list of its leaves, in the same order. -/
theorem footprint_eq {p : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) :
    footprint P (b + p.ix) = (Γ.leaves K p).map fun q => b + q.ix := by
  unfold footprint Decls.leaves Decls.parts
  subst hs
  rw [filter_block (b := b) (n := (Γ.shape K p.site).length) (fun r hr => h.part_in (of_decide_eq_true hr).2 (Nat.le_add_right ..)
    (by omega)) h.le, List.filter_map, List.filter_map, List.filter_map, List.map_map, List.filter_filter]
  refine List.map_congr_left (f := _) (g := _) (fun _ _ => rfl) |>.trans ?_
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  simp only [Function.comp]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  rw [h.leaf_iff (p := { p with ix := j }) rfl hj, h.part_iff' (p := { p with ix := j }) (q := p) rfl hj rfl rfl]

theorem footprint_iff {p : Ref} (hs : p.site = i) (hp : p.ix < (Γ.shape K i).length) {l : Nat} :
    l ∈ footprint P (b + p.ix) ↔ ∃ q ∈ Γ.leaves K p, l = b + q.ix := by
  rw [h.footprint_eq hs hp, List.mem_map]
  exact ⟨fun ⟨q, h, e⟩ => ⟨q, h, e.symm⟩, fun ⟨q, h, e⟩ => ⟨q, h, e.symm⟩⟩

omit h in
theorem _root_.Ern.ControlFlow.Decls.kids_mem {p q : Ref} : q ∈ Γ.kids K p ↔
    q.ix < (Γ.shape K p.site).length ∧ Γ.parent K q = some p := by
  unfold Decls.kids
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨hj, h⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨-, e⟩ := Decls.parent_eq h₂
    exact ⟨⟨q.ix, h₁, by rw [e]⟩, h₂⟩

end Laid

theorem corr_unfold {P : List Place} {s d r : Nat} : Access.corr P s d r = if r = s then some d else
    match parentOf P r with
    | some p => if p < r then (Access.corr P s d p).bind fun p' => (kids P p')[posIn r (kids P p)]? else none
    | none => none := by
  have key : ∀ p, Access.corr P s d p = corrF P s d (p + 1) p := fun p => corrF_fuel P s d p (p + 1) p (Nat.le_refl _) (by omega)
  rw [key r, corrF]
  split
  · rfl
  · cases hp : parentOf P r with
    | none => rfl
    | some p =>
      simp only
      split
      · rename_i hlt
        rw [Access.corr, corrF_fuel P s d r p p (by omega) (Nat.le_refl _)]
      · rfl

theorem posIn_map {A : Type} [DecidableEq A] {f : A → Nat} {r : A} : ∀ {l : List A}, (∀ x ∈ l, f x = f r → x = r) → r ∈ l →
    ∃ k, l.findIdx? (· = r) = some k ∧ posIn (f r) (l.map f) = k
  | x :: l, h, hr => by
    by_cases hx : x = r
    · subst hx; exact ⟨0, by simp [List.findIdx?_cons], by simp [posIn]⟩
    · obtain ⟨k, h₁, h₂⟩ := posIn_map (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
        ((List.mem_cons.1 hr).resolve_left (Ne.symm hx))
      refine ⟨k + 1, by simp [List.findIdx?_cons, hx, h₁], ?_⟩
      simp only [List.map_cons, posIn]
      rw [ite_eq_right (fun e => hx (h x List.mem_cons_self e)), h₂]

namespace Laid
variable {Γ : Decls} {K : Skel} {P : List Place} {i b j c : Nat} (h : Laid P (Γ.shape K i) b) (h' : Laid P (Γ.shape K j) c)
include h h'

/-- The correspondence of an O4 between two places of shapes (S1 §63.2). -/
theorem corr_eq {src dst : Ref} (hs : src.site = i) (hso : src.ix < (Γ.shape K i).length) (hd : dst.site = j)
    (hdo : dst.ix < (Γ.shape K j).length) : ∀ (n : Nat) (r : Ref), r.ix < n → r.site = i → r.old = src.old →
      r.ix < (Γ.shape K i).length →
      Access.corr P (b + src.ix) (c + dst.ix) (b + r.ix) = (Γ.corr K src dst r).map (fun q => c + q.ix) ∧
        ∀ q, Γ.corr K src dst r = some q → q.site = j ∧ q.old = dst.old ∧ q.ix < (Γ.shape K j).length := by
  have fuel : ∀ (n m : Nat) (r : Ref), r.ix < n → r.ix < m → Decls.corr.go Γ K src dst n r = Decls.corr.go Γ K src dst m r := by
    intro n
    induction n with
    | zero => intro m r h; omega
    | succ n ih =>
      intro m r hn hm
      cases m with
      | zero => omega
      | succ m =>
        simp only [Decls.corr.go]
        split
        · rfl
        · cases hq : Γ.parent K r with
          | none => rfl
          | some q =>
            obtain ⟨hlt, -⟩ := Decls.parent_eq hq
            simp only [Option.bind_some]
            rw [ih m q (by omega) (by omega)]
  have unf : ∀ r, Γ.corr K src dst r = if r = src then some dst else (Γ.parent K r).bind fun q =>
      (Γ.corr K src dst q).bind fun q' => ((Γ.kids K q).findIdx? (· = r)).bind fun k => (Γ.kids K q')[k]? := by
    intro r
    unfold Decls.corr
    simp only [Decls.corr.go]
    split
    · rfl
    · cases hq : Γ.parent K r with
      | none => rfl
      | some q =>
        obtain ⟨hlt, -⟩ := Decls.parent_eq hq
        have := fuel r.ix (q.ix + 1) q hlt (Nat.lt_succ_self _)
        show (Decls.corr.go Γ K src dst r.ix q).bind _ = (Decls.corr.go Γ K src dst (q.ix + 1) q).bind _
        rw [this]
  intro n
  induction n with
  | zero => intro r h; omega
  | succ n ih =>
    intro r hn hrs hro hrl
    rw [corr_unfold, unf]
    by_cases hr : r = src
    · subst hr
      simp only [ite_true, Option.map_some, Option.some.injEq, true_and]
      exact fun q hq => hq ▸ ⟨hd, rfl, hdo⟩
    · have hne : b + r.ix ≠ b + src.ix := fun e => hr (by
        cases r; cases src; simp only at hrs hs hro e ⊢; subst hrs hro; rw [hs]; congr; omega)
      rw [ite_eq_right hne, ite_eq_right hr]
      cases hq : Γ.parent K r with
      | none =>
        have : parentOf P (b + r.ix) = none := by
          cases hx : parentOf P (b + r.ix) with
          | none => rfl
          | some y => obtain ⟨q, hq', -⟩ := (h.parent_iff hrs hrl).1 hx; rw [hq] at hq'; cases hq'
        rw [this]; exact ⟨rfl, nofun⟩
      | some q =>
        obtain ⟨hlt, he⟩ := Decls.parent_eq hq
        have hx := (h.parent_iff hrs hrl).2 ⟨q, hq, rfl⟩
        have hqs : q.site = i := by rw [he]; exact hrs
        have hql : q.ix < (Γ.shape K i).length := by omega
        obtain ⟨h₁, h₂⟩ := ih q (by omega) hqs (by rw [he]; exact hro) hql
        rw [hx]
        simp only [Option.bind_some]
        rw [ite_eq_left (by omega), h₁]
        cases hc : Γ.corr K src dst q with
        | none => exact ⟨rfl, nofun⟩
        | some q' =>
          obtain ⟨g₁, g₂, g₃⟩ := h₂ q' hc
          simp only [Option.map_some, Option.bind_some]
          have hin : r ∈ Γ.kids K q := Decls.kids_mem.2 ⟨by rw [hqs]; exact hrl, hq⟩
          obtain ⟨k, hk, hk'⟩ := posIn_map (f := fun q : Ref => b + q.ix) (l := Γ.kids K q) (r := r) (fun x hx e => by
            obtain ⟨-, e₁⟩ := Decls.parent_eq (Decls.kids_mem.1 hx).2
            obtain ⟨-, e₂⟩ := Decls.parent_eq hq
            have hix : x.ix = r.ix := by omega
            rw [e₁] at e₂
            cases x; cases r; simp only [Ref.mk.injEq] at e₂ hix ⊢; exact ⟨e₂.1, hix, e₂.2.2⟩) hin
          rw [h.kids_eq hqs hql, h'.kids_eq g₁ g₃, hk', hk]
          simp only [Option.bind_some, List.getElem?_map, true_and]
          intro z hz
          obtain ⟨z₁, z₂⟩ := Decls.kids_mem.1 (List.mem_of_getElem? hz)
          obtain ⟨-, e⟩ := Decls.parent_eq z₂
          rw [g₁] at z₁
          have e₁ : q'.site = z.site := by rw [e]
          have e₂ : q'.old = z.old := by rw [e]
          exact ⟨e₁ ▸ g₁, e₂ ▸ g₂, z₁⟩

end Laid

end Ern.ControlFlow
