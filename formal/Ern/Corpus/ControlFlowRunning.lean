import Ern.Corpus.ControlFlowRegained
import Ern.Corpus.ControlFlowFreed

/-!
# Control flow corpus: the state of a callee on roles (test module)

`Within` relates each state of a callee to the state before its O6: its pattern extends the one that its contract gives, with new identities only; what is no role of the contract is the same; and each new authority that is active is a role.

* `Within.start`: after the O6; `Within.step`: after an operation or a nested call that has the property; `Within.grow`, `Within.shrink`: after the O14 and the O13 of a storage that the callee owns;
* `Here.leaves`: at the O7, the public outcome `Left` of the contract.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The roles beyond the pattern do not matter. -/
theorem Fit.congr {p : Pat} {α π α' π' : Nat → Nat} {S : SC} {c : Nat} (h : Fit p α π S c) (ha : ∀ i < p.A.length, α' i = α i) (hp : ∀ k < p.P.length, π' k = π k) : Fit p α' π' S c := by
  have img : ∀ {f : Nat} {h' h'' : Holder}, (∀ t, h' = .place t → t < p.P.length) → (Image π f h' h'' → Image π' f h' h'') := fun {f h' h''} hl hi => by
    cases h' with
    | frame => exact hi
    | place t => rw [show h'' = .place (π t) from hi]; show Holder.place _ = .place _; rw [hp t (hl t rfl)]
  have hpar : ∀ (q : Nat) (r : Place) (t : Nat), p.P[q]? = some r → r.parent = some t → t < p.P.length := fun q r t hq ht => by
    have : parentOf p.P q = some t := by unfold parentOf; rw [hq]; exact ht
    exact Nat.lt_trans (h.down.2 q t this) (lt_of_getElem? hq)
  exact {
    base := fun hb o ho i hi => by rw [ha i hi.2, ha o (h.extern o ho).1]; exact h.base hb o ho i hi
    down := h.down
    lenA := fun i hi => by rw [ha i hi]; exact h.lenA i hi
    injA := fun i hi j hj e => h.injA i hi j hj (by rw [← ha i hi, ← ha j hj]; exact e)
    lenP := fun k hk => by rw [hp k hk]; exact h.lenP k hk
    injP := fun k hk j hj e => h.injP k hk j hj (by rw [← hp k hk, ← hp j hj]; exact e)
    extern := fun i hi => by have := h.extern i hi; rw [ha i this.1]; exact this
    row := fun i y hi hy => by
      obtain ⟨z, h₁, h₂, h₃⟩ := h.row i y hi hy
      refine ⟨z, by rw [ha i (lt_of_getElem? hy)]; exact h₁, h₂, fun ya => ?_⟩
      obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := h₃ ya
      refine ⟨k₁, ?_, k₃, img (fun t e => h.holders i t y hi hy e) k₄, k₅, fun l => (k₆ l).trans (exists_congr fun k => and_congr_right fun _ => and_congr_right fun hk => by rw [hp k hk])⟩
      rw [k₂]
      cases ho : y.origin with
      | none => rfl
      | some t => show some _ = some _; rw [ha t (k₅ t ho)]
    spot := fun q r hr => by
      have hq := lt_of_getElem? hr
      obtain ⟨z, h₁, h₂, h₃, h₄, h₅⟩ := h.spot q r hr
      refine ⟨z, by rw [hp q hq]; exact h₁, ?_, img (fun t e => h.owners q t r hr e) h₃, by rw [hp q hq]; exact h₄, fun hx => ?_⟩
      · refine h₂.imp (fun h => h.trans ?_) fun ⟨h₀, h, h'⟩ => ⟨h₀, h, fun k hk => by rw [hp k hk]; exact h' k hk⟩
        cases ho : r.parent with
        | none => rfl
        | some t => show some _ = some _; rw [hp t (hpar q r t hr ho)]
      · rw [hp q hq]; obtain ⟨k₁, k₂, k₃⟩ := h₅ hx
        exact ⟨k₁, k₂, fun k hk => by rw [hp k hk]; exact k₃ k hk⟩
    owners := h.owners
    holders := h.holders
    kids := fun r k hk e => by
      rw [hp k hk] at e
      obtain ⟨t, ht, e⟩ := h.kids r k hk e
      exact ⟨t, ht, by rw [hp t ht]; exact e⟩
    order := fun a b t e e' hab => by rw [hp a (parent_in e), hp b (parent_in e')]; exact h.order a b t e e' hab
    init := fun k hk hl => by rw [hp k hk]; exact h.init k hk hl
    deps := fun k hk => by
      obtain ⟨h₁, h₂⟩ := h.deps k hk
      rw [hp k hk]
      exact ⟨fun x => (h₁ x).trans (exists_congr fun j => and_congr_right fun hj => by rw [ha j (h₂ j hj)]), h₂⟩
    pins := fun k hk => by rw [hp k hk]; exact h.pins k hk
    shut := fun b y hy ya ho => by
      obtain ⟨h₁, h₂, h₃⟩ := h.shut b y hy ya fun i hi => by rw [← ha i hi.2]; exact ho i hi
      exact ⟨fun o' e i hi => by rw [ha i hi.2]; exact h₁ o' e i hi, h₂, fun k hk => by rw [hp k hk]; exact h₃ k hk⟩
    apart := fun r z hz hn => by
      obtain ⟨h₁, h₂, h₃⟩ := h.apart r z hz fun k hk => by rw [← hp k hk]; exact hn k hk
      exact ⟨h₁, fun k hk => by rw [hp k hk]; exact h₂ k hk, fun x hx i hi => by rw [ha i hi.2]; exact h₃ x hx i hi⟩ }

/-- The state `st` of a callee, with the pattern `p`, whose O6 was asked in the state `st₀`, for a contract with the pattern `q`. -/
structure Within (q : Pat) (α₀ π₀ : Nat → Nat) (c : Nat) (st₀ : Shared) (p : Pat) (α π : Nat → Nat) (st : Shared) : Prop where
  old : (∀ i < q.A.length, α i = α₀ i) ∧ ∀ k < q.P.length, π k = π₀ k
  known : (∀ i < q.A.length, α₀ i < st₀.S.A.length) ∧ ∀ k < q.P.length, π₀ k < st₀.S.P.length
  new : (∀ i < p.A.length, q.A.length ≤ i → st₀.S.A.length ≤ α i) ∧ ∀ k < p.P.length, q.P.length ≤ k → st₀.S.P.length ≤ π k
  sizes : p.ext = q.ext ∧ q.A.length ≤ p.A.length ∧ q.P.length ≤ p.P.length
  spares : Spares q α₀ π₀ st₀ st
  only : ∀ b, st₀.S.A.length ≤ b → st.S.flat.Active b → ∃ j, p.Inner j ∧ b = α j
  lodged : ∀ r z, st₀.S.P.length ≤ r → st.S.P[r]? = some z → Newer st₀ z.owner ∧ (st.S.D r = [] ∨ ∃ k < p.P.length, r = π k)
  grown : Extends st₀.S.P st.S.P ∧ st₀.S.A.length ≤ st.S.A.length ∧ st₀.S.nF < st.S.nF
  stacks : ∀ d, st.S.stk d = if d = c then st₀.S.nF :: st₀.S.stk c else st₀.S.stk d

section
variable {q q' p p' : Pat} {α₀ π₀ α π α' π' : Nat → Nat} {st₀ st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

theorem Within.widens (h : Within q α₀ π₀ c st₀ p α π st) : Widens q α₀ π₀ p α π st₀ where
  auths i hi := by
    rcases Nat.lt_or_ge i q.A.length with h' | h'
    · exact .inl ⟨i, ⟨by rw [← h.sizes.1]; exact hi.1, h'⟩, h.old.1 i h'⟩
    · exact .inr (h.new.1 i hi.2 h')
  places k hk := by
    rcases Nat.lt_or_ge k q.P.length with h' | h'
    · exact .inl ⟨k, h', h.old.2 k h'⟩
    · exact .inr (h.new.2 k hk h')

/-- An operation of the callee, or a call that it does, whose new authorities are roles, keeps the property. -/
theorem Within.step (h : Within q α₀ π₀ c st₀ p α π st) (hs : Spares p α π st st') (hi : p'.ext = p.ext ∧ p.A.length ≤ p'.A.length ∧ p'.P.length = p.P.length) (ha : (∀ i < p.A.length, α' i = α i) ∧ ∀ i < p'.A.length, p.A.length ≤ i → st.S.A.length ≤ α' i)
    (hn : ∀ b, st.S.A.length ≤ b → st'.S.flat.Active b → ∃ j, p'.Inner j ∧ b = α' j) (hl : ∀ r z, st.S.P.length ≤ r → st'.S.P[r]? = some z → Newer st₀ z.owner ∧ st'.S.D r = [])
    (hg : Extends st.S.P st'.S.P ∧ st.S.A.length ≤ st'.S.A.length ∧ st.S.nF ≤ st'.S.nF) (hk : ∀ d, st'.S.stk d = st.S.stk d) : Within q α₀ π₀ c st₀ p' α' π st' where
  old := ⟨fun i h' => (ha.1 i (Nat.lt_of_lt_of_le h' h.sizes.2.1)).trans (h.old.1 i h'), h.old.2⟩
  known := h.known
  new := ⟨fun i h₁ h₂ => by
    rcases Nat.lt_or_ge i p.A.length with h' | h'
    · rw [ha.1 i h']; exact h.new.1 i h' h₂
    · exact Nat.le_trans h.grown.2.1 (ha.2 i h₁ h'), fun k hk => h.new.2 k (by rw [← hi.2.2]; exact hk)⟩
  sizes := ⟨hi.1.trans h.sizes.1, Nat.le_trans h.sizes.2.1 hi.2.1, by rw [hi.2.2]; exact h.sizes.2.2⟩
  spares := h.spares.trans hs h.widens h.grown.1.len
  only b hb hab := by
    rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
    · by_cases ho : Outside p α b
      · obtain ⟨y, hy⟩ : ∃ y, st.S.A[b]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨y', hy', e, -⟩ := hs.rows b y hy ho
        obtain ⟨y'', hy'', ya⟩ := hab
        cases (show st'.S.A[b]? = some y'' from hy'').symm.trans hy'
        obtain ⟨j, hj, e⟩ := h.only b hb ⟨y, hy, e.symm.trans ya⟩
        exact absurd e (ho j hj)
      · obtain ⟨j, hj, e⟩ := (inside_or p α b).resolve_right ho
        exact ⟨j, ⟨by rw [hi.1]; exact hj.1, Nat.lt_of_lt_of_le hj.2 hi.2.1⟩, e.trans (ha.1 j hj.2).symm⟩
    · exact hn b hge hab
  lodged r z hr hz := by
    rcases Nat.lt_or_ge r st.S.P.length with hlt | hge
    · rw [hs.spots r hlt] at hz
      obtain ⟨h₁, h₂⟩ := h.lodged r z hr hz
      refine ⟨h₁, ?_⟩
      by_cases hin : ∃ k < p.P.length, r = π k
      · exact .inr (by rw [hi.2.2]; exact hin)
      · rw [(hs.cells r hlt fun k hk e => hin ⟨k, hk, e⟩).1]; exact .inl (h₂.resolve_right hin)
    · exact ⟨(hl r z hge hz).1, .inl (hl r z hge hz).2⟩
  grown := ⟨h.grown.1.trans hg.1, Nat.le_trans h.grown.2.1 hg.2.1, Nat.lt_of_lt_of_le h.grown.2.2 hg.2.2⟩
  stacks d := (hk d).trans (h.stacks d)

/-- The same for an operation that opens no frame and creates no place. -/
theorem Within.op (h : Within q α₀ π₀ c st₀ p α π st) {d : Demand Θf} (hs : Succ c d st o w st') (hd : Inward d) (hsp : Spares p α π st st') (hi : p'.ext = p.ext ∧ p.A.length ≤ p'.A.length ∧ p'.P.length = p.P.length) (hP : st'.S.P.length = st.S.P.length)
    (ha : (∀ i < p.A.length, α' i = α i) ∧ ∀ i < p'.A.length, p.A.length ≤ i → st.S.A.length ≤ α' i) (hn : ∀ b, st.S.A.length ≤ b → st'.S.flat.Active b → ∃ j, p'.Inner j ∧ b = α' j) : Within q α₀ π₀ c st₀ p' α' π st' := by
  obtain ⟨t, hS⟩ := succ_set hs hd
  exact h.step hsp hi ha hn (fun r z hr hz => absurd (lt_of_getElem? hz) (by omega)) ⟨succ_extends hs, auths_grow hs, (lrun_counted (succ_trace hs).restricted.run).1.frames⟩ fun d => by rw [hS]; rfl

/-- The operation creates no authority. -/
theorem Within.op_same (h : Within q α₀ π₀ c st₀ p α π st) {d : Demand Θf} (hs : Succ c d st o w st') (hd : Inward d) (hsp : Spares p α π st st') (hi : p'.ext = p.ext ∧ p'.A.length = p.A.length ∧ p'.P.length = p.P.length) (hP : st'.S.P.length = st.S.P.length)
    (hA : st'.S.A.length = st.S.A.length) : Within q α₀ π₀ c st₀ p' α π st' :=
  h.op hs hd hsp ⟨hi.1, Nat.le_of_eq hi.2.1.symm, hi.2.2⟩ hP ⟨fun _ _ => rfl, fun i h₁ h₂ => by omega⟩ fun b hb ⟨y, hy, _⟩ => absurd (lt_of_getElem? (show st'.S.A[b]? = some y from hy)) (by omega)

/-- **After the O6** (S1 §72), the callee has the pattern of its contract with its private frame. -/
theorem Within.start {ps : List Nat} {s : UnitShape} (hs : Succ c (.enter ps s : Demand Θf) st₀ o w st) (hc : st₀.S.stk c ≠ []) (hf : Fit q α₀ π₀ (entry st₀.S c ps) c) (hps : ∀ a ∈ ps, ∃ i, q.Inner i ∧ a = α₀ i) :
    Within q α₀ π₀ c st₀ (q.extend (.frame 1) s) (onto α₀ q.A.length st₀.S.A.length) (onto π₀ q.P.length st₀.S.P.length) st := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st.S = enterEffC st₀.S c ps (s.at st₀.S.P.length) := hS
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := enter_grafts st₀.S c ps s
  have hAl : (entry st₀.S c ps).A.length = st₀.S.A.length := by show (mapI _ 0 st₀.S.A ++ []).length = _; simp [length_mapI]
  rw [h₂] at h₁ h₃ h₄ h₅ h₆
  have lA : (q.extend (.frame 1) s).A.length = q.A.length + (tops s).length := by simp [Pat.extend]
  have lP : (q.extend (.frame 1) s).P.length = q.P.length + s.length := grafts_len
  have hP : st.S.P = grafts st₀.S.P (.frame st₀.S.nF) s := by rw [hS]; exact h₁
  have hA : st.S.A.length = st₀.S.A.length + (tops s).length := by rw [hS, h₃]; simp [hAl]
  have hext : q.ext ≤ q.A.length := Nat.le_of_not_lt fun e => Nat.lt_irrefl _ (hf.extern _ e).1
  refine ⟨⟨fun i hi => onto_old hi, fun k hk => onto_old hk⟩, ⟨fun i hi => by rw [← hAl]; exact hf.lenA i hi, fun k hk => by rw [← h₂]; exact hf.lenP k hk⟩, ⟨fun i _ hi => ?_, fun k _ hk => ?_⟩, ⟨rfl, by rw [lA]; omega, by rw [lP]; omega⟩, ⟨fun b y hy ho => ?_, fun r hr => ?_, fun r hr _ => ⟨?_, ?_, ?_, congrFun hs.2.2.2.1 r⟩, by rw [hS]; rfl⟩,
    fun b hb ⟨y, hy, _⟩ => ?_, fun r z hr hz => ?_, ⟨succ_extends hs, auths_grow hs, by rw [hS]; exact Nat.lt_succ_self _⟩, fun d => by rw [hS]; exact PreservationAux.enter_stk hc d⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [onto_new]; omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [onto_new]; omega
  · have hn : b ∉ ps := fun e => by obtain ⟨i, hi, e⟩ := hps b e; exact ho i hi e
    refine ⟨y, ?_, rfl, fun _ => rfl⟩
    rw [hS]; exact (entered_get (lt_of_getElem? hy)).trans (by rw [hy, Option.map_some, ite_eq_right hn])
  · rw [hP]; exact grafts_old hr
  · rw [hS, h₅, ite_eq_right (by omega)]; exact ite_eq_right (show ¬ st₀.S.P.length ≤ r by omega)
  · rw [hS, h₆, ite_eq_right (by omega)]; exact ite_eq_right (show ¬ st₀.S.P.length ≤ r by omega)
  · rw [hS, h₄, ite_eq_right (by omega)]; exact ite_eq_right (show ¬ st₀.S.P.length ≤ r by omega)
  · have := lt_of_getElem? (show st.S.A[b]? = some y from hy)
    exact ⟨q.A.length + (b - st₀.S.A.length), ⟨Nat.le_trans hext (Nat.le_add_right ..), by rw [lA]; omega⟩, by rw [onto_new]; omega⟩
  · have := lt_of_getElem? hz
    rw [hP, grafts_len] at this
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [hP, grafts_new] at hz
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact ⟨Nat.le_refl _, .inr ⟨q.P.length + i, by rw [lP]; omega, onto_new.symm⟩⟩

/-- After an O14 for an owner that the callee has created (S1 §71), the pattern has the storage. -/
theorem Within.grow (h : Within q α₀ π₀ c st₀ p α π st) {pr ow : Nat} {s : UnitShape} (hs : Succ c (.alloc pr (π ow) s : Demand Θf) st o w st') (hx : p.ext ≤ p.A.length) (hol : ow < p.P.length) (hon : q.P.length ≤ ow) :
    Within q α₀ π₀ c st₀ (p.extend (.place ow) s) (onto α p.A.length st.S.A.length) (onto π p.P.length st.S.P.length) st' := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (allocEff (st.S.view c) (π ow) (s.at st.S.P.length)) := hS
  have hP : st'.S.P = grafts st.S.P (.place (π ow)) s := by rw [hS]; exact shapeP_grafts _ _ _
  obtain ⟨f, hA⟩ : ∃ f : Nat → Authority, st'.S.A = st.S.A ++ (tops s).map f := by
    rw [hS, ← rootIdx_tops (n := st.S.P.length)]; exact ⟨_, rfl⟩
  have lA : (p.extend (.place ow) s).A.length = p.A.length + (tops s).length := by simp [Pat.extend]
  have lP : (p.extend (.place ow) s).P.length = p.P.length + s.length := grafts_len
  have hsp : Spares p α π st st' := alloc_spares hs
  refine ⟨⟨fun i hi => (onto_old (Nat.lt_of_lt_of_le hi h.sizes.2.1)).trans (h.old.1 i hi), fun k hk => (onto_old (Nat.lt_of_lt_of_le hk h.sizes.2.2)).trans (h.old.2 k hk)⟩, h.known, ⟨fun i hi hq => ?_, fun k hk hq => ?_⟩, ⟨h.sizes.1, by rw [lA]; have := h.sizes.2.1; omega, by rw [lP]; have := h.sizes.2.2; omega⟩,
    h.spares.trans hsp h.widens h.grown.1.len, fun b hb hab => ?_, fun r z hr hz => ?_, ⟨h.grown.1.trans (succ_extends hs), Nat.le_trans h.grown.2.1 (by rw [hA]; simp), by rw [hS]; exact h.grown.2.2⟩, fun d => by rw [hS]; exact h.stacks d⟩
  · rcases Nat.lt_or_ge i p.A.length with h' | h'
    · rw [onto_old h']; exact h.new.1 i h' hq
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'; rw [onto_new]; have := h.grown.2.1; omega
  · rcases Nat.lt_or_ge k p.P.length with h' | h'
    · rw [onto_old h']; exact h.new.2 k h' hq
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'; rw [onto_new]; have := h.grown.1.len; omega
  · obtain ⟨y, hy, ya⟩ := hab
    have hy : st'.S.A[b]? = some y := hy
    rw [hA] at hy
    rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hy
      obtain ⟨j, hj, rfl⟩ := h.only b hb ⟨y, hy, ya⟩
      exact ⟨j, ⟨hj.1, by rw [lA]; have := hj.2; omega⟩, (onto_old hj.2).symm⟩
    · have := lt_of_getElem? hy
      rw [List.length_append, List.length_map] at this
      exact ⟨p.A.length + (b - st.S.A.length), ⟨Nat.le_trans hx (Nat.le_add_right ..), by rw [lA]; omega⟩, by rw [onto_new]; omega⟩
  · rcases Nat.lt_or_ge r st.S.P.length with hlt | hge
    · rw [hsp.spots r hlt] at hz
      obtain ⟨h₁, h₂⟩ := h.lodged r z hr hz
      refine ⟨h₁, ?_⟩
      rcases h₂ with h₂ | ⟨k, hk, e⟩
      · by_cases hin : ∃ k < p.P.length, r = π k
        · obtain ⟨k, hk, e⟩ := hin; exact .inr ⟨k, by rw [lP]; omega, by rw [onto_old hk]; exact e⟩
        · exact .inl ((hsp.cells r hlt fun k hk e => hin ⟨k, hk, e⟩).1.trans h₂)
      · exact .inr ⟨k, by rw [lP]; omega, by rw [onto_old hk]; exact e⟩
    · have := lt_of_getElem? hz
      rw [hP, grafts_len] at this
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [hP, grafts_new] at hz
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact ⟨h.new.2 ow hol hon, .inr ⟨p.P.length + i, by rw [lP]; omega, onto_new.symm⟩⟩

/-- After an O13 (S1 §70), the pattern has the storage dead. -/
theorem Within.shrink (h : Within q α₀ π₀ c st₀ p α π st) {u r : Nat} (hs : Succ c (.free (π u) (α r) : Demand Θf) st o w st') (hsp : Spares p α π st st') (hl : st'.S.P = st.S.P ∧ st'.S.A.length = st.S.A.length) : Within q α₀ π₀ c st₀ (p.free u r) α π st' :=
  h.op_same hs trivial hsp (by unfold Pat.free; split <;> simp) (by rw [hl.1]) hl.2

/-- **At the O7 the callee leaves the public outcome of its contract** (B4.3; S1 §73). -/
theorem Here.leaves (h : Here p α π st c) (hw : Within q α₀ π₀ c st₀ p α π st) (hc : Calm c st₀) (hlive : (st₀.S.view c).top ∈ st₀.S.frames) (hs : Succ c (.exit : Demand Θf) st o w st') {ia : List Nat} (hp : p.departs q' ia)
    (hq : q'.P.length = q.P.length ∧ q'.ext = q.ext ∧ q.A.length ≤ q'.A.length ∧ (∀ j < q.A.length, ia.getD j 0 = j) ∧ ∀ j < q'.A.length, q.A.length ≤ j → q.A.length ≤ ia.getD j 0) :
    Left q q' α₀ π₀ (fun j => α (ia.getD j 0)) c st₀ st' := by
  obtain ⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩ := hq
  have hsolo : p.solo = true := hp.1.1
  obtain ⟨B, hB⟩ := live_stack hlive hc.alone
  have hstk : st.S.stk c = st₀.S.nF :: (st₀.S.view c).top :: B := by rw [hw.stacks, ite_eq_left rfl, hB]
  obtain ⟨hP, hdd, hI, hpn, hnF, hlA, hL, hstk', hus, hD, hA, hV⟩ := exit_facts h.kernel hs hstk
  have hfit := h.leave hs hstk hp
  obtain ⟨-, k₁, ⟨⟨k₂, k₃⟩, k₄⟩, ⟨k₅, k₆, k₇, k₈⟩, k₉⟩ := hp
  have hsp := h.exit_spares hsolo hs hstk
  have hr₀ : ∀ {k}, k < p.P.length → π k < st₀.S.P.length → k < q.P.length := fun {k} hk e => Nat.lt_of_not_le fun hge => by have := hw.new.2 k hk hge; omega
  have active : ∀ {b}, st'.S.flat.Active b → st.S.flat.Active b := fun {b} ⟨y, hy, ya⟩ => by
    rw [show st'.S.flat.A[b]? = _ from hA b] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := exitG_active ya
    unfold Survives at this
    rw [show (st.S.view c).A[b]? = some y₀ from hy₀] at this
    exact ⟨y₀, hy₀, this.1⟩
  refine ⟨hfit.congr (fun _ _ => rfl) fun k hk => (hw.old.2 k (by rw [← hq₁]; exact hk)).symm, fun j hj => by rw [hq₄ j hj]; exact hw.old.1 j hj, fun j hj hj' => hw.new.1 _ (k₁ j hj).1 (hq₅ j hj hj'), hw.spares.trans hsp hw.widens hw.grown.1.len,
    fun b hb hab => ?_, fun r z hr hz => ?_, ⟨by rw [hP]; exact hw.grown.1, by rw [hlA]; exact hw.grown.2.1, by rw [hnF]; exact Nat.le_of_lt hw.grown.2.2⟩, fun d => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hw.only b hb (active hab)
    obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
    obtain ⟨z, hz, hza, -⟩ := h.fit.row i y hi.1 hy
    obtain ⟨v, hv, va⟩ := active hab
    cases (show st.S.A[α i]? = some v from hv).symm.trans hz
    obtain ⟨j, hj, hj', e⟩ := k₈ i hi.2 hi.1 ((h.fit.outlasts h.kernel hstk nofun fun _ => ⟨y, hy, hza.symm.trans va⟩).1 ((exit_active hs _).1 hab))
    exact ⟨j, ⟨hj', hj⟩, by rw [e]⟩
  · rw [hP] at hz
    obtain ⟨n₁, n₂⟩ := hw.lodged r z hr hz
    refine ⟨n₁, ?_⟩
    rw [hD]
    rcases n₂ with n₂ | ⟨k, hk, rfl⟩
    · rw [n₂]; rfl
    · have hge : q'.P.length ≤ k := Nat.le_of_not_lt fun e => by
        rw [hq₁] at e; rw [hw.old.2 k e] at hr; have := hw.known.2 k e; omega
      have := (k₄ k hk hge).2.1
      cases hd : st.S.D (π k) with
      | nil => rfl
      | cons x l =>
        obtain ⟨i, hi, -⟩ := ((h.fit.deps k hk).1 x).1 (by rw [hd]; exact .head _)
        rw [this] at hi; cases hi
  · rw [hstk' d, hw.stacks]
    by_cases e : d = c
    · subst e; rw [ite_eq_left rfl, hB]
    · rw [ite_eq_right e, ite_eq_right e]
  · refine ⟨Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) h.kernel hs, hL.trans h.lib, fun d hd => by rw [hstk' d, ite_eq_right hd]; exact h.alone hsolo d hd, storedInv_preserved h.kernel h.stored.2 h.stored.1 hs, fun x hx l hl => ?_, fun r hr x hx => ?_⟩
    · rw [hpn] at hx; rw [hP]; exact h.pinned.1 x hx l hl
    · rw [hP] at hr
      rw [hD] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
      have hsv : Survives (st.S.view c) (st.S.view c).F.tail x₀ := by
        by_cases hin : ∃ k < p.P.length, r = π k
        · obtain ⟨k, hk, rfl⟩ := hin
          obtain ⟨i, hi, rfl⟩ := ((h.fit.deps k hk).1 x₀).1 hx₀
          rcases Nat.lt_or_ge k q'.P.length with hlt | hge
          · refine (h.fit.outlasts h.kernel hstk nofun fun hie => ?_).2 ((k₉ k hlt).1 i hi).1
            obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem ((h.fit.deps k hk).2 i hi)⟩
            obtain ⟨z, hz, hza, -⟩ := h.fit.row i y hie hy
            obtain ⟨v, hv, va⟩ := h.pinned.2 hsolo _ hr _ hx₀
            cases (show st.S.A[α i]? = some v from hv).symm.trans hz
            exact ⟨y, hy, hza.symm.trans va⟩
          · rw [(k₄ k hk hge).2.1] at hi; cases hi
        · exact h.fit.outside_survives h.kernel hstk nofun (h.pinned.2 hsolo r hr x₀ hx₀) fun i hi e => Pat.unlent hsolo i ((h.fit.apart r _ (List.getElem?_eq_getElem hr) fun k hk e => hin ⟨k, hk, e⟩).2.2 x₀ hx₀ i hi e)
      unfold firstSurv
      rw [List.find?_cons_of_pos (by simpa using hsv)]
      exact (exit_active hs _).2 hsv

end

end Ern.Corpus.ControlFlow.Roles
