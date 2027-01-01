import Ern.Corpus.ControlFlowDeparted

/-!
# Control flow corpus: a part of a pattern given to a callee (test module)

A site gives to its callee some of its roles: the authorities `ys` that it yields, the storages that they reach, what these hold, and their origins, which are external for the callee.

* `Pat.cedes`: the pattern `q` of a contract is such a part of the pattern `p` of the site, by the lists `ia` and `iq` of its roles;
* `Here.cede`: the state seen by the callee contains `q` (S1 §72; B4.5.1).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {p q : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- The record `y` of the place `k` of `q` is that of the role `iq[k]`, whose record is `z`: an owner that is not in `q` is external. -/
def Pat.cedesSite (p q : Pat) (iq : List Nat) (k : Nat) (y z : Place) : Prop := (Stem q.solo q.P (iq.getD · 0) y z ∧ (∀ t ∈ y.parent, t < k) ∧ match y.owner with
    | .place t => t < q.P.length ∧ z.owner = .place (iq.getD t 0)
    | .frame n => n ≠ 1 ∧ (∀ t < q.P.length, z.owner ≠ .place (iq.getD t 0)) ∧ p.s.Usable (iq.getD k 0)) ∧ q.s.dead k = p.s.dead (iq.getD k 0) ∧ q.s.I k = p.s.I (iq.getD k 0)

instance (p q : Pat) (iq : List Nat) (k : Nat) (y z : Place) : Decidable (p.cedesSite q iq k y z) := by
  unfold Pat.cedesSite
  refine @instDecidableAnd _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)) _
  split <;> infer_instance

/-- The places of `q` are whole storages of `p`, and the other places of `p` are not owned by them. -/
def Pat.cedesSites (p q : Pat) (iq : List Nat) : Prop := (∀ k < q.P.length, iq.getD k 0 < p.P.length ∧ ∀ k' < q.P.length, (iq.getD k 0 = iq.getD k' 0 → k = k') ∧ (parentOf q.P k ≠ none → parentOf q.P k = parentOf q.P k' → k < k' → iq.getD k 0 < iq.getD k' 0)) ∧
  (∀ k < q.P.length, ∀ y ∈ q.P[k]?, ∀ z ∈ p.P[iq.getD k 0]?, p.cedesSite q iq k y z) ∧ (∀ r < p.P.length, ∀ k < q.P.length, parentOf p.P r = some (iq.getD k 0) → ∃ k' < q.P.length, r = iq.getD k' 0) ∧
  ∀ r < p.P.length, (∀ k < q.P.length, r ≠ iq.getD k 0) → ∀ y ∈ p.P[r]?, ∀ k < q.P.length, y.owner ≠ .place (iq.getD k 0)

set_option synthInstance.maxSize 1000 in
instance (p q : Pat) (iq : List Nat) : Decidable (p.cedesSites q iq) := by unfold Pat.cedesSites; infer_instance

/-- The record `y` of the authority `j` of `q` is that of the role `ia[j]`, whose record is `z`: the callee holds what is yielded, and nothing else that the caller holds; what another context holds stays there. -/
def Pat.cedesRow (q : Pat) (ys ia iq : List Nat) (j : Nat) (y z : Authority) : Prop := z.active = y.active ∧ (∀ t ∈ y.origin, t < j) ∧ (∀ k ∈ z.footprint, ∃ t ∈ y.footprint, t < q.P.length ∧ iq.getD t 0 = k) ∧ (∀ t ∈ y.footprint, t < q.P.length → iq.getD t 0 ∈ z.footprint) ∧
  z.mode = y.mode ∧ (y.active = true → z.origin = y.origin.map (ia.getD · 0)) ∧ match y.holder with
    | .place t => t < q.P.length ∧ (y.active = true → z.holder = .place (iq.getD t 0) ∧ ia.getD j 0 ∉ ys)
    | .frame n => y.active = true → (n = 1 ∧ ia.getD j 0 ∈ ys) ∨ (n ≠ 1 ∧ q.solo = false) ∧ z.holder = .frame n ∧ ia.getD j 0 ∉ ys

instance (q : Pat) (ys ia iq : List Nat) (j : Nat) (y z : Authority) : Decidable (q.cedesRow ys ia iq j y z) := by
  unfold Pat.cedesRow
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)))))
  split <;> infer_instance

/-- An active role that is not given derives from none that is, and is held neither by the callee nor by a place that is given. -/
def Pat.cedesNot (q : Pat) (ys ia iq : List Nat) (i : Nat) (y : Authority) : Prop := (∀ t ∈ y.origin, ∀ j < q.A.length, q.ext ≤ j → t ≠ ia.getD j 0) ∧ i ∉ ys ∧ ∀ k < q.P.length, y.holder ≠ .place (iq.getD k 0)

instance (q : Pat) (ys ia iq : List Nat) (i : Nat) (y : Authority) : Decidable (q.cedesNot ys ia iq i y) := by unfold Pat.cedesNot; infer_instance

def Pat.cedesRows (p q : Pat) (ys ia iq : List Nat) : Prop := (∀ j < q.ext, j < q.A.length ∧ (ia.getD j 0 < p.ext ∨ p.s.Active (ia.getD j 0))) ∧
  (∀ j < q.A.length, q.ext ≤ j → p.ext ≤ ia.getD j 0 ∧ ∀ y ∈ q.A[j]?, ∀ z ∈ p.A[ia.getD j 0]?, q.cedesRow ys ia iq j y z) ∧ (∀ j < q.ext, q.s.org j = none) ∧
  (∀ i < p.A.length, p.ext ≤ i → (∀ j < q.A.length, q.ext ≤ j → i ≠ ia.getD j 0) → ∀ y ∈ p.A[i]?, y.active = true → q.cedesNot ys ia iq i y) ∧ ∀ i ∈ ys, p.Inner i

set_option synthInstance.maxSize 1000 in
instance (p q : Pat) (ys ia iq : List Nat) : Decidable (p.cedesRows q ys ia iq) := by unfold Pat.cedesRows; infer_instance

/-- The anchors of the places that are given are given, and no other place of the site depends on what is given. -/
def Pat.cedesDeps (p q : Pat) (ia iq : List Nat) : Prop := (∀ k < q.P.length, (∀ x ∈ p.s.D (iq.getD k 0), ∃ j ∈ q.s.D k, ia.getD j 0 = x) ∧ ∀ j ∈ q.s.D k, j < q.A.length ∧ ia.getD j 0 ∈ p.s.D (iq.getD k 0)) ∧
  ∀ r < p.P.length, (∀ k < q.P.length, r ≠ iq.getD k 0) → ∀ x ∈ p.s.D r, ∀ j < q.A.length, q.ext ≤ j → x ≠ ia.getD j 0

set_option synthInstance.maxSize 1000 in
instance (p q : Pat) (ia iq : List Nat) : Decidable (p.cedesDeps q ia iq) := by unfold Pat.cedesDeps; infer_instance

/-- With other contexts: what one of them holds stays a yielded role, and no external role descends from what is given. -/
def Pat.cedesFree (p q : Pat) (ia : List Nat) : Prop := (q.solo = true → p.solo = true) ∧ (q.solo = false → (∀ j < q.A.length, q.ext ≤ j → ¬ p.Lent (ia.getD j 0) ∨ q.Lent j) ∧ ∀ o < q.ext, ∀ j < q.A.length, q.ext ≤ j → ia.getD j 0 ∉ p.s.ancs (ia.getD o 0))

instance (p q : Pat) (ia : List Nat) : Decidable (p.cedesFree q ia) := by unfold Pat.cedesFree; infer_instance

/-- **The pattern `q` is the part of `p` that the site gives with the authorities `ys`.** -/
def Pat.cedes (p q : Pat) (ys ia iq : List Nat) : Prop := p.cedesFree q ia ∧ p.chosen q ia ∧ p.cedesSites q iq ∧ p.cedesRows q ys ia iq ∧ p.cedesDeps q ia iq

instance (p q : Pat) (ys ia iq : List Nat) : Decidable (p.cedes q ys ia iq) := by unfold Pat.cedes; infer_instance

/-- **The callee sees its pattern** (S1 §72; B4.3; B4.5.1): the state after an O6 that yields these authorities, without any private place, contains it. -/
theorem Here.cede (h : Here p α π st c) {ys ia iq : List Nat} (hp : p.cedes q ys ia iq) : Fit q (fun j => α (ia.getD j 0)) (fun k => π (iq.getD k 0)) (entry st.S c (ys.map α)) c := by
  obtain ⟨⟨hs₁, hs₂⟩, h₁, ⟨s₁, s₂, s₃, s₄⟩, ⟨r₁, r₂, r₃, r₄, r₅⟩, d₁, d₂⟩ := hp
  have hk := h.kernel
  have hf := h.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨B, hB⟩ := running_stack hk h.live
  have free : ∀ {j}, q.Inner j → p.Lent (ia.getD j 0) → q.Lent j := fun {j} hj hl => by
    cases hs : q.solo with
    | true => exact absurd hl (Pat.unlent (hs₁ hs) _)
    | false => exact ((hs₂ hs).1 j hj.2 hj.1).resolve_left fun h => h hl
  have hc : st.S.stk c ≠ [] := by rw [hB]; nofun
  have hP : (entry st.S c (ys.map α)).P = st.S.P := List.append_nil _
  have hlA : (entry st.S c (ys.map α)).A.length = st.S.A.length := by show (mapI _ 0 st.S.A ++ []).length = _; simp [length_mapI]
  have hA : ∀ {b : Nat}, b < st.S.A.length → (entry st.S c (ys.map α)).A[b]? = (st.S.A[b]?).map fun y => if b ∈ ys.map α then { y with holder := .frame st.S.nF } else y := fun hb => entered_get hb
  have hC : ∀ l < st.S.P.length, (entry st.S c (ys.map α)).I l = st.S.I l ∧ (entry st.S c (ys.map α)).D l = st.S.D l ∧ (entry st.S c (ys.map α)).dead l = st.S.dead l := fun l hl =>
    ⟨ite_eq_right (show ¬ st.S.P.length ≤ l by omega), ite_eq_right (show ¬ st.S.P.length ≤ l by omega), ite_eq_right (show ¬ st.S.P.length ≤ l by omega)⟩
  have etop : ((entry st.S c (ys.map α)).view c).top = st.S.nF := entered_top hc
  have hys : ∀ {i}, i < p.A.length → (α i ∈ ys.map α ↔ i ∈ ys) := fun {i} hi => by
    rw [List.mem_map]
    exact ⟨fun ⟨j, hj, e⟩ => hf.injA j (r₅ j hj).2 i hi e ▸ hj, fun hj => ⟨i, hj, rfl⟩⟩
  have hiq : ∀ {k}, k < q.P.length → iq.getD k 0 < p.P.length := fun hk => (s₁ _ hk).1
  have hlS : ∀ {k}, k < q.P.length → π (iq.getD k 0) < st.S.P.length := fun hk => hf.lenP _ (hiq hk)
  have site : ∀ {k}, k < q.P.length → ∃ y z, q.P[k]? = some y ∧ p.P[iq.getD k 0]? = some z ∧ p.cedesSite q iq k y z := fun {k} hk =>
    ⟨_, _, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hiq hk), s₂ k hk _ (List.getElem?_eq_getElem hk) _ (List.getElem?_eq_getElem (hiq hk))⟩
  have par : ∀ {k t}, parentOf q.P k = some t → parentOf p.P (iq.getD k 0) = some (iq.getD t 0) := fun e => by
    obtain ⟨y, z, e₁, e₂, ⟨e₃, -⟩, -⟩ := site (parent_in e)
    unfold parentOf at e ⊢
    rw [e₁] at e; rw [e₂]
    exact e₃.parent e
  have hinj : ∀ {k k'}, k < q.P.length → k' < q.P.length → iq.getD k 0 = iq.getD k' 0 → k = k' := fun hk hk' e => ((s₁ _ hk).2 _ hk').1 e
  have hqdown : ∀ k t, parentOf q.P k = some t → t < k := fun k t e => by
    obtain ⟨y, z, e₁, -, ⟨-, e₃, -⟩, -⟩ := site (parent_in e)
    refine e₃ t ?_
    unfold parentOf at e; rw [e₁] at e; exact e
  have stem : ∀ {k y z zS}, k < q.P.length → q.P[k]? = some y → p.P[iq.getD k 0]? = some z → Stem p.solo p.P π z zS → Stem q.solo q.P (fun k => π (iq.getD k 0)) y zS := fun {k y z zS} hk e₁ e₂ h => by
    obtain ⟨y', z', e₁', e₂', ⟨e₃, -, e₅⟩, -⟩ := site hk
    cases e₁.symm.trans e₁'; cases e₂.symm.trans e₂'
    rcases e₃ with e₃ | ⟨e₀, e₃, e₄⟩
    · rcases h with h | ⟨h₀, ⟨h₁, n, h₂, h₃⟩, h₄⟩
      · refine .inl ?_
        rw [h, e₃, Option.map_map]; rfl
      · refine .inr ⟨Bool.eq_false_iff.2 fun e => (by rw [hs₁ e] at h₀; cases h₀), ⟨Option.map_eq_none_iff.1 (e₃.symm.trans h₁), ?_⟩, fun k' hk' => h₄ _ (hiq hk')⟩
        cases ho : y.owner with
        | frame m => rw [ho] at e₅; exact ⟨m, rfl, e₅.1⟩
        | place t => rw [ho, h₂] at e₅; cases e₅.2
    · refine .inr ⟨e₀, e₃, fun k' hk' e => ?_⟩
      rcases h with h | ⟨-, -, h⟩
      · rw [h] at e
        obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
        have htl : t < p.P.length := Nat.lt_trans (hf.down.2 _ t (by unfold parentOf; rw [e₂]; exact ht)) (hiq hk)
        exact e₄ k' hk' (by rw [ht, hf.injP t htl _ (hiq hk') e])
      · exact h _ (hiq hk') e
  -- a place outside, or a role that is not given
  have outer : ∀ {r : Nat} {z : Place}, st.S.P[r]? = some z → (∀ k < q.P.length, r ≠ π (iq.getD k 0)) → ∀ k < q.P.length, z.owner ≠ .place (π (iq.getD k 0)) := fun {r z} hz hn k hk₀ e => by
    by_cases hin : ∃ t < p.P.length, r = π t
    · obtain ⟨t, ht, rfl⟩ := hin
      obtain ⟨z', hz', -, hi, -, hx⟩ := hf.spot t _ (List.getElem?_eq_getElem ht)
      cases hz.symm.trans hz'
      cases ho : (p.P[t]).owner with
      | frame n =>
        rw [ho, e] at hi
        by_cases hn1 : n = 1
        · subst hn1; cases (show Holder.place _ = .frame _ from hi)
        · exact (hx ⟨n, ho, hn1⟩).2.2 _ (hiq hk₀) e
      | place t' =>
        rw [ho, e] at hi
        have e' : π (iq.getD k 0) = π t' := by simpa [Image] using hi
        have := hf.injP _ (hiq hk₀) t' (hf.owners t t' _ (List.getElem?_eq_getElem ht) ho) e'
        exact s₄ t ht (fun k' hk' e'' => hn k' hk' (by rw [e''])) _ (List.getElem?_eq_getElem ht) k hk₀ (by rw [this]; exact ho)
    · exact (hf.apart r z hz fun t ht e => hin ⟨t, ht, e⟩).2.1 _ (hiq hk₀) e
  exact {
    base := fun hb o ho j hj hm => by
      have hin : p.Inner (ia.getD j 0) := ⟨(r₂ j hj.2 hj.1).1, (h₁ j hj.2).1⟩
      obtain ⟨g₁, g₂⟩ := r₁ o ho
      have hio := (h₁ o g₁).1
      have hm : α (ia.getD j 0) ∈ st.S.flat.ancs (α (ia.getD o 0)) := by
        have e : (entry st.S c (ys.map α)).flat.ancs (α (ia.getD o 0)) = _ := ancs_prefix (t := st.S.flat) (t' := (entry st.S c (ys.map α)).flat) (fun i hi => by
          unfold S3.org
          rw [show (entry st.S c (ys.map α)).flat.A[i]? = _ from hA hi]
          show ((st.S.A[i]?).map _).bind _ = (st.S.A[i]?).bind _
          cases st.S.A[i]? with
          | none => rfl
          | some y => simp only [Option.map_some, Option.bind_some]; split <;> rfl) (hf.lenA _ hio)
        rw [e] at hm; exact hm
      by_cases he : ia.getD o 0 < p.ext
      · exact hf.ext_chain hk he hin hm
      · obtain ⟨y, hy, ya⟩ := g₂.resolve_left he
        exact (hs₂ hb).2 o ho j hj.2 hj.1 ((hf.ancs hk _ _ (Nat.lt_succ_self _) (Nat.le_of_not_lt he) y hy ya _ hin).1 hm)
    down := ⟨fun j x hx => by
        have hj : j < q.A.length := by unfold S3.org at hx; obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hx; exact lt_of_getElem? hy
        by_cases hx' : j < q.ext
        · rw [r₃ j hx'] at hx; cases hx
        · obtain ⟨-, g₂⟩ := r₂ j hj (Nat.le_of_not_lt hx')
          refine (g₂ _ (List.getElem?_eq_getElem hj) _ (List.getElem?_eq_getElem (h₁ j hj).1)).2.1 x ?_
          unfold S3.org at hx; rw [show q.s.A[j]? = some q.A[j] from List.getElem?_eq_getElem hj] at hx; exact hx, hqdown⟩
    lenA := fun j hj => by rw [hlA]; exact hf.lenA _ (h₁ j hj).1
    injA := fun j hj j' hj' e => (h₁ j hj).2 j' hj' (hf.injA _ (h₁ j hj).1 _ (h₁ j' hj').1 e)
    lenP := fun k hk₀ => by rw [hP]; exact hlS hk₀
    injP := fun k hk₀ k' hk' e => hinj hk₀ hk' (hf.injP _ (hiq hk₀) _ (hiq hk') e)
    extern := fun j hj => by
      obtain ⟨g₁, g₂⟩ := r₁ j hj
      refine ⟨g₁, entered_active ?_⟩
      by_cases hx : ia.getD j 0 < p.ext
      · exact (hf.extern _ hx).2
      · obtain ⟨y, hy, ya⟩ := g₂.resolve_left hx
        obtain ⟨z, hz, hza, -⟩ := hf.row _ y (Nat.le_of_not_lt hx) hy
        exact ⟨z, hz, hza.trans ya⟩
    row := fun j y hj hy => by
      have hjl := lt_of_getElem? hy
      obtain ⟨g₁, g₂⟩ := r₂ j hjl hj
      have hil := (h₁ j hjl).1
      obtain ⟨z, hz⟩ : ∃ z, p.A[ia.getD j 0]? = some z := ⟨_, List.getElem?_eq_getElem hil⟩
      obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇⟩ := g₂ y hy z hz
      obtain ⟨zS, hzS, hza, hrow⟩ := hf.row _ z g₁ hz
      refine ⟨_, by rw [hA (hf.lenA _ hil), hzS]; rfl, by split <;> exact hza.trans m₁, fun ya => ?_⟩
      obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hrow (m₁.trans ya)
      have hfp : ∀ l, l ∈ zS.footprint ↔ ∃ k ∈ y.footprint, k < q.P.length ∧ π (iq.getD k 0) = l := fun l => (k₆ l).trans
        ⟨fun ⟨k, a₁, _, a₃⟩ => (let ⟨t, b₁, b₂, b₃⟩ := m₃ k a₁; ⟨t, b₁, b₂, by rw [b₃]; exact a₃⟩), fun ⟨k, a₁, a₂, a₃⟩ => ⟨_, m₄ k a₁ a₂, hiq a₂, a₃⟩⟩
      have horg : zS.origin = y.origin.map fun j => α (ia.getD j 0) := by rw [k₂, m₆ ya, Option.map_map]; rfl
      have hol : ∀ t, y.origin = some t → t < q.A.length := fun t e => Nat.lt_trans (m₂ t e) hjl
      cases hh : y.holder with
      | frame n =>
        rw [hh] at m₇
        rcases m₇ ya with ⟨rfl, hm⟩ | ⟨⟨hn, hqs⟩, e₁, hm⟩
        · dsimp only
          rw [ite_eq_left ((hys hil).2 hm)]
          exact ⟨k₁.trans m₅, horg, fun n e => .inl (by cases e; rfl), by rw [etop]; rfl, hol, hfp⟩
        · dsimp only
          rw [ite_eq_right fun e => hm ((hys hil).1 e)]
          obtain ⟨-, f, hf₁⟩ := (k₃ n e₁).resolve_left hn
          refine ⟨k₁.trans m₅, horg, fun _ _ => .inr ⟨hqs, f, hf₁⟩, ?_, hol, hfp⟩
          rw [etop]
          simp only [Image, hn, ite_false]
          intro e
          have hl := hw.holders _ zS hzS (hza.trans (m₁.trans ya))
          rw [e] at hl; exact Nat.lt_irrefl _ (hw.frames.2.2 _ hl)
      | place t =>
        rw [hh] at m₇
        obtain ⟨ht, hm⟩ := m₇
        obtain ⟨e₁, e₂⟩ := hm ya
        dsimp only
        rw [ite_eq_right fun e => e₂ ((hys hil).1 e)]
        rw [e₁] at k₄
        exact ⟨k₁.trans m₅, horg, nofun, k₄, hol, hfp⟩
    spot := fun k r hr => by
      have hk₀ := lt_of_getElem? hr
      obtain ⟨y, z, e₁, e₂, ⟨e₃, e₄, e₅⟩, e₆, -⟩ := site hk₀
      cases e₁.symm.trans hr
      obtain ⟨zS, g₁, g₂, g₃, g₄, g₅⟩ := hf.spot _ _ e₂
      refine ⟨zS, by rw [hP]; exact g₁, stem hk₀ e₁ e₂ g₂, ?_, by rw [(hC _ (hlS hk₀)).2.2, g₄, e₆], ?_⟩
      · rw [etop]
        cases ho : r.owner with
        | frame n =>
          rw [ho] at e₅
          obtain ⟨hn, -⟩ := e₅
          simp only [Image, hn, ite_false]
          exact fun e => Nat.lt_irrefl _ (hw.owners.1 _ zS _ g₁ e)
        | place t =>
          rw [ho] at e₅
          obtain ⟨-, e₅⟩ := e₅
          rw [e₅] at g₃; exact g₃
      · rintro ⟨n, ho, hn⟩
        rw [ho] at e₅
        obtain ⟨-, n₁, n₂⟩ := e₅
        have hu := hf.usable h.live n₂
        refine ⟨(entry_usable hk hc).2 hu, fun e => ?_, fun k' hk' e => ?_⟩
        · rw [etop] at e
          have e := (FrameOf.congr (s := st.S.flat) (s' := (entry st.S c (ys.map α)).flat) hP).1 (pframe_iff.1 e)
          obtain ⟨g', m₁, m₂⟩ := hu.frameOf
          rw [← e.det m₁] at m₂
          exact Nat.lt_irrefl _ (hw.frames.2.2 _ m₂)
        · cases ho' : z.owner with
          | frame n' =>
            by_cases hn' : n' = 1
            · rw [ho', e] at g₃; subst hn'; cases (show Holder.place _ = .frame _ from g₃)
            · exact (g₅ ⟨n', ho', hn'⟩).2.2 _ (hiq hk') e
          | place t =>
            rw [ho', e] at g₃
            have e' : π (iq.getD k' 0) = π t := by simpa [Image] using g₃
            have := hf.injP _ (hiq hk') t (hf.owners _ t _ e₂ ho') e'
            exact n₁ k' hk' (by rw [this]; exact ho')
    owners := fun k t r hr ho => by
      obtain ⟨y, z, e₁, -, ⟨-, -, e₅⟩, -⟩ := site (lt_of_getElem? hr)
      cases e₁.symm.trans hr
      rw [ho] at e₅; exact e₅.1
    holders := fun j k y hj hy hh => by
      have hjl := lt_of_getElem? hy
      obtain ⟨g₁, g₂⟩ := r₂ j hjl hj
      have := (g₂ y hy _ (List.getElem?_eq_getElem (h₁ j hjl).1)).2.2.2.2.2.2
      rw [hh] at this; exact this.1
    kids := fun r k hk₀ e => by
      rw [hP] at e
      obtain ⟨t, ht, rfl⟩ := hf.kids r _ (hiq hk₀) e
      obtain ⟨k', hk', rfl⟩ := s₃ t ht k hk₀ ((hf.sites.parent_iff ht (hiq hk₀)).1 e)
      exact ⟨k', hk', rfl⟩
    order := fun a b t e e' hab => by
      have ha := parent_in e
      have hb := parent_in e'
      exact hf.order _ _ (iq.getD t 0) (par e) (par e') (((s₁ a ha).2 b hb).2 (by rw [e]; nofun) (e.trans e'.symm) hab)
    init := fun k hk₀ hl => by
      obtain ⟨y, z, -, -, -, -, e₇⟩ := site hk₀
      rw [(hC _ (hlS hk₀)).1, e₇]
      refine hf.init _ (hiq hk₀) fun r hr e => ?_
      obtain ⟨k', hk', rfl⟩ := s₃ r hr k hk₀ e
      refine hl k' hk' ?_
      obtain ⟨y, z, e₁, e₂, ⟨e₃, -⟩, -⟩ := site hk'
      have e : z.parent = some (iq.getD k 0) := by unfold parentOf at e; rw [e₂] at e; exact e
      rcases e₃ with e₃ | ⟨-, -, e₃⟩
      · obtain ⟨t, ht, e'⟩ := Option.map_eq_some_iff.1 (e₃.symm.trans e)
        have ht : parentOf q.P k' = some t := by unfold parentOf; rw [e₁]; exact ht
        exact hinj (Nat.lt_trans (hqdown _ _ ht) hk') hk₀ e' ▸ ht
      · exact absurd e (e₃ k hk₀)
    deps := fun k hk₀ => by
      obtain ⟨g₁, g₂⟩ := d₁ k hk₀
      refine ⟨fun x => ?_, fun j hj => (g₂ j hj).1⟩
      rw [(hC _ (hlS hk₀)).2.1, (hf.deps _ (hiq hk₀)).1]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨j, hj, rfl⟩ := g₁ i hi
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (g₂ j hj).2, rfl⟩
    pins := fun k hk₀ => hf.pins _ (hiq hk₀)
    shut := fun b y' hy' ya' ho => by
      have hb : b < st.S.A.length := by rw [← hlA]; exact lt_of_getElem? hy'
      rw [hA hb] at hy'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
      have ya : y.active = true := by split at ya' <;> exact ya'
      have key : (∀ t, y.origin = some t → ∀ j, q.Inner j → t = α (ia.getD j 0) → q.Lent j) ∧ b ∉ ys.map α ∧ ∀ k < q.P.length, y.holder ≠ .place (π (iq.getD k 0)) := by
        rcases inside_or p α b with ⟨i, hi, rfl⟩ | hout
        · obtain ⟨x, hx⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
          obtain ⟨z, hz, hza, hrow⟩ := hf.row i x hi.1 hx
          cases hy.symm.trans hz
          have xa := hza.symm.trans ya
          obtain ⟨k₁, k₂, k₃, k₄, k₅, -⟩ := hrow xa
          obtain ⟨n₁, n₂, n₃⟩ := r₄ i hi.2 hi.1 (fun j hj hj' e => ho j ⟨hj', hj⟩ (by rw [e])) x hx xa
          refine ⟨fun t ht j hj e => ?_, fun e => n₂ ((hys hi.2).1 e), fun k hk₀ e => ?_⟩
          · rw [k₂] at ht
            obtain ⟨t', ht', e'⟩ := Option.map_eq_some_iff.1 ht
            exact absurd (hf.injA t' (k₅ t' ht') _ (h₁ j hj.2).1 (e'.trans e)) (n₁ t' ht' j hj.2 hj.1)
          · exact n₃ k hk₀ ((image_place k₄ hf (hiq hk₀) (fun r e => hf.holders i r x hi.1 hx e) k₃).1 e)
        · obtain ⟨n₁, n₂, n₃⟩ := hf.shut b y hy ya hout
          refine ⟨fun t ht j hj e => free hj (n₁ t ht _ ⟨(r₂ j hj.2 hj.1).1, (h₁ j hj.2).1⟩ e), fun e => ?_, fun k hk₀ => n₃ _ (hiq hk₀)⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 e
          exact hout i (r₅ i hi) rfl
      obtain ⟨n₁, n₂, n₃⟩ := key
      rw [ite_eq_right n₂, etop]
      refine ⟨n₁, fun e => ?_, n₃⟩
      have hl := hw.holders b y hy ya
      rw [e] at hl; exact Nat.lt_irrefl _ (hw.frames.2.2 _ hl)
    apart := fun r z hz hn => by
      have hz : st.S.P[r]? = some z := by rw [← hP]; exact hz
      have hr := lt_of_getElem? hz
      refine ⟨fun e => by rw [etop] at e; exact Nat.lt_irrefl _ (hw.owners.1 r z _ hz e), outer hz hn, fun x hx j hj e => ?_⟩
      rw [(hC r hr).2.1] at hx
      have hin' : p.Inner (ia.getD j 0) := ⟨(r₂ j hj.2 hj.1).1, (h₁ j hj.2).1⟩
      by_cases hin : ∃ t < p.P.length, r = π t
      · obtain ⟨t, ht, rfl⟩ := hin
        obtain ⟨a₁, a₂⟩ := hf.deps t ht
        obtain ⟨i, hi, e'⟩ := (a₁ x).1 hx
        exact (d₂ t ht (fun k hk₀ e'' => hn k hk₀ (by rw [e''])) i hi j hj.2 hj.1 (hf.injA i (a₂ i hi) _ hin'.2 (e'.trans e))).elim
      · exact free hj ((hf.apart r z hz fun t ht e => hin ⟨t, ht, e⟩).2.2 x hx _ hin' e) }

end

end Ern.Corpus.ControlFlow.Roles
