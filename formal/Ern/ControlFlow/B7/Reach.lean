import Ern.ConcurrencyModel.LocalLoss

/-!
# B7 — the structural reach of a context on a state, and the coverage of `cap` (B7.3 « R2 »)

The structural projection of B7.3 « R2 », read on a state of the base machine: from the active
authorities held by the frames of a context, closed under the holders (S1 §42, §43; C43), ignoring
modes, effective modes, suspensions and the `guarded` exclusion. It is the state-side counterpart
of `r2` (`Ern.ControlFlow.B7.Plan`), against which `cap` is compared.

* `Reached`, `reachR`, `reached_iff`: the reach as an inductive predicate and its decision by the
  iteration of a bounded monotone rule.
* `reached_of_capAttr`, `cap_covered` (B7.3 « R2 », couverture): every authority attributable to the
  context in some mode is reached, and every leaf on which its capability is present is in the
  footprint of a reached authority.
* `capAttr_empty_holder` (B7.3 « R2 », footprints vides): an authority held by a place with an empty
  footprint is attributable as soon as one authority is, with no leaf at all; the approximation
  « at least one leaf of the holder » alone does not cover it, hence the separate case of `Reached`.

Not established here: the fidelity of the plan-side projection `r2` to this reach.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- **The structural reach of `c`** (B7.3 « R2 »; S1 §42, §43; C43): an active authority held by a
frame of the stack of `c`; or an active authority held by a place `p` whose footprint is empty or
shares a leaf with the footprint of a reached authority (the approximation by at least one leaf of
the holder). Modes, effective modes, suspensions and `guarded` are ignored. -/
inductive Reached (s : SC) (c : Nat) : Nat → Prop where
  | base {a f : Nat} {y : Authority} : s.A[a]? = some y → y.active = true → y.holder = .frame f →
      f ∈ s.stk c → Reached s c a
  | held {a p b : Nat} {y : Authority} : s.A[a]? = some y → y.active = true →
      y.holder = .place p → Reached s c b →
      (footprint s.P p = [] ∨ ∃ l ∈ footprint s.P p, l ∈ s.flat.afp b) → Reached s c a

/-- One step of `Reached` on a Boolean premise. -/
def reachR (s : SC) (c : Nat) (E : Nat → Bool) (a : Nat) : Bool :=
  match s.A[a]? with
  | some y => y.active && match y.holder with
    | .frame f => decide (f ∈ s.stk c)
    | .place p => (List.range s.A.length).any fun b =>
        decide (footprint s.P p = [] ∨ ∃ l ∈ footprint s.P p, l ∈ s.flat.afp b) && E b
  | none => false

/-- `reachR` is a bounded monotone rule. -/
theorem reachR_rule (s : SC) (c : Nat) : KRule s.A.length (reachR s c) where
  mono p q hpq a h := by
    unfold reachR at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · simpa using h2
      · simp only [Bool.and_eq_true, List.any_eq_true] at h2 ⊢
        obtain ⟨b, hb, hc, he⟩ := h2
        exact ⟨b, hb, hc, hpq b he⟩
    · exact h
  bound p a h := by
    unfold reachR at h
    split at h
    · exact lt_of_getElem? ‹_›
    · cases h
  loc p q hpq a := by
    unfold reachR; split
    · congr 1; split
      · rfl
      · exact any_congr' fun b hb => by rw [hpq b (List.mem_range.1 hb)]
    · rfl

/-- Soundness of the iteration. -/
theorem reached_of_kiter (s : SC) (c : Nat) :
    ∀ k a, kiter (reachR s c) k a = true → Reached s c a
  | 0, _, h => by simp [kiter] at h
  | k + 1, a, h => by
    simp only [kiter, reachR] at h
    split at h
    · rename_i y hy
      simp only [Bool.and_eq_true] at h
      obtain ⟨ha, h⟩ := h
      split at h
      · rename_i f hf; exact .base hy ha hf (by simpa using h)
      · rename_i p hp
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨b, -, hc, hb⟩ := h
        exact .held hy ha hp (reached_of_kiter s c k b hb) hc
    · cases h

/-- `Reached` is computed by `|A| + 1` steps of `reachR`. -/
theorem reached_iff {s : SC} {c a : Nat} :
    Reached s c a ↔ kiter (reachR s c) (s.A.length + 1) a = true := by
  refine ⟨fun h => ?_, reached_of_kiter s c _ a⟩
  induction h with
  | base hy ha hf hin =>
    simp only [kiter, reachR, hy, ha, hf, Bool.true_and, decide_eq_true_eq]; exact hin
  | held hy ha hp _ hc ih =>
    rw [← kiter_fix (reachR_rule s c)]
    have hb := kiter_bound (reachR_rule s c) _ _ ih
    simp only [kiter, reachR, hy, ha, hp, Bool.true_and, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨_, hb, hc, ih⟩

/-- Decidability of `Reached`. -/
instance (s : SC) (c a : Nat) : Decidable (Reached s c a) := decidable_of_iff _ reached_iff.symm

/-- The leaves of the structural reach of `c` (B7.3 « R2 »): the footprints of the reached
authorities. -/
def reachLeaves (s : SC) (c : Nat) : List Nat :=
  ((List.range s.A.length).filter fun a => decide (Reached s c a)).flatMap s.flat.afp

/-- A present effective mode lies on the footprint of the authority (S1 §43). -/
theorem afp_of_effective {s : SC} {b l : Nat} (h : effective s.flat b l ≠ none) :
    l ∈ s.flat.afp b := by
  obtain ⟨z, hz, -, hl, -⟩ := eff_present h
  simp only [S3.afp]
  have : s.flat.A[b]? = some z := hz
  rw [this]; exact hl

/-- **Every attributable authority is reached** (B7.3 « R2 », couverture; C43): an authority
attributable to `c` in some mode is in the structural reach of `c`. On a holder with a nonempty
footprint the approximation by one leaf suffices; a holder with an empty footprint is the separate
case of `Reached`. Fragment: every state, every registry. -/
theorem reached_of_capAttr {s : SC} {reg : SyncReg} {c a : Nat} {m : Mode}
    (h : CapAttr s reg c a m) : Reached s c a := by
  induction h with
  | base _ hy ha _ hf hin => exact .base hy ha hf hin
  | @held a p b m y _ hy ha _ hp _ hc ih =>
    refine .held hy ha hp ih ?_
    match hfp : footprint s.P p with
    | [] => exact .inl rfl
    | l :: _ =>
      have hl : l ∈ footprint s.P p := by rw [hfp]; exact List.mem_cons_self ..
      exact .inr ⟨l, by rw [← hfp]; exact hl, afp_of_effective (allows_present (hc l hl))⟩

/-- **Coverage of `cap` by the structural reach** (B7.3 « R2 », couverture; C43): every leaf on
which the capability of `c` is present is in the footprint of an authority of the structural reach
of `c`, hence in `reachLeaves`. Fragment: every state, every registry. -/
theorem cap_covered {s : SC} {reg : SyncReg} {c l : Nat} (h : cap s reg c l ≠ none) :
    ∃ a, Reached s c a ∧ l ∈ s.flat.afp a := by
  obtain ⟨m, x, -, hx, he⟩ := cap_present h
  exact ⟨x, reached_of_capAttr hx, afp_of_effective (allows_present he)⟩

/-- The leaf form of `cap_covered`. -/
theorem cap_in_reachLeaves {s : SC} {reg : SyncReg} {c l : Nat} (h : cap s reg c l ≠ none) :
    l ∈ reachLeaves s c := by
  obtain ⟨a, ha, hl⟩ := cap_covered h
  have hlt : a < s.A.length := by
    cases ha with
    | base hy => exact lt_of_getElem? hy
    | held hy => exact lt_of_getElem? hy
  exact List.mem_flatMap.2 ⟨a, List.mem_filter.2 ⟨List.mem_range.2 hlt, by simpa using ha⟩, hl⟩

/-- **A holder with an empty footprint** (B7.3 « R2 », footprints vides; C43, Spec 1 §43): an
active, unguarded authority held by a place with an empty footprint is attributable to `c` as soon
as some authority is, whatever the leaves: the condition on the leaves of the holder is vacuous. -/
theorem capAttr_empty_holder {s : SC} {reg : SyncReg} {c a p b : Nat} {m : Mode} {y : Authority}
    (hg : NotGuarded s reg a) (hy : s.A[a]? = some y) (ha : y.active = true) (hm : m.le y.mode)
    (hp : y.holder = .place p) (hfp : footprint s.P p = []) (hb : CapAttr s reg c b m) :
    CapAttr s reg c a m :=
  .held hg hy ha hm hp hb fun l hl => by rw [hfp] at hl; cases hl

end Ern.ControlFlow.B7
