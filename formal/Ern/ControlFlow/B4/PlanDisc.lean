import Ern.ControlFlow.B4.PlanFacts

/-!
# B4 — the Boolean decision of the result-authority discipline

Level 2 of block B4 (control flow design text, B4.6): `resultDiscB` decides `ResultDisc` soundly.
Plan-level: no kernel step, no precondition and no judgment of B3 is in the dependency closure.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

/-- **`resultDiscB` is sound for `ResultDisc`** (B4.6). -/
theorem resultDiscB_sound {r D : Nat} {dfp : List Nat} {deliver : Bool} {seg : List (PStep Nat)}
    (h : resultDiscB r D dfp deliver seg = true) : ResultDisc r D dfp deliver seg := by
  unfold resultDiscB at h
  unfold ResultDisc
  cases deliver with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h ⊢
    exact h
  | true =>
    simp only [↓reduceIte] at h ⊢
    split at h
    · rename_i x d w hl
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at h
      obtain ⟨⟨rfl, hpre⟩, hw⟩ := h
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      refine ⟨ys, x, w, rfl, fun s hs => hpre s (by simpa using hs), hw⟩
    · cases h

end Ern.ControlFlow.B4
