import Ern.ControlFlow.Growth

/-!
# The numbers of a window without some of its steps (B1.5; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5: each identity is the next one of its sort. Where some steps of a window are left out, an identity that another step creates has a smaller number. `renumber` gives the correspondence for one sort: it is the identity on what existed before the window, and it translates the block of each step.
-/

namespace Ern.ControlFlow

theorem grows_le {f : Nat → Nat} (hf : ∀ k, f k ≤ f (k + 1)) {i j : Nat} (h : i ≤ j) : f i ≤ f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (hf _)

/-- **The correspondence of the numbers of one sort** (B1.5): `f k` identities exist before the step `k`; `g k` of them remain if only the steps `K` are kept from `i` on; `r` is the new number of an identity. -/
theorem renumber {f : Nat → Nat} (hf : ∀ k, f k ≤ f (k + 1)) (K : Nat → Prop) (i : Nat) : ∀ m : Nat, ∃ r g : Nat → Nat, g i = f i ∧ (∀ k, i ≤ k → k < i + m → (K k → g (k + 1) = g k + (f (k + 1) - f k)) ∧ (¬ K k → g (k + 1) = g k)) ∧
    (∀ a, a < f i → r a = a) ∧ ∀ k, i ≤ k → k < i + m → ∀ j, f k + j < f (k + 1) → r (f k + j) = g k + j
  | 0 => ⟨id, f, rfl, fun _ _ _ => by omega, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | m + 1 => by
    obtain ⟨r, g, h₁, h₂, h₃, h₄⟩ := renumber hf K i m
    obtain ⟨x, hx, hx'⟩ : ∃ x, (K (i + m) → x = g (i + m) + (f (i + m + 1) - f (i + m))) ∧ (¬ K (i + m) → x = g (i + m)) := by
      by_cases hK : K (i + m)
      · exact ⟨_, fun _ => rfl, fun h => absurd hK h⟩
      · exact ⟨_, fun h => absurd h hK, fun _ => rfl⟩
    refine ⟨fun a => if f (i + m) ≤ a ∧ a < f (i + m + 1) then g (i + m) + (a - f (i + m)) else r a, fun k => if k = i + m + 1 then x else g k, ?_, fun k hik hk => ?_, fun a ha => ?_, fun k hik hk j hj => ?_⟩
    · simp only; rw [ite_eq_right (by omega)]; exact h₁
    · simp only
      rw [ite_eq_right (show ¬ k = i + m + 1 by omega)]
      by_cases e : k = i + m
      · subst e; rw [ite_eq_left rfl]; exact ⟨hx, hx'⟩
      · rw [ite_eq_right (by omega)]; exact h₂ k hik (by omega)
    · have := grows_le hf (show i ≤ i + m by omega)
      simp only; rw [ite_eq_right (by omega)]; exact h₃ a ha
    · simp only
      rw [ite_eq_right (show ¬ k = i + m + 1 by omega)]
      by_cases e : k = i + m
      · subst e; rw [ite_eq_left ⟨Nat.le_add_right .., hj⟩]; omega
      · have := grows_le hf (show k + 1 ≤ i + m by omega)
        rw [ite_eq_right (by omega)]; exact h₄ k hik (by omega) j hj

end Ern.ControlFlow
