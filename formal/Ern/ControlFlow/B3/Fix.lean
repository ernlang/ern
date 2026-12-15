import Ern.ControlFlow.B3.Flow

/-!
# B3 — iteration to a fixed point

Generic facts on `iterFix`, used for the least solutions of `Flow0` (B3.5.2) and of the backward
equations (B3.5.4). The design text is not normative; the frozen specifications prevail.

* `iterFix_le`: from a point below a post-fixed point of a monotone map, the iteration stays below
  it (B3.5.4, least solution).
* `iterFix_fixed`: under an invariant preserved by the map, along which every move strictly raises
  a bounded measure, enough rounds reach a fixed point (B3.5.4, finite domain).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-- **Iteration stays below every post-fixed point** (B3.5.4): for a monotone map and a transitive
relation, if `x ≤ y` and `f y ≤ y`, every iterate of `f` from `x` is below `y`. -/
theorem iterFix_le {α : Type} [DecidableEq α] (le : α → α → Prop) (f : α → α)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (mono : ∀ x y, le x y → le (f x) (f y)) (y : α) (hy : le (f y) y) :
    ∀ (k : Nat) (x : α), le x y → le (iterFix f k x) y
  | 0, _, h => h
  | k + 1, x, h => by
    unfold iterFix
    split
    · exact h
    · exact iterFix_le le f trans mono y hy k (f x) (trans _ _ _ (mono x y h) hy)

/-- **Enough rounds reach a fixed point** (B3.5.4): if an invariant `P` is preserved by `f`, and
under `P` every move of `f` strictly raises a measure bounded by `B`, then from a point of measure
`m` with `B < k + m` the iteration ends on a fixed point. -/
theorem iterFix_fixed {α : Type} [DecidableEq α] (f : α → α) (P : α → Prop) (μ : α → Nat)
    (B : Nat) (bound : ∀ x, P x → μ x ≤ B) (pres : ∀ x, P x → P (f x))
    (raise : ∀ x, P x → f x ≠ x → μ x < μ (f x)) :
    ∀ (k : Nat) (x : α), P x → B < k + μ x → f (iterFix f k x) = iterFix f k x
  | 0, x, hP, hk => absurd (bound x hP) (by omega)
  | k + 1, x, hP, hk => by
    unfold iterFix
    split
    · assumption
    · rename_i hne
      exact iterFix_fixed f P μ B bound pres raise k (f x) (pres x hP)
        (by have := raise x hP hne; omega)

end Ern.ControlFlow.B3
