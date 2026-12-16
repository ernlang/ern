import Ern.ControlFlow.B4.PlanWitnesses

/-!
# B4 — local cases: recursion, protection, exit, result authority

Computed instances of block B4 (control flow design text, B4.5, B4.6, B4.8), each with its twin,
on runs of the corpus executor from `S3.init []` under the test contract `kB`.

* Recursion (B4.8, CF-T10, B4-T10): the family of nested reborrows, accepted at every depth up to
  a bound, each activation exercising its own right again after the return of the next one; the
  statement for every depth, `Recursion`, as a proposition; a parameter yielded as it is, not
  returned.
* Per-leaf protection (B4.5, B4-O07): access through an authority restored after the legal end of
  its `Modify` derivative.
* Exit (B4.6, S1 §73): rejected while a dying leaf is pinned.
* Result authority (B4.6, B4-T12): an individual `O3` of `r`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4.CW

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 Ern.ControlFlow.B4.PW

/-! ## Recursion (B4.8, CF-T10, B4-T10) -/

/-- A frame with one local `0`, written, and a `Modify` derivative `1` over its leaf. -/
def rp : List Op := [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify]

/-- The family of nested reborrows of depth `n` from the authority `a`: a fresh `Modify`
derivative `a + 1` of `a` (its identity is computed by the kernel), yielded to a new activation
(`O6` with no private local), the family of depth `n - 1` from it, the `O7` of the activation,
then a write through `a`, which exercises its own right again. -/
def fam : Nat → Nat → List Op
  | 0, _ => []
  | n + 1, a => [.derive a [0] .modify, .enter [a + 1] []] ++ fam n (a + 1) ++ [.exit, .write a [0]]

/-- **Recursion at every depth** (B4.8, CF-T10, B4-T10), the statement: the family of every depth
is accepted from `rp`. -/
def Recursion : Prop := ∀ n, obs (rp ++ fam n 1) = .accepted (rp ++ fam n 1).length

/-- Bounded test of `Recursion`: depths `0` to `6`. -/
theorem recursion_bounded : ∀ n, n < 7 → obs (rp ++ fam n 1) = .accepted (rp ++ fam n 1).length := by
  decide +kernel

/-- **A parameter yielded as it is is not returned** (B4.8, B4-T10): after the `O7` of the
activation it was yielded to, the caller's write through it is rejected (step `5`); without that
write the run is accepted. -/
theorem yielded_not_returned :
    obs (rp ++ [.enter [1] [], .exit, .write 1 [0]]) = .stopped 5 .reject ∧
      obs (rp ++ [.enter [1] [], .exit]) = .accepted 5 := by
  decide +kernel

/-! ## Per-leaf protection (B4.5, B4-O07) -/

/-- **Access restored after a legal end** (S1 §43, §62; B4.5): a write through `1` is rejected
while its `Modify` derivative `2` lives, accepted after its `O3`. -/
theorem protection_restored :
    obs (rp ++ [.derive 1 [0] .modify, .write 1 [0]]) = .stopped 4 .reject ∧
      obs (rp ++ [.derive 1 [0] .modify, .release 2, .write 1 [0]]) = .accepted 6 := by
  decide +kernel

/-! ## Exit (B4.6, S1 §73) -/

/-- **`O7` rejected while a dying leaf is pinned** (S1 §73, §74; B4.6), accepted without the pin.
-/
theorem exit_pinned :
    obs [.enter [] [lf], .write 0 [0], .pin 0, .exit] = .stopped 3 .reject ∧
      obs [.enter [] [lf], .write 0 [0], .exit] = .accepted 3 := by
  decide +kernel

/-! ## Result authority (B4.6, B4-T12) -/

/-- **An individual `O3` of `r`** (B4.6, B4-T12): refused by the discipline; the kernel accepts
the `O3` and then rejects the final `O4` (step `5`). -/
theorem disc_release :
    both [⟨.release 2, .body, [⟨2, [], .modify, [0]⟩]⟩, wP, dlv] = (.stopped 5 .reject, false) := by
  decide +kernel

end Ern.ControlFlow.B4.CW
