import Ern.ControlFlow.B7.WitFrames

/-!
# B7 — probes of the handle and control variants on emitted plans (B7.2.2, B7.30–33, B7.38–40)

Witnesses of nature « noyau » and « discipline », on plans emitted by `elabSite` and hand-written
suffixes declared as such.

* Three probes: the release of a parameter under a derivative kept by the creator, and the release
  of `d0` from a nested frame or under an observation of its holder. The last two are not
  well-formed calls of the terminator of the handle (B7.39): they bound the domain of the release
  lemma, they do not exercise it.
* Control variants: the holder of a stored right moved with its owner by C5 (in both orders), and
  the capabilities of `retained`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitControls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
  Ern.ControlFlow.B7.Wit Ern.ControlFlow.B7.WitRights Ern.ControlFlow.B7.WitFrames

/-- **The release of a parameter under an `Observe` derivative kept by the creator** (B7.2.2,
B7.2.3; S1 §62): the capability of the new context is `Observe`; it reads its parameter and does
not release it while the derivative of the creator lives, with no dependency; it releases it after
the release of that derivative. -/
theorem release_of_the_parameter_under_a_kept_observation :
    capF (kd .observe) 1 1 = some .observe ∧
    obs (kd .observe ++ [R 1 (.read 3 [1]), R 1 (.release 3)]) = (8, .refused) ∧
    obs (kd .observe ++ [R 1 (.read 3 [1]), R 0 (.release 4), R 1 (.release 3)]) = (10, .done) := by
  and_intros <;> decide +kernel

/-- **The release of `d0` from a nested frame** (B7.39; S1 §62): after the termination of the task,
the creator enters a frame without parameter and observes the completion; its capability over the
data is `Modify`, and the release of `d0`, held by the handle, is refused from the nested frame; it
is accepted after the return to the frame of the holder. Not a well-formed call of the terminator. -/
theorem release_of_the_handle_from_a_nested_frame :
    obs (lentByHandle ++ [.req 1 .term, R 0 (.enter [] []), .req 0 (.join 1)]) = (12, .done) ∧
    capF (lentByHandle ++ [.req 1 .term, R 0 (.enter [] []), .req 0 (.join 1)]) 0 1 = some .modify ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.enter [] []), .req 0 (.join 1), R 0 (.release 3)]) =
      (12, .refused) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.enter [] []), .req 0 (.join 1), R 0 .exit,
      R 0 (.release 3)]) = (14, .done) := by
  and_intros <;> decide +kernel

/-- **The release of `d0` under an observation of its holder** (B7.39; S1 §62): with an observation
6 of the handle derived by the creator, the release of `d0` is refused; it is accepted after the
release of the observation. Not a well-formed call of the terminator. -/
theorem release_of_the_handle_under_an_observation_of_its_holder :
    obs (lentByHandle ++ [.req 1 .term, R 0 (.derive 2 [2] .observe), .req 0 (.join 1)]) =
      (12, .done) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.derive 2 [2] .observe), .req 0 (.join 1),
      R 0 (.release 3)]) = (12, .refused) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.derive 2 [2] .observe), .req 0 (.join 1),
      R 0 (.release 6), R 0 (.release 3)]) = (14, .done) := by
  and_intros <;> decide +kernel

/-- `X` and the holder `P` of the stored right `dH` moved by value into two fresh locals, in the
order `xo` of the by-value operands. -/
def movedWithHolder (xo : List Nat) : Site :=
  site [op .moveValue 1 1 0, op .moveValue 2 2 1] xo envS [(none, 0), (none, 0)]

/-- **The holder of a stored right moved with its owner** (B7.2.4, B7.33; C5): in both orders the
composite is accepted, both anchor orders hold and the capability of the new context over `H` is
`Modify`; it writes `H` through `dH`, now held by its local. R1-M passes. Compare `X` alone,
refused (`stored_right_does_not_follow_a_moved_owner`). -/
theorem holder_moved_with_its_owner :
    launchIdx (elabSite (movedWithHolder [0, 1])) = [10] ∧
    obs (storedP ++ [pl (elabSite (movedWithHolder [0, 1]))]) = (17, .done) ∧
    obs (storedP ++ [pl (elabSite (movedWithHolder [1, 0]))]) = (17, .done) ∧
    anch (storedP ++ [pl (elabSite (movedWithHolder [0, 1]))]) = true ∧
    anch (storedP ++ [pl (elabSite (movedWithHolder [1, 0]))]) = true ∧
    capF (storedP ++ [pl (elabSite (movedWithHolder [0, 1]))]) 1 4 = some .modify ∧
    capF (storedP ++ [pl (elabSite (movedWithHolder [1, 0]))]) 1 4 = some .modify ∧
    obs (storedP ++ [pl (elabSite (movedWithHolder [0, 1])), R 1 (.write 5 [4])]) = (18, .done) ∧
    r1m (storedP ++ [pl ((elabSite (movedWithHolder [0, 1])).take 10)]) []
      [(none, 0), (none, 0)] [(1, 5), (2, 6)] = true := by
  and_intros <;> decide +kernel

/-- **The capabilities of `retained`** (B7.2.2, C43): after the composite that moves `X` under the
`Modify` authority kept by the creator over `H`, the capability of the new context is absent over
`H` and `Modify` over `X′` (place 4). -/
theorem capabilities_of_retained :
    capF (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX)]) 1 3 = none ∧
    capF (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX)]) 1 4 = some .modify := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B7.WitControls
