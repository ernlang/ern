import Ern.ControlFlow.B3.Compose
import Ern.ControlFlow.B3.JudgeWitnesses

/-!
# B3 — instance families for the composition statement

Concrete executions for section B3.10.4 of the B3 design text: plans accepted by the judgment,
with branches, loops and a transfer, whose rendered paths run to their end through the corpus
executor; refused twins whose paths are rejected (module `JudgeWitnesses`); and the contrast
between the idempotence of an effect and the legality of its repetition. These are executions of
instances, not proofs of `ComposeB3`. The design text is not normative; the frozen specifications
prevail.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.ComposeW

open Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex Ern.ControlFlow.B3.Graphs Ern.ControlFlow.B3.JudgeW

/-- **Judged plans with branches and loops run on every enumerated path** (B3.6.6, B3.10.4): the
branch plan on both arms; the loop plan with zero, one and three iterations; the reinitialized
source; the release on both arms; the initialization on both arms (S1 §57, §58). -/
theorem judged_paths_run :
    judge branch (al branch) = true ∧
    (pathOf branch (al branch) [0]).map ok = .ok true ∧
    (pathOf branch (al branch) [1]).map ok = .ok true ∧
    judge loop (al loop) = true ∧
    (pathOf loop (al loop) [1]).map ok = .ok true ∧
    (pathOf loop (al loop) [0, 1]).map ok = .ok true ∧
    (pathOf loop (al loop) [0, 0, 0, 1]).map ok = .ok true ∧
    judge reinit none0 = true ∧ (pathOf reinit none0 []).map ok = .ok true ∧
    judge relBoth none0 = true ∧
    (pathOf relBoth none0 [0]).map ok = .ok true ∧ (pathOf relBoth none0 [1]).map ok = .ok true ∧
    judge initBoth none0 = true ∧
    (pathOf initBoth none0 [0]).map ok = .ok true ∧ (pathOf initBoth none0 [1]).map ok = .ok true := by
  decide +kernel

/-- **A repetition is judged by its precondition, not by its effect** (S1 §62.1): releasing a
derived authority once is accepted, releasing it twice is rejected. -/
theorem release_twice_rejected :
    ok (k3 ++ [.derive 2 [5] .observe, .release 3]) = true ∧
    ok (k3 ++ [.derive 2 [5] .observe, .release 3, .release 3]) = false := by
  decide +kernel

/-- **The `C2` plan with a `Modify` alias of the holder** (B3.10.3, B3.2.2): designation gives the
corrected suffix of the annex, the kernel runs it through, and the judgment refuses it: the
`derive` from the stored pointer 3 is justified by the kernel through the alias 4, not through the
recorded root route of 3, whose provider has no effective mode over the holder while the alias is
active (S1 §43). -/
theorem c2_modify_designated_refused :
    designated (c2 .modify) =
      .ok (c2K .modify ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3,
        .free 2 7]) ∧
    ok (c2K .modify ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3,
        .free 2 7]) = true ∧
    judgeL (c2 .modify) = false := by
  decide +kernel

end Ern.ControlFlow.B3.ComposeW
