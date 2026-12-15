import Ern.ControlFlow.B3.JudgeProps
import Ern.ControlFlow.B3.GraphWitnesses
import Ern.ControlFlow.B3.InstanceWitnesses

/-!
# B3 — instances of the forward judgment

Witnesses for sections B3.6.4, B3.6.5 and B3.6.6 of the B3 design text: the twins of the
discriminating obligations on branches, moves, joins and loops, judged on their designated plans,
with the kernel verdict of the rendered paths; the verdicts of the judgment on the annex plans.
The design text is not normative; the frozen specifications prevail.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.JudgeW

open Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex Ern.ControlFlow.B3.Graphs

/-- The contract without individual end: every derived role is of class `StructuralOrExplicit`
(B3.5.1). -/
def none0 : Contract := ⟨[], [], []⟩

/-- `if c { init(x) }; read(x)`: the leaf initialized on one branch only (B3.6.4). -/
def initOne : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd .skip [2, 3], nd (.write 1 [1]) [3], nd (.read 1 [1]) []]

/-- The leaf initialized on both branches before the read (B3.6.4). -/
def initBoth : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd .skip [2, 3], nd (.write 1 [1]) [4], nd (.write 1 [1]) [4], nd (.read 1 [1]) []]

/-- `if c { init(x) }; if c { read(x) }` with two unrelated tests (B3.6.4). -/
def twoTests : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd .skip [2, 3], nd (.write 1 [1]) [3], nd .skip [4, 5], nd (.read 1 [1]) [5], nd .skip []]

/-- The read placed inside the initializing branch (B3.6.4). -/
def inBranch : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd .skip [2, 4], nd (.write 1 [1]) [3], nd (.read 1 [1]) [4], nd .skip []]

/-- A read of the source after O4 (B3.3.1). -/
def movedRead : Graph := [nd (.enter [rl 0 0, rl 1 1, rl 2 2]) [1], nd (.write 1 [1]) [2], nd (.transfer 1 2 .root .root) [3], nd (.read 1 [1]) []]

/-- A write reinitializing the source after O4, then the read (B3.3.1). -/
def reinit : Graph := [nd (.enter [rl 0 0, rl 1 1, rl 2 2]) [1], nd (.write 1 [1]) [2], nd (.transfer 1 2 .root .root) [3], nd (.write 1 [1]) [4], nd (.read 1 [1]) []]

/-- An alias released on one branch only, then a write by its origin (B3.6.2). -/
def relOne : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd (.write 0 [0]) [2], nd (.derive 2 0 [0] .modify) [3], nd .skip [4, 5], nd (.release 2) [5], nd (.write 0 [0]) []]

/-- The alias released on both branches (B3.6.2). -/
def relBoth : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd (.write 0 [0]) [2], nd (.derive 2 0 [0] .modify) [3], nd .skip [4, 5], nd (.release 2) [6], nd (.release 2) [6], nd (.write 0 [0]) []]

/-- An alias stored on two branches through the route `w` and through `via 4`, then exercised
through its holder (B3.2.3). -/
def routes (w : Route) : Graph := [nd (.enter [rl 0 0, rl 1 1, rl 2 2]) [1], nd (.write 0 [0]) [2],
  nd (.derive 3 0 [0] .observe) [3], nd (.derive 4 1 [1] .modify) [4], nd .skip [5, 6],
  nd (.store 3 1 w) [7], nd (.store 3 1 (.via 4)) [7], nd (.read 3 [0]) []]

/-- **Initialization on one branch does not justify a read after the join** (B3.6.4): the
judgment refuses, and the path without initialization is rejected by the kernel; initializing on
both branches is accepted. -/
theorem judge_init_one_branch :
    judge initOne none0 = false ∧ (pathOf initOne none0 [1]).map ok = .ok false ∧
    judge initBoth none0 = true ∧ fixOK initBoth none0 = true := by
  decide +kernel

/-- **Two unrelated identical tests are not correlated** (B3.6.4): `{Uninit, Init}` after the
first join, the read under the second test is refused; inside the initializing branch it is
accepted. -/
theorem judge_two_tests :
    judge twoTests none0 = false ∧ judge inBranch none0 = true ∧ fixOK inBranch none0 = true := by
  decide +kernel

/-- **A read after O4 is refused, a reinitialized source is readable** (B3.3.1; S1 §63, §66),
with the kernel verdicts of both plans. -/
theorem judge_moved_then_reinit :
    judge movedRead none0 = false ∧ (pathOf movedRead none0 []).map ok = .ok false ∧
    judge reinit none0 = true ∧ (pathOf reinit none0 []).map ok = .ok true := by
  decide +kernel

/-- **A restitution omitted on one branch blocks the origin after the join** (B3.6.2; S1 §43,
§67): the judgment refuses, the kernel rejects that path; released on both branches it is
accepted. -/
theorem judge_release_one_branch :
    judge relOne none0 = false ∧ (pathOf relOne none0 [1]).map ok = .ok false ∧
    judge relBoth none0 = true ∧ fixOK relBoth none0 = true := by
  decide +kernel

/-- **Fresh iterations versus a carried alias** (B3.6.5): with the designated end of each
iteration the loop is accepted; without it the alias carried along the backedge blocks the next
iteration, and the kernel rejects two iterations. -/
theorem judge_loop_fresh_vs_carried :
    judge loop (al loop) = true ∧ fixOK loop (al loop) = true ∧
    judge loop none0 = false ∧ (pathOf loop none0 [0, 0, 1]).map ok = .ok false := by
  decide +kernel

/-- **Different routes at a join are an unresolved designation** (B3.2.3): refused at formation;
a common route is accepted. -/
theorem judge_join_routes :
    designate (routes .root) none0 = .error (.unresolved [.a 3]) ∧
    judge (routes .root) none0 = false ∧
    judge (routes (.via 4)) none0 = true ∧ fixOK (routes (.via 4)) none0 = true := by
  decide +kernel

/-- **A conditional end left unresolved is refused** (B3.5.2): no judgment of an alias created on
one branch. -/
theorem judge_one_arm : judge oneArm (al oneArm) = false := by decide +kernel

/-- **The judgment of a plan with a loop is the relation** (B3.6.6): its designated plan has a
closed annotation proving every request. -/
theorem loop_judged : ∃ H, designate loop (al loop) = .ok H ∧ H.canon.jctx.Judged :=
  judged_of_judge _ _ (by decide +kernel) (by decide +kernel)

/-! ## The annex plans (B3.10.2) -/

/-- The judgment of an annex straight-line base plan under its alias contract. -/
def judgeL (ops : List POp) : Bool := judge (Graph.ofLine ops) (aliases ops)

/-- **The annex plans `sel`, `ordO`, `ordM`, `aliM` are accepted by the judgment** (B3.10.2). -/
theorem judge_ordinary :
    judgeL Instances.sel = true ∧
    judgeL (b2 ++ [.derive 3 2 [4] .observe, .store 3 3 .root, .free 2 7]) = true ∧
    judgeL (b2 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .free 2 7]) = true ∧
    judgeL (b2 ++ [.derive 3 2 [4] .modify, .free 2 7]) = true := by
  decide +kernel

/-- **The `C2` plans** (B3.10.3): with an `Observe` alias of the holder the judgment accepts; with
a `Modify` alias it refuses the `derive` exercising the stored role through its recorded route,
whose provider is blocked by the active `Modify` alias (S1 §43 discharged by the designated
witness, B3.2.2), although the kernel accepts that plan through the alias. -/
theorem judge_c2 : judgeL (c2 .observe) = true ∧ judgeL (c2 .modify) = false := by
  decide +kernel

/-- **The other annex plans** (B3.10.2, B3.10.3): `cy`, `cy` with a later `derive`, `V1`, `V2`,
the read back, the written release, the transfer, the `C2` twin and the two `C4` plans are accepted
by the judgment; the written release followed by a read is refused at designation. -/
theorem judge_annex_rest :
    judgeL (cyP ++ [.free 2 7]) = true ∧
    judgeL (cyP ++ [.derive 6 3 [4] .observe, .free 2 7]) = true ∧
    judgeL (b3 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
      .store 4 5 .root, .derive 5 2 [3] .observe, .store 5 4 (.via 4), .free 2 7]) = true ∧
    judgeL (b3 ++ [.derive 3 2 [5] .modify, .store 3 3 .root, .derive 4 3 [5] .modify,
      .store 4 4 .root, .derive 5 2 [3] .observe, .store 5 5 (.via 4), .free 2 7]) = true ∧
    judgeL (cyP ++ [.read 5 [3], .free 2 7]) = true ∧
    judgeL (cyP ++ [.release 4, .read 5 [3], .free 2 7]) = false ∧
    judgeL (cyP ++ [.release 4, .free 2 7]) = true ∧
    judgeL (xferP ++ [.transfer 5 2 (.via 5) .root, .free 3 7]) = true ∧
    judgeL c2twin = true ∧
    judgeL (b3 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
      .derive 5 2 [3] .observe, .store 5 4 (.via 4), .store 4 5 .root, .read 5 [3],
      .free 2 7]) = true ∧
    judgeL (b3 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
      .derive 5 2 [3] .observe, .store 5 4 (.via 4), .store 4 5 .root, .free 2 7]) = true := by
  decide +kernel

end Ern.ControlFlow.B3.JudgeW
