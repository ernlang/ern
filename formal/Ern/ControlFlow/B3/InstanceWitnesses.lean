import Ern.ControlFlow.B3.AnnexWitnesses
import Ern.ControlFlow.B3.GraphWitnesses

/-!
# B3 — instances of the fixed points and of the renaming of designation

Witnesses for sections B3.5.2, B3.5.4 and B3.5.6 of the B3 design text, and for B1-P26, on plans
of the annex and on plans with a branch and a loop. The design text is not normative; the frozen
specifications prevail.

* `flow0_fixed_*`: `Flow0` computed by designation is a fixed point of its forward equations.
* `designate_ren_*`: designation commutes with a fresh renaming of the roles, on an accepted plan
  and on a plan refused for a cyclic cohort.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.Instances

open Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex Ern.ControlFlow.B3.Graphs

/-- The base plan of the annex program `sel` (B3.10.2). -/
def sel : List POp := b3 ++ [.derive 3 2 [5] .modify, .store 3 3 .root, .write 2 [5], .free 2 7]

/-- The base plan of the annex program `k5` (B3.10.2). -/
def k5 : List POp := b2 ++ [.derive 3 2 [3] .modify, .derive 4 2 [4] .modify,
  .derive 5 3 [3] .modify, .store 3 4 (.via 4), .store 4 3 (.via 5), .free 2 7]

/-- `Flow0` is a fixed point of its forward equations on the canonical form of `G` (B3.5.2). -/
def Flow0Fixed (G : Graph) : Bool :=
  let H := G.canon
  flowRound H.stat H (flowIn H) == flowIn H

/-- `Flow0` reaches its fixed point on the annex plan `sel` (B3.5.2). -/
theorem flow0_fixed_sel : Flow0Fixed (Graph.ofLine sel) = true := by decide +kernel

/-- `Flow0` reaches its fixed point on a plan with two branches (B3.5.2). -/
theorem flow0_fixed_branch : Flow0Fixed branch = true := by decide +kernel

/-- `Flow0` reaches its fixed point on a plan with a loop (B3.5.2). -/
theorem flow0_fixed_loop : Flow0Fixed loop = true := by decide +kernel

/-- A fresh renaming of the roles: every role shifted by seven. -/
def sh : Nat → Nat := (· + 7)

/-- **Designation commutes with a fresh renaming** on the annex plan `sel` (B3.5.6, B1-P26): the
designated plan of the renamed plan is the renamed designated plan. -/
theorem designate_ren_sel :
    designate ((Graph.ofLine sel).ren sh sh) ((aliases sel).ren sh sh) =
      (designate (Graph.ofLine sel) (aliases sel)).map (Graph.ren sh sh) := by decide +kernel

/-- **Designation commutes with a fresh renaming** on a plan with a loop (B3.5.6, B1-P26). -/
theorem designate_ren_loop :
    designate (loop.ren sh sh) ((al loop).ren sh sh) =
      (designate loop (al loop)).map (Graph.ren sh sh) := by decide +kernel

/-- **A cyclic cohort is refused under a fresh renaming** (B3.5.6, B1-P26): the annex plan `k5`
renamed is refused with the renamed roles. -/
theorem designate_ren_k5 :
    designate ((Graph.ofLine k5).ren sh sh) ((aliases k5).ren sh sh) =
      .error (.cyclicCohort [.a 10, .a 11, .a 12]) := by decide +kernel

end Ern.ControlFlow.B3.Instances
