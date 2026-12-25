import Ern.Corpus.ControlFlowEntirePlan

/-!
# Control flow corpus: `entire` without the discharge of its duty (test module)

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.ControlFlow

namespace Entire

/-- The unmet obligations of a source, by point of its plan. -/
def left (b : Body) : Option (Except Cause (List (SCur × Clause))) :=
  (judge (decls b) rules 3000 b).map fun r => r.map fun l => l.map fun x => (x.1.cur, x.2)

theorem refused {b : Body} {x : SCur × Clause} {l : List (SCur × Clause)} (h : left b = some (.ok (x :: l))) :
    ¬ Judged (decls b) rules b := fun hj => by
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
  rw [(judge_iff hr).2 hj] at e
  cases e

set_option maxRecDepth 50000 in
theorem left_undue : left (source false) = some (.ok [(.run 68, .duty)]) := by decide +kernel

/-- Without the write that discharges the duty moved by the O4, the static judgment refuses the O12 of the replacement, and
nothing else (B3.3.2, step 4; B3.7.3). -/
theorem duty_needed : left (source false) = some (.ok [(.run 68, .duty)]) ∧ ¬ Judged (decls (source false)) rules (source false) :=
  ⟨left_undue, refused left_undue⟩

end Entire

end Ern.Corpus.ControlFlow
