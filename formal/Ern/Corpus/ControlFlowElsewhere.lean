import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: another placement (B3.1.1, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Placement (B3.1.1) -/

/-- The unit 1 has an end of its own, and the place 2 depends on its root. The designated end comes after the last read of 1,
and the dependent value forbids it (S1 §69). -/
def anchoring (ps : List (Plan Θ₂ WX)) : Plan Θ₂ WX := line ([put 1 5, put 2 3, dep 2 1, look 1, look 2, endAt 2] ++ ps)

/-- The same operations, with the end after that of the dependent value. -/
def elsewhere : Plan Θ₂ WX :=
  line [put 1 5, put 2 3, dep 2 1, look 1, look 2, .seq (endAt 2) (act (.fin (.endV (.var 1))))]

/-- **CF-T50**. With the same declarations and the same base plan, the sequence that ends the unit after the dependent value
is legal. It is not the designated plan, and the source stays refused. A later read of the unit makes it the designated
one. -/
theorem other_placement :
    Rejects (entryDecl (leaves' 4) [1]) plain (anchoring []) [(.run 17, .anchor)] ∧
    (elsewhere.erase = anchoring [] ∧ elsewhere.check (entryDecl (leaves' 4) [1]) plain 3000 = some []) ∧
    Admits (entryDecl (leaves' 4) [1]) plain (anchoring [look 1]) := by
  refine ⟨by decide +kernel, ⟨rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The legal sequence has a judgment, and the source has none. -/
theorem other_placement_judged :
    (∃ d, d.erase = anchoring [] ∧ Static (entryDecl (leaves' 4) [1]) plain d) ∧
    ¬ Judged (entryDecl (leaves' 4) [1]) plain (anchoring []) :=
  ⟨⟨_, other_placement.2.1.1, (Plan.check_iff other_placement.2.1.2).1 rfl⟩, rejects_judged other_placement.1⟩

end Ern.Corpus.ControlFlow
