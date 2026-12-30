import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the ordered return of the batch on the rows of a world (test module)

C-ECS (D.8.3, point 3): the three tasks are observed, the marks are added, and no access of a task is left. The commands are in `ControlFlowWorldsCommands`, the order of the events in `ControlFlowWorldsOrdered`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-- The first part of the execution below, with the conditions of each transition. -/
theorem kept_reduced_first : (roam (rows (crew.map (·.F))) .typed (phrases [(0, 195, 0)]) (rows (crew.map (·.F))).init []).isSome = true := by decide +kernel

/-- **The return of the batch** (S2 C8, C44–C47): the three tasks are observed, the accesses of the O2 end, no access of a task is left; `P` is `[1, 2, 3, 4, 5]` and the words are `1111` and `0001`. No command has been applied. -/
theorem kept_reduced (m : Mach) : Strolled (rows (crew.map (·.F))) m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ launch₆ 2 ++ [(1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1])), (1, .did (.read 13 10)), (1, .did (.read 10 2)), (1, .did (.write 13 10 [2])), (1, .did (.read 14 20)), (1, .did (.write 14 20 [3])), (1, .did (.read 14 21)), (1, .did (.write 14 21 [1])), (1, .finish), (2, .did (.write 21 31 [0])), (2, .did (.read 19 12)), (2, .did (.read 16 3)), (2, .did (.write 19 12 [3])), (2, .did (.read 19 13)), (2, .did (.read 16 4)), (2, .did (.write 19 13 [4])), (2, .did (.read 20 23)), (2, .did (.write 20 23 [12])), (2, .did (.read 20 24)), (2, .did (.write 20 24 [2])), (2, .finish), (3, .did (.write 27 32 [0])), (3, .did (.read 25 14)), (3, .did (.read 22 5)), (3, .did (.write 25 14 [5])), (3, .did (.read 26 26)), (3, .did (.write 26 26 [1])), (3, .did (.read 26 27)), (3, .did (.write 26 27 [1])), (3, .finish), (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.release 7)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1]))]) fun σ => cleared σ ∧ seen₆ σ = ([some 1, some 2, some 3, some 4, some 5], [some 0], [some 15, some 1], [some 2, some 0]) :=
  roamed_two [(0, 195, 0)] [(1, 67, 0), (2, 67, 0), (3, 46, 0), (0, 64, 0)] kept_reduced_first (by decide +kernel)

/-- The union of masks without a common mark is their sum: what the entry computes is the union of the marks, in each word. -/
theorem marks_union : (3 ||| 12 = 3 + 12 ∧ 3 &&& 12 = 0) ∧ (3 ||| 12 = 0b1111 ∧ 0b0011 = 3 ∧ 0b1100 = 12) := by decide

end Ern.Corpus.ControlFlow.Worlds
