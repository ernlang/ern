import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the repair after a failure of a task on the rows of a world (test module)

C-ECS (D.8.3, point 4; B5.6.4), for the program of `ControlFlowWorldsBroken`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-- The first part of the execution below, with the conditions of each transition. -/
theorem broken_cut_first : (roam (rows (crewFaulty.map (·.F))) .typed (phrases [(0, 195, 0)]) (rows (crewFaulty.map (·.F))).init []).isSome = true := by decide +kernel

/-- **After the write, before the marks**: the task has ended, its first row has changed, and its mask and its log are still 0. The marks of the tasks do not say what has been written. -/
theorem broken_cut (m : Mach) : Strolled (rows (crewFaulty.map (·.F))) m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ launch₆ 2 ++ [(1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1])), (1, .did (.read 13 10)), (1, .did (.read 10 2)), (1, .did (.write 13 10 [2])), (1, .did (.read 14 20)), (1, .did (.write 14 20 [3])), (1, .did (.read 14 21)), (1, .did (.write 14 21 [1])), (1, .finish), (2, .did (.write 21 31 [0])), (2, .did (.read 19 12)), (2, .did (.read 16 3)), (2, .did (.write 19 12 [3])), (2, .finish)]) fun σ => [σ.st.V 12, σ.st.V 13, σ.st.V 23, σ.st.V 24] = [some 3, some 0, some 0, some 0] :=
  roamed_two [(0, 195, 0)] [(1, 67, 0), (2, 27, 0)] broken_cut_first (by decide +kernel)

/-- The first part of the execution below, with the conditions of each transition. -/
theorem broken_repaired_first : (roam (rows (crewFaulty.map (·.F))) .typed (phrases [(0, 195, 0)]) (rows (crewFaulty.map (·.F))).init []).isSome = true := by decide +kernel

/-- **The repair**: the two rows of the block are marked, so the words are `1111` and `0001`. The commands of the two successes are left out: the entity is still in its row, with its generation. -/
theorem broken_repaired (m : Mach) : Strolled (rows (crewFaulty.map (·.F))) m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ launch₆ 2 ++ [(1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1])), (1, .did (.read 13 10)), (1, .did (.read 10 2)), (1, .did (.write 13 10 [2])), (1, .did (.read 14 20)), (1, .did (.write 14 20 [3])), (1, .did (.read 14 21)), (1, .did (.write 14 21 [1])), (1, .finish), (2, .did (.write 21 31 [0])), (2, .did (.read 19 12)), (2, .did (.read 16 3)), (2, .did (.write 19 12 [3])), (2, .finish), (3, .did (.write 27 32 [0])), (3, .did (.read 25 14)), (3, .did (.read 22 5)), (3, .did (.write 25 14 [5])), (3, .did (.read 26 26)), (3, .did (.write 26 26 [1])), (3, .did (.read 26 27)), (3, .did (.write 26 27 [1])), (3, .finish), (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.release 7)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.write 3 23 [12])), (0, .did (.read 4 27)), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1]))]) fun σ => cleared σ ∧ seen₆ σ = ([some 1, some 2, some 3, some 0, some 5], [some 0], [some 15, some 1], [some 2, some 0]) :=
  roamed_two [(0, 195, 0)] [(1, 67, 0), (2, 27, 0), (3, 46, 0), (0, 65, 0)] broken_repaired_first (by decide +kernel)

end Ern.Corpus.ControlFlow.Worlds
