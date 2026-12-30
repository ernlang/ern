import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the order of the events of the batch on the rows of a world (test module)

C-ECS (D.8.3, point 5): one interleaving of the batch, with its events, up to the union of the marks. `Realized` gives `HandoffOrdered`, `SyncOrdered`, `LifetimeOrdered`, the life of each context and the order of each pair in conflict, each apart.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-- The events of the execution below, computed: the order of the 14 first operations and the later ones; of the 18 next ones; then the other conditions. -/
theorem kept_ordered_order : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayPart (reference _) 0 14) = true := by decide +kernel

theorem kept_ordered_next : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayPart (reference _) 14 18) = true := by decide +kernel

theorem kept_ordered_rest : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayFrom (reference _) (14 + 18)) = true := by decide +kernel

/-- The first part of this execution, with the conditions of each transition. -/
theorem kept_ordered_first : (roam (rows (crew.map (·.F))) .typed (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0)]) (rows (crew.map (·.F))).init []).isSome = true := by decide +kernel

/-- **Another interleaving, with its events**: the first task works between two launches, and the second one stops between two rows while the others run. Each condition of S2 on its history holds. -/
theorem kept_ordered (m : Mach) : Realized (reference _) (rows (crew.map (·.F))) m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 14 .observe)), (0, .did (.derive 4 25 .observe)), (1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1])), (1, .did (.read 13 10)), (0, .did (.release 23)), (0, .did (.release 24)), (0, .did (.derive 9 14 .modify)), (0, .did (.derive 4 25 .modify)), (0, .launch 3 [22, 25, 26] []), (3, .did (.write 27 32 [0])), (3, .did (.read 25 14)), (3, .did (.read 22 5)), (3, .did (.write 25 14 [5])), (3, .did (.read 26 26)), (3, .did (.write 26 26 [1])), (3, .did (.read 26 27)), (3, .did (.write 26 27 [1])), (3, .finish), (2, .did (.write 21 31 [0])), (2, .did (.read 19 12)), (2, .did (.read 16 3)), (1, .did (.read 10 2)), (1, .did (.write 13 10 [2])), (1, .did (.read 14 20)), (1, .did (.write 14 20 [3])), (1, .did (.read 14 21)), (1, .did (.write 14 21 [1])), (1, .finish), (2, .did (.write 19 12 [3])), (2, .did (.read 19 13)), (2, .did (.read 16 4)), (2, .did (.write 19 13 [4])), (2, .did (.read 20 23)), (2, .did (.write 20 23 [12])), (2, .did (.read 20 24)), (2, .did (.write 20 24 [2])), (2, .finish), (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.release 7)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1]))]) fun σ => standing σ = some (.entry, [1, 0], 0) :=
  charted_two (rows_formed _ _) [(0, 172, 0), (1, 40, 0), (0, 23, 0)] [(3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)] kept_ordered_first (by decide +kernel) (gathered_parts 14 18 kept_ordered_order kept_ordered_next kept_ordered_rest)

end Ern.Corpus.ControlFlow.Worlds
