import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the events of an interleaving on the rows of a world (test module)

C-ECS (D.8.3, point 5): the conditions on the events of the execution of `ControlFlowWorldsOrdered`, computed in five parts, one after the other. Each part is the order of some operations and the later ones; the last part also has the loads and the orders of the controllers.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

-- shortcut: the parts are checked one after the other, since together they need more than 6 GB.
set_option Elab.async false

theorem kept_events_first : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayPart (reference _) 0 14) = true := by decide +kernel

theorem kept_events_second : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayPart (reference _) 14 18) = true := by decide +kernel

theorem kept_events_third : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayPart (reference _) 32 20) = true := by decide +kernel

theorem kept_events_fourth : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayPart (reference _) 52 28) = true := by decide +kernel

theorem kept_events_last : (gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] some).any (okayFrom (reference _) 80) = true := by decide +kernel

/-- **The events of the execution have all their conditions** (S2 C34, C46, C50, C51). -/
theorem kept_events : gather (rows (crew.map (·.F))) 0 (phrases [(0, 172, 0), (1, 40, 0), (0, 23, 0), (3, 46, 0), (2, 30, 0), (1, 27, 0), (2, 37, 0), (0, 64, 0)]) (rows (crew.map (·.F))).init [] (okay (reference _)) = true :=
  gathered_parts 14 18 kept_events_first kept_events_second (gathered_next 32 20 kept_events_third (gathered_next 52 28 kept_events_fourth kept_events_last))

end Ern.Corpus.ControlFlow.Worlds
