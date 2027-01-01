import Ern.Corpus.ControlFlowDoubledSignalled
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the events of the batch that doubles, with a request during the closing (test module)

C-NNE (D.8.3, point 5): the conditions on the events of `asked_closing`, computed in eight parts, one after the other.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Doubled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem asked_closing_events_1 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 0 14) = true := by decide +kernel

theorem asked_closing_events_2 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 14 18) = true := by decide +kernel

theorem asked_closing_events_3 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 32 20) = true := by decide +kernel

theorem asked_closing_events_4 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 52 8) = true := by decide +kernel

theorem asked_closing_events_5 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 60 8) = true := by decide +kernel

theorem asked_closing_events_6 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 68 12) = true := by decide +kernel

theorem asked_closing_events_7 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayPart (reference _) 80 16) = true := by decide +kernel

theorem asked_closing_events_8 : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okayFrom (reference _) 96) = true := by decide +kernel

theorem asked_closing_events : gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] (okay (reference _)) = true :=
  gathered_parts 14 18 asked_closing_events_1 asked_closing_events_2 (gathered_next 32 20 asked_closing_events_3 (gathered_next 52 8 asked_closing_events_4 (gathered_next 60 8 asked_closing_events_5
    (gathered_next 68 12 asked_closing_events_6 (gathered_next 80 16 asked_closing_events_7 asked_closing_events_8)))))

end Ern.Corpus.ControlFlow.Doubled
