import Ern.Corpus.ControlFlowWorldsClosingLater

/-!
# Control flow corpus: the events on the rows of a world, with a request during the closing (test module)

C-ECS (D.8.3, point 5): the conditions on the events of `rows_asked_closing`, computed in eight parts; the last five are in `ControlFlowWorldsClosingLater`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem rows_asked_closing_events_1 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 0 14) = true := by decide +kernel

theorem rows_asked_closing_events_2 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 14 18) = true := by decide +kernel

theorem rows_asked_closing_events_3 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 32 20) = true := by decide +kernel

theorem rows_asked_closing_events : gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] (okay (reference _)) = true :=
  gathered_parts 14 18 rows_asked_closing_events_1 rows_asked_closing_events_2 (gathered_next 32 20 rows_asked_closing_events_3 (gathered_next 52 8 rows_asked_closing_events_4 (gathered_next 60 8 rows_asked_closing_events_5
    (gathered_next 68 12 rows_asked_closing_events_6 (gathered_next 80 16 rows_asked_closing_events_7 rows_asked_closing_events_8)))))

end Ern.Corpus.ControlFlow.Worlds
