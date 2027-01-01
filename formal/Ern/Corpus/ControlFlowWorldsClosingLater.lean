import Ern.Corpus.ControlFlowWorldsSignalled

/-!
# Control flow corpus: the events on the rows of a world, with a request during the closing (test module)

C-ECS (D.8.3, point 5): the conditions on the events of `rows_asked_closing`, the last five of the eight parts.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem rows_asked_closing_events_4 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 52 8) = true := by decide +kernel

theorem rows_asked_closing_events_5 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 60 8) = true := by decide +kernel

theorem rows_asked_closing_events_6 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 68 12) = true := by decide +kernel

theorem rows_asked_closing_events_7 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayPart (reference _) 80 16) = true := by decide +kernel

theorem rows_asked_closing_events_8 : (gather askedRows 0 (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0), (2, 67, 0), (0, 72, 1)]) askedRows.init [] some).any (okayFrom (reference _) 96) = true := by decide +kernel

end Ern.Corpus.ControlFlow.Worlds
