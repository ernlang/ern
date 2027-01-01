import Ern.Corpus.ControlFlowWorldsSignalled

/-!
# Control flow corpus: the first part of an execution on the rows of a world (test module)

C-ECS (D.8.3, point 4): the first part of `rows_asked_closing`, with the conditions of each transition.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem rows_asked_closing_first : (roam askedRows .typed (phrases [(0, 229, 0), (4, 46, 0), (0, 1, 0), (1, 9, 0), (3, 67, 0)]) askedRows.init []).isSome = true := by decide +kernel

end Ern.Corpus.ControlFlow.Worlds
