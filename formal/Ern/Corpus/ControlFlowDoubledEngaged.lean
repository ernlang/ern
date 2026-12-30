import Ern.Corpus.ControlFlowDoubledEngagedEvents

/-!
# Control flow corpus: the batch that doubles, with a request after an engagement (test module)

C-NNE (D.8.3, point 4), for the program of `ControlFlowDoubledSignalled`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Doubled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events

-- The computations are made one after the other, for the memory.
set_option Elab.async false

/-- What is done after the reservations of the third launch. -/
def asked_after_ops : List (Nat × Stride) := [(0, .see 22 0), (1, .did (.write 12 23 [0])), (1, .store 22 [1]), (1, .finish), (0, .did (.read 8 20)), (0, .did (.write 8 20 [3])), (0, .did (.release 33)), (0, .did (.release 34)), (0, .did (.release 35)), (0, .did (.derive 15 13 .modify)), (0, .did (.derive 4 16 .modify)), (0, .did (.derive 7 19
    .modify)), (0, .launch 4 [32, 36, 37, 38] []), (4, .did (.write 39 26 [0])), (4, .did (.read 32 5)), (4, .did (.write 36 13 [10])), (4, .did (.write 37 16 [10])), (4, .did (.write 38 19 [1])), (4, .finish), (3, .did (.write 31 25 [0])), (3, .did (.read 24 3)), (3, .did (.write 28 11 [6])), (3,
    .did (.read 24 4)), (3, .did (.write 28 12 [8])), (3, .did (.write 29 15 [14])), (3, .did (.write 30 18 [1])), (3, .finish), (2, .did (.write 23 24 [0])), (2, .did (.read 16 1)), (2, .did (.write 20 8 [2])), (2, .did (.read 16 2)), (2, .did (.write 20 9 [4])), (2, .did (.write 21 14 [6])), (2,
    .did (.write 22 17 [1])), (2, .finish), (0, .join 4), (0, .join 3), (0, .join 2), (0, .see 22 1), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.release 15)), (0, .join 1), (0, .did (.read 9 21)), (0, .did .exit)]

theorem asked_after_first : (roam (asked₅ 3) .typed (phrases [(0, 249, 0)]) (asked₅ 3).init []).isSome = true := by decide +kernel

theorem asked_after_run : (glide (asked₅ 3) (phrases [(0, 249, 0)]) (asked₅ 3).init [] fun l τ => roam (asked₅ 3) .typed (phrases [(1, 9, 0), (0, 46, 0), (4, 24, 0), (3, 45, 0), (2, 45, 0), (0, 44, 1)]) τ l).map (fun t => (t.1.reverse, decide (standing t.2 = some (.completed, [0], 0)))) = some (openingAsked ++ asked_after_ops, true) := by decide +kernel

/-- **A request after the observation point of the third launch** (B7.15; B7.18): the launch is engaged and publishes its task, which is observed with the two others. The request is seen after the closing, and nothing is reduced. -/
theorem asked_after (m : Mach) : Realized (reference _) (asked₅ 3) m (openingAsked ++ asked_after_ops) fun σ => standing σ = some (.completed, [0], 0) :=
  charted_two (asked_formed _) [(0, 249, 0)] [(1, 9, 0), (0, 46, 0), (4, 24, 0), (3, 45, 0), (2, 45, 0), (0, 44, 1)] asked_after_first asked_after_run asked_after_events

end Ern.Corpus.ControlFlow.Doubled
