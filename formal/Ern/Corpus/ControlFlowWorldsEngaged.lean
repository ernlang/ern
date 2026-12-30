import Ern.Corpus.ControlFlowWorldsEngagedEvents

/-!
# Control flow corpus: the rows of a world, with a request after an engagement (test module)

C-ECS (D.8.3, point 4; B7.15; B7.18), for the program of `ControlFlowWorldsSignalled`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem rows_asked_after_first : (roam askedRows .typed (phrases [(0, 201, 0)]) askedRows.init []).isSome = true := by decide +kernel

/-- What is done after the reservations of the third launch. -/
def rows_asked_after_ops : List (Nat × Stride) := [(0, .see 30 0), (1, .did (.write 9 31 [0])), (1, .store 30 [1]), (1, .finish), (0, .did (.release 26)), (0, .did (.release 27)), (0, .did (.derive 12 14 .modify)), (0, .did (.derive 4 25 .modify)), (0, .launch 4 [25, 28, 29] []), (4, .did (.write 30 34 [0])), (4, .did (.read 28 14)), (4, .did
    (.read 25 5)), (4, .did (.write 28 14 [5])), (4, .did (.read 29 26)), (4, .did (.write 29 26 [1])), (4, .did (.read 29 27)), (4, .did (.write 29 27 [1])), (4, .finish), (3, .did (.write 24 33 [0])), (3, .did (.read 22 12)), (3, .did (.read 19 3)), (3, .did (.write 22 12 [3])), (3, .did (.read 22
    13)), (3, .did (.read 19 4)), (3, .did (.write 22 13 [4])), (3, .did (.read 23 23)), (3, .did (.write 23 23 [12])), (3, .did (.read 23 24)), (3, .did (.write 23 24 [2])), (3, .finish), (2, .did (.write 18 32 [0])), (2, .did (.read 16 9)), (2, .did (.read 13 1)), (2, .did (.write 16 9 [1])), (2,
    .did (.read 16 10)), (2, .did (.read 13 2)), (2, .did (.write 16 10 [2])), (2, .did (.read 17 20)), (2, .did (.write 17 20 [3])), (2, .did (.read 17 21)), (2, .did (.write 17 21 [1])), (2, .finish), (0, .join 4), (0, .join 3), (0, .join 2), (0, .did (.release 10)), (0, .did (.release 11)), (0,
    .did (.release 12)), (0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1])), (0, .see 30 1), (0, .join 1)]

theorem rows_asked_after_run : (glide askedRows (phrases [(0, 201, 0)]) askedRows.init [] fun l τ => roam askedRows .typed (phrases [(1, 9, 0), (0, 28, 0), (4, 46, 0), (3, 67, 0), (2, 67, 0), (0, 73, 1)]) τ l).map (fun t => (t.1.reverse, decide (left t.2 = ([some 1, some 2, some 3, some 4, some 5], [some 15, some 1], [some 2, some 0])))) = some (openingRows ++ rows_asked_after_ops, true) := by decide +kernel

/-- **A request after the observation point of the third launch** (B7.15; B7.18): the task is published, and the three are observed. The rows and the words are those of three successes; the request is seen before the commands, and none is applied. -/
theorem rows_asked_after (m : Mach) : Realized (reference _) askedRows m (openingRows ++ rows_asked_after_ops) fun σ => left σ = ([some 1, some 2, some 3, some 4, some 5], [some 15, some 1], [some 2, some 0]) :=
  charted_two asked_rows_formed [(0, 201, 0)] [(1, 9, 0), (0, 28, 0), (4, 46, 0), (3, 67, 0), (2, 67, 0), (0, 73, 1)] rows_asked_after_first rows_asked_after_run rows_asked_after_events

end Ern.Corpus.ControlFlow.Worlds
