import Ern.Corpus.ControlFlowBatched

/-!
# Control flow corpus: the executions of a batch of three tasks (test module)

One execution of the machine for each outcome of `ControlFlowBatched.lean`: three successes, in two interleavings; the failure of a task; the request to stop seen between two launches; the shortage at the third admission. And two uses of each public contract.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Batched

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## The outcomes -/

set_option maxRecDepth 4000 in
/-- The events of `batch_reduces` are in order. -/
theorem batch_reduces_events : gather (program 3 7) 0 (phrases [(0, 245, 0), (3, 28, 0), (2, 37, 0), (1, 36, 0), (0, 68, 0)]) (program 3 7).init [] (okay (reference _)) = true := by decide +kernel

/-- **Three successes** (B7.35, steps 6 and 7): the creator has launched the three tasks before they run, the last one first; the closing observes the three ends, and the sum of the results is 21. -/
theorem batch_reduces (m : Mach) : Realized (reference _) (program 3 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)),
      (0, .did (.write 6 19 [2])), (0, .did (.release 20)), (0, .did (.release 21)), (0, .did (.derive 9 6 .modify)), (0, .did (.derive 4 13 .modify)), (0, .launch 2 [18, 19, 22, 23] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 9 .observe)), (0, .did (.derive 5 16 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [3])), (0, .did (.release 27)), (0, .did (.release 28)), (0, .did (.derive 5 16 .modify)),
      (0, .launch 3 [25, 26, 10, 29] []), (3, .did (.write 30 23 [0])), (3, .did (.read 25 1)), (3, .did (.write 10 9 [7])), (3, .did (.write 29 17 [7])), (3, .see 0 0), (3, .did (.write 29 18 [0])), (3, .finish), (2, .did (.write 24 22 [0])),
      (2, .did (.read 18 1)), (2, .did (.write 22 7 [7])), (2, .did (.write 22 8 [7])), (2, .did (.write 23 14 [7])), (2, .see 0 0), (2, .did (.write 23 15 [0])), (2, .finish), (1, .did (.write 17 21 [0])), (1, .did (.read 11 1)), (1, .did (.write 15 4 [7])),
      (1, .did (.write 15 5 [7])), (1, .did (.write 16 11 [7])), (1, .did (.write 16 12 [0])), (1, .store 0 [1]), (1, .finish), (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.read 3 12)), (0, .did (.read 4 15)), (0, .did (.read 5 18)),
      (0, .did (.read 3 11)), (0, .did (.read 4 14)), (0, .did (.read 5 17)), (0, .did (.write 7 20 [21])), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 7 20)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 88 = some (.data [21]) ∧ σ.st.S.C.length = 4 := by
  refine charted (program_formed _ _) [(0, 245, 0), (3, 28, 0), (2, 37, 0), (1, 36, 0), (0, 68, 0)] ?_ batch_reduces_events
  decide +kernel

set_option maxRecDepth 4000 in
/-- The events of `batch_overlaps` are in order. -/
theorem batch_overlaps_events : gather (program 3 7) 0 (phrases [(0, 118, 0), (1, 14, 0), (0, 127, 0), (2, 37, 0), (3, 28, 0), (1, 22, 0), (0, 68, 0)]) (program 3 7).init [] (okay (reference _)) = true := by decide +kernel

/-- The first task has written a part of its block before the second launch, and ends after the two others. -/
theorem batch_overlaps (m : Mach) : Realized (reference _) (program 3 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0), (1, .did (.write 17 21 [0])), (1, .did (.read 11 1)), (1, .did (.write 15 4 [7])), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)),
      (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [2])), (0, .did (.release 20)), (0, .did (.release 21)), (0, .did (.derive 9 6 .modify)), (0, .did (.derive 4 13 .modify)),
      (0, .launch 2 [18, 19, 22, 23] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 9 .observe)), (0, .did (.derive 5 16 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [3])),
      (0, .did (.release 27)), (0, .did (.release 28)), (0, .did (.derive 5 16 .modify)), (0, .launch 3 [25, 26, 10, 29] []), (2, .did (.write 24 22 [0])), (2, .did (.read 18 1)), (2, .did (.write 22 7 [7])), (2, .did (.write 22 8 [7])),
      (2, .did (.write 23 14 [7])), (2, .see 0 0), (2, .did (.write 23 15 [0])), (2, .finish), (3, .did (.write 30 23 [0])), (3, .did (.read 25 1)), (3, .did (.write 10 9 [7])), (3, .did (.write 29 17 [7])), (3, .see 0 0), (3, .did (.write 29 18 [0])),
      (3, .finish), (1, .did (.write 15 5 [7])), (1, .did (.write 16 11 [7])), (1, .did (.write 16 12 [0])), (1, .store 0 [1]), (1, .finish), (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.read 3 12)), (0, .did (.read 4 15)), (0, .did (.read 5 18)),
      (0, .did (.read 3 11)), (0, .did (.read 4 14)), (0, .did (.read 5 17)), (0, .did (.write 7 20 [21])), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 7 20)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 88 = some (.data [21]) := by
  refine charted (program_formed _ _) [(0, 118, 0), (1, 14, 0), (0, 127, 0), (2, 37, 0), (3, 28, 0), (1, 22, 0), (0, 68, 0)] ?_ batch_overlaps_events
  decide +kernel

set_option maxRecDepth 4000 in
/-- The events of `batch_fails` are in order. -/
theorem batch_fails_events : gather (program 3 7) 0 (phrases [(0, 245, 0), (3, 28, 0), (1, 36, 0), (2, 37, 1), (0, 49, 0)]) (program 3 7).init [] (okay (reference _)) = true := by decide +kernel

/-- **A task fails** (B7.35, step 5): the second one sees the request at its control. The three tasks are awaited all the same, and nothing is reduced. -/
theorem batch_fails (m : Mach) : Realized (reference _) (program 3 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)),
      (0, .did (.write 6 19 [2])), (0, .did (.release 20)), (0, .did (.release 21)), (0, .did (.derive 9 6 .modify)), (0, .did (.derive 4 13 .modify)), (0, .launch 2 [18, 19, 22, 23] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 9 .observe)), (0, .did (.derive 5 16 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [3])), (0, .did (.release 27)), (0, .did (.release 28)), (0, .did (.derive 5 16 .modify)),
      (0, .launch 3 [25, 26, 10, 29] []), (3, .did (.write 30 23 [0])), (3, .did (.read 25 1)), (3, .did (.write 10 9 [7])), (3, .did (.write 29 17 [7])), (3, .see 0 0), (3, .did (.write 29 18 [0])), (3, .finish), (1, .did (.write 17 21 [0])),
      (1, .did (.read 11 1)), (1, .did (.write 15 4 [7])), (1, .did (.write 15 5 [7])), (1, .did (.write 16 11 [7])), (1, .did (.write 16 12 [0])), (1, .store 0 [1]), (1, .finish), (2, .did (.write 24 22 [0])), (2, .did (.read 18 1)),
      (2, .did (.write 22 7 [7])), (2, .did (.write 22 8 [7])), (2, .did (.write 23 14 [7])), (2, .see 0 1), (2, .did (.write 23 15 [1])), (2, .finish), (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.read 3 12)), (0, .did (.read 4 15)),
      (0, .did (.write 7 20 [1])), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 7 20)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 88 = some (.data [1]) := by
  refine charted (program_formed _ _) [(0, 245, 0), (3, 28, 0), (1, 36, 0), (2, 37, 1), (0, 49, 0)] ?_ batch_fails_events
  decide +kernel

set_option maxRecDepth 4000 in
/-- The events of `batch_stops` are in order. -/
theorem batch_stops_events : gather (program 3 7) 0 (phrases [(0, 109, 0), (1, 36, 0), (0, 48, 1)]) (program 3 7).init [] (okay (reference _)) = true := by decide +kernel

/-- **The request is seen between two launches**: the first task has raised it. Only this task has been launched, and only it is awaited; the three accesses of the O2 are ended. -/
theorem batch_stops (m : Mach) : Realized (reference _) (program 3 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (1, .did (.write 17 21 [0])), (1, .did (.read 11 1)), (1, .did (.write 15 4 [7])), (1, .did (.write 15 5 [7])), (1, .did (.write 16 11 [7])), (1, .did (.write 16 12 [0])),
      (1, .store 0 [1]), (1, .finish), (0, .see 0 1), (0, .join 1), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.release 10)), (0, .did (.write 7 20 [2])), (0, .did (.read 7 20)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 88 = some (.data [2]) ∧ σ.st.S.C.length = 2 := by
  refine charted (program_formed _ _) [(0, 109, 0), (1, 36, 0), (0, 48, 1)] ?_ batch_stops_events
  decide +kernel

set_option maxRecDepth 4000 in
/-- The events of `batch_short` are in order. -/
theorem batch_short_events : gather (program 2 7) 0 (phrases [(0, 231, 0), (2, 37, 0), (1, 36, 0), (0, 34, 0)]) (program 2 7).init [] (okay (reference _)) = true := by decide +kernel

/-- **Shortage at the admission of the third launch** (B7.4): the reservations of this launch are ended, no task has been created for it, and the two others are awaited. -/
theorem batch_short (m : Mach) : Realized (reference _) (program 2 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)),
      (0, .did (.write 6 19 [2])), (0, .did (.release 20)), (0, .did (.release 21)), (0, .did (.derive 9 6 .modify)), (0, .did (.derive 4 13 .modify)), (0, .launch 2 [18, 19, 22, 23] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 9 .observe)), (0, .did (.derive 5 16 .observe)), (0, .did (.read 6 19)), (0, .did (.release 28)), (0, .did (.release 27)), (0, .did (.release 26)), (0, .did (.release 25)),
      (2, .did (.write 24 22 [0])), (2, .did (.read 18 1)), (2, .did (.write 22 7 [7])), (2, .did (.write 22 8 [7])), (2, .did (.write 23 14 [7])), (2, .see 0 0), (2, .did (.write 23 15 [0])), (2, .finish), (1, .did (.write 17 21 [0])), (1, .did (.read 11 1)),
      (1, .did (.write 15 4 [7])), (1, .did (.write 15 5 [7])), (1, .did (.write 16 11 [7])), (1, .did (.write 16 12 [0])), (1, .store 0 [1]), (1, .finish), (0, .join 2), (0, .join 1), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.release 10)),
      (0, .did (.write 7 20 [3])), (0, .did (.read 7 20)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 88 = some (.data [3]) ∧ σ.st.S.C.length = 3 := by
  refine charted (program_formed _ _) [(0, 231, 0), (2, 37, 0), (1, 36, 0), (0, 34, 0)] ?_ batch_short_events
  decide +kernel

/-! ### Two uses of each contract -/

/-- The state before the first creation, for the input 7. -/
theorem first_ready (m : Mach) : Strolled (program 3 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify))] fun σ => launchedBy (program 3 7) σ 0 = some (16, [(0, .desig 11 1), (1, .desig 12 0), (2, .desig 15 3), (3, .desig 16 10)]) ∧ σ.st.V 1 = some 7 := by
  refine roamed [(0, 108, 0)] ?_
  decide +kernel

/-- The state before the third creation, for the input 7. -/
theorem last_ready (m : Mach) : Strolled (program 3 7) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)),
      (0, .did (.write 6 19 [2])), (0, .did (.release 20)), (0, .did (.release 21)), (0, .did (.derive 9 6 .modify)), (0, .did (.derive 4 13 .modify)), (0, .launch 2 [18, 19, 22, 23] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 9 .observe)), (0, .did (.derive 5 16 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [3])), (0, .did (.release 27)), (0, .did (.release 28)), (0, .did (.derive 5 16 .modify))] fun σ => launchedBy (program 3 7) σ 0 = some (18, [(0, .desig 25 1), (1, .desig 26 0), (2, .desig 10 9), (3, .desig 29 16)]) ∧ σ.st.V 1 = some 7 := by
  refine roamed [(0, 235, 0)] ?_
  decide +kernel

/-- The state before the first creation, for the input 9. -/
theorem first_ready_other (m : Mach) : Strolled (program 3 9) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [9])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify))] fun σ => launchedBy (program 3 9) σ 0 = some (16, [(0, .desig 11 1), (1, .desig 12 0), (2, .desig 15 3), (3, .desig 16 10)]) ∧ σ.st.V 1 = some 9 := by
  refine roamed [(0, 108, 0)] ?_
  decide +kernel

/-- The state before the third creation, for the input 9. -/
theorem last_ready_other (m : Mach) : Strolled (program 3 9) m [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [9])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])), (0, .did (.write 2 9 [0])),
      (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])), (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)),
      (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)),
      (0, .did (.write 6 19 [2])), (0, .did (.release 20)), (0, .did (.release 21)), (0, .did (.derive 9 6 .modify)), (0, .did (.derive 4 13 .modify)), (0, .launch 2 [18, 19, 22, 23] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 9 .observe)), (0, .did (.derive 5 16 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [3])), (0, .did (.release 27)), (0, .did (.release 28)), (0, .did (.derive 5 16 .modify))] fun σ => launchedBy (program 3 9) σ 0 = some (18, [(0, .desig 25 1), (1, .desig 26 0), (2, .desig 10 9), (3, .desig 29 16)]) ∧ σ.st.V 1 = some 9 := by
  refine roamed [(0, 235, 0)] ?_
  decide +kernel

/-- **The preconditions of the contracts have distinct uses** (B7.1; B7.3): the same operands, on states where the input has distinct contents. The contract of the first task is that of the second one too. -/
theorem batch_uses : (∃ t st t' st', pairing.Enlisted Φ (pairing.sense t st) 0 t st ∧ pairing.Enlisted Φ (pairing.sense t' st') 0 t' st' ∧ st.V 1 = some 7 ∧ st'.V 1 = some 9) ∧
    ∃ t st t' st', ending.Enlisted Φ (ending.sense t st) 0 t st ∧ ending.Enlisted Φ (ending.sense t' st') 0 t' st' ∧ st.V 1 = some 7 ∧ st'.V 1 = some 9 := by
  have a₁ := batch_accepted (n := 3) (x := 7) (.inl ⟨rfl, rfl⟩) .typed
  have a₂ := batch_accepted (n := 3) (x := 9) (.inr (.inl ⟨rfl, rfl⟩)) .typed
  constructor
  · obtain ⟨t, st, h₁, -, h₂⟩ := used a₁ (ψ := fun st => st.V 1 = some 7) (c := 0) (f := 16) (first_ready .typed) (K := pairing) rfl
    obtain ⟨t', st', h₁', -, h₂'⟩ := used a₂ (ψ := fun st => st.V 1 = some 9) (c := 0) (f := 16) (first_ready_other .typed) (K := pairing) rfl
    exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩
  · obtain ⟨t, st, h₁, -, h₂⟩ := used a₁ (ψ := fun st => st.V 1 = some 7) (c := 0) (f := 18) (last_ready .typed) (K := ending) rfl
    obtain ⟨t', st', h₁', -, h₂'⟩ := used a₂ (ψ := fun st => st.V 1 = some 9) (c := 0) (f := 18) (last_ready_other .typed) (K := ending) rfl
    exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩

end Ern.Corpus.ControlFlow.Batched
