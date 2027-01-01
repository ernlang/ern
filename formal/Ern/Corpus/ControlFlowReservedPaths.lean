import Ern.Corpus.ControlFlowReserved
import Ern.Corpus.ControlFlowPaths

/-!
# Control flow corpus: the executions of a reserved source used again (test module)

The two executions of `ControlFlowReserved.program`, on both machines:

* `ask_fails`: the storage of `try` ends, then the reservation 8 of `x`; the `errdefer` writes `x`, whose place 9 still contains its value; the error is delivered. No O6 of `take` occurs;
* `ask_answers`: the reservation 8 is replaced by the O1 `Modify` of the direct move, after the last evaluation, and `take` receives `x`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Reserved

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- `uses` writes `x`, the place 9, and reserves it; then `ask` asks for its exchange, with the answer `b`. -/
def reserved (b : Bool) : List Event := [.enter [] 4, .write 1 3 [0], .derive 1 3 .observe, .derive 0 0 .modify, .enter [2, 3] 6, .write 4 4 [0], .write 7 9 [4], .derive 7 9 .observe, .open 3, .derive 2 3 .observe, .derive 9 10 .modify, .enter [10, 11] 4,
  .write 12 13 [0], .swap 3 b]

/-- The entry has ended, and has read the discriminant `v`. -/
def Over (v : Nat) (σ : Config (Ctl Θr Empty)) : Prop := standing σ = some (.completed, [0], 0) ∧ seenAt σ 21 = some (.data [v])

instance (v : Nat) (σ : Config (Ctl Θr Empty)) : Decidable (Over v σ) := by unfold Over; infer_instance

theorem ask_fails (m : Mach) : Walked program m (reserved false ++ [.write 13 16 [5], .write 13 15 [2], .move 13 14 11 10, .exit, .read 9 11, .move 9 12 6 8, .write 6 7 [2], .free 10, .release 8, .write 7 9 [6], .move 6 6 3 0, .exit, .read 0 1, .exit]) (Over 2) := by
  refine walked 127 [false] ?_
  decide +kernel

theorem ask_answers (m : Mach) : Walked program m (reserved true ++ [.write 13 16 [1], .write 13 15 [7], .move 13 14 11 10, .exit, .read 9 11, .read 9 12, .free 10, .release 8, .derive 7 9 .modify, .enter [14] 3, .write 15 17 [0], .move 14 9 16 18, .write 17 19 [1],
    .read 16 18, .read 17 19, .exit, .write 6 8 [1], .write 6 7 [7], .move 6 6 3 0, .exit, .read 0 1, .exit]) (Over 7) := by
  refine walked 149 [true] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Reserved
