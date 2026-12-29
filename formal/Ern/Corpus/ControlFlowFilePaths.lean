import Ern.Corpus.ControlFlowFile
import Ern.Corpus.ControlFlowPaths

/-!
# Control flow corpus: the executions of the file of B5.6.3 (test module)

The four executions of the accepted program (`file_accepted`), on both machines, and the one that refuses the program without its inner block:

* `creation_fails`: nothing is registered, and no file exists;
* `store_fails`: the `errdefer` discards the file, which is still available, before the error is delivered;
* `close_fails`: the inner block has ended its registration before `close`, so no action selects the consumed file;
* `file_closed`: the success;
* `unblocked_refused`: without the inner block, the error of `close` selects `discard`, whose prologue asks for the O4 of the file that `close` has consumed: S1 §63.3 is the first condition that fails. So this program is accepted in no domain of facts, for any contracts of
  its functions (`unblocked_never`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.File

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- The entry gives the device and the destination to `uses`, which asks `create` for a file with the answer `b`. -/
def asked (b : Bool) : List Event := [.enter [] 4, .write 1 3 [0], .derive 1 3 .observe, .derive 0 0 .modify, .enter [2, 3] 6, .write 4 4 [0], .open 3, .derive 2 3 .observe, .derive 8 10 .modify, .enter [9, 10] 4, .write 11 13 [0], .swap 3 b]

/-- The open file goes to its place 9; then `store` asks for its exchange, with the answer `b`. The reservation 14 of the file has been replaced. -/
def stored (b : Bool) : List Event := asked true ++ [.write 12 16 [99], .write 12 15 [7], .move 12 14 10 10, .exit, .read 8 11, .move 8 12 7 9, .free 10, .open 3, .derive 7 9 .observe, .derive 2 3 .observe, .release 14, .derive 7 9 .modify, .derive 13 17 .modify,
  .enter [16, 15, 17] 5, .write 18 20 [0], .write 19 21 [8], .read 16 9, .read 19 21, .swap 3 b]

/-- `close` takes the file to its own place 29, empties it, then asks for its exchange, with the answer `b`. -/
def closed (b : Bool) : List Event := stored true ++ [.write 20 24 [1], .write 20 23 [7], .move 20 22 17 17, .exit, .read 13 18, .free 17, .open 3, .derive 7 9 .observe, .derive 2 3 .observe, .release 22, .derive 7 9 .modify, .derive 21 25 .modify,
  .enter [24, 23, 25] 5, .write 26 28 [0], .move 24 9 27 29, .write 27 29 [0], .swap 3 b]

/-- The entry has ended, and has read the discriminant `v`. -/
def Over (v : Nat) (σ : Config (Ctl Θf Empty)) : Prop := standing σ = some (.completed, [0], 0) ∧ seenAt σ 21 = some (.data [v])

instance (v : Nat) (σ : Config (Ctl Θf Empty)) : Decidable (Over v σ) := by unfold Over; infer_instance

theorem creation_fails (m : Mach) : Walked (program true) m (asked false ++ [.write 12 16 [5], .write 12 15 [2], .move 12 14 10 10, .exit, .read 8 11, .move 8 12 6 8, .write 6 7 [2], .free 10, .move 6 6 3 0, .exit, .read 0 1, .exit]) (Over 2) := by
  refine walked 102 [false] ?_
  decide +kernel

/-- The payload of the error is in `P` (the place 8) before the storage 17 ends; then `discard` takes the file, and discharges its duty; the delivery follows. -/
theorem store_fails (m : Mach) : Walked (program true) m (stored false ++ [.write 20 24 [6], .write 20 23 [2], .move 20 22 17 17, .exit, .read 13 18, .move 13 19 6 8, .write 6 7 [2], .free 17, .derive 7 9 .observe, .release 21, .derive 7 9 .modify,
    .enter [22] 2, .write 23 25 [0], .move 22 9 24 26, .write 24 26 [0], .exit, .move 6 6 3 0, .exit, .read 0 1, .exit]) (Over 2) := by
  refine walked 222 [true, false] ?_
  decide +kernel

theorem close_fails (m : Mach) : Walked (program true) m (closed false ++ [.write 28 32 [8], .write 28 31 [2], .move 28 30 25 25, .exit, .read 21 26, .move 21 27 6 8, .write 6 7 [2], .free 25, .move 6 6 3 0, .exit, .read 0 1, .exit]) (Over 2) := by
  refine walked 261 [true, true, false] ?_
  decide +kernel

theorem file_closed (m : Mach) : Walked (program true) m (closed true ++ [.write 28 32 [1], .write 28 31 [7], .move 28 30 25 25, .exit, .read 21 26, .free 25, .write 6 8 [1], .write 6 7 [7], .move 6 6 3 0, .exit, .read 0 1, .exit]) (Over 7) := by
  refine walked 261 [true, true, true] ?_
  decide +kernel

/-- **Without the inner block** (B5.6.3), the registration is still there when `close` fails: `discard` is entered, and the O4 of the consumed file to its frame is refused, since its source is not initialized any more (S1 §63.3); all the previous conditions hold. -/
theorem unblocked_refused (m : Mach) : Walked (program false) m (closed false ++ [.write 28 32 [8], .write 28 31 [2], .move 28 30 25 25, .exit, .read 21 26, .move 21 27 6 8, .write 6 7 [2], .free 25, .derive 7 9 .observe, .release 29, .derive 7 9 .modify,
    .enter [30] 2, .write 31 33 [0]]) (Refuses (program false) (.move 30 9 32 34) (63, 3, 1)) := by
  refine walked 271 [true, true, false] ?_
  decide +kernel

/-- **No acceptance** (B1.7; B5.6.3): no domain of facts, and no contracts of the functions, accept the program without its inner block. -/
theorem unblocked_never (m : Mach) (D : Dom Θf Empty) : ¬ SafeAccepted D (Ext.empty Θf) m (program false) := never_accepted (unblocked_refused m) rfl D

/-- What holds of the accepted program on every execution: no request is refused, and no O14 fails (`accepted_run`). -/
theorem file_safe (m : Mach) {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ : Config (Ctl Θf Empty)} (hr : Run (Step (program true) (Ext.empty Θf) m) (.running (program true).init) h (.running σ)) : ¬ Pending (program true) (Ext.empty Θf) σ 0 .reject :=
  (accepted_run (file_accepted m) hr (accepted_unlaunched (file_accepted m) (fun _ => rfl) hr)).1

end Ern.Corpus.ControlFlow.File
