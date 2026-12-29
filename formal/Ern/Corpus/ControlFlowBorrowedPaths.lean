import Ern.Corpus.ControlFlowBorrowed
import Ern.Corpus.ControlFlowPaths

/-!
# Control flow corpus: the executions of a borrowed result (test module)

* `lent_reanchored`: after the O7 of `lend`, its value is in the storage of the match, and the dependence that it had on the ended authority 6 of the callee is on the borrow 4 of the client (S1 §73.4);
* `lent_read`: the client reads the value, ends it, ends its borrow, and writes the source;
* `lend_fails`: the error depends on nothing: the borrow ends, and the source is written;
* `early_refused`: with the end of the borrow before that of the value, the O3 is refused, for its dependent (S1 §62.4), after all its other conditions. So this program is accepted in no domain of facts (`early_never`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Borrowed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- The client writes `x`, the place 2, and borrows it by the authority 4; then `lend` asks for its exchange, with the answer `b`. -/
def called (b : Bool) : List Event := [.enter [] 4, .write 0 0 [0], .write 3 3 [0], .write 2 2 [4], .derive 2 2 .observe, .open 3, .derive 4 2 .observe, .derive 3 3 .observe, .derive 5 4 .modify, .enter [6, 7, 8] 5, .write 9 7 [0], .read 6 2, .swap 3 b]

/-- `lend` ties its value to the authority 6 that it has received, and gives it. -/
def given : List Event := called true ++ [.write 11 11 [4], .depend 11 6, .move 11 11 10 10, .write 10 9 [7], .move 10 8 8 4, .exit]

def Over (σ : Config (Ctl Θb Empty)) : Prop := standing σ = some (.completed, [0], 0)

instance (σ : Config (Ctl Θb Empty)) : Decidable (Over σ) := by unfold Over; infer_instance

theorem lent_reanchored (m : Mach) : Walked (program .after) m given fun σ => standing σ = some (.entry, [1, 0], 0) ∧ σ.st.S.D 6 = [4] ∧ (σ.st.S.A[6]?).map (·.active) = some false ∧ σ.st.S.I 6 = .init := by
  refine walked 71 [true] ?_
  decide +kernel

theorem lent_read (m : Mach) : Walked (program .after) m (given ++ [.read 5 5, .read 5 6, .endV 6, .free 4, .release 4, .write 2 2 [9], .exit]) Over := by
  refine walked 93 [true] ?_
  decide +kernel

theorem lend_fails (m : Mach) : Walked (program .after) m (called false ++ [.write 10 10 [5], .write 10 9 [2], .move 10 8 8 4, .exit, .read 5 5, .free 4, .release 4, .write 2 2 [9], .exit]) Over := by
  refine walked 83 [false] ?_
  decide +kernel

theorem early_refused (m : Mach) : Walked (program .before) m (given ++ [.read 5 5, .read 5 6]) (Refuses (program .before) (.release 4) (62, 4, 1)) := by
  refine walked 82 [true] ?_
  decide +kernel

theorem early_never (m : Mach) (D : Dom Θb Empty) : ¬ SafeAccepted D (Ext.empty Θb) m (program .before) := never_accepted (early_refused m) nofun nofun D

end Ern.Corpus.ControlFlow.Borrowed
