import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowDoubledCut

/-!
# Control flow corpus: the batch on the rows of a world, waiting or stopped (test module)

C-ECS (D.8.3, point 4).

* `rows_waiting`: the closing asks for the end of a task that is alive: the observation is legal and not enabled, and its supports stay;
* `rows_halted`: a global stop by a task after a write: the rows keep what is written, nothing is marked in the words, no command is applied, and nothing is observed nor ended after it;
* `halted_batch_ordered`, `rows_halted_ordered`: the events before the two stops, for this batch and for the one that doubles.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Severed

/-- **An observation that is not enabled yet** (S2 C8, C47; B1.3): the closing asks for the end of the last task, which is alive. The accesses 22, 25 and 26 of this task and those of the O2 stay. -/
theorem rows_waiting (m : Mach) : Strolled (rows (crew.map (·.F))) m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ launch₆ 2) fun σ => waiting₅ (rows (crew.map (·.F))) σ = some 3 ∧ (JoinLegal σ.st.S 0 3 ∧ ¬ JoinEnabled σ.st.S 3) ∧ ∀ i ∈ [7, 8, 9, 22, 25, 26], σ.st.S.flat.Active i :=
  roamed [(0, 195, 0)] (by decide +kernel)

/-- The task that stops the program after its first write (B1-D01). -/
def trappingRows (i : Nat) : Func (Θo Φ₀) Empty := { faultyOf i with body := series (leaves₂ ++ addRow (.var 21) i ++ [.trap]) }

/-- The batch where the first task does so. -/
def haltedRows : Program (Θo Φ₀) Empty := rows [trappingRows 1, rowsOf 3 12 2, rowOf 1]

/-- **A global stop** (B1-D01; B5.9; B8.2.2): the third task has ended and is observed, the second one has read its first row, and the first one stops the program after its first write. The rows 1 and 5 stay, no word is marked, the entity is where it was; the entry still asks for the end of the second task, whose accesses are active. -/
theorem rows_halted (m : Mach) : Halted haltedRows m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ launch₆ 2 ++ [(3, .did (.write 27 32 [0])), (3, .did (.read 25 14)), (3, .did (.read 22 5)), (3, .did (.write 25 14 [5])), (3, .did (.read 26 26)), (3, .did (.write 26 26 [1])), (3, .did (.read 26 27)), (3, .did (.write 26 27 [1])), (3, .finish), (0, .join 3), (2, .did (.write 21 31 [0])), (2, .did (.read 19
    12)), (2, .did (.read 16 3)), (1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1]))]) fun σ => seen₆ σ = ([some 1, some 0, some 0, some 0, some 5], [some 0], [some 0, some 0], [some 2, some 0]) ∧ waiting₅ haltedRows σ = some 2 ∧
      (lifeOf σ.st.S 1 = some .live ∧ lifeOf σ.st.S 2 = some .live) ∧ ∀ i ∈ [7, 8, 9, 10, 13, 14, 16, 19, 20], σ.st.S.flat.Active i :=
  halted (roamed [(0, 195, 0), (3, 46, 0), (0, 7, 0), (2, 30, 0), (1, 27, 0)] (by decide +kernel))

/-! ## The events before the two stops (D.8.3, point 5) -/

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem halted_batch_events : (gather trapped 0 (phrases [(0, 262, 0), (2, 20, 0), (3, 24, 0), (0, 7, 0), (1, 21, 0)]) trapped.init [] some).any (okay (reference _)) = true := by decide +kernel

/-- **The events of `halted_batch`, up to the stop**: each condition of S2 on this history holds. The stop adds none. -/
theorem halted_batch_ordered (m : Mach) : Realized (reference _) trapped m (engaged₅ ++ [(2, .did (.write 28 23 [0])), (2, .did (.read 21 3)), (2, .did (.write 25 11 [6])), (3, .did (.write 36 24 [0])), (3, .did (.read 29 5)), (3, .did (.write 33 13 [10])), (3, .did (.write 34 16 [10])), (3, .did (.write 35 19 [1])), (3, .finish), (0, .join 3),
    (1, .did (.write 20 22 [0])), (1, .did (.read 13 1)), (1, .did (.write 17 8 [2]))]) fun σ => waiting₅ trapped σ = some 2 :=
  charted (init_of rfl fun _ => rfl) [(0, 262, 0), (2, 20, 0), (3, 24, 0), (0, 7, 0), (1, 21, 0)] (by decide +kernel) (gathered halted_batch_events)

theorem rows_halted_events : (gather haltedRows 0 (phrases [(0, 195, 0), (3, 46, 0), (0, 7, 0), (2, 30, 0), (1, 27, 0)]) haltedRows.init [] some).any (okay (reference _)) = true := by decide +kernel

/-- **The events of `rows_halted`, up to the stop.** -/
theorem rows_halted_ordered (m : Mach) : Realized (reference _) haltedRows m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ launch₆ 2 ++ [(3, .did (.write 27 32 [0])), (3, .did (.read 25 14)), (3, .did (.read 22 5)), (3, .did (.write 25 14 [5])), (3, .did (.read 26 26)), (3, .did (.write 26 26 [1])), (3, .did (.read 26 27)), (3, .did (.write 26 27 [1])), (3, .finish), (0, .join 3), (2, .did (.write 21 31 [0])), (2, .did (.read 19
    12)), (2, .did (.read 16 3)), (1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1]))]) fun σ => waiting₅ haltedRows σ = some 2 :=
  charted (rows_formed _ _) [(0, 195, 0), (3, 46, 0), (0, 7, 0), (2, 30, 0), (1, 27, 0)] (by decide +kernel) (gathered rows_halted_events)

end Ern.Corpus.ControlFlow.Worlds
