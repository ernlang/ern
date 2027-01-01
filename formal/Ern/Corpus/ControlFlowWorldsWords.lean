import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowBarred
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the word of flags that two blocks of rows share (test module)

C-ECS (C.1; D.8.3, point 3; S1 §60–62; S2 C4). The rows of the blocks 0 and 1 are disjoint, and their flags are in one ordinary word.

* `shared_word_refused`: an O2 whose blocks have their rows and their word: the word is in two of them, and O2.3 refuses it. Without the words the same division is legal: it is the one of `rows`;
* `missing_word_refused`: a task that has the word by observation only asks to write it: the first exercise that its contract does not declare is illegal;
* `lent_word_refused`: the word of the block 0 is yielded with its modification; the launch of the block 1 cannot even reserve it: the need of the entry is not covered;
* `owned_runs`: one owner for each word: the blocks 0 and 2 go together, and the block 1, which has the word of the block 0, starts after the observation of its task. The marks are the same, with less work at once.

The three refusals hold for all public terms. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled

/-- Each block with its rows and its word. -/
def sharing : Program (Θo Φ₀) Empty := world (crew.map (·.F)) [once (.split (.var 2) [[.var 30, .var 53], [.var 31, .var 53], [.var 32, .var 54]]) (some 33)]

/-- `mark(x, b, f)`: the row is written, then the word, which the signature gives by observation. -/
def undeclared : Func (Θo Φ₀) Empty where
  name := 66
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 11] }
  body := series [once (.write (.var 10) (datum 5)), once (.write (.var 11) (datum 1))]

/-- Its launch on the last row and on the second word. -/
def omitting : Program (Θo Φ₀) Empty := world [undeclared] [Launch.plan undeclared.sig { site := { fn := .code 66, site := 1, args := [{ param := 0, opd := .var 32, held := 140, taken := 141 }, { param := 1, opd := .var 54, held := 142, taken := 143 }] }, task := 25 }, once (.join (.var 25))]

/-- A task on the two rows from the row `i`, which marks them in the word of flags itself. -/
def marker (i bits : Nat) : Func (Θo Φ₀) Empty where
  name := 70 + i
  sig := { params := [⟨.observe, five⟩, ⟨.modify, twin⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 11, 12] }
  body := series (leaves₂ ++ addRow (.var 21) i ++ addRow (.var 22) (i + 1) ++ markRows (.var 12) bits)

/-- The same on the last row. -/
def lastMarker : Func (Θo Φ₀) Empty where
  name := 75
  sig := { params := [⟨.observe, five⟩, ⟨.modify, leaf⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 11, 12] }
  body := series (addRow (.var 11) 5 ++ markRows (.var 12) 1)

/-- The tasks `is` with the words of their blocks: the word 0 for the blocks 0 and 1, the word 1 for the block 2. -/
def giving (is : List Nat) : Plan (Θo Φ₀) Empty := .scope { id := 1, names := [25, 26, 27] } (series (is.flatMap fun i => [Launch.sealed (if i = 2 then lastMarker.sig else (marker 1 3).sig) { site := { fn := .code (71 + 2 * i), site := 1 + i, args := [{ param := 0, opd := .var 1, held := 140 + 10 * i, taken := 141 + 10 * i }, { param := 1, opd := .nth 33 i, held := 142 + 10 * i, taken := 143 + 10 * i }, { param := 2, opd := .var (53 + i / 2), held := 144 + 10 * i, taken := 145 + 10 * i }] }, task := 25 + i }, .register (awaiting₆ (Φ := Φ₀) i).1 (awaiting₆ (Φ := Φ₀) i).2]))

/-- The blocks 0 and 1 are launched together, each with its word. -/
def lending : Program (Θo Φ₀) Empty := world [marker 1 3, marker 3 12] [dividing₆, giving [0, 1]]

/-- One owner for each word: the block 1 is launched after the closing that observes the task of the block 0. -/
def owned : Program (Θo Φ₀) Empty := world [marker 1 3, marker 3 12, lastMarker] ([dividing₆, giving [0, 2], giving [1]] ++ giveBack₆)

/-! ## The verdicts -/

/-- **The word of two blocks** (S1 §61, O2.3): the rows of the blocks are disjoint, and the word is in two regions. No public terms accept this program. -/
theorem shared_word_refused (m : Mach) (N : Concert (Θo Φ₀) Empty) (D : Roster → Dom (Θo Φ₀) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ₀)) m sharing :=
  refused (c := 0) (l := opening₆.take 22) (roamed [(0, 64, 0)] (by decide +kernel)) N D

/-- **A word that the contract does not declare** (S1 §67; S2 C30): the write of the row is legal, that of the word is not: the task has observation there. No public terms accept this program. -/
theorem missing_word_refused (m : Mach) (N : Concert (Θo Φ₀) Empty) (D : Roster → Dom (Θo Φ₀) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ₀)) m omitting :=
  refused (c := 1) (l := opening₆.take 22 ++ [(0, .did (.derive 1 14 .observe)), (0, .did (.derive 1 18 .observe)), (0, .did (.release 7)), (0, .did (.derive 1 14 .modify)), (0, .launch 1 [9, 8] []), (1, .did (.write 10 30 [0])), (1, .did (.write 9 14 [5]))]) (roamed [(0, 87, 0), (1, 9, 0)] (by decide +kernel)) N D

/-- **A word that is already yielded** (B7.2; S2 C4): the first task has the modification of the word. The second launch asks to reserve it, and the derivation is illegal while this task is not observed. No public terms accept this program. -/
theorem lent_word_refused (m : Mach) (N : Concert (Θo Φ₀) Empty) (D : Roster → Dom (Θo Φ₀) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ₀)) m lending :=
  refused (c := 0) (l := opening₆ ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.derive 7 8 .observe)), (0, .did (.derive 1 17 .observe)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.derive 7 8 .modify)), (0, .did (.derive 1 17 .modify)), (0, .launch 1 [10, 13, 14] []), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 11 .observe))]) (roamed [(0, 126, 0)] (by decide +kernel)) N D

/-- What the program `owned` does from its division on, up to the last observation of an end. -/
def shifts : List (Nat × Stride) := [(0, .did (.derive 0 0 .observe)), (0, .did (.derive 7 8 .observe)), (0, .did (.derive 1 17 .observe)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.derive 7 8 .modify)), (0, .did (.derive 1 17 .modify)), (0, .launch 1 [10, 13, 14] []), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 14 .observe)), (0, .did (.derive 1 18 .observe)), (0, .did (.release 17)), (0, .did (.release 18)), (0, .did (.derive 9 14 .modify)), (0, .did (.derive 1 18 .modify)), (0, .launch 2 [16, 19, 20] []), (2, .did (.write 21 31 [0])), (2, .did (.read 19 14)), (2, .did (.read 16 5)), (2, .did (.write 19 14 [5])), (2, .did (.read 20 18)), (2, .did (.write 20 18 [1])), (2, .finish), (1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1])), (1, .did (.read 13 10)), (1, .did (.read 10 2)), (1, .did (.write 13 10 [2])), (1, .did (.read 14 17)), (1, .did (.write 14 17 [3])), (1, .finish), (0, .join 2), (0, .join 1), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 11 .observe)), (0, .did (.derive 1 17 .observe)), (0, .did (.release 23)), (0, .did (.release 24)), (0, .did (.derive 8 11 .modify)), (0, .did (.derive 1 17 .modify)), (0, .launch 3 [22, 25, 26] []), (3, .did (.write 27 32 [0])), (3, .did (.read 25 12)), (3, .did (.read 22 3)), (3, .did (.write 25 12 [3])), (3, .did (.read 25 13)), (3, .did (.read 22 4)), (3, .did (.write 25 13 [4])), (3, .did (.read 26 17)), (3, .did (.write 26 17 [15])), (3, .finish), (0, .join 3)]

/-- The first part of the execution below, with the conditions of each transition. -/
theorem owned_marks_first : (roam owned .typed (phrases [(0, 154, 0), (2, 30, 0)]) owned.init []).isSome = true := by decide +kernel

/-- **One owner for each word**: the column and the words are those of the batch with private reports. -/
theorem owned_marks (m : Mach) : Strolled owned m (opening₆ ++ shifts) fun σ => (seen₆ σ).1 = [some 1, some 2, some 3, some 4, some 5] ∧ (seen₆ σ).2.2.1 = [some 15, some 1] :=
  roamed_two [(0, 154, 0), (2, 30, 0)] [(1, 51, 0), (0, 59, 0), (3, 51, 0), (0, 1, 0)] owned_marks_first (by decide +kernel)

/-- The events of the execution below, computed: the order of the 14 first operations and the later ones; of the 18 next ones; then the other conditions. -/
theorem owned_runs_order : (gather owned 0 (phrases [(0, 154, 0), (2, 30, 0), (1, 51, 0), (0, 59, 0), (3, 51, 0), (0, 15, 0)]) owned.init [] some).any (okayPart (reference _) 0 14) = true := by decide +kernel

theorem owned_runs_next : (gather owned 0 (phrases [(0, 154, 0), (2, 30, 0), (1, 51, 0), (0, 59, 0), (3, 51, 0), (0, 15, 0)]) owned.init [] some).any (okayPart (reference _) 14 18) = true := by decide +kernel

theorem owned_runs_rest : (gather owned 0 (phrases [(0, 154, 0), (2, 30, 0), (1, 51, 0), (0, 59, 0), (3, 51, 0), (0, 15, 0)]) owned.init [] some).any (okayFrom (reference _) (14 + 18)) = true := by decide +kernel

/-- The first part of this execution, with the conditions of each transition. -/
theorem owned_runs_first : (roam owned .typed (phrases [(0, 154, 0), (2, 30, 0)]) owned.init []).isSome = true := by decide +kernel

/-- The same execution up to its end, with its events. The word 0 goes from the first task to the last one through the observation of the first (S2 C8, C44): its second use is after the first one for `hb`, and not only after its return. -/
theorem owned_runs (m : Mach) : Realized (reference _) owned m (opening₆ ++ shifts ++ [(0, .did (.release 7)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted_two (rows_formed _ _) [(0, 154, 0), (2, 30, 0)] [(1, 51, 0), (0, 59, 0), (3, 51, 0), (0, 15, 0)] owned_runs_first (by decide +kernel) (gathered_parts 14 18 owned_runs_order owned_runs_next owned_runs_rest)

end Ern.Corpus.ControlFlow.Worlds
