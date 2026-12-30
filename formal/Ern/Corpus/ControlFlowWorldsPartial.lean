import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the batch on the rows of a world, stopped before all its launches (test module)

C-ECS (D.8.3, point 4; B7.35): the batch stops before its first launch, or after two of them. Only the tasks that exist are observed. The log of a block without a task is not complete, so its rows are marked, as those of a failure are, and no command is applied: the set of commands is not the one of the batch.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-- The blocks that have a task: none, or the two first ones. -/
def parts₆ : List (List Nat) := [[], [0, 1]]

theorem partial_weaves : ∀ is ∈ parts₆, front₆.Weaves (rowsOn is (crew.map (·.F))) (roll₆ crew) acts₆ := by decide +kernel

theorem partial_drawn : ∀ is ∈ parts₆, (front₆.loom (roll₆ crew) acts₆).Drawn (rowsOn is (crew.map (·.F))).entry := by
  intro is h
  refine ⟨Loom.lists_of ?_, three_acts ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩⟩
  simp only [parts₆, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · nofun
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · cases List.mem_singleton.1 he; rfl

/-- **Both batches are accepted** (B1.7; B7.1; B7.35), on both machines. -/
theorem partial_accepted (m : Mach) : ∀ is ∈ parts₆, SafeConcurrent (concert (Φ := Φ₀) (roll₆ crew)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) m ρ)) (Ext.empty (Θo Φ₀)) m (rowsOn is (crew.map (·.F))) := fun is h =>
  Front.concurrent (E := front₆) (all_hold₆ _ (.head _)) (rows_formed _ _) (rows_sited (by revert is; decide) _ (.head _)) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ (partial_weaves is h) (partial_drawn is h)

/-- They are in the domain of the simulation and of the composition (B8.4). -/
theorem partial_fits : ∀ is ∈ parts₆, Suited ⟨concert (Φ := Φ₀) (roll₆ crew), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) .typed ρ)⟩ { tasks := [61, 63, 65] } (rowsOn is (crew.map (·.F))) := fun is h =>
  ⟨⟨partial_accepted .typed is h, by
    simp only [parts₆, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact series_grounded (names := names₆) (fun _ => rfl) (by decide) (n := 7) (m := 30) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide), nofun⟩, caps_fragment (by revert is; decide +kernel) nofun nofun (.inl rfl), caps_sized, by revert is; decide +kernel⟩

/-- **The conclusions of the composition for both** (B8.4): the events of each execution, `partial_none` and `partial_two` among them, are safe. -/
theorem partial_whole : ∀ is ∈ parts₆, Whole ⟨concert (Φ := Φ₀) (roll₆ crew), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) .typed ρ)⟩ (rowsOn is (crew.map (·.F))) (reference _) := fun is h => Suited.whole (partial_fits is h) caps_established

/-- **Stopped before the first launch**: no task exists and none is awaited; the rows are 0, each one is marked, and no command is applied. -/
theorem partial_none (m : Mach) : Strolled (rowsOn [] (crew.map (·.F))) m (opening₆ ++ [(0, .did (.release 7)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 2 21)), (0, .did (.write 2 20 [3])), (0, .did (.read 3 24)), (0, .did (.write 3 23 [12])), (0, .did (.read 4 27)), (0, .did (.write 4 26 [1])), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1]))]) fun σ => cleared σ ∧ seen₆ σ = ([some 0, some 0, some 0, some 0, some 0], [some 0], [some 15, some 1], [some 2, some 0]) :=
  roamed [(0, 121, 0)] (by decide +kernel)

/-- **Stopped after two launches**: the two tasks are observed, never three; their rows are done, the last row is marked without having been written, and the commands of the two complete logs are left out. -/
theorem partial_two (m : Mach) : Strolled (rowsOn [0, 1] (crew.map (·.F))) m (opening₆ ++ launch₆ 0 ++ launch₆ 1 ++ [(1, .did (.write 15 30 [0])), (1, .did (.read 13 9)), (1, .did (.read 10 1)), (1, .did (.write 13 9 [1])), (1, .did (.read 13 10)), (1, .did (.read 10 2)), (1, .did (.write 13 10 [2])), (1, .did (.read 14 20)), (1, .did (.write 14 20 [3])), (1, .did (.read 14 21)), (1, .did (.write 14 21 [1])), (1, .finish), (2, .did (.write 21 31 [0])), (2, .did (.read 19 12)), (2, .did (.read 16 3)), (2, .did (.write 19 12 [3])), (2, .did (.read 19 13)), (2, .did (.read 16 4)), (2, .did (.write 19 13 [4])), (2, .did (.read 20 23)), (2, .did (.write 20 23 [12])), (2, .did (.read 20 24)), (2, .did (.write 20 24 [2])), (2, .finish), (0, .join 2), (0, .join 1), (0, .did (.release 7)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.write 4 26 [1])), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1]))]) fun σ => cleared σ ∧ seen₆ σ = ([some 1, some 2, some 3, some 4, some 0], [some 0], [some 15, some 1], [some 2, some 0]) :=
  roamed [(0, 154, 0), (1, 67, 0), (2, 67, 0), (0, 60, 0)] (by decide +kernel)

end Ern.Corpus.ControlFlow.Worlds
