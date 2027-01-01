import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the batch on the rows of a world, with a failure after a write (test module)

C-ECS (D.8.3, point 4; B5.6.4). The second task writes its first row and fails: it marks nothing and records nothing. The entry marks its whole block before the rows can be read again, and it applies no command, since the set of commands is not complete. The execution is in `ControlFlowWorldsRepaired`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-! ## The acceptance -/

/-- Each task keeps its contract. -/
theorem broken_hold : ∀ x ∈ crewFaulty, x.Holds := by decide +kernel

theorem broken_weaves : front₆.Weaves (rows (crewFaulty.map (·.F))) (roll₆ crewFaulty) acts₆ := by decide +kernel

theorem broken_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crewFaulty)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewFaulty) m ρ)) (Ext.empty (Θo Φ₀)) m (rows (crewFaulty.map (·.F))) :=
  Front.concurrent (E := front₆) broken_hold (rows_formed _ _) (rows_sited (fun _ h => h) _ (by simp [tried₆])) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ broken_weaves (entry_drawn₆ _)

/-- **The batch with this failure is accepted**: its contract says which writes can be there. -/
theorem broken_typed : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crewFaulty)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewFaulty) .typed ρ)) (Ext.empty (Θo Φ₀)) .typed (rows (crewFaulty.map (·.F))) := broken_accepted .typed

/-- The same on the raw machine. -/
theorem broken_raw : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crewFaulty)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewFaulty) .raw ρ)) (Ext.empty (Θo Φ₀)) .raw (rows (crewFaulty.map (·.F))) := broken_accepted .raw

theorem broken_grounded : (rows (crewFaulty.map (·.F))).Grounded :=
  series_grounded (names := names₆) (fun _ => rfl) (by decide) (n := 7) (m := 30) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- The program is in the domain of the simulation and of the composition (B8.4). -/
theorem broken_fits : Suited ⟨concert (Φ := Φ₀) (roll₆ crewFaulty), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewFaulty) .typed ρ)⟩ { tasks := [61, 63, 65] } (rows (crewFaulty.map (·.F))) :=
  ⟨⟨broken_typed, broken_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun nofun (.inl rfl), caps_sized, by decide +kernel⟩

/-- The conclusions of the composition (B8.4), for every execution of the program. -/
theorem broken_whole : Whole ⟨concert (Φ := Φ₀) (roll₆ crewFaulty), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewFaulty) .typed ρ)⟩ (rows (crewFaulty.map (·.F))) (reference _) := Suited.whole broken_fits caps_established

end Ern.Corpus.ControlFlow.Worlds
