import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the batch on the rows of a world, with a full log (test module)

C-ECS (D.8.3, point 3): the log of a task has a bounded capacity, one record. The second task has two commands: the second one finds the log full, so the task withdraws its record. Its rows are written and marked; the entry takes the log for an incomplete one and applies no command: the contract `spilling` says what is left, and the data at the end of the entry are computed in `spilled_weaves`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-! ## The acceptance -/

/-- Each task keeps its contract. -/
theorem spilled_hold : ∀ x ∈ crewSpilling, x.Holds := by decide +kernel

theorem spilled_weaves : front₆.Weaves (rows (crewSpilling.map (·.F))) (roll₆ crewSpilling) acts₆ := by decide +kernel

theorem spilled_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crewSpilling)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewSpilling) m ρ)) (Ext.empty (Θo Φ₀)) m (rows (crewSpilling.map (·.F))) :=
  Front.concurrent (E := front₆) spilled_hold (rows_formed _ _) (rows_sited (fun _ h => h) _ (by simp [tried₆])) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ spilled_weaves (entry_drawn₆ _)

/-- **The batch with a full log is accepted.** -/
theorem spilled_typed : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crewSpilling)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewSpilling) .typed ρ)) (Ext.empty (Θo Φ₀)) .typed (rows (crewSpilling.map (·.F))) := spilled_accepted .typed

/-- The same on the raw machine. -/
theorem spilled_raw : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crewSpilling)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewSpilling) .raw ρ)) (Ext.empty (Θo Φ₀)) .raw (rows (crewSpilling.map (·.F))) := spilled_accepted .raw

theorem spilled_grounded : (rows (crewSpilling.map (·.F))).Grounded :=
  series_grounded (names := names₆) (fun _ => rfl) (by decide) (n := 7) (m := 30) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- The program is in the domain of the simulation and of the composition (B8.4). -/
theorem spilled_fits : Suited ⟨concert (Φ := Φ₀) (roll₆ crewSpilling), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewSpilling) .typed ρ)⟩ { tasks := [61, 63, 65] } (rows (crewSpilling.map (·.F))) :=
  ⟨⟨spilled_typed, spilled_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun nofun (.inl rfl), caps_sized, by decide +kernel⟩

/-- The conclusions of the composition (B8.4), for every execution of the program. -/
theorem spilled_whole : Whole ⟨concert (Φ := Φ₀) (roll₆ crewSpilling), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crewSpilling) .typed ρ)⟩ (rows (crewSpilling.map (·.F))) (reference _) := Suited.whole spilled_fits caps_established

end Ern.Corpus.ControlFlow.Worlds
