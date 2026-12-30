import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the batch on the rows of a world is accepted (test module)

C-ECS (D.8.3, points 3 and 5): the batch with private reports, whose three tasks succeed, on each machine by a statement of its own; and what the composition gives for each of its executions.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-! ## The acceptance -/

/-- Each task keeps its contract. -/
theorem kept_hold : ∀ x ∈ crew, x.Holds := by decide +kernel

theorem kept_weaves : front₆.Weaves (rows (crew.map (·.F))) (roll₆ crew) acts₆ := by decide +kernel

theorem kept_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crew)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) m ρ)) (Ext.empty (Θo Φ₀)) m (rows (crew.map (·.F))) :=
  Front.concurrent (E := front₆) kept_hold (rows_formed _ _) (rows_sited (fun _ h => h) _ (by simp [tried₆])) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ kept_weaves (entry_drawn₆ _)

/-- **C-ECS: the batch with private reports is accepted** (B1.7; B7.1; B7.35). -/
theorem kept_typed : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crew)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) .typed ρ)) (Ext.empty (Θo Φ₀)) .typed (rows (crew.map (·.F))) := kept_accepted .typed

/-- **C-ECS on the raw machine**, with the same public contracts (B1.4.6–8): a statement of its own. -/
theorem kept_raw : SafeConcurrent (concert (Φ := Φ₀) (roll₆ crew)) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) .raw ρ)) (Ext.empty (Θo Φ₀)) .raw (rows (crew.map (·.F))) := kept_accepted .raw

theorem kept_grounded : (rows (crew.map (·.F))).Grounded :=
  series_grounded (names := names₆) (fun _ => rfl) (by decide) (n := 7) (m := 30) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- The program is in the domain of the simulation and of the composition (B8.4). -/
theorem kept_fits : Suited ⟨concert (Φ := Φ₀) (roll₆ crew), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) .typed ρ)⟩ { tasks := [61, 63, 65] } (rows (crew.map (·.F))) :=
  ⟨⟨kept_typed, kept_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun nofun (.inl rfl), caps_sized, by decide +kernel⟩

/-- The conclusions of the composition (B8.4), for every execution of the program. -/
theorem kept_whole : Whole ⟨concert (Φ := Φ₀) (roll₆ crew), fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) (roll₆ crew) .typed ρ)⟩ (rows (crew.map (·.F))) (reference _) := Suited.whole kept_fits caps_established

end Ern.Corpus.ControlFlow.Worlds
