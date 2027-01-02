import Ern.Corpus.TypeSystemPlans

/-!
# Type system corpus: the verdict of `handing` (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-050. A resource with two phases: its duty moves with its carrier, and its closing write is a declared discharge. The plan is accepted under both flavors, and runs to its normal end. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

set_option maxRecDepth 50000 in
theorem handing_designated : ∀ m, designate (Γs m (handing m)) 3000 (handing m) = some (.ok (handed m))
  | true => designate_of (t := []) (by decide +kernel) rfl
  | false => designate_of (t := []) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
theorem handing_inherited : judge (Γs false (handing false)) (Gs false (handing false)) 3000 (handing false) = some (.ok []) := judge_of (handing_designated false) (by decide +kernel)

set_option maxRecDepth 50000 in
theorem handing_mixed : judge (Γs true (handing true)) (Gs true (handing true)) 3000 (handing true) = some (.ok []) := judge_of (handing_designated true) (by decide +kernel)

set_option maxRecDepth 50000 in
/-- **Both flavors have an accepting verdict** on this source (S3 B3.6.6). -/
theorem handing_verdict : ∀ m, Verdict (handing m) (handed m) (settling m) := fun m =>
  { designated := handing_designated m
    judged := by cases m; exact handing_inherited; exact handing_mixed
    checked := by cases m <;> decide +kernel
    formed := by cases m <;> decide +kernel
    tidy := by cases m <;> decide +kernel
    peak := by cases m <;> decide +kernel
    values := by cases m <;> decide +kernel }

/-- **The program is accepted** (S3 B1.7), from its verdict and the contracts. -/
theorem handing_accepted (m : Bool) : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (.empty (stage.Θ m)) .typed (prog (handed m)) := (handing_verdict m).accepted stage_sane

/-- **It runs to its normal end.** -/
theorem handing_completes : ∀ m, ∃ σ, Reached (handed m) σ ∧ (σ.Q 0).map (·.phase) = some .completed := by
  intro m
  cases m <;> exact reaches stage_sane (handing_verdict _) 13 (by decide +kernel)

end Ern.Corpus.TypeSystem
