import Ern.Corpus.TypeSystemPlans

/-!
# Type system corpus: the verdict of `choosing` (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-050. A unit of the provider and a condition on a discriminant. The plan is accepted under both flavors, and runs to its normal end. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

set_option maxRecDepth 50000 in
theorem choosing_designated : ∀ m, designate (Γs m (choosing m)) 3000 (choosing m) = some (.ok (chosen m))
  | true => designate_of (t := []) (by decide +kernel) rfl
  | false => designate_of (t := []) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
theorem choosing_inherited : judge (Γs false (choosing false)) (Gs false (choosing false)) 3000 (choosing false) = some (.ok []) := judge_of (choosing_designated false) (by decide +kernel)

set_option maxRecDepth 50000 in
theorem choosing_mixed : judge (Γs true (choosing true)) (Gs true (choosing true)) 3000 (choosing true) = some (.ok []) := judge_of (choosing_designated true) (by decide +kernel)

set_option maxRecDepth 50000 in
/-- **Both flavors have an accepting verdict** on this source (S3 B3.6.6). -/
theorem choosing_verdict : ∀ m, Verdict (choosing m) (chosen m) (settling m) := fun m =>
  { designated := choosing_designated m
    judged := by cases m; exact choosing_inherited; exact choosing_mixed
    checked := by cases m <;> decide +kernel
    formed := by cases m <;> decide +kernel
    tidy := by cases m <;> decide +kernel
    peak := by cases m <;> decide +kernel
    values := by cases m <;> decide +kernel }

/-- **The program is accepted** (S3 B1.7), from its verdict and the contracts. -/
theorem choosing_accepted (m : Bool) : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (.empty (stage.Θ m)) .typed (prog (chosen m)) := (choosing_verdict m).accepted stage_sane

/-- **It runs to its normal end.** -/
theorem choosing_completes : ∀ m, ∃ σ, Reached (chosen m) σ ∧ (σ.Q 0).map (·.phase) = some .completed := by
  intro m
  cases m <;> exact reaches stage_sane (choosing_verdict _) 31 (by decide +kernel)

end Ern.Corpus.TypeSystem
