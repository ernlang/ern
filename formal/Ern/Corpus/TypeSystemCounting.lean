import Ern.Corpus.TypeSystemPlans

/-!
# Type system corpus: the verdict of `counting` (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-050. An independent end and the four local operations of TS-052. The plan is accepted under both flavors, and runs to its normal end. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

set_option maxRecDepth 50000 in
theorem counting_designated : ∀ m, designate (Γs m (counting m)) 3000 (counting m) = some (.ok (counted m))
  | true => designate_of (t := countingEnds) (by decide +kernel) rfl
  | false => designate_of (t := countingEnds) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
theorem counting_inherited : judge (Γs false (counting false)) (Gs false (counting false)) 3000 (counting false) = some (.ok []) := judge_of (counting_designated false) (by decide +kernel)

set_option maxRecDepth 50000 in
theorem counting_mixed : judge (Γs true (counting true)) (Gs true (counting true)) 3000 (counting true) = some (.ok []) := judge_of (counting_designated true) (by decide +kernel)

set_option maxRecDepth 50000 in
/-- **Both flavors have an accepting verdict** on this source (S3 B3.6.6). -/
theorem counting_verdict : ∀ m, Verdict (counting m) (counted m) (settling m) := fun m =>
  { designated := counting_designated m
    judged := by cases m; exact counting_inherited; exact counting_mixed
    checked := by cases m <;> decide +kernel
    formed := by cases m <;> decide +kernel
    tidy := by cases m <;> decide +kernel
    peak := by cases m <;> decide +kernel
    values := by cases m <;> decide +kernel }

/-- **The program is accepted** (S3 B1.7), from its verdict and the contracts. -/
theorem counting_accepted (m : Bool) : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (.empty (stage.Θ m)) .typed (prog (counted m)) := (counting_verdict m).accepted stage_sane

/-- **It runs to its normal end.** -/
theorem counting_completes : ∀ m, ∃ σ, Reached (counted m) σ ∧ (σ.Q 0).map (·.phase) = some .completed := by
  intro m
  cases m <;> exact reaches stage_sane (counting_verdict _) 37 (by decide +kernel)

end Ern.Corpus.TypeSystem
