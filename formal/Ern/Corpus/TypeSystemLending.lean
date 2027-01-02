import Ern.Corpus.TypeSystemPlans

/-!
# Type system corpus: the verdict of `lending` (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-050. A passive residual, and the exercise that its origin recovers. The plan is accepted under both flavors, and runs to its normal end. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

set_option maxRecDepth 50000 in
theorem lending_designated : ∀ m, designate (Γs m (lending m)) 3000 (lending m) = some (.ok (lent m))
  | true => designate_of (t := lendingEnds) (by decide +kernel) rfl
  | false => designate_of (t := lendingEnds) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
theorem lending_inherited : judge (Γs false (lending false)) (Gs false (lending false)) 3000 (lending false) = some (.ok []) := judge_of (lending_designated false) (by decide +kernel)

set_option maxRecDepth 50000 in
theorem lending_mixed : judge (Γs true (lending true)) (Gs true (lending true)) 3000 (lending true) = some (.ok []) := judge_of (lending_designated true) (by decide +kernel)

set_option maxRecDepth 50000 in
/-- **Both flavors have an accepting verdict** on this source (S3 B3.6.6). -/
theorem lending_verdict : ∀ m, Verdict (lending m) (lent m) (settling m) := fun m =>
  { designated := lending_designated m
    judged := by cases m; exact lending_inherited; exact lending_mixed
    checked := by cases m <;> decide +kernel
    formed := by cases m <;> decide +kernel
    tidy := by cases m <;> decide +kernel
    peak := by cases m <;> decide +kernel
    values := by cases m <;> decide +kernel }

/-- **The program is accepted** (S3 B1.7), from its verdict and the contracts. -/
theorem lending_accepted (m : Bool) : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (.empty (stage.Θ m)) .typed (prog (lent m)) := (lending_verdict m).accepted stage_sane

/-- **It runs to its normal end.** -/
theorem lending_completes : ∀ m, ∃ σ, Reached (lent m) σ ∧ (σ.Q 0).map (·.phase) = some .completed := by
  intro m
  cases m <;> exact reaches stage_sane (lending_verdict _) 28 (by decide +kernel)

end Ern.Corpus.TypeSystem
