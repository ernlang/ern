import Ern.Corpus.ControlFlowComplete
import Ern.Corpus.ControlFlowStatic

/-!
# Control flow corpus: a safe program that the static judgment refuses (test module)

`tested` tests one value tested: the first branch initializes a leaf, and the second one reads it. The static judgment does not
correlate the two tests (B3.6.2), and it refuses the source (`no_correlation`). The provider holds the tested value, which the
prefix of the entry writes.

* `tested_safe`: for each valid content of the provider, the program has a derivation, which covers all its executions;
* `tested_refused`: its source is refused, at the read, and the variation whose branches both write is accepted.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The program of `p` whose provider holds `v`. -/
def asked (v : Nat) (p : Plan Θ₂ WX) : Program Θ₂ WX := { frame 4 p with entry := .seq (put 0 v) p }

/-- `if c { init 1 }; if c { read 1 }`, where `c` is the content of the provider. -/
def tested : Plan Θ₂ WX := line [ask 30, on 30 (put 1 1), on 30 (look 1)]

/-- The observations of the only path of `asked v twice`, between its O6 and its O7. -/
def askedPath (v : Nat) : List (Nat × Obs) :=
  List.replicate 4 (0, .none) ++ [(0, .content [v])] ++
    (if v = 0 then List.replicate 5 (0, .none) else List.replicate 6 (0, .none) ++ [(0, .content [1])])

/-- The designation leaves the source unchanged. -/
theorem tested_designated : designate four 3000 tested = some (.ok tested) :=
  designate_of (t := []) (by decide +kernel) rfl

/-- **Each execution of `tested` is safe** (B1.7), for each valid content of the provider: the derivation covers every prefix. -/
theorem tested_safe : ∀ v < 100,
    SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) Adapter.ext .typed (asked v tested) := by
  intro v hv
  have h₁ : ∀ v < 100, Ready (asked v tested) .typed 0 .none (asked v tested).init := by decide +kernel
  have h₂ : ∀ v < 100, Firm (asked v tested) (advance (asked v tested) 0 .none (asked v tested).init).2 (askedPath v) := by
    decide +kernel
  have h₃ : ∀ v < 100, Ready (asked v tested) .typed 0 .none
      (after (asked v tested) (advance (asked v tested) 0 .none (asked v tested).init).2 (askedPath v)) := by decide +kernel
  have hP := frame_init 4 tested
  exact accepted_of_path (P := asked v tested) (Program.sited_alone rfl ⟨⟨trivial, trivial⟩, (by decide : tested.CallFree)⟩) ⟨hP.1, hP.2, hP.3, hP.4, hP.5, hP.6, hP.7⟩ rfl (h₁ v hv) (h₂ v hv) (h₃ v hv)

/-- **The static judgment is conservative** (B3.6.2): it refuses `tested`, and it accepts the source whose two branches write. -/
theorem tested_refused : ¬ Judged four plain tested ∧
    Judged four plain (line [ask 30, on 30 (put 1 1) (put 1 2), on 30 (look 1)]) :=
  ⟨rejects_judged no_correlation.1, admits_judged no_correlation.2⟩

end Ern.Corpus.ControlFlow
