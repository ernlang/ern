import Ern.ControlFlow.Window

/-!
# From the raw machine to the typed one (B1.8; B8.4, points 2 and 3; P36, `H3-Cover`)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.4.6–8, B1.8, B8.4 and Appendix A, P36. Three statements that do not suppose one another.

* `stepped`: **`Aim.Stepped`**: a transition of the raw machine whose observation is typed is one of the typed machine, whatever the request, the outcome and the configuration;
* `typed_covered`: **`Aim.Typed`**: the pre-execution of an element of `Exec_type(P)` is in `D(P)`, finite or infinite, with its local steps, its waits, its failures and its global stop.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty}

/-- **`Aim.Stepped`** (B8.4, point 2; P36): the machine enters a transition by its observation only. -/
theorem stepped : Aim.Stepped P := fun _ _ _ h ho => h.of_adm fun c r o lbls new e => ho c r o lbls new e

/-- **A pre-execution of the raw machine whose observations are typed is one of the typed machine** (B1.8; B8.4, point 2; P36), finite, stopped, waiting or infinite. -/
theorem progress_typed {t : Trace Θ Empty} (h : PreExec₀ P (Ext.empty Θ) t) (ho : TypedObs (Ext.empty Θ) t) : Progress P (Ext.empty Θ) .typed P.init t :=
  h.of_step fun σ a s hm hs => stepped σ a s hs fun c r o lbls new e => ho σ c r o lbls new (e ▸ hm)

/-- **`Aim.Typed`** (B8.4, point 2; P36, `H3-Cover`), under the acceptance, which contains the contract of the entry. -/
theorem typed_covered {ρ : Realization Θ} (hA : Accepted Γ P) : Aim.Typed P ρ := fun _ h => ⟨hA.contract, progress_typed h.1.pre h.2⟩

end Ern.ControlFlow
