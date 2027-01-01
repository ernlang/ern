import Ern.ControlFlow.Coherent
import Ern.ControlFlow.Mapped
import Ern.ControlFlow.Raceless

/-!
# The composition (B8.4; B8.7; Appendix A, P31, P35–P37)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.4, B8.7 and Appendix A, P31, P35–P37. One theorem, for each judgment, each program of the fragment, each plan that it has, each realization and each choice of the scheduler and of the observations.

The steps of B8.4, with what each one uses:

1. The local obligations, at each cut of each element of `D(P)`: `Accepted.local`, from the acceptance alone. No graph, no contract of a realization, no event is in it; the infinite pre-executions and those without a graph are there too.
2. The simulation of the raw machine by the typed one: `stepped`, for any configuration, and `typed_covered`, for the whole of `Exec_type(P)`. That a justified execution makes typed observations is another statement, `valued`; nothing else uses it as a premise, and `Exec_val(P)` is no filter.
3. `GraphCover`: `covered`, for the raw machine, without any value.
4. `EventSafe`: `safe_events`, on the whole of `Exec_type(P)`. It uses the acceptance, by the invariant that the runs of the typed machine keep; the simultaneity of two requests that the history does not order (`meets`, `translated`), of which no conclusion on the requests is supposed; and the contracts of others (`Aim.Established`). The inherited `SafeConcurrentTrace` follows on the programs whose steps have one representative: `projects`.
5. `VCoherent`: `adequate`, after the fourth step, for the ordinary contents. It is a separate theorem here, and no premise of the others.
6. The representation of the behaviors by a target is not proved here. What a realization owes is an interface: each defined concrete behavior is in `Exec_val(P)`, and each finite part up to the first danger is represented too, inside an encapsulated code as well, by an execution of the raw machine or by a proof of its own that there is none. The absence of a graph removes no such part. The theorem of S2 C52 applies under its own complete premises only: `projected_race_free`.

The premises, with who owes them (B8.7): `Accepted`, the verifier of the program, by the judgments of each site; `Fragment`, the program and its bounds; `Blind`, `Represents` and `Excludes`, the providers of the contracts of the types, of the protocols and of their leaves; `Realization.Lawful`, the realization of the mutexes and the layout of the storage.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- **The composition** (B8.4, `Aim.Composes`): under the acceptance, the fragment and the contracts of others, each cut of each element of `D(P)` satisfies its local obligations without a pending rejection, and each element of `Exec_type(P)` has safe events on its whole producing history. -/
theorem composes : Aim.Composes := fun _ _ _ _ _ hA hB hE => ⟨fun _ ht _ _ hc => hA.local ht hc, safe_events hA hB hE⟩

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {ρ : Realization Θ}

/-- **The composition, on the inherited statement of S2 C51** (B8.3; B8.4, point 4), for a program whose steps have one representative: `SafeConcurrentTrace` on each history that ends, and its conditions on each finite part of the others, with the complete graph. -/
theorem composes_projected (hA : Accepted Γ P) (hB : Fragment B P) (hS : Single P) (hE : Aim.Established ρ) :
    (∀ t, TypedPre P (Ext.empty Θ) t → ∀ h σ, t.Cut h (.running σ) → LocalObligations Γ P h σ ∧ ∀ c, ¬ Pending P (Ext.empty Θ) σ c .reject) ∧ Aim.Projects P ρ := ⟨(composes Θ Γ P B ρ hA hB hE).1, projects hA hB hS hE⟩

/-- **The composition, for the contents** (B8.4, point 5): on each element of `Exec_type(P)`, the ordinary contents and the graph agree. -/
theorem composes_contents (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) : ∀ e : Exec (side P ρ), ExecType P (Ext.empty Θ) (side P ρ) e → Adequate ρ e.G e.ρ := adequate hA hB hE

/-- **What an element of `Exec_val(P)` has** (B1.8; B8.4, points 2 to 5): its pre-execution is in `D(P)`, its events are safe, its contents agree with its graph, and it has no race. -/
theorem composes_values (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) (e : Exec (side P ρ)) (he : ExecVal P (Ext.empty Θ) (side P ρ) e) :
    ExecType P (Ext.empty Θ) (side P ρ) e ∧ TypedPre P (Ext.empty Θ) e.t ∧ Secure ρ e.G e.ρ ∧ Adequate ρ e.G e.ρ ∧ ∀ a b, ¬ e.G.Race a b := by
  have ht := valued hA hB hE e he
  exact ⟨ht, typed_covered hA e ht, safe_events hA hB hE e ht, adequate hA hB hE e ht, race_free hA hB hE e ht⟩

end Ern.ControlFlow
