import Ern.Corpus.ControlFlowManned
import Ern.Corpus.ControlFlowSchedules

/-!
# Control flow corpus: the uses of a public contract in the executions of an accepted program (test module)

* `launchedBy`: the function and the operands of a pending launch;
* `used`: where an accepted program is about to launch, the precondition of the public contract holds on the actual state. So two executions that arrive there with distinct contents give two uses of the same contract (B7.1; B7.3).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- The function that the context `c` is about to launch, with its operands. -/
def launchedBy (P : Program (Θo Φ) Empty) (σ : Config (Ctl (Θo Φ) Empty)) (c : Nat) : Option (Nat × List (Nat × LVal)) := (σ.Q c).bind fun q => match q.phase, q.cur with
  | .entry, .run (.launch cl _) | .body, .run (.launch cl _) => (P.launching q.env cl).map fun t => (t.1.name, t.2.args)
  | _, _ => none

/-- **The precondition of the public contract holds at each launch that is reached** (B7.1; B7.3), on the state of the execution. -/
theorem used {ts : Roll} {P : Program (Θo Φ) Empty} {m : Mach} {D : Roster → Dom (Θo Φ) Empty} (hS : SafeConcurrent (concert (Φ := Φ) ts) D (Ext.empty (Θo Φ)) m P) {l : List (Nat × Stride)} {c f : Nat} {args : List (Nat × LVal)} {ψ : Shared → Prop}
    (h : Strolled P m l fun σ => launchedBy P σ c = some (f, args) ∧ ψ σ.st) {K : Errand} (hK : hired ts f = some K) : ∃ t st, K.Enlisted Φ (K.sense t st) c t st ∧ t.args = args ∧ ψ st := by
  obtain ⟨h, σ, hr, -, hl, hψ⟩ := h
  obtain ⟨q, hq, hl⟩ := Option.bind_eq_some_iff.1 hl
  have key : ∀ {cl : Call} {x : Option Nat}, q.phase.User → q.cur = .run (.launch cl x) → ((P.launching q.env cl).map fun t => (t.1.name, t.2.args)) = some (f, args) → ∃ t st, K.Enlisted Φ (K.sense t st) c t st ∧ t.args = args ∧ ψ st := fun {cl x} hu hc ht => by
    obtain ⟨K', F, t, h₁, -, h₂, -, h₃⟩ := concurrent_launch hS hr hq hu hc
    rw [h₂] at ht
    cases ht
    have h₁ : (hired ts F.name).map (·.task Φ) = some K' := h₁
    rw [hK] at h₁; cases h₁
    exact ⟨t, σ.st, h₃, rfl, hψ⟩
  split at hl
  · rename_i hp hc; exact key (by rw [hp]; trivial) hc hl
  · rename_i hp hc; exact key (by rw [hp]; trivial) hc hl
  · cases hl

end Ern.Corpus.ControlFlow.Roles
