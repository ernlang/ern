import Ern.ControlFlow.B3.Sound
import Ern.MemoryModel.Access.Invariants

/-!
# B3 — statements of preservation and composition for the judged fragment

Exploratory statements of sections B3.6.6 (acceptability) and B3.10.4 (soundness obligations) of
the B3 design text, against the kernel step relation of S1 §58 (`KernelOp.Step`), not against the
corpus executor. The design text is not normative; the frozen specifications prevail.

* `KRun`: runs of kernel operations through `ok` outcomes of their step relations (S1 §57, §58).
* `TransferSound`: the transfer of every operation keeps the concretization under its kernel
  effect (B3.6.3).
* `ComposeB3`: on every prefix of every path of a judged designated plan, the next operation is not
  rejected (B3.6.6).

These are statements, not theorems. `TransferSound` is open; `gamma_release` and `gamma_write`
(module `Sound`) are its proved parts. `ComposeB3` is refuted for the judgment of module `Judge` by
`compose_refuted` (module `ComposeWitnesses`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

open Ern.MemoryModel.Access

/-- A run of kernel operations through `ok` outcomes of their step relations (S1 §57, §58). -/
inductive KRun (k : K) : S3 → List KernelOp → S3 → Prop where
  | nil (s : S3) : KRun k s [] s
  | cons {s s' s'' : S3} {o : KernelOp} {os : List KernelOp} :
      o.Step k s (.ok s') → KRun k s' os s'' → KRun k s (o :: os) s''

/-- The static facts of every authority role agree with the binding (B3.6.1). -/
def AgreeAll (J : JCtx) (F : FS) (s : S3) (ρ : RoleMap) : Prop :=
  ∀ r < J.S.nA, AgreeA J F s ρ r

/-- **Soundness of the transfer** (B3.6.3): for the judgment of a graph, the kernel effect of a
proved request keeps the concretization under an injective binding of the roles, the next binding
being the one the renderer returns. Not proved: `gamma_release` and `gamma_write` give the effects
of `release` (S1 §62) and `write` (S1 §67) under role bounds and the kernel's own preconditions,
which this statement does not take as premises. -/
def TransferSound (k : K) : Prop :=
  ∀ (G : Graph) (n : Nat) (F : FS) (X : JS) (s s' : S3) (ρ : RoleMap) (o : KernelOp) (B' : Bind),
    G.jctx.fin n = some F → G.jctx.okAt n X = true →
    ρ.InjA G.jctx.S.nA → ρ.InjP G.jctx.S.nP →
    Gamma G.jctx.S.nA G.jctx.S.nP X s ρ → AgreeAll G.jctx F s ρ →
    renderOp ⟨ρ.a, ρ.p, s.A.length, s.P.length⟩ (G.jctx.op n) = (some o, B') →
    o.Step k s (.ok s') → Gamma G.jctx.S.nA G.jctx.S.nP (G.jctx.jstep n F X) s' ⟨B'.sa, B'.sp⟩

/-- **Composition for the judged fragment** (B3.6.6, B3.10.4): for a plan whose designation
succeeds, whose judgment accepts, and whose computed annotation is a solution of its equations, on
every prefix of every rendered path (not only terminating ones), the kernel state reached through
`ok` outcomes from `S3.init []` does not reject the next operation. -/
def ComposeB3 (k : K) : Prop :=
  ∀ (G : Graph) (Γ : Contract) (H : Graph), designate G Γ = .ok H → judge G Γ = true →
    fixOK G Γ = true →
    ∀ (f : Nat) (cs : List Nat) (pre : List KernelOp) (o : KernelOp) (post : List KernelOp),
      renderPath H.canon f cs = pre ++ o :: post →
      ∀ s, KRun k (S3.init []) pre s → ¬ o.Step k s .reject

end Ern.ControlFlow.B3
