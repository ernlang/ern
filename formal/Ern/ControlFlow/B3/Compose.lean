import Ern.ControlFlow.B3.Sound
import Ern.MemoryModel.Access.Invariants

/-!
# B3 — statements of preservation and composition for the judged fragment

Exploratory statements of sections B3.6.6 (acceptability) and B3.10.4 (soundness obligations) of
the B3 design text, against the kernel step relation of S1 §58 (`KernelOp.Step`), not against the
corpus executor. The design text is not normative; the frozen specifications prevail.

* `KRun`: runs of kernel operations through `ok` outcomes of their step relations (S1 §57, §58).
* `RequestSound`: a proved request in a concretized, agreeing state is not rejected by the kernel
  (B3.6.2, B3.6.3).
* `TransferSound`: the transfer of every operation keeps the concretization under its kernel
  effect (B3.6.3).
* `ComposeB3`: on every prefix of every path of a judged designated plan, the next operation is not
  rejected (B3.6.6).

These are statements, not theorems: the proved parts are `read_sound`, `exer_frame_sound`,
`gamma_release` and `gamma_write` (module `Sound`).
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

/-- **Soundness of the proof queries** (B3.6.2, B3.6.3; S1 §58): a request proved in a state
concretized by a kernel state, whose static facts agree with the binding, is not rejected by the
kernel step of its rendered operation `o`. Open: the clauses listed as not represented in
`needOp` are not discharged by the judgment. -/
def RequestSound (k : K) : Prop :=
  ∀ (J : JCtx) (n : Nat) (F : FS) (X : JS) (s : S3) (ρ : RoleMap) (o : KernelOp),
    J.fin n = some F → J.okAt n X = true → Gamma J.S.nA J.S.nP X s ρ → AgreeAll J F s ρ →
    (renderOp ⟨ρ.a, ρ.p, s.A.length, s.P.length⟩ (J.op n)).1 = some o →
    ¬ o.Step k s .reject

/-- **Soundness of the transfer** (B3.6.3): the kernel effect of a proved request keeps the
concretization, the next binding given by the renderer. Proved for `release` and `write`
(`gamma_release`, `gamma_write`). -/
def TransferSound (k : K) : Prop :=
  ∀ (J : JCtx) (n : Nat) (F : FS) (X : JS) (s s' : S3) (ρ : RoleMap) (o : KernelOp),
    J.fin n = some F → J.okAt n X = true → Gamma J.S.nA J.S.nP X s ρ → AgreeAll J F s ρ →
    renderOp ⟨ρ.a, ρ.p, s.A.length, s.P.length⟩ (J.op n) =
      (some o, ⟨ρ.a, ρ.p, s.A.length, s.P.length⟩) →
    o.Step k s (.ok s') → Gamma J.S.nA J.S.nP (J.jstep n F X) s' ρ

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
