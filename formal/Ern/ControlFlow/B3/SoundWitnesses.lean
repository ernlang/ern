import Ern.ControlFlow.B3.Sound
import Ern.ControlFlow.B3.InstanceWitnesses

/-!
# B3 — instances of the concretization on rendered annex paths

Witnesses for section B3.6.1 of the B3 design text: along every prefix of the rendered path of
three designated annex plans, the kernel state reached by the corpus executor and the binding of
the renderer are in the concretization of the abstract state computed by the judgment, the static
facts of the roles agree with the bound authorities, and the binding is injective on the roles; a
shifted binding is not concretizing. The design
text is not normative; the frozen specifications prevail.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.SoundW

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
  Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex

instance (ρ : RoleMap) (n : Nat) : Decidable (ρ.InjA n) := by
  unfold RoleMap.InjA; infer_instance

instance (ρ : RoleMap) (n : Nat) : Decidable (ρ.InjP n) := by
  unfold RoleMap.InjP; infer_instance

/-- The binding after a list of plan operations (B3.2.1). -/
def bindAfter : Bind → List POp → Bind
  | B, [] => B
  | B, o :: os => bindAfter (renderOp B o).2 os

/-- The kernel state after the rendering of `ops`, run from `S3.init []` (S1 §47). -/
def stAt (ops : List POp) : Option S3 :=
  (lrun kB (LState.init []) ((renderOps Bind.init ops).map toOp)).map (·.kern)

/-- The state of the judgment before the `k`-th node of the rendered path of the designated plan,
the kernel state and the binding after the `k` preceding nodes: concretized, agreeing and
injective. The binding is shifted by `sh` on authority roles. -/
def gammaAt (sh : Nat) (G : Graph) (Γ : Contract) (k : Nat) : Bool :=
  match designate G Γ with
  | .ok H =>
    let H := H.canon
    let J := H.jctx
    let path := H.walkF (4 * H.length) [] 0
    let ops := (path.take k).map fun n => (H.getD n ⟨.skip, []⟩).op
    let n := path.getD k 0
    match J.solveJ.getD n none, J.fin n, stAt ops with
    | some X, some F, some s =>
      let B := bindAfter Bind.init ops
      let ρ : RoleMap := ⟨fun r => B.sa r + sh, B.sp⟩
      decide (Gamma J.S.nA J.S.nP X s ρ) &&
        ((List.range J.S.nA).all fun r => decide (AgreeA J F s ρ r)) &&
        decide (ρ.InjA J.S.nA) && decide (ρ.InjP J.S.nP)
    | _, _, _ => false
  | .error _ => false

/-- The number of nodes of the rendered path of the designated plan. -/
def pathLen (G : Graph) (Γ : Contract) : Nat :=
  match designate G Γ with
  | .ok H => (H.canon.walkF (4 * H.length) [] 0).length
  | .error _ => 0

/-- Every prefix of the path is concretized. -/
def allGamma (G : Graph) (Γ : Contract) : Bool := (List.range (pathLen G Γ)).all (gammaAt 0 G Γ)

/-- The annex plan `cy` with a later read of the stored role (B3.10.2). -/
def cyRead : List POp := cyP ++ [.read 5 [3], .free 2 7]

/-- The annex transfer plan (B3.10.3). -/
def xfer : List POp := xferP ++ [.transfer 5 2 (.via 5) .root, .free 3 7]

/-- **The concretization is inhabited along designated annex paths** (B3.6.1): on `sel`, `cy`
with a later read and the transfer plan, at each of the 8, 13 and 13 prefixes of the rendered
path, the kernel state and the renderer's binding are in the concretization of the computed
abstract state, with agreeing static facts (S1 §42, §43) and a binding injective on the roles. -/
theorem gamma_along_annex :
    pathLen (Graph.ofLine Instances.sel) (aliases Instances.sel) = 8 ∧
    allGamma (Graph.ofLine Instances.sel) (aliases Instances.sel) = true ∧
    pathLen (Graph.ofLine cyRead) (aliases cyRead) = 13 ∧
    allGamma (Graph.ofLine cyRead) (aliases cyRead) = true ∧
    pathLen (Graph.ofLine xfer) (aliases xfer) = 13 ∧
    allGamma (Graph.ofLine xfer) (aliases xfer) = true := by
  decide +kernel

/-- **The concretization is not vacuous** (B3.6.1): binding the authority roles one identity
further fails on `sel` once a role exists. -/
theorem gamma_shifted_fails : gammaAt 1 (Graph.ofLine Instances.sel) (aliases Instances.sel) 1 = false := by
  decide +kernel

end Ern.ControlFlow.B3.SoundW
