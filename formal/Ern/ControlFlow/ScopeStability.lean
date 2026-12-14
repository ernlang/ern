import Ern.ControlFlow.ScopeConc

/-!
# Scopes and concurrency: stability of the closing of a unit under other contexts

The stability question of B2.8.4 of the control flow design text: whether the preconditions of
`free` (Spec 1 §70) of a unit, in the view of its context, survive a successful kernel step of
another context that has no available authority touching the unit or its slot, and whose
`depend` steps take available anchors. The statement is `FreeStableOp`, operation by operation;
this module closes the operation that leaves the state unchanged (`read`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The holder is one of the places released with `p` (Spec 1 §70). -/
def HolderIn (s : SC) (p : Nat) : Holder → Prop
  | .place q => FreedPlace s.P p q
  | .frame _ => False

/-- Decidability of `HolderIn`. -/
instance (s : SC) (p : Nat) (h : Holder) : Decidable (HolderIn s p h) := by
  cases h <;> unfold HolderIn <;> infer_instance

/-- The authority `z` touches the places released with `p` (Spec 1 §70; B2.8.4): it covers one of
their leaves or is held by one of them. -/
def Touches (s : SC) (p z : Nat) : Prop :=
  OptP (s.A[z]?) (fun y => (∃ l ∈ y.footprint, FreedPlace s.P p l) ∨ HolderIn s p y.holder) False

/-- Decidability of `Touches`. -/
instance (s : SC) (p z : Nat) : Decidable (Touches s p z) := by
  unfold Touches; infer_instance

/-- No authority available to `c'` touches the places released with `p`, nor has an authority
that does in its origin chain (B2.8.4). -/
def UnitUntouched (s : SC) (c' p : Nat) : Prop :=
  ∀ x, Avail s c' x → ¬ Touches s p x ∧ ∀ z ∈ s.flat.ancs x, ¬ Touches s p z

/-- **Stability of the closing of a unit under a kernel step of another context** (B2.8.4; Spec 1
§60–§75). Let `FreePre k (s.view c) u auth` hold, `c' ≠ c`, and let `c'` take a successful step of
the kernel operation `op` from `s` to `s'`. Suppose (G1) no authority available to `c'` touches the
unit `u` or has an authority that does in its origin chain; (G2) the same for the slot `sl` of
`u`; (G3) if `op` is `depend q x`, then `x` is available to `c'`. Then
`FreePre k (s'.view c) u auth`. -/
def FreeStableOp (k : K) (op : KernelOp) : Prop :=
  ∀ (s s' : SC) (c c' u auth sl : Nat), c' ≠ c → FreePre k (s.view c) u auth →
    OptP (s.P[u]?) (fun pl => pl.owner = .place sl) False →
    UnitUntouched s c' u → UnitUntouched s c' sl → (∀ q x, op = .depend q x → Avail s c' x) →
    opStepC k op c' s (.ok s') → FreePre k (s'.view c) u auth

/-- A `read` of another context leaves the state unchanged (Spec 1 §66; C2): the closing of the
unit stays enabled. -/
theorem freeStable_read (k : K) (a : Nat) (ls : List Nat) : FreeStableOp k (.read a ls) := by
  intro s s' c c' u auth sl _ hpre _ _ _ _ hst
  obtain ⟨o₃, ho, he⟩ := hst
  cases ho with
  | ok _ => cases he; exact hpre
  | reject _ => cases he

end Ern.ControlFlow
