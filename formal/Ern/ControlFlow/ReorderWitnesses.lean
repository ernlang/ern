import Ern.ControlFlow.GraphWitnessesOrder

/-!
# Evaluation model: two steps that do not commute

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with
B1.1.7. The design text is not normative; the frozen specifications prevail.

* `witness_derive_order` (B1.4.1.4; Spec 1 §60; C4): two contexts each derive an authority, over
  disjoint leaves. The two orders of the two steps are executions with the same projected labels
  up to the exchange; the identities of the derived authorities, which are the results of the
  steps, are allocated in the order of the trace, and the two last states differ.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

namespace WDerive

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The creator derives two authorities over the leaves 1 and 2 and gives one to each of two
contexts. Context 1 derives an authority over the leaf 1, context 2 over the leaf 2; each binds
the identity it receives. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (gop ty0 T D (.kernel (.derive 1 [1] .observe) ()) (x := some 0)) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (gop ty0 T D (.kernel (.derive 2 [2] .observe) ()) (x := some 0)) (some 1)]

/-- The schedule: the creator, then one step of each context; context 2 first when `rev`. -/
def sched (rev : Bool) : List (Move (gI ty0 T D)) :=
  (List.replicate 10 0 ++ [if rev then 2 else 1, if rev then 1 else 2]).map
    fun c => gmv ty0 T D c

/-- The trace. -/
abbrev tr (rev : Bool) := gTrace ty0 T D bV0 prog (sched rev) .localStop
/-- The last configuration. -/
abbrev fin (rev : Bool) := gFinal ty0 T D bV0 prog (sched rev) .localStop

end WDerive

set_option maxHeartbeats 4000000 in
/-- **Witness: two derivations by two contexts do not commute** (B1.4.1.4; Spec 1 §60; C4). The
executor follows both schedules. The two traces have the same first four projected labels and
exchange the last two. The identity that a context receives is 3 when its derivation is first in
the trace and 4 otherwise, and the authority of identity 3 comes from the authority 1 in one
last state and from the authority 2 in the other: the results and the states depend on the order
of two steps on disjoint leaves. -/
theorem witness_derive_order :
    gOk ty0 WDerive.T WDerive.D bV0 WDerive.prog (WDerive.sched false) .localStop = true ∧
    gOk ty0 WDerive.T WDerive.D bV0 WDerive.prog (WDerive.sched true) .localStop = true ∧
    (eprojLabels (WDerive.tr false)).take 4 = (eprojLabels (WDerive.tr true)).take 4 ∧
    (eprojLabels (WDerive.tr false))[4]? = (eprojLabels (WDerive.tr true))[5]? ∧
    (eprojLabels (WDerive.tr false))[5]? = (eprojLabels (WDerive.tr true))[4]? ∧
    (eprojLabels (WDerive.tr false)).length = 6 ∧
    (eprojLabels (WDerive.tr true)).length = 6 ∧
    (WDerive.fin false).envAt 1 0 = some 3 ∧ (WDerive.fin false).envAt 2 0 = some 4 ∧
    (WDerive.fin true).envAt 1 0 = some 4 ∧ (WDerive.fin true).envAt 2 0 = some 3 ∧
    ((WDerive.fin false).st.1.1.A[3]?.map fun y => y.origin) = some (some 1) ∧
    ((WDerive.fin true).st.1.1.A[3]?.map fun y => y.origin) = some (some 2) := by
  decide +kernel

end Ern.ControlFlow
