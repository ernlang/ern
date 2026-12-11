import Ern.ControlFlow.ObsWitnessBase

/-!
# Evaluation model with two content regimes: an ordinary read of a mixed region

Witness of the design text, section B1.4.7 (P19); C36, C42. An ordinary read of a region that
contains an `Atomic` leaf, a `Synchronized` leaf and a leaf of the logical store returns three
components of three sources: two observations of its step and a content of the store.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace OWMixed

/-- The bounds of a contract in which the leaves 1 and 3 have the valid values 0, 1 and 2. -/
def ty : Nat → Nat := fun l => if l = 1 ∨ l = 3 then 3 else 0

/-- The deferred effect of the instance, with the identity as passive representation. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance on the bounds `ty`. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK ty)

/-- An ordinary write of 7 in leaf 5, which is in the logical store, then an ordinary read,
through the root authority, of the region of the `Atomic` leaf 1, the `Synchronized` leaf 3 and
leaf 5, whose result is bound from variable 0. -/
def prog : Prog (owI ty T D) :=
  .seq (owOp ty T D (.kernel (.write 0 [5]) fun _ => 7))
    (owOp ty T D (.kernel (.read 0 [1, 3, 5]) ()) (x := some 0))

/-- The schedule: context 0 alone; its read observes 1 for the `Atomic` leaf and 2 for the
`Synchronized` leaf. -/
def sched : List (Move (owI ty T D)) :=
  List.replicate 4 (owMv ty T D 0 (fun _ => 1) (fun _ => 2))

/-- The operation steps. -/
abbrev steps := owSteps ty T D OW42.V0 prog sched .localStop

end OWMixed

set_option maxHeartbeats 4000000 in
/-- **Witness: an ordinary read of a mixed region** (B1.4.7, P19; Spec 1 §66; C36, C42). Leaf 1 is
`Atomic`, leaf 3 is `Synchronized` and leaf 5 is not observed. After the ordinary write of 7 in
leaf 5, the ordinary read of the region `{1, 3, 5}` through the root authority returns three
components of three sources: the value 1 that its step observes for leaf 1, the value 2 that its
step observes for leaf 3, and the content 7 of the logical store for leaf 5; the variables 0, 1
and 2 hold them. The observations are typed. The authority of the read is exercisable in `Modify`
and its effective mode on the `Atomic` leaf is `Modify`: the rule of C42 holds at this step. -/
theorem witness_mixed_three :
    AtomicLeaf kAtomic 1 ∧ SyncLeaf kAtomic 3 ∧ ¬ Observed kAtomic 5 ∧
    owOk OWMixed.ty OWMixed.T OWMixed.D OW42.V0 OWMixed.prog OWMixed.sched .localStop = true ∧
    TypedObs (gK OWMixed.ty) OWMixed.steps ∧
    (∃ x, OWMixed.steps[1]? = some x ∧ x.req.obsAt x.obs.1 1 = some 1 ∧
      x.req.syncAt x.obs.2 3 = some 2 ∧ x.pre.2 5 = some 7 ∧ VDomO kAtomic x.pre.1.1 5 ∧
      resultOfO kAtomic (rawK (gK OWMixed.ty)) x.req x.obs x.pre.1 x.pre.2 =
        .vals [some 1, some 2, some 7] ∧
      AtomicOrdinaryOK kAtomic x.pre.1.1 (eLabel x.req x.ctx x.obs.1)) ∧
    (owFinal OWMixed.ty OWMixed.T OWMixed.D OW42.V0 OWMixed.prog OWMixed.sched .localStop).envAt
      0 0 = some 1 ∧
    (owFinal OWMixed.ty OWMixed.T OWMixed.D OW42.V0 OWMixed.prog OWMixed.sched .localStop).envAt
      0 1 = some 2 ∧
    (owFinal OWMixed.ty OWMixed.T OWMixed.D OW42.V0 OWMixed.prog OWMixed.sched .localStop).envAt
      0 2 = some 7 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel,
    typedObs_of_check (by decide +kernel), ?_, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  have hx : OWMixed.steps[1]? = some OWMixed.steps[1] :=
    List.getElem?_eq_getElem (by decide +kernel)
  exact ⟨_, hx, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Ern.ControlFlow
