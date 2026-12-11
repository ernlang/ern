import Ern.ControlFlow.VCoherence
import Ern.ControlFlow.SafeComposeWitnesses
import Ern.ControlFlow.EvalOrderWitnesses

/-!
# Witnesses of the coherence of the logical store

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4. The
design text is not normative; the frozen specifications prevail.

* `witness_vframe`: the law `VFrame` of the store holds on the chain of the execution of
  `witness_sync_one_source`.
* `witness_vpremises_empty`: `VCovered`, `VAccessed` and `InvOrdered` are satisfiable; the
  witness is the empty chain, and it is the only one given here.
* `witness_transfer_unclassified`: on a successful run of the safe instance, a `transfer` fixes
  a leaf of the store and moves another one, and the step has no classified access: `VAccessed`
  fails on the run.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- **Witness: the law of the store** (B1.4.5; B1.4.1.4). The steps of the execution of
`witness_sync_one_source`, of three contexts, satisfy `VFrame`. -/
theorem witness_vframe : VFrame kAtomic OWH.steps :=
  vframe_obsD (obsRecs_chain (witness_sync_one_source (pm := awPm)).1.pre)

/-- **Witness: the premises of coverage, of classified accesses and of the invalidations are
satisfiable** (B1.4.1.4). The empty chain satisfies them, for every family of states, every
graph and every correspondence: no other witness is given. -/
theorem witness_vpremises_empty {E U V S : Type} {K : TyContract} (Rc : CtlOrders)
    (σ : Nat → RefState) (G : Events.Graph E Nat U V S) (ρ : StepEvents E) :
    VCovered kAtomic ([] : List (ObsRec kAtomic K)) ρ ∧
    VAccessed kAtomic mutexLayout Rc σ ([] : List (ObsRec kAtomic K)) ∧
    InvOrdered kAtomic ([] : List (ObsRec kAtomic K)) G ρ :=
  ⟨fun _ _ hx => (by cases hx), ⟨fun _ _ _ hx => (by cases hx), fun _ _ _ hx => (by cases hx)⟩,
    fun _ _ _ _ _ _ hx => (by cases hx)⟩

/-- The steps of the run of `witness_same_place_twice` in which the two transfers succeed. -/
def stepsTwo : List (ObsRec kAtomic (gK tyB)) :=
  safeRecs EW.cfgTwo.st (EW.trFrom EW.cfgTwo 9)

/-- **Witness: a `transfer` has no classified access** (B1.4.1.4; C36–C39). On the successful
run of the safe instance of `witness_same_place_twice`, step 2 is `transfer 5 7`: it fixes the
leaf 7, which is not observed, and moves the leaf 5, and it has no classified access, for every
family of states and every orders of the controllers. `VAccessed` fails on this run. -/
theorem witness_transfer_unclassified (Rc : CtlOrders) (σ : Nat → RefState) :
    (olabels stepsTwo)[2]? = some (.kernel 0 (.transfer 5 7)) ∧
    (∃ x, stepsTwo[2]? = some x ∧ x.FixesV kAtomic 7 ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5 ∧ VDomO kAtomic x.pre.1.1 5) ∧
    (∀ ax, ¬ StepAccess kAtomic mutexLayout Rc σ (olabels stepsTwo) 2 ax) ∧
    ¬ VAccessed kAtomic mutexLayout Rc σ stepsTwo := by
  have hl : (olabels stepsTwo)[2]? = some (.kernel 0 (.transfer 5 7)) := by decide +kernel
  have hx : stepsTwo[2]? = some stepsTwo[2] := List.getElem?_eq_getElem (by decide +kernel)
  have hf : stepsTwo[2].FixesV kAtomic 7 := by decide +kernel
  have hno : ∀ ax, ¬ StepAccess kAtomic mutexLayout Rc σ (olabels stepsTwo) 2 ax :=
    no_access_of_nil fun hi => by
      have e : (olabels stepsTwo)[2] = .kernel 0 (.transfer 5 7) :=
        Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hl)
      rw [e]
      rfl
  exact ⟨hl, ⟨_, hx, hf, by decide +kernel, by decide +kernel⟩, hno, fun h => by
    obtain ⟨ax, hax, -⟩ := h.fix 2 _ 7 hx hf
    exact hno ax hax⟩

end Ern.ControlFlow
