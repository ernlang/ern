import Ern.ControlFlow.ObsWitnessMixed
import Ern.ControlFlow.ObsImage
import Ern.ControlFlow.SafeInstance

/-!
# The safe instance: an ordinary read of a mixed region under `Observe`

Witness of the design text, sections B1.4.1.2 and B1.4.7 (P19); C36, C42. The twin of
`witness_mixed_three`: the same ordinary read of a region that contains an `Atomic` leaf, through
an authority derived in `Observe`. The kernel accepts it; the rule of C42 refuses it, and the
request is of class `reject` in the safe instance.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace OWObs

/-- The bounds of the contract of `witness_mixed_three`. -/
abbrev ty : Nat → Nat := OWMixed.ty

/-- The deferred effect of the instance, with the identity as passive representation. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance on the bounds `ty`. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK ty)

/-- An ordinary write of 7 in leaf 5, the derivation in `Observe` of an authority on the region
of the `Atomic` leaf 1, the `Synchronized` leaf 3 and leaf 5, then the ordinary read of that
region through the derived authority. -/
def prog : Prog (owI ty T D) :=
  bseq [owOp ty T D (.kernel (.write 0 [5]) fun _ => 7),
    owOp ty T D (.kernel (.derive 0 [1, 3, 5] .observe) ()),
    owOp ty T D (.kernel (.read 1 [1, 3, 5]) ()) (x := some 0)]

/-- The schedule: context 0 alone; its read observes 1 for the `Atomic` leaf and 2 for the
`Synchronized` leaf. -/
def sched : List (Move (owI ty T D)) :=
  List.replicate 7 (owMv ty T D 0 (fun _ => 1) (fun _ => 2))

/-- The operation steps. -/
abbrev steps := owSteps ty T D OW42.V0 prog sched .localStop

end OWObs

set_option maxHeartbeats 4000000 in
/-- **Witness: the safe instance rejects an ordinary read of an `Atomic` leaf under `Observe`**
(B1.4.1.2; B1.4.7, P19; C42). The read of the region `{1, 3, 5}` through an authority derived in
`Observe` is a successful step of the raw instance, with typed observations, and returns the
three components of `witness_mixed_three`. The rule of C42 does not hold at this step. For every
observation of the typed domain and every datum of the provider metadata, the request has a
successful step in the typed instance, and it is of class `reject` in the safe instance. -/
theorem witness_mixed_observe {pm : ProviderMeta} :
    owOk OWObs.ty OWObs.T OWObs.D OW42.V0 OWObs.prog OWObs.sched .localStop = true ∧
    TypedObs (gK OWObs.ty) OWObs.steps ∧
    ∃ x, OWObs.steps[2]? = some x ∧
      eLabel x.req x.ctx x.obs.1 = .kernel 0 (.read 1 [1, 3, 5]) ∧
      resultOfO kAtomic (rawK (gK OWObs.ty)) x.req x.obs x.pre.1 x.pre.2 =
        .vals [some 1, some 2, some 7] ∧
      ¬ AtomicOrdinaryOK kAtomic x.pre.1.1 (eLabel x.req x.ctx x.obs.1) ∧
      ∀ o' : OObs kAtomic (gK OWObs.ty) x.req,
        (∃ st', (obsInterface kAtomic mutexLayout (gK OWObs.ty) OWObs.T OWObs.D).step
          x.req x.ctx o' x.pre st') ∧
        (safeInterface pm kAtomic mutexLayout (gK OWObs.ty) OWObs.T OWObs.D).reject
          x.req x.ctx o' x.pre := by
  have hok : owOk OWObs.ty OWObs.T OWObs.D OW42.V0 OWObs.prog OWObs.sched .localStop = true := by
    decide +kernel
  have ht : TypedObs (gK OWObs.ty) OWObs.steps := typedObs_of_check (by decide +kernel)
  have hx : OWObs.steps[2]? = some OWObs.steps[2] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hna : ¬ AtomicOrdinaryOK kAtomic OWObs.steps[2].pre.1.1
      (eLabel OWObs.steps[2].req OWObs.steps[2].ctx OWObs.steps[2].obs.1) := by decide +kernel
  refine ⟨hok, ht, _, hx, by decide +kernel, by decide +kernel, hna, fun o' => ?_⟩
  have hv := ht _ (List.mem_of_getElem? hx)
  have hraw := (obsRecs_chain (owPreExec hok)).step_at hx
  have hty := (obsStep_typed hv).1 hraw
  have hrej : (safeInterface pm kAtomic mutexLayout (gK OWObs.ty) OWObs.T OWObs.D).reject
      OWObs.steps[2].req OWObs.steps[2].ctx (OObs.typed _ _ hv) OWObs.steps[2].pre :=
    .inr ⟨_, hty, fun h => hna (by
      have h2 := h.2.1
      rw [show eLabel OWObs.steps[2].req OWObs.steps[2].ctx
        (OObs.typed OWObs.steps[2].req OWObs.steps[2].obs hv).1 =
        eLabel OWObs.steps[2].req OWObs.steps[2].ctx OWObs.steps[2].obs.1 from
        eLabel_typed _] at h2
      exact h2)⟩
  exact ⟨(oclass_obs _ _ _ o' _).1 ⟨_, hty⟩, (safeClass_obs _ _ _ o' _).2.2.1 hrej⟩

end Ern.ControlFlow
