import Ern.ControlFlow.GraphWitnesses

/-!
# Evaluation model: the execution with crossed writes as a safe concurrent trace

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with the
reference model of Spec 2 (C51, C52). The design text is not normative; the frozen
specifications prevail.

* `eNamed_zero`, `chain_lstep` (B1.1.8; C4): each step of a chain of the enriched instance is a
  labelled step of the reference between its named states.
* `witness_crossed_safe` (B1.4.1.4; C51 item 2, C52; C33): the execution of
  `witness_crossed_writes` is a `SafeConcurrentTrace`; Q1–Q4 and the condition on the controller
  leaves hold, and no pair of events of its graph is in a race.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

/-! ## The reference steps of a chain (B1.1.8; C4) -/

section Chain

variable {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}

/-- The first named state of a chain is the inherited state it starts from (B1.1.8). -/
theorem eNamed_zero {st : EState} {xs : List (OpStep ks K)} (h : Chain L T D st xs) :
    eNamed st xs 0 = st.1 := by
  cases h with
  | nil => rfl
  | cons _ _ => rfl

/-- **B1.1.8; C4**: each step of a chain of the enriched instance is a labelled step of the
reference, on the projected label, between the named states. -/
theorem chain_lstep {st₀ : EState} {steps : List (OpStep ks K)} (h : Chain L T D st₀ steps) :
    ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs)[i]? = some lbl →
      LStep ks L lbl (eNamed st₀ steps i) (eNamed st₀ steps (i + 1)) := by
  induction h with
  | nil => intro i lbl hl; cases hl
  | @cons x xs hs hr ih =>
    intro i lbl hl
    cases i with
    | zero =>
      have e : eNamed x.pre (x :: xs) 1 = eNamed x.post xs 0 := rfl
      cases hl
      rw [e, eNamed_zero hr]
      exact hs.2.1
    | succ j => exact ih j lbl hl

end Chain

/-! ## The execution with crossed writes (B1.4.1.4; C51, C52) -/

namespace GW7

/-- The projected labels of the trace (C4, C37, C40; Spec 1 §60). -/
def lbls : List Label :=
  [.kernel 0 (.derive 0 [1, 2] .observe), .kernel 0 (.derive 0 [1, 2] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [],
   .writeShared 1 1 [1] (some .relaxed) .store, .writeShared 1 1 [2] (some .relaxed) .store,
   .terminate 1,
   .writeShared 2 2 [2] (some .relaxed) .store, .writeShared 2 2 [1] (some .relaxed) .store,
   .terminate 2, .join 0 1, .join 0 2, .kernel 0 (.read 0 [1]), .kernel 0 (.read 0 [2])]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace is `lbls`. -/
theorem labels_eq : eprojLabels tr = lbls := by decide +kernel

/-- The three conditions of an encapsulated step, on a step that is not an `alloc` (C22). -/
local macro "encap_step" : tactic => `(tactic| (
  refine ⟨by unfold RestrictedStep; decide +kernel, ?_, by decide +kernel⟩
  unfold ControllerRestriction
  rw [actualFootprint_of_not_alloc]
  · decide +kernel
  · intro _ _ _ _ h; cases h))

set_option maxHeartbeats 8000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRun {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σ lbls := by
  have hok : gOk ty0 T D bV0 prog sched .localStop = true := by decide +kernel
  have hls : ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (σ i) (σ (i + 1)) :=
    chain_lstep (opSteps_chain (gPreExec hok))
  have hmap : (steps.map fun x => eLabel x.req x.ctx x.obs) = lbls :=
    (opSteps_labels _ _).trans labels_eq
  rw [hmap] at hls
  refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
  match i, hi with
  | 0, _ => cases hlb; encap_step
  | 1, _ => cases hlb; encap_step
  | 2, _ => cases hlb; encap_step
  | 3, _ => cases hlb; encap_step
  | 4, _ => cases hlb; encap_step
  | 5, _ => cases hlb; encap_step
  | 6, _ => cases hlb; encap_step
  | 7, _ => cases hlb; encap_step
  | 8, _ => cases hlb; encap_step
  | 9, _ => cases hlb; encap_step
  | 10, _ => cases hlb; encap_step
  | 11, _ => cases hlb; encap_step
  | 12, _ => cases hlb; encap_step
  | 13, _ => cases hlb; encap_step

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sid (e : Fin 20) : Nat :=
  if e.val = 0 ∨ e.val = 8 ∨ e.val = 13 ∨ e.val = 18 then 1
  else if e.val = 1 ∨ e.val = 9 ∨ e.val = 12 ∨ e.val = 19 then 2 else 0

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution (C29, C31). -/
def dat : AccessData G.toGraph (eprojLabels tr) K :=
  ⟨sid, init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := eprojLabels tr) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

end GW7

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the execution with crossed writes is a safe concurrent trace** (B1.4.1.4; C51
item 2, C52; C29–C31, C50; C33). The execution of `witness_crossed_writes` is a
`SafeConcurrentTrace`; Q1–Q4 and the condition on the controller leaves hold, and no pair of
events of its graph is in a race. By `no_total_order`, no total order of its four writes that is
compatible with `po` gives the values that its reads observe. -/
theorem witness_crossed_safe {pm : ProviderMeta} :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr)
      GW7.G.toGraph GW7.K GW7.dat ∧
    CorrQ1 GW7.G.toGraph (eprojLabels GW7.tr) GW7.K GW7.dat ∧
    CorrQ2 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K
      GW7.dat ∧
    CorrQ3 GW7.dat ∧
    CorrQ4 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.K ∧
    CtlAtomic kAtomic mutexLayout GW7.σ (eprojLabels GW7.tr) ∧
    ∀ a b, ¬ GW7.G.toGraph.Race a b := by
  obtain ⟨hex, hso, hul, -⟩ := witness_crossed_writes
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr)
      GW7.G.toGraph GW7.K GW7.dat :=
    ⟨GW7.labels_eq ▸ GW7.encapRun, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 GW7.G.toGraph (eprojLabels GW7.tr) GW7.K GW7.dat := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph
      GW7.K GW7.dat :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 GW7.dat := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout GW7.σ (eprojLabels GW7.tr) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12⟩

end Ern.ControlFlow
