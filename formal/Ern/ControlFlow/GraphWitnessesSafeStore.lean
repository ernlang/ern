import Ern.ControlFlow.GraphWitnessesSafe
import Ern.ControlFlow.GraphWitnessesOrder

/-!
# Evaluation model: the executions through the logical store as safe concurrent traces

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7, with the reference model of Spec 2 (C51, C52). The design text is not normative; the
frozen specifications prevail.

* `witness_store_safe` (B1.4.7; C51 item 2, C52; C33): the execution of `witness_store_ordered`
  is a `SafeConcurrentTrace`, with Q1–Q4 and the condition on the controller leaves, and no pair
  of its events is in a race.
* `witness_cycle_safe` (B1.4.7, B1.1.9; C51 item 2, C52; C33): so is the execution of
  `witness_cycle_through_store`, in which a value that no initial write has circulates through a
  leaf of the logical store. The conditions of the reference order the two accesses of that
  leaf by `hb`; they do not relate this order to the order of the trace.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

namespace GW42

/-- The trace of the execution in which context 2 runs first. -/
abbrev trT := gTrace tyB Td D bV0 (prog tyB Td) (sched tyB Td false 0) .localStop
/-- Its named states. -/
abbrev σT := gNamed tyB Td D bV0 (prog tyB Td) (sched tyB Td false 0) .localStop

/-- Its projected labels (C4, C37, C40; Spec 1 §60, §66). -/
def lblsT : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .kernel 2 (.read 2 [3]),
   .writeShared 2 2 [1] (some .release) .store, .readShared 1 1 1 .acquire 0,
   .writeShared 1 1 [3] none .store]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace is `lblsT`. -/
theorem labelsT_eq : eprojLabels trT = lblsT := by decide +kernel

set_option maxHeartbeats 8000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRunT {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σT lblsT := by
  have hok : gOk tyB Td D bV0 (prog tyB Td) (sched tyB Td false 0) .localStop = true := by
    decide +kernel
  have hls : ∀ i lbl, ((steps tyB Td false 0).map fun x => eLabel x.req x.ctx x.obs)[i]? =
      some lbl → LStep kAtomic mutexLayout lbl (σT i) (σT (i + 1)) :=
    chain_lstep (opSteps_chain (gPreExec hok))
  have hmap : ((steps tyB Td false 0).map fun x => eLabel x.req x.ctx x.obs) = lblsT :=
    (opSteps_labels _ _).trans labelsT_eq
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

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sidT (e : Fin 11) : Nat :=
  if e.val = 0 ∨ e.val = 8 ∨ e.val = 9 then 1 else if e.val = 7 ∨ e.val = 10 then 3 else 0

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution (C29, C31). -/
def datT : AccessData (G false 0).toGraph (eprojLabels trT) K :=
  ⟨sidT, init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := eprojLabels trT) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

/-- The trace of the execution in which context 1 runs first and observes 1. -/
abbrev trC := gTrace tyB Td D bV0 (prog tyB Td) (sched tyB Td true 1) .localStop
/-- Its named states. -/
abbrev σC := gNamed tyB Td D bV0 (prog tyB Td) (sched tyB Td true 1) .localStop

/-- Its projected labels (C4, C37, C40; Spec 1 §60, §66). -/
def lblsC : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .readShared 1 1 1 .acquire 1,
   .writeShared 1 1 [3] none .store, .kernel 2 (.read 2 [3]),
   .writeShared 2 2 [1] (some .release) .store]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace is `lblsC`. -/
theorem labelsC_eq : eprojLabels trC = lblsC := by decide +kernel

set_option maxHeartbeats 8000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRunC {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σC lblsC := by
  have hok : gOk tyB Td D bV0 (prog tyB Td) (sched tyB Td true 1) .localStop = true := by
    decide +kernel
  have hls : ∀ i lbl, ((steps tyB Td true 1).map fun x => eLabel x.req x.ctx x.obs)[i]? =
      some lbl → LStep kAtomic mutexLayout lbl (σC i) (σC (i + 1)) :=
    chain_lstep (opSteps_chain (gPreExec hok))
  have hmap : ((steps tyB Td true 1).map fun x => eLabel x.req x.ctx x.obs) = lblsC :=
    (opSteps_labels _ _).trans labelsC_eq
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

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sidC (e : Fin 11) : Nat :=
  if e.val = 0 ∨ e.val = 7 ∨ e.val = 10 then 1 else if e.val = 8 ∨ e.val = 9 then 3 else 0

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution (C29, C31). -/
def datC : AccessData (G true 1).toGraph (eprojLabels trC) K :=
  ⟨sidC, init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := eprojLabels trC) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

end GW42

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the ordered execution through the logical store is a safe concurrent trace**
(B1.4.7; C51 item 2, C52; C29–C31, C50; C33). The execution of `witness_store_ordered` is a
`SafeConcurrentTrace`; Q1–Q4 and the condition on the controller leaves hold, and no pair of
events of its graph is in a race. -/
theorem witness_store_safe {pm : ProviderMeta} :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT)
      (GW42.G false 0).toGraph GW42.K GW42.datT ∧
    CorrQ1 (GW42.G false 0).toGraph (eprojLabels GW42.trT) GW42.K GW42.datT ∧
    CorrQ2 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT)
      (GW42.G false 0).toGraph GW42.K GW42.datT ∧
    CorrQ3 GW42.datT ∧
    CorrQ4 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT) GW42.K ∧
    CtlAtomic kAtomic mutexLayout GW42.σT (eprojLabels GW42.trT) ∧
    ∀ a b, ¬ (GW42.G false 0).toGraph.Race a b := by
  obtain ⟨⟨hex, hso, hul, -⟩, -⟩ := witness_store_ordered
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σT
      (eprojLabels GW42.trT) (GW42.G false 0).toGraph GW42.K GW42.datT :=
    ⟨GW42.labelsT_eq ▸ GW42.encapRunT, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 (GW42.G false 0).toGraph (eprojLabels GW42.trT) GW42.K GW42.datT := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT)
      (GW42.G false 0).toGraph GW42.K GW42.datT :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 GW42.datT := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout GW42.σT (eprojLabels GW42.trT) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the execution with a value that circulates through the logical store is a safe
concurrent trace** (B1.4.7, B1.1.9; C51 item 2, C52; C29–C31, C50; C33). The execution of
`witness_cycle_through_store` is a `SafeConcurrentTrace`; Q1–Q4 and the condition on the
controller leaves hold, and no pair of events of its graph is in a race. The two accesses of the
leaf of the logical store are ordered by `hb`, the read before the write; the trace has the
write before the read, and the read returns the content written. -/
theorem witness_cycle_safe {pm : ProviderMeta} :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC)
      (GW42.G true 1).toGraph GW42.K GW42.datC ∧
    CorrQ1 (GW42.G true 1).toGraph (eprojLabels GW42.trC) GW42.K GW42.datC ∧
    CorrQ2 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC)
      (GW42.G true 1).toGraph GW42.K GW42.datC ∧
    CorrQ3 GW42.datC ∧
    CorrQ4 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) GW42.K ∧
    CtlAtomic kAtomic mutexLayout GW42.σC (eprojLabels GW42.trC) ∧
    ∀ a b, ¬ (GW42.G true 1).toGraph.Race a b := by
  obtain ⟨⟨hex, hso, hul, -⟩, -⟩ := witness_cycle_through_store
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σC
      (eprojLabels GW42.trC) (GW42.G true 1).toGraph GW42.K GW42.datC :=
    ⟨GW42.labelsC_eq ▸ GW42.encapRunC, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 (GW42.G true 1).toGraph (eprojLabels GW42.trC) GW42.K GW42.datC := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC)
      (GW42.G true 1).toGraph GW42.K GW42.datC :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 GW42.datC := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout GW42.σC (eprojLabels GW42.trC) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12⟩

end Ern.ControlFlow
