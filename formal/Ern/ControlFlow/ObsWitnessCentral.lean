import Ern.ControlFlow.ObsWitnessBase

/-!
# Evaluation model with two content regimes: the central witness

Two executions of one program and one schedule on the raw instance (B1.4.1.4; B1.8, P35; C44, C51
item 2(d)). The unit `x` is that of the `Atomic` leaf 1, `p` is the `Synchronized` leaf 3.
Context 1 reads `x` with `acquire` and writes what it read in `p`; context 2 reads `p` and writes
what it read in `x` with `release`. In the event graph the read of `p` by context 2 is before the
write of `p` by context 1 for `hb`, through the `sw` edge of the release write to the acquire
read. The initial content of `p` is 0.

* `witness_central_one`: both reads observe 1. The execution is typed, of the same inherited
  states as the execution of `witness_cycle_through_store`, a `SafeConcurrentTrace`, with the
  correspondence of values of the `Atomic` units. The observation of `p` is not justified: its only justified value
  is the initial content 0.
* `witness_central_zero`: both reads observe 0, with no step reordered. The execution is typed, a
  `SafeConcurrentTrace`, with the correspondence of values and the correspondence of the
  `Synchronized` observations.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace OW42

/-- The initial state of the witness. -/
abbrev st₀ : EState := (owInit tyB T D V0 prog).st

/-- The last configuration of the run. -/
abbrev fin (v : Nat) := owFinal tyB T D V0 prog (sched v) .localStop

set_option maxHeartbeats 4000000 in
/-- The projection of the trace that observes 1 is the projection of the trace `GW42.trC`. -/
theorem labels1_eq : oprojLabels (tr 1) = GW42.lblsC := by decide +kernel

/-- The projected labels of the trace that observes 0 (C4, C37, C40; Spec 1 §60, §66). -/
def lbls0 : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .readShared 1 1 1 .acquire 0,
   .writeShared 1 1 [3] none .store, .kernel 2 (.read 2 [3]),
   .writeShared 2 2 [1] (some .release) .store]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace that observes 0 is `lbls0`. -/
theorem labels0_eq : oprojLabels (tr 0) = lbls0 := by decide +kernel

set_option maxHeartbeats 8000000 in
/-- The inherited states of the execution that observes 1 are those of the execution of
`witness_cycle_through_store`: the two machines take the labelled steps of the same labels from
the same state. -/
theorem sigma1_eq : ∀ i, σ 1 i = GW42.σC i := by
  have hok : owOk tyB T D V0 prog (sched 1) .localStop = true := by decide +kernel
  have hokC : gOk tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td true 1)
      .localStop = true := by decide +kernel
  have hch := obsRecs_chain (owPreExec hok)
  have hchC := opSteps_chain (gPreExec hokC)
  have hls : ∀ i lbl, ((steps 1).map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (σ 1 i) (σ 1 (i + 1)) := ochain_lstep hch
  have hlsC : ∀ i lbl, ((GW42.steps tyB GW42.Td true 1).map fun x =>
      eLabel x.req x.ctx x.obs)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (GW42.σC i) (GW42.σC (i + 1)) := chain_lstep hchC
  have hmap : ((steps 1).map fun x => eLabel x.req x.ctx x.obs.1) = GW42.lblsC :=
    (obsRecs_labels _ _).trans labels1_eq
  have hmapC : ((GW42.steps tyB GW42.Td true 1).map fun x => eLabel x.req x.ctx x.obs) =
      GW42.lblsC := (opSteps_labels _ _).trans GW42.labelsC_eq
  rw [hmap] at hls
  rw [hmapC] at hlsC
  have h0 : σ 1 0 = GW42.σC 0 := (oNamed_zero hch).trans (eNamed_zero hchC).symm
  have hle := named_unique h0 hls hlsC
  have hlen : ((steps 1).map ObsRec.toE).length = 8 := by decide +kernel
  have hlenC : (GW42.steps tyB GW42.Td true 1).length = 8 := by decide +kernel
  intro i
  cases Nat.lt_or_ge i 8 with
  | inl hi => exact hle i (Nat.le_of_lt hi)
  | inr hi =>
    have e₁ : σ 1 i = σ 1 8 := (eNamed_ge (hlen ▸ hi)).trans (by rw [hlen]; rfl)
    have e₂ : GW42.σC i = GW42.σC 8 := (eNamed_ge (hlenC ▸ hi)).trans (by rw [hlenC]; rfl)
    rw [e₁, e₂]
    exact hle 8 (Nat.le_refl 8)

/-- The storage identities and the initial writes of the execution that observes 1 (C29, C31):
those of the execution of `witness_cycle_through_store`, on the same projection. -/
def dat1 : AccessData (GW42.G true 1).toGraph (oprojLabels (tr 1)) GW42.K :=
  (labels1_eq.trans GW42.labelsC_eq.symm) ▸ GW42.datC

set_option maxHeartbeats 8000000 in
/-- The trace that observes 0 is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRun0 {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout (σ 0) lbls0 := by
  have hok : owOk tyB T D V0 prog (sched 0) .localStop = true := by decide +kernel
  have hls : ∀ i lbl, ((steps 0).map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (σ 0 i) (σ 0 (i + 1)) :=
    ochain_lstep (obsRecs_chain (owPreExec hok))
  have hmap : ((steps 0).map fun x => eLabel x.req x.ctx x.obs.1) = lbls0 :=
    (obsRecs_labels _ _).trans labels0_eq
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

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution that observes 0 (C29, C31). -/
def dat0 : AccessData (GW42.G true 0).toGraph (oprojLabels (tr 0)) GW42.K :=
  ⟨GW42.sidC, GW42.init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := oprojLabels (tr 0)) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

end OW42

/-- `SafeConcurrentTrace` along an equality of the named states and of the labels. -/
theorem safeTrace_congr {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {R : CtlOrders}
    {E : Type} {G : Events.Graph E Nat Nat Nat Nat} {K : StepEvents E}
    {σ σ' : Nat → RefState} {lbls lbls' : List Label} (hσ : σ' = σ) (hl : lbls' = lbls)
    {A : AccessData G lbls K} (h : SafeConcurrentTrace pm ks L R σ lbls G K A) :
    SafeConcurrentTrace pm ks L R σ' lbls' G K (hl ▸ A) := by
  subst hσ; subst hl; exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: an observation of a `Synchronized` leaf that no source justifies** (B1.4.1.4; B1.8,
P35; C44, C51 item 2(d); C33). On the raw instance, with the leaf 3 observed, the initial content
0 and the initial store `bV0` restricted to the domain of the instance, the program and
the schedule of `witness_cycle_through_store` have an execution in which the read of `x` and the
read of `p` observe 1, with the graph of that witness. Its observations are typed; context 2
observes 1 on the leaf 3 at step 6; its inherited states are those of that witness; it is a
`SafeConcurrentTrace` without a race, and the correspondence of values of the `Atomic` units
holds. The correspondence of the `Synchronized` observations fails: the only value justified
for the observation of step 6 is the initial content 0, since the only step that fixes the leaf 3
has its event after the event of step 6 for `hb`. -/
theorem witness_central_one {pm : ProviderMeta} :
    OExecution (noRealFail (owI tyB OW42.T OW42.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D) .localStop atomicStatics
      OW42.V0 OW42.prog (OW42.tr 1) (OW42.fin 1) (GW42.G true 1).toGraph GW42.K ∧
    TypedObs (gK tyB) (OW42.steps 1) ∧
    (∃ x, (OW42.steps 1)[6]? = some x ∧ x.ctx = 2 ∧ x.req.syncAt x.obs.2 3 = some 1) ∧
    (∀ i, OW42.σ 1 i = GW42.σC i) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 1) (oprojLabels (OW42.tr 1))
      (GW42.G true 1).toGraph GW42.K OW42.dat1 ∧
    (∀ a b, ¬ (GW42.G true 1).toGraph.Race a b) ∧
    ValueCorr kAtomic ((OW42.steps 1).map ObsRec.toE) (GW42.G true 1).toGraph GW42.K ∧
    ¬ SyncCorr kAtomic OW42.st₀ (OW42.steps 1) (GW42.G true 1).toGraph GW42.K OW42.init0 ∧
    ∀ v, Justified kAtomic OW42.st₀ (OW42.steps 1) (GW42.G true 1).toGraph GW42.K OW42.init0
      6 3 v ↔ v = 0 := by
  have hok : owOk tyB OW42.T OW42.D OW42.V0 OW42.prog (OW42.sched 1) .localStop = true := by
    decide +kernel
  have hcons : (GW42.G true 1).toGraph.EventConsistent := by decide +kernel
  have hobs : ∃ x, (OW42.steps 1)[6]? = some x ∧ x.ctx = 2 ∧
      x.req.syncAt x.obs.2 3 = some 1 := by
    have h : ((OW42.steps 1)[6]?.bind fun x =>
        if x.ctx = 2 then x.req.syncAt x.obs.2 3 else none) = some 1 := by decide +kernel
    obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.1 h
    split at hs
    · rename_i hc; exact ⟨x, hx, hc, hs⟩
    · cases hs
  have hno : ∀ k, ¬ SrcStep kAtomic (OW42.steps 1) (GW42.G true 1).toGraph GW42.K 6 3 k :=
    fun k hk => (by decide +kernel : ∀ k ∈ List.range (OW42.steps 1).length,
      ¬ SrcStep kAtomic (OW42.steps 1) (GW42.G true 1).toGraph GW42.K 6 3 k) k
        (List.mem_range.2 (fixS_lt hk.1)) hk
  have hjust : ∀ v, Justified kAtomic OW42.st₀ (OW42.steps 1) (GW42.G true 1).toGraph GW42.K
      OW42.init0 6 3 v ↔ v = 0 := fun v =>
    ⟨fun h => by
      rcases h with ⟨k, hk, -⟩ | ⟨-, h0⟩
      · exact absurd hk (hno k)
      · exact h0.symm,
     fun h => by subst h; exact .inr ⟨by decide +kernel, rfl⟩⟩
  refine ⟨owExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
      (by decide +kernel), typedObs_of_check (by decide +kernel), hobs, OW42.sigma1_eq,
    safeTrace_congr (funext OW42.sigma1_eq) (OW42.labels1_eq.trans GW42.labelsC_eq.symm)
      (witness_cycle_safe (pm := pm)).1,
    (witness_cycle_safe (pm := pm)).2.2.2.2.2.2, valueCorr_of_check (by decide +kernel), ?_,
    hjust⟩
  intro h
  obtain ⟨x, hx, -, hs⟩ := hobs
  exact absurd ((hjust 1).1 (h 6 x 3 1 hx hs)) (by decide)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the same program and schedule with justified observations** (B1.4.1.4; B1.8, P35;
C44, C51 item 2(d); C33). With the same program and the same schedule as
`witness_central_one`, the read of `x` and the read of `p` observe 0. The execution is typed; it
is a `SafeConcurrentTrace`, Q1–Q4 and the condition on the controller leaves hold, and no pair of
events of its graph is in a race; the correspondence of values of the `Atomic` units and the
correspondence of the `Synchronized` observations hold: the observation of the leaf 3 has the
initial source. No step is reordered: the contexts of the moves and of the steps are those of
`witness_central_one`. -/
theorem witness_central_zero {pm : ProviderMeta} :
    OExecution (noRealFail (owI tyB OW42.T OW42.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D) .localStop atomicStatics
      OW42.V0 OW42.prog (OW42.tr 0) (OW42.fin 0) (GW42.G true 0).toGraph GW42.K ∧
    TypedObs (gK tyB) (OW42.steps 0) ∧
    (∃ x, (OW42.steps 0)[6]? = some x ∧ x.ctx = 2 ∧ x.req.syncAt x.obs.2 3 = some 0) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
    CorrQ1 (GW42.G true 0).toGraph (oprojLabels (OW42.tr 0)) GW42.K OW42.dat0 ∧
    CorrQ2 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
    CorrQ3 OW42.dat0 ∧
    CorrQ4 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0)) GW42.K ∧
    CtlAtomic kAtomic mutexLayout (OW42.σ 0) (oprojLabels (OW42.tr 0)) ∧
    (∀ a b, ¬ (GW42.G true 0).toGraph.Race a b) ∧
    ValueCorr kAtomic ((OW42.steps 0).map ObsRec.toE) (GW42.G true 0).toGraph GW42.K ∧
    SyncCorr kAtomic OW42.st₀ (OW42.steps 0) (GW42.G true 0).toGraph GW42.K OW42.init0 ∧
    (OW42.sched 0).map Move.ctx = (OW42.sched 1).map Move.ctx ∧
    (OW42.steps 0).map ObsRec.ctx = (OW42.steps 1).map ObsRec.ctx := by
  have hok : owOk tyB OW42.T OW42.D OW42.V0 OW42.prog (OW42.sched 0) .localStop = true := by
    decide +kernel
  have hcons : (GW42.G true 0).toGraph.EventConsistent := by decide +kernel
  have hex : OExecution (noRealFail (owI tyB OW42.T OW42.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D) .localStop atomicStatics
      OW42.V0 OW42.prog (OW42.tr 0) (OW42.fin 0) (GW42.G true 0).toGraph GW42.K :=
    owExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hobs : ∃ x, (OW42.steps 0)[6]? = some x ∧ x.ctx = 2 ∧
      x.req.syncAt x.obs.2 3 = some 0 := by
    have h : ((OW42.steps 0)[6]?.bind fun x =>
        if x.ctx = 2 then x.req.syncAt x.obs.2 3 else none) = some 0 := by decide +kernel
    obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.1 h
    split at hs
    · rename_i hc; exact ⟨x, hx, hc, hs⟩
    · cases hs
  have hso : StepOrders kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K :=
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hul : UnitLeaf kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K :=
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0)
      (oprojLabels (OW42.tr 0)) (GW42.G true 0).toGraph GW42.K OW42.dat0 :=
    ⟨OW42.labels0_eq ▸ OW42.encapRun0, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 (GW42.G true 0).toGraph (oprojLabels (OW42.tr 0)) GW42.K OW42.dat0 := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 OW42.dat0 := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout (OW42.σ 0) (oprojLabels (OW42.tr 0)) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hex, typedObs_of_check (by decide +kernel), hobs, hS, hq1, hq2, hq3,
    corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12,
    valueCorr_of_check (by decide +kernel), syncCorr_of_check (by decide +kernel), rfl,
    by decide +kernel⟩

end Ern.ControlFlow
