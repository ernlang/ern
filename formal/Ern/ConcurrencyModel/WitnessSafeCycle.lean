import Ern.ConcurrencyModel.WitnessSafeShared

/-!
# An encapsulated trace whose graph carries a cycle of `po ∪ sw ∪ rf` (C34.6; C51 item 2(a))

An execution of the reference from the initial state of Spec 1 §47 under the test contract of the
atomic witnesses (`WitnessAtomic`), with a hand-written graph in the format of `WitnessSafeShared`,
its correspondence K1–K4 and the data of reading 9. `x` is the leaf 1 and `y` the leaf 2, both
`Atomic(4, 4)`; the atomic unit of a leaf is the leaf itself.

Steps (`scL`), contexts numbered in their order of creation (C4):

* `c0`: `o1 := derive(root, Observe, {x, y})`, `o2 := derive(root, Observe, {x, y})`,
  `spawn c1` yielding `o1`;
* `c1`: `readShared(o1, x, relaxed)`, `spawn c2` yielding `o1`;
* `c2`: `writeShared(o1, {y})` of kind `store` with `relaxed`;
* `c0`: `spawn c3` yielding `o2`;
* `c3`: `readShared(o2, y, relaxed)`, `spawn c4` yielding `o2`;
* `c4`: `writeShared(o2, {x})` of kind `store` with `relaxed`.

Events of the graph (`scG`); `po` is the order of the indices within each context (C28):

* `c0`: `0` initial write of `x`, `1` initial write of `y` (C31; events of no step), `2` and `3`
  the two `derive`, `4` `spawn(c1)`, `10` `spawn(c3)`;
* `c1`: `5` `start(c1)`, `6` `R_rlx(x) = 42`, `7` `spawn(c2)`;
* `c2`: `8` `start(c2)`, `9` `W_rlx(y, 42)`;
* `c3`: `11` `start(c3)`, `12` `R_rlx(y) = 42`, `13` `spawn(c4)`;
* `c4`: `14` `start(c4)`, `15` `W_rlx(x, 42)`.

`rf`: `15 → 6`, `9 → 12`. `mo`: `0 → 15`, `1 → 9`. The graph has a cycle of `po ∪ sw ∪ rf`
(`sc_cycle`), so the execution is not a `SafeConcurrentTrace` (`witness_cc_unsafe`). Its twin has
the same steps and states; each read reads the initial write of its unit, every value `0`
(`sctL`, `sctG`); it is a `SafeConcurrentTrace` with no race (`witness_cct_safe`).

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

namespace Ern.ConcurrencyModel

open Relation
open Ern.MemoryModel Ern.MemoryModel.Access Events

variable {pm : ProviderMeta}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## Material -/

/-- The labels of the execution (C4, C37, C39; Spec 1 §60). -/
def scL : List Label :=
  [.kernel 0 (.derive 0 [1, 2] .observe), .kernel 0 (.derive 0 [1, 2] .observe),
   .spawn 0 [1] [], .readShared 1 1 1 .relaxed 42, .spawn 1 [1] [],
   .writeShared 2 1 [2] (some .relaxed) .store, .spawn 0 [2] [],
   .readShared 3 2 2 .relaxed 42, .spawn 3 [2] [],
   .writeShared 4 2 [1] (some .relaxed) .store]

/-- After `c0 : derive(root, Observe, {x, y})`, authority 1 (Spec 1 §60). -/
def scS1 : SC := v0.set (deriveEff (v0.view 0) 0 [1, 2] .observe)
/-- After `c0 : derive(root, Observe, {x, y})`, authority 2 (Spec 1 §60). -/
def scS2 : SC := scS1.set (deriveEff (scS1.view 0) 0 [1, 2] .observe)
/-- After `c0 : spawn c1` yielding authority 1 (C4). -/
def scS3 : SC := spawnEff scS2 0 [1] []
/-- After `c1 : spawn c2` yielding authority 1 (C4). -/
def scS5 : SC := spawnEff scS3 1 [1] []
/-- After `c2 : writeShared({y})` (C39). -/
def scS6 : SC := wrS scS5 2 2
/-- After `c0 : spawn c3` yielding authority 2 (C4). -/
def scS7 : SC := spawnEff scS6 0 [2] []
/-- After `c3 : spawn c4` yielding authority 2 (C4). -/
def scS9 : SC := spawnEff scS7 3 [2] []
/-- After `c4 : writeShared({x})` (C39). -/
def scS10 : SC := wrS scS9 4 1

/-- The states of the execution; a `readShared` keeps the state (C37). -/
def scσ : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (scS1, [], []) | 2 => (scS2, [], []) | 3 => (scS3, [], [])
  | 4 => (scS3, [], []) | 5 => (scS5, [], []) | 6 => (scS6, [], []) | 7 => (scS7, [], [])
  | 8 => (scS7, [], []) | 9 => (scS9, [], []) | _ => (scS10, [], [])

/-- The graph of the execution (C27, C28, C31): one event per step, the `start` marker of each
created context, and the initial writes of `x` and `y`, non-atomic, designating their units, events
of `c0` before the events of its steps. -/
def scG : ListGraph 16 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨10, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => ⟨0, ⟨10, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
    | 2 => pEv 0 0 | 3 => pEv 0 1 | 4 => lEv 0 2 0 (.spawn 1)
    | 5 => lEv 1 2 1 (.start 1) | 6 => accEv 1 3 (.atomic 1 .relaxed (.read 42))
    | 7 => lEv 1 4 0 (.spawn 2)
    | 8 => lEv 2 4 1 (.start 2) | 9 => accEv 2 5 (.atomic 2 .relaxed (.write 42))
    | 10 => lEv 0 6 0 (.spawn 3)
    | 11 => lEv 3 6 1 (.start 3) | 12 => accEv 3 7 (.atomic 2 .relaxed (.read 42))
    | 13 => lEv 3 8 0 (.spawn 4)
    | 14 => lEv 4 8 1 (.start 4) | _ => accEv 4 9 (.atomic 1 .relaxed (.write 42))
  uRange := rLeaf
  rf := [(15, 6), (9, 12)]
  mo := [(0, 15), (1, 9)]

/-- The correspondence of the execution and of its twin (C26–C28): the event of each step and the
`start` marker of each created context. -/
def scK : StepEvents (Fin 16) :=
  listK [2, 3, 4, 6, 7, 9, 10, 12, 13, 15] [(1, 5), (2, 8), (3, 11), (4, 14)] []

/-- The storage identity of an access event (reading 9; C27, C29, C50): the place of the accessed
leaf. -/
def scSid (e : Fin 16) : Nat :=
  if e.val = 0 ∨ e.val = 6 ∨ e.val = 15 then 1 else if e.val = 1 ∨ e.val = 9 ∨ e.val = 12 then 2
  else 0

/-- The initial writes (C31): the events `0` and `1`. -/
def scInit (e : Fin 16) : Bool := decide (e.val < 2)

/-- The data of reading 9 of the execution (C29, C31): the storage identities `scSid` and the
initial writes `scInit`. -/
def scD : AccessData scG.toGraph scL scK :=
  ⟨scSid, scInit, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := scL) (listK_none (by decide)) (by decide +kernel)⟩

/-! ## The execution and its correspondence -/

/-- The execution is an `EncapsulatedTrace` with named states from the initial state (C51 item 1). -/
theorem sc_run : EncapRun pm kAtomic mutexLayout scσ scL := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 3, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 4, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 5, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 6, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 7, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 8, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 9, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩

/-- The correspondence K1–K4 of the execution, with the provenance of roles (C26–C28, C32, C47). -/
theorem sc_corresponds : Corresponds scG.toGraph scσ scL scK :=
  corresponds_of_check _ _ _ [(2, 1), (4, 2), (6, 3), (8, 4)] _ _ _ (by decide +kernel) (by decide)
    (by decide +kernel)

/-! ## The cycle -/

/-- The eight edges of the cycle (C28, C31, C32.2): `po`, `sw` (context creation) and `rf`. -/
theorem sc_edges : scG.toGraph.po 6 7 ∧ scG.toGraph.SW 7 8 ∧ scG.toGraph.po 8 9 ∧
    scG.toGraph.rf 9 12 ∧ scG.toGraph.po 12 13 ∧ scG.toGraph.SW 13 14 ∧ scG.toGraph.po 14 15 ∧
    scG.toGraph.rf 15 6 := by decide +kernel

/-- The edges of `sc_edges` form a cycle of `po ∪ sw ∪ rf` through the read of `x` (C34.6,
`Graph.PoSwRf`). -/
theorem sc_cycle : TransGen scG.toGraph.PoSwRf 6 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-! ## The rejected trace -/

/-- **Encapsulated trace with a causal cycle** (C51 item 2(a); C34.6): for any data of reading 9,
the execution is not a `SafeConcurrentTrace`; its graph fails conjunct 6 of `EventConsistent`. -/
theorem witness_cc_unsafe : ∀ D : AccessData scG.toGraph scL scK,
    ¬ SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK D :=
  fun _ h => h.consistent.2.2.2.2.2.1 6 sc_cycle

/-! ## The twin -/

/-- The labels of the twin (C4, C37, C39; Spec 1 §60): those of `scL`, each read of value `0`. -/
def sctL : List Label :=
  [.kernel 0 (.derive 0 [1, 2] .observe), .kernel 0 (.derive 0 [1, 2] .observe),
   .spawn 0 [1] [], .readShared 1 1 1 .relaxed 0, .spawn 1 [1] [],
   .writeShared 2 1 [2] (some .relaxed) .store, .spawn 0 [2] [],
   .readShared 3 2 2 .relaxed 0, .spawn 3 [2] [],
   .writeShared 4 2 [1] (some .relaxed) .store]

/-- The graph of the twin (C27, C28, C31): the events of `scG`, every value `0`; each read reads by
`rf` the initial write of its unit. -/
def sctG : ListGraph 16 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨10, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => ⟨0, ⟨10, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
    | 2 => pEv 0 0 | 3 => pEv 0 1 | 4 => lEv 0 2 0 (.spawn 1)
    | 5 => lEv 1 2 1 (.start 1) | 6 => accEv 1 3 (.atomic 1 .relaxed (.read 0))
    | 7 => lEv 1 4 0 (.spawn 2)
    | 8 => lEv 2 4 1 (.start 2) | 9 => accEv 2 5 (.atomic 2 .relaxed (.write 0))
    | 10 => lEv 0 6 0 (.spawn 3)
    | 11 => lEv 3 6 1 (.start 3) | 12 => accEv 3 7 (.atomic 2 .relaxed (.read 0))
    | 13 => lEv 3 8 0 (.spawn 4)
    | 14 => lEv 4 8 1 (.start 4) | _ => accEv 4 9 (.atomic 1 .relaxed (.write 0))
  uRange := rLeaf
  rf := [(0, 6), (1, 12)]
  mo := [(0, 15), (1, 9)]

/-- The data of reading 9 of the twin (C29, C31): those of `scD`. -/
def sctD : AccessData sctG.toGraph sctL scK :=
  ⟨scSid, scInit, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := sctL) (listK_none (by decide)) (by decide +kernel)⟩

/-- The twin is an `EncapsulatedTrace` with named states from the initial state, the states of the
execution (C51 item 1). -/
theorem sct_run : EncapRun pm kAtomic mutexLayout scσ sctL := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 3, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 4, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 5, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 6, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 7, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 8, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 9, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩

/-- The correspondence K1–K4 of the twin, with the provenance of roles (C26–C28, C32, C47). -/
theorem sct_corresponds : Corresponds sctG.toGraph scσ sctL scK :=
  corresponds_of_check _ _ _ [(2, 1), (4, 2), (6, 3), (8, 4)] _ _ _ (by decide +kernel) (by decide)
    (by decide +kernel)

/-- **Twin of the trace with a causal cycle** (C51 item 2; C52; C29–C31, C50; C33): the twin is a
`SafeConcurrentTrace`, Q1–Q4 and reading 12 hold, and no pair of events of its graph is in a race
(14d). -/
theorem witness_cct_safe :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ1 sctG.toGraph sctL scK sctD ∧
    CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ3 sctD ∧ CorrQ4 kAtomic mutexLayout refOrders scσ sctL scK ∧
    CtlAtomic kAtomic mutexLayout scσ sctL ∧ ∀ a b, ¬ sctG.toGraph.Race a b := by
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD :=
    ⟨sct_run, by decide +kernel, finitePast_fin _, by decide,
      orderLegal_of_check (by decide +kernel),
      stepOrders_of_check (listK_none (by decide)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide)) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      confinedExcl_of_check [4] 5 kAtomic_conf (by decide) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, sct_corresponds.lifecycle,
      lockEdge_none (by decide)⟩
  have hq1 : CorrQ1 sctG.toGraph sctL scK sctD := by unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD :=
    corrQ2_of_check (listK_none (by decide)) (by decide +kernel)
  have hq3 : CorrQ3 sctD := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout scσ sctL := ctlAtomic_of_check (by decide)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl sct_corresponds hS hq1 hq2 hq3 h12⟩

end Ern.ConcurrencyModel
