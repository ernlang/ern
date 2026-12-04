import Ern.CausalCycle.Graph
import Ern.ConcurrencyModel.WitnessSafeShared

/-!
# A safe trace whose graph carries a cycle of `po ∪ sw ∪ rf` (C51 item 2; C34)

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

`rf`: `15 → 6`, `9 → 12`. `mo`: `0 → 15`, `1 → 9`. The events other than `2` and `3` are those of
the graph `CC` of `Ern.CausalCycle.Graph`, with the same `rf` and `mo`.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

namespace Ern.CausalCycle

open Relation
open Ern.MemoryModel Ern.MemoryModel.Access
open Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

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

/-- The correspondence of the execution (C26–C28): the event of each step and the `start` marker
of each created context. -/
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

/-- The execution is an `EncapsulatedTrace` with named states from the initial state (C51.1). -/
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

/-- The edges of `sc_edges` form a cycle of `po ∪ sw ∪ rf` through the read of `x` (C34,
`Graph.PoSwRf`). -/
theorem sc_cycle : Relation.TransGen scG.toGraph.PoSwRf 6 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-! ## The initial writes, the pairs in conflict, the graph `CC` -/

/-- The initial writes of the execution (C31; C51 L3; reading 14): they are the events `0` and `1`;
each is `mo`-before the atomic write of its unit; no event of a step is `hb`-before one of them and
none is atomic; each is `hb`-before the two atomic accesses of its unit. -/
theorem sc_init :
    (∀ e, scD.init e = true ↔ e = 0 ∨ e = 1) ∧ scG.toGraph.mo 0 15 ∧ scG.toGraph.mo 1 9 ∧
    (∀ w, scD.init w = true →
      (∀ d, (∃ i, i < scL.length ∧ scK.ev i = some d) → ¬ scG.toGraph.HB d w) ∧
        ¬ scG.toGraph.Atomic w) ∧
    scG.toGraph.HB 0 6 ∧ scG.toGraph.HB 0 15 ∧ scG.toGraph.HB 1 9 ∧ scG.toGraph.HB 1 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The execution has no pair in conflict (C44–C46): its four classified accesses are atomic. The
conditions of C51 item 2 on such pairs hold of it with no pair to check. -/
theorem sc_noConflictPair (i j : Nat) (x y : LeafAccess) :
    ¬ ConflictPair kAtomic mutexLayout refOrders scσ scL i j x y :=
  forall_conflictPairs (P := fun _ _ _ _ => False) (by decide +kernel) i j x y

/-- The events of `CC` in the graph of the execution (C27, C28): the event of `CC` of index `a` is
the event `ccEv a` of `scG`. -/
def ccEv (a : Fin 14) : Fin 16 :=
  [0, 1, 4, 10, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15].getD a.val 0

/-- `ccEv` preserves and reflects `po`, `sw`, `rf` and `mo`, and keeps the kind, the atomicity and
the values of each event (C27, C28, C31, C32). -/
theorem sc_cc (a b : Fin 14) :
    (CC.toGraph.po a b ↔ scG.toGraph.po (ccEv a) (ccEv b)) ∧
    (CC.toGraph.SW a b ↔ scG.toGraph.SW (ccEv a) (ccEv b)) ∧
    (CC.toGraph.rf a b ↔ scG.toGraph.rf (ccEv a) (ccEv b)) ∧
    (CC.toGraph.mo a b ↔ scG.toGraph.mo (ccEv a) (ccEv b)) ∧
    CC.toGraph.kind? a = scG.toGraph.kind? (ccEv a) ∧
    (CC.toGraph.Atomic a ↔ scG.toGraph.Atomic (ccEv a)) ∧
    CC.toGraph.valR a = scG.toGraph.valR (ccEv a) ∧
    CC.toGraph.valW a = scG.toGraph.valW (ccEv a) := by
  revert a b; decide +kernel

/-! ## The witness -/

/-- **Safe trace with a causal cycle** (C51 item 2; C34, `Graph.PoSwRf`, `Acyclic`): the execution
is a `SafeConcurrentTrace`, and `po ∪ sw ∪ rf` is not acyclic on its graph. -/
theorem witness_cc_safe :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧
    ¬ Acyclic scG.toGraph.PoSwRf :=
  ⟨⟨sc_run, by decide +kernel, finitePast_fin _, by decide,
      orderLegal_of_check (by decide +kernel),
      stepOrders_of_check (listK_none (by decide)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide)) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      confinedExcl_of_check [4] 5 kAtomic_conf (by decide) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, sc_corresponds.lifecycle,
      lockEdge_none (by decide)⟩,
    fun h => h 6 sc_cycle⟩

/-- **Safe trace with a causal cycle, absence of race** (C52; C29–C31, C50; C33): Q1–Q4 and reading
12 hold for the execution, and no pair of events of its graph is in a race. -/
theorem witness_cc_safe_drf :
    CorrQ1 scG.toGraph scL scK scD ∧
    CorrQ2 kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧
    CorrQ3 scD ∧
    CorrQ4 kAtomic mutexLayout refOrders scσ scL scK ∧
    CtlAtomic kAtomic mutexLayout scσ scL ∧ ∀ a b, ¬ scG.toGraph.Race a b := by
  have hq1 : CorrQ1 scG.toGraph scL scK scD := by unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD :=
    corrQ2_of_check (listK_none (by decide)) (by decide +kernel)
  have hq3 : CorrQ3 scD := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout scσ scL := ctlAtomic_of_check (by decide)
  exact ⟨hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl sc_corresponds
      (witness_cc_safe (pm := fun _ _ _ _ _ _ => false)).1 hq1 hq2 hq3 h12⟩

end Ern.CausalCycle
