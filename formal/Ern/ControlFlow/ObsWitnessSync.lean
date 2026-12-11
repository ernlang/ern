import Ern.ControlFlow.ObsWitnessCentral
import Ern.ControlFlow.ObsProgImage

/-!
# Witnesses of the sources of a `Synchronized` leaf

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and B1.8
(P35, P36). The design text is not normative; the frozen specifications prevail.

Two programs on the raw instance, on the statics of `kAtomic`: `p` is the `Synchronized` leaf 3,
`x` the unit of the `Atomic` leaf 1. The creator derives two `Observe` authorities and creates
two contexts that each write `p` by a `writeShared` of kind `store` without annotation, with the
values 1 and 2; it joins them and reads `p` through the root.

* `witness_sync_two_sources`: nothing orders the two writes. For each of the values 1 and 2 the
  read has a typed and justified execution, on one graph: the two writes are sources of the read.
  The condition of the `Synchronized` leaves (C51 item 2(d)) fails; every other condition of the
  safe concurrent traces holds.
* `witness_sync_one_source`: context 1 writes `x` with `release` after its write of `p`, context 2
  reads `x` with `acquire` before its write of `p`. The two writes are ordered by `hb`; the
  execution is a `SafeConcurrentTrace`; the source of the read is unique and its only justified
  value is 2. The hypotheses of `validity_coverageO` and of `fixersComparable_of_safe` are
  inhabited, and the execution is the image of a chain of the typed instance.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## Checks -/

section Checks

variable {ks : KShared} {K : TyContract}

/-- The check of `SyncObsCovered`. -/
def syncObsCoveredB {E : Type} (steps : List (ObsRec ks K)) (ρ : StepEvents E) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]? with
    | some x => x.req.obsLeaves.all fun l =>
      (x.req.syncAt x.obs.2 l).isNone || (ρ.ev i).isSome
    | none => true

/-- `SyncObsCovered` from its check. -/
theorem syncObsCovered_of_check {E : Type} {steps : List (ObsRec ks K)} {ρ : StepEvents E}
    (h : syncObsCoveredB steps ρ = true) : SyncObsCovered steps ρ := by
  intro i x l v hx hv
  have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [hx] at h1
  have h2 := List.all_eq_true.1 h1 l (syncAt_mem hv)
  rw [hv] at h2
  cases he : ρ.ev i with
  | none => rw [he] at h2; cases h2
  | some e => exact ⟨e, rfl⟩

/-- `LocalWFO` when the request of every step satisfies `EReq.WritesOK`. -/
theorem localWFO_of_writes {Φ : Nat → Nat → Prop} {steps : List (ObsRec ks K)}
    (h : ∀ x ∈ steps, x.req.WritesOK Φ) : LocalWFO ks Φ steps :=
  fun _ x hx _ => h x (List.mem_of_getElem? hx)

/-- `NonUnitObsOKO` from `NonUnitObsOK` on the steps with their `Atomic` observations. -/
theorem nonUnitObsOKO_of {Φ : Nat → Nat → Prop} {steps : List (ObsRec ks K)}
    (h : NonUnitObsOK ks Φ (steps.map ObsRec.toE)) : NonUnitObsOKO ks Φ steps :=
  fun x hx l v hl _ hv => h x.toE (List.mem_map.2 ⟨x, hx, rfl⟩) l v hl hv

/-- An observation of a `Synchronized` leaf by a step of a context, from a check on the trace. -/
theorem syncObs_of_check {steps : List (ObsRec ks K)} {j c l v : Nat}
    (h : (steps[j]?.bind fun x => if x.ctx = c then x.req.syncAt x.obs.2 l else none) = some v) :
    ∃ x, steps[j]? = some x ∧ x.ctx = c ∧ x.req.syncAt x.obs.2 l = some v := by
  obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.1 h
  split at hs
  · rename_i hc
    exact ⟨x, hx, hc, hs⟩
  · cases hs

/-- The justified values of a step for a leaf, from the contents that its sources fix, when it
has no initial source. -/
theorem justified_values {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {st₀ : EState} {steps : List (ObsRec ks K)} {init0 : Nat → Nat} {j l : Nat} {vs : List Nat}
    (hsrc : ∀ k ∈ List.range steps.length, SrcStep ks steps G ρ j l k →
      ∃ v ∈ vs, fixS ks steps l k = some v)
    (hni : ¬ SrcInit ks st₀ steps G ρ j l)
    (hall : ∀ v ∈ vs, Justified ks st₀ steps G ρ init0 j l v) (w : Nat) :
    Justified ks st₀ steps G ρ init0 j l w ↔ w ∈ vs := by
  refine ⟨fun h => ?_, hall w⟩
  rcases h with ⟨k, hk, hv⟩ | ⟨hi, -⟩
  · obtain ⟨v, hv', e⟩ := hsrc k (List.mem_range.2 (fixS_lt hk.1)) hk
    rw [hv] at e
    cases e
    exact hv'
  · exact absurd hi hni

end Checks

/-- The bounds of a contract in which the leaf 1 has the valid values 0 and 1 and the leaf 3 the
valid values 0, 1 and 2. -/
def tyC : Nat → Nat := fun l => if l = 1 then 2 else if l = 3 then 3 else 0

/-- The content 0 is valid for every leaf of the contract of the bounds `tyC`. -/
theorem tyC_zero (l : Nat) : (gK tyC).Valid ((gK tyC).tyOf l) 0 := Nat.eq_zero_or_pos _

/-! ## Two unordered writers of a `Synchronized` leaf (B1.4.1.4; B1.8, P35; C44) -/

namespace OWR

/-- The deferred effect of the instance, with the identity as passive representation of the name
of an authority. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance on the bounds `tyC`. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK tyC)

/-- The creator derives two `Observe` authorities on the `Synchronized` leaf `p` (leaf 3),
creates two contexts that each write `p` by a `writeShared` of kind `store` without annotation
(1, then 2), joins them and reads `p` through the root. -/
def prog : Prog (owI tyC T D) :=
  bseq [owOp tyC T D (.kernel (.derive 0 [3] .observe) ()),
    owOp tyC T D (.kernel (.derive 0 [3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (owOp tyC T D (.store 1 [3] none (fun _ => 1))) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (owOp tyC T D (.store 2 [3] none (fun _ => 2))) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    owOp tyC T D (.kernel (.read 0 [3]) ()) (x := some 2)]

/-- The schedule: the creator, context 1, context 2, the creator; the final read observes `v`. -/
def sched (v : Nat) : List (Move (owI tyC T D)) :=
  (List.replicate 13 0 ++ [1, 1, 2, 2] ++ List.replicate 6 0).map fun c =>
    owMv tyC T D c (fun _ => 0) (fun _ => v)

/-- The trace. -/
abbrev tr (v : Nat) := owTrace tyC T D OW42.V0 prog (sched v) .localStop
/-- The last configuration. -/
abbrev fin (v : Nat) := owFinal tyC T D OW42.V0 prog (sched v) .localStop
/-- The operation steps. -/
abbrev steps (v : Nat) := owSteps tyC T D OW42.V0 prog (sched v) .localStop
/-- The named states. -/
abbrev σ (v : Nat) := owNamed tyC T D OW42.V0 prog (sched v) .localStop
/-- The initial state. -/
abbrev st₀ : EState := (owInit tyC T D OW42.V0 prog).st

/-- The projected labels (C4, C8; Spec 1 §60, §66, §68). -/
def lbls : List Label :=
  [.kernel 0 (.derive 0 [3] .observe), .kernel 0 (.derive 0 [3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .writeShared 1 1 [3] none .store, .terminate 1,
   .writeShared 2 2 [3] none .store, .terminate 2, .join 0 1, .join 0 2,
   .kernel 0 (.read 0 [3])]

/-- The graph: the events of the eleven steps, the markers `start` and `complete` of the two
created contexts. The accesses of `p` are not atomic: no `rf`, no `mo`. Nothing orders the two
writes; each is before the read for `hb`, through the edges of the joins. -/
def G : ListGraph 15 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => pEv 0 0 | 1 => pEv 0 1
    | 2 => lEv 0 2 0 (.spawn 1) | 3 => lEv 1 2 1 (.start 1)
    | 4 => lEv 0 3 0 (.spawn 2) | 5 => lEv 2 3 1 (.start 2)
    | 6 => accEv 1 4 (.plain (rLeaf 3) .write)
    | 7 => pEv 1 5 | 8 => lEv 1 5 1 (.complete 1)
    | 9 => accEv 2 6 (.plain (rLeaf 3) .write)
    | 10 => pEv 2 7 | 11 => lEv 2 7 1 (.complete 2)
    | 12 => lEv 0 8 0 (.join 1) | 13 => lEv 0 9 0 (.join 2)
    | _ => accEv 0 10 (.plain (rLeaf 3) .read)
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence. -/
def K : StepEvents (Fin 15) :=
  listK [0, 1, 2, 4, 6, 7, 9, 10, 12, 13, 14] [(1, 3), (2, 5)] [(1, 8), (2, 11)]

end OWR

set_option maxHeartbeats 4000000 in
/-- The projection of the traces of `OWR` is `OWR.lbls`. -/
theorem OWR.labels_eq (v : Nat) (hv : v = 1 ∨ v = 2) : oprojLabels (OWR.tr v) = OWR.lbls := by
  rcases hv with rfl | rfl <;> decide +kernel

/-- The proof that a trace of `OWR` is an `EncapsulatedTrace`, for one observed value. -/
local macro "owr_encap" v:term : tactic => `(tactic| (
  have hok : owOk tyC OWR.T OWR.D OW42.V0 OWR.prog (OWR.sched $v) .localStop = true := by
    decide +kernel
  have hls : ∀ i lbl, ((OWR.steps $v).map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (OWR.σ $v i) (OWR.σ $v (i + 1)) :=
    ochain_lstep (obsRecs_chain (owPreExec hok))
  have hmap : ((OWR.steps $v).map fun x => eLabel x.req x.ctx x.obs.1) = OWR.lbls :=
    (obsRecs_labels _ _).trans (OWR.labels_eq $v (by decide))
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
  | 10, _ => cases hlb; encap_step))

set_option maxHeartbeats 16000000 in
/-- The traces of `OWR` are `EncapsulatedTrace`s with named states (C51 item 1). -/
theorem OWR.encapRun {pm : ProviderMeta} (v : Nat) (hv : v = 1 ∨ v = 2) :
    EncapRun pm kAtomic mutexLayout (OWR.σ v) OWR.lbls := by
  rcases hv with rfl | rfl
  · owr_encap 1
  · owr_encap 2

/-- The proof of `witness_sync_two_sources`, for one observed value. -/
local macro "owr_witness" v:term : tactic => `(tactic| (
  have hok : owOk tyC OWR.T OWR.D OW42.V0 OWR.prog (OWR.sched $v) .localStop = true := by
    decide +kernel
  have hcons : OWR.G.toGraph.EventConsistent := by decide +kernel
  have hex : OExecution (noRealFail (owI tyC OWR.T OWR.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyC)) OWR.T OWR.D) .localStop atomicStatics
      OW42.V0 OWR.prog (OWR.tr $v) (OWR.fin $v) OWR.G.toGraph OWR.K :=
    owExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hno : ¬ SyncOrdered kAtomic mutexLayout refOrders (OWR.σ $v) (oprojLabels (OWR.tr $v))
      OWR.G.toGraph OWR.K := fun h =>
    absurd (h 4 6 ⟨3, .write, none, .observe⟩ ⟨3, .write, none, .observe⟩
      (conflictPair_of (by decide) (by decide +kernel) (by decide +kernel) rfl
        (by decide +kernel) (by decide) (by decide))
      (by decide +kernel) (by decide) 6 9 (by decide +kernel) (by decide +kernel))
      (by decide +kernel)
  exact ⟨hex, typedObs_of_check (by decide +kernel), syncObs_of_check (by decide +kernel),
    ⟨valueCorr_of_check (by decide +kernel), syncCorr_of_check (by decide +kernel)⟩,
    by decide +kernel, by decide +kernel,
    justified_values (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun h => absurd (h 4 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel),
    (OWR.labels_eq $v (by decide)) ▸ OWR.encapRun $v (by decide), by decide +kernel,
    orderLegal_of_check (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
    confinedHandoff_of_check (by decide +kernel), hno, by decide +kernel,
    handoffOrdered_of_check (by decide +kernel),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
    lockEdge_none (by decide +kernel)⟩))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 64000000 in
/-- **Witness: two unordered writers of a `Synchronized` leaf** (B1.4.1.4; B1.8, P35; C44, C51
item 2(d); C33). On the raw instance, two contexts each write the `Synchronized` leaf 3 by a
`writeShared` of kind `store` without annotation, under a shared `Observe` authority, with the
values 1 and 2 and no synchronization between them; the creator joins them and reads the leaf.
For each of the two values `v`, the program has an execution, on one graph, in which the read
observes `v`: its observations are typed and its contents are justified. The two writes are
sources of the read, its justified values are exactly 1 and 2, and the fixing steps before the
read are not pairwise comparable for `hb`. The condition of the `Synchronized` leaves (C51
item 2(d)) fails: the two writes form a non-exclusive pair in conflict that `hb` does not order.
Every other condition of the safe concurrent traces holds: the encapsulated run, the consistency
of the graph (in the execution), the ordinary accesses, the legality of the orders, the orders
of the steps, the units, the conditions of the `Confined` leaves, the inherited accesses, the
ordered handoffs, the lifetimes, the lifecycle and the lock edges. -/
theorem witness_sync_two_sources {pm : ProviderMeta} (v : Nat) (hv : v = 1 ∨ v = 2) :
    OExecution (noRealFail (owI tyC OWR.T OWR.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyC)) OWR.T OWR.D) .localStop atomicStatics
      OW42.V0 OWR.prog (OWR.tr v) (OWR.fin v) OWR.G.toGraph OWR.K ∧
    TypedObs (gK tyC) (OWR.steps v) ∧
    (∃ x, (OWR.steps v)[10]? = some x ∧ x.ctx = 0 ∧ x.req.syncAt x.obs.2 3 = some v) ∧
    ContentJustified kAtomic OWR.st₀ (OWR.steps v) OWR.G.toGraph OWR.K OW42.init0 ∧
    SrcStep kAtomic (OWR.steps v) OWR.G.toGraph OWR.K 10 3 4 ∧
    SrcStep kAtomic (OWR.steps v) OWR.G.toGraph OWR.K 10 3 6 ∧
    (∀ w, Justified kAtomic OWR.st₀ (OWR.steps v) OWR.G.toGraph OWR.K OW42.init0 10 3 w ↔
      w ∈ [1, 2]) ∧
    ¬ FixersComparable kAtomic (OWR.steps v) OWR.G.toGraph OWR.K 10 3 ∧
    EncapRun pm kAtomic mutexLayout (OWR.σ v) (oprojLabels (OWR.tr v)) ∧
    OrdinaryAtomicOK kAtomic (OWR.σ v) (oprojLabels (OWR.tr v)) ∧
    OWR.G.toGraph.OrderLegal ∧
    StepOrders kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v)) OWR.G.toGraph
      OWR.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v)) OWR.G.toGraph
      OWR.K ∧
    ConfinedExcl kAtomic (OWR.σ v) (oprojLabels (OWR.tr v)) ∧
    ConfinedHandoff kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v))
      OWR.G.toGraph OWR.K ∧
    ¬ SyncOrdered kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v))
      OWR.G.toGraph OWR.K ∧
    InheritedLegal kAtomic (oprojLabels (OWR.tr v)) ∧
    HandoffOrdered kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v))
      OWR.G.toGraph OWR.K ∧
    LifetimeOrdered OWR.G.toGraph (leafData (lbls := oprojLabels (OWR.tr v)) (K := OWR.K) 3) ∧
    LifecycleOK OWR.G.toGraph (OWR.σ v) (oprojLabels (OWR.tr v)) OWR.K ∧
    LockEdge OWR.G.toGraph (oprojLabels (OWR.tr v)) OWR.K := by
  rcases hv with rfl | rfl
  · owr_witness 1
  · owr_witness 2

/-! ## Two writers ordered by a `release`/`acquire` exchange (B1.4.1.4; B1.8, P35, P36; C44) -/

namespace OWH

/-- The deferred effect of the instance, with the identity as passive representation of the name
of an authority. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance on the bounds `tyC`. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK tyC)

/-- The program of `OWR.prog` with an exchange on the unit `x` (leaf 1): context 1 writes `p`
then writes `x` with `release`; context 2 reads `x` with `acquire` then writes `p`. -/
def prog : Prog (owI tyC T D) :=
  bseq [owOp tyC T D (.kernel (.derive 0 [1, 3] .observe) ()),
    owOp tyC T D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [owOp tyC T D (.store 1 [3] none (fun _ => 1)),
        owOp tyC T D (.store 1 [1] (some .release) (fun _ => 1))]) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [owOp tyC T D (.readShared 2 1 .acquire) (x := some 0),
        owOp tyC T D (.store 2 [3] none (fun _ => 2))]) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    owOp tyC T D (.kernel (.read 0 [3]) ()) (x := some 2)]

/-- The schedule: the creator, context 1, context 2, the creator; the read of `x` observes 1 and
the final read of `p` observes 2. -/
def sched : List (Move (owI tyC T D)) :=
  (List.replicate 13 0 ++ List.replicate 5 1 ++ List.replicate 5 2 ++ List.replicate 6 0).map
    fun c => owMv tyC T D c (fun _ => 1) (fun _ => 2)

/-- The trace. -/
abbrev tr := owTrace tyC T D OW42.V0 prog sched .localStop
/-- The last configuration. -/
abbrev fin := owFinal tyC T D OW42.V0 prog sched .localStop
/-- The operation steps. -/
abbrev steps := owSteps tyC T D OW42.V0 prog sched .localStop
/-- The named states. -/
abbrev σ := owNamed tyC T D OW42.V0 prog sched .localStop
/-- The initial state. -/
abbrev st₀ : EState := (owInit tyC T D OW42.V0 prog).st

/-- The projected labels (C4, C8, C37, C39, C40; Spec 1 §60, §66, §68). -/
def lbls : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .writeShared 1 1 [3] none .store,
   .writeShared 1 1 [1] (some .release) .store, .terminate 1, .readShared 2 2 1 .acquire 1,
   .writeShared 2 2 [3] none .store, .terminate 2, .join 0 1, .join 0 2,
   .kernel 0 (.read 0 [3])]

/-- The graph: the initial write of `x` (event 0), the events of the thirteen steps, the markers
`start` and `complete` of the two created contexts. The read of `x` by context 2 (acquire) reads
the write of context 1 (release): the `sw` edge orders the write of `p` by context 1 before the
write of `p` by context 2 for `hb`. -/
def G : ListGraph 18 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨13, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1
    | 3 => lEv 0 2 0 (.spawn 1) | 4 => lEv 1 2 1 (.start 1)
    | 5 => lEv 0 3 0 (.spawn 2) | 6 => lEv 2 3 1 (.start 2)
    | 7 => accEv 1 4 (.plain (rLeaf 3) .write)
    | 8 => accEv 1 5 (.atomic 1 .release (.write 1))
    | 9 => pEv 1 6 | 10 => lEv 1 6 1 (.complete 1)
    | 11 => accEv 2 7 (.atomic 1 .acquire (.read 1))
    | 12 => accEv 2 8 (.plain (rLeaf 3) .write)
    | 13 => pEv 2 9 | 14 => lEv 2 9 1 (.complete 2)
    | 15 => lEv 0 10 0 (.join 1) | 16 => lEv 0 11 0 (.join 2)
    | _ => accEv 0 12 (.plain (rLeaf 3) .read)
  uRange := rLeaf
  rf := [(8, 11)]
  mo := [(0, 8)]

/-- The correspondence. -/
def K : StepEvents (Fin 18) :=
  listK [1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17] [(1, 4), (2, 6)] [(1, 10), (2, 14)]

/-- The initial writes. -/
def init (e : Fin 18) : Bool := e.val == 0

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sid (e : Fin 18) : Nat :=
  if e.val = 0 ∨ e.val = 8 ∨ e.val = 11 then 1
  else if e.val = 7 ∨ e.val = 12 ∨ e.val = 17 then 3 else 0

end OWH

set_option maxHeartbeats 4000000 in
/-- The projection of the trace of `OWH` is `OWH.lbls`. -/
theorem OWH.labels_eq : oprojLabels OWH.tr = OWH.lbls := by decide +kernel

set_option maxHeartbeats 16000000 in
/-- The trace of `OWH` is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem OWH.encapRun {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout OWH.σ OWH.lbls := by
  have hok : owOk tyC OWH.T OWH.D OW42.V0 OWH.prog OWH.sched .localStop = true := by
    decide +kernel
  have hls : ∀ i lbl, (OWH.steps.map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (OWH.σ i) (OWH.σ (i + 1)) :=
    ochain_lstep (obsRecs_chain (owPreExec hok))
  have hmap : (OWH.steps.map fun x => eLabel x.req x.ctx x.obs.1) = OWH.lbls :=
    (obsRecs_labels _ _).trans OWH.labels_eq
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

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution of `OWH` (C29, C31). -/
def OWH.dat : AccessData OWH.G.toGraph (oprojLabels OWH.tr) OWH.K :=
  ⟨OWH.sid, OWH.init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := oprojLabels OWH.tr) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 64000000 in
/-- **Witness: two writers of a `Synchronized` leaf ordered by a `release`/`acquire` exchange**
(B1.4.1.4; B1.8, P35, P36; C44, C51 item 2(d), C52; C33). The program of
`witness_sync_two_sources` with an exchange on an `Atomic` unit between the two writes: the
execution in which the final read observes 2 is typed and justified, and it is a
`SafeConcurrentTrace`. Its fixing steps are classified and the fixing steps before any step are
pairwise comparable for `hb` (`fixersComparable_of_safe`): the write of context 2 is the source
of the final read and 2 is its only justified value. The premises of `validity_coverageO` hold on
this execution: the units, the coverage of the steps, of the observations of units and of the
observations of `Synchronized` leaves, at most one unit and no controller operation by step, the
observations of the unit-less leaves, the initial writes and the local well-formedness. Its
conclusion applies: the observations are typed by `justified_chain_image`, with no check of
their values, and the chain is the image of a chain of the typed instance. The pre-execution is
the image of a pre-execution of the typed instance for the image of the program
(`opreExec_typed_of_typedObs`). -/
theorem witness_sync_one_source {pm : ProviderMeta} :
    OExecution (noRealFail (owI tyC OWH.T OWH.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyC)) OWH.T OWH.D) .localStop atomicStatics
      OW42.V0 OWH.prog OWH.tr OWH.fin OWH.G.toGraph OWH.K ∧
    TypedObs (gK tyC) OWH.steps ∧
    (∃ x, OWH.steps[12]? = some x ∧ x.ctx = 0 ∧ x.req.syncAt x.obs.2 3 = some 2) ∧
    ContentJustified kAtomic OWH.st₀ OWH.steps OWH.G.toGraph OWH.K OW42.init0 ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K OWH.dat ∧
    FixersClassified kAtomic mutexLayout refOrders OWH.σ OWH.steps 3 ∧
    (∀ j, FixersComparable kAtomic OWH.steps OWH.G.toGraph OWH.K j 3) ∧
    SrcStep kAtomic OWH.steps OWH.G.toGraph OWH.K 12 3 8 ∧
    (∀ w, Justified kAtomic OWH.st₀ OWH.steps OWH.G.toGraph OWH.K OW42.init0 12 3 w ↔ w = 2) ∧
    UnitLeaf kAtomic mutexLayout refOrders OWH.σ (olabels OWH.steps) OWH.G.toGraph OWH.K ∧
    StepCovered kAtomic (OWH.steps.map ObsRec.toE) OWH.G.toGraph OWH.K OWH.init ∧
    ObsCovered kAtomic (OWH.steps.map ObsRec.toE) OWH.G.toGraph OWH.K ∧
    SyncObsCovered OWH.steps OWH.K ∧
    (∀ x ∈ OWH.steps, OneUnit kAtomic x.req) ∧ (∀ x ∈ OWH.steps, NoCtl x.req) ∧
    NonUnitObsOKO kAtomic (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v) OWH.steps ∧
    InitWritesOK kAtomic (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v)
      (OWH.steps.map ObsRec.toE) OWH.G.toGraph OWH.K OWH.init ∧
    LocalWFO kAtomic (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v) OWH.steps ∧
    (∃ steps' : List (ObsRec kAtomic (gK tyC)),
      OChain mutexLayout OWH.T OWH.D OWH.st₀ steps' ∧ OImageList steps' OWH.steps) ∧
    ∃ tr', OPreExec (noRealFail (owI tyC OWH.T OWH.D)).typed
        (obsResult kAtomic mutexLayout (gK tyC) OWH.T OWH.D) .localStop atomicStatics OW42.V0
        (OWH.prog.image (typedMap kAtomic mutexLayout (gK tyC) OWH.T OWH.D)) tr'
        (OWH.fin.image (typedMap kAtomic mutexLayout (gK tyC) OWH.T OWH.D)) ∧
      TraceImage (typedMap kAtomic mutexLayout (gK tyC) OWH.T OWH.D) (TypedRel kAtomic (gK tyC))
        OWH.tr tr' := by
  have hok : owOk tyC OWH.T OWH.D OW42.V0 OWH.prog OWH.sched .localStop = true := by
    decide +kernel
  have hcons : OWH.G.toGraph.EventConsistent := by decide +kernel
  have hex : OExecution (noRealFail (owI tyC OWH.T OWH.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyC)) OWH.T OWH.D) .localStop atomicStatics
      OW42.V0 OWH.prog OWH.tr OWH.fin OWH.G.toGraph OWH.K :=
    owExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hso : StepOrders kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K :=
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hul : UnitLeaf kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K :=
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K OWH.dat :=
    ⟨OWH.labels_eq ▸ OWH.encapRun, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hl : olabels OWH.steps = oprojLabels OWH.tr := obsRecs_labels _ _
  have hS' := safeTrace_congr rfl hl hS
  have hfc : FixersClassified kAtomic mutexLayout refOrders OWH.σ OWH.steps 3 :=
    fixersClassified_of_inherited hS'.inherited
  have hcomp : ∀ j, FixersComparable kAtomic OWH.steps OWH.G.toGraph OWH.K j 3 :=
    fixersComparable_of_safe (testKS_dd _ _ _) atomicStatics_ok rfl (hl ▸ hex.corresponds)
      hS' 3
  have hj2 : Justified kAtomic OWH.st₀ OWH.steps OWH.G.toGraph OWH.K OW42.init0 12 3 2 := by
    decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := OWH.steps.map ObsRec.toE)
    (G := OWH.G.toGraph) (ρ := OWH.K) (by decide +kernel)
  have hall : ∀ x ∈ OWH.steps, OneUnit kAtomic x.req ∧ NoCtl x.req ∧
      x.req.WritesOK (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v) := fun x hx => by
    have h := List.all_eq_true.1 (by decide +kernel : OWH.steps.all (fun x =>
      decide (OneUnit kAtomic x.req) && decide (NoCtl x.req) &&
        x.req.writesOKB (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v)) = true) x hx
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, writesOK_of_check h3⟩
  have hcj : ContentJustified kAtomic OWH.st₀ OWH.steps OWH.G.toGraph OWH.K OW42.init0 :=
    ⟨valueCorr_of_check (by decide +kernel), syncCorr_of_check (by decide +kernel)⟩
  have hul' : UnitLeaf kAtomic mutexLayout refOrders OWH.σ (olabels OWH.steps) OWH.G.toGraph
      OWH.K := hl ▸ hul
  have hcov : StepCovered kAtomic (OWH.steps.map ObsRec.toE) OWH.G.toGraph OWH.K OWH.init :=
    covered_of_check (by decide +kernel)
  have hsc : SyncObsCovered OWH.steps OWH.K := syncObsCovered_of_check (by decide +kernel)
  have hnon : NonUnitObsOKO kAtomic (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v) OWH.steps :=
    nonUnitObsOKO_of (nonUnitObs_of_check (by decide +kernel))
  have hiw : InitWritesOK kAtomic (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v)
      (OWH.steps.map ObsRec.toE) OWH.G.toGraph OWH.K OWH.init :=
    initWrites_of_value (v₀ := 0) (by decide +kernel) tyC_zero
  have hlwf : LocalWFO kAtomic (fun l v => (gK tyC).Valid ((gK tyC).tyOf l) v) OWH.steps :=
    localWFO_of_writes fun x hx => (hall x hx).2.2
  have himg := justified_chain_image (obsRecs_chain (owPreExec hok)) hcons (finitePast_fin _)
    (hl ▸ hex.corresponds) hul' hcj hcov how.1 hsc (fun x hx => (hall x hx).1)
    (fun x hx => (hall x hx).2.1) hnon hiw (fun l _ => tyC_zero l) hlwf
  exact ⟨hex, himg.1, syncObs_of_check (by decide +kernel), hcj, hS, hfc, hcomp,
    by decide +kernel, fun w => ⟨fun h => justified_unique (hcomp 12) h hj2, fun h => h ▸ hj2⟩,
    hul', hcov, how.1, hsc, fun x hx => (hall x hx).1, fun x hx => (hall x hx).2.1, hnon, hiw,
    hlwf, himg.2, opreExec_typed_of_typedObs (owPreExec hok) himg.1⟩

end Ern.ControlFlow
