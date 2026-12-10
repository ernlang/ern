import Ern.ControlFlow.GraphWitnessesOrder

/-!
# Evaluation model: prior writes, a leaf without unit, a grouping of events

Concrete executions of the enriched instance with an event graph, and one relational witness
(B1.1.8, B1.1.9, B1.4.1.4, B1.4.5, B1.4.7; C26–C34, C38). They are not general proofs.

* `witness_reads_initial_write` (B1.4.1.4, B1.1.9): an execution with the correspondence of
  values whose trace does not satisfy `EPriorWrite`: its read reads the initial write.
* `witness_prior_write_trace`, `prior_write_no_graph` (B1.4.1.4, B1.1.9; C34): a trace of one
  context that satisfies `EPriorWrite` and that no graph justifies;
  `witness_initial_write_justifies`, `witness_write_cover_needed`: the two premises of that
  statement that are necessary.
* `witness_zero_size`, `read_obs_determined` (C38; B1.4.5): the observation of an `Atomic` leaf of
  zero size.
* `witness_grouping_cycle` (B1.4.1.4): a consistent graph and a grouping of its events, with one
  group of two events, whose induced order has a cycle.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- An element of a list at an index, with a property that a check establishes. -/
theorem getElem?_pred {α : Type} {l : List α} {i : Nat} {p : α → Bool}
    (h : l[i]?.map p = some true) : ∃ x, l[i]? = some x ∧ p x = true := by
  cases hx : l[i]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; exact ⟨x, rfl, Option.some.inj h⟩

/-! ## Prior writes (B1.4.1.4, B1.1.9; C34) -/

namespace GW40

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)

/-- One context derives an `Observe` authority on the unit `x` (leaf 1) and reads `x`. -/
def progA : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.readShared 1 1 .relaxed) (x := some 0)]

/-- The schedule; the read observes 0. -/
def schedA : List (Move (gI ty0 T D)) := (List.replicate 4 0).map fun c => gmv ty0 T D c

/-- The operation steps. -/
abbrev stepsA := gSteps ty0 T D bV0 progA schedA .localStop

/-- The graph: the initial write of `x` (event 0), of value 0, which the read (event 2) reads. -/
def GA : ListGraph 3 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨2, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0
    | _ => accEv 0 1 (.atomic 1 .relaxed (.read 0))
  uRange := rLeaf
  rf := [(0, 2)]
  mo := []

/-- The correspondence. -/
def KA : StepEvents (Fin 3) := listK [1, 2] [] []

/-- The initial writes. -/
def initA (e : Fin 3) : Bool := e.val == 0

/-- One context derives an `Observe` authority on the unit `x`, writes 1 then 2 in `x`, and reads
`x`. -/
def progB : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 1)),
    gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 2)),
    gop ty0 T D (.readShared 1 1 .relaxed) (x := some 0)]

/-- The schedule; the read observes 1. -/
def schedB : List (Move (gI ty0 T D)) :=
  (List.replicate 10 0).map fun c => gmv ty0 T D c fun _ => 1

/-- The trace. -/
abbrev trB := gTrace ty0 T D bV0 progB schedB .localStop
/-- The operation steps. -/
abbrev stepsB := gSteps ty0 T D bV0 progB schedB .localStop
/-- The named states. -/
abbrev σB := gNamed ty0 T D bV0 progB schedB .localStop

/-- A graph for the trace of `progB`: event 0 is a write of 1 in `x` by a context that has no
step, the last modification in `mo`; the read (event 4) reads it. -/
def GI : ListGraph 5 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨7, ⟨4, 0⟩, .marks (some (.unit 1 (.write 1))) none⟩
    | 1 => pEv 0 0
    | 2 => accEv 0 1 (.atomic 1 .relaxed (.write 1))
    | 3 => accEv 0 2 (.atomic 1 .relaxed (.write 2))
    | _ => accEv 0 3 (.atomic 1 .relaxed (.read 1))
  uRange := rLeaf
  rf := [(0, 4)]
  mo := [(2, 3), (3, 0), (2, 0)]

/-- The correspondence. -/
def KI : StepEvents (Fin 5) := listK [1, 2, 3, 4] [] []

/-- The initial writes. -/
def initI (e : Fin 5) : Bool := e.val == 0

/-- One context writes 1 in `x`, replaces the content of `x` by 2 in an RMW, and reads `x`. -/
def progC : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 1)),
    gop ty0 T D (.rmw 1 1 .relaxed (fun _ => 2)),
    gop ty0 T D (.readShared 1 1 .relaxed) (x := some 0)]

/-- The schedule; the RMW and the read observe 1. -/
def schedC : List (Move (gI ty0 T D)) :=
  (List.replicate 10 0).map fun c => gmv ty0 T D c fun _ => 1

/-- The operation steps. -/
abbrev stepsC := gSteps ty0 T D bV0 progC schedC .localStop

/-- A graph for the trace of `progC`: the initial write of `x` (event 0), of value 0; the event
of the RMW (event 3) is an access that designates the unit and has a read component only. -/
def GC : ListGraph 5 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨4, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0
    | 2 => accEv 0 1 (.atomic 1 .relaxed (.write 1))
    | 3 => accEv 0 2 (.unit 1 (.read 1))
    | _ => accEv 0 3 (.atomic 1 .relaxed (.read 1))
  uRange := rLeaf
  rf := [(2, 3), (2, 4)]
  mo := [(0, 2)]

/-- The correspondence. -/
def KC : StepEvents (Fin 5) := listK [1, 2, 3, 4] [] []

/-- The initial writes. -/
def initC (e : Fin 5) : Bool := e.val == 0

end GW40

set_option maxHeartbeats 4000000 in
/-- **Witness: a read of the initial write** (B1.4.1.4, B1.1.9; C31, C34.1). The trace is a typed
pre-execution, the projection of an execution with the correspondence of values; it does not
satisfy `EPriorWrite`: no step writes before the read, which reads the initial write. -/
theorem witness_reads_initial_write :
    GWitness ty0 GW40.T GW40.D bV0 GW40.progA GW40.schedA GW40.GA GW40.KA GW40.initA ∧
    GW40.GA.toGraph.rf 0 2 ∧ GW40.initA 0 = true ∧ ¬ EPriorWrite GW40.stepsA := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW40.stepsA)
    (G := GW40.GA.toGraph) (ρ := GW40.KA) (by decide +kernel)
  exact ⟨⟨gExec [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    by decide +kernel, rfl, fun h => absurd (priorWrite_iff.2 h) (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: a trace that the prior writes accept** (B1.4.1.4, B1.1.9). The executor follows
the schedule: the trace is a typed pre-execution. It satisfies `EPriorWrite`: the read observes
1, which step 1 wrote. -/
theorem witness_prior_write_trace :
    gOk ty0 GW40.T GW40.D bV0 GW40.progB GW40.schedB .localStop = true ∧
    EPriorWrite GW40.stepsB ∧
    (GW40.stepsB[3]?.bind fun x => x.req.obsAt x.obs 1) = some 1 :=
  ⟨by decide +kernel, priorWrite_iff.1 (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **B1.4.1.4; C34**: no graph justifies the trace of `witness_prior_write_trace`. No
`EventConsistent` graph has the correspondence of the reference and of values with it, when
every step that has a unit has an event and no initial write has the value 1: the write of 2 is
between the write of 1 and the read in `po`. An instance of `prior_write_unjustified`, whose
premises `ObsCovered` and `WriteCovered` follow here from `covered_of_unitLeaf`. The premise on
the initial writes is necessary: `witness_initial_write_justifies`. -/
theorem prior_write_no_graph {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
    {init : E → Bool} (hcons : G.EventConsistent)
    (hcor : Corresponds G GW40.σB (eprojLabels GW40.trB) ρ)
    (hul : UnitLeaf kAtomic mutexLayout refOrders GW40.σB (eprojLabels GW40.trB) G ρ)
    (hvc : ValueCorr kAtomic GW40.stepsB G ρ) (hcov : StepCovered kAtomic GW40.stepsB G ρ init)
    (hinit : ∀ w, init w = true → G.valW w ≠ some 1) : False := by
  have hl : GW40.stepsB.map (fun x => eLabel x.req x.ctx x.obs) = eprojLabels GW40.trB :=
    opSteps_labels _ _
  have hlen : GW40.stepsB.length = 4 := by decide +kernel
  obtain ⟨yi, hi, hpi⟩ := getElem?_pred (l := GW40.stepsB) (i := 1)
    (p := fun y => decide (y.ctx = 0)) (by decide +kernel)
  obtain ⟨yk, hk, hpk⟩ := getElem?_pred (l := GW40.stepsB) (i := 2)
    (p := fun y => decide (y.ctx = 0 ∧ y.req.units kAtomic = [1] ∧
      y.req.written y.obs 1 = some 2)) (by decide +kernel)
  obtain ⟨x, hj, hpj⟩ := getElem?_pred (l := GW40.stepsB) (i := 3)
    (p := fun y => decide (y.ctx = 0 ∧ y.req.units kAtomic = [1] ∧
      y.req.obsAt y.obs 1 = some 1)) (by decide +kernel)
  have hci : yi.ctx = 0 := of_decide_eq_true hpi
  obtain ⟨hck, huk, hwk⟩ : yk.ctx = 0 ∧ yk.req.units kAtomic = [1] ∧
    yk.req.written yk.obs 1 = some 2 := of_decide_eq_true hpk
  obtain ⟨hcj, huj, hobs⟩ : x.ctx = 0 ∧ x.req.units kAtomic = [1] ∧
    x.req.obsAt x.obs 1 = some 1 := of_decide_eq_true hpj
  have honly : ∀ m z, GW40.stepsB[m]? = some z → z.req.units kAtomic = [1] →
      z.req.written z.obs 1 = some 1 → m = 1 := by
    have hdec : ∀ m, m < 4 → m ≠ 1 →
        (GW40.stepsB[m]?.bind fun z => z.req.written z.obs 1) ≠ some 1 := by decide +kernel
    intro m z hz _ hw
    refine Decidable.byContradiction fun hne => ?_
    have := hdec m (hlen ▸ (List.getElem?_eq_some_iff.1 hz).1) hne
    rw [hz] at this
    exact this hw
  obtain ⟨ak, hak, hlk⟩ : ∃ a ∈ stepAcc kAtomic mutexLayout refOrders GW40.σB
      (eprojLabels GW40.trB) 2, a.leaf = 1 := by decide +kernel
  obtain ⟨aj, haj, hlj⟩ : ∃ a ∈ stepAcc kAtomic mutexLayout refOrders GW40.σB
      (eprojLabels GW40.trB) 3, a.leaf = 1 := by decide +kernel
  have hak' := stepAccess_of_mem hak
  have haj' := stepAccess_of_mem haj
  have hacc : ∀ i x l, GW40.stepsB[i]? = some x → x.req.units kAtomic = [l] →
      ∃ a, StepAccess kAtomic mutexLayout refOrders GW40.σB (eprojLabels GW40.trB) i a ∧
        a.leaf = l ∧ AtomicLeaf kAtomic l ∧ ¬ ZeroAtomic kAtomic l := by
    have hu : ∀ i, i < 4 → (GW40.stepsB[i]?.map fun x => x.req.units kAtomic) =
        some (if i = 0 then [] else [1]) := by decide +kernel
    have ha : ∀ i, i < 4 → i ≠ 0 → ∃ a ∈ stepAcc kAtomic mutexLayout refOrders GW40.σB
        (eprojLabels GW40.trB) i, a.leaf = 1 := by decide +kernel
    intro i x l hx hxu
    have hi4 : i < 4 := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
    have h1 := hu i hi4
    rw [hx] at h1
    have h2 : x.req.units kAtomic = if i = 0 then [] else [1] := Option.some.inj h1
    rw [hxu] at h2
    by_cases h0 : i = 0
    · simp [h0] at h2
    · simp [h0] at h2
      subst h2
      obtain ⟨a, ham, hal⟩ := ha i hi4 h0
      exact ⟨a, stepAccess_of_mem ham, hal, by decide +kernel, by decide +kernel⟩
  rw [← hl] at hcor hul hak' haj' hacc
  obtain ⟨hoc, hwc⟩ := covered_of_unitLeaf hul hvc hcov hacc (by decide +kernel)
  exact prior_write_unjustified hi hk hj (by decide) (by decide) (hci.trans hck.symm)
    (hck.trans hcj.symm) huk huj hwk hobs honly (by decide +kernel) (by decide +kernel) hak' haj'
    hlk hlj hcons hcor hul hvc hcov hoc hwc (by decide +kernel) (by decide +kernel) hinit

set_option maxHeartbeats 4000000 in
/-- **Witness: a write that is the event of no step justifies the trace** (B1.4.1.4, B1.1.9;
C31, C34). The trace of `witness_prior_write_trace` with the graph `GW40.GI`: the execution, the
conditions of the reference, the correspondence of values and the premises of coverage hold. The
read reads a write of 1 that is the event of no step, placed last in `mo`: the premise of
`prior_write_no_graph` on the initial writes is necessary. -/
theorem witness_initial_write_justifies :
    GWitness ty0 GW40.T GW40.D bV0 GW40.progB GW40.schedB GW40.GI GW40.KI GW40.initI ∧
    GW40.initI 0 = true ∧ GW40.GI.toGraph.valW 0 = some 1 ∧ GW40.GI.toGraph.rf 0 4 ∧
    GW40.GI.toGraph.mo 3 0 := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW40.stepsB)
    (G := GW40.GI.toGraph) (ρ := GW40.KI) (by decide +kernel)
  exact ⟨⟨gExec [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the event of an RMW without a write component** (B1.4.1.4; C31, C34, C39). The
trace writes 1, replaces it by 2 in an RMW that observes 1, and reads 1; it satisfies
`EPriorWrite`. With the graph `GW40.GC` the execution, `StepOrders`, `UnitLeaf`, the
correspondence of values, the coverage and `ObsCovered` hold, and no initial write has the value
1; the event of the RMW has no write component, and `WriteCovered` fails. The read is justified:
the premise `WriteCovered` of `prior_write_unjustified` is necessary for a step that reads and
writes its unit. -/
theorem witness_write_cover_needed :
    EExecution (noRealFail (gI ty0 GW40.T GW40.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW40.T GW40.D) .localStop atomicStatics bV0
      GW40.progC (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)
      (gFinal ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop) GW40.GC.toGraph
      GW40.KC ∧
    StepOrders kAtomic mutexLayout refOrders
      (gNamed ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)
      (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop))
      GW40.GC.toGraph GW40.KC ∧
    UnitLeaf kAtomic mutexLayout refOrders
      (gNamed ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)
      (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop))
      GW40.GC.toGraph GW40.KC ∧
    ValueCorr kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
    StepCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC GW40.initC ∧
    ObsCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
    ¬ WriteCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
    EPriorWrite GW40.stepsC ∧
    (∀ w, GW40.initC w = true → GW40.GC.toGraph.valW w ≠ some 1) ∧
    (∀ x ∈ GW40.stepsC, OneUnit kAtomic x.req ∧ NoCtl x.req) := by
  refine ⟨gExec [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel),
    obsCovered_of_check (by decide +kernel), fun hwc => ?_, priorWrite_iff.1 (by decide +kernel),
    by decide +kernel, by decide +kernel⟩
  obtain ⟨x, hx, hp⟩ := getElem?_pred (l := GW40.stepsC) (i := 2)
    (p := fun y => decide (y.req.units kAtomic = [1] ∧ y.req.written y.obs 1 = some 2))
    (by decide +kernel)
  obtain ⟨hu, hw⟩ : x.req.units kAtomic = [1] ∧ x.req.written x.obs 1 = some 2 :=
    of_decide_eq_true hp
  obtain ⟨e, v', he, hv⟩ := hwc 2 x 1 2 hx hu hw
  have he' : GW40.KC.ev 2 = some 3 := by decide +kernel
  cases he'.symm.trans he
  have : GW40.GC.toGraph.valW 3 = none := by decide +kernel
  rw [this] at hv
  cases hv

/-! ## An `Atomic` leaf of zero size (C38; B1.4.5) -/

/-- **C38; B1.4.5**: on a leaf whose type has a single valid value, the typed observation of an
ordinary read is determined: two observations of the request agree on the leaf. -/
theorem read_obs_determined {ks : KShared} {K : TyContract} {a : Nat} {ls : List Nat} {l : Nat}
    (h1 : ∀ v v', K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) v' → v = v')
    (o o' : EObs ks K (.kernel (.read a ls) ())) :
    EReq.obsAt (.kernel (.read a ls) ()) o l = EReq.obsAt (.kernel (.read a ls) ()) o' l := by
  show (if h : l ∈ ls ∧ AtomicLeaf ks l then some (o l h.1 h.2).1 else none) =
    (if h : l ∈ ls ∧ AtomicLeaf ks l then some (o' l h.1 h.2).1 else none)
  split
  · exact congrArg some (h1 _ _ (o l _ _).2 (o' l _ _).2)
  · rfl

namespace GW56

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)

/-- The root reads the `Atomic` leaf 6, of zero size. -/
def prog : Prog (gI ty0 T D) := bseq [gop ty0 T D (.kernel (.read 0 [6]) ()) (x := some 0)]

/-- The schedule; the read observes 1 with `b`, 0 otherwise. -/
def sched (b : Bool) : List (Move (gI ty0 T D)) := [gmv ty0 T D 0 fun _ => if b then 1 else 0]

/-- The operation steps. -/
abbrev steps (b : Bool) := gSteps ty0 T D bV0 prog (sched b) .localStop

/-- The graph, the same for both observations: the event of the read, which designates no unit
and carries no value. -/
def G : ListGraph 1 Nat Nat Nat Nat where
  ev _ := pEv 0 0
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence. -/
def K : StepEvents (Fin 1) := listK [0] [] []

/-- No initial write. -/
def init (_ : Fin 1) : Bool := false

end GW56

set_option maxHeartbeats 4000000 in
/-- **Witness: an observation that the graph does not constrain** (C38; B1.4.5), on the instance
whose observation domain is total. The read of the `Atomic` leaf of zero size observes 1 with `b`
and 0 otherwise; the leaf has no unit; the same graph, with the same correspondence, gives an
execution with the correspondence of values and the premises of coverage in both cases. -/
theorem witness_zero_size (b : Bool) :
    GWitness ty0 GW56.T GW56.D bV0 GW56.prog (GW56.sched b) GW56.G GW56.K GW56.init ∧
    ((GW56.steps b)[0]?.bind fun x => x.req.obsAt x.obs 6) = some (if b then 1 else 0) ∧
    (∀ x ∈ GW56.steps b, x.req.units kAtomic = []) := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW56.steps b)
    (G := GW56.G.toGraph) (ρ := GW56.K) (by cases b <;> decide +kernel)
  exact ⟨⟨gExec [] (by cases b <;> decide +kernel) (by decide +kernel)
        (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
        (by cases b <;> decide +kernel),
      stepOrders_of_check (listK_none (by cases b <;> decide +kernel))
        (by cases b <;> decide +kernel),
      unitLeaf_of_check (listK_none (by cases b <;> decide +kernel))
        (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
        (by cases b <;> decide +kernel),
      valueCorr_of_check (by cases b <;> decide +kernel),
      covered_of_check (by cases b <;> decide +kernel), how.1, how.2⟩,
    by cases b <;> decide +kernel, by cases b <;> decide +kernel⟩

/-! ## A grouping of events whose induced order has a cycle (B1.4.1.4) -/

/-- The order that a grouping of the events induces on the groups (B1.4.1.4; C33): two distinct
groups, an event of the first is before an event of the second in `hb`. -/
def GroupPrec {E U V S : Type} (G : Events.Graph E Nat U V S) (grp : E → Nat) (i j : Nat) :
    Prop :=
  i ≠ j ∧ ∃ a b, grp a = i ∧ grp b = j ∧ G.HB a b

namespace GW61

/-- The graph: context 0 creates context 1 (event 0) and joins it (event 3); context 1 starts
(event 1) and completes (event 2). -/
def G : ListGraph 4 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => lEv 0 0 0 (.spawn 1)
    | 1 => lEv 1 0 0 (.start 1)
    | 2 => lEv 1 1 0 (.complete 1)
    | _ => lEv 0 1 0 (.join 1)
  uRange := rLeaf
  rf := []
  mo := []

/-- The grouping: the creation and the join are one group, of two events. -/
def grp (e : Fin 4) : Nat :=
  match e.val with
  | 1 => 1
  | 2 => 2
  | _ => 0

end GW61

/-- **Witness: a cycle of grouping** (B1.4.1.4; C32, C33), relational, outside the machine. The
graph is `EventConsistent`. The group 0 holds the two events of the creation and of the join of a
context; the order induced on the groups has the cycle 0, 1, 2, 0. -/
theorem witness_grouping_cycle :
    GW61.G.toGraph.EventConsistent ∧ GW61.G.toGraph.FiniteCausalPast ∧
    GW61.grp 0 = GW61.grp 3 ∧ (0 : Fin 4) ≠ 3 ∧
    GroupPrec GW61.G.toGraph GW61.grp 0 1 ∧ GroupPrec GW61.G.toGraph GW61.grp 1 2 ∧
    GroupPrec GW61.G.toGraph GW61.grp 2 0 ∧
    Relation.TransGen (GroupPrec GW61.G.toGraph GW61.grp) 0 0 := by
  have h01 : GroupPrec GW61.G.toGraph GW61.grp 0 1 :=
    ⟨by decide, 0, 1, rfl, rfl, by decide +kernel⟩
  have h12 : GroupPrec GW61.G.toGraph GW61.grp 1 2 :=
    ⟨by decide, 1, 2, rfl, rfl, by decide +kernel⟩
  have h20 : GroupPrec GW61.G.toGraph GW61.grp 2 0 :=
    ⟨by decide, 2, 3, rfl, rfl, by decide +kernel⟩
  exact ⟨by decide +kernel, finitePast_fin _, rfl, by decide, h01, h12, h20,
    .tail (.tail (.single h01) h12) h20⟩

end Ern.ControlFlow
