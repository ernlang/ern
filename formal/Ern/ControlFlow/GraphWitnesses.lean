import Ern.ControlFlow.GraphWitnessBase

/-!
# Evaluation model: concrete executions with an event graph

Concrete executions of the enriched instance, each a program, a schedule, the trace the executor
obtains, a finite hand-written graph and decided conditions (B1.1.8, B1.4.1.4, B1.4.7; C26–C34).
They are not general proofs.

* `witness_two_writers`, `witness_two_writers_same`, `witness_values_not_carried` (C31, C34, C42;
  B1.4.5, B1.4.7): two children write different values on one unit, the creator joins them and
  reads; two executions that differ by the observation of the read and by `mo`; a graph that
  satisfies the conditions of the reference and not the correspondence of values.
* `witness_crossed_writes`, `no_total_order` (B1.4.1.4; C28, C31, C34, C40): two units written in
  crossed orders by two children.
* `witness_trace_order`, `witness_trace_order_twin` (B1.4.1.4, B1.4.5; C51 item 2(d)): the logical
  store returns the content of the last write of the trace, which is not the last one in the
  order of steps.
* `witness_cycle_through_store` (B1.4.7, B1.1.9): a value that no initial write has circulates
  through a leaf of the logical store.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- An execution from the checks of a list graph and a list correspondence (B1.1.8). -/
theorem gExec {n : Nat} {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
    {p : Prog (gI ty T D)} {ms : List (Move (gI ty T D))} {G : ListGraph n Nat Nat Nat Nat}
    {evs : List (Fin n)} {starts completes : List (Nat × Fin n)} (creates : List (Nat × Nat))
    (h : gOk ty T D V₀ p ms .localStop = true) (hc : G.toGraph.EventConsistent)
    (h1 : kcheck G (eprojLabels (gTrace ty T D V₀ p ms .localStop)) creates evs starts
      completes = true)
    (h2 : createsOK (gNamed ty T D V₀ p ms .localStop)
      (eprojLabels (gTrace ty T D V₀ p ms .localStop)) creates = true)
    (h3 : ∀ e, roleFromOK (gNamed ty T D V₀ p ms .localStop)
      (eprojLabels (gTrace ty T D V₀ p ms .localStop)) (listK evs starts completes) e
      (G.toGraph.sync? e) = true) :
    EExecution (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D) .localStop
      atomicStatics V₀ p (gTrace ty T D V₀ p ms .localStop) (gFinal ty T D V₀ p ms .localStop)
      G.toGraph (listK evs starts completes) :=
  ⟨gPreExec h, hc, finitePast_fin _, corresponds_of_check _ _ _ creates _ _ _ h1 h2 h3⟩

/-- The bounds of the contract in which every value is valid. -/
def ty0 : Nat → Nat := fun _ => 0

/-- The bounds of a contract in which the leaves 1 and 3 have the valid values 0 and 1. -/
def tyB : Nat → Nat := fun l => if l = 1 ∨ l = 3 then 2 else 0

/-! ## Two writers of one unit (C31, C34, C42) -/

namespace GW1

/-- The type contracts of the fragment on the bounds `bTy`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK bTy)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The creator derives two `Observe` authorities on the unit `x` (leaf 1), creates two contexts
that each write `x` with `relaxed` (0, then 1), joins them and reads `x` through the root. -/
def prog : Prog (gI bTy T D) :=
  bseq [gop bTy T D (.kernel (.derive 0 [1] .observe) ()),
    gop bTy T D (.kernel (.derive 0 [1] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (gop bTy T D (.store 1 [1] (some .relaxed) (fun _ => 0))) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (gop bTy T D (.store 2 [1] (some .relaxed) (fun _ => 1))) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    gop bTy T D (.kernel (.read 0 [1]) ()) (x := some 2)]

/-- The schedule: the creator, context 1, context 2, the creator; the final read observes 1 with
`b`, 0 otherwise. -/
def sched (b : Bool) : List (Move (gI bTy T D)) :=
  (List.replicate 13 0 ++ [1, 1, 2, 2] ++ List.replicate 6 0).map fun c =>
    gmv bTy T D c fun _ => if b then 1 else 0

/-- The trace. -/
abbrev tr (b : Bool) := gTrace bTy T D bV0 prog (sched b) .localStop
/-- The last configuration. -/
abbrev fin (b : Bool) := gFinal bTy T D bV0 prog (sched b) .localStop
/-- The operation steps. -/
abbrev steps (b : Bool) := gSteps bTy T D bV0 prog (sched b) .localStop
/-- The named states. -/
abbrev σ (b : Bool) := gNamed bTy T D bV0 prog (sched b) .localStop

/-- The graph: the initial write of `x` (event 0), the events of the eleven steps, the markers
`start` and `complete` of the two created contexts. With `b` the read reads the write of context
2, which is last in `mo`; otherwise that of context 1, which is last in `mo`. -/
def G (b : Bool) : ListGraph 16 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨11, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1
    | 3 => lEv 0 2 0 (.spawn 1) | 4 => lEv 1 2 1 (.start 1)
    | 5 => lEv 0 3 0 (.spawn 2) | 6 => lEv 2 3 1 (.start 2)
    | 7 => accEv 1 4 (.atomic 1 .relaxed (.write 0))
    | 8 => pEv 1 5 | 9 => lEv 1 5 1 (.complete 1)
    | 10 => accEv 2 6 (.atomic 1 .relaxed (.write 1))
    | 11 => pEv 2 7 | 12 => lEv 2 7 1 (.complete 2)
    | 13 => lEv 0 8 0 (.join 1) | 14 => lEv 0 9 0 (.join 2)
    | _ => accEv 0 10 (.unit 1 (.read (if b then 1 else 0)))
  uRange := rLeaf
  rf := [(if b then (10, 15) else (7, 15))]
  mo := if b then [(0, 7), (7, 10), (0, 10)] else [(0, 10), (10, 7), (0, 7)]

/-- The correspondence. -/
def K : StepEvents (Fin 16) :=
  listK [1, 2, 3, 5, 7, 8, 10, 11, 13, 14, 15] [(1, 4), (2, 6)] [(1, 9), (2, 12)]

/-- The initial writes. -/
def init (e : Fin 16) : Bool := e.val == 0

end GW1

set_option maxHeartbeats 4000000 in
/-- **Witness: two writers of one unit** (C31, C34, C42; B1.4.7). For each value of `b`: an
execution of the program, whose graph satisfies `StepOrders`, `UnitLeaf`, the correspondence of
values and the premises of coverage; the creator reads 1 with `b` and 0 otherwise. -/
theorem witness_two_writers (b : Bool) :
    EExecution (noRealFail (gI bTy GW1.T GW1.D))
      (evalResultB kAtomic mutexLayout (gK bTy) GW1.T GW1.D) .localStop atomicStatics bV0
      GW1.prog (GW1.tr b) (GW1.fin b) (GW1.G b).toGraph GW1.K ∧
    StepOrders kAtomic mutexLayout refOrders (GW1.σ b) (eprojLabels (GW1.tr b))
      (GW1.G b).toGraph GW1.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (GW1.σ b) (eprojLabels (GW1.tr b))
      (GW1.G b).toGraph GW1.K ∧
    ValueCorr kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
    StepCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K GW1.init ∧
    ObsCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
    WriteCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
    (GW1.fin b).envAt 0 2 = some (if b then 1 else 0) := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW1.steps b)
    (G := (GW1.G b).toGraph) (ρ := GW1.K) (by cases b <;> decide +kernel)
  exact ⟨gExec [(2, 1), (3, 2)] (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
      (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
      (by cases b <;> decide +kernel),
    stepOrders_of_check (listK_none (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel),
    unitLeaf_of_check (listK_none (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
      (by cases b <;> decide +kernel),
    valueCorr_of_check (by cases b <;> decide +kernel),
    covered_of_check (by cases b <;> decide +kernel), how.1, how.2,
    by cases b <;> decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the value read is that of the last modification in `mo`** (C31, C34, C42). The two
executions of `witness_two_writers` have the same program, the same schedule of contexts and the
same projection; they differ by the observation of the final read and by `mo`. In both the last
write step of the trace is that of context 2, of value 1; without `b` the read reads the write of
context 1, of value 0, last in `mo`. -/
theorem witness_two_writers_same :
    eprojLabels (GW1.tr true) = eprojLabels (GW1.tr false) ∧
    (GW1.sched true).map (·.ctx) = (GW1.sched false).map (·.ctx) ∧
    ((GW1.steps false)[6]?.bind fun x => x.req.written x.obs 1) = some 1 ∧
    (∀ m, m < (GW1.steps false).length → 6 < m →
      ((GW1.steps false)[m]?.bind fun x => x.req.written x.obs 1) = none) ∧
    (GW1.G false).toGraph.rf 7 15 ∧ (GW1.G false).toGraph.valW 7 = some 0 ∧
    (GW1.G false).toGraph.mo 10 7 ∧ (GW1.G true).toGraph.mo 7 10 ∧
    (GW1.G true).toGraph.rf 10 15 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the conditions of the reference do not carry the values** (B1.4.5, B1.4.7). For
the trace whose final read observes 1, the graph in which that read reads 0 is an execution and
satisfies `StepOrders` and `UnitLeaf`; it does not satisfy the correspondence of values, which the
other graph satisfies. -/
theorem witness_values_not_carried :
    EExecution (noRealFail (gI bTy GW1.T GW1.D))
      (evalResultB kAtomic mutexLayout (gK bTy) GW1.T GW1.D) .localStop atomicStatics bV0
      GW1.prog (GW1.tr true) (GW1.fin true) (GW1.G false).toGraph GW1.K ∧
    StepOrders kAtomic mutexLayout refOrders (GW1.σ true) (eprojLabels (GW1.tr true))
      (GW1.G false).toGraph GW1.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (GW1.σ true) (eprojLabels (GW1.tr true))
      (GW1.G false).toGraph GW1.K ∧
    ¬ ValueCorr kAtomic (GW1.steps true) (GW1.G false).toGraph GW1.K ∧
    ValueCorr kAtomic (GW1.steps true) (GW1.G true).toGraph GW1.K := by
  refine ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    fun h => absurd (valueCorr_check_complete h) (by decide +kernel),
    valueCorr_of_check (by decide +kernel)⟩

/-! ## Two units written in crossed orders (B1.4.1.4; C28, C31, C34, C40) -/

namespace GW7

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The units `x` (leaf 1) and `y` (leaf 2). Context 1 writes `x = 1` then `y = 2`; context 2
writes `y = 1` then `x = 2`; the writes are `relaxed`; the creator joins both and reads `x`, then
`y`. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 1)),
        gop ty0 T D (.store 1 [2] (some .relaxed) (fun _ => 2))]) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.store 2 [2] (some .relaxed) (fun _ => 1)),
        gop ty0 T D (.store 2 [1] (some .relaxed) (fun _ => 2))]) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    gop ty0 T D (.kernel (.read 0 [1]) ()) (x := some 2),
    gop ty0 T D (.kernel (.read 0 [2]) ()) (x := some 3)]

/-- The schedule: the creator, context 1, context 2, the creator; both reads observe 1. -/
def sched : List (Move (gI ty0 T D)) :=
  (List.replicate 13 0 ++ List.replicate 5 1 ++ List.replicate 5 2 ++ List.replicate 9 0).map
    fun c => gmv ty0 T D c fun _ => 1

/-- The trace. -/
abbrev tr := gTrace ty0 T D bV0 prog sched .localStop
/-- The last configuration. -/
abbrev fin := gFinal ty0 T D bV0 prog sched .localStop
/-- The operation steps. -/
abbrev steps := gSteps ty0 T D bV0 prog sched .localStop
/-- The named states. -/
abbrev σ := gNamed ty0 T D bV0 prog sched .localStop

/-- The graph: the initial writes of `x` and `y` (events 0 and 1), the events of the fourteen
steps, the lifecycle markers. In `mo`, `x`: initial, `x = 2`, `x = 1`; `y`: initial, `y = 2`,
`y = 1`. The reads read `x = 1` and `y = 1`. -/
def G : ListGraph 20 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨14, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => ⟨0, ⟨14, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
    | 2 => pEv 0 0 | 3 => pEv 0 1
    | 4 => lEv 0 2 0 (.spawn 1) | 5 => lEv 1 2 1 (.start 1)
    | 6 => lEv 0 3 0 (.spawn 2) | 7 => lEv 2 3 1 (.start 2)
    | 8 => accEv 1 4 (.atomic 1 .relaxed (.write 1))
    | 9 => accEv 1 5 (.atomic 2 .relaxed (.write 2))
    | 10 => pEv 1 6 | 11 => lEv 1 6 1 (.complete 1)
    | 12 => accEv 2 7 (.atomic 2 .relaxed (.write 1))
    | 13 => accEv 2 8 (.atomic 1 .relaxed (.write 2))
    | 14 => pEv 2 9 | 15 => lEv 2 9 1 (.complete 2)
    | 16 => lEv 0 10 0 (.join 1) | 17 => lEv 0 11 0 (.join 2)
    | 18 => accEv 0 12 (.unit 1 (.read 1))
    | _ => accEv 0 13 (.unit 2 (.read 1))
  uRange := rLeaf
  rf := [(8, 18), (12, 19)]
  mo := [(0, 13), (13, 8), (0, 8), (1, 9), (9, 12), (1, 12)]

/-- The correspondence. -/
def K : StepEvents (Fin 20) :=
  listK [2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19] [(1, 5), (2, 7)]
    [(1, 11), (2, 15)]

/-- The initial writes. -/
def init (e : Fin 20) : Bool := e.val == 0 || e.val == 1

end GW7

set_option maxHeartbeats 8000000 in
/-- **Witness: two units written in crossed orders** (B1.4.1.4; C28, C31, C34, C40). The trace
of the program with its graph is an execution; the graph satisfies `StepOrders`, `UnitLeaf`, the
correspondence of values and the premises of coverage; the creator observes `x = 1` and
`y = 1`. -/
theorem witness_crossed_writes :
    EExecution (noRealFail (gI ty0 GW7.T GW7.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW7.T GW7.D) .localStop atomicStatics bV0
      GW7.prog GW7.tr GW7.fin GW7.G.toGraph GW7.K ∧
    StepOrders kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K ∧
    UnitLeaf kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K ∧
    ValueCorr kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
    StepCovered kAtomic GW7.steps GW7.G.toGraph GW7.K GW7.init ∧
    ObsCovered kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
    WriteCovered kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
    GW7.fin.envAt 0 2 = some 1 ∧ GW7.fin.envAt 0 3 = some 1 := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW7.steps) (G := GW7.G.toGraph)
    (ρ := GW7.K) (by decide +kernel)
  exact ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1, how.2,
    by decide +kernel, by decide +kernel⟩

/-- **B1.4.1.4; C28**: no total order of the four writes that is compatible with `po` (`x = 1`
before `y = 2`, `y = 1` before `x = 2`) has `x = 1` and `y = 1` for last writes of their units.
The positions are those of `x = 1`, `y = 2`, `y = 1`, `x = 2` in the order. -/
theorem no_total_order (x1 y2 y1 x2 : Nat) (h1 : x1 < y2) (h2 : y1 < x2) :
    ¬ (x2 < x1 ∧ y2 < y1) := by
  omega

end Ern.ControlFlow
