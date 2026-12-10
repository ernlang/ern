import Ern.ControlFlow.GraphWitnesses

/-!
# Evaluation model: concrete executions on the order of the trace and the order of steps

Concrete executions of the enriched instance with an event graph (B1.1.8, B1.4.1.4, B1.4.5,
B1.4.7, B1.1.9; C26–C34, C51 item 2(d)). They are not general proofs.

* `witness_trace_order`, `witness_trace_order_twin`: two writes of a `Synchronized` leaf by two
  contexts that a release/acquire pair orders in the graph, the trace in the other order. The
  logical store returns the content of the last write of the trace; the premise `TraceOrdered`
  holds; the content is not that of the last write in the order of steps.
* `witness_cycle_through_store`, `witness_invalid_through_store`: a value that no initial write
  has, valid or not, circulates through a leaf of the logical store whose write and read are in an
  order of the trace that `hb` reverses. `witness_store_ordered`: the twin, on which the
  propagation applies.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## The order of the trace against the order of steps (B1.4.1.4, B1.4.5) -/

namespace GW11

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The leaf 3 is `Synchronized`, the unit of leaf 1 is a flag. Context 1 writes 10 in leaf 3,
then the flag with `release`; context 2 reads the flag with `acquire`, then writes 20 in leaf 3;
the creator joins both and reads leaf 3. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.store 1 [3] none (fun _ => 10)),
        gop ty0 T D (.store 1 [1] (some .release) (fun _ => 1))]) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.readShared 2 1 .acquire),
        gop ty0 T D (.store 2 [3] none (fun _ => 20))]) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    gop ty0 T D (.kernel (.read 0 [3]) ()) (x := some 2)]

/-- The schedule: with `first`, context 2 runs before context 1; otherwise after it. The read of
the flag observes 1. -/
def sched (first : Bool) : List (Move (gI ty0 T D)) :=
  (List.replicate 13 0 ++ List.replicate 5 (if first then 2 else 1) ++
    List.replicate 5 (if first then 1 else 2) ++ List.replicate 6 0).map
    fun c => gmv ty0 T D c fun _ => 1

/-- The trace. -/
abbrev tr (first : Bool) := gTrace ty0 T D bV0 prog (sched first) .localStop
/-- The last configuration. -/
abbrev fin (first : Bool) := gFinal ty0 T D bV0 prog (sched first) .localStop
/-- The operation steps. -/
abbrev steps (first : Bool) := gSteps ty0 T D bV0 prog (sched first) .localStop

/-- The graph, the same for both traces: the initial write of the flag (event 0); context 1
writes leaf 3 (7) and the flag (8); context 2 reads the flag (11), from the write of context 1,
and writes leaf 3 (12); the creator reads leaf 3 (17). -/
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

/-- The correspondence, by trace. -/
def K (first : Bool) : StepEvents (Fin 18) :=
  listK (if first then [1, 2, 3, 5, 11, 12, 13, 7, 8, 9, 15, 16, 17]
    else [1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17]) [(1, 4), (2, 6)] [(1, 10), (2, 14)]

/-- The initial writes. -/
def init (e : Fin 18) : Bool := e.val == 0

end GW11

set_option maxHeartbeats 8000000 in
/-- **Witness: the logical store follows the order of the trace** (B1.4.1.4, B1.4.5; C51 item
2(d)). In the trace context 2 runs first. The trace and the graph are an execution with the
correspondence of values and the premises of coverage. Steps 5 (context 2, content 20) and 7
(context 1, content 10) fix the content of leaf 3; in the order of steps, step 7 precedes step 5,
which precedes the read, step 12. The read returns 10, the content of step 7, the last of the
trace. The premise `TraceOrdered` holds: the content read is not that of the step that is maximal
in the order of steps among those that fix it before the read. -/
theorem witness_trace_order :
    EExecution (noRealFail (gI ty0 GW11.T GW11.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW11.T GW11.D) .localStop atomicStatics bV0
      GW11.prog (GW11.tr true) (GW11.fin true) GW11.G.toGraph (GW11.K true) ∧
    ValueCorr kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    StepCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) GW11.init ∧
    ObsCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    WriteCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    (GW11.fin true).envAt 0 2 = some 10 ∧
    fixesAt kAtomic (GW11.steps true) 3 5 = true ∧
    fixesAt kAtomic (GW11.steps true) 3 7 = true ∧
    ((GW11.steps true)[5]?.bind fun x => x.req.written x.obs 3) = some 20 ∧
    ((GW11.steps true)[7]?.bind fun x => x.req.written x.obs 3) = some 10 ∧
    StepPrec GW11.G.toGraph (GW11.K true) 7 5 ∧ StepPrec GW11.G.toGraph (GW11.K true) 5 12 ∧
    TraceOrdered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW11.steps true)
    (G := GW11.G.toGraph) (ρ := GW11.K true) (by decide +kernel)
  have hp12 : StepPrec GW11.G.toGraph (GW11.K true) 7 12 :=
    ⟨7, 17, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1, how.2,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨7, 12, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨12, 17, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro j x l k hx hr hlast
  have hlen : (GW11.steps true).length = 13 := by decide +kernel
  have hj : j < 13 := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
  have hreg : ∀ j, j < 13 →
      ((GW11.steps true)[j]?.map fun x => (x.req.readRegion, x.req.isXfer)) =
        some (if j = 12 then some [3] else none, false) := by decide +kernel
  have hx' := hreg j hj
  rw [hx] at hx'
  have hx'' : (x.req.readRegion, x.req.isXfer) = (if j = 12 then some [3] else none, false) :=
    Option.some.inj hx'
  have h1 : x.req.readRegion = if j = 12 then some [3] else none := congrArg Prod.fst hx''
  have h2 : x.req.isXfer = false := congrArg Prod.snd hx''
  rcases readsV_cases hr with ⟨ls, hls, hl⟩ | hxf
  · by_cases h12 : j = 12
    · subst h12
      rw [h1] at hls
      cases hls
      cases List.mem_singleton.1 hl
      have hk : k = 7 := lastFix_unique hlast
        (lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel))
      subst hk
      exact hp12
    · simp [h1, h12] at hls
  · rw [h2] at hxf
    cases hxf

set_option maxHeartbeats 8000000 in
/-- **Twin of `witness_trace_order`** (B1.4.1.4, B1.4.5): the same program and the same graph,
the trace in the order of the graph: context 1 runs first. Steps 4 (context 1, content 10) and 8
(context 2, content 20) fix the content of leaf 3; step 4 precedes step 8, which precedes the
read, in the order of steps and in the trace. The read returns 20: the two orders agree. -/
theorem witness_trace_order_twin :
    EExecution (noRealFail (gI ty0 GW11.T GW11.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW11.T GW11.D) .localStop atomicStatics bV0
      GW11.prog (GW11.tr false) (GW11.fin false) GW11.G.toGraph (GW11.K false) ∧
    ValueCorr kAtomic (GW11.steps false) GW11.G.toGraph (GW11.K false) ∧
    StepCovered kAtomic (GW11.steps false) GW11.G.toGraph (GW11.K false) GW11.init ∧
    (GW11.fin false).envAt 0 2 = some 20 ∧
    fixesAt kAtomic (GW11.steps false) 3 4 = true ∧
    fixesAt kAtomic (GW11.steps false) 3 8 = true ∧
    ((GW11.steps false)[8]?.bind fun x => x.req.written x.obs 3) = some 20 ∧
    StepPrec GW11.G.toGraph (GW11.K false) 4 8 ∧ StepPrec GW11.G.toGraph (GW11.K false) 8 12 ∧
    LastFix kAtomic (GW11.steps false) 3 8 12 := by
  exact ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨7, 12, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨12, 17, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel)⟩

/-! ## A value circulates through the logical store (B1.4.7, B1.1.9) -/

/-- The conditions that the witnesses check together on a run of the executor with a list graph
(B1.1.8, B1.4.7; C26–C34): the execution, the conditions `StepOrders` and `UnitLeaf` of the
reference, the correspondence of values and the premises of coverage. -/
structure GWitness {n : Nat} (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV) (V₀ : VStore)
    (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D))) (G : ListGraph n Nat Nat Nat Nat)
    (ρ : StepEvents (Fin n)) (init : Fin n → Bool) : Prop where
  exec : EExecution (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D)
    .localStop atomicStatics V₀ p (gTrace ty T D V₀ p ms .localStop)
    (gFinal ty T D V₀ p ms .localStop) G.toGraph ρ
  orders : StepOrders kAtomic mutexLayout refOrders (gNamed ty T D V₀ p ms .localStop)
    (eprojLabels (gTrace ty T D V₀ p ms .localStop)) G.toGraph ρ
  unitLeaf : UnitLeaf kAtomic mutexLayout refOrders (gNamed ty T D V₀ p ms .localStop)
    (eprojLabels (gTrace ty T D V₀ p ms .localStop)) G.toGraph ρ
  values : ValueCorr kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
  covered : StepCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ init
  obs : ObsCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
  writes : WriteCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ

/-- The content is 0. -/
def isZero : Nat → Nat → Prop := fun _ v => v = 0

instance : ∀ l v, Decidable (isZero l v) := fun _ v => inferInstanceAs (Decidable (v = 0))

/-- The content is a valid value of the type of its leaf for the bounds `tyB`: the leaves 1 and 3
have the valid values 0 and 1. -/
def validB : Nat → Nat → Prop := fun l v => (gK tyB).Valid ((gK tyB).tyOf l) v

instance : ∀ l v, Decidable (validB l v) := fun l v => (gK tyB).validDec ((gK tyB).tyOf l) v

/-- 0 is valid on every leaf. -/
theorem validB_zero (l : Nat) : validB l 0 := by
  show tyB l = 0 ∨ 0 < tyB l
  unfold tyB
  split
  · exact .inr (by decide)
  · exact .inl rfl

/-- The observation domain of the contract on the bounds `ty0` is total: the instance on it is
the raw machine of every contract with the same type contracts (B1.4.7). -/
theorem ty0_total (l v : Nat) : (gK ty0).Valid ((gK ty0).tyOf l) v := .inl rfl

namespace GW42

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `tyB`: the read contract reads the store. -/
abbrev Td : TypeContracts := domContracts kAtomic (gK tyB)
/-- The type contracts with the trivial read contract, on the bounds `tyB`. -/
abbrev Tf : TypeContracts := fragContracts kAtomic (gK tyB)

section

variable (ty : Nat → Nat) (T : TypeContracts)

/-- The unit `x` is that of leaf 1, the leaf `p` is the `Synchronized` leaf 3. Context 1 reads `x`
with `acquire` and writes what it read in `p`; context 2 reads `p` and writes what it read in `x`
with `release`. Each context only copies what it read. -/
def prog : Prog (gI ty T D) :=
  bseq [gop ty T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop ty T D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [gop ty T D (.readShared 1 1 .acquire) (x := some 0),
        .op (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) (fun _ => 0) none .trap])
      (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty T D (.kernel (.read 2 [3]) ()) (x := some 0),
        .op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
          .trap]) (some 1)]

/-- The schedule: the creator, then context 1 before context 2 with `rev`, after it otherwise.
The read of `x` observes `v`. -/
def sched (rev : Bool) (v : Nat) : List (Move (gI ty T D)) :=
  (List.replicate 10 0 ++ List.replicate 4 (if rev then 1 else 2) ++
    List.replicate 4 (if rev then 2 else 1)).map fun c => gmv ty T D c fun _ => v

/-- The operation steps. -/
abbrev steps (rev : Bool) (v : Nat) :=
  gSteps ty T D bV0 (prog ty T) (sched ty T rev v) .localStop

end

/-- The graph: the initial write of `x` (event 0), of value 0. Context 1 reads `x` (acquire) from
the write of context 2 (release), which is its only source, and writes `p`; context 2 reads `p`
and writes `x`. With `rev` the events of context 1 are those of steps 4 and 5; otherwise those of
steps 6 and 7. -/
def G (rev : Bool) (v : Nat) : ListGraph 11 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨8, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1
    | 3 => lEv 0 2 0 (.spawn 1) | 4 => lEv 1 2 1 (.start 1)
    | 5 => lEv 0 3 0 (.spawn 2) | 6 => lEv 2 3 1 (.start 2)
    | 7 => if rev then accEv 1 4 (.atomic 1 .acquire (.read v))
      else accEv 2 4 (.plain (rLeaf 3) .read)
    | 8 => if rev then accEv 1 5 (.plain (rLeaf 3) .write)
      else accEv 2 5 (.atomic 1 .release (.write v))
    | 9 => if rev then accEv 2 6 (.plain (rLeaf 3) .read)
      else accEv 1 6 (.atomic 1 .acquire (.read v))
    | _ => if rev then accEv 2 7 (.atomic 1 .release (.write v))
      else accEv 1 7 (.plain (rLeaf 3) .write)
  uRange := rLeaf
  rf := [(if rev then (10, 7) else (8, 9))]
  mo := [(0, if rev then 10 else 8)]

/-- The correspondence. -/
def K : StepEvents (Fin 11) := listK [1, 2, 3, 5, 7, 8, 9, 10] [(1, 4), (2, 6)] []

/-- The initial writes. -/
def init (e : Fin 11) : Bool := e.val == 0

end GW42

set_option maxHeartbeats 8000000 in
/-- **Witness: a value that no initial write has, through the logical store** (B1.4.7, B1.1.9;
C34.1, C34.6), with the read contract that reads the store. Context 1 runs first and observes 1
on `x`; it writes 1 in `p` (step 5); context 2 reads it (step 6) and writes it in `x` (step 7),
the source of the observation. The initial write and the initial store have the value 0; each
context only copies. The execution, the conditions of the reference, the correspondence of values
and the premises of coverage hold, with every premise of `propagation` for the predicate `isZero`
other than the order: `OrdAt` fails at step 6, which precedes in the order of steps the step 5
that fixes what it reads. The two accesses of `p` are ordered by `hb`: there is no race. The
observation of step 4 is 1. The trace does not satisfy `EPriorWrite`: the observation reads a
write placed after it in the trace. -/
theorem witness_cycle_through_store :
    GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td true 1)
      (GW42.G true 1) GW42.K GW42.init ∧
    StepPremises kAtomic isZero (fun _ _ => 0) (GW42.steps tyB GW42.Td true 1) ∧
    InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K
      GW42.init ∧
    (∀ l v, bV0 l = some v → isZero l v) ∧
    ((GW42.steps tyB GW42.Td true 1)[4]?.bind fun x => x.req.obsAt x.obs 1) = some 1 ∧
    LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 ∧
    StepPrec (GW42.G true 1).toGraph GW42.K 6 5 ∧
    ¬ OrdAt kAtomic (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K 6 ∧
    ¬ EPriorWrite (GW42.steps tyB GW42.Td true 1) := by
  have hok : gOk tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td true 1)
    .localStop = true := by decide +kernel
  have hcons : (GW42.G true 1).toGraph.EventConsistent := by decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW42.steps tyB GW42.Td true 1)
    (G := (GW42.G true 1).toGraph) (ρ := GW42.K) (by decide +kernel)
  have hlast : LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 :=
    lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel)
  have hrev : StepPrec (GW42.G true 1).toGraph GW42.K 6 5 :=
    ⟨9, 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hinit : ∀ l v, bV0 l = some v → isZero l v := fun l v h => by
    unfold bV0 at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  obtain ⟨x, hx, hr⟩ := readsV_of_check (ks := kAtomic)
    (steps := GW42.steps tyB GW42.Td true 1) (j := 6) (l := 3) (by decide +kernel)
  exact ⟨⟨gExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    stepPremises_of_check (N := 7) (opSteps_chain (gPreExec hok)) (fun _ h => bV0_none h)
      (fun _ _ => rfl) (by decide +kernel),
    initWrites_of_value (v₀ := 0) (by decide +kernel) (fun _ => rfl), hinit,
    by decide +kernel, hlast, hrev, not_ordAt_of_rev hx hr hlast hrev hcons.2.2.2.2.1,
    fun h => absurd (priorWrite_iff.2 h) (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
/-- **Witness: a value that is not valid, through the logical store** (B1.4.7, B1.1.9), with the
trivial read contract. The observation domain is total (`ty0_total`); the type contracts are
those of the bounds `tyB`, for which 2 is not valid on `x`. Context 1 observes 2 on `x`, writes it
in `p`; context 2 reads it and writes it in `x`. The initial write and the initial store are
valid; each context only copies. Every premise of `propagation` for the validity `validB` other
than the order holds; `OrdAt` fails at step 6, and the two accesses of `p` are ordered by `hb`.
With the read contract that reads the store, the executor does not follow the schedule. -/
theorem witness_invalid_through_store :
    GWitness ty0 GW42.Tf GW42.D bV0 (GW42.prog ty0 GW42.Tf) (GW42.sched ty0 GW42.Tf true 2)
      (GW42.G true 2) GW42.K GW42.init ∧
    StepPremises kAtomic validB (fun _ _ => 0) (GW42.steps ty0 GW42.Tf true 2) ∧
    InitWritesOK kAtomic validB (GW42.steps ty0 GW42.Tf true 2) (GW42.G true 2).toGraph GW42.K
      GW42.init ∧
    (∀ l v, bV0 l = some v → validB l v) ∧
    ((GW42.steps ty0 GW42.Tf true 2)[4]?.bind fun x => x.req.obsAt x.obs 1) = some 2 ∧
    ¬ validB 1 2 ∧
    LastFix kAtomic (GW42.steps ty0 GW42.Tf true 2) 3 5 6 ∧
    StepPrec (GW42.G true 2).toGraph GW42.K 6 5 ∧
    ¬ OrdAt kAtomic (GW42.steps ty0 GW42.Tf true 2) (GW42.G true 2).toGraph GW42.K 6 ∧
    gOk ty0 GW42.Td GW42.D bV0 (GW42.prog ty0 GW42.Td) (GW42.sched ty0 GW42.Td true 2)
      .localStop = false := by
  have hok : gOk ty0 GW42.Tf GW42.D bV0 (GW42.prog ty0 GW42.Tf) (GW42.sched ty0 GW42.Tf true 2)
    .localStop = true := by decide +kernel
  have hcons : (GW42.G true 2).toGraph.EventConsistent := by decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW42.steps ty0 GW42.Tf true 2)
    (G := (GW42.G true 2).toGraph) (ρ := GW42.K) (by decide +kernel)
  have hlast : LastFix kAtomic (GW42.steps ty0 GW42.Tf true 2) 3 5 6 :=
    lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel)
  have hrev : StepPrec (GW42.G true 2).toGraph GW42.K 6 5 :=
    ⟨9, 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hinit : ∀ l v, bV0 l = some v → validB l v := fun l v h => by
    unfold bV0 at h
    split at h
    · cases h
      exact validB_zero l
    · cases h
  obtain ⟨x, hx, hr⟩ := readsV_of_check (ks := kAtomic)
    (steps := GW42.steps ty0 GW42.Tf true 2) (j := 6) (l := 3) (by decide +kernel)
  exact ⟨⟨gExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    stepPremises_of_check (N := 7) (opSteps_chain (gPreExec hok)) (fun _ h => bV0_none h)
      (fun l _ => validB_zero l) (by decide +kernel),
    initWrites_of_value (v₀ := 0) (by decide +kernel) validB_zero, hinit,
    by decide +kernel, by decide +kernel, hlast, hrev,
    not_ordAt_of_rev hx hr hlast hrev hcons.2.2.2.2.1, by decide +kernel⟩

set_option maxHeartbeats 8000000 in
/-- **Twin of `witness_cycle_through_store`** (B1.4.7; C34.1, C34.6): the same program, context
2 first. It reads 0 in `p` and writes it in `x`; context 1 observes 0 and writes it in `p`. Every
premise of `propagation` for `isZero` holds, the order included (`TraceOrdered`), and its
conclusion follows: every value observed, read in the logical store or written is 0. The trace
satisfies `EPriorWrite`. -/
theorem witness_store_ordered :
    GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td false 0)
      (GW42.G false 0) GW42.K GW42.init ∧
    StepPremises kAtomic isZero (fun _ _ => 0) (GW42.steps tyB GW42.Td false 0) ∧
    InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph
      GW42.K GW42.init ∧
    TraceOrdered kAtomic (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph GW42.K ∧
    EPriorWrite (GW42.steps tyB GW42.Td false 0) ∧
    (∀ j x d, (GW42.steps tyB GW42.Td false 0)[j]? = some x → GW42.K.ev j = some d →
      x.ObsOK isZero ∧ (∀ l v, x.ReadsV kAtomic l → x.pre.2 l = some v → isZero l v) ∧
        x.WrOK isZero) := by
  have hok : gOk tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td)
    (GW42.sched tyB GW42.Td false 0) .localStop = true := by decide +kernel
  have hcons : (GW42.G false 0).toGraph.EventConsistent := by decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW42.steps tyB GW42.Td false 0)
    (G := (GW42.G false 0).toGraph) (ρ := GW42.K) (by decide +kernel)
  have hw : GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td)
      (GW42.sched tyB GW42.Td false 0) (GW42.G false 0) GW42.K GW42.init :=
    ⟨gExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩
  have hch := opSteps_chain (gPreExec hok)
  have hsp : StepPremises kAtomic isZero (fun _ _ => 0) (GW42.steps tyB GW42.Td false 0) :=
    stepPremises_of_check (N := 7) hch (fun _ h => bV0_none h) (fun _ _ => rfl)
      (by decide +kernel)
  have hiw : InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td false 0)
      (GW42.G false 0).toGraph GW42.K GW42.init :=
    initWrites_of_value (v₀ := 0) (by decide +kernel) (fun _ => rfl)
  have hinit : ∀ l v, bV0 l = some v → isZero l v := fun l v h => by
    unfold bV0 at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  have hto : TraceOrdered kAtomic (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph
      GW42.K := by
    intro j x l k hx hr hlast
    have hlen : (GW42.steps tyB GW42.Td false 0).length = 8 := by decide +kernel
    have hj : j < 8 := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
    have hreg : ∀ j, j < 8 →
        ((GW42.steps tyB GW42.Td false 0)[j]?.map fun x => (x.req.readRegion, x.req.isXfer)) =
          some (if j = 4 then some [3] else none, false) := by decide +kernel
    have hx' := hreg j hj
    rw [hx] at hx'
    have hx'' : (x.req.readRegion, x.req.isXfer) = (if j = 4 then some [3] else none, false) :=
      Option.some.inj hx'
    have h1 : x.req.readRegion = if j = 4 then some [3] else none := congrArg Prod.fst hx''
    have h2 : x.req.isXfer = false := congrArg Prod.snd hx''
    rcases readsV_cases hr with ⟨ls, hls, hl⟩ | hxf
    · by_cases h4 : j = 4
      · subst h4
        rw [h1] at hls
        cases hls
        cases List.mem_singleton.1 hl
        obtain ⟨y, hy, hf⟩ := hlast.2.1
        have hno : ∀ k, k < 4 → fixesAt kAtomic (GW42.steps tyB GW42.Td false 0) 3 k = false := by
          decide +kernel
        have := hno k hlast.1
        unfold fixesAt at this
        rw [hy] at this
        exact absurd hf (of_decide_eq_false this)
      · simp [h1, h4] at hls
    · rw [h2] at hxf
      cases hxf
  have hl : (GW42.steps tyB GW42.Td false 0).map (fun x => eLabel x.req x.ctx x.obs) =
      eprojLabels (gTrace tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td)
        (GW42.sched tyB GW42.Td false 0) .localStop) := opSteps_labels _ _
  have hcor := hw.exec.corresponds
  have hul := hw.unitLeaf
  rw [← hl] at hcor hul
  exact ⟨hw, hsp, hiw, hto, priorWrite_iff.1 (by decide +kernel), fun j x d hj hd =>
    propagation hch hcons hw.exec.finitePast hcor hul hw.values hw.covered hw.obs hsp.one
      hsp.noCtl hsp.nonUnit hiw hinit hsp.xfer hsp.resid hsp.dom hsp.lwf d
      (fun j' _ _ _ => hto j') j x d hj hd (.inl rfl)⟩

end Ern.ControlFlow
