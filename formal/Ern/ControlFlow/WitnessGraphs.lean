import Ern.ControlFlow.WitnessOutcomes
import Ern.ConcurrencyModel.WitnessLock
import Ern.ConcurrencyModel.WitnessSafeExec

/-!
# Control flow witness W11: one pre-execution, several event graphs (B1.1.8, B1.3.1; C26, C34)

The pre-execution of `witness_w3` in which context 1 has taken the reference mutex and context 0
waits legally on its `acquire`. Two event graphs on the same events, both `EventConsistent` (C34)
with a finite causal past, correspond to its projection (`Corresponds`, C26–C28). They hold an
eighth event, an atomic read of the controller by the waiting context 0, which is the event of no
step: an attempt that is not enabled may perform physical accesses (C16, C26). The two graphs differ
by the `rf` source of that read and by its value: the trace does not determine the graph (B1.1.8).

The graphs are those of `WitnessLock` (realization R of the reference mutex, C48) cut after the
`acquire` of context 1.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

deriving instance DecidableEq for Label

namespace W11

/-- The schedule: the creator builds the mutex and creates context 1, which takes the mutex. -/
def sched : List (Move (refInterface kMutex mutexLayout)) :=
  W3.setup ++ [mv kMutex mutexLayout 1]

/-- The trace of the pre-execution. -/
def tr : List (StepLabel (refInterface kMutex mutexLayout) ×
    Config (refInterface kMutex mutexLayout)) :=
  (refIExec kMutex mutexLayout).trace (availAll kMutex mutexLayout) .localStop
    (refInit kMutex mutexLayout mutexStatics W3.prog) sched

/-- Its last configuration. -/
def final : Config (refInterface kMutex mutexLayout) := W3.final sched .localStop

/-- The initial state (Spec 1 §47). -/
def st₀ : RefState := (SC.ofS3 (S3.init mutexStatics), [], [])

/-- The event graph: the events of the six operation steps, the marker `start(1)`, and a read of
the controller (unit 2) by context 0, after its `spawn`. With `fromAcq`, that read observes the
value 1 written by the `acquire` of context 1; otherwise, the value 0 written by `newMutex`. -/
def G (fromAcq : Bool) : ListGraph 8 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => pureEv 0 0 | 1 => pureEv 0 1 | 2 => nmEv 0 2 | 3 => pureEv 0 3
    | 4 => lifeEv 0 4 0 (.spawn 1) | 5 => lifeEv 1 4 1 (.start 1) | 6 => acqEv 1 5 .acquire
    | _ => ⟨0, ⟨6, 0⟩,
        .marks (some (.atomic 2 .relaxed (.read (if fromAcq then 1 else 0)))) none⟩
  uRange _ := ⟨8, 8⟩
  rf := [(2, 6), (if fromAcq then (6, 7) else (2, 7))]
  mo := [(2, 6)]

/-- The correspondence: the events of the six steps and the marker `start(1)`; the eighth event is
the event of no step. -/
def K : StepEvents (Fin 8) := listK [0, 1, 2, 3, 4, 6] [(1, 5)] []

end W11

/-- **Witness W11** (B1.1.8, B1.3.1; C16, C26, C34). Expected: a pre-execution may correspond to two
distinct admissible graphs, since the graph is not a function of the trace (C26, C31); a graph may
hold an event of a context that waits legally which is the event of no step (C16, C26). Obtained:

1. the schedule is a pre-execution whose projection is the six labels of the construction of the
   mutex, of the `spawn` and of the `acquire` of context 1;
2. both graphs give an execution of it: `EventConsistent`, finite causal past, `Corresponds`;
3. the graphs differ: in the first the read of context 0 has its `rf` source in the `acquire` of
   context 1, in the second it does not;
4. in the last configuration context 0 waits legally, the eighth event is an atomic access of
   context 0, and it is neither the event of a step nor a lifecycle marker. -/
theorem witness_w11 :
    PreExec (availAll kMutex mutexLayout) .localStop mutexStatics W3.prog W11.tr W11.final ∧
    projLabels W11.tr = [.kernel 0 (.derive 1 [3] .modify), .kernel 0 (.store 2 1), .newMutex 0 2,
      .kernel 0 (.derive 0 [1, 2] .observe), .spawn 0 [3] [], .acquire 1 0] ∧
    IsExecution W11.st₀ W11.tr (W11.G true).toGraph W11.K ∧
    IsExecution W11.st₀ W11.tr (W11.G false).toGraph W11.K ∧
    (W11.G true).toGraph.rf 6 7 ∧ ¬ (W11.G false).toGraph.rf 6 7 ∧
    W11.final.LegalWait 0 ∧
    (W11.G true).toGraph.ctx 7 = 0 ∧ (W11.G true).toGraph.Atomic 7 ∧
    (∀ i, W11.K.ev i ≠ some 7) ∧ (∀ c, W11.K.start c ≠ some 7) ∧
    (∀ c, W11.K.complete c ≠ some 7) := by
  have hex : ∀ b, IsExecution W11.st₀ W11.tr (W11.G b).toGraph W11.K := by
    intro b
    refine ⟨?_, finitePast_fin _, ?_⟩
    · cases b <;> decide +kernel
    · cases b <;>
        exact corresponds_of_check _ _ _ [(4, 1)] _ _ _ (by decide +kernel) (by decide +kernel)
          (by decide +kernel)
  refine ⟨preExec_of_ok (by decide), by decide, hex true, hex false, by decide, by decide,
    (witness_w3 .localStop).2.1, rfl, ⟨2, .relaxed, .read 1, rfl⟩, fun i h => ?_, fun c h => ?_,
    fun c h => ?_⟩
  · have h' := congrArg (Option.map Fin.val) (show ([0, 1, 2, 3, 4, 6] : List (Fin 8))[i]? = some 7
      from h)
    match i, h' with
    | 0, h' => exact absurd h' (by decide)
    | 1, h' => exact absurd h' (by decide)
    | 2, h' => exact absurd h' (by decide)
    | 3, h' => exact absurd h' (by decide)
    | 4, h' => exact absurd h' (by decide)
    | 5, h' => exact absurd h' (by decide)
    | n + 6, h' => cases h'
  · have h' : lookupL c [((1 : Nat), (5 : Fin 8))] = some 7 := h
    unfold lookupL at h'
    split at h'
    · cases h'
    · cases h'
  · cases h

end Ern.ControlFlow
