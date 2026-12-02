import Ern.ControlFlow.WitnessBase
import Ern.ConcurrencyModel.WitnessFrames
import Ern.ConcurrencyModel.WitnessMutex
import Ern.ConcurrencyModel.WitnessAtomic
import Ern.Corpus.MM23H

/-!
# Control flow witnesses W1–W8: request classes, failures, transfers, trap

Minimal traces of the control layer on the reference instance, from the initial state of Spec 1
§47. Each witness states its situation, the verdict expected from the clause it cites, the verdict
obtained, and its positive twin. The states of the reference witnesses are reused where they fit:
the statics and contracts of `WitnessFrames`, `WitnessMutex` and `WitnessAtomic`, and the test
contract of `Corpus.MM23H` whose allocations may be unsatisfiable.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## W1: a read after a transfer (Spec 1 §63, §66) -/

namespace W1

/-- Statics (Spec 1 §47): `x` (place 0, `Init`) and `y` (place 1, `Uninit`), root authorities 0
and 1 held by frame 0. -/
def statics : Statics := [((none, none, 0), true), ((none, none, 0), false)]

/-- `transfer(x, y)`, then a `read` of the leaf `l` through its root authority. -/
def prog (l : Nat) : Prog (refInterface kFrames mutexLayout) :=
  seqs kFrames mutexLayout [rq kFrames mutexLayout (.kernel (.transfer 0 1)),
    rq kFrames mutexLayout (.kernel (.read l [l]))]

/-- The configuration after `n` steps of context 0. -/
def final (l n : Nat) (pol : TrapPolicy) : Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final (availAll kFrames mutexLayout) pol
    (refInit kFrames mutexLayout statics (prog l)) (mvs kFrames mutexLayout 0 n)

end W1

/-- **Witness W1** (Spec 1 §63 effect, §66.1; B1.2.5). After a legal `transfer(x, y)`, the request
`read(x)` is pending. Expected: class `reject`, since the leaf of `x` is `Moved` (§63 effect,
§66.1);
the context is neither waiting nor finished. Obtained: `PendingReject`, not `LegalWait`, not
`Finished`, and the configuration has no step, under both readings of the scope of a trap. Twin:
`witness_w1_twin`. -/
theorem witness_w1 (pol : TrapPolicy) :
    PreExec (availAll kFrames mutexLayout) pol W1.statics (W1.prog 0)
      ((refIExec kFrames mutexLayout).trace (availAll kFrames mutexLayout) pol
        (refInit kFrames mutexLayout W1.statics (W1.prog 0)) (mvs kFrames mutexLayout 0 3))
      (W1.final 0 3 pol) ∧
    (W1.final 0 3 pol).st.1.I 0 = .moved ∧
    (W1.final 0 3 pol).PendingReject 0 ∧ ¬ (W1.final 0 3 pol).LegalWait 0 ∧
    ¬ (W1.final 0 3 pol).Finished 0 ∧
    (W1.final 0 3 pol).NoStep (availAll kFrames mutexLayout) pol := by
  have hf : (W1.final 0 3 pol).front? 0 = some (.kernel (.read 0 [0])) := by cases pol <;> decide
  have hrej : opStepC kFrames.toK (.read 0 [0]) 0 (W1.final 0 3 pol).st.1 .reject := by
    cases pol <;> exact ⟨.reject, .reject (by decide), rfl⟩
  have hpr : (W1.final 0 3 pol).PendingReject 0 := pendingReject_of hf fun _ => hrej
  refine ⟨preExec_of_ok (by cases pol <;> decide), by cases pol <;> decide, hpr,
    fun hw => legalWait_not_pendingReject (refInterface_regular _ _) hw hpr,
    (not_ended_of_front? hf).1, noStep_of_all fun c hc => ?_⟩
  have hk : (W1.final 0 3 pol).threads.map (·.1) = [0] := by cases pol <;> decide
  rw [hk] at hc
  cases List.mem_singleton.1 hc
  exact .inr (.inr (.inl hpr))

/-- **Twin of W1** (Spec 1 §63 effect, §66). After the same `transfer(x, y)`, `read(y)` is of class
`ok`: the leaf of `y` is `Init`. Obtained: the request takes its operation step and the context
finishes. -/
theorem witness_w1_twin (pol : TrapPolicy) :
    (refIExec kFrames mutexLayout).ok (availAll kFrames mutexLayout) pol
      (refInit kFrames mutexLayout W1.statics (W1.prog 1)) (mvs kFrames mutexLayout 0 4) = true ∧
    (W1.final 1 3 pol).front? 0 = some (.kernel (.read 1 [1])) ∧
    (W1.final 1 4 pol).Finished 0 := by
  refine ⟨by cases pol <;> decide, by cases pol <;> decide, finished_of_status ?_⟩
  cases pol <;> decide

/-! ## W2: `join` (C8) -/

namespace W2

/-- `d := spawn(skip)`, then `join(d)` (C4, C8). -/
def prog : Prog (refInterface kFrames mutexLayout) :=
  .seq (sp kFrames mutexLayout [] [] .trap .skip (some 0))
    (.op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap)

/-- `join` of the identifier 7, unknown to the execution (C8). -/
def progUnknown : Prog (refInterface kFrames mutexLayout) :=
  rq kFrames mutexLayout (.join 7)

/-- The configuration after a schedule. -/
def final (p : Prog (refInterface kFrames mutexLayout))
    (ms : List (Move (refInterface kFrames mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final (availAll kFrames mutexLayout) pol
    (refInit kFrames mutexLayout frameStatics p) ms

/-- The creator runs to its `join`. -/
def toJoin : List (Move (refInterface kFrames mutexLayout)) := mvs kFrames mutexLayout 0 3

/-- The created context runs its body and terminates (C7). -/
def childEnds : List (Move (refInterface kFrames mutexLayout)) := mvs kFrames mutexLayout 1 2

end W2

/-- **Witness W2** (C8). A `join` whose target is live, completed, or unknown. Expected: a legal
request that is not enabled, with no outcome; `ok`; `reject`. Obtained:

1. the target (context 1) is live: the creator waits legally (`LegalWait`);
2. after the target has run `terminate` (C7): the `join` takes its operation step and the creator
   finishes;
3. the identifier 7 is unknown: `PendingReject`.

The three cases serve as twins of one another. Fragment: both readings of the scope of a trap. -/
theorem witness_w2 (pol : TrapPolicy) :
    (refIExec kFrames mutexLayout).ok (availAll kFrames mutexLayout) pol
      (refInit kFrames mutexLayout frameStatics W2.prog)
      (W2.toJoin ++ W2.childEnds ++ mvs kFrames mutexLayout 0 1) = true ∧
    (W2.final W2.prog W2.toJoin pol).LegalWait 0 ∧
    (W2.final W2.prog (W2.toJoin ++ W2.childEnds) pol).front? 0 = some (.join 1) ∧
    lifeOf (W2.final W2.prog (W2.toJoin ++ W2.childEnds) pol).st.1 1 = some .done ∧
    (W2.final W2.prog (W2.toJoin ++ W2.childEnds ++ mvs kFrames mutexLayout 0 1) pol).Finished 0 ∧
    (W2.final W2.progUnknown [] pol).PendingReject 0 := by
  refine ⟨by cases pol <;> decide, ?_, by cases pol <;> decide, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide), ?_⟩
  · have hf : (W2.final W2.prog W2.toJoin pol).front? 0 = some (.join 1) := by
      cases pol <;> decide
    refine legalWait_of hf ?_
    show JoinNotEnabled _ 0 1
    unfold JoinNotEnabled
    cases pol <;> decide
  · have hf : (W2.final W2.progUnknown [] pol).front? 0 = some (.join 7) := by
      cases pol <;> decide
    refine pendingReject_of hf fun _ => ?_
    show JoinReject _ 0 7
    unfold JoinReject
    cases pol <;> decide

/-! ## W3: `acquire` on a taken mutex (C16) -/

namespace W3

/-- The reference mutex of `WitnessMutex` (C13), a context created with an `Observe` authority over
the mutex value, which requests `acquire`; then the creator requests `acquire`. -/
def prog : Prog (refInterface kMutex mutexLayout) :=
  seqs kMutex mutexLayout [rq kMutex mutexLayout (.kernel (.derive 1 [3] .modify)),
    rq kMutex mutexLayout (.kernel (.store 2 1)), rq kMutex mutexLayout (.newMutex 2),
    rq kMutex mutexLayout (.kernel (.derive 0 [1, 2] .observe)),
    sp kMutex mutexLayout [3] [] .trap (rq kMutex mutexLayout (.acquire 0)),
    rq kMutex mutexLayout (.acquire 0)]

/-- The configuration after a schedule. -/
def final (ms : List (Move (refInterface kMutex mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kMutex mutexLayout) :=
  (refIExec kMutex mutexLayout).final (availAll kMutex mutexLayout) pol
    (refInit kMutex mutexLayout mutexStatics prog) ms

/-- The creator builds the mutex, creates context 1 and reaches its `acquire`. -/
def setup : List (Move (refInterface kMutex mutexLayout)) := mvs kMutex mutexLayout 0 15

end W3

/-- **Witness W3** (C16.2). Context 1 has taken the mutex; context 0 requests `acquire`. Expected:
a legal request that is not enabled (C16.2), no outcome. Obtained: `LegalWait` of context 0. Twin
(C16.3): with the mutex free, the `acquire` of context 0 takes its operation step and context 0
finishes; context 1 then waits legally. Fragment: both readings of the scope of a trap. -/
theorem witness_w3 (pol : TrapPolicy) :
    (refIExec kMutex mutexLayout).ok (availAll kMutex mutexLayout) pol
      (refInit kMutex mutexLayout mutexStatics W3.prog) (W3.setup ++ [mv kMutex mutexLayout 1]) =
        true ∧
    (W3.final (W3.setup ++ [mv kMutex mutexLayout 1]) pol).LegalWait 0 ∧
    (refIExec kMutex mutexLayout).ok (availAll kMutex mutexLayout) pol
      (refInit kMutex mutexLayout mutexStatics W3.prog) (W3.setup ++ [mv kMutex mutexLayout 0]) =
        true ∧
    (W3.final W3.setup pol).front? 0 = some (.acquire 0) ∧
    (W3.final (W3.setup ++ [mv kMutex mutexLayout 0]) pol).Finished 0 ∧
    (W3.final (W3.setup ++ [mv kMutex mutexLayout 0]) pol).LegalWait 1 := by
  refine ⟨by cases pol <;> decide, ?_, by cases pol <;> decide, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide), ?_⟩
  · have hf : (W3.final (W3.setup ++ [mv kMutex mutexLayout 1]) pol).front? 0 =
        some (.acquire 0) := by cases pol <;> decide
    refine legalWait_of hf ?_
    show AcquireNotEnabled mutexLayout _ _ 0 0
    cases pol <;>
      exact ⟨⟨⟨2, some 4⟩, by decide, by decide, by decide, by unfold AcquireIndependent; decide,
        fun h => by cases h⟩, ⟨2, some 4⟩, by decide, by decide⟩
  · have hf : (W3.final (W3.setup ++ [mv kMutex mutexLayout 0]) pol).front? 1 =
        some (.acquire 0) := by cases pol <;> decide
    refine legalWait_of hf ?_
    show AcquireNotEnabled mutexLayout _ _ 1 0
    cases pol <;>
      exact ⟨⟨⟨2, some 4⟩, by decide, by decide, by decide, by unfold AcquireIndependent; decide,
        fun h => by cases h⟩, ⟨2, some 4⟩, by decide, by decide⟩

/-! ## W4: an illegal `enterFrame` with an unavailable realization (Spec 1 §72; B1.3.5) -/

namespace W4

/-- A `frame` with the parameters `ps`, no local, the failure handling "continue", and the body
`skip`. -/
def prog (ps : List Nat) : Prog (refInterface kFrames mutexLayout) :=
  fr kFrames mutexLayout ps [] (.cont .skip) .skip

/-- The configuration after `n` steps of context 0, the realization being available for every
context (`av = true`) or for none. -/
def final (ps : List Nat) (av : Bool) (n : Nat) (pol : TrapPolicy) :
    Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final (availFor kFrames mutexLayout fun _ => av) pol
    (refInit kFrames mutexLayout frameStatics (prog ps)) (mvs kFrames mutexLayout 0 n)

/-- The contexts and categories of the steps of that run. -/
def steps (ps : List Nat) (av : Bool) (n : Nat) (pol : TrapPolicy) : List (Nat × StepTag) :=
  tags ((refIExec kFrames mutexLayout).trace (availFor kFrames mutexLayout fun _ => av) pol
    (refInit kFrames mutexLayout frameStatics (prog ps)) (mvs kFrames mutexLayout 0 n))

end W4

/-- **Witness W4** (Spec 1 §72.1, §58; B1.3.5). A `frame` whose `enterFrame` passes the authority 5,
which the caller does not hold (§72.1), while the realization of the entry is unavailable.
Expected: `reject` (Spec 1 §72), and no failure step: an illegal request does not become
recoverable because its realization would also fail (B1.3.5). Obtained: `PendingReject`, and the
configuration has no step. Twins, with a legal `enterFrame`:

1. realization unavailable: class `fail`; the failure handling of the `frame` applies, the body is
   not run, no frame is entered and no exit is issued (the stack of context 0 stays `[0]`);
2. realization available: class `ok`; the frame is entered, then exited.

Fragment: both readings of the scope of a trap. -/
theorem witness_w4 (pol : TrapPolicy) :
    (W4.final [5] false 0 pol).PendingReject 0 ∧
    (W4.final [5] false 0 pol).NoStep (availNone kFrames mutexLayout) pol ∧
    W4.steps [] false 2 pol = [(0, .fail), (0, .ctl)] ∧
    (W4.final [] false 1 pol).st.1.stk 0 = [0] ∧ (W4.final [] false 2 pol).Finished 0 ∧
    W4.steps [] true 3 pol = [(0, .op), (0, .ctl), (0, .op)] ∧
    (W4.final [] true 1 pol).st.1.stk 0 = [1, 0] ∧ (W4.final [] true 3 pol).st.1.stk 0 = [0] ∧
    (W4.final [] true 3 pol).Finished 0 := by
  have hf : (W4.final [5] false 0 pol).front? 0 = some (.kernel (.enter [5] [])) := by
    cases pol <;> decide
  have hrej : opStepC kFrames.toK (.enter [5] []) 0 (W4.final [5] false 0 pol).st.1 .reject := by
    cases pol <;> exact .reject (by decide)
  have hpr : (W4.final [5] false 0 pol).PendingReject 0 := pendingReject_of hf fun _ => hrej
  refine ⟨hpr, noStep_of_all fun c hc => ?_, by cases pol <;> decide, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide), by cases pol <;> decide,
    by cases pol <;> decide, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide)⟩
  have hk : (W4.final [5] false 0 pol).threads.map (·.1) = [0] := by cases pol <;> decide
  rw [hk] at hc
  cases List.mem_singleton.1 hc
  exact .inr (.inr (.inl hpr))

/-! ## W5: a failed `alloc` after a successful `transfer` (Spec 1 §58, §71; B1.3.6) -/

/-- A contract without `SharedMutable` leaf whose provider satisfies every request (`sat = true`)
or none (Spec 1 §71, §80): the test contract of `Corpus.MM23H`. -/
abbrev kAlloc (sat : Bool) : KShared :=
  { toK := Ern.Corpus.MM23H.KT {} false sat, SharedDiscipline := fun _ => none,
    CompositeContract := fun _ => none }

namespace W5

/-- Statics (Spec 1 §47): `x` (place 0, `Init`), `y` (place 1, `Uninit`), the provider `p`
(place 2, `Init`). -/
def statics : Statics :=
  [((none, none, 0), true), ((none, none, 0), false), ((none, none, 0), true)]

/-- `transfer(x, y)`, then `alloc(provider p, owner p, one leaf)` with the failure handling
"continue". -/
def prog (sat : Bool) : Prog (refInterface (kAlloc sat) mutexLayout) :=
  seqs (kAlloc sat) mutexLayout [rq (kAlloc sat) mutexLayout (.kernel (.transfer 0 1)),
    rq (kAlloc sat) mutexLayout (.kernel (.alloc 2 2 [(none, 0)])) (h := .cont .skip)]

/-- The configuration after `n` steps of context 0. -/
def final (sat : Bool) (n : Nat) (pol : TrapPolicy) :
    Config (refInterface (kAlloc sat) mutexLayout) :=
  (refIExec (kAlloc sat) mutexLayout).final (availAll (kAlloc sat) mutexLayout) pol
    (refInit (kAlloc sat) mutexLayout statics (prog sat)) (mvs (kAlloc sat) mutexLayout 0 n)

/-- The contexts and categories of the steps of that run. -/
def steps (sat : Bool) (n : Nat) (pol : TrapPolicy) : List (Nat × StepTag) :=
  tags ((refIExec (kAlloc sat) mutexLayout).trace (availAll (kAlloc sat) mutexLayout) pol
    (refInit (kAlloc sat) mutexLayout statics (prog sat)) (mvs (kAlloc sat) mutexLayout 0 n))

end W5

/-- **Witness W5** (Spec 1 §58, §71; B1.3.4, B1.3.6). An `alloc` whose static preconditions hold
while `K.Satisfiable` is false, after a successful `transfer(x, y)`. Expected: `fail`, the state
unchanged by the failure; the effect of the earlier `transfer` is not undone: the leaf of `x` stays
`Moved` (B1.3.6). Obtained: a failure step, after which the leaf of `x` is `Moved`, the leaf of
`y` is `Init`, no place has been created, and the failure handling runs to the end. Twin: with a
satisfiable provider the `alloc` takes its operation step and creates one place. Fragment: both
readings of the scope of a trap. -/
theorem witness_w5 (pol : TrapPolicy) :
    W5.steps false 5 pol = [(0, .ctl), (0, .op), (0, .ctl), (0, .fail), (0, .ctl)] ∧
    (W5.final false 3 pol).front? 0 = some (.kernel (.alloc 2 2 [(none, 0)])) ∧
    (W5.final false 4 pol).st.1.I 0 = .moved ∧ (W5.final false 4 pol).st.1.I 1 = .init ∧
    (W5.final false 4 pol).st.1.P.length = 3 ∧ (W5.final false 5 pol).Finished 0 ∧
    W5.steps true 4 pol = [(0, .ctl), (0, .op), (0, .ctl), (0, .op)] ∧
    (W5.final true 4 pol).st.1.P.length = 4 ∧ (W5.final true 4 pol).Finished 0 := by
  refine ⟨by cases pol <;> decide, by cases pol <;> decide, by cases pol <;> decide,
    by cases pol <;> decide, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide), by cases pol <;> decide,
    by cases pol <;> decide, finished_of_status (by cases pol <;> decide)⟩

/-! ## W6: a transfer through a `frame` whose exit is illegal (Spec 1 §73; B1.2.3) -/

namespace W6

/-- A named boundary around a `frame` with one local, which is pinned (O15), then a transfer to
the boundary. -/
def progPinned : Prog (refInterface kFrames mutexLayout) :=
  .block 0 (fr kFrames mutexLayout [] [(none, 0)] .trap
    (.seq (rq kFrames mutexLayout (.kernel (.pin 1))) (.xfer (.named 0))))

/-- The same without the pinning. -/
def progFree : Prog (refInterface kFrames mutexLayout) :=
  .block 0 (fr kFrames mutexLayout [] [(none, 0)] .trap (.xfer (.named 0)))

/-- A created context, then the program without pinning. -/
def progOther : Prog (refInterface kFrames mutexLayout) :=
  .seq (sp kFrames mutexLayout [] [] .trap .skip) progFree

/-- The configuration after a schedule. -/
def final (p : Prog (refInterface kFrames mutexLayout))
    (ms : List (Move (refInterface kFrames mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final (availAll kFrames mutexLayout) pol
    (refInit kFrames mutexLayout frameStatics p) ms

/-- The contexts and categories of the steps of that run. -/
def steps (p : Prog (refInterface kFrames mutexLayout))
    (ms : List (Move (refInterface kFrames mutexLayout))) (pol : TrapPolicy) :
    List (Nat × StepTag) :=
  tags ((refIExec kFrames mutexLayout).trace (availAll kFrames mutexLayout) pol
    (refInit kFrames mutexLayout frameStatics p) ms)

end W6

/-- **Witness W6** (Spec 1 §73.3; B1.2.3). A transfer to a named boundary goes through a `frame`
whose local is pinned. Expected: the exit request is `reject` (O7.3: a leaf that dies with the
frame is pinned), with the transfer still in progress in the control state: a transfer is not an
implicit frame exit (B1.2.3). Obtained: context 0 is in front of `exitFrame`, `PendingReject`, its
transfer to the boundary 0 in progress, and the configuration has no step. Twins:

1. without the pinning, the exit takes its operation step, then the transfer continues to the
   boundary and the context finishes;
2. with a created context, that context takes a step between the emission of the transfer and the
   exit of the frame: the transfer stays in the control state meanwhile.

Fragment: both readings of the scope of a trap. -/
theorem witness_w6 (pol : TrapPolicy) :
    (W6.final W6.progPinned (mvs kFrames mutexLayout 0 6) pol).xfer? 0 = some (.named 0) ∧
    (W6.final W6.progPinned (mvs kFrames mutexLayout 0 6) pol).PendingReject 0 ∧
    (W6.final W6.progPinned (mvs kFrames mutexLayout 0 6) pol).NoStep
      (availAll kFrames mutexLayout) pol ∧
    W6.steps W6.progFree (mvs kFrames mutexLayout 0 5) pol =
      [(0, .ctl), (0, .op), (0, .ctl), (0, .op), (0, .ctl)] ∧
    (W6.final W6.progFree (mvs kFrames mutexLayout 0 5) pol).Finished 0 ∧
    (W6.final W6.progOther (mvs kFrames mutexLayout 0 6 ++ mvs kFrames mutexLayout 1 1)
      pol).xfer? 0 = some (.named 0) ∧
    W6.steps W6.progOther
        (mvs kFrames mutexLayout 0 6 ++ mvs kFrames mutexLayout 1 1 ++ mvs kFrames mutexLayout 0 2)
        pol =
      [(0, .ctl), (0, .op), (0, .ctl), (0, .ctl), (0, .op), (0, .ctl), (1, .ctl), (0, .op),
        (0, .ctl)] ∧
    (W6.final W6.progOther
      (mvs kFrames mutexLayout 0 6 ++ mvs kFrames mutexLayout 1 1 ++ mvs kFrames mutexLayout 0 2)
      pol).Finished 0 := by
  have hf : (W6.final W6.progPinned (mvs kFrames mutexLayout 0 6) pol).front? 0 =
      some (.kernel .exit) := by cases pol <;> decide
  have hrej : opStepC kFrames.toK .exit 0
      (W6.final W6.progPinned (mvs kFrames mutexLayout 0 6) pol).st.1 .reject := by
    cases pol <;> exact .reject (by decide)
  have hpr := pendingReject_of hf fun _ => hrej
  refine ⟨by cases pol <;> decide, hpr, noStep_of_all fun c hc => ?_, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide), by cases pol <;> decide,
    by cases pol <;> decide, finished_of_status (by cases pol <;> decide)⟩
  have hk : (W6.final W6.progPinned (mvs kFrames mutexLayout 0 6) pol).threads.map (·.1) = [0] := by
    cases pol <;> decide
  rw [hk] at hc
  cases List.mem_singleton.1 hc
  exact .inr (.inr (.inl hpr))

/-- **The second form rule on the programs of W6** (B1.2.2). The transfer of `W6.progFree` targets
the named boundary that encloses it: the program satisfies `Prog.wf`, so every configuration of its
runs satisfies `Config.Scoped` (`init_scoped`, `run_scoped`). Twin: the same transfer without the
boundary does not satisfy it, and after its emission the control state is in front of an
unresolved transfer, which is none of the statuses of `head_status`. -/
theorem witness_w6_scope (pol : TrapPolicy) :
    W6.progFree.wf [] = true ∧
    (W6.final W6.progFree (mvs kFrames mutexLayout 0 5) pol).Scoped ∧
    (Prog.xfer (.named 0) : Prog (refInterface kFrames mutexLayout)).wf [] = false ∧
    (W6.final (.xfer (.named 0)) (mvs kFrames mutexLayout 0 1) pol).status? 0 =
      some .unresolved := by
  refine ⟨by decide, ?_, by decide, by cases pol <;> decide⟩
  exact run_scoped (IExec.run_of_ok _ _ (by cases pol <;> decide)) (init_scoped (by decide))

/-! ## W7: a compare-and-exchange whose comparison fails (C39) -/

namespace W7

/-- A compare-and-exchange on the `Atomic` leaf 1 of `WitnessAtomic` through its root
authority. -/
def prog : Prog (refInterface kAtomic mutexLayout) :=
  rq kAtomic mutexLayout (.cas 0 1 .acqRel .acquire)

/-- The initial configuration. -/
def init : Config (refInterface kAtomic mutexLayout) :=
  refInit kAtomic mutexLayout atomicStatics prog

/-- The configuration after the step of context 0 with the observed value 7, on the success branch
(`succ = true`) or the failure branch. -/
def final (succ : Bool) (pol : TrapPolicy) : Config (refInterface kAtomic mutexLayout) :=
  (refIExec kAtomic mutexLayout).final (availAll kAtomic mutexLayout) pol init
    [mv kAtomic mutexLayout 0 7 succ]

end W7

/-- **Witness W7** (C39). A compare-and-exchange whose comparison fails. Expected: a successful
operation step, a `readShared` observation, with the state unchanged; it is not a wait (C39,
B1.3.2). Obtained: on the failure branch the request takes an operation step, every such step
leaves the state unchanged (`cas_failure_case`), and the context finishes. Twin: on the success
branch the request also takes an operation step. Fragment: both readings of the scope of a
trap. -/
theorem witness_w7 (pol : TrapPolicy) :
    tags ((refIExec kAtomic mutexLayout).trace (availAll kAtomic mutexLayout) pol W7.init
      [mv kAtomic mutexLayout 0 7 false]) = [(0, .op)] ∧
    (∀ st', LStep kAtomic mutexLayout (.cas 0 0 1 .acqRel .acquire (.failure 7)) W7.init.st st' →
      st' = W7.init.st) ∧
    (W7.final false pol).Finished 0 ∧
    tags ((refIExec kAtomic mutexLayout).trace (availAll kAtomic mutexLayout) pol W7.init
      [mv kAtomic mutexLayout 0 7 true]) = [(0, .op)] ∧
    (W7.final true pol).Finished 0 := by
  refine ⟨by cases pol <;> decide, fun st' h => ?_, finished_of_status (by cases pol <;> decide),
    by cases pol <;> decide, finished_of_status (by cases pol <;> decide)⟩
  exact (cas_failure_case (ks := kAtomic) (L := mutexLayout) (s := W7.init.st.1)
    (s' := W7.init.st.1) (reg := []) (ar := []) (c := 0) (a := 0) (l := 1) (v := 7)
    (succ := .acqRel) (fail := .acquire)).2.2.1 h

/-! ## W8: a trap in a program with one context (B1.2.8) -/

namespace W8

/-- A `frame` with one local, written, then an `alloc` that fails (the provider satisfies no
request), with the failure handling `h`. -/
def prog (h : Handler (refInterface (kAlloc false) mutexLayout)) :
    Prog (refInterface (kAlloc false) mutexLayout) :=
  fr (kAlloc false) mutexLayout [] [(none, 0)] (.cont .skip)
    (.seq (rq (kAlloc false) mutexLayout (.kernel (.write 1 [1])))
      (rq (kAlloc false) mutexLayout (.kernel (.alloc 1 1 [(none, 0)])) (h := h)))

/-- The initial configuration. -/
def init (h : Handler (refInterface (kAlloc false) mutexLayout)) :
    Config (refInterface (kAlloc false) mutexLayout) :=
  refInit (kAlloc false) mutexLayout frameStatics (prog h)

/-- The configuration after `n` steps of context 0. -/
def final (h : Handler (refInterface (kAlloc false) mutexLayout)) (n : Nat) (pol : TrapPolicy) :
    Config (refInterface (kAlloc false) mutexLayout) :=
  (refIExec (kAlloc false) mutexLayout).final (availAll (kAlloc false) mutexLayout) pol (init h)
    (mvs (kAlloc false) mutexLayout 0 n)

/-- The trace of that run. -/
def trace (h : Handler (refInterface (kAlloc false) mutexLayout)) (n : Nat) (pol : TrapPolicy) :
    List (StepLabel (refInterface (kAlloc false) mutexLayout) ×
      Config (refInterface (kAlloc false) mutexLayout)) :=
  (refIExec (kAlloc false) mutexLayout).trace (availAll (kAlloc false) mutexLayout) pol (init h)
    (mvs (kAlloc false) mutexLayout 0 n)

end W8

/-- **Witness W8** (B1.2.8). A failed `alloc` whose failure handling is `trap`, inside an entered
`frame`, in a program with one context. Expected: the context traps; the trap triggers no frame
exit and no `terminate`; the terminal configuration is the same under both readings of the scope
of a trap. Obtained: the run of the reading `localStop` is a run of the reading `globalStop`, to
the same configuration; in it context 0 has trapped, its stack still holds the entered frame
(`[1, 0]`), the last step is the failure step, and there is no step under either reading. Twin:
`witness_w8_twin`. -/
theorem witness_w8 :
    Run (availAll (kAlloc false) mutexLayout) .localStop (W8.init .trap)
      (W8.trace .trap 5 .localStop) (W8.final .trap 5 .localStop) ∧
    Run (availAll (kAlloc false) mutexLayout) .globalStop (W8.init .trap)
      (W8.trace .trap 5 .localStop) (W8.final .trap 5 .localStop) ∧
    tags (W8.trace .trap 5 .localStop) =
      [(0, .op), (0, .ctl), (0, .op), (0, .ctl), (0, .fail)] ∧
    (W8.final .trap 5 .localStop).Trapped 0 ∧
    (W8.final .trap 5 .localStop).st.1.stk 0 = [1, 0] ∧
    ∀ pol, (W8.final .trap 5 .localStop).NoStep (availAll (kAlloc false) mutexLayout) pol := by
  have hrun : Run (availAll (kAlloc false) mutexLayout) .localStop (W8.init .trap)
      (W8.trace .trap 5 .localStop) (W8.final .trap 5 .localStop) :=
    IExec.run_of_ok _ _ (by decide)
  have htr : (W8.final .trap 5 .localStop).Trapped 0 := trapped_of_status (by decide)
  refine ⟨hrun, (run_no_create .globalStop (c₀ := 0) rfl hrun (by decide)).1, by decide, htr,
    by decide, fun pol => noStep_of_all fun c hc => ?_⟩
  have hk : (W8.final .trap 5 .localStop).threads.map (·.1) = [0] := by decide
  rw [hk] at hc
  cases List.mem_singleton.1 hc
  exact .inr (.inl htr)

/-- **Twin of W8** (B1.3.4). With the failure handling "continue", the failure step is followed by
the continuation, the exit of the frame, and the end of the context: the stack is back to
`[0]`. Fragment: both readings of the scope of a trap. -/
theorem witness_w8_twin (pol : TrapPolicy) :
    tags (W8.trace (.cont .skip) 7 pol) =
      [(0, .op), (0, .ctl), (0, .op), (0, .ctl), (0, .fail), (0, .ctl), (0, .op)] ∧
    (W8.final (.cont .skip) 7 pol).st.1.stk 0 = [0] ∧
    (W8.final (.cont .skip) 7 pol).Finished 0 :=
  ⟨by cases pol <;> decide, by cases pol <;> decide,
    finished_of_status (by cases pol <;> decide)⟩

/-- **B1.3.9, the four situations of a configuration without a step**: the last configuration of
`witness_w8`, under the reading `globalStop`, is both stopped by the policy and such that every
context is finished or trapped. The fourth situation of `noStep_cases` is therefore stated with
"not stopped by the policy": read without it, the four situations would not exclude one
another. -/
theorem witness_w8_overlap :
    TrapPolicy.globalStop.Halts (W8.final .trap 5 .localStop) ∧
    (W8.final .trap 5 .localStop).AllEnded := by
  have htr : (W8.final .trap 5 .localStop).Trapped 0 := trapped_of_status (by decide)
  obtain ⟨th, hth, hh⟩ := htr
  have hk : (W8.final .trap 5 .localStop).threads.map (·.1) = [0] := by decide
  refine ⟨⟨rfl, 0, th, hth, head_trapped_iff.1 hh⟩, fun c th' hth' => ?_⟩
  have hc := mem_keys_of_getT hth'
  rw [hk] at hc
  cases List.mem_singleton.1 hc
  rw [hth] at hth'
  cases hth'
  exact .inr hh

end Ern.ControlFlow
