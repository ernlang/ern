import Ern.ControlFlow.WitnessBase
import Ern.ConcurrencyModel.WitnessFrames

/-!
# Control flow witness W9: a scoped parallel loop with a trap (B1.2.8, B1.3.9; C7, C8)

A parent context, two created contexts working on two disjoint leaves of a buffer of the parent,
the `join` of both, then a use of the buffer by the parent. One created context traps. The witness
shows what each reading of the scope of a trap gives; it retains neither.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

namespace W9

/-- Statics (Spec 1 §47): the buffer (place 0) with two `Init` leaves (places 1 and 2); its root
authority 0 is held by frame 0. -/
def statics : Statics :=
  [((none, none, 0), false), ((some 0, none, 0), true), ((some 0, none, 0), true)]

/-- The first created context writes its leaf through the authority it received. -/
def body₁ : Prog (refInterface kFrames mutexLayout) :=
  rq kFrames mutexLayout (.kernel (.write 1 [1]))

/-- The second created context enters and exits a `frame`, whose failure handling is `trap`, then
writes its leaf. -/
def body₂ : Prog (refInterface kFrames mutexLayout) :=
  .seq (fr kFrames mutexLayout [] [] .trap .skip) (rq kFrames mutexLayout (.kernel (.write 2 [2])))

/-- The parent: one `Modify` authority by leaf (O1), one created context by leaf (C4), the `join`
of both (C8), then a write of the whole buffer through its root authority (O10). -/
def prog : Prog (refInterface kFrames mutexLayout) :=
  seqs kFrames mutexLayout [rq kFrames mutexLayout (.kernel (.derive 0 [1] .modify)),
    rq kFrames mutexLayout (.kernel (.derive 0 [2] .modify)),
    sp kFrames mutexLayout [1] [] .trap body₁ (some 0),
    sp kFrames mutexLayout [2] [] .trap body₂ (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    rq kFrames mutexLayout (.kernel (.write 0 [1, 2]))]

/-- The realization of a frame entry is unavailable for context 2 only (B1.3.5). -/
abbrev P₂ : RealParams (refInterface kFrames mutexLayout) :=
  availFor kFrames mutexLayout fun c => c != 2

/-- The initial configuration. -/
def init : Config (refInterface kFrames mutexLayout) :=
  refInit kFrames mutexLayout statics prog

/-- The parent creates both contexts and reaches its first `join`. -/
def toJoin : List (Move (refInterface kFrames mutexLayout)) := mvs kFrames mutexLayout 0 13

/-- Context 2 reaches its frame entry, whose realization fails: it traps. -/
def trap₂ : List (Move (refInterface kFrames mutexLayout)) := mvs kFrames mutexLayout 2 2

/-- Context 1 writes and terminates (C7); the parent takes its first `join` and reaches the
second. -/
def others : List (Move (refInterface kFrames mutexLayout)) :=
  mvs kFrames mutexLayout 1 2 ++ mvs kFrames mutexLayout 0 3

/-- The configuration after a schedule, context 2 failing its frame entry. -/
def final (ms : List (Move (refInterface kFrames mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final P₂ pol init ms

/-- The schedule of the twin: no realization fails; both created contexts terminate, the parent
takes both `join`s and writes the buffer. -/
def twinSched : List (Move (refInterface kFrames mutexLayout)) :=
  toJoin ++ mvs kFrames mutexLayout 1 2 ++ mvs kFrames mutexLayout 2 7 ++
    mvs kFrames mutexLayout 0 6

/-- The last configuration of the twin. -/
def twinFinal (pol : TrapPolicy) : Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final (availAll kFrames mutexLayout) pol init twinSched

end W9

/-- **Witness W9, reading `localStop`** (B1.2.8, B1.3.9; C7, C8). Context 2 traps; the others go
on: context 1 terminates, the parent takes its first `join` and requests the second. Expected: the
trapped context stays live in `S_C` (a trap is not a `terminate`, C7), so the `join` that targets
it is never enabled (C8): the parent waits legally and the last configuration is a deadlock, not a
stop by the policy. Obtained: the schedule is a run; in its last configuration the parent waits
legally, context 1 has finished, context 2 has trapped and is live, the root authority of the
buffer has no effective mode on the leaf of context 2 (its `Modify` authority stays active: no
cleanup, B1.2.8; Spec 1 §43), and the configuration is a `Deadlock` not stopped by the policy. This statement needs the reading `localStop`. Twin:
`witness_w9_twin`. -/
theorem witness_w9_local :
    (refIExec kFrames mutexLayout).ok W9.P₂ .localStop W9.init
      (W9.toJoin ++ W9.trap₂ ++ W9.others) = true ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).LegalWait 0 ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Finished 1 ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Trapped 2 ∧
    lifeOf (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).st.1 2 = some .live ∧
    effective (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).st.1.flat 0 2 = none ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Deadlock W9.P₂ .localStop ∧
    ¬ TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop) := by
  have hf : (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).front? 0 =
      some (.join 2) := by decide
  have hw : (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).LegalWait 0 :=
    legalWait_of hf (by show JoinNotEnabled _ 0 2; unfold JoinNotEnabled; decide)
  have h1 : (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Finished 1 :=
    finished_of_status (by decide)
  have h2 : (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Trapped 2 :=
    trapped_of_status (by decide)
  have hk : (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).threads.map (·.1) =
      [2, 1, 0] := by decide
  have hall : ∀ c ∈ (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).threads.map (·.1),
      (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Finished c ∨
      (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Trapped c ∨
      (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).PendingReject c ∨
      (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).LegalWait c := by
    intro c hc
    rw [hk] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .inr (.inl h2)
    · exact .inl h1
    · exact .inr (.inr (.inr hw))
  refine ⟨by decide, hw, h1, h2, by decide, by decide, ⟨noStep_of_all hall, not_halts_localStop _,
    fun c hpr => ?_, 0, hw⟩, not_halts_localStop _⟩
  obtain ⟨r, ⟨th, hd, hth, hh⟩, -⟩ := id hpr
  have hc := mem_keys_of_getT hth
  rw [hk] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact (ended_not_blocked (.inr h2)).1 hpr
  · exact (ended_not_blocked (.inl h1)).1 hpr
  · exact legalWait_not_pendingReject (refInterface_regular _ _) hw hpr

/-- **The four situations on W9** (B1.2.5, B1.3.9). The last configuration of `witness_w9_local`
satisfies the hypotheses of `noStep_cases` together: the reference instance satisfies
`OpInterface.Regular`, the program satisfies the second form rule, the realization parameters are
decidable, and the configuration has no step. Of the four situations it is in the third,
`Deadlock`, and in none of the three others. -/
theorem witness_w9_situations :
    W9.prog.wf [] = true ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Scoped ∧
    ExactlyOne4
      (TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop))
      (¬ TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop) ∧
        ∃ c, (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).PendingReject c)
      ((W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Deadlock W9.P₂ .localStop)
      (¬ TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop) ∧
        (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).AllEnded) ∧
    ¬ (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).AllEnded := by
  have hsc : (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Scoped :=
    run_scoped (IExec.run_of_ok _ _ (by decide)) (init_scoped (by decide))
  have hd := witness_w9_local.2.2.2.2.2.2.1
  have hex := noStep_cases (refInterface_regular kFrames mutexLayout) hsc hd.1
  refine ⟨by decide, hsc, hex, ?_⟩
  rcases hex with ⟨-, -, hnd, -⟩ | ⟨-, -, hnd, -⟩ | ⟨-, -, -, hna⟩ | ⟨-, -, hnd, -⟩
  · exact absurd hd hnd
  · exact absurd hd hnd
  · exact fun ha => hna ⟨not_halts_localStop _, ha⟩
  · exact absurd hd hnd

/-- **Witness W9, reading `globalStop`** (B1.2.8, B1.3.9). The same program; context 2 traps while
context 1 has not yet run and the parent waits for it. Expected: a stop by the policy; no step
after the trap; this is not a deadlock. Obtained: the schedule to the trap is a run; its last
configuration is stopped by the policy, has no step, and is not a `Deadlock`, although the parent
waits legally and context 1 is in front of a request. This statement needs the reading
`globalStop`. Under `localStop` the same schedule continues (`witness_w9_local`). -/
theorem witness_w9_global :
    (refIExec kFrames mutexLayout).ok W9.P₂ .globalStop W9.init (W9.toJoin ++ W9.trap₂) = true ∧
    TrapPolicy.globalStop.Halts (W9.final (W9.toJoin ++ W9.trap₂) .globalStop) ∧
    (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).NoStep W9.P₂ .globalStop ∧
    ¬ (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).Deadlock W9.P₂ .globalStop ∧
    (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).LegalWait 0 ∧
    (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).front? 1 = some (.kernel (.write 1 [1])) := by
  have ht : (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).Trapped 2 :=
    trapped_of_status (by decide)
  have hst : (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).SomeTrapped := by
    obtain ⟨th, hth, hh⟩ := ht
    exact ⟨2, th, hth, head_trapped_iff.1 hh⟩
  have hf : (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).front? 0 = some (.join 1) := by decide
  exact ⟨by decide, ⟨rfl, hst⟩, fun _ _ => globalStop_no_step hst, fun hd => hd.2.1 ⟨rfl, hst⟩,
    legalWait_of hf (by show JoinNotEnabled _ 0 1; unfold JoinNotEnabled; decide), by decide⟩

/-- **Twin of W9** (C7, C8; Spec 1 §67). No realization fails: both created contexts terminate
(C7), both `join`s take their operation step (C8), and the parent writes the buffer through its
root authority, whose effective `Modify` right is back (Spec 1 §43, §73). Obtained: the schedule is
a run and every context has finished. Fragment: both readings of the scope of a trap. -/
theorem witness_w9_twin (pol : TrapPolicy) :
    (refIExec kFrames mutexLayout).ok (availAll kFrames mutexLayout) pol W9.init W9.twinSched =
      true ∧
    (W9.twinFinal pol).status? 0 = some .finished ∧ (W9.twinFinal pol).status? 1 = some .finished ∧
    (W9.twinFinal pol).status? 2 = some .finished ∧ (W9.twinFinal pol).st.1.I 1 = .init ∧
    lifeOf (W9.twinFinal pol).st.1 1 = some .done ∧
    lifeOf (W9.twinFinal pol).st.1 2 = some .done := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases pol <;> decide

end Ern.ControlFlow
