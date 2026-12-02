import Ern.ControlFlow.WitnessBase

/-!
# Control flow: local soundness and atomic values (B1.1.9), with the witnesses W10

Exploratory test of the design text of the control flow specification, section B1.1.9: can local
soundness, "no reachable request is of class `reject`", be stated independently of the event
graph, when the values of atomic observations are arbitrary (C37, C39)? Two formulations are
defined here on pre-executions; a third, on executions, is not built.

* `SoundAll`: over all pre-executions, the observations being arbitrary.
* `SoundPriorWrite`: over the pre-executions where each value observed by a `readShared` is one
  that an earlier write step of the pre-execution (a concurrent `writeShared`, or a successful
  compare-and-exchange) wrote on the same leaf (`PriorWrite`). **This is an intermediate device.**
  It follows the order of the trace, which is not a memory order (C26); it is neither equivalent to
  the formulation on executions, where the observed values are those of the writes that the
  relations of the event graph designate (C31, C34), nor sufficient for the soundness of the
  concurrent model. For this test only, the value an operation writes is kept beside its step
  (`Prog.op`, `StepLabel.op`); `Label` does not carry it.

Three programs (W10):

* (a) writes `v`, reads `x`, and reads the leaf of index `x` of a buffer of two leaves only when
  `x < 2`: `SoundAll` holds for every `v` (`soundAll_a`; Spec 1 §4: a check before the operation);
* (b) the same without the test, with `v = 5`: `SoundAll` and `SoundPriorWrite` both fail
  (`witness_w10_b`): the out-of-bounds value is really written (Spec 1 §66);
* (c) creates a context, writes its identity, reads `x` and requests `join(x)`: `SoundAll` fails
  (`witness_w10_c`: an unknown identifier is `reject`, C8).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout}

/-! ## The two formulations on pre-executions (B1.1.9) -/

/-- The leaves an operation step writes with the value kept beside it: the region of a concurrent
`writeShared`, the leaf of a successful compare-and-exchange (C39). -/
def writesOf : StepLabel (refInterface ks L) → List (Nat × Nat)
  | .op _ (.writeShared _ region _ _) _ w => region.map fun l => (l, w)
  | .op _ (.cas _ l _ _) (.success _) w => [(l, w)]
  | _ => []

/-- The leaf and the value a `readShared` step observes (C37). -/
def readOf : StepLabel (refInterface ks L) → Option (Nat × Nat)
  | .op _ (.readShared _ l _) v _ => some (l, v)
  | _ => none

/-- `PriorWrite` from the earlier writes `ws`. -/
def PriorWriteFrom (ws : List (Nat × Nat)) :
    List (StepLabel (refInterface ks L) × Config (refInterface ks L)) → Prop
  | [] => True
  | (l, _) :: tr =>
    (match readOf l with
      | some lv => lv ∈ ws
      | none => True) ∧ PriorWriteFrom (writesOf l ++ ws) tr

/-- Each value observed by a `readShared` of the trace is one that an earlier write step of the
trace wrote on the same leaf. A device of this formalization for B1.1.9: it follows the order of
the trace, which is not a memory order (C26). -/
def PriorWrite (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) : Prop :=
  PriorWriteFrom [] tr

/-- Decidability of `PriorWriteFrom` on a trace (device for B1.1.9). -/
instance instDecidablePriorWriteFrom : (ws : List (Nat × Nat)) →
    (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) →
    Decidable (PriorWriteFrom ws tr)
  | _, [] => isTrue trivial
  | ws, (l, _) :: tr =>
    haveI := instDecidablePriorWriteFrom (writesOf l ++ ws) tr
    haveI : Decidable (match readOf l with
        | some lv => lv ∈ ws
        | none => True) := by
      cases readOf l <;> infer_instance
    inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of `PriorWrite` on a trace (device for B1.1.9). -/
instance (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) :
    Decidable (PriorWrite tr) := by unfold PriorWrite; infer_instance

/-- Local soundness over all pre-executions (B1.1.9): no pre-execution of the program, whatever
the values of its atomic observations, reaches a pending request of class `reject`. -/
def SoundAll (P : RealParams (refInterface ks L)) (pol : TrapPolicy) (statics : Statics)
    (p : Prog (refInterface ks L)) : Prop :=
  ∀ tr cfg, PreExec P pol statics p tr cfg → ∀ c, ¬ cfg.PendingReject c

/-- Local soundness over the pre-executions satisfying `PriorWrite` (B1.1.9; an intermediate
device, neither equivalent to the formulation on executions nor sufficient for the soundness of
the concurrent model). -/
def SoundPriorWrite (P : RealParams (refInterface ks L)) (pol : TrapPolicy) (statics : Statics)
    (p : Prog (refInterface ks L)) : Prop :=
  ∀ tr cfg, PreExec P pol statics p tr cfg → PriorWrite tr → ∀ c, ¬ cfg.PendingReject c

/-- `SoundAll` implies `SoundPriorWrite`: the second ranges over fewer pre-executions. -/
theorem SoundAll.priorWrite {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
    {statics : Statics} {p : Prog (refInterface ks L)} (h : SoundAll P pol statics p) :
    SoundPriorWrite P pol statics p :=
  fun tr cfg hp _ => h tr cfg hp

/-! ## The programs of W10 -/

namespace W10

/-- The contract: the leaf `u` (place 0) is `SharedMutable`, of discipline `Atomic(4, 4)`. -/
abbrev kA : KShared := testKS [0] (fun l => if l = 0 then some (.atomic 4 4) else none)
  (fun _ => none)

/-- Statics (Spec 1 §47): `u` (place 0, `Init`); the buffer (place 1) with two `Init` leaves
(places 2 and 3). Root authorities 0 (of `u`) and 1 (of the buffer), held by frame 0. -/
def statics : Statics :=
  [((none, none, 0), true), ((none, none, 0), false), ((some 1, none, 0), true),
    ((some 1, none, 0), true)]

/-- `writeShared(u, v)`: an atomic store on `u`; the written value is kept beside the step. -/
def write (v : Env → Nat) : Prog (refInterface kA mutexLayout) :=
  .op (fun _ => ⟨.writeShared 0 [0] (some .relaxed) .store, rfl⟩) v none .trap

/-- `x := readShared(u)`: the observed value is bound to the variable `x`. -/
def read (x : Nat) : Prog (refInterface kA mutexLayout) :=
  .op (fun _ => ⟨.readShared 0 0 .relaxed, rfl⟩) (fun _ => 0) (some x) .trap

/-- `read` of the leaf of index `x` of the buffer, `x` being the value of the variable 0. -/
def readBuf : Prog (refInterface kA mutexLayout) :=
  .op (fun env => ⟨.kernel (.read 1 [2 + env 0]), rfl⟩) (fun _ => 0) none .trap

/-- Program (a): `writeShared(u, v); x := readShared(u); if x < 2 then read(buffer[x])`. -/
def progA (v : Nat) : Prog (refInterface kA mutexLayout) :=
  .seq (write fun _ => v)
    (.seq (read 0) (.ite (fun env => decide (env 0 < 2)) readBuf .skip))

/-- Program (b): the same without the test. -/
def progB (v : Nat) : Prog (refInterface kA mutexLayout) :=
  .seq (write fun _ => v) (.seq (read 0) readBuf)

/-- Program (c): `d := spawn(skip); writeShared(u, d); x := readShared(u); join(x)`. -/
def progC : Prog (refInterface kA mutexLayout) :=
  .seq (sp kA mutexLayout [] [] .trap .skip (some 0))
    (.seq (write fun env => env 0)
      (.seq (read 1) (.op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap)))

/-- The configuration after a schedule of a program. -/
def final (p : Prog (refInterface kA mutexLayout))
    (ms : List (Move (refInterface kA mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kA mutexLayout) :=
  (refIExec kA mutexLayout).final (availAll kA mutexLayout) pol
    (refInit kA mutexLayout statics p) ms

/-- The trace of that run. -/
def trace (p : Prog (refInterface kA mutexLayout))
    (ms : List (Move (refInterface kA mutexLayout))) (pol : TrapPolicy) :
    List (StepLabel (refInterface kA mutexLayout) × Config (refInterface kA mutexLayout)) :=
  (refIExec kA mutexLayout).trace (availAll kA mutexLayout) pol
    (refInit kA mutexLayout statics p) ms

/-- Context 0 writes, reads the value `x`, and reaches its next request. -/
def schedB (x : Nat) : List (Move (refInterface kA mutexLayout)) :=
  mvs kA mutexLayout 0 4 ++ [mv kA mutexLayout 0 x] ++ mvs kA mutexLayout 0 1

/-- Context 0 creates context 1, writes its identity, reads the value `x`, and reaches its
`join`. -/
def schedC (x : Nat) : List (Move (refInterface kA mutexLayout)) :=
  mvs kA mutexLayout 0 7 ++ [mv kA mutexLayout 0 x] ++ mvs kA mutexLayout 0 1

end W10

/-- **Witness W10 (b)** (Spec 1 §66; B1.1.9). Program (b) with `v = 5`, the read observing the
written value 5. Expected: `SoundAll` and `SoundPriorWrite` both fail: the value is really written
by an earlier step on the same leaf, and the leaf of index 5 of the buffer does not exist, so the
`read` is `reject` (Spec 1 §66.1). Obtained: a pre-execution satisfying `PriorWrite` that reaches a
pending request of class `reject`. Twin: `soundAll_a`. Fragment: both readings of the scope of a
trap. -/
theorem witness_w10_b (pol : TrapPolicy) :
    PriorWrite (W10.trace (W10.progB 5) (W10.schedB 5) pol) ∧
    (W10.final (W10.progB 5) (W10.schedB 5) pol).PendingReject 0 ∧
    ¬ SoundPriorWrite (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) ∧
    ¬ SoundAll (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) := by
  have hpw : PriorWrite (W10.trace (W10.progB 5) (W10.schedB 5) pol) := by cases pol <;> decide
  have hf : (W10.final (W10.progB 5) (W10.schedB 5) pol).front? 0 =
      some (.kernel (.read 1 [7])) := by cases pol <;> decide
  have hrej : opStepC W10.kA.toK (.read 1 [7]) 0
      (W10.final (W10.progB 5) (W10.schedB 5) pol).st.1 .reject := by
    cases pol <;> exact ⟨.reject, .reject (by decide), rfl⟩
  have hpr := pendingReject_of hf fun _ => hrej
  have hrun : PreExec (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5)
      (W10.trace (W10.progB 5) (W10.schedB 5) pol) (W10.final (W10.progB 5) (W10.schedB 5) pol) :=
    preExec_of_ok (by cases pol <;> decide)
  exact ⟨hpw, hpr, fun h => h _ _ hrun hpw 0 hpr, fun h => h _ _ hrun 0 hpr⟩

/-- **Witness W10 (c), negative part** (C8; B1.1.9). Program (c), the read observing the value 9,
which no step wrote. Expected: `SoundAll` fails: `join(9)` targets an identifier unknown to the
execution, `reject` (C8); the pre-execution is outside the domain of `SoundPriorWrite`. Obtained: a
pre-execution that reaches a pending request of class `reject` and does not satisfy `PriorWrite`.
With the written value observed instead, the `join` is not `reject` (second part). Fragment: both
readings of the scope of a trap. -/
theorem witness_w10_c (pol : TrapPolicy) :
    (W10.final W10.progC (W10.schedC 9) pol).PendingReject 0 ∧
    ¬ PriorWrite (W10.trace W10.progC (W10.schedC 9) pol) ∧
    ¬ SoundAll (availAll W10.kA mutexLayout) pol W10.statics W10.progC ∧
    PriorWrite (W10.trace W10.progC (W10.schedC 1) pol) ∧
    (W10.final W10.progC (W10.schedC 1) pol).LegalWait 0 := by
  have hf : (W10.final W10.progC (W10.schedC 9) pol).front? 0 = some (.join 9) := by
    cases pol <;> decide
  have hpr : (W10.final W10.progC (W10.schedC 9) pol).PendingReject 0 :=
    pendingReject_of hf fun _ => by
      show JoinReject _ 0 9
      unfold JoinReject
      cases pol <;> decide
  have hrun : PreExec (availAll W10.kA mutexLayout) pol W10.statics W10.progC
      (W10.trace W10.progC (W10.schedC 9) pol) (W10.final W10.progC (W10.schedC 9) pol) :=
    preExec_of_ok (by cases pol <;> decide)
  have hf1 : (W10.final W10.progC (W10.schedC 1) pol).front? 0 = some (.join 1) := by
    cases pol <;> decide
  exact ⟨hpr, by cases pol <;> decide, fun h => h _ _ hrun 0 hpr, by cases pol <;> decide,
    legalWait_of hf1 (by show JoinNotEnabled _ 0 1; unfold JoinNotEnabled; cases pol <;> decide)⟩

/-! ## Program (c) under `SoundPriorWrite`: bounded evidence, not a proof -/

namespace W10

/-- The moves of the creator between its `spawn` and its `join`, the read observing the written
value 1. -/
def afterSpawn : List (Move (refInterface kA mutexLayout)) :=
  List.replicate 7 (mv kA mutexLayout 0 1)

/-- The schedule where the two moves of the created context (its body, then `terminate`) come
after `i` and `j` of those moves of the creator. -/
def interleaving (i j : Nat) : List (Move (refInterface kA mutexLayout)) :=
  mvs kA mutexLayout 0 2 ++ afterSpawn.take i ++ [mv kA mutexLayout 1] ++
    (afterSpawn.drop i).take (j - i) ++ [mv kA mutexLayout 1] ++ afterSpawn.drop j ++
    [mv kA mutexLayout 0 1]

/-- The 36 complete interleavings of program (c) in which the read observes the written value. -/
def interleavings : List (List (Move (refInterface kA mutexLayout))) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter fun j => decide (i ≤ j)).map fun j => interleaving i j

/-- One interleaving is a run satisfying `PriorWrite` in which every scheduled request is taken and
both contexts finish. -/
def interleavingOK (pol : TrapPolicy) (ms : List (Move (refInterface kA mutexLayout))) : Bool :=
  (refIExec kA mutexLayout).ok (availAll kA mutexLayout) pol (refInit kA mutexLayout statics progC)
      ms &&
    decide (PriorWrite (trace progC ms pol)) &&
    decide ((final progC ms pol).status? 0 = some .finished) &&
    decide ((final progC ms pol).status? 1 = some .finished)

end W10

/-- **Program (c) under `SoundPriorWrite`: bounded evidence** (B1.1.9; C7, C8). The statement
`SoundPriorWrite` for program (c) is not proved. What is checked: each of the 36 complete
interleavings of program (c) in which the read observes the written value is a pre-execution
satisfying `PriorWrite`, in which every request is taken when its context is scheduled, the `join`
included, and both contexts finish. That these interleavings and their prefixes are all the
pre-executions of the domain is not established. Fragment: both readings of the scope of a
trap. -/
theorem evidence_w10_c (pol : TrapPolicy) :
    W10.interleavings.length = 36 ∧
    W10.interleavings.all (W10.interleavingOK pol) = true := by
  cases pol <;> exact ⟨by decide, by decide⟩

/-! ## Program (a) under `SoundAll` -/

/-- The steps of a configuration with one control state (B1.3.8). -/
theorem kstep_single {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I}
    {l : StepLabel I} {c₀ : Nat} {th : Thread I} (hk : cfg.threads = [(c₀, th)])
    (h : KStep P cfg l cfg') :
    (th.head = .ctl ∧ cfg' = ⟨cfg.st, [(c₀, th.ctlStep)]⟩) ∨
    (∃ r hd, ∃ o : I.Obs r, ∃ st', th.head = .req r hd ∧ I.step r c₀ o cfg.st st' ∧
      cfg' = ⟨st', (th.child.map fun u => (I.newCtx cfg.st, u)).toList ++
        [(c₀, th.okStep (I.obsVal r o) (I.newCtx cfg.st))]⟩) ∨
    (∃ r hd, ∃ o : I.Obs r, th.head = .req r (some hd) ∧ P.Fail r c₀ o cfg.st ∧
      cfg' = ⟨cfg.st, [(c₀, th.failStep hd)]⟩) := by
  have hget : ∀ {c : Nat} {th' : Thread I}, cfg.thr c = some th' → c = c₀ ∧ th' = th := by
    intro c th' h
    unfold Config.thr at h
    rw [hk] at h
    by_cases hc : c₀ = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hc.symm, h.symm⟩
    · simp [getT, hc] at h
  have hset : ∀ t : Thread I, setT c₀ t cfg.threads = [(c₀, t)] := by
    intro t; rw [hk]; simp [setT]
  cases h with
  | ctl hth hh e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    exact .inl ⟨hh, by rw [e]; unfold Config.setThr; rw [hset]⟩
  | op hth hh hs _ _ e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    exact .inr (.inl ⟨_, _, _, _, hh, hs, by rw [e]; unfold Config.afterOk; rw [hset]⟩)
  | fail hth hh hf e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    exact .inr (.inr ⟨_, _, _, hh, hf, by rw [e]; unfold Config.setThr; rw [hset]⟩)

/-- B1.3.4, B1.3.5: an ordinary request other than `alloc` and `issue` is never of class `fail`
in the control layer of the reference instance. -/
theorem plain_no_fail {P : RealParams (refInterface ks L)} {r : RefReq} {c : Nat}
    {o : RefObs r} {st : RefState} (hk : refKind r = .plain)
    (hna : ∀ pr ow ls, r ≠ .kernel (.alloc pr ow ls))
    (hni : ∀ i region dst, r ≠ .issue i region dst) :
    ¬ P.Fail r c o st := by
  intro hf
  rcases P.fail_origin hf with h | ⟨-, h | h⟩
  · rcases (refFail_iff (ks := ks)).1 h with ⟨pr, ow, ls, e, -⟩ | ⟨i, region, dst, e, -⟩
    · exact hna pr ow ls e
    · exact hni i region dst e
  · rw [show (refInterface ks L).kind r = refKind r from rfl, hk] at h; cases h
  · rw [show (refInterface ks L).kind r = refKind r from rfl, hk] at h; cases h

namespace W10

/-- The guarded read of program (a). -/
def guardA : Prog (refInterface kA mutexLayout) :=
  .ite (fun env => decide (env 0 < 2)) readBuf .skip

/-- The environment after the read of `x`. -/
def envA (x : Nat) : Env := Env.empty.bind (some 0) x

/-- The control states of program (a), in order; from `a2` on they do not depend on `v`. -/
def a0 (v : Nat) : Thread (refInterface kA mutexLayout) := ⟨.run (progA v), [], Env.empty, false⟩
/-- In front of `writeShared(u, v)`. -/
def a1 (v : Nat) : Thread (refInterface kA mutexLayout) :=
  ⟨.run (write fun _ => v), [.seq (.seq (read 0) guardA)], Env.empty, false⟩
/-- After the write. -/
def a2 : Thread (refInterface kA mutexLayout) :=
  ⟨.ret, [.seq (.seq (read 0) guardA)], Env.empty, false⟩
/-- Before the read. -/
def a3 : Thread (refInterface kA mutexLayout) := ⟨.run (.seq (read 0) guardA), [], Env.empty, false⟩
/-- In front of `readShared(u)`. -/
def a4 : Thread (refInterface kA mutexLayout) := ⟨.run (read 0), [.seq guardA], Env.empty, false⟩
/-- After the read of `x`. -/
def a5 (x : Nat) : Thread (refInterface kA mutexLayout) := ⟨.ret, [.seq guardA], envA x, false⟩
/-- In front of the test. -/
def a6 (x : Nat) : Thread (refInterface kA mutexLayout) := ⟨.run guardA, [], envA x, false⟩
/-- After the test: in front of the read of the buffer when `x < 2`. -/
def a7 (x : Nat) : Thread (refInterface kA mutexLayout) :=
  ⟨.run (if x < 2 then readBuf else .skip), [], envA x, false⟩
/-- At the end. -/
def a8 (x : Nat) : Thread (refInterface kA mutexLayout) := ⟨.ret, [], envA x, false⟩

/-- The initial state (Spec 1 §47). -/
def st0 : RefState := (SC.ofS3 (S3.init statics), [], [])
/-- The state after the write (O11 effect, Spec 1 §68). -/
def st1 : RefState := (writeSharedCEff st0.1 0 [0], [], [])

/-- The control states and states of the pre-executions of program (a). -/
inductive StageA (v : Nat) : Thread (refInterface kA mutexLayout) → RefState → Prop where
  | s0 : StageA v (a0 v) st0
  | s1 : StageA v (a1 v) st0
  | s2 : StageA v a2 st1
  | s3 : StageA v a3 st1
  | s4 : StageA v a4 st1
  | s5 (x : Nat) : StageA v (a5 x) st1
  | s6 (x : Nat) : StageA v (a6 x) st1
  | s7 (x : Nat) : StageA v (a7 x) st1
  | s8 (x : Nat) (st : RefState) : StageA v (a8 x) st

/-- The control step of the test of program (a) (B1.2.2): the branch on `x < 2`. -/
theorem a6_ctl (x : Nat) : (a6 x).ctlStep = a7 x := by
  by_cases hx : x < 2 <;> simp [a6, a7, guardA, Thread.ctlStep, envA, Env.bind, Env.set, hx]

/-- After the test of program (a) with `x < 2`: in front of the read of the buffer. -/
theorem a7_lt {x : Nat} (hx : x < 2) :
    a7 x = ⟨.run readBuf, [], envA x, false⟩ := by simp [a7, hx]

/-- After the test of program (a) with `x ≥ 2`: the buffer is not read. -/
theorem a7_ge {x : Nat} (hx : ¬ x < 2) :
    a7 x = ⟨.run .skip, [], envA x, false⟩ := by simp [a7, hx]

/-- The write of program (a) is a step from the initial state to `st1` (Spec 1 §68; C39). -/
theorem write_step : LStep kA mutexLayout (.writeShared 0 0 [0] (some .relaxed) .store) st0 st1 :=
  .writeShared (.ok (by decide))

/-- Every kernel step of program (a) leads from a stage to a stage. -/
theorem stageA_step {v : Nat} {P : RealParams (refInterface kA mutexLayout)}
    {cfg' : Config (refInterface kA mutexLayout)} {l : StepLabel (refInterface kA mutexLayout)}
    {th : Thread (refInterface kA mutexLayout)} {st : RefState} (hs : StageA v th st)
    (h : KStep P ⟨st, [(0, th)]⟩ l cfg') :
    ∃ th' st', cfg' = ⟨st', [(0, th')]⟩ ∧ StageA v th' st' := by
  rcases kstep_single rfl h with ⟨hh, e⟩ | ⟨r, hd, o, st', hh, hstep, e⟩ | ⟨r, hd, o, hh, hf, e⟩
  · cases hs with
    | s0 => exact ⟨_, _, e, .s1⟩
    | s1 => cases hh
    | s2 => exact ⟨_, _, e, .s3⟩
    | s3 => exact ⟨_, _, e, .s4⟩
    | s4 => cases hh
    | s5 x => exact ⟨_, _, e, .s6 x⟩
    | s6 x => exact ⟨_, _, e.trans (by rw [a6_ctl]), .s7 x⟩
    | s7 x =>
      by_cases hx : x < 2
      · rw [a7_lt hx] at hh; cases hh
      · rw [a7_ge hx] at e
        exact ⟨_, _, e, .s8 x _⟩
    | s8 x st => cases hh
  · cases hs with
    | s0 => cases hh
    | s1 =>
      cases hh
      have := lstep_det (show LStep kA mutexLayout _ st0 st' from hstep) write_step
      subst this
      exact ⟨_, _, e, .s2⟩
    | s2 => cases hh
    | s3 => cases hh
    | s4 =>
      cases hh
      have hst : st' = st1 := by
        have h' : LStep kA mutexLayout (.readShared 0 0 0 .relaxed o) st1 st' := hstep
        cases h' with
        | readShared _ => rfl
      subst hst
      exact ⟨_, _, e, .s5 o⟩
    | s5 x => cases hh
    | s6 x => cases hh
    | s7 x =>
      by_cases hx : x < 2
      · rw [a7_lt hx] at e
        exact ⟨_, _, e, .s8 x _⟩
      · rw [a7_ge hx] at hh; cases hh
    | s8 x st => cases hh
  · exfalso
    cases hs with
    | s0 => cases hh
    | s1 => cases hh; exact plain_no_fail rfl (by simp) (by simp) hf
    | s2 => cases hh
    | s3 => cases hh
    | s4 => cases hh; exact plain_no_fail rfl (by simp) (by simp) hf
    | s5 x => cases hh
    | s6 x => cases hh
    | s7 x =>
      by_cases hx : x < 2
      · rw [a7_lt hx] at hh; cases hh; exact plain_no_fail rfl (by simp) (by simp) hf
      · rw [a7_ge hx] at hh; cases hh
    | s8 x st => cases hh

/-- No stage of program (a) is in front of a request of class `reject`: the write and the read of
`u` are legal, and the buffer is read only at an index below 2 (Spec 1 §4, §66). -/
theorem stageA_no_reject {v : Nat} {th : Thread (refInterface kA mutexLayout)} {st : RefState}
    (hs : StageA v th st) (c : Nat) :
    ¬ (⟨st, [(0, th)]⟩ : Config (refInterface kA mutexLayout)).PendingReject c := by
  rintro ⟨r, ⟨th', hd, hth, hh⟩, hr⟩
  have hth' : getT c [((0 : Nat), th)] = some th' := hth
  have hc : c = 0 ∧ th' = th := by
    by_cases hc : 0 = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at hth'
      exact ⟨hc.symm, hth'.symm⟩
    · simp [getT, hc] at hth'
  obtain ⟨rfl, rfl⟩ := hc
  cases hs with
  | s0 => cases hh
  | s1 =>
    cases hh
    have h := hr ()
    exact Guarded.reject_iff.1 h
      (by decide : WriteSharedCPre kA st0.1 0 0 [0] (some .relaxed) .store)
  | s2 => cases hh
  | s3 => cases hh
  | s4 =>
    cases hh
    have h := hr (0 : Nat)
    exact Guarded.reject_iff.1 h (by decide)
  | s5 x => cases hh
  | s6 x => cases hh
  | s7 x =>
    by_cases hx : x < 2
    · rw [a7_lt hx] at hh
      cases hh
      have h : opStepC kA.toK (.read 1 [2 + envA x 0]) 0 st1.1 .reject := hr ()
      have hx' : envA x 0 = x := by simp [envA, Env.bind, Env.set]
      rw [hx'] at h
      obtain ⟨hok, hrej, -⟩ := viewStep_iff (R := (KernelOp.read 1 [2 + x]).Step kA.toK) (c := 0)
        (s := st1.1)
      have hnp := Guarded.reject_iff.1 (hrej.1 h)
      match x, hx with
      | 0, _ => exact hnp (by decide)
      | 1, _ => exact hnp (by decide)
    · rw [a7_ge hx] at hh; cases hh
  | s8 x st => cases hh

end W10

/-- **Program (a) under `SoundAll`** (B1.1.9; Spec 1 §4, §66). For every written value `v`, no
pre-execution of program (a), whatever the value its `readShared` observes, reaches a pending
request of class `reject`: the test `x < 2` on the observed natural number is a complete bounds
check before the read of the buffer. The statement needs no event graph. Fragment: program (a) on
the reference instance, every realization parameters, both readings of the scope of a trap. -/
theorem soundAll_a (v : Nat) (P : RealParams (refInterface W10.kA mutexLayout)) (pol : TrapPolicy) :
    SoundAll P pol W10.statics (W10.progA v) := by
  intro tr cfg h
  have key : ∀ {cfg₀ cfg : Config (refInterface W10.kA mutexLayout)}
      {tr : List (StepLabel (refInterface W10.kA mutexLayout) ×
        Config (refInterface W10.kA mutexLayout))},
      Run P pol cfg₀ tr cfg → ∀ th st, cfg₀ = ⟨st, [(0, th)]⟩ → W10.StageA v th st →
        ∃ th' st', cfg = ⟨st', [(0, th')]⟩ ∧ W10.StageA v th' st' := by
    intro cfg₀ cfg tr h
    induction h with
    | nil => exact fun th st e hs => ⟨th, st, e, hs⟩
    | cons hstep _ ih =>
      intro th st e hs
      subst e
      obtain ⟨th', st', e', hs'⟩ := W10.stageA_step hs hstep.2
      exact ih th' st' e' hs'
  obtain ⟨th', st', e, hs⟩ := key h _ _ rfl .s0
  subst e
  exact W10.stageA_no_reject hs

end Ern.ControlFlow
