import Ern.ControlFlow.Behavior

/-!
# Control flow: two interfaces outside the conditions that some statements need

Two operation interfaces (B1.1.5) on which a statement of the control layer fails when a condition
is dropped. They are not models of a machine: their requests are their own kinds, their state is
trivial. They show that the conditions are needed, not that an interface of interest violates
them; the reference instance satisfies both (`refInterface_regular`, `kstep_other_ref`).

* `exitFails`: the frame-exit request is of class `fail`. A context in front of the exit of an
  entered `frame` has no step and none of the statuses of `noStepOf_iff`, and its configuration is
  in none of the four situations of `noStep_cases`: both need `OpInterface.Regular`.
* `staleIdentity`: the interface gives a created context the identity 0, whatever contexts exist.
  A creation by context 1 replaces the control state of context 0: `kstep_other` needs its
  premise on the identity of a created context (C4: fresh identities).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

/-! ## A frame exit of class `fail` (B1.2.5, B1.3.9) -/

/-- An interface without any successful step, whose frame-exit request is of class `fail` and
whose other requests are of class `reject`. -/
def exitFails : OpInterface where
  State := Unit
  Req := ReqKind
  Obs _ := Unit
  step _ _ _ _ _ := False
  fail r _ _ _ := r = .exit
  reject r _ _ _ := r ≠ .exit
  notEnabled _ _ _ _ := False
  kind := id
  exitReq := .exit
  finishReq := .finish
  newCtx _ := 0
  obsVal _ _ := 0
  classes r _ _ _ := by
    by_cases h : r = .exit
    · exact .inr (.inl ⟨fun ⟨_, hf⟩ => hf, h, fun hn => hn h, id⟩)
    · exact .inr (.inr (.inl ⟨fun ⟨_, hf⟩ => hf, h, h, id⟩))
  exit_kind := rfl
  finish_kind := rfl

/-- Realization parameters without any fallible request. -/
def noRealFail (I : OpInterface) : RealParams I where
  fallible _ := False
  avail _ _ _ := True
  fallible_kind _ h := h.elim

/-- Decidability of the fallible requests of `noRealFail` (B1.3.5). -/
instance (I : OpInterface) : DecidablePred (noRealFail I).fallible :=
  fun _ => inferInstanceAs (Decidable False)

/-- Decidability of the availability of `noRealFail` (B1.3.5). -/
instance (I : OpInterface) : ∀ r c st, Decidable ((noRealFail I).avail r c st) :=
  fun _ _ _ => inferInstanceAs (Decidable True)

/-- Context 0 has completed the body of an entered `frame`: it is in front of the exit request. -/
def exitFailsCfg : Config exitFails :=
  ⟨(), [(0, ⟨.ret, [.frame], Env.empty, false⟩)]⟩

/-- **B1.2.5, B1.3.9 without `OpInterface.Regular`**: on `exitFails`, the configuration
`exitFailsCfg` satisfies the second form rule and has no step under either reading of the scope
of a trap, yet its context is not finished, not trapped, not in front of a request of class
`reject`, not waiting legally, and the configuration is not stopped by the policy; it is in none
of the four situations of `noStep_cases`. The interface does not satisfy `Regular`: its frame
exit is of class `fail`, and no construct has a failure handling for it. -/
theorem exitFails_counterexample (pol : TrapPolicy) :
    exitFailsCfg.Scoped ∧ exitFailsCfg.NoStep (noRealFail exitFails) pol ∧
    ¬ exitFailsCfg.Finished 0 ∧ ¬ exitFailsCfg.Trapped 0 ∧ ¬ exitFailsCfg.PendingReject 0 ∧
    ¬ exitFailsCfg.LegalWait 0 ∧ ¬ pol.Halts exitFailsCfg ∧
    ¬ exitFailsCfg.Deadlock (noRealFail exitFails) pol ∧ ¬ exitFailsCfg.AllEnded ∧
    ¬ exitFails.Regular := by
  have hget : ∀ {c : Nat} {th : Thread exitFails}, exitFailsCfg.thr c = some th →
      c = 0 ∧ th = ⟨.ret, [.frame], Env.empty, false⟩ := by
    intro c th h
    have h' : getT c [((0 : Nat), (⟨.ret, [.frame], Env.empty, false⟩ : Thread exitFails))] =
        some th := h
    by_cases hc : 0 = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at h'
      exact ⟨hc.symm, h'.symm⟩
    · simp [getT, hc] at h'
  have hfront : ∀ {c : Nat} {r : ReqKind}, exitFailsCfg.Fronts c r → c = 0 ∧ r = .exit := by
    rintro c r ⟨th, hd, hth, hh⟩
    obtain ⟨rfl, rfl⟩ := hget hth
    cases hh
    exact ⟨rfl, rfl⟩
  have hnofin : ¬ exitFailsCfg.Finished 0 := by
    rintro ⟨th, hth, hh⟩
    obtain ⟨-, rfl⟩ := hget hth
    cases hh
  have hnotrap : ¬ exitFailsCfg.Trapped 0 := by
    rintro ⟨th, hth, hh⟩
    obtain ⟨-, rfl⟩ := hget hth
    cases hh
  have hnorej : ∀ c, ¬ exitFailsCfg.PendingReject c := by
    rintro c ⟨r, hf, hr⟩
    obtain ⟨-, rfl⟩ := hfront hf
    exact hr () rfl
  have hnowait : ∀ c, ¬ exitFailsCfg.LegalWait c := by
    rintro c ⟨r, hf, hn⟩
    exact hn ()
  have hnohalt : ¬ pol.Halts exitFailsCfg := by
    rintro ⟨-, c, th, hth, ht⟩
    obtain ⟨-, rfl⟩ := hget hth
    cases ht
  refine ⟨fun c th hth => ?_, fun l cfg' hs => ?_, hnofin, hnotrap, hnorej 0, hnowait 0, hnohalt,
    fun hd => ?_, fun ha => ?_, fun hreg => hreg.exit_noFail 0 () () rfl⟩
  · obtain ⟨-, rfl⟩ := hget hth
    rfl
  · obtain ⟨th, hth⟩ := hs.2.thr
    obtain ⟨-, rfl⟩ := hget hth
    rcases hs.2.head hth with ⟨e, -⟩ | ⟨_, _, _, _, -, -, ⟨⟨_, hf⟩, -⟩⟩ | ⟨_, _, _, e, -⟩
    · cases e
    · exact hf
    · cases e
  · obtain ⟨c, hw⟩ := hd.2.2.2
    exact hnowait c hw
  · rcases ha 0 _ rfl with e | e <;> cases e

/-! ## An identity given twice (B1.3.3; C4) -/

/-- An interface whose context-creation request always succeeds and gives the created context the
identity 0. -/
def staleIdentity : OpInterface where
  State := Unit
  Req := ReqKind
  Obs _ := Unit
  step r _ _ _ _ := r = .create
  fail _ _ _ _ := False
  reject r _ _ _ := r ≠ .create
  notEnabled _ _ _ _ := False
  kind := id
  exitReq := .exit
  finishReq := .finish
  newCtx _ := 0
  obsVal _ _ := 0
  classes r _ _ _ := by
    by_cases h : r = .create
    · exact .inl ⟨⟨(), h⟩, id, fun hn => hn h, id⟩
    · exact .inr (.inr (.inl ⟨fun ⟨_, hs⟩ => h hs, id, h, id⟩))
  exit_kind := rfl
  finish_kind := rfl

/-- The control state of context 0, which has finished. -/
def staleThread : Thread staleIdentity := ⟨.ret, [], Env.empty, false⟩

/-- Context 0 has finished; context 1 is in front of a context creation. -/
def staleCfg : Config staleIdentity :=
  ⟨(), [(0, staleThread),
    (1, ⟨.run (.spawn (fun _ => ⟨ReqKind.create, rfl⟩) .trap .skip none), [], Env.empty, false⟩)]⟩

/-- **B1.3.3 without the premise of `kstep_other`**: on `staleIdentity`, a step of context 1, the
creation of a context to which the interface gives the identity 0, changes the control state of
context 0. -/
theorem staleIdentity_counterexample :
    ∃ cfg' : Config staleIdentity,
      KStep (noRealFail staleIdentity) staleCfg (.op 1 ReqKind.create () 0) cfg' ∧
      staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread := by
  refine ⟨_, .op (th := ⟨.run (.spawn (fun _ => ⟨ReqKind.create, rfl⟩) .trap .skip none), [],
    Env.empty, false⟩) (h := some .trap) (st' := ()) rfl rfl rfl (.inl id) rfl rfl, rfl, ?_⟩
  intro h
  have h' := congrArg (fun o : Option (Thread staleIdentity) => o.map fun th => th.kont.length) h
  exact absurd h' (by decide)

end Ern.ControlFlow
