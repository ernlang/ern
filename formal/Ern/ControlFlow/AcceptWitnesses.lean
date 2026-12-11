import Ern.ControlFlow.AcceptSafe
import Ern.ControlFlow.ObsWitnessBase

/-!
# Witnesses of the acceptance judgment

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34). The design text is not normative; the frozen specifications prevail.

* `witness_guarded_accepted`: an indexed access guarded by a local test is accepted thanks to the
  refinement of the branch, and no run of it reaches `PendingReject`; without the guard the
  program reaches `PendingReject` for a typed observation and has no derivation.
* `witness_accepted_solo`: the initial configuration of the guarded program is an accepted
  configuration once the protocol premise of the leaf 3 is supplied.
* `witness_rmw_refused`: an RMW whose function does not preserve the validity for a typed
  observation is not accepted, while the machine takes its step.
* `witness_unstable_fact`: a fact on a content of the logical store that another context may
  write is stable under no rely that contains the steps of that context; the derivation is
  refused, and the violation it avoids is exhibited.

The witnesses run on the safe instance, for one datum of the provider metadata.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The datum of the provider metadata of the witnesses of the acceptance judgment. No step of
these witnesses is an allocation. -/
def awPm : ProviderMeta := fun _ _ _ _ _ _ => true

namespace AW

/-- The type contracts of the instance on the bounds `tyB`: the valid values of the leaves 1
and 3 are 0 and 1. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK tyB)
/-- The deferred effect of the instance. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The safe instance of the witnesses. -/
abbrev I : OpInterface := safeInterface awPm kAtomic mutexLayout (gK tyB) T D
/-- Its result function. -/
abbrev R : ResultFn I := safeResult awPm kAtomic mutexLayout (gK tyB) T D
/-- The validity of a content for the declared type of a leaf. -/
abbrev Φ : Nat → Nat → Prop := fun l v => (gK tyB).Valid ((gK tyB).tyOf l) v

/-- The judgment of a context that runs alone: every observation of the typed domain is
admissible; no other context steps, hence the rely is empty. -/
abbrev Jsolo : Judgment I Nat :=
  safeJudg awPm kAtomic mutexLayout (gK tyB) T D Φ (fun _ _ => False) (fun _ _ => True)
    fun _ _ _ => True

/-- The same judgment on the instance with observed leaves. -/
abbrev JsoloO : Judgment (obsInterface kAtomic mutexLayout (gK tyB) T D) Nat :=
  obsJudg kAtomic mutexLayout (gK tyB) T D Φ (fun _ _ => False) (fun _ _ => True)
    fun _ _ _ => True

/-- The initial state: the statics `atomicStatics`, empty registers, the store `OW42.V0`. -/
def S₀ : EState := ((SC.ofS3 (S3.init atomicStatics), [], []), OW42.V0)

/-- The state after the step of a request of context 0, as the check of the safe instance finds
it. -/
def nx (r : EReq) (o : OObs kAtomic (gK tyB) r) (S : EState) : EState :=
  safeNext awPm kAtomic mutexLayout (gK tyB) T D r 0 o S

/-- The check of the safe instance finds a step of the request of context 0. -/
def ok (r : EReq) (o : OObs kAtomic (gK tyB) r) (S : EState) : Bool :=
  (safeStep? awPm kAtomic mutexLayout (gK tyB) T D r 0 o S).isSome

/-- A request the check accepts steps to `nx`. -/
theorem nx_step {r : EReq} {o : OObs kAtomic (gK tyB) r} {S : EState} (h : ok r o S = true) :
    SafeObsStep awPm kAtomic mutexLayout (gK tyB) T D r 0 o S (nx r o S) :=
  safeNext_step awPm kAtomic mutexLayout (gK tyB) T D h

/-- Every analysis state is stable under the empty rely. -/
theorem stableO (A : Env → EState → Prop) : Stable JsoloO A := fun _ _ _ _ h => h.elim

/-- The binding of the value of a `readShared`. -/
theorem bind_val (e : Env) (x v : Nat) : (e.bindRes (some x) (.vals [some v])) x = v := by
  simp [Env.bindRes, Env.bindList, Res.comps, Env.set]

/-- The valid values of the unit of leaf 1 are 0 and 1. -/
theorem valid_one {v : Nat} (h : Φ 1 v) : v = 0 ∨ v = 1 := by
  rcases h with h | h
  · exact absurd (show (2 : Nat) = 0 from h) (by decide)
  · have h2 : v < 2 := h
    match v, h2 with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl

/-- The executor of the safe instance. -/
abbrev X : IExec I := safeIExec awPm kAtomic mutexLayout (gK tyB) T D

/-- A move of context 0 that observes `v`. -/
def mv (v : Nat) : Move I := ⟨0, natPickO kAtomic tyB true (fun _ => v) (fun _ => v) false⟩

/-- The executor follows `n` moves of context 0 observing `v`, with no realization failure. -/
def runOk (p : Prog I) (n v : Nat) : Bool :=
  X.eok (noRealFail I) R .localStop (Config.init S₀ 0 p) (List.replicate n (mv v))

/-- The trace of that run. -/
def trace (p : Prog I) (n v : Nat) : List (StepLabel I × Config I) :=
  X.etrace (noRealFail I) R .localStop (Config.init S₀ 0 p) (List.replicate n (mv v))

/-- The last configuration of that run. -/
def fin (p : Prog I) (n v : Nat) : Config I :=
  X.efinal (noRealFail I) R .localStop (Config.init S₀ 0 p) (List.replicate n (mv v))

/-! ## An indexed access guarded by a local test (B1.7, P31; B1.4.6) -/

/-- The derivation of an authority on the leaves 1 and 3. -/
def r₁ : EReq := .kernel (.derive 0 [1, 3] .observe) ()

/-- The state after the derivation. -/
def S₁ : EState := nx r₁ ((), ()) S₀

/-- The observation of the value `v` by the `readShared` of the index. -/
def ob (v : Nat) (h : Φ 1 v) : OObs kAtomic (gK tyB) (.readShared 1 1 .relaxed) := (⟨v, h⟩, ())

/-- The state after the read of the index. It does not depend on the observed value. -/
def S₂ : EState := nx (.readShared 1 1 .relaxed) (ob 0 (by decide)) S₁

/-- An observation of the read of leaf 3. -/
def o₃ : OObs kAtomic (gK tyB) (.kernel (.read 1 [3]) ()) :=
  natPickO kAtomic tyB true (fun _ => 0) (fun _ => 0) false _

theorem ok₁ : ok r₁ ((), ()) S₀ = true := by decide +kernel
theorem ok₂ : ok (.readShared 1 1 .relaxed) (ob 0 (by decide)) S₁ = true := by decide +kernel
theorem ok₂' : ok (.readShared 1 1 .relaxed) (ob 1 (by decide)) S₁ = true := by decide +kernel
theorem S₂_eq : nx (.readShared 1 1 .relaxed) (ob 1 (by decide)) S₁ = S₂ := rfl
theorem ok₃ : ok (.kernel (.read 1 [3]) ()) o₃ S₂ = true := by decide +kernel

/-- The context derives an authority on the leaves 1 and 3, reads an index `i` in the unit of
leaf 1, then reads the leaf `3 + i` through that authority, when `i = 0`. -/
def guarded : Prog I :=
  .seq (.op (fun _ => ⟨r₁, rfl⟩) (fun _ => 0) none .trap)
    (.seq (.op (fun _ => ⟨.readShared 1 1 .relaxed, rfl⟩) (fun _ => 0) (some 0) .trap)
      (.ite (fun env => env 0 == 0)
        (.op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap) .skip))

/-- The same program without the test. -/
def unguarded : Prog I :=
  .seq (.op (fun _ => ⟨r₁, rfl⟩) (fun _ => 0) none .trap)
    (.seq (.op (fun _ => ⟨.readShared 1 1 .relaxed, rfl⟩) (fun _ => 0) (some 0) .trap)
      (.op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap))

/-- The analysis states of the guarded program: the state is known, since the context runs
alone, and the index is a valid value of the type of leaf 1. -/
def A₀ : AState (gK tyB) := [.state S₀]
/-- After the derivation. -/
def A₁ : AState (gK tyB) := [.state S₁]
/-- After the read of the index. -/
def A₂ : AState (gK tyB) := [.valid 0 (2 : Nat), .state S₂]
/-- The exit state. -/
def A₃ : AState (gK tyB) := [.valid 0 (2 : Nat)]

/-- **The guarded program has a derivation** (B1.7, P31): the read of the leaf `3 + i` is derived
from the analysis state refined by the test `i = 0`; the protocol premise of the `Synchronized`
leaf 3 is recorded, and it alone. -/
theorem guarded_derives : Derives Jsolo R 0 True A₀.den guarded A₃.den [3] := by
  refine .seq (B := A₁.den) (O₁ := []) (.opTrap ?_) (.seq (B := A₂.den) (O₁ := []) (.opTrap ?_)
    (.ite (O₁ := [3]) (O₂ := []) (fun _ _ _ _ h => h.elim) (.opTrap ?_)
      (.skip (fun _ _ _ _ h => h.elim) ?_)))
  · refine OpPrem.safe (opPrem_obs (stableO _) (fun h => h.elim) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ l hl => by cases hl) ?_) fun _ e s hA => ?_
    · intro e s hA o _ s' hl
      obtain rfl : s = S₀ := hA _ (List.mem_singleton.2 rfl)
      have h := obs_succ_eq (nx_step ok₁).1 hl
      intro f hf
      obtain rfl := List.mem_singleton.1 hf
      exact h
    · obtain rfl : s = S₀ := hA _ (List.mem_singleton.2 rfl)
      exact ⟨⟨((), ()), trivial⟩, fun o' _ => safe_not_reject (nx_step ok₁) o'⟩
  · refine OpPrem.safe (rule_observe_shared (a := fun _ => 1) (l := fun _ => 1)
      (ord := fun _ => .relaxed) (stableO _) (fun h => h.elim) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ hs => absurd hs (by decide)) ?_) fun _ e s hA => ?_
    · intro e s hA v _ s' hl
      obtain rfl : s = S₁ := hA _ (List.mem_singleton.2 rfl)
      obtain ⟨v, hv⟩ := v
      have hs : (s', S₁.2) = S₂ := by
        rcases valid_one hv with rfl | rfl
        · have h := obs_succ_eq (nx_step ok₂).1 hl
          rwa [updateVO_readShared] at h
        · have h := obs_succ_eq (nx_step ok₂').1 hl
          rwa [updateVO_readShared, S₂_eq] at h
      rw [hs]
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · show Φ 1 _
        rw [bind_val]
        exact hv
      · obtain rfl := List.mem_singleton.1 hf
        rfl
    · obtain rfl : s = S₁ := hA _ (List.mem_singleton.2 rfl)
      exact ⟨⟨ob 0 (by decide), trivial⟩, fun o' _ => safe_not_reject (nx_step ok₂) o'⟩
  · have h0 : ∀ e : Env, (e 0 == 0) = true → e 0 = 0 := fun e h => Nat.eq_of_beq_eq_true h
    refine OpPrem.safe (rule_observe (a := fun _ => 1) (ls := fun e => [3 + e 0]) (stableO _)
      (fun h => h.elim) (fun _ _ _ _ _ _ _ => trivial) ?_ ?_) fun _ e s hA => ?_
    · intro e s hA l hl _
      rw [h0 e hA.2] at hl
      exact hl
    · intro e s hA o _ s' _ f hf
      obtain rfl := List.mem_singleton.1 hf
      exact hA.1 _ (List.mem_cons_self ..)
    · obtain rfl : s = S₂ := hA.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
      have key : ∀ n, n = 0 →
          (∃ _ : OObs kAtomic (gK tyB) (.kernel (.read 1 [3 + n]) ()), True) ∧
          ∀ o : OObs kAtomic (gK tyB) (.kernel (.read 1 [3 + n]) ()), True →
            ¬ SafeReject awPm kAtomic mutexLayout (gK tyB) T D (.kernel (.read 1 [3 + n]) ()) 0 o
              S₂ := by
        rintro _ rfl
        exact ⟨⟨o₃, trivial⟩, fun o' _ => safe_not_reject (nx_step ok₃) o'⟩
      exact key (e 0) (h0 e hA.2)
  · intro e s hA f hf
    obtain rfl := List.mem_singleton.1 hf
    exact hA.1 _ (List.mem_cons_self ..)

/-- The executor follows the program without the test until the access, when the index read
is 1. -/
theorem ok_unguarded : runOk unguarded 6 1 = true := by decide +kernel

/-- **Witness: an indexed access guarded by a local test** (B1.7, P31, P33; B1.4.6). The valid
values of the index are 0 and 1, and the authority holds the leaf 3 only.

* With the guard, the program has a derivation, with `Ready`, from the analysis state of its
  initial state; the refinement of the branch gives the legality of the access; the protocol
  premise of the `Synchronized` leaf 3 is recorded. Hence, for every realization parameters and
  every policy, no run of the program reaches `PendingReject`, and the index is valid when the
  program completes.
* Without the guard, the run that observes the typed value 1 reaches `PendingReject`: the
  context is in front of the read of leaf 4. Hence the program has no derivation, in any
  judgment of the safe instance that admits every typed observation, from an analysis state
  that holds initially. -/
theorem witness_guarded_accepted :
    Derives Jsolo R 0 True A₀.den guarded A₃.den [3] ∧
    (∀ (P : RealParams I) (pol : TrapPolicy) (tr : List (StepLabel I × Config I))
      (cfg' : Config I), ERun P R pol (Config.init S₀ 0 guarded) tr cfg' →
      ¬ cfg'.PendingReject 0 ∧
      ∀ env', cfg'.thr 0 = some ⟨.ret, [], env', false⟩ → env' 0 = 0 ∨ env' 0 = 1) ∧
    runOk unguarded 6 1 = true ∧ (fin unguarded 6 1).PendingReject 0 ∧
    ∀ (J : Judgment I Nat), (∀ r o s, J.dom r o s) → ∀ (A Post : APred I) (O : List Nat),
      A Env.empty S₀ → ¬ Derives J R 0 True A unguarded Post O := by
  have hrej : (fin unguarded 6 1).PendingReject 0 := by
    refine ⟨.kernel (.read 1 [4]) (), fronts_of_front? (by rfl), fun _ => .inl (.inr ?_)⟩
    show opStepC kAtomic.toK (.read 1 [4]) 0 (fin unguarded 6 1).st.1.1 .reject
    exact ⟨.reject, .reject (by decide +kernel), rfl⟩
  refine ⟨guarded_derives, fun P pol tr cfg' hrun => ?_, ok_unguarded, hrej,
    fun J hdom A Post O hA hd => ?_⟩
  · have h := derives_sound_solo guarded_derives rfl
      (fun f hf => by obtain rfl := List.mem_singleton.1 hf; rfl) hrun
      (ownHyp_of_all (fun _ _ _ => trivial) _ _)
    exact ⟨h.2.1 trivial, fun env' he => valid_one (h.2.2 env' he _ (List.mem_singleton.2 rfl))⟩
  · exact (derives_sound_solo hd rfl hA (IExec.erun_of_ok _ _ _ ok_unguarded)
      (ownHyp_of_all hdom _ _)).2.1 trivial hrej

/-- **Witness: an accepted configuration** (B1.7, P31, P33). The initial configuration of the
guarded program is accepted, with `Ready`, once the protocol premise that its derivation records
for the leaf 3 is supplied. It has one context: the conditions on the rely hold of no pair of
contexts. -/
theorem witness_accepted_solo (PC : Nat → Nat → Prop) (h : PC 0 3) :
    Accepted (fun _ => Jsolo) R True (fun c => c = 0) PC (fun _ => []) (fun _ => A₃.den)
      (Config.init S₀ 0 guarded) :=
  ⟨fun _ => .inl rfl,
    fun c th hth => by
      obtain ⟨rfl, rfl⟩ := solo_thr (c := 0) rfl hth
      refine ⟨rfl, .inr (.inr ⟨A₀.den, guarded, [3], Env.empty, rfl, guarded_derives,
        fun f hf => ?_, fun ob hob => ?_⟩)⟩
      · obtain rfl := List.mem_singleton.1 hf
        rfl
      · obtain rfl := List.mem_singleton.1 hob
        exact h,
    fun c d hc hd hne => absurd (hd.trans hc.symm) hne,
    fun c d hc hd hne => absurd (hd.trans hc.symm) hne⟩

/-! ## An RMW whose function does not preserve the validity (B1.7, P34; C39) -/

/-- The successor function, which sends the valid value 1 of the unit of leaf 1 to 2. -/
def bump : Nat → Nat := fun v => v + 1

/-- The context derives an authority on the leaves 1 and 3, then modifies the unit of leaf 1 by
`bump`. -/
def rmwBad : Prog I :=
  .seq (.op (fun _ => ⟨r₁, rfl⟩) (fun _ => 0) none .trap)
    (.op (fun _ => ⟨.rmw 1 1 .relaxed bump, rfl⟩) (fun _ => 0) (some 0) .trap)

/-- The executor follows the program until the RMW. -/
theorem ok_rmw : runOk rmwBad 3 0 = true := by decide +kernel

/-- **Witness: an RMW whose function does not preserve the validity is not accepted** (B1.7,
P34; C39). The value 1 is a typed observation of the unit of leaf 1 and its image 2 is not valid.
The step of the RMW that observes 1 is a successful step of the safe instance: nothing in the
machine refuses it, and it writes the content 2. The program has no derivation, with or without
`Ready`, in any judgment of the safe instance that admits every typed observation, from an
analysis state that holds initially: its formation contract fails. -/
theorem witness_rmw_refused :
    Φ 1 1 ∧ ¬ Φ 1 (bump 1) ∧
    (∃ h : Φ 1 1, ok (.rmw 1 1 .relaxed bump) (⟨1, h⟩, ()) S₁ = true ∧
      EReq.written (ks := kAtomic) (K := gK tyB) (.rmw 1 1 .relaxed bump) ⟨1, h⟩ 1 = some 2) ∧
    ∀ (rdy : Prop) (rely guar : EState → EState → Prop)
      (dom : (r : EReq) → OObs kAtomic (gK tyB) r → EState → Prop), (∀ r o s, dom r o s) →
      ∀ (A Post : APred I) (O : List Nat), A Env.empty S₀ →
      ¬ Derives (safeJudg awPm kAtomic mutexLayout (gK tyB) T D Φ rely guar dom) R 0 rdy A rmwBad
        Post O := by
  refine ⟨by decide, by decide, ⟨by decide, by decide +kernel, rfl⟩,
    fun rdy rely guar dom hdom A Post O hA hd => ?_⟩
  have hf : (fin rmwBad 3 0).Fronts 0 (.rmw 1 1 .relaxed bump) := fronts_of_front? (by rfl)
  have hw := ((derives_sound_solo hd rfl hA (IExec.erun_of_ok _ _ _ ok_rmw)
    (ownHyp_of_all hdom _ _)).1 _ hf).1
  exact absurd (hw 1 (by decide)) (by decide)

/-! ## A fact on a content that another context may write (B1.7, P33) -/

/-- A move of context `c`. -/
def mvc (c : Nat) : Move I := ⟨c, natPickO kAtomic tyB true (fun _ => 0) (fun _ => 0) false⟩

/-- The executor follows the moves of the contexts `cs`, with no realization failure. -/
def runcOk (p : Prog I) (cs : List Nat) : Bool :=
  X.eok (noRealFail I) R .localStop (Config.init S₀ 0 p) (cs.map mvc)

/-- The last configuration of that run. -/
def finc (p : Prog I) (cs : List Nat) : Config I :=
  X.efinal (noRealFail I) R .localStop (Config.init S₀ 0 p) (cs.map mvc)

/-- The write of the content 9 in the ordinary leaf 5, through the authority 1. -/
def wr : EReq := .kernel (.write 1 [5]) fun _ => 9

/-- Context 0 writes 7 in the ordinary leaf 5, derives an authority on it, creates a context
that holds this authority and writes 9 in the leaf, and joins it. -/
def shared : Prog I :=
  .seq (.op (fun _ => ⟨.kernel (.write 0 [5]) fun _ => 7, rfl⟩) (fun _ => 0) none .trap)
    (.seq (.op (fun _ => ⟨.kernel (.derive 0 [5] .modify) (), rfl⟩) (fun _ => 0) none .trap)
      (.seq (.spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
          (.op (fun _ => ⟨wr, rfl⟩) (fun _ => 0) none .trap) (some 0))
        (.op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap)))

/-- The fact: the logical store holds 7 at the leaf 5. -/
def AF : AState (gK tyB) := [.stored 5 7]

/-- The schedule until the creation of context 1. -/
def csA : List Nat := List.replicate 9 0
/-- The whole schedule: the creator, context 1, the creator. -/
def csB : List Nat := List.replicate 9 0 ++ [1, 1, 0]

/-- The state after the creation of context 1. -/
def Sa : EState := (finc shared csA).st
/-- The state after the write of context 1. -/
def Sb : EState := safeNext awPm kAtomic mutexLayout (gK tyB) T D wr 1 ((), ()) Sa

/-- **Witness: a fact on a content that another context may write is not stable** (B1.7, P33).
After the creation of context 1, the fact "the store holds 7 at the leaf 5" holds, and context 1
is in front of its write of the leaf. This write is a successful step of the safe instance, to a
state where the fact does not hold. Hence the fact is stable under no rely that contains the
steps of context 1, and no program is derived from it in a judgment with such a rely: the
derivation is refused. The violation it avoids: the run goes on, context 0 completes its program,
and the fact does not hold there. -/
theorem witness_unstable_fact :
    runcOk shared csA = true ∧ (∀ e, AF.den e Sa) ∧ (finc shared csA).Fronts 1 wr ∧
    I.step wr 1 ((), ()) Sa Sb ∧ (∀ e, ¬ AF.den e Sb) ∧
    (∀ J : Judgment I Nat, J.rely Sa Sb → ¬ Stable J AF.den ∧
      ∀ (rdy : Prop) (p : Prog I) (Post : APred I) (O : List Nat),
        ¬ Derives J R 0 rdy AF.den p Post O) ∧
    runcOk shared csB = true ∧ (finc shared csB).Finished 0 ∧
    ∀ e, ¬ AF.den e (finc shared csB).st := by
  have hF : ∀ e, AF.den e Sa := fun e f hf => by
    obtain rfl := List.mem_singleton.1 hf
    exact (by decide +kernel : Sa.2 5 = some 7)
  have hN : ∀ e, ¬ AF.den e Sb := fun e h =>
    absurd (h _ (List.mem_singleton.2 rfl)) (by decide +kernel : ¬ Sb.2 5 = some 7)
  refine ⟨by decide +kernel, hF, fronts_of_front? (by rfl),
    safeNext_step awPm kAtomic mutexLayout (gK tyB) T D (by decide +kernel), hN,
    fun J hr => ⟨fun hst => hN Env.empty (hst Env.empty Sa Sb (hF _) hr),
      fun _ _ _ _ => Derives.not_of_unstable (hF Env.empty) hr (hN _)⟩,
    by decide +kernel, finished_of_status (by decide +kernel), fun e h => ?_⟩
  exact absurd (h _ (List.mem_singleton.2 rfl))
    (by decide +kernel : ¬ (finc shared csB).st.2 5 = some 7)

end AW

end Ern.ControlFlow
