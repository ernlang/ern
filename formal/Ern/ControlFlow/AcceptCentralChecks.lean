import Ern.ControlFlow.AcceptCentralSafe

/-!
# The central witness on the safe instance: runs, limits of the conditions, rejected twin

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34) and section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

* `ACS.witness_central_runs`: the runs of the two bodies whose observations are valid for the
  bounds are runs of the safe instance, whatever valid value is observed.
* `ACS.witness_unstable_exer`: a fact on an authority that another context holds is not stable
  under the rely of the context; the facts on what the context holds are.
* `ACS.witness_ends_all_states`: `ends`, asked of every state, fails for the rely read from the
  rights, in a state that violates the kernel invariant.
* `ACS.witness_end_breaks_fact`: a state, which violates the kernel invariant, from which the
  context end of a context breaks a fact of another.
* `ACS.witness_twin_rejected`: a variant of the body of context 2 that reads through an authority
  it does not hold is not accepted, and its execution reaches a pending request of class
  `reject`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Check

variable {ks : KShared} {L : MutexLayout} [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- A request for which `obsStep?` finds a state steps to it. -/
theorem obsStep?_getD {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState}
    (h : (obsStep? ks L K T D r c o st).isSome = true) :
    ObsStep ks L K T D r c o st ((obsStep? ks L K T D r c o st).getD st) := by
  cases hs : obsStep? ks L K T D r c o st with
  | none => rw [hs] at h; cases h
  | some st' => exact obsStep?_sound ks L K T D hs

end Check

/-- With no synchronization entry, a context end of the instance with observed leaves is a
context end of the safe instance (C22). -/
theorem safe_terminate_quiet {pm : ProviderMeta} {ks : KShared} {L : MutexLayout}
    {K : TyContract} {T : TypeContracts} {D : DeferredV} {c : Nat} {o : OObs ks K .terminate}
    {st st' : EState} (h : ObsStep ks L K T D .terminate c o st st') (hq : st.1.2.1 = []) :
    SafeObsStep pm ks L K T D .terminate c o st st' :=
  ⟨h, ⟨trivial, controllerRestriction_quiet hq, trivial⟩, trivial, trivial⟩

section Recs

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ Ψ : Nat → Nat → Prop} {rely guar : Nat → EState → EState → Prop} {rdy : Prop}
  {S : Nat → Prop} {PC : Nat → Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))}
  {Posts : Nat → APred (safeInterface pm ks L K T D)} {Inv : EState → Prop}

/-- The three hypotheses that the composition asks of the configuration from which the bodies
run (B1.8, P36), when the admissible observations are the results valid for the bounds: the
hypothesis on the observations is read on the recorded steps (`domHyp_of_recs`). -/
theorem acceptedInv_mid_recs {cfg : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ))
      (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (cfg.image (safeMap pm ks L K T D)))
    (hrecs : ∀ x ∈ obsRecs cfg.st tr, x.ObsOK Φ ∧ x.ReadOKO ks Φ)
    (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ))
      (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (cfg.image (safeMap pm ks L K T D)) ∧
    DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) cfg.st
      (safeTrace pm tr) ∧
    EndsSafe pm ks L (obsRecs cfg.st tr) :=
  ⟨hacc, domHyp_of_recs _ _ hrecs, hend⟩

/-- `acceptedInv_transport` (B1.8, P36; B1.7, P31, P33), with its hypothesis on the observations
read on the recorded steps (`domHyp_of_recs`). -/
theorem acceptedInv_transport_recs (hr : rdy) {P : RealParams (obsInterface ks L K T D)}
    {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ))
      (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (cfg.image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hrecs : ∀ x ∈ obsRecs cfg.st tr, x.ObsOK Φ ∧ x.ReadOKO ks Φ)
    (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) cfg.st
      (safeTrace pm tr) ∧
    ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol
      (cfg.image (safeMap pm ks L K T D)) (safeTrace pm tr)
      (cfg'.image (safeMap pm ks L K T D)) ∧
    SafeSteps pm ks L (obsRecs cfg.st tr) ∧
    ∀ c, (cfg'.image (safeMap pm ks L K T D)).PendingReject c →
      ∃ th, (cfg'.image (safeMap pm ks L K T D)).thr c = some th ∧ Ended th :=
  ⟨domHyp_of_recs _ _ hrecs,
    acceptedInv_transport hr hacc hrun (domHyp_of_recs _ _ hrecs) hend⟩

end Recs

namespace ACS

/-! ## The runs of the two bodies (B1.8, P36) -/

/-- The executor follows the rest of the schedule, with the valid values 0 and 1. -/
theorem rest_ok {v : Nat} (hv : v = 0 ∨ v = 1) : AWC.restOk v = true := by
  rcases hv with rfl | rfl <;> decide +kernel

/-- The last configuration of the rest of the schedule. -/
abbrev fin (v : Nat) : Config AWC.I :=
  AWC.X.efinal (noRealFail AWC.I) AWC.R .localStop AWC.cfgA (AWC.rest v)

/-- The recorded steps of the rest of the schedule observe valid values and read valid contents,
with the valid values 0 and 1. -/
theorem rest_recs {v : Nat} (hv : v = 0 ∨ v = 1) :
    ∀ x ∈ obsRecs AWC.cfgA.st (AWC.restTr v), x.ObsOK AWC.Φ ∧ x.ReadOKO kAtomic AWC.Φ := by
  have h₁ : typedObsB (gK tyB) (obsRecs AWC.cfgA.st (AWC.restTr v)) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  have h₂ : ((obsRecs AWC.cfgA.st (AWC.restTr v)).all fun x =>
      readObservedB kAtomic x.req) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  exact fun x hx =>
    ⟨typedObs_of_check h₁ x hx, readOKO_of_observed (List.all_eq_true.1 h₂ x hx)⟩

/-- The rest of the schedule has no context end. -/
theorem rest_endsSafe (pm : ProviderMeta) {v : Nat} (hv : v = 0 ∨ v = 1) :
    EndsSafe pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) :=
  endsSafe_of_noEnd (by rcases hv with rfl | rfl <;> decide +kernel)

/-- **Witness: the runs of the two accepted bodies are runs of the safe instance, whatever valid
value is observed** (B1.8, P36; B1.7, P31, P33). From the configuration after the creations,
accepted from the states of the kernel invariant, the executor follows the two bodies with the
observed value 0 and with the observed value 1. Both runs have admissible observations and no
context end; by `acceptedInv_transport` each is a run of the safe instance, its operation steps
satisfy the hypothesis of composition, and no context of its last configuration is in front of a
request of class `reject`, except a context in front of its context end. The acceptance does not
depend on the value. -/
theorem witness_central_runs (pm : ProviderMeta) (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) {v : Nat} (hv : v = 0 ∨ v = 1) :
    AWC.restOk v = true ∧
    EndsSafe pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) ∧
    DomHyp (J pm) AWC.cfgA.st (safeTrace pm (AWC.restTr v)) ∧
    ERun (RealParams.safe pm (noRealFail AWC.I)) (R pm) .localStop (AWC.cfgA.image (sm pm))
      (safeTrace pm (AWC.restTr v)) ((fin v).image (sm pm)) ∧
    SafeSteps pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) ∧
    ∀ c, ((fin v).image (sm pm)).PendingReject c →
      ∃ th, ((fin v).image (sm pm)).thr c = some th ∧ Ended th :=
  ⟨rest_ok hv, rest_endsSafe pm hv,
    acceptedInv_transport_recs (Φ := AWC.Φ) (Ψ := AWC.Φ) (rely := RelyOf) (guar := GuarOf) trivial
      (witness_central_acceptedInv pm PC h₁ h₂)
      (IExec.erun_of_ok AWC.X (noRealFail AWC.I) AWC.R (rest_ok hv)) (rest_recs hv)
      (rest_endsSafe pm hv)⟩

/-! ## A fact on what another context holds (B1.7, P33) -/

/-- The state after the context end of context 2, taken from the state after the creations. -/
def sE : EState :=
  (obsStep? kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) AWC.cfgA.st).getD
    AWC.cfgA.st

/-- **Witness: a fact on an authority that another context holds is not stable under the rely**
(B1.7, P33; C7). From the state after the creations, the context end of context 2 is a
successful step of the safe instance; it is within the guarantee of context 2 (`guar_terminate`),
hence within the rely of context 1. The facts "context 2 holds the authority 2" and "the
effective mode of the authority 2 permits `Observe` on the leaf 3" hold before it and not after:
an analysis state of context 1 that contains the second is not stable. The analysis state `A₁`,
whose facts bear on what context 1 holds, still holds after it (`SState.inv_rely`). -/
theorem witness_unstable_exer (pm : ProviderMeta) :
    (I pm).step .terminate 2 ((), ()) AWC.cfgA.st sE ∧ RelyOf 1 AWC.cfgA.st sE ∧
    (RFact.held 2 2).den AWC.cfgA.st.1 ∧ ¬ (RFact.held 2 2).den sE.1 ∧
    (RFact.exer 2 .observe 3).den AWC.cfgA.st.1 ∧ ¬ (RFact.exer 2 .observe 3).den sE.1 ∧
    ¬ Stable (JO 1) (SState.inv ([.ref (.exer 2 .observe 3)] : SState (gK tyB))) ∧
    A₁.inv Env.empty sE := by
  have hobs : ObsStep kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) AWC.cfgA.st
      sE := obsStep?_getD (by decide +kernel)
  have hq : AWC.cfgA.st.1.2.1 = [] := (by decide +kernel : RFact.quiet.den AWC.cfgA.st.1)
  have hrely : RelyOf 1 AWC.cfgA.st sE :=
    .of_guar (by decide) (guar_terminate (testKS_dd _ _ _) hobs.2.1 kinvA)
  have hbefore : (RFact.exer 2 .observe 3).den AWC.cfgA.st.1 := by decide +kernel
  have hafter : ¬ (RFact.exer 2 .observe 3).den sE.1 := by decide +kernel
  refine ⟨safe_terminate_quiet hobs hq, hrely, by decide +kernel, by decide +kernel, hbefore,
    hafter, fun hst => hafter ?_, SState.inv_rely sup_A₁ ⟨kinvA, facts₁ Env.empty⟩ hrely⟩
  exact (hst Env.empty AWC.cfgA.st sE ⟨kinvA, fun f hf => by
    obtain rfl := List.mem_singleton.1 hf
    exact hbefore⟩ hrely).2 _ (List.mem_singleton.2 rfl)

/-! ## `ends`, asked of every state (B1.7, P33) -/

/-- An authority that is active and held by a frame that no context has. -/
def deadAuth : Authority := ⟨.observe, none, [], .frame 99, true⟩

/-- The state after the creations, with one more authority, active and held by a frame that no
context has. It violates Spec 1 §49.8. -/
def sD : EState :=
  (({ AWC.cfgA.st.1.1 with A := AWC.cfgA.st.1.1.A ++ [deadAuth] }, AWC.cfgA.st.1.2),
    AWC.cfgA.st.2)

/-- The state after the context end of context 2, taken from `sD`. -/
def sD' : EState :=
  (obsStep? kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sD).getD sD

/-- The transition from `sD` to `sD'` is within the guarantee of no context: it ends an authority
held by a frame that no context has. -/
theorem sD_no_guar (d : Nat) : ¬ GuarOf d sD sD' := fun hg => by
  have hstk : 99 ∉ sD.1.1.stk d := fun h =>
    absurd (SC.mem_frames_of h) (by decide +kernel : 99 ∉ sD.1.1.frames)
  obtain ⟨y', hy', ha', -⟩ := hg.auth 3 deadAuth 99 (by decide +kernel) rfl hstk
  have hoff : OptP (sD'.1.1.A[3]?) (fun y => y.active = false) False := by decide +kernel
  rw [hy'] at hoff
  rw [show y'.active = false from hoff] at ha'
  cases ha'

/-- **Witness: `ends`, asked of every state, fails for the rely read from the rights** (B1.7,
P33; C7; Spec 1 §49.8, §73). From `sD` the context end of context 2 is a successful step of the
safe instance. It ends the authority that a frame of no context holds: the transition is within
the guarantee of no context, hence within the rely of no context, and the condition `ends` of
`Accepted` fails for the judgments of the central witness. The state `sD` violates the kernel
invariant: no execution reaches it. -/
theorem witness_ends_all_states (pm : ProviderMeta) :
    (I pm).step .terminate 2 ((), ()) sD sD' ∧ (∀ c, ¬ RelyOf c sD sD') ∧ ¬ KInvCA sD.1.1 ∧
    ¬ (∀ c d, (c = 0 ∨ c = 1 ∨ c = 2) → (d = 0 ∨ d = 1 ∨ d = 2) → d ≠ c →
      ∀ (o : (I pm).Obs (I pm).finishReq) (s s' : EState),
        (I pm).step (I pm).finishReq d o s s' → (J pm c).rely s s') := by
  have hobs : ObsStep kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sD sD' :=
    obsStep?_getD (by decide +kernel)
  have hq : sD.1.2.1 = [] := (by decide +kernel : RFact.quiet.den sD.1)
  have hstep : (I pm).step .terminate 2 ((), ()) sD sD' := safe_terminate_quiet hobs hq
  have hno : ∀ c, ¬ RelyOf c sD sD' := fun c ⟨d, _, hg⟩ => sD_no_guar d hg
  refine ⟨hstep, hno, fun hk => ?_, fun h => hno 1 (h 1 2 (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide) ((), ()) sD sD' hstep)⟩
  exact absurd (hk.parts.2.1.holders 3 deadAuth (by decide +kernel) rfl)
    (by decide +kernel : ¬ HolderLive sD.1.1.flat (.frame 99))

/-- The state after the creations, in which the local stack of context 2 is that of context 1:
the two contexts have the same frame. It violates C3. -/
def sS : EState :=
  (({ AWC.cfgA.st.1.1 with
      C := AWC.cfgA.st.1.1.C.modify 2 fun x => { x with stack := AWC.cfgA.st.1.1.stk 1 } },
    AWC.cfgA.st.1.2), AWC.cfgA.st.2)

/-- The state after the context end of context 2, taken from `sS`. -/
def sS' : EState :=
  (obsStep? kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sS).getD sS

/-- The facts of `A₁` hold in `sS`. -/
theorem facts_sS (e : Env) : A₁.den e sS := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (RFact.held 1 1).den sS.1)
  · exact (by decide +kernel : RFact.quiet.den sS.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 1).den sS.1)
  · exact (by decide +kernel : (RFact.init 1).den sS.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 3).den sS.1)

/-- **Witness: a state from which the context end of a context breaks a fact of another** (B1.7,
P33; C3, C7). In `sS` the facts of `A₁` hold, and the contexts 1 and 2 have the same frame. The
context end of context 2 is a successful step of the safe instance from `sS`; after it, context 1
no longer holds the authority 1. Hence the facts of `A₁`, read without the kernel invariant, are
stable under no rely that contains this transition, and nothing is derived from them: `ends`,
asked of every state, and the stability of these facts cannot both hold. The state `sS` violates
the kernel invariant: no execution reaches it. Read on the states of the invariant, `A₁` is
stable (`SState.inv_rely`) and the configuration is accepted
(`witness_central_acceptedInv`). -/
theorem witness_end_breaks_fact (pm : ProviderMeta) :
    (∀ e, A₁.den e sS) ∧ (I pm).step .terminate 2 ((), ()) sS sS' ∧
    ¬ (RFact.held 1 1).den sS'.1 ∧ ¬ KInvCA sS.1.1 ∧
    ∀ Jd : Judgment (I pm) Nat, Jd.rely sS sS' → ¬ Stable Jd A₁.den ∧
      ∀ (rdy : Prop) (p : Prog (I pm)) (Post : APred (I pm)) (O : List Nat),
        ¬ Derives Jd (R pm) 1 rdy A₁.den p Post O := by
  have hobs : ObsStep kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sS sS' :=
    obsStep?_getD (by decide +kernel)
  have hq : sS.1.2.1 = [] := (by decide +kernel : RFact.quiet.den sS.1)
  have hafter : ¬ (RFact.held 1 1).den sS'.1 := by decide +kernel
  have hN : ¬ A₁.den Env.empty sS' := fun h => hafter (h _ (List.mem_cons_self ..))
  refine ⟨facts_sS, safe_terminate_quiet hobs hq, hafter, fun hk => ?_, fun Jd hr =>
    ⟨fun hst => hN (hst Env.empty sS sS' (facts_sS _) hr),
      fun _ _ _ _ => Derives.not_of_unstable (facts_sS Env.empty) hr hN⟩⟩
  exact absurd hk.parts.1.nodup (by decide +kernel : ¬ sS.1.1.frames.Nodup)

/-! ## A rejected twin (B1.7, P31, P34; Spec 1 §43, §66) -/

/-- The body of context 2, reading the leaf 3 through the authority 1, which context 1 holds. -/
def twin₂ : Prog AWC.I :=
  .seq (.op (fun _ => ⟨.kernel (.read 1 [3]) (), rfl⟩) (fun _ => 0) (some 0) .trap)
    (.op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
      .trap)

/-- The program of the central witness, with the body `twin₂` for context 2. -/
def progT : Prog AWC.I :=
  bseq [owOp tyB OW42.T OW42.D (.kernel (.derive 0 [1, 3] .observe) ()),
    owOp tyB OW42.T OW42.D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap AWC.body₁ (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap twin₂ (some 1)]

/-- The configuration after the creations of the twin program. -/
def cfgT₀ : Config AWC.I :=
  owFinal tyB OW42.T OW42.D OW42.V0 progT AWC.creations .localStop

/-- One move of context 2. -/
def mvT : List (Move AWC.I) := [owMv tyB OW42.T OW42.D 2]

/-- The configuration after the first control step of context 2. -/
def cfgT : Config AWC.I := AWC.X.efinal (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT

/-- The trace of that step. -/
def trT : List (StepLabel AWC.I × Config AWC.I) :=
  AWC.X.etrace (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT

/-- **Witness: a body that reads through an authority its context does not hold is not accepted**
(B1.7, P31, P34; Spec 1 §43, §66.2; C2). The twin of the central witness: context 2 reads the
leaf 3 through the authority 1, which context 1 holds. The executor follows the creations, then
one control step of context 2, which is then in front of the read. The authority 1 is not
exercisable in the view of context 2 (Spec 1 §43): the read is of class `reject` for every
observation (Spec 1 §66.2), in the instance and in the safe instance, and context 2 has not
completed its body. Hence the configuration after the creations is accepted from the states of
no invariant, with `Ready`, for the judgments of the central witness, whatever exit states and
protocol premises: `acceptedInv_transport` would exclude this pending request. The accepted
twin is `witness_central_acceptedInv`. -/
theorem witness_twin_rejected (pm : ProviderMeta) :
    owOk tyB OW42.T OW42.D OW42.V0 progT AWC.creations .localStop = true ∧
    AWC.X.eok (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT = true ∧
    cfgT.Fronts 2 (.kernel (.read 1 [3]) ()) ∧
    ¬ (cfgT.st.1.1.view 2).ExercisableAt 1 .observe ∧
    cfgT.PendingReject 2 ∧ (cfgT.image (sm pm)).PendingReject 2 ∧
    ∀ (PC : Nat → Nat → Prop) (Posts : Nat → APred (I pm)) (Inv : EState → Prop),
      ¬ AcceptedInv (J pm) (R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun _ => [.finish])
        Posts Inv (cfgT₀.image (sm pm)) := by
  have hok₀ : owOk tyB OW42.T OW42.D OW42.V0 progT AWC.creations .localStop = true := by
    decide +kernel
  have hok : AWC.X.eok (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT = true := by decide +kernel
  have hrun : ERun (noRealFail AWC.I) AWC.R .localStop cfgT₀ trT cfgT :=
    IExec.erun_of_ok AWC.X (noRealFail AWC.I) AWC.R hok
  have hf : cfgT.Fronts 2 (.kernel (.read 1 [3]) ()) := fronts_of_front? (by rfl)
  have hne : ¬ (cfgT.st.1.1.view 2).ExercisableAt 1 .observe := by decide +kernel
  have hrej : ∀ o, AWC.I.reject (.kernel (.read 1 [3]) ()) 2 o cfgT.st := fun _ =>
    .inr ⟨.reject, .reject fun hp => hne hp.exercisable, rfl⟩
  have hpr : cfgT.PendingReject 2 := ⟨_, hf, hrej⟩
  have hprS : (cfgT.image (sm pm)).PendingReject 2 := (pending_safe (pm := pm) cfgT 2).2.2.2.1 hpr
  refine ⟨hok₀, hok, hf, hne, hpr, hprS, fun PC Posts Inv hacc => ?_⟩
  have hlen : (obsRecs cfgT₀.st trT).length = 0 := by decide +kernel
  have hnil : obsRecs cfgT₀.st trT = [] := List.eq_nil_of_length_eq_zero hlen
  have hend : EndsSafe pm kAtomic mutexLayout (obsRecs cfgT₀.st trT) := fun x hx => by
    rw [hnil] at hx; cases hx
  have hthr : ∃ (p : Prog AWC.I) (k : List (Kont AWC.I)) (e : Env),
      cfgT.thr 2 = some ⟨.run p, k, e, false⟩ := ⟨_, _, _, rfl⟩
  obtain ⟨p, k, e, hthr⟩ := hthr
  obtain ⟨th, hth, env, h | h⟩ := (acceptedInv_transport_recs (Φ := AWC.Φ) (Ψ := AWC.Φ)
    (rely := RelyOf) (guar := GuarOf) trivial hacc hrun
    (fun x hx => by rw [hnil] at hx; cases hx) hend).2.2.2 2 hprS
  all_goals
    rw [thr_image, hthr] at hth
    obtain rfl := Option.some.inj hth
    cases (congrArg Thread.focus h)

end ACS

end Ern.ControlFlow
