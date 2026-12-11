import Ern.ControlFlow.SafeTransport
import Ern.ControlFlow.AcceptWitnesses
import Ern.ControlFlow.AcceptWitnessCentral
import Ern.ControlFlow.SafeComposeWitnesses

/-!
# Witnesses of the passage from an accepted configuration to the safe instance

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37)
and section B1.7 (P31, P33). The design text is not normative; the frozen specifications
prevail.

* `witness_solo_transport`: the hypotheses of `accepted_transport` hold together. The guarded
  program of `AW.witness_accepted_solo` is the image of a program of the typed instance; its
  initial configuration is accepted with `Ready`; every run of the typed instance from it is a
  run of the safe instance, and the executor follows one with three operation steps.
* `witness_central_assembly`: on the central witness, what is established and at which level:
  the local derivations of the bodies, without `Ready`; the entry of a protocol contract, on
  the graph of the execution; the hypothesis of composition and `SafeConcurrentTrace`, on this
  execution only.

* `witness_endsSafe`: the premise `EndsSafe` holds of an execution that has context ends.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- A list of steps with no context end satisfies `EndsSafe`. -/
theorem endsSafe_of_noEnd {pm : ProviderMeta} {ks : KShared} {L : MutexLayout}
    {K : TyContract} {steps : List (ObsRec ks K)}
    (h : (steps.all fun x => match x.req with | .terminate => false | _ => true) = true) :
    EndsSafe pm ks L steps := by
  intro x hx he
  have h' := List.all_eq_true.1 h x hx
  rw [he] at h'
  cases h'

namespace STW

/-- The typed instance of `AW`. -/
abbrev IO : OpInterface := obsInterface kAtomic mutexLayout (gK tyB) AW.T AW.D

/-- The program `AW.guarded` on the typed instance. -/
def guardedO : Prog IO :=
  .seq (.op (fun _ => ⟨AW.r₁, rfl⟩) (fun _ => 0) none .trap)
    (.seq (.op (fun _ => ⟨.readShared 1 1 .relaxed, rfl⟩) (fun _ => 0) (some 0) .trap)
      (.ite (fun env => env 0 == 0)
        (.op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap) .skip))

/-- Its initial configuration. -/
abbrev cfgO : Config IO := Config.init AW.S₀ 0 guardedO

/-- The executable check of the typed instance. -/
abbrev XO : IExec IO := obsIExec kAtomic mutexLayout (gK tyB) AW.T AW.D

/-- The schedule: eight moves of context 0 that observe 0. -/
def msO : List (Move IO) :=
  List.replicate 8 ⟨0, natPickO kAtomic tyB true (fun _ => 0) (fun _ => 0) false⟩

/-- The trace the executor follows. -/
def trO : List (StepLabel IO × Config IO) :=
  XO.etrace (noRealFail IO) (obsResult kAtomic mutexLayout (gK tyB) AW.T AW.D) .localStop cfgO
    msO

end STW

/-- **Witness: from an accepted configuration, the runs of the typed instance are runs of the
safe instance** (B1.8, P36; B1.7, P31, P33). The program `AW.guarded` is the image of the
program `STW.guardedO` of the typed instance, and the initial configuration of the first is the
image of that of the second, which is the initial configuration of a pre-execution. Once the
protocol premise of the leaf 3 is supplied, this configuration is accepted with `Ready`
(`AW.witness_accepted_solo`), and every observation is admissible. Hence every run of the typed
instance from it whose context ends satisfy `EndsSafe` is a run of the safe instance with the
same labels, and its operation steps satisfy the hypothesis of composition. The executor
follows such a run, with three operation steps and no context end. -/
theorem witness_solo_transport (PC : Nat → Nat → Prop) (h : PC 0 3) :
    STW.guardedO.image (safeMap awPm kAtomic mutexLayout (gK tyB) AW.T AW.D) = AW.guarded ∧
    STW.cfgO = obsInit kAtomic mutexLayout (gK tyB) AW.T AW.D atomicStatics OW42.V0
      STW.guardedO ∧
    (∀ (P : RealParams STW.IO) (pol : TrapPolicy) (tr : List (StepLabel STW.IO × Config STW.IO))
      (cfg' : Config STW.IO),
      ERun P (obsResult kAtomic mutexLayout (gK tyB) AW.T AW.D) pol STW.cfgO tr cfg' →
      EndsSafe awPm kAtomic mutexLayout (obsRecs AW.S₀ tr) →
      ERun (RealParams.safe awPm P) AW.R pol (Config.init AW.S₀ 0 AW.guarded)
          (safeTrace awPm tr) (cfg'.image (safeMap awPm kAtomic mutexLayout (gK tyB) AW.T AW.D)) ∧
        SafeSteps awPm kAtomic mutexLayout (obsRecs AW.S₀ tr) ∧
        ∀ c, cfg'.PendingReject c →
          ∃ th, (cfg'.image (safeMap awPm kAtomic mutexLayout (gK tyB) AW.T AW.D)).thr c =
            some th ∧ Ended th) ∧
    STW.XO.eok (noRealFail STW.IO) (obsResult kAtomic mutexLayout (gK tyB) AW.T AW.D) .localStop
      STW.cfgO STW.msO = true ∧
    (obsRecs AW.S₀ STW.trO).length = 3 ∧
    EndsSafe awPm kAtomic mutexLayout (obsRecs AW.S₀ STW.trO) ∧
    SafeSteps awPm kAtomic mutexLayout (obsRecs AW.S₀ STW.trO) := by
  have hacc : Accepted (fun _ => AW.Jsolo) AW.R True (fun c => c = 0) PC (fun _ => [])
      (fun _ => AW.A₃.den)
      (STW.cfgO.image (safeMap awPm kAtomic mutexLayout (gK tyB) AW.T AW.D)) :=
    AW.witness_accepted_solo PC h
  have hall : ∀ (P : RealParams STW.IO) (pol : TrapPolicy)
      (tr : List (StepLabel STW.IO × Config STW.IO)) (cfg' : Config STW.IO),
      ERun P (obsResult kAtomic mutexLayout (gK tyB) AW.T AW.D) pol STW.cfgO tr cfg' →
      EndsSafe awPm kAtomic mutexLayout (obsRecs AW.S₀ tr) →
      ERun (RealParams.safe awPm P) AW.R pol (Config.init AW.S₀ 0 AW.guarded)
          (safeTrace awPm tr) (cfg'.image (safeMap awPm kAtomic mutexLayout (gK tyB) AW.T AW.D)) ∧
        SafeSteps awPm kAtomic mutexLayout (obsRecs AW.S₀ tr) ∧
        ∀ c, cfg'.PendingReject c →
          ∃ th, (cfg'.image (safeMap awPm kAtomic mutexLayout (gK tyB) AW.T AW.D)).thr c =
            some th ∧ Ended th := by
    intro P pol tr cfg' hrun hend
    have hdom : DomHyp (fun _ => AW.Jsolo) STW.cfgO.st (safeTrace awPm tr) :=
      domHyp_of_all (fun _ _ _ _ => trivial) _ _
    obtain ⟨h₁, h₂, -⟩ := accepted_transport trivial hacc hrun hdom hend
    exact ⟨h₁, h₂, fun c hc => accepted_pending trivial hacc hrun hdom hend c hc⟩
  have hok : STW.XO.eok (noRealFail STW.IO) (obsResult kAtomic mutexLayout (gK tyB) AW.T AW.D)
      .localStop STW.cfgO STW.msO = true := by decide +kernel
  have hend : EndsSafe awPm kAtomic mutexLayout (obsRecs AW.S₀ STW.trO) :=
    endsSafe_of_noEnd (by decide +kernel)
  exact ⟨rfl, rfl, hall, hok, by decide +kernel, hend,
    (hall _ _ _ _ (IExec.erun_of_ok _ _ _ hok) hend).2.1⟩

/-- **Witness: what the central witness establishes, and at which level** (B1.8, P36, P37;
B1.7, P31, P33; C51).

* Local derivation: the configuration after the creations is accepted without `Ready`, under
  the rely that every transition satisfies, once the protocol premise of the leaf 3 is supplied
  for the contexts 1 and 2. No absence of `reject` follows, and `accepted_transport` does not
  apply: it asks for `Ready`.
* Protocol premise: the entry hypotheses of the contract of an exchange for the leaf 3 hold on
  the graph of the execution of `witness_central_zero`.
* Global obligations, on this execution only: its operation steps satisfy the hypothesis of
  composition, it is a `SafeConcurrentTrace`, and no pair of events of its graph is in a race.

The three parts are not composed by a theorem: the first is not a premise of the third. -/
theorem witness_central_assembly {pm : ProviderMeta} (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    Accepted (fun _ => AWC.J fun _ _ => True) AWC.R False (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC
      (fun _ => [.finish]) (fun _ _ _ => True) AWC.cfgA ∧
    (exchangeContract kAtomic mutexLayout refOrders 3).Entry (OW42.σ 0)
      (oprojLabels (OW42.tr 0)) (GW42.G true 0).toGraph GW42.K ∧
    SafeSteps pm kAtomic mutexLayout (OW42.steps 0) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
    (∀ a b, ¬ (GW42.G true 0).toGraph.Race a b) := by
  obtain ⟨-, -, -, hS, -, -, -, -, -, hrace, -⟩ := witness_central_zero (pm := pm)
  obtain ⟨hsteps, hentry⟩ := witness_central_compose (pm := pm)
  exact ⟨AWC.witness_central_accepted PC h₁ h₂, hentry, hsteps, hS, hrace⟩

/-- **Witness: the premise `EndsSafe` holds of an execution with context ends** (B1.4.1.2;
C22). The operation steps of the execution of `witness_compose` satisfy the hypothesis of
composition, hence `EndsSafe`, and one of them is a context end. The restrictions of these
context ends are checked on this execution; they are not deduced from an acceptance. The
execution of `witness_central_zero` has no context end. -/
theorem witness_endsSafe {pm : ProviderMeta} :
    EndsSafe pm kAtomic mutexLayout OWH.steps ∧
    (OWH.steps.any fun x => match x.req with | .terminate => true | _ => false) = true ∧
    ((OW42.steps 0).any fun x => match x.req with | .terminate => true | _ => false) = false :=
  ⟨fun x hx _ => (witness_compose (pm := pm)).1 x hx, by decide +kernel, by decide +kernel⟩

end Ern.ControlFlow
