import Ern.ControlFlow.AcceptCentralCompose
import Ern.ControlFlow.AcceptStoreLimit
import Ern.ControlFlow.VTransferWitnessOrder

/-!
# Acceptance and the moves of content: assembly

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37),
section B1.7 (P31, P33) and section B1.4.1.4. The design text is not normative; the frozen
specifications prevail.

* `ow_acceptedInv_vcoherence_ext`: on a run of the witness base that is a creation prefix
  followed by the run of bodies accepted from the states of an invariant, the coherence of the
  logical store with the moves of content (`accepted_vcoherence_ext`).
* `ACS.witness_central_vcoherent`: it applies to the central witness, whose bodies are accepted;
  no step of that execution has an effect of content on a leaf that is not observed, and the
  four statements bear on no pair of its steps.
* `XA.witness_transfer_not_accepted`: the witness of a transfer between two contexts is not
  accepted with `Ready` after its creations: under the schedule in which the reader runs before
  the transfer, its read is of class `reject`.
* `XA.witness_transfer_read_not_ready`: in front of that read in the run of the witness, where
  the read succeeds, the configuration is accepted with `Ready` for no family of judgments
  whose rely keeps no content of the logical store.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Base

variable {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
  {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))} {pol : TrapPolicy}
  {cfg : Config (owI ty T D)}

/-- **The coherence of the logical store with the moves of content, from a configuration
accepted from the states of an invariant, on a run of the witness base** (B1.8, P36, P37;
B1.4.1.4; C51). The hypotheses of `ow_acceptedInv_compose`, the condition on the controller
leaves and the named premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame` give
the four statements of `VCoherent`, by `accepted_vcoherence_ext` applied to the judgments read
from the states of the invariant. -/
theorem ow_acceptedInv_vcoherence_ext {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop}
    {PC : Nat → Nat → Prop}
    {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
    {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)}
    {Inv : EState → Prop} {ms₁ : List (Move (owI ty T D))}
    {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))} {m₀ : Config (owI ty T D)}
    (hr : rdy)
    (hx : OExecution (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
      (owTrace ty T D V₀ p ms pol) cfg G ρ)
    (htr : owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂)
    (hm₀ : ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (owInit ty T D V₀ p) (owTrace ty T D V₀ p ms₁ pol) m₀)
    (hpre : SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol))
    (hacc : AcceptedInv
      (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
        (resDom kAtomic Φ))
      (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
      (m₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)))
    (hrecs : ∀ x ∈ obsRecs m₀.st tr₂, x.ObsOK Φ ∧ x.ReadOKO kAtomic Φ)
    (hend : EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂))
    {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ} (h₁ : G.OrderLegal)
    (h₂ : StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₃ : UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₄ : ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₅ : ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₆ : SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₇ : HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₈ : LifetimeOrdered G A) (h₉ : LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ)
    (h12 : CtlAtomic kAtomic mutexLayout (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (hec : VEffectCorr kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (owSteps ty T D V₀ p ms pol) ρ)
    (heh : EffectHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (owSteps ty T D V₀ p ms pol) G ρ)
    (hvo : ValidityOnce kAtomic (owSteps ty T D V₀ p ms pol))
    (hfr : VFrame kAtomic (owSteps ty T D V₀ p ms pol)) :
    VCoherent kAtomic (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol) G ρ := by
  have hmid : ∀ m, ERun (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (obsInit kAtomic mutexLayout (rawK (gK ty)) T D atomicStatics V₀ p)
      (owTrace ty T D V₀ p ms₁ pol) m →
      Accepted
        (fun c => (safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ)).under Inv)
        (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀
        (fun c e s => Posts c e s ∧ Inv s)
        (m.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)) ∧
      DomHyp
        (fun c => (safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ)).under Inv) m.st (safeTrace pm tr₂) ∧
      EndsSafe pm kAtomic mutexLayout (obsRecs m.st tr₂) := fun m hm => by
    obtain rfl : m₀ = m := erun_end_unique hm₀ hm
    exact ⟨hacc.accepted, domHyp_under _ _ (acceptedInv_mid_recs hacc hrecs hend).2.1, hend⟩
  have key : ∀ (lbls : List Label)
      (_ : olabels (owSteps ty T D V₀ p ms pol) = lbls) (A' : AccessData G lbls ρ),
      StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol) lbls →
      ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      LifetimeOrdered G A' → LockEdge G lbls ρ →
      CtlAtomic kAtomic mutexLayout (owNamed ty T D V₀ p ms pol) lbls →
      VCoherent kAtomic (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol) G ρ := by
    rintro lbls rfl A' k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k12
    exact accepted_vcoherence_ext (pm := pm) hr hx rfl htr hpre hmid h₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉
      (testKS_dd _ _ _) atomicStatics_ok k12 hec heh hvo hfr
  exact key _ (obsRecs_labels _ _) A h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h12

end Base

namespace ACS

/-- **Witness: the chain from the acceptance to the coherence of the logical store applies to the
central witness, and concludes on no pair** (B1.8, P36, P37; B1.4.1.4; C51). The execution of
the central witness, whose two bodies are accepted with `Ready` from the states of the kernel
invariant. The named premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame` hold
of it, and `accepted_vcoherence_ext` gives the four statements of `VCoherent`; the nine premises
on the graph are those of `witness_central_composed`. No step of this execution fixes, reads or
invalidates a leaf that is not observed: the premises on the effects of content hold of no step,
and the four statements bear on no pair. It is not an inhabitant of the chain with an effect of
content. -/
theorem witness_central_vcoherent {pm : ProviderMeta} (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    VEffectCorr kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0) GW42.K ∧
    EffectHandoff kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0)
      (GW42.G true 0).toGraph GW42.K ∧
    ValidityOnce kAtomic (OW42.steps 0) ∧ VFrame kAtomic (OW42.steps 0) ∧
    (∀ x ∈ OW42.steps 0, ∀ l, ¬ x.TouchesB kAtomic l) ∧
    VCoherent kAtomic OW42.st₀ (OW42.steps 0) (GW42.G true 0).toGraph GW42.K := by
  obtain ⟨-, -, hS, -⟩ := witness_central_composed (pm := pm) PC h₁ h₂
  have hB : TouchBound kAtomic (OW42.steps 0) 9 := by decide +kernel
  have hec : VEffectCorr kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0) GW42.K :=
    veffectCorr_of_check hB (by decide +kernel)
  have heh : EffectHandoff kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0)
      (GW42.G true 0).toGraph GW42.K := effectHandoff_of_check hB (by decide +kernel)
  have hvo : ValidityOnce kAtomic (OW42.steps 0) := validityOnce_of_check hB (by decide +kernel)
  have hfr : VFrame kAtomic (OW42.steps 0) :=
    vframe_obsD (obsRecs_chain central_exec.pre)
  have hno : ∀ x ∈ OW42.steps 0, ∀ l < 9, ¬ x.TouchesB kAtomic l := by decide +kernel
  exact ⟨hec, heh, hvo, hfr, fun x hx l ht => hno x hx l (touch_lt hB hx ht) ht,
    ow_acceptedInv_vcoherence_ext (pm := pm) (m₀ := AWC.cfgA) (tr₂ := AWC.restTr 0)
      (Φ := AWC.Φ) (Ψ := AWC.Φ) (rely := RelyOf) (guar := GuarOf) (A := OW42.dat0) trivial
      central_exec tr_split (owPreExec AWC.creations_ok) creations_safeSteps
      (witness_central_acceptedInv pm PC h₁ h₂) (rest_recs (.inl rfl))
      (rest_endsSafe pm (.inl rfl)) hS.orderLegal hS.stepOrders hS.unitLeaf hS.confinedExcl
      hS.confinedHandoff hS.synchronized hS.handoff hS.lifetime hS.lockOrder central_ctl hec heh
      hvo hfr⟩

end ACS

namespace XA

/-- The executor of the instance of the transfer witness. -/
abbrev X : IExec (owI ty0 XW.T XW.D) := obsIExec kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D
/-- Its result function. -/
abbrev R : ResultFn (owI ty0 XW.T XW.D) :=
  obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D
/-- The validity of a content for the bound of its leaf: every content is valid. -/
abbrev Φ : Nat → Nat → Prop := fun l v => (gK ty0).Valid ((gK ty0).tyOf l) v

/-- The moves of the initial context of the transfer witness until the end of its program. -/
def creations : List (Move (owI ty0 XW.T XW.D)) :=
  (List.replicate 30 0).map fun c => owMv ty0 XW.T XW.D c (fun _ => 0) (fun _ => 0)

/-- The configuration after the creations of the contexts 1 and 2. -/
def cfg₀ : Config (owI ty0 XW.T XW.D) :=
  owFinal ty0 XW.T XW.D OW42.V0 XW.prog creations .localStop

/-- Three moves of context 1, the reader, before any move of context 2. -/
def mvs : List (Move (owI ty0 XW.T XW.D)) :=
  (List.replicate 3 1).map fun c => owMv ty0 XW.T XW.D c (fun _ => 0) (fun _ => 0)

/-- The configuration after these moves. -/
def cfg₁ : Config (owI ty0 XW.T XW.D) :=
  X.efinal (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs

/-- The trace of these moves. -/
def tr₁ : List (StepLabel (owI ty0 XW.T XW.D) × Config (owI ty0 XW.T XW.D)) :=
  X.etrace (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs

/-- **Witness: the program of a transfer between two contexts is not accepted with `Ready` after
its creations** (B1.7, P31, P33; B1.8, P36; Spec 1 §66.1, §66.2). The program of
`witness_transfer_read`, from the configuration after its creations, under the schedule in
which context 1, the reader, runs first: after its `acquire` read of the unit of leaf 1, it is in
front of the read of the leaf 5 through the authority 3. Context 2 has neither transferred the
leaf 4 into the leaf 5 nor released the authority 4, derived from the authority 3: the leaf 5 is
not `Init` (Spec 1 §66.1) and the effective mode of the authority 3 on it is absent (Spec 1
§66.2); the read is of class `reject` for every observation. Hence no family of judgments with
the typed domain accepts the configuration with `Ready`, whatever rely, guarantee, invariant,
exit states and protocol premises: `acceptedInv_transport` would exclude this pending request.
The execution of `witness_transfer_read` is safe by its schedule, in which the transfer and the
release precede the read; that order is a premise on the graph, which the judgment does not
give. -/
theorem witness_transfer_not_accepted (pm : ProviderMeta) :
    owOk ty0 XW.T XW.D OW42.V0 XW.prog creations .localStop = true ∧
    X.eok (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs = true ∧
    cfg₁.Fronts 1 (.kernel (.read 3 [5]) ()) ∧
    cfg₁.st.1.1.I 5 ≠ .init ∧ effective (cfg₁.st.1.1.view 1) 3 5 = none ∧
    ¬ Read3Pre (cfg₁.st.1.1.view 1) 3 [5] ∧
    cfg₁.PendingReject 1 ∧
    ∀ (rely guar : Nat → EState → EState → Prop) (Sc : Nat → Prop) (PC : Nat → Nat → Prop)
      (k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)))
      (Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D))
      (Inv : EState → Prop),
      ¬ AcceptedInv
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D Φ (rely c) (guar c)
          (resDom kAtomic Φ))
        (safeResult pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) True Sc PC k₀ Posts Inv
        (cfg₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)) := by
  have hok₀ : owOk ty0 XW.T XW.D OW42.V0 XW.prog creations .localStop = true := by
    decide +kernel
  have hok : X.eok (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs = true := by
    decide +kernel
  have hrun : ERun (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ tr₁ cfg₁ :=
    IExec.erun_of_ok X (noRealFail (owI ty0 XW.T XW.D)) R hok
  have hf : cfg₁.Fronts 1 (.kernel (.read 3 [5]) ()) := fronts_of_front? (by rfl)
  have hne : ¬ Read3Pre (cfg₁.st.1.1.view 1) 3 [5] := by decide +kernel
  have hrej : ∀ o, (owI ty0 XW.T XW.D).reject (.kernel (.read 3 [5]) ()) 1 o cfg₁.st :=
    fun _ => .inr ⟨.reject, .reject fun hp => hne hp, rfl⟩
  have hpr : cfg₁.PendingReject 1 := ⟨_, hf, hrej⟩
  have hprS : (cfg₁.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)).PendingReject
      1 := (pending_safe (pm := pm) cfg₁ 1).2.2.2.1 hpr
  refine ⟨hok₀, hok, hf, by decide +kernel, by decide +kernel, hne, hpr,
    fun rely guar Sc PC k₀ Posts Inv hacc => ?_⟩
  have hend : EndsSafe pm kAtomic mutexLayout (obsRecs cfg₀.st tr₁) :=
    endsSafe_of_noEnd (by decide +kernel)
  have h₁ : typedObsB (gK ty0) (obsRecs cfg₀.st tr₁) = true := by decide +kernel
  have h₂ : ((obsRecs cfg₀.st tr₁).all fun x => readObservedB kAtomic x.req) = true := by
    decide +kernel
  have hthr : ∃ (q : Prog (owI ty0 XW.T XW.D)) (k : List (Kont (owI ty0 XW.T XW.D)))
      (e : Env), cfg₁.thr 1 = some ⟨.run q, k, e, false⟩ := ⟨_, _, _, rfl⟩
  obtain ⟨q, k, e, hthr⟩ := hthr
  obtain ⟨th, hth, env, h | h⟩ := (acceptedInv_transport_recs (Φ := Φ) (Ψ := Φ) (rely := rely)
    (guar := guar) trivial hacc hrun
    (fun x hx => ⟨typedObs_of_check h₁ x hx, readOKO_of_observed (List.all_eq_true.1 h₂ x hx)⟩)
    hend).2.2.2 1 hprS
  all_goals
    rw [thr_image, hthr] at hth
    obtain rfl := Option.some.inj hth
    cases (congrArg Thread.focus h)

/-- The moves of the witness until context 1 is in front of its read of the leaf 5: the
creations, the run of context 2 and the `acquire` read of context 1. -/
def toRead : List (Move (owI ty0 XW.T XW.D)) :=
  (List.replicate 30 0 ++ List.replicate 7 2 ++ List.replicate 3 1).map fun c =>
    owMv ty0 XW.T XW.D c (fun _ => 0) (fun _ => 0)

/-- The configuration in front of that read. -/
def cfgR : Config (owI ty0 XW.T XW.D) :=
  owFinal ty0 XW.T XW.D OW42.V0 XW.prog toRead .localStop

/-- **Witness: in front of the read of the destination of the transfer, no judgment whose rely
keeps no content of the logical store accepts with `Ready`** (B1.7, P31, P33; B1.8, P36; Spec 1
§66.3). The run of `witness_transfer_read` until context 1 is in front of its read of the leaf
5: context 2 has transferred the leaf 4 into it and released its authority. The preconditions
of the read hold on the view of context 1 (Spec 1 §66.1, §66.2), the leaf 5 is in the domain of
the store with the content 9, and the next move of the witness is this read, which succeeds.
The contexts 0 and 2 have completed their programs, and context 1 has this read left. Yet the
configuration is accepted with `Ready` for no family of judgments on the safe instance in which
the rely of context 1 contains the changes of the logical store alone, whatever bound,
guarantee, domain, invariant, exit states and protocol premises: by `not_opPrem_read_store` the
premises of the rule of the read do not hold in any stable analysis state that contains this
state. The rely read from the rights is such a rely (`RelyOf.of_store`): its guarantee has no
clause on the store. The state without contents that the stability reaches satisfies the
invariant of the domain no more: no run reaches it. A rely read from the states of an invariant
that reads the store is not such a rely; nothing is established for it. The read of the leaf 3
by context 2 of the central witness, a leaf that is observed, is derived with `Ready`
(`ACS.body₂_derives`). -/
theorem witness_transfer_read_not_ready (pm : ProviderMeta) :
    XW.sched = toRead ++ [owMv ty0 XW.T XW.D 1 (fun _ => 0) (fun _ => 0)] ∧
    owOk ty0 XW.T XW.D OW42.V0 XW.prog XW.sched .localStop = true ∧
    owOk ty0 XW.T XW.D OW42.V0 XW.prog toRead .localStop = true ∧
    cfgR.Fronts 1 (.kernel (.read 3 [5]) ()) ∧
    Read3Pre (cfgR.st.1.1.view 1) 3 [5] ∧
    VDomO kAtomic cfgR.st.1.1 5 ∧ cfgR.st.2 5 = some 9 ∧
    ¬ VInvO kAtomic cfgR.st.1.1 (fun _ => none) ∧
    (∀ c s V', RelyOf c s (s.1, V')) ∧
    ∀ (Ψ : Nat → Nat → Prop) (rely guar : Nat → EState → EState → Prop)
      (dom : Nat → (r : EReq) → OObs kAtomic (rawK (gK ty0)) r → EState → Prop)
      (Sc : Nat → Prop) (PC : Nat → Nat → Prop)
      (k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)))
      (Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D))
      (Inv : EState → Prop), (∀ s V', rely 1 s (s.1, V')) →
      ¬ AcceptedInv
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D Ψ (rely c) (guar c)
          (dom c))
        (safeResult pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) True Sc PC k₀ Posts Inv
        (cfgR.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)) := by
  have hd : VDomO kAtomic cfgR.st.1.1 5 := by decide +kernel
  refine ⟨rfl, XW.ok, by decide +kernel, fronts_of_front? (by rfl), by decide +kernel, hd,
    by decide +kernel, not_vinvO_none hd, RelyOf.of_store,
    fun Ψ rely guar dom Sc PC k₀ Posts Inv hrel hacc => ?_⟩
  have hthr : ∃ (w : Env → Nat) (e : Env), cfgR.thr 1 =
      some ⟨.run (.op (fun _ => ⟨.kernel (.read 3 [5]) (), rfl⟩) w (some 1) .trap), [.finish], e,
        false⟩ := ⟨_, _, rfl⟩
  obtain ⟨w, e, hthr⟩ := hthr
  obtain ⟨-, h | ⟨env, h | h⟩ | ⟨A, p, O, env, hth, hder, hA, -⟩⟩ :=
    hacc.body 1 _ (by rw [thr_image, hthr]; rfl)
  · cases h
  · cases (congrArg Thread.focus h)
  · cases (congrArg Thread.focus h)
  · obtain rfl : p = .op (fun _ => ⟨.kernel (.read 3 [5]) (), rfl⟩) w (some 1) .trap :=
      (Focus.run.inj (congrArg Thread.focus hth)).symm
    cases hder with
    | opTrap hp =>
      exact not_opPrem_read_store (ks := kAtomic) (K' := gK ty0) (a := fun _ => 3)
        (ls := fun _ => [5]) (l := 5) hA (List.mem_singleton.2 rfl) hd (hrel _ _) hp

end XA

end Ern.ControlFlow
