import Ern.ControlFlow.AcceptCentralChecks
import Ern.ControlFlow.SafeComposeWitnesses

/-!
# The composition on the central witness, from its acceptance

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37),
with C51 and C52. The design text is not normative; the frozen specifications prevail.

* `ow_acceptedInv_compose`: on a run of the witness base that is a creation prefix followed by
  the run of bodies accepted from the states of an invariant, the hypothesis of composition and
  `SafeConcurrentTrace`, under the nine named premises on the graph.
* `ACS.creations_safeSteps`: the creation prefix of the central witness satisfies the hypothesis
  of composition.
* `ACS.central_exec`, `ACS.central_ctl`: the execution of the central witness with its graph,
  and the condition on the controller leaves.
* `ACS.witness_central_composed`: on the execution of the central witness and its graph, the
  hypothesis of composition, `SafeConcurrentTrace` and the absence of race, from the acceptance
  of the two bodies.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Base

variable {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
  {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))} {pol : TrapPolicy}
  {cfg : Config (owI ty T D)}

/-- **Composition from an accepted configuration, on a run of the witness base** (B1.8, P36,
P37; C51). The run is a creation prefix, which satisfies the hypothesis of composition, followed
by a run from the configuration `m₀`, accepted from the states of an invariant, whose recorded
steps observe valid values and whose context ends satisfy the restrictions. Then the steps of
the whole run satisfy the hypothesis of composition (`acceptedInv_safeSteps`) and, under the
nine named premises on the graph, the execution is a `SafeConcurrentTrace`
(`acceptedInv_safeConcurrentTrace`). -/
theorem ow_acceptedInv_compose {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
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
    (h₈ : LifetimeOrdered G A) (h₉ : LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ) :
    SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ A := by
  have hmid : ∀ m, ERun (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (obsInit kAtomic mutexLayout (rawK (gK ty)) T D atomicStatics V₀ p)
      (owTrace ty T D V₀ p ms₁ pol) m →
      AcceptedInv
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ))
        (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
        (m.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)) ∧
      DomHyp
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ)) m.st (safeTrace pm tr₂) ∧
      EndsSafe pm kAtomic mutexLayout (obsRecs m.st tr₂) := fun m hm => by
    obtain rfl : m₀ = m := erun_end_unique hm₀ hm
    exact acceptedInv_mid_recs hacc hrecs hend
  refine ⟨?_, acceptedInv_safeConcurrentTrace hr hx htr hpre hmid h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉⟩
  have hrun := hx.pre
  rw [htr] at hrun
  show SafeSteps pm kAtomic mutexLayout
    (obsRecs (owInit ty T D V₀ p).st (owTrace ty T D V₀ p ms pol))
  rw [htr]
  exact acceptedInv_safeSteps hr hrun hpre hmid

end Base

namespace ACS

/-- The projected labels of the creation prefix of the central witness (C4; Spec 1 §60). -/
def lblsP : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] []]

/-- The projection of the creation prefix is `lblsP`. -/
theorem labelsP_eq :
    oprojLabels (owTrace tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) =
      lblsP := by
  decide +kernel

/-- **The creation prefix of the central witness satisfies the hypothesis of composition**
(B1.8, P36; C22, C35, C51 item 1): its two `derive` and its two context creations are
encapsulated steps, with no ordinary access to an `Atomic` unit and no inherited restriction to
check. The judgment derives no creation: this is checked on the four steps. -/
theorem creations_safeSteps {pm : ProviderMeta} :
    SafeSteps pm kAtomic mutexLayout
      (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) := by
  have hls : ∀ i lbl,
      ((owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop).map fun x =>
        eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl
        (owNamed tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop i)
        (owNamed tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop (i + 1)) :=
    ochain_lstep (obsRecs_chain (owPreExec AWC.creations_ok))
  have hmap : ((owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop).map
      fun x => eLabel x.req x.ctx x.obs.1) = lblsP := (obsRecs_labels _ _).trans labelsP_eq
  rw [hmap] at hls
  have hrun : EncapRun pm kAtomic mutexLayout
      (owNamed tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) lblsP := by
    refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
    match i, hi with
    | 0, _ => cases hlb; encap_step
    | 1, _ => cases hlb; encap_step
    | 2, _ => cases hlb; encap_step
    | 3, _ => cases hlb; encap_step
  exact ow_safeSteps (owPreExec AWC.creations_ok) (labelsP_eq ▸ hrun) (by decide +kernel)
    (by decide +kernel)

/-- The schedule of the central witness is the creations followed by the moves of the bodies. -/
theorem sched_split : OW42.sched 0 = AWC.creations ++ AWC.rest 0 := rfl

/-- The trace of the central witness is the trace of the creations followed by the trace of the
bodies from the configuration after the creations. -/
theorem tr_split :
    OW42.tr 0 =
      owTrace tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop ++ AWC.restTr 0 := by
  show AWC.X.etrace (noRealFail AWC.I) AWC.R .localStop
    (owInit tyB OW42.T OW42.D OW42.V0 OW42.prog) (OW42.sched 0) = _
  rw [sched_split]
  exact IExec.etrace_append AWC.X (noRealFail AWC.I) AWC.R AWC.creations_ok (rest_ok (.inl rfl))

set_option synthInstance.maxSize 4096 in
/-- The run of the central witness that observes 0 is an execution with its graph (C26, C51). -/
theorem central_exec :
    OExecution (noRealFail (owI tyB OW42.T OW42.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D) .localStop atomicStatics
      OW42.V0 OW42.prog (OW42.tr 0) (OW42.fin 0) (GW42.G true 0).toGraph GW42.K := by
  have hok : owOk tyB OW42.T OW42.D OW42.V0 OW42.prog (OW42.sched 0) .localStop = true := by
    decide +kernel
  have hcons : (GW42.G true 0).toGraph.EventConsistent := by decide +kernel
  exact owExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The condition on the controller leaves, on the central witness (C22). -/
theorem central_ctl : CtlAtomic kAtomic mutexLayout (OW42.σ 0) (oprojLabels (OW42.tr 0)) :=
  ctlAtomic_of_check (by decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- **Witness: the composition on the central witness, from its acceptance** (B1.8, P36, P37;
C51, C52). The execution of the central witness that observes 0 and its graph. Its trace is the
creation prefix followed by the run of the two bodies from the configuration after the
creations. The prefix satisfies the hypothesis of composition (`creations_safeSteps`); the
configuration is accepted with `Ready` from the states of the kernel invariant
(`witness_central_acceptedInv`); the recorded steps of the bodies observe valid values; the run
has no context end. Hence every step satisfies the hypothesis of composition
(`acceptedInv_safeSteps`), and, the nine named premises being checked on the graph, the
execution is a `SafeConcurrentTrace` (`acceptedInv_safeConcurrentTrace`). With the
correspondences of the accesses, of the orders and of the lifetimes and the atomicity of the
controller, checked on the graph, no two events are in a race (C52). The premise on the
`Synchronized` storage (C51 item 2(d)) is checked on the graph, not deduced: the
`release`/`acquire` exchange on the unit of leaf 1 orders the write and the read of leaf 3. -/
theorem witness_central_composed {pm : ProviderMeta} (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    SafeSteps pm kAtomic mutexLayout
      (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) ∧
    SafeSteps pm kAtomic mutexLayout (OW42.steps 0) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
    ∀ a b, ¬ (GW42.G true 0).toGraph.Race a b := by
  have hex := central_exec
  have hso : StepOrders kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K :=
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hul : UnitLeaf kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K :=
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  obtain ⟨hs, hS⟩ := ow_acceptedInv_compose (pm := pm) (m₀ := AWC.cfgA) (tr₂ := AWC.restTr 0)
    (Φ := AWC.Φ) (Ψ := AWC.Φ) (rely := RelyOf) (guar := GuarOf) (A := OW42.dat0) trivial hex
    tr_split (owPreExec AWC.creations_ok) creations_safeSteps
    (witness_central_acceptedInv pm PC h₁ h₂) (rest_recs (.inl rfl))
    (rest_endsSafe pm (.inl rfl)) (orderLegal_of_check (by decide +kernel)) hso hul
    (confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel))
    (confinedHandoff_of_check (by decide +kernel)) (syncOrdered_of_check (by decide +kernel))
    (handoffOrdered_of_check (by decide +kernel))
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (lockEdge_none (by decide +kernel))
  have hq1 : CorrQ1 (GW42.G true 0).toGraph (oprojLabels (OW42.tr 0)) GW42.K OW42.dat0 := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 OW42.dat0 := by unfold CorrQ3; decide +kernel
  exact ⟨creations_safeSteps, hs, hS,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 central_ctl⟩

end ACS

end Ern.ControlFlow
