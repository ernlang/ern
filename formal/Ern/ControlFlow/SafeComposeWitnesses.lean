import Ern.ControlFlow.SafeCompose
import Ern.ControlFlow.ObsWitnessSync
import Ern.ControlFlow.ObsWitnessCentral

/-!
# Witnesses of the composition of the safety

Exploratory formalization of the design text of the evaluation model, section B1.8 (P37). The
design text is not normative; the frozen specifications prevail.

* `witness_compose`: the premises of the composition are jointly satisfiable. The execution of
  `witness_sync_one_source` satisfies the hypothesis of composition, its typed image too, the
  entry hypotheses of the contract of an exchange and the eight other premises;
  `safeConcurrentTrace_of_exec` gives its `SafeConcurrentTrace`.
* `witness_synchronized_independent`: the premise `synchronized` is independent. The execution
  of `witness_sync_two_sources` satisfies the hypothesis of composition and the eight other
  premises; `SyncOrdered` fails, the entry hypotheses of the contract of an exchange fail, and
  the execution is a `SafeConcurrentTrace` for no data.
* `witness_central_compose`: the execution of `witness_central_zero` satisfies the hypothesis of
  composition and the entry hypotheses of the contract of an exchange.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- The entry hypotheses of the contract of an exchange from their check on the candidate
pairs. -/
theorem exchangeEntry_of_check {E U V S : Type} {ks : KShared} {L : MutexLayout}
    {Rc : CtlOrders} {σ : Nat → RefState} {lbls : List Label} {G : Events.Graph E Nat U V S}
    {ρ : StepEvents E}
    (h : PairCheck ks L Rc σ lbls fun i j x y => ¬ ExclusivePair ks σ lbls i j x y →
      SyncLeaf ks x.leaf → ∀ a d, ρ.ev i = some a → ρ.ev j = some d →
        Exchange G a d ∨ Exchange G d a) :
    ExchangeEntry ks L Rc σ lbls G ρ :=
  forall_conflictPairs h

section Base

variable {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
  {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))} {pol : TrapPolicy}
  {cfg : Config (owI ty T D)}

/-- `safeSteps_of_fields` on the run of a schedule of the witness base. -/
theorem ow_safeSteps {pm : ProviderMeta}
    (hpre : ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (owInit ty T D V₀ p) (owTrace ty T D V₀ p ms pol) cfg)
    (h₁ : EncapRun pm kAtomic mutexLayout (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₂ : OrdinaryAtomicOK kAtomic (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₃ : InheritedLegal kAtomic (oprojLabels (owTrace ty T D V₀ p ms pol))) :
    SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol) :=
  safeSteps_of_fields hpre h₁ h₂ h₃

/-- `safeConcurrentTrace_of_exec` on the run of a schedule of the witness base. -/
theorem ow_compose {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
    (hx : OExecution (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
      (owTrace ty T D V₀ p ms pol) cfg G ρ)
    (hs : SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol))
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
    SafeConcurrentTrace pm kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ A :=
  safeConcurrentTrace_of_exec hx hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉

end Base

/-- **Witness: the premises of the composition are jointly satisfiable** (B1.8, P37; C51). On
the execution of `witness_sync_one_source`, whose two writers of the `Synchronized` leaf 3 are
separated by a `release`/`acquire` exchange: the steps satisfy the hypothesis of composition,
and so do the steps of a typed chain of which they are the image; the entry hypotheses of the
contract of an exchange hold, and the contract gives the premise `synchronized`; the eight
other premises hold; the composition gives `SafeConcurrentTrace`. -/
theorem witness_compose {pm : ProviderMeta} :
    SafeSteps pm kAtomic mutexLayout OWH.steps ∧
    (∃ steps' : List (ObsRec kAtomic (gK tyC)),
      OChain mutexLayout OWH.T OWH.D OWH.st₀ steps' ∧ OImageList steps' OWH.steps ∧
      SafeSteps pm kAtomic mutexLayout steps') ∧
    (exchangeContract kAtomic mutexLayout refOrders 3).Entry OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K ∧
    OWH.G.toGraph.OrderLegal ∧
    StepOrders kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr) OWH.G.toGraph OWH.K ∧
    UnitLeaf kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr) OWH.G.toGraph OWH.K ∧
    ConfinedExcl kAtomic OWH.σ (oprojLabels OWH.tr) ∧
    ConfinedHandoff kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr) OWH.G.toGraph
      OWH.K ∧
    HandoffOrdered kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr) OWH.G.toGraph
      OWH.K ∧
    LifetimeOrdered OWH.G.toGraph OWH.dat ∧
    LockEdge OWH.G.toGraph (oprojLabels OWH.tr) OWH.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K OWH.dat := by
  obtain ⟨hx, -, -, -, hS, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨steps', hch', him⟩, -⟩ :=
    witness_sync_one_source (pm := pm)
  have hs : SafeSteps pm kAtomic mutexLayout OWH.steps :=
    ow_safeSteps hx.pre hS.run hS.ordinary hS.inherited
  have he : ExchangeEntry kAtomic mutexLayout refOrders OWH.σ (oprojLabels OWH.tr)
      OWH.G.toGraph OWH.K := exchangeEntry_of_check (by decide +kernel)
  exact ⟨hs, ⟨steps', hch', him, (safeSteps_image him).2 hs⟩, he, hS.orderLegal, hS.stepOrders,
    hS.unitLeaf, hS.confinedExcl, hS.confinedHandoff, hS.handoff, hS.lifetime, hS.lockOrder,
    ow_compose hx hs hS.orderLegal hS.stepOrders hS.unitLeaf hS.confinedExcl
      hS.confinedHandoff ((exchangeContract kAtomic mutexLayout refOrders 3).synchronized he)
      hS.handoff hS.lifetime hS.lockOrder⟩

/-- **Witness: the premise `synchronized` is independent** (B1.8, P37; C51 item 2(d); C44). On
the execution of `witness_sync_two_sources`, whose two writers of the `Synchronized` leaf 3 are
not ordered: the steps satisfy the hypothesis of composition; the eight other premises hold;
`SyncOrdered` fails; the entry hypotheses of the contract of an exchange fail; the execution is
a `SafeConcurrentTrace` for no data. -/
theorem witness_synchronized_independent {pm : ProviderMeta} (v : Nat) (hv : v = 1 ∨ v = 2) :
    OExecution (noRealFail (owI tyC OWR.T OWR.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyC)) OWR.T OWR.D) .localStop atomicStatics
      OW42.V0 OWR.prog (OWR.tr v) (OWR.fin v) OWR.G.toGraph OWR.K ∧
    SafeSteps pm kAtomic mutexLayout (OWR.steps v) ∧
    OWR.G.toGraph.OrderLegal ∧
    StepOrders kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v)) OWR.G.toGraph
      OWR.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v)) OWR.G.toGraph
      OWR.K ∧
    ConfinedExcl kAtomic (OWR.σ v) (oprojLabels (OWR.tr v)) ∧
    ConfinedHandoff kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v))
      OWR.G.toGraph OWR.K ∧
    HandoffOrdered kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v))
      OWR.G.toGraph OWR.K ∧
    LifetimeOrdered OWR.G.toGraph (leafData (lbls := oprojLabels (OWR.tr v)) (K := OWR.K) 3) ∧
    LockEdge OWR.G.toGraph (oprojLabels (OWR.tr v)) OWR.K ∧
    ¬ SyncOrdered kAtomic mutexLayout refOrders (OWR.σ v) (oprojLabels (OWR.tr v))
      OWR.G.toGraph OWR.K ∧
    ¬ (exchangeContract kAtomic mutexLayout refOrders 3).Entry (OWR.σ v)
      (oprojLabels (OWR.tr v)) OWR.G.toGraph OWR.K ∧
    ∀ A : AccessData OWR.G.toGraph (oprojLabels (OWR.tr v)) OWR.K,
      ¬ SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OWR.σ v)
        (oprojLabels (OWR.tr v)) OWR.G.toGraph OWR.K A := by
  rcases hv with rfl | rfl
  · obtain ⟨hx, -, -, -, -, -, -, -, hrun, hord, hol, hso, hul, hce, hch, hns, hinh, hho, hlt,
      -, hle⟩ := witness_sync_two_sources (pm := pm) 1 (.inl rfl)
    exact ⟨hx, ow_safeSteps hx.pre hrun hord hinh, hol, hso, hul, hce, hch, hho, hlt, hle, hns,
      fun he => hns ((exchangeContract kAtomic mutexLayout refOrders 3).synchronized he),
      fun _ hS => hns hS.synchronized⟩
  · obtain ⟨hx, -, -, -, -, -, -, -, hrun, hord, hol, hso, hul, hce, hch, hns, hinh, hho, hlt,
      -, hle⟩ := witness_sync_two_sources (pm := pm) 2 (.inr rfl)
    exact ⟨hx, ow_safeSteps hx.pre hrun hord hinh, hol, hso, hul, hce, hch, hho, hlt, hle, hns,
      fun he => hns ((exchangeContract kAtomic mutexLayout refOrders 3).synchronized he),
      fun _ hS => hns hS.synchronized⟩

/-- **Witness: the central witness satisfies the hypothesis of composition and a protocol
contract** (B1.8, P37; C51 item 2(d)). On the execution of `witness_central_zero`: the steps
satisfy the hypothesis of composition, and the entry hypotheses of the contract of an exchange
hold: the read of the `Synchronized` leaf 3 by context 2 and its write by context 1 are
separated by the `release`/`acquire` exchange on the unit of leaf 1. -/
theorem witness_central_compose {pm : ProviderMeta} :
    SafeSteps pm kAtomic mutexLayout (OW42.steps 0) ∧
    (exchangeContract kAtomic mutexLayout refOrders 3).Entry (OW42.σ 0)
      (oprojLabels (OW42.tr 0)) (GW42.G true 0).toGraph GW42.K := by
  obtain ⟨hx, -, -, hS, -⟩ := witness_central_zero (pm := pm)
  exact ⟨ow_safeSteps hx.pre hS.run hS.ordinary hS.inherited,
    exchangeEntry_of_check (by decide +kernel)⟩

end Ern.ControlFlow
