import Ern.ControlFlow.SafeTransport
import Ern.ControlFlow.VCoherence

/-!
# The coherence of the logical store from an accepted configuration

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37)
and section B1.4.1.4. The design text is not normative; the frozen specifications prevail.

* `vcoherence_of_safe`: on a chain of steps that is a `SafeConcurrentTrace`, under the named
  premises `VCovered`, `VAccessed`, `InvOrdered` and `VFrame`, the four statements on the
  logical store hold together.
* `accepted_vcoherence`: the same on an execution that reaches an accepted configuration after
  a prefix whose steps satisfy the hypothesis of composition, under the nine named premises of
  the composition.

This file is the only one of the passage from an accepted configuration that uses the coherence
of the logical store.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- The four statements on the logical store of a list of steps with its graph (B1.4.1.4; C33,
C43–C47): the event of a step that fixes a leaf precedes for `hb` the event of a later step that
reads it; a conflict whose events `hb` orders is in the order of the trace; a step that reads a
leaf reads the content fixed by the last step that fixes it before, which is maximal for `hb`
among the fixing steps that precede the reader; and it reads the content of the first state
when the event of no fixing step precedes its event for `hb`. -/
def VCoherent {E U V S : Type} (ks : KShared) (st₀ : EState) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) : Prop :=
  (∀ (k j l : Nat) (y x : ObsRec ks K), k < j → steps[k]? = some y → steps[j]? = some x →
    y.FixesV ks l → x.ReadsVO ks l → StepPrec G ρ k j) ∧
  (∀ i j, VConflict ks steps i j → StepPrec G ρ i j → i < j) ∧
  (∀ (j k l : Nat) (x y : ObsRec ks K), steps[j]? = some x → x.ReadsVO ks l →
    LastFixV ks steps l k j → steps[k]? = some y →
    x.pre.2 l = y.post.2 l ∧ MaxFixer ks steps G ρ l j k) ∧
  (∀ (j l : Nat) (x : ObsRec ks K), steps[j]? = some x → x.ReadsVO ks l →
    (∀ m w, steps[m]? = some w → w.FixesV ks l → ¬ StepPrec G ρ m j) → x.pre.2 l = st₀.2 l)

/-- **The coherence of the logical store on a `SafeConcurrentTrace`** (B1.4.1.4; C33, C43–C47,
C51). On a chain of steps from the initial state of Spec 1 §47 that is a `SafeConcurrentTrace`
and satisfies the condition on the controller leaves, under the named premises `VCovered`,
`VAccessed`, `InvOrdered` and `VFrame`, the four statements of `VCoherent` hold. -/
theorem vcoherence_of_safe {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {statics : Statics} {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {st₀ : EState}
    {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], []))
    (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L (oNamed st₀ steps) (olabels steps)) (hcov : VCovered ks steps ρ)
    (hacc : VAccessed ks L Rc (oNamed st₀ steps) steps) (hinv : InvOrdered ks steps G ρ)
    (hfr : VFrame ks steps) : VCoherent ks st₀ steps G ρ := by
  have h0' : oNamed st₀ steps 0 = (SC.ofS3 (S3.init statics), [], []) :=
    (oNamed_zero hch).trans h0
  exact ⟨fun k j l y x hkj hy hx hf hr =>
      vfix_read_hb hdd hst h0' hcor hS h12 hcov hacc hkj hy hx hf hr,
    fun i j hc hp => vconflict_order hdd hst h0' hcor hS h12 hacc hinv hc hp,
    fun j k l x y hx hr hk hy =>
      vread_content_fix hdd hst h0' hcor hS h12 hcov hacc hch hfr hx hr hk hy,
    fun j l x hx hr hno =>
      vread_content_init_hb hdd hst h0' hcor hS h12 hcov hacc hch hfr hx hr hno⟩

section Accepted

variable {pm : ProviderMeta} [DecidablePred ks.toK.SharedMutable] {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))}
  {Posts : Nat → APred (safeInterface pm ks L K T D)}

/-- **The coherence of the logical store from an accepted configuration** (B1.8, P36, P37;
B1.4.1.4; C51). An execution of the instance reaches, after a prefix whose operation steps
satisfy the hypothesis of composition, a configuration accepted with `Ready`, and its rest
satisfies the two hypotheses of `accepted_transport`. Under the nine named premises of the
composition, the condition on the controller leaves, and the named premises `VCovered`,
`VAccessed`, `InvOrdered` and `VFrame`, the four statements of `VCoherent` hold of its operation
steps. The acceptance gives the hypothesis of composition and nothing else: every other premise
is one of the execution and of its graph. -/
theorem accepted_vcoherence {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat W} {ρ : StepEvents E}
    {steps : List (ObsRec ks K)}
    (hx : OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ)
    (hsteps : steps = obsRecs (obsInit ks L K T D statics V₀ p).st tr)
    (htr : tr = tr₁ ++ tr₂)
    (hpre : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂))
    {A : AccessData G (olabels steps) ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hConfinedExcl : ConfinedExcl ks
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps))
    (hConfinedHandoff : ConfinedHandoff ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hSynchronized : SyncOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hHandoff : HandoffOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G (olabels steps) ρ)
    (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h12 : CtlAtomic ks L (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps))
    (hcov : VCovered ks steps ρ)
    (hacc : VAccessed ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) steps)
    (hinv : InvOrdered ks steps G ρ) (hfr : VFrame ks steps) :
    VCoherent ks (obsInit ks L K T D statics V₀ p).st steps G ρ := by
  subst hsteps
  have hs : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr) := by
    subst htr
    exact accepted_safeSteps hr hx.pre hpre hmid
  have hch := obsRecs_chain hx.pre
  have hcor : Corresponds G
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
      (olabels (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) ρ := by
    have e : olabels (obsRecs (obsInit ks L K T D statics V₀ p).st tr) = oprojLabels tr :=
      obsRecs_labels _ tr
    rw [e]
    exact hx.corresponds
  have hS := safeConcurrentTrace_of_chain (pm := pm) (Rc := Rc) (A := A) rfl hch hs
    hx.consistent hx.finitePast hcor hOrderLegal hStepOrders hUnitLeaf hConfinedExcl
    hConfinedHandoff hSynchronized hHandoff hLifetime hLockOrder
  exact vcoherence_of_safe hdd hst rfl hch hcor hS h12 hcov hacc hinv hfr

end Accepted

end Ern.ControlFlow
