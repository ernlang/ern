import Ern.ControlFlow.SafeTransport
import Ern.ControlFlow.AcceptReady

/-!
# Acceptance of a configuration from the states of an invariant

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34) and section B1.8 (P36, P37). The design text is not normative; the frozen specifications
prevail.

`Accepted` asks `compat` and `ends` of every pair of states. `AcceptedInv` asks them from the
states of an invariant only: the invariant holds at entry and every step of every context keeps
it, context ends included. The invariant is a parameter; it is no conclusion of the acceptance.

* `Judgment.under`: a judgment read from the states of an invariant.
* `AcceptedInv`, `acceptedInv_true`: the structure; with the invariant `True` it is `Accepted`.
* `AcceptedInv.accepted`: an acceptance from the states of an invariant is an acceptance, for
  the judgments read from the states of the invariant.
* `acceptedInv_sound`, `acceptedInv_transport`, `acceptedInv_safeSteps`,
  `acceptedInv_safeConcurrentTrace`: the statements of `Accepted`, from `AcceptedInv`.
* `relyOf_compat`, `relyOf_ends`, `kInvCA_pres`: on the safe instance, with the guarantee and the
  rely read from the rights and the kernel invariant (C20).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Generic

variable {I : OpInterface} {Ob : Type}

/-! ## A judgment read from the states of an invariant (B1.7, P33) -/

/-- **A judgment read from the states of an invariant** (B1.7, P33): from a state of the
invariant, a transition of the rely, or of the guarantee, keeps the invariant and is one of the
judgment. The domain, the formation contract and the protocol premises are those of the
judgment. -/
def Judgment.under (J : Judgment I Ob) (Inv : I.State → Prop) : Judgment I Ob where
  rely := fun s s' => Inv s → Inv s' ∧ J.rely s s'
  guar := fun s s' => Inv s → Inv s' ∧ J.guar s s'
  dom := J.dom
  wf := J.wf
  proto := J.proto

variable {J : Judgment I Ob} {R : ResultFn I} {c : Nat} {rdy : Prop} {Inv : I.State → Prop}

/-- The premises of the rule of an operation, read from the states of an invariant that the
steps of the context keep. -/
theorem OpPrem.under
    (hpres : ∀ (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' → Inv s')
    {A Post : APred I} {req : Env → ReqOf I .plain} {x : Option Nat} {O : List Ob}
    (h : OpPrem J R c rdy A req x Post O) :
    OpPrem (J.under Inv) R c rdy (fun e s => A e s ∧ Inv s) req x (fun e s => Post e s ∧ Inv s)
      O where
  stable := fun e s s' hA hr => ⟨h.stable e s s' hA.1 (hr hA.2).2, (hr hA.2).1⟩
  wf := fun e s hA => h.wf e s hA.1
  ready := fun hr e s hA => h.ready hr e s hA.1
  transfer := fun e s hA o ho s' hs => ⟨h.transfer e s hA.1 o ho s' hs, hpres _ o s s' hA.2 hs⟩
  guar := fun e s hA o ho s' hs _ => ⟨hpres _ o s s' hA.2 hs, h.guar e s hA.1 o ho s' hs⟩
  proto := fun e s hA => h.proto e s hA.1

/-- **A derivation, read from the states of an invariant** (B1.7, P31, P33): a derivation for a
judgment is a derivation for the judgment read from the states of an invariant that the steps of
the context keep; the invariant is added to each analysis state. -/
theorem Derives.under
    (hpres : ∀ (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' → Inv s')
    {A Post : APred I} {p : Prog I} {O : List Ob} (h : Derives J R c rdy A p Post O) :
    Derives (J.under Inv) R c rdy (fun e s => A e s ∧ Inv s) p (fun e s => Post e s ∧ Inv s)
      O := by
  induction h with
  | skip hst himp =>
    exact .skip (fun e s s' hA hr => ⟨hst e s s' hA.1 (hr hA.2).2, (hr hA.2).1⟩)
      fun e s hA => ⟨himp e s hA.1, hA.2⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | @ite A₀ _ _ _ _ _ _ hst _ _ ih₁ ih₂ =>
    have hst' : Stable (J.under Inv) fun e s => A₀ e s ∧ Inv s := fun e s s' hA hr =>
      ⟨hst e s s' hA.1 (hr hA.2).2, (hr hA.2).1⟩
    exact .ite hst'
      (ih₁.pre (fun e s s' hA hr => ⟨hst' e s s' hA.1 hr, hA.2⟩)
        fun e s hA => ⟨⟨hA.1.1, hA.2⟩, hA.1.2⟩)
      (ih₂.pre (fun e s s' hA hr => ⟨hst' e s s' hA.1 hr, hA.2⟩)
        fun e s hA => ⟨⟨hA.1.1, hA.2⟩, hA.1.2⟩)
  | opTrap hp => exact .opTrap (hp.under hpres)
  | opCont hp hf _ ih =>
    exact .opCont (hp.under hpres) (fun e s hA o hfail => ⟨hf e s hA.1 o hfail, hA.2⟩) ih

/-- The hypothesis on the observations of a run reads the domains only: it is the same for the
judgments read from the states of an invariant. -/
theorem domHyp_under {Js : Nat → Judgment I Ob} :
    ∀ (s : I.State) (tr : List (StepLabel I × Config I)), DomHyp Js s tr →
      DomHyp (fun c => (Js c).under Inv) s tr
  | _, [], _ => trivial
  | _, x :: tr, h => ⟨h.1, domHyp_under x.2.st tr h.2⟩

/-! ## The acceptance from the states of an invariant (B1.7, P31, P33) -/

/-- **Acceptance of a configuration from the states of an invariant** (B1.7, P31, P33). As
`Accepted`, except that `compat` and `ends` are asked from the states of the invariant `Inv`
only. `entry`: the invariant holds in the state of the configuration. `pres`: every successful
step of every context keeps it, context ends included. The invariant is a parameter: nothing
relates it to what the acceptance concludes. -/
structure AcceptedInv (Js : Nat → Judgment I Ob) (R : ResultFn I) (rdy : Prop) (S : Nat → Prop)
    (PC : Nat → Ob → Prop) (k₀ : Nat → List (Kont I)) (Post : Nat → APred I)
    (Inv : I.State → Prop) (cfg : Config I) : Prop where
  cont : ∀ c, k₀ c = [] ∨ k₀ c = [.finish]
  body : ∀ c th, cfg.thr c = some th → S c ∧ (th.trapped = true ∨ Ended th ∨
    ∃ (A : APred I) (p : Prog I) (O : List Ob) (env : Env), th = ⟨.run p, k₀ c, env, false⟩ ∧
      Derives (Js c) R c rdy A p (Post c) O ∧ A env cfg.st ∧ ∀ ob ∈ O, PC c ob)
  compat : ∀ c d, S c → S d → d ≠ c → ∀ s s', Inv s → (Js d).guar s s' → (Js c).rely s s'
  ends : ∀ c d, S c → S d → d ≠ c → ∀ (o : I.Obs I.finishReq) s s', Inv s →
    I.step I.finishReq d o s s' → (Js c).rely s s'
  entry : Inv cfg.st
  pres : ∀ (c : Nat) (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' →
    Inv s'

variable {Js : Nat → Judgment I Ob} {S : Nat → Prop} {PC : Nat → Ob → Prop}
  {ks : Nat → List (Kont I)} {Posts : Nat → APred I}

/-- **With the invariant `True`, the acceptance from the states of an invariant is `Accepted`**
(B1.7, P31, P33). -/
theorem acceptedInv_true {cfg : Config I} :
    AcceptedInv Js R rdy S PC ks Posts (fun _ => True) cfg ↔ Accepted Js R rdy S PC ks Posts cfg :=
  ⟨fun h => ⟨h.cont, h.body, fun c d hc hd hn s s' => h.compat c d hc hd hn s s' trivial,
      fun c d hc hd hn o s s' => h.ends c d hc hd hn o s s' trivial⟩,
    fun h => ⟨h.cont, h.body, fun c d hc hd hn s s' _ => h.compat c d hc hd hn s s',
      fun c d hc hd hn o s s' _ => h.ends c d hc hd hn o s s', trivial, fun _ _ _ _ _ _ _ => trivial⟩⟩

/-- **An acceptance from the states of an invariant is an acceptance** (B1.7, P31, P33): of the
same configuration, for the judgments read from the states of the invariant, the invariant being
added to the exit states. -/
theorem AcceptedInv.accepted {cfg : Config I}
    (h : AcceptedInv Js R rdy S PC ks Posts Inv cfg) :
    Accepted (fun c => (Js c).under Inv) R rdy S PC ks (fun c e s => Posts c e s ∧ Inv s) cfg where
  cont := h.cont
  body := fun c th hth => by
    obtain ⟨hS, htr | hen | ⟨A, p, O, env, rfl, hd, hA, hO⟩⟩ := h.body c th hth
    · exact ⟨hS, .inl htr⟩
    · exact ⟨hS, .inr (.inl hen)⟩
    · exact ⟨hS, .inr (.inr ⟨_, p, O, env, rfl, hd.under (h.pres c), ⟨hA, h.entry⟩, hO⟩)⟩
  compat := fun c d hc hd hn s s' hg hi => ⟨(hg hi).1, h.compat c d hc hd hn s s' hi (hg hi).2⟩
  ends := fun c d hc hd hn o s s' hs hi =>
    ⟨h.pres d _ o s s' hi hs, h.ends c d hc hd hn o s s' hi hs⟩

/-- **Correction of the acceptance from the states of an invariant** (B1.7, P31, P33): the
statement of `accepted_sound`. From an accepted configuration, at the end of every run whose
observations are admissible, no context is in front of a request of class `reject` for every
observation, except possibly a context that has completed its body and is in front of its
context end. -/
theorem acceptedInv_sound {P : RealParams I} (hr : rdy) {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hacc : AcceptedInv Js R rdy S PC ks Posts Inv cfg)
    (hrun : ERun P R pol cfg tr cfg') (hdom : DomHyp Js cfg.st tr) (c : Nat)
    (hrej : cfg'.PendingReject c) : ∃ th, cfg'.thr c = some th ∧ Ended th :=
  accepted_sound hr hacc.accepted hrun (domHyp_under _ _ hdom) c hrej

end Generic

section Safe

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Ob : Type} {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop}
  {S : Nat → Prop} {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))}
  {Posts : Nat → APred (safeInterface pm ks L K T D)} {Inv : EState → Prop}

/-! ## The statements of the composition, from the states of an invariant (B1.8, P36, P37) -/

/-- **From a configuration accepted from the states of an invariant, a run of the instance is a
run of the safe instance** (B1.8, P36; B1.7, P31, P33): the statement of `accepted_transport`. -/
theorem acceptedInv_transport {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
      (cfg.image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hdom : DomHyp Js cfg.st (safeTrace pm tr)) (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol
        (cfg.image (safeMap pm ks L K T D)) (safeTrace pm tr)
        (cfg'.image (safeMap pm ks L K T D)) ∧
      SafeSteps pm ks L (obsRecs cfg.st tr) ∧
      ∀ c, (cfg'.image (safeMap pm ks L K T D)).PendingReject c →
        ∃ th, (cfg'.image (safeMap pm ks L K T D)).thr c = some th ∧ Ended th :=
  accepted_transport hr hacc.accepted hrun (domHyp_under _ _ hdom) hend

/-- **The hypothesis of composition from a configuration accepted from the states of an
invariant** (B1.8, P36, P37): the statement of `accepted_safeSteps`. -/
theorem acceptedInv_safeSteps {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hrun : ERun P (obsResult ks L K T D) pol cfg (tr₁ ++ tr₂) cfg')
    (hpre : SafeSteps pm ks L (obsRecs cfg.st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol cfg tr₁ m →
      AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) :
    SafeSteps pm ks L (obsRecs cfg.st (tr₁ ++ tr₂)) :=
  accepted_safeSteps hr hrun hpre fun m hm =>
    ⟨(hmid m hm).1.accepted, domHyp_under _ _ (hmid m hm).2.1, (hmid m hm).2.2⟩

/-- **Composition from a configuration accepted from the states of an invariant** (B1.8, P36,
P37; C51): the statement of `accepted_safeConcurrentTrace`, with its nine named premises on the
execution and its event graph. -/
theorem acceptedInv_safeConcurrentTrace {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop}
    (hr : rdy) {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat W} {ρ : StepEvents E}
    (hx : OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ)
    (htr : tr = tr₁ ++ tr₂)
    (hpre : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
      AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂))
    {A : AccessData G (oprojLabels tr) ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hConfinedExcl : ConfinedExcl ks
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr))
    (hConfinedHandoff : ConfinedHandoff ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hSynchronized : SyncOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hHandoff : HandoffOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G (oprojLabels tr) ρ) :
    SafeConcurrentTrace pm ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ A :=
  accepted_safeConcurrentTrace hr hx htr hpre
    (fun m hm => ⟨(hmid m hm).1.accepted, domHyp_under _ _ (hmid m hm).2.1, (hmid m hm).2.2⟩)
    hOrderLegal hStepOrders hUnitLeaf hConfinedExcl hConfinedHandoff hSynchronized hHandoff
    hLifetime hLockOrder

/-! ## The guarantee and the rely read from the rights (B1.7, P33) -/

/-- **`compat` holds for the guarantee and the rely read from the rights** (B1.7, P33): the
guarantee of a context is within the rely of every other context, in every state. -/
theorem relyOf_compat (c d : Nat) (hdc : d ≠ c) (s s' : EState) (h : GuarOf d s s') :
    RelyOf c s s' :=
  .of_guar hdc h

/-- **`ends` holds from the states of the kernel invariant** (B1.7, P33; C7, C20): the context
end of a context is within the rely of every other context. Under `DDSound` (Spec 1 §80). -/
theorem relyOf_ends (hdd : DDSound ks.toK) (c d : Nat) (hdc : d ≠ c)
    (o : (safeInterface pm ks L K T D).Obs (safeInterface pm ks L K T D).finishReq)
    (s s' : EState) (hk : KInvCA s.1.1)
    (h : (safeInterface pm ks L K T D).step (safeInterface pm ks L K T D).finishReq d o s s') :
    RelyOf c s s' :=
  .of_guar hdc (guar_terminate hdd h.1.2.1 hk)

/-- **Every step of the safe instance keeps the kernel invariant** (C20; Spec 1 §80). -/
theorem kInvCA_pres (hdd : DDSound ks.toK) (c : Nat) (r : EReq) (o : OObs ks K r)
    (s s' : EState) (hk : KInvCA s.1.1)
    (h : (safeInterface pm ks L K T D).step r c o s s') : KInvCA s'.1.1 :=
  lstep_kInvCA hdd h.1.2.1 hk

end Safe

end Ern.ControlFlow
