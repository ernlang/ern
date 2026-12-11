import Ern.ControlFlow.ObsImage
import Ern.ControlFlow.SafeInstance

/-!
# Composition of the safety

Exploratory formalization of the design text of the evaluation model, section B1.8 (P37). The
design text is not normative; the frozen specifications prevail.

* `SafeSteps`: the explicit hypothesis of composition: every operation step of a trace satisfies
  the restrictions of the safe abstract interface. `safeRecs_chain`: the operation steps of a
  run of the safe instance satisfy it.
* `safeSteps_iff_fields`: on a chain of steps, `SafeSteps` is the three conditions of
  `SafeConcurrentTrace` that are stated step by step: `EncapRun`, `OrdinaryAtomicOK` and
  `InheritedLegal` (C51 items 1, 2(b), 2(e)).
* `safeConcurrentTrace_of_chain`, `safeConcurrentTrace_of_exec`: the composition. The fields
  `run`, `ordinary` and `inherited` are deduced; `consistent` and `finitePast` come from the
  execution; `lifecycle` comes from the correspondence (`Corresponds.lifecycle`); each of the
  nine other fields is a named premise.
* `exec_no_race`: with the correspondence premises of the reference, an execution that
  satisfies the premises of the composition has no data race (`no_race`; C52).
* `ProtocolContract`: a named contract of an abstraction for the non-exclusive conflicts on
  `Synchronized` leaves, with its entry hypotheses, its effect and its independent proof;
  `ProtocolContract.synchronized` gives the premise `synchronized` of the composition from the
  entry hypotheses. `exchangeContract`: the contract of an exchange, `po?; sw; po?`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The hypothesis of composition (B1.8, P37; B1.4.1.2) -/

/-- **The hypothesis of composition** (B1.8, P37): every operation step of the list satisfies
the restrictions `SafeRestr` of the safe abstract interface on its inherited transition: the
steps are successful steps of the safe instance. -/
def SafeSteps (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) {K : TyContract}
    (steps : List (ObsRec ks K)) : Prop :=
  ∀ x ∈ steps, SafeRestr pm ks L x.pre.1 (eLabel x.req x.ctx x.obs.1) x.post.1

/-- The named states around the step of rank `i` of a chain are the inherited states before and
after it. -/
theorem ochain_named {st₀ : EState} {steps : List (ObsRec ks K)} (h : OChain L T D st₀ steps) :
    ∀ i x, steps[i]? = some x →
      oNamed st₀ steps i = x.pre.1 ∧ oNamed st₀ steps (i + 1) = x.post.1 := by
  induction h with
  | nil => intro i x hx; cases hx
  | @cons y ys _ hr ih =>
    intro i x hx
    cases i with
    | zero =>
      have hy : y = x := Option.some.inj hx
      subst hy
      have e : oNamed y.pre (y :: ys) 1 = oNamed y.post ys 0 := rfl
      exact ⟨rfl, e.trans (oNamed_zero hr)⟩
    | succ j => exact ih j x hx

/-- **B1.8, P37; C51 items 1, 2(b), 2(e)**: on a chain of steps of the instance, the hypothesis
of composition is the three conditions of `SafeConcurrentTrace` that are stated step by step. -/
theorem safeSteps_iff_fields {pm : ProviderMeta} {st₀ : EState} {steps : List (ObsRec ks K)}
    (hch : OChain L T D st₀ steps) :
    SafeSteps pm ks L steps ↔
      (EncapRun pm ks L (oNamed st₀ steps) (steps.map fun x => eLabel x.req x.ctx x.obs.1) ∧
        OrdinaryAtomicOK ks (oNamed st₀ steps)
          (steps.map fun x => eLabel x.req x.ctx x.obs.1) ∧
        InheritedLegal ks (steps.map fun x => eLabel x.req x.ctx x.obs.1)) := by
  have key : ∀ i (h : i < (steps.map fun x => eLabel x.req x.ctx x.obs.1).length),
      ∃ x, steps[i]? = some x ∧
        (steps.map fun x => eLabel x.req x.ctx x.obs.1)[i] = eLabel x.req x.ctx x.obs.1 ∧
        oNamed st₀ steps i = x.pre.1 ∧ oNamed st₀ steps (i + 1) = x.post.1 := by
    intro i h
    have hi : i < steps.length := by simpa using h
    refine ⟨steps[i], List.getElem?_eq_getElem hi, by simp, ?_⟩
    exact ochain_named hch i steps[i] (List.getElem?_eq_getElem hi)
  constructor
  · intro hs
    refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
    · obtain ⟨x, hx, hl, h0, h1⟩ := key i h
      rw [hl, h0, h1]
      exact ⟨(hs x (List.mem_of_getElem? hx)).1, (hch.step_at hx).2.1⟩
    · obtain ⟨x, hx, hl, h0, -⟩ := key i h
      rw [hl, h0]
      exact (hs x (List.mem_of_getElem? hx)).2.1
    · obtain ⟨x, hx, hl, -, -⟩ := key i h
      rw [hl]
      exact (hs x (List.mem_of_getElem? hx)).2.2
  · rintro ⟨hrun, hord, hinh⟩ x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h : i < (steps.map fun x => eLabel x.req x.ctx x.obs.1).length := by simpa using hi
    obtain ⟨y, hy, hl, h0, h1⟩ := key i h
    have e : y = steps[i] := Option.some.inj (hy.symm.trans (List.getElem?_eq_getElem hi))
    subst e
    have r := (hrun i h).1
    have o := hord i h
    have n := hinh i h
    rw [hl] at r o n
    rw [h0] at r o
    rw [h1] at r
    exact ⟨r, o, n⟩

/-- The hypothesis of composition on a chain is that its steps are successful steps of the safe
instance (B1.4.1.2). -/
theorem safeSteps_iff_safeObsStep {pm : ProviderMeta} {st₀ : EState}
    {steps : List (ObsRec ks K)} (hch : OChain L T D st₀ steps) :
    SafeSteps pm ks L steps ↔
      ∀ x ∈ steps, SafeObsStep pm ks L K T D x.req x.ctx x.obs x.pre x.post :=
  ⟨fun hs x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨hch.step_at (List.getElem?_eq_getElem hi), hs _ hx⟩,
    fun h x hx => (h x hx).2⟩

/-- **B1.8, P36, P37**: the hypothesis of composition does not depend on the level of the
observations: a typed list of steps satisfies it exactly when its raw image does. -/
theorem safeSteps_image {pm : ProviderMeta} {steps' : List (ObsRec ks K)}
    {steps : List (ObsRec ks (rawK K))} (h : OImageList steps' steps) :
    SafeSteps pm ks L steps' ↔ SafeSteps pm ks L steps := by
  induction h with
  | nil => exact ⟨fun _ _ hx => (by cases hx), fun _ _ hx => (by cases hx)⟩
  | @cons x' x xs' xs hx _ ih =>
    obtain ⟨-, -, hpre, hpost, hl, -, -⟩ := hx
    have e : SafeRestr pm ks L x'.pre.1 (eLabel x'.req x'.ctx x'.obs.1) x'.post.1 ↔
        SafeRestr pm ks L x.pre.1 (eLabel x.req x.ctx x.obs.1) x.post.1 := by
      rw [hpre, hpost, hl]
    constructor
    · intro hs y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact e.1 (hs x' List.mem_cons_self)
      · exact ih.1 (fun z hz => hs z (List.mem_cons_of_mem _ hz)) y hy
    · intro hs y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact e.2 (hs x List.mem_cons_self)
      · exact ih.2 (fun z hz => hs z (List.mem_cons_of_mem _ hz)) y hy

/-- The three conditions of `SafeConcurrentTrace` stated step by step, on the named states and
the projection of a pre-execution, give the hypothesis of composition. -/
theorem safeSteps_of_fields {pm : ProviderMeta} {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hrun : ERun P R pol cfg tr cfg')
    (h₁ : EncapRun pm ks L (oNamed cfg.st (obsRecs cfg.st tr)) (oprojLabels tr))
    (h₂ : OrdinaryAtomicOK ks (oNamed cfg.st (obsRecs cfg.st tr)) (oprojLabels tr))
    (h₃ : InheritedLegal ks (oprojLabels tr)) : SafeSteps pm ks L (obsRecs cfg.st tr) := by
  refine (safeSteps_iff_fields (obsRecs_chain hrun)).2 ?_
  rw [obsRecs_labels]
  exact ⟨h₁, h₂, h₃⟩

/-! ## The composition (B1.8, P37; C51) -/

/-- **Composition on a chain of steps** (B1.8, P37; C51). For a chain of steps of the instance
that satisfies the hypothesis of composition, an event graph that is `EventConsistent` with a
finite causal past, and a correspondence: under one named premise for each of the nine fields
`orderLegal`, `stepOrders`, `unitLeaf`, `confinedExcl`, `confinedHandoff`, `synchronized`,
`handoff`, `lifetime` and `lockOrder`, the execution is a `SafeConcurrentTrace`. The fields
`run`, `ordinary` and `inherited` are deduced from the hypothesis of composition, and
`lifecycle` from the correspondence. No premise mentions a justification of the observed
values, an order between the trace and `hb`, or the conclusion. -/
theorem safeConcurrentTrace_of_chain {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {st₀ : EState}
    {steps : List (ObsRec ks K)} {lbls : List Label}
    (hl : (steps.map fun x => eLabel x.req x.ctx x.obs.1) = lbls)
    (hch : OChain L T D st₀ steps) (hs : SafeSteps pm ks L steps) (hcons : G.EventConsistent)
    (hfin : G.FiniteCausalPast) (hcor : Corresponds G (oNamed st₀ steps) lbls ρ)
    {A : AccessData G lbls ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc (oNamed st₀ steps) lbls G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc (oNamed st₀ steps) lbls G ρ)
    (hConfinedExcl : ConfinedExcl ks (oNamed st₀ steps) lbls)
    (hConfinedHandoff : ConfinedHandoff ks L Rc (oNamed st₀ steps) lbls G ρ)
    (hSynchronized : SyncOrdered ks L Rc (oNamed st₀ steps) lbls G ρ)
    (hHandoff : HandoffOrdered ks L Rc (oNamed st₀ steps) lbls G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G lbls ρ) :
    SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) lbls G ρ A := by
  subst hl
  obtain ⟨hrun, hord, hinh⟩ := (safeSteps_iff_fields hch).1 hs
  exact ⟨hrun, hcons, hfin, hord, hOrderLegal, hStepOrders, hUnitLeaf, hConfinedExcl,
    hConfinedHandoff, hSynchronized, hinh, hHandoff, hLifetime, hcor.lifecycle, hLockOrder⟩

/-- **Composition on an execution** (B1.8, P37; C51). An execution of the instance whose
operation steps satisfy the hypothesis of composition is a `SafeConcurrentTrace` under the nine
named premises of `safeConcurrentTrace_of_chain`: `consistent`, `finitePast` and the
correspondence come from the execution. -/
theorem safeConcurrentTrace_of_exec {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {P : RealParams (obsInterface ks L K T D)} {R : ResultFn (obsInterface ks L K T D)}
    {pol : TrapPolicy} {statics : Statics} {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat S}
    {ρ : StepEvents E} (hx : OExecution P R pol statics V₀ p tr cfg G ρ)
    (hs : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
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
  safeConcurrentTrace_of_chain (obsRecs_labels _ tr) (obsRecs_chain hx.pre) hs hx.consistent
    hx.finitePast hx.corresponds hOrderLegal hStepOrders hUnitLeaf hConfinedExcl hConfinedHandoff
    hSynchronized hHandoff hLifetime hLockOrder

/-! ## The operation steps of a run of the safe instance (B1.4.1.2) -/

section Safe

variable {pm : ProviderMeta} [DecidablePred ks.toK.SharedMutable]

/-- The operation steps of a trace of the safe instance from the state `st`, in the order of
the trace. -/
def safeRecs : EState →
    List (StepLabel (safeInterface pm ks L K T D) × Config (safeInterface pm ks L K T D)) →
    List (ObsRec ks K)
  | _, [] => []
  | st, (.op c r o _, cfg) :: tr => ⟨c, r, o, st, cfg.st⟩ :: safeRecs cfg.st tr
  | _, (.ctl _, cfg) :: tr => safeRecs cfg.st tr
  | _, (.fail _ _ _, cfg) :: tr => safeRecs cfg.st tr

/-- **B1.4.1.2**: the operation steps of a run of the safe instance form a chain of steps of the
instance and satisfy the hypothesis of composition. -/
theorem safeRecs_chain {P : RealParams (safeInterface pm ks L K T D)}
    {R : ResultFn (safeInterface pm ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (safeInterface pm ks L K T D)}
    {tr : List (StepLabel (safeInterface pm ks L K T D) × Config (safeInterface pm ks L K T D))}
    (h : ERun P R pol cfg tr cfg') :
    OChain L T D cfg.st (safeRecs cfg.st tr) ∧ SafeSteps pm ks L (safeRecs cfg.st tr) := by
  induction h with
  | nil => exact ⟨.nil, fun _ hx => by cases hx⟩
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      simp only [safeRecs]; rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      simp only [safeRecs]; rw [← e]; exact ih
    | op c r o w =>
      have hst : SafeObsStep pm ks L K T D r c o cfg.st cfg₁.st := hs.2.op_state
      refine ⟨.cons (x := ⟨c, r, o, cfg.st, cfg₁.st⟩) hst.1 ih.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hst.2
      · exact ih.2 x hx

end Safe

/-! ## Absence of data race (C52) -/

/-- **C52** (`no_race`): an execution of the instance from the initial state of the reference
that satisfies the hypothesis and the nine premises of the composition, the correspondence
premises Q1 to Q3 of the reference and `CtlAtomic`, has no data race. The theorem of the
reference does not use Q4. -/
theorem exec_no_race {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {P : RealParams (obsInterface ks L K T D)} {R : ResultFn (obsInterface ks L K T D)}
    {pol : TrapPolicy} {statics : Statics} {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat S}
    {ρ : StepEvents E} {A : AccessData G (oprojLabels tr) ρ} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) (hx : OExecution P R pol statics V₀ p tr cfg G ρ)
    (hS : SafeConcurrentTrace pm ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ A)
    (hq1 : CorrQ1 G (oprojLabels tr) ρ A)
    (hq2 : CorrQ2 ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ A)
    (hq3 : CorrQ3 A)
    (h12 : CtlAtomic ks L
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr))
    (a d : E) : ¬ G.Race a d :=
  no_race hdd hst (oNamed_zero (obsRecs_chain hx.pre)) hx.corresponds hS hq1 hq2 hq3 h12 a d

/-! ## Protocol contracts (B1.8, P37; C51 item 2(d)) -/

/-- **A named protocol contract** (B1.8, P37; C51 item 2(d), C44): the contract of an abstraction
for the non-exclusive conflicts on `Synchronized` leaves. `Entry` is its entry hypotheses on an
execution; `Effect` is the synchronization it establishes between two events; `applies` and
`orders` are its independent proof, for every execution and every graph: under the entry
hypotheses, the events of two steps in a non-exclusive conflict on a `Synchronized` leaf receive
the effect in one direction or the other, and the effect is an order of `hb`. The proof is a
field of the contract: recording the name of a contract does not give it. -/
structure ProtocolContract (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) : Type 1 where
  /-- The name under which the obligation is recorded. -/
  name : Nat
  /-- The entry hypotheses, on an execution. -/
  Entry : {E U V S : Type} → (Nat → RefState) → List Label → Events.Graph E Nat U V S →
    StepEvents E → Prop
  /-- The effect: the synchronization between two events. -/
  Effect : {E U V S : Type} → Events.Graph E Nat U V S → E → E → Prop
  /-- Under the entry hypotheses, a non-exclusive conflict on a `Synchronized` leaf receives the
  effect. -/
  applies : ∀ {E U V S : Type} {σ : Nat → RefState} {lbls : List Label}
    {G : Events.Graph E Nat U V S} {ρ : StepEvents E}, Entry σ lbls G ρ →
    ∀ i j x y, ConflictPair ks L Rc σ lbls i j x y → ¬ ExclusivePair ks σ lbls i j x y →
      SyncLeaf ks x.leaf → ∀ a d, ρ.ev i = some a → ρ.ev j = some d →
        Effect G a d ∨ Effect G d a
  /-- The effect is an order of `hb` (C33). -/
  orders : ∀ {E U V S : Type} {G : Events.Graph E Nat U V S} {a d : E}, Effect G a d → G.HB a d

/-- **B1.8, P37; C51 item 2(d)**: a protocol contract whose entry hypotheses hold on an
execution gives the premise `synchronized` of the composition for it. -/
theorem ProtocolContract.synchronized {E U V S : Type} {Rc : CtlOrders}
    (c : ProtocolContract ks L Rc) {σ : Nat → RefState} {lbls : List Label}
    {G : Events.Graph E Nat U V S} {ρ : StepEvents E} (h : c.Entry σ lbls G ρ) :
    SyncOrdered ks L Rc σ lbls G ρ := fun i j x y hp hne hs a d ha hd =>
  (c.applies h i j x y hp hne hs a d ha hd).imp c.orders c.orders

/-- The effect of an exchange (C32, C33): an edge of `sw` between an event that is `a` or after
it for `po` and an event that is `d` or before it for `po`. -/
def Exchange {E U V S : Type} (G : Events.Graph E Nat U V S) (a d : E) : Prop :=
  ∃ b e, (a = b ∨ G.po a b) ∧ G.SW b e ∧ (e = d ∨ G.po e d)

instance {E U V S : Type} [Enum E] [DecidableEq E] [DecidableEq U] [DecidableEq V]
    (G : Events.Graph E Nat U V S) [DecidableRel G.po] [DecidableRel G.rf] [DecidableRel G.mo]
    (a d : E) : Decidable (Exchange G a d) := by
  unfold Exchange; infer_instance

/-- An exchange orders its two events by `hb` (C33). -/
theorem exchange_hb {E U V S : Type} {G : Events.Graph E Nat U V S} {a d : E}
    (h : Exchange G a d) : G.HB a d := by
  obtain ⟨b, e, hab, hsw, hed⟩ := h
  have h₁ : G.HB a e := by
    rcases hab with rfl | hab
    · exact .single (.inr hsw)
    · exact G.hb_trans (.single (.inl hab)) (.single (.inr hsw))
  rcases hed with rfl | hed
  · exact h₁
  · exact G.hb_trans h₁ (.single (.inl hed))

/-- The entry hypotheses of the contract of an exchange (C44): the events of two steps in a
non-exclusive conflict on a `Synchronized` leaf are separated by an exchange. They say nothing
of `hb`. -/
def ExchangeEntry {E U V S : Type} (ks : KShared) (L : MutexLayout) (Rc : CtlOrders)
    (σ : Nat → RefState) (lbls : List Label) (G : Events.Graph E Nat U V S) (ρ : StepEvents E) :
    Prop :=
  ∀ i j x y, ConflictPair ks L Rc σ lbls i j x y → ¬ ExclusivePair ks σ lbls i j x y →
    SyncLeaf ks x.leaf → ∀ a d, ρ.ev i = some a → ρ.ev j = some d →
      Exchange G a d ∨ Exchange G d a

/-- **The contract of an exchange** (B1.8, P37; C32, C44; C51 item 2(d)). -/
def exchangeContract (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) (name : Nat) :
    ProtocolContract ks L Rc where
  name := name
  Entry := ExchangeEntry ks L Rc
  Effect := Exchange
  applies := fun h => h
  orders := exchange_hb

end Ern.ControlFlow
