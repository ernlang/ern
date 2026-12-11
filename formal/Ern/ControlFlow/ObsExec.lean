import Ern.ControlFlow.ObsResults

/-!
# Evaluation model with two content regimes: pre-executions, projection, executions

Exploratory formalization of the design text, sections B1.1.8, B1.4.1.3 and B1.8 (P35). The design
text is not normative; the frozen specifications prevail.

* `obsInit`, `OPreExec` (B1.1.8; B1.8, P35): the initial configuration of a program and the
  pre-executions of the instance, prefixes and pending configurations included.
* `oprojLabels`, `oproj_lrun` (B1.4.1.3): the projection of a run is a run of the reference
  machine; the reference label of a step is the label of milestone 2 for the same request and the
  `Atomic` components of its observation.
* `ObsRec`, `obsRecs`, `OChain` (B1.1.8): the operation steps of a trace with their request,
  observation and states; `ObsRec.toE` forgets the `Synchronized` components.
* `oNamed`, `OExecution`, `TypedObs` (B1.1.8; B1.8, P35): an execution is a pre-execution, an
  `EventConsistent` graph with a finite causal past and the correspondence of the reference on
  the projection. The typed executions are those of the raw instance whose observation components
  are all valid.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}

/-! ## Pre-executions (B1.1.8; B1.8, P35) -/

/-- The initial configuration of a program on the instance (B1.1.8; C3): the initial state of the
reference for the statics, empty registers, a store, and the initial context alone, running the
program in frame 0. -/
def obsInit (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (statics : Statics) (V₀ : VStore) (p : Prog (obsInterface ks L K T D)) :
    Config (obsInterface ks L K T D) :=
  Config.init (I := obsInterface ks L K T D) ((SC.ofS3 (S3.init statics), [], []), V₀) 0 p

/-- A pre-execution of a program on the instance (B1.1.8; B1.8, P35): a run from its initial
configuration. Prefixes and configurations with a pending request, of any class, are included;
neither a safety restriction, nor a provenance of the observed values, nor the absence of
`reject` enters it. -/
def OPreExec (P : RealParams (obsInterface ks L K T D)) (R : ResultFn (obsInterface ks L K T D))
    (pol : TrapPolicy) (statics : Statics) (V₀ : VStore) (p : Prog (obsInterface ks L K T D))
    (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D)))
    (cfg : Config (obsInterface ks L K T D)) : Prop :=
  ERun P R pol (obsInit ks L K T D statics V₀ p) tr cfg

/-! ## Projection onto the reference machine (B1.4.1.3) -/

/-- The label of the reference machine of a step of a trace (B1.4.1.3): for an operation step,
the label of milestone 2 for the same request and the `Atomic` components of the observation. The
reference machine does not see the `Synchronized` components. -/
def oLabelOf : StepLabel (obsInterface ks L K T D) → Option Label
  | .op c r o _ => some (eLabel r c o.1)
  | .ctl _ => none
  | .fail _ _ _ => none

/-- The projection of a run (B1.4.1.3): the labels of its operation steps. -/
def oprojLabels
    (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))) :
    List Label :=
  tr.filterMap fun x => oLabelOf x.1

variable {P : RealParams (obsInterface ks L K T D)} {R : ResultFn (obsInterface ks L K T D)}

/-- **B1.4.1.3**: the projection of a run of the instance is a run of the reference machine,
`LRun ks L`, between the inherited states, with the labels of its operation steps. It does not
depend on the realization parameters, on the result function nor on the policy. Fragment: every
run, from every configuration, hence every pre-execution. -/
theorem oproj_lrun {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : LRun ks L cfg.st.1 (oprojLabels tr) cfg'.st.1 := by
  induction h with
  | nil => exact .nil
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      rw [← e]; exact ih
    | op c r o w => exact .cons hs.2.op_state.2.1 ih

/-! ## The operation steps of a trace (B1.1.8) -/

/-- An operation step of a trace (B1.1.8): its context, request and observation, the state before
and the state after. -/
structure ObsRec (ks : KShared) (K : TyContract) where
  ctx : Nat
  req : EReq
  obs : OObs ks K req
  pre : EState
  post : EState

/-- The step with the `Atomic` components of its observation only: the record of milestone 2 that
the reference machine sees. -/
def ObsRec.toE (x : ObsRec ks K) : OpStep ks K := ⟨x.ctx, x.req, x.obs.1, x.pre, x.post⟩

/-- The operation steps of a trace from the state `st`, in the order of the trace. -/
def obsRecs : EState →
    List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D)) →
    List (ObsRec ks K)
  | _, [] => []
  | st, (.op c r o _, cfg) :: tr => ⟨c, r, o, st, cfg.st⟩ :: obsRecs cfg.st tr
  | _, (.ctl _, cfg) :: tr => obsRecs cfg.st tr
  | _, (.fail _ _ _, cfg) :: tr => obsRecs cfg.st tr

/-- The labels of the operation steps of a trace are its projection. -/
theorem obsRecs_labels (st : EState)
    (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))) :
    (obsRecs st tr).map (fun x => eLabel x.req x.ctx x.obs.1) = oprojLabels tr := by
  induction tr generalizing st with
  | nil => rfl
  | cons x tr ih =>
    obtain ⟨l, cfg⟩ := x
    cases l with
    | op c r o w => simp only [obsRecs, List.map_cons, oprojLabels, List.filterMap_cons, oLabelOf];
                    exact congrArg _ (ih cfg.st)
    | ctl c => simpa only [obsRecs, oprojLabels, List.filterMap_cons, oLabelOf] using ih cfg.st
    | fail c r o => simpa only [obsRecs, oprojLabels, List.filterMap_cons, oLabelOf] using ih cfg.st

/-- A chain of successful steps of the instance from a state: each step starts in the state the
previous one reaches. -/
inductive OChain (L : MutexLayout) (T : TypeContracts) (D : DeferredV) :
    EState → List (ObsRec ks K) → Prop where
  | nil {st : EState} : OChain L T D st []
  | cons {x : ObsRec ks K} {xs : List (ObsRec ks K)} :
      ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post → OChain L T D x.post xs →
      OChain L T D x.pre (x :: xs)

/-- The operation steps of a run form a chain from its first state. -/
theorem obsRecs_chain {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : OChain L T D cfg.st (obsRecs cfg.st tr) := by
  induction h with
  | nil => exact .nil
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      simp only [obsRecs]; rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      simp only [obsRecs]; rw [← e]; exact ih
    | op c r o w => exact .cons (x := ⟨c, r, o, cfg.st, cfg₁.st⟩) hs.2.op_state ih

/-- The step of rank `i` of a chain is a successful step of the instance. -/
theorem OChain.step_at {st : EState} {xs : List (ObsRec ks K)} (h : OChain L T D st xs) {i : Nat}
    {x : ObsRec ks K} (hx : xs[i]? = some x) :
    ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post := by
  induction h generalizing i with
  | nil => cases hx
  | @cons y ys hs _ ih =>
    cases i with
    | zero => cases hx; exact hs
    | succ j => exact ih hx

/-- The named states of a list of operation steps from the state `st₀` (B1.1.8): state `i` is the
inherited state before step `i`, and the last one the state the steps reach. -/
def oNamed (st₀ : EState) (steps : List (ObsRec ks K)) : Nat → RefState :=
  eNamed st₀ (steps.map ObsRec.toE)

/-- The first named state of a chain is the inherited state it starts from. -/
theorem oNamed_zero {st : EState} {xs : List (ObsRec ks K)} (h : OChain L T D st xs) :
    oNamed st xs 0 = st.1 := by
  cases h with
  | nil => rfl
  | cons _ _ => rfl

/-- **B1.1.8; C4**: each step of a chain of the instance is a labelled step of the reference, on
the projected label, between the named states. -/
theorem ochain_lstep {st₀ : EState} {steps : List (ObsRec ks K)} (h : OChain L T D st₀ steps) :
    ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep ks L lbl (oNamed st₀ steps i) (oNamed st₀ steps (i + 1)) := by
  induction h with
  | nil => intro i lbl hl; cases hl
  | @cons x xs hs hr ih =>
    intro i lbl hl
    cases i with
    | zero =>
      have e : oNamed x.pre (x :: xs) 1 = oNamed x.post xs 0 := rfl
      cases hl
      rw [e, oNamed_zero hr]
      exact hs.2.1
    | succ j => exact ih j lbl hl

/-- Two families of named states that start from the same state and take the labelled steps of
the same labels are equal up to the end of the labels: the labelled step is deterministic
(`lstep_det`). -/
theorem named_unique {σ σ' : Nat → RefState} {lbls : List Label} (h0 : σ 0 = σ' 0)
    (h : ∀ i lbl, lbls[i]? = some lbl → LStep ks L lbl (σ i) (σ (i + 1)))
    (h' : ∀ i lbl, lbls[i]? = some lbl → LStep ks L lbl (σ' i) (σ' (i + 1))) :
    ∀ i, i ≤ lbls.length → σ i = σ' i := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have hlt : j < lbls.length := hj
    have e := ih (Nat.le_of_lt hlt)
    have s₁ := h j lbls[j] (List.getElem?_eq_getElem hlt)
    have s₂ := h' j lbls[j] (List.getElem?_eq_getElem hlt)
    rw [e] at s₁
    exact lstep_det s₁ s₂

/-! ## Executions and typed observations (B1.1.8; B1.8, P35) -/

/-- **An execution of the instance** (B1.1.8; B1.8, P35): a pre-execution, an event graph that is
`EventConsistent` (C34) and has a finite causal past, and the correspondence of the reference
(C26–C28) between the projection of the pre-execution and the graph. Nothing else enters it:
neither `SafeConcurrentTrace`, nor a justification of the observed values, nor the absence of
`reject`. The executions of the design text are those of the raw instance, on `rawK K`. -/
structure OExecution {E U S : Type} (P : RealParams (obsInterface ks L K T D))
    (R : ResultFn (obsInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (obsInterface ks L K T D))
    (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D)))
    (cfg : Config (obsInterface ks L K T D)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop where
  pre : OPreExec P R pol statics V₀ p tr cfg
  consistent : G.EventConsistent
  finitePast : G.FiniteCausalPast
  corresponds : Corresponds G
    (oNamed (obsInit ks L K T D statics V₀ p).st
      (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
    (oprojLabels tr) ρ

/-- The observation components of a step all satisfy `Φ`: the `Atomic` and the `Synchronized`
components of an ordinary read, the observed value of a `readShared`, an RMW or a
compare-and-exchange. -/
def ObsRec.ObsOK {K' : TyContract} (x : ObsRec ks K') (Φ : Nat → Nat → Prop) : Prop :=
  ∀ l v, x.req.obsAtO x.obs l = some v → Φ l v

/-- **Typed observations** (B1.8, P35): every observation component of the steps of a trace of
the raw instance is valid for `K`. The typed executions are the executions of the raw instance
that satisfy it; no provenance of the values enters it. -/
def TypedObs (K : TyContract) (steps : List (ObsRec ks (rawK K))) : Prop :=
  ∀ x ∈ steps, x.ObsOK fun l v => K.Valid (K.tyOf l) v

end Ern.ControlFlow
