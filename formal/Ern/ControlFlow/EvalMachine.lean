import Ern.ControlFlow.Status
import Ern.ControlFlow.Scope

/-!
# Evaluation model: the step relation with results

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.1, B1.4.1.3
and B1.4.1.5. The design text is not normative; the frozen specifications prevail.

The kernel step of the control infrastructure (`KStep`) binds the value of the observation of an
operation or the identity of a created context. An evaluation needs more: a content read from the
logical store, the identity an operation creates, a value with a status (B1.4.1.3). This module
states a step relation, `EStep`, on the same configurations, control states and labels, where an
operation step binds the result a function gives it.

* `Res` (B1.4.1.3): what an operation returns: nothing, identities, values, or a value and a
  status.
* `ResultFn`: the result of a successful step, a function of the request, the context, the
  observation, the state and its successor. On an interface whose state holds the logical store,
  these are all the inputs of B1.4.1.3.
* `Thread.resStep` (B1.4.1.3): the control state after a successful step, with its result bound.
* `EStep`, `EStepP`, `ERun`: the step relation, the step under a policy for the scope of a trap
  (B1.2.8), runs. Control steps and failure steps are those of `KStep`.
* `EStep.toKStep`, `KStep.toEStep`: a context has a step of one relation exactly when it has a step
  of the other, with the same label and the same resulting state of the interface. The statements
  of the control infrastructure on the absence of a step therefore apply to `EStep`.
* `estep_iff_kstep`: with the result function `m1Result`, `EStep` is `KStep`.

Everything here is stated for every interface.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Results (B1.4.1.3) -/

/-- What the successful step of an operation returns to the control state (B1.4.1.3): nothing;
the identities its effect creates; values, one component for each leaf read, absent when the
logical store has no content for the leaf; a value and a status. A result holds no resource: it is
a designation or a content, never a right (B1.4.1.1). -/
inductive Res where
  | none
  | ids (ns : List Nat)
  | vals (vs : List (Option Nat))
  | valStatus (v : Nat) (b : Bool)
deriving DecidableEq, Repr

/-- The components of a result, in order. -/
def Res.comps : Res → List (Option Nat)
  | .none => []
  | .ids ns => ns.map some
  | .vals vs => vs
  | .valStatus v b => [some v, some (if b then 1 else 0)]

/-- The environment with the components bound to consecutive variables from `x`; an absent
component binds nothing. -/
def Env.bindList : Env → Nat → List (Option Nat) → Env
  | e, _, [] => e
  | e, x, none :: vs => Env.bindList e (x + 1) vs
  | e, x, some v :: vs => Env.bindList (e.set x v) (x + 1) vs

/-- The optional binding of a result (B1.4.1.3): its components are bound to consecutive variables
from the given one. -/
def Env.bindRes (e : Env) : Option Nat → Res → Env
  | none, _ => e
  | some x, res => e.bindList x res.comps

/-- The result of a successful step (B1.4.1.3, B1.4.1.5): a function of the request, the context,
the observation, the state and its successor. -/
abbrev ResultFn (I : OpInterface) := (r : I.Req) → Nat → I.Obs r → I.State → I.State → Res

/-! ## The control state after a successful step (B1.4.1.3) -/

/-- The control state after the successful step of the request it is in front of, with its result
(B1.3.8, B1.4.1.3): an operation completes and binds its result; an entered `frame` runs its body;
the exit of a `frame` lets the completion or the transfer continue; a creator completes and binds
its result. The constructs are those of the control infrastructure; a `frame` has no variable to
bind a result to. -/
def Thread.resStep (th : Thread I) (res : Res) : Thread I :=
  match th.focus with
  | .run p =>
    match p with
    | .op _ _ x _ => { th with focus := .ret, env := th.env.bindRes x res }
    | .frame _ _ body => { th with focus := .run body, kont := .frame :: th.kont }
    | .spawn _ _ _ x => { th with focus := .ret, env := th.env.bindRes x res }
    | .skip => th
    | .seq _ _ => th
    | .ite _ _ _ => th
    | .loop _ => th
    | .xfer _ => th
    | .block _ _ => th
  | .ret =>
    match th.kont with
    | .frame :: k => { th with kont := k }
    | .finish :: k => { th with kont := k }
    | _ => th
  | .xfer _ =>
    match th.kont with
    | .frame :: k => { th with kont := k }
    | _ => th

/-- The control state after a successful step with a result is, its environment aside, the control
state `Thread.okStep` of the control infrastructure (B1.3.8). -/
theorem resStep_control (th : Thread I) (res : Res) (v id : Nat) :
    (th.resStep res).focus = (th.okStep v id).focus ∧
    (th.resStep res).kont = (th.okStep v id).kont ∧
    (th.resStep res).trapped = (th.okStep v id).trapped := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> exact ⟨rfl, rfl, rfl⟩
  | ret =>
    cases k with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons x k => cases x <;> exact ⟨rfl, rfl, rfl⟩
  | xfer t =>
    cases k with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons x k => cases x <;> exact ⟨rfl, rfl, rfl⟩

/-- B1.2.2: binding a result keeps the second form rule on the control state. -/
theorem resStep_scoped {th : Thread I} (hs : th.scoped = true) (res : Res) :
    (th.resStep res).scoped = true := by
  obtain ⟨h1, h2, -⟩ := resStep_control th res 0 0
  have := okStep_scoped hs 0 0
  unfold Thread.scoped at this ⊢
  rw [h1, h2]
  exact this

/-- The number of entered `frame`s after a successful step does not depend on the result. -/
theorem resStep_openFrames (th : Thread I) (res : Res) (v id : Nat) :
    openFrames (th.resStep res).kont = openFrames (th.okStep v id).kont := by
  rw [(resStep_control th res v id).2.1]

/-! ## Configurations and steps (B1.4.1.1, B1.4.1.3) -/

/-- The configuration after the successful step of the request of `c` with the result `res`
(B1.3.8, B1.4.1.3): the state is the successor the interface gives, the control of `c` advances
and binds the result, and a created context receives the identity the interface gives it and its
control state (C4). -/
def Config.afterRes (cfg : Config I) (c : Nat) (th : Thread I) (st' : I.State) (res : Res) :
    Config I :=
  ⟨st', (th.child.map fun u => (I.newCtx cfg.st, u)).toList ++
    setT c (th.resStep res) cfg.threads⟩

/-- The step relation with results (B1.4.1.1, B1.4.1.3), for the realization parameters `P` and
the result function `R`.

* `ctl`: a pure control step, that of `KStep`.
* `op`: an operation step: the request is of class `ok` (a successful step of the interface, and
  the request is not realization-fallible or its realization is available); the result of the
  step is bound.
* `fail`: a failure step, that of `KStep`.

The label of an operation step keeps the field `w` of the labels of the control infrastructure;
the value an operation writes is an operand of its request. -/
inductive EStep (P : RealParams I) (R : ResultFn I) : Config I → StepLabel I → Config I → Prop
    where
  | ctl {cfg cfg' : Config I} {c : Nat} {th : Thread I} :
      cfg.thr c = some th → th.head = .ctl → cfg' = cfg.setThr c th.ctlStep →
      EStep P R cfg (.ctl c) cfg'
  | op {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Option (Handler I)}
      {o : I.Obs r} {st' : I.State} {w : Nat} :
      cfg.thr c = some th → th.head = .req r h → I.step r c o cfg.st st' →
      (¬ P.fallible r ∨ P.avail r c cfg.st) → w = th.wval →
      cfg' = cfg.afterRes c th st' (R r c o cfg.st st') → EStep P R cfg (.op c r o w) cfg'
  | fail {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Handler I}
      {o : I.Obs r} :
      cfg.thr c = some th → th.head = .req r (some h) → P.Fail r c o cfg.st →
      cfg' = cfg.setThr c (th.failStep h) → EStep P R cfg (.fail c r o) cfg'

/-- A step with results under a policy for the scope of a trap (B1.2.8): a step from a
configuration that the policy does not stop. -/
def EStepP (P : RealParams I) (R : ResultFn I) (pol : TrapPolicy) (cfg : Config I)
    (l : StepLabel I) (cfg' : Config I) : Prop :=
  ¬ pol.Halts cfg ∧ EStep P R cfg l cfg'

/-- A run with results under a policy: a sequence of steps with its labels and the configurations
it reaches. -/
inductive ERun (P : RealParams I) (R : ResultFn I) (pol : TrapPolicy) :
    Config I → List (StepLabel I × Config I) → Config I → Prop where
  | nil {cfg : Config I} : ERun P R pol cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I} {tr : List (StepLabel I × Config I)} :
      EStepP P R pol cfg l cfg₁ → ERun P R pol cfg₁ tr cfg₂ →
      ERun P R pol cfg ((l, cfg₁) :: tr) cfg₂

variable {P : RealParams I} {R : ResultFn I}

/-- Appending a step to a run. -/
theorem ERun.snoc {pol : TrapPolicy} {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I}
    {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg₁)
    (hs : EStepP P R pol cfg₁ l cfg₂) : ERun P R pol cfg (tr ++ [(l, cfg₂)]) cfg₂ := by
  induction h with
  | nil => exact .cons hs .nil
  | cons hs' _ ih => exact .cons hs' (ih hs)

/-! ## Relation to the kernel step of the control infrastructure -/

/-- B1.3.8, B1.4.1.3: a step with results has, from the same configuration and with the same
label, a kernel step of the control infrastructure, to a configuration with the same state of the
interface. -/
theorem EStep.toKStep {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg') :
    ∃ cfg'', KStep P cfg l cfg'' ∧ cfg''.st = cfg'.st := by
  cases h with
  | ctl hth hh e => exact ⟨_, .ctl hth hh rfl, by rw [e]⟩
  | op hth hh hs hp hw e => exact ⟨_, .op hth hh hs hp hw rfl, by rw [e]; rfl⟩
  | fail hth hh hf e => exact ⟨_, .fail hth hh hf rfl, by rw [e]⟩

/-- B1.3.8, B1.4.1.3: a kernel step of the control infrastructure has, from the same
configuration and with the same label, a step with results, whatever the result function, to a
configuration with the same state of the interface. -/
theorem KStep.toEStep (R : ResultFn I) {cfg cfg' : Config I} {l : StepLabel I}
    (h : KStep P cfg l cfg') : ∃ cfg'', EStep P R cfg l cfg'' ∧ cfg''.st = cfg'.st := by
  cases h with
  | ctl hth hh e => exact ⟨_, .ctl hth hh rfl, by rw [e]⟩
  | op hth hh hs hp hw e => exact ⟨_, .op hth hh hs hp hw rfl, by rw [e]; rfl⟩
  | fail hth hh hf e => exact ⟨_, .fail hth hh hf rfl, by rw [e]⟩

/-- A configuration has no step with results under a policy exactly when it has no step of the
control infrastructure under it (B1.2.5): the statements on configurations without a step
(`noStepOf_iff`, `noStep_cases`) apply to the step relation with results. -/
theorem noEStep_iff {pol : TrapPolicy} {cfg : Config I} :
    (∀ l cfg', ¬ EStepP P R pol cfg l cfg') ↔ cfg.NoStep P pol := by
  constructor
  · intro h l cfg' hs
    obtain ⟨cfg'', he, -⟩ := hs.2.toEStep R
    exact h l cfg'' ⟨hs.1, he⟩
  · intro h l cfg' hs
    obtain ⟨cfg'', hk, -⟩ := hs.2.toKStep
    exact h l cfg'' ⟨hs.1, hk⟩

/-- The same, for the steps of one context (B1.2.5). -/
theorem noEStepOf_iff {pol : TrapPolicy} {cfg : Config I} {c : Nat} :
    (∀ l cfg', StepLabel.ctx l = c → ¬ EStepP P R pol cfg l cfg') ↔
      ∀ l cfg', StepLabel.ctx l = c → ¬ Step P pol cfg l cfg' := by
  constructor
  · intro h l cfg' hc hs
    obtain ⟨cfg'', he, -⟩ := hs.2.toEStep R
    exact h l cfg'' hc ⟨hs.1, he⟩
  · intro h l cfg' hc hs
    obtain ⟨cfg'', hk, -⟩ := hs.2.toKStep
    exact h l cfg'' hc ⟨hs.1, hk⟩

/-- The result function under which a step with results is a kernel step of the control
infrastructure (B1.3.8): the value of the observation, or, for a context creation, the identity
of the created context. -/
def m1Result (I : OpInterface) : ResultFn I :=
  fun r _ o st _ => if I.kind r = .create then .ids [I.newCtx st] else .ids [I.obsVal r o]

/-- The control state after a step with the result `m1Result` is the control state `okStep` of the
control infrastructure. -/
theorem resStep_m1 {th : Thread I} {r : I.Req} {h : Option (Handler I)} (hh : th.head = .req r h)
    (c : Nat) (o : I.Obs r) (st st' : I.State) :
    th.resStep (m1Result I r c o st st') = th.okStep (I.obsVal r o) (I.newCtx st) := by
  obtain ⟨f, k, env, tr⟩ := th
  cases tr with
  | true => simp [Thread.head] at hh
  | false =>
    cases f with
    | run p =>
      cases p with
      | op req w x hd =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        have hk : I.kind r = .plain := hh.1 ▸ (req env).2
        cases x <;> simp [Thread.resStep, Thread.okStep, m1Result, hk, Env.bindRes, Env.bind,
          Res.comps, Env.bindList]
      | spawn req hd body x =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        have hk : I.kind r = .create := hh.1 ▸ (req env).2
        cases x <;> simp [Thread.resStep, Thread.okStep, m1Result, hk, Env.bindRes, Env.bind,
          Res.comps, Env.bindList]
      | _ => rfl
    | ret =>
      cases k with
      | nil => rfl
      | cons x k => cases x <;> rfl
    | xfer t =>
      cases k with
      | nil => rfl
      | cons x k => cases x <;> rfl

/-- **B1.3.8, B1.4.1.3**: with the result function `m1Result`, the step relation with results is
the kernel step relation of the control infrastructure. Fragment: every interface. -/
theorem estep_iff_kstep {cfg cfg' : Config I} {l : StepLabel I} :
    EStep P (m1Result I) cfg l cfg' ↔ KStep P cfg l cfg' := by
  constructor
  · intro h
    cases h with
    | ctl hth hh e => exact .ctl hth hh e
    | fail hth hh hf e => exact .fail hth hh hf e
    | @op _ c th r hd o st' w hth hh hs hp hw e =>
      refine .op hth hh hs hp hw ?_
      rw [e]
      unfold Config.afterRes Config.afterOk
      rw [resStep_m1 hh]
  · intro h
    cases h with
    | ctl hth hh e => exact .ctl hth hh e
    | fail hth hh hf e => exact .fail hth hh hf e
    | @op _ c th r hd o st' w hth hh hs hp hw e =>
      refine .op hth hh hs hp hw ?_
      rw [e]
      unfold Config.afterRes Config.afterOk
      rw [resStep_m1 hh]

/-! ## Elementary facts on steps -/

/-- The context of a step has a control state. -/
theorem EStep.thr {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg') :
    ∃ th, cfg.thr l.ctx = some th := by
  obtain ⟨_, hk, -⟩ := h.toKStep
  exact hk.thr

/-- B1.3.5: the request of an operation step is of class `ok` in the control layer. -/
theorem EStep.op_ok {cfg cfg' : Config I} {c w : Nat} {r : I.Req} {o : I.Obs r}
    (h : EStep P R cfg (.op c r o w) cfg') : P.Ok r c o cfg.st := by
  obtain ⟨_, hk, -⟩ := h.toKStep
  exact hk.op_ok

/-- **B1.4.1.3**: the state of the interface after an operation step is the successor that the
interface gives to the request: binding the result of the step does not change it. Fragment: every
interface, every result function. -/
theorem EStep.op_state {cfg cfg' : Config I} {c w : Nat} {r : I.Req} {o : I.Obs r}
    (h : EStep P R cfg (.op c r o w) cfg') : I.step r c o cfg.st cfg'.st := by
  cases h with
  | op _ _ hs _ _ e => rw [e]; exact hs

/-- B1.3.4, B1.3.8: a step that is not an operation step leaves the state of the interface
unchanged. -/
theorem estep_ctl_state {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (hl : ¬ l.IsOp) : cfg'.st = cfg.st := by
  obtain ⟨cfg'', hk, e⟩ := h.toKStep
  rw [← e]
  exact kstep_ctl_state hk hl

/-- **B1.4.1.5**: a pure control step of context `c` is a function of the control state of `c`: it
replaces it by `Thread.ctlStep` of it, keeps the state of the interface, hence the inherited state
and the logical store, and keeps the control state of every other context. Fragment: every
interface. -/
theorem estep_ctl {cfg cfg' : Config I} {c : Nat} (h : EStep P R cfg (.ctl c) cfg') :
    ∃ th, cfg.thr c = some th ∧ cfg' = cfg.setThr c th.ctlStep ∧ cfg'.st = cfg.st ∧
      ∀ d, d ≠ c → cfg'.thr d = cfg.thr d := by
  cases h with
  | ctl hth _ e =>
    subst e
    exact ⟨_, hth, rfl, rfl, fun d hd => getT_setT_ne hd _⟩

/-- B1.2.8: a trapped context has no step with results. -/
theorem etrapped_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (ht : cfg.Trapped l.ctx) : False := by
  obtain ⟨_, hk, -⟩ := h.toKStep
  exact trapped_no_step hk ht

/-- B1.3.1: a context that waits legally has no step with results. -/
theorem elegalWait_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (hw : cfg.LegalWait l.ctx) : False := by
  obtain ⟨_, hk, -⟩ := h.toKStep
  exact legalWait_no_step hk hw

/-- B1.2.5: a context whose pending request is of class `reject` has no step with results. -/
theorem ependingReject_no_step {cfg cfg' : Config I} {l : StepLabel I}
    (h : EStep P R cfg l cfg') (hw : cfg.PendingReject l.ctx) : False := by
  obtain ⟨_, hk, -⟩ := h.toKStep
  exact pendingReject_no_step hk hw

/-- B1.2.8: under the reading `globalStop`, no context has a step with results once a context has
trapped; the configuration, hence every local component, is then unchanged. -/
theorem eglobalStop_no_step {cfg cfg' : Config I} {l : StepLabel I} (ht : cfg.SomeTrapped) :
    ¬ EStepP P R .globalStop cfg l cfg' :=
  fun h => h.1 ⟨rfl, ht⟩

/-- B1.2.8: under the reading `localStop`, the steps with results are those of `EStep`. -/
theorem elocalStop_step_iff {cfg cfg' : Config I} {l : StepLabel I} :
    EStepP P R .localStop cfg l cfg' ↔ EStep P R cfg l cfg' :=
  ⟨fun h => h.2, fun h => ⟨not_halts_localStop cfg, h⟩⟩

/-! ## Steps of other contexts (B1.3.3, B1.4.1.1) -/

/-- **B1.4.1.1**: a step with results of another context changes neither the control state nor the
environment of a context, unless the step creates a context to which the interface gives the
identity of that context. Fragment: every interface, every result function; the statement does not
read the policy. -/
theorem estep_other {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg') {d : Nat}
    (hd : d ≠ l.ctx)
    (hfresh : ∀ c r (o : I.Obs r) w, l = .op c r o w → I.kind r = .create → I.newCtx cfg.st ≠ d) :
    cfg'.thr d = cfg.thr d := by
  cases h with
  | ctl _ _ e => subst e; exact getT_setT_ne hd _
  | fail _ _ _ e => subst e; exact getT_setT_ne hd _
  | @op _ c th r hh o st' w _ hhead _ _ _ e =>
    subst e
    unfold Config.thr Config.afterRes
    cases hc : th.child with
    | none => exact getT_setT_ne hd _
    | some u =>
      have hk := child_kind hhead (by rw [hc]; exact Option.some_ne_none _)
      have hn := hfresh c r o w rfl hk
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, getT, hn,
        ↓reduceIte]
      exact getT_setT_ne hd _

/-! ## At most one successor (B1.4.1.3) -/

/-- **B1.4.1.3**: at a fixed configuration, context, observation and successor state of the
interface, a context has at most one successor with results, with one label: the result, the
binding and the control state are functions of these. No hypothesis is made on the step relation
of the interface. Fragment: every interface, every result function; the statement does not read
the policy. -/
theorem estep_det_succ {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : EStep P R cfg l₁ cfg₁) (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx)
    (ho : l₁.reqObs = l₂.reqObs) (hst : cfg₁.st = cfg₂.st) : l₁ = l₂ ∧ cfg₁ = cfg₂ := by
  cases h₁ with
  | @ctl _ c th hth hh e =>
    cases h₂ with
    | @ctl _ c' th' hth' _ e' =>
      cases (show c = c' from hc)
      rw [hth] at hth'; cases hth'
      exact ⟨rfl, e.trans e'.symm⟩
    | op => cases ho
    | fail => cases ho
  | @op _ c th r hh o st' w hth hhead hs hp hw e =>
    cases h₂ with
    | ctl => cases ho
    | @op _ c' th' r' hh' o' st'' w' hth' hhead' hs' _ hw' e' =>
      cases (show c = c' from hc)
      rw [hth] at hth'; cases hth'
      simp only [StepLabel.reqObs, Option.some.injEq] at ho
      cases ho
      have : st' = st'' := by rw [e, e'] at hst; exact hst
      subst this
      exact ⟨by rw [hw, hw'], e.trans e'.symm⟩
    | @fail _ c' th' r' hh' o' hth' hhead' hfail _ =>
      cases (show c = c' from hc)
      simp only [StepLabel.reqObs, Option.some.injEq] at ho
      cases ho
      exact absurd hfail (P.ok_not_fail ⟨⟨_, hs⟩, hp⟩)
  | @fail _ c th r hh o hth hhead hfail e =>
    cases h₂ with
    | ctl => cases ho
    | @op _ c' th' r' hh' o' st'' w' hth' hhead' hs' hp' _ _ =>
      cases (show c = c' from hc)
      simp only [StepLabel.reqObs, Option.some.injEq] at ho
      cases ho
      exact absurd hfail (P.ok_not_fail ⟨⟨_, hs'⟩, hp'⟩)
    | @fail _ c' th' r' hh' o' hth' hhead' _ e' =>
      cases (show c = c' from hc)
      rw [hth] at hth'; cases hth'
      simp only [StepLabel.reqObs, Option.some.injEq] at ho
      cases ho
      rw [hhead] at hhead'
      cases hhead'
      exact ⟨rfl, e.trans e'.symm⟩

/-- **B1.4.1.3**: at a fixed configuration, context and observation, a context has at most one
successor with results, with one label, when the successful step of the interface is functional.
Fragment: every interface with a functional step, every result function. -/
theorem estep_det (hf : I.StepFunctional) {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : EStep P R cfg l₁ cfg₁) (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx)
    (ho : l₁.reqObs = l₂.reqObs) : l₁ = l₂ ∧ cfg₁ = cfg₂ := by
  obtain ⟨k₁, hk₁, e₁⟩ := h₁.toKStep
  obtain ⟨k₂, hk₂, e₂⟩ := h₂.toKStep
  have := (kstep_det hf hk₁ hk₂ hc ho).2
  exact estep_det_succ h₁ h₂ hc ho (by rw [← e₁, ← e₂, this])

/-- B1.4.1.1: two steps with results of one context from one configuration concern the same
request, or are the same control step: the request a context presents is determined by its control
state. Fragment: every interface. -/
theorem estep_same_req {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : EStep P R cfg l₁ cfg₁) (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx) :
    l₁.reqObs.map (·.1) = l₂.reqObs.map (·.1) := by
  obtain ⟨_, hk₁, -⟩ := h₁.toKStep
  obtain ⟨_, hk₂, -⟩ := h₂.toKStep
  exact kstep_same_req hk₁ hk₂ hc

/-! ## The second form rule (B1.2.2) -/

/-- B1.2.2: every step with results keeps the second form rule on the configuration. -/
theorem estep_scoped {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (hs : cfg.Scoped) : cfg'.Scoped := by
  cases h with
  | ctl hth _ e => subst e; exact scoped_setThr hs (ctlStep_scoped (hs _ _ hth))
  | fail hth hh _ e => subst e; exact scoped_setThr hs (failStep_scoped (hs _ _ hth) hh)
  | @op _ c th r hh o st' w hth hhead _ _ _ e =>
    subst e
    have hset := scoped_setThr (c := c) hs
      (resStep_scoped (hs _ _ hth) (R r c o cfg.st st'))
    intro d u hu
    unfold Config.thr Config.afterRes at hu
    cases hc : th.child with
    | none =>
      rw [hc] at hu
      exact hset d u hu
    | some v =>
      rw [hc] at hu
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
        getT] at hu
      by_cases hd : I.newCtx cfg.st = d
      · simp only [hd, ↓reduceIte, Option.some.injEq] at hu
        exact hu ▸ child_scoped (hs _ _ hth) hc
      · simp only [hd, ↓reduceIte] at hu
        exact hset d u hu

/-- B1.2.2: a run with results keeps the second form rule. -/
theorem erun_scoped {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg') (hs : cfg.Scoped) :
    cfg'.Scoped := by
  induction h with
  | nil => exact hs
  | cons hstep _ ih => exact ih (estep_scoped hstep.2 hs)

end Ern.ControlFlow
