import Ern.ControlFlow.Policy

/-!
# Control flow: general statements on steps

Exploratory formalization of the design text of the control flow specification. Statements on the
kernel step relation `KStep`, for every operation interface, every choice of the realization
parameters and, since they do not read the policy, both readings of the scope of a trap (B1.2.8):

* a control step leaves the state of the interface unchanged (B1.3.8), in particular a failure
  step and the passage of a context to a trap (B1.3.7, B1.2.8);
* a request of class `reject` has no operation step and no failure step (B1.3.5; Spec 1 §58);
* a failure step concerns a request of class `fail` in the interface or a realization-fallible
  request (B1.3.4, B1.3.5);
* a step of another context changes neither the control state nor the environment of a context
  (B1.3.3);
* at a fixed configuration, context and observation, a context has at most one successor, when
  the successful step of the interface is functional (B1.1.7).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface} {P : RealParams I}

/-! ## Reading a step -/

/-- The context of a step has a control state. -/
theorem KStep.thr {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg') :
    ∃ th, cfg.thr l.ctx = some th := by
  cases h with
  | ctl h _ _ => exact ⟨_, h⟩
  | op h _ _ _ _ _ => exact ⟨_, h⟩
  | fail h _ _ _ => exact ⟨_, h⟩

/-- An operation step concerns a request of class `ok` in the control layer (B1.3.5). -/
theorem KStep.op_ok {cfg cfg' : Config I} {c w : Nat} {r : I.Req} {o : I.Obs r}
    (h : KStep P cfg (.op c r o w) cfg') : P.Ok r c o cfg.st := by
  cases h with
  | op _ _ hs hp _ _ => exact ⟨⟨_, hs⟩, hp⟩

/-- A failure step concerns a request of class `fail` in the control layer (B1.3.4, B1.3.5). -/
theorem KStep.fail_fail {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (h : KStep P cfg (.fail c r o) cfg') : P.Fail r c o cfg.st := by
  cases h with
  | fail _ _ hf _ => exact hf

/-! ## Control steps keep the state (B1.3.8) -/

/-- **B1.3.8**: a control step, that is a step that is not an operation step, leaves the state of
the interface unchanged. This covers the failure steps and the passage of a context to a trap
(B1.2.8). Fragment: every interface, every realization parameters; the statement does not read the
policy. -/
theorem kstep_ctl_state {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hl : ¬ l.IsOp) : cfg'.st = cfg.st := by
  cases h with
  | ctl _ _ e => subst e; rfl
  | op _ _ _ _ _ _ => exact absurd trivial hl
  | fail _ _ _ e => subst e; rfl

/-- **B1.3.7**: a failure step leaves the state of the interface unchanged: no step both changes
the state and takes the failure handling. Fragment: every interface. -/
theorem kstep_fail_state {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (h : KStep P cfg (.fail c r o) cfg') : cfg'.st = cfg.st :=
  kstep_ctl_state h id

/-- B1.3.7: a step that changes the state of the interface is an operation step, whose control
advances by the successful step and never by a failure handling. Fragment: every interface. -/
theorem kstep_changes_isOp {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hne : cfg'.st ≠ cfg.st) : l.IsOp := by
  cases l with
  | op => trivial
  | ctl c => exact absurd (kstep_ctl_state h id) hne
  | fail c r o => exact absurd (kstep_ctl_state h id) hne

/-! ## `reject` has no step (B1.3.5; Spec 1 §58) -/

/-- **B1.3.5; Spec 1 §58**: a request of class `reject` in the interface has, whatever the
realization parameters, neither an operation step nor a failure step; in particular its context
does not pass to a trap. Fragment: every interface. -/
theorem reject_no_step {cfg : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (hr : I.reject r c o cfg.st) :
    (∀ w cfg', ¬ KStep P cfg (.op c r o w) cfg') ∧ ∀ cfg', ¬ KStep P cfg (.fail c r o) cfg' :=
  ⟨fun _ _ h => (P.reject_not_ok_fail hr).1 h.op_ok,
   fun _ h => (P.reject_not_ok_fail hr).2 h.fail_fail⟩

/-- B1.3.1: a legal request that is not enabled has neither an operation step nor a failure step.
Fragment: every interface. -/
theorem notEnabled_no_step {cfg : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (hn : I.notEnabled r c o cfg.st) :
    (∀ w cfg', ¬ KStep P cfg (.op c r o w) cfg') ∧ ∀ cfg', ¬ KStep P cfg (.fail c r o) cfg' :=
  ⟨fun _ _ h => (P.notEnabled_not_ok_fail hn).1 h.op_ok,
   fun _ h => (P.notEnabled_not_ok_fail hn).2 h.fail_fail⟩

/-! ## The origin of failure steps (B1.3.4, B1.3.5) -/

/-- **B1.3.4, B1.3.5**: a failure step exists only for a request of class `fail` in the interface
or for a realization-fallible request, which is a frame entry or a context creation. Fragment:
every interface. -/
theorem fail_step_origin {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (h : KStep P cfg (.fail c r o) cfg') :
    I.fail r c o cfg.st ∨ (P.fallible r ∧ (I.kind r = .enter ∨ I.kind r = .create)) :=
  P.fail_origin h.fail_fail

/-! ## Steps of other contexts (B1.3.3) -/

/-- The kind of the request a control state is in front of, when a `spawn` issues it. -/
theorem child_kind {th : Thread I} {r : I.Req} {h : Option (Handler I)}
    (hh : th.head = .req r h) (hc : th.child ≠ none) : I.kind r = .create := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | ret => exact absurd rfl hc
  | xfer t => exact absurd rfl hc
  | run p =>
    cases p with
    | spawn req h' body x =>
      cases tr with
      | true => simp [Thread.head] at hh
      | false =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        rw [← hh.1]; exact (req env).2
    | _ => exact absurd rfl hc

/-- **B1.3.3**: a step of another context changes neither the control state nor the environment
of a context, unless the step creates a context to which the interface gives the identity of that
context. Fragment: every interface; the statement does not read the policy. -/
theorem kstep_other {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg') {d : Nat}
    (hd : d ≠ l.ctx)
    (hfresh : ∀ c r (o : I.Obs r) w, l = .op c r o w → I.kind r = .create → I.newCtx cfg.st ≠ d) :
    cfg'.thr d = cfg.thr d := by
  cases h with
  | ctl _ _ e => subst e; exact getT_setT_ne hd _
  | fail _ _ _ e => subst e; exact getT_setT_ne hd _
  | @op _ c th r hh o st' w _ hhead _ _ _ e =>
    subst e
    unfold Config.thr Config.afterOk
    cases hc : th.child with
    | none => exact getT_setT_ne hd _
    | some u =>
      have hk := child_kind hhead (by rw [hc]; exact Option.some_ne_none _)
      have hn := hfresh c r o w rfl hk
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, getT, hn,
        ↓reduceIte]
      exact getT_setT_ne hd _

/-! ## At most one successor (B1.1.7) -/

/-- The successful step of the interface is functional: one resulting state at a fixed request,
context, observation and state (B1.1.7). -/
def OpInterface.StepFunctional (I : OpInterface) : Prop :=
  ∀ r c (o : I.Obs r) st st₁ st₂, I.step r c o st st₁ → I.step r c o st st₂ → st₁ = st₂

/-- The request and the observation of a step, if it concerns a request. -/
def StepLabel.reqObs : StepLabel I → Option ((r : I.Req) × I.Obs r)
  | .ctl _ => none
  | .op _ r o _ => some ⟨r, o⟩
  | .fail _ r o => some ⟨r, o⟩

/-- **B1.1.7**: at a fixed configuration, context and observation, a context has at most one
successor, with one label, when the successful step of the interface is functional. The choice of
the context that steps, the value of the observation (C37, C39) and the step relation of the
interface are the sources of nondeterminism; the identity of a created context is determined by
the interface. Fragment: every interface with a functional step; the statement does not read the
policy. -/
theorem kstep_det (hf : I.StepFunctional) {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : KStep P cfg l₁ cfg₁) (h₂ : KStep P cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx)
    (ho : l₁.reqObs = l₂.reqObs) : l₁ = l₂ ∧ cfg₁ = cfg₂ := by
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
      have := hf _ _ _ _ _ _ hs hs'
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

/-- B1.1.7: two steps of one context from one configuration concern the same request, or are the
same control step: the request a context issues is determined by its control state. Fragment:
every interface. -/
theorem kstep_same_req {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : KStep P cfg l₁ cfg₁) (h₂ : KStep P cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx) :
    l₁.reqObs.map (·.1) = l₂.reqObs.map (·.1) := by
  have key : ∀ {l : StepLabel I} {cfg' : Config I}, KStep P cfg l cfg' → ∀ th,
      cfg.thr l.ctx = some th → (th.head = .ctl ∧ l.reqObs.map (·.1) = none) ∨
        ∃ r h, th.head = .req r h ∧ l.reqObs.map (·.1) = some r := by
    intro l cfg' h th hth
    cases h with
    | ctl hth' hh _ => cases hth'.symm.trans hth; exact .inl ⟨hh, rfl⟩
    | op hth' hh _ _ _ _ => cases hth'.symm.trans hth; exact .inr ⟨_, _, hh, rfl⟩
    | fail hth' hh _ _ => cases hth'.symm.trans hth; exact .inr ⟨_, _, hh, rfl⟩
  obtain ⟨th, hth⟩ := h₁.thr
  rcases key h₁ th hth with ⟨hh₁, e₁⟩ | ⟨r₁, x₁, hh₁, e₁⟩ <;>
    rcases key h₂ th (hc ▸ hth) with ⟨hh₂, e₂⟩ | ⟨r₂, x₂, hh₂, e₂⟩
  · rw [e₁, e₂]
  · rw [hh₁] at hh₂; cases hh₂
  · rw [hh₁] at hh₂; cases hh₂
  · rw [hh₁] at hh₂; cases hh₂; rw [e₁, e₂]

end Ern.ControlFlow
