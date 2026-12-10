import Ern.ControlFlow.Reorder

/-!
# Evaluation model: conditional choice and dependency on a result

Exploratory formalization of the design text of the evaluation model, sections B1.4.6, B1.4.1.5
and B1.4.2. The design text is not normative; the frozen specifications prevail.

* `estep_ite` (B1.4.6, B1.4.1.5): the step of a conditional choice replaces the focus by the
  branch that the environment of the context selects; it keeps the state of the interface, the
  continuation, the environment and the other contexts.
* `estep_op_dependency` (B1.4.6, B1.4.2): a context in front of an operation whose result is
  bound has two steps only: the successful step, which binds the result and returns to the
  continuation, and the failure step, which binds nothing.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface} {P : RealParams I} {R : ResultFn I}

/-- The head of a control state that has not trapped and runs a conditional choice is a control
construct (B1.2.5). -/
theorem head_ite {th : Thread I} {b : Env → Bool} {p q : Prog I} (hf : th.focus = .run (.ite b p q))
    (htr : th.trapped = false) : th.head = .ctl := by
  obtain ⟨f, k, env, tr⟩ := th
  cases hf
  cases htr
  rfl

/-- The head of a control state that has not trapped and runs an operation is its request, with
its failure handling (B1.2.5). -/
theorem head_op {th : Thread I} {req : Env → ReqOf I .plain} {wval : Env → Nat} {x : Option Nat}
    {hd : Handler I} (hf : th.focus = .run (.op req wval x hd)) (htr : th.trapped = false) :
    th.head = .req (req th.env).1 (some hd) := by
  obtain ⟨f, k, env, tr⟩ := th
  cases hf
  cases htr
  rfl

/-- **B1.4.6, B1.4.1.5**: the step of a conditional choice. A context that has not trapped and
runs `ite b p q` has one step with results, a control step: the focus becomes the branch that its
environment selects; the continuation, the environment, the state of the interface (kernel
state, registers, logical store) and the control states of the other contexts are kept. The other
branch is in no control state afterwards: none of its steps takes place. Fragment: every
interface, every realization parameters and result function. -/
theorem estep_ite {cfg cfg' : Config I} {l : StepLabel I} {c : Nat} {th : Thread I}
    {b : Env → Bool} {p q : Prog I} (h : EStep P R cfg l cfg') (hl : l.ctx = c)
    (ht : cfg.thr c = some th) (hf : th.focus = .run (.ite b p q)) (htr : th.trapped = false) :
    l = .ctl c ∧ cfg'.st = cfg.st ∧
    cfg'.thr c = some { th with focus := .run (if b th.env then p else q) } ∧
    ∀ d, d ≠ c → cfg'.thr d = cfg.thr d := by
  have hh := head_ite hf htr
  cases h with
  | ctl ht' _ e =>
    subst hl
    cases ht'.symm.trans ht
    subst e
    have hs : th.ctlStep = { th with focus := .run (if b th.env then p else q) } := by
      obtain ⟨f, k, env, tr⟩ := th
      cases hf
      rfl
    refine ⟨rfl, rfl, ?_, fun d hd => getT_setT_ne hd _⟩
    rw [← hs]
    exact getT_setT_self ht
  | op ht' hh' _ _ _ _ =>
    subst hl
    cases ht'.symm.trans ht
    rw [hh] at hh'
    cases hh'
  | fail ht' hh' _ _ =>
    subst hl
    cases ht'.symm.trans ht
    rw [hh] at hh'
    cases hh'

/-- **B1.4.6, B1.4.2**: the dependency on a result. A context that has not trapped and runs an
operation with the binding `x` has two steps with results only. The successful step of its
request binds the result of the step and returns to the continuation: what consumes the result
runs after it. The failure step binds nothing: the environment is kept, and the failure handling
runs or the context traps. Fragment: every interface, every realization parameters and result
function. -/
theorem estep_op_dependency {cfg cfg' : Config I} {l : StepLabel I} {c : Nat} {th : Thread I}
    {req : Env → ReqOf I .plain} {wval : Env → Nat} {x : Option Nat} {hd : Handler I}
    (h : EStep P R cfg l cfg') (hl : l.ctx = c) (ht : cfg.thr c = some th)
    (hf : th.focus = .run (.op req wval x hd)) (htr : th.trapped = false) :
    (∃ o w, l = .op c (req th.env).1 o w ∧ I.step (req th.env).1 c o cfg.st cfg'.st ∧
      cfg'.thr c = some { th with
        focus := .ret, env := Env.bindRes th.env x (R (req th.env).1 c o cfg.st cfg'.st) }) ∨
    (∃ o, l = .fail c (req th.env).1 o ∧ cfg'.st = cfg.st ∧
      ∃ th', cfg'.thr c = some th' ∧ th'.env = th.env ∧ th' = th.failStep hd) := by
  have hh := head_op hf htr
  cases h with
  | ctl ht' hh' _ =>
    subst hl
    cases ht'.symm.trans ht
    rw [hh] at hh'
    cases hh'
  | op ht' hh' hst _ hw e =>
    subst hl
    cases ht'.symm.trans ht
    rw [hh] at hh'
    cases hh'
    subst e
    refine .inl ⟨_, _, rfl, hst, ?_⟩
    have hc : th.child = none := by
      obtain ⟨f, k, env, tr⟩ := th
      cases hf
      rfl
    have hs : ∀ res,
        th.resStep res = { th with focus := .ret, env := Env.bindRes th.env x res } := by
      intro res
      obtain ⟨f, k, env, tr⟩ := th
      cases hf
      rfl
    simp only [Config.thr, Config.afterRes, hc, Option.map_none, Option.toList_none,
      List.nil_append]
    rw [← hs]
    exact getT_setT_self ht
  | fail ht' hh' _ e =>
    subst hl
    cases ht'.symm.trans ht
    rw [hh] at hh'
    cases hh'
    subst e
    refine .inr ⟨_, rfl, rfl, _, getT_setT_self ht, ?_, rfl⟩
    cases hd <;> rfl

end Ern.ControlFlow
