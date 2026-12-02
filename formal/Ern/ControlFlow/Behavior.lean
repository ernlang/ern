import Ern.ControlFlow.Status

/-!
# Control flow: behaviors, and the entered frames of a control state

Exploratory formalization of the design text of the control flow specification, sections B1.2.1,
B1.3.9 and B1.1.3.

* `Behavior`: the observable behaviors of `formal/DESIGN.md` ("Main theorems"): termination, trap,
  undefined behavior, divergence. `Exhibits` relates a configuration to the behaviors its runs
  show. No rule gives `ub`: the operation interface has no such class, and this layer does not
  build the instance on the memory machine. The condition of normal termination of a program is
  not fixed (B1.3.9): it is a parameter, and both candidates are stated (`InitialFinished`,
  `AllFinished`). What a trap of one context means for the program is what B1.2.8 leaves open:
  the `trap` behavior only says that a run reaches a configuration where a context has trapped.
* `okStep_shape`: how the successful step of a request changes the entered frames of a control
  state, by the kind of the request (B1.1.3, B1.2.3).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Behaviors (B1.2.1, B1.3.9) -/

/-- The observable behaviors (`formal/DESIGN.md`, "Main theorems"). A deadlock is not one of them
(B1.3.9). -/
inductive Behavior where
  | termination
  | trap
  | ub
  | divergence
deriving DecidableEq, Repr

/-- Candidate condition of normal termination (B1.3.9): the context `c₀` has finished. -/
def Config.InitialFinished (cfg : Config I) (c₀ : Nat) : Prop := cfg.Finished c₀

/-- Candidate condition of normal termination (B1.3.9): every context has finished. -/
def Config.AllFinished (cfg : Config I) : Prop :=
  ∀ c th, cfg.thr c = some th → th.head = .finished

/-- The behaviors that the runs from a configuration show, under a policy and for a condition
`term` of normal termination (B1.2.1, B1.3.9): a run reaches a configuration satisfying `term`; a
run reaches a configuration where a context has trapped (B1.2.8); an unbounded run. No rule gives
`ub`. -/
inductive Exhibits (P : RealParams I) (pol : TrapPolicy) (term : Config I → Prop)
    (cfg₀ : Config I) : Behavior → Prop where
  | termination {tr : List (StepLabel I × Config I)} {cfg : Config I} :
      Run P pol cfg₀ tr cfg → term cfg → Exhibits P pol term cfg₀ .termination
  | trap {tr : List (StepLabel I × Config I)} {cfg : Config I} :
      Run P pol cfg₀ tr cfg → cfg.SomeTrapped → Exhibits P pol term cfg₀ .trap
  | divergence (f : Nat → Config I) (l : Nat → StepLabel I) :
      f 0 = cfg₀ → (∀ n, Step P pol (f n) (l n) (f (n + 1))) →
      Exhibits P pol term cfg₀ .divergence

/-- B1.2.7: no run of this layer shows `ub`: the operation interface has no such class. This says
nothing of the instance on the memory machine, which is not built. -/
theorem not_exhibits_ub {P : RealParams I} {pol : TrapPolicy} {term : Config I → Prop}
    {cfg₀ : Config I} : ¬ Exhibits P pol term cfg₀ .ub := by
  intro h; cases h

/-! ## Entered frames of a control state (B1.1.3, B1.2.3) -/

/-- A control step keeps the entered frames of a control state. -/
theorem ctlStep_openFrames (th : Thread I) : openFrames th.ctlStep.kont = openFrames th.kont := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> simp [Thread.ctlStep, openFrames]
  | ret =>
    cases k with
    | nil => rfl
    | cons x k => cases x <;> simp [Thread.ctlStep, openFrames]
  | xfer t =>
    cases k with
    | nil => rfl
    | cons x k =>
      cases x with
      | seq q => simp [Thread.ctlStep, openFrames]
      | loop b => cases t <;> simp [Thread.ctlStep, openFrames]
      | block n =>
        by_cases ht : t = .named n
        · simp [Thread.ctlStep, openFrames, ht]
        · simp [Thread.ctlStep, openFrames, ht]
      | frame => rfl
      | finish => rfl

/-- A failure handling keeps the continuation of a control state (B1.3.5: after a failed frame
entry, the body is not run and no exit is issued). -/
theorem failStep_kont (th : Thread I) (h : Handler I) : (th.failStep h).kont = th.kont := by
  cases h <;> rfl

/-- **B1.1.3, B1.2.3**: the effect of the successful step of the request a control state is in
front of, by the kind of the request: an ordinary request keeps the entered frames; a frame entry
adds one; a context creation keeps them and gives the created context a control state with no
entered frame; the frame-exit request removes one; the context-end request keeps them. -/
theorem okStep_shape {th : Thread I} {r : I.Req} {h : Option (Handler I)}
    (hh : th.head = .req r h) (v id : Nat) :
    (I.kind r = .plain ∧ th.child = none ∧
      openFrames (th.okStep v id).kont = openFrames th.kont) ∨
    (I.kind r = .enter ∧ th.child = none ∧
      openFrames (th.okStep v id).kont = openFrames th.kont + 1) ∨
    (I.kind r = .create ∧ (∃ u, th.child = some u ∧ openFrames u.kont = 0) ∧
      openFrames (th.okStep v id).kont = openFrames th.kont) ∨
    (r = I.exitReq ∧ th.child = none ∧
      openFrames (th.okStep v id).kont + 1 = openFrames th.kont) ∨
    (r = I.finishReq ∧ th.child = none ∧
      openFrames (th.okStep v id).kont = openFrames th.kont) := by
  obtain ⟨f, k, env, tr⟩ := th
  cases tr with
  | true => simp [Thread.head] at hh
  | false =>
    cases f with
    | run p =>
      cases p with
      | op req w x hd =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        exact .inl ⟨hh.1 ▸ (req env).2, rfl, rfl⟩
      | frame req hd body =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        exact .inr (.inl ⟨hh.1 ▸ (req env).2, rfl, rfl⟩)
      | spawn req hd body x =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        exact .inr (.inr (.inl ⟨hh.1 ▸ (req env).2, ⟨_, rfl, rfl⟩, rfl⟩))
      | skip => simp [Thread.head] at hh
      | seq _ _ => simp [Thread.head] at hh
      | ite _ _ _ => simp [Thread.head] at hh
      | loop _ => simp [Thread.head] at hh
      | xfer _ => simp [Thread.head] at hh
      | block _ _ => simp [Thread.head] at hh
    | ret =>
      cases k with
      | nil => simp [Thread.head] at hh
      | cons x k =>
        cases x with
        | frame =>
          simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
          exact .inr (.inr (.inr (.inl ⟨hh.1.symm, rfl, rfl⟩)))
        | finish =>
          simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
          exact .inr (.inr (.inr (.inr ⟨hh.1.symm, rfl, rfl⟩)))
        | seq _ => simp [Thread.head] at hh
        | loop _ => simp [Thread.head] at hh
        | block _ => simp [Thread.head] at hh
    | xfer t =>
      cases k with
      | nil => simp [Thread.head] at hh
      | cons x k =>
        cases x with
        | frame =>
          simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
          exact .inr (.inr (.inr (.inl ⟨hh.1.symm, rfl, rfl⟩)))
        | finish => simp [Thread.head] at hh
        | seq _ => simp [Thread.head] at hh
        | loop _ => simp [Thread.head] at hh
        | block _ => simp [Thread.head] at hh

end Ern.ControlFlow
