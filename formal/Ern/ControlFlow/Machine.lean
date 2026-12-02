import Ern.ControlFlow.Syntax

/-!
# Control flow: configurations and the kernel step relation

Exploratory formalization of the design text of the control flow specification, sections B1.1.3,
B1.2.3, B1.3.1, B1.3.5 and B1.3.8.

* A configuration (B1.1.3) is a state of the interface and, by context, a control state: what
  remains to run (`focus`, `kont`), with a transfer in progress when there is one, the
  environment, and whether the context has trapped.
* `Thread.head` says what a control state is in front of: a control construct, a request, the end,
  a trap. It is a total function; `Thread.ctlStep`, `Thread.okStep` and `Thread.failStep` are the
  three ways a control state advances.
* `KStep` is the kernel step relation, common to both readings of the scope of a trap (B1.2.8):
  control steps, which leave the state of the interface unchanged, and operation steps (B1.3.8).
  A request of class `reject` or "legal and not enabled" has no step (B1.2.5, B1.3.1).

The steps of several contexts interleave; the observation of a step is not constrained by the
step (C37, C39).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Control states (B1.1.3) -/

/-- An item of the continuation of a context: what follows the construct being run.

* `seq q`: then run `q`;
* `loop body`: the boundaries of a loop;
* `block n`: the named boundary `n`;
* `frame`: an entered `frame`, whose exit request is still to be issued (B1.2.3);
* `finish`: the bottom of a created context, whose context-end request is still to be issued
  (C7). -/
inductive Kont (I : OpInterface) where
  | seq (q : Prog I)
  | loop (body : Prog I)
  | block (n : Nat)
  | frame
  | finish

/-- What a context is running: a program, a normal completion being returned to the continuation,
or a transfer in progress (B1.2.2, B1.2.3). -/
inductive Focus (I : OpInterface) where
  | run (p : Prog I)
  | ret
  | xfer (t : Target)

/-- The control state of a context (B1.1.3). A trapped context keeps what remained to run
(B1.2.8: no frame exit, no cleanup). -/
structure Thread (I : OpInterface) where
  focus : Focus I
  kont : List (Kont I)
  env : Env
  trapped : Bool

/-- What a control state is in front of (B1.2.5): a control construct; a request, with the failure
handling of the construct that issues it, if it has one; the end of the context; a trap. A transfer
with no enclosing boundary is `unresolved`; the second form rule excludes it (`Thread.scoped`). -/
inductive Head (I : OpInterface) where
  | ctl
  | req (r : I.Req) (h : Option (Handler I))
  | finished
  | trapped
  | unresolved

/-- The head of a control state (B1.2.5). A transfer that reaches an entered `frame` is in front
of its exit request (B1.2.3). -/
def Thread.head (th : Thread I) : Head I :=
  if th.trapped then .trapped else
  match th.focus with
  | .run p =>
    match p with
    | .op req _ _ h => .req (req th.env).1 (some h)
    | .frame req h _ => .req (req th.env).1 (some h)
    | .spawn req h _ _ => .req (req th.env).1 (some h)
    | .skip => .ctl
    | .seq _ _ => .ctl
    | .ite _ _ _ => .ctl
    | .loop _ => .ctl
    | .xfer _ => .ctl
    | .block _ _ => .ctl
  | .ret =>
    match th.kont with
    | [] => .finished
    | .frame :: _ => .req I.exitReq none
    | .finish :: _ => .req I.finishReq none
    | .seq _ :: _ => .ctl
    | .loop _ :: _ => .ctl
    | .block _ :: _ => .ctl
  | .xfer _ =>
    match th.kont with
    | [] => .unresolved
    | .finish :: _ => .unresolved
    | .frame :: _ => .req I.exitReq none
    | .seq _ :: _ => .ctl
    | .loop _ :: _ => .ctl
    | .block _ :: _ => .ctl

/-- The control step of a control state in front of a control construct (B1.3.8): sequence, branch,
loop, emission and propagation of a transfer, end of a body. -/
def Thread.ctlStep (th : Thread I) : Thread I :=
  match th.focus with
  | .run p =>
    match p with
    | .skip => { th with focus := .ret }
    | .seq p q => { th with focus := .run p, kont := .seq q :: th.kont }
    | .ite b p q => { th with focus := .run (if b th.env then p else q) }
    | .loop b => { th with focus := .run b, kont := .loop b :: th.kont }
    | .xfer t => { th with focus := .xfer t }
    | .block n b => { th with focus := .run b, kont := .block n :: th.kont }
    | .op _ _ _ _ => th
    | .frame _ _ _ => th
    | .spawn _ _ _ _ => th
  | .ret =>
    match th.kont with
    | .seq q :: k => { th with focus := .run q, kont := k }
    | .loop b :: _ => { th with focus := .run b }
    | .block _ :: k => { th with kont := k }
    | .frame :: _ => th
    | .finish :: _ => th
    | [] => th
  | .xfer t =>
    match th.kont with
    | .seq _ :: k => { th with kont := k }
    | .loop b :: k =>
      match t with
      | .brk => { th with focus := .ret, kont := k }
      | .next => { th with focus := .run b }
      | .named _ => { th with kont := k }
    | .block n :: k => if t = .named n then { th with focus := .ret, kont := k } else
        { th with kont := k }
    | .frame :: _ => th
    | .finish :: _ => th
    | [] => th

/-- The control state after the successful step of the request it is in front of (B1.3.8); `v` is
the value of the observation and `id` the identity of the created context. An operation completes
and binds its observation; an entered `frame` runs its body; the exit of a `frame` lets the
completion or the transfer continue (B1.2.3); a creator completes and binds the new identity. -/
def Thread.okStep (th : Thread I) (v id : Nat) : Thread I :=
  match th.focus with
  | .run p =>
    match p with
    | .op _ _ x _ => { th with focus := .ret, env := th.env.bind x v }
    | .frame _ _ body => { th with focus := .run body, kont := .frame :: th.kont }
    | .spawn _ _ _ x => { th with focus := .ret, env := th.env.bind x id }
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

/-- The control state of the context created by the successful step of a `spawn` (C4): it runs
the body, then issues the context-end request (C7). -/
def Thread.child (th : Thread I) : Option (Thread I) :=
  match th.focus with
  | .run (.spawn _ _ body _) => some ⟨.run body, [.finish], Env.empty, false⟩
  | _ => none

/-- The control state after the failure handling of a construct (B1.3.4, B1.2.8): the
continuation runs in place of the construct, or the context traps. -/
def Thread.failStep (th : Thread I) : Handler I → Thread I
  | .cont p => { th with focus := .run p }
  | .trap => { th with trapped := true }

/-- The written value kept beside the step of an operation (device for B1.1.9). -/
def Thread.wval (th : Thread I) : Nat :=
  match th.focus with
  | .run (.op _ w _ _) => w th.env
  | _ => 0

/-- The number of entered `frame`s of a control state (B1.1.3). -/
def openFrames : List (Kont I) → Nat
  | [] => 0
  | .frame :: k => openFrames k + 1
  | .seq _ :: k => openFrames k
  | .loop _ :: k => openFrames k
  | .block _ :: k => openFrames k
  | .finish :: k => openFrames k

/-! ## Configurations (B1.1.3) -/

/-- The control state of context `c` in a table of control states. -/
def getT (c : Nat) : List (Nat × Thread I) → Option (Thread I)
  | [] => none
  | (d, u) :: l => if d = c then some u else getT c l

/-- The table with the control state of context `c` replaced. -/
def setT (c : Nat) (t : Thread I) : List (Nat × Thread I) → List (Nat × Thread I)
  | [] => []
  | (d, u) :: l => if d = c then (d, t) :: l else (d, u) :: setT c t l

/-- A configuration (B1.1.3): the state of the interface and the control states, by context. -/
structure Config (I : OpInterface) where
  st : I.State
  threads : List (Nat × Thread I)

/-- The control state of context `c`, if it has one. -/
def Config.thr (cfg : Config I) (c : Nat) : Option (Thread I) := getT c cfg.threads

/-- The configuration with the control state of `c` replaced; the state is unchanged. -/
def Config.setThr (cfg : Config I) (c : Nat) (t : Thread I) : Config I :=
  { cfg with threads := setT c t cfg.threads }

/-- The initial configuration of a program run by context `c₀` from the state `st`. -/
def Config.init (st : I.State) (c₀ : Nat) (p : Prog I) : Config I :=
  ⟨st, [(c₀, ⟨.run p, [], Env.empty, false⟩)]⟩

/-- The control state of `c` after its replacement, when `c` has one. -/
theorem getT_setT_self {c : Nat} {t u : Thread I} :
    ∀ {l : List (Nat × Thread I)}, getT c l = some u → getT c (setT c t l) = some t
  | [], h => by cases h
  | (d, v) :: l, h => by
    by_cases hd : d = c
    · simp [setT, getT, hd]
    · simp only [setT, getT, hd, ↓reduceIte] at h ⊢
      exact getT_setT_self h

/-- Replacing the control state of `c` keeps the control state of every other context. -/
theorem getT_setT_ne {c d : Nat} {t : Thread I} (hne : d ≠ c) :
    ∀ l : List (Nat × Thread I), getT d (setT c t l) = getT d l
  | [] => rfl
  | (e, v) :: l => by
    by_cases he : e = c
    · subst he
      have h1 : ¬ e = d := fun h => hne h.symm
      simp [setT, getT, h1]
    · by_cases hed : e = d
      · subst hed
        simp [setT, getT, he]
      · simp only [setT, getT, he, hed, ↓reduceIte]
        exact getT_setT_ne hne l

/-- The control state of `c` after its replacement. -/
theorem getT_setT_same {c : Nat} {t : Thread I} :
    ∀ l : List (Nat × Thread I), getT c (setT c t l) = (getT c l).map fun _ => t
  | [] => rfl
  | (e, v) :: l => by
    by_cases he : e = c
    · subst he
      simp [setT, getT]
    · simp only [setT, getT, he, ↓reduceIte]
      exact getT_setT_same l

/-- Replacing a control state keeps the contexts that have one. -/
theorem getT_setT_isSome {c d : Nat} {t : Thread I} :
    ∀ l : List (Nat × Thread I), (getT d (setT c t l)).isSome = (getT d l).isSome
  | [] => rfl
  | (e, v) :: l => by
    by_cases he : e = c
    · subst he
      by_cases hed : e = d
      · subst hed
        simp [setT, getT]
      · simp [setT, getT, hed]
    · by_cases hed : e = d
      · subst hed
        simp [setT, getT, he]
      · simp only [setT, getT, he, hed, ↓reduceIte]
        exact getT_setT_isSome l

/-! ## Steps (B1.3.8) -/

/-- The label of a step: a control step of a context; an operation step, with its request, the
observation supplied to it (C37, C39) and the written value kept beside it; a failure step
(B1.3.4, B1.3.5). A label carries no event (B1.1.8). -/
inductive StepLabel (I : OpInterface) where
  | ctl (c : Nat)
  | op (c : Nat) (r : I.Req) (o : I.Obs r) (w : Nat)
  | fail (c : Nat) (r : I.Req) (o : I.Obs r)

/-- The context that takes the step. -/
def StepLabel.ctx : StepLabel I → Nat
  | .ctl c => c
  | .op c _ _ _ => c
  | .fail c _ _ => c

/-- The step is an operation step (B1.3.8). -/
def StepLabel.IsOp : StepLabel I → Prop
  | .op _ _ _ _ => True
  | _ => False

/-- The configuration after the successful step of the request of `c` (B1.3.8): the state changes
by the step of the interface, the control of `c` advances, and a created context receives the
identity the interface gives it and its control state (C4). -/
def Config.afterOk (cfg : Config I) (c : Nat) (th : Thread I) (r : I.Req) (o : I.Obs r)
    (st' : I.State) : Config I :=
  ⟨st', (th.child.map fun u => (I.newCtx cfg.st, u)).toList ++
    setT c (th.okStep (I.obsVal r o) (I.newCtx cfg.st)) cfg.threads⟩

/-- The kernel step relation (B1.3.8), for the realization parameters `P` (B1.3.5).

* `ctl`: a control step of a context in front of a control construct.
* `op`: an operation step: the request is of class `ok` (a successful step of the interface, and
  the request is not realization-fallible or its realization is available).
* `fail`: a control step: the request is of class `fail`; the state is unchanged and the failure
  handling of the construct applies, continuation or trap (B1.3.4, B1.2.8).

A request of class `reject` or "legal and not enabled" has no step (B1.2.5, B1.3.1). A trapped
context has none (B1.2.8). -/
inductive KStep (P : RealParams I) : Config I → StepLabel I → Config I → Prop where
  | ctl {cfg cfg' : Config I} {c : Nat} {th : Thread I} :
      cfg.thr c = some th → th.head = .ctl → cfg' = cfg.setThr c th.ctlStep →
      KStep P cfg (.ctl c) cfg'
  | op {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Option (Handler I)}
      {o : I.Obs r} {st' : I.State} {w : Nat} :
      cfg.thr c = some th → th.head = .req r h → I.step r c o cfg.st st' →
      (¬ P.fallible r ∨ P.avail r c cfg.st) → w = th.wval →
      cfg' = cfg.afterOk c th r o st' → KStep P cfg (.op c r o w) cfg'
  | fail {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Handler I}
      {o : I.Obs r} :
      cfg.thr c = some th → th.head = .req r (some h) → P.Fail r c o cfg.st →
      cfg' = cfg.setThr c (th.failStep h) → KStep P cfg (.fail c r o) cfg'

/-! ## The second form rule on control states -/

/-- The boundaries a continuation offers to a transfer. -/
def kontScope : List (Kont I) → List Target
  | [] => []
  | .seq _ :: k => kontScope k
  | .loop _ :: k => .brk :: .next :: kontScope k
  | .block n :: k => .named n :: kontScope k
  | .frame :: k => kontScope k
  | .finish :: _ => []

/-- The programs of a continuation satisfy the second form rule. -/
def kontWf : List (Kont I) → Bool
  | [] => true
  | .seq q :: k => q.wf (kontScope k) && kontWf k
  | .loop b :: k => b.wf (.brk :: .next :: kontScope k) && kontWf k
  | .block _ :: k => kontWf k
  | .frame :: k => kontWf k
  | .finish :: k => kontWf k

/-- A control state satisfies the second form rule: what it runs and its continuation only hold
transfers to boundaries that enclose them, and a transfer in progress has its boundary. -/
def Thread.scoped (th : Thread I) : Bool :=
  (match th.focus with
    | .run p => p.wf (kontScope th.kont)
    | .ret => true
    | .xfer t => (kontScope th.kont).contains t) && kontWf th.kont

/-- Every control state of the configuration satisfies the second form rule. -/
def Config.Scoped (cfg : Config I) : Prop := ∀ c th, cfg.thr c = some th → th.scoped = true

end Ern.ControlFlow
