import Ern.ControlFlow.ScopeSyntax
import Ern.ControlFlow.Machine

/-!
# Structured control: the machine with activations, exit plans and deferred actions

Exploratory formalization of block B2 of the control flow design text, sections B2.5 to B2.8, on
any operation interface (B1.1.5), with the step classes of B1.3.8.

* `ScopeOps I`: the terminal request of a unit and the identity of the root an allocation creates
  (B2.1.5, B2.8.1 step 4); `ScopeOps.Regular`: the terminal request has no class `fail`.
* `SKont`: the items of a continuation: a sequence, a loop, an open activation with its registered
  actions, an activation being closed with the actions still to run and what follows (B2.5.1,
  B2.7.2, B2.8.1). Each activation carries a phantom identity and the body it was opened for; no
  step reads them.
* `SThread.head`, `SThread.ctlStep`, `SThread.okStep`, `SThread.failStep`: what a control state
  is in front of, and the three ways it advances (B1.3.8).
* `SStep`: the step relation on configurations of several contexts, without context creation.
  The trap is global (B2.4.1, B1.2.8): once a context of the configuration has trapped, no context
  has a step.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- The terminal request of a unit and the identity of the root an allocation creates
(B2.1.5, B2.8.1 step 4). -/
structure ScopeOps (I : OpInterface) where
  /-- The terminal request of the unit of root `r`, of kind `plain`. -/
  freeReq : Nat → ReqOf I .plain
  /-- The identity of the root the successful step of an allocation request creates from a
  state. -/
  newRoot : I.Req → I.State → Nat

/-- The terminal request of a unit has no class `fail` (Spec 1 §70: `ok` and `reject` only). -/
def ScopeOps.Regular (S : ScopeOps I) : Prop :=
  ∀ r c o st, ¬ I.fail (S.freeReq r).1 c o st

/-! ## Control states (B2.5 to B2.8) -/

/-- The kind of an activation (B2.2.2, B2.5.1): the root activation of a body, an iteration, a
named block, a unit of root `r`. -/
inductive AKind where
  | root
  | iter
  | block (n : Nat)
  | unit (r : Nat)
deriving DecidableEq, Repr

/-- What follows the closing of an activation (B2.8.1): a normal completion, or a transfer in
progress. -/
inductive ARes where
  | done
  | going (t : Target) (cls : ExitClass)
deriving DecidableEq, Repr

/-- An item of the continuation of a context (B2.5.1, B2.7.2, B2.8.1).

* `seq q`: then run `q`;
* `loop body`: the boundaries of a loop;
* `act k acts id body`: an open activation of kind `k`, with its registered actions, the most
  recent first; `id` is its phantom identity and `body` the body it was opened for;
* `closing k rest res id`: an activation being closed: `rest` are the bodies of the actions still
  to run, `res` what follows. -/
inductive SKont (I : OpInterface) where
  | seq (q : SProg I)
  | loop (body : SProg I)
  | act (k : AKind) (acts : List (DeferFilter × SProg I)) (id : Nat) (body : SProg I)
  | closing (k : AKind) (rest : List (SProg I)) (res : ARes) (id : Nat)

/-- What a context is running (B2.6.1): a program, a normal completion, or a transfer in progress
with its exit class. -/
inductive SFocus (I : OpInterface) where
  | run (p : SProg I)
  | ret
  | xfer (t : Target) (cls : ExitClass)

/-- The control state of a context: focus, continuation, environment, trap flag; `fresh` is the
next phantom identity, read by no step. -/
structure SThread (I : OpInterface) where
  focus : SFocus I
  kont : List (SKont I)
  env : Env
  trapped : Bool
  fresh : Nat

/-- The bodies of the actions selected for an exit class, in the order of the list (B2.7.2). -/
def selectActs (cls : ExitClass) (acts : List (DeferFilter × SProg I)) : List (SProg I) :=
  (acts.filter fun fa => fa.1.sel cls).map (·.2)

/-- What a control state is in front of (B1.2.5, B2.8.1). -/
inductive SHead (I : OpInterface) where
  | ctl
  | req (r : I.Req) (h : Option (SHandler I))
  | finished
  | trapped
  | unresolved

/-- The head of a control state (B2.8.1): the request of an operation or of the allocation of a
scope, with its failure handling; the terminal request of a unit, without one, in front of the
closing of the unit with no action left; `finished` on the empty continuation; `unresolved` for a
transfer in front of the empty continuation, of a root activation or of an activation being
closed, and for a completion or a transfer in front of a loop. -/
def SThread.head (S : ScopeOps I) (th : SThread I) : SHead I :=
  if th.trapped then .trapped else
  match th.focus with
  | .run p =>
    match p with
    | .op req _ _ h => .req (req th.env).1 (some h)
    | .scope a _ h _ => .req a.1 (some h)
    | _ => .ctl
  | .ret =>
    match th.kont with
    | [] => .finished
    | .closing (.unit r) [] _ _ :: _ => .req (S.freeReq r).1 none
    | .loop _ :: _ => .unresolved
    | _ => .ctl
  | .xfer _ _ =>
    match th.kont with
    | [] => .unresolved
    | .act .root _ _ _ :: _ => .unresolved
    | .closing _ _ _ _ :: _ => .unresolved
    | .loop _ :: _ => .unresolved
    | _ => .ctl

/-- Registers the action `fa` in the first open activation of the continuation, passing the
sequence items (B2.7.1); `none` if the first other item is not an open activation. -/
def register (fa : DeferFilter × SProg I) : List (SKont I) → Option (List (SKont I))
  | .seq q :: k => (register fa k).map (.seq q :: ·)
  | .act kd acts id b :: k => some (.act kd (fa :: acts) id b :: k)
  | _ => none

/-- Resumption after the removal of an item of kind `k` with what follows `res` (B2.8.1, B2.5.1);
`k` is the continuation under the removed item and `i` the phantom identity for a new
iteration. -/
def resume (th : SThread I) (kd : AKind) (res : ARes) (k : List (SKont I)) : Option (SThread I) :=
  match res, kd with
  | .done, .iter =>
    match k with
    | .loop b :: k' => some { th with
        focus := .run b, kont := .act .iter [] th.fresh b :: .loop b :: k', fresh := th.fresh + 1 }
    | _ => none
  | .done, .block _ => some { th with focus := .ret, kont := k }
  | .done, .unit _ => some { th with focus := .ret, kont := k }
  | .done, .root => some { th with focus := .ret, kont := k }
  | .going t cls, .iter =>
    match k with
    | .loop b :: k' =>
      match t with
      | .brk => some { th with focus := .ret, kont := k' }
      | .next => some { th with
          focus := .run b, kont := .act .iter [] th.fresh b :: .loop b :: k',
          fresh := th.fresh + 1 }
      | .named _ => some { th with focus := .xfer t cls, kont := k' }
    | _ => none
  | .going t cls, .block n =>
    if t = .named n then some { th with focus := .ret, kont := k }
    else some { th with focus := .xfer t cls, kont := k }
  | .going t cls, .unit _ => some { th with focus := .xfer t cls, kont := k }
  | .going _ _, .root => none

/-- The control step of a control state in front of a control construct (B2.4 to B2.8); `none`
where no rule applies. -/
def SThread.ctlStep (th : SThread I) : Option (SThread I) :=
  match th.focus with
  | .run p =>
    match p with
    | .skip => some { th with focus := .ret }
    | .seq p q => some { th with focus := .run p, kont := .seq q :: th.kont }
    | .ite b p q => some { th with focus := .run (if b th.env then p else q) }
    | .xfer t cls => some { th with focus := .xfer t cls }
    | .block n b => some { th with
        focus := .run b, kont := .act (.block n) [] th.fresh b :: th.kont,
        fresh := th.fresh + 1 }
    | .loop b => some { th with
        focus := .run b, kont := .act .iter [] th.fresh b :: .loop b :: th.kont,
        fresh := th.fresh + 1 }
    | .defer f a => (register (f, a) th.kont).map fun k => { th with focus := .ret, kont := k }
    | .op _ _ _ _ => none
    | .scope _ _ _ _ => none
  | .ret =>
    match th.kont with
    | .seq q :: k => some { th with focus := .run q, kont := k }
    | .act kd acts id _ :: k =>
      some { th with kont := .closing kd (selectActs .normal acts) .done id :: k }
    | .closing kd (a :: rest) res id :: k => some { th with
        focus := .run a, kont := .act .root [] th.fresh a :: .closing kd rest res id :: k,
        fresh := th.fresh + 1 }
    | .closing (.unit _) [] _ _ :: _ => none
    | .closing kd [] res _ :: k => resume th kd res k
    | .loop _ :: _ => none
    | [] => none
  | .xfer t cls =>
    match th.kont with
    | .seq _ :: k => some { th with kont := k }
    | .act .root _ _ _ :: _ => none
    | .act kd acts id _ :: k =>
      some { th with focus := .ret, kont := .closing kd (selectActs cls acts) (.going t cls) id :: k }
    | _ => none

/-- The control state after the successful step of the request it is in front of (B2.8.1); `v` is
the value of the observation and `st` the state before the step. An operation completes and binds
its observation; a scope binds the identity of its root and opens its unit; the terminal request
removes the closing of the unit, then resumption. -/
def SThread.okStep (S : ScopeOps I) (th : SThread I) (v : Nat) (st : I.State) : SThread I :=
  match th.focus with
  | .run p =>
    match p with
    | .op _ _ x _ => { th with focus := .ret, env := th.env.bind x v }
    | .scope a x _ b => { th with
        focus := .run b, env := th.env.set x (S.newRoot a.1 st),
        kont := .act (.unit (S.newRoot a.1 st)) [] th.fresh b :: th.kont,
        fresh := th.fresh + 1 }
    | _ => th
  | .ret =>
    match th.kont with
    | .closing (.unit _) [] .done _ :: k => { th with focus := .ret, kont := k }
    | .closing (.unit _) [] (.going t cls) _ :: k => { th with focus := .xfer t cls, kont := k }
    | _ => th
  | .xfer _ _ => th

/-- The control state after the failure handling of a construct (B1.3.4, B2.4.1): the continuation
runs in place of the construct, or the context traps; the continuation of control is unchanged. -/
def SThread.failStep (th : SThread I) : SHandler I → SThread I
  | .cont p => { th with focus := .run p }
  | .trap => { th with trapped := true }

/-- The written value kept beside the step of an operation (device of B1.1.9). -/
def SThread.wval (th : SThread I) : Nat :=
  match th.focus with
  | .run (.op _ w _ _) => w th.env
  | _ => 0

/-! ## Configurations -/

/-- The control state of context `c` in a table. -/
def sget (c : Nat) : List (Nat × SThread I) → Option (SThread I)
  | [] => none
  | (d, u) :: l => if d = c then some u else sget c l

/-- The table with the control state of context `c` replaced. -/
def sset (c : Nat) (t : SThread I) : List (Nat × SThread I) → List (Nat × SThread I)
  | [] => []
  | (d, u) :: l => if d = c then (d, t) :: l else (d, u) :: sset c t l

/-- A configuration: the state of the interface and the control states, by context. -/
structure SConfig (I : OpInterface) where
  st : I.State
  threads : List (Nat × SThread I)

/-- The control state of context `c`. -/
def SConfig.thr (cfg : SConfig I) (c : Nat) : Option (SThread I) := sget c cfg.threads

/-- Some context of the configuration has trapped (B2.4.1, B1.2.8). -/
def SConfig.SomeTrapped (cfg : SConfig I) : Prop :=
  ∃ c th, cfg.thr c = some th ∧ th.trapped = true

/-- The control state of a context that starts the program `p` (B2.8.1): it runs `p` in a root
activation. -/
def SThread.start (p : SProg I) : SThread I :=
  ⟨.run p, [.act .root [] 0 p], Env.empty, false, 1⟩

/-- The step relation (B1.3.8; B2.4.1): a control step, an operation step of class `ok`, a failure
step of class `fail` with a failure handling. A request of class `reject` or "legal and not
enabled" has no step; no context has a step once a context has trapped. All the requests of the
fragment are of kind `plain`, so the realization parameters of B1.3.5 do not apply. -/
inductive SStep (S : ScopeOps I) : SConfig I → StepLabel I → SConfig I → Prop where
  | ctl {cfg cfg' : SConfig I} {c : Nat} {th th' : SThread I} :
      ¬ cfg.SomeTrapped → cfg.thr c = some th → th.head S = .ctl → th.ctlStep = some th' →
      cfg' = ⟨cfg.st, sset c th' cfg.threads⟩ → SStep S cfg (.ctl c) cfg'
  | op {cfg cfg' : SConfig I} {c : Nat} {th : SThread I} {r : I.Req} {h : Option (SHandler I)}
      {o : I.Obs r} {st' : I.State} {w : Nat} :
      ¬ cfg.SomeTrapped → cfg.thr c = some th → th.head S = .req r h → I.step r c o cfg.st st' →
      w = th.wval → cfg' = ⟨st', sset c (th.okStep S (I.obsVal r o) cfg.st) cfg.threads⟩ →
      SStep S cfg (.op c r o w) cfg'
  | fail {cfg cfg' : SConfig I} {c : Nat} {th : SThread I} {r : I.Req} {h : SHandler I}
      {o : I.Obs r} :
      ¬ cfg.SomeTrapped → cfg.thr c = some th → th.head S = .req r (some h) →
      I.fail r c o cfg.st → cfg' = ⟨cfg.st, sset c (th.failStep h) cfg.threads⟩ →
      SStep S cfg (.fail c r o) cfg'

/-- A run: a sequence of steps with its labels and the configurations it reaches. -/
inductive SRun (S : ScopeOps I) : SConfig I → List (StepLabel I × SConfig I) → SConfig I → Prop where
  | nil {cfg : SConfig I} : SRun S cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : SConfig I} {l : StepLabel I} {tr : List (StepLabel I × SConfig I)} :
      SStep S cfg l cfg₁ → SRun S cfg₁ tr cfg₂ → SRun S cfg ((l, cfg₁) :: tr) cfg₂

/-! ## Table lemmas -/

/-- The control state of `c` after its replacement, when `c` has one. -/
theorem sget_sset_self {c : Nat} {t u : SThread I} :
    ∀ {l : List (Nat × SThread I)}, sget c l = some u → sget c (sset c t l) = some t
  | [], h => by cases h
  | (d, v) :: l, h => by
    by_cases hd : d = c
    · simp [sset, sget, hd]
    · simp only [sset, sget, hd, ↓reduceIte] at h ⊢
      exact sget_sset_self h

/-- Replacing the control state of `c` keeps the control state of every other context. -/
theorem sget_sset_ne {c d : Nat} {t : SThread I} (hne : d ≠ c) :
    ∀ l : List (Nat × SThread I), sget d (sset c t l) = sget d l
  | [] => rfl
  | (e, v) :: l => by
    by_cases he : e = c
    · subst he
      have h1 : ¬ e = d := fun h => hne h.symm
      simp [sset, sget, h1]
    · by_cases hed : e = d
      · subst hed
        simp [sset, sget, he]
      · simp only [sset, sget, he, hed, ↓reduceIte]
        exact sget_sset_ne hne l

end Ern.ControlFlow
