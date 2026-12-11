import Ern.ControlFlow.EvalMachine
import Ern.ControlFlow.Status

/-!
# The acceptance judgment, generic part

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31 to P34)
and section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

For every interface, result function and context `c`:

* an **analysis state** denotes a predicate on the environment of `c` and the state of the
  interface (`APred`);
* `Judgment`: the parameters of the judgment: the relation `rely` that bounds what the steps of
  the other contexts change, the guarantee `guar` on the steps of `c`, the admissible
  observations `dom`, the local formation contract `wf` of a request, and the protocol premises
  `proto` that a request asks for;
* `Stable`, `Ready`, `Transfer`: the premises of the rule of an operation;
* `Derives`: the derivation `A ⊢ p ⇒ Post` on `skip`, `seq`, `op` and `ite`, with the protocol
  premises it records and does not prove;
* `derives_sound`: the correction of the judgment along a run;
* `derives_localTr`: the requests of an accepted body satisfy their formation contract along
  every run, whatever the observations of the other contexts;
* `Accepted`, `accepted_sound`: an accepted configuration, where the rely of each context
  contains the guarantees and the context ends of the others, and its correction: the rely is
  then no hypothesis on the run.

This module reads no event graph, no source and no trace-level safety predicate: its imports are
the control machine alone.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface} {Ob : Type}

/-! ## Analysis states and premises (B1.7, P31, P33) -/

/-- What an analysis state denotes (B1.7, P31, P33): a predicate on the environment of the
context and the state of the interface, at the control point. -/
abbrev APred (I : OpInterface) : Type := Env → I.State → Prop

/-- The parameters of the judgment (B1.7, P31, P33).

* `rely`: bounds what the steps of the other contexts change in the state.
* `guar`: what an operation step of the context is allowed to change; the rule of an operation
  proves it of each of its steps.
* `dom`: the admissible observations of a request in a state; every observation of the domain
  of the interface, or those of a part of it.
* `wf`: the local formation contract of a request.
* `proto`: the protocol premises that a request asks for; the judgment records them. -/
structure Judgment (I : OpInterface) (Ob : Type) where
  rely : I.State → I.State → Prop
  guar : I.State → I.State → Prop
  dom : (r : I.Req) → I.Obs r → I.State → Prop
  wf : I.Req → Prop
  proto : I.Req → List Ob

/-- An analysis state is stable (B1.7, P33): every transition of `rely` preserves it. -/
def Stable (J : Judgment I Ob) (A : APred I) : Prop :=
  ∀ e s s', A e s → J.rely s s' → A e s'

/-- `Ready(A, req)` (B1.7, P31): for every environment and state that `A` denotes, the request
has an admissible observation and is of class `reject` for no admissible observation. A legal
wait is allowed. An empty domain is not an acceptance. -/
def Ready (J : Judgment I Ob) (c : Nat) (A : APred I) (req : Env → ReqOf I .plain) : Prop :=
  ∀ e s, A e s →
    (∃ o, J.dom (req e).1 o s) ∧ ∀ o, J.dom (req e).1 o s → ¬ I.reject (req e).1 c o s

/-- The transfer of an operation (B1.7, P31): for every state of `A`, every admissible
observation and every successful step, the successor and the environment in which the result is
bound satisfy `Post`. Every successor is covered. -/
def Transfer (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (A : APred I)
    (req : Env → ReqOf I .plain) (x : Option Nat) (Post : APred I) : Prop :=
  ∀ e s, A e s → ∀ o, J.dom (req e).1 o s → ∀ s', I.step (req e).1 c o s s' →
    Post (e.bindRes x (R (req e).1 c o s s')) s'

/-- The steps of an operation are within the guarantee of the judgment (B1.7, P33). -/
def Guar (J : Judgment I Ob) (c : Nat) (A : APred I) (req : Env → ReqOf I .plain) : Prop :=
  ∀ e s, A e s → ∀ o, J.dom (req e).1 o s → ∀ s', I.step (req e).1 c o s s' → J.guar s s'

/-- The premises of the rule of an operation (B1.7, P31): the analysis state is stable; the
request satisfies its local formation contract; it is ready, when the judgment asks for it
(`rdy`); its transfer holds; its steps are within the guarantee; its protocol premises are among
the recorded ones. -/
structure OpPrem (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (rdy : Prop) (A : APred I)
    (req : Env → ReqOf I .plain) (x : Option Nat) (Post : APred I) (O : List Ob) : Prop where
  stable : Stable J A
  wf : ∀ e s, A e s → J.wf (req e).1
  ready : rdy → Ready J c A req
  transfer : Transfer J R c A req x Post
  guar : Guar J c A req
  proto : ∀ e s, A e s → ∀ ob ∈ J.proto (req e).1, ob ∈ O

/-! ## The derivation (B1.7, P31) -/

/-- The derivation `A ⊢ p ⇒ Post` (B1.7, P31), with the list of the protocol premises it records.

* `skip`: normal completion with no effect; `A` implies the exit state.
* `seq`: `q` is derived from the normal exit of `p`.
* `ite`: each branch is derived from `A` refined by the value of the condition.
* `opTrap`, `opCont`: the rule of an operation (`OpPrem`). On the class `fail` the state is kept
  and no result is bound (B1.3.4): the context traps, or the failure continuation is derived from
  a state that `A` and the failure imply.

Every analysis state from which a construct is derived is stable. With `rdy` false the judgment
is its transfer part: it asks for no `Ready`. -/
inductive Derives (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (rdy : Prop) :
    APred I → Prog I → APred I → List Ob → Prop where
  | skip {A Post : APred I} : Stable J A → (∀ e s, A e s → Post e s) →
      Derives J R c rdy A .skip Post []
  | seq {A B Post : APred I} {p q : Prog I} {O₁ O₂ : List Ob} :
      Derives J R c rdy A p B O₁ → Derives J R c rdy B q Post O₂ →
      Derives J R c rdy A (.seq p q) Post (O₁ ++ O₂)
  | ite {A Post : APred I} {b : Env → Bool} {p q : Prog I} {O₁ O₂ : List Ob} : Stable J A →
      Derives J R c rdy (fun e s => A e s ∧ b e = true) p Post O₁ →
      Derives J R c rdy (fun e s => A e s ∧ b e = false) q Post O₂ →
      Derives J R c rdy A (.ite b p q) Post (O₁ ++ O₂)
  | opTrap {A Post : APred I} {req : Env → ReqOf I .plain} {w : Env → Nat} {x : Option Nat}
      {O : List Ob} : OpPrem J R c rdy A req x Post O →
      Derives J R c rdy A (.op req w x .trap) Post O
  | opCont {A Af Post : APred I} {req : Env → ReqOf I .plain} {w : Env → Nat} {x : Option Nat}
      {q : Prog I} {O O' : List Ob} : OpPrem J R c rdy A req x Post O →
      (∀ e s, A e s → ∀ o, I.fail (req e).1 c o s → Af e s) → Derives J R c rdy Af q Post O' →
      Derives J R c rdy A (.op req w x (.cont q)) Post (O ++ O')

section Judg

variable {J : Judgment I Ob} {R : ResultFn I} {c : Nat} {rdy : Prop}

/-- The analysis state from which a program is derived is stable (B1.7, P33). -/
theorem Derives.stable {A Post : APred I} {p : Prog I} {O : List Ob}
    (h : Derives J R c rdy A p Post O) : Stable J A := by
  induction h with
  | skip h _ => exact h
  | seq _ _ ih _ => exact ih
  | ite h _ _ _ _ => exact h
  | opTrap h => exact h.stable
  | opCont h _ _ _ => exact h.stable

/-- A derivation that asks for `Ready` is a derivation of the transfer part. -/
theorem Derives.weaken {rdy' : Prop} (hr : rdy' → rdy) {A Post : APred I} {p : Prog I}
    {O : List Ob} (h : Derives J R c rdy A p Post O) : Derives J R c rdy' A p Post O := by
  induction h with
  | skip h h' => exact .skip h h'
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ite h _ _ ih₁ ih₂ => exact .ite h ih₁ ih₂
  | opTrap h =>
    exact .opTrap ⟨h.stable, h.wf, fun x => h.ready (hr x), h.transfer, h.guar, h.proto⟩
  | opCont h hf _ ih =>
    exact .opCont ⟨h.stable, h.wf, fun x => h.ready (hr x), h.transfer, h.guar, h.proto⟩ hf ih

/-- The premises of the rule of an operation from a stronger analysis state. -/
theorem OpPrem.pre {A A' Post : APred I} {req : Env → ReqOf I .plain} {x : Option Nat}
    {O : List Ob} (h : OpPrem J R c rdy A req x Post O) (hs : Stable J A')
    (himp : ∀ e s, A' e s → A e s) : OpPrem J R c rdy A' req x Post O :=
  ⟨hs, fun e s a => h.wf e s (himp e s a), fun r e s a => h.ready r e s (himp e s a),
    fun e s a => h.transfer e s (himp e s a), fun e s a => h.guar e s (himp e s a),
    fun e s a => h.proto e s (himp e s a)⟩

/-- **Certified consequence** (B1.7, P31): a program derived from an analysis state is derived
from every stable analysis state that implies it. -/
theorem Derives.pre {A Post : APred I} {p : Prog I} {O : List Ob}
    (h : Derives J R c rdy A p Post O) :
    ∀ {A' : APred I}, Stable J A' → (∀ e s, A' e s → A e s) → Derives J R c rdy A' p Post O := by
  induction h with
  | skip _ hpost => exact fun hs himp => .skip hs fun e s a => hpost e s (himp e s a)
  | seq _ hq ihp _ => exact fun hs himp => .seq (ihp hs himp) hq
  | ite _ _ _ ihp ihq =>
    intro A' hs himp
    exact .ite hs
      (ihp (fun e s s' a hr => ⟨hs e s s' a.1 hr, a.2⟩) fun e s a => ⟨himp e s a.1, a.2⟩)
      (ihq (fun e s s' a hr => ⟨hs e s s' a.1 hr, a.2⟩) fun e s a => ⟨himp e s a.1, a.2⟩)
  | opTrap hp => exact fun hs himp => .opTrap (hp.pre hs himp)
  | opCont hp hf hq _ =>
    exact fun hs himp => .opCont (hp.pre hs himp) (fun e s a o hfl => hf e s (himp e s a) o hfl) hq

/-- **A fact that the other contexts may falsify is refused** (B1.7, P33): no program is derived
from an analysis state that a transition of `rely` falsifies. -/
theorem Derives.not_of_unstable {A Post : APred I} {p : Prog I} {O : List Ob} {e : Env}
    {s s' : I.State} (hA : A e s) (hr : J.rely s s') (hn : ¬ A e s') :
    ¬ Derives J R c rdy A p Post O :=
  fun h => hn (h.stable e s s' hA hr)

/-! ## The invariant of a context inside a derived program -/

/-- The continuation `k` is derived from `B` to `Post`: each of its items is the second part of
a sequence, derived from the exit of what precedes it. -/
inductive KDer (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (rdy : Prop) :
    APred I → List (Kont I) → APred I → Prop where
  | nil {Post : APred I} : KDer J R c rdy Post [] Post
  | seq {B B' Post : APred I} {q : Prog I} {k : List (Kont I)} {O : List Ob} :
      Derives J R c rdy B q B' O → KDer J R c rdy B' k Post → KDer J R c rdy B (.seq q :: k) Post

/-- The control state `th` is inside the derived program, in the state `s` (B1.7, P33): it runs
a construct derived from an analysis state that holds, or it returns a normal completion to a
derived continuation, with the exit state that holds; `k₀` is the continuation on entry. The
normal completion of the whole program is not inside. -/
inductive Inside (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (rdy : Prop)
    (k₀ : List (Kont I)) (Post : APred I) : Thread I → I.State → Prop where
  | run {A B : APred I} {p : Prog I} {O : List Ob} {k : List (Kont I)} {env : Env}
      {s : I.State} : Derives J R c rdy A p B O → KDer J R c rdy B k Post → A env s →
      Inside J R c rdy k₀ Post ⟨.run p, k ++ k₀, env, false⟩ s
  | ret {B : APred I} {q : Prog I} {k : List (Kont I)} {env : Env} {s : I.State} :
      KDer J R c rdy B (.seq q :: k) Post → B env s →
      Inside J R c rdy k₀ Post ⟨.ret, .seq q :: k ++ k₀, env, false⟩ s

variable {k₀ : List (Kont I)} {Post : APred I}

/-- What follows a step of the context inside the program: it has trapped, it is inside, or it
has just completed the program normally, in a state where `Post` holds. -/
def After (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (rdy : Prop) (k₀ : List (Kont I))
    (Post : APred I) (th : Thread I) (s : I.State) : Prop :=
  th.trapped = true ∨ Inside J R c rdy k₀ Post th s ∨
    ∃ env, th = ⟨.ret, k₀, env, false⟩ ∧ Post env s

/-- A normal completion returned to a derived continuation: inside, or the completion of the
whole program. -/
theorem after_ret {B : APred I} {k : List (Kont I)} {env : Env} {s : I.State}
    (hk : KDer J R c rdy B k Post) (hB : B env s) :
    After J R c rdy k₀ Post ⟨.ret, k ++ k₀, env, false⟩ s := by
  cases hk with
  | nil => exact .inr (.inr ⟨env, rfl, hB⟩)
  | seq hq hk' => exact .inr (.inl (.ret (.seq hq hk') hB))

/-- The analysis state of a context inside the program is preserved by a transition of `rely`
(B1.7, P33). -/
theorem Inside.rely {th : Thread I} {s s' : I.State} (h : Inside J R c rdy k₀ Post th s)
    (hr : J.rely s s') : Inside J R c rdy k₀ Post th s' := by
  cases h with
  | run hd hk hA => exact .run hd hk (hd.stable _ _ _ hA hr)
  | ret hk hB =>
    cases hk with
    | seq hq hk' => exact .ret (.seq hq hk') (hq.stable _ _ _ hB hr)

/-- **B1.7, P31**: a context inside a derived program is in front of no request but that of an
operation of the judgment; this request satisfies its local formation contract, and, when the
judgment asks for `Ready`, it has an admissible observation and is of class `reject` for no
admissible observation. -/
theorem Inside.front {th : Thread I} {s : I.State} (h : Inside J R c rdy k₀ Post th s)
    {r : I.Req} {hd : Option (Handler I)} (hh : th.head = .req r hd) :
    J.wf r ∧ I.kind r = .plain ∧
      (rdy → (∃ o, J.dom r o s) ∧ ∀ o, J.dom r o s → ¬ I.reject r c o s) := by
  cases h with
  | run hder hk hA =>
    cases hder with
    | skip _ _ => simp [Thread.head] at hh
    | seq _ _ => simp [Thread.head] at hh
    | ite _ _ _ => simp [Thread.head] at hh
    | @opTrap _ _ req _ _ _ hp =>
      simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
      obtain ⟨rfl, -⟩ := hh
      exact ⟨hp.wf _ _ hA, (req _).2, fun hr => hp.ready hr _ _ hA⟩
    | @opCont _ _ _ req _ _ _ _ _ hp _ _ =>
      simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
      obtain ⟨rfl, -⟩ := hh
      exact ⟨hp.wf _ _ hA, (req _).2, fun hr => hp.ready hr _ _ hA⟩
  | ret hk hB => simp [Thread.head] at hh

/-! ## Preservation by a step (B1.7, P33; B1.8, P36) -/

variable {P : RealParams I}

/-- B1.3.5: the class `fail` of an ordinary request in the control layer is the `fail` of the
interface: an ordinary request is not realization-fallible. -/
theorem plain_fail {r : ReqOf I .plain} {o : I.Obs r.1} {s : I.State} (h : P.Fail r.1 c o s) :
    I.fail r.1 c o s := by
  rcases h with h | ⟨-, hf, -⟩
  · exact h
  · rcases P.fallible_kind _ hf with hk | hk <;> rw [r.2] at hk <;> cases hk

/-- **B1.7, P31, P33**: a step of the context inside a derived program, with an admissible
observation: the context has trapped, is inside, or has just completed the program normally in a
state where `Post` holds; an operation step is within the guarantee. -/
theorem inside_own_step {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I}
    (hin : Inside J R c rdy k₀ Post th cfg.st) (hth : cfg.thr c = some th)
    (hst : EStep P R cfg l cfg') (hl : l.ctx = c)
    (hdom : ∀ (r : I.Req) (o : I.Obs r) (w : Nat), l = .op c r o w → J.dom r o cfg.st) :
    (∃ th', cfg'.thr c = some th' ∧ After J R c rdy k₀ Post th' cfg'.st) ∧
      (l.IsOp → J.guar cfg.st cfg'.st) := by
  cases hst with
  | @ctl _ c' th₁ hth₁ hh e =>
    obtain rfl : c' = c := hl
    obtain rfl : th₁ = th := Option.some.inj (hth₁.symm.trans hth)
    subst e
    refine ⟨⟨th₁.ctlStep, getT_setT_self hth, ?_⟩, fun h => h.elim⟩
    show After J R c' rdy k₀ Post th₁.ctlStep cfg.st
    cases hin with
    | @run A B p O k env s hd hk hA =>
      cases hd with
      | skip _ himp => exact after_ret hk (himp _ _ hA)
      | seq hp hq => exact .inr (.inl (.run (k := .seq _ :: k) hp (.seq hq hk) hA))
      | @ite _ _ b p q _ _ _ hp hq =>
        show After J R c' rdy k₀ Post ⟨.run (if b env = true then p else q), k ++ k₀, env, false⟩
          cfg.st
        cases hb : b env with
        | true =>
          simp only [↓reduceIte]
          exact .inr (.inl (.run hp hk ⟨hA, hb⟩))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact .inr (.inl (.run hq hk ⟨hA, hb⟩))
      | opTrap _ => simp [Thread.head] at hh
      | opCont _ _ _ => simp [Thread.head] at hh
    | ret hk hB =>
      cases hk with
      | seq hq hk' => exact .inr (.inl (.run hq hk' hB))
  | @op _ c' th₁ r h o st' w hth₁ hh hs hav hw e =>
    obtain rfl : c' = c := hl
    obtain rfl : th₁ = th := Option.some.inj (hth₁.symm.trans hth)
    subst e
    have hdo := hdom r o w rfl
    cases hin with
    | @run A B p O k env s hd hk hA =>
      cases hd with
      | skip _ _ => simp [Thread.head] at hh
      | seq _ _ => simp [Thread.head] at hh
      | ite _ _ _ => simp [Thread.head] at hh
      | opTrap hp =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        obtain ⟨rfl, -⟩ := hh
        exact ⟨⟨_, getT_setT_self hth, after_ret hk (hp.transfer _ _ hA o hdo st' hs)⟩,
          fun _ => hp.guar _ _ hA o hdo st' hs⟩
      | opCont hp _ _ =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        obtain ⟨rfl, -⟩ := hh
        exact ⟨⟨_, getT_setT_self hth, after_ret hk (hp.transfer _ _ hA o hdo st' hs)⟩,
          fun _ => hp.guar _ _ hA o hdo st' hs⟩
    | ret hk hB => simp [Thread.head] at hh
  | @fail _ c' th₁ r h o hth₁ hh hf e =>
    obtain rfl : c' = c := hl
    obtain rfl : th₁ = th := Option.some.inj (hth₁.symm.trans hth)
    subst e
    refine ⟨⟨th₁.failStep h, getT_setT_self hth, ?_⟩, fun hop => hop.elim⟩
    show After J R c' rdy k₀ Post (th₁.failStep h) cfg.st
    cases hin with
    | @run A B p O k env s hd hk hA =>
      cases hd with
      | skip _ _ => simp [Thread.head] at hh
      | seq _ _ => simp [Thread.head] at hh
      | ite _ _ _ => simp [Thread.head] at hh
      | opTrap hp =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq,
          Option.some.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact .inl rfl
      | opCont hp hfail hq =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq,
          Option.some.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact .inr (.inl (.run hq hk (hfail _ _ hA o (plain_fail hf))))
    | ret hk hB => simp [Thread.head] at hh

/-- **B1.7, P33**: a step of another context keeps the control state of the context
(`estep_other`) and, when its operation step is a transition of `rely`, keeps it inside the
derived program. A step that is not an operation step changes no state (`estep_ctl_state`). -/
theorem inside_other_step {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I}
    (hin : Inside J R c rdy k₀ Post th cfg.st) (hth : cfg.thr c = some th)
    (hst : EStep P R cfg l cfg') (hl : l.ctx ≠ c)
    (hrely : ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), l = .op d r o w →
      J.rely cfg.st cfg'.st ∧ (I.kind r = .create → I.newCtx cfg.st ≠ c)) :
    cfg'.thr c = some th ∧ Inside J R c rdy k₀ Post th cfg'.st := by
  refine ⟨(estep_other hst (fun h => hl h.symm) fun d r o w e hk =>
    (hrely d r o w e).2 hk).trans hth, ?_⟩
  cases l with
  | op d r o w => exact hin.rely (hrely d r o w rfl).1
  | ctl d => rw [estep_ctl_state hst (fun h => h)]; exact hin
  | fail d r o => rw [estep_ctl_state hst (fun h => h)]; exact hin

/-! ## Correction along a run (B1.7, P31, P33; B1.8, P36) -/

/-- The hypotheses on one step of a run, for the context `c` (B1.7, P33): the observation of an
operation step of `c` is admissible; an operation step of another context is a transition of
`rely`, and it gives the identity of `c` to no created context. Steps that are not operation
steps change no state and carry no hypothesis. -/
def StepHyp (J : Judgment I Ob) (c : Nat) (s : I.State) : StepLabel I → I.State → Prop
  | .op d r o _, s' => (d = c → J.dom r o s) ∧
      (d ≠ c → J.rely s s' ∧ (I.kind r = .create → I.newCtx s ≠ c))
  | _, _ => True

/-- The hypotheses on the steps of a run from the state `s`. -/
def RunHyp (J : Judgment I Ob) (c : Nat) : I.State → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | s, x :: tr => StepHyp J c s x.1 x.2.st ∧ RunHyp J c x.2.st tr

/-- The context has completed the program normally at a configuration that a prefix of the run
reaches, where `Post` holds for its environment. -/
def Completed (P : RealParams I) (R : ResultFn I) (pol : TrapPolicy) (c : Nat)
    (k₀ : List (Kont I)) (Post : APred I) (cfg : Config I)
    (tr : List (StepLabel I × Config I)) : Prop :=
  ∃ tr₁ tr₂ cfg₁ env₁, tr = tr₁ ++ tr₂ ∧ ERun P R pol cfg tr₁ cfg₁ ∧
    cfg₁.thr c = some ⟨.ret, k₀, env₁, false⟩ ∧ Post env₁ cfg₁.st

/-- Along a run, a context that has trapped or is inside a derived program has trapped, is
inside, or has completed the program normally with `Post`. -/
theorem inside_run {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hrun : ERun P R pol cfg tr cfg') :
    ∀ {th : Thread I}, cfg.thr c = some th →
      (th.trapped = true ∨ Inside J R c rdy k₀ Post th cfg.st) → RunHyp J c cfg.st tr →
      (∃ th', cfg'.thr c = some th' ∧
        (th'.trapped = true ∨ Inside J R c rdy k₀ Post th' cfg'.st)) ∨
      Completed P R pol c k₀ Post cfg tr := by
  induction hrun with
  | nil => exact fun hth hg _ => .inl ⟨_, hth, hg⟩
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    intro th hth hg hh
    have hnext : ∀ th₁ : Thread I, cfg₁.thr c = some th₁ →
        (th₁.trapped = true ∨ Inside J R c rdy k₀ Post th₁ cfg₁.st) →
        (∃ th', cfg₂.thr c = some th' ∧
          (th'.trapped = true ∨ Inside J R c rdy k₀ Post th' cfg₂.st)) ∨
        Completed P R pol c k₀ Post cfg ((l, cfg₁) :: tr) := fun th₁ h₁ g₁ => by
      rcases ih h₁ g₁ hh.2 with h | ⟨tr₁, tr₂, cfg', env₁, e, hr, ht, hp⟩
      · exact .inl h
      · exact .inr ⟨(l, cfg₁) :: tr₁, tr₂, cfg', env₁, by rw [e]; rfl, .cons hst hr, ht, hp⟩
    by_cases hl : l.ctx = c
    · rcases hg with htr | hin
      · exact absurd hst.2 (fun h => etrapped_no_step h ⟨th, hl ▸ hth, head_trapped_iff.2 htr⟩)
      · obtain ⟨⟨th', hth', haft⟩, -⟩ := inside_own_step hin hth hst.2 hl (fun r o w e => by
          subst e
          exact hh.1.1 rfl)
        rcases haft with h | h | ⟨env₁, rfl, hp⟩
        · exact hnext th' hth' (.inl h)
        · exact hnext th' hth' (.inr h)
        · exact .inr ⟨[(l, cfg₁)], tr, cfg₁, env₁, rfl, .cons hst .nil, hth', hp⟩
    · have hrely : ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), l = .op d r o w →
          J.rely cfg.st cfg₁.st ∧ (I.kind r = .create → I.newCtx cfg.st ≠ c) := by
        intro d r o w e
        subst e
        exact hh.1.2 hl
      rcases hg with htr | hin
      · exact hnext th ((estep_other hst.2 (fun h => hl h.symm) fun d r o w e hk =>
          (hrely d r o w e).2 hk).trans hth) (.inl htr)
      · obtain ⟨hth', hin'⟩ := inside_other_step hin hth hst.2 hl hrely
        exact hnext th hth' (.inr hin')

/-- **Correction of the judgment** (B1.7, P31, P33; B1.8, P36). If `A ⊢ p ⇒ Post` and the
context `c` runs `p` from an environment and a state of `A`, with the continuation `k₀`, then at
the end of every run from this configuration that satisfies `RunHyp`:

* either `c` has trapped or is still inside `p`: it is not `PendingReject`; every request it is
  in front of satisfies its formation contract, has an admissible observation and is of class
  `reject` for no admissible observation;
* or `c` has completed `p` normally at a configuration that a prefix of the run reaches, where
  `Post` holds.

The statement says nothing of `c` after the completion of `p`: what `k₀` then presents, the
context-end request of a created context for instance, is outside the judgment. -/
theorem derives_sound (hr : rdy) {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} {A : APred I} {p : Prog I} {O : List Ob} {env : Env}
    (hd : Derives J R c rdy A p Post O) (hth : cfg.thr c = some ⟨.run p, k₀, env, false⟩)
    (hA : A env cfg.st) (hrun : ERun P R pol cfg tr cfg') (hh : RunHyp J c cfg.st tr) :
    (¬ cfg'.PendingReject c ∧ ∀ r, cfg'.Fronts c r →
      J.wf r ∧ (∃ o, J.dom r o cfg'.st) ∧ ∀ o, J.dom r o cfg'.st → ¬ I.reject r c o cfg'.st) ∨
    Completed P R pol c k₀ Post cfg tr := by
  rcases inside_run hrun hth (.inr (.run (k := []) hd .nil hA)) hh with ⟨th', hth', hg⟩ | h
  · refine .inl ?_
    have hfr : ∀ r, cfg'.Fronts c r → J.wf r ∧ (∃ o, J.dom r o cfg'.st) ∧
        ∀ o, J.dom r o cfg'.st → ¬ I.reject r c o cfg'.st := by
      rintro r ⟨th₁, hd₁, hth₁, hh₁⟩
      obtain rfl : th₁ = th' := Option.some.inj (hth₁.symm.trans hth')
      rcases hg with htr | hin
      · rw [head_trapped_iff.2 htr] at hh₁
        cases hh₁
      · exact ⟨(hin.front hh₁).1, (hin.front hh₁).2.2 hr⟩
    refine ⟨?_, hfr⟩
    rintro ⟨r, hf, hall⟩
    obtain ⟨-, ⟨o, ho⟩, hn⟩ := hfr r hf
    exact hn o ho (hall o)
  · exact .inr h

/-- **B1.7, P34; B1.8, P36**: the transfer part of the judgment gives the local formation of the
requests. Under the hypotheses of `derives_sound` without `Ready`: at the end of every run, the
request that `c` is in front of inside `p` satisfies its formation contract, or `c` has completed
`p` normally with `Post`. -/
theorem derives_wf {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} {A : APred I} {p : Prog I} {O : List Ob} {env : Env}
    (hd : Derives J R c rdy A p Post O) (hth : cfg.thr c = some ⟨.run p, k₀, env, false⟩)
    (hA : A env cfg.st) (hrun : ERun P R pol cfg tr cfg') (hh : RunHyp J c cfg.st tr) :
    (∀ r, cfg'.Fronts c r → J.wf r) ∨ Completed P R pol c k₀ Post cfg tr := by
  rcases inside_run hrun hth (.inr (.run (k := []) hd .nil hA)) hh with ⟨th', hth', hg⟩ | h
  · refine .inl ?_
    rintro r ⟨th₁, hd₁, hth₁, hh₁⟩
    obtain rfl : th₁ = th' := Option.some.inj (hth₁.symm.trans hth')
    rcases hg with htr | hin
    · rw [head_trapped_iff.2 htr] at hh₁
      cases hh₁
    · exact (hin.front hh₁).1
  · exact .inr h

/-! ## Local formation of the requests along a trace (B1.7, P34; B1.8, P36) -/

/-- The context has completed its program and only its end remains: it is in front of the
context-end request, or it has finished. -/
def Ended (th : Thread I) : Prop :=
  ∃ env, th = ⟨.ret, [.finish], env, false⟩ ∨ th = ⟨.ret, [], env, false⟩

/-- A context that has completed its program takes no step but the successful step of its
context-end request, after which it has finished. -/
theorem ended_step {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I} (he : Ended th)
    (hth : cfg.thr c = some th) (hst : EStep P R cfg l cfg') (hl : l.ctx = c) :
    (∀ (r : I.Req) (o : I.Obs r) (w : Nat), l = .op c r o w → r = I.finishReq) ∧
      ∃ th', cfg'.thr c = some th' ∧ Ended th' := by
  obtain ⟨env, rfl | rfl⟩ := he
  · cases hst with
    | @ctl _ c' th₁ hth₁ hh e =>
      obtain rfl : c' = c := hl
      obtain rfl := Option.some.inj (hth₁.symm.trans hth)
      simp [Thread.head] at hh
    | @op _ c' th₁ r h o st' w hth₁ hh hs hav hw e =>
      obtain rfl : c' = c := hl
      obtain rfl := Option.some.inj (hth₁.symm.trans hth)
      subst e
      simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
      obtain ⟨rfl, -⟩ := hh
      refine ⟨fun r' o' w' e => ?_, _, getT_setT_self hth, env, .inr rfl⟩
      cases e
      rfl
    | @fail _ c' th₁ r h o hth₁ hh hf e =>
      obtain rfl : c' = c := hl
      obtain rfl := Option.some.inj (hth₁.symm.trans hth)
      simp [Thread.head] at hh
  · obtain ⟨_, hk, -⟩ := hst.toKStep
    exact (finished_no_step hk ⟨_, hl ▸ hth, rfl⟩).elim

/-- The hypotheses on the steps of the other contexts in a run from the state `s` (B1.7, P33):
each of their operation steps is a transition of `rely`, and gives the identity of `c` to no
created context. Nothing is supposed of their observations. -/
def OtherHyp (J : Judgment I Ob) (c : Nat) : I.State → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | s, x :: tr =>
    (∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op d r o w → d ≠ c →
      J.rely s x.2.st ∧ (I.kind r = .create → I.newCtx s ≠ c)) ∧ OtherHyp J c x.2.st tr

/-- Under a rely that every transition satisfies, a run in which no operation step is of kind
`create` satisfies `OtherHyp`. -/
theorem otherHyp_of_noCreate (hrely : ∀ s s', J.rely s s') :
    ∀ (s : I.State) (tr : List (StepLabel I × Config I)),
      (∀ x ∈ tr, ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op d r o w →
        I.kind r ≠ .create) → OtherHyp J c s tr
  | _, [], _ => trivial
  | _, x :: tr, h =>
    ⟨fun d r o w e _ => ⟨hrely _ _, fun hk => absurd hk (h x List.mem_cons_self d r o w e)⟩,
      otherHyp_of_noCreate hrely x.2.st tr fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **Local formation along a trace**, for the context `c` (B1.7, P34): the request of each
operation step of `c` satisfies its formation contract, or is the context-end request, as long
as the observations of the earlier operation steps of `c` are admissible. Nothing is supposed of
the observations of the other contexts. -/
def LocalTr (J : Judgment I Ob) (c : Nat) : I.State → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | s, x :: tr =>
    (∀ (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op c r o w → J.wf r ∨ r = I.finishReq) ∧
      ((∀ (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op c r o w → J.dom r o s) →
        LocalTr J c x.2.st tr)

/-- The request of an operation step is the request its context is in front of. -/
theorem estep_op_head {cfg cfg' : Config I} {d w : Nat} {r : I.Req} {o : I.Obs r}
    (h : EStep P R cfg (.op d r o w) cfg') :
    ∃ th hd, cfg.thr d = some th ∧ th.head = .req r hd := by
  cases h with
  | op hth hh _ _ _ _ => exact ⟨_, _, hth, hh⟩

/-- Along a run, a context that has trapped, is inside a derived program or has completed it,
when the continuation on entry is empty or is the context end, satisfies `LocalTr`. -/
theorem localTr_run (hk : k₀ = [] ∨ k₀ = [.finish]) {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hrun : ERun P R pol cfg tr cfg') :
    ∀ {th : Thread I}, cfg.thr c = some th →
      (th.trapped = true ∨ Inside J R c rdy k₀ Post th cfg.st ∨ Ended th) →
      OtherHyp J c cfg.st tr → LocalTr J c cfg.st tr := by
  induction hrun with
  | nil => exact fun _ _ _ => trivial
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    intro th hth hinv hoth
    by_cases hl : l.ctx = c
    · rcases hinv with htr | hin | hen
      · exact absurd hst.2 (fun h => etrapped_no_step h ⟨th, hl ▸ hth, head_trapped_iff.2 htr⟩)
      · refine ⟨fun r o w e => ?_, fun hdom => ?_⟩
        · subst e
          obtain ⟨th₁, hd, hth₁, hh⟩ := estep_op_head hst.2
          obtain rfl := Option.some.inj (hth₁.symm.trans hth)
          exact .inl (hin.front hh).1
        · obtain ⟨⟨th', hth', haft⟩, -⟩ := inside_own_step hin hth hst.2 hl hdom
          refine ih hth' ?_ hoth.2
          rcases haft with h | h | ⟨env, rfl, -⟩
          · exact .inl h
          · exact .inr (.inl h)
          · rcases hk with rfl | rfl
            · exact .inr (.inr ⟨env, .inr rfl⟩)
            · exact .inr (.inr ⟨env, .inl rfl⟩)
      · obtain ⟨hfin, th', hth', hen'⟩ := ended_step hen hth hst.2 hl
        exact ⟨fun r o w e => .inr (hfin r o w e), fun _ => ih hth' (.inr (.inr hen')) hoth.2⟩
    · refine ⟨fun r o w (e : l = .op c r o w) => absurd (by rw [e]; rfl) hl, fun _ => ?_⟩
      have hrely : ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), l = .op d r o w →
          J.rely cfg.st cfg₁.st ∧ (I.kind r = .create → I.newCtx cfg.st ≠ c) := by
        intro d r o w e
        refine hoth.1 d r o w e ?_
        rintro rfl
        exact hl (by rw [e]; rfl)
      have hth' : cfg₁.thr c = some th :=
        (estep_other hst.2 (fun h => hl h.symm) fun d r o w e hkd =>
          (hrely d r o w e).2 hkd).trans hth
      refine ih hth' ?_ hoth.2
      rcases hinv with htr | hin | hen
      · exact .inl htr
      · exact .inr (.inl (inside_other_step hin hth hst.2 hl hrely).2)
      · exact .inr (.inr hen)

/-- **Local formation of the requests of an accepted body** (B1.7, P34; B1.8, P36). If
`A ⊢ p ⇒ Post`, with or without `Ready`, and the context `c` runs `p` from an environment and a
state of `A`, as its whole program or as the body of a created context, then every run from this
configuration in which the operation steps of the other contexts are transitions of `rely`
satisfies `LocalTr`: the request of each operation step of `c` satisfies its formation contract
as long as the observations of its earlier steps are admissible. The observations of the other
contexts are arbitrary. -/
theorem derives_localTr (hk : k₀ = [] ∨ k₀ = [.finish]) {pol : TrapPolicy}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} {A : APred I} {p : Prog I}
    {O : List Ob} {env : Env} (hd : Derives J R c rdy A p Post O)
    (hth : cfg.thr c = some ⟨.run p, k₀, env, false⟩) (hA : A env cfg.st)
    (hrun : ERun P R pol cfg tr cfg') (hoth : OtherHyp J c cfg.st tr) :
    LocalTr J c cfg.st tr :=
  localTr_run hk hrun hth (.inr (.inl (.run (k := []) hd .nil hA))) hoth

/-! ## Accepted configurations (B1.7, P33) -/

/-- An **accepted configuration** (B1.7, P31, P33), for a judgment `Js c` per context and the set
`S` of its contexts:

* `body`: each context that has neither trapped nor completed its program runs, as its whole
  program or as the body of a created context, a program that has a derivation from an analysis
  state that holds; the protocol premises that the derivation records are supplied (`PC`);
* `compat`: the rely of each context contains the guarantee of every other one: the effects that
  the judgment of the other context allows to its body;
* `ends`: the rely of each context contains the context end of every other one, a step that the
  judgment does not derive.

`compat` and `ends` are what justifies the rely; the definition supposes no run. -/
structure Accepted (Js : Nat → Judgment I Ob) (R : ResultFn I) (rdy : Prop) (S : Nat → Prop)
    (PC : Nat → Ob → Prop) (k₀ : Nat → List (Kont I)) (Post : Nat → APred I) (cfg : Config I) :
    Prop where
  cont : ∀ c, k₀ c = [] ∨ k₀ c = [.finish]
  body : ∀ c th, cfg.thr c = some th → S c ∧ (th.trapped = true ∨ Ended th ∨
    ∃ (A : APred I) (p : Prog I) (O : List Ob) (env : Env), th = ⟨.run p, k₀ c, env, false⟩ ∧
      Derives (Js c) R c rdy A p (Post c) O ∧ A env cfg.st ∧ ∀ ob ∈ O, PC c ob)
  compat : ∀ c d, S c → S d → d ≠ c → ∀ s s', (Js d).guar s s' → (Js c).rely s s'
  ends : ∀ c d, S c → S d → d ≠ c → ∀ (o : I.Obs I.finishReq) s s',
    I.step I.finishReq d o s s' → (Js c).rely s s'

/-- The state of a context of an accepted configuration along a run: it has trapped, it is inside
its body, or it has completed it. -/
def Live (Js : Nat → Judgment I Ob) (R : ResultFn I) (rdy : Prop) (S : Nat → Prop)
    (k₀ : Nat → List (Kont I)) (Post : Nat → APred I) (cfg : Config I) : Prop :=
  ∀ c th, cfg.thr c = some th → S c ∧
    (th.trapped = true ∨ Inside (Js c) R c rdy (k₀ c) (Post c) th cfg.st ∨ Ended th)

/-- The hypothesis on the observations of a run from the state `s`: the observation of each step
of a request of kind `plain` is admissible for the judgment of its context. -/
def DomHyp (Js : Nat → Judgment I Ob) : I.State → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | s, x :: tr =>
    (∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op d r o w → I.kind r = .plain →
      (Js d).dom r o s) ∧ DomHyp Js x.2.st tr

/-- When every observation is admissible, every run satisfies `DomHyp`. -/
theorem domHyp_of_all {Js : Nat → Judgment I Ob}
    (h : ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (s : I.State), (Js d).dom r o s) :
    ∀ (s : I.State) (tr : List (StepLabel I × Config I)), DomHyp Js s tr
  | _, [] => trivial
  | _, x :: tr => ⟨fun d r o _ _ _ => h d r o _, domHyp_of_all h x.2.st tr⟩

section Configuration

variable {Js : Nat → Judgment I Ob} {S : Nat → Prop} {ks : Nat → List (Kont I)}
  {Posts : Nat → APred I}

/-- **The rely of each context is justified by the guarantees of the others** (B1.7, P33). In a
configuration whose contexts are all trapped, inside their accepted bodies or ended, a step whose
observation is admissible leads to such a configuration: the step of a context inside its body is
a transition of its guarantee, hence of the rely of every other context; the step of an ended
context is its context end; and no step creates a context. -/
theorem live_step (hk : ∀ c, ks c = [] ∨ ks c = [.finish])
    (hcompat : ∀ c d, S c → S d → d ≠ c → ∀ s s', (Js d).guar s s' → (Js c).rely s s')
    (hends : ∀ c d, S c → S d → d ≠ c → ∀ (o : I.Obs I.finishReq) s s',
      I.step I.finishReq d o s s' → (Js c).rely s s')
    {cfg cfg' : Config I} {l : StepLabel I} (hinv : Live Js R rdy S ks Posts cfg)
    (hst : EStep P R cfg l cfg')
    (hdom : ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), l = .op d r o w →
      I.kind r = .plain → (Js d).dom r o cfg.st) :
    Live Js R rdy S ks Posts cfg' := by
  obtain ⟨thd, hthd⟩ := hst.thr
  obtain ⟨hSd, hd⟩ := hinv _ _ hthd
  -- the kind of the request of an operation step of the stepping context
  have hkind : ∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), l = .op d r o w →
      I.kind r = .plain ∨ I.kind r = .finish := by
    intro d r o w e
    subst e
    obtain ⟨th₁, h₁, hth₁, hh⟩ := estep_op_head hst
    obtain rfl := Option.some.inj (hth₁.symm.trans hthd)
    rcases hd with htr | hin | hen
    · exact absurd (head_trapped_iff.2 htr) (by rw [hh]; exact fun h => by cases h)
    · exact .inl (hin.front hh).2.1
    · exact .inr ((ended_step hen hthd hst rfl).1 r o w rfl ▸ I.finish_kind)
  have hfresh : ∀ (c : Nat) (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), l = .op d r o w →
      I.kind r = .create → I.newCtx cfg.st ≠ c := by
    intro c d r o w e hc
    rcases hkind d r o w e with h | h <;> rw [h] at hc <;> cases hc
  -- the state of the stepping context after the step, and the rely of the others
  have hown : (∃ th', cfg'.thr l.ctx = some th' ∧
      (th'.trapped = true ∨ Inside (Js l.ctx) R l.ctx rdy (ks l.ctx) (Posts l.ctx) th' cfg'.st ∨
        Ended th')) ∧
      ∀ c, S c → c ≠ l.ctx → l.IsOp → (Js c).rely cfg.st cfg'.st := by
    rcases hd with htr | hin | hen
    · exact (etrapped_no_step hst ⟨thd, hthd, head_trapped_iff.2 htr⟩).elim
    · obtain ⟨⟨th', hth', haft⟩, hg⟩ := inside_own_step hin hthd hst rfl fun r o w e =>
        hdom _ r o w e (by
          obtain ⟨th₁, h₁, hth₁, hh⟩ := estep_op_head (e ▸ hst)
          obtain rfl := Option.some.inj (hth₁.symm.trans hthd)
          exact (hin.front hh).2.1)
      refine ⟨⟨th', hth', ?_⟩, fun c hSc hc hop => hcompat c _ hSc hSd (Ne.symm hc) _ _ (hg hop)⟩
      rcases haft with h | h | ⟨env, rfl, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · rcases hk l.ctx with e | e
        · exact .inr (.inr ⟨env, .inr (by rw [e])⟩)
        · exact .inr (.inr ⟨env, .inl (by rw [e])⟩)
    · obtain ⟨hfin, th', hth', hen'⟩ := ended_step hen hthd hst rfl
      refine ⟨⟨th', hth', .inr (.inr hen')⟩, fun c hSc hc hop => ?_⟩
      cases l with
      | op d r o w =>
        obtain rfl := hfin r o w rfl
        exact hends c d hSc hSd (Ne.symm hc) o _ _ hst.op_state
      | ctl d => exact hop.elim
      | fail d r o => exact hop.elim
  obtain ⟨⟨th', hth', hlive'⟩, hrely⟩ := hown
  intro c th hth
  by_cases hc : c = l.ctx
  · subst hc
    obtain rfl := Option.some.inj (hth'.symm.trans hth)
    exact ⟨hSd, hlive'⟩
  · have hth₀ : cfg.thr c = some th :=
      (estep_other hst hc fun d r o w e hkd => hfresh c d r o w e hkd).symm.trans hth
    obtain ⟨hSc, hl⟩ := hinv c th hth₀
    refine ⟨hSc, ?_⟩
    rcases hl with htr | hin | hen
    · exact .inl htr
    · refine .inr (.inl (inside_other_step hin hth₀ hst (fun h => hc h.symm)
        fun d r o w e => ⟨hrely c hSc hc (by rw [e]; trivial), hfresh c d r o w e⟩).2)
    · exact .inr (.inr hen)

/-- `Live` along a run whose observations are admissible. -/
theorem live_run (hk : ∀ c, ks c = [] ∨ ks c = [.finish])
    (hcompat : ∀ c d, S c → S d → d ≠ c → ∀ s s', (Js d).guar s s' → (Js c).rely s s')
    (hends : ∀ c d, S c → S d → d ≠ c → ∀ (o : I.Obs I.finishReq) s s',
      I.step I.finishReq d o s s' → (Js c).rely s s')
    {pol : TrapPolicy} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)}
    (hrun : ERun P R pol cfg tr cfg') :
    Live Js R rdy S ks Posts cfg → DomHyp Js cfg.st tr → Live Js R rdy S ks Posts cfg' := by
  induction hrun with
  | nil => exact fun h _ => h
  | cons hst _ ih => exact fun h hd => ih (live_step hk hcompat hends h hst.2 hd.1) hd.2

/-- The contexts of an accepted configuration stay trapped, inside their bodies or ended along
every run whose observations are admissible. No rely is supposed of the run. -/
theorem accepted_live {PC : Nat → Ob → Prop} {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hacc : Accepted Js R rdy S PC ks Posts cfg)
    (hrun : ERun P R pol cfg tr cfg') (hdom : DomHyp Js cfg.st tr) :
    Live Js R rdy S ks Posts cfg' := by
  refine live_run hacc.cont hacc.compat hacc.ends hrun (fun d th hth => ?_) hdom
  obtain ⟨hS, htr | hen | ⟨A, p, O, env, rfl, hd, hA, -⟩⟩ := hacc.body d th hth
  · exact ⟨hS, .inl htr⟩
  · exact ⟨hS, .inr (.inr hen)⟩
  · exact ⟨hS, .inr (.inl (.run (k := []) hd .nil hA))⟩

/-- **Correction of the acceptance of a configuration** (B1.7, P31, P33). From an accepted
configuration, at the end of every run whose observations are admissible, no context is in front
of a request of class `reject` for every observation, except possibly a context that has
completed its body and is in front of its context end, which the judgment does not derive. The
rely of each context is not a hypothesis on the run: it follows from `compat` and `ends`. -/
theorem accepted_sound {PC : Nat → Ob → Prop} (hr : rdy) {pol : TrapPolicy}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)}
    (hacc : Accepted Js R rdy S PC ks Posts cfg) (hrun : ERun P R pol cfg tr cfg')
    (hdom : DomHyp Js cfg.st tr) (c : Nat) (hrej : cfg'.PendingReject c) :
    ∃ th, cfg'.thr c = some th ∧ Ended th := by
  obtain ⟨r, ⟨th, h, hth, hh⟩, hall⟩ := hrej
  rcases (accepted_live hacc hrun hdom c th hth).2 with htr | hin | hen
  · exact absurd (head_trapped_iff.2 htr) (by rw [hh]; exact fun h => by cases h)
  · obtain ⟨⟨o, ho⟩, hno⟩ := (hin.front hh).2.2 hr
    exact absurd (hall o) (hno o ho)
  · exact ⟨th, hth, hen⟩

/-- **Local formation in an accepted configuration** (B1.7, P34), with or without `Ready`. From
an accepted configuration, at the end of every run whose observations are admissible, the
request a context is in front of satisfies its formation contract, or is its context end. -/
theorem accepted_wf {PC : Nat → Ob → Prop} {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hacc : Accepted Js R rdy S PC ks Posts cfg)
    (hrun : ERun P R pol cfg tr cfg') (hdom : DomHyp Js cfg.st tr) (c : Nat) (r : I.Req)
    (hf : cfg'.Fronts c r) : (Js c).wf r ∨ r = I.finishReq := by
  obtain ⟨th, h, hth, hh⟩ := hf
  rcases (accepted_live hacc hrun hdom c th hth).2 with htr | hin | ⟨env, rfl | rfl⟩
  · exact absurd (head_trapped_iff.2 htr) (by rw [hh]; exact fun h => by cases h)
  · exact .inl (hin.front hh).1
  · simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
    exact .inr hh.1.symm
  · simp [Thread.head] at hh

end Configuration

/-! ## A context alone (B1.7, P31, P33) -/

/-- A context inside a derived program creates no context: its construct is not a `spawn`. -/
theorem Inside.child {th : Thread I} {s : I.State} (h : Inside J R c rdy k₀ Post th s) :
    th.child = none := by
  cases h with
  | run hd _ _ => cases hd <;> rfl
  | ret _ _ => rfl

/-- The hypotheses on the steps of the context `c` in a run from the state `s`: the observation
of each of its operation steps is admissible. -/
def OwnHyp (J : Judgment I Ob) (c : Nat) : I.State → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | s, x :: tr =>
    (∀ (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op c r o w → J.dom r o s) ∧
      OwnHyp J c x.2.st tr

/-- When every observation is admissible, every run satisfies `OwnHyp`. -/
theorem ownHyp_of_all (h : ∀ (r : I.Req) (o : I.Obs r) (s : I.State), J.dom r o s) :
    ∀ (s : I.State) (tr : List (StepLabel I × Config I)), OwnHyp J c s tr
  | _, [] => trivial
  | _, x :: tr => ⟨fun r o _ _ => h r o _, ownHyp_of_all h x.2.st tr⟩

/-- The contexts of a configuration that has one control state. -/
theorem solo_thr {cfg : Config I} {th u : Thread I} {d : Nat} (hth : cfg.threads = [(c, th)])
    (h : cfg.thr d = some u) : d = c ∧ u = th := by
  unfold Config.thr at h
  rw [hth] at h
  by_cases hd : c = d
  · simp only [getT, hd, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hd.symm, h.symm⟩
  · simp [getT, hd] at h

/-- The control state of the only context of a configuration. -/
theorem solo_thr_self {cfg : Config I} {th : Thread I} (hth : cfg.threads = [(c, th)]) :
    cfg.thr c = some th := by
  unfold Config.thr
  rw [hth]
  simp [getT]

/-- A step of a configuration whose only context creates no context is a step of this context,
which stays the only one. -/
theorem solo_step {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I}
    (hth : cfg.threads = [(c, th)]) (hc : th.child = none) (hst : EStep P R cfg l cfg') :
    ∃ th', cfg'.threads = [(c, th')] := by
  cases hst with
  | @ctl _ c' th₁ hth₁ _ e =>
    obtain ⟨rfl, rfl⟩ := solo_thr hth hth₁
    subst e
    exact ⟨th₁.ctlStep, by simp [Config.setThr, hth, setT]⟩
  | @op _ c' th₁ r h o st' w hth₁ _ _ _ _ e =>
    obtain ⟨rfl, rfl⟩ := solo_thr hth hth₁
    subst e
    exact ⟨th₁.resStep (R r c' o cfg.st st'), by simp [Config.afterRes, hth, setT, hc]⟩
  | @fail _ c' th₁ r h o hth₁ _ _ e =>
    obtain ⟨rfl, rfl⟩ := solo_thr hth hth₁
    subst e
    exact ⟨th₁.failStep h, by simp [Config.setThr, hth, setT]⟩

/-- Along a run of a configuration whose only context has trapped, is inside a derived program
or has completed it, the context stays the only one, and has trapped, is inside or has completed
the program with `Post`. No hypothesis on other contexts: there is none. -/
theorem solo_run {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hrun : ERun P R pol cfg tr cfg') :
    ∀ {th : Thread I}, cfg.threads = [(c, th)] → After J R c rdy [] Post th cfg.st →
      OwnHyp J c cfg.st tr →
      ∃ th', cfg'.threads = [(c, th')] ∧ After J R c rdy [] Post th' cfg'.st := by
  induction hrun with
  | nil => exact fun hth ha _ => ⟨_, hth, ha⟩
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    intro th hth ha hh
    have hthr := solo_thr_self hth
    obtain ⟨u, hu⟩ := hst.2.thr
    obtain ⟨hl, rfl⟩ := solo_thr hth hu
    rw [hl] at hu
    rcases ha with htr | hin | ⟨env, rfl, hp⟩
    · exact absurd hst.2 (fun h => etrapped_no_step h ⟨u, hl ▸ hthr, head_trapped_iff.2 htr⟩)
    · obtain ⟨th', hth'⟩ := solo_step hth hin.child hst.2
      obtain ⟨⟨th'', hthr', haft⟩, -⟩ := inside_own_step hin hthr hst.2 hl fun r o w e =>
        hh.1 r o w e
      obtain rfl : th'' = th' := Option.some.inj (hthr'.symm.trans (solo_thr_self hth'))
      exact ih hth' haft hh.2
    · obtain ⟨_, hk, -⟩ := hst.2.toKStep
      exact (finished_no_step hk ⟨_, hl ▸ hthr, rfl⟩).elim

/-- **Correction of the judgment for a context alone** (B1.7, P31, P33; B1.8, P36). If
`A ⊢ p ⇒ Post` and `p` is the program of the only context of a configuration, from an
environment and a state of `A`, then at the end of every run from this configuration in which the
observations of the context are admissible:

* every request the context is in front of satisfies its formation contract and, when the
  judgment asks for `Ready`, has an admissible observation and is of class `reject` for no
  admissible observation: the context is not `PendingReject`;
* if the context has completed `p` normally, `Post` holds.

No rely hypothesis: a derived program creates no context, hence no other context steps. -/
theorem derives_sound_solo {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} {A : APred I} {p : Prog I} {O : List Ob} {env : Env}
    (hd : Derives J R c rdy A p Post O) (hth : cfg.threads = [(c, ⟨.run p, [], env, false⟩)])
    (hA : A env cfg.st) (hrun : ERun P R pol cfg tr cfg') (hh : OwnHyp J c cfg.st tr) :
    (∀ r, cfg'.Fronts c r → J.wf r ∧
      (rdy → (∃ o, J.dom r o cfg'.st) ∧ ∀ o, J.dom r o cfg'.st → ¬ I.reject r c o cfg'.st)) ∧
    (rdy → ¬ cfg'.PendingReject c) ∧
    ∀ env', cfg'.thr c = some ⟨.ret, [], env', false⟩ → Post env' cfg'.st := by
  obtain ⟨th', hth', haft⟩ := solo_run hrun hth (.inr (.inl (.run (k := []) hd .nil hA))) hh
  have hthr := solo_thr_self hth'
  have hfr : ∀ r, cfg'.Fronts c r → J.wf r ∧
      (rdy → (∃ o, J.dom r o cfg'.st) ∧ ∀ o, J.dom r o cfg'.st → ¬ I.reject r c o cfg'.st) := by
    rintro r ⟨th₁, hd₁, hth₁, hh₁⟩
    obtain rfl : th₁ = th' := Option.some.inj (hth₁.symm.trans hthr)
    rcases haft with htr | hin | ⟨env₁, rfl, -⟩
    · rw [head_trapped_iff.2 htr] at hh₁
      cases hh₁
    · exact ⟨(hin.front hh₁).1, (hin.front hh₁).2.2⟩
    · cases hh₁
  refine ⟨hfr, ?_, ?_⟩
  · rintro hr ⟨r, hf, hall⟩
    obtain ⟨⟨o, ho⟩, hn⟩ := (hfr r hf).2 hr
    exact hn o ho (hall o)
  · intro env' he
    obtain rfl : th' = ⟨.ret, [], env', false⟩ := Option.some.inj (hthr.symm.trans he)
    rcases haft with htr | hin | ⟨env₁, e, hp⟩
    · cases htr
    · cases hin
    · cases e
      exact hp

end Judg

end Ern.ControlFlow
