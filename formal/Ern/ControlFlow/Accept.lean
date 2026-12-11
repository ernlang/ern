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
* `derives_sound`: the correction of the judgment along a run.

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
* `dom`: the admissible observations of a request; every observation of the domain of the
  interface, or those of a part of it.
* `wf`: the local formation contract of a request.
* `proto`: the protocol premises that a request asks for; the judgment records them. -/
structure Judgment (I : OpInterface) (Ob : Type) where
  rely : I.State → I.State → Prop
  guar : I.State → I.State → Prop
  dom : (r : I.Req) → I.Obs r → Prop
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
    (∃ o, J.dom (req e).1 o) ∧ ∀ o, J.dom (req e).1 o → ¬ I.reject (req e).1 c o s

/-- The transfer of an operation (B1.7, P31): for every state of `A`, every admissible
observation and every successful step, the successor and the environment in which the result is
bound satisfy `Post`, and the step is within the guarantee. Every successor is covered. -/
def Transfer (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (A : APred I)
    (req : Env → ReqOf I .plain) (x : Option Nat) (Post : APred I) : Prop :=
  ∀ e s, A e s → ∀ o, J.dom (req e).1 o → ∀ s', I.step (req e).1 c o s s' →
    Post (e.bindRes x (R (req e).1 c o s s')) s' ∧ J.guar s s'

/-- The premises of the rule of an operation (B1.7, P31): the analysis state is stable; the
request satisfies its local formation contract; it is ready, when the judgment asks for it
(`rdy`); its transfer holds; its protocol premises are among the recorded ones. -/
structure OpPrem (J : Judgment I Ob) (R : ResultFn I) (c : Nat) (rdy : Prop) (A : APred I)
    (req : Env → ReqOf I .plain) (x : Option Nat) (Post : APred I) (O : List Ob) : Prop where
  stable : Stable J A
  wf : ∀ e s, A e s → J.wf (req e).1
  ready : rdy → Ready J c A req
  transfer : Transfer J R c A req x Post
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
  | opTrap h => exact .opTrap ⟨h.stable, h.wf, fun x => h.ready (hr x), h.transfer, h.proto⟩
  | opCont h hf _ ih =>
    exact .opCont ⟨h.stable, h.wf, fun x => h.ready (hr x), h.transfer, h.proto⟩ hf ih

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
    J.wf r ∧ (rdy → (∃ o, J.dom r o) ∧ ∀ o, J.dom r o → ¬ I.reject r c o s) := by
  cases h with
  | run hder hk hA =>
    cases hder with
    | skip _ _ => simp [Thread.head] at hh
    | seq _ _ => simp [Thread.head] at hh
    | ite _ _ _ => simp [Thread.head] at hh
    | opTrap hp =>
      simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
      obtain ⟨rfl, -⟩ := hh
      exact ⟨hp.wf _ _ hA, fun hr => hp.ready hr _ _ hA⟩
    | opCont hp _ _ =>
      simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
      obtain ⟨rfl, -⟩ := hh
      exact ⟨hp.wf _ _ hA, fun hr => hp.ready hr _ _ hA⟩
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
    (hdom : ∀ (r : I.Req) (o : I.Obs r) (w : Nat), l = .op c r o w → J.dom r o) :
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
        obtain ⟨hpost, hg⟩ := hp.transfer _ _ hA o hdo st' hs
        exact ⟨⟨_, getT_setT_self hth, after_ret hk hpost⟩, fun _ => hg⟩
      | opCont hp _ _ =>
        simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
        obtain ⟨rfl, -⟩ := hh
        obtain ⟨hpost, hg⟩ := hp.transfer _ _ hA o hdo st' hs
        exact ⟨⟨_, getT_setT_self hth, after_ret hk hpost⟩, fun _ => hg⟩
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
  | .op d r o _, s' => (d = c → J.dom r o) ∧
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
      J.wf r ∧ (∃ o, J.dom r o) ∧ ∀ o, J.dom r o → ¬ I.reject r c o cfg'.st) ∨
    Completed P R pol c k₀ Post cfg tr := by
  rcases inside_run hrun hth (.inr (.run (k := []) hd .nil hA)) hh with ⟨th', hth', hg⟩ | h
  · refine .inl ?_
    have hfr : ∀ r, cfg'.Fronts c r →
        J.wf r ∧ (∃ o, J.dom r o) ∧ ∀ o, J.dom r o → ¬ I.reject r c o cfg'.st := by
      rintro r ⟨th₁, hd₁, hth₁, hh₁⟩
      obtain rfl : th₁ = th' := Option.some.inj (hth₁.symm.trans hth')
      rcases hg with htr | hin
      · rw [head_trapped_iff.2 htr] at hh₁
        cases hh₁
      · exact ⟨(hin.front hh₁).1, (hin.front hh₁).2 hr⟩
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

end Judg

end Ern.ControlFlow
