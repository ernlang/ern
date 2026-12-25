import Ern.ControlFlow.Eval

/-!
# The step relation of the control machine (B1.1.7–9, B1.2, B1.4.1)

* the local control steps (`tauStep`): sequence, conditional, repetition, block and the unwinding of a
  structured transfer up to its matching target (B1.2);
* the continuation of a control after an operation (`resume`, `resumeFail`; B1.2, table);
* the interface of the calls, actions and creation (`Ext`), which declares a prefix relation by the
  phases `Yield.more` and an outcome relation by `Yield.done` (B1.7, last row). It is a parameter:
  no instance is given here, and its laws (`Ext.Lawful`) are obligations of the provider of an
  instance (B1.1.6);
* the step relation (`Step`), for each of the two machines of B1.8, its determination (**E1**, B1.1.7)
  and its frames (**E10**, B1.1.3, B1.4.1).

A waiting request and an illegal one have no step (B1.2): they are read on the configuration
(`Pending`). The machine adds no filter to the steps of the interface.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Local control -/

/-- The binding of a result (B1.1.4, B1.2): a completion without a value creates none. -/
def bind (env : Env) (x : Option Nat) (res : Option LVal) : Env :=
  match x, res with
  | some n, some v => fun m => if m = n then some v else env m
  | _, _ => env

/-- The decision of a test (B1.7, row Conditional): the actual test is the scalar held by its operand,
zero for the second alternative. It is absent when the operand holds no scalar. -/
def testOf (env : Env) (t : Opd) : Option Bool :=
  ((t.eval env).bind LVal.one?).map fun n => decide (n ≠ 0)

/-- The local step of an active evaluation with its continuations (B1.2, B1.7): absent for an operation
head, a stop, an exhausted continuation, an operand without the expected value, or a transfer
without target. A transfer passes the continuations up to its matching target, which binds its
payload; it issues no request. -/
def tauCur (env : Env) (pay : Option LVal) : Cur Θ X → List (Kont Θ X) →
    Option (Env × Option LVal × Cur Θ X × List (Kont Θ X))
  | .run .skip, .seq q :: k => some (env, pay, .run q, k)
  | .run .skip, .loop p :: k => some (env, pay, .run p, .loop p :: k)
  | .run .skip, .block _ _ :: k => some (env, pay, .run .skip, k)
  | .run (.seq p q), k => some (env, pay, .run p, .seq q :: k)
  | .run (.cond t p q), k =>
      (testOf env t).map fun b => (env, pay, .run (if b then p else q), k)
  | .run (.loop p), k => some (env, pay, .run p, .loop p :: k)
  | .run (.block ℓ x p), k => some (env, pay, .run p, .block ℓ x :: k)
  | .run (.exit ℓ none), k => some (env, none, .leave ℓ, k)
  | .run (.exit ℓ (some o)), k => (o.eval env).map fun v => (env, some v, .leave ℓ, k)
  | .leave ℓ, .seq _ :: k => some (env, pay, .leave ℓ, k)
  | .leave ℓ, .loop _ :: k => some (env, pay, .leave ℓ, k)
  | .leave ℓ, .block ℓ' x :: k =>
      if ℓ = ℓ' then some (bind env x pay, none, .run .skip, k) else some (env, pay, .leave ℓ, k)
  | _, _ => none

/-- User code runs in the phases `entry` and `body` (B1.6). -/
def Phase.User : Phase → Prop
  | .entry | .body => True
  | _ => False

instance (ph : Phase) : Decidable ph.User := by cases ph <;> unfold Phase.User <;> infer_instance

/-- The local control step (B1.1.3, B1.4.1), a partial function of the private control only: it reads
no shared component, as its type shows. The boot control has none before the entry code and after
its epilogue; the record of completion is a separate transition (B1.6). -/
def tauStep (q : Ctl Θ X) : Option (Ctl Θ X) :=
  if q.phase.User then
    (tauCur q.env q.pay q.cur q.kont).map fun t =>
      { q with env := t.1, pay := t.2.1, cur := t.2.2.1, kont := t.2.2.2 }
  else none

/-- The control after the `done` transition of its request (B1.2, table; B1.6): the result is bound and
the designated edge is followed. In the boot control, a preparation leads to the next one, O6 to the
declared user code, and O7 to the resumption of the base. -/
def resumeDone (P : Program Θ X) (q : Ctl Θ X) (e : Edge) (res : Option LVal) : Ctl Θ X :=
  match q.phase, q.cur with
  | .prep n, _ => if n < P.prep.length then { q with phase := .prep (n + 1) }
      else { phase := .entry, env := P.entryEnv, cur := .run P.entry }
  | .entry, .run .skip => { q with phase := .returned }
  | _, .run (.op _ x alt _) =>
      { q with env := bind q.env x res, cur := .run (match e with
        | .normal => .skip
        | .casFailure => alt) }
  | _, _ => q

/-- The control after a phase of a compound form that requests a next one (B1.7, last row): the
operands and the continuations are retained. -/
def resumeMore (q : Ctl Θ X) (r : Req Θ X) : Ctl Θ X :=
  match q.cur, r with
  | .run (.op _ x alt fail), .ext y args => { q with cur := .run (.op (.ext y (args.map .lit)) x alt fail) }
  | _, _ => q

/-- The control after an operation (B1.2). -/
def resume (P : Program Θ X) (q : Ctl Θ X) : Yield (Req Θ X) → Ctl Θ X
  | .done e res => resumeDone P q e res
  | .more r => resumeMore q r

/-- The control after a declared recoverable failure (B1.2, row `fail`): the failure continuation, with
no binding. -/
def resumeFail (q : Ctl Θ X) : Ctl Θ X :=
  match q.cur with
  | .run (.op _ _ _ fail) => { q with cur := .run fail }
  | _ => q

/-! ## The interface of calls, actions and creation -/

/-- What a successful transition produces (B1.1.6): the yield, the inherited labels, the control
installed for a new identity, whether the live control of the acting context is removed, and the
shared components after it. -/
structure Out (Θ : Contracts) (X : Type) where
  w : Yield (Req Θ X)
  lbls : List Label
  fresh : Option (Nat × Ctl Θ X) := none
  retire : Bool := false
  st : Shared

/-- The declared relations of the calls, actions and creation (B1.7, last row): the interface of each
request `x` with its bound operands (B1.1.6). It is a parameter of the machine. -/
structure Ext (Θ : Contracts) (X : Type) where
  Legal : Nat → X → List LVal → Shared → Prop
  Enabled : Nat → X → List LVal → Shared → Prop
  Fails : Nat → X → List LVal → Shared → Prop
  Adm : Mach → Nat → X → List LVal → Shared → Obs → Prop
  Succ : Nat → X → List LVal → Shared → Obs → Out Θ X → Prop
  /-- The declared outcome contract of a recoverable failure, with the inherited transitions it
  projects to, none for an unchanged state (B1.2, row `fail`). -/
  FailTo : Nat → X → List LVal → Shared → List Label → Shared → Prop

/-- The extension without any form (B1.7): the plans of the represented forms alone. -/
def Ext.empty (Θ : Contracts) : Ext Θ Empty where
  Legal _ x := x.elim
  Enabled _ x := x.elim
  Fails _ x := x.elim
  Adm _ _ x := x.elim
  Succ _ x := x.elim
  FailTo _ x := x.elim

/-! ## The interface of all requests -/

/-- The transitions of a request with everything they produce (B1.1.6). -/
def OutRel (E : Ext Θ X) (c : Nat) (r : Req Θ X) (st : Shared) (o : Obs) (out : Out Θ X) : Prop :=
  match r with
  | .core d => ∃ res, Succ c d st o res out.st ∧ out.w = .done res.1 res.2 ∧
      out.lbls = labels st.S c d o ∧ out.fresh = none ∧ out.retire = false
  | .ext x args => E.Succ c x args st o out

/-- The interface of the requests of a program (B1.1.6): that of the represented operations and the
declared one of the extension. -/
def reqIface (E : Ext Θ X) : Iface (Req Θ X) where
  Legal c r st := match r with
    | .core d => Legal c d st
    | .ext x args => E.Legal c x args st
  Enabled c r st := match r with
    | .core d => Enabled d st
    | .ext x args => E.Enabled c x args st
  Fails c r st := match r with
    | .core _ => False
    | .ext x args => E.Fails c x args st
  Adm m c r st o := match r with
    | .core d => Adm m d st o
    | .ext x args => E.Adm m c x args st o
  Succ c r st o w st' := ∃ out, OutRel E c r st o out ∧ out.w = w ∧ out.st = st'
  FailTo c r st st' := match r with
    | .core _ => False
    | .ext x args => ∃ lbls, E.FailTo c x args st lbls st'

/-- The laws owed by the provider of an extension (B1.1.6; B1.7, last row): the interface laws, the
declared failure contract, the continuation of a compound form by its own requests only, the
projection to a run of the safe abstraction, and the freshness of an installed identity
(`IF-04`). They are obligations on an instance, never established for a parameter. -/
structure Ext.Lawful (E : Ext Θ X) (m : Mach) : Prop where
  /-- Success only in the class `ok`. -/
  sound : ∀ c x args st o out, E.Succ c x args st o out →
    E.Legal c x args st ∧ E.Enabled c x args st ∧ ¬ E.Fails c x args st
  /-- `IF-02`. -/
  if02 : ∀ c x args st o, E.Legal c x args st → E.Enabled c x args st → ¬ E.Fails c x args st →
    E.Adm m c x args st o → ∃ out, E.Succ c x args st o out
  /-- `IF-05`. -/
  if05 : ∀ c x args st, E.Legal c x args st → ∃ o, E.Adm m c x args st o
  /-- The declared failure is available exactly in its class (B1.2). -/
  failSound : ∀ c x args st lbls st', E.FailTo c x args st lbls st' →
    E.Legal c x args st ∧ E.Enabled c x args st ∧ E.Fails c x args st
  failTotal : ∀ c x args st, E.Legal c x args st → E.Enabled c x args st → E.Fails c x args st →
    ∃ lbls st', E.FailTo c x args st lbls st'
  /-- A phase is continued by a request of the same extension. -/
  more : ∀ c x args st o out r, E.Succ c x args st o out → out.w = .more r →
    ∃ y args', r = .ext y args'
  /-- Projection to the inherited transitions (B1.1.8–9). -/
  trace : ∀ c x args st o out, E.Succ c x args st o out →
    EncapsulatedTrace Θ.pm Θ.ks Θ.L st.kern out.lbls out.st.kern
  failTrace : ∀ c x args st lbls st', E.FailTo c x args st lbls st' →
    EncapsulatedTrace Θ.pm Θ.ks Θ.L st.kern lbls st'.kern
  /-- `IF-04`: an installed identity is registered in no context before the transition. -/
  fresh : ∀ c x args st o out d q, E.Succ c x args st o out → out.fresh = some (d, q) →
    lifeOf st.S d = none
  /-- The controls follow the lifecycle (B1.1.3): the contexts live after the transition are the
  installed one, the acting one unless its control is removed, and the others live before. -/
  control : ∀ c x args st o out, E.Succ c x args st o out → ∀ d, out.st.S.Live d ↔
    (out.fresh.map Prod.fst = some d ∨ if d = c then out.retire = false else st.S.Live d)
  failControl : ∀ c x args st lbls st', E.FailTo c x args st lbls st' →
    ∀ d, st'.S.Live d ↔ st.S.Live d

/-- The extension without any form satisfies every law, for lack of a request (B1.7). -/
theorem Ext.empty_lawful {Θ : Contracts} (m : Mach) : (Ext.empty Θ).Lawful m :=
  ⟨fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim,
    fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim,
    fun _ x => x.elim⟩

/-- The laws of B1.1.6 for the interface of all requests, from those established for the represented
operations and those owed by the extension. -/
theorem reqIface_laws {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) :
    (reqIface E).Sound ∧ (reqIface E).IF01 m ∧ (reqIface E).IF02 m ∧
      (ObsInhabited Θ m → (reqIface E).IF05 m) ∧ (reqIface E).FailContract := by
  obtain ⟨hs, -, h2, h5, -, -⟩ := coreIface_laws (Θ := Θ) m
  have hs' : (reqIface E).Sound := by
    rintro c r st o w st' ⟨out, h, -, rfl⟩
    cases r with
    | core d =>
      obtain ⟨res, h, -⟩ := h
      exact hs c d st o _ _ ⟨res, h, rfl⟩
    | ext x args => exact hE.sound c x args st o out h
  have h2' : (reqIface E).IF02 m := by
    intro c r st o hl he hf ho
    cases r with
    | core d =>
      obtain ⟨w, st', res, h, -⟩ := h2 c d st o hl he hf ho
      exact ⟨_, _, ⟨.done res.1 res.2, labels st.S c d o, none, false, st'⟩,
        ⟨res, h, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | ext x args =>
      obtain ⟨out, h⟩ := hE.if02 c x args st o hl he hf ho
      exact ⟨_, _, out, h, rfl, rfl⟩
  refine ⟨hs', (reqIface E).if01_of hs' h2', h2', fun hinh c r st hl => ?_, ?_, ?_⟩
  · cases r with
    | core d => exact h5 hinh c d st hl
    | ext x args => exact hE.if05 c x args st hl
  · intro c r st st' h
    cases r with
    | core d => exact h.elim
    | ext x args => obtain ⟨lbls, h⟩ := h; exact hE.failSound c x args st lbls st' h
  · intro c r st h
    cases r with
    | core d => exact h.2.2.elim
    | ext x args =>
      obtain ⟨lbls, st', h⟩ := hE.failTotal c x args st h.1 h.2.1 h.2.2
      exact ⟨st', lbls, h⟩

/-! ## The step relation -/

section
variable (P : Program Θ X) (E : Ext Θ X) (m : Mach)

/-- The transitions of the control machine (B1.1.1–3, B1.1.7–9, B1.2), for the observations admitted by
the machine `m` (B1.8). -/
inductive Step : Config (Ctl Θ X) → Act Θ X → RunState (Ctl Θ X) → Prop where
  /-- A local control step (B1.1.3, B1.4.1). -/
  | tau {σ : Config (Ctl Θ X)} {c : Nat} {q q' : Ctl Θ X} : σ.Q c = some q → tauStep q = some q' →
      Step σ (.tau c) (.running (σ.next c ⟨some q', none⟩ σ.st))
  /-- A successful operation, or a producing phase of a compound form (B1.2, row `ok`; B1.7). -/
  | op {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {r : Req Θ X} {o : Obs} {out : Out Θ X} :
      σ.Q c = some q → request P q = some r → (reqIface E).Adm m c r σ.st o →
      OutRel E c r σ.st o out →
      Step σ (.op c r o out.lbls (out.fresh.map Prod.fst)) (.running (σ.next c
        ⟨if out.retire then none else some (resume P q out.w), out.fresh⟩ out.st))
  /-- A declared recoverable failure (B1.2, row `fail`): only an extension declares one. -/
  | failed {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {x : X} {args : List LVal}
      {lbls : List Label} {st' : Shared} :
      σ.Q c = some q → request P q = some (.ext x args) → E.FailTo c x args σ.st lbls st' →
      Step σ (.failed c (.ext x args) lbls) (.running (σ.next c ⟨some (resumeFail q), none⟩ st'))
  /-- The boot control records completion (B1.6). -/
  | complete {σ : Config (Ctl Θ X)} {q : Ctl Θ X} : σ.Q 0 = some q → q.phase = .returned →
      Step σ .complete (.running (σ.next 0 ⟨some { q with phase := .completed }, none⟩ σ.st))
  /-- A defined `trap` stops the whole program (B1-D01); the configuration is kept. -/
  | trap {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} : σ.Q c = some q → q.phase.User →
      q.cur = .run .trap → Step σ (.trap c) (.stopped σ)

/-- The shared components after a successful represented operation (B1.4.2–8). -/
def effect (c : Nat) (d : Demand Θ) (o : Obs) (st : Shared) : Shared :=
  ⟨effS st.S c d o, effV st.S c st.V d o, st.L⟩

/-- A legal and enabled represented request has a transition for each admissible observation (B1.2, row
`ok`; `IF-02`), with the declared effect and result. -/
theorem step_core {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} {o : Obs} (hq : σ.Q c = some q)
    (hr : request P q = some (.core d)) (hl : Legal c d σ.st) (he : Enabled d σ.st)
    (ho : Adm m d σ.st o) :
    Step P E m σ (.op c (.core d) o (labels σ.st.S c d o) none) (.running (σ.next c
      ⟨some (resumeDone P q (result d o).1 (result d o).2), none⟩ (effect c d o σ.st))) := by
  have hs : Succ c d σ.st o (result d o) (effect c d o σ.st) :=
    ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 _).2 rfl, rfl, rfl, rfl⟩
  exact Step.op (out := ⟨.done (result d o).1 (result d o).2, labels σ.st.S c d o, none, false,
    effect c d o σ.st⟩) hq hr ho ⟨result d o, hs, rfl, rfl, rfl, rfl⟩

/-- The class of the pending request of context `c` (B1.2): a property of its control and of the current
state. -/
def Pending (σ : Config (Ctl Θ X)) (c : Nat) (k : OpClass) : Prop :=
  ∃ q r, σ.Q c = some q ∧ request P q = some r ∧ (reqIface E).HasClass c r σ.st k

end

/-! ## The transitions of a pending request (B1.2) -/

/-- The context that acts in an element of the history. -/
def Act.ctx : Act Θ X → Nat
  | .tau c | .op c _ _ _ _ | .failed c _ _ | .trap c => c
  | .complete => 0

/-- A control with a pending request has no local step, records no completion and stops nothing (B1.2,
B1.4.1): the request is at its head. -/
theorem request_head {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (h : request P q = some r) :
    tauStep q = none ∧ q.phase ≠ .returned ∧ q.cur ≠ .run .trap ∨
      (∃ n, q.phase = .prep n) := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  cases ph with
  | prep n => exact .inr ⟨n, rfl⟩
  | returned => cases h
  | completed => cases h
  | entry | body =>
    left
    cases cur with
    | leave ℓ => cases h
    | run p =>
      cases p with
      | op => exact ⟨rfl, by simp, by simp⟩
      | skip => cases k with
        | nil => first | (cases h; done) | exact ⟨rfl, by simp, by simp⟩
        | cons => cases h
      | _ => cases h

/-- Every transition of a context with a pending request performs or declares failed this request (B1.2). -/
theorem step_of_pending {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {r : Req Θ X} (hq : σ.Q c = some q) (hr : request P q = some r) {a : Act Θ X}
    {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) (hc : a.ctx = c) :
    (∃ o lbls new, a = .op c r o lbls new) ∨ ∃ lbls, a = .failed c r lbls := by
  have hhead := request_head hr
  cases h with
  | tau hq' ht =>
    simp only [Act.ctx] at hc; subst hc; rw [hq] at hq'; cases hq'
    rcases hhead with ⟨h, -⟩ | ⟨n, h⟩
    · rw [h] at ht; cases ht
    · simp [tauStep, h, Phase.User] at ht
  | op hq' hr' =>
    simp only [Act.ctx] at hc; subst hc; rw [hq] at hq'; cases hq'; rw [hr] at hr'; cases hr'
    exact .inl ⟨_, _, _, rfl⟩
  | failed hq' hr' =>
    simp only [Act.ctx] at hc; subst hc; rw [hq] at hq'; cases hq'; rw [hr] at hr'; cases hr'
    exact .inr ⟨_, rfl⟩
  | complete hq' hp =>
    simp only [Act.ctx] at hc; subst hc; rw [hq] at hq'; cases hq'
    rcases hhead with ⟨-, h, -⟩ | ⟨n, h⟩
    · exact absurd hp h
    · rw [hp] at h; cases h
  | trap hq' hu ht =>
    simp only [Act.ctx] at hc; subst hc; rw [hq] at hq'; cases hq'
    rcases hhead with ⟨-, -, h⟩ | ⟨n, h⟩
    · exact absurd ht h
    · rw [h] at hu; exact hu.elim

/-- B1.2, rows `reject` and "legal but not enabled": a context whose pending request is illegal or waits
has no transition, whatever the observation; no successful edge, failure, stop or result exists for
it. -/
theorem pending_no_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ : Config (Ctl Θ X)} {c : Nat} (h : Pending P E σ c .reject ∨ Pending P E σ c .waiting)
    {a : Act Θ X} {s : RunState (Ctl Θ X)} (hs : Step P E m σ a s) : a.ctx ≠ c := by
  intro hc
  obtain ⟨hsound, -, -, -, hfail⟩ := reqIface_laws hE
  obtain ⟨q, r, hq, hr, hk⟩ : ∃ q r, σ.Q c = some q ∧ request P q = some r ∧
      (¬ (reqIface E).Legal c r σ.st ∨ ¬ (reqIface E).Enabled c r σ.st) := by
    rcases h with ⟨q, r, hq, hr, hk⟩ | ⟨q, r, hq, hr, hk⟩
    · exact ⟨q, r, hq, hr, .inl hk⟩
    · exact ⟨q, r, hq, hr, .inr hk.2⟩
  have no : (reqIface E).Legal c r σ.st → (reqIface E).Enabled c r σ.st → False :=
    fun h₁ h₂ => hk.elim (fun h => h h₁) fun h => h h₂
  rcases step_of_pending hq hr hs hc with ⟨o, lbls, new, rfl⟩ | ⟨lbls, rfl⟩
  · cases hs with
    | @op _ q' _ _ out _ _ _ hout =>
      obtain ⟨h₁, h₂, -⟩ := hsound c r σ.st o _ _ ⟨out, hout, rfl, rfl⟩
      exact no h₁ h₂
  · cases hs with
    | @failed _ _ x args _ st' _ _ hf =>
      obtain ⟨h₁, h₂, -⟩ := hfail.1 c (.ext x args) σ.st st' ⟨lbls, hf⟩
      exact no h₁ h₂

/-! ## E1: determination -/

/-- A functional transition contract up to the correspondence of fresh names (B1.1.7): the request, the
state, the observation, the exposed labels and the identity of the installed control determine the
transition. -/
def Ext.Functional (E : Ext Θ X) : Prop :=
  (∀ c x args st o out out', E.Succ c x args st o out → E.Succ c x args st o out' →
    out.lbls = out'.lbls → out.fresh.map Prod.fst = out'.fresh.map Prod.fst → out = out') ∧
  ∀ c x args st lbls st₁ st₂, E.FailTo c x args st lbls st₁ → E.FailTo c x args st lbls st₂ →
    st₁ = st₂

/-- The transitions of the represented operations are functional (B1.1.7): the observation fixes the
branch and the result; no second result is drawn. -/
theorem outRel_core_det {E : Ext Θ X} {c : Nat} {d : Demand Θ} {st : Shared} {o : Obs}
    {out out' : Out Θ X} (h : OutRel E c (.core d) st o out) (h' : OutRel E c (.core d) st o out') :
    out = out' := by
  obtain ⟨res, hs, hw, hl, hf, hr⟩ := h
  obtain ⟨res', hs', hw', hl', hf', hr'⟩ := h'
  obtain ⟨-, hst⟩ := (coreIface_laws (Θ := Θ) .raw).2.2.2.2.2 c d st o _ _ _ _ ⟨res, hs, rfl⟩
    ⟨res', hs', rfl⟩
  have hres : res = res' := hs.2.2.2.2.2.trans hs'.2.2.2.2.2.symm
  cases out; cases out'
  simp only at hw hl hf hr hw' hl' hf' hr' hst
  subst hres
  simp [hw, hw', hl, hl', hf, hf', hr, hr', hst]

/-- **E1** (B1.1.7), first part: the demand is a function of the private control and of the resolved
declarations. Two controls with the same phase, bindings, active evaluation and continuations have
the same demand, whatever the configurations they belong to. -/
theorem request_determined (P : Program Θ X) {q q' : Ctl Θ X} (h1 : q.phase = q'.phase)
    (h2 : q.env = q'.env) (h3 : q.cur = q'.cur) (h4 : q.kont = q'.kont) :
    request P q = request P q' := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  obtain ⟨ph', env', pay', cur', k'⟩ := q'
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

/-- **E1** (B1.1.7), second part: with a functional transition contract, the configuration, the acting
context with its request, its actual observation and branch, the exposed labels and the
correspondence of fresh names determine the local bindings, the continuation and the whole next
state. Nothing is said on the choice of the context, of the observation or on progress. -/
theorem step_determined {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Functional)
    {σ : Config (Ctl Θ X)} {a : Act Θ X} {s₁ s₂ : RunState (Ctl Θ X)}
    (h₁ : Step P E m σ a s₁) (h₂ : Step P E m σ a s₂) : s₁ = s₂ := by
  cases h₁ with
  | tau hq ht =>
    cases h₂ with
    | tau hq' ht' =>
      rw [hq] at hq'; cases hq'
      rw [ht] at ht'; cases ht'; rfl
  | @op c q r o out hq hr ho hout =>
    generalize hl : out.lbls = lbls at h₂
    generalize hn : out.fresh.map Prod.fst = new at h₂
    cases h₂ with
    | @op _ q' _ _ out' hq' hr' _ hout' =>
      rw [hq] at hq'; cases hq'
      have : out = out' := by
        cases r with
        | core d => exact outRel_core_det hout hout'
        | ext x args => exact hE.1 c x args σ.st o out out' hout hout' hl hn
      rw [this]
  | failed hq _ hf =>
    cases h₂ with
    | failed hq' _ hf' =>
      rw [hq] at hq'; cases hq'
      rw [hE.2 _ _ _ _ _ _ _ hf hf']
  | complete hq =>
    cases h₂ with
    | complete hq' _ => rw [hq] at hq'; cases hq'; rfl
  | trap => cases h₂; rfl

/-! ## E10: locality -/

theorem next_other {σ : Config (Ctl Θ X)} {c d : Nat} {ch : CtlChange (Ctl Θ X)} {st : Shared}
    (hd : d ≠ c) (hf : ∀ e q, ch.fresh = some (e, q) → e ≠ d) : (σ.next c ch st).Q d = σ.Q d := by
  unfold Config.next CtlChange.apply
  cases h : ch.fresh with
  | none => simp [hd]
  | some eq =>
    obtain ⟨e, q⟩ := eq
    have := hf e q h
    simp [hd, Ne.symm this]

/-- **E10** (B1.1.3, B1.4.1): a local control step and the record of completion change only the control
that acts: `S_C`, `V`, `L` and every other control are unchanged. -/
theorem local_step_frame {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)}
    {a : Act Θ X} {c : Nat} (h : Step P E m σ a (.running σ')) (ha : a = .tau c ∨ a = .complete ∧ c = 0) :
    LocalFrame c σ σ' := by
  rcases ha with rfl | ⟨rfl, rfl⟩
  · cases h with
    | tau => exact ⟨rfl, fun d hd => next_other hd (by simp)⟩
  · cases h with
    | complete => exact ⟨rfl, fun d hd => next_other hd (by simp)⟩

/-- **E10** for the forms without a kernel request (B1.4.1): `value` and `local` leave the shared
components unchanged as well. -/
theorem pure_step_frame {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)}
    {c : Nat} {r : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat}
    (hr : (∃ τ v, r = .value τ v) ∨ ∃ f args, r = .pure f args)
    (h : Step P E m σ (.op c (.core r) o lbls new) (.running σ')) : LocalFrame c σ σ' := by
  cases h with
  | @op _ q _ _ out _ _ _ hout =>
    obtain ⟨res, ⟨-, -, hk, hv, hl, -⟩, -, -, hf, -⟩ := hout
    refine ⟨?_, fun d hd => next_other hd (by simp [hf])⟩
    show out.st = σ.st
    have hS : out.st.S = σ.st.S := by
      rcases hr with ⟨τ, v, rfl⟩ | ⟨f, args, rfl⟩ <;> exact Outcome3.ok.inj hk
    have hV : out.st.V = σ.st.V := by
      rcases hr with ⟨τ, v, rfl⟩ | ⟨f, args, rfl⟩ <;> exact hv
    have : out.st = ⟨out.st.S, out.st.V, out.st.L⟩ := rfl
    rw [this, hS, hV, hl]

/-- **E10** (B1.1.3): every transition of context `c` preserves every other pre-existing control. An
installed control concerns an identity without a live control, by the law `IF-04` owed by the
extension; the live controls are those of the live contexts (`ControlLive`). A stop is not a
transition to a running configuration (B1-D01). -/
theorem op_step_frame {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} (hσ : ControlLive σ) {c : Nat} {r : Req Θ X} {a : Act Θ X}
    (ha : (∃ o lbls new, a = .op c r o lbls new) ∨ ∃ lbls, a = .failed c r lbls)
    (h : Step P E m σ a (.running σ')) : OpFrame c σ σ' := by
  rcases ha with ⟨o, lbls, new, rfl⟩ | ⟨lbls, rfl⟩
  · cases h with
    | @op _ q _ _ out _ _ _ hout =>
      refine fun d hd hlive => next_other hd fun e q' hf he => ?_
      subst he
      cases r with
      | core d' => obtain ⟨-, -, -, -, hn, -⟩ := hout; simp [hn] at hf
      | ext x args =>
        have := hE.fresh c x args σ.st o out e q' hout hf
        exact not_live_of_ge (Decidable.byContradiction fun hlt =>
          lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) this) ((hσ e).1 hlive)
  · cases h with
    | failed => exact fun d hd _ => next_other hd (by simp)

/-! ## Public projection of a step (B1.1.8–9) -/

/-- Every transition to a running configuration projects to a run of inherited transitions of the safe
abstraction, with the labels of its element of the history (B1.1.8–9). -/
theorem step_trace {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} (h : Step P E m σ a (.running σ')) :
    EncapsulatedTrace Θ.pm Θ.ks Θ.L σ.st.kern a.labels σ'.st.kern := by
  cases h with
  | tau => exact .nil
  | complete => exact .nil
  | failed _ _ hf => exact hE.failTrace _ _ _ _ _ _ hf
  | @op c q r o out _ _ _ hout =>
    cases r with
    | core d =>
      obtain ⟨res, hs, -, hl, -⟩ := hout
      show EncapsulatedTrace _ _ _ _ out.lbls _
      rw [hl]; exact succ_trace hs
    | ext x args => exact hE.trace _ _ _ _ _ _ hout

/-- A registered identity stays registered (S2 C4, C5, C7; `IF-04`). -/
theorem step_registered {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} (h : Step P E m σ a (.running σ')) {d : Nat}
    (hd : lifeOf σ.st.S d ≠ none) : lifeOf σ'.st.S d ≠ none :=
  lifeOf_ne_none.2 (Nat.lt_of_lt_of_le (lifeOf_ne_none.1 hd)
    (lrun_contexts_mono (step_trace hE h).restricted.run))

/-! ## The controls follow the lifecycle (B1.1.3) -/

theorem live_iff_life {S : SC} {d : Nat} : S.Live d ↔ lifeOf S d = some .live := by
  unfold SC.Live lifeOf
  cases S.C[d]? <;> simp [OptP]

/-- The represented operations create and end no context (B1.4, B1.6). -/
theorem succ_live {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') (d : Nat) : st'.S.Live d ↔ st.S.Live d := by
  obtain ⟨hsh, -, hk, -⟩ := h
  obtain ⟨-, -, hS⟩ := kout_ok hsh hk
  have same : st'.S.C = st.S.C → (st'.S.Live d ↔ st.S.Live d) := fun e => by
    unfold SC.Live; rw [e]
  have viaOp : ∀ {op : KernelOp}, opStepC Θ.ks.toK op c st.S (.ok st'.S) →
      (st'.S.Live d ↔ st.S.Live d) := fun h => by
    rw [live_iff_life, live_iff_life, (opStepC_life h).2 d]
  cases r with
  | bootEnter ps ls => exact viaOp (op := .enter ps ls) hk
  | bootExit => exact viaOp (op := .exit) hk
  | cas a p sc fl q e n =>
    cases o with
    | cas v b => cases b <;> exact same (by rw [hS]; rfl)
    | _ => exact hsh.elim
  | _ => exact same (by rw [hS]; rfl)

/-- Every transition keeps the correspondence between the live controls and the live contexts
(B1.1.3), by the law `control` owed by the extension. -/
theorem controlLive_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) : ControlLive σ' := by
  have own : ∀ {c : Nat} {q q' : Ctl Θ X} {st' : Shared}, σ.Q c = some q →
      (∀ d, st'.S.Live d ↔ σ.st.S.Live d) → ControlLive (σ.next c ⟨some q', none⟩ st') := by
    intro c q q' st' hq hst d
    show setAt σ.Q c (some q') d ≠ none ↔ st'.S.Live d
    rw [hst d]
    by_cases hd : d = c
    · subst hd; simp [← hσ d, hq]
    · rw [setAt_ne _ _ hd]; exact hσ d
  cases h with
  | tau hq _ => exact own hq fun _ => Iff.rfl
  | complete hq _ => exact own hq fun _ => Iff.rfl
  | failed hq _ hf => exact own hq (hE.failControl _ _ _ _ _ _ hf)
  | @op c q r o out hq _ _ hout =>
    cases r with
    | core d =>
      obtain ⟨res, hs, -, -, hf, hr⟩ := hout
      rw [hf, hr]; exact own hq (succ_live hs)
    | ext x args =>
      intro d
      rw [show (σ.next c _ out.st).st.S = out.st.S from rfl, hE.control _ _ _ _ _ _ hout d]
      unfold Config.next CtlChange.apply
      cases hf : out.fresh with
      | none =>
        by_cases hd : d = c
        · subst hd; cases hr : out.retire <;> simp
        · simp [hd, hσ d]
      | some eq =>
        obtain ⟨e, q'⟩ := eq
        by_cases he : d = e
        · subst he; simp
        · by_cases hd : d = c
          · subst hd; cases hr : out.retire <;> simp [he, Ne.symm he]
          · simp [hd, he, Ne.symm he, hσ d]

end Ern.ControlFlow
