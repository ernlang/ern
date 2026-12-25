import Ern.ControlFlow.Eval

/-!
# The step relation of the control machine (B1.1.7–9, B1.2, B1.4.1)

* the local control steps (`tauStep`): sequence, conditional, repetition, block and the unwinding of a
  structured transfer up to its matching target (B1.2); the entry of an activation with its fresh
  identity (B2.2.2), the introduction of a binding (B2.2.1), the registration of an action (B2.7.1), the
  steps of a closing that issue no request, and the removal of the activation (B2.8.1);
* the continuation of a control after an operation (`resume`, `resumeFail`; B1.2, table);
* the interface of the calls, actions and creation (`Ext`), which declares a prefix relation by the
  phases `Yield.more` and an outcome relation by `Yield.done` (B1.7, last row). It is a parameter:
  no instance is given here, and its laws (`Ext.Lawful`) are obligations of the provider of an
  instance (B1.1.6);
* the step relation (`Step`), for each of the two machines of B1.8, its determination (B1.1.7)
  and its frames (B1.1.3, B1.4.1).

A waiting request and an illegal one have no step (B1.2): they are read on the configuration
(`Pending`). So is the failure of the O14 of an automatic unit: it has no transition, no continuation and
no defined stop (B2.1.4). The machine adds no filter to the steps of the interface.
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

/-- The values that the immediate preparation of an action captures (B2.7.1), if all its operands are
bound. -/
def capture (env : Env) : List (Nat × Opd) → Option (List (Nat × LVal))
  | [] => some []
  | (x, o) :: l => (o.eval env).bind fun v => (capture env l).map ((x, v) :: ·)

/-- The bindings of prepared values (B2.7.1). -/
def install (env : Env) (vs : List (Nat × LVal)) : Env :=
  vs.foldl (fun e p => bind e (some p.1) (some p.2)) env

/-- The bindings after the removal of the names `xs` (B2.8.1, step 5). -/
def unbind (env : Env) (xs : List Nat) : Env := fun n => if n ∈ xs then none else env n

/-- The update of the enclosing lexical activation (B2.2.2, B2.7.1): the nearest one that is not an
evaluation region. It is absent when there is none before the start of a deferred body or of the user
code: the body of an action has its own activations (B2.7.3). -/
def onLexical (f : Activation Θ X → Activation Θ X) : List (Kont Θ X) → Option (List (Kont Θ X))
  | .scope A :: k => if A.decl.region then (onLexical f k).map (.scope A :: ·)
      else some (.scope (f A) :: k)
  | .seq q :: k => (onLexical f k).map (.seq q :: ·)
  | .loop p :: k => (onLexical f k).map (.loop p :: ·)
  | .block ℓ x :: k => (onLexical f k).map (.block ℓ x :: ·)
  | _ => none

/-- The activation with one more binding (B2.2.1, step 4). -/
def Activation.introduce (x : Nat) (A : Activation Θ X) : Activation Θ X :=
  { A with binds := x :: A.binds }

/-- The activation with one more registered action, the last one first (B2.7.1–2). -/
def Activation.enroll (a : Action Θ X) (A : Activation Θ X) : Activation Θ X :=
  { A with acts := a :: A.acts }

/-- The control at the end of a closing (B2.8.1, step 5): the normal continuation, or the transfer that
goes on. -/
def afterClose : Option Way → Cur Θ X
  | none => .run .skip
  | some w => .leave w

/-- The local step of an active evaluation with its continuations (B1.2, B1.7; B2.2–B2.8): absent for a
request, a stop, an exhausted continuation, an operand without the expected value, or a transfer
without target. A transfer passes the continuations up to its matching target, which binds its
payload; it issues no request. The normal end of the body of an activation, or a transfer that leaves it,
starts its closing with the actions and ends that the plan and the reason designate (`agenda`). A
selected action runs in its own region, with the placement of the edge of the closing (`Plan.atEdge`), the
payload being kept aside; its normal end resumes the closing where it was suspended (B5.6.2). Outside a
deferred body there is no closing edge, and a placement by edge has its second alternative. A transfer that would leave a deferred body has no step (B2.7.3). The
activation is removed with its names once nothing remains to do and its unit, if any, is freed. -/
def tauCur (env : Env) (pay : Option LVal) : Cur Θ X → List (Kont Θ X) →
    Option (Env × Option LVal × Cur Θ X × List (Kont Θ X))
  | .run .skip, .seq q :: k => some (env, pay, .run q, k)
  | .run .skip, .loop p :: k => some (env, pay, .run p, .loop p :: k)
  | .run .skip, .block _ _ :: k => some (env, pay, .run .skip, k)
  | .run (.seq p q), k => some (env, pay, .run p, .seq q :: k)
  | .run (.cond t p q), k =>
      (testOf env t).map fun b => (env, pay, .run (if b then p else q), k)
  | .run (.edge _ _ q), k => some (env, pay, .run q, k)
  | .run (.loop p), k => some (env, pay, .run p, .loop p :: k)
  | .run (.block ℓ x p), k => some (env, pay, .run p, .block ℓ x :: k)
  | .run (.exit w none), k => some (env, none, .leave w, k)
  | .run (.exit w (some o)), k => (o.eval env).map fun v => (env, some v, .leave w, k)
  | .leave w, .seq _ :: k => some (env, pay, .leave w, k)
  | .leave w, .loop _ :: k => some (env, pay, .leave w, k)
  | .leave w, .block ℓ x :: k =>
      if w.target = ℓ then some (bind env x pay, none, .run .skip, k) else some (env, pay, .leave w, k)
  | .run (.intro x o), k => (o.eval env).bind fun v => (onLexical (·.introduce x) k).map fun k' =>
      (bind env (some x) (some v), pay, .run .skip, k')
  | .run (.register a p), k => (capture env a.prep).bind fun vs =>
      (onLexical (·.enroll ⟨a, vs, p⟩) k).map fun k' => (env, pay, .run .skip, k')
  | .opening A p, k => if A.decl.unit.isNone then some (env, pay, .run p, .scope A :: k) else none
  | .run .skip, .scope A :: k => some (env, pay, .close none A (A.agenda none), k)
  | .leave w, .scope A :: k => some (env, pay, .close (some w) A (A.agenda (some w)), k)
  | .close w A (.act a :: t), k =>
      some (install env a.vals, none, .run (.scope a.decl.region (a.body.atEdge w)),
        .closing w pay A a t :: k)
  | .run .skip, .closing w v A _ t :: k => some (env, v, .close w A t, k)
  | .close w A [], k => if A.unit.isNone then
      some (unbind env (A.binds ++ A.decl.names), pay, afterClose w, k) else none
  | _, _ => none

/-- User code runs in the phases `entry` and `body` (B1.6). -/
def Phase.User : Phase → Prop
  | .entry | .body => True
  | _ => False

instance (ph : Phase) : Decidable ph.User := by cases ph <;> unfold Phase.User <;> infer_instance

/-- The local control step (B1.1.3, B1.4.1), a partial function of the private control only: it reads
no shared component, as its type shows. The boot control has none before the entry code and after
its epilogue; the record of completion is a separate transition (B1.6). The entry of a scope or a region
takes the next identity of the context, which is never used again (B2.2.2). -/
def tauStep (q : Ctl Θ X) : Option (Ctl Θ X) :=
  if q.phase.User then
    match q.cur with
    | .run (.scope d p) => some { q with cur := .opening ⟨q.next, d, none, [], []⟩ p, next := q.next + 1 }
    | _ => (tauCur q.env q.pay q.cur q.kont).map fun t =>
        { q with env := t.1, pay := t.2.1, cur := t.2.2.1, kont := t.2.2.2 }
  else none

/-- The two kinds of local steps: the entry of a scope or region with a fresh identity (B2.2.2), and the
steps of `tauCur`. -/
theorem tauStep_iff {q q' : Ctl Θ X} : tauStep q = some q' ↔ q.phase.User ∧
    ((∃ d p, q.cur = .run (.scope d p) ∧
      q' = { q with cur := .opening ⟨q.next, d, none, [], []⟩ p, next := q.next + 1 }) ∨
    ∃ env pay cur k, tauCur q.env q.pay q.cur q.kont = some (env, pay, cur, k) ∧
      q' = { q with env := env, pay := pay, cur := cur, kont := k }) := by
  unfold tauStep
  by_cases hu : q.phase.User
  · simp only [hu, ite_true, true_and]
    split
    · rename_i d p hc
      simp only [Option.some.injEq, hc, tauCur]
      constructor
      · rintro rfl; exact .inl ⟨d, p, rfl, rfl⟩
      · rintro (⟨d', p', h, rfl⟩ | ⟨_, _, _, _, h, -⟩)
        · cases h; rfl
        · cases h
    · rename_i hn
      constructor
      · intro h
        obtain ⟨⟨env, pay, cur, k⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inr ⟨env, pay, cur, k, h', rfl⟩
      · rintro (⟨d, p, h, -⟩ | ⟨env, pay, cur, k, h, rfl⟩)
        · exact absurd h (hn d p)
        · rw [h]; rfl
  · simp [hu]

/-- A user control without a local step has none of its active evaluation (B1.1.3). -/
theorem tauCur_none {q : Ctl Θ X} (hu : q.phase.User) (h : tauStep q = none) :
    tauCur q.env q.pay q.cur q.kont = none := by
  cases ht : tauCur q.env q.pay q.cur q.kont with
  | none => rfl
  | some t => rw [tauStep_iff.2 ⟨hu, .inr ⟨_, _, _, _, ht, rfl⟩⟩] at h; cases h

/-- The bindings of the parts of a unit whose root is the place `r` with the root authority `a` (B2.1.3,
B2.2.2): passive designations of the places of its shape. -/
def UnitDecl.designate (u : UnitDecl) (env : Env) (a r : Nat) : Env :=
  install env (u.parts.map fun p => (p.1, .desig a (r + p.2)))

/-- The bindings and the activation after the O14 of the unit of `A` (B2.1.4, B2.2.1–2), from the result of
the operation. -/
def Activation.created (A : Activation Θ X) (env : Env) (res : Option LVal) : Option (Env × UnitRef) :=
  A.decl.unit.bind fun u => ((u.owner.eval env).bind LVal.desig?).bind fun o =>
    (res.bind LVal.desig?).map fun t => (u.designate env t.1 t.2, ⟨t.2, t.1, o.2⟩)

/-- The O14 of a unit resolves its owner, and its result designates the new root through the root authority
(B2.1.4; S1 §71): the activation then holds its unit. -/
theorem Activation.created_eq {A : Activation Θ X} {u : UnitDecl} {env : Env} {d : Demand Θ} {S : SC}
    {o : Obs} (hu : A.decl.unit = some u) (hd : u.request env = some d) :
    ∃ pr ow, d = .alloc pr ow u.shape ∧ A.created env (result S d o).2 =
      some (u.designate env S.A.length S.P.length, ⟨S.P.length, S.A.length, ow⟩) := by
  simp only [UnitDecl.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
  obtain ⟨p, -, ow, ⟨v, hv, how⟩, rfl⟩ := hd
  refine ⟨p.2, ow.2, rfl, ?_⟩
  cases v <;> cases how
  simp [Activation.created, hu, hv, result, LVal.desig?]

/-- The control after the `done` transition of its request (B1.2, table; B1.6): the result is bound and
the designated edge is followed. In the boot control, a preparation leads to the next one, O6 to the
declared user code, and O7 to the resumption of the base. After the O14 of its unit an activation runs its
body; an end of rights leaves the rest of the closing; after O13 the unit is no longer due (B2.8.1). -/
def resumeDone (P : Program Θ X) (q : Ctl Θ X) (e : Edge) (res : Option LVal) : Ctl Θ X :=
  match q.phase, q.cur with
  | .prep n, _ => if n < P.prep.length then { q with phase := .prep (n + 1) }
      else { phase := .entry, env := P.entryEnv, cur := .run P.entry }
  | .entry, .run .skip => { q with phase := .returned }
  | _, .run (.op _ x alt _) =>
      { q with env := bind q.env x res, cur := .run (match e with
        | .normal => .skip
        | .casFailure => alt) }
  | _, .opening A p => match A.created q.env res with
      | some (env, u) =>
          { q with env := env, cur := .run p, kont := .scope { A with unit := some u } :: q.kont }
      | none => q
  | _, .close w A (.fin _ :: t) => { q with cur := .close w A t }
  | _, .close w A [] => { q with cur := .close w { A with unit := none } [] }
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
    | .core d => Fails c d st
    | .ext x args => E.Fails c x args st
  Adm m c r st o := match r with
    | .core d => Adm m d st o
    | .ext x args => E.Adm m c x args st o
  Succ c r st o w st' := ∃ out, OutRel E c r st o out ∧ out.w = w ∧ out.st = st'
  FailTo c r st st' := match r with
    | .core d => (coreIface Θ).FailTo c d st st'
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
  obtain ⟨hs, -, h2, h5, h6, -⟩ := coreIface_laws (Θ := Θ) m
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
    | core d => exact h6.1 c d st st' h
    | ext x args => obtain ⟨lbls, h⟩ := h; exact hE.failSound c x args st lbls st' h
  · intro c r st h
    cases r with
    | core d => exact h6.2 c d st h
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
  /-- A declared recoverable failure (B1.2, row `fail`): only an extension declares one with a
  continuation. A failed O14 of an automatic unit has no transition (B2.1.4). -/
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

/-- A legal and enabled represented request outside its declared failure has a transition for each
admissible observation (B1.2, row `ok`; `IF-02`), with the declared effect and result. The premise on
`Fails` is effective for O14 only (`step_basic`). -/
theorem step_core {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} {o : Obs} (hq : σ.Q c = some q)
    (hr : request P q = some (.core d)) (hl : Legal c d σ.st) (he : Enabled d σ.st)
    (hf : ¬ Fails c d σ.st) (ho : Adm m d σ.st o) :
    Step P E m σ (.op c (.core d) o (labels σ.st.S c d o) none) (.running (σ.next c
      ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect c d o σ.st))) := by
  have hs : Succ c d σ.st o (result σ.st.S d o) (effect c d o σ.st) :=
    ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩
  exact Step.op (out := ⟨.done (result σ.st.S d o).1 (result σ.st.S d o).2, labels σ.st.S c d o, none,
    false, effect c d o σ.st⟩) hq hr ho ⟨result σ.st.S d o, hs, rfl, rfl, rfl, rfl⟩

/-- `step_core` for the demands of B1.4 and of the boot control, none of which has a declared failure
(`Demand.Basic.not_fails`; B1.2, row `ok`; `IF-02`). -/
theorem step_basic {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} {o : Obs} (hb : d.Basic) (hq : σ.Q c = some q)
    (hr : request P q = some (.core d)) (hl : Legal c d σ.st) (he : Enabled d σ.st)
    (ho : Adm m d σ.st o) :
    Step P E m σ (.op c (.core d) o (labels σ.st.S c d o) none) (.running (σ.next c
      ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect c d o σ.st))) :=
  step_core hq hr hl he hb.not_fails ho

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
    | leave w => cases h
    | opening A p =>
      cases hu : A.decl.unit with
      | none => simp [request, hu] at h
      | some u => exact ⟨by simp [tauStep, Phase.User, tauCur, hu], by simp, by simp⟩
    | close w A t =>
      cases t with
      | nil =>
        cases hu : A.unit with
        | none => simp [request, hu] at h
        | some u => exact ⟨by simp [tauStep, Phase.User, tauCur, hu], by simp, by simp⟩
      | cons e t => cases e with
        | fin e => exact ⟨rfl, by simp, by simp⟩
        | act a => cases h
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

/-- An operation head never requests an O14 (B2.1.4), so its request has no declared failure (B1.2). -/
theorem head_not_fails {env : Env} {h : Head Θ X} {d : Demand Θ} (hr : h.request env = some (.core d))
    (c : Nat) (st : Shared) : ¬ Fails c d st := by
  cases d with
  | alloc =>
    cases h with
    | fin e =>
      obtain ⟨d, hd, hr⟩ := Option.map_eq_some_iff.1 hr
      cases hr
      cases e <;> obtain ⟨t, -, hd⟩ := Option.map_eq_some_iff.1 hd <;> cases hd
    | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
  | _ => exact id

/-- The request of a user control (B1.1.7): that of its head; the O7 of the entry epilogue (B1.6); the O14
of an entered activation (B2.1.4); an end of rights of a closing, or the O13 of a created unit
(B2.8.1). -/
theorem request_user {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User)
    (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
      (∃ A p u d, q.cur = .opening A p ∧ A.decl.unit = some u ∧ u.request q.env = some d ∧
        r = .core d) ∨
      (∃ w A e t d, q.cur = .close w A (.fin e :: t) ∧ e.request q.env = some d ∧ r = .core d) ∨
      ∃ w A u, q.cur = .close w A [] ∧ A.unit = some u ∧ r = .core (.free u.root u.auth) := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  have user : ∀ {hd : Option (Req Θ X)}, hd = some r → (∀ p, cur ≠ .run p) →
      (hd = match cur with
        | .opening A _ => (A.decl.unit.bind (·.request env)).map .core
        | .close _ _ (.fin e :: _) => (e.request env).map .core
        | .close _ A [] => A.unit.map fun u => .core (.free u.root u.auth)
        | _ => none) →
      (∃ A p u d, cur = .opening A p ∧ A.decl.unit = some u ∧ u.request env = some d ∧ r = .core d) ∨
      (∃ w A e t d, cur = .close w A (.fin e :: t) ∧ e.request env = some d ∧ r = .core d) ∨
      ∃ w A u, cur = .close w A [] ∧ A.unit = some u ∧ r = .core (.free u.root u.auth) := by
    intro hd hr hn he
    subst hr
    cases cur with
    | run p => exact absurd rfl (hn p)
    | leave w => cases he
    | opening A p =>
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 he.symm
      obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.1 hd
      exact .inl ⟨A, p, u, d, rfl, hu, hd, rfl⟩
    | close w A t =>
      cases t with
      | nil =>
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 he.symm
        exact .inr (.inr ⟨w, A, u, rfl, hu, rfl⟩)
      | cons x t => cases x with
        | act a => cases he
        | fin e =>
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 he.symm
          exact .inr (.inl ⟨w, A, e, t, d, rfl, hd, rfl⟩)
  cases ph
  case entry =>
    cases cur with
    | leave w => cases h
    | opening A p => exact .inr (.inr (user h (by simp) rfl))
    | close w A t =>
      refine .inr (.inr (user h (by simp) ?_))
      cases t with
      | nil => rfl
      | cons x t => cases x <;> rfl
    | run p => cases p with
      | skip => cases k with
        | nil => cases h; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
        | cons => cases h
      | op hd x alt fail => exact .inl ⟨hd, x, alt, fail, rfl, h⟩
      | _ => cases h
  case body =>
    cases cur with
    | leave w => cases h
    | opening A p => exact .inr (.inr (user h (by simp) rfl))
    | close w A t =>
      refine .inr (.inr (user h (by simp) ?_))
      cases t with
      | nil => rfl
      | cons x t => cases x <;> rfl
    | run p => cases p with
      | op hd x alt fail => exact .inl ⟨hd, x, alt, fail, rfl, h⟩
      | _ => cases h
  all_goals exact False.elim hu

/-- `request_user` for a control that neither enters nor closes a scope: an operation head, or the O7 of the entry
(B1.2, B1.6). -/
theorem request_plain {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User)
    (ho : ∀ A p, q.cur ≠ .opening A p) (hc : ∀ w A t, q.cur ≠ .close w A t) (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) := by
  rcases request_user hu h with h | h | ⟨A, p, _, _, h, -⟩ | ⟨w, A, _, _, _, h, -⟩ | ⟨w, A, _, h, -⟩
  · exact .inl h
  · exact .inr h
  · exact absurd h (ho _ _)
  · exact absurd h (hc _ _ _)
  · exact absurd h (hc _ _ _)

/-- The result of a represented request (B1.2). -/
theorem outRel_core {E : Ext Θ X} {c : Nat} {d : Demand Θ} {st : Shared} {o : Obs} {out : Out Θ X}
    (h : OutRel E c (.core d) st o out) :
    out.w = .done (result st.S d o).1 (result st.S d o).2 := by
  obtain ⟨res, hs, hw, -⟩ := h
  rw [hw, hs.2.2.2.2.2]

/-- B1.2, row `fail`, and B2.1.4: a context whose O14 fails has no transition. The configuration keeps the
request at its head, so the preceding effects remain and nothing is resumed; there is no wait and no
stop. -/
theorem fail_no_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d))
    (hf : Fails c d σ.st) {a : Act Θ X} {s : RunState (Ctl Θ X)} (hs : Step P E m σ a s) :
    a.ctx ≠ c := by
  intro hc
  rcases step_of_pending hq hr hs hc with ⟨o, lbls, new, rfl⟩ | ⟨lbls, rfl⟩
  · cases hs with
    | op _ _ _ hout =>
      obtain ⟨res, h, -⟩ := hout
      exact (kout_ok h.1 h.2.2.1).2.2.1 hf
  · cases hs

/-! ## Determination (B1.1.7) -/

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

/-- B1.1.7, first part: the demand is a function of the private control and of the resolved
declarations. Two controls with the same phase, bindings, active evaluation and continuations have
the same demand, whatever the configurations they belong to. -/
theorem request_determined (P : Program Θ X) {q q' : Ctl Θ X} (h1 : q.phase = q'.phase)
    (h2 : q.env = q'.env) (h3 : q.cur = q'.cur) (h4 : q.kont = q'.kont) :
    request P q = request P q' := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  obtain ⟨ph', env', pay', cur', k'⟩ := q'
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

/-- B1.1.7, second part: with a functional transition contract, the configuration, the acting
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

/-! ## Locality (B1.1.3, B1.4.1) -/

theorem next_other {σ : Config (Ctl Θ X)} {c d : Nat} {ch : CtlChange (Ctl Θ X)} {st : Shared}
    (hd : d ≠ c) (hf : ∀ e q, ch.fresh = some (e, q) → e ≠ d) : (σ.next c ch st).Q d = σ.Q d := by
  unfold Config.next CtlChange.apply
  cases h : ch.fresh with
  | none => simp [hd]
  | some eq =>
    obtain ⟨e, q⟩ := eq
    have := hf e q h
    simp [hd, Ne.symm this]

/-- B1.1.3, B1.4.1: a local control step and the record of completion change only the control
that acts: `S_C`, `V`, `L` and every other control are unchanged. -/
theorem local_step_frame {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)}
    {a : Act Θ X} {c : Nat} (h : Step P E m σ a (.running σ')) (ha : a = .tau c ∨ a = .complete ∧ c = 0) :
    LocalFrame c σ σ' := by
  rcases ha with rfl | ⟨rfl, rfl⟩
  · cases h with
    | tau => exact ⟨rfl, fun d hd => next_other hd (by simp)⟩
  · cases h with
    | complete => exact ⟨rfl, fun d hd => next_other hd (by simp)⟩

/-- The forms without a kernel request (B1.4.1): `value` and `local` leave the shared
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

/-- B1.1.3: every transition of context `c` preserves every other pre-existing control. An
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

/-- A transition of another context keeps the control of a registered context `c` (B1.1.3). -/
theorem step_keeps {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {c : Nat}
    (h : Step P E m σ a (.running σ')) (hc : a.ctx ≠ c) (hreg : lifeOf σ.st.S c ≠ none) :
    σ'.Q c = σ.Q c := by
  cases h with
  | tau => exact next_other (Ne.symm hc) (by simp)
  | complete => exact next_other (Ne.symm hc) (by simp)
  | failed => exact next_other (Ne.symm hc) (by simp)
  | @op d q r o out _ _ _ hout =>
    refine next_other (Ne.symm hc) fun e q' hf he => ?_
    subst he
    cases r with
    | core _ => obtain ⟨-, -, -, -, hn, -⟩ := hout; rw [hn] at hf; cases hf
    | ext x args => exact hreg (hE.fresh _ _ _ _ _ _ _ _ hout hf)

theorem live_iff_life {S : SC} {d : Nat} : S.Live d ↔ lifeOf S d = some .live := by
  unfold SC.Live lifeOf
  cases S.C[d]? <;> simp [OptP]

/-- The represented operations create and end no context (B1.4, B1.6). -/
theorem succ_live {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') (d : Nat) : st'.S.Live d ↔ st.S.Live d := by
  obtain ⟨hsh, -, hk, -⟩ := h
  obtain ⟨-, -, -, hS⟩ := kout_ok hsh hk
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
