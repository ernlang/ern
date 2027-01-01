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

/-- The decision of a test (B1.7, row Conditional): the actual test is the scalar held by its operand,
zero for the second alternative. It is absent when the operand holds no scalar. -/
def testOf (env : Env) (t : Opd) : Option Bool :=
  ((t.eval env).bind LVal.one?).map fun n => decide (n ≠ 0)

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

/-- The control of the callee `t` once the O6 of the call `c` has created its frame (B4.4.2, B4.5.1): `f` is the frame, `a` its
first root authority and `p` its first place. The caller is suspended with its bindings, its payload and its
continuations; the activations keep the counter of the context, so those of the callee are new. -/
def Ctl.call (q : Ctl Θ X) (c : Call) (t : Func Θ X × Entering) (f a p : Nat) : Ctl Θ X :=
  { q with env := t.1.env a p t.2, pay := none, cur := .run (t.1.code a p t.2),
           kont := .frame ⟨f, c.site, t.1.name, t.2.ceded t.1.sig, q.env, q.pay, t.1.delivery a p t.2, false⟩ :: q.kont }

/-- The control of a context that a launch of the function `g` creates (B7.3, B7.5; S2 C4, C5), when `a` is the first root authority and `p` the first place of its initial frame: it
serves the function with its bindings, and nothing is suspended below it. Its environment names the yielded authorities and the locals that the transfers have filled. -/
def Func.launched (g : Func Θ X) (a p : Nat) (t : Entering) : Ctl Θ X := { phase := .body, env := g.env a p t, cur := .run (g.served a p) }

/-- The control after a request of a completed invocation (B4.6.1, steps 3 to 5): the delivery is done, and the O7 is the next
step; or the frame is left, and the caller resumes where it was suspended. -/
def Ctl.back (q : Ctl Θ X) (I : Invocation) (k : List (Kont Θ X)) : Ctl Θ X :=
  if I.due.isSome ∧ I.sent = false then { q with kont := .frame { I with sent := true } :: k }
  else { q with env := I.env, pay := I.pay, kont := k }

/-- The control after the `done` transition of its request (B1.2, table; B1.6): the result is bound and
the designated edge is followed. In the boot control, a preparation leads to the next one, O6 to the
declared user code, and O7 to the resumption of the base. After the O14 of its unit an activation runs its
body; an end of rights leaves the rest of the closing; after O13 the unit is no longer due (B2.8.1). After the O6 of a
call the callee starts, and after its O7 the caller resumes (B4.6.1). After a launch the creator goes on with the identity of the new context (B7.3). The O7 of the entry follows the O4 of its status, if it
declares one (B5.9.1). -/
def resumeDone (P : Program Θ X) (q : Ctl Θ X) (e : Edge) (res : Option LVal) : Ctl Θ X :=
  match q.phase, q.cur with
  | .prep n, _ => if n < P.prep.length then { q with phase := .prep (n + 1) }
      else { phase := .entry, env := P.entryEnv, cur := .run P.entry }
  | .entry, .run .skip => match q.kont with
      | .frame I :: k => q.back I k
      | _ => { q with phase := if P.status.isSome then .delivered else .returned }
  | .delivered, _ => { q with phase := .returned }
  | _, .run .skip => match q.kont with
      | .frame I :: k => q.back I k
      | _ => q
  | _, .run (.call c) => match P.entering q.env c, res with
      | some t, some (.data [f, a, p]) => q.call c t f a p
      | _, _ => q
  | _, .run (.launch _ x) => { q with env := bind q.env x res, cur := .run .skip }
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

/-! ## The creation and the end of a context (B7.3–5, B7.11) -/

/-- The request ends the context that issues it (B7.11; S2 C7). -/
def Demand.retires : Demand Θ → Bool
  | .finish => true
  | _ => false

/-- The request neither creates nor ends a context (B7.3, B7.11). -/
def Demand.Stays : Demand Θ → Prop
  | .launch _ _ _ | .finish => False
  | _ => True

theorem Demand.Stays.retires {d : Demand Θ} (h : d.Stays) : d.retires = false := by cases d <;> first | rfl | exact h.elim

theorem Demand.Basic.stays {d : Demand Θ} (h : d.Basic) : d.Stays := by cases d <;> first | trivial | exact h.elim

/-- The control that a prepared launch installs, with the identity of its context in the state `S` (B7.5; S2 C4, C5): the next one. It is a function of the private control of the creator and of
the identities that its request will create, and it is installed by the success of this request only (`Step`). -/
def Program.born (P : Program Θ X) (q : Ctl Θ X) (S : SC) : Option (Nat × Ctl Θ X) := match q.phase, q.cur with
  | .entry, .run (.launch c _) | .body, .run (.launch c _) =>
      (P.launching q.env c).map fun t => (S.C.length, t.1.launched S.A.length S.P.length t.2)
  | _, _ => none

/-- The control that a successful request installs, if any (B1.1.3): that of a compound form, or that of a launch. -/
def Program.brings (P : Program Θ X) (q : Ctl Θ X) (S : SC) (out : Out Θ X) : Option (Nat × Ctl Θ X) := out.fresh.or (P.born q S)

/-- The request of a user control (B1.1.7): that of its head; that of the entry epilogue (B1.6; B5.9.1); the O14
of an entered activation (B2.1.4); an end of rights of a closing, or the O13 of a created unit
(B2.8.1); the O6 of a call (B4.4.2); a request of a completed invocation (B4.6.1); the creation of a launch (B7.3); or the C7 of a
created context (B7.11). -/
theorem request_user {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User)
    (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core P.epilogue) ∨
      (∃ A p u d, q.cur = .opening A p ∧ A.decl.unit = some u ∧ u.request q.env = some d ∧
        r = .core d) ∨
      (∃ w A e t d, q.cur = .close w A (.fin e :: t) ∧ e.request q.env = some d ∧ r = .core d) ∨
      (∃ w A u, q.cur = .close w A [] ∧ A.unit = some u ∧ r = .core (.free u.root u.auth)) ∨
      (∃ c t, q.cur = .run (.call c) ∧ P.entering q.env c = some t ∧
        r = .core (.enter (t.2.ceded t.1.sig) t.1.frame)) ∨
      (∃ I k, q.cur = .run .skip ∧ q.kont = .frame I :: k ∧ r = .core I.request) ∨
      (∃ c x t, q.cur = .run (.launch c x) ∧ P.launching q.env c = some t ∧ r = .core (t.1.departs t.2)) ∨
      (q.phase = .body ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .finish) := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  have user : ∀ {hd : Option (Req Θ X)}, hd = some r → (∀ p, cur ≠ .run p) →
      (hd = match cur with
        | .opening A _ => (A.decl.unit.bind (·.request env)).map .core
        | .close _ _ (.fin e :: _) => (e.request env).map .core
        | .close _ A [] => A.unit.map fun u => .core (.free u.root u.auth)
        | _ => none) →
      (∃ A p u d, cur = .opening A p ∧ A.decl.unit = some u ∧ u.request env = some d ∧ r = .core d) ∨
      (∃ w A e t d, cur = .close w A (.fin e :: t) ∧ e.request env = some d ∧ r = .core d) ∨
      (∃ w A u, cur = .close w A [] ∧ A.unit = some u ∧ r = .core (.free u.root u.auth)) ∨
      (∃ c t, cur = .run (.call c) ∧ P.entering env c = some t ∧
        r = .core (.enter (t.2.ceded t.1.sig) t.1.frame)) ∨
      (∃ I k', cur = .run .skip ∧ k = .frame I :: k' ∧ r = .core I.request) ∨
      (∃ c x t, cur = .run (.launch c x) ∧ P.launching env c = some t ∧ r = .core (t.1.departs t.2)) ∨
      (ph = .body ∧ cur = .run .skip ∧ k = [] ∧ r = .core .finish) := by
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
        exact .inr (.inr (.inl ⟨w, A, u, rfl, hu, rfl⟩))
      | cons x t => cases x with
        | act a => cases he
        | fin e =>
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 he.symm
          exact .inr (.inl ⟨w, A, e, t, d, rfl, hd, rfl⟩)
  have call : ∀ {c}, cur = .run (.call c) → (P.entering env c).map (fun t => Req.core (.enter (t.2.ceded t.1.sig) t.1.frame)) =
      some r → ∃ c t, cur = .run (.call c) ∧ P.entering env c = some t ∧
        r = .core (.enter (t.2.ceded t.1.sig) t.1.frame) := fun hc h => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, t, hc, ht, rfl⟩
  have start : ∀ {c x}, cur = .run (.launch c x) → (P.launching env c).map (fun t => Req.core (t.1.departs t.2)) = some r →
      ∃ c x t, cur = .run (.launch c x) ∧ P.launching env c = some t ∧ r = .core (t.1.departs t.2) := fun hc h => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, _, t, hc, ht, rfl⟩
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
        | cons κ k => cases κ with
          | frame I => cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨I, k, rfl, rfl, rfl⟩))))))
          | _ => cases h
      | op hd x alt fail => exact .inl ⟨hd, x, alt, fail, rfl, h⟩
      | call c => exact .inr (.inr (.inr (.inr (.inr (.inl (call rfl h))))))
      | launch c x => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (start rfl h))))))))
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
      | skip => cases k with
        | nil => cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)))))))
        | cons κ k => cases κ with
          | frame I => cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨I, k, rfl, rfl, rfl⟩))))))
          | _ => cases h
      | op hd x alt fail => exact .inl ⟨hd, x, alt, fail, rfl, h⟩
      | call c => exact .inr (.inr (.inr (.inr (.inr (.inl (call rfl h))))))
      | launch c x => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (start rfl h))))))))
      | _ => cases h
  all_goals exact False.elim hu

/-- An end of rights is no creation. -/
theorem end_not_launch {env : Env} {e : EndOp} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} : (e.request env : Option (Demand Θ)) ≠ some (.launch ps s vs) := by
  intro h
  cases e <;> obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h <;> cases h

/-- No operation head requests the creation nor the end of a context (B7.3, B7.11). -/
theorem head_not_launch {env : Env} {hd : Head Θ X} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} : hd.request env ≠ some (.core (.launch ps s vs)) := by
  intro h
  cases hd with
  | fin e =>
    obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact end_not_launch hd
  | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h

/-- The request of an operation head creates and ends no context (B7.3, B7.11). -/
theorem head_stays {env : Env} {hd : Head Θ X} {d : Demand Θ} (h : hd.request env = some (.core d)) : d.Stays := by
  cases d with
  | launch ps s vs => exact absurd h head_not_launch
  | finish =>
    cases hd with
    | fin e =>
      obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      cases e <;> obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 hd <;> cases h
    | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  | _ => trivial

/-- The O14 of an automatic unit creates and ends no context. -/
theorem unit_stays {env : Env} {u : UnitDecl} {d : Demand Θ} (h : u.request env = some d) : d.Stays := by
  cases d <;> first | trivial | simp [UnitDecl.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h

/-- Only a launch installs a control among the represented operations, and it installs that of the function that it designates (B7.3, B7.5). -/
theorem born_cases {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hr : request P q = some r) (S : SC) :
    (P.born q S = none ∧ ∀ ps s vs, r ≠ .core (.launch ps s vs)) ∨
      ∃ c x t, q.phase.User ∧ q.cur = .run (.launch c x) ∧ P.launching q.env c = some t ∧ r = .core (t.1.departs t.2) ∧
        P.born q S = some (S.C.length, t.1.launched S.A.length S.P.length t.2) := by
  have away : (∀ c x, q.phase.User → q.cur ≠ .run (.launch c x)) → P.born q S = none := fun h => by
    unfold Program.born
    split
    · rename_i c x h₁ h₂; exact absurd h₂ (h c x (by rw [h₁]; trivial))
    · rename_i c x h₁ h₂; exact absurd h₂ (h c x (by rw [h₁]; trivial))
    · rfl
  by_cases hu : q.phase.User
  · rcases request_user hu hr with ⟨hd, x, alt, fail, hc, h⟩ | ⟨-, hc, -, h⟩ | ⟨A, p, u, d, hc, -, h, h'⟩ | ⟨w, A, e, t, d, hc, h, h'⟩ | ⟨w, A, u, hc, -, h⟩ | ⟨c, t, hc, -, h⟩ | ⟨I, k, hc, -, h⟩ |
      ⟨c, x, t, hc, ht, h⟩ | ⟨-, hc, -, h⟩
    · refine .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => ?_⟩
      subst e; exact head_not_launch h
    · refine .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => ?_⟩
      rcases epilogue_cases P with ⟨-, h₁⟩ | ⟨t, -, h₁⟩ <;> rw [h, h₁] at e <;> cases e
    · refine .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => ?_⟩
      rw [h'] at e; cases e
      simp [UnitDecl.request, Option.bind_eq_some_iff] at h
    · refine .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => ?_⟩
      rw [h'] at e; cases e
      exact end_not_launch h
    · exact .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => (by rw [h] at e; cases e)⟩
    · exact .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => (by rw [h] at e; cases e)⟩
    · refine .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => ?_⟩
      rw [h] at e; unfold Invocation.request at e; split at e <;> cases e
    · refine .inr ⟨c, x, t, hu, hc, ht, h, ?_⟩
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc ht; subst hc
      cases ph <;> first | exact hu.elim | simp [Program.born, ht]
    · exact .inl ⟨away fun _ _ _ h' => (by rw [hc] at h'; cases h'), fun ps s vs e => (by rw [h] at e; cases e)⟩
  · refine .inl ⟨away fun _ _ h => absurd h hu, fun ps s vs e => ?_⟩
    subst e
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    cases ph with
    | prep n =>
      simp only [request] at hr
      split at hr <;> cases hr
    | entry | body => exact hu trivial
    | delivered =>
      unfold request at hr
      split at hr <;> first | (cases hr; done) | (rename_i h _ _; cases h) | (rename_i h _; cases h) | (rename_i h; cases h) | skip
      all_goals simp_all
    | _ => cases hr

/-- A request that creates no context installs no control. -/
theorem born_none {P : Program Θ X} {q : Ctl Θ X} {d : Demand Θ} (hr : request P q = some (.core d)) (hd : d.Stays) {S : SC} : P.born q S = none := by
  rcases born_cases hr S with ⟨h, -⟩ | ⟨c, x, t, -, -, -, h, -⟩
  · exact h
  · cases h; exact hd.elim

/-- A represented request that creates no context brings no control. -/
theorem brings_core {P : Program Θ X} {q : Ctl Θ X} {d : Demand Θ} (hr : request P q = some (.core d)) (hd : d.Stays) {S : SC} {out : Out Θ X} (hf : out.fresh = none) : P.brings q S out = none := by
  unfold Program.brings; rw [hf, born_none hr hd]; rfl

/-- A represented request other than a launch brings no control, the end of a context included. -/
theorem brings_quiet {P : Program Θ X} {q : Ctl Θ X} {d : Demand Θ} (hr : request P q = some (.core d)) (hd : ∀ ps s vs, d ≠ .launch ps s vs) {S : SC} {out : Out Θ X} (hf : out.fresh = none) :
    P.brings q S out = none := by
  unfold Program.brings; rw [hf]
  rcases born_cases hr S with ⟨h, -⟩ | ⟨c, x, t, -, -, -, h, -⟩
  · rw [h]; rfl
  · cases h; exact absurd rfl (hd _ _ _)

/-- A program without functions creates no context by itself (B7.3): a launch resolves one of its functions. -/
theorem born_funless {P : Program Θ X} (hf : P.funs = []) {q : Ctl Θ X} {r : Req Θ X} (hr : request P q = some r) (S : SC) : P.born q S = none := by
  rcases born_cases hr S with ⟨h, -⟩ | ⟨c, x, t, -, -, ht, -⟩
  · exact h
  · have := (resolve_some (select_some.1 (launching_some.1 ht).1).2.1).1
    rw [hf] at this; cases this

/-- What a compound form installs is what its own relation says. -/
theorem brings_ext {P : Program Θ X} {q : Ctl Θ X} {x : X} {args : List LVal} (hr : request P q = some (.ext x args)) {S : SC} {out : Out Θ X} : P.brings q S out = out.fresh := by
  unfold Program.brings
  rcases born_cases hr S with ⟨h, -⟩ | ⟨_, _, _, -, -, -, h, -⟩
  · rw [h]; exact Option.or_none
  · cases h

/-! ## The interface of all requests -/

/-- The transitions of a request with everything they produce (B1.1.6). The control that a launch installs is a function of the private control (`Program.born`), and is no part of this relation. -/
def OutRel (E : Ext Θ X) (c : Nat) (r : Req Θ X) (st : Shared) (o : Obs) (out : Out Θ X) : Prop :=
  match r with
  | .core d => ∃ res, Succ c d st o res out.st ∧ out.w = .done res.1 res.2 ∧
      out.lbls = labels st c d o ∧ out.fresh = none ∧ out.retire = d.retires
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
      exact ⟨_, _, ⟨.done res.1 res.2, labels st c d o, none, d.retires, st'⟩,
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
  /-- A successful operation, or a producing phase of a compound form (B1.2, row `ok`; B1.7). A launch installs the control of the new context, and the end of a context removes its own. -/
  | op {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {r : Req Θ X} {o : Obs} {out : Out Θ X} :
      σ.Q c = some q → request P q = some r → (reqIface E).Adm m c r σ.st o →
      OutRel E c r σ.st o out →
      Step σ (.op c r o out.lbls ((P.brings q σ.st.S out).map Prod.fst)) (.running (σ.next c
        ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st))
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
  /-- The exhaustion of the stack at a call whose O6 is the next request and is legal (B5.7.1; B1.2; B1-D01): the whole program stops
  before this O6, and the configuration is kept. It is possible at every call, and says nothing of a physical capacity. An illegal
  O6 is a rejection (B5.7.2), and the O14 of an automatic unit has no such stop. -/
  | exhausted {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {ps : List Nat} {s : UnitShape} : σ.Q c = some q →
      request P q = some (.core (.enter ps s)) → Legal c (.enter ps s : Demand Θ) σ.st → Step σ (.exhausted c) (.stopped σ)

/-- The shared components after a successful represented operation (B1.4.2–8). -/
def effect (c : Nat) (d : Demand Θ) (o : Obs) (st : Shared) : Shared :=
  ⟨effS st.S c d o, effV st.S c st.V d o, effL st d⟩

/-- A legal and enabled represented request outside its declared failure has a transition for each
admissible observation (B1.2, row `ok`; `IF-02`), with the declared effect and result, the control that a launch installs and the
removal of that of a context that ends (B7.3–5, B7.11). The premise on `Fails` is effective for O14 only (`step_basic`). -/
theorem step_native {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} {o : Obs} (hq : σ.Q c = some q)
    (hr : request P q = some (.core d)) (hl : Legal c d σ.st) (he : Enabled d σ.st)
    (hf : ¬ Fails c d σ.st) (ho : Adm m d σ.st o) :
    Step P E m σ (.op c (.core d) o (labels σ.st c d o) ((P.born q σ.st.S).map Prod.fst)) (.running (σ.next c
      ⟨if d.retires then none else some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), P.born q σ.st.S⟩ (effect c d o σ.st))) := by
  have hs : Succ c d σ.st o (result σ.st.S d o) (effect c d o σ.st) :=
    ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩
  exact Step.op (out := ⟨.done (result σ.st.S d o).1 (result σ.st.S d o).2, labels σ.st c d o, none,
    d.retires, effect c d o σ.st⟩) hq hr ho ⟨result σ.st.S d o, hs, rfl, rfl, rfl, rfl⟩

/-- `step_native` for a request that creates and ends no context: the acting control goes on, and no other one changes. -/
theorem step_core {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} {o : Obs} (hd : d.Stays) (hq : σ.Q c = some q)
    (hr : request P q = some (.core d)) (hl : Legal c d σ.st) (he : Enabled d σ.st)
    (hf : ¬ Fails c d σ.st) (ho : Adm m d σ.st o) :
    Step P E m σ (.op c (.core d) o (labels σ.st c d o) none) (.running (σ.next c
      ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect c d o σ.st))) := by
  have := step_native (E := E) (m := m) hq hr hl he hf ho
  rwa [born_none hr hd, hd.retires] at this

/-- `step_core` for the demands of B1.4 and of the boot control, none of which has a declared failure
(`Demand.Basic.not_fails`; B1.2, row `ok`; `IF-02`). -/
theorem step_basic {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {d : Demand Θ} {o : Obs} (hb : d.Basic) (hq : σ.Q c = some q)
    (hr : request P q = some (.core d)) (hl : Legal c d σ.st) (he : Enabled d σ.st)
    (ho : Adm m d σ.st o) :
    Step P E m σ (.op c (.core d) o (labels σ.st c d o) none) (.running (σ.next c
      ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect c d o σ.st))) :=
  step_core hb.stays hq hr hl he hb.not_fails ho

/-- The class of the pending request of context `c` (B1.2): a property of its control and of the current
state. -/
def Pending (σ : Config (Ctl Θ X)) (c : Nat) (k : OpClass) : Prop :=
  ∃ q r, σ.Q c = some q ∧ request P q = some r ∧ (reqIface E).HasClass c r σ.st k

end

/-! ## The transitions of a pending request (B1.2) -/

/-- The context that acts in an element of the history. -/
def Act.ctx : Act Θ X → Nat
  | .tau c | .op c _ _ _ _ | .failed c _ _ | .trap c | .exhausted c => c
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
  | delivered =>
    cases cur with
    | run p => cases p <;> first | (cases h; done) | exact .inl ⟨rfl, by simp, by simp⟩
    | _ => cases h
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
      | op | call | launch => exact ⟨rfl, by simp, by simp⟩
      | skip => cases k with
        | nil => first | (cases h; done) | exact ⟨rfl, by simp, by simp⟩
        | cons κ k => cases κ with
          | frame I => exact ⟨rfl, by simp, by simp⟩
          | _ => cases h
      | _ => cases h

/-- Every transition of a context with a pending request performs or declares failed this request (B1.2); or it is the exhaustion of
the stack, before the O6 of a call (B5.7.1). -/
theorem step_of_pending {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {q : Ctl Θ X} {r : Req Θ X} (hq : σ.Q c = some q) (hr : request P q = some r) {a : Act Θ X}
    {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) (hc : a.ctx = c) :
    (∃ o lbls new, a = .op c r o lbls new) ∨ (∃ lbls, a = .failed c r lbls) ∨
      a = .exhausted c ∧ s = .stopped σ ∧ ∃ ps sh, r = .core (.enter ps sh) ∧ Legal c (.enter ps sh : Demand Θ) σ.st := by
  have hhead := request_head hr
  cases h with
  | exhausted hq' hr' hl =>
    simp only [Act.ctx] at hc; subst hc; rw [hq] at hq'; cases hq'; rw [hr] at hr'; cases hr'
    exact .inr (.inr ⟨rfl, rfl, _, _, rfl, hl⟩)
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
    exact .inr (.inl ⟨_, rfl⟩)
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
  rcases step_of_pending hq hr hs hc with ⟨o, lbls, new, rfl⟩ | ⟨lbls, rfl⟩ | ⟨-, -, ps, sh, rfl, hl⟩
  · cases hs with
    | @op _ q' _ _ out _ _ _ hout =>
      obtain ⟨h₁, h₂, -⟩ := hsound c r σ.st o _ _ ⟨out, hout, rfl, rfl⟩
      exact no h₁ h₂
  · cases hs with
    | @failed _ _ x args _ st' _ _ hf =>
      obtain ⟨h₁, h₂, -⟩ := hfail.1 c (.ext x args) σ.st st' ⟨lbls, hf⟩
      exact no h₁ h₂
  · exact no hl trivial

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

/-- `request_user` for a control that neither enters nor closes a scope: an operation head, the O7 of the entry
(B1.2, B1.6), the O6 of a call or a request of a completed invocation (B4.4.2, B4.6.1). -/
theorem request_plain {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User)
    (ho : ∀ A p, q.cur ≠ .opening A p) (hc : ∀ w A t, q.cur ≠ .close w A t) (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core P.epilogue) ∨
      (∃ c t, q.cur = .run (.call c) ∧ P.entering q.env c = some t ∧
        r = .core (.enter (t.2.ceded t.1.sig) t.1.frame)) ∨
      (∃ I k, q.cur = .run .skip ∧ q.kont = .frame I :: k ∧ r = .core I.request) ∨
      (∃ c x t, q.cur = .run (.launch c x) ∧ P.launching q.env c = some t ∧ r = .core (t.1.departs t.2)) ∨
      (q.phase = .body ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .finish) := by
  rcases request_user hu h with h | h | ⟨A, p, _, _, h, -⟩ | ⟨w, A, _, _, _, h, -⟩ | ⟨w, A, _, h, -⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd h (ho _ _)
  · exact absurd h (hc _ _ _)
  · exact absurd h (hc _ _ _)
  · exact .inr (.inr h)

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
  rcases step_of_pending hq hr hs hc with ⟨o, lbls, new, rfl⟩ | ⟨lbls, rfl⟩ | ⟨-, -, ps, sh, hd, -⟩
  · cases hs with
    | op _ _ _ hout =>
      obtain ⟨res, h, -⟩ := hout
      exact (kout_ok h.1 h.2.2.1).2.2.1 hf
  · cases hs
  · cases hd; exact hf

/-! ## The open invocations of a control (B2.9.1, B4.6.1) -/

/-- The open invocations of the continuations `k`, the most recent first (B2.9.1). -/
def framesOf : List (Kont Θ X) → List Invocation
  | [] => []
  | .frame I :: k => I :: framesOf k
  | _ :: k => framesOf k

/-- The frames of the open invocations of a control, the current one first (B2.9.1): that of the entry, or of the start of
its context, is below them. -/
def Ctl.calls (q : Ctl Θ X) : List Nat := (framesOf q.kont).map (·.frame)

/-- The depth of a control (B2.9.1): the number of its open invocations. -/
def Ctl.depth (q : Ctl Θ X) : Nat := (framesOf q.kont).length

/-- The suspended continuations of the activation of depth `n`, below the invocation that it has opened (B4.6.1); none if it
has no open call. The activation of depth 0 is that where the control has started. -/
def below (n : Nat) : List (Kont Θ X) → Option (List (Kont Θ X))
  | [] => none
  | .frame _ :: k => if (framesOf k).length = n then some k else below n k
  | _ :: k => below n k

theorem below_none {n : Nat} {k : List (Kont Θ X)} : below n k = none ↔ (framesOf k).length ≤ n := by
  induction k with
  | nil => simp [below, framesOf]
  | cons κ k ih =>
    cases κ with
    | frame I =>
      simp only [below, framesOf, List.length_cons]
      split
      · rename_i h; simp; omega
      · rename_i h; rw [ih]; omega
    | _ => simpa only [below, framesOf] using ih

theorem below_depth {n : Nat} {k k' : List (Kont Θ X)} (h : below n k = some k') : (framesOf k').length = n := by
  induction k with
  | nil => cases h
  | cons κ k ih =>
    cases κ with
    | frame I =>
      simp only [below] at h
      split at h
      · cases h; assumption
      · exact ih h
    | _ => exact ih h

/-- An update of the enclosing lexical activation keeps the open invocations: the search stops at the delimiter of the
current one (B2.6.1, B4.6.1). -/
theorem onLexical_frames {f : Activation Θ X → Activation Θ X} : ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' →
    framesOf k' = framesOf k ∧ ∀ n, below n k ≠ none → below n k' = below n k
  | .scope A :: k, k', h => by
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h; have := onLexical_frames h'; exact this
    · cases h; exact ⟨rfl, fun _ _ => rfl⟩
  | .seq _ :: k, k', h | .loop _ :: k, k', h | .block _ _ :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h; have := onLexical_frames h'; exact this
  | .closing _ _ _ _ _ :: _, _, h | .frame _ :: _, _, h | [], _, h => by cases h

/-- A local step opens and closes no invocation (B2.6.1, B4.6.1): no transfer crosses a delimiter. -/
theorem tauStep_frames {q q' : Ctl Θ X} (h : tauStep q = some q') : framesOf q'.kont = framesOf q.kont ∧
    ∀ n, below n q.kont ≠ none → below n q'.kont = below n q.kont := by
  obtain ⟨-, ⟨d, p, -, rfl⟩ | ⟨env', pay', cur', k', ht, rfl⟩⟩ := tauStep_iff.1 h
  · exact ⟨rfl, fun _ _ => rfl⟩
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    show framesOf k' = framesOf k ∧ ∀ n, below n k ≠ none → below n k' = below n k
    replace ht : tauCur env pay cur k = some (env', pay', cur', k') := ht
    unfold tauCur at ht
    split at ht
    all_goals first
      | (cases ht; done)
      | (cases ht; exact ⟨rfl, fun _ _ => rfl⟩)
      | (obtain ⟨_, -, ht⟩ := Option.map_eq_some_iff.1 ht; cases ht; exact ⟨rfl, fun _ _ => rfl⟩)
      | (split at ht <;> cases ht <;> exact ⟨rfl, fun _ _ => rfl⟩)
      | (obtain ⟨_, -, ht⟩ := Option.bind_eq_some_iff.1 ht
         obtain ⟨k₁, hk, ht⟩ := Option.map_eq_some_iff.1 ht
         cases ht; exact onLexical_frames hk)

/-- The control is at the end of the code of an open invocation, whose delivery or O7 is the next request (B4.6.1), or at the end of the entry function of a created context, whose C7 is the next
request (B7.11). -/
def Ctl.Ending (q : Ctl Θ X) : Prop := (∃ I k, q.kont = .frame I :: k) ∨ q.phase = .body ∧ q.kont = []

theorem ctl_call {P : Program Θ X} {q : Ctl Θ X} {c : Call} {t : Func Θ X × Entering} {S : SC} {ps : List Nat}
    {s : UnitShape} {o : Obs} (hu : q.phase.User) (hc : q.cur = .run (.call c)) (ht : P.entering q.env c = some t) :
    resumeDone P q (result S (.enter ps s : Demand Θ) o).1 (result S (.enter ps s : Demand Θ) o).2 =
      q.call c t S.nF S.A.length S.P.length := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hc ht; subst hc
  cases ph <;> first | exact hu.elim | simp [resumeDone, result, ht]

theorem ctl_back {P : Program Θ X} {q : Ctl Θ X} {I : Invocation} {k : List (Kont Θ X)} {e : Edge} {res : Option LVal}
    (hu : q.phase.User) (hc : q.cur = .run .skip) (hk : q.kont = .frame I :: k) : resumeDone P q e res = q.back I k := by
  obtain ⟨ph, env, pay, cur, k', nx⟩ := q
  simp only at hc hk; subst hc; subst hk
  cases ph <;> first | exact hu.elim | rfl

/-- After a launch the creator goes on with the identity of the new context (B7.3). -/
theorem ctl_launch {P : Program Θ X} {q : Ctl Θ X} {c : Call} {x : Option Nat} {e : Edge} {res : Option LVal} (hu : q.phase.User) (hc : q.cur = .run (.launch c x)) :
    resumeDone P q e res = { q with env := bind q.env x res, cur := .run .skip } := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hc; subst hc
  cases ph <;> first | exact hu.elim | rfl

/-- The C7 of a context leaves nothing to its control (B7.11): it is removed. -/
theorem ctl_finish {P : Program Θ X} {q : Ctl Θ X} {e : Edge} {res : Option LVal} (hp : q.phase = .body) (hc : q.cur = .run .skip) (hk : q.kont = []) :
    resumeDone P q e res = q := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hp hc hk; subst hp; subst hc; subst hk; rfl

/-- The two steps of the end of an invocation (B4.6.1, steps 3 and 4): its request is the O4 of the delivery, after which only
the O7 remains; or it is the O7, after which the caller resumes. -/
theorem back_cases (q : Ctl Θ X) (I : Invocation) (k : List (Kont Θ X)) :
    (∃ t, I.due = some t ∧ I.sent = false ∧ I.request = (.transfer t.a t.p t.r t.d : Demand Θ) ∧
      q.back I k = { q with kont := .frame { I with sent := true } :: k }) ∨
    ((I.due = none ∨ I.sent = true) ∧ I.request = (.exit : Demand Θ) ∧
      q.back I k = { q with env := I.env, pay := I.pay, kont := k }) := by
  obtain ⟨f, s, g, cd, env, pay, due, sent⟩ := I
  cases due with
  | none => exact .inr ⟨.inl rfl, rfl, rfl⟩
  | some t => cases sent with
    | false => exact .inl ⟨t, rfl, rfl, rfl, rfl⟩
    | true => exact .inr ⟨.inr rfl, rfl, rfl⟩

/-- No operation head requests the O6 or the O7 of a call (B4.4.2, B4.6.1). -/
theorem head_not_call {hd : Head Θ X} {env : Env} {d : Demand Θ} (hreq : hd.request env = some (.core d)) :
    (∀ ps s, d ≠ .enter ps s) ∧ d ≠ .exit := by
  cases hd with
  | fin e => obtain ⟨d', hd, hr⟩ := Option.map_eq_some_iff.1 hreq
             cases hr; cases e <;> obtain ⟨t, -, hd⟩ := Option.map_eq_some_iff.1 hd <;> cases hd <;> simp
  | _ =>
    simp only [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at hreq
    first
      | (cases hreq; simp; done)
      | (obtain ⟨_, _, hreq⟩ := hreq; first
          | (cases hreq; done)
          | (cases hreq; simp; done)
          | (obtain ⟨_, _, hreq⟩ := hreq; first
              | (cases hreq; simp; done)
              | (obtain ⟨_, _, hreq⟩ := hreq; cases hreq; simp; done)))

/-- After an operation of a user control, other than the epilogue of the entry, the open invocations change exactly at the O6
of a call, which opens the invocation of the new frame, and at an O7, which closes the current one (B2.9.1, B4.6.1). -/
theorem resume_frames {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) :
    (∀ d, r = .core d → ∀ S o, match d with
      | .enter ps _ => ∃ c t, q.cur = .run (.call c) ∧ P.entering q.env c = some t ∧ ps = t.2.ceded t.1.sig ∧
          resumeDone P q (result S d o).1 (result S d o).2 = q.call c t S.nF S.A.length S.P.length
      | .exit => ∃ I k, q.cur = .run .skip ∧ q.kont = .frame I :: k ∧ (I.due = none ∨ I.sent = true) ∧
          resumeDone P q (result S d o).1 (result S d o).2 = { q with env := I.env, pay := I.pay, kont := k }
      | _ => (resumeDone P q (result S d o).1 (result S d o).2).calls = q.calls) ∧
    (∀ x args, r = .ext x args → (∀ w, (resume P q w).calls = q.calls) ∧ (resumeFail q).calls = q.calls) := by
  have op : ∀ {hd x alt fail}, q.cur = .run (.op hd x alt fail) → (∀ e res, (resumeDone P q e res).calls = q.calls) ∧
      (∀ w, (resume P q w).calls = q.calls) ∧ (resumeFail q).calls = q.calls := by
    intro hd x alt fail hc
    have h₁ : ∀ e res, (resumeDone P q e res).calls = q.calls := fun e res => by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc; subst hc
      cases ph <;> first | exact hu.elim | rfl
    refine ⟨h₁, fun w => ?_, by unfold resumeFail; rw [hc]; rfl⟩
    cases w with
    | done e res => exact h₁ e res
    | more r => show (resumeMore q r).calls = _; unfold resumeMore; rw [hc]; cases r <;> rfl
  rcases request_user hu hr with ⟨hd, x, alt, fail, hc, hreq⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨A, p, u, d, hc, hau, hreq, rfl⟩ |
    ⟨w, A, e, t, d, hc, hreq, rfl⟩ | ⟨w, A, u, hc, hau, rfl⟩ | ⟨c, t, hc, ht, rfl⟩ | ⟨I, k, hc, hk, rfl⟩ | ⟨c, x, t, hc, ht, rfl⟩ | ⟨hp, hc, hk, rfl⟩
  rotate_right 2
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    cases hd'
    show Ctl.calls (resumeDone P q _ _) = _
    rw [ctl_launch hu hc]; rfl
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    cases hd'
    show Ctl.calls (resumeDone P q _ _) = _
    rw [ctl_finish hp hc hk]
  · refine ⟨fun d hd' S o => ?_, fun _ _ _ => (op hc).2⟩
    subst hd'
    have hn := head_not_call hreq
    cases d with
    | enter ps s => exact absurd rfl (hn.1 ps s)
    | exit => exact absurd rfl hn.2
    | _ => exact (op hc).1 _ _
  · exact absurd ⟨h₁, h₂, h₃⟩ hx
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    cases hd'
    obtain ⟨pr, ow, rfl, hcr⟩ := A.created_eq (S := S) (o := o) hau hreq
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc hcr; subst hc
    show Ctl.calls (resumeDone P _ _ _) = _
    cases ph <;> first | exact hu.elim | (simp only [resumeDone, hcr]; rfl)
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    cases hd'
    have : ∀ e res, (resumeDone P q e res).calls = q.calls := fun e' res => by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc; subst hc
      cases ph <;> first | exact hu.elim | rfl
    cases e <;> obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hreq <;> exact this _ _
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    cases hd'
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc; subst hc
    show Ctl.calls (resumeDone P _ _ _) = _
    cases ph <;> first | exact hu.elim | rfl
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    cases hd'
    exact ⟨c, t, hc, ht, rfl, ctl_call hu hc ht⟩
  · refine ⟨fun d' hd' S o => ?_, fun _ _ h => by cases h⟩
    have hd' : I.request = d' := by injection hd'
    rcases back_cases q I k with ⟨t, h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃⟩
    · rw [h₃] at hd'; subst hd'
      show Ctl.calls (resumeDone P q _ _) = _
      rw [ctl_back hu hc hk, h₄]
      show (framesOf (.frame { I with sent := true } :: k)).map (·.frame) = (framesOf q.kont).map (·.frame)
      rw [hk]; rfl
    · rw [h₂] at hd'; subst hd'
      exact ⟨I, k, hc, hk, h₁, by rw [ctl_back hu hc hk, h₃]⟩

/-- An operation keeps the suspended continuations of each activation that has an open call, until the O7 of this call, which
resumes them (B4.6.1, step 5). -/
theorem resume_below {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    {n : Nat} {k : List (Kont Θ X)} (hk : below n q.kont = some k) (S : SC) (o : Obs) :
    (∀ d, r = .core d → let q' := resumeDone P q (result S d o).1 (result S d o).2
      below n q'.kont = some k ∨ ((framesOf k).length = n ∧ q'.cur = .run .skip ∧ q'.kont = k)) ∧
    ((∀ w, below n (resume P q w).kont = some k) ∨ ∃ d, r = .core d) := by
  have op : ∀ {hd x alt fail}, q.cur = .run (.op hd x alt fail) → ∀ w, (resume P q w).kont = q.kont := by
    intro hd x alt fail hc w
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc; subst hc
    cases w with
    | done e res => cases ph <;> first | exact hu.elim | rfl
    | more r => cases r <;> rfl
  rcases request_user hu hr with ⟨hd, x, alt, fail, hc, hreq⟩ | ⟨-, -, h₃, -⟩ | ⟨A, p, u, d, hc, hau, hreq, rfl⟩ |
    ⟨w, A, e, t, d, hc, hreq, rfl⟩ | ⟨w, A, u, hc, hau, rfl⟩ | ⟨c, t, hc, ht, rfl⟩ | ⟨I, k', hc, hk', rfl⟩ | ⟨c, x, t, hc, ht, rfl⟩ | ⟨hp, hc, hk', rfl⟩
  rotate_right 2
  · refine ⟨fun d' _ => .inl ?_, .inr ⟨_, rfl⟩⟩
    show below n (resumeDone P q _ _).kont = _
    rw [ctl_launch hu hc]; exact hk
  · rw [hk'] at hk; cases hk
  · refine ⟨fun d _ => .inl ?_, .inl fun w => by rw [op hc w]; exact hk⟩
    show below n (resume P q (.done _ _)).kont = _
    rw [op hc]; exact hk
  · rw [h₃] at hk; cases hk
  · refine ⟨fun d' hd' => .inl ?_, .inr ⟨_, rfl⟩⟩
    cases hd'
    obtain ⟨pr, ow, rfl, hcr⟩ := A.created_eq (S := S) (o := o) hau hreq
    obtain ⟨ph, env, pay, cur, k', nx⟩ := q
    simp only at hc hcr; subst hc
    show below n (resumeDone P _ _ _).kont = _
    cases ph <;> first | exact hu.elim | (simp only [resumeDone, hcr]; exact hk)
  · refine ⟨fun d' _ => .inl ?_, .inr ⟨_, rfl⟩⟩
    obtain ⟨ph, env, pay, cur, k', nx⟩ := q
    simp only at hc; subst hc
    cases ph <;> first | exact hu.elim | exact hk
  · refine ⟨fun d' _ => .inl ?_, .inr ⟨_, rfl⟩⟩
    obtain ⟨ph, env, pay, cur, k', nx⟩ := q
    simp only at hc; subst hc
    cases ph <;> first | exact hu.elim | exact hk
  · refine ⟨fun d' hd' => .inl ?_, .inr ⟨_, rfl⟩⟩
    cases hd'
    show below n (resumeDone P q _ _).kont = _
    rw [ctl_call hu hc ht]
    show (if (framesOf q.kont).length = n then some q.kont else below n q.kont) = _
    split
    · rename_i h; rw [below_none.2 (Nat.le_of_eq h)] at hk; cases hk
    · exact hk
  · refine ⟨fun d' _ => ?_, .inr ⟨_, rfl⟩⟩
    show below n (resumeDone P q _ _).kont = _ ∨ (_ ∧ (resumeDone P q _ _).cur = _ ∧ (resumeDone P q _ _).kont = _)
    rw [ctl_back hu hc hk']
    rw [hk'] at hk
    rcases back_cases q I k' with ⟨t, -, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact .inl hk
    · have hk : (if (framesOf k').length = n then some k' else below n k') = some k := hk
      split at hk
      · cases hk; exact .inr ⟨by assumption, hc, rfl⟩
      · exact .inl hk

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
state. Nothing is said on the choice of the context, of the observation or on progress, nor on the choice between the O6 of a
call and the exhaustion of the stack (B5.7.1): it is that of the element `a`. -/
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
    generalize hn : (P.brings q σ.st.S out).map Prod.fst = new at h₂
    cases h₂ with
    | @op _ q' _ _ out' hq' hr' _ hout' =>
      rw [hq] at hq'; cases hq'
      have : out = out' := by
        cases r with
        | core d => exact outRel_core_det hout hout'
        | ext x args => rw [brings_ext hr, brings_ext hr] at hn; exact hE.1 c x args σ.st o out out' hout hout' hl hn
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
  | exhausted => cases h₂; rfl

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
  | @op _ q _ _ out _ hreq _ hout =>
    obtain ⟨res, ⟨-, -, hk, hv, hl, -⟩, -, -, hf, -⟩ := hout
    have hst : r.Stays := by rcases hr with ⟨τ, v, rfl⟩ | ⟨f, args, rfl⟩ <;> trivial
    refine ⟨?_, fun d hd => next_other hd (by simp [brings_core hreq hst hf])⟩
    replace hl : out.st.L = σ.st.L := by rcases hr with ⟨τ, v, rfl⟩ | ⟨f, args, rfl⟩ <;> exact hl
    show out.st = σ.st
    have hS : out.st.S = σ.st.S := by
      rcases hr with ⟨τ, v, rfl⟩ | ⟨f, args, rfl⟩ <;> exact Outcome3.ok.inj hk
    have hV : out.st.V = σ.st.V := by
      rcases hr with ⟨τ, v, rfl⟩ | ⟨f, args, rfl⟩ <;> exact hv
    have : out.st = ⟨out.st.S, out.st.V, out.st.L⟩ := rfl
    rw [this, hS, hV, hl]

/-- **An installed control concerns an identity that no context has yet** (`IF-04`; S2 C4.2): by the law owed by an extension, and for a launch because it is the next identity. -/
theorem brings_fresh {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {q q' : Ctl Θ X} {r : Req Θ X} (hr : request P q = some r) {c : Nat} {st : Shared} {o : Obs} {out : Out Θ X}
    (hout : OutRel E c r st o out) {e : Nat} (h : P.brings q st.S out = some (e, q')) : lifeOf st.S e = none := by
  cases r with
  | ext x args => rw [brings_ext hr] at h; exact hE.fresh _ _ _ _ _ _ _ _ hout h
  | core d =>
    obtain ⟨-, -, -, -, hf, -⟩ := hout
    unfold Program.brings at h
    rw [hf] at h
    rcases born_cases hr st.S with ⟨h', -⟩ | ⟨_, _, t, -, -, -, -, h'⟩
    · rw [h'] at h; cases h
    · rw [h'] at h
      cases h
      unfold lifeOf; rw [List.getElem?_eq_none (Nat.le_refl _)]; rfl

/-- The C7 of a context is requested by its control at the end of its entry function only (B7.11). -/
theorem finish_end {P : Program Θ X} {q : Ctl Θ X} (hr : request P q = some (.core .finish)) : q.phase = .body ∧ q.cur = .run .skip ∧ q.kont = [] := by
  by_cases hu : q.phase.User
  · rcases request_user hu hr with ⟨hd, _, _, _, _, h⟩ | ⟨-, -, -, h⟩ | ⟨A, _, _, _, _, hau, h, h'⟩ | ⟨_, _, e, _, _, _, h, h'⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨I, k, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨h₁, h₂, h₃, -⟩
    · cases hd with
      | fin e =>
        obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        cases e <;> obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 hd <;> cases h
      | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    · unfold Program.epilogue at h; split at h <;> cases h
    · cases h'; simp [UnitDecl.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    · cases h'; cases e <;> obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h <;> cases h
    · cases h
    · cases h
    · rcases back_cases (Θ := Θ) q I k with ⟨t, -, -, h', -⟩ | ⟨-, h', -⟩ <;> rw [h'] at h <;> cases h
    · cases h
    · exact ⟨h₁, h₂, h₃⟩
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | prep n => simp only [request] at hr; split at hr <;> cases hr
    | returned | completed => cases hr
    | delivered => cases cur with
      | run p => cases p <;> cases k <;> cases hr
      | _ => cases hr
    | entry | body => exact absurd trivial hu

/-- The control of the acting context after an operation (B1.1.3): it resumes, or it is removed by the end of its context. What a launch or an extension installs has another identity. -/
theorem next_self {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {σ : Config (Ctl Θ X)} (hσ : ControlLive σ) {c : Nat} {q : Ctl Θ X} (hq : σ.Q c = some q) {r : Req Θ X} (hr : request P q = some r)
    {o : Obs} {out : Out Θ X} (hout : OutRel E c r σ.st o out) {st : Shared} :
    (σ.next c ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ st).Q c = if out.retire then none else some (resume P q out.w) := by
  unfold Config.next CtlChange.apply
  cases hf : P.brings q σ.st.S out with
  | none => simp
  | some eq =>
    obtain ⟨e, q'⟩ := eq
    have : e ≠ c := by
      rintro rfl
      exact not_live_of_ge (Decidable.byContradiction fun hlt => lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) (brings_fresh hE hr hout hf)) ((hσ e).1 (by simp [hq]))
    simp [Ne.symm this]

/-- The transition performs the creation of a launch (B7.3, B7.5). -/
def Act.Launches : Act Θ X → Prop
  | .op _ (.core (.launch _ _ _)) _ _ _ => True
  | _ => False

/-- `next_self` for a represented request, without premise on the configuration: the creator of a context is live, so it is not the new one (S2 C4.1–2). -/
theorem next_core {P : Program Θ X} {E : Ext Θ X} {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {d : Demand Θ} (hr : request P q = some (.core d)) {o : Obs} {out : Out Θ X}
    (hout : OutRel E c (.core d) σ.st o out) {st : Shared} : (σ.next c ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ st).Q c =
      if d.retires then none else some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2) := by
  obtain ⟨res, hs, hw, -, hf, hrt⟩ := hout
  have hres := hs.2.2.2.2.2
  rw [hrt, hw, hres]
  unfold Config.next CtlChange.apply
  cases hb : P.brings q σ.st.S out with
  | none => simp [resume]
  | some eq =>
    obtain ⟨e, q'⟩ := eq
    have : e ≠ c := by
      unfold Program.brings at hb
      rw [hf] at hb
      rcases born_cases hr σ.st.S with ⟨h, -⟩ | ⟨_, _, t, -, -, -, h, h'⟩
      · rw [h] at hb; cases hb
      · rw [h'] at hb; cases hb; cases h
        have hp := (kout_ok hs.1 hs.2.2.1).1
        have hl : σ.st.S.stk c ≠ [] := by
          revert hp
          show LaunchPre _ _ _ _ _ _ → _
          cases boards σ.st.S (t.1.moves t.2) with
          | nil => exact SpawnPre.creatorLive
          | cons => exact SpawnValPre.creatorLive
        rintro rfl
        unfold SC.stk at hl
        rw [List.getElem?_eq_none (Nat.le_refl _)] at hl; exact hl rfl
    simp [Ne.symm this, resume]

/-- **The other controls after an operation** (B1.1.3; B7.5): each one is as before, or it is the one that this launch installs for the new context. -/
theorem next_others {P : Program Θ X} {E : Ext Θ X} {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {dm : Demand Θ} (hr : request P q = some (.core dm)) {o : Obs} {out : Out Θ X}
    (hout : OutRel E c (.core dm) σ.st o out) {st : Shared} {self : Option (Ctl Θ X)} {d : Nat} (hd : d ≠ c) :
    (σ.next c ⟨self, P.brings q σ.st.S out⟩ st).Q d = σ.Q d ∨ ∃ cl x t, q.phase.User ∧ q.cur = .run (.launch cl x) ∧ P.launching q.env cl = some t ∧ dm = t.1.departs t.2 ∧ d = σ.st.S.C.length ∧
      (σ.next c ⟨self, P.brings q σ.st.S out⟩ st).Q d = some (t.1.launched σ.st.S.A.length σ.st.S.P.length t.2) := by
  obtain ⟨res, -, -, -, hf, -⟩ := hout
  have hb : P.brings q σ.st.S out = P.born q σ.st.S := by unfold Program.brings; rw [hf]; rfl
  rw [hb]
  rcases born_cases hr σ.st.S with ⟨h, -⟩ | ⟨cl, x, t, hu, hc, ht, h, h'⟩
  · rw [h]; exact .inl (setAt_ne _ _ hd)
  · rw [h']
    by_cases he : d = σ.st.S.C.length
    · cases h
      refine .inr ⟨cl, x, t, hu, hc, ht, rfl, he, ?_⟩
      simp [Config.next, CtlChange.apply, he, setAt]
    · refine .inl ?_
      simp only [Config.next, CtlChange.apply]
      rw [setAt_ne _ _ he, setAt_ne _ _ hd]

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
    | @op _ q _ _ out _ hreq _ hout =>
      refine fun d hd hlive => next_other hd fun e q' hf he => ?_
      subst he
      have := brings_fresh hE hreq hout hf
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
  | @op d q r o out _ hr _ hout =>
    refine next_other (Ne.symm hc) fun e q' hf he => ?_
    subst he
    exact hreg (brings_fresh hE hr hout hf)

theorem live_iff_life {S : SC} {d : Nat} : S.Live d ↔ lifeOf S d = some .live := by
  unfold SC.Live lifeOf
  cases S.C[d]? <;> simp [OptP]

/-- A creation adds one context, live, whose only frame is the fresh one (S2 C4, C5). -/
theorem launchEff_C (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    (launchEff S c ps ls vs).C = S.C ++ [⟨[S.nF], .live, (S.stk c).head?⟩] := by
  cases vs with
  | nil => rfl
  | cons v vs => show (spawnValEff S c ps ls (v :: vs)).C = _; simp only [spawnValEff, yieldEff]; rw [transfersEff_C]; rfl

/-- The represented operations other than a launch and the end of a context create and end no context (B1.4, B1.6; B7.5, B7.11). -/
theorem succ_live {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hr : r.Stays)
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
  | enter ps s => exact viaOp (op := .enter ps (s.at st.S.P.length)) hk
  | bootExit | exit => exact viaOp (op := .exit) hk
  | cas a p sc fl q e n =>
    cases o with
    | cas v b => cases b <;> exact same (by rw [hS]; rfl)
    | _ => exact hsh.elim
  | launch | finish => exact hr.elim
  | mutex op =>
    refine same ?_
    rw [hS]
    cases op with
    | acquire m s => simp only [effS]; split <;> rfl
    | _ => rfl
  | _ => exact same (by rw [hS]; rfl)

/-- **The contexts that are live after a represented operation** (B1.1.3; S2 C4, C5, C7): the one that a launch creates, the acting one unless the request ends it, and the others live before. -/
theorem succ_control {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (h : Succ c r st o w st') (hc : st.S.Live c) (d : Nat) :
    st'.S.Live d ↔ ((∃ ps s vs, r = .launch ps s vs) ∧ d = st.S.C.length) ∨ if d = c then r.retires = false else st.S.Live d := by
  by_cases hr : r.Stays
  · rw [succ_live hr h d, hr.retires]
    have : ¬ ∃ ps s vs, r = .launch ps s vs := by rintro ⟨_, _, _, rfl⟩; exact hr
    simp only [this, false_and, false_or]
    split
    · rename_i e; subst e; simp [hc]
    · exact Iff.rfl
  obtain ⟨-, -, -, hS⟩ := kout_ok h.1 h.2.2.1
  cases r with
  | launch ps s vs =>
    have hC : st'.S.C = st.S.C ++ [⟨[st.S.nF], .live, (st.S.stk c).head?⟩] := by rw [hS]; exact launchEff_C _ _ _ _ _
    have key : st'.S.Live d ↔ d = st.S.C.length ∨ st.S.Live d := by
      unfold SC.Live
      rw [hC]
      rcases Nat.lt_trichotomy d st.S.C.length with hd | hd | hd
      · rw [List.getElem?_append_left hd]
        exact ⟨.inr, fun h => h.resolve_left (Nat.ne_of_lt hd)⟩
      · subst hd; simp [OptP]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
        exact ⟨.inr, fun h => h.resolve_left (Nat.ne_of_gt hd)⟩
    rw [key]
    refine or_congr (by simp) ?_
    split
    · rename_i e; subst e; simp [hc, Demand.retires]
    · exact Iff.rfl
  | finish =>
    have hS : st'.S = termEffC st.S c := hS
    simp only [reduceCtorEq, exists_false, false_and, false_or, Demand.retires]
    rw [hS]
    split
    · rename_i e; subst e
      exact ⟨fun h => absurd h termEffC_not_live, nofun⟩
    · rename_i hne
      unfold SC.Live
      rw [termEffC_C_get]
      cases st.S.C[d]? with
      | none => exact Iff.rfl
      | some x =>
        simp only [Option.map_some, Ne.symm hne, ite_false, OptP]
        split <;> exact Iff.rfl
  | _ => exact absurd trivial hr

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
  | @op c q r o out hq hreq _ hout =>
    -- what is live after the transition, by the installed control and by the removal of the acting one
    have hlive : ∀ d, out.st.S.Live d ↔ ((P.brings q σ.st.S out).map Prod.fst = some d ∨ if d = c then out.retire = false else σ.st.S.Live d) := by
      cases r with
      | core dm =>
        intro d
        obtain ⟨res, hs, -, -, hf, hr⟩ := hout
        rw [succ_control hs ((hσ c).1 (by rw [hq]; nofun)) d, hr]
        refine or_congr_left ?_
        unfold Program.brings; rw [hf]
        rcases born_cases hreq σ.st.S with ⟨h₁, h₂⟩ | ⟨_, _, t, -, -, -, h₁, h₂⟩
        · rw [h₁]
          exact ⟨fun ⟨⟨ps, s, vs, e⟩, _⟩ => absurd (congrArg Req.core e) (h₂ ps s vs), nofun⟩
        · rw [h₂]
          cases h₁
          exact ⟨fun h => congrArg some h.2.symm, fun h => ⟨⟨_, _, _, rfl⟩, (Option.some.inj h).symm⟩⟩
      | ext x args => rw [brings_ext hreq]; exact hE.control _ _ _ _ _ _ hout
    intro d
    rw [show (σ.next c _ out.st).st.S = out.st.S from rfl, hlive d]
    unfold Config.next CtlChange.apply
    cases hf : P.brings q σ.st.S out with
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
