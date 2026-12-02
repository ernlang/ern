/-!
# Control flow: the operation interface and the request classes

Exploratory formalization of the design text of the control flow specification, sections B1.1.5,
B1.2.4, B1.3.4 and B1.3.5. The design text is not normative; the frozen specifications prevail.

* `OpInterface` (B1.1.5): what the control layer reads of the operations it composes: states,
  requests, the observations supplied to a step, the successful step, and the classes `fail`,
  `reject` and "legal and not enabled" of a request (B1.2.4). The structural requests, which the
  control constructs issue themselves, are designated by `kind`, `exitReq` and `finishReq`.
* `OpInterface.Regular`: three further conditions on an interface, kept apart from it. Only the
  statements that need them take them as a hypothesis.
* `RealParams` (B1.3.5): the realization-failure parameters, and the four classes of a pending
  request in the control layer.

Nothing here mentions a machine: the reference instance is in `Ern.ControlFlow.Reference`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

/-- Exactly one of four propositions holds (B1.2.4: exhaustive and disjoint classes). -/
def ExactlyOne4 (a b c d : Prop) : Prop :=
  (a ∧ ¬ b ∧ ¬ c ∧ ¬ d) ∨ (¬ a ∧ b ∧ ¬ c ∧ ¬ d) ∨ (¬ a ∧ ¬ b ∧ c ∧ ¬ d) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ d)

/-- The role of a request for the control layer (B1.1.3, B1.2.3): an ordinary request, or one of
the structural requests that only a control construct issues: frame entry, frame exit, context
creation, context end. -/
inductive ReqKind where
  | plain
  | enter
  | exit
  | create
  | finish
deriving DecidableEq, Repr

/-- The operation interface (B1.1.5): the control constructs are defined over it, independently of
the representation of the operations.

* `step r c o st st'`: the request `r` of context `c`, with the observation `o` supplied to the
  step, succeeds from `st` to `st'`.
* `fail`, `reject`, `notEnabled`: the three other classes of a request (B1.2.4, B1.3.1, B1.3.4);
  none has a successor state.
* `kind`, `exitReq`, `finishReq`: the structural requests (B1.2.3). `newCtx st` is the identity
  the interface gives to a context created from `st`.
* `obsVal`: the resource-free value of an observation (B1.1.4), which a construct may bind.
* `classes`: for each request, context, observation and state, exactly one class applies
  (B1.2.4). -/
structure OpInterface where
  State : Type
  Req : Type
  Obs : Req → Type
  step : (r : Req) → Nat → Obs r → State → State → Prop
  fail : (r : Req) → Nat → Obs r → State → Prop
  reject : (r : Req) → Nat → Obs r → State → Prop
  notEnabled : (r : Req) → Nat → Obs r → State → Prop
  kind : Req → ReqKind
  exitReq : Req
  finishReq : Req
  newCtx : State → Nat
  obsVal : (r : Req) → Obs r → Nat
  classes : ∀ r c o st, ExactlyOne4 (∃ st', step r c o st st') (fail r c o st) (reject r c o st)
    (notEnabled r c o st)
  exit_kind : kind exitReq = .exit
  finish_kind : kind finishReq = .finish

/-- Conditions on an interface that B1.1.5 does not state and that the statements on the status of
a context need (B1.2.5, B1.3.9):

* every request has an observation to be supplied;
* enabledness is determined by the state, not by the observation (B1.1.7);
* frame exit and context end have no `fail` class (B1.3.4): no control construct has a failure
  handling for them. -/
structure OpInterface.Regular (I : OpInterface) : Prop where
  obsInhabited : ∀ r, Nonempty (I.Obs r)
  notEnabled_obs : ∀ r c o o' st, I.notEnabled r c o st → I.notEnabled r c o' st
  exit_noFail : ∀ c o st, ¬ I.fail I.exitReq c o st
  finish_noFail : ∀ c o st, ¬ I.fail I.finishReq c o st

/-- The realization-failure parameters (B1.3.5), distinct from the interface: the requests whose
realization may fail, which are frame entries and context creations only, and the availability of
the realization, a parameter of the execution context. -/
structure RealParams (I : OpInterface) where
  fallible : I.Req → Prop
  avail : I.Req → Nat → I.State → Prop
  fallible_kind : ∀ r, fallible r → I.kind r = .enter ∨ I.kind r = .create

namespace RealParams

variable {I : OpInterface} (P : RealParams I)

/-- Class `ok` of a pending request in the control layer (B1.3.5): a successful step exists, and
the request is not realization-fallible or its realization is available. -/
def Ok (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) : Prop :=
  (∃ st', I.step r c o st st') ∧ (¬ P.fallible r ∨ P.avail r c st)

/-- Class `fail` of a pending request in the control layer (B1.3.4, B1.3.5): the `fail` of the
interface, or a successful step exists and the realization of a fallible request is
unavailable. -/
def Fail (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) : Prop :=
  I.fail r c o st ∨ ((∃ st', I.step r c o st st') ∧ P.fallible r ∧ ¬ P.avail r c st)

/-- B1.2.4, B1.3.5: the four classes of a pending request in the control layer, `ok`, `fail`,
`reject` and "legal and not enabled", form a partition, when the two realization parameters are
decidable. Fragment: every interface, every request, context, observation and state. -/
theorem classes [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)]
    (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) :
    ExactlyOne4 (P.Ok r c o st) (P.Fail r c o st) (I.reject r c o st) (I.notEnabled r c o st) := by
  rcases I.classes r c o st with ⟨hs, hf, hr, hn⟩ | ⟨hs, hf, hr, hn⟩ | ⟨hs, hf, hr, hn⟩ |
    ⟨hs, hf, hr, hn⟩
  · by_cases hfa : P.fallible r
    · by_cases hav : P.avail r c st
      · exact .inl ⟨⟨hs, .inr hav⟩, fun h => h.elim hf fun h => h.2.2 hav, hr, hn⟩
      · exact .inr (.inl ⟨fun h => h.2.elim (fun h => h hfa) hav, .inr ⟨hs, hfa, hav⟩, hr, hn⟩)
    · exact .inl ⟨⟨hs, .inl hfa⟩, fun h => h.elim hf fun h => hfa h.2.1, hr, hn⟩
  · exact .inr (.inl ⟨fun h => hs h.1, .inl hf, hr, hn⟩)
  · exact .inr (.inr (.inl ⟨fun h => hs h.1, fun h => h.elim hf fun h => hs h.1, hr, hn⟩))
  · exact .inr (.inr (.inr ⟨fun h => hs h.1, fun h => h.elim hf fun h => hs h.1, hr, hn⟩))

/-- B1.3.5; Spec 1 §58: a request of class `reject` in the interface is neither `ok` nor `fail` in
the control layer, whatever the realization parameters. Fragment: every interface. -/
theorem reject_not_ok_fail {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State}
    (h : I.reject r c o st) : ¬ P.Ok r c o st ∧ ¬ P.Fail r c o st := by
  rcases I.classes r c o st with ⟨_, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨hs, hf, _, _⟩ | ⟨_, _, hr, _⟩
  · exact absurd h hr
  · exact absurd h hr
  · exact ⟨fun h => hs h.1, fun h => h.elim hf fun h => hs h.1⟩
  · exact absurd h hr

/-- B1.3.1, B1.3.5: a legal request that is not enabled is neither `ok` nor `fail` in the control
layer, whatever the realization parameters, which it does not consult. Fragment: every
interface. -/
theorem notEnabled_not_ok_fail {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State}
    (h : I.notEnabled r c o st) : ¬ P.Ok r c o st ∧ ¬ P.Fail r c o st := by
  rcases I.classes r c o st with ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ | ⟨hs, hf, _, _⟩
  · exact absurd h hn
  · exact absurd h hn
  · exact absurd h hn
  · exact ⟨fun h => hs h.1, fun h => h.elim hf fun h => hs h.1⟩

/-- B1.3.5: the classes `ok` and `fail` of the control layer exclude each other, without any
decidability. Fragment: every interface. -/
theorem ok_not_fail {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State}
    (h : P.Ok r c o st) : ¬ P.Fail r c o st := by
  rcases I.classes r c o st with ⟨_, hf, _, _⟩ | ⟨hs, _, _, _⟩ | ⟨hs, _, _, _⟩ | ⟨hs, _, _, _⟩
  · exact fun hf' => hf'.elim hf fun h' => h.2.elim (fun hn => hn h'.2.1) h'.2.2
  · exact absurd h.1 hs
  · exact absurd h.1 hs
  · exact absurd h.1 hs

/-- B1.3.4, B1.3.5: a request of class `fail` in the control layer is of class `fail` in the
interface or is realization-fallible, hence a frame entry or a context creation. Fragment: every
interface. -/
theorem fail_origin {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State} (h : P.Fail r c o st) :
    I.fail r c o st ∨ (P.fallible r ∧ (I.kind r = .enter ∨ I.kind r = .create)) :=
  h.elim .inl fun h => .inr ⟨h.2.1, P.fallible_kind r h.2.1⟩

end RealParams

end Ern.ControlFlow
