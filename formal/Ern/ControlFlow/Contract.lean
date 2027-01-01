import Ern.ControlFlow.Destination
import Ern.ControlFlow.Channel

/-!
# Public contracts of functions (B4.2, DS-B4-1; B4.3)

* `Rec.of`, `Past`: the actual operations of an activation, from its O6 on, those of its nested calls included;
* `Paced`: the actual states between two operations of an activation, which the steps of the others separate;
* `Halt`, `Reply`: the stops of the fragment, apart from the outcomes that give the control back. A rejection is none of them, and a cut of an execution is
  neither (B1.2, B4.4.3);
* `Eligibility`: what an interface declares on transferability, shareability, waiting and completion (B4.3, last row; OB-C07);
* `Entering.bindings`, `Admits`: the roles of the yielded authorities and the public condition of the O6, without the private frame;
* `Pact`: the contract of a function: its public signature, its logical parameters, a precondition on the state before the O6, a relation on every prefix, a
  classification of the stops, and a relation on the state after the O7, indexed by the outcome;
* `Dependence`, `Allowance`: what a contract declares of the dependences that each outcome can leave (`Pact.bound`), and none if it declares nothing;
* `TaskUse`, `Task`, `Crew`: the contract of a function that a launch starts, and what the tasks of a history can leave or stop, which their launcher declares;
* `Table`: the contracts that the judgment of a program reads, with the interference that it allows.

| B4.3, public information | Component |
|---|---|
| shapes, modes, initialization, copying and consumption | `Pact.sig`; the initialization in `Pact.pre` |
| `parameterResourceRelations` | `Pact.pre`, on the yielded designations and the whole state before the O6 |
| global, implicit and administrative requirements | `Sig.implicit`; `Pact.pre` |
| prefix effects | `Pact.during`, on every prefix, those that never return included |
| outcome relations | `Pact.post`, for each `Reply`; the substitution of the roles is that of the logical parameters; `Pact.bound`, for what can survive it |
| eligibility, waiting, completion | `Pact.eligible`, declared; `Eligibility.Checked`, on the signature alone |

Nothing in a contract names a private place or the body of its function.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable (Θ : Contracts) (X : Type)

/-- The operations of an activation, in order (B4.3, "prefix effects"): each with the state before and after it. -/
abbrev Past := List (Rec Θ X)

variable {Θ X}

/-- The identity of the context that a request creates (B7.3, B7.5; S2 C4, C5): the first new one for a launch, none otherwise. -/
def Demand.fresh (S : SC) : Demand Θ → Option Nat
  | .launch _ _ _ => some S.C.length
  | _ => none

/-- The context that a represented transition records as created is that of its request. -/
theorem brings_recorded {P : Program Θ X} {q : Ctl Θ X} {d : Demand Θ} (hr : request P q = some (.core d)) {S : SC} {out : Out Θ X} (hf : out.fresh = none) :
    (P.brings q S out).map Prod.fst = d.fresh S := by
  unfold Program.brings; rw [hf]
  rcases born_cases hr S with ⟨h, hn⟩ | ⟨_, _, t, -, -, -, h, h'⟩
  · rw [h]; cases d <;> first | rfl | exact absurd rfl (hn _ _ _)
  · rw [h']; cases h; rfl

/-- The record of the operation `d` of context `c`. -/
def Rec.of (c : Nat) (d : Demand Θ) (o : Obs) (st st' : Shared) : Rec Θ X := ⟨.op c (.core d) o (labels st c d o) (d.fresh st.S), st, st'⟩

/-- The represented operation is one of the context `c`. -/
def Rec.ownOp (c : Nat) (r : Rec Θ X) : Bool := match r.act with
  | .op d (.core _) _ _ _ => decide (d = c)
  | _ => false

theorem Rec.of_own {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} : (Rec.of c d o st st' : Rec Θ X).ownOp c = true := by simp [Rec.of, Rec.ownOp]

/-- The record is a successful request between its actual states (B1.2; B4.3). -/
def Rec.Genuine (r : Rec Θ X) : Prop := ∃ (c : Nat) (d : Demand Θ) (o : Obs) (w : Edge × Option LVal), r = Rec.of c d o r.pre r.post ∧ Succ c d r.pre o w r.post

/-- **The states between the operations of an activation** (B4.3, "Prefix effects"; B7.1; B7.14): `Paced R st h s`, from the state `st` the activation has done the operations `h`, each a successful request between its actual states, and the state is now `s`; between two of them the others have made
steps that `R` permits. Nothing is compared to the state of the entry but through these steps. -/
inductive Paced (R : Shared → Shared → Prop) (st : Shared) : Past Θ X → Shared → Prop where
  | start : Paced R st [] st
  | wait {h : Past Θ X} {s s' : Shared} : Paced R st h s → R s s' → Paced R st h s'
  | done {h : Past Θ X} {r : Rec Θ X} : r.Genuine → Paced R st h r.pre → Paced R st (h ++ [r]) r.post

theorem Paced.append {R : Shared → Shared → Prop} {st s s' : Shared} {h h' : Past Θ X} (h₁ : Paced R st h s) (h₂ : Paced R s h' s') : Paced R st (h ++ h') s' := by
  induction h₂ with
  | start => rw [List.append_nil]; exact h₁
  | wait _ hr ih => exact .wait ih hr
  | done hg _ ih => rw [← List.append_assoc]; exact .done hg ih

theorem Paced.mono {R R' : Shared → Shared → Prop} (hR : ∀ s s', R s s' → R' s s') {st s : Shared} {h : Past Θ X} (h₁ : Paced R st h s) : Paced R' st h s := by
  induction h₁ with
  | start => exact .start
  | wait _ hr ih => exact .wait ih (hR _ _ hr)
  | done hg _ ih => exact .done hg ih

/-- One more operation, which has succeeded from the current state. -/
theorem Paced.op {R : Shared → Shared → Prop} {st s s' : Shared} {h : Past Θ X} (hp : Paced R st h s) {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d s o w s') : Paced R st (h ++ [Rec.of c d o s s']) s' :=
  .done (r := Rec.of c d o s s') ⟨c, d, o, w, rfl, hs⟩ hp

/-- The stops of the represented fragment (B1-D01, B4.3): a defined global stop, that of a `trap` that a plan executes, or the exhaustion of the stack before the O6 of a call
(B5.7.1). A contract classifies the first one only: no interface can refuse the second one (`Engaged.Halts`). -/
inductive Halt where
  | trap
  | exhausted
deriving DecidableEq, Repr

/-- The outcomes that give the control back to the caller (B4.3, B4.6.1; B5.1.1): the return of a function without channel, and the success and the error of one that has a channel. A
stop is not an outcome. -/
inductive Reply where
  | returned
  | success
  | failure
deriving DecidableEq, Repr

/-- The outcome of an alternative (B5.1.1). -/
def Alternative.reply : Alternative → Reply
  | .success => .success
  | .failure => .failure

/-- **The outcome that a state gives to the caller of `g`** (B5.1.1–3), for the operands `t`: without a channel, the return; with one, the alternative that the discriminant of the
destination carries. It is a property of the contents, and no operation reads them: a caller that discriminates the result does its own read. A discriminant that carries no alternative
gives no outcome, and in particular no success. -/
def Sig.Gives (g : Sig) (t : Entering) (st : Shared) (i : Reply) : Prop := match g.channel with
  | none => i = .returned
  | some h => ∃ x : Alternative, i = x.reply ∧ ∃ d ∈ t.dest, ∃ s ∈ g.result, ∃ l, s.locate st.S.P d.2 h.disc = some l ∧ ∃ v, st.V l = some v ∧ h.Carries v x

theorem Sig.gives_plain {g : Sig} (h : g.channel = none) {t : Entering} {st : Shared} {i : Reply} : g.Gives t st i ↔ i = .returned := by
  unfold Sig.Gives; rw [h]

/-- A state gives at most one outcome (B5.1.1), if the channel is formed on the shape of the result. -/
theorem Sig.Gives.unique {g : Sig} (hf : ∀ h ∈ g.channel, ∀ s ∈ g.result, h.Formed s) {t : Entering} {st : Shared} {i j : Reply} (hi : g.Gives t st i)
    (hj : g.Gives t st j) : i = j := by
  unfold Sig.Gives at hi hj
  cases hc : g.channel with
  | none => rw [hc] at hi hj; exact hi.trans hj.symm
  | some h =>
    rw [hc] at hi hj
    obtain ⟨x, rfl, d, hd, s, hs, l, hl, v, hv, hx⟩ := hi
    obtain ⟨y, rfl, d', hd', s', hs', l', hl', v', hv', hy⟩ := hj
    cases hd.symm.trans hd'; cases hs.symm.trans hs'; cases hl.symm.trans hl'; cases hv.symm.trans hv'
    rw [Channel.Carries.unique (hf h hc s hs) hx hy]

/-- What an interface declares apart from the legality of the steps (B4.3, last row; OB-C07): for each parameter and for the result, whether its type is transferable and shareable; whether the
function may wait; and whether it promises to complete. A declaration is a claim: neither eligibility nor progress follows from the legality of the steps. -/
structure Eligibility where
  transferable : List Bool := []
  shareable : List Bool := []
  waits : Bool := false
  completes : Bool := false
deriving DecidableEq, Repr

/-- The shapes on which a declared eligibility bears: the parameters in the declared order, then the result. -/
def Sig.shapes (g : Sig) : List UnitShape := g.params.map (·.shape) ++ g.result.toList

/-- The check of a declared eligibility (OB-C07): each declared property is given by the rule `τ` of the types (transferable, shareable) on the declared shape. The rule is
that of Spec 4, and is a parameter here. The check reads the signature and the declaration, and no body; it says nothing of the legality of a step, nor of the waits and of the
completion that are declared. -/
def Eligibility.Checked (τ : UnitShape → Bool × Bool) (g : Sig) (x : Eligibility) : Prop := ∀ i, ∀ s ∈ g.shapes[i]?,
  (x.transferable.getD i false = true → (τ s).1 = true) ∧ (x.shareable.getD i false = true → (τ s).2 = true)

/-! ## What a contract declares of an outcome (B4.7.2; B5.6.4) -/

/-- A dependence (B4.7.2: "Distinguish origins, direct and indirect leaves, holding, ownership, explicit anchors and duties"). -/
inductive Dependence where
  | holds (a : Nat)
  | origin (x : Nat)
  | direct (l : Nat)
  | indirect (l : Nat)
  | owns (q : Nat)
  | anchor (x : Nat)
  | duty (r : Nat)
  | pin (o : Nat)
  | parent (f : Nat)
deriving DecidableEq, Repr

/-- What survives a call and can depend on the resources of the caller: a place, or a context. -/
inductive Survivor where
  | place (q : Nat)
  | context (d : Nat)
deriving DecidableEq, Repr

/-- What a contract declares: for each survivor, the dependences that it can have after the outcome (S1 §79). Several sources are alternatives. -/
abbrev Allowance := Survivor → Dependence → Prop

variable (Θ X) in
/-- The public contract of a function (B4.3; DS-B4-1). The logical parameters `Param` are chosen by the caller at the site and kept for the invocation. Each relation reads the context, the operands of
the call and the state before the O6; the history starts with this O6 and contains the operations of the nested calls, the delivery and the O7. -/
structure Pact where
  sig : Sig
  Param : Type
  /-- Before the O6 (B4.3): on the received values, the resources, and the public conditions of the installation (S1 §63.6–9). -/
  pre : Param → Nat → Entering → Shared → Prop
  /-- On every prefix of the operations of the activation (B4.3, "Prefix effects"), whether it returns or not. -/
  during : Param → Nat → Entering → Shared → Past Θ X → Prop
  /-- The stops that are permitted after a history (B4.3, "a classification of stops"). Only `trap` is read: the exhaustion of the stack is permitted whatever is declared
  (B5.7.1). -/
  halts : Param → Nat → Entering → Shared → Past Θ X → Halt → Prop
  /-- On the state after the O7, for each outcome (B4.3, "Outcome relations"). -/
  post : Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop
  eligible : Eligibility := {}
  /-- What each outcome can leave to the caller (B4.7.2; B6.9.4; S1 §64, §79): the dependences that a survivor can have received. A contract that declares none permits none. The same bound serves
  the verification, the resumption and an `end self` receiver (B5.6.4). -/
  bound : Reply → Param → Nat → Entering → Shared → Allowance := fun _ _ _ _ _ _ _ => False

/-! ## The roles of a site (B4.3, B4.4.2, B4.7.1) -/

/-- The mode of the authority that an operand yields (B4.4.1, table): none for a copy. -/
def Passing.yielded : Passing → Option Mode
  | .observe => some .observe
  | .modify | .move => some .modify
  | .copy => none

/-- What a yielded authority is for the callee (B4.7.1, `ReborrowBinding`): the authority that the site has reborrowed, the projection that it designates, its mode, and the
ordered shape of the parameter, if the signature gives one. Its source role is its direct origin in the state (S1 §41), and its footprint the leaves of the projection:
neither is a declaration. -/
structure ReborrowBinding where
  auth : Nat
  place : Nat
  mode : Mode
  shape : Option UnitShape := none
deriving DecidableEq, Repr

/-- The bindings of a call (B4.4.2; B4.7.1): those of the written operands in the textual order, those of the implicit accesses in the declared order, and that of the
destination. -/
def Entering.bindings (t : Entering) (g : Sig) : List ReborrowBinding :=
  t.args.filterMap (fun v => (g.params[v.1]?).bind fun q => q.mode.yielded.bind fun m => v.2.desig?.map fun d => ⟨d.1, d.2, m, some q.shape⟩) ++
    (t.implicit.zip g.implicit).map (fun x => ⟨x.1.1, x.1.2, x.2, none⟩) ++ t.dest.toList.map fun d => ⟨d.1, d.2, .modify, g.result⟩

/-- The binding is that of the state (B4.4.2, B4.7.1; S1 §60): the authority is active, derived, held by the caller, of this own mode, on the leaves of its projection, and
this one has the ordered shape of the parameter. It says that the site has reborrowed what the signature asks for; it gives no right. -/
def ReborrowBinding.Holds (S : SC) (c : Nat) (b : ReborrowBinding) : Prop :=
  (∃ ls, HeldAuth S b.auth (S.view c).top b.mode ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S b.place) ∧ b.place < S.P.length ∧ ∀ s ∈ b.shape, Shaped S.P b.place s

/-- The public condition of the O6 of a call (B4.3; B4.4.2, phase 6; B4.5.1; S1 §72): the operands agree with the signature, each binding holds, the result authority is that
of its destination alone (B4.6.3), and the O6 of the complete set is legal by its public check. The private frame does not appear: the encapsulation (S2 C22) is asked for
whatever it is. -/
structure Admits (g : Sig) (c : Nat) (t : Entering) (st : Shared) : Prop where
  fits : t.Fits g
  bindings : ∀ b ∈ t.bindings g, b.Holds st.S c
  result : ∀ d ∈ t.dest, Destined st.S d.1 (st.S.view c).top d.2
  check : EnterCheck st.S c (t.ceded g)
  encap : ∀ s : UnitShape, KPre c (.enter (t.ceded g) s : Demand Θ) st → Encap c (.enter (t.ceded g) s : Demand Θ) st

/-! ## The contract of a task (B7.1; B6.15.2) -/

/-- What fixes the use of the contract of a created context (B7.1; B7.3): the function that it serves, its creator, the operands of the launch and the state before its creation. Its identity
is the first new one of this state (S2 C4). It is read on the actual creation, and nothing of it is predicted. -/
structure TaskUse where
  fn : Nat
  creator : Nat
  args : Entering
  before : Shared

/-- The identity of the context that the creation gives. -/
def TaskUse.ctx (u : TaskUse) : Nat := u.before.S.C.length

/-- The first root authority and the first place of the initial frame of the context (B7.5; S2 C4). -/
def TaskUse.auth (u : TaskUse) : Nat := u.before.S.A.length
def TaskUse.place (u : TaskUse) : Nat := u.before.S.P.length

variable (Θ X) in
/-- **The public contract of a function that a launch starts** (B7.1; B6.15.2). Its relations on the signature, the entry, the prefixes, the stops, the end and the bound are those of `pact`, read with the
creator, the operands and the state before the creation: the precondition is that of the launch, and the outcome is `Reply.returned`, at the C7. The logical parameters are a function of the same data. The rest says
what a neighbour can rely on:

* `gives`: the guarantee of each step of the task, between its states;
* `takes`: the interference that it tolerates;
* `needs`: its entry needs, a leaf and a mode, up to the first synchronization that is relevant for each of them (B7.2.2);
* `returns`: the parameters whose O3 is promised before the C7 (B7.2.3). -/
structure Task where
  pact : Pact Θ X
  param : Nat → Entering → Shared → pact.Param
  gives : pact.Param → Nat → Entering → Shared → Shared → Shared → Prop := fun _ _ _ _ _ _ => True
  takes : pact.Param → Nat → Entering → Shared → Shared → Shared → Prop := fun _ _ _ _ _ _ => True
  needs : pact.Param → Nat → Entering → Shared → List (Nat × Mode) := fun _ _ _ _ => []
  returns : List Nat := []

namespace Task
variable (K : Task Θ X) (u : TaskUse)

/-- The logical parameters of a use, which the creation fixes. -/
def Lam : K.pact.Param := K.param u.creator u.args u.before

/-- The stop is permitted after the history `h` of the task: a `trap` if the contract permits it, and the exhaustion of the stack in every case (B4.3; B5.7.1). -/
def Halts (h : Past Θ X) : Halt → Prop
  | .trap => K.pact.halts (K.Lam u) u.creator u.args u.before h .trap
  | .exhausted => True

/-- What the task can leave to a survivor, at every moment of its life and after it (B7.1; B7.10; B4.7.2). -/
def Bound : Allowance := K.pact.bound .returned (K.Lam u) u.creator u.args u.before

end Task

variable (Θ X) in
/-- The contracts of the functions that a launch can start (B7.1; B6.15.2), and the created contexts, each with the use of its contract. -/
structure Crew where
  tasks : Nat → Option (Task Θ X) := fun _ => none
  cast : Nat → Option TaskUse := fun _ => none

/-- The operation creates the context `d` (B7.3, B7.5). -/
def Rec.Creates (r : Rec Θ X) (d : Nat) : Prop := match r.act with
  | .op _ _ _ _ n => n = some d
  | _ => False

namespace Crew
variable (W : Crew Θ X)

/-- The operations `h` have launched the context `d`, for this use of its contract (B7.1). -/
def Sent (h : Past Θ X) (d : Nat) (u : TaskUse) (K : Task Θ X) : Prop := (∃ r ∈ h, r.Creates d) ∧ W.cast d = some u ∧ W.tasks u.fn = some K

/-- **The effects of the launched tasks are declared** (B4.7.2; B7.1; B7.10): the bound `B` contains what the contract of each task that the operations `h` have launched can leave to a survivor of the state `st`, whether this task lives or has ended.
A task declares those of the tasks that it launches in the same way. -/
def Declares (h : Past Θ X) (st : Shared) (B : Allowance) : Prop := ∀ d u K, W.Sent h d u K → ∀ s x, (∀ q, s = .place q → q < st.S.P.length) → K.Bound u s x → B s x

/-- One of the tasks that the operations `h` have launched may stop the program (B1-D01; B5.9.3): its contract permits a `trap` after some history, for its own body or for the tasks that it launches. -/
def MayTrap (h : Past Θ X) : Prop := ∃ d u K h', W.Sent h d u K ∧ K.Halts u h' .trap

/-- Without a launch in the history there is nothing to declare. -/
theorem declares_none {W : Crew Θ X} {h : Past Θ X} (hn : ∀ r ∈ h, ∀ d, ¬ r.Creates d) {st : Shared} {B : Allowance} : W.Declares h st B :=
  fun d _ _ ⟨⟨r, hr, hd⟩, _⟩ => absurd hd (hn r hr d)

/-- Without a contract of task neither. -/
theorem declares_bare {W : Crew Θ X} (hn : ∀ f, W.tasks f = none) {h : Past Θ X} {st : Shared} {B : Allowance} : W.Declares h st B :=
  fun _ u _ ⟨_, _, hK⟩ => by rw [hn u.fn] at hK; cases hK

theorem mayTrap_bare {W : Crew Θ X} (hn : ∀ f, W.tasks f = none) {h : Past Θ X} : ¬ W.MayTrap h :=
  fun ⟨_, u, _, _, ⟨_, _, hK⟩, _⟩ => by rw [hn u.fn] at hK; cases hK

end Crew

variable (Θ X) in
/-- The resolved contracts of a program, by the name of the function, and the interference that the judgment allows around a context (B4.3, B1.7). -/
structure Table where
  pacts : Nat → Option (Pact Θ X) := fun _ => none
  rely : Nat → Shared → Shared → Prop
  /-- The private association of a function with the operands and the state of its entry (B6.1.1; B6.12.4): what its code relies on beyond the public condition. It is checked where the function is selected, and it is no part of the interface. -/
  assoc : Nat → Nat → Entering → Shared → Prop := fun _ _ _ _ => True
  /-- The contracts of the functions that a launch can start (B7.1; B6.15.2). -/
  tasks : Nat → Option (Task Θ X) := fun _ => none
  /-- The created contexts, each with the use of its contract (B7.1): a logical parameter of the judgment, for which every value is admitted. On an execution it is read on the actual creations. -/
  cast : Nat → Option TaskUse := fun _ => none

/-- The tasks of a table. -/
def Table.crew (T : Table Θ X) : Crew Θ X := ⟨T.tasks, T.cast⟩

end Ern.ControlFlow
