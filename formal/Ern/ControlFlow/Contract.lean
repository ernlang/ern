import Ern.ControlFlow.Destination
import Ern.ControlFlow.Channel

/-!
# Public contracts of functions (B4.2, DS-B4-1; B4.3)

* `Rec.of`, `Past`: the actual operations of an activation, from its O6 on, those of its nested calls included;
* `Halt`, `Reply`: the stops of the fragment, apart from the outcomes that give the control back. A rejection is none of them, and a cut of an execution is
  neither (B1.2, B4.4.3);
* `Eligibility`: what an interface declares on transferability, shareability, waiting and completion (B4.3, last row; OB-C07);
* `Entering.bindings`, `Admits`: the roles of the yielded authorities and the public condition of the O6, without the private frame;
* `Pact`: the contract of a function: its public signature, its logical parameters, a precondition on the state before the O6, a relation on every prefix, a
  classification of the stops, and a relation on the state after the O7, indexed by the outcome;
* `Dependence`, `Allowance`, `Ending`: what a contract declares of the dependences of an outcome, and of the duties of an `end self` receiver;
* `Table`: the contracts that the judgment of a program reads, with the interference that it allows.

| B4.3, public information | Component |
|---|---|
| shapes, modes, initialization, copying and consumption | `Pact.sig`; the initialization in `Pact.pre` |
| `parameterResourceRelations` | `Pact.pre`, on the yielded designations and the whole state before the O6 |
| global, implicit and administrative requirements | `Sig.implicit`; `Pact.pre` |
| prefix effects | `Pact.during`, on every prefix, those that never return included |
| outcome relations | `Pact.post`, for each `Reply`; the substitution of the roles is that of the logical parameters |
| eligibility, waiting, completion | `Pact.eligible`, declared; `Eligibility.Checked`, on the signature alone |

Nothing in a contract names a private place or the body of its function.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable (Θ : Contracts) (X : Type)

/-- The operations of an activation, in order (B4.3, "prefix effects"): each with the state before and after it. -/
abbrev Past := List (Rec Θ X)

variable {Θ X}

/-- The record of the operation `d` of context `c`. -/
def Rec.of (c : Nat) (d : Demand Θ) (o : Obs) (st st' : Shared) : Rec Θ X := ⟨.op c (.core d) o (labels st.S c d o) none, st, st'⟩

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
/-- What the contract of an `end self` receiver declares besides (B5.6.4; B6.8.3), for the logical parameters `Param`: the operations of the verified protocol of the resource, each with the part whose duty it discharges, which belong to the termination contract of its
type (Specification 4), as `EndAdmissible` does; and the bound of each outcome, required here. An operation that is declared to discharge nothing discharges nothing, whatever it writes. -/
structure Ending (Param : Type) where
  discharges : Rec Θ X → Nat → Prop
  bound : Reply → Param → Nat → Entering → Shared → Allowance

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
  /-- For an `end self` receiver only (`Sig.endSelf`): the discharge of its duties and the bound of each outcome (B5.6.4). -/
  ending : Option (Ending Θ X Param) := none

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

variable (Θ X) in
/-- The resolved contracts of a program, by the name of the function, and the interference that the judgment allows around a context (B4.3, B1.7). -/
structure Table where
  pacts : Nat → Option (Pact Θ X) := fun _ => none
  rely : Nat → Shared → Shared → Prop

end Ern.ControlFlow
