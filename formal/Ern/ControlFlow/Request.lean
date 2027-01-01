import Ern.ControlFlow.Interface

/-!
# Plans, private control and requests; histories (B1.1.1–3, B1.1.7–9)

* the operands, operation heads and plans of the represented forms (B1.4.1, B1.7), with the scopes,
  evaluation regions and deferred actions of B2 (B2.2, B2.3, B2.7);
* the activations of a control (`Activation`, B2.2.2) and the plan of their closing (`agenda`, B2.8.1);
* the private control `q_c` (`Ctl`, B1.1.1–3) and the function `request` (B1.1.7);
* the enriched history and its public projection (B1.1.8–9).

A plan is the result of elaboration (B1.7, first judgment). Calls, actions and creation enter only as
the extension head `Head.ext`, whose relations are declared by an interface (`Machine.Ext`; B1.7, last
row); the plan syntax gives them no rule. Names of local bindings are numbers.

A scope or a region declares at most one automatic unit (B2.1.3), whose shape is static. Its owner is a
place designated by an operand; the control keeps passive designations and holds no authority (B2.1.4).
The ends of rights that a closing performs are data of the plan (`ScopeDecl.ends`), indexed by the edge and
by their position; nothing here justifies their placement, which belongs to B3.5.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The local bindings of a control (B1.1.1–3: intermediate results). -/
abbrev Env := Nat → Option LVal

/-- An operand (B1.1.7): a literal, a local binding, or the designation of the `i`-th region in the result of
an O2 (S1 §61). -/
inductive Opd where
  | lit (v : LVal)
  | var (x : Nat)
  | nth (x i : Nat)
deriving DecidableEq, Repr

/-- The value of an operand, if it is bound (B1.1.7). -/
def Opd.eval (env : Env) : Opd → Option LVal
  | .lit v => some v
  | .var x => env x
  | .nth x i => match env x with
    | some (.desigs l) => l[i]?.map fun t => .desig t.1 t.2
    | _ => none

/-- The values of the operands, if all are bound (B1.1.7). -/
def evalAll (env : Env) : List Opd → Option (List LVal)
  | [] => some []
  | o :: os => (o.eval env).bind fun v => (evalAll env os).map (v :: ·)

/-- The binding of a result (B1.1.4, B1.2): a completion without a value creates none. -/
def bind (env : Env) (x : Option Nat) (res : Option LVal) : Env :=
  match x, res with
  | some n, some v => fun m => if m = n then some v else env m
  | _, _ => env

/-- The values that the immediate preparation of an action captures (B2.7.1), if all its operands are
bound. -/
def capture (env : Env) : List (Nat × Opd) → Option (List (Nat × LVal))
  | [] => some []
  | (x, o) :: l => (o.eval env).bind fun v => (capture env l).map ((x, v) :: ·)

/-- The bindings of prepared values (B2.7.1). -/
def install (env : Env) (vs : List (Nat × LVal)) : Env :=
  vs.foldl (fun e p => bind e (some p.1) (some p.2)) env

/-- The passive designation carried by a local value (B1.1.4). -/
def LVal.desig? : LVal → Option (Nat × Nat)
  | .desig a p => some (a, p)
  | .data _ | .desigs _ => none

/-- Every designation that a local value carries, a group included (B1.1.4). -/
def LVal.designs : LVal → List (Nat × Nat)
  | .desig a p => [(a, p)]
  | .desigs l => l
  | .data _ => []

/-- The passive data carried by a local value (B1.1.4). -/
def LVal.data? : LVal → Option (List Nat)
  | .data vs => some vs
  | .desig _ _ | .desigs _ => none

/-- The single number carried by a local value (B1.1.4): a scalar, or a context identity. -/
def LVal.one? : LVal → Option Nat
  | .data [n] => some n
  | _ => none

/-- The places designated by the operands `os` (B1.1.7), if all are designations. -/
def placesOf (env : Env) : List Opd → Option (List Nat)
  | [] => some []
  | o :: os => ((o.eval env).bind LVal.desig?).bind fun t => (placesOf env os).map (t.2 :: ·)

/-- The regions of an O2 (S1 §61), each given by the places it unites, possibly none. -/
def regionsOf (env : Env) : List (List Opd) → Option (List (List Nat))
  | [] => some []
  | r :: rs => (placesOf env r).bind fun ps => (regionsOf env rs).map (ps :: ·)

/-! ## Transfers, scopes and regions -/

/-- The class of the reason of an exit (B2.7.2, B5.6.1). It is an input of the machine: the transfer
carries it, and its computation belongs to B5. -/
inductive Reason where
  | ordinary
  | error
deriving DecidableEq, Repr

/-- The resolved way of a structured transfer (B1.2; B2.6): its target, the reason of the exit and the
edge of the plan it follows. A number stands for the ordinary transfer to this target. -/
structure Way where
  target : Nat
  reason : Reason := .ordinary
  edge : Nat := 0
deriving DecidableEq, Repr

instance : Coe Nat Way := ⟨fun ℓ => { target := ℓ }⟩
instance {n : Nat} : OfNat Way n := ⟨{ target := n }⟩

/-- The reason of a closing (B2.7.2): that of the transfer, `Ordinary` for a normal end. -/
def reasonOf : Option Way → Reason
  | some w => w.reason
  | none => .ordinary

/-- The shape of an automatic unit (B2.1.3–4; S1 §71.1): for each element its parent, an earlier element of
the shape, and its kind. It is static; the operation places it at the end of the current places. -/
abbrev UnitShape := List (Option Nat × Nat)

/-- The inherited shape of a unit placed after `n` places (S1 §71.1; B1.1.7: resolution against the
current state). -/
def UnitShape.at (s : UnitShape) (n : Nat) : LocalShape := s.map fun e => (e.1.map (n + ·), e.2)

/-- The automatic unit that a scope or a region requires (B2.1.3–4): the provider, the reserved owner
place, its static shape, and the internal names of its parts with their index in the shape. -/
structure UnitDecl where
  prov : Opd
  owner : Opd
  shape : UnitShape
  parts : List (Nat × Nat) := []

/-- An end of rights performed by a closing (B2.8.1, step 3; B5.6.2): O3 or O12. -/
inductive EndOp where
  | release (d : Opd)
  | endV (d : Opd)
deriving DecidableEq, Repr

/-- The positions of the ends of rights in a closing (B2.8.1, step 3; B5.6.1–2): before the first action,
after the occurrence registered at a site, after the last one, and before the O13 of the unit. -/
inductive Pos where
  | start
  | after (site : Nat)
  | last
  | free
deriving DecidableEq, Repr

/-- A lexical scope or an evaluation region (B2.2.2, B2.3.1): its static identity, whether it is an
evaluation region, the automatic unit it requires, if any, its internal names, and the ends of rights
that the plan designates on each edge that closes it: `none` for the normal end, or the way of the
transfer. -/
structure ScopeDecl where
  id : Nat
  region : Bool := false
  unit : Option UnitDecl := none
  names : List Nat := []
  ends : List ((Option Way × Pos) × EndOp) := []

/-- The ends designated at a position of the closing by `w` (B2.8.1, step 3), possibly none. -/
def ScopeDecl.endsAt (d : ScopeDecl) (w : Option Way) (p : Pos) : List EndOp :=
  (d.ends.filter fun e => decide (e.1 = (w, p))).map (·.2)

/-- The registration site of a deferred action (B2.7.1–2): its identity, whether it is an `errdefer`, the
values that its immediate preparation captures, and the region in which its body runs (B2.7.3). -/
structure ActDecl where
  site : Nat
  errOnly : Bool := false
  prep : List (Nat × Opd) := []
  region : ScopeDecl

/-- The selection of an action by the reason of the exit (B2.7.2, table; B5.6.1). -/
def ActDecl.selected (a : ActDecl) (r : Reason) : Bool := !a.errOnly || decide (r = .error)

/-! ## Signatures and calls -/

/-- The passing modes of an operand (B4.4.1, table). They are names of the design, not a syntax. -/
inductive Passing where
  | observe
  | modify
  | move
  | copy
deriving DecidableEq, Repr

/-- The operand is passed by value: a local of the new frame receives it, by O4 or by O10 (B4.4.1). -/
def Passing.byValue : Passing → Bool
  | .move | .copy => true
  | _ => false

/-- A parameter of a public signature (B4.3, first row): its mode and its ordered shape. -/
structure Param where
  mode : Passing
  shape : UnitShape
deriving DecidableEq, Repr

/-- The resolved channel of a recoverable result (B5.1.1), on the ordered shape of this result: the leaf of the discriminant,
the code of each alternative, and the parts of each payload, which can overlap from one alternative to the other. It is data:
the types and their layouts are those of Spec 4. -/
structure Channel where
  disc : Nat
  success : Nat
  failure : Nat
  successParts : List Nat := []
  failureParts : List Nat := []
deriving DecidableEq, Repr

/-- The public signature of a function (B4.3): its parameters, its implicit accesses with their modes, in the declared
order (B4.4.2, phase 4), and the shape of its result, if it has one. `channel` declares this result as a discriminated one
(B5.1.1), and `endSelf` marks the receiver, the first parameter, as taken by `end self` (B5.6.4; B6.8.3): it is moved, and its
contract owes more than that of a `move`. -/
structure Sig where
  params : List Param := []
  implicit : List Mode := []
  result : Option UnitShape := none
  channel : Option Channel := none
  endSelf : Bool := false
deriving DecidableEq, Repr

/-- What a call designates (B4.4.1; B6.6.2, step 1; B6.12.1; B6.14.1): a function of the program; or the function that a designation of code selects, presented under the public signature `sig`. The content of a designation of code is the name of the function: it is bound before the preparation, and read again by nothing. -/
inductive Callee where
  | code (f : Nat)
  | held (d : Opd) (sig : Sig)
deriving DecidableEq, Repr

instance {n : Nat} : OfNat Callee n := ⟨.code n⟩
instance : Coe Nat Callee := ⟨.code⟩

/-- The name of the designated function, under the bindings of the caller: absent if the operand is unbound or is no designation of code. -/
def Callee.target (env : Env) : Callee → Option Nat
  | .code f => some f
  | .held d _ => (d.eval env).bind LVal.one?

/-- The signature of the function is the one that the site presents (B6.12.1; B6.13.1). A function that is named has its own. -/
def Callee.presents : Callee → Sig → Prop
  | .code _, _ => True
  | .held _ s, g => g = s

instance (f : Callee) (g : Sig) : Decidable (f.presents g) := by cases f <;> unfold Callee.presents <;> infer_instance

/-- The operand that designates the code, if there is one. -/
def Callee.opd? : Callee → Option Opd
  | .code _ => none
  | .held d _ => some d

/-- A call at the end of its preparation (B4.4.2, phase 6): its site, the designated function, the operands in the textual
order of the site, each with the parameter to which it is associated, the implicit accesses in the declared order, and
the destination of the result through its fresh authority. A named association changes the parameters of the operands, not
their order (B4.4.1). -/
structure Call where
  site : Nat := 0
  fn : Callee
  args : List (Nat × Opd) := []
  implicit : List Opd := []
  dest : Option Opd := none
deriving DecidableEq, Repr

/-- The operands of a call once evaluated (B4.4.1): the value of each written operand with its parameter, in the textual
order, the designations of the implicit accesses and that of the destination. -/
structure Entering where
  args : List (Nat × LVal)
  implicit : List (Nat × Nat)
  dest : Option (Nat × Nat)
deriving DecidableEq, Repr

/-- The designations of the operands `os` (B1.1.7), if all are designations. -/
def desigsOf (env : Env) : List Opd → Option (List (Nat × Nat))
  | [] => some []
  | o :: os => ((o.eval env).bind LVal.desig?).bind fun t => (desigsOf env os).map (t :: ·)

/-- The operands of a call under the bindings of its caller (B1.1.7), if all are bound with their sort. -/
def Call.bound (env : Env) (c : Call) : Option Entering :=
  (capture env c.args).bind fun vs => (desigsOf env c.implicit).bind fun is => match c.dest with
    | none => some ⟨vs, is, none⟩
    | some d => ((d.eval env).bind LVal.desig?).map fun t => ⟨vs, is, some t⟩

/-- The operands agree with the signature (B4.3, B4.4.1): each parameter has one operand, a value for a copy and a
designation for the other modes; the implicit accesses have the declared number; there is a destination exactly for a
result. Anything else is a formation error, not a request. -/
def Entering.Fits (t : Entering) (g : Sig) : Prop :=
  (t.args.map (·.1)).Perm (List.range g.params.length) ∧
    (∀ v ∈ t.args, OptP (g.params[v.1]?) (fun q => if q.mode = .copy then v.2.data?.isSome else v.2.desig?.isSome) False) ∧
    t.implicit.length = g.implicit.length ∧ t.dest.isSome = g.result.isSome

instance (t : Entering) (g : Sig) : Decidable (t.Fits g) := by unfold Entering.Fits; infer_instance

/-- The authority that a written operand yields (B4.4.1): none for a copy. -/
def Sig.yields (g : Sig) (v : Nat × LVal) : Option Nat :=
  (g.params[v.1]?).bind fun q => if q.mode = .copy then none else v.2.desig?.map (·.1)

/-- The complete set that the O6 of a call yields (B4.4.2, phase 6): the authorities of the written operands in the
textual order, the implicit accesses, and the authority of the result. -/
def Entering.ceded (t : Entering) (g : Sig) : List Nat :=
  t.args.filterMap g.yields ++ t.implicit.map (·.1) ++ t.dest.toList.map (·.1)

/-- The operations of the reference mutex on the value `M` (B7.19–21; S2 C13, C16–C18), with operands of type `α`: each one designates `M`, the structural parent of the slot of
`guarded` and of the controller (S2 C12). `create` registers an entry for the authority that the slot of `M` stores; `acquire` returns the designation of the protected storage, of the
ordered shape `s`, through the fresh grant; `unlock` ends the grant that its second operand designates; `recover` is `resetLock`. -/
inductive MutexOp (α : Type) where
  | create (m : α)
  | acquire (m : α) (s : UnitShape)
  | unlock (m g : α)
  | recover (m : α)
deriving DecidableEq, Repr

section
variable (Θ : Contracts) (X : Type)

/-- The requests of the represented operations, with their operands bound (B1.1.7, B1.4). A
designation is the pair of the exercised authority `a` and the place `p`; the region is resolved
against the current state at the operation (`Eval.region`).

* `value`, `pure`: the forms `value` and `local` (B1.7);
* `readV`, `write`, `endV`: O9, O10 and O12 on ordinary contents (B1.4.2–5);
* `follow`: the same O9 on a pointer field, whose result is the designation that the authority stored there gives, for the ordered shape `s` that the field declares (B1.1.4–6; B3.9.1; B6.3.5);
* `observe`, `store`, `rmw`, `cas`: the shared observation C37, the store without read, the
  unconditional RMW and the CAS (B1.4.6–8; S2 C37, C39);
* `join`: C8 (B1.3);
* `derive`, `release`: O1 on the region of a designated place, and O3 (S1 §60, §62), in user code; a
  closing also issues O3 (B2.8.1, step 3);
* `split`: O2 of the authority `a` on the regions `rs`, each the union of the leaves of its places
  (S1 §61); the region of no place is empty and needs no storage;
* `transfer`: O4 of the value of `src` to `dst` (S1 §63); `depend`: O5 of the anchor `x` to the result
  `q` (S1 §64); `install`: O8 of the authority `x` in `p` (S1 §65); `pin`, `unpin`: O15 on `p`, and O16 of
  its obligation `o` (S1 §74, §75). Each keeps the authority `a` through which it exercises `Modify` on
  each place that it modifies (B3.2.2);
* `alloc`, `free`: O14 and O13 of an automatic unit (B2.1.4–5; S1 §71, §70), issued by the control only;
* `bootDerive`, `bootEnter`, `bootExit`: O1, O6 and O7 issued by the boot control only (B1.6);
* `enter`, `exit`: the O6 of a call and the O7 of its invocation (B4.4.2, B4.6.1; S1 §72, §73). The shape of the
  frame is static, as that of an O14, and is placed at the end of the current places;
* `launch`: the creation of a context (B7.3–5; S2 C4, C5), a single request: the authorities `ps` that it yields, the static
  shape of the initial frame, and the transfers by value in their order, each one with the authority through which the creator
  exercises its source, this source, and the element of the shape where the destination starts. Without transfer it is C4;
* `finish`: the end of a context by its own initial frame (B7.11; S2 C7);
* `mutex o`: the operations of the reference mutex (B7.19–21; S2 C13, C16–C18), each through the authority of its operand. -/
inductive Demand where
  | value (τ : Θ.LTy) (v : LVal)
  | pure (f : Θ.PureOp) (args : List LVal)
  | readV (a p : Nat)
  | follow (a p : Nat) (s : UnitShape)
  | write (a p : Nat) (vs : List Nat)
  | endV (p : Nat)
  | observe (a p : Nat) (ord : MemOrder)
  | store (a p : Nat) (ord : Option MemOrder) (vs : List Nat)
  | rmw (a p : Nat) (ord : MemOrder) (f : Θ.ModOp) (args : List LVal)
  | cas (a p : Nat) (succ fail : MemOrder) (q : Θ.CmpOp) (expected replacement : Nat)
  | join (d : Nat)
  | derive (a p : Nat) (m : Mode)
  | release (a : Nat)
  | split (a p : Nat) (rs : List (List Nat))
  | transfer (a src a' dst : Nat)
  | depend (a q x : Nat)
  | install (x a p : Nat)
  | pin (a p : Nat)
  | unpin (a p o : Nat)
  | alloc (prov owner : Nat) (shape : UnitShape)
  | free (p a : Nat)
  | bootDerive (src : Nat) (region : List Nat) (m : Mode)
  | bootEnter (ps : List Nat) (ls : LocalShape)
  | bootExit
  | enter (ps : List Nat) (shape : UnitShape)
  | exit
  | launch (ps : List Nat) (shape : UnitShape) (vs : List (Nat × Nat × Nat))
  | finish
  | mutex (o : MutexOp (Nat × Nat))

/-- An operation request (B1.1.7): a represented operation, or a phase of a declared compound form
(B1.7, last row). -/
inductive Req where
  | core (r : Demand Θ)
  | ext (x : X) (args : List LVal)

/-- The operation heads of a plan (B1.4.1, B1.7), with their operands. `fin e` is an end of rights that the
placement of the ends inserts between two operations (B3.5.5): its request is that of `e`, and the head
keeps its origin apart from the explicit O3 and O12. -/
inductive Head where
  | value (τ : Θ.LTy) (v : LVal)
  | pure (f : Θ.PureOp) (args : List Opd)
  | readV (d : Opd)
  | follow (d : Opd) (s : UnitShape)
  | write (d e : Opd)
  | endV (d : Opd)
  | observe (d : Opd) (ord : MemOrder)
  | store (d : Opd) (ord : Option MemOrder) (e : Opd)
  | rmw (d : Opd) (ord : MemOrder) (f : Θ.ModOp) (args : List Opd)
  | cas (d : Opd) (succ fail : MemOrder) (q : Θ.CmpOp) (expected replacement : Opd)
  | join (t : Opd)
  | derive (d : Opd) (m : Mode)
  | release (d : Opd)
  | split (d : Opd) (rs : List (List Opd))
  | transfer (s d : Opd)
  | depend (d x : Opd)
  | install (x d : Opd)
  | pin (d : Opd)
  | unpin (d t : Opd)
  | fin (e : EndOp)
  | mutex (o : MutexOp Opd)
  | ext (x : X) (args : List Opd)

/-- The plans of the represented forms (B1.2, B1.7):

* `op h x alt fail`: the operation `h`; on the normal edge its result is bound to `x` and the local
  continuation follows; `alt` is the continuation of the failure branch of a legal CAS, which binds
  the observed value to `x`; `fail` is the continuation of a declared recoverable failure, which
  binds nothing (B1.2);
* `seq`, `cond`, `loop`: the rows Sequence, Conditional and Repetition of B1.7; a repetition ends
  only by a transfer;
* `block ℓ x p`: the target of the transfers to `ℓ` of `p`, which binds their payload to `x`;
* `exit w o`: `transfer(ℓ, o)` (B1.2), with its reason and its edge (B2.6);
* `trap`: the defined global stop (B1-D01);
* `scope d p`: a new activation of the scope or region `d` around `p` (B2.2.2, B2.3.1);
* `intro x o`: the introduction of the binding `x` in the enclosing lexical activation, once its
  initializer has completed (B2.2.1);
* `register a p`: the registration of the deferred action `a` with the body `p` in the enclosing lexical
  activation, once its preparation has completed (B2.7.1);
* `edge w p q`: in the body of a deferred action, `p` when the closing that runs it follows the edge `w`,
  and `q` otherwise (B3.5.5, B5.6.2). The alternatives of one body differ only by the ends of rights that
  the placement inserts: the registration and its captures are shared;
* `call c`: the call `c` once prepared (B4.4.2, phase 6). Its O6 suspends the plan, which goes on after the O7 of the
  invocation (B4.6.1). It is not an operation head: the callee runs on this machine (B4.3), and the call binds no
  result, which is delivered to its destination;
* `launch c x`: the launch `c` once prepared (B7.3, B7.4). Its only request creates the context (S2 C4, C5), whose control
  serves the designated function in its initial frame, and the plan goes on with the identity of this context bound to `x`,
  as data: this identity gives no right (B7.1). -/
inductive Plan where
  | skip
  | op (h : Head Θ X) (x : Option Nat) (alt fail : Plan)
  | seq (p q : Plan)
  | cond (t : Opd) (p q : Plan)
  | loop (p : Plan)
  | block (ℓ : Nat) (x : Option Nat) (p : Plan)
  | exit (w : Way) (o : Option Opd)
  | trap
  | scope (d : ScopeDecl) (p : Plan)
  | intro (x : Nat) (o : Opd)
  | register (a : ActDecl) (p : Plan)
  | edge (w : Option Way) (p q : Plan)
  | call (c : Call)
  | launch (c : Call) (x : Option Nat)

/-- A registered action (B2.7.1): its site, the values that its preparation captured, and its body. -/
structure Action where
  decl : ActDecl
  vals : List (Nat × LVal)
  body : Plan Θ X

/-- What remains to do in a closing (B2.8.1; B5.6.2): an end of rights, or a selected action. -/
inductive Todo where
  | fin (e : EndOp)
  | act (a : Action Θ X)

end

/-- The live automatic unit of an activation (B2.2.2, `storageUnitRefs`): its root place, its root
authority and its owner place, as passive data (B2.1.4). -/
structure UnitRef where
  root : Nat
  auth : Nat
  owner : Nat
deriving DecidableEq, Repr

/-- The dynamic activation of a scope or region (B2.2.2): its identity, its declaration, its created and
due unit, the bindings it has introduced, and its registered actions, the last one first. The owning
frame, the continuation and the closing phase of B2.2.2 are read on the control that holds it. -/
structure Activation (Θ : Contracts) (X : Type) where
  id : Nat
  decl : ScopeDecl
  unit : Option UnitRef := none
  binds : List Nat := []
  acts : List (Action Θ X) := []

/-- The delivery that an invocation owes (B4.6.1, step 3): the place `p` of its frame where the result is prepared, with
its root authority `a`, and the destination `d` of the caller, with the authority `r` that the call has yielded for it. -/
structure Delivery where
  a : Nat
  p : Nat
  r : Nat
  d : Nat
deriving DecidableEq, Repr

/-- An open invocation (B4.6.1; B2.9.1), the delimiter between the callee and its suspended caller: the frame that its O6
has created, which identifies it, its site and its function, the authorities that it has yielded, the suspended bindings
and payload, the delivery it owes, if any, and whether this delivery is done. It is passive: it holds no authority. -/
structure Invocation where
  frame : Nat
  site : Nat
  fn : Nat
  ceded : List Nat
  env : Env
  pay : Option LVal
  due : Option Delivery
  sent : Bool := false

/-- The status that an entry delivers to the base (B1.6; B4.6.1; B5.9.1): the delivery itself, the ordered shape of this result and its channel, if it has one. -/
structure Status extends Delivery where
  shape : UnitShape := [(none, 0)]
  channel : Option Channel := none
deriving DecidableEq, Repr

section
variable (Θ : Contracts) (X : Type)

/-- A private continuation (B1.1.1–3). `scope A` is the end of the body of the activation `A`;
`closing w v A a t` is a closing of `A` by `w`, with the payload `v` and the rest `t` to do, suspended while
the deferred action `a` runs (B2.7.3; B5.6.2); `frame I` is the end of the invocation `I`, below which the caller is
suspended (B4.6.1): no transfer, no search of an enclosing activation and no binding crosses it. -/
inductive Kont where
  | seq (q : Plan Θ X)
  | loop (p : Plan Θ X)
  | block (ℓ : Nat) (x : Option Nat)
  | scope (A : Activation Θ X)
  | closing (w : Option Way) (v : Option LVal) (A : Activation Θ X) (a : Action Θ X)
      (t : List (Todo Θ X))
  | frame (I : Invocation)

/-- The active evaluation of a control (B1.1.1–3): a plan, a structured transfer in progress towards its
target (B1.2), an activation that is entered and whose unit, if any, is not created yet (B2.2.1), or
the closing of an activation, by its normal end or by a transfer, with what remains to do (B2.8.1). -/
inductive Cur where
  | run (p : Plan Θ X)
  | leave (w : Way)
  | opening (A : Activation Θ X) (p : Plan Θ X)
  | close (w : Option Way) (A : Activation Θ X) (t : List (Todo Θ X))

end

/-- The phase of a control (B1.1.1–3, B1.6). `body` is the control of a context other than the
initial one. The other phases are the boot control: `prep n`, the `n`-th preparation is next;
`entry`, the declared user code runs in the child frame; `delivered`, the status of the entry is delivered to the base, and only
the O7 of its epilogue remains (B4.6.1, steps 3 and 4; B5.9.1); `returned`, the entry epilogue is done and
the base has resumed; `completed`, completion is recorded. -/
inductive Phase where
  | prep (n : Nat)
  | entry
  | delivered
  | returned
  | completed
  | body
deriving DecidableEq, Repr

/-- The private control `q_c` (B1.1.1–3): its phase, its local bindings, the payload of a transfer in
progress, its active evaluation, its continuations, and the next identity of an activation in this
context (B2.2.2). The pending request is a function of these components (`request`; B1.1.7). -/
structure Ctl (Θ : Contracts) (X : Type) where
  phase : Phase
  env : Env
  pay : Option LVal := none
  cur : Cur Θ X
  kont : List (Kont Θ X) := []
  next : Nat := 0

section
variable {Θ : Contracts} {X : Type}

/-! ## Formation of a plan -/

/-- The registration sites that belong to the lexical activation in which a plan runs (B2.7.1): those of the
nested lexical scopes and of the deferred bodies belong to other activations. The alternatives by closing edge have the
same ones (`Plan.Formed`), and one of them runs. -/
def Plan.sites : Plan Θ X → List Nat
  | .op _ _ p q | .seq p q | .cond _ p q => p.sites ++ q.sites
  | .loop p | .block _ _ p | .edge _ p _ => p.sites
  | .scope d p => if d.region then p.sites else []
  | .register a _ => [a.site]
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => []

/-- The formation of a plan under the active targets `T` (B2.6.1), with an enclosing lexical activation of the
current turn if `l` (B2.2.1, B2.7.1–2):

* a transfer has an active target of the same invocation (B2.6.1);
* an introduction or a registration has its own carrier; the body of a repetition has none at its start, so
  each turn that introduces or registers opens its own activation (B2-H13);
* the registration sites of an activation are pairwise distinct (B2.7.1);
* the alternatives by closing edge register at the same sites (B3.5.5: the registration is shared);
* a deferred body has no target outside itself (B2.7.3, B5.6.3).

The callee of a call is formed apart (`Func.Formed`): no transfer crosses an invocation (B2.6.1). -/
def Plan.Formed : List Nat → Bool → Plan Θ X → Prop
  | T, l, .op _ _ p q | T, l, .seq p q | T, l, .cond _ p q => p.Formed T l ∧ q.Formed T l
  | T, l, .edge _ p q => p.Formed T l ∧ q.Formed T l ∧ p.sites = q.sites
  | T, _, .loop p => p.Formed T false
  | T, l, .block ℓ _ p => p.Formed (ℓ :: T) l
  | T, _, .exit w _ => w.target ∈ T
  | T, l, .scope d p => p.Formed T (l || !d.region) ∧ (d.region = false → p.sites.Nodup)
  | _, l, .intro _ _ => l = true
  | _, l, .register a p => l = true ∧ p.Formed [] (!a.region.region) ∧
      (a.region.region = false → p.sites.Nodup)
  | _, _, .skip | _, _, .trap | _, _, .call _ | _, _, .launch _ _ => True

instance Plan.instDecidableFormed : (T : List Nat) → (l : Bool) → (p : Plan Θ X) → Decidable (p.Formed T l)
  | T, l, .op _ _ p q | T, l, .seq p q | T, l, .cond _ p q =>
    haveI := Plan.instDecidableFormed T l p
    haveI := Plan.instDecidableFormed T l q
    inferInstanceAs (Decidable (p.Formed T l ∧ q.Formed T l))
  | T, l, .edge _ p q =>
    haveI := Plan.instDecidableFormed T l p
    haveI := Plan.instDecidableFormed T l q
    inferInstanceAs (Decidable (p.Formed T l ∧ q.Formed T l ∧ p.sites = q.sites))
  | T, _, .loop p => Plan.instDecidableFormed T false p
  | T, l, .block ℓ _ p => Plan.instDecidableFormed (ℓ :: T) l p
  | T, _, .exit w _ => inferInstanceAs (Decidable (w.target ∈ T))
  | T, l, .scope d p =>
    haveI := Plan.instDecidableFormed T (l || !d.region) p
    inferInstanceAs (Decidable (_ ∧ _))
  | _, l, .intro _ _ => inferInstanceAs (Decidable (l = true))
  | _, _, .register a p =>
    haveI := Plan.instDecidableFormed [] (!a.region.region) p
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | _, _, .skip | _, _, .trap | _, _, .call _ | _, _, .launch _ _ => isTrue trivial

/-- A plan without call nor launch, in its alternatives and in the bodies of its actions too: the domain of what is stated on one
invocation only (B4.6.1). -/
def Plan.CallFree : Plan Θ X → Prop
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => p.CallFree ∧ q.CallFree
  | .loop p | .block _ _ p | .scope _ p | .register _ p => p.CallFree
  | .call _ | .launch _ _ => False
  | .skip | .exit _ _ | .trap | .intro _ _ => True

instance Plan.instDecidableCallFree : (p : Plan Θ X) → Decidable p.CallFree
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q =>
    haveI := Plan.instDecidableCallFree p
    haveI := Plan.instDecidableCallFree q
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop p | .block _ _ p | .scope _ p | .register _ p => Plan.instDecidableCallFree p
  | .call _ | .launch _ _ => isFalse id
  | .skip | .exit _ _ | .trap | .intro _ _ => isTrue trivial

/-! ## Functions (B4.3, B4.5.1) -/

/-- A static shape has one root, its first element, and the parent of every other element is an earlier one
(S1 §71.1). -/
def UnitShape.OneRoot (s : UnitShape) : Prop :=
  s ≠ [] ∧ ∀ i ∈ List.range s.length, OptP ((s[i]?).bind (·.1)) (fun r => r < i) (i = 0)

instance (s : UnitShape) : Decidable s.OneRoot := by unfold UnitShape.OneRoot; infer_instance

/-- The parent of the element `i` of a static shape, if it has one. -/
def UnitShape.up (s : UnitShape) (i : Nat) : Option Nat := (s[i]?).bind (·.1)

/-- The elements of the shape whose parent is `j`, in their order. -/
def UnitShape.kids (s : UnitShape) (j : Nat) : List Nat := (List.range s.length).filter fun i => decide (s.up i = some j)

/-- `i` is a part of the element `j` of the shape, within `n` steps: `j` itself, or an element whose parent is a part of `j`. -/
def UnitShape.withinF (s : UnitShape) (j : Nat) : Nat → Nat → Bool
  | 0, i => decide (i = j)
  | n + 1, i => decide (i = j) || (s.up i).any (s.withinF j n)

/-- `i` is a part of the element `j` of the shape (S1 §40). -/
def UnitShape.within (s : UnitShape) (j i : Nat) : Bool := s.withinF j i i

/-- The element `i` of the shape is a leaf. -/
def UnitShape.leaf (s : UnitShape) (i : Nat) : Bool := decide (i < s.length) && (s.kids i).isEmpty

/-- The leaves of the shape under its element `k` (S1 §40). -/
def UnitShape.leavesOf (s : UnitShape) (k : Nat) : List Nat := (List.range s.length).filter fun i => s.leaf i && s.within k i

/-- The designations of a body are relative to its frame: `a` is its first root authority and `p` its first place, both
known at the entry only (B4.5.1). -/
def LVal.rebase (a p : Nat) : LVal → LVal
  | .data vs => .data vs
  | .desig b q => .desig (a + b) (p + q)
  | .desigs l => .desigs (l.map fun t => (a + t.1, p + t.2))

def Opd.rebase (a p : Nat) : Opd → Opd
  | .lit v => .lit (v.rebase a p)
  | o => o

def EndOp.rebase (a p : Nat) : EndOp → EndOp
  | .release d => .release (d.rebase a p)
  | .endV d => .endV (d.rebase a p)

def ScopeDecl.rebase (a p : Nat) (d : ScopeDecl) : ScopeDecl :=
  { d with unit := d.unit.map fun u => { u with prov := u.prov.rebase a p, owner := u.owner.rebase a p }
           ends := d.ends.map fun e => (e.1, e.2.rebase a p) }

def ActDecl.rebase (a p : Nat) (d : ActDecl) : ActDecl :=
  { d with prep := d.prep.map fun e => (e.1, e.2.rebase a p), region := d.region.rebase a p }

def Callee.rebase (a p : Nat) : Callee → Callee
  | .code f => .code f
  | .held d s => .held (d.rebase a p) s

def Call.rebase (a p : Nat) (c : Call) : Call :=
  { c with fn := c.fn.rebase a p, args := c.args.map fun e => (e.1, e.2.rebase a p), implicit := c.implicit.map (·.rebase a p)
           dest := c.dest.map (·.rebase a p) }

def MutexOp.map {α β : Type} (f : α → β) : MutexOp α → MutexOp β
  | .create m => .create (f m)
  | .acquire m s => .acquire (f m) s
  | .unlock m g => .unlock (f m) (f g)
  | .recover m => .recover (f m)

/-- The mutex value that an operation designates (S2 C12). -/
def MutexOp.value {α : Type} : MutexOp α → α
  | .create m | .acquire m _ | .unlock m _ | .recover m => m

/-- The operands of an operation on a mutex, in their order. -/
def MutexOp.opds {α : Type} : MutexOp α → List α
  | .create m | .acquire m _ | .recover m => [m]
  | .unlock m g => [m, g]

/-- The operation with its operands bound, if they are all. -/
def MutexOp.bound {α β : Type} (f : α → Option β) : MutexOp α → Option (MutexOp β)
  | .create m => (f m).map .create
  | .acquire m s => (f m).map (.acquire · s)
  | .unlock m g => (f m).bind fun m => (f g).map (.unlock m ·)
  | .recover m => (f m).map .recover

/-- The operands of a bound operation are the values of its operands. -/
theorem MutexOp.bound_opds {α β : Type} {f : α → Option β} {o : MutexOp α} {o' : MutexOp β} (h : o.bound f = some o') : ∀ d ∈ o'.opds, ∃ e ∈ o.opds, f e = some d := by
  intro d hd
  cases o with
  | unlock m g =>
    obtain ⟨m', hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨m, .head _, hm⟩
    · cases List.mem_singleton.1 hd; exact ⟨g, .tail _ (.head _), hg⟩
  | _ =>
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.1 h
    cases List.mem_singleton.1 hd; exact ⟨_, .head _, hm⟩

def Head.rebase (a p : Nat) : Head Θ X → Head Θ X
  | .value τ v => .value τ (v.rebase a p)
  | .pure f args => .pure f (args.map (·.rebase a p))
  | .readV d => .readV (d.rebase a p)
  | .follow d s => .follow (d.rebase a p) s
  | .write d e => .write (d.rebase a p) (e.rebase a p)
  | .endV d => .endV (d.rebase a p)
  | .observe d o => .observe (d.rebase a p) o
  | .store d o e => .store (d.rebase a p) o (e.rebase a p)
  | .rmw d o f args => .rmw (d.rebase a p) o f (args.map (·.rebase a p))
  | .cas d s f q e n => .cas (d.rebase a p) s f q (e.rebase a p) (n.rebase a p)
  | .join t => .join (t.rebase a p)
  | .derive d m => .derive (d.rebase a p) m
  | .release d => .release (d.rebase a p)
  | .split d rs => .split (d.rebase a p) (rs.map fun r => r.map (·.rebase a p))
  | .transfer s d => .transfer (s.rebase a p) (d.rebase a p)
  | .depend d x => .depend (d.rebase a p) (x.rebase a p)
  | .install x d => .install (x.rebase a p) (d.rebase a p)
  | .pin d => .pin (d.rebase a p)
  | .unpin d t => .unpin (d.rebase a p) (t.rebase a p)
  | .fin e => .fin (e.rebase a p)
  | .mutex o => .mutex (o.map (·.rebase a p))
  | .ext x args => .ext x (args.map (·.rebase a p))

/-- The body of a function in the frame whose first root authority is `a` and first place is `p` (B4.5.1): each literal
designation is taken there. No absolute identity is written in a body, so two activations of one function, recursive or
not, have their own places and authorities. -/
def Plan.rebase (a p : Nat) : Plan Θ X → Plan Θ X
  | .skip => .skip
  | .op h x q r => .op (h.rebase a p) x (q.rebase a p) (r.rebase a p)
  | .seq q r => .seq (q.rebase a p) (r.rebase a p)
  | .cond t q r => .cond (t.rebase a p) (q.rebase a p) (r.rebase a p)
  | .loop q => .loop (q.rebase a p)
  | .block ℓ x q => .block ℓ x (q.rebase a p)
  | .exit w o => .exit w (o.map (·.rebase a p))
  | .trap => .trap
  | .scope d q => .scope (d.rebase a p) (q.rebase a p)
  | .intro x o => .intro x (o.rebase a p)
  | .register d q => .register (d.rebase a p) (q.rebase a p)
  | .edge w q r => .edge w (q.rebase a p) (r.rebase a p)
  | .call c => .call (c.rebase a p)
  | .launch c x => .launch (c.rebase a p) x

/-- The private schema of a function (B4.5.1; B2.1.4; B2.2.1, `LocalPlaceSchema`): the content by which the local provider is
initialized, the number of the owner slots, the names of the parameters and of the implicit accesses in the declared
order, that of the place where the result is prepared, the other places of the frame with their names, and the target of
the returns of the body. Provider and slots have no name in the body. -/
structure Schema where
  cell : Nat := 0
  slots : Nat := 0
  params : List Nat := []
  implicit : List Nat := []
  result : Nat := 0
  locals : List (Nat × UnitShape) := []
  ret : Nat := 0
deriving DecidableEq, Repr

/-- A function: its name, its public signature, its private schema and its body (B4.3). `decode` is the pure operation that its
channel declares to discriminate the result (B5.1.1; B1.4.6): a part of the public interface, apart from `sig` because it is one
of the operations of the contracts. -/
structure Func (Θ : Contracts) (X : Type) where
  name : Nat
  sig : Sig
  schema : Schema := {}
  body : Plan Θ X
  decode : Option Θ.PureOp := none

namespace Func
variable (g : Func Θ X)

/-- The locals that receive the operands passed by value, in the declared order (B4.4.1). -/
def homes : List UnitShape := (g.sig.params.filter (·.mode.byValue)).map (·.shape)

/-- The places of the frame, each a root with its parts (B4.5.1): the provider, the owner slots, the locals of the
parameters, the place of the result, and the other ones. -/
def parts : List UnitShape :=
  [(none, 0)] :: (List.replicate g.schema.slots [(none, 0)] ++ (g.homes ++ (g.sig.result.toList ++ g.schema.locals.map (·.2))))

/-- The shapes `l` one after the other, the first one at the element `n`. -/
def joined : Nat → List UnitShape → UnitShape
  | _, [] => []
  | n, s :: l => s.map (fun e => (e.1.map (n + ·), e.2)) ++ joined (n + s.length) l

/-- The shape of the locals that the O6 of a call creates (S1 §72). -/
def frame : UnitShape := joined 0 g.parts

/-- The first element of the `k`-th place of the frame. -/
def place (k : Nat) : Nat := ((g.parts.take k).map List.length).sum

/-- The designation of the `k`-th place of the frame through its root authority, in the frame that starts at `a` and
`p`. -/
def designate (a p k : Nat) : LVal := .desig (a + k) (p + g.place k)

/-- The ranks of the local of the parameter `i`, of the place of the result and of the `j`-th other place. -/
def home (i : Nat) : Nat := 1 + g.schema.slots + ((g.sig.params.take i).filter (·.mode.byValue)).length
def stage : Nat := 1 + g.schema.slots + g.homes.length
def localAt (j : Nat) : Nat := g.stage + g.sig.result.toList.length + j

/-- What the body reads under the name of the parameter `i` (B4.4.1): its local if it is passed by value, the yielded
designation otherwise. -/
def value (a p : Nat) (t : Entering) (i : Nat) : Option LVal := (g.sig.params[i]?).bind fun q =>
  if q.mode.byValue then some (g.designate a p (g.home i)) else (t.args.find? (·.1 = i)).map (·.2)

/-- The names of the body with their values at the entry (B4.5.1): the parameters, the implicit accesses, the place of the
result and the other places. -/
def names (a p : Nat) (t : Entering) : List (Nat × LVal) :=
  (g.schema.params.zipIdx.filterMap fun n => (g.value a p t n.2).map (n.1, ·)) ++
    ((g.schema.implicit.zip t.implicit).map (fun n => (n.1, .desig n.2.1 n.2.2)) ++
      ((g.sig.result.toList.map fun _ => (g.schema.result, g.designate a p g.stage)) ++
        g.schema.locals.zipIdx.map fun n => (n.1.1, g.designate a p (g.localAt n.2))))

/-- The bindings of the callee at its entry (B4.5.1). The internal places and the authority of the result have none. -/
def env (a p : Nat) (t : Entering) : Env := install (fun _ => none) (g.names a p t)

/-- The installation of one written operand (B4.4.1, B4.5.2): an O4 to its local for a direct move, an O10 for a copy, and
nothing for an access, whose authority is the parameter itself. -/
def installs (a p : Nat) (v : Nat × LVal) : Plan Θ X := match (g.sig.params[v.1]?).map Param.mode with
  | some .move => .op (.transfer (.lit v.2) (.lit (g.designate a p (g.home v.1)))) none .skip .skip
  | some .copy => .op (.write (.lit (g.designate a p (g.home v.1))) (.lit v.2)) none .skip .skip
  | _ => .skip

/-- The prologue of an activation (B4.5.1–3), generated in the new frame: the initialization of the provider by O10, then
the installation of the written operands in the textual order of the site. No request is merged. -/
def prologue (a p : Nat) (t : Entering) : Plan Θ X :=
  .seq (.op (.write (.lit (.desig a p)) (.lit (.data [g.schema.cell]))) none .skip .skip)
    (t.args.foldr (fun v q => .seq (g.installs a p v) q) .skip)

/-- What an activation evaluates (B4.5.1, B4.6.1): the prologue, then the body, whose returns end the block of its label. -/
def code (a p : Nat) (t : Entering) : Plan Θ X :=
  .seq (g.prologue a p t) (.block g.schema.ret none (g.body.rebase a p))

/-- What the initial frame of a created context evaluates (B7.3, B7.5): the initialization of its provider, then the body. The operands are installed by the creation itself:
the yielded authorities are the parameters, and each value is in its local by its transfer of C5. The prologue makes no second transfer. -/
def served (a p : Nat) : Plan Θ X := g.code a p ⟨[], [], none⟩

/-- The delivery that an activation owes (B4.6.1): none without a result. -/
def delivery (a p : Nat) (t : Entering) : Option Delivery := g.sig.result.bind fun _ => t.dest.map fun d =>
  ⟨a + g.stage, p + g.place g.stage, d.1, d.2⟩

/-- The formation of a function (B4.3; B2.6.1): the schema names each parameter and each implicit access once, each place of
the frame is a root with its parts, and the body has no target outside itself but that of its returns. -/
def Formed : Prop :=
  g.schema.params.length = g.sig.params.length ∧ g.schema.implicit.length = g.sig.implicit.length ∧
    (g.schema.params ++ g.schema.implicit ++ (g.sig.result.toList.map fun _ => g.schema.result) ++
      g.schema.locals.map (·.1)).Nodup ∧
    (∀ s ∈ g.parts, s.OneRoot) ∧ g.body.Formed [g.schema.ret] false

instance : Decidable g.Formed := by unfold Formed; infer_instance

end Func

end

/-- The resolved declarations of a program (B1.1.1–3, B1.6): the statics and their declared initial
contents (S1 §47), those of the ordinary leaves, which `V` receives, and those of the leaves of the classes `Atomic` and `Synchronized`, none by default (`initObs`); the rights that the boot control derives and yields, the locals and the plan of
the declared user code, and the values and designations it receives; the functions that a call can name (B4.3),
none by default; and the status that the entry delivers to the base (B1.6; B5.9.1), none by default: the place of the entry where it is
prepared, with its root authority, and its destination in the base, with the authority that the boot control has derived for it and
yielded at the O6. -/
structure Program (Θ : Contracts) (X : Type) where
  statics : Statics
  initV : Content
  initObs : Content := fun _ => none
  prep : List (Nat × List Nat × Mode) := []
  params : List Nat := []
  locals : LocalShape := []
  entryEnv : Env := fun _ => none
  entry : Plan Θ X
  funs : List (Func Θ X) := []
  status : Option Status := none

section
variable {Θ : Contracts} {X : Type}

/-- The function named `f` (B4.4.1): the only one of this name, if it is formed. An absent or ambiguous name and a function
that is not formed resolve to nothing. -/
def Program.resolve (P : Program Θ X) (f : Nat) : Option (Func Θ X) :=
  match P.funs.filter fun g => decide (g.name = f) with
  | [g] => if g.Formed then some g else none
  | _ => none

/-- The function that a call designates under the bindings of its caller (B4.4.1; B6.6.2, step 1; B6.14.1): absent if the designation is no name of a formed function, or if this function has another signature than the one presented. -/
def Program.select (P : Program Θ X) (env : Env) (f : Callee) : Option (Func Θ X) :=
  (f.target env).bind fun n => (P.resolve n).bind fun g => if f.presents g.sig then some g else none

@[simp] theorem select_code {P : Program Θ X} {env : Env} {f : Nat} : P.select env (.code f) = P.resolve f := by
  show (P.resolve f).bind (fun g => if (Callee.code f).presents g.sig then some g else none) = _
  cases P.resolve f with
  | none => rfl
  | some g => exact ite_eq_left trivial

/-- The resolved call of a prepared head under the bindings of its caller (B4.4.1–2). It is absent on a formation error, and on a selection that finds no function: no
request is formed, which is neither a rejection nor a failure (B1.2). -/
def Program.entering (P : Program Θ X) (env : Env) (c : Call) : Option (Func Θ X × Entering) :=
  (P.select env c.fn).bind fun g => (c.bound env).bind fun t => if t.Fits g.sig then some (g, t) else none

/-- A resolved function is a declared one with this name, and the only one; it is formed. -/
theorem resolve_some {P : Program Θ X} {f : Nat} {g : Func Θ X} (h : P.resolve f = some g) :
    g ∈ P.funs ∧ g.name = f ∧ g.Formed ∧ ∀ g' ∈ P.funs, g'.name = f → g' = g := by
  unfold Program.resolve at h
  split at h
  · rename_i g' hf
    split at h
    · cases h
      have hm : ∀ x, x ∈ P.funs ∧ x.name = f ↔ x = g := fun x => by
        have : x ∈ P.funs.filter (fun g => decide (g.name = f)) ↔ x = g := by rw [hf]; simp
        simpa using this
      exact ⟨((hm g).2 rfl).1, ((hm g).2 rfl).2, by assumption, fun g' h₁ h₂ => (hm g').1 ⟨h₁, h₂⟩⟩
    · cases h
  · cases h

/-- What a selection gives: the function that has the designated name, with the presented signature. -/
theorem select_some {P : Program Θ X} {env : Env} {f : Callee} {g : Func Θ X} : P.select env f = some g ↔ f.target env = some g.name ∧ P.resolve g.name = some g ∧ f.presents g.sig := by
  unfold Program.select
  constructor
  · intro h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g', hg, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; obtain rfl := (resolve_some hg).2.1; exact ⟨hn, hg, by assumption⟩
    · cases h
  · rintro ⟨h₁, h₂, h₃⟩
    rw [h₁, Option.bind_some, h₂, Option.bind_some, ite_eq_left h₃]

/-- The operands of a launch agree with the signature (B7.3; B4.4.1): as those of a call, but each written operand is a designation, that of the staging place for a copy, and there is
neither result nor destination: the initial function of a context has no implicit channel of return (B7.11). -/
def Entering.Boards (t : Entering) (g : Sig) : Prop :=
  (t.args.map (·.1)).Perm (List.range g.params.length) ∧ (∀ v ∈ t.args, v.2.desig?.isSome) ∧
    t.implicit.length = g.implicit.length ∧ t.dest = none ∧ g.result = none ∧ g.endSelf = false

instance (t : Entering) (g : Sig) : Decidable (t.Boards g) := by unfold Entering.Boards; infer_instance

/-- The authority that a written operand of a launch yields (B7.3, table): that of an access; a value is transferred. -/
def Sig.lends (g : Sig) (v : Nat × LVal) : Option Nat :=
  (g.params[v.1]?).bind fun q => if q.mode.byValue then none else v.2.desig?.map (·.1)

/-- The authorities that a launch yields (B7.5, phase 3): those of the accesses in the textual order, then the implicit ones. -/
def Entering.lent (t : Entering) (g : Sig) : List Nat := t.args.filterMap g.lends ++ t.implicit.map (·.1)

/-- The transfers of a launch in the textual order (B7.5, phase 2): the authority through which the source is exercised, the source, and the element of the frame where the local of the
parameter starts. -/
def Func.moves (g : Func Θ X) (t : Entering) : List (Nat × Nat × Nat) := t.args.filterMap fun v =>
  (g.sig.params[v.1]?).bind fun q => if q.mode.byValue then v.2.desig?.map fun d => (d.1, d.2, g.place (g.home v.1)) else none

/-- The request of a prepared launch (B7.3, step 4; S2 C4, C5). -/
def Func.departs (g : Func Θ X) (t : Entering) : Demand Θ := .launch (t.lent g.sig) g.frame (g.moves t)

/-- The resolved launch of a prepared head under the bindings of its creator (B7.3), absent on a formation error, as `Program.entering`. -/
def Program.launching (P : Program Θ X) (env : Env) (c : Call) : Option (Func Θ X × Entering) :=
  (P.select env c.fn).bind fun g => (c.bound env).bind fun t => if t.Boards g.sig then some (g, t) else none

/-- What a resolved call gives (B4.4.1): the function, the bound operands and their agreement with the signature. -/
theorem entering_some {P : Program Θ X} {env : Env} {c : Call} {t : Func Θ X × Entering} :
    P.entering env c = some t ↔ P.select env c.fn = some t.1 ∧ c.bound env = some t.2 ∧ t.2.Fits t.1.sig := by
  unfold Program.entering
  constructor
  · intro h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact ⟨hg, hu, by assumption⟩
    · cases h
  · rintro ⟨h₁, h₂, h₃⟩
    rw [h₁, Option.bind_some, h₂, Option.bind_some, ite_eq_left h₃]

/-- What a resolved launch gives (B7.3): the function, the bound operands and their agreement with the signature. -/
theorem launching_some {P : Program Θ X} {env : Env} {c : Call} {t : Func Θ X × Entering} :
    P.launching env c = some t ↔ P.select env c.fn = some t.1 ∧ c.bound env = some t.2 ∧ t.2.Boards t.1.sig := by
  unfold Program.launching
  constructor
  · intro h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact ⟨hg, hu, by assumption⟩
    · cases h
  · rintro ⟨h₁, h₂, h₃⟩
    rw [h₁, Option.bind_some, h₂, Option.bind_some, ite_eq_left h₃]

/-- The request of an invocation whose body is complete (B4.6.1, steps 3 and 4): the O4 of its result, once, then its O7. The
control reads no state: it issues the O4 whether its place is prepared or not. -/
def Invocation.request (I : Invocation) : Demand Θ :=
  match I.due, I.sent with
  | some t, false => .transfer t.a t.p t.r t.d
  | _, _ => .exit

/-- The request of the entry whose code is complete (B1.6; B4.6.1, steps 3 and 4; B5.9.1): the O4 of its status if it declares one, and
its O7 otherwise. The O7 follows the O4 in the phase `delivered`. -/
def Program.epilogue (P : Program Θ X) : Demand Θ := match P.status with
  | some t => .transfer t.a t.p t.r t.d
  | none => .bootExit

/-- Without a status the epilogue is the O7 of the entry (B1.6). -/
theorem epilogue_none {P : Program Θ X} (h : P.status = none) : P.epilogue = .bootExit := by unfold Program.epilogue; rw [h]

theorem epilogue_cases (P : Program Θ X) : P.status = none ∧ P.epilogue = .bootExit ∨
    ∃ t, P.status = some t ∧ P.epilogue = .transfer t.a t.p t.r t.d := by
  unfold Program.epilogue
  cases P.status with
  | none => exact .inl ⟨rfl, rfl⟩
  | some t => exact .inr ⟨t, rfl, rfl⟩

/-- The epilogue is neither the O6 nor the O7 of a call. -/
theorem epilogue_not_call (P : Program Θ X) : (∀ ps s, P.epilogue ≠ .enter ps s) ∧ P.epilogue ≠ .exit := by
  rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, -, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩

/-- The body of a deferred action for the closing that follows the edge `v` (B3.5.5; B5.6.2): each placement
by edge keeps its alternative for `v`. The body of an action registered inside belongs to another
closing. -/
def Plan.atEdge (v : Option Way) : Plan Θ X → Plan Θ X
  | .op h x p q => .op h x (p.atEdge v) (q.atEdge v)
  | .seq p q => .seq (p.atEdge v) (q.atEdge v)
  | .cond t p q => .cond t (p.atEdge v) (q.atEdge v)
  | .loop p => .loop (p.atEdge v)
  | .block ℓ x p => .block ℓ x (p.atEdge v)
  | .scope d p => .scope d (p.atEdge v)
  | .edge w p q => if v = w then p.atEdge v else q.atEdge v
  | p => p

/-- A plan without placement by edge: its actions issue the same requests on every closing edge. -/
def Plan.Uniform : Plan Θ X → Prop
  | .op _ _ p q | .seq p q | .cond _ p q => p.Uniform ∧ q.Uniform
  | .loop p | .block _ _ p | .scope _ p | .register _ p => p.Uniform
  | .edge _ _ _ => False
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => True

/-- The uniform case (B2.8.1): a body without placement by edge is the same on every edge. -/
theorem Plan.atEdge_uniform (v : Option Way) : ∀ {p : Plan Θ X}, p.Uniform → p.atEdge v = p
  | .op _ _ _ _, h | .seq _ _, h | .cond _ _ _, h => by
    simp only [Plan.atEdge, atEdge_uniform v h.1, atEdge_uniform v h.2]
  | .loop p, h => congrArg Plan.loop (atEdge_uniform (p := p) v h)
  | .block ℓ x p, h => congrArg (Plan.block ℓ x) (atEdge_uniform (p := p) v h)
  | .scope d p, h => congrArg (Plan.scope d) (atEdge_uniform (p := p) v h)
  | .register _ _, _ | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ | .call _, _ | .launch _ _, _ => rfl

/-- The request of an end of rights (B2.8.1, step 3). -/
def EndOp.request (env : Env) : EndOp → Option (Demand Θ)
  | .release d => ((d.eval env).bind LVal.desig?).map fun t => .release t.1
  | .endV d => ((d.eval env).bind LVal.desig?).map fun t => .endV t.2

/-- The request of an operation head from the bound operands (B1.1.7). It is absent when an operand is
not bound or does not have the sort that the head expects: no request is formed. -/
def Head.request (env : Env) : Head Θ X → Option (Req Θ X)
  | .value τ v => some (.core (.value τ v))
  | .pure f args => (evalAll env args).map fun vs => .core (.pure f vs)
  | .readV d => ((d.eval env).bind LVal.desig?).map fun t => .core (.readV t.1 t.2)
  | .follow d s => ((d.eval env).bind LVal.desig?).map fun t => .core (.follow t.1 t.2 s)
  | .write d e => ((d.eval env).bind LVal.desig?).bind fun t =>
      ((e.eval env).bind LVal.data?).map fun vs => .core (.write t.1 t.2 vs)
  | .endV d => ((d.eval env).bind LVal.desig?).map fun t => .core (.endV t.2)
  | .observe d ord => ((d.eval env).bind LVal.desig?).map fun t => .core (.observe t.1 t.2 ord)
  | .store d ord e => ((d.eval env).bind LVal.desig?).bind fun t =>
      ((e.eval env).bind LVal.data?).map fun vs => .core (.store t.1 t.2 ord vs)
  | .rmw d ord f args => ((d.eval env).bind LVal.desig?).bind fun t =>
      (evalAll env args).map fun vs => .core (.rmw t.1 t.2 ord f vs)
  | .cas d s f q e n => ((d.eval env).bind LVal.desig?).bind fun t =>
      ((e.eval env).bind LVal.one?).bind fun ve =>
        ((n.eval env).bind LVal.one?).map fun vn => .core (.cas t.1 t.2 s f q ve vn)
  | .join t => ((t.eval env).bind LVal.one?).map fun d => .core (.join d)
  | .derive d m => ((d.eval env).bind LVal.desig?).map fun t => .core (.derive t.1 t.2 m)
  | .release d => ((d.eval env).bind LVal.desig?).map fun t => .core (.release t.1)
  | .split d rs => ((d.eval env).bind LVal.desig?).bind fun t =>
      (regionsOf env rs).map fun ps => .core (.split t.1 t.2 ps)
  | .transfer s d => ((s.eval env).bind LVal.desig?).bind fun t =>
      ((d.eval env).bind LVal.desig?).map fun u => .core (.transfer t.1 t.2 u.1 u.2)
  | .depend d x => ((d.eval env).bind LVal.desig?).bind fun t =>
      ((x.eval env).bind LVal.desig?).map fun u => .core (.depend t.1 t.2 u.1)
  | .install x d => ((x.eval env).bind LVal.desig?).bind fun u =>
      ((d.eval env).bind LVal.desig?).map fun t => .core (.install u.1 t.1 t.2)
  | .pin d => ((d.eval env).bind LVal.desig?).map fun t => .core (.pin t.1 t.2)
  | .unpin d o => ((d.eval env).bind LVal.desig?).bind fun t =>
      ((o.eval env).bind LVal.one?).map fun n => .core (.unpin t.1 t.2 n)
  | .fin e => (e.request env).map .core
  | .mutex o => (o.bound fun d => (d.eval env).bind LVal.desig?).map fun o => .core (.mutex o)
  | .ext x args => (evalAll env args).map fun vs => .ext x vs

/-- The heads of the forms of B1.4 and of B1.7: all but the authority operations O1–O5, O8, O15 and O16 in
user code, the read of a pointer field, the inserted ends of rights and the operations of a mutex. -/
def Head.Basic : Head Θ X → Prop
  | .follow _ _ | .derive _ _ | .release _ | .split _ _ | .transfer _ _ | .depend _ _ | .install _ _ | .pin _
  | .unpin _ _ | .fin _ | .mutex _ => False
  | _ => True

/-- The plans of B1.2 and B1.7 alone: no scope, no deferred action, no authority operation, no call, no launch, and
ordinary transfers. -/
def Plan.Basic : Plan Θ X → Prop
  | .skip | .trap => True
  | .op h _ alt fail => h.Basic ∧ alt.Basic ∧ fail.Basic
  | .seq p q | .cond _ p q => p.Basic ∧ q.Basic
  | .loop p | .block _ _ p => p.Basic
  | .exit w _ => w = (w.target : Way)
  | .scope _ _ | .intro _ _ | .register _ _ | .edge _ _ _ | .call _ | .launch _ _ => False

/-- The request of the automatic O14 of a unit (B2.1.4). -/
def UnitDecl.request (env : Env) (u : UnitDecl) : Option (Demand Θ) :=
  ((u.prov.eval env).bind LVal.desig?).bind fun t =>
    ((u.owner.eval env).bind LVal.desig?).map fun o => .alloc t.2 o.2 u.shape

/-- What a closing by `w` has to do before its O13 (B2.8.1, steps 2 and 3; B5.6.1–2), for the scope or
region `d`, whose unit is created or not, with the registered occurrences `acts`, the last one first:
each occurrence in this order if the reason selects it, and the ends that the plan designates before the
first one, after each of them, after the last one, and before the O13 of a created unit. An action that
the reason does not select contributes no body. -/
def ScopeDecl.toClose (d : ScopeDecl) (created : Bool) (acts : List (Action Θ X)) (w : Option Way) :
    List (Todo Θ X) :=
  (d.endsAt w .start).map .fin ++
    acts.flatMap (fun a => (if a.decl.selected (reasonOf w) then [.act a] else []) ++
      (d.endsAt w (.after a.decl.site)).map .fin) ++
    (d.endsAt w .last).map .fin ++
    if created then (d.endsAt w .free).map .fin else []

/-- What a closing of the activation `A` by `w` has to do before its O13 (B2.8.1; B5.6.1–2). -/
def Activation.agenda (A : Activation Θ X) (w : Option Way) : List (Todo Θ X) :=
  A.decl.toClose A.unit.isSome A.acts w

/-- `Request(q_c)` (B1.1.7): the request of a private control under the resolved declarations `P`. It
reads neither the shared components, nor another control, nor an event graph (B1.4.1), as its type
shows. It is absent when the next step of the control is local, when the control has none, or when no
request is formed. The boot control issues the declared preparations, then O6, and O7 once the user
code has completed (B1.6), after the delivery of its status if it declares one (B5.9.1). The control issues the O14 of a unit at the entry of its activation (B2.2.1), the
ends of rights of a closing, and the O13 of a created unit once the rest of the closing is done,
whatever the state of its leaves (B2.1.5; B2.8.1, step 4). A prepared call issues the O6 of its function (B4.4.2), and the
end of an invocation its delivery and its O7 (B4.6.1). A prepared launch issues its creation (B7.3), and the control of a created
context, once its body and its closings are done without a nested frame, its C7 (B7.11). -/
def request (P : Program Θ X) (q : Ctl Θ X) : Option (Req Θ X) :=
  match q.phase, q.cur, q.kont with
  | .prep n, _, _ => match P.prep[n]? with
    | some (src, region, m) => some (.core (.bootDerive src region m))
    | none => some (.core (.bootEnter P.params P.locals))
  | .entry, .run .skip, [] => some (.core P.epilogue)
  | .delivered, .run .skip, [] => some (.core .bootExit)
  | .body, .run .skip, [] => some (.core .finish)
  | .entry, .run .skip, .frame I :: _ | .body, .run .skip, .frame I :: _ => some (.core I.request)
  | .entry, .run (.call c), _ | .body, .run (.call c), _ =>
      (P.entering q.env c).map fun t => .core (.enter (t.2.ceded t.1.sig) t.1.frame)
  | .entry, .run (.launch c _), _ | .body, .run (.launch c _), _ =>
      (P.launching q.env c).map fun t => .core (t.1.departs t.2)
  | .entry, .run (.op h _ _ _), _ | .body, .run (.op h _ _ _), _ => h.request q.env
  | .entry, .opening A _, _ | .body, .opening A _, _ =>
      (A.decl.unit.bind (·.request q.env)).map .core
  | .entry, .close _ _ (.fin e :: _), _ | .body, .close _ _ (.fin e :: _), _ =>
      (e.request q.env).map .core
  | .entry, .close _ A [], _ | .body, .close _ A [], _ =>
      A.unit.map fun u => .core (.free u.root u.auth)
  | _, _, _ => none

/-- An element of the enriched history (B1.1.8–9): a local control step, an operation with its request,
its actual observation, the inherited labels it projects to and the identity of the context whose
control it installs, if any (B1.1.7: the correspondence of fresh names), a declared failure, the
record of completion (B1.6), or a defined global stop (B1-D01): that of a `trap` that the plan executes, or the exhaustion of
the stack before the O6 of a call (B5.7.1). A step of a compound form is one
producing phase. -/
inductive Act (Θ : Contracts) (X : Type) where
  | tau (c : Nat)
  | op (c : Nat) (r : Req Θ X) (o : Obs) (lbls : List Label) (new : Option Nat)
  | failed (c : Nat) (r : Req Θ X) (lbls : List Label)
  | complete
  | trap (c : Nat)
  | exhausted (c : Nat)

/-- The inherited labels of an element of the enriched history (B1.1.8–9). -/
def Act.labels : Act Θ X → List Label
  | .op _ _ _ lbls _ => lbls
  | .failed _ _ lbls => lbls
  | _ => []

/-- The public authority history (B1.1.8–9): the projection of the enriched history to the inherited
transitions. Local steps, the record of completion and stops project to no transition. -/
def publicHistory (h : List (Act Θ X)) : List Label := h.flatMap Act.labels

theorem publicHistory_append (h h' : List (Act Θ X)) :
    publicHistory (h ++ h') = publicHistory h ++ publicHistory h' := by
  simp [publicHistory]

end

end Ern.ControlFlow
