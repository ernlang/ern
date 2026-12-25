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

/-- The passive designation carried by a local value (B1.1.4). -/
def LVal.desig? : LVal → Option (Nat × Nat)
  | .desig a p => some (a, p)
  | .data _ | .desigs _ => none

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

section
variable (Θ : Contracts) (X : Type)

/-- The requests of the represented operations, with their operands bound (B1.1.7, B1.4). A
designation is the pair of the exercised authority `a` and the place `p`; the region is resolved
against the current state at the operation (`Eval.region`).

* `value`, `pure`: the forms `value` and `local` (B1.7);
* `readV`, `write`, `endV`: O9, O10 and O12 on ordinary contents (B1.4.2–5);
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
* `bootDerive`, `bootEnter`, `bootExit`: O1, O6 and O7 issued by the boot control only (B1.6). -/
inductive Demand where
  | value (τ : Θ.LTy) (v : LVal)
  | pure (f : Θ.PureOp) (args : List LVal)
  | readV (a p : Nat)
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
  the placement inserts: the registration and its captures are shared. -/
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

section
variable (Θ : Contracts) (X : Type)

/-- A private continuation (B1.1.1–3). `scope A` is the end of the body of the activation `A`;
`closing w v A a t` is a closing of `A` by `w`, with the payload `v` and the rest `t` to do, suspended while
the deferred action `a` runs (B2.7.3; B5.6.2). -/
inductive Kont where
  | seq (q : Plan Θ X)
  | loop (p : Plan Θ X)
  | block (ℓ : Nat) (x : Option Nat)
  | scope (A : Activation Θ X)
  | closing (w : Option Way) (v : Option LVal) (A : Activation Θ X) (a : Action Θ X)
      (t : List (Todo Θ X))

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
`entry`, the declared user code runs in the child frame; `returned`, the entry epilogue is done and
the base has resumed; `completed`, completion is recorded. -/
inductive Phase where
  | prep (n : Nat)
  | entry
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

/-- The resolved declarations of a program (B1.1.1–3, B1.6): the statics and their declared initial
contents (S1 §47), the rights that the boot control derives and yields, the locals and the plan of
the declared user code, and the values and designations it receives. -/
structure Program (Θ : Contracts) (X : Type) where
  statics : Statics
  initV : Content
  prep : List (Nat × List Nat × Mode) := []
  params : List Nat := []
  locals : LocalShape := []
  entryEnv : Env := fun _ => none
  entry : Plan Θ X

section
variable {Θ : Contracts} {X : Type}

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
  | .skip | .exit _ _ | .trap | .intro _ _ => True

/-- The uniform case (B2.8.1): a body without placement by edge is the same on every edge. -/
theorem Plan.atEdge_uniform (v : Option Way) : ∀ {p : Plan Θ X}, p.Uniform → p.atEdge v = p
  | .op _ _ _ _, h | .seq _ _, h | .cond _ _ _, h => by
    simp only [Plan.atEdge, atEdge_uniform v h.1, atEdge_uniform v h.2]
  | .loop p, h => congrArg Plan.loop (atEdge_uniform (p := p) v h)
  | .block ℓ x p, h => congrArg (Plan.block ℓ x) (atEdge_uniform (p := p) v h)
  | .scope d p, h => congrArg (Plan.scope d) (atEdge_uniform (p := p) v h)
  | .register _ _, _ | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ => rfl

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
  | .ext x args => (evalAll env args).map fun vs => .ext x vs

/-- The heads of the forms of B1.4 and of B1.7: all but the authority operations O1–O5, O8, O15 and O16 in
user code, and the inserted ends of rights. -/
def Head.Basic : Head Θ X → Prop
  | .derive _ _ | .release _ | .split _ _ | .transfer _ _ | .depend _ _ | .install _ _ | .pin _
  | .unpin _ _ | .fin _ => False
  | _ => True

/-- The plans of B1.2 and B1.7 alone: no scope, no deferred action, no authority operation, and ordinary
transfers. -/
def Plan.Basic : Plan Θ X → Prop
  | .skip | .trap => True
  | .op h _ alt fail => h.Basic ∧ alt.Basic ∧ fail.Basic
  | .seq p q | .cond _ p q => p.Basic ∧ q.Basic
  | .loop p | .block _ _ p => p.Basic
  | .exit w _ => w = (w.target : Way)
  | .scope _ _ | .intro _ _ | .register _ _ | .edge _ _ _ => False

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
code has completed (B1.6). The control issues the O14 of a unit at the entry of its activation (B2.2.1), the
ends of rights of a closing, and the O13 of a created unit once the rest of the closing is done,
whatever the state of its leaves (B2.1.5; B2.8.1, step 4). -/
def request (P : Program Θ X) (q : Ctl Θ X) : Option (Req Θ X) :=
  match q.phase, q.cur, q.kont with
  | .prep n, _, _ => match P.prep[n]? with
    | some (src, region, m) => some (.core (.bootDerive src region m))
    | none => some (.core (.bootEnter P.params P.locals))
  | .entry, .run .skip, [] => some (.core .bootExit)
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
record of completion (B1.6), or a defined global stop (B1-D01). A step of a compound form is one
producing phase. -/
inductive Act (Θ : Contracts) (X : Type) where
  | tau (c : Nat)
  | op (c : Nat) (r : Req Θ X) (o : Obs) (lbls : List Label) (new : Option Nat)
  | failed (c : Nat) (r : Req Θ X) (lbls : List Label)
  | complete
  | trap (c : Nat)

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
