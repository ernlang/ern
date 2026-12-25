import Ern.ControlFlow.Interface

/-!
# Plans, private control and requests; histories (B1.1.1–3, B1.1.7–9)

* the operands, operation heads and plans of the represented forms (B1.4.1, B1.7);
* the private control `q_c` (`Ctl`, B1.1.1–3) and the function `request` (B1.1.7);
* the enriched history and its public projection (B1.1.8–9).

A plan is the result of elaboration (B1.7, first judgment). Calls, actions and creation enter only as
the extension head `Head.ext`, whose relations are declared by an interface (`Machine.Ext`; B1.7, last
row); the plan syntax gives them no rule. Names of local bindings are numbers.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The local bindings of a control (B1.1.1–3: intermediate results). -/
abbrev Env := Nat → Option LVal

/-- An operand (B1.1.7): a literal, or a local binding. -/
inductive Opd where
  | lit (v : LVal)
  | var (x : Nat)
deriving DecidableEq, Repr

/-- The value of an operand, if it is bound (B1.1.7). -/
def Opd.eval (env : Env) : Opd → Option LVal
  | .lit v => some v
  | .var x => env x

/-- The values of the operands, if all are bound (B1.1.7). -/
def evalAll (env : Env) : List Opd → Option (List LVal)
  | [] => some []
  | o :: os => (o.eval env).bind fun v => (evalAll env os).map (v :: ·)

/-- The passive designation carried by a local value (B1.1.4). -/
def LVal.desig? : LVal → Option (Nat × Nat)
  | .desig a p => some (a, p)
  | .data _ => none

/-- The passive data carried by a local value (B1.1.4). -/
def LVal.data? : LVal → Option (List Nat)
  | .data vs => some vs
  | .desig _ _ => none

/-- The single number carried by a local value (B1.1.4): a scalar, or a context identity. -/
def LVal.one? : LVal → Option Nat
  | .data [n] => some n
  | _ => none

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
  | bootDerive (src : Nat) (region : List Nat) (m : Mode)
  | bootEnter (ps : List Nat) (ls : LocalShape)
  | bootExit

/-- An operation request (B1.1.7): a represented operation, or a phase of a declared compound form
(B1.7, last row). -/
inductive Req where
  | core (r : Demand Θ)
  | ext (x : X) (args : List LVal)

/-- The operation heads of a plan (B1.4.1, B1.7), with their operands. -/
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
  | ext (x : X) (args : List Opd)

/-- The plans of the represented forms (B1.2, B1.7):

* `op h x alt fail`: the operation `h`; on the normal edge its result is bound to `x` and the local
  continuation follows; `alt` is the continuation of the failure branch of a legal CAS, which binds
  the observed value to `x`; `fail` is the continuation of a declared recoverable failure, which
  binds nothing (B1.2);
* `seq`, `cond`, `loop`: the rows Sequence, Conditional and Repetition of B1.7; a repetition ends
  only by a transfer;
* `block ℓ x p`: the target of the transfers to `ℓ` of `p`, which binds their payload to `x`;
* `exit ℓ o`: `transfer(ℓ, o)` (B1.2);
* `trap`: the defined global stop (B1-D01). -/
inductive Plan where
  | skip
  | op (h : Head Θ X) (x : Option Nat) (alt fail : Plan)
  | seq (p q : Plan)
  | cond (t : Opd) (p q : Plan)
  | loop (p : Plan)
  | block (ℓ : Nat) (x : Option Nat) (p : Plan)
  | exit (ℓ : Nat) (o : Option Opd)
  | trap

/-- A private continuation (B1.1.1–3). -/
inductive Kont where
  | seq (q : Plan Θ X)
  | loop (p : Plan Θ X)
  | block (ℓ : Nat) (x : Option Nat)

/-- The active evaluation of a control (B1.1.1–3): a plan, or a structured transfer in progress
towards its target (B1.2). -/
inductive Cur where
  | run (p : Plan Θ X)
  | leave (ℓ : Nat)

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
progress, its active evaluation and its continuations. The pending request is a function of these
components (`request`; B1.1.7). -/
structure Ctl (Θ : Contracts) (X : Type) where
  phase : Phase
  env : Env
  pay : Option LVal := none
  cur : Cur Θ X
  kont : List (Kont Θ X) := []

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
  | .ext x args => (evalAll env args).map fun vs => .ext x vs

/-- `Request(q_c)` (B1.1.7): the request of a private control under the resolved declarations `P`. It
reads neither the shared components, nor another control, nor an event graph (B1.4.1), as its type
shows. It is absent when the next step of the control is local, when the control has none, or when no
request is formed. The boot control issues the declared preparations, then O6, and O7 once the user
code has completed (B1.6). -/
def request (P : Program Θ X) (q : Ctl Θ X) : Option (Req Θ X) :=
  match q.phase, q.cur, q.kont with
  | .prep n, _, _ => match P.prep[n]? with
    | some (src, region, m) => some (.core (.bootDerive src region m))
    | none => some (.core (.bootEnter P.params P.locals))
  | .entry, .run .skip, [] => some (.core .bootExit)
  | .entry, .run (.op h _ _ _), _ => h.request q.env
  | .body, .run (.op h _ _ _), _ => h.request q.env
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
