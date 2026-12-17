/-!
# B5 — T2, the local use of a recoverable expression, and T1, the contract of `end self` (B5.1.4, B5.6.3, B5.6.4)

* `OTy`, `Tm`: resolved outer types and a fragment of terms: values, blocks, `try`, `match`, `is`,
  calls with their own return boundary, and the statements: expression statement, binding,
  return, `defer`, `errdefer`.
* `outer`: the resolved outer type of a term.
* `t2`: the T2 formation check (B5.1.4) with the ill-formed `try` escaping an action (B5.6.3).
* `RetAlt`, `Alt`, `t1`, `discharges`: T1 as a relation between the duties of the consumed receiver
  and the returning alternatives of the method (B5.6.4).

Not represented by `t2`: ordinary typing and resource checks, which still apply (B5.1.4); argument
and field-initializer contexts other than through `bind`; P05 and `EndAdmissible`; the
reachability of an `errdefer` filter and diagnostic severity (B5.6.3); B2.7.3 transfers other than
the return of a `try`. Not represented by `t1`: the real rights of the residual resource; types;
the caller's reuse of the old receiver.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

/-- A resolved outer type (B5.1.4): not recoverable, or `E!T` with its payload type `T`. -/
inductive OTy where
  | plain
  | recov (payload : OTy)
deriving DecidableEq, Repr

/-- The outer type is `E!T` (B5.1.4). -/
def OTy.isRecov : OTy → Bool
  | .recov _ => true
  | .plain => false

/-- A term of the fragment: expressions and statements. -/
inductive Tm where
  /-- An expression of resolved outer type `ty` (a name, a call whose body is not inspected). -/
  | val (ty : OTy)
  /-- A block, its statements and its yielded value. -/
  | block (body : List Tm) (yld : Option Tm)
  | try_ (e : Tm)
  | match_ (e : Tm) (arms : List Tm)
  /-- `e is p { body }`. -/
  | is_ (e : Tm) (body : List Tm)
  /-- A call of a function whose body is given: it keeps its own return boundary (B5.6.3). -/
  | call (body : List Tm) (ty : OTy)
  /-- A standalone expression statement. -/
  | expr (e : Tm)
  | bind (e : Tm)
  | ret (e : Tm)
  | defer (a : Tm)
  | errdefer (a : Tm)
deriving Repr

/-- The resolved outer type of a term; statements have none. -/
def outer : Tm → OTy
  | .val ty => ty
  | .block _ (some y) => outer y
  | .block _ none => .plain
  | .try_ e =>
    match outer e with
    | .recov p => p
    | .plain => .plain
  | .match_ _ (a :: _) => outer a
  | .match_ _ [] => .plain
  | .is_ _ _ => .plain
  | .call _ ty => ty
  | _ => .plain

mutual
/-- **T2** (B5.1.4; B5.6.3): an expression of outer type `E!T` is not a standalone expression
statement nor the direct action of `defer` or `errdefer`, and the same rule applies inside action
blocks; every other context of the fragment receives or consumes the value. Inside an action
(`inAct`), a `try` is ill-formed: its return would escape the action; a called function keeps its
own return boundary. -/
def t2 (inAct : Bool) : Tm → Bool
  | .val _ => true
  | .block body yld => t2S inAct body && t2O inAct yld
  | .try_ e => !inAct && t2 inAct e
  | .match_ e arms => t2 inAct e && t2L inAct arms
  | .is_ e body => t2 inAct e && t2S inAct body
  | .call body _ => t2S false body
  | .expr e => !(outer e).isRecov && t2 inAct e
  | .bind e => t2 inAct e
  | .ret e => t2 inAct e
  | .defer a => !(outer a).isRecov && t2 true a
  | .errdefer a => !(outer a).isRecov && t2 true a

/-- `t2` on a list of terms in value positions (the arms of a `match`). -/
def t2L (inAct : Bool) : List Tm → Bool
  | [] => true
  | t :: ts => t2 inAct t && t2L inAct ts

/-- `t2` on a list of terms in statement positions (a body): an expression there is a standalone
expression statement, so it is not recoverable (B5.1.4); statements have no outer type. -/
def t2S (inAct : Bool) : List Tm → Bool
  | [] => true
  | t :: ts => !(outer t).isRecov && t2 inAct t && t2S inAct ts

/-- `t2` on an optional term. -/
def t2O (inAct : Bool) : Option Tm → Bool
  | none => true
  | some t => t2 inAct t
end

/-- **A binding satisfies the local requirement** (B5.1.4): whatever the outer type of the bound
expression, T2 asks of `let x = e` only what it asks of `e`; no later use of `x` is required. -/
theorem t2_bind (inAct : Bool) (e : Tm) : t2 inAct (.bind e) = t2 inAct e := rfl

/-- **The direct action of `defer` or `errdefer` is not recoverable** (B5.1.4). -/
theorem t2_defer_recov (inAct : Bool) (a : Tm) (h : (outer a).isRecov = true) :
    t2 inAct (.defer a) = false ∧ t2 inAct (.errdefer a) = false := by
  simp only [t2, h, Bool.not_true, Bool.false_and, and_self]

/-! ## T1 (B5.6.4) -/

/-- A returning alternative of an `end self` method (B5.6.4): the duties left on the consumed
receiver, those carried by the charge of the result, those ended in it. -/
structure RetAlt where
  onRecv : List Nat
  inCharge : List Nat
  ended : List Nat
deriving DecidableEq, Repr

/-- An alternative of the method: returning, or a nonreturning prefix (B5.6.4). -/
inductive Alt where
  | ret (a : RetAlt)
  | noReturn
deriving DecidableEq, Repr

/-- T1 on one alternative (B5.6.4): a returning alternative leaves no duty on the consumed
receiver, and each duty of the receiver is ended in it or travels in the charge of its result. -/
def t1Alt (duties : List Nat) : Alt → Bool
  | .ret a => a.onRecv.isEmpty && duties.all fun d => a.ended.contains d || a.inCharge.contains d
  | .noReturn => true

/-- **T1** (B5.6.4): on each returning alternative. -/
def t1 (duties : List Nat) (alts : List Alt) : Bool := alts.all (t1Alt duties)

/-- The alternative discharges the duty `d` (B5.6.4): it returns and ends it; a nonreturning
prefix discharges nothing. -/
def discharges : Alt → Nat → Bool
  | .ret a, d => a.ended.contains d
  | .noReturn, _ => false

end Ern.ControlFlow.B5
