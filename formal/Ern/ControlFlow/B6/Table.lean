/-!
# B6 — association between code and environment in a function table (B6.1.2, B6.14.1, B6.14.2)

A function table is an ordinary aggregate: the kernel sees its leaves and the authorities stored in
them, not the code. The association between the code of an entry and the state its environment
designates is a pure check of the construction and of every replacement.

* `Entry`: the code of an entry and the backend state its environment designates.
* `assocOK`, `tableOK`: the code belongs to the backend of its state.
* `replaceOK`: a replacement keeps the association of the whole table.
* `select`: the entry selected by an index.

Not represented: the reading right, the validity of the association until its use, the satisfaction
of the public contract and the preparation of the receiver and parameters (checked on instances by
the kernel and by `ifaceEq`); generation, identity, `MetaRight`, administration and grant (S1 §76–
§78, on the arena operations of the reference); the boundaries of B6.14.3.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

/-- An entry of a function table (B6.14.1): its code and the backend state its environment
designates. -/
structure Entry where
  code : Nat
  state : Nat
deriving DecidableEq, Repr

/-- **Association between code and state** (B6.1.2, B6.14.2): the backend of the code is that of
the state. -/
def assocOK (codeB stateB : Nat → Nat) (e : Entry) : Bool := codeB e.code == stateB e.state

/-- Every entry of the table is associated (B6.14.1). -/
def tableOK (codeB stateB : Nat → Nat) (t : List Entry) : Bool := t.all (assocOK codeB stateB)

/-- **A replacement keeps the association** (B6.14.1, B6.14.2). -/
def replaceOK (codeB stateB : Nat → Nat) (t : List Entry) (i : Nat) (e : Entry) : Bool :=
  tableOK codeB stateB (t.set i e)

/-- The entry selected by `i` (B6.14.1). -/
def select (t : List Entry) (i : Nat) : Option Entry := t[i]?

end Ern.ControlFlow.B6
