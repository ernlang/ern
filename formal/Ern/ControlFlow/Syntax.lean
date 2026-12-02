import Ern.ControlFlow.Interface

/-!
# Control flow: minimal abstract syntax

Exploratory formalization of the design text of the control flow specification, section B1.2.2.
The syntax holds only what the statements on control outcomes need: `skip`, sequence, an operation
with its failure handling, a branch, a loop with its two boundaries, a named boundary, transfers,
and two devices of this formalization:

* `frame`, which issues the frame-entry request, runs a body, and issues the frame-exit request.
  It serves B1.1.3 and B1.2.3; it is neither a block nor an invocation.
* `spawn`, which issues a context-creation request; the created context runs the body, then issues
  the context-end request (C7).

Two form rules:

* an operation carries no structural request: by construction, its request has the kind `plain`
  (`ReqOf`);
* a transfer targets a boundary that encloses it in the same context: the predicate `Prog.wf`,
  carried as a hypothesis where a statement needs it.

Both are devices of this formalization, not decisions on the syntax of ERN. A transfer carries its
target and no value: no construct here uses one (B1.2.2, B1.2.3).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

/-- The environment of a context: variables to natural numbers. It holds only resource-free
values (B1.1.4): atomic observations, context identities (C1), constants. -/
abbrev Env := Nat → Nat

/-- The environment with `x` bound to `v`. -/
def Env.set (e : Env) (x v : Nat) : Env := fun y => if y = x then v else e y

/-- The optional binding of a value to a variable. -/
def Env.bind (e : Env) : Option Nat → Nat → Env
  | none, _ => e
  | some x, v => e.set x v

/-- The environment of a context that starts. -/
def Env.empty : Env := fun _ => 0

/-- The target of a transfer of control (B1.2.2): the exit of the enclosing loop, its next
iteration, or a named boundary. -/
inductive Target where
  | brk
  | next
  | named (n : Nat)
deriving DecidableEq, Repr

variable (I : OpInterface)

/-- A request of a given kind. -/
abbrev ReqOf (k : ReqKind) := { r : I.Req // I.kind r = k }

mutual

/-- Programs (B1.2.2). Requests, conditions and written values are computed from the environment.

* `op req wval bind h`: an ordinary request, the optional binding of its observation, and its
  failure handling. `wval` is the value the operation writes, kept beside its step for the test
  of B1.1.9 only; the interface does not read it.
* `loop body`: repeats `body`; `xfer .brk` leaves it, `xfer .next` starts its next iteration.
* `block n body`: the named boundary `n`; `xfer (.named n)` leaves it.
* `frame req h body`: frame entry `req` with its failure handling, `body`, frame exit.
* `spawn req h body bind`: context creation `req` with its failure handling, the body of the
  created context, and the optional binding of its identity in the creator. -/
inductive Prog : Type where
  | skip
  | seq (p q : Prog)
  | op (req : Env → ReqOf I .plain) (wval : Env → Nat) (bind : Option Nat) (h : Handler)
  | ite (b : Env → Bool) (p q : Prog)
  | loop (body : Prog)
  | xfer (t : Target)
  | block (n : Nat) (body : Prog)
  | frame (req : Env → ReqOf I .enter) (h : Handler) (body : Prog)
  | spawn (req : Env → ReqOf I .create) (h : Handler) (body : Prog) (bind : Option Nat)

/-- The failure handling of a construct (B1.3.4, B1.2.8): a continuation, or `trap`. -/
inductive Handler : Type where
  | cont (p : Prog)
  | trap

end

variable {I}

mutual

/-- Second form rule: every transfer of the program targets a boundary of the scope `sc` or one
that encloses it in the program; the body of a created context starts with an empty scope, so no
transfer leaves its context. -/
def Prog.wf : Prog I → List Target → Bool
  | .skip, _ => true
  | .seq p q, sc => p.wf sc && q.wf sc
  | .op _ _ _ h, sc => h.wf sc
  | .ite _ p q, sc => p.wf sc && q.wf sc
  | .loop b, sc => b.wf (.brk :: .next :: sc)
  | .xfer t, sc => sc.contains t
  | .block n b, sc => b.wf (.named n :: sc)
  | .frame _ h b, sc => h.wf sc && b.wf sc
  | .spawn _ h b _, sc => h.wf sc && b.wf []

/-- Second form rule on a failure handling. -/
def Handler.wf : Handler I → List Target → Bool
  | .cont p, sc => p.wf sc
  | .trap, _ => true

end

end Ern.ControlFlow
