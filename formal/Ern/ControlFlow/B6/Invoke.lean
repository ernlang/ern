import Ern.ControlFlow.B6.Resolve
import Ern.ControlFlow.B4.Plan

/-!
# B6 — invocation with the whole environment as receiver (B6.6, B6.7.3, B6.7.4; B4.3–B4.6)

Level 1 of block B6 of the control flow design text: the invocation of a callable value is a call
site of block B4 whose receiver operand, first in textual order, is the whole environment, in one
of three modes. The elaboration is `elabCall` of block B4, unchanged. A function without
environment has no receiver: its plan is the plan of block B4 for its site.

* `recvPMode`: the parameter mode of a receiver mode (B6.6.1).
* `invokeSite`, `elabInvoke`: the site of an invocation and its plan.
* `CanInvoke`: the named conjunction of existing checks at one invocation (B6.7.3): formation
  of the site and its body, and existence of the plan of block B4. It is no operation, it is not
  defined by the success of the call, and no statement takes it as a premise.

Not represented: the partition of the environment into parts passed separately (no such protocol
is posed, B6.6.2), the contract of the target (block B4, `Contract`), types.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (PMode Desig Operand Impl Env Ctx Callee PStep elabCall)

/-- The parameter mode of a receiver (B6.6.1): access in observation, access in modification,
moved value. -/
def recvPMode : RecvMode → PMode
  | .observe => .observeAccess
  | .modify => .modifyAccess
  | .moveValue => .moveValue

/-- **The site of an invocation** (B6.6.1; B4.4): the whole environment, designated by `env`, is
the receiver operand of parameter `0`, first in textual order; the other operands, implicit
requirements and destination follow the site of block B4. -/
def invokeSite (r : RecvMode) (env : Desig) (args : List Operand) (impl : List Impl)
    (dest : Option Desig) : Ern.ControlFlow.B4.Site :=
  .mk (.mk 0 (recvPMode r) (.desig env) :: args) impl dest

/-- **The plan of an invocation** (B6.6.1, B6.6.2): the elaboration of block B4 of its site. -/
def elabInvoke (n : Nat) (e : Env) (c : Ctx) (r : RecvMode) (env : Desig) (args : List Operand)
    (impl : List Impl) (dest : Option Desig) (callee : Callee) :
    Option (List (PStep Nat) × Ctx) :=
  elabCall n e c (invokeSite r env args impl dest) callee

/-- The invocation is the call of block B4 with the receiver operand first (B6.6.1): no
closure-specific elaboration. -/
theorem elabInvoke_eq (n : Nat) (e : Env) (c : Ctx) (r : RecvMode) (env : Desig)
    (args : List Operand) (impl : List Impl) (dest : Option Desig) (callee : Callee) :
    elabInvoke n e c r env args impl dest callee =
      elabCall n e c (.mk (.mk 0 (recvPMode r) (.desig env) :: args) impl dest) callee := rfl

/-- **`CanInvoke`** (B6.7.3, B6.7.4): the named conjunction of the formation of the construction
site and body under the receiver mode (B6.2.2) and of the existence of the plan of block B4 for
the invocation (B4.4, B4.5). Each invocation is checked in its own state by the kernel at every
step; this check reads no kernel verdict. Not represented: the contract of the target. -/
def CanInvoke (s : Site) (b : Body) (r : RecvMode) (plan : Option (List (PStep Nat) × Ctx)) :
    Bool :=
  formOK s b r && plan.isSome

end Ern.ControlFlow.B6
