import Ern.ControlFlow.Syntax

/-!
# Structured control: syntax with scopes, transfers with an exit class, deferred actions

Exploratory formalization of block B2 of the control flow design text, sections B2.2 to B2.7, on
any operation interface (B1.1.5). The design text is not normative; the frozen specifications
prevail.

* `SProg`, `SHandler`: programs with loops, named blocks, scopes carrying automatic storage
  (B2.1.4, B2.2.2), transfers with an exit class (B2.6.1), and deferred actions with a filter
  (B2.7.1, B2.7.2). The failure handling is a continuation or `trap` (B1.3.4).
* `SProg.wf`: every transfer targets a boundary that encloses it; the body of a deferred action is
  checked with the empty scope, so no transfer leaves it (B2.6.1, B2.7.3).
* `SProg.topDefers`, `SProg.deferTop`: the actions a program registers at the level of its own
  activation; a `defer` occurs only at the level of the statement list of an activation
  (B2.7.1, B2.7.3).
* `SProg.peak`, `SProg.apeak`: the static demand of a program for a size of the allocation
  requests (B2.1.4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

/-- The exit class of a transfer (B2.6.1, B2.7.2): a label, not a taxonomy of errors. -/
inductive ExitClass where
  | normal
  | error
deriving DecidableEq, Repr

/-- The filter of a deferred action (B2.7.2): `always` for `defer`, `onError` for `errdefer`. -/
inductive DeferFilter where
  | always
  | onError
deriving DecidableEq, Repr

/-- A filter selects an action for an exit class (B2.7.2): `defer` on every exit, `errdefer` on an
exit of class `error`. -/
def DeferFilter.sel : DeferFilter → ExitClass → Bool
  | .always, _ => true
  | .onError, .error => true
  | .onError, .normal => false

variable (I : OpInterface)

mutual

/-- Programs with scopes (B2.2 to B2.7).

* `skip`, `seq`, `op`, `ite`: as in `Prog` (B1.2.2).
* `loop body`: each iteration is an activation (B2.5.1).
* `xfer t cls`: a transfer to the target `t` with the exit class `cls` (B2.6.1).
* `block n body`: a lexical activation without storage, with the named boundary `n` (B2.2.2).
* `scope a x h body`: an activation carrying storage (B2.1.4): `a` is its static allocation
  request, `x` the variable that receives the identity of the root, `h` its failure handling.
* `defer f act`: registers the action `act` with the filter `f` (B2.7.1). -/
inductive SProg : Type where
  | skip
  | seq (p q : SProg)
  | op (req : Env → ReqOf I .plain) (wval : Env → Nat) (bind : Option Nat) (h : SHandler)
  | ite (b : Env → Bool) (p q : SProg)
  | loop (body : SProg)
  | xfer (t : Target) (cls : ExitClass)
  | block (n : Nat) (body : SProg)
  | scope (a : ReqOf I .plain) (x : Nat) (h : SHandler) (body : SProg)
  | defer (f : DeferFilter) (act : SProg)

/-- The failure handling of a construct (B1.3.4): a continuation, or `trap`. -/
inductive SHandler : Type where
  | cont (p : SProg)
  | trap

end

variable {I}

mutual

/-- First form rule (B2.6.1, B2.7.3): every transfer targets a boundary of the scope `sc` or one
that encloses it. A loop offers `brk` and `next`, a block `n` offers `named n`, a scope offers
none; the body of a deferred action is checked with the empty scope. -/
def SProg.wf : SProg I → List Target → Bool
  | .skip, _ => true
  | .seq p q, sc => p.wf sc && q.wf sc
  | .op _ _ _ h, sc => h.wf sc
  | .ite _ p q, sc => p.wf sc && q.wf sc
  | .loop b, sc => b.wf (.brk :: .next :: sc)
  | .xfer t _, sc => sc.contains t
  | .block n b, sc => b.wf (.named n :: sc)
  | .scope _ _ h b, sc => h.wf sc && b.wf sc
  | .defer _ a, _ => a.wf []

/-- First form rule on a failure handling (B2.6.1). -/
def SHandler.wf : SHandler I → List Target → Bool
  | .cont p, sc => p.wf sc
  | .trap, _ => true

end

/-- The actions a program registers at the level of its own activation, in the order of the text
(B2.7.1): those of `p` then those of `q` for a sequence, the action of a `defer`, none
otherwise. -/
def SProg.topDefers : SProg I → List (DeferFilter × SProg I)
  | .seq p q => p.topDefers ++ q.topDefers
  | .defer f a => [(f, a)]
  | _ => []

mutual

/-- Second form rule (B2.7.1, B2.7.3): a `defer` occurs only at the level of the statement list
of an activation: the branches of a conditional and the continuations of a failure handling
register nothing at their own level; recursively in the subprograms, bodies of actions
included. -/
def SProg.deferTop : SProg I → Bool
  | .skip => true
  | .seq p q => p.deferTop && q.deferTop
  | .op _ _ _ h => h.deferTop
  | .ite _ p q => p.topDefers.isEmpty && q.topDefers.isEmpty && p.deferTop && q.deferTop
  | .loop b => b.deferTop
  | .xfer _ _ => true
  | .block _ b => b.deferTop
  | .scope _ _ h b => h.deferTop && b.deferTop
  | .defer _ a => a.deferTop

/-- Second form rule on a failure handling: its continuation registers nothing at its own level
(B2.7.1). -/
def SHandler.deferTop : SHandler I → Bool
  | .cont p => p.topDefers.isEmpty && p.deferTop
  | .trap => true

end

mutual

/-- The peak demand of a program for the sizes `usize` of the allocation requests (B2.1.4):
0 for `skip`, `xfer`, `defer`; the maximum for `seq` and `ite`; for `op`, the demand of its
failure continuation; the demand of an activation of the body (`apeak`) for `block` and `loop`;
for `scope a x h body`, the maximum of `usize a` plus the demand of an activation of `body`, and
of the demand of `h`. -/
def SProg.peak (usize : I.Req → Nat) : SProg I → Nat
  | .skip => 0
  | .seq p q => max (p.peak usize) (q.peak usize)
  | .op _ _ _ h => h.peak usize
  | .ite _ p q => max (p.peak usize) (q.peak usize)
  | .loop b => max (b.peak usize) (b.apeakDefers usize)
  | .xfer _ _ => 0
  | .block _ b => max (b.peak usize) (b.apeakDefers usize)
  | .scope a _ h b => max (usize a.1 + max (b.peak usize) (b.apeakDefers usize)) (h.peak usize)
  | .defer _ _ => 0

/-- The maximum demand of an activation of the actions a program registers at its own level
(B2.1.4): an action runs in its own activation and may register its own actions. -/
def SProg.apeakDefers (usize : I.Req → Nat) : SProg I → Nat
  | .seq p q => max (p.apeakDefers usize) (q.apeakDefers usize)
  | .defer _ a => max (a.peak usize) (a.apeakDefers usize)
  | _ => 0

/-- The demand of a failure handling (B2.1.4): that of its continuation, 0 for `trap`. -/
def SHandler.peak (usize : I.Req → Nat) : SHandler I → Nat
  | .cont p => p.peak usize
  | .trap => 0

end

/-- The demand of an activation of `body` (B2.1.4): the maximum of `peak body` and of the demand
of an activation of each action `body` registers at its own level. The demand of a program is its
`apeak`. -/
def SProg.apeak (usize : I.Req → Nat) (body : SProg I) : Nat :=
  max (body.peak usize) (body.apeakDefers usize)

end Ern.ControlFlow
