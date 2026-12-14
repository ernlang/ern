import Ern.ControlFlow.ScopeMachine

/-!
# Structured control: exit paths and the items of a continuation

Exploratory formalization of block B2 of the control flow design text, sections B2.6.1 and B2.8.1:
what the resolution of a transfer removes from a continuation and what it keeps. Activations are
followed by their phantom identity, never by their rank.

* `SKont.idOf`, `itemsOf`: the open or closing activations of a continuation, with their kind and
  phantom identity.
* `exitItems t k`, `kept t k`: the activations the resolution of a transfer to `t` removes, from
  the top down, and the suffix it keeps (B2.6.1, B2.8.1 step 1).
* `Landed t k th`: the control state is the one right after that resolution.
* `unitsOf`: the roots of the units among activations, in order (B2.8.1 step 4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- The kind and phantom identity of an activation item, open or closing. -/
def SKont.idOf : SKont I → Option (AKind × Nat)
  | .act k _ id _ => some (k, id)
  | .closing k _ _ id => some (k, id)
  | _ => none

/-- The activations of a continuation, from the top down, with their kind and phantom
identity. -/
def itemsOf (k : List (SKont I)) : List (AKind × Nat) := k.filterMap SKont.idOf

/-- The activations the resolution of a transfer to `t` removes from the continuation `k`, from the
top down (B2.6.1, B2.8.1 step 1): `brk` up to the first iteration, its loop included; `next` up to
the first iteration; `named n` up to the block `n`. Sequence and loop items carry no identity. -/
def exitItems (t : Target) : List (SKont I) → List (AKind × Nat)
  | [] => []
  | .seq _ :: k => exitItems t k
  | .loop _ :: k => exitItems t k
  | .act .iter _ id _ :: k =>
    match t with
    | .brk => [(.iter, id)]
    | .next => [(.iter, id)]
    | .named _ => (.iter, id) :: exitItems t k
  | .act (.block n) _ id _ :: k =>
    if t = .named n then [(.block n, id)] else (.block n, id) :: exitItems t k
  | .act (.unit r) _ id _ :: k => (.unit r, id) :: exitItems t k
  | .act .root _ _ _ :: _ => []
  | .closing _ _ _ _ :: _ => []

/-- The suffix of the continuation `k` that the resolution of a transfer to `t` keeps (B2.6.1):
for `brk`, what is under the loop; for `next`, the loop and what is under it; for `named n`, what
is under the block `n`. -/
def kept (t : Target) : List (SKont I) → List (SKont I)
  | [] => []
  | .seq _ :: k => kept t k
  | .loop _ :: k => kept t k
  | .act .iter _ _ _ :: k =>
    match t, k with
    | .brk, .loop _ :: k' => k'
    | .next, k => k
    | _, k => kept t k
  | .act (.block n) _ _ _ :: k => if t = .named n then k else kept t k
  | .act (.unit _) _ _ _ :: k => kept t k
  | k@(.act .root _ _ _ :: _) => k
  | k@(.closing _ _ _ _ :: _) => k

/-- The control state is the one right after the resolution of a transfer to `t` from the
continuation `k` (B2.6.1): a normal completion on `kept t k` for `brk` and `named n`; for `next`,
the next iteration of the loop, opened on `kept t k`. -/
def Landed (t : Target) (k : List (SKont I)) (th : SThread I) : Prop :=
  match t with
  | .next =>
    match kept t k with
    | .loop b :: k' => ∃ id, th.focus = .run b ∧ th.kont = .act .iter [] id b :: .loop b :: k'
    | _ => False
  | _ => th.focus = .ret ∧ th.kont = kept t k

/-- The roots of the units among activations, in order (B2.8.1 step 4). -/
def unitsOf : List (AKind × Nat) → List Nat
  | [] => []
  | (.unit r, _) :: l => r :: unitsOf l
  | _ :: l => unitsOf l

end Ern.ControlFlow
