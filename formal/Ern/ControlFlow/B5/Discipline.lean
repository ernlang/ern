import Ern.ControlFlow.B4.PlanFacts

/-!
# B5 — reservations in plans and the designation discipline (B5.5.1, B5.5.2)

Levels 1 and 2 of block B5 of the control flow design text (errors, cleanup and abnormal
termination). This module imports only the elaboration and the plan facts of block B4: no kernel
step, no precondition and no judgment of block B3 is in its dependency closure.

* `RKey`: the identity of a reservation (B5.5.1): its protocol instance, its owner activation,
  its operand occurrence and its fresh identity.
* `EndKind`, `Role`, `Tag`, `AStep`, `AStep.erase`: a plan step annotated with its role for the
  reservations (acquisition, own end) and with its part of an interrupted edge (B5.3.2), and the
  erasure to a plan of block B4.
* `stepDesig`: a step designates an authority when it names it as an authority operand or when
  one of its declared witnesses is that authority or has it on its route (B5.5.2). Places and
  authorities are compared separately: equal numbers in the two spaces are no designation.
* `dueOK`, `desigDisc`: the designation discipline (B5.5.2), decidable on an annotated plan.
* `rightAuths`, `witMatch`, `witMatchAll`: the declared witnesses cover the authority operands that
  exercise a right (B4.4, B5.5.2: correspondence of witnesses and real operands).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.ControlFlow.B4

/-- The identity of a reservation (B5.5.1): its protocol instance, its owner activation, its
operand occurrence and its fresh identity. -/
structure RKey where
  proto : Nat
  act : Nat
  occ : Nat
  ident : Nat
deriving DecidableEq, Repr

/-- The three ends of a due reservation (B5.5.1): replacement (`O3` before the `O1 Modify` of a
replaced operand), own yield to the callee (`O6`), withdrawal on an interrupted edge (`O3`). -/
inductive EndKind where
  | replace
  | yield
  | withdraw
deriving DecidableEq, Repr

/-- The role of a step for the reservations (B5.5.1). -/
inductive Role where
  | acquire (r : RKey)
  | ownEnd (r : RKey) (e : EndKind)
  | other
deriving DecidableEq, Repr

/-- The part of a step in an interrupted edge (B5.3.1, B5.3.2): the read of the discriminant, the
extraction of the payload, the preparation of the error result in `P`, the closing of scopes, the
final `O4` and `O7`; any other step is `plain`. -/
inductive Tag where
  | plain
  | discr
  | extract
  | prepare
  | close
  | deliver
deriving DecidableEq, Repr

/-- A plan step with its role and its tag. -/
structure AStep where
  st : PStep Nat
  role : Role
  tag : Tag
deriving DecidableEq, Repr

/-- The plan of block B4 under an annotated plan. -/
def AStep.erase (l : List AStep) : List (PStep Nat) := l.map (·.st)

/-- **A step designates the authority `a`** (B5.5.2): it names `a` as an authority operand
(source of a derivation, released, anchor of an `O5`, yielded, accessed, stored), or one of its
declared witnesses is `a` or has `a` on its route. Place identities are not compared (S1 §39,
§42: distinct identity spaces). -/
def stepDesig (a : Nat) (s : PStep Nat) : Bool :=
  s.op.auths.contains a || s.wit.any fun w => w.auth == a || w.route.contains a

/-- Frame depth after one operation (S1 §72, §73): `none` when an `O7` would close the frame of
the start. -/
def depthStep : KOp Nat → Nat → Option Nat
  | .enter _ _, d => some (d + 1)
  | .exit, 0 => none
  | .exit, d + 1 => some d
  | _, d => some d

/-- The step is the own end of `r` (B5.5.1). -/
def AStep.endsR (r : RKey) (x : AStep) : Bool :=
  match x.role with
  | .ownEnd r' _ => r' == r
  | _ => false

/-- The own end of `r` has its shape (B5.5.1): an `O3` of `r` for a replacement or a
withdrawal, an `O6` yielding `r` for an own yield. -/
def AStep.endShape (r : RKey) (x : AStep) : Bool :=
  match x.role, x.st.op with
  | .ownEnd _ .replace, .release b => b == r.ident
  | .ownEnd _ .withdraw, .release b => b == r.ident
  | .ownEnd _ .yield, .enter ps _ => ps.contains r.ident
  | _, _ => false

/-- **The interval of a due reservation** (B5.5.2), from the step after its `O1` at frame depth
`d` above its owner frame: until its own end, no step designates it and no step closes the owner
frame; its own end has its shape and happens in the owner frame. A plan that stops before the own
end (a prefix) satisfies the check if its steps do. -/
def dueOK (r : RKey) : Nat → List AStep → Bool
  | _, [] => true
  | d, x :: l =>
    if x.endsR r then d == 0 && x.endShape r
    else !stepDesig r.ident x.st && match depthStep x.st.op d with
      | some d' => dueOK r d' l
      | none => false

/-- The acquisition steps of a plan with their keys. -/
def acquisitions : List AStep → List RKey
  | [] => []
  | x :: l => match x.role with
    | .acquire r => r :: acquisitions l
    | _ => acquisitions l

/-- The check at each acquisition of a plan: the step is an `O1 Observe` whose source is not the
reservation's own identity, and its interval satisfies `dueOK`. That the identity of the key is
the one the kernel creates is not checked here (a premise of the kernel statements). -/
def desigFrom : List AStep → Bool
  | [] => true
  | x :: l => (match x.role, x.st.op with
      | .acquire r, .derive src _ .observe => src != r.ident && dueOK r 0 l
      | .acquire _, _ => false
      | _, _ => true) && desigFrom l

/-- **The designation discipline** (B5.5.2), on an annotated plan read in its order: each
reservation is acquired once, by an `O1 Observe`, and while it is due no other designation
resolves into it (the source of an operand, a member of a route, the provider of an implicit
access, the preparation of the result, the operand of a body operation, the anchor of an `O5`, a
yield other than its own) and its owner frame is not left; its own end is a release or its own
yield in the owner frame. The rule holds through every protocol still open, enclosing calls
included, since the interval runs over the flat plan.

It reads the plan and its declared annotations only, not a kernel verdict. Not represented: the
persistence of the reservation (a conclusion, `Ern.ControlFlow.B5.due_run`), remote `O5`
anchors and indirect anchors surviving a nested exit (S1 §73.4, consequences, not designations),
S1 §62.5, and whether a source program reaches the plan (B5.5.2 [O]). The roles are trusted:
an `O1 Observe` annotated `other` is not a reservation for this check. -/
def desigDisc (p : List AStep) : Bool :=
  decide ((acquisitions p).map (·.ident)).Nodup && desigFrom p

/-- The authority operands that exercise a right (S1 §60–§75): the source of a derivation or a
split, the released authority, the accessing authority, the authority of a `free`, the stored
authority. Yields (`O6`) and `O5` anchors exercise no right of the step. -/
def rightAuths : KOp Nat → List Nat
  | .derive s _ _ => [s]
  | .split s _ => [s]
  | .release a => [a]
  | .read a _ => [a]
  | .write a _ => [a]
  | .writeShared a _ => [a]
  | .free _ a => [a]
  | .store a _ => [a]
  | _ => []

/-- **Witness correspondence** (B4.4, B5.5.2): every authority operand exercising a right has a
declared witness naming it. Not represented: the route and footprint of the witness, compared
with the real exercise chain of the kernel. -/
def witMatch (s : PStep Nat) : Bool :=
  (rightAuths s.op).all fun x => s.wit.any (·.auth == x)

/-- Witness correspondence on every step of an annotated plan. -/
def witMatchAll (p : List AStep) : Bool := p.all (fun x => witMatch x.st)

end Ern.ControlFlow.B5
