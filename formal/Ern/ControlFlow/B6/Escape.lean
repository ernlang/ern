import Ern.ControlFlow.B4.Plan

/-!
# B6 — retention of received accesses, read on an elaborated call plan (B6.9.4, B6.10.3, B6.9.5)

A pure check of the contract level: the accesses a callee keeps beyond its return, computed from
the elaborated plan of one call (block B4) and compared with what its interface declares. No
kernel verdict is read.

* `Prov`: the provenance of an authority used by the callee: the parameter `i` of its `O6`, or an
  authority `a` of the caller reached without parameter (a capture held by the environment, or an
  ambient authority), named by its identity.
* `KeepKind`: where an access is kept: the delivered result, the receiver, another caller place,
  an `O5` dependency of a caller place.
* `retained`: the retentions of a plan (B6.9.4 non-escape by default; B6.10.3; B6.9.5).
* `escapeOK`: every retention is declared.

Not represented: the representation of results and receivers by types (Spec 4), retentions
through parts of an aggregate other than the parts listed by the shape of the `O6`, retention by
copy (a copy keeps no access), authorities reached through more than one derivation from an
untracked authority, and every check of the kernel (S1 §63, §64, §65, §73), which the kernel makes
at each step.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (KOp PStep Ctx Phase)

/-- The provenance of an access used by a callee (B6.9.4): a parameter of its `O6`, by signature
position in the parameter list of the `O6`, or the authority `a` of the caller reached directly,
from which it derives. -/
inductive Prov where
  | param (i : Nat)
  | capture (a : Nat)
deriving DecidableEq, Repr

/-- Where an access is kept after the return (B6.9.4, B6.10.3, B6.9.5). -/
inductive KeepKind where
  | result
  | receiver
  | other
  | dep
deriving DecidableEq, Repr

/-- The state of the walk: counters, provenance and region of each created authority, the
parameters and local shape of the `O6`, its first local place, the stores made by the callee. -/
structure Walk where
  c : Ctx
  prov : List (Nat × Prov)
  region : List (Nat × List Nat)
  ps : List Nat
  ls : List (Option Nat × Nat)
  p0 : Option Nat
  stores : List (Nat × Prov)
  keeps : List (KeepKind × Prov)
  inv : Bool

/-- Lookup in an association list. -/
def look {β : Type} (k : Nat) : List (Nat × β) → Option β
  | [] => none
  | (a, b) :: l => if a = k then some b else look k l

/-- The place `q` lies under the place `p` in the local shape placed at `p0` (S1 §72.2). -/
def under (ls : List (Option Nat × Nat)) (p0 p q : Nat) : Nat → Bool
  | 0 => q = p
  | n + 1 => q = p || (if q < p0 then false else
      match ls[q - p0]? with
      | some (some r, _) => under ls p0 p r n
      | _ => false)

/-- The provenance of an authority for the callee: its own, or that of a parameter, or the outer
authority itself when it existed before the call and is no parameter. -/
def Walk.provOf (w : Walk) (c0 : Ctx) (a : Nat) : Option Prov :=
  match look a w.prov with
  | some p => some p
  | none => if a < c0.nA then some (.capture a) else none

/-- The receiver footprint: for an invocation, the region of the parameter `0` of the `O6`; a call
without environment has no receiver (B6.6.1). -/
def Walk.recv (w : Walk) : List Nat :=
  match w.inv, w.ps[0]? with
  | true, some a => (look a w.region).getD []
  | _, _ => []

/-- Keep the stores lying under `p` with kind `k`. -/
def Walk.keepUnder (w : Walk) (k : KeepKind) (p : Nat) : List (KeepKind × Prov) :=
  match w.p0 with
  | some p0 => (w.stores.filter fun e => under w.ls p0 p e.1 w.ls.length).map fun e => (k, e.2)
  | none => []

/-- The kind of a caller place receiving a retention. -/
def Walk.kindOf (w : Walk) (q : Nat) : KeepKind :=
  if w.recv.contains q then .receiver else .other

/-- One step of the walk (B6.9.4, B6.10.3, B6.9.5; S1 §60, §63, §64, §65, §72). -/
def Walk.step (c0 : Ctx) (w : Walk) (s : PStep Nat) : Walk :=
  let w1 := { w with c := w.c.next s.op }
  let caller (q : Nat) : Bool := match w.p0 with
    | some p0 => q < p0
    | none => false
  match s.op with
  | .derive a r _ =>
    let pv := match w.p0, w.provOf c0 a with
      | some _, some p => (w.c.nA, p) :: w.prov
      | _, _ => w.prov
    { w1 with prov := pv, region := (w.c.nA, r) :: w.region }
  | .enter ps ls =>
    if w.p0.isNone then
      let pp := (List.range ps.length).filterMap fun i => ps[i]?.map fun a => (a, Prov.param i)
      { w1 with ps := ps, ls := ls, p0 := some w.c.nP, prov := pp ++ w.prov }
    else w1
  | .store a q =>
    match w.p0, w.provOf c0 a with
    | some _, some p =>
      if caller q then { w1 with keeps := (w.kindOf q, p) :: w.keeps }
      else { w1 with stores := (q, p) :: w.stores }
    | _, _ => w1
  | .transfer p q =>
    if caller q && !caller p then
      { w1 with keeps := w.keepUnder (if s.phase = .deliver then .result else w.kindOf q) p ++
        w.keeps }
    else w1
  | .depend q x =>
    match w.p0, w.provOf c0 x with
    | some _, some p => if caller q then { w1 with keeps := (.dep, p) :: w.keeps } else w1
    | _, _ => w1
  | _ => w1

/-- **Retentions of an elaborated call plan** (B6.9.4, B6.10.3, B6.9.5): the accesses of the callee
that are stored in, delivered to, moved into or made an `O5` anchor of a caller place, with the
kind of that place and their provenance. The plan starts at the counters `c0`; `inv` says whether
it is an invocation, whose parameter `0` is the receiver. -/
def retained (inv : Bool) (c0 : Ctx) (plan : List (PStep Nat)) : List (KeepKind × Prov) :=
  (plan.foldl (Walk.step c0) ⟨c0, [], [], [], [], none, [], [], inv⟩).keeps

/-- **Non-escape by default** (B6.9.4; B6.10.3; B6.9.5): every retention of the plan is declared
by the interface. A declared autonomous result is the absence of any declared `result`
retention. -/
def escapeOK (decl : List (KeepKind × Prov)) (inv : Bool) (c0 : Ctx) (plan : List (PStep Nat)) :
    Bool :=
  (retained inv c0 plan).all decl.contains

end Ern.ControlFlow.B6
