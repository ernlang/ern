import Ern.ControlFlow.B4.Plan
import Ern.ControlFlow.B5.Formation

/-!
# B6 — termination duties as plan data (B6.8; B5.6.4)

The kernel sees no duty. A duty is an abstract datum placed on a place; it follows the resource at
each `O4` along the correspondence of places of that transfer, and it is discharged by an explicit
event of the plan (the terminator of its resource).

* `DEv`: a plan operation with the place correspondence of a transfer, or the discharge of a duty.
* `dutyRun`, `dischargedBy`: the duty map after a run of events, and the discharges.
* `retAlt`: the returning alternative of block B5 computed from a run: duties left on the places of
  the consumed receiver, carried by the places of the charge, ended (B5.6.4).
* `noAbandon`: no duty is left on a place that ends (B6.8.4).
* `single`: no duty is attributed twice in an alternative.

Not represented: the identity of resources, `EndAdmissible` (S1 §74, §75; B5), zero-size values
and owned storage under `Uninit` contents, the types and interfaces of terminators beyond their
discharges, and the shape correspondence of a transfer, which is given with it.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (KOp)
open Ern.ControlFlow.B5 (RetAlt Alt t1)

/-- An event of a plan with duties (B6.8; B5.6.4): an operation, with the correspondence of the
places of a transfer (S1 §63.2), or the discharge of a duty by its terminator. -/
inductive DEv where
  | op (o : KOp Nat) (corr : List (Nat × Nat))
  | discharge (d : Nat)
deriving DecidableEq, Repr

/-- The place a duty is on after a transfer of correspondence `corr`. -/
def follow (corr : List (Nat × Nat)) (p : Nat) : Nat :=
  match corr.find? (·.1 = p) with
  | some e => e.2
  | none => p

/-- One event on a duty map (duty, place) (B6.8.1, B6.8.2): a transfer moves the duties of its
source places to the corresponding destination places; a discharge ends the duty. -/
def DEv.apply (m : List (Nat × Nat)) : DEv → List (Nat × Nat)
  | .op (.transfer _ _) corr => m.map fun e => (e.1, follow corr e.2)
  | .op _ _ => m
  | .discharge d => m.filter (·.1 ≠ d)

/-- The duty map after a run of events. -/
def dutyRun (m : List (Nat × Nat)) (evs : List DEv) : List (Nat × Nat) := evs.foldl DEv.apply m

/-- The duties discharged by a run. -/
def dischargedBy (evs : List DEv) : List Nat :=
  evs.filterMap fun | .discharge d => some d | _ => none

/-- The kernel operations of a run. -/
def kopsD (evs : List DEv) : List (KOp Nat) :=
  evs.filterMap fun | .op o _ => some o | _ => none

/-- **The returning alternative of a run** (B5.6.4; B6.8.3): duties left on the consumed receiver
places, carried by the charge places, ended by the run. -/
def retAlt (m : List (Nat × Nat)) (evs : List DEv) (recv charge : List Nat) : RetAlt :=
  let m' := dutyRun m evs
  ⟨(m'.filter fun e => recv.contains e.2).map (·.1),
   (m'.filter fun e => charge.contains e.2).map (·.1), dischargedBy evs⟩

/-- **No abandon** (B6.8.4): no duty is left on a place that ends. -/
def noAbandon (m : List (Nat × Nat)) (evs : List DEv) (dying : List Nat) : Bool :=
  (dutyRun m evs).all fun e => !dying.contains e.2

/-- **No double attribution** (B6.8.3): each duty is at most once left on the receiver, carried or
ended. -/
def single (a : RetAlt) (d : Nat) : Bool :=
  (a.onRecv.count d + a.inCharge.count d + a.ended.count d) ≤ 1

end Ern.ControlFlow.B6
