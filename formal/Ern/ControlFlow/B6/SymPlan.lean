import Ern.ControlFlow.B4.Plan

/-!
# B6 — symbolic plans, derived roles and projected traces (B6.3.2–B6.3.4; B5.5.1, B5.11.4)

Level 1 of block B6 of the control flow design text. This module imports only the elaboration of
block B4 (`Ern.ControlFlow.B4.Plan`): no kernel step, no precondition, no judgment of block B3 and
no executor is in its dependency closure.

* `SRef`: a symbolic identity of a new plan: an identity of the context, or the `i`-th authority,
  or the `i`-th place, created by the plan step `k` (B6.3.4: a reference designates the creation
  that binds it). Authorities and places are two identity spaces (S1 §39, §42).
* `RK`, `EndKind6`, `SRole`: the roles of B5.5.1 completed by the own storage of a reservation by `O8`
  (B6.3.3, fourth end), and the delivery of a result (B4.6).
* `SStep`, `Tbl`, `SRef.res`, `SStep.inst`: a symbolic step and its instantiation by the table of
  the creations of an executed prefix; a reference to a step not executed, or to a creation the
  step did not make, resolves to nothing (no default).
* `HV`, `AV`, `IV`, `View`, `Stop`, `STrace`: projected facts of an execution (holders, activity,
  modes, origins, footprints, initialization states, anchors, current frame), the kept first
  refused request, and the trace. The projection itself lives in a separate module.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (KOp KMode AWit PStep Phase omap)

/-- A symbolic identity (B6.3.4; B5.11.4): an identity of the context of the plan; the `i`-th
authority created by the plan step `k`; the `i`-th place created by the plan step `k`. -/
inductive SRef where
  | abs (n : Nat)
  | auth (k i : Nat)
  | place (k i : Nat)
deriving DecidableEq, Repr

/-- The same reference in a plan spliced at step offset `o` (a nested production keeps its own
references). -/
def SRef.shift (o : Nat) : SRef → SRef
  | .abs n => .abs n
  | .auth k i => .auth (k + o) i
  | .place k i => .place (k + o) i

/-- The ends of a reservation (B5.5.1, B6.3.3): replacement, own yield, withdrawal on an
interrupted edge, own storage by `O8` (the fourth end, after which the authority stays active
with its new holder). -/
inductive EndKind6 where
  | replace
  | yield
  | withdraw
  | store
deriving DecidableEq, Repr

/-- The key of a reservation in a symbolic plan (B5.5.1, B6.3.4): protocol instance, owner
activation, initializer or operand occurrence. Its fresh identity is not part of the key: it is
the creation of its acquisition step, resolved by the table. -/
structure RK where
  proto : Nat
  act : Nat
  occ : Nat
deriving DecidableEq, Repr

/-- The role of a step, produced by the elaborator (B5.5.1, B6.3.3, B4.6): the acquisition of the
reservation `k`, its own end, the delivery of a result, or none. -/
inductive SRole where
  | acquire (k : RK)
  | ownEnd (k : RK) (e : EndKind6)
  | deliver
  | other
deriving DecidableEq, Repr

/-- A step of a symbolic plan: the operation, its role, and one witness per right it exercises
(B4.4: `AuthorityWitness`). -/
structure SStep where
  op : KOp SRef
  role : SRole
  wit : List (AWit SRef)
deriving DecidableEq, Repr

/-- A step with references shifted by `o`. -/
def SStep.shift (o : Nat) (x : SStep) : SStep :=
  ⟨match x.op with
    | .derive s r m => .derive (s.shift o) (r.map (SRef.shift o)) m
    | .split s rs => .split (s.shift o) (rs.map (·.map (SRef.shift o)))
    | .release a => .release (a.shift o)
    | .transfer s d => .transfer (s.shift o) (d.shift o)
    | .depend q a => .depend (q.shift o) (a.shift o)
    | .enter ps ls => .enter (ps.map (SRef.shift o)) ls
    | .exit => .exit
    | .read a ls => .read (a.shift o) (ls.map (SRef.shift o))
    | .write a ls => .write (a.shift o) (ls.map (SRef.shift o))
    | .writeShared a ls => .writeShared (a.shift o) (ls.map (SRef.shift o))
    | .pin p => .pin (p.shift o)
    | .unpin n => .unpin n
    | .endUse p => .endUse (p.shift o)
    | .free p a => .free (p.shift o) (a.shift o)
    | .alloc pr ow ls => .alloc (pr.shift o) (ow.shift o) ls
    | .store a p => .store (a.shift o) (p.shift o),
   x.role,
   x.wit.map fun w => ⟨w.auth.shift o, w.route.map (SRef.shift o), w.mode, w.fp.map (SRef.shift o)⟩⟩

/-- The table of the creations of an executed prefix (B6.3.4): for each executed step, the
authority identities and the place identities it created, read on the reached state. -/
abbrev Tbl := List (List Nat × List Nat)

/-- **Resolution of a symbolic identity** (B6.3.4): an identity of the context is itself; the
`i`-th authority (place) created by step `k` is read in the table; a step not yet executed, or a
creation it did not make, resolves to nothing. No default value. -/
def SRef.res (t : Tbl) : SRef → Option Nat
  | .abs n => some n
  | .auth k i => (t[k]?).bind fun c => c.1[i]?
  | .place k i => (t[k]?).bind fun c => c.2[i]?

/-- Instantiation of an operation. -/
def sinst (f : SRef → Option Nat) : KOp SRef → Option (KOp Nat)
  | .derive s r m => do return .derive (← f s) (← omap f r) m
  | .split s rs => do return .split (← f s) (← omap (omap f) rs)
  | .release a => do return .release (← f a)
  | .transfer s d => do return .transfer (← f s) (← f d)
  | .depend q x => do return .depend (← f q) (← f x)
  | .enter ps ls => do return .enter (← omap f ps) ls
  | .exit => some .exit
  | .read a ls => do return .read (← f a) (← omap f ls)
  | .write a ls => do return .write (← f a) (← omap f ls)
  | .writeShared a ls => do return .writeShared (← f a) (← omap f ls)
  | .pin p => do return .pin (← f p)
  | .unpin o => some (.unpin o)
  | .endUse p => do return .endUse (← f p)
  | .free p a => do return .free (← f p) (← f a)
  | .alloc pr ow ls => do return .alloc (← f pr) (← f ow) ls
  | .store a p => do return .store (← f a) (← f p)

/-- Instantiation of a witness. -/
def winst (f : SRef → Option Nat) (w : AWit SRef) : Option (AWit Nat) := do
  return ⟨← f w.auth, ← omap f w.route, w.mode, ← omap f w.fp⟩

/-- **Instantiation of a step by a table** (B6.3.4): the plan step of block B4 it denotes, with
the phase `body`; `none` when a reference does not resolve. -/
def SStep.inst (t : Tbl) (x : SStep) : Option (PStep Nat) := do
  return ⟨← sinst (SRef.res t) x.op, .body, ← omap (winst (SRef.res t)) x.wit⟩

/-! ## Projected facts of an execution -/

/-- A holder, projected (S1 §42). -/
inductive HV where
  | frame (f : Nat)
  | place (p : Nat)
deriving DecidableEq, Repr

/-- An authority, projected (S1 §42): activity, holder, own mode, origin, footprint. -/
structure AV where
  active : Bool
  holder : HV
  mode : KMode
  origin : Option Nat
  fp : List Nat
deriving DecidableEq, Repr

/-- An initialization state, projected (S1 §41). -/
inductive IV where
  | uninit
  | init
  | moved
deriving DecidableEq, Repr

/-- A state, projected (S1 §38, §39): the current frame, the frame stack, the authorities, and
for each place its initialization state, its anchors and its leaves. -/
structure View where
  top : Nat
  frames : List Nat
  auths : List AV
  inits : List IV
  anchors : List (List Nat)
  fps : List (List Nat)
deriving DecidableEq, Repr

/-- The verdict of a refused request (S1 §58). -/
inductive RV where
  | reject
  | fail
deriving DecidableEq, Repr

/-- How a projected trace ends: every step accepted; the first refused request, instantiated
and kept with its role and verdict; or a step whose references do not resolve. -/
inductive Stop where
  | done
  | refused (st : PStep Nat) (role : SRole) (v : RV)
  | unresolved (x : SStep)
deriving DecidableEq, Repr

/-- A projected trace: the view before the first step, the accepted steps with their role and
the view after each, and how it ends. -/
structure STrace where
  v0 : View
  steps : List (PStep Nat × SRole × View)
  stop : Stop
deriving DecidableEq, Repr

/-- The view before the step `i` of a trace. -/
def STrace.before (t : STrace) (i : Nat) : View :=
  match i with
  | 0 => t.v0
  | j + 1 => ((t.steps[j]?).map (·.2.2)).getD t.v0

/-- The authorities created by the accepted step `i`, read on the views around it. -/
def STrace.madeA (t : STrace) (i : Nat) : List Nat :=
  match t.steps[i]? with
  | some (_, _, v) =>
    let n := (t.before i).auths.length
    (List.range (v.auths.length - n)).map (n + ·)
  | none => []

end Ern.ControlFlow.B6
