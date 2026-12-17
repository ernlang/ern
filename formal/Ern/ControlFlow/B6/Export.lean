import Ern.ControlFlow.B6.Iface
import Ern.MemoryModel.Access.Basic

/-!
# B6 — the information made available to block B7 (B6.15.2)

`info` computes the eight informations of B6.15.2 for an environment: from the state reached at
the prefix considered (the effective captures, their footprints, the rights held and those
exercisable in that state, their holders and the owners of the places of the environment, the
anchors of those places), from the elaborated plan of an invocation (the prefix effects, the
relations of transmission and restitution) and from the duties given as data (B6.8). `required`
gives the rights a plan exercises through captures, to be compared with the exercisable ones. No
verdict and no summary is an input.

Not represented: the order of events and every concurrent fact (block B7), the publication and
handoff of C5, C22 and C43, captures held outside the listed places of the environment, and
anchors on places other than those places.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.MemoryModel.Access
open Ern.ControlFlow.B4 (PStep Ctx)

/-- The eight informations of B6.15.2. -/
structure Info where
  captures : List Nat
  footprints : List (Nat × List Nat)
  held : List (Nat × Mode)
  exercisable : List Nat
  holders : List (Nat × Holder)
  owners : List (Nat × Holder)
  anchors : List (Nat × List Nat)
  duties : List (Nat × Nat)
  prefixEff : List (Prov × Eff)
  transmit : List (KeepKind × Prov)

/-- The effective captures of an environment of places `env` (B6.15.2): the active authorities held
by one of its places. -/
def capturesOf (s : S3) (env : List Nat) : List Nat :=
  (List.range s.A.length).filter fun a =>
    match s.A[a]? with
    | some y => y.active && match y.holder with
      | .place p => env.contains p
      | .frame _ => false
    | none => false

/-- **The information of an environment at a prefix** (B6.15.2): state facts read on `s`, plan
facts read on the elaborated plan `plan` from the counters `c0`, duties given. -/
def info (s : S3) (env : List Nat) (duties : List (Nat × Nat)) (inv : Bool) (c0 : Ctx)
    (plan : List (PStep Nat)) : Info :=
  let cs := capturesOf s env
  let get (a : Nat) : Option Authority := s.A[a]?
  ⟨cs,
   cs.filterMap fun a => (get a).map fun y => (a, y.footprint),
   cs.filterMap fun a => (get a).map fun y => (a, y.mode),
   cs.filter fun a => match get a with
     | some y => decide (s.ExercisableAt a y.mode)
     | none => false,
   cs.filterMap fun a => (get a).map fun y => (a, y.holder),
   env.filterMap fun p => (s.P[p]?).map fun pl => (p, pl.owner),
   env.map fun p => (p, s.D p),
   duties,
   prefixEffects inv c0 plan,
   retained inv c0 plan⟩

/-- **The rights a plan requires through captures** (B6.15.2): the captures its prefix effects
exercise, with the effect. -/
def required (inv : Bool) (c0 : Ctx) (plan : List (PStep Nat)) : List (Nat × Eff) :=
  (prefixEffects inv c0 plan).filterMap fun e =>
    match e.1 with
    | .capture a => some (a, e.2)
    | .param _ => none

end Ern.ControlFlow.B6
