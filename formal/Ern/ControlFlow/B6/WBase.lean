import Ern.ControlFlow.B6.Run
import Ern.ControlFlow.B6.OwnStore
import Ern.ControlFlow.B5.AggregateWitnesses

/-!
# B6 — common tools of the witnesses (B6.3.4; B4.10)

Witness-side helpers of block B6: summaries of projected traces, the rendering of their accepted
steps, the renaming of two authority identities in a view, the field shapes of the witnesses. No
module of general statements imports this module.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (KOp KMode PStep)
open Ern.ControlFlow.B4.PW (toOp)

/-- How a trace ends, without the witnesses of the refused request. -/
inductive SS where
  | done
  | refused (o : KOp Nat) (v : RV)
  | unresolved
deriving DecidableEq, Repr

/-- The end of a trace. -/
def ss : Stop → SS
  | .done => .done
  | .refused st _ v => .refused st.op v
  | .unresolved _ => .unresolved

/-- The rendered accepted steps of a trace. -/
def opsOf (t : STrace) : List Op := t.steps.map fun x => toOp x.1.op

/-- The accepted plan operations of a trace. -/
def kopsOf (t : STrace) : List (KOp Nat) := t.steps.map (·.1.op)

/-- The verdict of a plan after a prefix, with the three correspondence checks: accepted steps,
end, witness correspondence, discipline with own storage, own storage correspondence. -/
def ck (pre : List Op) (p : List SStep) (specs : List OwnSpec) :
    Option (Nat × SS × Bool × Bool × Bool) :=
  (stB pre p).map fun t =>
    (t.steps.length, ss t.stop, witTrace t, discipline6 t, ownCheck specs t)

/-- The transposition of `a` and `b`. -/
def sw (a b n : Nat) : Nat := if n = a then b else if n = b then a else n

/-- A view with the authority identities `a` and `b` exchanged: in the list of authorities, in
origins and in anchors (places are not renamed: S1 §39, §42, two identity spaces). -/
def View.swapA (a b : Nat) (v : View) : View :=
  { v with
    auths := (List.range v.auths.length).filterMap fun i =>
      (v.auths[sw a b i]?).map fun y => { y with origin := y.origin.map (sw a b) }
    anchors := v.anchors.map (·.map (sw a b)) }

/-- The final view of a trace. -/
def STrace.last (t : STrace) : View := t.before t.steps.length

/-- An `&x` field of source `s` stored in the leaf `l`, the right over the leaf given by `dr`. -/
def obsF (s l dr : Nat) : LField := .obs (.abs s) [] [.abs s] (.abs l) (.abs dr)

/-- An `&mut x` field of source `s` stored in the leaf `l`. -/
def mutF (s l dr : Nat) : LField := .mut (.abs s) [] [.abs s] (.abs l) (.abs dr)

/-- A direct move of the place `s` into the field place `l`. -/
def moveF (s l dr : Nat) : LField := .move (.abs s) [] [.abs s] (.abs s) (.abs l) (.abs dr) [.abs l]

end Ern.ControlFlow.B6.W
