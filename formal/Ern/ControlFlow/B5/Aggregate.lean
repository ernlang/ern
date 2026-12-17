import Ern.ControlFlow.B4.PlanFacts

/-!
# B5 — aggregate operand preparation (B5.4)

* `Field`, `elabLit`: the plan of an aggregate literal on its successful establishment (B5.4.1):
  fields in textual order (an `O1 Observe` reservation at a direct move position, the plan of a
  nested production otherwise), then the ends of the reservations in field order, then their
  replacement rights in field order, then the transfers into the fields in field order.
* `literal_creates_no_entry`: the `O6` steps of the plan of a literal are exactly those of its
  nested productions: no invocation is created for the literal itself.
* `Staged`, `dispositionOK`: the check of B5.4.2 on the values staged when an edge may abandon
  them: a value bearing a mandatory duty needs a name and a registered legal error action that
  designates it.

Not represented: copies at their positions, captures, partial nested constructions (they are
plans of their own), the selected interruption (B5.3, B5.5: `Ern.ControlFlow.B5.elabEdge`), what a
duty is and the legality of an error action (Specs 4, 8), refinement of the materialization.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.ControlFlow.B4 (KOp PStep Phase)

/-- A field of an aggregate literal (B5.4.1): a direct move of a source (the authority designating
it, its footprint, its place, the field place), or a nested production with its own plan. -/
inductive Field where
  | move (src : Nat) (fp : List Nat) (place dst : Nat)
  | nested (plan : List (PStep Nat))

/-- The textual phase: reservations at direct move positions, nested plans elsewhere. -/
def litPhase1 : List Field → List (PStep Nat)
  | [] => []
  | .move src fp _ _ :: l => ⟨.derive src fp .observe, .body, []⟩ :: litPhase1 l
  | .nested p :: l => p ++ litPhase1 l

/-- The direct moves, in field order. -/
def litMoves : List Field → List (Nat × List Nat × Nat × Nat)
  | [] => []
  | .move src fp pl dst :: l => (src, fp, pl, dst) :: litMoves l
  | .nested _ :: l => litMoves l

/-- **The plan of a literal on success** (B5.4.1): from the identity `n` of its first reservation
(the reservations are numbered in field order when the nested productions create no authority
before them). -/
def elabLit (n : Nat) (fs : List Field) : List (PStep Nat) :=
  let ms := litMoves fs
  litPhase1 fs ++ (List.range ms.length).map (fun i => ⟨.release (n + i), .body, []⟩) ++
    ms.map (fun m => ⟨.derive m.1 m.2.1 .modify, .body, []⟩) ++
    ms.map (fun m => ⟨.transfer m.2.2.1 m.2.2.2, .body, []⟩)

/-- An `O6` step. -/
def isEnter (s : PStep Nat) : Bool :=
  match s.op with
  | .enter _ _ => true
  | _ => false

/-- The plans of the nested productions, in textual order. -/
def nestedPlans : List Field → List (PStep Nat)
  | [] => []
  | .move .. :: l => nestedPlans l
  | .nested p :: l => p ++ nestedPlans l

theorem litPhase1_enter : ∀ fs : List Field,
    (litPhase1 fs).filter isEnter = (nestedPlans fs).filter isEnter
  | [] => rfl
  | .move src fp pl dst :: l => by
    simp only [litPhase1, nestedPlans, List.filter_cons]
    exact litPhase1_enter l
  | .nested p :: l => by
    simp only [litPhase1, nestedPlans, List.filter_append]
    rw [litPhase1_enter l]

theorem filter_map_none {α : Type} (l : List α) (f : α → PStep Nat) (h : ∀ a, isEnter (f a) = false) :
    (l.map f).filter isEnter = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.filter_cons, h a]; exact ih

/-- **No invocation for a literal** (B5.4.1): the `O6` steps of the plan of a literal are exactly
those of its nested productions, in order. -/
theorem literal_creates_no_entry (n : Nat) (fs : List Field) :
    (elabLit n fs).filter isEnter = (nestedPlans fs).filter isEnter := by
  simp only [elabLit, List.filter_append]
  rw [litPhase1_enter, filter_map_none _ _ (fun _ => rfl), filter_map_none _ _ (fun _ => rfl),
    filter_map_none _ _ (fun _ => rfl)]
  simp only [List.append_nil]

/-! ## Values staged at an abandonable edge (B5.4.2) -/

/-- A value staged for an operand or a field when an edge may abandon it (B5.4.2): whether it
bears a mandatory duty, whether a name designates it, whether a registered legal error action
designates it. -/
structure Staged where
  duty : Bool
  named : Bool
  errAction : Bool
deriving DecidableEq, Repr

/-- **Disposition of staged values** (B5.4.2): every staged value bearing a mandatory duty is
designated by a name and by a registered legal error action. An anonymous value bearing a duty
has none and is refused. Not represented: what a duty is, the legality of the action, the direct
reserved move of the positive contrast. -/
def dispositionOK (vs : List Staged) : Bool :=
  vs.all fun v => !v.duty || (v.named && v.errAction)

end Ern.ControlFlow.B5
