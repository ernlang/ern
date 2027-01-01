import Ern.Corpus.ControlFlowExit
import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: rights, units and ends (B3.2–3, B3.6.2–3)

The conventions are those of `Ern.Corpus.ControlFlowStatic`. The unit 10 of a scope has the place 3 for owner: its root is held
there, and each operation on the name 10 declares the route through 3 (B3.2.2).
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

abbrev viaOwner (k : Nat) (b : Plan Θ₂ WX) : Decls := entryDecl (leaves' k) [] [] (routes [(10, [3])] b)
abbrev AdmitsUnit (k : Nat) (b : Plan Θ₂ WX) : Prop := Admits (viaOwner k b) (entryRules (leaves' k)) b
abbrev RejectsUnit (k : Nat) (b : Plan Θ₂ WX) (l : List (SCur × Clause)) : Prop :=
  Rejects (viaOwner k b) (entryRules (leaves' k)) b l

/-- The closing of a scope with a unit, at its O13. -/
abbrev freed (i : Nat) : SCur := .close none { pos := i, acts := [], binds := [], made := true } []

/-! ## Units -/

/-- An authority with an empty footprint, which derives from the root of the unit, is still active at the O13 (S1 §70.3). It
ends first in the variation. -/
def emptyRight (inner outer : Plan Θ₂ WX) : Plan Θ₂ WX :=
  .seq (.scope (cell 0 3 10) (.seq (put 10 1) (.seq (act (.split (.var 10) [[]]) (some 21)) inner))) outer

theorem empty_right_blocks :
    RejectsUnit 4 (emptyRight .skip (act (.release (.nth 21 0)))) [(freed 1, .descendant)] ∧
    AdmitsUnit 4 (emptyRight (act (.release (.nth 21 0))) .skip) := by decide +kernel

/-- An O4 moves the owner of the unit, and an O12 ends its new container: the storage dies with it (B3.3.1), and the due O13
finds no unit. The O13 comes first in the variation. -/
theorem owner_moves_away :
    RejectsUnit 6 (.scope (cell 0 3 10) (line [put 3 1, put 10 2, mv 3 4, endAt 4])) [(freed 0, .usable), (freed 0, .right)] ∧
    AdmitsUnit 6 (line [.scope (cell 0 3 10) (line [put 3 1, put 10 2]), mv 3 4, endAt 4]) := by decide +kernel

/-- An O14 whose owner has no exercisable `Modify` (S1 §71.3): an observation of it is used after the scope. The right is
given back before in the variation. -/
theorem owner_blocked :
    RejectsUnit 4 (line [put 3 1, obs 3 20, .scope (cell 0 3 10) (put 10 1), look 20])
      [(freed 9, .right), (.run 10, .right), (.opening 9, .right)] ∧
    AdmitsUnit 4 (line [put 3 1, obs 3 20, look 20, .scope (cell 0 3 10) (put 10 1)]) := by decide +kernel

/-- A unit written and read through its route, while its owner is not initialized. -/
abbrev usedUnit : Plan Θ₂ WX := .scope (cell 0 3 10) (line [put 10 2, look 10])

/-- The owner of the unit has an end of its own. -/
abbrev owned' (b : Plan Θ₂ WX) : Decls := entryDecl (leaves' 4) [3] [] (routes [(10, [3])] b)

/-- **A-2**. The unit is freed, then its owner is initialized and ends on its own. The O14 alone opens no occurrence of the
owner. -/
theorem uninit_owner :
    Frontiers (owned' usedUnit) usedUnit [] ∧
    Frontiers (owned' (line [usedUnit, put 3 1])) (line [usedUnit, put 3 1]) [(aft 9, [o12 3])] ∧
    Admits (owned' (line [usedUnit, put 3 1])) plain (line [usedUnit, put 3 1]) := by decide +kernel

/-- The unmet obligations of a given plan that ends the owner by `p` in the scope of the unit. -/
def unmetEnd (p : Plan Θ₂ WX) : Option (List (SCur × Clause)) :=
  ((Plan.scope (cell 0 3 10) (.seq (put 3 1) p)).check four plain 3000).map fun l => l.map fun x => (x.1.cur, x.2)

/-- **A-2**, on a plan that is given and not designated: an individual O12 of the owner would end the storage of the unit, and
its permission fails (B3.5.1). An explicit O12 has no such condition, and the due O13 finds no unit. -/
theorem owner_end_refused :
    unmetEnd (act (.fin (.endV (.var 3)))) = some [(freed 0, .usable), (freed 0, .right), (.run 5, .storage)] ∧
    unmetEnd (endAt 3) = some [(freed 0, .usable), (freed 0, .right)] := by decide +kernel

/-- The number of the due places is a fact of the control (B2.1.4, B3.6.1): two nested units exceed a capacity of one place,
and two units in sequence do not. -/
theorem capacity_of_nesting :
    Rejects four { plain with cap := 1 } (.scope (cell 0 3 10) (.scope (cell 1 2 11) .skip)) [(.opening 1, .capacity)] ∧
    Admits four { plain with cap := 2 } (.scope (cell 0 3 10) (.scope (cell 1 2 11) .skip)) ∧
    Admits four { plain with cap := 1 } (.seq (.scope (cell 0 3 10) .skip) (.scope (cell 1 2 11) .skip)) := by decide +kernel

end Ern.Corpus.ControlFlow
