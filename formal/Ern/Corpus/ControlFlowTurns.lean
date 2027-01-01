import Ern.Corpus.ControlFlowDesignate

/-!
# Designated plans: the turns of a loop (B3.5.3, B3.5.5, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowDesignate`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- **B-08**. In each turn a dependency opens an occurrence of a unit of the turn, and a deferred read uses it last: the
unit ends after this read, then the anchor. -/
def turnUnit (ps : List (Plan Θ₂ WX)) : Plan Θ₂ WX :=
  .scope { id := 9, unit := some ⟨.var 0, .var 3, [(none, 0)], [(30, 0)]⟩, names := [30, 20] } (line ps)

/-- The declarations of `turnUnit`: the place of the turn, of the site `i`, has an end of its own. -/
def turnDecl (i : Nat) (valued : List Nat := []) : Decls :=
  { flat 4 with valued := fun r => decide (r = ⟨i, 0, false⟩ ∨ (r.site = 0 ∧ r.ix ∈ valued)) }

theorem deferred_read_first :
    Frontiers (turnDecl 6) (line [put 1 1, .loop (turnUnit [obs 1 20, dep 30 20, put 30 7, later 0 (look 30)])])
      [(aft 19 (some none), [o12 30, o3 20])] := by decide +kernel

/-- **B-08**. An action selected on an error only: its body is no demand of the ordinary edge, whose frontier precedes it.
The error edge keeps the use. -/
theorem skipped_action :
    Frontiers (turnDecl 6)
      (line [put 1 1, .loop (turnUnit [obs 1 20, dep 30 20, put 30 7, look 30, later 0 (look 30) true])])
      [(aft 19, [o12 30, o3 20])] ∧
    Frontiers (turnDecl 7)
      (line [put 1 1, .block 5 none (.loop (turnUnit [obs 1 20, dep 30 20, put 30 7, look 30, later 0 (look 30) true,
        when' (.exit ⟨5, .error, 0⟩ none)]))])
      [(aft 25 (some (some ⟨5, .error, 0⟩)), [o12 30, o3 20]), (.branch 28 false none, [o12 30, o3 20])] := by
  decide +kernel

/-- **B-08**, with a unit that survives the turn: its occurrence stays open, each dependency is a demand of it, and the
anchor of the last turn is a second instance of one role. An explicit O12 at the end of the turn closes the occurrence. -/
theorem unit_across_turns :
    Misformed (turnDecl 0 [2]) (line [put 1 1, .loop (line [obs 1 20, dep 2 20, put 2 7, look 2])])
      (.multiple (.aut ⟨7, 0, true⟩)) ∧
    -- an explicit end of the unit in each turn closes its occurrence
    Frontiers (turnDecl 0 [2]) (line [put 1 1, .loop (line [obs 1 20, dep 2 20, put 2 7, look 2, endAt 2])])
      [(aft 21, [o3 20])] := by decide +kernel

/-- The suspension by the derivative of one turn ends with it: the next turn creates another one, and the stored role is
required across the turns. -/
theorem suspension_of_a_turn :
    Frontiers (flat 4 [] [2] [(10, [2])])
      (line [obs 1 20, keep 20 2, .loop (.cond (.var 0) (look 20) (line [obs 2 21, look 21]))])
      [(aft 17, [o3 21])] := by decide +kernel

end Ern.Corpus.ControlFlow
