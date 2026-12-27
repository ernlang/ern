import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: units and selected actions of the turns (B5.6.1–2, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The place of the unit of the position `i` has an end of its own, and the root of this unit is reached through its owner. -/
abbrev AdmitsTurn (i : Nat) (b : Plan Θ₂ WX) : Prop :=
  Admits { entryDecl (leaves' 4) [] [] (routes [(30, [3])] b) with valued := fun r => decide (r = ⟨i + 1, 0, false⟩) } plain b

abbrev opened' : List (Plan Θ₂ WX) := [obs 1 20, dep 30 20, put 30 7]

private theorem ordinary_turn :
    AdmitsTurn 5 (line [put 1 1, .loop (turnUnit (opened' ++ [later 0 (look 30)]))]) := by decide +kernel

private theorem error_turn : AdmitsTurn 6 (line [put 1 1, .block 5 none (.loop (turnUnit (opened' ++ [look 30,
    later 0 (look 30) true, ask 31, on 31 (.exit ⟨5, .error, 0⟩ none)])))]) := by decide +kernel

private theorem continued_turn : AdmitsTurn 7 (line [put 1 1, .block 9 none (.loop (.block 8 none (turnUnit (opened' ++ [look 30,
    later 0 (look 30) true, ask 31, on 31 next]))))]) := by decide +kernel

/-- **B-08**. In each turn a unit whose occurrence a dependency opens, with a deferred read that uses it last; with an action
selected on an error only, on both reasons, and with `continue`. -/
theorem units_of_turns :
    AdmitsTurn 5 (line [put 1 1, .loop (turnUnit (opened' ++ [later 0 (look 30)]))]) ∧
    AdmitsTurn 6 (line [put 1 1, .block 5 none (.loop (turnUnit (opened' ++ [look 30, later 0 (look 30) true, ask 31,
      on 31 (.exit ⟨5, .error, 0⟩ none)])))]) ∧
    AdmitsTurn 7 (line [put 1 1, .block 9 none (.loop (.block 8 none (turnUnit (opened' ++ [look 30, later 0 (look 30) true,
      ask 31, on 31 next]))))]) := ⟨ordinary_turn, error_turn, continued_turn⟩

end Ern.Corpus.ControlFlow
