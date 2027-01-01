import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: ends, transfers and pins (B3.6.3; S1 §62, §63, §69, §75)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- An O3 of an authority on which a usable place depends (S1 §62.3–4); the dependent value ends first. -/
theorem anchor_release :
    Rejects four plain (line [put 1 1, obs 1 20, put 2 1, dep 2 20, rel 20]) [(.run 16, .anchor)] ∧
    Admits four plain (line [put 1 1, obs 1 20, put 2 1, dep 2 20, endAt 2, rel 20]) := by decide +kernel

/-- An O4 between a value of two parts and a value of one leaf (S1 §63.2), and between two values of one shape. -/
theorem transfer_shapes :
    Rejects (entryDecl pairs') (entryRules pairs') (line [put 2 1, put 3 1, mv 1 4]) [(.run 8, .shape)] ∧
    Admits (entryDecl pairs') (entryRules pairs') (line [put 2 1, put 3 1, mv 1 5]) := by decide +kernel

/-- A pinned value: its O12 is refused (S1 §69), and the withdrawal needs the declared end of the obligation (S1 §75). -/
theorem pinned_value :
    Rejects four { plain with ended := fun i => decide (i = 5) } (line [put 1 1, pinAt 1 50, endAt 1, unpinAt 1 50])
      [(.run 9, .pin)] ∧
    Rejects four plain (line [put 1 1, pinAt 1 50, unpinAt 1 50, endAt 1]) [(.run 9, .pin)] ∧
    Admits four { plain with ended := fun i => decide (i = 5) } (line [put 1 1, pinAt 1 50, unpinAt 1 50, endAt 1]) := by
  decide +kernel

end Ern.Corpus.ControlFlow
