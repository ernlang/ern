import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: deferred actions and placement (B3.1.1, B3.5.5, B5.6.1–2, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Deferred actions -/

/-- **CF-T06**. The end of the observation comes after the deferred read, although a read precedes it in the text; a write
between them is refused (S1 §67). -/
theorem deferred_last_use :
    Frontiers four (local' [put 1 1, obs 1 20, later 0 (look 20), look 20]) [(aft 11 (some none), [o3 20])] ∧
    Admits four plain (local' [put 1 1, obs 1 20, later 0 (look 20), look 20]) ∧
    Rejects four plain (local' [put 1 1, obs 1 20, later 0 (look 20), put 1 2])
      [(.run 22, .right), (.run 22, .exclusive)] := by decide +kernel

/-- **CF-T16**. The body reads the source that an O4 consumed (S1 §63, §66): the action is not dropped. The source stays, or
it is written again. -/
theorem deferred_consumed :
    Rejects four plain (local' [put 1 1, later 0 (look 1), mv 1 2]) [(.run 7, .content)] ∧
    Admits four plain (local' [put 1 1, later 0 (look 1), look 1]) ∧
    Admits four plain (local' [put 1 1, later 0 (look 1), mv 1 2, put 1 4]) := by decide +kernel

end Ern.Corpus.ControlFlow
