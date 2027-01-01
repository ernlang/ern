import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: exits and divergence (B3.6.4, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- **B-06**. The O4 of a whole after a loop that writes its second part on the exit by `break` only: with no turn, or after
turns that go on, the part is not initialized (S1 §63.3). Every incomplete exit writes it in the variation. The infinite
executions of a loop without exit reach no O4. -/
theorem incomplete_exits :
    Rejects (entryDecl pairs') (entryRules pairs')
      (line [put 2 1, while' (line [ask 31, on 31 next, put 3 1, leave]), mv 1 5]) [(.run 29, .content)] ∧
    Admits (entryDecl pairs') (entryRules pairs')
      (line [put 2 1, while' (line [ask 31, on 31 next, put 3 1, leave]) (put 3 2), mv 1 5, look 5]) ∧
    Admits (entryDecl pairs') (entryRules pairs') (line [put 2 1, .loop (put 4 1), mv 1 5]) := by decide +kernel

/-- **B-07**. A read before an infinite loop is judged at the read. A branch that diverges, or that stops by `trap`, does not
reach the join: only the other one counts (B1-D01, B3.6.4). -/
theorem before_divergence :
    Rejects four plain (line [look 1, .loop .skip]) [(.run 1, .content)] ∧
    Admits four plain (line [ask 30, on 30 (put 1 1) (.loop .skip), look 1]) ∧
    Admits four plain (line [ask 30, on 30 (put 1 1) .trap, look 1]) := by decide +kernel

end Ern.Corpus.ControlFlow
