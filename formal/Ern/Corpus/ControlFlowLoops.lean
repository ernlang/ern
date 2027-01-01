import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: loops (B3.6.4, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- **CF-T04**. An observation carried to the next turn blocks its write (S1 §67); the turn that creates it ends it. -/
theorem carried_right :
    Rejects four plain (line [put 1 1, obs 1 20, while' (put 1 2), look 20]) [(.run 17, .right), (.run 17, .exclusive)] ∧
    Admits four plain (line [put 1 1, while' (line [put 1 2, obs 1 20, look 20])]) := by decide +kernel

/-- **CF-T05**. `continue` bypasses the write that follows an O12, and the next turn reads (S1 §66, §69); it writes before it
leaves the turn. -/
theorem bypassed_write :
    Rejects four plain (line [put 1 1, while' (line [look 1, endAt 1, ask 31, on 31 next, put 1 2])])
      [(.run 13, .content)] ∧
    Admits four plain (line [put 1 1, while' (line [look 1, endAt 1, ask 31, on 31 (line [put 1 3, next]), put 1 2])]) := by
  decide +kernel

/-- **CF-T48**. The reuse of a place in each turn. A right of the preceding turn on the ended value is a second instance of
its role (B3.2.1); the anchor of a dependent place, which is the root itself, survives the O12 of the value and blocks it
(S1 §69). The end of the dependent value removes both. -/
theorem reuse_in_a_loop :
    Misformed four (line [put 1 1, .loop (line [look 1, obs 1 20, dep 2 20, endAt 1, put 1 2])])
      (.multiple (.aut ⟨11, 0, true⟩)) ∧
    Rejects four plain (line [put 1 1, .loop (line [look 1, dep 2 1, endAt 1, put 1 2])]) [(.run 14, .anchor)] ∧
    Admits four plain (line [put 1 1, .loop (line [look 1, obs 1 20, dep 2 20, endAt 2, endAt 1, put 1 2])]) ∧
    Admits four plain (line [put 1 1, .loop (line [look 1, dep 2 1, endAt 2, endAt 1, put 1 2])]) := by decide +kernel

end Ern.Corpus.ControlFlow
