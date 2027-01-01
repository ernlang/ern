import Ern.ControlFlow.Hygiene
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

/-- A deferred body that registers another one. The end of the observation 20 falls inside it, on its closing edge. -/
def nestedDefer : Plan Θ₂ WX := local' [put 1 1, obs 1 20, later 0 (line [later 1 (look 1), look 20]), look 20]

/-- Its frontier, and its acceptance. -/
theorem nested_admitted : nestedDefer.Formed [] false ∧
    Frontiers four nestedDefer [(.after 16 false (some none), [o3 20])] ∧ Admits four plain nestedDefer := by decide +kernel

/-- The alternatives by closing edge of a deferred body share its registration sites (B2.7.1, B3.5.5): the designated plan, where
the body has two of them, is formed as the source is. -/
theorem nested_formed : ∃ d, Designated four nestedDefer d ∧ d ≠ nestedDefer ∧ d.Formed [] false :=
  have h := (designated_of nested_admitted.2.1).1
  ⟨_, h, fun e => absurd (congrArg (fun p => p.skel.size) e) (by decide +kernel), designated_formed h nested_admitted.1⟩

end Ern.Corpus.ControlFlow
