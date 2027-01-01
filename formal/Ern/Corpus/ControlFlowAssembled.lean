import Ern.Corpus.ControlFlowLiteral

/-!
# Control flow corpus: the literal of three fields of B8.2.1 (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.2.1, B5.4.1, B6.3.2 and B3.5.5, on both machines, for the literal `{ a: move x, b: &y, c: move z }` itself.

* `assembled_requests`: the observations of `x`, `y` and `z`; the O3 of those of `x`, then of `z`; the `Modify` of `x`, then of `z`; the O4 to `a`, and the O3 of the `Modify` of `x`; the O8 of the observation of `y` to `b`; the O4 to `c`, and the O3 of the `Modify` of `z`. The end of the authority of a replacement comes at the first boundary after its O4 (B6.3.2; B3.5.5, step 2), and B5.4.1 fixes the order of the withdrawals and of the acquisitions, and says nothing of this end: the two texts agree;
* `assembled_state`: nothing ends the authority that the O8 has stored; the two sources are `Moved`: a read of `x` is refused, and a new initialization by its owner is legal;
* `held_back`: without the end of the replacement, its source cannot be initialized again by the owner.

The abandonment before the engagement, with the withdrawals of `z`, `y` and `x`: `abandoned_requests`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- `{ a: move x, b: &y, c: move z }`: the operands are the names 4, 5 and 6, the reservations 40, 41 and 42, and the replacements 50 and 52. -/
def triple : Literal Θc Empty where
  id := 1
  shape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]
  fields := [{ takes := .move (.var 4) 40 50, part := 1, into := .var 1 }, { takes := .share (.var 5) 41, part := 2, into := .var 2 }, { takes := .move (.var 6) 42 52, part := 3, into := .var 3 }]

/-- The names 0 to 3 designate the destination and its leaves, 4 to 6 the leaves `x`, `y` and `z`, whose contents are 11, 12 and 13; then the literal, and a new initialization of `x`. -/
def assembled : Program Θc Empty := callingIn [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (none, 0), (none, 0), (none, 0)] [(0, 0), (0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)] [] <|
  seqs [op1 (.write (.var 4) (num 11)), op1 (.write (.var 5) (num 12)), op1 (.write (.var 6) (num 13)), triple.plan, op1 (.write (.var 4) (num 15))]

theorem triple_formed : triple.Formed := by decide +kernel

/-- **The requests of the literal, in their order** (B8.2.1). The `other` is the O8 of the observation 5. -/
theorem assembled_requests (m : Mach) : Shown assembled m 63 [.enter [] 7, .write 1 4 [11], .write 2 5 [12], .write 3 6 [13], .derive 1 4 .observe, .derive 2 5 .observe, .derive 3 6 .observe, .release 4,
      .release 6, .derive 1 4 .modify, .derive 3 6 .modify, .move 7 4 0 1, .release 7, .other, .move 8 6 0 3, .release 8, .write 1 4 [15], .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-- **The state after the literal** (B8.2.1; S1 §62, §63, §65): the contents of `x` and `z` are in their fields; the reservations and the replacements are ended, and the authority 5 that the O8 has stored is not: it is active, held by the field `b`; the sources are `Moved`. A read of `x` is refused; its owner can initialize it again. -/
theorem assembled_state (m : Mach) : Shown assembled m 60 [.enter [] 7, .write 1 4 [11], .write 2 5 [12], .write 3 6 [13], .derive 1 4 .observe, .derive 2 5 .observe, .derive 3 6 .observe, .release 4,
      .release 6, .derive 1 4 .modify, .derive 3 6 .modify, .move 7 4 0 1, .release 7, .other, .move 8 6 0 3, .release 8]
    fun σ => (σ.st.V 1, σ.st.V 3) = (some 11, some 13) ∧ (σ.st.S.I 4, σ.st.S.I 6) = (.moved, .moved) ∧ (∀ a ∈ [4, 6, 7, 8], (σ.st.S.A[a]?).map (·.active) = some false) ∧ (σ.st.S.A[5]?).map (fun y => (y.active, y.mode, y.holder)) = some (true, .observe, .place 2) ∧
      ¬ Read3Pre (σ.st.S.view 0) 1 (region σ.st.S 4) ∧ Write3Pre (σ.st.S.view 0) 1 (region σ.st.S 4) := by
  cases m <;> exact shown (by decide +kernel)

/-- **Why the replacement ends there** (B6.3.2; B3.5.5): just after the O4 of `x`, its `Modify` is still active, and its owner cannot initialize `x` again. -/
theorem held_back (m : Mach) : Shown assembled m 44 [.enter [] 7, .write 1 4 [11], .write 2 5 [12], .write 3 6 [13], .derive 1 4 .observe, .derive 2 5 .observe, .derive 3 6 .observe, .release 4,
      .release 6, .derive 1 4 .modify, .derive 3 6 .modify, .move 7 4 0 1]
    fun σ => ¬ Write3Pre (σ.st.S.view 0) 1 (region σ.st.S 4) ∧ Write3Pre (σ.st.S.view 0) 7 (region σ.st.S 4) := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
