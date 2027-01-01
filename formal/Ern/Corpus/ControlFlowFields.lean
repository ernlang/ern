import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: the five kinds of fields of an environment (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.3.1–3, B6.5.2 and B8.2.1, on both machines, for the environment `{ a: &mut c, b: n, d: move f, e: &y, g: compute() }`.

* `five_formed`, `five_runs`: its construction: both replacements in the order of the fields, one O3 for the temporary of the move only, the uses of both captures, their ends, and the write of `c` by its owner;
* `moved_refused`, `captured_refused`: the source of the move is read after the construction; the owner writes `c` under the capture;
* `observed_refused`, `anchored_runs`: the same write under an observation that an O8 has stored, and under a dependence that an O5 has attached and that remains (B6.5.2).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Fields

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The construction (B6.3.1–3) -/

abbrev quintet : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- `{ a: &mut c, b: n, d: move f, e: &y, g: compute() }`: `c`, `f`, `y` and `n` are the places 3 to 6, the value of `compute` goes to 7, and the environment is 8. -/
def five : Literal Θk Empty where
  id := 3
  shape := quintet
  fields := [{ takes := .lend (.var 3) 60 61, part := 1, into := .var 9 }, { takes := .copy (.var 6) 62, part := 2, into := .var 10 }, { takes := .move (.var 4) 63 64, part := 3, into := .var 11 },
    { takes := .share (.var 5) 65, part := 4, into := .var 12 }, { eval := once (.write (.var 7) (datum 9)), takes := .nested (.var 7), part := 5, into := .var 13 }]

theorem five_formed : five.Formed := by decide

/-- The construction, then `rest`. -/
def holding (rest : List PlanK) : Program Θk Empty := scene [leaf, leaf, leaf, leaf, leaf, quintet] [] (steps ([once (.write (.var 3) (datum 5)), once (.write (.var 4) (datum 7)), once (.write (.var 5) (datum 6)), once (.write (.var 6) (datum 4)), five.plan] ++ rest))

/-- A write through the first capture and a read through the second one; both end, and the owner of `c` writes it and reads it, and the other fields are read. -/
def released : Program Θk Empty := holding [once (.follow (.var 9) leaf) (some 45), once (.write (.var 45) (datum 8)), once (.follow (.var 12) leaf) (some 46), once (.readV (.var 46)) (some 47), once (.release (.var 46)), once (.release (.var 45)),
  once (.readV (.var 3)) (some 48), once (.write (.var 3) (datum 1)), once (.readV (.var 3)) (some 49), once (.readV (.var 10)) (some 50), once (.readV (.var 11)) (some 51), once (.readV (.var 13)) (some 52)]

/-- **The five kinds of fields** (B6.3.2; B8.2.1): the three reservations and the copy in the order of the fields, and the nested evaluation; the O3 of `c`, then that of `f`; their replacements in the same order; then each field in this order. The only O3 that follows is that of the temporary of the move: the observation of `y`
and the replacement of `c` are stored. -/
theorem five_runs (m : Mach) : Walked (released) m [.enter [] 14, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .write 5 5 [6], .write 6 6 [4], .derive 3 3 .observe, .read 6 6, .derive 4 4 .observe, .derive 5 5 .observe,
      .write 7 7 [9], .release 9, .release 10, .derive 3 3 .modify, .derive 4 4 .modify, .install 12 9, .write 8 10 [4], .move 13 4 8 11, .release 13, .install 11 12, .move 7 7 8 13, .read 8 9, .write 12 3 [8], .read 8 12, .read 11 5,
      .release 11, .release 12, .read 3 3, .write 3 3 [1], .read 3 3, .read 8 10, .read 8 11, .read 8 13, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ [47, 48, 49, 50, 51, 52].map (seenAt σ) = [some (.data [6]), some (.data [8]), some (.data [1]), some (.data [4]), some (.data [7]), some (.data [9])] := by
  refine walked 116 [] ?_
  decide +kernel

/-- The source of the move is `Moved`: the first condition that fails is that of S1 §66 on the initialization. -/
def reading : Program Θk Empty := holding [once (.readV (.var 4)) (some 45)]

theorem moved_refused (m : Mach) : Walked (reading) m [.enter [] 14, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .write 5 5 [6], .write 6 6 [4], .derive 3 3 .observe, .read 6 6, .derive 4 4 .observe, .derive 5 5 .observe,
      .write 7 7 [9], .release 9, .release 10, .derive 3 3 .modify, .derive 4 4 .modify, .install 12 9, .write 8 10 [4], .move 13 4 8 11, .release 13, .install 11 12, .move 7 7 8 13] (Refuses (reading) (.read 4 4) (66, 1, 2)) := by
  refine walked 80 [] ?_
  decide +kernel

/-- The owner of `c` writes it by its root under the capture. -/
def writing : Program Θk Empty := holding [once (.write (.var 3) (datum 8))]

theorem captured_refused (m : Mach) : Walked (writing) m [.enter [] 14, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .write 5 5 [6], .write 6 6 [4], .derive 3 3 .observe, .read 6 6, .derive 4 4 .observe, .derive 5 5 .observe,
      .write 7 7 [9], .release 9, .release 10, .derive 3 3 .modify, .derive 4 4 .modify, .install 12 9, .write 8 10 [4], .move 13 4 8 11, .release 13, .install 11 12, .move 7 7 8 13] (Refuses (writing) (.write 3 3 [8]) (67, 1, 3)) := by
  refine walked 80 [] ?_
  decide +kernel

/-! ## A stored observation and a dependence (B6.5.2) -/

/-- The place 3 is written through the authority `50`, while the place 4 holds an observation of 3 that derives from `50`, or depends on `50` by an O5. -/
def writtenUnder (stored : Bool) : Program Θk Empty := scene [leaf, leaf] [] (steps ([once (.write (.var 3) (datum 5)), once (.derive (.var 3) .modify) (some 50)] ++
  (if stored then [once (.derive (.var 50) .observe) (some 51), once (.install (.var 51) (.var 4))] else [once (.write (.var 4) (datum 7)), once (.depend (.var 4) (.var 50))]) ++ [once (.write (.var 50) (datum 6)), once (.readV (.var 50)) (some 45)]))

theorem observed_refused (m : Mach) : Walked (writtenUnder true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .modify, .derive 5 3 .observe, .install 6 4] (Refuses (writtenUnder true) (.write 5 3 [6]) (67, 1, 3)) := by
  refine walked 20 [] ?_
  decide +kernel

/-- The dependence is still there after the write. -/
theorem anchored_runs (m : Mach) : Walked (writtenUnder false) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .modify, .write 4 4 [7], .depend 4 5, .write 5 3 [6],
      .read 5 3] fun σ => seenAt σ 45 = some (.data [6]) ∧ σ.st.S.D 4 ≠ [] := by
  refine walked 23 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Fields
