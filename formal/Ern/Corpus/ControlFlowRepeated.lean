import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a deferred use on `continue` and on an error (test module)

B-08 and the last part of B8.2.1, on both machines, with an `errdefer`: in each turn, the place 40 gets a dependence on a fresh observation `a` of `x`, then an O10, and an `errdefer` or a `defer` that reads it is registered. The turn ends by `continue` if the device answers, and the
function by an error otherwise.

* `skipped_turn`, `last_turn`: with an `errdefer`, the edge of `continue` ends the dependent value and its anchor at the start of its closing, since the body is not selected; the edge of the error keeps them until the body has read;
* `deferred_turn`: with a `defer`, both edges keep them; `early_anchor`: the end of the anchor before the deferred read is refused.

The static part of B-08 is in `Ern/Corpus/ControlFlowTurns.lean`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- The transfer of `continue`, and that of the return of the error. -/
abbrev again' : Way := ⟨9, .ordinary, 0⟩
abbrev failed : Way := ⟨90, .error, 1⟩

/-- The ends of a turn: the dependent value, then its anchor, at the position `p` of the closing by `w`. -/
def endsAt (w : Way) (p : Pos) : List ((Option Way × Pos) × EndOp) := [((some w, p), .endV (.var 40)), ((some w, p), .release (.var 61))]

/-- `for { let a = &x; W := …(a); W = 5; errdefer read(W); if ask { continue } else { return ::Err(5) } }`; a `defer` if `err` is false. -/
def turning (errOnly : Bool) (E : List ((Option Way × Pos) × EndOp)) : Program Θk Empty := calls [(40, leaf), (42, leaf)] (.seq (once (.write (.var 42) (datum 4))) (.loop (.block 9 none (.scope { id := 5, ends := E }
  (steps [once (.write (.var 40) (datum 0)), once (.derive (.var 42) .observe) (some 61), once (.depend (.var 40) (.var 61)), once (.write (.var 40) (datum 5)),
    .register { site := 1, errOnly := errOnly, region := { id := 6 } } (once (.readV (.var 40))), exchange 10 (datum 0) (err 5 1), .exit again' none]))))) []

/-- The first edge ends early, the second one after the last action. -/
def filtered : Program Θk Empty := turning true (endsAt again' .start ++ endsAt failed .last)

/-- B-08: on `continue` the `errdefer` is not selected: the ends come at the start of the closing, the dependent value before its anchor, and nothing is left on the place 40. -/
theorem skipped_turn (m : Mach) : Walked (filtered) m (opening 7 ++ [.write 10 12 [4], .write 9 11 [0], .derive 10 12 .observe, .depend 11 11, .write 9 11 [5], .swap 2 true, .endV 11,
      .release 11]) (fun σ => σ.st.S.D 11 = [] ∧ σ.st.S.I 11 = .uninit) := by
  refine walked 65 [true] ?_
  decide +kernel

/-- B-08: the second turn opens a fresh occurrence, with the anchor 12; the O10 after the O5 opens none. On the error the body reads the place, then the ends follow, once each; the visit of the skipped action in the first turn has ended nothing twice. -/
theorem last_turn (m : Mach) : Walked (filtered) m (opening 7 ++ [.write 10 12 [4], .write 9 11 [0], .derive 10 12 .observe, .depend 11 11, .write 9 11 [5], .swap 2 true, .endV 11, .release 11, .write 9 11 [0], .derive 10 12 .observe,
      .depend 11 12, .write 9 11 [5], .swap 2 false, .write 8 10 [5], .write 8 9 [2], .read 9 11, .endV 11, .release 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 117 [true, false] ?_
  decide +kernel

/-- B8.2.1, a deferred use on `continue`: the `defer` is selected on both edges, and the region of the turn is kept until its read. -/
theorem deferred_turn (m : Mach) : Walked (turning false (endsAt again' .last ++ endsAt failed .last)) m (opening 7 ++ [.write 10 12 [4], .write 9 11 [0], .derive 10 12 .observe, .depend 11 11, .write 9 11 [5], .swap 2 true, .read 9 11,
      .endV 11, .release 11, .write 9 11 [0], .derive 10 12 .observe, .depend 11 12, .write 9 11 [5], .swap 2 false, .write 8 10 [5], .write 8 9 [2], .read 9 11, .endV 11, .release 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 124 [true, false] ?_
  decide +kernel

/-- B-08: the O3 of the anchor before the deferred read is refused at S1 §62.4: the value that depends on it is still there. -/
theorem early_anchor (m : Mach) : Walked (turning false [((some again', .start), .release (.var 61)), ((some again', .last), .endV (.var 40))]) m (opening 7 ++ [.write 10 12 [4], .write 9 11 [0], .derive 10 12 .observe, .depend 11 11,
      .write 9 11 [5], .swap 2 true]) (Refuses (turning false [((some again', .start), .release (.var 61)), ((some again', .last), .endV (.var 40))]) (.release 11) (62, 4, 1)) := by
  refine walked 56 [true] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
