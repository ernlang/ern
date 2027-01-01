import Ern.Corpus.ControlFlowMaking

/-!
# Control flow corpus: the error of the constructor of closures (test module)

The first program of `ControlFlowMaking`, on both machines: `prepare` fails, `make` gives its error, and the owner of the file moves the file and closes it.

* `failing_runs`: the whole execution; `error_leaves`: the state after the O7 of `make`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Making

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-- **An error of the third field** (B6.3.2; B6.4): the error is prepared in the result, the storage of the call ends, then the reservation of the file and that of the counter end, the last one first, and nothing has been transferred. The file is then used again by its owner: its value goes to another place, with its duty, and is closed there. -/
theorem failing_runs (m : Mach) : Walked (program true) m [.enter [] 14, .write 0 0 [5], .write 1 1 [49], .write 2 2 [0], .derive 0 0 .observe, .derive 1 1 .observe, .derive 2 2 .observe, .release 6, .release 7, .release 8, .derive 0 0 .modify,
      .derive 1 1 .modify, .derive 2 2 .modify, .derive 3 3 .modify, .enter [9, 10, 11, 12] 14, .write 13 14 [0], .write 15 16 [1], .read 15 16, .derive 9 0 .observe, .derive 10 1 .observe, .open 3, .derive 11 2 .observe, .release 22,
      .derive 11 2 .modify, .derive 21 28 .modify, .enter [23, 24] 5, .write 25 31 [0], .write 26 32 [1], .read 26 32, .write 23 2 [2], .write 27 35 [5], .write 27 34 [2], .move 27 33 24 28, .exit, .read 21 29, .move 21 30 16 20, .write 16 18 [2], .write 16 21 [0], .write 16 22 [0], .free 28, .release 20, .release 19, .move 16 17 12 3, .exit, .read 3 4, .read 3 6, .move 1 1 5 13, .read 5 13, .write 5 13 [0], .read 0 0, .read 2 2, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 70 = some (.data [2]) ∧ seenAt σ 71 = some (.data [5]) ∧ seenAt σ 72 = some (.data [49]) ∧ seenAt σ 73 = some (.data [5]) ∧ seenAt σ 74 = some (.data [2]) := by
  refine walked 201 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Making
