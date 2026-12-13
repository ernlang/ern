import Ern.Corpus.MM23H

/-!
# Corpus DN001: refinement case (test module)

The refinement case T2-R of corpus DN001, fixed by the task material: the library run of T2
(`Ern.Corpus.DN001Kernel.T2`) translated into the elementary memory machine by the reference
refinement of `specs/ERN_Memory_Model_Specification_v0.1.md` (§82, Part XIV). This is a test
module: no model module imports it.

The translation and its parameters are those of `Ern.Corpus.MM23H`: the test layout `piOf`, the
placement `topPlacement`, the tokens `100 + r`, the reference encoding `pe8`, the obligations
`obR`, `obW` of `Ern.MemoryModel.Refinement.Runs`; the run is a library simulation run (`LSim`, by
`lsimOf`), in which `issue` is the derived library operation (`split` then `store`) and `reset`
the derived reset (`derive` then `release`). The docstring gives the identifier, the expected
result with its source ("task material" and the clause), the obtained result and the class (`R`,
refinement).
-/

namespace Ern.Corpus.DN001Refinement

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.MemoryModel.Refinement
  Ern.MemoryModel.RefinementArena Ern.Corpus Ern.Corpus.MM23H
open Ern.MemoryModel.Refinement.Runs (piOf obR wv)

/-- Contract of T2-R (§48): nothing shared, pinned, externally done or deallocable; nothing
declared disjoint; every allocation request satisfiable. -/
abbrev KR : K := KT {} false true

/-- The run of T2 as library operations (§72, §67, §71, §76, §77, §62, §78, §66): frame 1 with the
arena value 0, the provider 1, `d1` (2) and `d2` (3); storage 4 (leaf 5) owned by 0, its root
authority 4 the `internal` of the arena; `issue(A, [5], d1)` gives `b1` (5); `write3(b1, [5])` with
the representations `wv`; `release(b1)`; `reset(A)`; `issue(A, [5], d2)` gives `b2` (7);
`read3(b2, [5])`. -/
def lr : List LOp := [.kernel (.enter [] [lf, lf, lf, lf]), .kernel (.write 1 [1] wv),
  .kernel (.alloc 1 0 [lf, pt 4]), .kernel (.write 0 [0] wv), .newArena [] 4 4, .issue 0 [5] 2,
  .kernel (.write 5 [5] wv), .kernel (.release 5), .reset 0, .issue 0 [5] 3,
  .kernel (.read 7 [5])]

/-- Parameters of T2-R, fixed once from its final places (§82). -/
def πr : Params Unit := piOf (placesOf [] lr) []

/-- State of T2-R after its first `n` steps (§82.7). -/
def ltr (n : Nat) : LState × Machine.State := lfin KR [] πr (lr.take n)

/-- **T2-R** (class R). The run of T2 translated into the elementary memory machine. Expected
(task material, §86, §82.7): the bytes read through `b2` are those written through `b1`. Obtained:
the same. The translated run is reached before the write through `b1` (6 steps), after it (7),
before the read through `b2` (10) and after it (11), each with the conclusions of `lsimulation`
(`LSim`). Before the write the range of leaf 5 is not initialized; the write through `b1` is
realized by one raw write of that range with `wv 5`. The read through `b2` is `ok` in the kernel
and realized by one raw read of the range of leaf 5, `ok` (§82.2, §15), which returns the bytes
present right after the write through `b1`, namely `wv 5` on 8 bytes (§16 ¶5, §86: `release`,
`reset` and the reissuance change no byte of that range). -/
theorem T2R : LSim KR [] πr (ltr 6) ∧ LSim KR [] πr (ltr 7) ∧ LSim KR [] πr (ltr 10) ∧
    LSim KR [] πr (ltr 11) ∧
    initOf (ltr 6).2 πr.L 5 = some false ∧
    lopsOf πr (.kernel (.write 5 [5] wv)) (ltr 6).1 (ltr 6).2 =
      [.write (leafAcc (ltr 6).2 πr.L .write 5) () (wv 5)] ∧
    Read3Step 7 [5] (ltr 10).1.kern (.ok (ltr 10).1.kern) ∧
    lopsOf πr (.kernel (.read 7 [5])) (ltr 10).1 (ltr 10).2 =
      [.read (leafAcc (ltr 10).2 πr.L .read 5) ()] ∧
    Machine.ReadStep obR (leafAcc (ltr 10).2 πr.L .read 5) () (ltr 10).2
      (.ok (readVal (ltr 10).2 (leafAcc (ltr 10).2 πr.L .read 5))) ∧
    readVal (ltr 10).2 (leafAcc (ltr 10).2 πr.L .read 5) =
      readVal (ltr 7).2 (leafAcc (ltr 7).2 πr.L .read 5) ∧
    readVal (ltr 7).2 (leafAcc (ltr 7).2 πr.L .read 5) = Machine.writtenBytes (wv 5) 0 8 :=
  ⟨lsimOf (KT.ddSound _ _ _) (by decide) (by decide),
    lsimOf (KT.ddSound _ _ _) (by decide) (by decide),
    lsimOf (KT.ddSound _ _ _) (by decide) (by decide),
    lsimOf (KT.ddSound _ _ _) (by decide) (by decide), by decide, rfl, .ok (by decide), rfl,
    readStep_of (by decide), by decide, by decide⟩

end Ern.Corpus.DN001Refinement
