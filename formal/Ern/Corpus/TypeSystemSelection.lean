import Ern.Corpus.TypeSystemScenes
import Ern.Corpus.TypeSystemEndClasses

/-!
# Type system corpus: the selection at its last use (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-040, with TS-036 to TS-038, on both machines. The array `transforms` is the place 3, whose elements 4 and 7 have the fields 5, 6 and 8, 9; `selection` is the place 10, with `target` in 11 and `locked` in 12; 13 is the destination of `archive`. The residual permission of `target` is `Ern.Corpus.TypeSystem.EndClasses.selection_class`.

* `inside`: in the called frame, the direct origin of the parameter is not exercisable, and the write goes through the holder to the target;
* `last_use`: points 1 to 3: two calls, the O3 through the holder after the second return, the direct write, and a later read of `locked`;
* `early_write`: point 4: the write between the two calls fails at S1 §67.1;
* `archived`, `archive_blocks`, `residue_moves`: point 5: the transfer of the whole value after the calls; the direct write before it is refused; after an explicit O3, the O4 of the kernel is legal, and the whole use is not (`whole_lost`).

The number `-1.5` is the content 85, since the sum of the contracts is modulo 100. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Selecting

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

abbrev transforms : UnitShape := [(none, 0), (some 0, 0), (some 1, 0), (some 1, 0), (some 0, 0), (some 4, 0), (some 4, 0)]

/-- `nudge(mut s, dx)`: adds `dx` to `s.target.x`. -/
def nudge : FuncK where
  name := 46
  sig := { params := [⟨.modify, pair⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 11] }
  body := steps [part 10 1 30, follows 30 pair 31, part 31 1 32, reads 32 33, reads 11 34, once (.pure .plus [.var 33, .var 34]) (some 35), once (.write (.var 32) (.var 35))]

def nudging (v n : Nat) : PlanK := ({ fn := 46, site := n, args := [{ param := 0, opd := .var 10, held := n, taken := n + 1 }, { param := 1, opd := datum v, held := n + 2, taken := n + 3 }] } : SiteK).plan nudge.sig

/-- The first element is borrowed and given back; then `selection` is built, with an O8 into `target`. -/
def selecting (l : List PlanK) : Program Θk Empty := scene [transforms, pair, pair] [nudge]
  (steps ([sets 5 1, sets 6 2, sets 8 3, sets 9 4, takes 4 .modify 20, part 20 1 21, sets 21 0, drops 20, takes 7 .modify 22, stores 22 11, sets 12 0] ++ l))

/-- The O3 through the holder: the designation that `target` holds now, and its end. -/
def letGo : List PlanK := [follows 11 pair 23, drops 23]

/-- **Points 1 and 2, in the first call**: the O6 is legal, the direct origin 4 of the parameter 9 is not exercisable in the called frame, and `nudge` has written the target through the holder. -/
theorem inside (m : Mach) : Walked (selecting [nudging 15 40, nudging 85 50]) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18]] (fun σ => σ.st.V 8 = some 18 ∧ (σ.st.S.view 0).ExercisableAt 9 .modify ∧ ¬ (σ.st.S.view 0).ExercisableAt 4 .modify ∧ (σ.st.S.view 0).ExercisableAt 7 .modify) := walked 88 [] (by decide +kernel)

/-- **Points 1 to 3**: after the second return, the O3 through the holder is legal, the direct write on `transforms[1].x` succeeds, and `selection.locked` is still read. -/
theorem last_use (m : Mach) : Walked (selecting ([nudging 15 40, nudging 85 50] ++ letGo ++ [sets 8 0, reads 12 24])) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit, .derive 4 10 .observe, .release 12, .derive 4 10 .modify, .enter [13] 2, .write 14 18 [0], .write 15 19 [85], .read 13 11, .read 7 8, .read 15 19, .write 7 8 [3], .exit, .read 4 11, .release 7, .write 3 8 [0], .read 4 12, .exit] Done := walked 152 [] (by decide +kernel)

/-- **Point 4**: between the two calls the original authority has no effective modification on the leaf, and the direct O10 fails at S1 §67.1. The reservations of the first call have ended: this is not enough. -/
theorem early_write (m : Mach) : Walked (selecting [nudging 15 40, sets 8 0, nudging 85 50]) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit] (Refuses (selecting [nudging 15 40, sets 8 0, nudging 85 50]) (.write 3 8 [0]) (67, 1, 3)) := walked 91 [] (by decide +kernel)

/-- **Point 5, `archive(move selection)`**: the transfer of the complete value is legal after the second call, and the access goes with it. -/
theorem archived (m : Mach) : Walked (selecting [nudging 15 40, nudging 85 50, moves 10 13, follows 14 pair 25, part 25 1 26, reads 26 27]) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit, .derive 4 10 .observe, .release 12, .derive 4 10 .modify, .enter [13] 2, .write 14 18 [0], .write 15 19 [85], .read 13 11, .read 7 8, .read 15 19, .write 7 8 [3], .exit, .move 4 10 5 13, .read 5 14, .read 7 8, .exit] Done := walked 152 [] (by decide +kernel)

/-- **The same with the direct write before it**: the demand of the whole value is after this point, so no O3 comes before, and the write fails again. -/
theorem archive_blocks (m : Mach) : Walked (selecting [nudging 15 40, nudging 85 50, sets 8 0, moves 10 13]) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit, .derive 4 10 .observe, .release 12, .derive 4 10 .modify, .enter [13] 2, .write 14 18 [0], .write 15 19 [85], .read 13 11, .read 7 8, .read 15 19, .write 7 8 [3], .exit] (Refuses (selecting [nudging 15 40, nudging 85 50, sets 8 0, moves 10 13]) (.write 3 8 [0]) (67, 1, 3)) := walked 141 [] (by decide +kernel)

/-- **Before the O3 the value is complete; after it, it is not**, though its leaves are `Init` and the O4 of the kernel is legal: the residue does not meet the demand of a whole use, which needs the leaf of `target` with an access. -/
theorem whole_lost (m : Mach) : Walked (selecting [nudging 15 40, nudging 85 50, sets 5 1]) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit, .derive 4 10 .observe, .release 12, .derive 4 10 .modify, .enter [13] 2, .write 14 18 [0], .write 15 19 [85], .read 13 11, .read 7 8, .read 15 19, .write 7 8 [3], .exit] (fun σ => Whole σ.st.S 10 (· = 11)) ∧
    Walked (selecting ([nudging 15 40, nudging 85 50] ++ letGo ++ [sets 8 0, moves 10 13])) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit, .derive 4 10 .observe, .release 12, .derive 4 10 .modify, .enter [13] 2, .write 14 18 [0], .write 15 19 [85], .read 13 11, .read 7 8, .read 15 19, .write 7 8 [3], .exit, .read 4 11, .release 7, .write 3 8 [0]] (fun σ => (∀ l ∈ region σ.st.S 10, σ.st.S.I l = .init) ∧ TransferPreC Θk.ks.toK σ.st.S 0 10 13 ∧ ¬ Whole σ.st.S 10 (· = 11)) := ⟨walked 140 [] (by decide +kernel), walked 149 [] (by decide +kernel)⟩

/-- The O4 after the O3 gives a residue in the destination: no authority is stored there. -/
theorem residue_moves (m : Mach) : Walked (selecting ([nudging 15 40, nudging 85 50] ++ letGo ++ [sets 8 0, moves 10 13])) m [.enter [] 16, .write 0 0 [0], .write 2 2 [0], .write 3 5 [1], .write 3 6 [2], .write 3 8 [3], .write 3 9 [4], .derive 3 4 .modify, .write 6 5 [0], .release 6, .derive 3 7 .modify, .install 7 11, .write 4 12 [0], .derive 4 10 .observe, .release 8, .derive 4 10 .modify, .enter [9] 2, .write 10 16 [0], .write 11 17 [15], .read 9 11, .read 7 8, .read 11 17, .write 7 8 [18], .exit, .derive 4 10 .observe, .release 12, .derive 4 10 .modify, .enter [13] 2, .write 14 18 [0], .write 15 19 [85], .read 13 11, .read 7 8, .read 15 19, .write 7 8 [3], .exit, .read 4 11, .release 7, .write 3 8 [0], .move 4 10 5 13] (fun σ => stored σ.st.S 14 = none ∧ σ.st.S.I 14 = .init) := walked 150 [] (by decide +kernel)

end Ern.Corpus.TypeSystem.Selecting
