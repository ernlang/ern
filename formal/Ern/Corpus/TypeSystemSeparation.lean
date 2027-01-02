import Ern.Corpus.TypeSystemScenes
import Ern.TypeSystem.Separation

/-!
# Type system corpus: the separation before a split (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-042 and TS-043, on both machines. The view is the name 20, a right on the whole array 3, whose elements are the leaves 4 to 7. The checks on the indices are defined tests that come before the O2.

* `cut_apart`: the indices 1 and 3: the checks pass, the O2 gives two usable rights, the source is still active and has lost the modification of these two leaves only; `cut_restored`: after the restitution it has it again;
* `checks`, `cut_same`: the indices 1 and 1 pass the bounds and fail the separation, and 4 fails the bounds: no O2 is asked for;
* `direct_same`: a direct request with two equal regions: every condition of S1 §61 holds but §61.3;
* `words_checked`, `direct_word`: the bits 3, 5 and 35 of two words of 32 bits, with one leaf for each word: distinct indices, one leaf;
* `intervals`, `columns_checked`: two intervals with distinct starts that overlap; the columns of an array of structures.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Separating

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

abbrev four : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- The elements are written, and the view is taken. -/
def viewing (l : List PlanK) : Program Θk Empty := scene [four] [] (steps ([sets 4 1, sets 5 2, sets 6 3, sets 7 4, takes 3 .modify 20] ++ l))

/-- The O2 on the elements `i` and `j` of the array, whose rights are the two results of the name 21. -/
abbrev splits (i j : Nat) : PlanK := once (.split (.var 20) [[.var (4 + i)], [.var (4 + j)]]) (some 21)
abbrev puts (k v : Nat) : PlanK := once (.write (.nth 21 k) (datum v))
abbrev gives (k : Nat) : PlanK := once (.release (.nth 21 k))

/-- The leaf of the element `i` of this array, if the index is in its bounds. -/
def element (i : Nat) : Option (List Nat) := if i < 4 then some [4 + i] else none

/-- **The checks on 1 and 3, 1 and 1, and 4** (TS-043): bounds first, then the separation of the leaves. -/
theorem checks : verdict element [1, 3] = .separate [[5], [7]] ∧ verdict element [1, 1] = .overlap ∧ verdict element [1, 4] = .outOfBounds ∧ verdict element [4, 4] = .outOfBounds := by decide

/-- The defined check selects the continuation: the O2 if the regions are separate, and the other alternative, the end of the view and a write of 9 in the element 0, if they are not. -/
def checked (i j : Nat) : Program Θk Empty := viewing (match verdict element [i, j] with
  | .separate _ => [splits i j, puts 0 8, puts 1 9]
  | _ => [drops 20, sets 4 9])

/-- **The indices 1 and 3**: after the O2, both rights are used; the source is active, it exercises `Modify` on the other leaves and not on these two; and no place has been added. -/
theorem cut_apart (m : Mach) : Walked (checked 1 3) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 3 6 [3], .write 3 7 [4], .derive 3 3 .modify, .other, .write 5 5 [8], .write 6 7 [9]] (fun σ => (σ.st.V 5, σ.st.V 7) = (some 8, some 9) ∧ σ.st.S.flat.Active 4 ∧ (effective σ.st.S.flat 4 4, effective σ.st.S.flat 4 6) = (some .modify, some .modify) ∧ effective σ.st.S.flat 4 5 ≠ some .modify ∧ effective σ.st.S.flat 4 7 ≠ some .modify ∧ σ.st.S.P.length = 8) := walked 29 [] (by decide +kernel)

/-- **After the restitution of both rights** the source modifies every element again. -/
theorem cut_restored (m : Mach) : Walked (viewing [splits 1 3, puts 0 8, puts 1 9, gives 0, gives 1, once (.write (.var 20) (.lit (.data [1, 2, 3, 4])))]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 3 6 [3], .write 3 7 [4], .derive 3 3 .modify, .other, .write 5 5 [8], .write 6 7 [9], .release 5, .release 6, .write 4 3 [1, 2, 3, 4], .exit] Done := walked 40 [] (by decide +kernel)

/-- **The indices 1 and 1, and 4**: the check is negative before any O2, no request is refused, and the program takes its other alternative. -/
theorem cut_same (m : Mach) : Walked (checked 1 1) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 3 6 [3], .write 3 7 [4], .derive 3 3 .modify, .release 4, .write 3 4 [9], .exit] Done ∧ Walked (checked 1 4) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 3 6 [3], .write 3 7 [4], .derive 3 3 .modify, .release 4, .write 3 4 [9], .exit] Done := ⟨walked 28 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-- The view of the source before a direct O2, and the request on the regions of the places `p` and `q`. -/
def Direct (a p q : Nat) (σ : Config (Ctl Θk Empty)) : Prop := let s := σ.st.S.view 0
  (s.Active a ∧ s.ExercisableAt a .modify ∧ ∀ l ∈ [p, q], effective s a l = some .modify) ∧ (∀ l ∈ [p, q], ∀ j ∈ List.range s.A.length, ¬ DistribExcl s a j l) ∧ ¬ SplitPre Θk.ks.toK s a [[p], [q]]

instance (a p q : Nat) (σ : Config (Ctl Θk Empty)) : Decidable (Direct a p q σ) := by unfold Direct; infer_instance

/-- **A direct request with the leaf 5 twice** (S1 §61.3): the rights and the earlier distributions are in order, the same source can split 5 and 7, and the O2 is illegal by the overlap alone. -/
theorem direct_same (m : Mach) : Walked (viewing [splits 1 1]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 3 6 [3], .write 3 7 [4], .derive 3 3 .modify] (fun σ => Direct 4 5 5 σ ∧ SplitPre Θk.ks.toK (σ.st.S.view 0) 4 [[5], [7]]) := walked 22 [] (by decide +kernel)

/-! ## Two words of 32 bits (TS-043) -/

/-- The leaf of the word that contains the bit `i` of a set of 64 bits, whose two words are the places 4 and 5. -/
def word (i : Nat) : Option (List Nat) := if i < 64 then some [4 + i / 32] else none

/-- **The bits 3 and 5** are in the bounds, and have one leaf: the check is negative. **The bits 3 and 35** have two. The indices are distinct in both cases. -/
theorem words_checked : verdict word [3, 5] = .overlap ∧ verdict word [3, 35] = .separate [[4], [5]] ∧ verdict word [3, 64] = .outOfBounds := by decide

/-- The set is the pair 3; the O2 is that of the words of the bits `i` and `j`. -/
def words (i j : Nat) (l : List PlanK) : Program Θk Empty := scene [pair] [] (steps ([sets 4 1, sets 5 2, takes 3 .modify 20, once (.split (.var 20) [[.var (4 + i / 32)], [.var (4 + j / 32)]]) (some 21)] ++ l))

/-- **A direct request for the bits 3 and 5** is illegal by the overlap of S1 §61.3 alone; **that for 3 and 35** is legal, and both words are written. -/
theorem direct_word (m : Mach) : Walked (words 3 5 []) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .derive 3 3 .modify] (fun σ => Direct 4 4 4 σ) ∧ Walked (words 3 35 [puts 0 8, puts 1 9]) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .derive 3 3 .modify, .other, .write 5 4 [8], .write 6 5 [9], .exit] Done := ⟨walked 16 [] (by decide +kernel), walked 25 [] (by decide +kernel)⟩

/-! ## Intervals, columns and empty regions (TS-042, TS-043) -/

/-- The leaves of the interval that starts at `i`, of `n` elements, in the view of four elements. -/
def interval (n i : Nat) : Option (List Nat) := if i + n ≤ 4 then some ((List.range n).map (4 + i + ·)) else none

/-- **Different starts do not suffice**: the intervals of two elements that start at 0 and 1 overlap, and those that start at 0 and 2 are separate. Two regions without any leaf are separate, even at one index. -/
theorem intervals : verdict (interval 2) [0, 1] = .overlap ∧ verdict (interval 2) [0, 2] = .separate [[4, 5], [6, 7]] ∧ verdict (interval 0) [1, 1] = .separate [[], []] := by decide

/-- An array of structures by columns: the element `i` covers a leaf of each column, and the second column starts at `b`. -/
def columns (b i : Nat) : Option (List Nat) := if i < 2 then some [4 + i, b + i] else none

/-- **Every column counts** (TS-043: "justify every affected column and any aliases"): with separate columns the elements 0 and 1 are separate; if the second column overlaps the first one by one leaf, they are not. -/
theorem columns_checked : verdict (columns 6) [0, 1] = .separate [[4, 6], [5, 7]] ∧ verdict (columns 5) [0, 1] = .overlap := by decide

/-! ## The general theorems on these cases -/

/-- **The checks make the O2 legal** (`checked_split`), in the state of the view before the split of the elements 1 and 3: the three other premises are the rights of the view. -/
theorem checked_legal (m : Mach) : Walked (viewing [splits 1 3]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 3 6 [3], .write 3 7 [4], .derive 3 3 .modify] (fun σ => SplitPre Θk.ks.toK (σ.st.S.view 0) 4 [[5], [7]]) :=
  walked_mono (φ := fun σ => (σ.st.S.view 0).Active 4 ∧ (σ.st.S.view 0).ExercisableAt 4 .modify ∧ effective (σ.st.S.view 0) 4 5 = some .modify ∧ effective (σ.st.S.view 0) 4 7 = some .modify) (walked 22 [] (by decide +kernel)) fun _ h => checked_split checks.1 h.1 h.2.1 fun r hr p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> cases List.mem_singleton.1 hp
    · exact h.2.2.1
    · exact h.2.2.2

/-- The form of `[4]f32`, and the state of the initialization where it is placed at 0. -/
def quad : Form := .node (List.replicate 4 (.leaf (.scalar .f32)))
def laid : Statics := [((none, none, 0), true), ((some 0, none, 0), true), ((some 0, none, 0), true), ((some 0, none, 0), true), ((some 0, none, 0), true)]

/-- **The elements 1 and 3 share no leaf by structure** (`elements_apart`): the premises hold of a state of S1, where the elements are the places 2 and 4. -/
theorem structure_apart : Apart (region (SC.ofS3 (S3.init laid)) 2) (region (SC.ofS3 (S3.init laid)) 4) :=
  elements_apart (κ := fun _ => 0) (f := quad) (b := 0) (i := 1) (j := 3) (k := 2) (l := 4) (p := []) (init_kinv (statics := laid) (by decide)).1.1 (grafted_of (by decide)) (by decide) (by decide) (by decide)

end Ern.Corpus.TypeSystem.Separating
