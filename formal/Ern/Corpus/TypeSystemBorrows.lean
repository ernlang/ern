import Ern.Corpus.ControlFlowSalvaged
import Ern.Corpus.TypeSystemScenes
import Ern.TypeSystem.Uses

/-!
# Type system corpus: the reborrow of a stored access, and the guard (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-039 and TS-041, on both machines.

* `reborrowed`: `let n = e.name`, by an O1 from the stored access and an O8 into the place of `n`: the field keeps its own access, and the end of the new one before the origin lets `e` end;
* `origin_first`, `whole_first`: with the descendant alive, the O3 of the origin fails at S1 §62.3, and the O12 of `e` at S1 §69.2;
* `extracted`, `observation_enough`: an O4 takes the access out of the field, and an observation of `e` is enough for the reborrow and not for the O4 (S1 §63.1);
* `guard_abandoned`, `guard_restored`: a guard whose phase is another leaf than its pointer. Neither an O3 of the pointer nor an O12 of the guard settles the phase, with an empty protected footprint too;
* `restitution`, `hollow_grant`: what the phase waits for is an unlock that has been performed (S2 C17): the O3 of the grant is none, with an empty footprint too.

The permission of the pointer of a guard is `Ern.Corpus.TypeSystem.EndClasses.guard_class`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Borrows

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

/-! ## The reborrow (TS-039) -/

/-- The value `e` is the place 3, with `name` in 4, which stores an observation of the place 6, and the number 5. The place 7 is `n`, and 8 is another holder. -/
def entry (l : List PlanK) : Program Θk Empty := scene [pair, leaf, leaf, leaf] [] (steps ([sets 6 1, takes 6 .observe 20, stores 20 4, sets 5 2] ++ l))

/-- `let n = e.name`: the designation that the field holds, an O1 `Observe` from it, and its O8 into `n`. -/
def reborrow : List PlanK := [follows 4 leaf 21, takes 21 .observe 22, stores 22 7, follows 7 leaf 23]

/-- **The reborrow** (TS-039): the field and `n` each hold an active access, and the second one comes from the first one; `n` is read; once the access of `n` has ended, the O12 of `e` is legal. -/
theorem reborrowed (m : Mach) : Walked (entry (reborrow ++ [reads 23 24])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7] (fun σ => stored σ.st.S 4 = some 7 ∧ stored σ.st.S 7 = some 8 ∧ σ.st.S.flat.org 8 = some 7 ∧ σ.st.S.D 7 = [8]) ∧ Walked (entry (reborrow ++ [reads 23 24, drops 23, ends 3])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7, .read 8 6, .release 8, .endV 3, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 40 [] (by decide +kernel)⟩

/-- **An early O3 of the origin** fails at S1 §62.3, for the descendant alone: once the descendant has ended, the same O3 is legal. -/
theorem origin_first (m : Mach) : Walked (entry (reborrow ++ [drops 21])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7] (Refuses (entry (reborrow ++ [drops 21])) (.release 7) (62, 3, 1)) ∧ Walked (entry (reborrow ++ [drops 23, drops 21])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7, .release 8, .release 7, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 37 [] (by decide +kernel)⟩

/-- **The O12 of `e` while the descendant survives** fails at S1 §69.2. Without a reborrow it is legal. -/
theorem whole_first (m : Mach) : Walked (entry (reborrow ++ [ends 3])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7] (Refuses (entry (reborrow ++ [ends 3])) (.endV 3) (69, 2, 2)) ∧ Walked (entry [ends 3]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .endV 3, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 22 [] (by decide +kernel)⟩

/-- **The explicit extraction** (TS-039): the O4 of the field to another place moves its access, its code and its anchor, and leaves the field `Moved`. -/
theorem extracted (m : Mach) : Walked (entry [moves 4 8, follows 8 leaf 25, reads 25 26]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .move 3 4 6 8] (fun σ => σ.st.S.I 4 = .moved ∧ stored σ.st.S 4 = none ∧ stored σ.st.S 8 = some 7 ∧ σ.st.V 8 = some (Θk.repr 7) ∧ σ.st.S.D 8 = [7] ∧ σ.st.S.D 4 = []) ∧ Walked (entry [moves 4 8, follows 8 leaf 25, reads 25 26]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .move 3 4 6 8, .read 6 8, .read 7 6, .exit] Done := ⟨walked 23 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-- **Through an observation of `e`**, the reborrow is legal, and the extraction fails at S1 §63.1: the source has no exercisable `Modify`. -/
theorem observation_enough (m : Mach) : Walked (entry [takes 3 .observe 30, part 30 1 31, follows 31 leaf 21, takes 21 .observe 22, reads 22 24]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .derive 3 3 .observe, .read 8 4, .derive 7 6 .observe, .read 9 6, .exit] Done ∧ Walked (entry [takes 3 .observe 30, part 30 1 31, once (.transfer (.var 31) (.var 8))]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .derive 3 3 .observe] (Refuses (entry [takes 3 .observe 30, part 30 1 31, once (.transfer (.var 31) (.var 8))]) (.move 8 4 6 8) (63, 1, 3)) := ⟨walked 34 [] (by decide +kernel), walked 25 [] (by decide +kernel)⟩

/-! ## The guard (TS-041) -/

/-- The guard is the place 3: its pointer is the leaf 4, which protects the place 6, or nothing (`hollow`), and its phase is the leaf 5, which is due after the acquisition. -/
def guarding (hollow : Bool) (l : List PlanK) : Program Θk Empty := scene [pair, leaf] []
  (steps ([sets 6 1, once (.split (.var 6) [if hollow then [] else [.var 6]]) (some 20), once (.install (.nth 20 0) (.var 4)), sets 5 99] ++ l))

/-- **An attempted abandonment** (TS-041: "Contrast actual restitution with attempted abandonment by O3 or O12, including a protected empty footprint"): the kernel admits each request, and the termination contract refuses the end of the guard, directly, or after an O3 of the pointer, which has changed neither the phase nor the code of the pointer. -/
theorem guard_abandoned (m : Mach) : Walked (guarding false [ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99]] (Owes (guarding false [ends 3]) (.endV 3)) ∧ Walked (guarding true [ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99]] (Owes (guarding true [ends 3]) (.endV 3)) ∧
    Walked (guarding false [once (.release (.nth 20 0)), ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5] (fun σ => (Owes (guarding false [once (.release (.nth 20 0)), ends 3]) (.endV 3)) σ ∧ (σ.st.V 4 = some (Θk.repr 5) ∧ ¬ σ.st.S.flat.Active 5)) ∧ Walked (guarding true [once (.release (.nth 20 0)), ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5] (Owes (guarding true [once (.release (.nth 20 0)), ends 3]) (.endV 3)) := ⟨walked 19 [] (by decide +kernel), walked 19 [] (by decide +kernel), walked 22 [] (by decide +kernel), walked 22 [] (by decide +kernel)⟩

/-- **The restitution**: once the phase is neutral, the guard ends, with an empty footprint too. -/
theorem guard_restored (m : Mach) : Walked (guarding false [once (.release (.nth 20 0)), sets 5 0, ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5, .write 3 5 [0], .endV 3, .exit] Done ∧ Walked (guarding true [once (.release (.nth 20 0)), sets 5 0, ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5, .write 3 5 [0], .endV 3, .exit] Done := ⟨walked 28 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-- The lock of the entry `e` no longer records the grant `g`: an unlock of this grant has been performed (S2 C17). The write of the neutral phase of a guard is a discharge only from such a state: "A phase write before a possibly unperformed unlock does not discharge" (TS-041). -/
def Returned (e g : Nat) (st : Shared) : Prop := OptP (st.L.reg[e]?) (fun x => x.grant ≠ some g) False

instance (e g : Nat) (st : Shared) : Decidable (Returned e g st) := by unfold Returned; infer_instance

open Roles Events Ern.Corpus.ControlFlow.Scripted in
/-- **Only the performed unlock gives the lock back** (S2 C17; TS-041): while the context 1 holds the grant 5 it has not returned; after an O3 of the grant it has not either, though the grant is not active; after the C17 it has. -/
theorem restitution : Did sharing (fun st => ¬ Returned 0 5 st ∧ st.S.flat.Active 5) ∧ Did (sharing ++ [(1, .release 5, .none)]) (fun st => ¬ Returned 0 5 st ∧ ¬ st.S.flat.Active 5) ∧ Did (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none)]) (Returned 0 5) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

open Roles Events Ern.Corpus.ControlFlow.Scripted in
/-- **The same for a grant without any leaf** (TS-041, "including a protected empty footprint"): the acquisition is that of the kernel, since there is no protected place to designate. Its grant covers nothing, and the O3 does not return it. -/
theorem hollow_grant : Did hollow fun st => ((gained st).S.flat.afp 5 = [] ∧ ¬ Returned 0 5 (gained st)) ∧ ¬ (ended₂ st).S.flat.Active 5 ∧ ¬ Returned 0 5 (ended₂ st) := did (by decide +kernel)

end Ern.Corpus.TypeSystem.Borrows
