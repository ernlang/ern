import Ern.Corpus.TypeSystemScenes

/-!
# Type system corpus: the bindings, and the overlap at a call (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-024 and TS-026, on both machines; the sites are those of S3 B4.4.1–4, with resolved modes.

* `modify_binding`, `observe_binding`: a binding to an access gives what this access permits, and a new access of a stronger mode is refused;
* `consumed`: a place that is consumed by an O4 cannot be read, and the destination can; an observation is not enough to consume;
* `copy_passes`, `observe_conflicts`, `move_conflicts`: the three rows of the table of TS-026 for `f(mut x, x.part)`, each to its first conflict; `disjoint_passes`: the same modes with `y.part`;
* `moved_source`: a source that has moved fails the copy read, before the phase of the conflicts.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

/-! ## The bindings (TS-024) -/

/-- `p` is the name 20, an access to the place 3 of the mode `m`. -/
def bound (m : Mode) (l : List PlanK) : Program Θk Empty := scene [leaf, leaf] [] (steps ([sets 3 1, takes 3 m 20] ++ l))

/-- `let p = &mut x` permits the write through `p`, and a new access of the mode `Modify` from it. -/
theorem modify_binding (m : Mach) : Walked (bound .modify [sets 20 2]) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .write 5 3 [2], .exit] Done ∧ Walked (bound .modify [takes 20 .modify 21, sets 21 2]) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .derive 5 3 .modify, .write 6 3 [2], .exit] Done := ⟨walked 16 [] (by decide +kernel), walked 19 [] (by decide +kernel)⟩

/-- **A binding upgrades no `Observe`** (TS-024): neither the write through it, nor a derivation of `Modify` from it. -/
theorem observe_binding (m : Mach) : Walked (bound .observe [sets 20 2]) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe] (Refuses (bound .observe [sets 20 2]) (.write 5 3 [2]) (67, 1, 2)) ∧ Walked (bound .observe [takes 20 .modify 21]) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe] (Refuses (bound .observe [takes 20 .modify 21]) (.derive 5 3 .modify) (60, 1, 2)) := ⟨walked 13 [] (by decide +kernel), walked 13 [] (by decide +kernel)⟩

/-- **The consumption** (TS-024, `y = move x`): the source is then `Moved`, and a read of it is refused; the destination has the value. While an observation of `x` is kept, the O4 is refused. -/
theorem consumed (m : Mach) : Walked (scene [leaf, leaf] [] (steps [sets 3 1, moves 3 4, reads 3 20])) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .move 3 3 4 4] (Refuses (scene [leaf, leaf] [] (steps [sets 3 1, moves 3 4, reads 3 20])) (.read 3 3) (66, 1, 2)) ∧ Walked (scene [leaf, leaf] [] (steps [sets 3 1, moves 3 4, reads 4 20])) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .move 3 3 4 4, .read 4 4, .exit] Done ∧ Walked (bound .observe [moves 3 4]) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe] (Refuses (bound .observe [moves 3 4]) (.move 3 3 4 4) (63, 1, 3)) := ⟨walked 13 [] (by decide +kernel), walked 16 [] (by decide +kernel), walked 13 [] (by decide +kernel)⟩

/-! ## The overlap (TS-026) -/

/-- `f(mut a, b)`, where the mode of `b` is `μ`. -/
def both (μ : Passing) : FuncK where
  name := 41
  sig := { params := [⟨.modify, pair⟩, ⟨μ, leaf⟩] }
  schema := { params := [10, 11] }
  body := .skip

/-- The second operand: a copy is read at its position, and the others are designations. -/
def second (μ : Passing) (q : Nat) : Written Θk Empty := match μ with
  | .copy => { param := 1, eval := reads q 22, opd := .var 22, held := 23, taken := 24 }
  | _ => { param := 1, opd := .var q, held := 23, taken := 24 }

/-- `x` is the place 3 with the fields 4 and 5, and `y` the place 6 with the fields 7 and 8. The call is `f(mut x, q)`, after the operations `l`. -/
def overlap (μ : Passing) (q : Nat) (l : List PlanK := []) : Program Θk Empty := scene [pair, pair] [both μ]
  (steps ([sets 4 1, sets 5 2, sets 7 3, sets 8 4] ++ l ++ [({ fn := 41, args := [{ param := 0, opd := .var 3, held := 20, taken := 21 }, second μ q] } : SiteK).plan (both μ).sig]))

/-- **Row 1, `CopyValue`**: the data is read at its position, the reservation of `x` is released, no reservation of the field remains, and the exclusive O1 on `x` succeeds. The call goes on to its end. -/
theorem copy_passes (m : Mach) : Walked (overlap .copy 5) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .derive 3 3 .observe, .read 3 5, .release 5, .derive 3 3 .modify, .enter [6] 2, .write 7 9 [0], .write 8 10 [2], .exit, .exit] Done := walked 51 [] (by decide +kernel)

/-- **Row 2, `ObserveAccess`**: the observation of the field is kept for the call, and the first exclusive O1, on `x`, fails at S1 §60.2. -/
theorem observe_conflicts (m : Mach) : Walked (overlap .observe 5) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .derive 3 3 .observe, .derive 3 5 .observe, .release 5] (Refuses (overlap .observe 5) (.derive 3 3 .modify) (60, 2, 3)) := walked 35 [] (by decide +kernel)

/-- **Row 3, a direct `MoveValue`**: both reservations are released in order, the exclusive O1 on `x` succeeds, and that on its field fails at S1 §60.2. -/
theorem move_conflicts (m : Mach) : Walked (overlap .move 5) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .derive 3 3 .observe, .derive 3 5 .observe, .release 5, .release 6, .derive 3 3 .modify] (Refuses (overlap .move 5) (.derive 3 5 .modify) (60, 2, 3)) := walked 41 [] (by decide +kernel)

/-- **The disjoint case**, `f(mut x, y.part)`: the three modes pass. -/
theorem disjoint_passes (m : Mach) : Walked (overlap .copy 8) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .derive 3 3 .observe, .read 4 8, .release 5, .derive 3 3 .modify, .enter [6] 2, .write 7 9 [0], .write 8 10 [4], .exit, .exit] Done ∧ Walked (overlap .observe 8) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .derive 3 3 .observe, .derive 4 8 .observe, .release 5, .derive 3 3 .modify, .enter [7, 6] 1, .write 8 9 [0], .exit, .exit] Done ∧ Walked (overlap .move 8) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .derive 3 3 .observe, .derive 4 8 .observe, .release 5, .release 6, .derive 3 3 .modify, .derive 4 8 .modify, .enter [7, 8] 2, .write 9 9 [0], .move 8 8 10 10, .exit, .exit] Done := ⟨walked 51 [] (by decide +kernel), walked 52 [] (by decide +kernel), walked 59 [] (by decide +kernel)⟩

/-- **A moved source is no witness of the conflict** (TS-026): the copy read fails first, at S1 §66.1, before any release. -/
theorem moved_source (m : Mach) : Walked (overlap .copy 5 [ends 8, moves 5 8]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .write 4 7 [3], .write 4 8 [4], .endV 8, .move 3 5 4 8, .derive 3 3 .observe] (Refuses (overlap .copy 5 [ends 8, moves 5 8]) (.read 3 5) (66, 1, 2)) := walked 31 [] (by decide +kernel)

end Ern.Corpus.TypeSystem.Calls
