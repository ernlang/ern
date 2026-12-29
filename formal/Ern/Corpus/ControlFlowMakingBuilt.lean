import Ern.Corpus.ControlFlowMaking

/-!
# Control flow corpus: the success of the constructor of closures (test module)

The second program of `ControlFlowMaking`, on both machines: `make` gives the closure, and `dispose` ends it.

* `opening` to `finishing`: the operations of the successive parts; `building_runs`: the whole execution;
* `access_delivered`, `access_reanchored`: the access that the closure holds, before the O7 of `make` and after it;
* `making_entries`, `closure_terminable`: distinct entries of `make`, and the terminator of the closure, which can bear a duty.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Making

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The execution, in parts -/

/-- The counter, the file and the log are established, and the call of `make` is prepared. -/
def opening : List Event := [.enter [] 14, .write 0 0 [5], .write 1 1 [49], .write 2 2 [3], .derive 0 0 .observe, .derive 1 1 .observe, .derive 2 2 .observe, .release 6, .release 7, .release 8, .derive 0 0 .modify, .derive 1 1 .modify, .derive 2 2 .modify,
  .derive 3 3 .modify]

/-- `make` reserves its sources, creates the storage of the call, and calls `prepare`, which succeeds. -/
def providing : List Event := [.enter [9, 10, 11, 12] 14, .write 13 14 [0], .write 15 16 [0], .read 15 16, .derive 9 0 .observe, .derive 10 1 .observe, .open 3, .derive 11 2 .observe, .release 22, .derive 11 2 .modify, .derive 21 28 .modify, .enter [23, 24] 5,
  .write 25 31 [0], .write 26 32 [0], .read 26 32, .write 23 2 [1], .write 27 35 [4], .write 27 34 [7], .move 27 33 24 28, .exit]

/-- The prepared value is kept and the storage ends; both reservations end, both replacements are acquired, and the fields are established in their order; the closure goes to the result, then to the destination. -/
def building : List Event := [.read 21 29, .move 21 30 18 27, .free 28, .release 19, .release 20, .derive 9 0 .modify, .derive 10 1 .modify, .install 28 24, .move 29 1 17 25, .release 29, .move 18 27 17 26, .move 17 23 16 19, .write 16 18 [7], .move 16 17 12 3]

/-- The O7 of `make`. -/
def returning : List Event := [.exit]

/-- The closure goes to a local, and the call of `dispose` is prepared. -/
def moving : List Event := [.read 3 4, .move 3 5 4 9, .derive 4 9 .observe, .release 30, .derive 4 9 .modify]

/-- `dispose` closes the file, stores the value in the counter and ends the access; the owner reads the counter and the log. -/
def finishing : List Event := [.enter [31] 5, .write 32 36 [0], .move 31 9 33 37, .write 33 39 [0], .read 33 38, .read 33 40, .write 28 0 [4], .release 28, .exit, .read 0 0, .read 2 2, .exit]

theorem opening_traced (m : Mach) : Traced (program false) m (opening) (stepped (program false) 51 (program false).init) := Traced.start.next 51 (by decide +kernel)

theorem providing_traced (m : Mach) : Traced (program false) m (opening ++ providing) (stepped (program false) 140 (program false).init) := (opening_traced m).next 89 (by decide +kernel)

theorem building_traced (m : Mach) : Traced (program false) m (opening ++ providing ++ building) (stepped (program false) 199 (program false).init) := (providing_traced m).next 59 (by decide +kernel)

theorem returning_traced (m : Mach) : Traced (program false) m (opening ++ providing ++ building ++ returning) (stepped (program false) 200 (program false).init) := (building_traced m).next 1 (by decide +kernel)

theorem moving_traced (m : Mach) : Traced (program false) m (opening ++ providing ++ building ++ returning ++ moving) (stepped (program false) 221 (program false).init) := (returning_traced m).next 21 (by decide +kernel)

/-- **The construction of the closure, its delivery and its end** (B6.3.2; B6.8.2; B6.10.3): the preparation succeeds; both reservations end, both replacements are acquired, and the fields are established in their order. `dispose` closes the file and stores the prepared value in the counter, which its owner reads. -/
theorem building_runs (m : Mach) : Walked (program false) m (opening ++ providing ++ building ++ returning ++ moving ++ finishing) fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 70 = some (.data [7]) ∧ seenAt σ 73 = some (.data [4]) ∧ seenAt σ 74 = some (.data [1]) := (moving_traced m).last 32 (by decide +kernel)

/-- **Before the O7 of `make`, the access that the closure holds derives from the parameter** (B6.10.3; S1 §73), and the file has been moved. -/
theorem access_delivered (m : Mach) : Walked (program false) m (opening ++ providing ++ building) fun σ => held σ.st = [(28, some 9, [0], 6)] ∧ σ.st.S.I 1 = .moved := (building_traced m).walked (by decide +kernel)

/-- **After it, its origin is the owner of the counter**, the first surviving one: the parameter has ended. -/
theorem access_reanchored (m : Mach) : Walked (program false) m (opening ++ providing ++ building ++ returning) fun σ => held σ.st = [(28, some 0, [0], 6)] := (returning_traced m).walked (by decide +kernel)

/-! ## The entries -/

/-- **Distinct entries under one precondition** (B4.3): the log contains 0 at the call of `make` in the first program, and 3 in the second one; the file owes its end at both. -/
theorem making_entries (m : Mach) : Entered (program true) m making (fun st => st.V 2 = some 0 ∧ st.V 1 = some 49) ∧ Entered (program false) m making (fun st => st.V 2 = some 3 ∧ st.V 1 = some 49) :=
  ⟨entered_at (making_accepted true m) (f := 20) rfl 51 [] (by decide +kernel), (opening_traced m).entered (making_accepted false m) (f := 20) rfl (by decide +kernel)⟩

/-- **The closure can bear a duty, and it has a terminator** (B6.8.2): `dispose`, which takes it by `end self`. -/
theorem closure_terminable (m : Mach) : fields.schema.Burdened Θf ∧ Terminable (Straight.owing (entryOwing offers fun _ _ _ _ => True)).table fields.schema := by
  obtain ⟨_, _, _, _, _, hp, _⟩ : Entered (program false) m disposing (fun _ => True) := (moving_traced m).entered (making_accepted false m) (f := 22) rfl (by decide +kernel)
  exact ⟨Terms.burdened (T := disposing) (by decide +kernel) nofun hp, fun _ => ⟨22, disposing.callable fields, by rw [disposed]; rfl, rfl, rfl⟩⟩

end Ern.Corpus.ControlFlow.Making
