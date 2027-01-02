import Ern.Corpus.TypeSystemScenes
import Ern.Corpus.TypeSystemTypes
import Ern.TypeSystem.Units

/-!
# Type system corpus: the units of the storage and the partial ends (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-014 to TS-016 and TS-032, on both machines.

* `numbered`: the unit of TS-014, with the parts `x`, `x.a`, `x.z` and `y` at the positions 1 to 4;
* `duty_stays`, `duty_settled`: `x.a` is moved, and the duty of `x.z` stays at its place. The owner of the storage is `Uninit` and its other part is `Moved`; the O13 fails until the duty is discharged (TS-015, TS-032);
* `partial_end`: one part ends while the other one is due, and the whole does not;
* `contained`: a resource goes to a container, which cannot drop it; the recipient of a second transfer closes it;
* `half_closed`: the first close succeeds and the second one fails: the remainder is due where it is, and an error that transports it is enough;
* `root_survivor`, `part_survivor`, `joint_survivor`: the dependencies of a third place outside the unit (TS-016). The case of a sibling is `Ern.Corpus.ControlFlow.common_root`, and `Ern.Corpus.ControlFlow.part_only` has the limited dependency.

The content 99 of a value owes its end (`owed`); an O10 of 0 on the whole value discharges it. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Units

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

/-! ## The positions (TS-014) -/

/-- Two bindings: `x`, with the fields `a` and `z`, and `y`. -/
def bindings : Form := .node [.node [.leaf (.scalar .i32), .leaf (.phase 0)], .leaf (.scalar .i32)]

def names : List (Nat × List Nat) := [(30, []), (31, [0]), (32, [0, 0]), (33, [0, 1]), (34, [1])]

abbrev five : UnitShape := [(none, 0), (some 0, 0), (some 1, 0), (some 1, 0), (some 0, 0)]

def unit : UnitDecl := ⟨.var 0, .var 1, five, [(30, 0), (31, 1), (32, 2), (33, 3), (34, 4)]⟩

/-- **The numbers of TS-014**: the unit, `x`, `x.a`, `x.z` and `y` have the positions 0 to 4, and its layout realizes the form of the two bindings. -/
theorem numbered : LaidOut (fun _ => 0) bindings names { id := 9, unit := some unit } unit := ⟨rfl, by decide, by decide, by decide, by decide⟩

/-! ## A duty in a unit whose owner is `Uninit` (TS-014, TS-015, TS-032) -/

/-- `x.a` is moved out of the unit, and `x.z` has a duty, which the last O10 settles or not. -/
def carried (v : Nat) : Program Θk Empty := scene [leaf] [] (inUnit five unit.parts [sets 32 7, sets 33 99, moves 32 3, sets 33 v])

/-- **The duty of `x.z` stays at `b + 3`** when `x.a` is moved (here `b` is 4), and the O13 is refused for it alone: the kernel admits it. The owner 1 of the storage is `Uninit`, and the part that has moved is not initialized either. -/
theorem duty_stays (m : Mach) : Walked (carried 99) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 5, .write 4 6 [7], .write 4 7 [99], .move 4 6 3 3, .write 4 7 [99]] (fun σ => (Owes (carried 99) (.free 4)) σ ∧ (σ.st.S.I 1 = .uninit ∧ σ.st.S.I 6 = .moved ∧ σ.st.V 7 = some 99)) := walked 20 [] (by decide +kernel)

/-- The same program where the duty is discharged first. -/
theorem duty_settled (m : Mach) : Walked (carried 0) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 5, .write 4 6 [7], .write 4 7 [99], .move 4 6 3 3, .write 4 7 [0], .free 4, .exit] Done := walked 24 [] (by decide +kernel)

/-! ## A partial end (TS-032) -/

/-- The part 4 ends; the part 5 is due until the last O10. -/
def partly (v : Nat) : Program Θk Empty := scene [pair] [] (steps [sets 4 1, sets 5 99, ends 4, sets 5 v, ends 3])

/-- **One part ends and the other one is still due**: the O12 of the first one is legal, that of the whole is refused; after the discharge of the second one it is legal. -/
theorem partial_end (m : Mach) : Walked (partly 99) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [99], .endV 4, .write 3 5 [99]] (Owes (partly 99) (.endV 3)) ∧ Walked (partly 0) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [99], .endV 4, .write 3 5 [0], .endV 3, .exit] Done := ⟨walked 19 [] (by decide +kernel), walked 22 [] (by decide +kernel)⟩

/-! ## A container (TS-032: "A `push` may transfer an open element to a container") -/

/-- The resource 6 goes to the element 5 of the container 3, whose count is 4; then the container is cleared, after a transfer of the element to the place 7 or not. -/
def pushed (pop : Bool) : Program Θk Empty := scene [pair, leaf, leaf] [] (steps ([sets 6 99, sets 4 0, moves 6 5, sets 4 1] ++ (if pop then [moves 5 7, sets 4 0] else []) ++ [ends 3] ++ (if pop then [sets 7 0] else [])))

/-- **The container receives the resource, and cannot drop it**; with the transfer to a recipient, the container ends and the recipient closes the resource. -/
theorem contained (m : Mach) : Walked (pushed false) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 4 6 [99], .write 3 4 [0], .move 4 6 3 5, .write 3 4 [1]] (Owes (pushed false) (.endV 3)) ∧ Walked (pushed true) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 4 6 [99], .write 3 4 [0], .move 4 6 3 5, .write 3 4 [1], .move 3 5 5 7, .write 3 4 [0], .endV 3, .write 5 7 [0], .exit] Done := ⟨walked 19 [] (by decide +kernel), walked 31 [] (by decide +kernel)⟩

/-! ## Two resources, of which one closes (TS-032) -/

/-- The resources 4 and 5 of the value 3. The close of the first one succeeds; that of the second one depends on the device, and its failure gives the error 6, with the discriminant 7, which takes the remainder to its payload 8 or not (`carry`). -/
def halfClosed (carry : Bool) : Program Θk Empty := scene [pair, pair] []
  (.block 50 none (steps [sets 4 99, sets 5 99, sets 4 0, exchange 2 (datum 0) (steps ([sets 7 1] ++ (if carry then [moves 5 8] else []) ++ [ends 3, sets 8 0, ends 6, .exit 50 none])), sets 5 0, ends 3]))

/-- **The first end is not undone, and the error indication alone transports nothing**: the value is still due by its second part, whose content is unchanged. An error that takes the remainder lets the value end, and is due itself until it is closed. The last run is the one where both closes succeed. -/
theorem half_closed (m : Mach) : Walked (halfClosed false) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [99], .write 3 5 [99], .write 3 4 [0], .swap 2 false, .write 4 7 [1]] (fun σ => (Owes (halfClosed false) (.endV 3)) σ ∧ (σ.st.V 4 = some 0 ∧ σ.st.V 5 = some 99)) ∧ Walked (halfClosed true) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [99], .write 3 5 [99], .write 3 4 [0], .swap 2 false, .write 4 7 [1], .move 3 5 4 8, .endV 3, .write 4 8 [0], .endV 6, .exit] Done ∧ Walked (halfClosed true) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [99], .write 3 5 [99], .write 3 4 [0], .swap 2 true, .write 3 5 [0], .endV 3, .exit] Done := ⟨walked 23 [false] (by decide +kernel), walked 39 [false] (by decide +kernel), walked 27 [true] (by decide +kernel)⟩

/-! ## The dependencies on a unit, with a third place (TS-016) -/

/-- The unit 20 with the parts 21 and 22: the places 4, 5 and 6. The place 3 is outside. -/
def inPair (l : List PlanK) : Program Θk Empty := scene [leaf] [] (inUnit pair [(20, 0), (21, 1), (22, 2)] l)

/-- **An external survivor whose dependency is limited to the authority 30 over 21**: the O12 of 22 is legal, then the survivor ends, 30 ends, and the unit too. -/
theorem part_survivor (m : Mach) : Walked (inPair [takes 21 .observe 30, anchors 3 30, sets 22 4, ends 22, ends 3, drops 30]) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 3, .derive 4 5 .observe, .depend 3 5, .write 4 6 [4], .endV 6, .endV 3, .release 5, .free 4, .exit] Done := walked 30 [] (by decide +kernel)

/-- **Only the dependency is changed, to the covering root**: the O12 of 22 fails at S1 §69.3, its other conditions hold. -/
theorem root_survivor (m : Mach) : Walked (inPair [takes 21 .observe 30, anchors 3 20, sets 22 4, ends 22, ends 3, drops 30]) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 3, .derive 4 5 .observe, .depend 3 4, .write 4 6 [4]] (Refuses (inPair [takes 21 .observe 30, anchors 3 20, sets 22 4, ends 22, ends 3, drops 30]) (.endV 6) (69, 3, 1)) := walked 19 [] (by decide +kernel)

/-- **The joint end erases no external survivor**: a dependency of the sibling 21 on the root dies with the unit, whose O13 is legal; the same dependency of the external place blocks it at S1 §70.3, and its end makes it legal. -/
theorem joint_survivor (m : Mach) : Walked (inPair [anchors 21 20]) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 3, .depend 5 4, .free 4, .exit] Done ∧ Walked (inPair [anchors 3 20]) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 3, .depend 3 4] (Refuses (inPair [anchors 3 20]) (.free 4) (70, 3, 4)) ∧ Walked (inPair [anchors 3 20, ends 3]) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 3, .depend 3 4, .endV 3, .free 4, .exit] Done := ⟨walked 15 [] (by decide +kernel), walked 11 [] (by decide +kernel), walked 18 [] (by decide +kernel)⟩

/-! ## The general theorems on these cases -/

/-- **The O13 of the settled unit accounts for the part `x.z`** (`free_accounts`): the request is legal, and the contents of this part are admissible at it, while the owner 1 is `Uninit`. -/
theorem part_accounted (m : Mach) : Walked (carried 0) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 5, .write 4 6 [7], .write 4 7 [99], .move 4 6 3 3, .write 4 7 [0]] (fun σ => σ.st.S.I 1 = .uninit ∧ Legal 0 (.free 4 0 : Demand Θk) σ.st ∧ Θk.EndAdmissible ⟨0, σ.st⟩ (partAt σ.st 7) (.free 4)) :=
  walked_mono (φ := fun σ => σ.st.S.I 1 = .uninit ∧ (σ.st.L.reg.isEmpty = true ∧ σ.st.L.ar.isEmpty = true ∧ Check 0 (.free 4 0 : Demand Θk) σ.st.S σ.st.V ∧ EndsMet 0 (.free 4 0 : Demand Θk) σ.st) ∧ σ.st.S.flat.Usable 7 ∧ FreedPlace σ.st.S.P 4 7) (walked 20 [] (by decide +kernel))
    fun σ h => have hl : Legal 0 (.free 4 0 : Demand Θk) σ.st := legal_of_checks (by rw [show σ.st.L = ⟨σ.st.L.reg, σ.st.L.ar⟩ from rfl, List.isEmpty_iff.1 h.2.1.1, List.isEmpty_iff.1 h.2.1.2.1]) h.2.1.2.2.1 h.2.1.2.2.2
      ⟨h.1, hl, free_accounts hl h.2.2.1 h.2.2.2⟩

/-- Two units of the form of the bindings, at 0 and 5. -/
def two : List Place := (five ++ UnitShape.at five 5).map fun e : Option Nat × Nat => ⟨e.1, .frame 0, e.2⟩

/-- **The part `x` of the first unit corresponds to that of the second one, path by path** (`unit_corr`): the position of `z` is kept, 3 to 8. -/
theorem path_kept : corr two 1 6 3 = some 8 :=
  unit_corr (κ := fun _ => 0) (f := bindings) (f' := bindings) (g := .node [.leaf (.scalar .i32), .leaf (.phase 0)]) (P := two) (b := 0) (b' := 5) (p := [0]) (p' := [0]) (j := 1) (j' := 1) (grafted_of (by decide)) (grafted_of (by decide)) (by decide) (by decide) rfl rfl [1] 2 (by decide)

end Ern.Corpus.TypeSystem.Units
