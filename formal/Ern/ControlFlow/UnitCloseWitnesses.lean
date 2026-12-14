import Ern.ControlFlow.UnitClose
import Ern.ControlFlow.UnitKernelWitnesses

/-!
# Scopes with automatic storage: witnesses on closing a unit

Concrete executions of the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§62, §65, §69, §70) for the closing of a unit in block B2 of the control flow design text
(B2.8.1, steps 3 to 5), on the test contract `kB` and the runs of `Ern.ControlFlow.B2.Lot14`.

* The obstacles to `free` (§70.1–§70.4): for each, a rejected `free`, the conjuncts of `FreePre`
  that fail (`freeFailing`), and an `ok` twin.
* The direction of holding (§65.5), and a counterexample to `NoHoldingCycle`.
* A closing order (B2.8.1): a unit that is `Closable` through a `release`, and two counterexamples
  to `ClosureOrderExists`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2.Lot15

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2
  Ern.ControlFlow.B2.Lot14

/-! ## Obstacles to `free` (§70) -/

/-- **Obstacle: an active derived authority held by the frame** (§70.3). In `fr`, the authority 3
over the part 4 is held by the frame: `free 2 7` is rejected, `right` fails and, with no authority
grounding the right, `access`; after `release 3`, `free 2 7` is `ok`. -/
theorem obstacle_frame :
    FreeStep kB 2 7 (st fr) .reject ∧ freeFailing kB (st fr) 2 7 = [.right, .access] ∧
    Runs kB [] (fr ++ [.release 3, .free 2 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: an active derived authority held by a part of the unit** (§70.3). In `ptr`, the
authority 3 over the part 4 is held by the part 3: `free 2 7` is rejected, `right` and `access`
fail; after `endUse 3`, `free 2 7` is `ok`. -/
theorem obstacle_part :
    FreeStep kB 2 7 (st ptr) .reject ∧ freeFailing kB (st ptr) 2 7 = [.right, .access] ∧
    Runs kB [] (ptr ++ [.endUse 3, .free 2 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: an active derived authority held by a surviving place** (§70.3). In `e0`, the
authority 4 over the unit 3 is held by the local 2: `free 3 7` is rejected, `right`, `access` and
`anchors` fail; after `endUse 2`, `free 3 7` is `ok`. -/
theorem obstacle_survivor :
    FreeStep kB 3 7 (st e0) .reject ∧ freeFailing kB (st e0) 3 7 = [.right, .access, .anchors] ∧
    Runs kB [] (e0 ++ [.endUse 2, .free 3 7]) :=
  ⟨rej (o := .free 3 7) (by decide), by decide, runsTo (by decide)⟩

/-- A unit 3 of the slot 1 and the local 2 anchored on its root authority 3 (§64, §71). -/
def a4 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf], .depend 2 3]

/-- **Obstacle: an anchor of a surviving place, set by `depend`, on the unit** (§70.3, §64). In
`a4`, `free 3 7` is rejected and `anchors` fails; after `endUse 2`, `free 3 7` is `ok`. -/
theorem obstacle_anchor :
    Runs kB [] a4 ∧ FreeStep kB 3 7 (st a4) .reject ∧ freeFailing kB (st a4) 3 7 = [.anchors] ∧
    Runs kB [] (a4 ++ [.endUse 2, .free 3 7]) :=
  ⟨runsTo (by decide), rej (o := .free 3 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: a descendant, held outside the unit, of an authority the step makes inactive**
(§70.3, last sentence). In `em`, the authority 3 with an empty footprint, derived from the root of
the unit, is held by the frame: `free 2 7` is rejected and `keptDesc` fails; after `release 3`,
`free 2 7` is `ok`. In `f156`, the authority 6 over the local 2, derived from the authority 5
held by the unit 4, is held by the local 3: `free 4 7` is rejected and `keptDesc` fails; after
`endUse 3`, `free 4 7` is `ok`. -/
theorem obstacle_descendant :
    FreeStep kB 2 7 (st em) .reject ∧ freeFailing kB (st em) 2 7 = [.keptDesc] ∧
    Runs kB [] (em ++ [.release 3, .free 2 7]) ∧
    FreeStep kB 4 7 (st f156) .reject ∧ freeFailing kB (st f156) 4 7 = [.keptDesc] ∧
    Runs kB [] (f156 ++ [.endUse 3, .free 4 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide),
   rej (o := .free 4 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: a pinned leaf** (§70.4, §74). In `p159`, `free 2 7` is rejected and `notPinned`
fails; after `unpin 0`, `free 2 7` is `ok`. -/
theorem obstacle_pinned :
    FreeStep kB 2 7 (st p159) .reject ∧ freeFailing kB (st p159) 2 7 = [.notPinned] ∧
    Runs kB [] (p159 ++ [.unpin 0, .free 2 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-- A test contract where the place 2 is not deallocable (§48). -/
abbrev kD : K := KD.toK { KB with dealloc := [3, 4, 5, 6, 7] }

/-- **Obstacle: `K.FreeCompat` or `K.Deallocable` absent** (§70.2). In `u1`, `free 2 8` is rejected
and `freeCompat` fails; `free 2 7` is `ok`. Under `kD`, where the place 2 is not deallocable,
`free 2 7` is rejected and `deallocable` fails. -/
theorem obstacle_contract :
    FreeStep kB 2 8 (st u1) .reject ∧ freeFailing kB (st u1) 2 8 = [.freeCompat] ∧
    Runs kB [] (u1 ++ [.free 2 7]) ∧
    Runs kD [] u1 ∧ FreeStep kD 2 7 (final kD [] u1).kern .reject ∧
    freeFailing kD (final kD [] u1).kern 2 7 = [.deallocable] :=
  ⟨rej (o := .free 2 8) (by decide), by decide, runsTo (by decide), runsTo (by decide),
   rejects (k := kD) (o := .free 2 7) (by decide), by decide⟩

/-- Three locals and a unit 3 of the slot 1 (§71, §72). -/
def u3 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf]]

/-- **Obstacle: a place that is not an `OwnedRoot`** (§70.1). In `c0`, `free 3 7` on the part 3 is
rejected and `ownedRoot` fails; `free 2 7` is `ok`. In `u3`, `free 2 7` on the local 2 is rejected
and `ownedRoot` fails; `free 3 7` is `ok`. -/
theorem obstacle_not_root :
    FreeStep kB 3 7 (st c0) .reject ∧ freeFailing kB (st c0) 3 7 = [.ownedRoot] ∧
    Runs kB [] (c0 ++ [.free 2 7]) ∧
    FreeStep kB 2 7 (st u3) .reject ∧ freeFailing kB (st u3) 2 7 = [.ownedRoot] ∧
    Runs kB [] (u3 ++ [.free 3 7]) :=
  ⟨rej (o := .free 3 7) (by decide), by decide, runsTo (by decide),
   rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-! ## The direction of holding (§65.5) -/

/-- `ptr`, then a derived authority 4 over the part 3 (§61). -/
def hc : List Op := ptr ++ [.derive 2 [3] .observe]

/-- **Witness: the direction of holding** (§65.5, §43). In `ptr`, the part 3 holds the authority 3
over the part 4 (`HoldsCover 3 4`); after deriving the authority 4 over the part 3, its `store` in
the part 4, which would close a cycle, is rejected: the part 4 has no exercisable `Modify` right
(§65.2), the authority 3 over it being an active descendant of its root. -/
theorem witness_holding_direction :
    HoldsCover (st ptr) 3 4 ∧ ¬ HoldsCover (st ptr) 4 3 ∧ Runs kB [] hc ∧
    StoreStep 4 4 (st hc) .reject ∧ ¬ HasRight (st hc) .modify 4 :=
  ⟨by decide, by decide, runsTo (by decide), rej (o := .store 4 4) (by decide), by decide⟩

/-- Two locals; a derived `Modify` authority 2 over the local 1 stored in the local 0; a derived
`Modify` authority 3 from it, held by the frame; a derived authority 4 over the local 0 stored in
the local 1 (§61, §65). -/
def cyc : List Op := [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0,
  .derive 2 [1] .modify, .derive 0 [0] .observe, .store 4 1]

/-- **Counterexample: a holding cycle on a reachable state** (§65.5, §43). In `cyc`, the local 0
holds the authority 2 over the local 1, and the local 1 holds the authority 4 over the local 0.
The last `store` is `ok`: its target keeps an exercisable `Modify` right through the authority 3,
derived from the stored authority 2 and held by the frame. So `NoHoldingCycle kB []` fails. -/
theorem counterexample_holding_cycle :
    Runs kB [] cyc ∧ HoldsCover (st cyc) 0 1 ∧ HoldsCover (st cyc) 1 0 ∧
    ¬ NoHoldingCycle kB [] := by
  have hr : Runs kB [] cyc := runsTo (by decide)
  have h01 : HoldsCover (st cyc) 0 1 := by decide
  have h10 : HoldsCover (st cyc) 1 0 := by decide
  exact ⟨hr, h01, h10, fun h => h _ hr.reach 0 (.tail (.single h01) h10)⟩

/-! ## A closing order (B2.8.1) -/

/-- A release of an active derived authority touching the unit is a closing operation
(B2.8.1, step 3; §62). -/
theorem closing_release {s : S3} {u a : Nat}
    (h : OptP (s.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none) False)
    (hb : ∃ b ∈ a :: s.ancs a, OptP (s.A[b]?) (TouchesUnit s u) False) :
    ClosingOp s u (.release a) := by
  cases hy : s.A[a]? with
  | none => rw [hy] at h; exact h.elim
  | some y =>
    rw [hy] at h
    exact .release hy h.1 h.2 hb

/-- A unit of one leaf and a derived authority 3 with an empty footprint, held by the frame, from
its root (§61, §71). -/
def m163 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .derive 2 [] .observe]

/-- **Witness: a unit closable through a `release`** (B2.8.1; §62, §70). In `m163`, the unit 2
meets `CloseHyp`; `free 2 7` is rejected; `release 3` is a closing operation, `ok`, after which
`free 2 7` is `ok`: the unit is `Closable` through this `release`. -/
theorem witness_closable :
    Runs kB [] m163 ∧ CloseHyp kB (st m163) 2 7 ∧ FreeStep kB 2 7 (st m163) .reject ∧
    Runs kB [] (m163 ++ [.release 3, .free 2 7]) ∧ Closable kB 2 7 (st m163) :=
  ⟨runsTo (by decide), by decide, rej (o := .free 2 7) (by decide), runsTo (by decide),
   .step (closing_release (by decide) ⟨2, by decide, by decide⟩)
     (oks (k := kB) (o := .release 3) (by decide)).1 (.free (by decide))⟩

/-- No closing operation succeeds on a state where every `release` is rejected and the unit has
no place but its root (B2.8.1, step 3), and `free` is rejected: the unit is not `Closable`. -/
theorem not_closable {k : K} {s : S3} {u auth : Nat} (hf : ¬ FreePre k s u auth)
    (hr : ∀ a ∈ List.range s.A.length, ¬ ReleasePre s a) (hu : unitPlaces s u = [u]) :
    ¬ Closable k u auth s := by
  intro h
  cases h with
  | free hp => exact hf hp
  | step hop hst _ =>
    cases hop with
    | release hy _ _ _ =>
      exact hr _ (List.mem_range.2 (lt_of_getElem? hy)) (Guarded.ok_iff.1 hst).1
    | endUse hq hne =>
      rw [hu] at hq
      exact hne (List.mem_singleton.1 hq)

/-- `m163`, then the root 2 of the unit anchored on the authority 3 (§64). -/
def ceB : List Op := m163 ++ [.depend 2 3]

/-- **Counterexample to the existence of a closing order** (B2.8.1; §62.4, §69, §70.3). In `ceB`,
the unit 2 meets `CloseHyp`: its root depends on the authority 3 with an empty footprint derived
from its root and held by the frame, and `CloseH3` constrains only the places outside the unit.
`free 2 7` is rejected by `keptDesc`; `release 3`, the only closing operation, is rejected because
the usable place 2 keeps 3 as anchor; the unit has no other place. So the unit is not `Closable`,
and `ClosureOrderExists kB []` fails. An `endUse 2` of the root, which is not a closing operation,
removes the anchor: then `release 3` and `free 2 7` are `ok`. -/
theorem counterexample_closure_root :
    Runs kB [] ceB ∧ CloseHyp kB (st ceB) 2 7 ∧ freeFailing kB (st ceB) 2 7 = [.keptDesc] ∧
    ReleaseStep 3 (st ceB) .reject ∧ ¬ Closable kB 2 7 (st ceB) ∧
    ¬ ClosureOrderExists kB [] ∧ Runs kB [] (ceB ++ [.endUse 2, .release 3, .free 2 7]) := by
  have hr : Runs kB [] ceB := runsTo (by decide)
  have hn : ¬ Closable kB 2 7 (st ceB) := not_closable (by decide) (by decide) (by decide)
  exact ⟨hr, by decide, by decide, rej (o := .release 3) (by decide), hn,
    fun h => hn (h _ 2 7 hr.reach (by decide)), runsTo (by decide)⟩

/-- Three locals, a unit 3 of the slot 1, a derived authority 4 with an empty footprint from its
root, and the local 2 anchored on it (§61, §64, §71). -/
def ceA : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf],
  .derive 3 [] .observe, .depend 2 4]

/-- **Counterexample under the hypothesis on outside anchors as stated** (B2.8.1; §62.4, §70.3).
In `ceA`, the unit 3 meets `CloseHyp`: the local 2, outside the unit, keeps as anchor the
authority 4, which covers no leaf of the unit and is held by the frame, but whose origin is the
root of the unit. `free 3 7` is rejected by `keptDesc` and `release 4` because of the anchor; the
unit is not `Closable`. An `endUse 2` of the outside local removes the anchor: then `release 4`
and `free 3 7` are `ok`. -/
theorem counterexample_closure_outside :
    Runs kB [] ceA ∧ CloseHyp kB (st ceA) 3 7 ∧ freeFailing kB (st ceA) 3 7 = [.keptDesc] ∧
    ReleaseStep 4 (st ceA) .reject ∧ ¬ Closable kB 3 7 (st ceA) ∧
    Runs kB [] (ceA ++ [.endUse 2, .release 4, .free 3 7]) :=
  ⟨runsTo (by decide), by decide, by decide, rej (o := .release 4) (by decide),
   not_closable (by decide) (by decide) (by decide), runsTo (by decide)⟩

end Ern.ControlFlow.B2.Lot15
