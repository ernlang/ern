import Ern.ControlFlow.UnitCloseWitnesses

/-!
# B3 — kernel verdicts on the closing orders of the discriminating programs

Witnesses of block B3 of the control flow design text, sections B3.5.6, B3.10.2 and B3.10.3. The
design text is not normative; the frozen specifications prevail.

Every statement is a verdict of the frozen kernel runner on complete traces from
`LState.init []` (S1 §47): `ok os = true` means every step of `os` is `ok` (S1 §58). These are
verdicts on given orders, not plans computed by the placement rule; the designated plans of the
same programs are derived in `Ern.ControlFlow.B3.AnnexWitnesses` and
`Ern.ControlFlow.B3.GraphWitnesses`.
-/

set_option autoImplicit false

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14

namespace Ern.ControlFlow.B3.W

/-- Every step of the run is `ok` (S1 §47, §58). -/
def ok (os : List Op) : Bool := (lrun kB (LState.init []) os).isSome

/-- Every operation of `cands` is rejected after `os`. -/
def allRej (os : List Op) (cands : List Op) : Bool := cands.all fun o => !ok (os ++ [o])

/-- A frame with the provider 0 and the owner slot 1, and a unit 2 with the parts 3 and 4. -/
def u2 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2]]

/-- The same frame and a unit 2 with the parts 3, 4 and 5. -/
def u3 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2, pt 2]]

/-- The part 3 holds an `Observe` pointer to its sibling 4. -/
def ordO : List Op := u2 ++ [.derive 2 [4] .observe, .store 3 3]

/-- The part 3 holds a `Modify` pointer to its sibling 4. -/
def ordM : List Op := u2 ++ [.derive 2 [4] .modify, .store 3 3]

/-- A frame alias of the part 4, never released. -/
def aliM : List Op := u2 ++ [.derive 2 [4] .modify]

/-- **An ordinary scope is not freed while a pointer or an alias is active** (S1 §70.3); it is
after the release of the derived authority (S1 §62) or the `endUse` of its holder (S1 §69). -/
theorem ordinary_scope_needs_an_end :
    ok ordO = true ∧ ok (ordO ++ [.free 2 7]) = false ∧ ok (ordO ++ [.release 3, .free 2 7]) = true ∧
    ok ordM = true ∧ ok (ordM ++ [.free 2 7]) = false ∧ ok (ordM ++ [.release 3, .free 2 7]) = true ∧
    ok aliM = true ∧ ok (aliM ++ [.free 2 7]) = false ∧ ok (aliM ++ [.release 3, .free 2 7]) = true ∧
    ok (ordO ++ [.endUse 3, .free 2 7]) = true ∧ ok (ordM ++ [.endUse 3, .free 2 7]) = true := by
  decide +kernel

/-- The part 3 holds a `Modify` pointer to its sibling 5. -/
def sel : List Op := u3 ++ [.derive 2 [5] .modify, .store 3 3]

/-- **A direct write to the pointee is rejected while the stored pointer is active** (S1 §43,
§67), and accepted after its release (S1 §62) or the `endUse` of its holder (S1 §69). -/
theorem release_restores_the_origin :
    ok sel = true ∧ ok (sel ++ [.write 2 [5]]) = false ∧ ok (sel ++ [.release 3, .write 2 [5]]) = true ∧
    ok (sel ++ [.endUse 3, .write 2 [5]]) = true := by
  decide +kernel

/-- The source of `cy` (B2-T39): the part 3 holds `Modify` over the part 4, the frame holds the
handle 4 derived from it, the part 4 holds `Observe` over the part 3. -/
def P : List Op := u2 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify,
  .derive 2 [3] .observe, .store 5 4]

/-- **The first closing steps after the source of `cy`** (S1 §62, §69, §70). -/
theorem cy_source_first_steps :
    ok P = true ∧
    ok (P ++ [.endUse 4]) = true ∧ ok (P ++ [.release 4]) = true ∧ ok (P ++ [.release 5]) = true ∧
    allRej P [.free 2 7, .endUse 2, .endUse 3, .release 3] = true := by
  decide +kernel

/-- **Three closing orders of the source of `cy`** (S1 §62, §69, §70). -/
theorem cy_source_orders :
    ok (P ++ [.release 5, .release 4, .release 3, .free 2 7]) = true ∧
    ok (P ++ [.endUse 4, .release 4, .endUse 3, .free 2 7]) = true ∧
    ok (P ++ [.endUse 4, .endUse 4]) = true ∧
    ok (P ++ [.endUse 4, .endUse 3]) = false := by
  decide +kernel

/-- **A derivation through the stored pointer demands the handle back, and its release recreates
`cy`** (S1 §60, §62, §69, §70). -/
theorem repair_recreates_cy :
    ok (P ++ [.derive 3 [4] .observe]) = false ∧
    ok (P ++ [.endUse 4, .derive 3 [4] .observe]) = false ∧
    ok (P ++ [.release 5, .derive 3 [4] .observe]) = false ∧
    ok (P ++ [.release 4, .derive 3 [4] .observe]) = true ∧
    allRej (P ++ [.release 4, .derive 3 [4] .observe])
      ([Op.endUse 2, .endUse 3, .endUse 4] ++ (List.range 6).map Op.release ++ [Op.free 2 7]) = true ∧
    ok (P ++ [.release 4, .derive 3 [4] .observe, .release 6]) = true ∧
    allRej (P ++ [.release 4, .derive 3 [4] .observe, .release 6])
      ([Op.endUse 2, .endUse 3, .endUse 4] ++ (List.range 7).map Op.release ++ [Op.free 2 7]) = true ∧
    ok (P ++ [.release 5, .release 4, .derive 3 [4] .observe, .release 6, .release 3, .free 2 7]) =
      true := by
  decide +kernel

/-- As `P`, the handle 4 stored in the part 5. -/
def V1 : List Op := u3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify, .store 4 5,
  .derive 2 [3] .observe, .store 5 4]

/-- The mirror image of `V1`. -/
def V2 : List Op := u3 ++ [.derive 2 [5] .modify, .store 3 3, .derive 3 [5] .modify, .store 4 4,
  .derive 2 [3] .observe, .store 5 5]

/-- The closing operations of a three-part unit other than `endUse q`. -/
def others (q : Nat) : List Op :=
  [Op.endUse 2, .endUse 3, .endUse (9 - q)] ++ (List.range 6).map Op.release ++ [.free 2 7]

/-- **The order of two sibling parts decides which first `endUse` is fatal** (S1 §69, §70). -/
theorem sibling_order_decides :
    ok V1 = true ∧ ok (V1 ++ [.endUse 4]) = true ∧ ok (V1 ++ [.endUse 5]) = true ∧
    allRej V1 [.endUse 2, .endUse 3] = true ∧ allRej V2 [.endUse 2, .endUse 3] = true ∧
    ok (V1 ++ [.endUse 4, .endUse 5, .endUse 3, .free 2 7]) = true ∧
    allRej (V1 ++ [.endUse 5]) (others 5) = true ∧
    ok (V1 ++ [.endUse 5, .endUse 5]) = true ∧ allRej (V1 ++ [.endUse 5, .endUse 5]) (others 5) = true ∧
    ok V2 = true ∧ ok (V2 ++ [.endUse 4]) = true ∧ ok (V2 ++ [.endUse 5]) = true ∧
    ok (V2 ++ [.endUse 5, .endUse 4, .endUse 3, .free 2 7]) = true ∧
    allRej (V2 ++ [.endUse 4]) (others 4) = true ∧
    ok (V2 ++ [.endUse 4, .endUse 4]) = true ∧ allRej (V2 ++ [.endUse 4, .endUse 4]) (others 4) = true := by
  decide +kernel

/-- **Releases alone, newest first, close both units** (S1 §62, §70). -/
theorem sibling_releases :
    ok (V1 ++ [.release 5, .release 4, .release 3, .free 2 7]) = true ∧
    ok (V2 ++ [.release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- Two parts holding `Modify` over each other, the frame holding the handle 5. -/
def k5 : List Op := u2 ++ [.derive 2 [3] .modify, .derive 2 [4] .modify, .derive 3 [3] .modify,
  .store 3 4, .store 4 3]

/-- **The newest authority is the fatal first release of `k5`**, and another order closes it
(S1 §62, §70). -/
theorem newest_first_is_not_safe :
    ok k5 = true ∧ ok (k5 ++ [.release 5]) = true ∧
    allRej (k5 ++ [.release 5])
      ([Op.endUse 2, .endUse 3, .endUse 4] ++ (List.range 6).map Op.release ++ [.free 2 7]) = true ∧
    ok (k5 ++ [.release 4, .release 5, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **With `endUse` tried first, `k5` closes** (S1 §62, §69, §70). -/
theorem end_use_first_closes_k5 :
    ok (k5 ++ [.endUse 3]) = true ∧ ok (k5 ++ [.endUse 4]) = false ∧ ok (k5 ++ [.endUse 2]) = false ∧
    ok (k5 ++ [.endUse 3, .endUse 4]) = false ∧
    ok (k5 ++ [.endUse 3, .release 5, .endUse 4, .free 2 7]) = true := by
  decide +kernel

/-- The frame cycle of the B2 delivery, before the release of its handle. -/
def fcP : List Op := [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0, .derive 2 [1] .modify,
  .derive 0 [0] .observe, .store 4 1]

/-- **Closing orders of the frame cycle** (S1 §62.2, §73). -/
theorem frame_cycle_orders :
    ok fcP = true ∧ ok (fcP ++ [.release 4, .release 3, .release 2, .exit]) = true ∧
    ok (fcP ++ [.release 3]) = true ∧ ok (fcP ++ [.release 3, .release 4]) = false ∧
    ok (fcP ++ [.exit]) = true ∧ ok (fcP ++ [.release 3, .exit]) = true := by
  decide +kernel

/-- The source of `cy` in a frame with a third local 2. -/
def F3 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 3, pt 3],
  .derive 3 [5] .modify, .store 4 4, .derive 4 [5] .modify, .derive 3 [4] .observe, .store 6 5]

/-- **A transfer of the part 5 to the local 2 breaks the cycle without any `endUse`**
(S1 §63). -/
theorem transfer_breaks_the_cycle :
    ok F3 = true ∧ ok (F3 ++ [.free 3 7]) = false ∧
    ok (F3 ++ [.transfer 5 2, .release 5, .release 6, .release 4, .free 3 7]) = true := by
  decide +kernel

end Ern.ControlFlow.B3.W

namespace Ern.ControlFlow.B3.W2

open Ern.ControlFlow.B3.W

/-- **The release of a stored authority exercises the handle on which the right over its holder
rests** (S1 §62.2, §66). -/
theorem release_of_a_stored_authority_uses_the_handle :
    ok (P ++ [.release 4, .read 5 [3]]) = true ∧
    ok (P ++ [.release 4, .read 5 [3], .release 5]) = false ∧
    ok (P ++ [.release 4, .read 5 [3], .endUse 4]) = false ∧
    ok (P ++ [.read 5 [3], .release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

end Ern.ControlFlow.B3.W2

namespace Ern.ControlFlow.B3.V

open Ern.ControlFlow.B3.W

/-- A cycle between frame locals. -/
def fk5 : List Op := [.enter [] [lf, lf], .derive 0 [0] .modify, .derive 1 [1] .modify,
  .derive 2 [0] .modify, .store 2 1, .store 3 0]

/-- **Transfer out of the unit, no release written** (S1 §62, §63, §70). -/
theorem designated_after_transfer :
    ok ([.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 3, pt 3],
      .derive 3 [5] .modify, .store 4 4, .derive 4 [5] .modify, .derive 3 [4] .observe, .store 6 5,
      .transfer 5 2, .release 6, .release 5, .release 4, .free 3 7]) = true := by
  decide +kernel

/-- **The handle stored after it served to store the back-pointer** (S1 §43, §62.2, §65). -/
theorem designated_when_the_handle_is_stored_later :
    ok (u3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify, .derive 2 [3] .observe,
      .store 5 4, .release 5, .store 4 5, .release 4, .release 3, .free 2 7]) = true ∧
    ok (u3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify, .derive 2 [3] .observe,
      .store 5 4, .store 4 5, .read 5 [3], .release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **An alias used on one branch only, then a direct write** (S1 §43, §62, §67). -/
theorem designated_on_both_branches :
    ok (u2 ++ [.derive 2 [4] .modify, .write 3 [4], .release 3, .write 2 [4], .free 2 7]) = true ∧
    ok (u2 ++ [.derive 2 [4] .modify, .release 3, .write 2 [4], .free 2 7]) = true ∧
    ok (u2 ++ [.derive 2 [4] .modify, .write 3 [4], .write 2 [4]]) = false := by
  decide +kernel

/-- **Two iterations, each with a fresh alias released before the direct write** (S1 §60, §62,
§67). -/
theorem designated_on_two_iterations :
    ok (u2 ++ [.derive 2 [4] .modify, .write 3 [4], .release 3, .write 2 [4],
      .derive 2 [4] .modify, .write 4 [4], .release 4, .write 2 [4], .free 2 7]) = true ∧
    ok (u2 ++ [.derive 2 [4] .modify, .write 3 [4], .write 2 [4]]) = false := by
  decide +kernel

/-- **The frame exit alone closes the cycle between frame locals; one order of individual
releases does** (S1 §62, §65, §73). -/
theorem frame_exit_alone_closes_a_cyclic_cohort :
    ok fk5 = true ∧ ok (fk5 ++ [.exit]) = true ∧
    ok (fk5 ++ [.release 3, .release 4, .release 2, .exit]) = true ∧
    ok (fk5 ++ [.release 2]) = false ∧ ok (fk5 ++ [.release 4, .release 2]) = false ∧
    ok (fk5 ++ [.release 4, .release 3]) = false := by
  decide +kernel

/-- A pointer to the leaf 3 stored in the leaf 4 through the root, an alias of the holder leaf 4
of mode `m` derived from the root, then a last use of the stored pointer. -/
def heldBy (m : Mode) : List Op :=
  u2 ++ [.derive 2 [3] .observe, .store 3 4, .derive 2 [4] m, .derive 3 [3] .observe, .release 5]

/-- **An alias of the holder outlives the last use of the stored pointer** (S1 §43, §62.2). -/
theorem alias_of_the_holder_outlives_the_last_use :
    ok (heldBy .observe) = true ∧ ok (heldBy .observe ++ [.release 3]) = false ∧
    ok (heldBy .modify ++ [.release 3]) = true ∧ ok (heldBy .modify ++ [.write 2 [4]]) = false ∧
    ok (heldBy .modify ++ [.write 4 [4]]) = true ∧
    (∀ m ∈ [Mode.observe, Mode.modify],
      ok (heldBy m ++ [.derive 4 [4] .observe, .release 6, .release 4, .write 2 [4]]) = true ∧
      ok (heldBy m ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3, .free 2 7]) =
        true) := by
  decide +kernel

end Ern.ControlFlow.B3.V
