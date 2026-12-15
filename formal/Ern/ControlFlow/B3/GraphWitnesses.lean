import Ern.ControlFlow.B3.AnnexWitnesses

/-!
# B3 — designation on branches, loops and the other end classes

Witnesses of block B3 of the control flow design text, sections B3.5.1, B3.5.2, B3.5.5 and
B3.10.6. The design text is not normative; the frozen specifications prevail.

Each statement separates the plan computed by `designate` from the verdict of the frozen kernel
runner on the rendered path (S1 §47, §58).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.Graphs

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex

/-- A node. -/
def nd (op : POp) (s : List Nat) : Node := ⟨op, s⟩

/-- The kernel operations of the path `cs` of the designated plan of `G` under `Γ`. -/
def pathOf (G : Graph) (Γ : Contract) (cs : List Nat) : Except FErr (List Op) :=
  (designate G Γ).map fun H => (renderPath H (4 * H.length) cs).map toOp

/-- The contract of a graph whose derived roles are all ordinary aliases (B3.5.1). -/
def al (G : Graph) : Contract := aliases (G.map (·.op))

/-! ## Branches and loops (B3.5.5, items 1–2) -/

/-- An alias of the part 4 used on one branch only, then a direct write by the root. -/
def branch : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd (.write 0 [0]) [2],
  nd (.alloc 0 1 [rl 2 2, pp 3 2, pp 4 2]) [3], nd (.derive 3 2 [4] .modify) [4], nd .skip [5, 6],
  nd (.write 3 [4]) [6], nd (.write 2 [4]) [7], nd (.free 2 7) []]

/-- **The alias ends on the right edge of each branch**: after its use on the branch that uses
it, on entry of the other one (B3.5.5, item 2). Both paths are accepted by the kernel; without an
end the direct write is rejected (S1 §43, §62, §67). -/
theorem designated_on_both_branches_derived :
    pathOf branch (al branch) [0] = .ok (k2 ++ [.derive 2 [4] .modify, .write 3 [4], .release 3,
      .write 2 [4], .free 2 7]) ∧
    pathOf branch (al branch) [1] = .ok (k2 ++ [.derive 2 [4] .modify, .release 3, .write 2 [4],
      .free 2 7]) ∧
    ok (k2 ++ [.derive 2 [4] .modify, .write 3 [4], .release 3, .write 2 [4], .free 2 7]) = true ∧
    ok (k2 ++ [.derive 2 [4] .modify, .release 3, .write 2 [4], .free 2 7]) = true ∧
    ok (k2 ++ [.derive 2 [4] .modify, .write 3 [4], .write 2 [4]]) = false := by
  decide +kernel

/-- A loop whose body derives a fresh alias of the part 4, uses it, then writes through the root. -/
def loop : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd (.write 0 [0]) [2],
  nd (.alloc 0 1 [rl 2 2, pp 3 2, pp 4 2]) [3], nd .skip [4, 7], nd (.derive 3 2 [4] .modify) [5],
  nd (.write 3 [4]) [6], nd (.write 2 [4]) [3], nd (.free 2 7) []]

/-- **Each iteration binds the role to a fresh authority and ends it before the direct write**
(B3.2.1, B3.5.5): on two iterations the path renders to the authorities 3 then 4, and is accepted;
an alias carried to the direct write is rejected (S1 §60, §62, §67). -/
theorem designated_on_two_iterations_derived :
    pathOf loop (al loop) [0, 0, 1] = .ok (k2 ++ [.derive 2 [4] .modify, .write 3 [4], .release 3,
      .write 2 [4], .derive 2 [4] .modify, .write 4 [4], .release 4, .write 2 [4], .free 2 7]) ∧
    ok (k2 ++ [.derive 2 [4] .modify, .write 3 [4], .release 3, .write 2 [4],
      .derive 2 [4] .modify, .write 4 [4], .release 4, .write 2 [4], .free 2 7]) = true ∧
    ok (k2 ++ [.derive 2 [4] .modify, .write 3 [4], .write 2 [4]]) = false := by
  decide +kernel

/-- An alias created on one branch only and used after the join. -/
def oneArm : Graph := [nd (.enter [rl 0 0, rl 1 1]) [1], nd (.write 0 [0]) [2],
  nd (.alloc 0 1 [rl 2 2, pp 3 2, pp 4 2]) [3], nd .skip [4, 5], nd (.derive 3 2 [4] .modify) [5],
  nd (.write 3 [4]) [6], nd (.free 2 7) []]

/-- **A role possibly absent at a use is a formation error**, not a search for a binding
(B3.5.2). -/
theorem one_arm_alias_unresolved :
    designate oneArm (al oneArm) = .error (.unresolved [.a 3]) := by
  decide +kernel

/-! ## `IndependentValueEnd` and `StructuralOrExplicit` (B3.5.1) -/

/-- A frame with the local 1 whose part 2 holds an `Observe` alias of the local 0, read once, then
a direct write to the local 0. -/
def indep : List POp := [.enter [rl 0 0, rl 1 1, pp 2 1], .write 0 [0], .derive 2 0 [0] .observe,
  .store 2 2 .root, .read 2 [0], .write 0 [0], .exit]

/-- The contract: the alias 2 has no residual permission; the local 1 is an independently
endable value whose witness is its root. -/
def indepΓ : Contract := ⟨[2], [], [(1, .root)]⟩

/-- **An independent value ends by O12 after the last use of its constituent**, which O12 ends
with it: no separate release of the alias (B3.5.1, B3.5.5, item 4). The kernel accepts the plan
and rejects the direct write without the end (S1 §43, §67, §69). -/
theorem independent_value_end :
    pathOf (Graph.ofLine indep) indepΓ [] = .ok [.enter [] [lf, lf, pt 1], .write 0 [0],
      .derive 0 [0] .observe, .store 2 2, .read 2 [0], .endUse 1, .write 0 [0], .exit] ∧
    ok [.enter [] [lf, lf, pt 1], .write 0 [0], .derive 0 [0] .observe, .store 2 2, .read 2 [0],
      .endUse 1, .write 0 [0], .exit] = true ∧
    ok [.enter [] [lf, lf, pt 1], .write 0 [0], .derive 0 [0] .observe, .store 2 2, .read 2 [0],
      .write 0 [0]] = false := by
  decide +kernel

/-- A frame whose local 1 owns an allocated unit, declared an independent value. -/
def owning : List POp := [.enter [rl 0 0, rl 1 1], .write 0 [0], .alloc 0 1 [rl 2 2, pp 3 2],
  .read 1 [1], .write 0 [0], .exit]

/-- **An early O12 may not kill owned storage**: the declaration is refused (B3.5.1). -/
theorem owned_death_refused :
    designate (Graph.ofLine owning) ⟨[], [], [(1, .root)]⟩ = .error (.ownedDeath [.p 1]) := by
  decide +kernel

/-- The frame cycle of the B2 delivery, the stored aliases without residual permission. -/
def fcS : List POp := [.enter [rl 0 0, rl 1 1], .derive 2 1 [1] .modify, .store 2 0 .root,
  .derive 3 2 [1] .modify, .derive 4 0 [0] .observe, .store 4 1 (.via 3), .exit]

/-- **`StructuralOrExplicit`**: the stored aliases have no early individual end, and the handle 3
that exercises the route of one of them is kept until the frame exit, which ends all of them
jointly (B3.5.1, B3.5.5, item 3; S1 §73). -/
theorem structural_class_kept_to_exit :
    pathOf (Graph.ofLine fcS) ⟨[2, 3, 4], [], []⟩ [] = .ok [.enter [] [lf, lf],
      .derive 1 [1] .modify, .store 2 0, .derive 2 [1] .modify, .derive 0 [0] .observe,
      .store 4 1, .exit] ∧
    ok [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0, .derive 2 [1] .modify,
      .derive 0 [0] .observe, .store 4 1, .exit] = true := by
  decide +kernel

/-! ## Two levels of providers (B3.2.3, C4) -/

/-- A unit 2 with the parts 3 to 6. -/
def b4 : List POp := f2 ++ [.alloc 0 1 [rl 2 2, pp 3 2, pp 4 2, pp 5 2, pp 6 2]]

/-- The kernel prefix of `b4`. -/
def k4 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2, pt 2, pt 2]]

/-- **Two levels of providers**: the pointer 5 is stored through the handle 4, itself stored
through the handle 3; the ends follow the routes (B3.2.3, B3.5.6). -/
theorem two_level_providers :
    pathOf (Graph.ofLine (b4 ++ [.derive 3 2 [5] .modify, .derive 4 2 [4] .modify,
        .store 4 5 (.via 3), .derive 5 2 [3] .observe, .store 5 4 (.via 4), .free 2 7]))
      (aliases [.derive 3 2 [5] .modify, .derive 4 2 [4] .modify, .derive 5 2 [3] .observe]) [] =
      .ok (k4 ++ [.derive 2 [5] .modify, .derive 2 [4] .modify, .store 4 5, .derive 2 [3] .observe,
        .store 5 4, .release 5, .release 4, .release 3, .free 2 7]) ∧
    ok (k4 ++ [.derive 2 [5] .modify, .derive 2 [4] .modify, .store 4 5, .derive 2 [3] .observe,
        .store 5 4, .release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **Two levels of providers, the outer handle stored later, then a read**: the routes are
resolved through the current entry of each provider (B3.2.3). -/
theorem two_level_provider_stored_later :
    pathOf (Graph.ofLine (b4 ++ [.write 2 [3], .derive 3 2 [5] .modify, .derive 4 2 [4] .modify,
        .store 4 5 (.via 3), .derive 5 2 [3] .observe, .store 5 4 (.via 4), .store 3 6 .root,
        .read 5 [3], .free 2 7]))
      (aliases [.derive 3 2 [5] .modify, .derive 4 2 [4] .modify, .derive 5 2 [3] .observe]) [] =
      .ok (k4 ++ [.write 2 [3], .derive 2 [5] .modify, .derive 2 [4] .modify, .store 4 5,
        .derive 2 [3] .observe, .store 5 4, .store 3 6, .read 5 [3], .release 5, .release 4,
        .release 3, .free 2 7]) ∧
    ok (k4 ++ [.write 2 [3], .derive 2 [5] .modify, .derive 2 [4] .modify, .store 4 5,
        .derive 2 [3] .observe, .store 5 4, .store 3 6, .read 5 [3], .release 5, .release 4,
        .release 3, .free 2 7]) = true := by
  decide +kernel

end Ern.ControlFlow.B3.Graphs
