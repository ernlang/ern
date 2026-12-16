import Ern.ControlFlow.B4.Observe

/-!
# B4 — the fifteen kernel witnesses of the design text, observed step by step

Witnesses of block B4 of the control flow design text, sections B4.5, B4.6 and B4.10 ("Pièces
examinées"). The fifteen statements of the two witness files examined by B4.10 are restated here,
not imported: every conjunct `ok os` of the original becomes an observation of `observe`
(`Ern.ControlFlow.B4.Observe`, S1 §58). An accepted run is `accepted n` with `n` its length; a
refused run is `stopped n .reject`, where `n` is the length of its accepted prefix, so that the
first step that is not `ok` and its verdict are identified (`observe_stopped`). In each refused run
below the first step that is not `ok` is the last one.

Every statement is a verdict of the frozen kernel runner (S1 §47, §58) on an explicit sequence. None
is a statement about an elaborated plan or an interface contract (level 3 of B4.10). Numbering:
root authorities in the order of the root places, derived authorities in creation order; `lf` is a
root place, `pt n` a part of place `n`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
  Ern.ControlFlow.B4

/-- Caller state of the paper witness of the framing (CF-T47, B4.5): `o` (3) covers leaves 1 and
2 and is held by the single-leaf place 3; `p` (4) is a `Modify` derivative of `o` on leaf 1; `q`
(5) and `q'` (6) cover place 3; `q'` is stored in place 4; `t` (7) is a `Modify` derivative on
place 4. -/
def q7o : List Op := [.enter [] [lf, pt 0, pt 0, lf, lf], .derive 0 [1, 2] .modify, .store 3 3,
  .derive 3 [1] .modify, .derive 1 [3] .modify, .derive 5 [3] .modify, .store 6 4,
  .derive 2 [4] .modify]

/-- **The paper witness is rejected at entry** (S1 §43, §72.3): the preparation is accepted; the
entry yielding `p`, `q`, `t` is the first step that is not `ok` and is rejected; without `t` the
entry is accepted. -/
theorem framing_witness_rejected_at_entry :
    obs q7o = .accepted 8 ∧ obs (q7o ++ [.enter [4, 5, 7] []]) = .stopped 8 .reject ∧
    obs (q7o ++ [.enter [4, 5] []]) = .accepted 9 := by
  decide +kernel

/-- Variant with a two-leaf owner (CF-T47, B4.5): place 1 (leaves 2, 3) owns the unit 5 (leaves 6,
7), whose root `o` (3) it holds; `p` (4) is a `Modify` derivative of `o` on leaf 6; `q` (5) covers
leaves 2 and 3; `q'` (6) covers leaf 2 only and is stored in place 4; `t` (7) covers place 4; the
last step is the entry yielding `p`, `q`, `t`. -/
def q7c : List Op := [.enter [] [lf, lf, pt 1, pt 1, lf], .write 0 [0], .alloc 0 1 [lf, pt 5, pt 5],
  .derive 3 [6] .modify, .derive 1 [2, 3] .modify, .derive 5 [2] .modify, .store 6 4,
  .derive 2 [4] .modify, .enter [4, 5, 7] []]

/-- **The origin of a live `Modify` parameter becomes exercisable during the invocation** (S1 §43,
§62, §72.3): the entry is accepted; the write of leaf 7 through `o` is rejected before the release
of `q'` and accepted after it; the write of leaf 6 through `o` is rejected; through `p` it is
accepted; the exit is accepted. -/
theorem origin_exercisable_during_the_invocation :
    obs q7c = .accepted 9 ∧ obs (q7c ++ [.write 3 [7]]) = .stopped 9 .reject ∧
    obs (q7c ++ [.release 6, .write 3 [7]]) = .accepted 11 ∧
    obs (q7c ++ [.release 6, .write 3 [6]]) = .stopped 10 .reject ∧
    obs (q7c ++ [.release 6, .write 4 [6]]) = .accepted 11 ∧
    obs (q7c ++ [.release 6, .write 3 [7], .exit]) = .accepted 12 := by
  decide +kernel

/-- **An authority is not yielded together with a `Modify` derivative of it** (S1 §43, §72.3):
held by the new frame, the origin is exercisable whatever its effective mode. An `Observe`
derivative is not concerned. -/
theorem origin_and_modify_derivative_not_yielded_together :
    obs [.enter [] [lf], .derive 0 [0] .modify, .derive 1 [0] .modify] = .accepted 3 ∧
    obs [.enter [] [lf], .derive 0 [0] .modify, .derive 1 [0] .modify, .enter [1, 2] []] =
      .stopped 3 .reject ∧
    obs [.enter [] [lf], .derive 0 [0] .modify, .derive 1 [0] .modify, .enter [2] []] =
      .accepted 4 ∧
    obs [.enter [] [lf], .derive 0 [0] .modify, .derive 1 [0] .observe, .enter [1, 2] []] =
      .accepted 4 := by
  decide +kernel

/-- An invocation passing place 0 by value and returning into place 1: `p` (2) and `r` (3) are
yielded, the callee installs its parameter place 2 by a transfer and prepares its result in place
3. -/
def call : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .modify,
  .derive 1 [1] .modify, .enter [2, 3] [lf, lf], .transfer 0 2, .read 4 [2], .write 5 [3]]

/-- **A value parameter is installed by a transfer after the entry, the result by a transfer
before the exit** (S1 §45, §63, §72, §73): the source is `Moved` and is not read, and can be
initialized again. The kernel also accepts an exit that transfers no result. -/
theorem value_parameter_and_result_by_transfer :
    obs (call ++ [.transfer 3 1, .exit, .read 1 [1]]) = .accepted 11 ∧
    obs (call ++ [.transfer 3 1, .exit]) = .accepted 10 ∧
    obs (call ++ [.transfer 3 1, .exit, .read 0 [0]]) = .stopped 10 .reject ∧
    obs (call ++ [.transfer 3 1, .exit, .write 0 [0], .read 0 [0]]) = .accepted 12 ∧
    obs (call ++ [.exit]) = .accepted 9 := by
  decide +kernel

/-- **The same entry is accepted whatever the locals of the callee** (S1 §72): an instance, not a
general statement (see `EntryLocalSchemaIndependence`). -/
theorem entry_accepted_for_several_local_shapes :
    obs (call.take 4 ++ [.enter [2, 3] []]) = .accepted 5 ∧
    obs (call.take 4 ++ [.enter [2, 3] [lf, pt 2, pt 2, lf, lf]]) = .accepted 5 := by
  decide +kernel

/-- **While the result authority lives, the callee still reaches the transferred result** (S1
§67, §69): it can overwrite it and end its use; once the authority is released (S1 §62) it cannot;
the exit is accepted. -/
theorem result_authority_reaches_the_transferred_result :
    obs (call ++ [.transfer 3 1, .write 3 [1]]) = .accepted 10 ∧
    obs (call ++ [.transfer 3 1, .endUse 1]) = .accepted 10 ∧
    obs (call ++ [.transfer 3 1, .release 3]) = .accepted 10 ∧
    obs (call ++ [.transfer 3 1, .release 3, .write 3 [1]]) = .stopped 10 .reject ∧
    obs (call ++ [.transfer 3 1, .release 3, .endUse 1]) = .stopped 10 .reject ∧
    obs (call ++ [.transfer 3 1, .release 3, .exit, .read 1 [1]]) = .accepted 12 := by
  decide +kernel

/-- A result holding an `Observe` authority `b` (5) on the caller place 0, derived from the
parameter 2 and stored in the callee place 2, then transferred to the caller place 1. -/
def dep : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe,
  .derive 1 [1] .modify, .enter [2, 3] [lf], .derive 2 [0] .observe, .store 5 2, .transfer 2 1,
  .exit]

/-- The run of the result depending on a local of the callee, before its transfer. -/
def depLocal : List Op := [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [lf, lf], .write 2 [1],
  .derive 2 [1] .observe, .store 4 2]

/-- **A result depending on a resource of the caller survives the exit** (S1 §45, §63, §73): the
place stays protected while `b` lives, and the caller releases `b` through its own authority over
the result place. A result depending on a local of the callee is rejected at its transfer (S1
§63.6, §63.7). -/
theorem result_depending_on_the_caller :
    obs dep = .accepted 9 ∧ obs (dep ++ [.write 0 [0]]) = .stopped 9 .reject ∧
    obs (dep ++ [.read 5 [0]]) = .accepted 10 ∧ obs (dep ++ [.release 5, .write 0 [0]]) = .accepted 11 ∧
    obs depLocal = .accepted 6 ∧ obs (depLocal ++ [.transfer 2 0]) = .stopped 6 .reject := by
  decide +kernel

/-- The receiver run: place 1 receives, through the parameter 3, an authority 4 on place 0. -/
def recv : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .derive 1 [1] .modify,
  .enter [2, 3] [], .derive 2 [0] .observe, .store 4 1, .exit]

/-- The receiver of an older frame than the source, before the store. -/
def recvOld : List Op := [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [lf], .write 2 [1],
  .derive 1 [0] .modify, .derive 2 [1] .observe, .enter [3, 4] [], .derive 4 [1] .observe]

/-- **A receiver acquires a dependency** (S1 §65): the callee stores in the receiver (place 1) an
authority on place 0; after the exit the write of the source is rejected, and accepted after the
caller releases the authority through its own authority over the receiver. A receiver of an older
frame than the source is rejected at the store (S1 §65.4). -/
theorem receiver_acquires_a_dependency :
    obs recv = .accepted 8 ∧ obs (recv ++ [.write 0 [0]]) = .stopped 8 .reject ∧
    obs (recv ++ [.release 4, .write 0 [0]]) = .accepted 10 ∧
    obs recvOld = .accepted 8 ∧ obs (recvOld ++ [.store 5 0]) = .stopped 8 .reject := by
  decide +kernel

/-- `o` (3) is stored in place 1; the parameter 4 derives from `o`; the result holds `b` (7),
derived from the parameter. -/
def anch : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 3 1,
  .derive 3 [0] .observe, .derive 2 [2] .modify, .enter [4, 5] [lf], .derive 4 [0] .observe,
  .store 7 3, .transfer 3 2, .exit]

/-- **Reanchoring stops at the first surviving origin, even held by a place** (S1 §73.4): after
the exit `o` cannot be released while `b` lives. -/
theorem reanchoring_stops_at_the_place_held_origin :
    obs anch = .accepted 11 ∧ obs (anch ++ [.release 3]) = .stopped 11 .reject ∧
    obs (anch ++ [.release 7, .release 3, .write 0 [0]]) = .accepted 14 := by
  decide +kernel

/-- The nested run where a parameter is yielded as such, up to the inner exit. -/
def nestYield : List Op := [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [], .enter [1] [], .exit]

/-- **Nested invocations** (S1 §45): a fresh derivative at each level leaves each caller its
right; a parameter yielded as such is not returned: its use after the inner exit is the first
step that is not `ok`. -/
theorem nested_invocations :
    obs [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [], .derive 1 [0] .modify, .enter [2] [],
      .write 2 [0], .exit, .write 1 [0], .exit, .write 0 [0]] = .accepted 10 ∧
    obs nestYield = .accepted 5 ∧ obs (nestYield ++ [.write 1 [0]]) = .stopped 5 .reject ∧
    obs (nestYield ++ [.exit, .write 0 [0]]) = .accepted 7 := by
  decide +kernel

/-- One leaf written and an `Observe` derivative 1 of its root (the reservation). -/
def resv1 : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe]

/-- **An `Observe` derivative held from the designation of an argument to the invocation** (S1
§43, §60, §62): it admits an intervening reader, including before a consuming transfer, and
rejects an intervening `Modify` derivation, write or end of use of the designated place. An
`Observe` derivation under an immediate `Modify` one is rejected. -/
theorem observe_derivative_held_until_the_invocation :
    obs [.enter [] [lf], .write 0 [0], .derive 0 [0] .observe, .derive 0 [0] .observe, .enter [2] [],
      .read 2 [0], .exit, .release 1, .derive 0 [0] .modify, .enter [3] [], .write 3 [0], .exit,
      .write 0 [0]] = .accepted 13 ∧
    obs [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .derive 0 [0] .observe,
      .enter [3] [], .read 3 [0], .exit, .release 2, .derive 0 [0] .modify, .enter [4] [lf],
      .transfer 0 2, .exit] = .accepted 12 ∧
    obs resv1 = .accepted 3 ∧
    obs (resv1 ++ [.derive 0 [0] .modify]) = .stopped 3 .reject ∧
    obs (resv1 ++ [.write 0 [0]]) = .stopped 3 .reject ∧
    obs (resv1 ++ [.endUse 0]) = .stopped 3 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify] = .accepted 3 ∧
    obs [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify, .derive 0 [0] .observe] =
      .stopped 3 .reject := by
  decide +kernel

/-- An `Observe` derivative (2) is held on place 0 while a later argument is evaluated; that
argument is an invocation whose result, transferred to place 1, holds an `Observe` authority (6)
on place 0. -/
def kept : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe,
  .derive 0 [0] .observe, .derive 1 [1] .modify, .enter [3, 4] [lf], .derive 3 [0] .observe,
  .store 6 2, .transfer 2 1, .exit, .release 2]

/-- **Holding an `Observe` derivative does not secure a later `Modify` derivation** (S1 §43, §60):
the derivative is released, yet the `Modify` derivation is rejected while the authority left by
the later argument lives, and accepted once that authority is released. -/
theorem later_argument_keeps_an_observe_derivative :
    obs kept = .accepted 11 ∧ obs (kept ++ [.derive 0 [0] .modify]) = .stopped 11 .reject ∧
    obs (kept ++ [.release 6, .derive 0 [0] .modify]) = .accepted 13 := by
  decide +kernel

/-- **The kernel does not reserve the result destination** (S1 §63.3, §67, §69): a write of the
destination before the result transfer makes that transfer rejected, the destination being `Init`;
a write followed by an end of use leaves the whole sequence accepted. -/
theorem result_destination_not_reserved_by_the_kernel :
    obs (call ++ [.write 3 [1]]) = .accepted 9 ∧
    obs (call ++ [.write 3 [1], .transfer 3 1]) = .stopped 9 .reject ∧
    obs (call ++ [.write 3 [1], .endUse 1, .transfer 3 1, .exit, .read 1 [1]]) = .accepted 13 := by
  decide +kernel

/-- The receiver (place 1) is reached by the caller through an authority (3) stored in place 2;
the parameter 5 derives from it; the callee stores in the receiver an authority (6) on place 0. -/
def held : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .derive 1 [1] .modify, .store 3 2,
  .derive 0 [0] .observe, .derive 3 [1] .modify, .enter [4, 5] [], .derive 4 [0] .observe,
  .store 6 1, .exit]

/-- **After the exit, the stored authority is released through the place-held source of the
parameter** (S1 §43, §62): the release goes through authority 3 and the caller's right over its
holder; it is rejected while an `Observe` derivative leaves no `Modify` right over that holder,
the root of the receiver being no substitute. -/
theorem release_through_a_place_held_source :
    obs held = .accepted 10 ∧ obs (held ++ [.release 6, .write 0 [0]]) = .accepted 12 ∧
    obs (held ++ [.derive 2 [2] .observe]) = .accepted 11 ∧
    obs (held ++ [.derive 2 [2] .observe, .release 6]) = .stopped 11 .reject ∧
    obs (held ++ [.derive 2 [2] .observe, .release 7, .release 6]) = .accepted 13 := by
  decide +kernel

/-- `anch` without its exit. -/
def anchP : List Op := anch.take 10

/-- Current origin of an authority after a run (S1 §42). -/
def originAfter (os : List Op) (a : Nat) : Option (Option Nat) :=
  ((lrun kB (LState.init []) os).bind (fun L => L.kern.A[a]?)).map (·.origin)

/-- **The origin of the surviving authority after the exit** (S1 §73.4): the parameter before the
exit, the place-held origin `o` after it, not the root. -/
theorem origin_after_exit_is_the_place_held_origin :
    obs anchP = .accepted 10 ∧ obs anch = .accepted 11 ∧
    originAfter anchP 7 = some (some 4) ∧ originAfter anch 7 = some (some 3) := by
  decide +kernel

end Ern.ControlFlow.B4.W
