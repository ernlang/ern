import Ern.ControlFlow.B5.EdgeWitnesses
import Ern.ControlFlow.B4.EntryWitnesses
import Ern.ControlFlow.B5.AggregateWitnesses

/-!
# B5 — witnesses of ends, units and delivery (B5.3.3, B5.6.1, B5.6.2, B5.6.4, B5.6.5)

Kernel sequences from `S3.init []` under the contract `kB`; a verdict bears on a sequence, not on
an ERN program.

* A dependency (`O5`) on a source leaves it writable and forbids its end; a stored authority
  (`O8`) over it forbids the write.
* An arena reset with a surviving value depending on an issued block is refused; copying an
  autonomous diagnostic out and ending the block admits it.
* The preparation of an action skipped under `Ordinary` keeps its capture and its duty: they still
  ask for a disposition.
* Units: an `O13` effective on a unit never initialized; an active duty on a part blocks it;
  partial (`O12` of a part) and joint ends; a distant `O5`; no contact after the effective death.
* Each dynamic pin asks for its own `O16`.
* No `O4` into the destination `D` in any cut prefix of the delivered-error edge.

Not represented: sizes (the kernel has no zero-size unit; the empty footprint is the represented
reading); `EndAdmissible` beyond the dynamic pin obligation (S1 §74, §75); `ScopeClosed`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs)

/-! ## Dependency against stored authority (B5.6.5) -/

/-- **A value that only depends (`O5`) on the source leaves it writable and forbids its end; a
value that stores (`O8`) an authority over the source forbids the write** (B5.6.5; S1 §64, §65,
§67, §69). -/
theorem dependent_value_leaves_the_source_writable_stored_authority_does_not :
    obs (pre ++ [.write 2 [2], .depend 2 0, .write 0 [0]]) = .accepted 6 ∧
    obs (pre ++ [.write 2 [2], .depend 2 0, .endUse 0]) = .stopped 5 .reject ∧
    obs (pre ++ [.write 2 [2], .depend 2 0, .endUse 2, .endUse 0]) = .accepted 7 ∧
    obs (pre ++ [.derive 0 [0] .observe, .store 4 2, .write 0 [0]]) = .stopped 5 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .store 4 2, .endUse 2, .write 0 [0]]) = .accepted 7 := by
  decide +kernel

/-! ## Arena reset (B5.6.5) -/

/-- An arena of one leaf with one issued block (authority `5`, held by the place `2`). -/
def blk : List Op := Ern.ControlFlow.B4.W.twoIssues.take 6

/-- **The reset needs the end of the block and of its dependents** (B5.6.5; S1 §77, §78): the
reset is rejected while the block lives, accepted after the end of its place. A value depending on
the block forbids both the end of that place and the reset, until it ends itself. -/
theorem reset_needs_the_end_of_the_block_and_of_its_dependents :
    obs (blk ++ [.reset 0]) = .stopped 6 .reject ∧
    obs (blk ++ [.endUse 2, .reset 0]) = .accepted 8 ∧
    obs (blk ++ [.write 3 [3], .depend 3 5, .endUse 2]) = .stopped 8 .reject ∧
    obs (blk ++ [.write 3 [3], .depend 3 5, .reset 0]) = .stopped 8 .reject ∧
    obs (blk ++ [.write 3 [3], .depend 3 5, .endUse 3, .endUse 2, .reset 0]) = .accepted 11 := by
  decide +kernel

/-- **A surviving dependent error against an autonomous diagnostic copied out** (B5.6.5): an error
value `3` depending on the issued block keeps the block, and the reset, refused; a diagnostic
written into `3` without dependency lets the block end and the reset be accepted. -/
theorem surviving_dependent_error_against_autonomous_copy :
    obs (blk ++ [.write 3 [3], .depend 3 5, .endUse 2, .reset 0]) = .stopped 8 .reject ∧
    obs (blk ++ [.write 3 [3], .endUse 2, .reset 0]) = .accepted 9 := by
  decide +kernel

/-! ## A skipped action and its preparation (B5.6.1, B5.6.2) -/

/-- **The preparation of a skipped action still asks for a disposition** (B5.6.1, B5.6.2): the
preparation captured the local `0` in `2` by a dependency, and the duty of `3` by a dynamic pin
obligation; the body of the action is skipped under `Ordinary`. The capture still forbids the end
of `0` until it ends; the duty still blocks the `O7` of its frame until its `O16`. -/
theorem skipped_action_keeps_its_preparation :
    obs (pre ++ [.write 2 [2], .depend 2 0, .endUse 0]) = .stopped 5 .reject ∧
    obs (pre ++ [.write 2 [2], .depend 2 0, .endUse 2, .endUse 0]) = .accepted 7 ∧
    obs (dutyTop ++ [.pin 3, .exit]) = .stopped 5 .reject ∧
    obs (dutyTop ++ [.pin 3, .unpin 0, .exit]) = .accepted 7 := by
  decide +kernel

/-! ## Units (B5.6.4, B5.6.5) -/

/-- A frame of three locals and a unit owned by the local `1`: root `3`, parts `4` and `5`. -/
def uu : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 3, pt 3]]

/-- **Ends of a unit** (B5.6.4; S1 §64, §69, §70, §74, §75): the `O13` of a unit never
initialized is effective; joint `O13`, or `O12` of a part then `O13`; an active duty on a part
blocks the `O13` until its `O16`; a distant dependency (`O5`) on the unit blocks it until the
dependent ends; after the effective death, no access to the unit is accepted, while an unrelated
access is. An active authority over the empty footprint (`O1` over no leaf) does not block the
end of use of its local. -/
theorem unit_ends :
    obs (uu ++ [.free 3 7]) = .accepted 4 ∧
    obs (uu ++ [.write 3 [4], .free 3 7]) = .accepted 5 ∧
    obs (uu ++ [.write 3 [4], .endUse 4, .free 3 7]) = .accepted 6 ∧
    obs (uu ++ [.write 3 [4], .pin 4, .free 3 7]) = .stopped 5 .reject ∧
    obs (uu ++ [.write 3 [4], .pin 4, .unpin 0, .free 3 7]) = .accepted 7 ∧
    obs (uu ++ [.write 3 [4], .write 2 [2], .depend 2 3, .free 3 7]) = .stopped 6 .reject ∧
    obs (uu ++ [.write 3 [4], .write 2 [2], .depend 2 3, .endUse 2, .free 3 7]) = .accepted 8 ∧
    obs (uu ++ [.write 3 [4], .free 3 7, .read 3 [4]]) = .stopped 5 .reject ∧
    obs (uu ++ [.write 3 [4], .free 3 7, .write 3 [4]]) = .stopped 5 .reject ∧
    obs (uu ++ [.write 3 [4], .free 3 7, .read 0 [0]]) = .accepted 6 ∧
    obs [.enter [] [lf], .derive 0 [] .observe, .endUse 0] = .accepted 3 := by
  decide +kernel

/-! ## Pins (B5.6.5) -/

/-- **Each dynamic pin asks for its own `O16`** (B5.6.5; S1 §74, §75): two pins of one local, one
withdrawn, still block the `O7`; withdrawing the same obligation twice is refused; withdrawing
both admits the `O7`. -/
theorem each_dynamic_pin_needs_its_own_unpin :
    obs [.enter [] [lf], .write 0 [0], .pin 0, .pin 0, .unpin 0, .exit] = .stopped 5 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .pin 0, .pin 0, .unpin 0, .unpin 0, .exit] =
      .stopped 5 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .pin 0, .pin 0, .unpin 0, .unpin 1, .exit] = .accepted 7 := by
  decide +kernel

/-! ## No delivery in a cut prefix (B5.3.3) -/

/-- The step is an `O4` into the destination `D` (the place `0`). -/
def intoD (x : AStep) : Bool :=
  match x.st.op with
  | .transfer _ 0 => true
  | _ => false

/-- **No delivery in a cut prefix** (B5.3.3, B5.6.2): no prefix of the delivered-error edge `e1`
that stops before its delivery contains an `O4` into `D`; the delivery is the step `17`, followed
only by the `O7`. -/
theorem no_delivery_in_a_cut_prefix :
    (List.range 18).all (fun n => !((elabEdge e1).take n).any intoD) = true ∧
    ((elabEdge e1).map intoD).drop 17 = [true, false] := by
  decide +kernel

end Ern.ControlFlow.B5.W
