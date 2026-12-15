import Ern.ControlFlow.B3.Render
import Ern.ControlFlow.UnitCloseWitnesses

/-!
# B3 — the designated plans of the discriminating programs and their kernel verdicts

Witnesses of block B3 of the control flow design text, sections B3.5 and B3.10. The design text is
not normative; the frozen specifications prevail.

Each base plan is written over structural roles whose labels are the identities the kernel gives
along the run, so that the designated plan reads like the trace; the labels do not order anything
(B3.2.1, B3.5.6). Each statement separates the **derivation** (the plan computed by `designate`,
rendered through the creation binding of `renderPath`) from the **verdict** of the frozen kernel
runner on that plan (S1 §47, §58).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.Annex

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14 Ern.ControlFlow.B3

deriving instance DecidableEq for Op

/-- The corpus operation of a kernel operation. -/
def toOp : KernelOp → Op
  | .derive s r m => .derive s r m
  | .split s rs => .split s rs
  | .release a => .release a
  | .transfer s d => .transfer s d
  | .depend q x => .depend q x
  | .enter ps ls => .enter ps ls
  | .exit => .exit
  | .read a ls => .read a ls
  | .write a ls => .write a ls
  | .writeShared a ls => .writeShared a ls
  | .pin p => .pin p
  | .unpin o => .unpin o
  | .endUse p => .endUse p
  | .free p a => .free p a
  | .alloc pr ow ls => .alloc pr ow ls
  | .store a p => .store a p

/-- Every step of the run is `ok` (S1 §47, §58). -/
def ok (os : List Op) : Bool := (lrun kB (LState.init []) os).isSome

/-- A root local or unit root `p` with its root authority role `r` (S1 §40, §72). -/
def rl (p r : Nat) : PElem := ⟨p, none, some r⟩

/-- A part `p` of the place `q` (S1 §40). -/
def pp (p q : Nat) : PElem := ⟨p, some q, none⟩

/-- The authority roles created by `derive` in a list of operations. -/
def derived (ops : List POp) : List Nat :=
  ops.flatMap fun o => match o with
    | .derive r .. => [r]
    | _ => []

/-- The contract of the annex fragment (B3.5.1): every derived role is an ordinary alias, frame
held or stored under a passive residual permission (`FrameAlias`, `StoredAliasResidual`). -/
def aliases (ops : List POp) : Contract := ⟨derived ops, derived ops, []⟩

/-- The kernel operations of the designated plan of a straight-line base plan under policy `pol`. -/
def designatedP (pol : SuspPolicy) (ops : List POp) : Except FErr (List Op) :=
  (designateP pol (Graph.ofLine ops) (aliases ops)).map fun H => (renderPath H H.length []).map toOp

/-- The kernel operations of the designated plan of a straight-line base plan (B3.5). -/
def designated (ops : List POp) : Except FErr (List Op) := designatedP .cond ops

/-! ## Base plans -/

/-- `enter [] [lf, lf]; write 0 [0]`: the provider 0 initialized, the owner slot 1. -/
def f2 : List POp := [.enter [rl 0 0, rl 1 1], .write 0 [0]]

/-- The frame `f2` and a unit 2 with the parts 3 and 4. -/
def b2 : List POp := f2 ++ [.alloc 0 1 [rl 2 2, pp 3 2, pp 4 2]]

/-- The frame `f2` and a unit 2 with the parts 3, 4 and 5. -/
def b3 : List POp := f2 ++ [.alloc 0 1 [rl 2 2, pp 3 2, pp 4 2, pp 5 2]]

/-- The kernel prefix of `b2`. -/
def k2 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2]]

/-- The kernel prefix of `b3`. -/
def k3 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2, pt 2]]

/-- The source of `cy` (B2-T39) as a base plan: the part 3 holds `Modify` over the part 4 through
the root route, the frame holds the handle 4, the part 4 holds `Observe` over the part 3 through the
handle. -/
def cyP : List POp := b2 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
  .derive 5 2 [3] .observe, .store 5 4 (.via 4)]

/-- The kernel prefix of `cyP`. -/
def cyK : List Op := k2 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify,
  .derive 2 [3] .observe, .store 5 4]

/-! ## The nineteen programs of the annex (B3.10.2, B3.10.3) -/

/-- **`sel`**: the stored pointer 3 is released after its storage, before the direct write by its
origin (S1 §43, §62, §67). -/
theorem sel_designated :
    designated (b3 ++ [.derive 3 2 [5] .modify, .store 3 3 .root, .write 2 [5], .free 2 7]) =
      .ok (k3 ++ [.derive 2 [5] .modify, .store 3 3, .release 3, .write 2 [5], .free 2 7]) ∧
    ok (k3 ++ [.derive 2 [5] .modify, .store 3 3, .release 3, .write 2 [5], .free 2 7]) = true := by
  decide +kernel

/-- **`ordO`**: a stored `Observe` pointer is released before `free` (S1 §62, §70.3; B3.5.5,
item 3). -/
theorem ordO_designated :
    designated (b2 ++ [.derive 3 2 [4] .observe, .store 3 3 .root, .free 2 7]) =
      .ok (k2 ++ [.derive 2 [4] .observe, .store 3 3, .release 3, .free 2 7]) ∧
    ok (k2 ++ [.derive 2 [4] .observe, .store 3 3, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **`ordM`**: a stored `Modify` pointer is released before `free` (S1 §62, §70.3). -/
theorem ordM_designated :
    designated (b2 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .free 2 7]) =
      .ok (k2 ++ [.derive 2 [4] .modify, .store 3 3, .release 3, .free 2 7]) ∧
    ok (k2 ++ [.derive 2 [4] .modify, .store 3 3, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **`aliM`**: an unused frame alias ends right after its creation (B3.5.5, item 1). -/
theorem aliM_designated :
    designated (b2 ++ [.derive 3 2 [4] .modify, .free 2 7]) =
      .ok (k2 ++ [.derive 2 [4] .modify, .release 3, .free 2 7]) ∧
    ok (k2 ++ [.derive 2 [4] .modify, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **The source of `cy`** without written end: the three ends in one cohort, the back-pointer 5
first, then the handle 4, then the pointer 3 (B3.5.6). -/
theorem cy_source_designated :
    designated (cyP ++ [.free 2 7]) =
      .ok (cyK ++ [.release 5, .release 4, .release 3, .free 2 7]) ∧
    ok (cyK ++ [.release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **The source of `cy`, then a derivation through the pointer 3**: the handle and the
back-pointer end before the derivation, which needs the pointer 3 alone (S1 §60, §62). -/
theorem cy_source_then_derive_designated :
    designated (cyP ++ [.derive 6 3 [4] .observe, .free 2 7]) =
      .ok (cyK ++ [.release 5, .release 4, .derive 3 [4] .observe, .release 6, .release 3,
        .free 2 7]) ∧
    ok (cyK ++ [.release 5, .release 4, .derive 3 [4] .observe, .release 6, .release 3,
        .free 2 7]) = true := by
  decide +kernel

/-- **`V1`**: the handle 4 stored in the part 5 through the root (B3.10.2). -/
theorem V1_designated :
    designated (b3 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
        .store 4 5 .root, .derive 5 2 [3] .observe, .store 5 4 (.via 4), .free 2 7]) =
      .ok (k3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify, .store 4 5,
        .derive 2 [3] .observe, .store 5 4, .release 5, .release 4, .release 3, .free 2 7]) ∧
    ok (k3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify, .store 4 5,
        .derive 2 [3] .observe, .store 5 4, .release 5, .release 4, .release 3, .free 2 7]) =
      true := by
  decide +kernel

/-- **`V2`**: the mirror image of `V1` (B3.10.2). -/
theorem V2_designated :
    designated (b3 ++ [.derive 3 2 [5] .modify, .store 3 3 .root, .derive 4 3 [5] .modify,
        .store 4 4 .root, .derive 5 2 [3] .observe, .store 5 5 (.via 4), .free 2 7]) =
      .ok (k3 ++ [.derive 2 [5] .modify, .store 3 3, .derive 3 [5] .modify, .store 4 4,
        .derive 2 [3] .observe, .store 5 5, .release 5, .release 4, .release 3, .free 2 7]) ∧
    ok (k3 ++ [.derive 2 [5] .modify, .store 3 3, .derive 3 [5] .modify, .store 4 4,
        .derive 2 [3] .observe, .store 5 5, .release 5, .release 4, .release 3, .free 2 7]) =
      true := by
  decide +kernel

/-- **`k5`**: two parts holding `Modify` over each other through the handle 5 and the alias 4:
the precedence of the cohort is a cycle, a formation error (B3.5.6). -/
theorem k5_designated :
    designated (b2 ++ [.derive 3 2 [3] .modify, .derive 4 2 [4] .modify, .derive 5 3 [3] .modify,
        .store 3 4 (.via 4), .store 4 3 (.via 5), .free 2 7]) =
      .error (.cyclicCohort [.a 3, .a 4, .a 5]) := by
  decide +kernel

/-- **`fcP`**: the frame cycle of the B2 delivery, released newest first before `exit`
(B3.5.5, item 3; S1 §73). -/
theorem fcP_designated :
    designated [.enter [rl 0 0, rl 1 1], .derive 2 1 [1] .modify, .store 2 0 .root,
        .derive 3 2 [1] .modify, .derive 4 0 [0] .observe, .store 4 1 (.via 3), .exit] =
      .ok [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0, .derive 2 [1] .modify,
        .derive 0 [0] .observe, .store 4 1, .release 4, .release 3, .release 2, .exit] ∧
    ok [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0, .derive 2 [1] .modify,
        .derive 0 [0] .observe, .store 4 1, .release 4, .release 3, .release 2, .exit] = true := by
  decide +kernel

/-- **A read through the back-pointer** keeps its route, the handle 4, and the origin 3 until
after the read (B3.5.3, B3.10.3). -/
theorem read_back_designated :
    designated (cyP ++ [.read 5 [3], .free 2 7]) =
      .ok (cyK ++ [.read 5 [3], .release 5, .release 4, .release 3, .free 2 7]) ∧
    ok (cyK ++ [.read 5 [3], .release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **A written release of the handle, then a read through the back-pointer**: the handle is
required after its end, a formation error (B3.5.4). -/
theorem written_release_then_read_designated :
    designated (cyP ++ [.release 4, .read 5 [3], .free 2 7]) =
      .error (.usedAfterEnd [.a 4]) := by
  decide +kernel

/-- **A written release of the handle, no later use**: the back-pointer ends before it, its
origin 3 after it (B3.5.5, item 3). -/
theorem written_release_designated :
    designated (cyP ++ [.release 4, .free 2 7]) =
      .ok (cyK ++ [.release 5, .release 4, .release 3, .free 2 7]) ∧
    ok (cyK ++ [.release 5, .release 4, .release 3, .free 2 7]) = true := by
  decide +kernel

/-- The source of `cy` in a frame with a third local 2: unit 3, parts 4 and 5, handle 5. -/
def xferP : List POp := [.enter [rl 0 0, rl 1 1, rl 2 2], .write 0 [0],
  .alloc 0 1 [rl 3 3, pp 4 3, pp 5 3], .derive 4 3 [5] .modify, .store 4 4 .root,
  .derive 5 4 [5] .modify, .derive 6 3 [4] .observe, .store 6 5 (.via 5)]

/-- The kernel operations of `xferP`. -/
def xferK : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 3, pt 3],
  .derive 3 [5] .modify, .store 4 4, .derive 4 [5] .modify, .derive 3 [4] .observe, .store 6 5]

/-- **A transfer out of the unit**: the stored authority 6 follows the value to the local 2 and
takes its root route (S1 §63; B3.2.3); the three ends follow the transfer, newest first. The
source witness of the transfer is the handle 5. -/
theorem transfer_out_designated :
    designated (xferP ++ [.transfer 5 2 (.via 5) .root, .free 3 7]) =
      .ok (xferK ++ [.transfer 5 2, .release 6, .release 5, .release 4, .free 3 7]) ∧
    ok (xferK ++ [.transfer 5 2, .release 6, .release 5, .release 4, .free 3 7]) = true := by
  decide +kernel

/-- **The source witness of the transfer does not change the plan**: through the root of the
unit, the same plan is designated. -/
theorem transfer_out_root_witness :
    designated (xferP ++ [.transfer 5 2 .root .root, .free 3 7]) =
      .ok (xferK ++ [.transfer 5 2, .release 6, .release 5, .release 4, .free 3 7]) := by
  decide +kernel

/-- **`fk5`**: a cycle between frame locals: the precedence of the cohort is a cycle
(B3.5.6). -/
theorem fk5_designated :
    designated [.enter [rl 0 0, rl 1 1], .derive 2 0 [0] .modify, .derive 3 1 [1] .modify,
        .derive 4 2 [0] .modify, .store 2 1 (.via 3), .store 3 0 (.via 4), .exit] =
      .error (.cyclicCohort [.a 2, .a 3, .a 4]) := by
  decide +kernel

/-- C2 with an alias of mode `m` of the holder 4. -/
def c2 (m : AMode) : List POp := b2 ++ [.derive 3 2 [3] .observe, .store 3 4 .root,
  .derive 4 2 [4] m, .derive 5 3 [3] .observe, .derive 6 4 [4] .observe, .free 2 7]

/-- The kernel operations of `c2` up to the last use of the stored pointer. -/
def c2K (m : Mode) : List Op := k2 ++ [.derive 2 [3] .observe, .store 3 4, .derive 2 [4] m,
  .derive 3 [3] .observe, .release 5]

/-- **An alias of the holder outlives the pointer (C2)**: the alias 4 suspends the root route of
the pointer 3 while 3 is still required, so 3 ends after 4 (B3.5.3, suspended route). -/
theorem c2_designated :
    designated (c2 .observe) =
      .ok (c2K .observe ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3,
        .free 2 7]) ∧
    ok (c2K .observe ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3,
        .free 2 7]) = true := by
  decide +kernel

/-- **The handle stored later, then read (C4)**: the route of the back-pointer is resolved through
the current entry of the handle 4 (B3.2.3). -/
theorem c4_read_designated :
    designated (b3 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
        .derive 5 2 [3] .observe, .store 5 4 (.via 4), .store 4 5 .root, .read 5 [3],
        .free 2 7]) =
      .ok (k3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify,
        .derive 2 [3] .observe, .store 5 4, .store 4 5, .read 5 [3], .release 5, .release 4,
        .release 3, .free 2 7]) ∧
    ok (k3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify,
        .derive 2 [3] .observe, .store 5 4, .store 4 5, .read 5 [3], .release 5, .release 4,
        .release 3, .free 2 7]) = true := by
  decide +kernel

/-- **The handle stored later (C4)**: the back-pointer ends before the storage of the handle. -/
theorem c4_designated :
    designated (b3 ++ [.derive 3 2 [4] .modify, .store 3 3 .root, .derive 4 3 [4] .modify,
        .derive 5 2 [3] .observe, .store 5 4 (.via 4), .store 4 5 .root, .free 2 7]) =
      .ok (k3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify,
        .derive 2 [3] .observe, .store 5 4, .release 5, .store 4 5, .release 4, .release 3,
        .free 2 7]) ∧
    ok (k3 ++ [.derive 2 [4] .modify, .store 3 3, .derive 3 [4] .modify,
        .derive 2 [3] .observe, .store 5 4, .release 5, .store 4 5, .release 4, .release 3,
        .free 2 7]) = true := by
  decide +kernel

/-- The twin of C2: the alias of the holder is created after the last use of the pointer. -/
def c2twin : List POp := b2 ++ [.derive 3 2 [3] .observe, .store 3 4 .root,
  .derive 4 2 [4] .observe, .store 4 3 .root, .free 2 7]

/-- **The twin of C2**: the pointer 3 is no longer required when the alias 4 is created; it ends
before (B3.5.3, the still-required premise). -/
theorem c2twin_designated :
    designated c2twin =
      .ok (k2 ++ [.derive 2 [3] .observe, .store 3 4, .release 3, .derive 2 [4] .observe,
        .store 4 3, .release 4, .free 2 7]) ∧
    ok (k2 ++ [.derive 2 [3] .observe, .store 3 4, .release 3, .derive 2 [4] .observe,
        .store 4 3, .release 4, .free 2 7]) = true := by
  decide +kernel

/-! ## The two contrasts of the annex -/

/-- **Without the suspended route**, the pointer 3 of C2 ends right after the back-pointer 5. With
an observing alias the kernel rejects that release; with a modifying alias it accepts it, but the
root has no `Modify` over the holder 4 there, the alias 4 has it: the release is legal through
another route than the recorded one (S1 §43, §62.2). -/
theorem c2_without_suspended_route :
    designatedP .none (c2 .observe) =
      .ok (c2K .observe ++ [.release 3, .derive 4 [4] .observe, .release 6, .release 4,
        .free 2 7]) ∧
    ok (c2K .observe ++ [.release 3]) = false ∧
    designatedP .none (c2 .modify) =
      .ok (c2K .modify ++ [.release 3, .derive 4 [4] .observe, .release 6, .release 4,
        .free 2 7]) ∧
    ok (c2K .modify ++ [.release 3]) = true ∧
    ok (c2K .modify ++ [.write 2 [4]]) = false ∧ ok (c2K .modify ++ [.write 4 [4]]) = true := by
  decide +kernel

/-- **The suspended route without its still-required premise** retains the pointer 3 of the twin
of C2 until the end of the alias 4: the designated plan would no longer be the annex one. -/
theorem c2twin_without_premise :
    designatedP .noReq c2twin =
      .ok (k2 ++ [.derive 2 [3] .observe, .store 3 4, .derive 2 [4] .observe, .store 4 3,
        .release 4, .release 3, .free 2 7]) ∧
    designated c2twin ≠
      .ok (k2 ++ [.derive 2 [3] .observe, .store 3 4, .derive 2 [4] .observe, .store 4 3,
        .release 4, .release 3, .free 2 7]) := by
  decide +kernel

end Ern.ControlFlow.B3.Annex
