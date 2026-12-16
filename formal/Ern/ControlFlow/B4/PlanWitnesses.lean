import Ern.ControlFlow.B4.PlanDisc
import Ern.ControlFlow.B4.KernelWitnesses

/-!
# B4 — elaborated plans and their kernel verdicts

Instances of block B4 (control flow design text, B4.4, B4.6) on plans computed by `elabCall` and
`elabFail`, rendered operation by operation to the corpus executor and observed from the state
after the caller's prefix `pre` (three of its four locals in frame `1`: `x = 0` and `1` are
`Init`, `2` and `3` are free destinations).

* The schematic expressions of B4.4, one site each: the verdict of the kernel on the elaborated
  plan, and on a refused plan the step that is rejected.
* The interrupted edges of B4.4 (`Flow0`): `elabFail` on an issue of the second argument.
* The discipline of the result authority (B4.6): on the elaborated plan of `f(mut x, g(x))`, the
  segment of `g` between its `O6` and its `O7` satisfies `ResultDisc`, and the rendering of its
  steps before delivery is a run of `NoUseRun` from the state after the `O6`; plans that the
  kernel accepts while `ResultDisc` fails.

Not represented: the type model (admissible copy), the issues inside a callee body, the
structured scope machine of B2 (no scope is closed in these callees).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4.PW

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 Ern.ControlFlow.B4.KW

/-! ## Rendering -/

/-- The kernel mode of a requested mode (S1 §42). -/
def toMode : KMode → Mode
  | .observe => .observe
  | .modify => .modify

/-- The executor operation of a plan operation (S1 §60–§75). -/
def toOp : KOp Nat → Op
  | .derive a r m => .derive a r (toMode m)
  | .split a rs => .split a rs
  | .release a => .release a
  | .transfer a b => .transfer a b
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
  | .alloc a b ls => .alloc a b ls
  | .store a p => .store a p

/-- The rendering of a plan step. -/
def render (s : PStep Nat) : Option Op := some (toOp s.op)

/-- The caller's prefix: frame `1` with four locals, `0` and `1` written. -/
def pre : List Op := [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 1 [1]]

/-- The environment and counters of a site at top level after `pre`. -/
def e0 : Env := Env.top (st pre).A.length

def c0 : Ctx := ⟨(st pre).A.length, (st pre).P.length, (st pre).nF⟩

/-- The observation of a plan from the state after `pre` (B4.10). -/
def obsP (plan : List (PStep Nat)) : Obs := observeR kB render (final kB [] pre) plan

/-- The state after `pre` and a plan, all accepted. -/
def after (plan : List (PStep Nat)) : S3 := st (pre ++ plan.map (toOp ·.op))

/-! ## Sites -/

/-- The local `n` designated with its leaf, its root authority and its route. -/
def dx (n : Nat) : Desig := ⟨.abs n, [.abs n], .abs n, [.abs n]⟩

/-- One witness. -/
def w1 (m : KMode) (a : Ref) (l : List Ref) : List (AWit Ref) := [⟨a, [], m, l⟩]

/-- A callee reading its `ObserveAccess` parameter and returning a value in a private local:
`g(x)`, `list.len()`. -/
def gCallee : Callee := .mk [(.observeAccess, [])] [(none, 0)]
  [.step ⟨.read (.param 0) [.abs 0], .body, w1 .observe (.param 0) [.abs 0]⟩,
   .step ⟨.write (.root 0) [.loc 0], .body, w1 .modify (.root 0) [.loc 0]⟩] []
  (some (.loc 0, .root 0))

/-- A callee writing its `ModifyAccess` parameter and returning a value: `h(mut x)`, `v.pop()`,
`bump(mut i)`. -/
def hCallee : Callee := .mk [(.modifyAccess, [])] [(none, 0)]
  [.step ⟨.write (.param 0) [.abs 0], .body, w1 .modify (.param 0) [.abs 0]⟩,
   .step ⟨.write (.root 0) [.loc 0], .body, w1 .modify (.root 0) [.loc 0]⟩] []
  (some (.loc 0, .root 0))

/-- The inner site: one operand of mode `md` on `x`, the result in the local `2`. -/
def inner (md : PMode) : Site := .mk [.mk 0 md (.desig (dx 0))] [] (some (dx 2))

/-- The outer site `f(x, inner(x))`: `x` in mode `m0`, the inner result in mode `m1`. -/
def outer (m0 m1 sm : PMode) (c : Callee) : Site :=
  .mk [.mk 0 m0 (.desig (dx 0)), .mk 1 m1 (.sub [.call (inner sm) c] (dx 2))] [] none

/-- The by-value shape of a parameter. -/
def shp (m : PMode) : List (Option Nat × Nat) := if m.byValue then [lf] else []

/-- The outer callee: two parameters, a body, no result. -/
def fCallee (m0 m1 : PMode) (body : List Item) : Callee :=
  .mk [(m0, shp m0), (m1, shp m1)] [] body [] none

/-- A write of the first parameter. -/
def wx : List Item := [.step ⟨.write (.param 0) [.abs 0], .body, w1 .modify (.param 0) [.abs 0]⟩]

/-- The plan of `f(x, inner(x))`. -/
def planOf (m0 m1 sm : PMode) (c : Callee) (body : List Item) : Option (List (PStep Nat)) :=
  (elabCall 3 e0 c0 (outer m0 m1 sm c) (fCallee m0 m1 body)).map (·.1)

/-! ## The schematic expressions of B4.4 -/

/-- `list.push(list.len())`: accepted (B4.4). -/
theorem b44_push_len :
    (planOf .modifyAccess .copyValue .observeAccess gCallee wx).map obsP = some (.accepted 15) := by
  decide +kernel

/-- `f(mut x, g(x))`: accepted (B4.4). -/
theorem b44_mut_g :
    (planOf .modifyAccess .moveValue .observeAccess gCallee wx).map obsP = some (.accepted 17) := by
  decide +kernel

/-- `f(move x, g(x))`: accepted, and `x` is `Moved` after the incoming transfer (B4.4). -/
theorem b44_move_g :
    (planOf .moveValue .moveValue .observeAccess gCallee []).map
      (fun p => (obsP p, (after p).I 0)) = some (.accepted 17, .moved) := by
  decide +kernel

/-- `f(move x, h(mut x))`: refused at step `3`, the `O1 Modify` for the argument of `h`, under the
reservation of `x` (B4.4). -/
theorem b44_move_h :
    (planOf .moveValue .moveValue .modifyAccess hCallee []).map
      (fun p => (obsP p, (p[3]?).map fun s => (s.op, s.phase))) =
      some (.stopped 3 .reject, some (.derive 0 [0] .modify, .modify 0)) := by
  decide +kernel

/-- `v.push(v.pop())`: refused at the `O1 Modify` for the receiver of `pop` (B4.4). -/
theorem b44_push_pop :
    (planOf .modifyAccess .moveValue .modifyAccess hCallee wx).map
      (fun p => (obsP p, (p[3]?).map fun s => (s.op, s.phase))) =
      some (.stopped 3 .reject, some (.derive 0 [0] .modify, .modify 0)) := by
  decide +kernel

/-- `f(i, bump(mut i))`, parameter in read: refused at the `O1 Modify` for the argument of `bump`
(B4.4). -/
theorem b44_read_bump :
    (planOf .observeAccess .moveValue .modifyAccess hCallee []).map
      (fun p => (obsP p, (p[3]?).map fun s => (s.op, s.phase))) =
      some (.stopped 3 .reject, some (.derive 0 [0] .modify, .modify 0)) := by
  decide +kernel

/-- `f(i, bump(mut i))`, parameter by copy: accepted; the read of `i` is the first step, before
`bump` (B4.4). -/
theorem b44_copy_bump :
    (planOf .copyValue .moveValue .modifyAccess hCallee []).map
      (fun p => (obsP p, (p[0]?).map (·.op))) = some (.accepted 17, some (.read 0 [0])) := by
  decide +kernel

/-! ## Interrupted edges (B4.4, `Flow0`) -/

/-- A fallible callee with no parameter, returning a value. -/
def fallCallee : Callee := .mk [] [(none, 0)]
  [.step ⟨.write (.root 0) [.loc 0], .body, w1 .modify (.root 0) [.loc 0]⟩] []
  (some (.loc 0, .root 0))

/-- `transform(move x)`, its result in the local `2`. -/
def tSite : Site := .mk [.mk 0 .moveValue (.desig (dx 0))] [] (some (dx 2))

def tCallee : Callee := .mk [(.moveValue, [lf])] [] [] [] (some (.loc 0, .root 0))

/-- `f(move x, fallible())`. -/
def opsMove : List Operand :=
  [.mk 0 .moveValue (.desig (dx 0)), .mk 1 .moveValue (.sub [.call (.mk [] [] (some (dx 2)))
    fallCallee] (dx 2))]

/-- `f(transform(move x), fallible())`. -/
def opsTransform : List Operand :=
  [.mk 0 .moveValue (.sub [.call tSite tCallee] (dx 2)),
   .mk 1 .moveValue (.sub [.call (.mk [] [] (some (dx 3))) fallCallee] (dx 3))]

/-- **`f(move x, fallible())`, issue of the second argument before any of its steps** (B4.4,
`Flow0`): the reservation of `x` is released by an accepted `O3`, there is no `O6`, and `x` is
still `Init`. -/
theorem b44_fail_move :
    (elabFail 3 e0 c0 opsMove 1 0).map (fun p => (p.map (·.op), obsP p, (after p).I 0,
      ((after p).A[4]?).map (·.active))) =
      some ([.derive 0 [0] .observe, .release 4], .accepted 2, .init, some false) := by
  decide +kernel

/-- **`f(transform(move x), fallible())`, same issue** (B4.4, `Flow0`): the consumption performed
by `transform` remains, `x` is `Moved`; the reservation of the temporary is released. -/
theorem b44_fail_transform :
    (elabFail 3 e0 c0 opsTransform 1 0).map (fun p => (obsP p, (after p).I 0,
      ((after p).A[8]?).map (·.active), p.getLast?.map (·.op))) =
      some (.accepted 10, .moved, some false, some (.release 8)) := by
  decide +kernel

/-- An issue after the first step of the sub-plan of `fallible()`: its result authority, created
before its `O6`, stays active; `elabFail` releases only the reservations of the site. -/
theorem b44_fail_after_result :
    (elabFail 3 e0 c0 opsMove 1 1).map (fun p => (p.map (·.op), obsP p,
      ((after p).A[5]?).map (·.active))) =
      some ([.derive 0 [0] .observe, .derive 2 [2] .modify, .release 4], .accepted 3,
        some true) := by
  decide +kernel

/-! ## Discipline of the result authority (B4.6) -/

/-- The plan of `f(mut x, g(x))`. -/
abbrev planMutG : Option (List (PStep Nat)) := planOf .modifyAccess .moveValue .observeAccess gCallee wx

/-- The rendering of its first four steps: two reservations, the result authority `6` of `g` on
the local `2`, the `O6` of `g` yielding `5` and `6` with a private local `4`. -/
def pfxK : List (KOp Nat) := [.derive 0 [0] .observe, .derive 0 [0] .observe,
  .derive 2 [2] .modify, .enter [5, 6] [lf]]

def pfx : List Op := pfxK.map toOp

/-- The steps of `g` between its `O6` and its `O7` satisfy the Boolean discipline for `r = 6`,
`D = 2`, and the plan's first six steps render to `pfx`, a read and a write of `g`. -/
theorem mutG_disc_b :
    planMutG.map (fun p => (resultDiscB 6 2 [2] true ((p.drop 4).take 3),
      (p.take 6).map (·.op), (p[7]?).map (·.op))) =
      some (true, pfxK ++ [.read 5 [0], .write 7 [4]], some .exit) := by
  decide +kernel

/-- **`ResultDisc` on the elaborated segment of `g`** (B4.6). -/
theorem mutG_disc : ∀ p, planMutG = some p → ResultDisc 6 2 [2] true ((p.drop 4).take 3) := by
  intro p hp
  have h := mutG_disc_b
  rw [hp] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact resultDiscB_sound h.1

/-- **Isolation of the destination on the rendered steps of `g` before delivery** (B4.6,
B4-O10): from the state after its `O6`, the read and the write of `g` form a run that does not
use `r = 6` on the leaf `2` held by frame `2`. -/
theorem mutG_isolation :
    let s := st (pre ++ pfx)
    let s' := write3Eff s [4]
    KInv s' ∧ HeldAnchored s' ∧ RInv s' 6 2 2 ∧ s'.I 2 = s.I 2 ∧ s'.Usable 2 := by
  intro s s'
  have hi := inv_of (os := pre ++ pfx) (n := 7) (by decide +kernel)
  exact NoUseRun.preserve (KD.ddSound KB)
    (.cons (op := .read 5 [0]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (by simp [KUse, KUseR, KUseL])
    (.cons (op := .write 7 [4]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (by simp [KUse, KUseR, KUseL]) (.nil _)))
    hi.1 hi.2 (rinvB_sound (by decide +kernel))

/-! ### Plans accepted by the kernel and refused by the discipline

From the state after `rr` (KernelWitnesses: `r = 2` over the destination `D = 0`, a private local
`2` of root authority `3` in frame `2`). -/

/-- Delivery steps: write the private local, transfer it to `D`. -/
def wP : PStep Nat := ⟨.write 3 [2], .body, [⟨3, [], .modify, [2]⟩]⟩

def dlv : PStep Nat := ⟨.transfer 2 0, .deliver, [⟨3, [], .modify, []⟩, ⟨2, [], .modify, [0]⟩]⟩

/-- The verdict of the kernel on a segment followed by `O7`, and the discipline. -/
def both (seg : List (PStep Nat)) : Obs × Bool :=
  (obs (rr ++ seg.map (toOp ·.op) ++ [.exit]), resultDiscB 2 0 [0] true seg)

/-- Twin accepted by both. -/
theorem disc_good : both [wP, dlv] = (.accepted 6, true) := by decide +kernel

/-- Write of `D` through `r`, end of use of `D`, then the final `O4`: accepted by the kernel,
refused by the discipline. -/
theorem disc_write_endUse :
    both [⟨.write 2 [0], .body, [⟨2, [], .modify, [0]⟩]⟩,
      ⟨.endUse 0, .body, [⟨2, [], .modify, [0]⟩]⟩, wP, dlv] = (.accepted 8, false) := by
  decide +kernel

/-- A derivation from `r`, released before the final `O4`: accepted by the kernel, refused by the
discipline. -/
theorem disc_derive :
    both [⟨.derive 2 [0] .observe, .body, [⟨2, [], .observe, [0]⟩]⟩,
      ⟨.release 4, .body, [⟨4, [], .observe, [0]⟩]⟩, wP, dlv] = (.accepted 8, false) := by
  decide +kernel

/-- `r` yielded to a sub-call: refused by the discipline; the `O7` of the sub-call ends `r` and the
kernel rejects the final `O4` (step `6`). -/
theorem disc_yield :
    both [⟨.enter [2] [], .body, []⟩, ⟨.exit, .body, []⟩, wP, dlv] =
      (.stopped 6 .reject, false) := by
  decide +kernel

/-- A use of `r` after the final `O4`: accepted by the kernel, refused by the discipline. -/
theorem disc_after :
    both [wP, dlv, ⟨.write 2 [0], .body, [⟨2, [], .modify, [0]⟩]⟩] = (.accepted 7, false) := by
  decide +kernel

/-- `r` on the declared route of another request: accepted by the kernel (the route is not
checked by the executor), refused by the discipline. -/
theorem disc_route :
    both [wP, ⟨.read 3 [2], .body, [⟨3, [2], .observe, [2]⟩]⟩, dlv] = (.accepted 7, false) := by
  decide +kernel

end Ern.ControlFlow.B4.PW
