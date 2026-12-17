import Ern.ControlFlow.B5.Formation
import Ern.ControlFlow.B5.Closure
import Ern.ControlFlow.B5.AggregateWitnesses
import Ern.ControlFlow.ScopeWitnesses

/-!
# B5 — witnesses of T2, T1 and the open, write, close pattern (B5.1.4, B5.6.3, B5.6.4)

* T2 twins: a bare statement against a binding; the direct action of `defer` and of `errdefer`
  against a block with `match`; a block containing a bare statement; a block whose yielded value
  is discarded; the subject of an `is`; a binding never inspected.
* Two levels: a binding whose end would abandon a duty passes T2; at the resource boundary, with
  the duty represented by a dynamic pin obligation (S1 §75), the kernel refuses the exit of its
  frame.
* A `try` whose return would escape an action against a called function keeping its own return
  boundary.
* T1: the error alternative carrying the residual duty against one leaving it on the receiver; a
  nonreturning prefix discharges nothing.
* The pattern of B5.6.3 on the structured machine of B2 and in the kernel: with the inner block,
  the `errdefer` is not selected when the consuming `close` fails; without it, it is selected and
  its consuming step on the moved file is refused by the kernel.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.ControlFlow Ern.ControlFlow.Toy
open Ern.MemoryModel.Access Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs)

/-- An expression of outer type `E!T`, as `file.close()`. -/
def rv : Tm := .val (.recov .plain)

/-- A plain expression. -/
def pv : Tm := .val .plain

/-- **T2 twins** (B5.1.4): refused: a bare statement; the direct action of `defer` and of
`errdefer`; a block containing a bare statement, written as such or as a body element; a block
whose yielded value is discarded.
Admitted: a binding, never inspected; a `defer` and an `errdefer` whose action is a block with a
`match`; the subject of an `is`; a block whose yielded value is bound. -/
theorem t2_twins :
    t2 false (.expr rv) = false ∧ t2 false (.bind rv) = true ∧
    t2 false (.defer rv) = false ∧ t2 false (.errdefer rv) = false ∧
    t2 false (.defer (.block [.expr (.match_ rv [pv, pv])] none)) = true ∧
    t2 false (.errdefer (.block [.expr (.match_ rv [pv, pv])] none)) = true ∧
    t2 false (.defer (.block [.expr rv] none)) = false ∧
    t2 false (.bind (.block [.expr rv] none)) = false ∧
    t2 false (.bind (.block [rv] none)) = false ∧ t2 false (.defer (.block [rv] none)) = false ∧
    t2 false (.bind (.block [pv] none)) = true ∧
    t2 false (.expr (.block [] (some rv))) = false ∧
    t2 false (.bind (.block [] (some rv))) = true ∧
    t2 false (.expr (.is_ rv [])) = true := by
  decide

/-- **A `try` escaping an action** (B5.6.3): ill-formed directly in the action of a `defer` or an
`errdefer`, and inside a block of that action; admitted when the action binds the result of a
function whose body holds the `try`, and outside any action. T2 still applies inside the action:
the same call as a bare statement is refused. -/
theorem try_escaping_an_action_is_ill_formed :
    t2 false (.defer (.block [.bind (.try_ rv)] none)) = false ∧
    t2 false (.errdefer (.block [.bind (.try_ rv)] none)) = false ∧
    t2 false (.defer (.block [.bind (.block [.bind (.try_ rv)] none)] none)) = false ∧
    t2 false (.defer (.block [.bind (.call [.bind (.try_ rv)] (.recov .plain))] none)) = true ∧
    t2 false (.defer (.block [.expr (.call [.bind (.try_ rv)] (.recov .plain))] none)) = false ∧
    t2 false (.bind (.try_ rv)) = true := by
  decide

/-- **A binding whose end would abandon a duty: two levels** (B5.1.4, B5.6.4): T2 admits
`let ignored = file.close();`, which does not discharge the duty it binds; at the resource
boundary, with the duty represented by a dynamic pin obligation, the kernel refuses the `O7` of
the frame until the obligation is discharged. -/
theorem duty_binding_passes_t2_and_fails_at_the_boundary :
    t2 false (.bind rv) = true ∧
    obs (dutyTop ++ [.pin 3, .exit]) = .stopped 5 .reject ∧
    obs (dutyTop ++ [.pin 3, .unpin 0, .exit]) = .accepted 7 := by
  decide +kernel

/-- **T1 instances** (B5.6.4): for the duty `0` of the consumed receiver, the success alternative
ending it and the error alternative carrying it in its charge satisfy T1; an error alternative
leaving it on the receiver, or dropping it, does not; a nonreturning prefix ending it is not a
discharge; T1 does not ask a nonreturning prefix to discharge. -/
theorem t1_instances :
    t1 [0] [.ret ⟨[], [], [0]⟩, .ret ⟨[], [0], []⟩] = true ∧
    t1 [0] [.ret ⟨[], [], [0]⟩, .ret ⟨[0], [], []⟩] = false ∧
    t1 [0] [.ret ⟨[], [], [0]⟩, .ret ⟨[], [], []⟩] = false ∧
    discharges (.ret ⟨[], [], [0]⟩) 0 = true ∧ discharges .noReturn 0 = false ∧
    t1 [0] [.ret ⟨[], [], [0]⟩, .noReturn] = true := by
  decide

/-! ## Open, write, close (B5.6.3) -/

/-- `file.close()` failing after consuming the file: the error is propagated. -/
def closeFail : SProg TI :=
  .op (fun _ => pr (.failing 3)) (fun _ => 0) none (.cont (.xfer (.named 0) Reason.error.cls))

/-- `{ errdefer file.discard(); try file.write(data); } try file.close();`: `act 1` is the
discard, `act 2` the write. -/
def owcBlock : SProg TI :=
  .block 0 (sc 1 (.seq (.block 5 (.seq (.defer .onError (opr (.act 1))) (opr (.act 2)))) closeFail))

/-- The same without the inner block. -/
def owcFlat : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1))) (.seq (opr (.act 2)) closeFail)))

/-- **Open, write, close** (B5.6.3): with the inner block, the failed `close` selects no action:
the block ended the registration; without it, the propagation of the error selects the
`errdefer`. In the kernel, `close` consuming the file (`x`, place `0`) and delivering its error is
accepted; the consuming step of the selected discard on the moved file is refused; its twin, after
an observing call, is accepted. -/
theorem open_write_close :
    (srunC (cfg1 ts0 owcBlock) (solo 0 19)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 2, .free 0], true) ∧
    (srunC (cfg1 ts0 owcFlat) (solo 0 20)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 2, .act 1, .free 0], true) ∧
    obs rxMove = .accepted 12 ∧ obs (rxMove ++ [.transfer 0 3]) = .stopped 12 .reject ∧
    obs (rxRead ++ [.transfer 0 3]) = .accepted 11 := by
  decide +kernel

end Ern.ControlFlow.B5.W
