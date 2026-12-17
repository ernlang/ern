import Ern.ControlFlow.B5.ClosureWitnesses

/-!
# B6 — deferred actions on the closing machine of blocks B2 and B5 (B6.11; B5.6.1, B5.6.2)

The machine of B2 on its toy interface, unchanged, with the codes of the example of B6.11.3 given
by hand: `act 1` is the action `close(file)`, `act 2` the construction of a closure by
`move file`, `act 3` an operation after a recoverable one. The kernel verdicts of the selected
action are those of the deferred close of a moved file (lot D witnesses); the link between the
codes and those runs is hand-written.

Not represented: the contents of the actions on the machine (its interface does not carry places
or authorities), the closure itself and its environment.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.ControlFlow Ern.ControlFlow.Toy

/-- `errdefer close(file)`, then the construction by `move file`, then an error return. -/
def pMv : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1))) (.seq (opr (.act 2)) (.xfer (.named 0) .error))))

/-- The same activation, completed normally. -/
def pMvOk : SProg TI := .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1))) (opr (.act 2))))

/-- The closure built after the last recoverable operation: the error comes first. -/
def pEarly : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1)))
    (.seq (.op (fun _ => pr (.failing 2)) (fun _ => 0) none (.cont (.xfer (.named 0) .error)))
      (opr (.act 3)))))

/-- **Selection of the deferred close after the construction** (B6.11.3; B5.6.1, B5.6.2): under
`Error`, the registered `close(file)` runs after the construction by `move file`, so on a moved
source; under `Ordinary` it is not selected; when the closure is built after the last recoverable
operation, the action runs before any construction and the construction is not reached. -/
theorem deferred_close_on_the_closing_machine :
    (srunC (cfg1 ts0 pMv) (solo 0 19)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 2, .act 1, .free 0], true) ∧
    (srunC (cfg1 ts0 pMvOk) (solo 0 12)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 2, .free 0], true) ∧
    (srunC (cfg1 ts0 pEarly) (solo 0 19)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 1, .free 0], true) := by
  decide +kernel

end Ern.ControlFlow.B6.W
