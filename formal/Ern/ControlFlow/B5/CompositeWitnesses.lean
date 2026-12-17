import Ern.ControlFlow.B5.Boundary
import Ern.ControlFlow.B5.Closure
import Ern.ControlFlow.ScopeWitnesses

/-!
# B5 — witnesses of cooperative cancellation and composite creation (B5.8.1, B5.8.2)

* An authorized observation yields data or a declared error `::Err(::Cancelled)`; its propagation
  selects `Error`, like any error, and runs the `errdefer`; a check inside a deferred body is
  handled locally and the closure goes on.
* The cuts of the table of B5.8.2 on the reference candidate `ccRun`, each with its twin.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.ControlFlow Ern.ControlFlow.Toy

/-! ## Observation (B5.8.1) -/

/-- A voluntary check yielding the declared error `::Err(::Cancelled)`, propagated. -/
def cancelled : SProg TI :=
  .op (fun _ => pr (.failing 4)) (fun _ => 0) none (.cont (.xfer (.named 0) Reason.error.cls))

/-- A unit with an `errdefer` (`act 1`), the check, then `act 7`. -/
def checkSite (chk : SProg TI) : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1))) (.seq chk (opr (.act 7)))))

/-- Two actions; the second runs a check whose error is handled by a block inside the action. -/
def checkInAction : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .always (opr (.act 2)))
    (.defer .always (.seq (.block 3 (.op (fun _ => pr (.failing 4)) (fun _ => 0) none
      (.cont (.xfer (.named 3) Reason.error.cls)))) (opr (.act 5))))))

/-- **An observed cancellation is an ordinary error** (B5.8.1): propagated, it selects `Error`:
the `errdefer` runs and `act 7` is skipped; when the check yields data (`act 4`), the unit closes
under `Ordinary` and the `errdefer` is skipped; a check inside a deferred body is handled locally:
the action goes on (`act 5`) and so does the closure (`act 2`). -/
theorem observed_cancellation_is_an_ordinary_error :
    (srunC (cfg1 ts0 (checkSite cancelled)) (solo 0 19)).map
      (fun x => (x.2.st.log, finishedHead x.2 0)) = some ([.alloc 0, .act 1, .free 0], true) ∧
    (srunC (cfg1 ts0 (checkSite (opr (.act 4)))) (solo 0 15)).map
      (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 4, .act 7, .free 0], true) ∧
    (srunC (cfg1 ts0 checkInAction) (solo 0 27)).map
      (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 5, .act 2, .free 0], true) := by
  decide +kernel

/-! ## The cuts of composite creation (B5.8.2) -/

/-- **The cuts of the table of B5.8.2** on the reference candidate, with their twins:
* argument evaluation: the run stays in the preparation, the argument events are kept;
* admission failure (CF-T38, before and after argument effects) or selected cancellation
  (CF-T31): a failure, which exposes nothing (`cc_failure_exposes_nothing`);
* private destinations before consumption (CF-T60): no cancellation-handling point; the run is
  not a success;
* a source consumed (CF-T32): no recoverable failure;
* yield pending: no cancellation;
* success before the first step of the child: `start` ends the run, nothing follows;
* trap: the physical prefix is kept, nothing follows. -/
theorem composite_creation_cuts :
    ccRun .prep [.arg 0, .arg 1] = some .prep ∧
    ccRun .prep [.admitFail] = some .failed ∧
    ccRun .prep [.arg 0, .admitFail] = some .failed ∧
    ccRun .prep [.arg 0, .admitOk, .cancel] = some .failed ∧
    ccRun .prep [.arg 0, .admitOk, .construct] = some .building ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .cancel] = none ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .cancel] = none ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .admitFail] = none ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .yield_, .cancel] = none ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .yield_, .publish, .start] = some .done ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .yield_, .publish, .start, .cancel] = none ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .trap] = some .trapped ∧
    ccRun .prep [.arg 0, .admitOk, .construct, .consume 0, .trap, .cancel] = none := by
  decide

end Ern.ControlFlow.B5.W
