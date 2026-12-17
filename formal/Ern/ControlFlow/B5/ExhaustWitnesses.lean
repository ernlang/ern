import Ern.ControlFlow.B5.WitnessBase
import Ern.ControlFlow.B4.EntryWitnesses
import Ern.ControlFlow.ScopeWitnesses

/-!
# B5 — witnesses of exhaustion and admission (B5.7.1, B5.7.2)

* On the structured machine of B2: a terminal physical shortage detected before an entry selects
  the global `trap` before it: no entry, no cleanup, no further step; a logical depth counter
  returns an ordinary error, which closes the scopes it leaves; the admitted twin enters.
* In the kernel: an explicit `fail` of `O14` (under the test contract `kX`, whose provider is
  never satisfiable, S1 §48, §71) and of `O18` (S1 §77) keeps the input state and the earlier
  operand effects; the caller continues from it.

Not represented: budgets, the physical capacity, prologue writes (B5.7.1 [H]); the refusal of the
preparation of a context before C5 (an abstract cut check, `Ern.ControlFlow.B5.ccRun`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.ControlFlow Ern.ControlFlow.Toy
open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs)

/-! ## Physical shortage, depth counter, admission (B5.7.1) -/

/-- A unit with the action `act 1`; the operand effect `act 5`; the admission check `chk`; then
the entry, a nested unit running `act 7`. -/
def callSite (chk : SProg TI) : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .always (opr (.act 1)))
    (.seq (opr (.act 5)) (.seq chk (sc 2 (opr (.act 7)))))))

/-- Physical shortage: the check fails and selects the global `trap`. -/
def physical : SProg TI := opr (.failing 9)

/-- A logical depth counter: the check fails and returns an ordinary error. -/
def depthLimit : SProg TI :=
  .op (fun _ => pr (.failing 9)) (fun _ => 0) none (.cont (.xfer (.named 0) .error))

/-- **Physical shortage against depth counter** (B5.7.1): the physical shortage traps before the
entry: the operand effect stays, the entry (`alloc 1`, `act 7`) and the cleanup (`act 1`,
`free 0`) never happen, and no step follows; the depth counter returns an ordinary error: the unit
closes, its action runs; the admitted twin enters and returns. -/
theorem physical_shortage_traps_before_entry :
    (∃ tr cfg', SRun tops (cfg1 ts0 (callSite physical)) tr cfg' ∧
      cfg'.st.log = [.alloc 0, .act 5] ∧ cfg'.SomeTrapped ∧
      ∀ tr' cfg'', SRun tops cfg' tr' cfg'' → tr' = []) ∧
    (srunC (cfg1 ts0 (callSite depthLimit)) (solo 0 22)).map
      (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 5, .act 1, .free 0], true) ∧
    (srunC (cfg1 ts0 (callSite (opr (.act 9)))) (solo 0 25)).map
      (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 5, .act 9, .alloc 1, .act 7, .free 1, .act 1, .free 0], true) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  have h : (srunC (cfg1 ts0 (callSite physical)) (solo 0 10)).map
      (fun x => (x.2.st.log, trappedAt x.2 0)) = some ([.alloc 0, .act 5], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 (callSite physical)) (solo 0 10), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have ht := trappedAt_some h.2
    exact ⟨tr, cfg', srunC_sound hr, h.1, ht, fun _ _ hr' => srun_trapped ht hr'⟩

/-! ## Explicit failures of `O14` and `O18` (B5.7.2) -/

/-- The test contract of `KB` whose provider is never satisfiable (S1 §48, §71). -/
def kX : K := ⟨fun _ _ => False, (· ∈ KB.shared), (· ∈ KB.pinned), (· ∈ KB.done), (· ∈ KB.dealloc),
  fun p a => (p, a) ∈ KB.compat, fun _ _ _ => False⟩

instance : ∀ r r', Decidable (kX.DeclaredDisjoint r r') := fun _ _ => inferInstanceAs (Decidable False)
instance : DecidablePred kX.SharedMutable := fun l => inferInstanceAs (Decidable (l ∈ KB.shared))
instance : DecidablePred kX.Pinned := fun l => inferInstanceAs (Decidable (l ∈ KB.pinned))
instance : DecidablePred kX.ExternalDone := fun p => inferInstanceAs (Decidable (p ∈ KB.done))
instance : DecidablePred kX.Deallocable := fun p => inferInstanceAs (Decidable (p ∈ KB.dealloc))
instance : ∀ p a, Decidable (kX.FreeCompat p a) :=
  fun p a => inferInstanceAs (Decidable ((p, a) ∈ KB.compat))
instance : ∀ p ls s, Decidable (kX.Satisfiable p ls s) := fun _ _ _ => inferInstanceAs (Decidable False)

/-- A caller with four locals; the operand effect moves `2` into `3`. -/
def xq : List Op := [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 2 [2], .transfer 2 3]

/-- **Explicit failures keep the input state** (B5.7.2; S1 §58, §71, §77): from the state after
the operand effect, the `O14` of a unit under `kX` fails. A `fail` outcome carries no state
(S1 §58), so the caller goes on from the state of the request, which has `2` moved and `3`
`Init`; the conjuncts read that state. Under `kB` the same request is `ok`. The second issue of a
region not available fails; after the end of the first block and the reset it is accepted. -/
theorem explicit_failures_keep_the_input_state :
    (lrun kX (LState.init []) xq).map
      (fun L => (verdictOf (lstep kX L (.alloc 0 1 [lf])), L.kern.I 2, L.kern.I 3)) =
      some (.fail, .moved, .init) ∧
    (lrun kX (LState.init []) (xq ++ [.read 3 [3], .exit])).isSome = true ∧
    (lrun kB (LState.init []) xq).map (fun L => verdictOf (lstep kB L (.alloc 0 1 [lf]))) =
      some .ok ∧
    (lrun kB (LState.init []) (Ern.ControlFlow.B4.W.twoIssues.take 6)).map
      (fun L => (verdictOf (lstep kB L (.issue 0 [5] 3)), L.kern.I 0, L.kern.I 1)) =
      some (.fail, .init, .init) ∧
    obs (Ern.ControlFlow.B4.W.twoIssues.take 6 ++ [.endUse 2, .reset 0, .issue 0 [5] 3]) =
      .accepted 9 := by
  decide +kernel

end Ern.ControlFlow.B5.W
