import Ern.ControlFlow.GraphWitnesses

/-!
# Evaluation model: witnesses of the conditional choice and of a guarded partial operation

Concrete runs of the enriched instance (B1.4.6, B1.4.1.5). They are not general proofs: the
generic statements are `estep_ite` and `ependingReject_no_step`.

* `witness_unselected_reject` (B1.4.6, B1.4.1.5): a program whose branch that is not selected
  holds a request of class `reject` runs to its end; its twin, which selects that branch, reaches
  the request.
* `witness_guarded_access` (B1.4.6): an index is read, then an access is guarded by a local test:
  the run ends for each valid value of the index; without the guard, the access is of class
  `reject` for a valid value.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## A request of class `reject` in the branch that is not selected (B1.4.6, B1.4.1.5) -/

namespace W33

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)

/-- A choice between the read of leaf 5 and the read of a leaf that does not exist. -/
def prog (sel : Bool) : Prog (gI ty0 T D) :=
  .ite (fun _ => sel) (gop ty0 T D (.kernel (.read 0 [5]) ()))
    (gop ty0 T D (.kernel (.read 0 [9]) ()))

/-- The schedule: `n` moves of the only context. -/
def sched (n : Nat) : List (Move (gI ty0 T D)) := (List.replicate n 0).map fun c => gmv ty0 T D c

end W33

/-- **Witness: the branch that is not selected** (B1.4.6, B1.4.1.5). The program that selects
the read of leaf 5 runs to its end with that one operation step: the read of the leaf that does
not exist, of class `reject` (Spec 1 §66.1), is in the other branch and no step presents it. Twin:
the program that selects the other branch is in front of that read, of class `reject`. -/
theorem witness_unselected_reject :
    gOk ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) .localStop = true ∧
    (gFinal ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) .localStop).Finished 0 ∧
    eprojLabels (gTrace ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) .localStop) =
      [.kernel 0 (.read 0 [5])] ∧
    gOk ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) .localStop = true ∧
    (gFinal ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) .localStop).PendingReject 0 := by
  refine ⟨by decide +kernel, finished_of_status (by decide +kernel), by decide +kernel,
    by decide +kernel, ⟨.kernel (.read 0 [9]) (), fronts_of_front? (by rfl), fun _ => .inr ?_⟩⟩
  show opStepC kAtomic.toK (.read 0 [9]) 0
    (gFinal ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) .localStop).st.1.1 .reject
  exact ⟨.reject, .reject (by decide +kernel), rfl⟩

/-! ## A partial operation under a defined control (B1.4.6) -/

namespace W36

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `tyB`: the valid values of the unit of leaf
1 are 0 and 1. -/
abbrev T : TypeContracts := domContracts kAtomic (gK tyB)

/-- The context derives an authority on the leaves 1 and 3, reads an index `i` in the unit of
leaf 1, then reads the leaf `3 + i` through that authority, when `i = 0`. -/
def guarded : Prog (gI tyB T D) :=
  bseq [gop tyB T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop tyB T D (.readShared 1 1 .relaxed) (x := some 0),
    .ite (fun env => env 0 == 0)
      (.op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap) .skip]

/-- The same program without the test. -/
def unguarded : Prog (gI tyB T D) :=
  bseq [gop tyB T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop tyB T D (.readShared 1 1 .relaxed) (x := some 0),
    .op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap]

/-- The schedule: `n` moves of the only context; the read of the index observes `v`. -/
def sched (n v : Nat) : List (Move (gI tyB T D)) :=
  (List.replicate n 0).map fun c => gmv tyB T D c fun _ => v

end W36

/-- **Witness: an access guarded by a local test** (B1.4.6). The valid values of the index are 0
and 1. With the guard, the run ends for each of them: with three operation steps for 0, the last
being the access, with two for 1. Without the guard, the run ends for 0; for 1 the context is in
front of the read of leaf 4 through an authority that does not hold it, of class `reject`
(Spec 1 §66.1). -/
theorem witness_guarded_access :
    (∀ v, (gK tyB).Valid ((gK tyB).tyOf 1) v ↔ v = 0 ∨ v = 1) ∧
    (∀ b : Bool,
      gOk tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b then 1 else 0)) .localStop = true ∧
      (gFinal tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b then 1 else 0))
        .localStop).Finished 0 ∧
      (eprojLabels (gTrace tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b then 1 else 0))
        .localStop)).length = if b then 2 else 3) ∧
    gOk tyB W36.T W36.D bV0 W36.unguarded (W36.sched 7 0) .localStop = true ∧
    (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 7 0) .localStop).Finished 0 ∧
    gOk tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop = true ∧
    (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop).PendingReject 0 := by
  refine ⟨fun v => ?_, fun b => ?_, by decide +kernel, finished_of_status (by decide +kernel),
    by decide +kernel, ⟨.kernel (.read 1 [4]) (), fronts_of_front? (by rfl), fun _ => .inr ?_⟩⟩
  · show ((2 : Nat) = 0 ∨ v < 2) ↔ v = 0 ∨ v = 1
    omega
  · cases b <;>
      exact ⟨by decide +kernel, finished_of_status (by decide +kernel), by decide +kernel⟩
  · show opStepC kAtomic.toK (.read 1 [4]) 0
      (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop).st.1.1 .reject
    exact ⟨.reject, .reject (by decide +kernel), rfl⟩

end Ern.ControlFlow
