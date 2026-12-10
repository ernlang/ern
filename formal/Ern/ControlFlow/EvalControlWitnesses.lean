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
* `witness_join_kept` (B1.4.6, B1.4.7; C8): the `join` of an identity kept in the environment
  since its creation is taken in each complete interleaving.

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
    constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · match v, h with
        | 0, _ => exact .inl rfl
        | 1, _ => exact .inr rfl
        | n + 2, h => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 2 n))
    · rintro (rfl | rfl) <;> exact .inr (by decide)
  · cases b <;>
      exact ⟨by decide +kernel, finished_of_status (by decide +kernel), by decide +kernel⟩
  · show opStepC kAtomic.toK (.read 1 [4]) 0
      (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop).st.1.1 .reject
    exact ⟨.reject, .reject (by decide +kernel), rfl⟩

/-! ## An identity kept in the control state since its creation (B1.4.6; C8) -/

namespace WKept

/-- The deferred effect of the fragment on the contract of the local soundness witnesses. -/
abbrev D : DeferredV := storeD W10.kA fun _ _ => 0

/-- `d := spawn(skip); join(d)`: the identity that `join` names is the result of the `spawn`,
kept in the environment; no value is loaded from a unit. -/
def prog : Prog (WLocal.lI 0 D) :=
  .seq (.spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap .skip (some 0))
    (.op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap)

/-- A move of context `c`. -/
def mv (c : Nat) : Move (WLocal.lI 0 D) := ⟨c, natPick W10.kA (fun _ => 0) true (fun _ => 0) false⟩

/-- The complete interleavings: the two moves of the created context come after the `spawn`
(the second move of the creator) and before the `join` (its fourth move). -/
def interleavings : List (List (Move (WLocal.lI 0 D))) :=
  [[0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 1, 0]].map fun cs => cs.map mv

/-- The executor follows the schedule and both contexts finish. -/
def complete (pol : TrapPolicy) (ms : List (Move (WLocal.lI 0 D))) : Bool :=
  WLocal.ok 0 D prog ms pol &&
    decide ((WLocal.final 0 D prog ms pol).status? 0 = some .finished) &&
    decide ((WLocal.final 0 D prog ms pol).status? 1 = some .finished)

end WKept

/-- **Witness: `join` of an identity kept since its creation** (B1.4.6, B1.4.7; C7, C8). Twin of
program (c) of `witness_local_typed`, which loads the identity from a unit and reaches a `join`
of class `reject`. Here the identity is the result of the `spawn`. In each of the three complete
interleavings the executor follows the schedule, the `join` is taken and both contexts finish.
When the creator reaches its `join` before the created context has finished, after its third
move alone or after one move of the created context, it is in front of `join(1)`, which is legal
and not enabled: the creator waits (`LegalWait`), no request of class `reject` is pending, and
the executor does not follow a further move of the creator. These are concrete executions, not a
statement on every pre-execution of the program. Fragment: both readings of the scope of a
trap. -/
theorem witness_join_kept (pol : TrapPolicy) :
    WKept.interleavings.all (WKept.complete pol) = true ∧
    (∀ cs ∈ [[0, 0, 0], [0, 0, 1, 0]],
      WLocal.ok 0 WKept.D WKept.prog (cs.map WKept.mv) pol = true ∧
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).Fronts 0 (.join 1) ∧
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).LegalWait 0 ∧
      ¬ (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).PendingReject 0 ∧
      WLocal.ok 0 WKept.D WKept.prog ((cs ++ [0]).map WKept.mv) pol = false) := by
  refine ⟨by cases pol <;> decide +kernel, fun cs hcs => ?_⟩
  have hw : ∀ cs : List Nat,
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).front? 0 = some (.join 1) →
      JoinNotEnabled (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).st.1.1 0 1 →
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).Fronts 0 (.join 1) ∧
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).LegalWait 0 ∧
      ¬ (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).PendingReject 0 := by
    intro cs hf hn
    have hl : (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).LegalWait 0 :=
      ⟨.join 1, fronts_of_front? hf, fun _ => ⟨trivial, hn⟩⟩
    exact ⟨fronts_of_front? hf, hl, legalWait_not_pendingReject
      (evalInterface_regular _ _ (natContract_inhabited _ _) _ _) hl⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcs
  rcases hcs with rfl | rfl
  · obtain ⟨h₁, h₂, h₃⟩ := hw [0, 0, 0] (by cases pol <;> rfl)
      (by unfold JoinNotEnabled; exact of_decide_eq_true (by cases pol <;> rfl))
    exact ⟨by cases pol <;> decide +kernel, h₁, h₂, h₃, by cases pol <;> decide +kernel⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hw [0, 0, 1, 0] (by cases pol <;> rfl)
      (by unfold JoinNotEnabled; exact of_decide_eq_true (by cases pol <;> rfl))
    exact ⟨by cases pol <;> decide +kernel, h₁, h₂, h₃, by cases pol <;> decide +kernel⟩

end Ern.ControlFlow
