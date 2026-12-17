import Ern.ControlFlow.B5.ReasonSel
import Ern.ControlFlow.B5.EdgeWitnesses
import Ern.ControlFlow.ScopeWitnesses

/-!
# B5 — witnesses of the closure (B5.6.1, B5.6.2, B5.1.3)

Runs of the structured machine of B2 on its toy interface, computed by `srunC` and checked by
the kernel (`srunC_sound`); `view` reads the continuation of a context: `0` a sequence, `1` a loop,
`2` a root activation (the body of an action, or of the context), `3` another open activation,
`10 + n` an activation being closed with `n` actions left.

* A trap in the second action: the first action is concluded, the second started and not
  concluded; no step follows.
* Waiting without replay: the second action waits; another context steps; the waiting context
  keeps its continuation and nothing is replayed. Nested occurrences belong to their activation.
* Partial registration: an occurrence whose preparation is not reached is not registered.
* Selection of the reason: a variable holding the outer error and its constructor agree;
  `Ok(Err(e))` is a success; an inner block closes under `Ordinary` before an error return, while
  a propagation from the still active block includes it.
* A request of another context during a closure changes nothing.
* `closure_under_reason` applied to a run: its premises hold on the unit of `pMixed` left under
  `Ordinary`, and the run completes its closing.
* The prepared alternative survives: a write of the discriminant of `P` after the end of the edge
  begins is accepted by the kernel and refused by `prepStable`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.ControlFlow Ern.ControlFlow.Toy
open Ern.ControlFlow.B4 (obs)

/-- The code of an item of a continuation (module documentation). -/
def code : SKont TI → Nat
  | .seq _ => 0
  | .loop _ => 1
  | .act .root _ _ _ => 2
  | .act _ _ _ _ => 3
  | .closing _ rest _ _ => 10 + rest.length

/-- The continuation of the context `c`, as codes. -/
def view (cfg : SConfig TI) (c : Nat) : Option (List Nat) := (cfg.thr c).map fun th => th.kont.map code

/-! ## A trap in the second action (B5.6.2, B2.4.1) -/

/-- A unit with two actions: `act 7`, run first, and `act 8; failing 6`, run second. -/
def pTrap2 : SProg TI :=
  sc 1 (.seq (.defer .always (.seq (opr (.act 8)) (opr (.failing 6)))) (.defer .always (opr (.act 7))))

/-- **A trap in the second action** (B5.6.2): the first action is concluded (its body ran and its
activation is gone); the second started (`act 8`) and is not concluded: its activation is still
on top of the closing item, whose cursor is empty; the unit is not freed; the context has trapped
and no step follows. -/
theorem trap_in_the_second_action :
    ∃ tr cfg', SRun tops (cfg1 ts0 pTrap2) tr cfg' ∧
      cfg'.st.log = [.alloc 0, .act 7, .act 8] ∧ view cfg' 0 = some [2, 10, 2] ∧
      cfg'.SomeTrapped ∧ ∀ tr' cfg'', SRun tops cfg' tr' cfg'' → tr' = [] := by
  have h : (srunC (cfg1 ts0 pTrap2) (solo 0 15)).map (fun x => (x.2.st.log, view x.2 0, trappedAt x.2 0))
      = some ([.alloc 0, .act 7, .act 8], some [2, 10, 2], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pTrap2) (solo 0 15), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have ht := trappedAt_some h.2.2
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2.1, ht, fun _ _ hr' => srun_trapped ht hr'⟩

/-! ## Waiting without replay, nested occurrences (B5.6.2) -/

/-- A unit whose second action waits forever. -/
def pWait : SProg TI := sc 1 (.seq (.defer .always (opr (.blocked 5))) (.defer .always (opr (.act 7))))

/-- **Waiting without replay** (B5.6.2): the context reaches the waiting action after the first
one concluded; the other context then completes; the waiting context keeps its continuation and
its cursor, it is still in front of the waiting request, and the first action ran once. -/
theorem waiting_preserves_the_cursor :
    (srunC (cfg2 pWait) (solo 0 11)).map (fun x => (x.2.st.log, view x.2 0, blockedHead x.2 0)) =
      some ([.alloc 0, .act 7], some [2, 10, 2], true) ∧
    (srunC (cfg2 pWait) (solo 0 11 ++ solo 1 3)).map
      (fun x => (x.2.st.log, view x.2 0, blockedHead x.2 0, finishedHead x.2 1)) =
      some ([.alloc 0, .act 7, .act 9], some [2, 10, 2], true, true) ∧
    (srunC (cfg2 pWait) (solo 0 11 ++ solo 1 3 ++ solo 0 1)) = none := by
  decide +kernel

/-- An action that opens a unit with its own action. -/
def pNest : SProg TI :=
  sc 1 (.seq (.defer .always (sc 2 (.defer .always (opr (.act 11))))) (.defer .always (opr (.act 7))))

/-- **Nested occurrences** (B5.6.2): the registration made inside an action belongs to the unit
the action opens; it runs when that unit closes, inside the action, before the outer unit is
freed. -/
theorem nested_occurrences_belong_to_their_activation :
    (srunC (cfg1 ts0 pNest) (solo 0 24)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 7, .alloc 1, .act 11, .free 1, .free 0], true) := by
  decide +kernel

/-! ## Partial registration (B5.6.1) -/

/-- An `errdefer`, a failing preparation handled by a propagation, an `errdefer` not reached. -/
def pPart : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1)))
    (.seq (.op (fun _ => pr (.failing 2)) (fun _ => 0) none (.cont (.xfer (.named 0) .error)))
      (.defer .onError (opr (.act 3))))))

/-- Its twin: the preparation succeeds, both are registered, then the propagation. -/
def pFull : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1)))
    (.seq (opr (.act 2)) (.seq (.defer .onError (opr (.act 3))) (.xfer (.named 0) .error)))))

/-- **Partial registration** (B5.6.1): an occurrence whose preparation is interrupted is not
registered and does not run under `Error`; when the preparation succeeds, both run, in reverse
registration order. -/
theorem partial_registration :
    (srunC (cfg1 ts0 pPart) (solo 0 19)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 1, .free 0], true) ∧
    (srunC (cfg1 ts0 pFull) (solo 0 26)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 2, .act 3, .act 1, .free 0], true) := by
  decide +kernel

/-! ## Selection of the reason (B5.1.3) -/

/-- **The prepared outer alternative selects the reason** (B5.1.2, B5.1.3): a variable holding
`Err(e)` and the constructor `Err(e)` both select `Error`; `Ok(Err(e))` and `Ok(v)` select
`Ordinary`; a return without a result selects `Ordinary`. The agreement of the variable and the
constructor holds by definition of `Src.val`. -/
theorem reason_of_the_prepared_alternative :
    retReason (some (.var (.err (.data 1)))) = .error ∧
    retReason (some (.ctor (.err (.data 1)))) = .error ∧
    retReason (some (.ctor (.ok (.err (.data 1))))) = .ordinary ∧
    retReason (some (.var (.ok (.data 1)))) = .ordinary ∧ retReason none = .ordinary := by
  decide

/-- The return of the variable holding the outer error `Err(e)`: its class is that of the reason
`retReason` selects. -/
def errRet : SProg TI := .xfer (.named 9) (retReason (some (.var (.err (.data 1))))).cls

/-- An inner block producing an error as data closes before the outer return selects `Error`. -/
def pInner : SProg TI :=
  .block 9 (sc 1 (.seq (.defer .onError (opr (.act 1)))
    (.seq (.block 0 (sc 2 (.defer .onError (opr (.act 2))))) errRet)))

/-- The propagation from the still active inner block. -/
def pProp : SProg TI :=
  .block 9 (sc 1 (.seq (.defer .onError (opr (.act 1)))
    (.block 0 (sc 2 (.seq (.defer .onError (opr (.act 2))) errRet)))))

/-- **Inner block closed under `Ordinary` against propagation from the active block** (B5.1.3):
the inner block closed before the error return skips its `errdefer`; a propagation from inside it
includes it in the error suffix, innermost first. No closed scope is replayed. -/
theorem inner_block_closes_before_the_error_return :
    (srunC (cfg1 ts0 pInner) (solo 0 25)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .alloc 1, .free 1, .act 1, .free 0], true) ∧
    (srunC (cfg1 ts0 pProp) (solo 0 29)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .alloc 1, .act 2, .free 1, .act 1, .free 0], true) := by
  decide +kernel

/-! ## A request during a closure (B5.6.2, B5.8.1) -/

/-- **A request of another context during a closure changes nothing** (B5.6.2): the unit of
`pMixed` closes under `Ordinary` with the actions `3` and `1` selected; another context steps
after the first action; the closure goes on with the same selection, the `errdefer` stays
skipped. -/
theorem request_during_closure_changes_nothing :
    (srunC (cfg2 (pMixed Reason.ordinary.cls)) (solo 0 13)).map (fun x => view x.2 0) =
      some (some [12, 3, 2]) ∧
    (srunC (cfg2 (pMixed Reason.ordinary.cls)) (solo 0 15 ++ solo 1 3 ++ solo 0 11)).map
      (fun x => (x.2.st.log, finishedHead x.2 0, finishedHead x.2 1)) =
      some ([.alloc 0, .act 3, .act 9, .act 1, .free 0], true, true) := by
  decide +kernel

/-! ## An instance of the closure under a reason (B5.6.1, B5.6.2) -/

/-- The actions `pMixed` registers in its unit, most recent first: `defer 3`, `errdefer 2`,
`defer 1`. -/
def mixedActs : List (DeferFilter × SProg TI) :=
  [(.always, opr (.act 3)), (.onError, opr (.act 2)), (.always, opr (.act 1))]

/-- The run of `pMixed` under `Ordinary` up to the entry of its unit into the closing. -/
def at13 : Option (List (StepLabel TI × SConfig TI) × SConfig TI) :=
  srunC (cfg1 ts0 (pMixed Reason.ordinary.cls)) (solo 0 13)

theorem cfg1_starts (st : TS) {p : SProg TI} (hp : p.wf [] = true) : (cfg1 st p).StartsWf := by
  intro c th h
  simp only [cfg1, SConfig.thr, sget] at h
  by_cases hc : 0 = c
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    exact ⟨p, hp, h.symm⟩
  · simp only [hc, ↓reduceIte] at h; cases h

/-- **The closure under a reason, instantiated** (B5.6.1, B5.6.2; `closure_under_reason`): the
unit of `pMixed`, left under `Ordinary`, enters its closing with the actions `Ordinary` selects
from `mixedActs` (the occurrences `0` and `2`; the `errdefer` is skipped); along the rest of the
run, the actions started for it are exactly the bodies of the selected occurrences, and its
closing item is removed. -/
theorem closure_under_reason_instance :
    ∃ tr₀ cfg th₀ B, SRun tops (cfg1 ts0 (pMixed Reason.ordinary.cls)) tr₀ cfg ∧
      cfg.thr 0 = some th₀ ∧
      th₀.kont = .closing (.unit 0) (selectActs Reason.ordinary.cls mixedActs)
        (.going (.named 0) .normal) 2 :: B ∧
      (selOcc Reason.ordinary.cls mixedActs).map (·.1) = [0, 2] ∧
      ∃ tr cfg', SRun tops cfg tr cfg' ∧ ∃ trc th, cfg'.thr 0 = some th ∧ TRun tops 0 th₀ trc th ∧
        startedOn 2 th₀ trc = (selOcc Reason.ordinary.cls mixedActs).map (·.2.2) ∧
        2 ∉ itemIds th.kont := by
  have hk : (at13.bind fun x => x.2.thr 0).map (fun th => th.kont.head?) =
      some (some (.closing (.unit 0) (selectActs Reason.ordinary.cls mixedActs)
        (.going (.named 0) .normal) 2)) := rfl
  have hf : at13.bind (fun x => (srunC x.2 (solo 0 13)).map
      fun y => (y.2.thr 0).map fun th => decide (2 ∉ itemIds th.kont)) = some (some true) := by
    decide +kernel
  have hst := cfg1_starts ts0 (p := pMixed Reason.ordinary.cls) (by decide +kernel)
  match hr : at13, hk, hf with
  | some (tr₀, cfg), hk, hf =>
    have hrun : SRun tops (cfg1 ts0 (pMixed Reason.ordinary.cls)) tr₀ cfg := srunC_sound hr
    simp only [Option.bind_some] at hk hf
    cases hth : cfg.thr 0 with
    | none => rw [hth] at hk; cases hk
    | some th₀ =>
      rw [hth, Option.map_some, Option.some.injEq] at hk
      obtain ⟨B, hB⟩ : ∃ B, th₀.kont = .closing (.unit 0) (selectActs Reason.ordinary.cls mixedActs)
          (.going (.named 0) .normal) 2 :: B := by
        cases h' : th₀.kont with
        | nil => rw [h'] at hk; cases hk
        | cons x B => rw [h', List.head?_cons, Option.some.injEq] at hk; exact ⟨B, by rw [hk]⟩
      match hr' : srunC cfg (solo 0 13), hf with
      | some (tr, cfg'), hf =>
        have hrun' := srunC_sound hr'
        obtain ⟨trc, th, k, hth', hrc, hs, -, -, hcase⟩ :=
          closure_under_reason hst hrun hth (J := []) (by rw [List.nil_append]; exact hB) hrun'
        rw [Option.map_some, Option.some.injEq, hth', Option.map_some, Option.some.injEq,
          decide_eq_true_iff] at hf
        refine ⟨tr₀, cfg, th₀, B, hrun, hth, hB, rfl, tr, cfg', hrun', trc, th, hth', hrc, ?_, hf⟩
        rcases hcase with ⟨J', hk'⟩ | ⟨-, rfl⟩
        · exfalso; apply hf
          rw [hk', itemIds_append, itemIds_closing]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        · rw [hs, List.take_length]

/-! ## The prepared alternative survives to the delivery (B5.1.3, B5.3.3) -/

/-- The edge `e1` with the discriminant of `P` written again among its closing steps. -/
def e1w : IEdge := { e1 with close := [.write 5 [7], .endUse 9] }

/-- **Discriminant preserved against discriminant corrupted before the delivery** (B5.1.3): the
kernel accepts a write of the discriminant leaf `7` of `P` after the withdrawals; `prepStable`
refuses it and admits the edge `e1`. -/
theorem corrupted_discriminant_is_refused :
    prepStable [7] (elabEdge e1) = true ∧ prepStable [7] (elabEdge e1w) = false ∧
    hobs (elabEdge e1w) = .accepted 26 := by
  decide +kernel

end Ern.ControlFlow.B5.W
