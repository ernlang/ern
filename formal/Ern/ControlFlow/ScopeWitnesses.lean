import Ern.ControlFlow.ScopeToy
import Ern.ControlFlow.ScopeActions
import Ern.ControlFlow.ScopeRegister

/-!
# Structured control: execution witnesses on the toy interface

Witnesses for block B2 of the control flow design text (B2.4.1, B2.5.1, B2.6.1, B2.7.1 to B2.7.3,
B2.8.1), computed by the executor of `ScopeToy` and checked by the kernel; every computed run is a
run of the structured machine (`srunC_sound`).

* An action whose request is not enabled: the closing waits, nothing else happens; its enabled
  twin completes the closing (B2.7.2).
* An action that traps: no other action starts, the terminal request is never emitted (B2.4.1,
  B2.7.2); with two contexts, the second, in front of an enabled request, makes no more steps,
  and advances in the twin without trap.
* Three units left by a transfer, the outermost with an action that creates and frees a unit `V`:
  the frees are `U3`, `U2`, `V`, `U1` (B2.6.1, B2.8.1).
* A registration site skipped by a transfer, mixed filters, two nested loops (B2.5.1, B2.7.1 to
  B2.7.3).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.Toy

/-! ## Programs -/

/-- The allocation request of a scope. -/
def al : ReqOf TI .plain := pr .alloc

/-- A scope binding `x` to its unit, which traps if the allocation fails. -/
def sc (x : Nat) (b : SProg TI) : SProg TI := .scope al x .trap b

/-- A statement issuing the plain toy request `r`, which traps if it fails. -/
def opr (r : TReq) (h : tkind r = .plain := by rfl) : SProg TI :=
  .op (fun _ => pr r h) (fun _ => 0) none .trap

/-! ## Reading a reached configuration -/

/-- The context `c` is in front of a request that is rejected or not enabled. -/
def blockedHead (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.head tops with
    | .req r _ =>
      match tres r cfg.st with
      | .reject => true
      | .notEnabled => true
      | _ => false
    | _ => false
  | none => false

/-- The context `c` is in front of a request with a successful step. -/
def enabledHead (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.head tops with
    | .req r _ =>
      match tres r cfg.st with
      | .ok _ => true
      | _ => false
    | _ => false
  | none => false

/-- The context `c` has finished. -/
def finishedHead (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.head tops with
    | .finished => true
    | _ => false
  | none => false

/-- The context `c` has trapped. -/
def trappedAt (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th => th.trapped
  | none => false

theorem blockedHead_stuck {cfg : SConfig TI} {c : Nat} (h : blockedHead cfg c = true)
    {l : StepLabel TI} {cfg' : SConfig TI} (hl : l.ctx = c) : ¬ SStep tops cfg l cfg' := by
  unfold blockedHead at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hh : th.head tops with
    | req r hd =>
      rw [hh] at h
      refine blocked_no_step hth hh (fun _ => ?_) hl
      cases hr : tres r cfg.st with
      | reject => exact .inl ⟨hr, trivial⟩
      | notEnabled => exact .inr ⟨hr, trivial⟩
      | ok _ => simp only [hr] at h; cases h
      | fail => simp only [hr] at h; cases h
    | ctl => rw [hh] at h; cases h
    | finished => rw [hh] at h; cases h
    | trapped => rw [hh] at h; cases h
    | unresolved => rw [hh] at h; cases h

theorem trappedAt_some {cfg : SConfig TI} {c : Nat} (h : trappedAt cfg c = true) :
    cfg.SomeTrapped := by
  unfold trappedAt at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th => rw [hth] at h; exact ⟨c, th, hth, h⟩

/-- A configuration where a context has trapped has no run but the empty one (B2.4.1). -/
theorem srun_trapped {S : ScopeOps TI} {cfg cfg' : SConfig TI}
    {tr : List (StepLabel TI × SConfig TI)} (ht : cfg.SomeTrapped) (hr : SRun S cfg tr cfg') :
    tr = [] := by
  cases hr with
  | nil => rfl
  | cons hs _ => exact absurd hs (trap_global ht)

/-! ## A waiting action and its enabled twin (B2.7.2) -/

/-- A scope whose action issues a request that is never enabled. -/
def pBlocked : SProg TI := sc 1 (.defer .always (opr (.blocked 5)))

/-- Its twin, whose action is enabled. -/
def pEnabled : SProg TI := sc 1 (.defer .always (opr (.act 5)))

/-- **A waiting action** (B2.7.2): the closing of the unit stops at its action, never enabled: the
context has no step, neither the end of the closing nor the terminal request of the unit. -/
theorem witness_blocked_action :
    ∃ tr cfg', SRun tops (cfg1 ts0 pBlocked) tr cfg' ∧ cfg'.st.log = [.alloc 0] ∧
      ∀ l cfg'', l.ctx = 0 → ¬ SStep tops cfg' l cfg'' := by
  have h : (srunC (cfg1 ts0 pBlocked) (solo 0 4)).map (fun x => (x.2.st.log, blockedHead x.2 0))
      = some ([.alloc 0], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pBlocked) (solo 0 4), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, fun _ _ hl => blockedHead_stuck h.2 hl⟩

/-- **Its enabled twin** (B2.7.2): the action runs, the unit is freed, the context finishes. -/
theorem witness_enabled_twin :
    ∃ tr cfg', SRun tops (cfg1 ts0 pEnabled) tr cfg' ∧
      cfg'.st.log = [.alloc 0, .act 5, .free 0] ∧ finishedHead cfg' 0 = true := by
  have h : (srunC (cfg1 ts0 pEnabled) (solo 0 10)).map (fun x => (x.2.st.log, finishedHead x.2 0))
      = some ([.alloc 0, .act 5, .free 0], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pEnabled) (solo 0 10), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-! ## A trapping action (B2.4.1, B2.7.2) -/

/-- A scope with two actions; the last registered, run first, fails and traps. -/
def pTrap : SProg TI :=
  sc 1 (.seq (.defer .always (opr (.act 7))) (.defer .always (opr (.failing 6))))

/-- **A trapping action** (B2.4.1, B2.7.2): the first action run traps; the other action never
starts and the terminal request of the unit is never emitted: the configuration has no run but
the empty one. -/
theorem witness_trapping_action :
    ∃ tr cfg', SRun tops (cfg1 ts0 pTrap) tr cfg' ∧ cfg'.st.log = [.alloc 0] ∧
      cfg'.SomeTrapped ∧ ∀ tr' cfg'', SRun tops cfg' tr' cfg'' → tr' = [] := by
  have h : (srunC (cfg1 ts0 pTrap) (solo 0 8)).map (fun x => (x.2.st.log, trappedAt x.2 0))
      = some ([.alloc 0], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pTrap) (solo 0 8), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have ht := trappedAt_some h.2
    exact ⟨tr, cfg', srunC_sound hr, h.1, ht, fun _ _ hr' => srun_trapped ht hr'⟩

/-- Two contexts: the first runs `p`, the second issues the enabled request `act 9`. -/
def cfg2 (p : SProg TI) : SConfig TI := ⟨ts0, [(0, SThread.start p), (1, SThread.start (opr (.act 9)))]⟩

/-- The twin of `pTrap` without trap. -/
def pNoTrap : SProg TI :=
  sc 1 (.seq (.defer .always (opr (.act 7))) (.defer .always (opr (.act 6))))

/-- **The trap is global** (B2.4.1): the first context traps during a deferred action; the second
is in front of an enabled request and makes no more steps: the configuration has no run but the
empty one. -/
theorem witness_trap_two_contexts :
    ∃ tr cfg', SRun tops (cfg2 pTrap) tr cfg' ∧ cfg'.st.log = [.alloc 0] ∧
      trappedAt cfg' 0 = true ∧ enabledHead cfg' 1 = true ∧
      ∀ tr' cfg'', SRun tops cfg' tr' cfg'' → tr' = [] := by
  have h : (srunC (cfg2 pTrap) (solo 0 8)).map
      (fun x => (x.2.st.log, trappedAt x.2 0, enabledHead x.2 1))
      = some ([.alloc 0], true, true) := by decide +kernel
  match hr : srunC (cfg2 pTrap) (solo 0 8), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have ht := trappedAt_some h.2.1
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2.1, h.2.2, fun _ _ hr' => srun_trapped ht hr'⟩

/-- **Its twin without trap**: both actions run, the unit is freed, and the second context
advances. -/
theorem witness_no_trap_two_contexts :
    ∃ tr cfg', SRun tops (cfg2 pNoTrap) tr cfg' ∧
      cfg'.st.log = [.alloc 0, .act 6, .act 7, .free 0, .act 9] ∧
      finishedHead cfg' 0 = true ∧ finishedHead cfg' 1 = true := by
  have h : (srunC (cfg2 pNoTrap) (solo 0 17 ++ solo 1 3)).map
      (fun x => (x.2.st.log, finishedHead x.2 0, finishedHead x.2 1))
      = some ([.alloc 0, .act 6, .act 7, .free 0, .act 9], true, true) := by decide +kernel
  match hr : srunC (cfg2 pNoTrap) (solo 0 17 ++ solo 1 3), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2.1, h.2.2⟩

/-! ## The exit path (B2.6.1, B2.8.1) -/

/-- Three units `U1`, `U2`, `U3` left by a transfer out of the block `0`; `U1` has an action that
creates and frees a unit `V`. -/
def pExit : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .always (sc 9 .skip)) (sc 2 (sc 3 (.xfer (.named 0) .normal)))))

/-- The identities of a control state are distinct and below its next one, along any run of its
context. -/
theorem idsOk_trun {S : ScopeOps TI} {c : Nat} :
    ∀ {th th' : SThread TI} {tr : List (StepLabel TI × SThread TI)}, TRun S c th tr th' →
      IdsOk th → IdsOk th'
  | _, _, _, .nil, h => h
  | _, _, _, .cons hs hr, h => idsOk_trun hr (idsOk_step hs h).1

theorem idsOk_start (p : SProg TI) : IdsOk (SThread.start p) :=
  ⟨List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Nat.zero_lt_one
    · cases hi⟩

/-- The exit items of a control state in front of a transfer to `t`, as unit roots. -/
def exitUnits (cfg : SConfig TI) (c : Nat) (t : Target) : Option (List Nat) :=
  (cfg.thr c).map fun th => unitsOf (exitItems t th.kont)

/-- The context `c` is in front of a transfer to `t` of class `cls`. -/
def xferAt (cfg : SConfig TI) (c : Nat) (t : Target) (cls : ExitClass) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.focus with
    | .xfer t' cls' => decide (t' = t) && decide (cls' = cls)
    | _ => false
  | none => false

theorem xferAt_focus {cfg : SConfig TI} {c : Nat} {t : Target} {cls : ExitClass} {th : SThread TI}
    (hth : cfg.thr c = some th) (h : xferAt cfg c t cls = true) : th.focus = .xfer t cls := by
  unfold xferAt at h
  rw [hth] at h
  dsimp only at h
  revert h
  cases th.focus with
  | xfer t' cls' =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  | run _ => intro h; cases h
  | ret => intro h; cases h

/-- The forms of well-formedness at the start of a well-formed program. -/
theorem cfg1_forms (st : TS) {p : SProg TI} (hp : p.wf [] = true) : (cfg1 st p).AllForms WfP := by
  intro c th h
  simp only [cfg1, SConfig.thr, sget] at h
  by_cases hc : 0 = c
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    subst h; exact forms_start hp
  · simp only [hc, ↓reduceIte] at h; cases h

/-- **The exit path** (B2.6.1, B2.8.1), the mandatory witness. The run reaches the transfer out of
the block `0` with the premises of `exit_path`: the forms of well-formedness, distinct identities,
and the exit units `U3`, `U2`, `U1` (roots 2, 1, 0). The whole run frees `U3`, `U2`, then `V`
(root 3), created by the action of `U1`, then `U1`: the frees are `U3`, `U2`, `V`, `U1`. -/
theorem witness_exit_path :
    (∃ tr cfg' th, SRun tops (cfg1 ts0 pExit) tr cfg' ∧ cfg'.thr 0 = some th ∧
      th.focus = .xfer (.named 0) .normal ∧ Forms WfP th ∧ IdsOk th ∧
      unitsOf (exitItems (.named 0) th.kont) = [2, 1, 0]) ∧
    ∃ tr cfg', SRun tops (cfg1 ts0 pExit) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .alloc 1, .alloc 2, .free 2, .free 1, .alloc 3, .free 3, .free 0] := by
  refine ⟨?_, ?_⟩
  · have h : (srunC (cfg1 ts0 pExit) (solo 0 8)).map
        (fun x => (xferAt x.2 0 (.named 0) .normal, exitUnits x.2 0 (.named 0)))
        = some (true, some [2, 1, 0]) := by decide +kernel
    match hr : srunC (cfg1 ts0 pExit) (solo 0 8), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have hrun := srunC_sound hr
      cases hth : cfg'.thr 0 with
      | none => simp only [exitUnits, hth, Option.map_none] at h; cases h.2
      | some th =>
        have hfo := xferAt_focus hth h.1
        simp only [exitUnits, hth, Option.map_some, Option.some.injEq] at h
        have hF : Forms WfP th :=
          allForms_run wfP_pred hrun (cfg1_forms ts0 (by decide +kernel)) 0 th hth
        have hI : IdsOk th := by
          obtain ⟨trc, th', hth', hrc, -⟩ := srun_thr (c := 0) hrun (th := SThread.start pExit) rfl
          rw [hth] at hth'; cases hth'
          exact idsOk_trun hrc (idsOk_start _)
        exact ⟨tr, cfg', th, hrun, hth, hfo, hF, hI, h.2⟩
  · have h : (srunC (cfg1 ts0 pExit) (solo 0 25)).map (fun x => (finishedHead x.2 0, x.2.st.log))
        = some (true, [.alloc 0, .alloc 1, .alloc 2, .free 2, .free 1, .alloc 3, .free 3, .free 0]) := by
      decide +kernel
    match hr : srunC (cfg1 ts0 pExit) (solo 0 25), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-! ## Registration (B2.5.1, B2.7.1 to B2.7.3) -/

/-- A registration site skipped by a transfer out of the block `0`. -/
def pSkip : SProg TI :=
  .block 0 (.seq (.defer .always (opr (.act 1)))
    (.seq (.xfer (.named 0) .normal) (.defer .always (opr (.act 2)))))

/-- **A skipped site** (B2.7.1): the site after the transfer is not reached; its action is neither
registered nor run, the other one runs. -/
theorem witness_skipped_site :
    ∃ tr cfg', SRun tops (cfg1 ts0 pSkip) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.act 1] := by
  have h : (srunC (cfg1 ts0 pSkip) (solo 0 15)).map (fun x => (finishedHead x.2 0, x.2.st.log))
      = some (true, [.act 1]) := by decide +kernel
  match hr : srunC (cfg1 ts0 pSkip) (solo 0 15), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-- Three actions of mixed filters, `defer 1`, `errdefer 2`, `defer 3`, in a unit left by a
transfer of class `cls`. -/
def pMixed (cls : ExitClass) : SProg TI :=
  .block 0 (sc 1 (.seq (.seq (.defer .always (opr (.act 1)))
    (.seq (.defer .onError (opr (.act 2))) (.defer .always (opr (.act 3)))))
    (.xfer (.named 0) cls)))

/-- **Mixed filters** (B2.7.2): on a normal exit, the actions `3` then `1` run, in reverse
registration order, and the error action is skipped; on an error exit, `3`, `2`, `1` run; then
the unit is freed. -/
theorem witness_mixed_filters :
    (∃ tr cfg', SRun tops (cfg1 ts0 (pMixed .normal)) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .act 3, .act 1, .free 0]) ∧
    ∃ tr cfg', SRun tops (cfg1 ts0 (pMixed .error)) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .act 3, .act 2, .act 1, .free 0] := by
  refine ⟨?_, ?_⟩
  · have h : (srunC (cfg1 ts0 (pMixed .normal)) (solo 0 26)).map
        (fun x => (finishedHead x.2 0, x.2.st.log))
        = some (true, [.alloc 0, .act 3, .act 1, .free 0]) := by decide +kernel
    match hr : srunC (cfg1 ts0 (pMixed .normal)) (solo 0 26), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩
  · have h : (srunC (cfg1 ts0 (pMixed .error)) (solo 0 30)).map
        (fun x => (finishedHead x.2 0, x.2.st.log))
        = some (true, [.alloc 0, .act 3, .act 2, .act 1, .free 0]) := by decide +kernel
    match hr : srunC (cfg1 ts0 (pMixed .error)) (solo 0 30), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-- A loop whose iterations register the action `n`, and go on while the root of the unit they
create is below `m`. -/
def lp (n m x : Nat) (body : SProg TI) : SProg TI :=
  .loop (.seq (.defer .always (opr (.act n)))
    (.seq body (sc x (.ite (fun e => decide (e x < m)) (.xfer .next .normal) (.xfer .brk .normal)))))

/-- Two nested loops: the inner one registers `200` at each iteration, the outer one `100`. -/
def pNested : SProg TI := lp 100 5 1 (lp 200 3 2 .skip)

/-- **Two nested loops** (B2.5.1, B2.7.1): each iteration starts from an empty list of actions and
runs its own action once, at its closing: four inner iterations (roots 0 to 3), the first outer
iteration closes; one inner iteration (root 5), the second outer iteration closes. -/
theorem witness_nested_loops :
    ∃ tr cfg', SRun tops (cfg1 ts0 pNested) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .free 0, .act 200, .alloc 1, .free 1, .act 200, .alloc 2, .free 2,
        .act 200, .alloc 3, .free 3, .act 200, .alloc 4, .free 4, .act 100, .alloc 5, .free 5,
        .act 200, .alloc 6, .free 6, .act 100] := by
  have h : (srunC (cfg1 ts0 pNested) (solo 0 122)).map (fun x => (finishedHead x.2 0, x.2.st.log))
      = some (true, [.alloc 0, .free 0, .act 200, .alloc 1, .free 1, .act 200, .alloc 2, .free 2,
        .act 200, .alloc 3, .free 3, .act 200, .alloc 4, .free 4, .act 100, .alloc 5, .free 5,
        .act 200, .alloc 6, .free 6, .act 100]) := by decide +kernel
  match hr : srunC (cfg1 ts0 pNested) (solo 0 122), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-- The programs of the witnesses are well-formed and their deferred actions are at the level of
the statements of an activation (B2.6.1, B2.7.3). -/
theorem witness_programs_wf :
    pBlocked.wf [] = true ∧ pEnabled.wf [] = true ∧ pTrap.wf [] = true ∧ pNoTrap.wf [] = true ∧
    pExit.wf [] = true ∧ pSkip.wf [] = true ∧ (pMixed .normal).wf [] = true ∧
    (pMixed .error).wf [] = true ∧ pNested.wf [] = true ∧
    pBlocked.deferTop = true ∧ pEnabled.deferTop = true ∧ pTrap.deferTop = true ∧
    pNoTrap.deferTop = true ∧ pExit.deferTop = true ∧ pSkip.deferTop = true ∧
    (pMixed .normal).deferTop = true ∧ (pMixed .error).deferTop = true ∧
    pNested.deferTop = true := by
  decide +kernel

end Ern.ControlFlow.Toy
