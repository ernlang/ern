import Ern.ConcurrencyModel.WitnessMutex

/-!
# Control flow corpus: the external declarations T01 to T05 (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, D.8.4, D.8.5 (HC-01) and B7.21; S2 C12, C13, C15–C18, C21, C22. A mutex whose protected authority has an empty footprint, on the reference witnesses of the mutex of S2. The only difference with them is the region of the first derivation. One context, one frame.

These are verdicts of S2 (C18): the recovery succeeds while the recorded grant is still active. The control flow model refuses it: B7.21 asks for a recorded grant that is not active, even if it covers nothing (`hollow_recovery`, `recovery_refused` in the other modules). Both results stay side by side.

* T01, `prefix_ok`; T02, `two_active_grants`; T03, `unlock_releases_the_recorded_grant_only`; T04, `encapsulated`; T05, `retained_borrow_blocks_recovery`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.External.HC01

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {pm : ProviderMeta}

/-- `guarded := derive(root_T, Modify, ∅)`, authority 2 (O1). -/
def e1 : SC := m0.set (deriveEff (m0.view 0) 1 [] .modify)
/-- `store(guarded, slot)` (O8). -/
def e2 : SC := storeEffC e1 0 2 1
/-- First `acquire(e)` by context 0 (C16): the grant, authority 3, held by frame 0. -/
def e3 : SC := deriveSyncEff e2 0 2
/-- The registry recording the grant 3. -/
def reg3 : SyncReg := [⟨2, some 3⟩]
/-- Second `acquire(e)` by context 0 after the recovery: the grant, authority 4. -/
def e4 : SC := deriveSyncEff e3 0 2
/-- The registry recording the grant 4. -/
def reg4 : SyncReg := [⟨2, some 4⟩]

/-- The prefix is `ok` step by step: O1 over the empty region, O8, `newMutex` (C13), `acquire`
(C16), then `resetLock` (C18.1–C18.4) **while the grant 3 is active**, then a second `acquire`.
The kernel state is unchanged by the recovery; the registry returns to `grant = none`. -/
theorem prefix_ok :
    opStepC kMutex.toK (.derive 1 [] .modify) 0 m0 (.ok e1) ∧
    opStepC kMutex.toK (.store 2 1) 0 e1 (.ok e2) ∧
    NewMutexOk kMutex.toK mutexLayout [] e2 [] 0 2 (e2, regFree) ∧
    AcquireOk kMutex mutexLayout e2 regFree 0 0 (e3, reg3) ∧
    e3.flat.Active 3 ∧
    ResetLockPre mutexLayout e3 reg3 0 0 ∧
    LStep kMutex mutexLayout (.resetLock 0 0) (e3, reg3, []) (e3, regFree, []) ∧
    AcquireOk kMutex mutexLayout e3 regFree 0 0 (e4, reg4) :=
  ⟨⟨_, .ok (by decide), rfl⟩, (.ok (by decide)), ⟨by decide, rfl⟩,
    ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩, by decide,
    ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide⟩,
    .resetLock (st' := (e3, regFree)) ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide,
      by decide, rfl⟩,
    ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩⟩

/-- State after the second acquisition: the two grants 3 and 4 are both active, both hold own mode
`Modify` with origin `guarded` and an empty footprint; `I1` holds; `GrantDiscipline` holds for the
registry that records only the grant 4, and held before the second acquisition with the registry
at `grant = none` while the grant 3 was active. -/
theorem two_active_grants :
    e4.flat.Active 3 ∧ e4.flat.Active 4 ∧ e4.flat.afp 3 = [] ∧ e4.flat.afp 4 = [] ∧
    2 ∈ e4.flat.ancs 3 ∧ 2 ∈ e4.flat.ancs 4 ∧ I1 e4.flat ∧ GrantDiscipline e4 reg4 ∧
    GrantDiscipline e3 regFree ∧ NoCoveringDesc e4 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold GrantDiscipline; decide, by unfold GrantDiscipline; decide, by decide⟩

/-- `unlock(e)` after the second acquisition (C17) releases the recorded grant 4, not the grant 3:
the registry returns to `grant = none` a second time while the grant 3 is still active. The grant 3
can only end by an ordinary release (O3). -/
theorem unlock_releases_the_recorded_grant_only :
    UnlockOk mutexLayout e4 reg4 0 0 (prospectiveUnlock e4 0 4, regFree) ∧
    (prospectiveUnlock e4 0 4).flat.Active 3 ∧ ¬ (prospectiveUnlock e4 0 4).flat.Active 4 ∧
    GrantDiscipline (prospectiveUnlock e4 0 4) regFree :=
  ⟨⟨⟨2, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩, by decide,
    by decide, by unfold GrantDiscipline; decide⟩

/-- The whole script is an `EncapsulatedTrace`: the six requirements of C22 hold at every step,
recovery included (C22.6 exempts the subject `guarded` of the recovered entry). -/
theorem encapsulated : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    [.kernel 0 (.derive 1 [] .modify), .kernel 0 (.store 2 1), .newMutex 0 2, .acquire 0 0,
     .resetLock 0 0, .acquire 0 0]
    (e4, reg4, []) :=
  .cons ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩ (.kernel prefix_ok.1) <|
  .cons ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩ (.kernel prefix_ok.2.1) <|
  .cons ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩
    (.newMutex (st' := (e2, regFree)) prefix_ok.2.2.1) <|
  .cons ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩
    (.acquire (st' := (e3, reg3)) prefix_ok.2.2.2.1) <|
  .cons ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩
    prefix_ok.2.2.2.2.2.2.1 <|
  .cons ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩
    (.acquire (st' := (e4, reg4)) prefix_ok.2.2.2.2.2.2.2) .nil

/-! ## Twin: the acquisition goes through a retained `Observe` borrow of the mutex value -/

/-- `o := derive(root_M, Observe, {slot, lock})`, authority 3, kept by frame 0 (O1): the borrow of
the mutex value that a guard would retain. -/
def f3 : SC := e2.set (deriveEff (e2.view 0) 0 [1, 2] .observe)
/-- `acquire(e)` by context 0 (C16): the grant, authority 4, with an empty footprint. -/
def f4 : SC := deriveSyncEff f3 0 2
/-- The registry recording the grant 4. -/
def regF : SyncReg := [⟨2, some 4⟩]

/-- **While the borrow `o` of the mutex value is active, `resetLock` is rejected, even though the
protected footprint is empty.** Single cause: C18.1 fails, because `root_M` no longer has
effective `Modify` over `slot`; C18.2 (vacuous), C18.3 and C18.4 hold. Positive twin:
`prefix_ok`, where no such borrow is retained. -/
theorem retained_borrow_blocks_recovery :
    opStepC kMutex.toK (.derive 0 [1, 2] .observe) 0 e2 (.ok f3) ∧
    AcquireOk kMutex mutexLayout f3 regFree 0 0 (f4, regF) ∧
    f4.flat.Active 4 ∧ f4.flat.afp 4 = [] ∧
    ¬ (f4.view 0).ExercisableAt 2 .modify ∧ NoCoveringDesc f4 2 ∧
    OptP (ControlOf mutexLayout f4 ⟨2, some 4⟩) (fun ctl => f4.flat.Usable ctl ∧ isLeaf f4.P ctl)
      False ∧
    CtrlRight mutexLayout f4 ⟨2, some 4⟩ (f4.view 0).top ∧
    ResetLockOutcome mutexLayout f4 regF 0 0 .reject :=
  ⟨⟨_, .ok (by decide), rfl⟩, ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩, by decide, by decide,
    by decide, by decide, by decide, by decide, .reject (by unfold ResetLockPre; decide)⟩

end Ern.Corpus.ControlFlow.External.HC01
