import Ern.ConcurrencyModel.WitnessSafeShared
import Ern.ControlFlow.B5.ClosureWitnesses
import Ern.ControlFlow.B7.R1M
import Ern.ControlFlow.B7.WitEnv
import Ern.ControlFlow.EvalWitnesses
import Ern.Corpus.ConcurrencyMutex
import Ern.Corpus.S3HC

/-!
# Adversarial cases of the control flow candidate, several contexts (exploratory test module)

Cases `S3-HC-04` and `S3-HC-11` to `S3-HC-16`. The control flow candidate is not validated: its
clauses (`B…`) only name what an exploratory predicate encodes. No statement of this module is an
admission verdict of Spec 3, and an admitted trace of the concurrency model is not an accepted plan.
No model module imports this file.

Each assertion has one of two natures:

* **A**: a verdict of the inherited machine, `S1` for
  `specs/ERN_Memory_Model_Specification_v0.1.md` and `C…` for the clauses of
  `specs/ERN_Concurrency_Model_Specification_v0.1.md`. A mutex state is reached by an
  `EncapsulatedTrace` from `(m0, [], [])` under `kMutex`; an effect function names a state and does
  not prove that it is reached. A refused request extends no trace;
* **B**: the value of an existing exploratory predicate, or a run of the toy instance `Toy.TI` of
  the structured machine; the docstring names it (« as encoded by »).

| Target | Nature |
|---|---|
| `HC04` | A (orders, read), B (`EObs`) |
| `HC11` | A; B in `HC11_marks` (toy instance) |
| `HC12A`, `HC12B` | A, B (`r1mSpawnVal` and its parts) |
| `HC13` | A, B (`r1mSpawnVal` and its parts) |
| `HC14` | A, B (`NoBlockingAnchor`) |
| `HC15` | B (toy instance) |
| `HC16` | A; B in `HC16_marks` (toy instance) |

Where the cause of a refusal is stated, the fields of the model precondition that fail are listed;
each list is empty exactly when the precondition holds. Every conclusion is about the witness named
in its statement.
-/

set_option autoImplicit false

namespace Ern.Corpus.S3HCC

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.Corpus.S3HC (failing failing_nil releaseFails readFails)

variable {pm : ProviderMeta}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## Tools -/

/-- The contract of the reference mutex, as a contract of S1 §48. -/
abbrev km : K := kMutex.toK

/-- Proves `EncapStep` on concrete states (C22). -/
macro "encap" : tactic =>
  `(tactic| exact ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩)

/-- Names of precondition fields: those of the model structures `TermPre` (C7), `SpawnValPre`
(C4, C5) and `ValTransferPre` (C5). -/
inductive CField where
  | nonInitial | initialOnly | hasParent | anchors | origins | notPinned | anchorOrderHeld
  | creatorLive | params | localsOK | freshDst | transfers | paramsApart | paramsAtYield
  | anchorOrder | dstUsableAfter | originHidden
  | srcUsable | dstUsable | srcRight | sameShape | srcInit | dstUninit | disjoint
  | noOutsideDerived | depsValid | noSelfLock
deriving DecidableEq, Repr

/-- The failing fields of `TermPre` (C7). -/
def termFails (s : SC) (c : Nat) : List CField :=
  failing [(.nonInitial, decide (c ≠ 0)), (.initialOnly, decide ((s.stk c).length = 1)),
    (.hasParent, decide (OptP (s.ctxParent c) (fun p => p ∈ s.frames ∧ p ∉ s.stk c) False)),
    (.anchors, decide (∀ q ∈ List.range s.P.length,
      ({ s.view c with F := (s.view c).F.tail } : S3).Usable q →
      ∀ x ∈ s.D q, firstSurv (s.view c) (s.view c).F.tail (x :: (s.view c).ancs x) ≠ none)),
    (.origins, decide (∀ a ∈ List.range s.A.length, Survives (s.view c) (s.view c).F.tail a →
      (s.view c).org a ≠ none →
      firstSurv (s.view c) (s.view c).F.tail ((s.view c).ancs a) ≠ none)),
    (.notPinned, decide (∀ q ∈ List.range s.P.length, (s.view c).Usable q →
      ¬ ({ s.view c with F := (s.view c).F.tail } : S3).Usable q →
      ∀ l ∈ footprint s.P q, (s.view c).pin l = false ∧ ¬ km.Pinned l)),
    (.anchorOrderHeld, decide (AnchorOrderHeldC (termEffC s c)))]

/-- `termFails` is `TermPre` (C7) field by field. -/
theorem termFails_nil {s : SC} {c : Nat} : TermPre km s c ↔ termFails s c = [] := by
  simp only [termFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, _⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- The failing fields of `SpawnValPre` (C4, C5). -/
def spawnValFails (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    List CField :=
  failing [(.creatorLive, decide (s.stk c ≠ [])),
    (.params, decide (∀ a ∈ ps, OptP ((s.view c).A[a]?) (fun y => y.active = true ∧
      y.holder = .frame (s.view c).top ∧ y.origin ≠ none) False)),
    (.localsOK, decide (ShapeOK s.P.length ls.toShape)),
    (.freshDst, decide (∀ v ∈ vs, FreshRootLocal s ls v.2)),
    (.transfers, decide
      (ValTransfersPre km (spawnValEff s c ps ls vs).flat c (spawnCreate s c ls) vs)),
    (.paramsApart, decide (∀ a ∈ ps, ∀ v ∈ vs, ∀ l ∈ (s.view c).afp a, l ∉ footprint s.P v.1)),
    (.paramsAtYield, decide (∀ a ∈ ps,
      OptP (((transfersEff c (spawnCreate s c ls) vs).view c).A[a]?) (fun y => y.active = true ∧
        y.holder = .frame ((transfersEff c (spawnCreate s c ls) vs).view c).top ∧
        y.origin ≠ none) False)),
    (.anchorOrder, decide (AnchorOrderC (spawnValEff s c ps ls vs))),
    (.dstUsableAfter, decide (∀ v ∈ vs, (spawnValEff s c ps ls vs).flat.Usable v.2)),
    (.originHidden, decide
      (∀ p ∈ ps, ParamOriginHidden ((spawnValEff s c ps ls vs).view s.C.length) p)),
    (.anchorOrderHeld, decide (AnchorOrderHeldC (spawnValEff s c ps ls vs)))]

/-- `spawnValFails` is `SpawnValPre` (C4, C5) field by field. -/
theorem spawnValFails_nil {s : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}
    {vs : List (Nat × Nat)} : SpawnValPre km s c ps ls vs ↔ spawnValFails s c ps ls vs = [] := by
  simp only [spawnValFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, l⟩ => ⟨a, b, c, d, e, f, g, h, i, j, l, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j, l, _⟩ => ⟨a, b, c, d, e, f, g, h, i, j, l⟩⟩

/-- The failing fields of `ValTransferPre` (C5): the transfer of `src` to `dst` by `c` in the
state `t` of the phase Transfer, `fin` being the final state of the request. -/
def transferFails (fin : S3) (t : SC) (c src dst : Nat) : List CField :=
  failing [(.srcUsable, decide ((t.view c).Usable src)),
    (.dstUsable, decide ((t.view c).Usable dst)),
    (.srcRight, decide (HasRight (t.view c) .modify src)),
    (.sameShape, decide (SameShape (t.view c).P src dst)),
    (.srcInit, decide (∀ l ∈ footprint (t.view c).P src, (t.view c).I l = .init)),
    (.dstUninit, decide (∀ l ∈ footprint (t.view c).P dst, (t.view c).I l = .uninit)),
    (.disjoint, decide (¬ overlap (t.view c).P src dst)),
    (.noOutsideDerived, decide (∃ g ∈ List.range (t.view c).A.length,
      Grounds (t.view c) .modify src g ∧ ∀ j ∈ List.range (t.view c).A.length,
        ActiveDerivedOutside (t.view c) src j → RightChain (t.view c) g j)),
    (.notPinned, decide (∀ l ∈ footprint (t.view c).P src,
      ¬ km.Pinned l ∧ (t.view c).pin l = false)),
    (.depsValid, decide (∀ x ∈ movedDeps (t.view c) src, (t.view c).Active x)),
    (.noSelfLock, decide (∀ j ∈ List.range (t.view c).A.length,
      OptP ((t.view c).A[j]?) (fun y => heldIn (t.view c).P src y.holder) False →
        ¬ SelfLock fin j))]

/-- `transferFails` is `ValTransferPre` (C5) field by field. -/
theorem transferFails_nil {fin : S3} {t : SC} {c src dst : Nat} :
    ValTransferPre km fin t c src dst ↔ transferFails fin t c src dst = [] := by
  simp only [transferFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, l⟩ => ⟨a, b, c, d, e, f, g, h, i, j, l, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j, l, _⟩ => ⟨a, b, c, d, e, f, g, h, i, j, l⟩⟩

/-- Origin, holder, activity and footprint of the authority `a`. -/
def auC (s : SC) (a : Nat) : Option (Option Nat × Holder × Bool × List Nat) :=
  (s.flat.A[a]?).map fun y => (y.origin, y.holder, y.active, y.footprint)

/-- The locals of the created context in the by-value moves of the mutex: a root (place 4) and its
two leaves (5, 6), the shape of `M`. -/
def lsM : LocalShape := [(none, 0), (some 4, 0), (some 4, 0)]

/-! ## Two deferred marks of the toy instance -/

section Marks

open Ern.ControlFlow Ern.ControlFlow.Toy

/-- A unit whose block registers two actions of filter `always`, the mark `a` first, then the mark
`b`. -/
def marks (a b : Nat) : SProg TI :=
  sc 1 (.seq (.defer .always (opr (.act a))) (.defer .always (opr (.act b))))

/-- The log of the run of `marks a b` alone, and whether the context has finished. -/
def marksRun (a b : Nat) : Option (List TEv × Bool) :=
  (srunC (cfg1 ts0 (marks a b)) (solo 0 17)).map fun x => (x.2.st.log, finishedHead x.2 0)

end Marks

/-! ## S3-HC-04: the weak exchange whose failure is not the comparison -/

section Case04

open Ern.ControlFlow
open Ern.ControlFlow.B2.Lot14 (lf st)

/-- **S3-HC-04**, orders, observations and deferred read (S1 §66, §67; C37–C40; B1.4.6–B1.4.8).

A, orders: success `relaxed` with failure `acquire` is legal; success `relaxed` with failure
`release` is not (C40). Each order is checked in its own row: the legal pair has a failure order
that its success order does not have to dominate.

B, as encoded by `EObs`: with the legal pair of orders, the failure with the expected value 1 is an
observation of the weak contract and not of the strong one; the success with 1 and the failure
with 0 are observations of both. `EObs` ignores the two orders: these six assertions do not test
their legality. The strength is a parameter of the contract.

A, deferred read: the read of a local `x` that is not initialized is `reject` on the
initialization of §66.1 alone. Twin: `x` written, then read. The link between the three branches
and a closure is not represented. -/
theorem HC04 :
    (CasOrdersOK .relaxed .acquire ∧ ¬ CasOrdersOK .relaxed .release) ∧
    ((∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .relaxed .acquire 1 0),
        o.1 = (1, false)) ∧
      (¬ ∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .relaxed .acquire 1 0),
        o.1 = (1, false)) ∧
      (∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .relaxed .acquire 1 0),
        o.1 = (1, true)) ∧
      (∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .relaxed .acquire 1 0),
        o.1 = (1, true)) ∧
      (∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .relaxed .acquire 1 0),
        o.1 = (0, false)) ∧
      ∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .relaxed .acquire 1 0),
        o.1 = (0, false)) ∧
    B4.obs [.enter [] [lf], .read 0 [0]] = .stopped 1 .reject ∧
    B4.obs [.enter [] [lf]] = .accepted 1 ∧
    readFails (st [.enter [] [lf]]) 0 [0] = [.init] ∧
    B4.obs [.enter [] [lf], .write 0 [0], .read 0 [0]] = .accepted 3 := by
  refine ⟨⟨by decide, by decide⟩, ⟨
    ⟨⟨(1, false), Or.inr (by decide : (1 : Nat) < 2), fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h⟩, rfl⟩, ?_,
    ⟨⟨(1, true), Or.inr (by decide : (1 : Nat) < 2), fun _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    ⟨⟨(1, true), Or.inr (by decide : (1 : Nat) < 2), fun _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    ⟨⟨(0, false), Or.inr (by decide : (0 : Nat) < 2), fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h⟩, rfl⟩,
    ⟨⟨(0, false), Or.inr (by decide : (0 : Nat) < 2), fun h => Bool.noConfusion h,
      fun _ h => absurd h (by decide)⟩, rfl⟩⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rintro ⟨o, e⟩
  have h : o.1.2 = true := o.2.2.2 rfl (congrArg Prod.fst e)
  rw [e] at h
  cases h

end Case04

/-! ## S3-HC-11: the recovery registered on the wrong side of an acquired grant -/

section Case11

/-- `u` (2): `Modify` on the empty footprint, derived from the root 1 of `T`. -/
def e1 : SC := m0.set (deriveEff (m0.view 0) 1 [] .modify)
/-- `u` stored in `slot` (O8). -/
def e2 : SC := storeEffC e1 0 2 1
/-- The acquisition: the grant 3, of empty footprint, held by the frame of context 0. -/
def e3 : SC := deriveSyncEff e2 0 2
/-- The grant 3 released by O3; the registry still records it. -/
def e3r : SC := e3.set (releaseEff (e3.view 0) 3)

/-- The labels up to the free mutex guarded on the empty footprint. -/
def eL : List Label := [.kernel 0 (.derive 1 [] .modify), .kernel 0 (.store 2 1), .newMutex 0 2]

/-- The free mutex is reached (C13, C22). -/
theorem HC11_free : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) eL (e2, regFree, []) :=
  .cons (by encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by encap) (.kernel (.ok (by decide))) <|
  .cons (by encap) (.newMutex (st' := (e2, regFree)) ⟨by decide, rfl⟩) .nil

/-- The state after `acquire` is reached (C16, C22). -/
theorem HC11_acquired :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (eL ++ [.acquire 0 0]) (e3, regG, []) :=
  HC11_free.snoc (by encap)
    (.acquire (st' := (e3, regG)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)

/-- The state after O3 of the grant is reached (S1 §62, C22). -/
theorem HC11_released : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (eL ++ [.acquire 0 0] ++ [.kernel 0 (.release 3)]) (e3r, regG, []) :=
  HC11_acquired.snoc (by encap) (.kernel ⟨_, .ok (by decide), rfl⟩)

/-- **S3-HC-11**, three states of one entry (S1 §43, §62; C12–C18, C48; B7.21 is a reading of the
clause). Observation, written on the registry and the authorities: the entry records a grant, and
that grant is active.

After `acquire` it is true: the grant 3 is recorded, active, of empty footprint; `resetLock` is
nevertheless `ok` and admitted, C18.1 to C18.4 holding, because the grant covers no leaf. After O3
of the grant it is false: the entry still records 3, which is inactive; a legal `acquire` has no
outcome and no step, and `resetLock` is `ok` and admitted. On the free mutex it is false: no grant
is recorded.

No statement says that the recovery of the first state is excluded: that is the reading of B7.21;
the environment condition of C48 is the obligation `OB-C05`. -/
theorem HC11 :
    (EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (eL ++ [.acquire 0 0]) (e3, regG, []) ∧
      auC e3 3 = some (some 2, .frame 0, true, []) ∧
      OptP ((regG[0]?).bind (·.grant)) (fun g => e3.flat.Active g) False ∧
      (e3.view 0).ExercisableAt 2 .modify ∧ NoCoveringDesc e3 2 ∧
      OptP (ControlOf mutexLayout e3 ⟨2, some 3⟩)
        (fun ctl => e3.flat.Usable ctl ∧ isLeaf e3.P ctl) False ∧
      CtrlRight mutexLayout e3 ⟨2, some 3⟩ (e3.view 0).top ∧
      ResetLockOutcome mutexLayout e3 regG 0 0 (.ok (e3, regFree)) ∧
      EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
        (eL ++ [.acquire 0 0] ++ [.resetLock 0 0]) (e3, regFree, [])) ∧
    (EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
        (eL ++ [.acquire 0 0] ++ [.kernel 0 (.release 3)]) (e3r, regG, []) ∧
      auC e3r 3 = some (some 2, .frame 0, false, []) ∧
      ¬ OptP ((regG[0]?).bind (·.grant)) (fun g => e3r.flat.Active g) False ∧
      AcquireNotEnabled mutexLayout e3r regG 0 0 ∧
      (∀ o, ¬ AcquireOutcome kMutex mutexLayout e3r regG 0 0 o) ∧
      (∀ st', ¬ LStep kMutex mutexLayout (.acquire 0 0) (e3r, regG, []) st') ∧
      ResetLockOutcome mutexLayout e3r regG 0 0 (.ok (e3r, regFree)) ∧
      EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
        (eL ++ [.acquire 0 0] ++ [.kernel 0 (.release 3)] ++ [.resetLock 0 0])
        (e3r, regFree, [])) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) eL (e2, regFree, []) ∧
      ¬ OptP ((regFree[0]?).bind (·.grant)) (fun g => e2.flat.Active g) False := by
  have r₁ : ResetLockOk mutexLayout e3 regG 0 0 (e3, regFree) :=
    ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩
  have r₂ : ResetLockOk mutexLayout e3r regG 0 0 (e3r, regFree) :=
    ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩
  have hn : AcquireNotEnabled mutexLayout e3r regG 0 0 :=
    ⟨⟨⟨2, some 3⟩, rfl, by decide, by decide, by unfold AcquireIndependent; decide,
      fun h => by cases h⟩, ⟨2, some 3⟩, rfl, by decide⟩
  have hc := (acquire_classes (ks := kMutex) (ar := []) (s := e3r) (reg := regG) (c := 0)
    (i := 0)).2.2.1 hn
  exact ⟨⟨HC11_acquired, by decide, by decide, by decide, by decide, by decide, by decide,
      .ok r₁, HC11_acquired.snoc (by encap) (.resetLock (st' := (e3, regFree)) r₁)⟩,
    ⟨HC11_released, by decide, by decide, hn, hc.1, hc.2, .ok r₂,
      HC11_released.snoc (by encap) (.resetLock (st' := (e3r, regFree)) r₂)⟩,
    HC11_free, by decide⟩

/-- **S3-HC-11**, order of two marks (B2.7, B5.6 as encoded by the toy instance): the mark 1 stands
for O3 of the grant, the mark 2 for the recovery. Registered « O3, then recovery », the log has the
mark of the recovery first; registered in the other order, the mark of O3 first. The link between
the marks and the operations of `HC11` is not stated. -/
theorem HC11_marks :
    marksRun 1 2 = some ([.alloc 0, .act 2, .act 1, .free 0], true) ∧
    marksRun 2 1 = some ([.alloc 0, .act 1, .act 2, .free 0], true) := by
  decide +kernel

end Case11

/-! ## S3-HC-12: the grant of the creator that survives the move of the mutex -/

section Case12

open Ern.Corpus.Concurrency (refMutexL)
open Ern.ControlFlow.B7

/-- The free mutex `m2` guarded on `T` is reached (C13, C22). -/
theorem HC12_free :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) refMutexL (m2, regFree, []) :=
  .cons (by encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by encap) (.kernel (.ok (by decide))) <|
  .cons (by encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) .nil

/-- **S3-HC-12**, line 12a, covering grant (S1 §63.4; C5, C12, C13.5; B7.33 as encoded by
`r1mSpawnVal`).

A: with the grant 3 on `T` held by the frame of the creator, every precondition of the by-value
move of `M` holds, and the step is admitted from the reached state `mG`.

B: the check at the transfer passes, the only leaf owned by the destination is `T` (3), the
creator keeps a derivative over it in the image, and `r1mSpawnVal` is false. Twin: from the free
mutex `m2`, the same step is admitted and `r1mSpawnVal` is true. -/
theorem HC12A :
    (EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (refMutexL ++ [.acquire 0 0])
        (mG, regG, []) ∧
      auC mG 3 = some (some 2, .frame 0, true, [3]) ∧ SpawnValPre km mG 0 [] lsM [(0, 4)] ∧
      EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
        (refMutexL ++ [.acquire 0 0] ++ [.spawnVal 0 [] lsM [(0, 4)]])
        (spawnValEff mG 0 [] lsM [(0, 4)], regG, [])) ∧
    (r1mTransfers 0 mG.nF (spawnCreate mG 0 lsM) [(0, 4)] ∧
      ownedLeaves (spawnValEff mG 0 [] lsM [(0, 4)]).flat 4 = [3] ∧
      KeptOver (spawnValEff mG 0 [] lsM [(0, 4)]) 0 [3] ∧ ¬ r1mSpawnVal mG 0 [] lsM [(0, 4)]) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) refMutexL (m2, regFree, []) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (refMutexL ++ [.spawnVal 0 [] lsM [(0, 4)]])
      (spawnValEff m2 0 [] lsM [(0, 4)], regFree, []) ∧ r1mSpawnVal m2 0 [] lsM [(0, 4)] := by
  have hG : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (refMutexL ++ [.acquire 0 0])
      (mG, regG, []) := HC12_free.snoc (by encap)
    (.acquire (st' := (mG, regG)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)
  have h₁ : SpawnValPre km mG 0 [] lsM [(0, 4)] := spawnValFails_nil.2 (by decide +kernel)
  have h₂ : SpawnValPre km m2 0 [] lsM [(0, 4)] := spawnValFails_nil.2 (by decide +kernel)
  exact ⟨⟨hG, by decide, h₁, hG.snoc (by encap) (.spawnVal (.ok h₁))⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    HC12_free, HC12_free.snoc (by encap) (.spawnVal (.ok h₂)), by decide⟩

/-- The image of the by-value move of `M` from `e3`, the state after `acquire` of `HC11`. -/
def z : SC := spawnValEff e3 0 [] lsM [(0, 4)]

/-- **S3-HC-12**, line 12b, empty grant (S1 §63.4, §73.4; C5, C7; B7.33 as encoded by
`r1mSpawnVal`).

A: with the grant 3 of empty footprint held by the frame of the creator, every precondition of the
move holds and the step is admitted, up to `z`. B: `r1mSpawnVal` is true: it looks for a covered
leaf.

The chain in `z`: the grant 3 is active, derived, empty and held by the frame 0 of the creator; its
origin 2 is held by the moved slot (5); the origin of 2 is the root 1 of `T`, held by the
destination (4); `T` (3) is in the frame 1 of the new context and is the only leaf that the
destination owns; 1 is an ancestor of 3. A: the termination of the new context is `reject`, on the
field `origins` alone (S1 §73.4).

Twins: `HC12B_released_after`, `HC12B_released_before`; probe: `HC12B_independent_root`. No
statement says that the candidate refuses this move: that is the reading of B7.33. -/
theorem HC12B :
    (EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (eL ++ [.acquire 0 0]) (e3, regG, []) ∧
      SpawnValPre km e3 0 [] lsM [(0, 4)] ∧
      EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
        (eL ++ [.acquire 0 0] ++ [.spawnVal 0 [] lsM [(0, 4)]]) (z, regG, [])) ∧
    r1mSpawnVal e3 0 [] lsM [(0, 4)] ∧
    (1 ∈ z.flat.ancs 3 ∧ z.flat.ancs 3 = [2, 1] ∧
      auC z 3 = some (some 2, .frame 0, true, []) ∧ auC z 2 = some (some 1, .place 5, true, []) ∧
      auC z 1 = some (none, .place 4, true, [3]) ∧ z.stk 0 = [0] ∧ z.stk 1 = [1] ∧
      z.flat.pframe 3 = some 1 ∧ ownedLeaves z.flat 4 = [3]) ∧
    TermStep km z 1 .reject ∧ termFails z 1 = [.origins] := by
  have h : SpawnValPre km e3 0 [] lsM [(0, 4)] := spawnValFails_nil.2 (by decide +kernel)
  have hf : termFails z 1 = [.origins] := by decide +kernel
  exact ⟨⟨HC11_acquired, h, HC11_acquired.snoc (by encap) (.spawnVal (s' := z) (.ok h))⟩,
    by decide, by and_intros <;> decide,
    .reject (fun t => absurd (termFails_nil.1 t) (by rw [hf]; decide)), hf⟩

/-- **S3-HC-12**, line 12b, diagnostic twin (S1 §62, §73.4; C7): from `z`, the creator releases its
grant, an admitted step, and every precondition of the termination of the new context holds. -/
theorem HC12B_released_after :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (eL ++ [.acquire 0 0] ++ [.spawnVal 0 [] lsM [(0, 4)]] ++ [.kernel 0 (.release 3)])
      (z.set (releaseEff (z.view 0) 3), regG, []) ∧
    TermPre km (z.set (releaseEff (z.view 0) 3)) 1 :=
  ⟨HC12B.1.2.2.snoc (by encap) (.kernel ⟨_, .ok (by decide), rfl⟩),
    termFails_nil.2 (by decide +kernel)⟩

/-- **S3-HC-12**, line 12b, admission twin (C5, C7; B7.33 as encoded by `r1mSpawnVal`): the grant
released before the preparation, the move is admitted, `r1mSpawnVal` is true and every
precondition of the termination of the new context holds. The registry still records the grant: no
acquisition is stated. -/
theorem HC12B_released_before :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (eL ++ [.acquire 0 0] ++ [.kernel 0 (.release 3)]) (e3r, regG, []) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (eL ++ [.acquire 0 0] ++ [.kernel 0 (.release 3)] ++ [.spawnVal 0 [] lsM [(0, 4)]])
      (spawnValEff e3r 0 [] lsM [(0, 4)], regG, []) ∧
    r1mSpawnVal e3r 0 [] lsM [(0, 4)] ∧ TermPre km (spawnValEff e3r 0 [] lsM [(0, 4)]) 1 :=
  ⟨HC11_released,
    HC11_released.snoc (by encap) (.spawnVal (.ok (spawnValFails_nil.2 (by decide +kernel)))),
    by decide, termFails_nil.2 (by decide +kernel)⟩

/-- From `m2`, the creator keeps an empty `Modify` derivative (3) of the root 0 of the place of
`M`. -/
def q : SC := m2.set (deriveEff (m2.view 0) 0 [] .modify)

/-- The image of the by-value move of `M` from `q`. -/
def qz : SC := spawnValEff q 0 [] lsM [(0, 4)]

/-- **S3-HC-12**, line 12b, negative probe (S1 §60, §73.4; C5, C7; B7.33 as encoded by
`r1mSpawnVal`): an empty derivative whose origin is the root of the source place, not a root of the
moved storage. Both the derivation and the move are admitted steps of one encapsulated trace;
`r1mSpawnVal` is true; the chain of the derivative is [0] and does not reach the root 1 of `T`;
every precondition of the termination of the new context holds. -/
theorem HC12B_independent_root :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (refMutexL ++ [.kernel 0 (.derive 0 [] .modify)]) (q, regFree, []) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (refMutexL ++ [.kernel 0 (.derive 0 [] .modify)] ++ [.spawnVal 0 [] lsM [(0, 4)]])
      (qz, regFree, []) ∧
    auC qz 3 = some (some 0, .frame 0, true, []) ∧ r1mSpawnVal q 0 [] lsM [(0, 4)] ∧
    qz.flat.ancs 3 = [0] ∧ auC qz 1 = some (none, .place 4, true, [3]) ∧ TermPre km qz 1 := by
  have hq : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (refMutexL ++ [.kernel 0 (.derive 0 [] .modify)]) (q, regFree, []) :=
    HC12_free.snoc (by encap) (.kernel (s' := q) ⟨_, .ok (by decide), rfl⟩)
  exact ⟨hq, hq.snoc (by encap)
      (.spawnVal (s' := qz) (.ok (spawnValFails_nil.2 (by decide +kernel)))),
    by decide, by decide, by decide, by decide, termFails_nil.2 (by decide +kernel)⟩

end Case12

/-! ## S3-HC-13: the grant held by a suspended frame of another context -/

section Case13

open Ern.Corpus.Concurrency (refMutexL)
open Ern.ControlFlow.B7

/-- The labels up to the acquisition by context 1: the reference mutex, the observation 3 of the
controller, the creation of context 1 with it, `acquire`. -/
def l5 : List Label :=
  refMutexL ++ [.kernel 0 (.derive 0 [2] .observe)] ++ [.spawn 0 [3] []] ++ [.acquire 1 0]

/-- The state `n5` is reached: context 1 holds the grant 4 on `T` and the observation 3 (C4, C16,
C22). -/
theorem HC13_acquired :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) l5 (n5, regTaken, []) :=
  ((HC12_free.snoc (lbl := .kernel 0 (.derive 0 [2] .observe)) (by encap)
    (.kernel (s' := n3) ⟨_, .ok (by decide), rfl⟩)).snoc (lbl := .spawn 0 [3] []) (by encap)
    (.spawn (s' := n4) (.ok (by decide)))).snoc (by encap)
    (.acquire (st' := (n5, regTaken)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)

/-- Context 1 releases its observation of the controller. -/
def x5 : SC := n5.set (releaseEff (n5.view 1) 3)
/-- Context 1 enters a frame without parameter: its initial frame is suspended. -/
def x6 : SC := enterEffC x5 1 [] []
/-- The image of the by-value move of `M` by context 0 into a new context 2. -/
def x7 : SC := spawnValEff x6 0 [] lsM [(0, 4)]

/-- The labels up to `x6`. -/
def l6 : List Label := l5 ++ [.kernel 1 (.release 3)] ++ [.kernel 1 (.enter [] [])]

/-- The state `x6` is reached (S1 §62, §72; C22). -/
theorem HC13_reach : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) l6 (x6, regTaken, []) :=
  (HC13_acquired.snoc (lbl := .kernel 1 (.release 3)) (by encap)
    (.kernel (s' := x5) ⟨_, .ok (by decide), rfl⟩)).snoc (by encap) (.kernel (.ok (by decide)))

/-- **S3-HC-13**, an active grant under a suspended frame (S1 §62, §63.1, §63.4, §72, §73.4; C4, C5,
C7, C8, C16, C18, C22; B7.33 as encoded by `ForeignOver`, `r1mTransfers`, `KeptOver` and
`r1mSpawnVal`).

A: `x6` is reached; the grant 4 is active, covers `T` and is held by the frame 1 of context 1, which
is suspended. Every precondition of the by-value move of `M` by context 0 holds, and the trace
extends to `x7`. There `T` is in the frame 3 of the new context, the controller of the entry is at
the place 6, the grant is still active, and both anchor orders hold; the termination of the new
context is `reject`, on the field `origins` alone.

B: at the transfer an active derivative of a frame of another context covers a leaf owned by the
source, `r1mTransfers` is false and `r1mSpawnVal` is false. The check of the frames of the creator
after the cession, `KeptOver` on the final image, detects nothing.

Twins: `HC13_kept_observation`, `HC13_twin`. `kMutex` classifies the place 2 only: nothing is stated
on the protocol of the moved controller. -/
theorem HC13 :
    (EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) l6 (x6, regTaken, []) ∧
      auC x6 4 = some (some 2, .frame 1, true, [3]) ∧ x6.stk 1 = [2, 1] ∧ x6.stk 0 = [0]) ∧
    (SpawnValPre km x6 0 [] lsM [(0, 4)] ∧
      EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
        (l6 ++ [.spawnVal 0 [] lsM [(0, 4)]]) (x7, regTaken, []) ∧
      x7.stk 2 = [3] ∧ x7.flat.pframe 3 = some 3 ∧
      ControlOf mutexLayout x7 ⟨2, some 4⟩ = some 6 ∧
      auC x7 4 = some (some 2, .frame 1, true, [3]) ∧ AnchorOrderC x7 ∧ AnchorOrderHeldC x7 ∧
      TermStep km x7 2 .reject ∧ termFails x7 2 = [.origins]) ∧
    (ownedLeaves (spawnCreate x6 0 lsM).flat 0 = [3] ∧ ForeignOver (spawnCreate x6 0 lsM) 0 [3] ∧
      ¬ r1mTransfers 0 x6.nF (spawnCreate x6 0 lsM) [(0, 4)] ∧
      ownedLeaves x7.flat 4 = [3] ∧ ¬ KeptOver x7 0 [3] ∧ ¬ r1mSpawnVal x6 0 [] lsM [(0, 4)]) := by
  have h : SpawnValPre km x6 0 [] lsM [(0, 4)] := spawnValFails_nil.2 (by decide +kernel)
  have hf : termFails x7 2 = [.origins] := by decide +kernel
  exact ⟨⟨HC13_reach, by decide, by decide, by decide⟩,
    ⟨h, HC13_reach.snoc (by encap) (.spawnVal (s' := x7) (.ok h)), by decide, by decide,
      by decide, by decide, by decide, by decide,
      .reject (fun t => absurd (termFails_nil.1 t) (by rw [hf]; decide)), hf⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Context 1 enters its frame while it keeps its observation 3 of the controller. -/
def y6 : SC := enterEffC n5 1 [] []

/-- **S3-HC-13**, observation of the controller kept (S1 §63.1, §63.4, §72; C5): the state is
reached; the by-value move is `reject` on the field `transfers` alone; in its only transfer,
`srcRight` and `noOutsideDerived` fail and the other fields hold. The first obstacle of this state
is the machine, not the check of B7.33. -/
theorem HC13_kept_observation :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (l5 ++ [.kernel 1 (.enter [] [])])
      (y6, regTaken, []) ∧
    SpawnValStep km y6 0 [] lsM [(0, 4)] .reject ∧
    spawnValFails y6 0 [] lsM [(0, 4)] = [.transfers] ∧
    transferFails (spawnValEff y6 0 [] lsM [(0, 4)]).flat (spawnCreate y6 0 lsM) 0 0 4 =
      [.srcRight, .noOutsideDerived] := by
  have hf : spawnValFails y6 0 [] lsM [(0, 4)] = [.transfers] := by decide +kernel
  exact ⟨HC13_acquired.snoc (by encap) (.kernel (.ok (by decide))),
    .reject (fun t => absurd (spawnValFails_nil.1 t) (by rw [hf]; decide)), hf, by decide +kernel⟩

/-- Context 1 has left its frame. -/
def w1 : SC := exitEffC x6 1
/-- Context 1 has released its grant. -/
def w2 : SC := w1.set (releaseEff (w1.view 1) 4)
/-- Context 1 has terminated. -/
def w3 : SC := termEffC w2 1
/-- The image of the by-value move of `M` by context 0 after the join and the recovery. -/
def w4 : SC := spawnValEff w3 0 [] lsM [(0, 4)]

/-- The labels up to the recovery: exit, O3 of the grant, `terminate`, `join`, `resetLock`. -/
def lw : List Label := l6 ++ [.kernel 1 .exit] ++ [.kernel 1 (.release 4)] ++ [.terminate 1] ++
  [.join 0 1] ++ [.resetLock 0 0]

/-- The recovered state is reached: every step is admitted (S1 §62, §73; C7, C8, C18, C22). -/
theorem HC13_recovered :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) lw (w3, regFree, []) :=
  ((((HC13_reach.snoc (lbl := .kernel 1 .exit) (by encap)
    (.kernel (s' := w1) (.ok (by decide)))).snoc (lbl := .kernel 1 (.release 4)) (by encap)
    (.kernel (s' := w2) ⟨_, .ok (by decide), rfl⟩)).snoc (lbl := .terminate 1) (by encap)
    (.terminate (s' := w3) (.ok (by decide)))).snoc (lbl := .join 0 1) (by encap)
    (.join (.ok (by decide) (by decide)))).snoc (by encap)
    (.resetLock (st' := (w3, regFree))
      ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩)

/-- **S3-HC-13**, positive twin (S1 §62, §73; C5, C7, C8, C18, C22; B7.33 as encoded by
`r1mSpawnVal`): context 1 leaves its frame, releases its grant and terminates; context 0 joins it,
recovers the mutex and moves `M` by value. Every step is admitted; `r1mSpawnVal` is true before the
move, and the termination of the new context is executed as an admitted step. -/
theorem HC13_twin :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) lw (w3, regFree, []) ∧
    auC w3 4 = some (some 2, .frame 1, false, [3]) ∧ r1mSpawnVal w3 0 [] lsM [(0, 4)] ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (lw ++ [.spawnVal 0 [] lsM [(0, 4)]]) (w4, regFree, []) ∧ TermPre km w4 2 ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (lw ++ [.spawnVal 0 [] lsM [(0, 4)]] ++ [.terminate 2]) (termEffC w4 2, regFree, []) := by
  have h : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (lw ++ [.spawnVal 0 [] lsM [(0, 4)]]) (w4, regFree, []) := HC13_recovered.snoc (by encap)
    (.spawnVal (s' := w4) (.ok (spawnValFails_nil.2 (by decide +kernel))))
  have ht : TermPre km w4 2 := termFails_nil.2 (by decide +kernel)
  exact ⟨HC13_recovered, by decide, by decide, h, ht, h.snoc (by encap) (.terminate (.ok ht))⟩

end Case13

/-! ## S3-HC-14: the ordinary call that substitutes the borrow anchor -/

section Case14

open Ern.ControlFlow.B7 Ern.ControlFlow.B7.Wit Ern.ControlFlow.B7.WitEnv

/-- `X` (1), written, and `D` (2); `d` (3) is a `Modify` derivative of the root 1 of `X`, created by
O1. For the call, in the order of B4.4.2: reservation 4 on `d`, its end, `Modify` 5 derived from
`d`, result right 6 on `D`. The callee reads `X`, writes its result (3), makes it depend on its
parameter 5 (O5), delivers it into `D` and exits. -/
def f14 : List Seg := [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]),
  R 0 (.derive 1 [1] .modify), R 0 (.derive 3 [1] .observe), R 0 (.release 4),
  R 0 (.derive 3 [1] .modify), R 0 (.derive 2 [2] .modify), R 0 (.enter [5, 6] [(none, 0)]),
  R 0 (.read 5 [1]), R 0 (.write 7 [3]), R 0 (.depend 3 5), R 0 (.transfer 3 2), R 0 .exit]

/-- The direct cession of `d` to a new context (C4). -/
def direct : List Seg := f14 ++ [.req 0 (.spawn [3] [])]

/-- The fresh reborrow 8 of `d`. -/
def reborrow : List Seg := f14 ++ [R 0 (.derive 3 [1] .modify)]

/-- The cession of the fresh reborrow 8 (C4). -/
def fresh : List Seg := reborrow ++ [.req 0 (.spawn [8] [])]

/-- **S3-HC-14**, the substituted anchor and the direct cession (S1 §62.3, §62.4, §64, §73.4; C4,
C7, C8; B7.2.1–B7.2.5, B7.35 as encoded by `NoBlockingAnchor`).

A: after the exit of the ordinary call, `D` is anchored on `d`, which no O5 of the script names: O5
names the parameter 5. After the direct cession, `d` is held by the frame 3 of the new context and
`D` is still anchored on it. Three distinct continuations of that state: the new context writes
through `d`; its O3 of `d` is `reject`, on the field `anchors` alone (§62.4); its termination is
accepted and re-anchors `D` on the root 1 of `X`.

B: `NoBlockingAnchor` is false on `d` before the cession and on its image. Twin: `HC14_twin`.

`d` is created by O1: `B7/Run.lean` dispatches no O2. `NoBlockingAnchor` reads a direct anchor, not
the origin nor the schedule of the promise. -/
theorem HC14 :
    (obs f14 = (13, .done) ∧ (finS f14).flat.D 2 = [3] ∧
      obs direct = (14, .done) ∧ (finS direct).flat.D 2 = [3] ∧
      auC (finS direct) 3 = some (some 1, .frame 3, true, [1]) ∧ (finS direct).stk 1 = [3] ∧
      obs (direct ++ [R 1 (.write 3 [1])]) = (15, .done) ∧
      obs (direct ++ [R 1 (.release 3)]) = (14, .refused) ∧
      releaseFails ((finS direct).view 1) 3 = [.anchors] ∧
      obs (direct ++ [.req 1 .term]) = (15, .done) ∧
      (finS (direct ++ [.req 1 .term])).flat.D 2 = [1]) ∧
    ¬ NoBlockingAnchor (finS f14).flat 3 ∧ ¬ NoBlockingAnchor (finS direct).flat 3 := by
  and_intros <;> decide +kernel

/-- **S3-HC-14**, twin: a fresh reborrow is ceded (S1 §60, §62, §64, §66, §67; C4, C7, C8; B7.2.3,
B7.35 as encoded by `NoBlockingAnchor`). The predicate is true on the reborrow 8 before its cession
and on the image, where it is false on `d`, which the creator keeps. The new context writes through
the reborrow, releases it, terminates and is joined; the creator reads `D` and writes through
`d`. -/
theorem HC14_twin :
    obs reborrow = (14, .done) ∧ obs fresh = (15, .done) ∧
    auC (finS fresh) 8 = some (some 3, .frame 3, true, [1]) ∧
    auC (finS fresh) 3 = some (some 1, .frame 1, true, [1]) ∧
    NoBlockingAnchor (finS reborrow).flat 8 ∧ NoBlockingAnchor (finS fresh).flat 8 ∧
    ¬ NoBlockingAnchor (finS fresh).flat 3 ∧
    obs (fresh ++ [R 1 (.write 8 [1]), R 1 (.release 8), .req 1 .term, .req 0 (.join 1),
      R 0 (.read 2 [2]), R 0 (.write 3 [1])]) = (21, .done) := by
  and_intros <;> decide +kernel

end Case14

/-! ## S3-HC-15: the wait inside a closure, then the sibling that traps -/

section Case15

open Ern.ControlFlow Ern.ControlFlow.Toy Ern.ControlFlow.B5.W

/-- A unit left by a transfer of class `error` to the block 0. The action `A` (mark 1) is registered
under `onError`, then the action `B`, of body `b`, under `always`. -/
def unit15 (b : SProg TI) : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .onError (opr (.act 1)))
    (.seq (.defer .always b) (.xfer (.named 0) .error))))

/-- `B` writes its mark 2, then waits on a request that is not enabled. -/
def wait15 : SProg TI := unit15 (.seq (opr (.act 2)) (opr (.blocked 5)))
/-- `B` writes its mark 2, then its operation fails and is handled by a trap. -/
def trap15 : SProg TI := unit15 (.seq (opr (.act 2)) (opr (.failing 6)))
/-- `B` writes its mark 2, then its operation succeeds (mark 3). -/
def pass15 : SProg TI := unit15 (.seq (opr (.act 2)) (opr (.act 3)))

/-- The bodies of the actions that remain in the activations being closed. -/
def pending (th : SThread TI) : List (SProg TI) :=
  th.kont.flatMap fun
    | .closing _ rest _ _ => rest
    | _ => []

/-- A context in front of a request `blocked` keeps its control state along every run: that request
is enabled in no state of the toy instance (B1.2.4, B2.4.1). -/
theorem HC15_blocked_is_stable {c n : Nat} {th : SThread TI} {h : Option (SHandler TI)}
    (hh : th.head tops = .req (.blocked n) h) : ∀ {cfg cfg' : SConfig TI}
    {tr : List (StepLabel TI × SConfig TI)}, SRun tops cfg tr cfg' → cfg.thr c = some th →
      cfg'.thr c = some th
  | _, _, _, .nil, hth => hth
  | _, _, _, .cons hs hr, hth => by
    obtain ⟨th', h', -, hn⟩ := sstep_thr hs hth
    rw [hn fun e => blocked_no_step hth hh (fun _ => .inr ⟨rfl, trivial⟩) e hs] at h'
    exact HC15_blocked_is_stable hh hr h'

/-- **S3-HC-15**, first projection, wait and cursor (S1 §70–§73; B5.6.2 and the non-enablement of
B7.14 as encoded by the toy instance). The unit is closed under `error`, with a second context. `B`
writes its mark 2 and is in front of `blocked 5`, which is not enabled: context 0 has no step. `B`
is started and not concluded: `view` reads, from the innermost item, its activation (2), then the
closing of the unit with one action left (11). That action is `A`, and its mark is absent. Along
every run from this configuration the control state of context 0 is unchanged, and there is a run in
which the other context completes: the mark of `B` then still occurs once.

This branch stops at this cut: a `blocked` request is enabled in no state, so no resumption can be
expressed. The change of class of a pending `join` is `witness_wait_class` (`EvalWitnesses`), on
another program: it gives the existence of a step. The cancellation of B7.16–B7.18 is not
represented. -/
theorem HC15 :
    ∃ tr cfg th, SRun tops (cfg2 wait15) tr cfg ∧
      cfg.thr 0 = some th ∧ th.head tops = .req (.blocked 5) (some .trap) ∧
      TI.notEnabled (.blocked 5) 0 () cfg.st ∧ pending th = [opr (.act 1)] ∧
      view cfg 0 = some [2, 11, 3, 2] ∧ cfg.st.log = [.alloc 0, .act 2] ∧
      (∀ l cfg', l.ctx = 0 → ¬ SStep tops cfg l cfg') ∧
      (∀ tr' cfg', SRun tops cfg tr' cfg' → cfg'.thr 0 = some th) ∧
      ∃ tr' cfg', SRun tops cfg tr' cfg' ∧ finishedHead cfg' 1 = true ∧
        cfg'.st.log = [.alloc 0, .act 2, .act 9] := by
  have h : (srunC (cfg2 wait15) (solo 0 14)).map (fun x => (view x.2 0, x.2.st.log,
      (srunC x.2 (solo 1 3)).map fun y => (finishedHead y.2 1, y.2.st.log))) =
      some (some [2, 11, 3, 2], [.alloc 0, .act 2],
        some (true, [.alloc 0, .act 2, .act 9])) := by decide +kernel
  have hk : (srunC (cfg2 wait15) (solo 0 14)).map (fun x => (x.2.thr 0).map fun th =>
      (th.head tops, pending th)) =
      some (some (.req (.blocked 5) (some .trap), [opr (.act 1)])) := rfl
  match hr : srunC (cfg2 wait15) (solo 0 14), h, hk with
  | some (tr, cfg), h, hk =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h hk
    obtain ⟨hv, hl, ho⟩ := h
    cases hth : cfg.thr 0 with
    | none => rw [hth] at hk; cases hk
    | some th =>
      rw [hth, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      refine ⟨tr, cfg, th, srunC_sound hr, hth, hk.1, ⟨rfl, trivial⟩, hk.2, hv, hl,
        fun l cfg' e => blocked_no_step hth hk.1 (fun _ => .inr ⟨rfl, trivial⟩) e,
        fun tr' cfg' hs => HC15_blocked_is_stable hk.1 hs hth, ?_⟩
      match hr' : srunC cfg (solo 1 3), ho with
      | some (tr', cfg'), ho =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
        exact ⟨tr', cfg', srunC_sound hr', ho.1, ho.2⟩

/-- **S3-HC-15**, third projection, trap in a sibling (S1 §70–§73; B5.6.2, B5.7.1 as encoded by the
toy instance). An independent run, with the same registrations and the same class `error`: `B`
writes its mark 2, then its operation fails and is handled by a trap. `B` is started and not
concluded: its activation (2 in `view`) is above the unit being closed (11). `A` is the only
remaining action and its mark is absent. No step of any context follows, although the second context
is in front of an enabled request. Twin: `HC15_twin`. The physical cause of a trap is not
represented here (`B5.W.physical_shortage_traps_before_entry` is another witness). -/
theorem HC15_trap :
    ∃ tr cfg th, SRun tops (cfg2 trap15) tr cfg ∧
      cfg.thr 0 = some th ∧ th.trapped = true ∧ pending th = [opr (.act 1)] ∧
      view cfg 0 = some [2, 11, 3, 2] ∧ cfg.st.log = [.alloc 0, .act 2] ∧
      enabledHead cfg 1 = true ∧ (∀ l cfg', ¬ SStep tops cfg l cfg') := by
  have h : (srunC (cfg2 trap15) (solo 0 15)).map (fun x => (view x.2 0, x.2.st.log,
      enabledHead x.2 1, trappedAt x.2 0)) =
      some (some [2, 11, 3, 2], [.alloc 0, .act 2], true, true) := by decide +kernel
  have hk : (srunC (cfg2 trap15) (solo 0 15)).map (fun x => (x.2.thr 0).map pending) =
      some (some [opr (.act 1)]) := rfl
  match hr : srunC (cfg2 trap15) (solo 0 15), h, hk with
  | some (tr, cfg), h, hk =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h hk
    obtain ⟨hv, hl, he, ht⟩ := h
    cases hth : cfg.thr 0 with
    | none => rw [hth] at hk; cases hk
    | some th =>
      rw [hth, Option.map_some, Option.some.injEq] at hk
      exact ⟨tr, cfg, th, srunC_sound hr, hth, by unfold trappedAt at ht; rwa [hth] at ht, hk, hv,
        hl, he, fun _ _ hs => trap_global (trappedAt_some ht) hs⟩

/-- **S3-HC-15**, twin of the third projection (B5.6.2, B5.7.1 as encoded by the toy instance): the
operation of `B` succeeds instead (mark 3). `B` concludes, `A` writes its mark once, the unit is
freed and the context finishes. -/
theorem HC15_twin :
    ∃ tr cfg, SRun tops (cfg2 pass15) tr cfg ∧
      cfg.st.log = [.alloc 0, .act 2, .act 3, .act 1, .free 0] ∧ finishedHead cfg 0 = true := by
  have h : (srunC (cfg2 pass15) (solo 0 26)).map (fun x => (x.2.st.log, finishedHead x.2 0)) =
      some ([.alloc 0, .act 2, .act 3, .act 1, .free 0], true) := by decide +kernel
  match hr : srunC (cfg2 pass15) (solo 0 26), h with
  | some (tr, cfg), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg, srunC_sound hr, h.1, h.2⟩

end Case15

/-! ## S3-HC-16: the two orders of the parent write and the join -/

section Case16

open Events

/-- Two observations of the `Synchronized` leaf `X` (3), derived from the root 0: `a` (1), kept by
`P`, context 0, and `b` (2). -/
def ab : SC := (v0.set (deriveEff (v0.view 0) 0 [3] .observe)).set
  (deriveEff ((v0.set (deriveEff (v0.view 0) 0 [3] .observe)).view 0) 0 [3] .observe)
/-- `Q`, context 1, is created with `b` (C4). -/
def abQ : SC := spawnEff ab 0 [2] []
/-- `Q` has written `X` through `b`. -/
def qW : SC := wrS abQ 1 3

/-- W before J: `P` writes through `a` before it joins `Q`. -/
def wjL : List Label :=
  [.kernel 0 (.derive 0 [3] .observe), .kernel 0 (.derive 0 [3] .observe), .spawn 0 [2] [],
   .writeShared 1 2 [3] none .store, .writeShared 0 1 [3] none .store, .kernel 1 (.release 2),
   .terminate 1, .join 0 1, .kernel 0 (.release 1)]

/-- The states of `wjL`. -/
def wjσ : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (v0.set (deriveEff (v0.view 0) 0 [3] .observe), [], [])
  | 2 => (ab, [], []) | 3 => (abQ, [], []) | 4 => (qW, [], []) | 5 => (wrS qW 0 3, [], [])
  | 6 => (relS (wrS qW 0 3) 1 2, [], []) | 7 => (termEffC (relS (wrS qW 0 3) 1 2) 1, [], [])
  | 8 => (termEffC (relS (wrS qW 0 3) 1 2) 1, [], [])
  | _ => (relS (termEffC (relS (wrS qW 0 3) 1 2) 1) 0 1, [], [])

/-- The graph of `wjL`: 4 is the write of `Q`, 5 the write of `P`, 8 the completion of `Q`, 9 the
join. -/
def wjG : ListGraph 11 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => pEv 0 0 | 1 => pEv 0 1 | 2 => lEv 0 2 0 (.spawn 1) | 3 => lEv 1 2 1 (.start 1)
    | 4 => accEv 1 3 (.plain (rLeaf 3) .write) | 5 => accEv 0 4 (.plain (rLeaf 3) .write)
    | 6 => pEv 1 5 | 7 => pEv 1 6 | 8 => lEv 1 6 1 (.complete 1) | 9 => lEv 0 7 0 (.join 1)
    | _ => pEv 0 8
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence of `wjL` and `wjG`. -/
def wjK : StepEvents (Fin 11) := listK [0, 1, 2, 4, 5, 6, 7, 9, 10] [(1, 3)] [(1, 8)]

/-- J before W: `P` joins `Q`, then writes through `a`. -/
def jwL : List Label :=
  [.kernel 0 (.derive 0 [3] .observe), .kernel 0 (.derive 0 [3] .observe), .spawn 0 [2] [],
   .writeShared 1 2 [3] none .store, .kernel 1 (.release 2), .terminate 1, .join 0 1,
   .writeShared 0 1 [3] none .store, .kernel 0 (.release 1)]

/-- The states of `jwL`. -/
def jwσ : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (v0.set (deriveEff (v0.view 0) 0 [3] .observe), [], [])
  | 2 => (ab, [], []) | 3 => (abQ, [], []) | 4 => (qW, [], []) | 5 => (relS qW 1 2, [], [])
  | 6 => (termEffC (relS qW 1 2) 1, [], []) | 7 => (termEffC (relS qW 1 2) 1, [], [])
  | 8 => (wrS (termEffC (relS qW 1 2) 1) 0 3, [], [])
  | _ => (relS (wrS (termEffC (relS qW 1 2) 1) 0 3) 0 1, [], [])

/-- The graph of `jwL`: 4 is the write of `Q`, 7 its completion, 8 the join, 9 the write of `P`. -/
def jwG : ListGraph 11 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => pEv 0 0 | 1 => pEv 0 1 | 2 => lEv 0 2 0 (.spawn 1) | 3 => lEv 1 2 1 (.start 1)
    | 4 => accEv 1 3 (.plain (rLeaf 3) .write) | 5 => pEv 1 4 | 6 => pEv 1 5
    | 7 => lEv 1 5 1 (.complete 1) | 8 => lEv 0 6 0 (.join 1)
    | 9 => accEv 0 7 (.plain (rLeaf 3) .write) | _ => pEv 0 8
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence of `jwL` and `jwG`. -/
def jwK : StepEvents (Fin 11) := listK [0, 1, 2, 4, 5, 6, 8, 9, 10] [(1, 3)] [(1, 7)]

/-- The common part of the two variants: the step `i` is the write of `Q` through `b`, the step `j`
the write of `P` through `a`; `d`, `c` and `q` are the events of the write of `P`, of the completion
of `Q` and of the join, which is the step `n`. It says that the pair is in the domain of
`SyncOrdered` (C27, C30, C32, C43–C45, C47): `X` is initialized and `Synchronized`, `a` and `b` are
active observations of `X` of the same origin, held by a frame of each context; both steps have one
classified access, a write without memory order that uses `Observe`; the pair is in conflict and not
exclusive, both capabilities being `Observe`; the two steps have distinct write events on one range;
the join observes the completion of `Q`; the only edges of `sw` are the creation of `Q` and that
observation. -/
def Domain (σ : Nat → SC × SyncReg × ArenaReg) (L : List Label) (G : ListGraph 11 Nat Nat Nat Nat)
    (K : StepEvents (Fin 11)) (i j n : Nat) (d c q : Fin 11) : Prop :=
  SyncLeaf kAtomic 3 ∧ (∀ k ∈ [i, j], (σ k).1.flat.I 3 = .init ∧
    auC (σ k).1 1 = some (some 0, .frame 0, true, [3])) ∧
  auC (σ i).1 2 = some (some 0, .frame 1, true, [3]) ∧
  (L[i]? = some (.writeShared 1 2 [3] none .store) ∧
    L[j]? = some (.writeShared 0 1 [3] none .store) ∧ L[n]? = some (.join 0 1)) ∧
  ConflictPair kAtomic mutexLayout refOrders σ L i j ⟨3, .write, none, .observe⟩
    ⟨3, .write, none, .observe⟩ ∧
  ¬ ExclusivePair kAtomic σ L i j ⟨3, .write, none, .observe⟩ ⟨3, .write, none, .observe⟩ ∧
  cap (σ i).1 (σ i).2.1 1 3 = some .observe ∧ cap (σ j).1 (σ j).2.1 0 3 = some .observe ∧
  usedMode kAtomic σ L i ⟨3, .write, none, .observe⟩ = .observe ∧
  usedMode kAtomic σ L j ⟨3, .write, none, .observe⟩ = .observe ∧
  (K.ev i = some 4 ∧ K.ev j = some d ∧ d ≠ 4 ∧
    G.toGraph.acc? 4 = some (.plain (rLeaf 3) .write) ∧
    G.toGraph.acc? d = some (.plain (rLeaf 3) .write)) ∧
  (K.complete 1 = some c ∧ K.ev n = some q ∧ G.toGraph.SW c q) ∧
  ∀ x y, G.toGraph.SW x y → (x, y) = (2, 3) ∨ (x, y) = (c, q)

/-- Proves `EncapStep` and the step on the states of the two executions. -/
macro "steps16" h:ident : tactic =>
  `(tactic| (cases $h:ident; first
    | exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
        .kernel ⟨_, .ok (by decide), rfl⟩⟩
    | exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩, .spawn (.ok (by decide))⟩
    | exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
        .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
    | exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
        .terminate (.ok (by decide))⟩
    | exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
        .join (.ok (by decide) (by decide))⟩))

/-- `wjL` is an encapsulated execution with named states from the initial state (C22, C51). -/
theorem HC16_run : EncapRun pm kAtomic mutexLayout wjσ wjL := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => steps16 hl
  | 1, _ => steps16 hl
  | 2, _ => steps16 hl
  | 3, _ => steps16 hl
  | 4, _ => steps16 hl
  | 5, _ => steps16 hl
  | 6, _ => steps16 hl
  | 7, _ => steps16 hl
  | 8, _ => steps16 hl

/-- `jwL` is an encapsulated execution with named states from the initial state (C22, C51). -/
theorem HC16_twin_run : EncapRun pm kAtomic mutexLayout jwσ jwL := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => steps16 hl
  | 1, _ => steps16 hl
  | 2, _ => steps16 hl
  | 3, _ => steps16 hl
  | 4, _ => steps16 hl
  | 5, _ => steps16 hl
  | 6, _ => steps16 hl
  | 7, _ => steps16 hl
  | 8, _ => steps16 hl

/-- **S3-HC-16**, W before J (S1 §68; C32, C44–C47, C51 item 2(d)). `P` writes `X` through its kept
observation `a` before it joins `Q`. The execution is encapsulated, corresponds to its graph, and
the graph is consistent; the pair of the two writes is in the domain of `SyncOrdered` (`Domain`). No
path of `hb` relates the two write events, in either direction, and `SyncOrdered` is refuted by this
pair. Twin: `HC16_twin`.

`HandoffOrdered`, `LifetimeOrdered` and S1 §68.3 are not stated; the obligations `OB-C20` and
`OB-C24` are not closed by a graph written by hand. -/
theorem HC16 :
    EncapRun pm kAtomic mutexLayout wjσ wjL ∧ Corresponds wjG.toGraph wjσ wjL wjK ∧
    wjG.toGraph.EventConsistent ∧ Domain wjσ wjL wjG wjK 3 4 7 5 8 9 ∧
    ¬ wjG.toGraph.HB 4 5 ∧ ¬ wjG.toGraph.HB 5 4 ∧
    ¬ SyncOrdered kAtomic mutexLayout refOrders wjσ wjL wjG.toGraph wjK := by
  have hp : ConflictPair kAtomic mutexLayout refOrders wjσ wjL 3 4 ⟨3, .write, none, .observe⟩
      ⟨3, .write, none, .observe⟩ :=
    conflictPair_of (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  have he : ¬ ExclusivePair kAtomic wjσ wjL 3 4 ⟨3, .write, none, .observe⟩
      ⟨3, .write, none, .observe⟩ := by decide
  have h₁ : ¬ wjG.toGraph.HB 4 5 := by decide +kernel
  have h₂ : ¬ wjG.toGraph.HB 5 4 := by decide +kernel
  exact ⟨HC16_run, corresponds_of_check _ _ _ [(2, 1)] _ _ _ (by decide +kernel) (by decide)
      (by decide +kernel), by decide +kernel,
    ⟨by decide, by decide, by decide, ⟨rfl, rfl, rfl⟩, hp, he, by decide, by decide, by decide,
      by decide, ⟨rfl, rfl, by decide, rfl, rfl⟩, ⟨rfl, rfl, by decide +kernel⟩,
      by decide +kernel⟩, h₁, h₂,
    fun h => (h 3 4 _ _ hp he (by decide) 4 5 rfl rfl).elim h₁ h₂⟩

/-- **S3-HC-16**, twin, J before W (S1 §68; C32.3, C44, C47, C51 item 2(d)). `P` joins `Q`, then
writes `X` through the same observation `a`. The pair of the two writes is in the same domain. The
path from the write of `Q` to the write of `P` is explicit: `po` to the completion of `Q`, `sw` to
the join, `po` to the write of `P`. `SyncOrdered` holds on the whole execution: every pair that it
quantifies is checked. -/
theorem HC16_twin :
    EncapRun pm kAtomic mutexLayout jwσ jwL ∧ Corresponds jwG.toGraph jwσ jwL jwK ∧
    jwG.toGraph.EventConsistent ∧ Domain jwσ jwL jwG jwK 3 7 6 9 7 8 ∧
    (jwG.toGraph.po 4 7 ∧ jwG.toGraph.SW 7 8 ∧ jwG.toGraph.po 8 9) ∧ jwG.toGraph.HB 4 9 ∧
    SyncOrdered kAtomic mutexLayout refOrders jwσ jwL jwG.toGraph jwK := by
  have h₁ : jwG.toGraph.po 4 7 := ⟨rfl, by decide⟩
  have h₂ : jwG.toGraph.SW 7 8 := .inr (.inr ⟨1, rfl, rfl⟩)
  have h₃ : jwG.toGraph.po 8 9 := ⟨rfl, by decide⟩
  exact ⟨HC16_twin_run, corresponds_of_check _ _ _ [(2, 1)] _ _ _ (by decide +kernel) (by decide)
      (by decide +kernel), by decide +kernel,
    ⟨by decide, by decide, by decide, ⟨rfl, rfl, rfl⟩,
      conflictPair_of (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide,
      ⟨rfl, rfl, by decide, rfl, rfl⟩, ⟨rfl, rfl, h₂⟩, by decide +kernel⟩,
    ⟨h₁, h₂, h₃⟩, .tail (.tail (.single (.inl h₁)) (.inr h₂)) (.inl h₃),
    syncOrdered_of_check (by decide +kernel)⟩

/-- **S3-HC-16**, order of two marks (B2.7, B5.6 as encoded by the toy instance): the mark 3 stands
for J, the mark 4 for W. Registered « J, then W », they run in the order W, J; registered « W, then
J », in the order J, W. The link between this order and the graphs of `HC16` and `HC16_twin` is not
stated. -/
theorem HC16_marks :
    marksRun 3 4 = some ([.alloc 0, .act 4, .act 3, .free 0], true) ∧
    marksRun 4 3 = some ([.alloc 0, .act 3, .act 4, .free 0], true) := by
  decide +kernel

end Case16

end Ern.Corpus.S3HCC
