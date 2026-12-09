import Ern.ControlFlow.EvalExecutor
import Ern.ControlFlow.EvalSafe
import Ern.ControlFlow.Counterexamples
import Ern.ControlFlow.LocalSoundness
import Ern.ConcurrencyModel.WitnessLegality
import Ern.ConcurrencyModel.WitnessMutex

/-!
# Evaluation model: witnesses

Witnesses and counterexamples of the statements of the evaluation model (sections B1.4.1.1 to
B1.4.1.5 and B1.4.7 of the design text, which is not normative). Each witness establishes that a
conjunction is satisfiable, and each rejection has an accepted twin. The states are those of the
witnesses of the concurrency model (`v0`, `v1`, `m2`); the runs are built by the executable check
(`Ern.ControlFlow.EvalExecutor`) from the initial state of Spec 1 §47. The expected verdict of a
witness comes from the clause it cites, never from the model. The effect on the logical store of
the requests of `EReq.Deferred` is a variable of every witness: none interprets it.

* `exitFails_counterexample_res`, `staleIdentity_counterexample_res`: the counterexamples of the
  control infrastructure on the step relation with results.
* `witness_class_reads_store`: a type contract that reads the logical store.
* `witness_wait_class`: the class of a pending request changes during a wait (C8).
* `witness_illFormed`: a request whose observation domain is empty.
* `witness_observe_atomic`, `witness_controller_access`: successes of the kernel that the safe
  interface excludes (C42, C22.4).
* `witness_write_contract`: a write refused by its type contract (Spec 1 §67.3).
* `witness_cas_contracts`: a strong and a weak contract of the compare-and-exchange (C39).
* `witness_region_product`: an ordinary read of two `Atomic` units (C36).
* `witness_mixed_region`: an ordinary read of an `Atomic` unit and of a leaf that is not `Atomic`.
* `witness_rmw_result`: an RMW whose result binds the observation of its step (C39).
* `witness_cas_failure`: a compare-and-exchange whose comparison fails (C39).
* `witness_untouched`, `witness_write_then_read`, `witness_avail_store_free`: the hypotheses of
  the statements on the logical store are satisfiable.
* `witness_local_typed`: the programs (b) and (c) of the local soundness witnesses of the control
  infrastructure, on the enriched instance (B1.1.9).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The counterexamples of the control infrastructure (B1.2.5, B1.3.3) -/

/-- **B1.2.5, B1.3.9 without `OpInterface.Regular`, on the step relation with results**: the
configuration `exitFailsCfg` has no step with results under either reading of the scope of a
trap, whatever the result function, and is in none of the situations of a configuration without a
step (`exitFails_counterexample`). -/
theorem exitFails_counterexample_res (R : ResultFn exitFails) (pol : TrapPolicy) :
    exitFailsCfg.Scoped ∧
    (∀ l cfg', ¬ EStepP (noRealFail exitFails) R pol exitFailsCfg l cfg') ∧
    ¬ exitFailsCfg.Finished 0 ∧ ¬ exitFailsCfg.Trapped 0 ∧ ¬ exitFailsCfg.PendingReject 0 ∧
    ¬ exitFailsCfg.LegalWait 0 ∧ ¬ pol.Halts exitFailsCfg ∧ ¬ exitFails.Regular := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, h10⟩ := exitFails_counterexample pol
  exact ⟨h1, noEStep_iff.2 h2, h3, h4, h5, h6, h7, h10⟩

/-- **B1.3.3 without the premise of `estep_other`, on the step relation with results**: on
`staleIdentity`, a step of context 1, the creation of a context to which the interface gives the
identity 0, changes the control state of context 0, whatever the result function
(`staleIdentity_counterexample`). -/
theorem staleIdentity_counterexample_res (R : ResultFn staleIdentity) :
    ∃ cfg' : Config staleIdentity,
      EStep (noRealFail staleIdentity) R staleCfg (.op 1 ReqKind.create () 0) cfg' ∧
      staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread := by
  refine ⟨_, .op (th := ⟨.run (.spawn (fun _ => ⟨ReqKind.create, rfl⟩) .trap .skip none), [],
    Env.empty, false⟩) (h := some .trap) (st' := ()) rfl rfl rfl (.inl id) rfl rfl, rfl, ?_⟩
  intro h
  have h' := congrArg (fun o : Option (Thread staleIdentity) => o.map fun th => th.kont.length) h
  exact absurd (show (some 1 : Option Nat) = some 0 from h') (by decide)

/-! ## Shared material -/

/-- The types of the units of the witnesses: the `Atomic` leaves 1 and 2 of `kAtomic` hold the
values below 2; the type of every other leaf admits every value. -/
def wTy (l : Nat) : Nat := if l = 1 ∨ l = 2 then 2 else 0

/-- The typed contract of the witnesses on `kAtomic`, with a strong compare-and-exchange. -/
abbrev wK : TyContract := natContract wTy true

/-- The type contracts of the witnesses: those of the fragment. -/
abbrev wT : TypeContracts := fragContracts kAtomic wK

/-- The enriched instance of the witnesses, for an effect `D` of the deferred requests on the
logical store. -/
abbrev wI (D : DeferredV) : OpInterface := evalInterface kAtomic mutexLayout wK wT D

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def erq (D : DeferredV) (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) :
    Prog (wI D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `g l` for the unit `l` (and the failure branch of a
compare-and-exchange whose comparison fails). -/
def emv (D : DeferredV) (c : Nat) (g : Nat → Nat := fun _ => 0) : Move (wI D) :=
  ⟨c, natPick kAtomic wTy true g false⟩

/-- The initial configuration of a program on the statics of `kAtomic`, with an empty logical
store. -/
def wInit (D : DeferredV) (p : Prog (wI D)) : Config (wI D) :=
  evalInit kAtomic mutexLayout wK wT D atomicStatics (fun _ => none) p

/-- The executor follows the schedule, with the results of the enriched instance and no
realization failure. -/
def wOk (D : DeferredV) (p : Prog (wI D)) (ms : List (Move (wI D))) (pol : TrapPolicy) : Bool :=
  (evalIExec kAtomic mutexLayout wK wT D).eok (noRealFail (wI D))
    (evalResult kAtomic mutexLayout wK wT D) pol (wInit D p) ms

/-- The trace of that run. -/
def wTrace (D : DeferredV) (p : Prog (wI D)) (ms : List (Move (wI D))) (pol : TrapPolicy) :
    List (StepLabel (wI D) × Config (wI D)) :=
  (evalIExec kAtomic mutexLayout wK wT D).etrace (noRealFail (wI D))
    (evalResult kAtomic mutexLayout wK wT D) pol (wInit D p) ms

/-- The last configuration of that run. -/
def wFinal (D : DeferredV) (p : Prog (wI D)) (ms : List (Move (wI D))) (pol : TrapPolicy) :
    Config (wI D) :=
  (evalIExec kAtomic mutexLayout wK wT D).efinal (noRealFail (wI D))
    (evalResult kAtomic mutexLayout wK wT D) pol (wInit D p) ms

/-- A schedule the executable check follows gives an enriched pre-execution (B1.1.8,
B1.4.1.1). -/
theorem wPreExec {D : DeferredV} {p : Prog (wI D)} {ms : List (Move (wI D))} {pol : TrapPolicy}
    (h : wOk D p ms pol = true) :
    EPreExec (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D) pol atomicStatics
      (fun _ => none) p (wTrace D p ms pol) (wFinal D p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-! ## A type contract that reads the logical store (Spec 1 §66.3; B1.4.1.2) -/

/-- A type contract of the ordinary read that reads the logical store: every leaf read that is
not `Atomic` has a content. It does not satisfy `TypeContracts.StoreFree`: it is the contract of
a counterexample, not a contract of the fragment. -/
def storeContracts (ks : KShared) : TypeContracts where
  readOK _ V _ _ ls := ∀ l ∈ ls, ¬ AtomicLeaf ks l → (V l).isSome = true
  writeOK _ _ _ _ _ _ := True
  readDec _ _ _ _ _ := inferInstance
  writeDec _ _ _ _ _ _ := inferInstanceAs (Decidable True)

/-- **Counterexample to the independence of the class from the logical store without
`TypeContracts.StoreFree`** (B1.4.1.2; Spec 1 §66.3). Under `storeContracts`, the ordinary read of
leaf 5 through the root authority, from the same inherited state: with a store that has a content
for the leaf the request is of class `ok`; with the empty store it is of class `reject` and has no
successful step. The contract is kept: the hypothesis `StoreFree` is necessary, and the contracts
of the fragment satisfy it (`fragContracts_storeFree`). -/
theorem witness_class_reads_store (D : DeferredV)
    (o : EObs kAtomic wK (.kernel (.read 0 [5]) ())) :
    ¬ (storeContracts kAtomic).StoreFree ∧
    (∃ st', EvalStep kAtomic mutexLayout wK (storeContracts kAtomic) D (.kernel (.read 0 [5]) ())
      0 o ((v0, [], []), fun _ => some 0) st') ∧
    (evalInterface kAtomic mutexLayout wK (storeContracts kAtomic) D).reject
      (.kernel (.read 0 [5]) ()) 0 o ((v0, [], []), fun _ => none) ∧
    ¬ ∃ st', EvalStep kAtomic mutexLayout wK (storeContracts kAtomic) D
      (.kernel (.read 0 [5]) ()) 0 o ((v0, [], []), fun _ => none) st' := by
  have hno : ¬ (storeContracts kAtomic).Permits (.kernel (.read 0 [5]) ()) 0 (v0, [], [])
      (fun _ => none) :=
    fun h => Bool.noConfusion (h 5 (List.mem_singleton_self 5) (by decide))
  refine ⟨fun h => ?_, ?_, .inl hno, (contract_reject hno).2.1⟩
  · exact hno ((h (v0, [], []) (fun _ => some 0) (fun _ => none) 0 0 [5]).1.1
      fun _ _ _ => rfl)
  · exact evalStep_exists_iff.2 ⟨fun _ _ _ => rfl, _, .kernel ⟨_, .ok (by decide), rfl⟩⟩

/-! ## The class of a pending request changes during a wait (C8; B1.4.1.5) -/

namespace WJoin

/-- `d := spawn(skip)`, then `join(d)` (C4, C8): the identity of the created context is the
result of the `spawn`. -/
def prog (D : DeferredV) : Prog (wI D) :=
  .seq (.spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap .skip (some 0))
    (.op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap)

/-- The creator runs to its `join`. -/
def toJoin (D : DeferredV) : List (Move (wI D)) := [emv D 0, emv D 0, emv D 0]

/-- The created context runs its body and terminates (C7). -/
def childEnds (D : DeferredV) : List (Move (wI D)) := [emv D 1, emv D 1]

end WJoin

set_option maxHeartbeats 1000000 in
/-- **Witness: the class of a pending request changes during a wait** (C8; B1.4.1.5). The creator
is in front of `join(1)`, the identity that the `spawn` returned, while context 1 is live: the
request is legal and not enabled, and the creator waits (`LegalWait`). After the steps of context
1 alone, which runs `terminate` (C7), the creator is in front of the same request
(`erun_same_request`), which now has a successful step: the creator no longer waits. Fragment:
both readings of the scope of a trap, every effect of the deferred requests on the store. -/
theorem witness_wait_class (D : DeferredV) (pol : TrapPolicy) :
    wOk D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D ++ [emv D 0]) pol = true ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).Fronts 0 (.join 1) ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).LegalWait 0 ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).Fronts 0 (.join 1) ∧
    (∃ st', EvalStep kAtomic mutexLayout wK wT D (.join 1) 0 ()
      (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).st st') ∧
    ¬ (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).LegalWait 0 := by
  have hf₁ : (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).Fronts 0 (.join 1) :=
    fronts_of_front? (by cases pol <;> rfl)
  have hf₂ : (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).Fronts 0
      (.join 1) := fronts_of_front? (by cases pol <;> rfl)
  have hstep : ∃ st', EvalStep kAtomic mutexLayout wK wT D (.join 1) 0 ()
      (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).st st' :=
    step_of_evalStep? _ _ _ _ _ (by cases pol <;> rfl)
  refine ⟨by cases pol <;> rfl, hf₁, ⟨.join 1, hf₁, fun _ => ⟨trivial, ?_⟩⟩, hf₂, hstep, ?_⟩
  · show JoinNotEnabled (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).st.1.1 0 1
    unfold JoinNotEnabled
    exact of_decide_eq_true (by cases pol <;> rfl)
  · rintro ⟨r, hf, hn⟩
    cases fronts_unique hf hf₂
    obtain ⟨st', hs⟩ := hstep
    exact (step_not_fail hs).2.2 (hn ())

/-! ## A request that is not well formed (B1.4.7) -/

/-- A typed contract without any valid value: a witness of an empty observation domain. -/
def emptyContract : TyContract where
  Ty := Unit
  tyOf _ := ()
  Valid _ _ := False
  Match _ _ _ := True
  Strong := true
  validDec _ _ := inferInstanceAs (Decidable False)
  matchDec _ _ _ := inferInstanceAs (Decidable True)

/-- **Witness: a request that is not well formed** (B1.4.7, B1.4.1.2). Under `emptyContract`, the
`readShared` of leaf 1 is not well formed: its observation domain is empty, and it has no
successful step, for want of an observation; it is of class `ok` by no vacuity (`ok_wf`). Twin:
under the contract of the witnesses the same request is well formed and has a successful step
from `v0` for every observation of its domain (C37). Fragment: every type contracts, every
store. -/
theorem witness_illFormed (T : TypeContracts) (D : DeferredV) (V : VStore) :
    ¬ (EReq.readShared 0 1 .seqCst).WF kAtomic emptyContract ∧
    (EObs kAtomic emptyContract (.readShared 0 1 .seqCst) → False) ∧
    (¬ ∃ (o : EObs kAtomic emptyContract (.readShared 0 1 .seqCst)) (st' : EState),
      EvalStep kAtomic mutexLayout emptyContract T D (.readShared 0 1 .seqCst) 0 o
        ((v0, [], []), V) st') ∧
    (EReq.readShared 0 1 .seqCst).WF kAtomic wK ∧
    ∀ o : EObs kAtomic wK (.readShared 0 1 .seqCst),
      ∃ st', EvalStep kAtomic mutexLayout wK T D (.readShared 0 1 .seqCst) 0 o
        ((v0, [], []), V) st' :=
  ⟨fun ⟨_, h⟩ => h, fun o => o.2, fun ⟨o, _⟩ => o.2, natContract_inhabited wTy true _,
    fun _ => evalStep_exists_iff.2 ⟨trivial, _, .readShared (.ok (by decide))⟩⟩

/-! ## Successes of the kernel that the safe interface excludes (C42, C22.4; B1.4.1.2) -/

/-- **Witness: an ordinary read of an `Atomic` unit under `Observe`** (C42; B1.4.1.2). After
`derive(root, Observe, {1})`, the ordinary read of the `Atomic` leaf 1 through the `Observe`
authority 1 is a success of the kernel (Spec 1 §66), and no step of the safe interface: the rule
of C42 does not hold (`witness_d12`). Twin: in the initial state the same read through the root
authority, exercisable in `Modify`, is a step of the safe interface. Fragment: every provider
metadata, every store, every observation. -/
theorem witness_observe_atomic (pm : ProviderMeta) (D : DeferredV) (V : VStore)
    (o : EObs kAtomic wK (.kernel (.read 1 [1]) ())) :
    (∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.read 1 [1]) ()) 0 o
      ((v1, [], []), V) st') ∧
    (∀ st', ¬ SafeStep pm kAtomic mutexLayout wK wT D (.kernel (.read 1 [1]) ()) 0 o
      ((v1, [], []), V) st') ∧
    ∃ st', SafeStep pm kAtomic mutexLayout wK wT D (.kernel (.read 0 [1]) ()) 0 o
      ((v0, [], []), V) st' := by
  refine ⟨evalStep_exists_iff.2 ⟨trivial, _, .kernel witness_d12.2.2.1⟩,
    fun st' h => witness_d12.2.2.2.1 h.2.2.1,
    ⟨((v0, [], []), _), ⟨trivial, .kernel witness_d12.2.2.2.2.1, rfl⟩, ?_,
      witness_d12.2.2.2.2.2, trivial⟩⟩
  show EncapStep pm kAtomic mutexLayout (v0, [], []) (.kernel 0 (.read 0 [1])) (v0, [], [])
  exact ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩

/-- The typed contract of the witness on `kMutex`: every value is valid. -/
abbrev mK : TyContract := natContract (fun _ => 0) true

/-- **Witness: an access to the controller of a mutex** (C22.4; B1.4.1.2). On the reference
mutex with its entry, the ordinary read of the controller `lock` through the root authority of
the mutex is a success of the kernel (Spec 1 §66), and no step of the safe interface: the
restriction of C22.4 does not hold (corpus case R28). Twin: the same read before `newMutex`, when
the registry has no entry, is a step of the safe interface. Fragment: every provider metadata,
every store, every observation. -/
theorem witness_controller_access (pm : ProviderMeta) (D : DeferredV) (V : VStore)
    (o : EObs kMutex mK (.kernel (.read 0 [2]) ())) :
    (∃ st', EvalStep kMutex mutexLayout mK (fragContracts kMutex mK) D
      (.kernel (.read 0 [2]) ()) 0 o ((m2, regFree, []), V) st') ∧
    (∀ st', ¬ SafeStep pm kMutex mutexLayout mK (fragContracts kMutex mK) D
      (.kernel (.read 0 [2]) ()) 0 o ((m2, regFree, []), V) st') ∧
    ∃ st', SafeStep pm kMutex mutexLayout mK (fragContracts kMutex mK) D
      (.kernel (.read 0 [2]) ()) 0 o ((m2, [], []), V) st' := by
  have hl : ∀ reg : SyncReg, LStep kMutex mutexLayout (.kernel 0 (.read 0 [2])) (m2, reg, [])
      (m2.set (m2.view 0), reg, []) := fun _ => .kernel ⟨_, .ok (by decide), rfl⟩
  have hno : ¬ ControllerRestriction pm mutexLayout (m2, regFree, []) (.kernel 0 (.read 0 [2]))
      (m2.set (m2.view 0), regFree, []) := by decide_ctl
  have hat : AtomicOrdinaryOK kMutex m2 (.kernel 0 (.read 0 [2])) := by
    intro l hl _
    rw [List.mem_singleton.1 hl]
    exact ⟨by decide, by decide⟩
  refine ⟨evalStep_exists_iff.2 ⟨trivial, _, hl regFree⟩, fun st' h => ?_,
    ⟨((m2.set (m2.view 0), [], []), _), ⟨trivial, hl [], rfl⟩, ?_, hat, trivial⟩⟩
  · exact hno ((ctlRestriction_succ pm h.1.2.1 (hl regFree)).1 h.2.1.2.1)
  · show EncapStep pm kMutex mutexLayout (m2, [], []) (.kernel 0 (.read 0 [2]))
      (m2.set (m2.view 0), [], [])
    exact ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩

/-! ## A write refused by its type contract (Spec 1 §67.3; B1.4.7) -/

/-- **Witness: a write refused by its type contract** (Spec 1 §67.3; B1.4.7). The ordinary write
of the `Atomic` leaf 1 through the root authority satisfies the preconditions of the reference
machine (`Write3Pre`), whose label does not carry the content. With the content 5, which is not a
valid value of the type of the unit, the type contract fails: the request is of class `reject`
and has no successful step. Twin: with the valid content 1 the request has a successful step.
The preconditions of the reference machine do not imply the type contract. Fragment: every
store. -/
theorem witness_write_contract (D : DeferredV) (V : VStore) :
    Write3Pre (v0.view 0) 0 [1] ∧
    (∃ s', LStep kAtomic mutexLayout (.kernel 0 (.write 0 [1])) (v0, [], []) s') ∧
    (wI D).reject (.kernel (.write 0 [1]) fun _ => 5) 0 () ((v0, [], []), V) ∧
    (¬ ∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.write 0 [1]) fun _ => 5) 0 ()
      ((v0, [], []), V) st') ∧
    ∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.write 0 [1]) fun _ => 1) 0 ()
      ((v0, [], []), V) st' := by
  have hl : LStep kAtomic mutexLayout (.kernel 0 (.write 0 [1])) (v0, [], [])
      (v0.set (write3Eff (v0.view 0) [1]), [], []) := .kernel ⟨_, .ok (by decide), rfl⟩
  have hno : ¬ wT.Permits (.kernel (.write 0 [1]) fun _ => 5) 0 (v0, [], []) V := fun h =>
    absurd (h 1 (List.mem_singleton_self 1) (by decide)) (by decide)
  refine ⟨by decide, ⟨_, hl⟩, .inl hno, (contract_reject hno).2.1,
    evalStep_exists_iff.2 ⟨fun l hl' _ => ?_, _, hl⟩⟩
  rw [List.mem_singleton.1 hl']
  exact Or.inr (by decide : (1 : Nat) < 2)

/-! ## Strong and weak compare-and-exchange (C39; B1.4.7) -/

/-- **Witness: a strong and a weak contract of the compare-and-exchange** (C39; B1.4.7). For the
compare-and-exchange of leaf 1 expecting 1, the observation domain is inhabited under both
contracts: the success branch with the observed value 1, and the failure branch with the observed
value 0. The failure branch with the observed value 1, a failure although the comparison holds,
is an observation of the weak contract and not of the strong one. The strength is a parameter of
the contract: neither is the compare-and-exchange of the language. -/
theorem witness_cas_contracts :
    (∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .seqCst .seqCst 1 0), o.1 = (1, true)) ∧
    (∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .seqCst .seqCst 1 0), o.1 = (0, false)) ∧
    (¬ ∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .seqCst .seqCst 1 0),
      o.1 = (1, false)) ∧
    (∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .seqCst .seqCst 1 0), o.1 = (1, true)) ∧
    (∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .seqCst .seqCst 1 0),
      o.1 = (0, false)) ∧
    ∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .seqCst .seqCst 1 0),
      o.1 = (1, false) := by
  refine ⟨⟨⟨(1, true), Or.inr (by decide : (1 : Nat) < 2), fun _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    ⟨⟨(0, false), Or.inr (by decide : (0 : Nat) < 2), fun h => Bool.noConfusion h,
      fun _ h => absurd h (by decide)⟩, rfl⟩, ?_,
    ⟨⟨(1, true), Or.inr (by decide : (1 : Nat) < 2), fun _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    ⟨⟨(0, false), Or.inr (by decide : (0 : Nat) < 2), fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h⟩, rfl⟩,
    ⟨⟨(1, false), Or.inr (by decide : (1 : Nat) < 2), fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h⟩, rfl⟩⟩
  rintro ⟨o, e⟩
  have h : o.1.2 = true := o.2.2.2 rfl (congrArg Prod.fst e)
  rw [e] at h
  cases h

/-! ## An ordinary read of two `Atomic` units (C36; B1.4.7) -/

/-- **Witness: an ordinary read of two `Atomic` units** (C36; B1.4.7). The ordinary read of the
`Atomic` leaves 1 and 2 through the root authority, from one state: each of the four pairs of
valid values is the pair of components of an observation, the request has a successful step with
it, and its result holds the two values. The components are independent: the domain is the
product, and there is no global snapshot. Fragment: every store. -/
theorem witness_region_product (D : DeferredV) (V : VStore) :
    ∀ p ∈ [((0 : Nat), (0 : Nat)), (0, 1), (1, 0), (1, 1)],
      ∃ o : EObs kAtomic wK (.kernel (.read 0 [1, 2]) ()),
        (∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.read 0 [1, 2]) ()) 0 o
          ((v0, [], []), V) st') ∧
        resultOf kAtomic wK (.kernel (.read 0 [1, 2]) ()) o (v0, [], []) V =
          .vals [some p.1, some p.2] := by
  have hl : LStep kAtomic mutexLayout (.kernel 0 (.read 0 [1, 2])) (v0, [], [])
      (v0.set (v0.view 0), [], []) := .kernel ⟨_, .ok (by decide), rfl⟩
  intro p hp
  refine ⟨fun l _ _ => natVal (wTy l) (if l = 1 then p.1 else p.2),
    evalStep_exists_iff.2 ⟨trivial, _, hl⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-! ## An ordinary read of a mixed region (B1.4.1.4) -/

namespace WMixed

/-- An ordinary write of 7 in leaf 5, which is not `Atomic`, then an ordinary read of the region
of the `Atomic` leaf 1 and of leaf 5, whose result is bound from variable 0. -/
def prog (D : DeferredV) : Prog (wI D) :=
  .seq (erq D (.kernel (.write 0 [5]) fun _ => 7))
    (erq D (.kernel (.read 0 [1, 5]) ()) (x := some 0))

/-- The context writes. -/
def toRead (D : DeferredV) : List (Move (wI D)) := [emv D 0, emv D 0, emv D 0]

/-- The context reads, observing the value 1 for the `Atomic` leaf 1. -/
def reads (D : DeferredV) : List (Move (wI D)) := [emv D 0 fun _ => 1]

end WMixed

/-- **Witness: an ordinary read of a mixed region** (B1.4.1.4; Spec 1 §66, §67; C36). After the
ordinary write of 7 in leaf 5, which is not `Atomic`, the logical store holds 7 for it and
nothing for the `Atomic` leaf 1. The ordinary read of the region `{1, 5}` then returns, for leaf
1, the value 1 that its step observes, and for leaf 5 the content 7 of the store: variables 0 and
1 hold them. Twin: from the empty store the same read returns the observed value for leaf 1 and
no content for leaf 5. Fragment: both readings of the scope of a trap, every effect of the
deferred requests on the store. -/
theorem witness_mixed_region (D : DeferredV) (pol : TrapPolicy) :
    AtomicLeaf kAtomic 1 ∧ ¬ AtomicLeaf kAtomic 5 ∧
    wOk D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol = true ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D) pol).st.2 5 = some 7 ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D) pol).st.2 1 = none ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).envAt 0 0 = some 1 ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).envAt 0 1 = some 7 ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).Finished 0 ∧
    resultOf kAtomic wK (.kernel (.read 0 [1, 5]) ())
      (natPick kAtomic wTy true (fun _ => 1) false (.kernel (.read 0 [1, 5]) ())) (v0, [], [])
      (fun _ => none) = .vals [some 1, none] :=
  ⟨by decide, by decide, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    by cases pol <;> rfl, by cases pol <;> rfl, finished_of_status (by cases pol <;> rfl), rfl⟩

/-! ## An RMW whose result binds the observation of its step (C39; B1.4.7) -/

namespace WRmw

/-- An RMW on the `Atomic` leaf 1 through the root authority, with the total modification function
`v ↦ 1 - v`, whose result is bound from variable 0. -/
def prog (D : DeferredV) : Prog (wI D) :=
  erq D (.rmw 0 1 .seqCst fun v => 1 - v) (x := some 0)

end WRmw

/-- **Witness: an RMW whose result binds the observation of its step** (C39; B1.4.7). The request
carries no observed value. With the observation 0 its step returns the observed value 0 and the
written value 1; with the observation 1, the observed value 1 and the written value 0: the
written value is the image of the observation of the same step, and the request and the state
are the same. Every such step leaves the inherited state unchanged (`shared_state`), and the
modification function keeps the valid values (`EReq.ValidOperands`). Fragment: both readings of
the scope of a trap. -/
theorem witness_rmw_result (D : DeferredV) (pol : TrapPolicy) :
    (EReq.rmw 0 1 .seqCst fun v => 1 - v).ValidOperands kAtomic wK ∧
    wOk D (WRmw.prog D) [emv D 0 fun _ => 0] pol = true ∧
    tags (wTrace D (WRmw.prog D) [emv D 0 fun _ => 0] pol) = [(0, .op)] ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 0] pol).envAt 0 0 = some 0 ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 0] pol).envAt 0 1 = some 1 ∧
    wOk D (WRmw.prog D) [emv D 0 fun _ => 1] pol = true ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 1] pol).envAt 0 0 = some 1 ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 1] pol).envAt 0 1 = some 0 := by
  refine ⟨fun v _ => ?_, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl⟩
  show (2 : Nat) = 0 ∨ 1 - v < 2
  omega

/-! ## A compare-and-exchange whose comparison fails (C39) -/

namespace WCas

/-- A compare-and-exchange on the `Atomic` leaf 1 through the root authority, expecting 1 and
replacing by 0, whose result is bound from variable 0. -/
def prog (D : DeferredV) : Prog (wI D) :=
  erq D (.cas 0 1 .seqCst .seqCst 1 0) (x := some 0)

end WCas

/-- **Witness: a compare-and-exchange whose comparison fails** (C39; B1.4.1.5). With the observed
value 0, which is not the expected value 1, the request takes an operation step, not a failure
step: it is a success of the evaluation (`step_not_fail`). Its result is the observed value 0 and
the status of the failure branch; the inherited state is unchanged and the context finishes.
Twin: with the observed value 1 the step is on the success branch and its result is the observed
value 1 and the status of the success branch. Fragment: both readings of the scope of a trap. -/
theorem witness_cas_failure (D : DeferredV) (pol : TrapPolicy) :
    wOk D (WCas.prog D) [emv D 0 fun _ => 0] pol = true ∧
    tags (wTrace D (WCas.prog D) [emv D 0 fun _ => 0] pol) = [(0, .op)] ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).envAt 0 0 = some 0 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).envAt 0 1 = some 0 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).st.1 = (v0, [], []) ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).Finished 0 ∧
    wOk D (WCas.prog D) [emv D 0 fun _ => 1] pol = true ∧
    tags (wTrace D (WCas.prog D) [emv D 0 fun _ => 1] pol) = [(0, .op)] ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 1] pol).envAt 0 0 = some 1 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 1] pol).envAt 0 1 = some 1 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 1] pol).Finished 0 :=
  ⟨by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    by cases pol <;> rfl, finished_of_status (by cases pol <;> rfl), by cases pol <;> rfl,
    by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    finished_of_status (by cases pol <;> rfl)⟩

/-! ## The hypothesis on the steps that leave a leaf untouched (B1.4.1.4) -/

/-- **The hypothesis `Untouched` is satisfiable** (B1.4.1.4). The operation step of the ordinary
read of the region `{1, 5}` leaves leaf 5 untouched, whatever the effect of the deferred requests
on the store; and for a request with an uninterpreted effect on the store, here `terminate`, the
hypothesis holds of the parameter that keeps the store. That parameter is a witness of the
hypothesis: it is not the effect of `terminate` on the store. -/
theorem witness_untouched (D : DeferredV) (o : EObs kAtomic wK (.kernel (.read 0 [1, 5]) ()))
    (w : Nat) :
    Untouched (ks := kAtomic) (L := mutexLayout) (K := wK) (T := wT) D 5
      (.op 0 (.kernel (.read 0 [1, 5]) ()) o w) ∧
    ∃ D' : DeferredV, Untouched (ks := kAtomic) (L := mutexLayout) (K := wK) (T := wT) D' 5
      (.op 0 .terminate () w) :=
  ⟨⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
    ⟨fun _ _ _ _ V => V, fun h => Bool.noConfusion h, fun _ _ _ _ => rfl⟩⟩

/-- **The hypotheses of `write_then_read` are satisfiable** (B1.4.1.4). From the initial
configuration of the program that writes 7 in leaf 5, the operation step of the write exists, and
after it the component of leaf 5 in the result of an ordinary read of the region `{1, 5}` is 7,
whatever the read observes for the `Atomic` leaf 1. The run after the write is empty here; a run
with steps is `witness_mixed_region`. -/
theorem witness_write_then_read (D : DeferredV) (pol : TrapPolicy)
    (o' : (l : Nat) → l ∈ [1, 5] → AtomicLeaf kAtomic l → { v : Nat // wK.Valid (wK.tyOf l) v }) :
    ∃ cfg₁ : Config (wI D),
      EStep (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D)
        (wInit D (erq D (.kernel (.write 0 [5]) fun _ => 7)))
        (.op 0 (.kernel (.write 0 [5]) fun _ => 7) () 0) cfg₁ ∧
      (readVals kAtomic wK cfg₁.st.2 [1, 5] o')[1]? = some (some 7) := by
  have hs : EvalStep kAtomic mutexLayout wK wT D (.kernel (.write 0 [5]) fun _ => 7) 0 ()
      ((v0, [], []), fun _ => none)
      ((v0.set (write3Eff (v0.view 0) [5]), [], []),
        updateV kAtomic D (.kernel (.write 0 [5]) fun _ => 7) 0 () (v0, [], [])
          (v0.set (write3Eff (v0.view 0) [5]), [], []) fun _ => none) :=
    ⟨fun l hl ha => absurd (List.mem_singleton.1 hl ▸ ha) (by decide),
      .kernel ⟨_, .ok (by decide), rfl⟩, rfl⟩
  have hw : EStep (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D)
      (wInit D (erq D (.kernel (.write 0 [5]) fun _ => 7)))
      (.op 0 (.kernel (.write 0 [5]) fun _ => 7) () 0) _ :=
    .op (h := some .trap) rfl rfl hs (.inl id) rfl rfl
  exact ⟨_, hw, write_then_read (pol := pol) hw .nil (List.mem_singleton_self 5) (by decide)
    (fun _ h => absurd h List.not_mem_nil) [1, 5] o' 1 (by decide) rfl⟩

/-- **The hypothesis of `ctlClass_store_free` on the realization parameters is satisfiable**
(B1.3.5, B1.4.1.2): the availability of the parameters without a fallible request does not read
the logical store. -/
theorem witness_avail_store_free (D : DeferredV) (r : EReq) (c : Nat) (s : RefState)
    (V V' : VStore) :
    (noRealFail (wI D)).avail r c (s, V) ↔ (noRealFail (wI D)).avail r c (s, V') :=
  Iff.rfl

/-! ## The local soundness witnesses of the control infrastructure (B1.1.9) -/

namespace WLocal

/-- The typed contract on the contract `W10.kA` of the local soundness witnesses: `bound` is the
type of every unit; `0` admits every value. -/
abbrev lK (bound : Nat) : TyContract := natContract (fun _ => bound) true

/-- The type contracts: those of the fragment. -/
abbrev lT (bound : Nat) : TypeContracts := fragContracts W10.kA (lK bound)

/-- The enriched instance on `W10.kA`. -/
abbrev lI (bound : Nat) (D : DeferredV) : OpInterface :=
  evalInterface W10.kA mutexLayout (lK bound) (lT bound) D

/-- `store(u, v)`: an atomic store of the content `v` on `u` (C39). -/
def write (bound : Nat) (D : DeferredV) (v : Env → Nat) : Prog (lI bound D) :=
  .op (fun env => ⟨.store 0 [0] (some .relaxed) fun _ => v env, rfl⟩) (fun _ => 0) none .trap

/-- `x := readShared(u)`: the result is bound to the variable `x` (C37). -/
def read (bound : Nat) (D : DeferredV) (x : Nat) : Prog (lI bound D) :=
  .op (fun _ => ⟨.readShared 0 0 .relaxed, rfl⟩) (fun _ => 0) (some x) .trap

/-- Program (b): `store(u, v); x := readShared(u); read(buffer[x])`. -/
def progB (bound : Nat) (D : DeferredV) (v : Nat) : Prog (lI bound D) :=
  .seq (write bound D fun _ => v)
    (.seq (read bound D 0)
      (.op (fun env => ⟨.kernel (.read 1 [2 + env 0]) (), rfl⟩) (fun _ => 0) none .trap))

/-- Program (c): `d := spawn(skip); store(u, d); x := readShared(u); join(x)`. -/
def progC (bound : Nat) (D : DeferredV) : Prog (lI bound D) :=
  .seq (.spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap .skip (some 0))
    (.seq (write bound D fun env => env 0)
      (.seq (read bound D 1) (.op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap)))

/-- A move of context 0 supplying the value `x` where an observation is needed. -/
def lmv (bound : Nat) (D : DeferredV) (x : Nat := 0) : Move (lI bound D) :=
  ⟨0, natPick W10.kA (fun _ => bound) true (fun _ => x) false⟩

/-- Context 0 takes `n` steps, its read observes `x`, and it reaches its next request. -/
def sched (bound : Nat) (D : DeferredV) (n x : Nat) : List (Move (lI bound D)) :=
  List.replicate n (lmv bound D) ++ [lmv bound D x] ++ [lmv bound D]

/-- The executor follows the schedule. -/
def ok (bound : Nat) (D : DeferredV) (p : Prog (lI bound D)) (ms : List (Move (lI bound D)))
    (pol : TrapPolicy) : Bool :=
  (evalIExec W10.kA mutexLayout (lK bound) (lT bound) D).eok (noRealFail (lI bound D))
    (evalResult W10.kA mutexLayout (lK bound) (lT bound) D) pol
    (evalInit W10.kA mutexLayout (lK bound) (lT bound) D W10.statics (fun _ => none) p) ms

/-- The last configuration of that run. -/
def final (bound : Nat) (D : DeferredV) (p : Prog (lI bound D)) (ms : List (Move (lI bound D)))
    (pol : TrapPolicy) : Config (lI bound D) :=
  (evalIExec W10.kA mutexLayout (lK bound) (lT bound) D).efinal (noRealFail (lI bound D))
    (evalResult W10.kA mutexLayout (lK bound) (lT bound) D) pol
    (evalInit W10.kA mutexLayout (lK bound) (lT bound) D W10.statics (fun _ => none) p) ms

end WLocal

set_option maxHeartbeats 1000000 in
/-- **The programs (b) and (c) of the local soundness witnesses, on the enriched instance**
(B1.1.9; Spec 1 §66; C8, C37). Under a typed contract whose type admits every value, the
observation domain of the `readShared` holds 5 and 9: program (b), whose read observes 5, reaches
the ordinary read of the leaf of index 5 of the buffer, which does not exist, of class `reject`
(Spec 1 §66.1); program (c), whose read observes 9, reaches `join(9)`, an identifier unknown to
the execution, of class `reject` (C8). These are the verdicts of `witness_w10_b` and
`witness_w10_c`. Under a contract whose type admits the values below 2 only, neither value is an
observation of the `readShared`: the domain is determined by the contract, and whether a program
is locally sound over it is not stated here. Fragment: both readings of the scope of a trap. -/
theorem witness_local_typed (D : DeferredV) (pol : TrapPolicy) :
    WLocal.ok 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol = true ∧
    (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).PendingReject 0 ∧
    WLocal.ok 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol = true ∧
    (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).PendingReject 0 ∧
    (¬ ∃ o : EObs W10.kA (WLocal.lK 2) (.readShared 0 0 .relaxed), o.1 = 5) ∧
    ¬ ∃ o : EObs W10.kA (WLocal.lK 2) (.readShared 0 0 .relaxed), o.1 = 9 := by
  have hb : (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).st.1 =
      (writeSharedCEff (SC.ofS3 (S3.init W10.statics)) 0 [0], [], []) := by cases pol <;> rfl
  have hc : (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).st.1 =
      (writeSharedCEff (spawnEff (SC.ofS3 (S3.init W10.statics)) 0 [] []) 0 [0], [], []) := by
    cases pol <;> rfl
  refine ⟨by cases pol <;> rfl,
    ⟨.kernel (.read 1 [7]) (), fronts_of_front? (by cases pol <;> rfl), fun _ => .inr ?_⟩,
    by cases pol <;> rfl,
    ⟨.join 9, fronts_of_front? (by cases pol <;> rfl), fun _ => .inr ?_⟩,
    fun ⟨o, e⟩ => ?_, fun ⟨o, e⟩ => ?_⟩
  · show opStepC W10.kA.toK (.read 1 [7]) 0
      (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).st.1.1 .reject
    rw [hb]
    exact ⟨.reject, .reject (by decide), rfl⟩
  · show JoinReject (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).st.1.1 0 9
    rw [hc]
    unfold JoinReject
    decide
  · have h : (2 : Nat) = 0 ∨ o.1 < 2 := o.2
    rw [e] at h
    exact absurd h (by decide)
  · have h : (2 : Nat) = 0 ∨ o.1 < 2 := o.2
    rw [e] at h
    exact absurd h (by decide)

end Ern.ControlFlow
