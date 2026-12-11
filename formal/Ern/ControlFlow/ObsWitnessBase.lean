import Ern.ControlFlow.ObsExecutor
import Ern.ControlFlow.SyncSource
import Ern.ControlFlow.GraphWitnessesSafeStore

/-!
# Evaluation model with two content regimes: material of the witnesses

Material shared by the witnesses of the instance `obsInterface` (B1.4.1.4, B1.4.7; B1.8, P35): the
executor of the raw instance on the statics of the atomic witnesses, parametrized by the bounds of
the contract of values. The typed executions are executions of the raw instance whose observation
components are valid (B1.8, P35), so the witnesses are built on the raw instance.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- The raw instance on the statics of `kAtomic` with the contract of the bounds `ty`. -/
abbrev owI (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV) : OpInterface :=
  obsInterface kAtomic mutexLayout (rawK (gK ty)) T D

section

variable (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV)

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def owOp (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) :
    Prog (owI ty T D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `ga l` for the `Atomic` unit `l` and the value
`gs l` for the `Synchronized` leaf `l`. -/
def owMv (c : Nat) (ga : Nat → Nat := fun _ => 0) (gs : Nat → Nat := fun _ => 0) :
    Move (owI ty T D) :=
  ⟨c, rawPickO kAtomic (gK ty) ga gs false⟩

/-- The initial configuration of a program, with the logical store `V₀`. -/
def owInit (V₀ : VStore) (p : Prog (owI ty T D)) : Config (owI ty T D) :=
  obsInit kAtomic mutexLayout (rawK (gK ty)) T D atomicStatics V₀ p

/-- The executor follows the schedule, with no realization failure. -/
def owOk (V₀ : VStore) (p : Prog (owI ty T D)) (ms : List (Move (owI ty T D))) (pol : TrapPolicy) :
    Bool :=
  (obsIExec kAtomic mutexLayout (rawK (gK ty)) T D).eok (noRealFail (owI ty T D))
    (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol (owInit ty T D V₀ p) ms

/-- The trace of that run. -/
def owTrace (V₀ : VStore) (p : Prog (owI ty T D)) (ms : List (Move (owI ty T D)))
    (pol : TrapPolicy) : List (StepLabel (owI ty T D) × Config (owI ty T D)) :=
  (obsIExec kAtomic mutexLayout (rawK (gK ty)) T D).etrace (noRealFail (owI ty T D))
    (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol (owInit ty T D V₀ p) ms

/-- The last configuration of that run. -/
def owFinal (V₀ : VStore) (p : Prog (owI ty T D)) (ms : List (Move (owI ty T D)))
    (pol : TrapPolicy) : Config (owI ty T D) :=
  (obsIExec kAtomic mutexLayout (rawK (gK ty)) T D).efinal (noRealFail (owI ty T D))
    (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol (owInit ty T D V₀ p) ms

/-- The operation steps of that run. -/
def owSteps (V₀ : VStore) (p : Prog (owI ty T D)) (ms : List (Move (owI ty T D)))
    (pol : TrapPolicy) : List (ObsRec kAtomic (rawK (gK ty))) :=
  obsRecs (owInit ty T D V₀ p).st (owTrace ty T D V₀ p ms pol)

/-- The named states of that run. -/
def owNamed (V₀ : VStore) (p : Prog (owI ty T D)) (ms : List (Move (owI ty T D)))
    (pol : TrapPolicy) : Nat → RefState :=
  oNamed (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol)

variable {ty T D}

/-- A schedule the executable check follows gives a pre-execution of the raw instance (B1.1.8;
B1.8, P35). -/
theorem owPreExec {V₀ : VStore} {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))}
    {pol : TrapPolicy} (h : owOk ty T D V₀ p ms pol = true) :
    OPreExec (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      atomicStatics V₀ p (owTrace ty T D V₀ p ms pol) (owFinal ty T D V₀ p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-- A schedule the executable check follows, with a consistent graph and the checks of the
correspondence, gives an execution of the raw instance (B1.1.8; B1.8, P35). -/
theorem owExec {n : Nat} {V₀ : VStore} {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))}
    {G : ListGraph n Nat Nat Nat Nat} {evs : List (Fin n)} {starts completes : List (Nat × Fin n)}
    (creates : List (Nat × Nat)) (h : owOk ty T D V₀ p ms .localStop = true)
    (hc : G.toGraph.EventConsistent)
    (h1 : kcheck G (oprojLabels (owTrace ty T D V₀ p ms .localStop)) creates evs starts
      completes = true)
    (h2 : createsOK (owNamed ty T D V₀ p ms .localStop)
      (oprojLabels (owTrace ty T D V₀ p ms .localStop)) creates = true)
    (h3 : ∀ e, roleFromOK (owNamed ty T D V₀ p ms .localStop)
      (oprojLabels (owTrace ty T D V₀ p ms .localStop)) (listK evs starts completes) e
      (G.toGraph.sync? e) = true) :
    OExecution (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D)
      .localStop atomicStatics V₀ p (owTrace ty T D V₀ p ms .localStop)
      (owFinal ty T D V₀ p ms .localStop) G.toGraph (listK evs starts completes) :=
  ⟨owPreExec h, hc, finitePast_fin _, corresponds_of_check _ _ _ creates _ _ _ h1 h2 h3⟩

end

/-! ## Boolean checks (B1.4.7; B1.8, P35) -/

section Checks

variable {ks : KShared} {K : TyContract}

/-- A leaf with an observed `Synchronized` value is one of `EReq.obsLeaves`. -/
theorem syncAt_mem {r : EReq} {o : SyncObs ks K r} {l v : Nat} (h : r.syncAt o l = some v) :
    l ∈ r.obsLeaves := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      simp only [EReq.syncAt] at h
      split at h
      · rename_i hc; exact hc.1
      · cases h
    | _ => cases h
  | _ => cases h

/-- A leaf with an observed value, `Atomic` or `Synchronized`, is one of `EReq.obsLeaves`. -/
theorem obsAtO_mem {r : EReq} {o : OObs ks K r} {l v : Nat} (h : r.obsAtO o l = some v) :
    l ∈ r.obsLeaves := by
  unfold EReq.obsAtO at h
  split at h
  · rename_i h'; exact obsAt_mem h'
  · exact syncAt_mem h

/-- The check of the typed observations of the steps of a trace of the raw instance. -/
def typedObsB (K : TyContract) (steps : List (ObsRec ks (rawK K))) : Bool :=
  steps.all fun x => x.req.obsLeaves.all fun l =>
    match x.req.obsAtO x.obs l with
    | some v => @decide (K.Valid (K.tyOf l) v) (K.validDec _ _)
    | none => true

/-- Soundness of `typedObsB`. -/
theorem typedObs_of_check {steps : List (ObsRec ks (rawK K))} (h : typedObsB K steps = true) :
    TypedObs K steps := by
  intro x hx l v hv
  have := List.all_eq_true.1 (List.all_eq_true.1 h x hx) l (obsAtO_mem hv)
  rw [hv] at this
  exact @of_decide_eq_true _ (K.validDec _ _) this

/-- The check of the correspondence of the `Synchronized` observations on the steps of a trace. -/
def syncCorrB {E U V S : Type} (ks : KShared) (st₀ : EState) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) [DecidableRel G.HB] (ρ : StepEvents E) (init0 : Nat → Nat) :
    Bool :=
  (List.range steps.length).all fun j =>
    match steps[j]? with
    | some x => x.req.obsLeaves.all fun l =>
      match x.req.syncAt x.obs.2 l with
      | some v => decide (Justified ks st₀ steps G ρ init0 j l v)
      | none => true
    | none => true

/-- Soundness of `syncCorrB`. -/
theorem syncCorr_of_check {E U V S : Type} {st₀ : EState} {steps : List (ObsRec ks K)}
    {G : Events.Graph E Nat U V S} [DecidableRel G.HB] {ρ : StepEvents E} {init0 : Nat → Nat}
    (h : syncCorrB ks st₀ steps G ρ init0 = true) : SyncCorr ks st₀ steps G ρ init0 := by
  intro j x l v hx hv
  have hj : j < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [hx] at this
  have := List.all_eq_true.1 this l (syncAt_mem hv)
  rw [hv] at this
  exact of_decide_eq_true this

/-- The named states past the last step are the state the steps reach. -/
theorem eNamed_ge {st : EState} {xs : List (OpStep ks K)} {i : Nat} (h : xs.length ≤ i) :
    eNamed st xs i = eNamed st xs xs.length := by
  unfold eNamed
  rw [List.getElem?_eq_none h, List.getElem?_eq_none (Nat.le_refl _)]

end Checks

/-! ## The central witness: program and schedule (B1.4.1.4; B1.8, P35) -/

namespace OW42

/-- The deferred effect of the instance, with the identity as passive representation of the name
of an authority. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance on the bounds `tyB`. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK tyB)

/-- The initial store of the witnesses of milestone 2, restricted to the domain of the instance:
the `Synchronized` leaf 3 leaves it. -/
def V0 : VStore := fun l =>
  if VDomO kAtomic (SC.ofS3 (S3.init atomicStatics)) l then bV0 l else none

/-- The declared initial contents: 0 for every leaf. -/
def init0 : Nat → Nat := fun _ => 0

/-- The program of `GW42.prog`, on the instance. The unit `x` is that of leaf 1, the leaf `p` is
the `Synchronized` leaf 3. Context 1 reads `x` with `acquire` and writes what it read in `p`;
context 2 reads `p` and writes what it read in `x` with `release`. -/
def prog : Prog (owI tyB T D) :=
  bseq [owOp tyB T D (.kernel (.derive 0 [1, 3] .observe) ()),
    owOp tyB T D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [owOp tyB T D (.readShared 1 1 .acquire) (x := some 0),
        .op (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) (fun _ => 0) none .trap])
      (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [owOp tyB T D (.kernel (.read 2 [3]) ()) (x := some 0),
        .op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
          .trap]) (some 1)]

/-- The schedule of `GW42.sched` with context 1 before context 2: the creator, context 1, then
context 2. The read of `x` and the read of `p` observe `v`. -/
def sched (v : Nat) : List (Move (owI tyB T D)) :=
  (List.replicate 10 0 ++ List.replicate 4 1 ++ List.replicate 4 2).map fun c =>
    owMv tyB T D c (fun _ => v) (fun _ => v)

/-- The trace. -/
abbrev tr (v : Nat) := owTrace tyB T D V0 prog (sched v) .localStop
/-- The operation steps. -/
abbrev steps (v : Nat) := owSteps tyB T D V0 prog (sched v) .localStop
/-- The named states. -/
abbrev σ (v : Nat) := owNamed tyB T D V0 prog (sched v) .localStop

end OW42

end Ern.ControlFlow
