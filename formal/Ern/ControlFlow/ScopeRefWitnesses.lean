import Ern.ControlFlow.ScopeExec
import Ern.ControlFlow.WitnessBase
import Ern.ConcurrencyModel.WitnessFrames

/-!
# Structured control on the reference instance: execution witnesses

Executions of the structured machine of B2.8.1 of the control flow design text on the reference
instance, from the initial state of Spec 1 §47, computed by the executor of
`Ern.ControlFlow.ScopeExec` (every computed run is a run). Each witness states the verdict that its
source clause gives, the verdict obtained, and its twin. A `reject` is checked by the relation of
its operation (Spec 1 §58), and the absence of a step by the statements of `ScopeForms`.

The statics (Spec 1 §47): place 0 is the provider (`Init`), place 1 the owner slot of the units,
place 2 an outer place `x` (`Init`), place 3 an outer place `y` (`Uninit`); each has a root
authority of the same index, held by frame 0. Units are allocated by `alloc 0 1 shape` and their
roots are numbered from 4.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ern.ControlFlow.ScopeRefW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B2

/-! ## Contracts -/

/-- The test contract of the frame witnesses of Spec 2 (nothing declared disjoint, nothing pinned,
every place deallocable, every deallocation compatible, every allocation satisfiable). -/
abbrev KF : KShared := kFrames

/-- The capacity contract (B2.1.4) on `KF`, for the slot 1. -/
abbrev KC (cap : Nat) : KShared := capKS KF [1] cap

instance (cap : Nat) : DecidablePred (KC cap).toK.Pinned :=
  fun _ => inferInstanceAs (Decidable False)
instance (cap : Nat) : DecidablePred (KC cap).toK.SharedMutable :=
  fun l => inferInstanceAs (Decidable (l ∈ ([] : List Nat)))
instance (cap : Nat) : DecidablePred (KC cap).toK.Deallocable :=
  fun _ => inferInstanceAs (Decidable True)
instance (cap : Nat) : ∀ p a, Decidable ((KC cap).toK.FreeCompat p a) :=
  fun _ _ => inferInstanceAs (Decidable True)
instance (cap : Nat) : ∀ p ls s, Decidable ((KC cap).toK.Satisfiable p ls s) :=
  fun _ ls s => inferInstanceAs (Decidable (load s [1] + ls.length ≤ cap))

/-! ## Programs, runs and their reading -/

section Run

variable (ks : KShared) [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
  [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] [DecidablePred ks.toK.Deallocable]
  [∀ p a, Decidable (ks.toK.FreeCompat p a)]

/-- The interface of the witnesses. -/
abbrev RI (ks : KShared) : OpInterface := refInterface ks mutexLayout

/-- The scope operations of the witnesses: `free r 0` ends the unit of root `r` (B2.8.1). -/
abbrev ops (ks : KShared) : ScopeOps (RI ks) := refOps ks mutexLayout 0

/-- The statics of the witnesses (Spec 1 §47). -/
def statics : Statics :=
  [((none, none, 0), true), ((none, none, 0), false), ((none, none, 0), true),
    ((none, none, 0), false)]

/-- The initial configuration: context 0 starts `p` from the initial state (Spec 1 §47). -/
def init (p : SProg (RI ks)) : SConfig (RI ks) :=
  ⟨(SC.ofS3 (S3.init statics), [], []), [(0, SThread.start p)]⟩

/-- An operation with a fixed request. -/
def op (r : RefReq) (hr : refKind r = .plain := by rfl) (h : SHandler (RI ks) := .trap) :
    SProg (RI ks) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) none h

/-- A scope whose unit has the shape `shape`, from the provider 0 for the slot 1 (B2.1.4). -/
def sc (shape : LocalShape) (x : Nat) (h : SHandler (RI ks)) (b : SProg (RI ks)) :
    SProg (RI ks) :=
  .scope ⟨.kernel (.alloc 0 1 shape), rfl⟩ x h b

/-- The run of `n` moves of context 0. -/
def run (p : SProg (RI ks)) (n : Nat) :
    Option (List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks)) :=
  srunX (refIExecB ks mutexLayout) (ops ks) (init ks p) (List.replicate n (mv ks mutexLayout 0))

/-- The requests of the operation steps of a run. -/
def okReqs (tr : List (StepLabel (RI ks) × SConfig (RI ks))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .op _ r _ _ => some r
    | _ => none

/-- The requests of the failure steps of a run. -/
def failReqs (tr : List (StepLabel (RI ks) × SConfig (RI ks))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .fail _ r _ => some r
    | _ => none

/-- The request in front of context 0. -/
def headReq (cfg : SConfig (RI ks)) : Option RefReq :=
  (cfg.thr 0).bind fun th => match th.head (ops ks) with
    | .req r _ => some r
    | _ => none

/-- Context 0 has finished. -/
def isFinished (cfg : SConfig (RI ks)) : Bool :=
  match cfg.thr 0 with
  | some th => match th.head (ops ks) with
    | .finished => true
    | _ => false
  | none => false

/-- Context 0 has trapped. -/
def isTrapped (cfg : SConfig (RI ks)) : Bool :=
  match cfg.thr 0 with
  | some th => th.trapped
  | none => false

/-- The identities of the iteration activations met along a run (B2.5.1). -/
def iterIds (tr : List (StepLabel (RI ks) × SConfig (RI ks))) : List Nat :=
  (tr.filterMap fun x => (x.2.thr 0).bind fun th => match th.kont with
    | .act .iter _ id _ :: _ => some id
    | _ => none).eraseDups

/-- The request in front of context 0 is the allocation request `r` of a scope. -/
def scopeHead (r : RefReq) (cfg : SConfig (RI ks)) : Bool :=
  match cfg.thr 0 with
  | some th => match th.focus with
    | .run (.scope a _ _ _) => decide (a.1 = r)
    | _ => false
  | none => false

/-- The context and the request of an operation step. -/
def labOp : StepLabel (RI ks) → Option (Nat × RefReq)
  | .op c r _ _ => some (c, r)
  | _ => none

/-- The roots of the units of the continuation of context 0. -/
def unitsAt (cfg : SConfig (RI ks)) : Option (List Nat) :=
  (cfg.thr 0).map fun th => kunits th.kont

/-- A run of `n` moves of context 0, one more step, then a run of `m` moves, read by `f`. -/
def run3 {α : Type} (p : SProg (RI ks)) (n m : Nat)
    (f : List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) →
      StepLabel (RI ks) × SConfig (RI ks) →
      List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) → α) : Option α :=
  (run ks p n).bind fun x =>
    (sstepX (refIExecB ks mutexLayout) (ops ks) x.2 (mv ks mutexLayout 0)).bind fun y =>
      (srunX (refIExecB ks mutexLayout) (ops ks) y.2 (List.replicate m (mv ks mutexLayout 0))).map
        fun z => f x y z

end Run

section Facts

variable {ks : KShared}

/-- A computed reading of a run is the reading of a run of the structured machine. -/
theorem run_facts [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
    [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] [DecidablePred ks.toK.Deallocable]
    [∀ p a, Decidable (ks.toK.FreeCompat p a)] {α : Type} {p : SProg (RI ks)} {n : Nat}
    {f : List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) → α} {v : α}
    (h : (run ks p n).map f = some v) :
    ∃ tr cfg, SRun (ops ks) (init ks p) tr cfg ∧ f (tr, cfg) = v := by
  cases hr : run ks p n with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨x.1, x.2, srunX_sound _ _ hr, h⟩

/-- **A request of class `reject` blocks its context** (Spec 1 §58; B2.4.1): when the check finds
the request in front of context 0 of class `reject`, it is so for every observation, and context
0 has no step. -/
theorem rejected [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.Deallocable]
    [∀ p a, Decidable (ks.toK.FreeCompat p a)] {cfg : SConfig (RI ks)} {r : RefReq} (hh : headReq ks cfg = some r)
    (hj : refRej? ks r 0 cfg.st = true) :
    (∀ o, (RI ks).reject r 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops ks) cfg l cfg' := by
  refine ⟨refRej?_sound ks mutexLayout hj, fun hl => ?_⟩
  unfold headReq at hh
  cases hth : cfg.thr 0 with
  | none => rw [hth] at hh; cases hh
  | some th =>
    rw [hth, Option.bind_some] at hh
    split at hh
    · rename_i r' h hhd
      cases hh
      exact blocked_no_step hth hhd (fun o => .inl (refRej?_sound ks mutexLayout hj o)) hl
    · cases hh

/-- **After a trap, no context has a step** (B2.4.1, B2.7.2). -/
theorem trapped_stuck {cfg : SConfig (RI ks)} (h : isTrapped ks cfg = true) :
    ∀ {l cfg'}, ¬ SStep (ops ks) cfg l cfg' := by
  unfold isTrapped at h
  cases hth : cfg.thr 0 with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    exact trap_global ⟨0, th, hth, h⟩

/-- The scope head of the reading. -/
theorem scopeHead_spec {cfg : SConfig (RI ks)} {r : RefReq} (h : scopeHead ks r cfg = true) :
    ∃ th a x hd b, cfg.thr 0 = some th ∧ th.focus = .run (.scope a x hd b) ∧ a.1 = r := by
  unfold scopeHead at h
  cases hth : cfg.thr 0 with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only at h
    cases hf : th.focus with
    | run p =>
      rw [hf] at h
      cases p with
      | scope a x hd b => exact ⟨th, a, x, hd, b, rfl, hf, of_decide_eq_true h⟩
      | _ => cases h
    | _ => rw [hf] at h; cases h

/-- Every label of a run of context 0 alone is a label of context 0. -/
theorem solo_of {tr : List (StepLabel (RI ks) × SConfig (RI ks))}
    (h : (tr.all fun x => x.1.ctx == 0) = true) : ∀ x ∈ tr, x.1.ctx = 0 :=
  fun x hx => Nat.eq_of_beq_eq_true (List.all_eq_true.1 h x hx)

/-- A computed reading of a run, a step and a run is the reading of runs and a step of the
structured machine. -/
theorem run3_facts [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
    [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] [DecidablePred ks.toK.Deallocable]
    [∀ p a, Decidable (ks.toK.FreeCompat p a)] {α : Type} {p : SProg (RI ks)} {n m : Nat}
    {f : List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) →
      StepLabel (RI ks) × SConfig (RI ks) →
      List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) → α} {v : α}
    (h : run3 ks p n m f = some v) :
    ∃ tr cfg l cfg' tr' cfg'', SRun (ops ks) (init ks p) tr cfg ∧ SStep (ops ks) cfg l cfg' ∧
      SRun (ops ks) cfg' tr' cfg'' ∧ f (tr, cfg) (l, cfg') (tr', cfg'') = v := by
  unfold run3 at h
  cases hr : run ks p n with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr, Option.bind_some] at h
    cases hs : sstepX (refIExecB ks mutexLayout) (ops ks) x.2 (mv ks mutexLayout 0) with
    | none => rw [hs] at h; cases h
    | some y =>
      rw [hs, Option.bind_some] at h
      cases hr' : srunX (refIExecB ks mutexLayout) (ops ks) y.2
          (List.replicate m (mv ks mutexLayout 0)) with
      | none => rw [hr'] at h; cases h
      | some z =>
        rw [hr', Option.map_some, Option.some.injEq] at h
        exact ⟨x.1, x.2, y.1, y.2, z.1, z.2, srunX_sound _ _ hr, sstepX_sound _ _ hs,
          srunX_sound _ _ hr', h⟩

/-- An operation step is a step of the interface (B2.8.1). -/
theorem step_of_op {cfg cfg' : SConfig (RI ks)} {c : Nat} {r : RefReq} {o : RefObs r} {w : Nat}
    (h : SStep (ops ks) cfg (.op c r o w) cfg') : (RI ks).step r c o cfg.st cfg'.st := by
  cases h with
  | op _ _ _ hstep _ hcfg => subst hcfg; exact hstep

/-- The units read in the continuation of context 0. -/
theorem unitsAt_spec {cfg : SConfig (RI ks)} {l : List Nat} (h : unitsAt ks cfg = some l) :
    ∃ th, cfg.thr 0 = some th ∧ kunits th.kont = l := by
  unfold unitsAt at h
  cases hth : cfg.thr 0 with
  | none => rw [hth] at h; cases h
  | some th => rw [hth, Option.map_some, Option.some.injEq] at h; exact ⟨th, rfl, h⟩

/-- A root is among the places released with it (§70). -/
theorem self_mem_unitPlaces {s : S3} {u : Nat} (hu : u < s.P.length) : u ∈ unitPlaces s u :=
  List.mem_filter.2 ⟨List.mem_range.2 hu, decide_eq_true (Or.inl ⟨hu, Or.inl rfl⟩)⟩

end Facts

/-! ## Shapes -/

/-- A unit of one place (B2.1.4). -/
def u1 : LocalShape := [(none, 0)]

/-- A unit of a root and one part, allocated when 4 places exist. -/
def u2 : LocalShape := [(none, 0), (some 4, 0)]

/-- A unit of a root and two parts, allocated when 4 places exist. -/
def u3 : LocalShape := [(none, 0), (some 4, 0), (some 4, 0)]

/-! ## The initial state -/

/-- The initial view has no unit for the slot 1 (B2.1.4). -/
theorem init_noUnit (ks : KShared) (p : SProg (RI ks)) :
    ∀ u, ¬ IsUnit ((init ks p).st.1.view 0) [1] u := by
  intro u hu
  have hlt := IsUnit.lt hu
  have h : ∀ u < 4, ¬ IsUnit ((SC.ofS3 (S3.init statics)).view 0) [1] u := by decide
  exact h u hlt hu

/-- The initial view satisfies `ProviderOK` for the provider 0 and the slot 1. -/
theorem init_providerOK (ks : KShared) (p : SProg (RI ks)) :
    ProviderOK ((init ks p).st.1.view 0) 0 [1] := by
  show ProviderOK ((SC.ofS3 (S3.init statics)).view 0) 0 [1]
  decide

/-- The initial state satisfies the invariants of the reference (C2, Spec 1 §47). -/
theorem init_kInvCA (ks : KShared) (p : SProg (RI ks)) : KInvCA (init ks p).st.1 :=
  (init_inv (k := KF.toK) (testKS_dd _ _ _) (by decide) mutexLayout).1

/-! ## (1) Sibling scopes (B2.1.4; B2-T17, B2-T33) -/

/-- Two sibling scopes of one place each. -/
def siblings (ks : KShared) : SProg (RI ks) := .seq (sc ks u1 0 .trap .skip) (sc ks u1 1 .trap .skip)

/-- Two nested scopes of one place each; the inner one has a failure continuation. -/
def nested (ks : KShared) : SProg (RI ks) := sc ks u1 0 .trap (sc ks u1 1 (.cont .skip) .skip)

/-- **Sibling scopes** (B2.1.4, B2.8.1 step 4; Spec 1 §70, §71). Under the capacity contract with
the capacity of one unit of one place, the two allocations of sibling scopes are `ok`: the
terminal request of the first unit, root 4, precedes the allocation of the second, root 5, and both
roots are distinct (`witness_siblings_close` derives the death of the first unit from the
postcondition of its terminal request). Twin: two nested scopes under the same capacity: the inner allocation is of class
`fail`, its failure continuation applies, and only the outer unit is freed. -/
theorem witness_siblings :
    (∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (siblings (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [.kernel (.alloc 0 1 u1), .kernel (.free 4 0), .kernel (.alloc 0 1 u1),
        .kernel (.free 5 0)] ∧ failReqs (KC 1) tr = [] ∧ isFinished (KC 1) cfg = true) ∧
    ∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (nested (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [.kernel (.alloc 0 1 u1), .kernel (.free 4 0)] ∧
      failReqs (KC 1) tr = [.kernel (.alloc 0 1 u1)] ∧ isFinished (KC 1) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := siblings (KC 1)) (n := 12)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.free 4 0), .kernel (.alloc 0 1 u1),
        .kernel (.free 5 0)], [], true))
      (f := fun x => (okReqs (KC 1) x.1, failReqs (KC 1) x.1, isFinished (KC 1) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := nested (KC 1)) (n := 7)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.free 4 0)], [.kernel (.alloc 0 1 u1)], true))
      (f := fun x => (okReqs (KC 1) x.1, failReqs (KC 1) x.1, isFinished (KC 1) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

/-- **The end of the first sibling unit** (B2.1.5, B2.8.1 step 4; Spec 1 §70). At the terminal
request of the first unit, `close_post` makes its places dead and not usable; the allocation of the
second unit follows, in the rest of the run. -/
theorem witness_siblings_close :
    ∃ tr cfg l cfg' tr' cfg'', SRun (ops (KC 1)) (init (KC 1) (siblings (KC 1))) tr cfg ∧
      SStep (ops (KC 1)) cfg l cfg' ∧ SRun (ops (KC 1)) cfg' tr' cfg'' ∧
      labOp (KC 1) l = some (0, .kernel (.free 4 0)) ∧
      (∀ q ∈ unitPlaces (cfg.st.1.view 0) 4,
        (cfg'.st.1.view 0).dead q = true ∧ ¬ (cfg'.st.1.view 0).Usable q) ∧
      okReqs (KC 1) tr' = [.kernel (.alloc 0 1 u1), .kernel (.free 5 0)] ∧
      failReqs (KC 1) tr' = [] := by
  obtain ⟨tr, cfg, l, cfg', tr', cfg'', hr, hs, hr', hv⟩ := run3_facts (ks := KC 1)
    (p := siblings (KC 1)) (n := 4) (m := 7)
    (f := fun _ y z => (labOp (KC 1) y.1, okReqs (KC 1) z.1, failReqs (KC 1) z.1))
    (v := (some (0, .kernel (.free 4 0)), [.kernel (.alloc 0 1 u1), .kernel (.free 5 0)], []))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  cases l with
  | op c r o w =>
    simp only [labOp, Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    exact ⟨tr, cfg, _, cfg', tr', cfg'', hr, hs, hr', rfl, (close_post (step_of_op hs)).1, h₂, h₃⟩
  | ctl c => simp [labOp] at h₁
  | fail c r o => simp [labOp] at h₁

/-! ## (2) A loop with a scope in its body (B2.5.1, B2.7.1; B2-T03, B2-T07) -/

/-- A loop whose body is a scope that registers a `defer` reading `x`, then leaves the
iteration by `xfer next`, or by `xfer brk` when its root is `stop`. -/
def loopScope (stop : Nat) : SProg (RI KF) :=
  .loop (sc KF u1 0 .trap (.seq (.defer .always (op KF (.kernel (.read 2 [2]))))
    (.ite (fun e => e 0 == stop) (.xfer .brk .normal) (.xfer .next .normal))))

/-- **Two iterations with a scope in the body** (B2.5.1, B2.7.1, B2.8.1; Spec 1 §70, §71). Each
iteration allocates a fresh root, 4 then 5. On `xfer next`, the action registered in the iteration
runs, then the terminal request of its unit, before the allocation of the next iteration. Twin: the
body leaves by `xfer brk` in its first iteration: one allocation, its action, its terminal request,
and the loop ends. -/
theorem witness_loop :
    (∃ tr cfg, SRun (ops KF) (init KF (loopScope 5)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0),
        .kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 5 0)] ∧
      isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops KF) (init KF (loopScope 4)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0)] ∧
      isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := loopScope 5) (n := 31)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0),
        .kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 5 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := loopScope 4) (n := 17)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (3) A condition after the end of a unit (B2.4.2; B2-T25) -/

/-- A scope writes the part 5 of its unit; after the scope, a branch reads it. -/
def condAfter : SProg (RI KF) :=
  .seq (sc KF u2 0 .trap (op KF (.kernel (.write 4 [5]))))
    (.ite (fun _ => true) (op KF (.kernel (.read 4 [5]))) .skip)

/-- The scope encloses the branch. -/
def condInside : SProg (RI KF) :=
  sc KF u2 0 .trap (.seq (op KF (.kernel (.write 4 [5])))
    (.ite (fun _ => true) (op KF (.kernel (.read 4 [5]))) .skip))


/-- The hygiene of `condInside` (B2.1.4) for the provider 0 and the slot 1. -/
theorem condInside_hyg : Hyg [1] 0 condInside :=
  ⟨⟨1, u2, rfl, List.mem_singleton_self 1, 0, [(some 4, 0)], rfl, by decide⟩, trivial,
    ⟨fun _ => ⟨_, rfl, by decide⟩, trivial⟩, ⟨fun _ => ⟨_, rfl, by decide⟩, trivial⟩, trivial⟩

/-- **Region of a condition** (B2.4.2, B2.8.1; Spec 1 §66, §70). The unit is freed before the
selected branch, whose body reads a part of it: the read is of class `reject` and the context has
no step. Twin: the scope encloses the branch: the read is `ok`, then the unit is freed and the
context finishes. -/
theorem witness_cond :
    (∃ tr cfg, SRun (ops KF) (init KF condAfter) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.free 4 0)] ∧
      headReq KF cfg = some (.kernel (.read 4 [5])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 4 [5])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF condInside) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.read 4 [5]),
        .kernel (.free 4 0)] ∧ isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := condAfter) (n := 7)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.free 4 0)],
        some (.kernel (.read 4 [5])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 4 [5])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := condInside) (n := 10)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.read 4 [5]),
        .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-- **The closing of a unit on a hygienic program** (B2.1.5, B2.8.1 step 4, B2.8.3; Spec 1 §70).
The program `condInside` satisfies the hypotheses of `coherence`; its run reaches the terminal
request of its unit. There, `coherence` gives that the root is a unit; `close_post` gives that the
places of the unit are dead and not usable after the step, hence that the root is no longer a unit,
and that the invariants of the reference hold after it; `storage_end` gives that the step is the
operation of the context on the terminal request, in front of the closing item of the unit. -/
theorem witness_close :
    ∃ tr cfg l cfg', SRun (ops KF) (init KF condInside) tr cfg ∧ SStep (ops KF) cfg l cfg' ∧
      labOp KF l = some (0, .kernel (.free 4 0)) ∧
      IsUnit (cfg.st.1.view 0) [1] 4 ∧ ¬ IsUnit (cfg'.st.1.view 0) [1] 4 ∧
      (∃ th o w res ι k, cfg.thr 0 = some th ∧ l = .op 0 (.kernel (.free 4 0)) o w ∧
        th.focus = .ret ∧ th.kont = .closing (.unit 4) [] res ι :: k) ∧
      (∀ q ∈ unitPlaces (cfg.st.1.view 0) 4,
        (cfg'.st.1.view 0).dead q = true ∧ ¬ (cfg'.st.1.view 0).Usable q) ∧
      KInvCA cfg'.st.1 := by
  obtain ⟨tr, cfg, l, cfg', -, -, hr, hs, -, hv⟩ := run3_facts (ks := KF) (p := condInside)
    (n := 7) (m := 0)
    (f := fun x y _ => (x.1.all fun z => z.1.ctx == 0, unitsAt KF x.2, labOp KF y.1))
    (v := (true, some [4], some (0, .kernel (.free 4 0)))) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  have hsolo := solo_of h₁
  obtain ⟨th, hth, hk⟩ := unitsAt_spec h₂
  have hdd : DDSound KF.toK := testKS_dd _ _ _
  have hI := refInv_run 0 hdd hr hsolo (refInv_start rfl condInside_hyg (init_providerOK _ _)
    (init_noUnit _ _) (init_kInvCA _ _))
  obtain ⟨hco₁, -, -, -⟩ := coherence (ks := KF) 0 hdd (init_kInvCA _ _) rfl condInside_hyg
    (init_providerOK _ _) (init_noUnit _ _) hr hsolo
  have hu : IsUnit (cfg.st.1.view 0) [1] 4 :=
    (hco₁ th hth).2 4 (by rw [hk]; exact List.mem_singleton_self 4)
  cases l with
  | op c r o w =>
    simp only [labOp, Option.some.injEq, Prod.mk.injEq] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    have hpost := close_post (step_of_op hs)
    have hu' : ¬ IsUnit (cfg'.st.1.view 0) [1] 4 :=
      fun h => (hpost.1 4 (self_mem_unitPlaces (IsUnit.lt hu))).2 h.2.2
    exact ⟨tr, cfg, _, cfg', hr, hs, rfl, hu, hu',
      storage_end 0 hdd (init_kInvCA _ _) rfl condInside_hyg (init_providerOK _ _)
        (init_noUnit _ _) hr hsolo hs rfl hu hu', hpost.1, hpost.2.2.2.2.1 hdd hI.kinv⟩
  | ctl c => simp [labOp] at h₃
  | fail c r o => simp [labOp] at h₃

/-! ## (4) An empty scope (B2.8.1 step 4; B2-T38) -/

/-- An empty scope; its failure continuation is `skip`. -/
def emptyScope (ks : KShared) : SProg (RI ks) := sc ks u1 0 (.cont .skip) .skip

/-- **Empty scope** (B2.8.1 step 4; Spec 1 §70, §71). The terminal request of a unit never
initialized is emitted and is `ok`; the leaf of the unit is still `Uninit`.
Twin: under the capacity contract with capacity 0, the allocation is of class `fail`: its failure
continuation applies, no terminal request is emitted, and the context finishes. -/
theorem witness_empty :
    (∃ tr cfg, SRun (ops KF) (init KF (emptyScope KF)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.free 4 0)] ∧
      cfg.st.1.I 4 = .uninit ∧ isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops (KC 0)) (init (KC 0) (emptyScope (KC 0))) tr cfg ∧
      okReqs (KC 0) tr = [] ∧ failReqs (KC 0) tr = [.kernel (.alloc 0 1 u1)] ∧
      isFinished (KC 0) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := emptyScope KF) (n := 6)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.free 4 0)], true, true))
      (f := fun x => (okReqs KF x.1, decide (x.2.st.1.I 4 = .uninit), isFinished KF x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, of_decide_eq_true hv.2.1, hv.2.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 0) (p := emptyScope (KC 0)) (n := 4)
      (v := ([], [.kernel (.alloc 0 1 u1)], true))
      (f := fun x => (okReqs (KC 0) x.1, failReqs (KC 0) x.1, isFinished (KC 0) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

/-! ## (5) A place carried by a loop (B2.5.2; CF-T05) -/

/-- A scope around a loop whose body writes the unit on one path only, then reads it and leaves
the loop. -/
def carried (w : Bool) : SProg (RI KF) :=
  sc KF u1 0 .trap (.loop (.seq (.ite (fun _ => w) (op KF (.kernel (.write 4 [4]))) .skip)
    (.seq (op KF (.kernel (.read 4 [4]))) (.xfer .brk .normal))))

/-- **A place carried by a loop** (B2.5.2; Spec 1 §66). A path skips the write of the place, then
reads it: the read is of class `reject` and the context has no step. Twin: the path writes it: the
read is `ok`, the loop ends and the unit is freed. -/
theorem witness_carried :
    (∃ tr cfg, SRun (ops KF) (init KF (carried false)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1)] ∧
      headReq KF cfg = some (.kernel (.read 4 [4])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 4 [4])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF (carried true)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.write 4 [4]), .kernel (.read 4 [4]),
        .kernel (.free 4 0)] ∧ isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := carried false) (n := 7)
      (v := ([.kernel (.alloc 0 1 u1)], some (.kernel (.read 4 [4])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 4 [4])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := carried true) (n := 16)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.write 4 [4]), .kernel (.read 4 [4]),
        .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (6) A deferred read of a transferred place (B2.7.2; CF-T06, CF-T16, B2-T24) -/

/-- A block registers an action reading `x` with the filter `f`, transfers `x` to `y`, and leaves
normally, or by an exit of class `error` when `err` holds. -/
def deferRead (f : DeferFilter) (err : Bool) : SProg (RI KF) :=
  .block 0 (.seq (.defer f (op KF (.kernel (.read 2 [2]))))
    (.seq (op KF (.kernel (.transfer 2 3))) (if err then .xfer (.named 0) .error else .skip)))

/-- **A deferred read of a transferred place** (B2.7.1, B2.7.2; Spec 1 §63, §66). A `defer`
reads `x`, the body transfers `x`: at the exit, the read of the action is of class `reject` and the
context has no step. Twin: with an `errdefer`, the action is not selected on the exit of class
`normal`, and the context finishes; it is selected on the exit of class `error`, and its read is of
class `reject`. -/
theorem witness_deferRead :
    (∃ tr cfg, SRun (ops KF) (init KF (deferRead .always false)) tr cfg ∧
      okReqs KF tr = [.kernel (.transfer 2 3)] ∧
      headReq KF cfg = some (.kernel (.read 2 [2])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 2 [2])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    (∃ tr cfg, SRun (ops KF) (init KF (deferRead .onError false)) tr cfg ∧
      okReqs KF tr = [.kernel (.transfer 2 3)] ∧ isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops KF) (init KF (deferRead .onError true)) tr cfg ∧
      okReqs KF tr = [.kernel (.transfer 2 3)] ∧
      headReq KF cfg = some (.kernel (.read 2 [2])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 2 [2])) 0 o cfg.st) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := deferRead .always false) (n := 10)
      (v := ([.kernel (.transfer 2 3)], some (.kernel (.read 2 [2])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 2 [2])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := deferRead .onError false) (n := 12)
      (v := ([.kernel (.transfer 2 3)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := deferRead .onError true) (n := 10)
      (v := ([.kernel (.transfer 2 3)], some (.kernel (.read 2 [2])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 2 [2])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1⟩

/-! ## (7) A derivative of a part stored in an outer place (B2.8.1; B2-T04) -/

/-- A scope derives an observation of its part 5 and stores it in the outer place `x`; with `tw`,
an action registered first ends the use of `x`. -/
def storedOut (tw : Bool) : SProg (RI KF) :=
  sc KF u2 0 .trap (.seq (if tw then .defer .always (op KF (.kernel (.endUse 2))) else .skip)
    (.seq (op KF (.kernel (.derive 4 [5] .observe))) (op KF (.kernel (.store 5 2)))))

/-- **A derivative of a part stored in an outer place** (B2.8.1 steps 3–4; Spec 1 §60, §65, §70).
At the exit, the terminal request of the unit is of class `reject`, neither `fail` nor a trap, and
the context has no step. Twin: an action ends the use of the dependent place first: the terminal
request is `ok` and the context finishes. -/
theorem witness_storedOut :
    (∃ tr cfg, SRun (ops KF) (init KF (storedOut false)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe),
        .kernel (.store 5 2)] ∧ failReqs KF tr = [] ∧ isTrapped KF cfg = false ∧
      headReq KF cfg = some (.kernel (.free 4 0)) ∧
      (∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF (storedOut true)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe),
        .kernel (.store 5 2), .kernel (.endUse 2), .kernel (.free 4 0)] ∧
      isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := storedOut false) (n := 9)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe), .kernel (.store 5 2)],
        [], false, some (.kernel (.free 4 0)), true))
      (f := fun x => (okReqs KF x.1, failReqs KF x.1, isTrapped KF x.2, headReq KF x.2,
        refRej? KF (.kernel (.free 4 0)) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, h₃, h₄, (rejected h₄ h₅).1, (rejected h₄ h₅).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := storedOut true) (n := 16)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe), .kernel (.store 5 2),
        .kernel (.endUse 2), .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (8) A pointer from a part to another (B2.8.1) -/

/-- A scope derives an observation of its part 6 and stores it in its part 5; with `tw`, an action
registered first ends the use of the part 5. -/
def innerPtr (tw : Bool) : SProg (RI KF) :=
  sc KF u3 0 .trap (.seq (if tw then .defer .always (op KF (.kernel (.endUse 5))) else .skip)
    (.seq (op KF (.kernel (.derive 4 [6] .observe))) (op KF (.kernel (.store 5 5)))))

/-- **A pointer from a part to another** (B2.8.1 steps 3–4; Spec 1 §60, §65, §69, §70). The
terminal request of the unit is of class `reject` and the context has no step. Twin: a `defer` ends
the use of the holder: the terminal request is `ok` and the context finishes. -/
theorem witness_innerPtr :
    (∃ tr cfg, SRun (ops KF) (init KF (innerPtr false)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe),
        .kernel (.store 5 5)] ∧
      headReq KF cfg = some (.kernel (.free 4 0)) ∧
      (∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF (innerPtr true)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe),
        .kernel (.store 5 5), .kernel (.endUse 5), .kernel (.free 4 0)] ∧
      isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := innerPtr false) (n := 9)
      (v := ([.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe), .kernel (.store 5 5)],
        some (.kernel (.free 4 0)), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.free 4 0)) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := innerPtr true) (n := 16)
      (v := ([.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe), .kernel (.store 5 5),
        .kernel (.endUse 5), .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (9) An action that traps (B2.4.1, B2.7.2; B2-T09) -/

/-- A scope registers an action that opens a scope of one place, with `trap` as failure handling. -/
def trapAct (ks : KShared) : SProg (RI ks) := sc ks u1 0 .trap (.defer .always (sc ks u1 1 .trap .skip))

/-- The hygiene of `trapAct` (B2.1.4) for the provider 0 and the slot 1. -/
theorem trapAct_hyg (ks : KShared) : Hyg [1] 0 (trapAct ks) :=
  ⟨⟨1, u1, rfl, List.mem_singleton_self 1, 0, [], rfl, by decide⟩, trivial,
    ⟨1, u1, rfl, List.mem_singleton_self 1, 0, [], rfl, by decide⟩, trivial, trivial⟩

/-- **An action that traps** (B2.4.1, B2.7.2; Spec 1 §71). Under the capacity of one unit of one
place, the allocation of the action is of class `fail` and its handling is `trap`: no context has
a step any more, the terminal request of the unit is never emitted and, by `coherence`, the unit
stays `IsUnit`.
Twin: under a capacity of two, the action completes, its unit and then the outer one are freed,
and the context finishes. -/
theorem witness_trap :
    (∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (trapAct (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [.kernel (.alloc 0 1 u1)] ∧
      failReqs (KC 1) tr = [.kernel (.alloc 0 1 u1)] ∧
      IsUnit (cfg.st.1.view 0) [1] 4 ∧ ∀ {l cfg'}, ¬ SStep (ops (KC 1)) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (trapAct (KC 2))) tr cfg ∧
      okReqs (KC 2) tr = [.kernel (.alloc 0 1 u1), .kernel (.alloc 0 1 u1),
        .kernel (.free 5 0), .kernel (.free 4 0)] ∧
      isFinished (KC 2) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := trapAct (KC 1)) (n := 5)
      (f := fun x => ((okReqs (KC 1) x.1, failReqs (KC 1) x.1),
        (x.1.all (fun z => z.1.ctx == 0), unitsAt (KC 1) x.2, isTrapped (KC 1) x.2)))
      (v := (([.kernel (.alloc 0 1 u1)], [.kernel (.alloc 0 1 u1)]), (true, some [4], true)))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hv
    obtain ⟨th, hth, hk⟩ := unitsAt_spec h₄
    obtain ⟨hco₁, -, -, -⟩ := coherence (ks := KC 1) 0 (show DDSound KF.toK from testKS_dd _ _ _) (init_kInvCA _ _) rfl
      (trapAct_hyg _) (init_providerOK _ _) (init_noUnit _ _) hr (solo_of h₃)
    exact ⟨tr, cfg, hr, h₁, h₂, (hco₁ th hth).2 4 (by rw [hk]; exact List.mem_singleton_self 4),
      trapped_stuck h₅⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := trapAct (KC 2)) (n := 13)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.alloc 0 1 u1), .kernel (.free 5 0),
        .kernel (.free 4 0)], true))
      (f := fun x => (okReqs (KC 2) x.1, isFinished (KC 2) x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (10) A branch that leaves its loop (B2.5.1; B2-T37) -/

/-- A loop whose body is a branch: `xfer brk` when `b`, `skip` otherwise. -/
def brkLoop (b : Bool) : SProg (RI KF) := .loop (.ite (fun _ => b) (.xfer .brk .normal) .skip)

/-- **A branch that leaves its loop** (B2.5.1, B2.6.1). When the selected branch is `xfer brk`, the
loop closes: one activation of the body only is ever created, and the context finishes. Twin: when
the selected branch is `skip`, the body completes and a second activation of the body is
created. -/
theorem witness_brk :
    (∃ tr cfg, SRun (ops KF) (init KF (brkLoop true)) tr cfg ∧
      (iterIds KF tr).length = 1 ∧ isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops KF) (init KF (brkLoop false)) tr cfg ∧ (iterIds KF tr).length = 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := brkLoop true) (n := 7)
      (v := (1, true))
      (f := fun x => ((iterIds KF x.1).length, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := brkLoop false) (n := 8)
      (v := 2)
      (f := fun x => (iterIds KF x.1).length) (by decide +kernel)
    exact ⟨tr, cfg, hr, hv⟩

/-! ## Capacity on both sides of the bound (B2.1.4; B2-T27, B2-T30) -/

/-- A deferred action registers itself an action that opens a scope of two places, with `skip` as
failure continuation. -/
def nestedDefer (ks : KShared) : SProg (RI ks) :=
  .defer .always (.defer .always (sc ks u2 0 (.cont .skip) .skip))

/-- The demand of the program is the size of its scope (B2.1.4). -/
theorem nestedDefer_apeak (ks : KShared) : (nestedDefer ks).apeak refUsize = 2 := rfl

/-- **Capacity below the demand** (B2.1.4; Spec 1 §71). Under the capacity 1, below the demand 2,
the allocation of the inner action is of class `fail`, its failure continuation applies, no unit is
created and the context finishes. -/
theorem witness_capacity_below :
    ∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (nestedDefer (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [] ∧ failReqs (KC 1) tr = [.kernel (.alloc 0 1 u2)] ∧
      isFinished (KC 1) cfg = true := by
  obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := nestedDefer (KC 1)) (n := 12)
      (v := ([], [.kernel (.alloc 0 1 u2)], true))
    (f := fun x => (okReqs (KC 1) x.1, failReqs (KC 1) x.1, isFinished (KC 1) x.2))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

/-- The hygiene of the program (B2.1.4) for the provider 0 and the slot 1. -/
theorem nestedDefer_hyg (ks : KShared) : Hyg [1] 0 (nestedDefer ks) :=
  ⟨⟨1, u2, rfl, List.mem_singleton_self 1, 0, [(some 4, 0)], rfl, by decide⟩, trivial, trivial⟩

/-- **Capacity at the bound, and habitation of the common hypotheses** (B2.1.4; Spec 1 §71). Under
the capacity 2, equal to the demand, the program satisfies every hypothesis of `capacity`,
`coherence` and `storage_end`: a sound declared disjointness, the invariants of the reference at the
start, the place of the deferred actions, hygiene, `ProviderOK` and no unit in the initial view, the
demand within the capacity. The run of context 0 alone reaches the allocation of the inner action;
`capacity` gives `K.Satisfiable` there and excludes the class `fail`, and `coherence` gives the
coherence of the control and the storage. The run then completes: the allocation is `ok` and the
unit is freed. -/
theorem witness_capacity_at :
    (∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (nestedDefer (KC 2))) tr cfg ∧
      (∀ x ∈ tr, x.1.ctx = 0) ∧ scopeHead (KC 2) (.kernel (.alloc 0 1 u2)) cfg = true ∧
      (KC 2).toK.Satisfiable 0 u2 (cfg.st.1.view 0) ∧
      ¬ refFail (KC 2) (.kernel (.alloc 0 1 u2)) 0 cfg.st ∧
      UnitsLive [1] cfg 0 ∧ UnitsExact [1] cfg 0) ∧
    ∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (nestedDefer (KC 2))) tr cfg ∧
      okReqs (KC 2) tr = [.kernel (.alloc 0 1 u2), .kernel (.free 4 0)] ∧
      failReqs (KC 2) tr = [] ∧ isFinished (KC 2) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := nestedDefer (KC 2)) (n := 6)
      (v := (true, true))
      (f := fun x => (x.1.all fun y => y.1.ctx == 0,
        scopeHead (KC 2) (.kernel (.alloc 0 1 u2)) x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    have hsolo := solo_of hv.1
    obtain ⟨th, a, x, hd, b, hth, hf, ha⟩ := scopeHead_spec hv.2
    have hdd : DDSound KF.toK := testKS_dd _ _ _
    have hcap := capacity 0 hdd (init_kInvCA _ _) rfl rfl (nestedDefer_hyg _)
      (init_providerOK _ _) (init_noUnit _ _) (Nat.le_of_eq (nestedDefer_apeak _)) hr hsolo hth hf
    obtain ⟨hco₁, hco₂, -, -⟩ := coherence (ks := KC 2) 0 hdd (init_kInvCA _ _) rfl
      (nestedDefer_hyg _) (init_providerOK _ _) (init_noUnit _ _) hr hsolo
    have hnf : ¬ refFail (KC 2) a.1 0 cfg.st := hcap.2 (refObs0 _)
    rw [ha] at hnf
    exact ⟨tr, cfg, hr, hsolo, hv.2, hcap.1 0 1 u2 ha, hnf, hco₁, hco₂⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := nestedDefer (KC 2)) (n := 14)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.free 4 0)], [], true))
      (f := fun x => (okReqs (KC 2) x.1, failReqs (KC 2) x.1, isFinished (KC 2) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

end Ern.ControlFlow.ScopeRefW
