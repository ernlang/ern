import Ern.ControlFlow.GraphWitnessesPrior

/-!
# Evaluation model: executions that satisfy the named premises

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3,
B1.4.5 and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `sharedWriteFree_iff`, the decidability of `DomStep` and of `StepsAll`; `xferTyped_of_check`;
  `validWrites_of_writesOK`, `not_validWrites_of_store`: the premises `SharedWriteFree`,
  `XferTyped` and `EReq.ValidWrites` on a concrete step.
* `opSteps_end`, `chain_vvalid` (Spec 1 §16.4; B1.4.3, B1.4.5): the validity of the contents of
  the logical store along a chain of steps.
* `witness_valid_writes`: an execution whose requests satisfy `EReq.ValidWrites`, and one with a
  request that does not; an RMW whose function keeps validity, and one whose function does not.
* `witness_domain_run` (B1.4.1.4): a run whose steps satisfy `DomStep`, with a shared write of a
  leaf that is not `Atomic`; the premises and the conclusion of `erun_vinv`.
* `witness_transfer_typed` (Spec 1 §63; B1.4.5): a `transfer` between two leaves of the same
  class and of the same declared type; the content moves and stays valid.
* `singleOp_fronts`, `witness_locally_wf` (B1.4.7; B1.1.9): a program that satisfies `LocallyWF`
  over all its pre-executions, and one that does not.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The premises on a concrete step -/

section Checks

variable {ks : KShared} {K : TyContract}

/-- The check of `SharedWriteFree` on the leaves that the request can write. -/
def sharedWriteFreeB (ks : KShared) (r : EReq) (o : EObs ks K r) (s : SC) : Bool :=
  r.wrLeaves.all fun l =>
    (r.written o l).isNone || decide (AtomicLeaf ks l) || !decide (StoredAccess s l)

/-- `SharedWriteFree` is its check (Spec 1 §68.3; B1.4.3). -/
theorem sharedWriteFree_iff {r : EReq} {o : EObs ks K r} {s : SC} :
    SharedWriteFree ks r o s ↔ sharedWriteFreeB ks r o s = true := by
  unfold SharedWriteFree sharedWriteFreeB
  rw [List.all_eq_true]
  constructor
  · intro h l _
    cases hw : r.written o l with
    | none => rfl
    | some v =>
      by_cases ha : AtomicLeaf ks l
      · simp [ha]
      · have := h l (by rw [hw]; exact Option.some_ne_none v) ha
        simp [ha, this]
  · intro h l hw ha hs
    cases hv : r.written o l with
    | none => exact hw hv
    | some v =>
      have := h l (written_mem hv)
      simp [hv, ha, hs] at this

instance (r : EReq) (o : EObs ks K r) (s : SC) : Decidable (SharedWriteFree ks r o s) :=
  decidable_of_iff _ sharedWriteFree_iff.symm

instance {L : MutexLayout} {T : TypeContracts} {D : DeferredV}
    (cfg : Config (evalInterface ks L K T D)) (l : StepLabel (evalInterface ks L K T D)) :
    Decidable (DomStep ks L K T D cfg l) :=
  match l with
  | .op c r o _ =>
    inferInstanceAs
      (Decidable (domFam (eLabel r c o) ≠ .other ∧ SharedWriteFree ks r o cfg.st.1.1))
  | .ctl _ => isTrue trivial
  | .fail _ _ _ => isTrue trivial

/-- `StepsAll` is decidable on a list when its condition is. -/
def stepsAllDec {I : OpInterface} (G : Config I → StepLabel I → Prop)
    [∀ cfg l, Decidable (G cfg l)] :
    ∀ (cfg : Config I) (tr : List (StepLabel I × Config I)), Decidable (StepsAll G cfg tr)
  | _, [] => isTrue trivial
  | cfg, (l, cfg₁) :: tr =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (G cfg l))) (stepsAllDec G cfg₁ tr)

instance {I : OpInterface} (G : Config I → StepLabel I → Prop) [∀ cfg l, Decidable (G cfg l)]
    (cfg : Config I) (tr : List (StepLabel I × Config I)) : Decidable (StepsAll G cfg tr) :=
  stepsAllDec G cfg tr

/-- `EReq.ValidWrites` follows from `EReq.WritesOK` for the validity of a contract (Spec 1
§16.4; B1.4.3). -/
theorem validWrites_of_writesOK {K' : TyContract} {r : EReq}
    (h : r.WritesOK fun l v => K'.Valid (K'.tyOf l) v) : r.ValidWrites K' := by
  cases r with
  | kernel op w => cases op <;> first | exact h | trivial
  | _ => first | exact h | trivial

/-- The request is a `writeShared` of kind `store` or annotated (C37, C40). -/
def EReq.isStore : EReq → Bool
  | .store .. => true
  | _ => false

/-- A `store` request that writes a content that is not valid does not satisfy
`EReq.ValidWrites` (Spec 1 §16.4; B1.4.3). -/
theorem not_validWrites_of_store {K' : TyContract} {r : EReq} {o : EObs ks K r} {l v : Nat}
    (hs : r.isStore = true) (hw : r.written o l = some v) (hv : ¬ K'.Valid (K'.tyOf l) v) :
    ¬ r.ValidWrites K' := by
  cases r with
  | store a region ord w =>
    intro h
    have hw' : (if l ∈ region then some (w l) else none) = some v := hw
    split at hw'
    · rename_i hl
      cases hw'
      exact hv (h l hl)
    · cases hw'
  | _ => cases hs

/-- The check of `XferTyped` on a `transfer`; a by-value `spawn` does not pass it. -/
def xferTypedB (ks : KShared) (K' : TyContract) [DecidableEq K'.Ty] : EReq → RefState → Bool
  | .kernel (.transfer src dst) _, s =>
    (footprint s.1.P src).all fun l' => (corr s.1.P src dst l').all fun l =>
      decide (AtomicLeaf ks l' ↔ AtomicLeaf ks l) && decide (K'.tyOf l' = K'.tyOf l)
  | .spawnVal .., _ => false
  | _, _ => true

/-- `XferTyped` from its check (Spec 1 §63; B1.4.5). -/
theorem xferTyped_of_check {K' : TyContract} [DecidableEq K'.Ty] {r : EReq} {s s' : RefState}
    (h : xferTypedB ks K' r s = true) : XferTyped ks K' r s s' := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst =>
      intro l' hl' l hc
      have h1 := List.all_eq_true.1 h l' hl'
      rw [hc] at h1
      have h2 : (decide (AtomicLeaf ks l' ↔ AtomicLeaf ks l) &&
          decide (K'.tyOf l' = K'.tyOf l)) = true := h1
      rw [Bool.and_eq_true] at h2
      exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2⟩
    | _ => trivial
  | spawnVal _ _ _ => cases h
  | _ => trivial

end Checks

/-! ## Validity of the contents along a chain (Spec 1 §16.4; B1.4.3, B1.4.5) -/

section ChainValid

variable {ks : KShared} {K : TyContract} {L : MutexLayout}

/-- The operation steps of a run reach the state of its last configuration (B1.4.1.3). -/
theorem opSteps_end {T : TypeContracts} {D : DeferredV}
    {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
    {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : chainEnd cfg.st (opSteps cfg.st tr) = cfg'.st := by
  induction h with
  | nil => rfl
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | op c r o w => exact ih
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      show chainEnd cfg.st (opSteps cfg₁.st tr) = cfg₂.st
      rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      show chainEnd cfg.st (opSteps cfg₁.st tr) = cfg₂.st
      rw [← e]; exact ih

/-- **Spec 1 §16.4; B1.4.3, B1.4.5**: along a chain of steps of the enriched instance, with the
deferred effect and the type contracts of the fragment, the contents of the logical store stay
valid, under the premises `EReq.ValidWrites` and `XferTyped` on each step, when every residual
content is valid. Fragment: every request. -/
theorem chain_vvalid {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L (domContracts ks K) (storeD ks resid) st₀ steps)
    (hw : ∀ x ∈ steps, x.req.ValidWrites K)
    (hx : ∀ x ∈ steps, XferTyped ks K x.req x.pre.1 x.post.1)
    (hres : ∀ l a, K.Valid (K.tyOf l) (resid a l)) (hv : VValid K st₀.2) :
    VValid K (chainEnd st₀ steps).2 := by
  induction hch with
  | nil => exact hv
  | @cons x xs hs _ ih =>
    exact ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (step_vvalid hs (hw x List.mem_cons_self) (hx x List.mem_cons_self)
        (fun l a _ _ _ => hres l a) hv)

end ChainValid

/-! ## Requests that satisfy `EReq.ValidWrites` (Spec 1 §16.4; B1.4.3) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: `EReq.ValidWrites` holds, and fails** (Spec 1 §16.4; B1.4.3). Every request of
the trace of `witness_store_ordered` satisfies `EReq.ValidWrites` for the bounds `tyB`. The
trace of `witness_invalid_through_store` has a `store` of the content 2 in a leaf whose valid
values are 0 and 1: its request does not satisfy it. On the leaf 1, the function `v ↦ 1 - v` of
an RMW keeps validity; the function `v ↦ v + 1` does not. -/
theorem witness_valid_writes :
    (∀ x ∈ GW42.steps tyB GW42.Td false 0, x.req.ValidWrites (gK tyB)) ∧
    (∃ x ∈ GW42.steps ty0 GW42.Tf true 2, ¬ x.req.ValidWrites (gK tyB)) ∧
    (EReq.rmw 1 1 .relaxed fun v => 1 - v).ValidWrites (gK tyB) ∧
    ¬ (EReq.rmw 1 1 .relaxed fun v => v + 1).ValidWrites (gK tyB) := by
  have h1 : ∀ x ∈ GW42.steps tyB GW42.Td false 0, x.req.writesOKB validB = true := by
    decide +kernel
  refine ⟨fun x hx => validWrites_of_writesOK (writesOK_of_check (h1 x hx)), ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hp⟩ := getElem?_pred (l := GW42.steps ty0 GW42.Tf true 2) (i := 5)
      (p := fun y => decide (y.req.isStore = true ∧ y.req.written y.obs 3 = some 2))
      (by decide +kernel)
    obtain ⟨hs, hw⟩ : x.req.isStore = true ∧ x.req.written x.obs 3 = some 2 :=
      of_decide_eq_true hp
    exact ⟨x, List.mem_of_getElem? hx,
      not_validWrites_of_store hs hw (by decide : ¬ validB 3 2)⟩
  · intro v _
    exact .inr (show 1 - v < 2 by omega)
  · intro h
    have h2 : validB 1 2 := h 1 (.inr (show (1 : Nat) < 2 by decide))
    exact absurd h2 (by decide)

/-! ## A run whose steps keep the domain invariant (B1.4.1.4) -/

namespace WDomRun

/-- The type contracts of the fragment on the bounds `tyB`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK tyB)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- One context derives an authority over the leaf 3, which is `Synchronized`, writes 1 in it by
a `writeShared` of kind `store`, and reads it. -/
def prog : Prog (gI tyB T D) :=
  bseq [gop tyB T D (.kernel (.derive 0 [3] .observe) ()),
    gop tyB T D (.store 1 [3] none (fun _ => 1)),
    gop tyB T D (.kernel (.read 0 [3]) ()) (x := some 0)]

/-- The schedule. -/
def sched : List (Move (gI tyB T D)) := (List.replicate 7 0).map fun c => gmv tyB T D c

/-- The first configuration. -/
abbrev ini := gInit tyB T D bV0 prog
/-- The last configuration. -/
abbrev fin := gFinal tyB T D bV0 prog sched .localStop

end WDomRun

set_option maxHeartbeats 4000000 in
/-- **Witness: a run whose steps satisfy `DomStep`** (B1.4.1.4, B1.4.3; Spec 1 §68.3). The run
has a shared write of the leaf 3, which is not `Atomic` and holds no stored authority. Its steps
satisfy `DomStep`; the first state satisfies the kernel invariant of the reference (C20), the
domain invariant and the uniqueness; by `erun_vinv` the last state satisfies them. The read
returns the content written. -/
theorem witness_domain_run :
    gOk tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop = true ∧
    StepsAll (DomStep kAtomic mutexLayout (gK tyB) WDomRun.T WDomRun.D) WDomRun.ini
      (gTrace tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop) ∧
    ¬ AtomicLeaf kAtomic 3 ∧
    ((gSteps tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop)[1]?.bind
      fun x => x.req.written x.obs 3) = some 1 ∧
    KInvCA WDomRun.ini.st.1.1 ∧ VInv kAtomic WDomRun.ini.st.1.1 WDomRun.ini.st.2 ∧
    StoredUnique WDomRun.ini.st.1.1 ∧
    KInvCA WDomRun.fin.st.1.1 ∧ VInv kAtomic WDomRun.fin.st.1.1 WDomRun.fin.st.2 ∧
    StoredUnique WDomRun.fin.st.1.1 ∧
    WDomRun.fin.st.2 3 = some 1 ∧ WDomRun.fin.envAt 0 0 = some 1 := by
  have hok : gOk tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop = true := by
    decide +kernel
  have hall : StepsAll (DomStep kAtomic mutexLayout (gK tyB) WDomRun.T WDomRun.D) WDomRun.ini
      (gTrace tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop) := by
    decide +kernel
  have hk : KInvCA WDomRun.ini.st.1.1 :=
    (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1
  have hv : VInv kAtomic WDomRun.ini.st.1.1 WDomRun.ini.st.2 :=
    vinv_of_seven rfl (by decide +kernel) fun _ h => bV0_none h
  have hu : StoredUnique WDomRun.ini.st.1.1 := storedUnique_of_roots (by decide +kernel)
  obtain ⟨hk', hv', hu'⟩ := erun_vinv (testKS_dd _ _ _) (gPreExec hok) hall hk hv hu
  exact ⟨hok, hall, by decide +kernel, by decide +kernel, hk, hv, hu, hk', hv', hu',
    by decide +kernel, by decide +kernel⟩

/-! ## A typed transfer (Spec 1 §63; B1.4.5) -/

/-- The bounds of a contract in which the leaves 5 and 7 have the valid values 0 and 1. -/
def tyX : Nat → Nat := fun l => if l = 5 ∨ l = 7 then 2 else 0

instance (ty : Nat → Nat) : DecidableEq (gK ty).Ty := inferInstanceAs (DecidableEq Nat)

namespace WXfer

/-- The type contracts of the fragment on the bounds `tyX`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK tyX)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- One context derives an authority over the leaf 5, which has no discipline, enters a frame
with one local leaf of identity 7, and transfers the leaf 5 into the local. -/
def prog : Prog (gI tyX T D) :=
  bseq [gop tyX T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (gop tyX T D (.kernel (.transfer 5 7) ()))]

/-- The schedule, which stops after the transfer, before the frame exit. -/
def sched : List (Move (gI tyX T D)) := (List.replicate 5 0).map fun c => gmv tyX T D c

/-- The operation steps. -/
abbrev steps := gSteps tyX T D bV1 prog sched .localStop
/-- The last configuration. -/
abbrev fin := gFinal tyX T D bV1 prog sched .localStop

end WXfer

set_option maxHeartbeats 4000000 in
/-- **Witness: a `transfer` between two leaves of the same class and of the same type** (Spec 1
§63; B1.4.5). The leaves 5 and 7 are not `Atomic` and have the same declared type. Every step of
the run satisfies `XferTyped` and `EReq.ValidWrites`; the leaf 7 receives its content from the
leaf 5. The first store has valid contents; by `chain_vvalid` the last one has; the content 1 of
the leaf 5 is the content of the leaf 7 after the transfer, and the leaf 5 has none. -/
theorem witness_transfer_typed :
    gOk tyX WXfer.T WXfer.D bV1 WXfer.prog WXfer.sched .localStop = true ∧
    (∀ x ∈ WXfer.steps, XferTyped kAtomic (gK tyX) x.req x.pre.1 x.post.1 ∧
      x.req.ValidWrites (gK tyX)) ∧
    (WXfer.steps[2]?.bind fun x => xferSource x.req x.pre.1 x.post.1 7) = some 5 ∧
    ¬ AtomicLeaf kAtomic 5 ∧ ¬ AtomicLeaf kAtomic 7 ∧ tyX 5 = tyX 7 ∧
    VValid (gK tyX) bV1 ∧ VValid (gK tyX) WXfer.fin.st.2 ∧
    WXfer.fin.st.2 7 = some 1 ∧ WXfer.fin.st.2 5 = none := by
  have hok : gOk tyX WXfer.T WXfer.D bV1 WXfer.prog WXfer.sched .localStop = true := by
    decide +kernel
  have hb : ∀ x ∈ WXfer.steps, xferTypedB kAtomic (gK tyX) x.req x.pre.1 = true ∧
      x.req.writesOKB (fun l v => (gK tyX).Valid ((gK tyX).tyOf l) v) = true := by
    decide +kernel
  have hall : ∀ x ∈ WXfer.steps, XferTyped kAtomic (gK tyX) x.req x.pre.1 x.post.1 ∧
      x.req.ValidWrites (gK tyX) := fun x hx =>
    ⟨xferTyped_of_check (hb x hx).1, validWrites_of_writesOK (writesOK_of_check (hb x hx).2)⟩
  have hv0 : VValid (gK tyX) bV1 := by
    intro l v h
    unfold bV1 at h
    split at h
    · rename_i hl
      cases h
      rcases hl with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (by decide : (1 : Nat) < 2)
    · cases h
  have hch := opSteps_chain (gPreExec hok)
  have hv1 := chain_vvalid hch (fun x hx => (hall x hx).2) (fun x hx => (hall x hx).1)
    (fun l _ => Nat.eq_zero_or_pos _) hv0
  rw [opSteps_end (gPreExec hok)] at hv1
  exact ⟨hok, hall, by decide +kernel, by decide +kernel, by decide +kernel, rfl, hv0, hv1,
    by decide +kernel, by decide +kernel⟩

/-! ## A program that is locally well-formed (B1.4.7; B1.1.9) -/

/-- The control states of a context that runs a program made of one operation, with no
continuation of failure (B1.2.5): before the operation, in the empty environment; after it;
trapped. -/
def SingleOp {I : OpInterface} (p : Prog I) (th : Thread I) : Prop :=
  th = ⟨.run p, [], Env.empty, false⟩ ∨ (th.focus = .ret ∧ th.kont = [] ∧ th.trapped = false) ∨
    th.trapped = true

/-- A step with results from a configuration whose only context runs a program made of one
operation leads to such a configuration (B1.3.8). Fragment: every interface, every realization
parameters, every result function. -/
theorem singleOp_step {I : OpInterface} {P : RealParams I} {R : ResultFn I}
    {f : Env → { r : I.Req // I.kind r = .plain }} {w : Env → Nat} {x : Option Nat} {c₀ : Nat}
    {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I}
    (hk : cfg.threads = [(c₀, th)]) (hs : SingleOp (.op f w x .trap) th)
    (h : EStep P R cfg l cfg') :
    ∃ th', cfg'.threads = [(c₀, th')] ∧ SingleOp (.op f w x .trap) th' := by
  have hget : ∀ {c : Nat} {th' : Thread I}, cfg.thr c = some th' → c = c₀ ∧ th' = th := by
    intro c th' h
    unfold Config.thr at h
    rw [hk] at h
    by_cases hc : c₀ = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hc.symm, h.symm⟩
    · simp [getT, hc] at h
  have hset : ∀ t : Thread I, setT c₀ t cfg.threads = [(c₀, t)] := by
    intro t; rw [hk]; simp [setT]
  have hno : ∀ {hd : Head I}, th.head = hd →
      ((th.focus = .ret ∧ th.kont = [] ∧ th.trapped = false) ∨ th.trapped = true) →
      hd = .finished ∨ hd = .trapped := by
    rintro hd rfl (⟨h₁, h₂, h₃⟩ | h₃)
    · exact .inl (by simp [Thread.head, h₁, h₂, h₃])
    · exact .inr (by simp [Thread.head, h₃])
  cases h with
  | ctl hth hh e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    rcases hs with rfl | hs
    · cases hh
    · rcases hno hh hs with h | h <;> cases h
  | op hth hh hstep _ _ e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    rcases hs with rfl | hs
    · refine ⟨_, by rw [e]; unfold Config.afterRes; rw [hset]; rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · rcases hno hh hs with h | h <;> cases h
  | fail hth hh hf e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    rcases hs with rfl | hs
    · cases hh
      exact ⟨_, by rw [e]; unfold Config.setThr; rw [hset], .inr (.inr rfl)⟩
    · rcases hno hh hs with h | h <;> cases h

/-- In every run with results of a program made of one operation, the only request a context
presents is the request of the operation in the empty environment (B1.2.5, B1.3.8). Fragment:
every interface, every realization parameters, every result function, both readings of the scope
of a trap. -/
theorem singleOp_fronts {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {f : Env → { r : I.Req // I.kind r = .plain }} {w : Env → Nat} {x : Option Nat} {c₀ : Nat}
    {st : I.State} {cfg : Config I} {tr : List (StepLabel I × Config I)}
    (h : ERun P R pol (Config.init st c₀ (.op f w x .trap)) tr cfg) {c : Nat} {r : I.Req}
    (hf : cfg.Fronts c r) : r = (f Env.empty).1 := by
  have key : ∀ {cfg₀ cfg : Config I} {tr : List (StepLabel I × Config I)},
      ERun P R pol cfg₀ tr cfg → ∀ th, cfg₀.threads = [(c₀, th)] →
        SingleOp (.op f w x .trap) th →
        ∃ th', cfg.threads = [(c₀, th')] ∧ SingleOp (.op f w x .trap) th' := by
    intro cfg₀ cfg tr h
    induction h with
    | nil => exact fun th e hs => ⟨th, e, hs⟩
    | cons hstep _ ih =>
      intro th e hs
      obtain ⟨th', e', hs'⟩ := singleOp_step e hs hstep.2
      exact ih th' e' hs'
  obtain ⟨th, hk, hs⟩ := key h _ rfl (.inl rfl)
  obtain ⟨th', hd, hth, hh⟩ := hf
  unfold Config.thr at hth
  rw [hk] at hth
  have hc : th' = th := by
    by_cases hc : c₀ = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at hth
      exact hth.symm
    · simp [getT, hc] at hth
  subst hc
  rcases hs with rfl | ⟨h₁, h₂, h₃⟩ | h₃
  · cases hh; rfl
  · simp [Thread.head, h₁, h₂, h₃] at hh
  · simp [Thread.head, h₃] at hh

/-- The program made of one concurrent `store` of the content `v` on leaf 1 (C39). -/
def storeProg (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (v : Nat) : Prog (evalInterface ks L K T D) :=
  .op (fun _ => ⟨.store 0 [1] (some .relaxed) fun _ => v, rfl⟩) (fun _ => 0) none .trap

/-- **Witness: a program that is locally well-formed, and one that is not** (B1.4.7; B1.1.9).
For the predicate "the content is 0", the program made of one `store` of the content 0 satisfies
`LocallyWF`, on every instance, for every realization parameters, result function and initial
store, over all its pre-executions; its initial configuration presents the request. The program
made of one `store` of the content 2 does not satisfy it. The contents these programs write do
not depend on a result: the premise is not established here for a program that writes what it
read. Fragment: both readings of the scope of a trap. -/
theorem witness_locally_wf {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) :
    LocallyWF isZero P R pol statics V₀ (storeProg ks L K T D 0) ∧
    (evalInit ks L K T D statics V₀ (storeProg ks L K T D 0)).Fronts 0
      (.store 0 [1] (some .relaxed) fun _ => 0) ∧
    ¬ LocallyWF isZero P R pol statics V₀ (storeProg ks L K T D 2) := by
  refine ⟨fun tr cfg h c r hf _ => ?_, ⟨_, some .trap, rfl, rfl⟩, fun h => ?_⟩
  · rw [singleOp_fronts h hf]
    exact fun _ _ => rfl
  · have := h [] _ .nil 0 (.store 0 [1] (some .relaxed) fun _ => 2) ⟨_, some .trap, rfl, rfl⟩
      (fun y hy => absurd hy (by simp [opSteps]))
    exact absurd (this 1 (by simp)) (by decide)

end Ern.ControlFlow
