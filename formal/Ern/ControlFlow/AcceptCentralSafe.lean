import Ern.ControlFlow.AcceptInv
import Ern.ControlFlow.AcceptWitnessCentral
import Ern.ControlFlow.SafeTransportWitnesses

/-!
# The central witness, accepted on the safe instance

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34) and section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

* `orun_kInvCA`, `domHyp_of_recs`, `IExec.etrace_append`, `erun_end_unique`: what a run gives.
* `ACS.A₁`, `ACS.B₁`, `ACS.A₂`, `ACS.B₂`: the analysis states of the two bodies, made of facts on
  the state of the reference and of one fact on the environment.
* `ACS.body₁_derives`, `ACS.body₂_derives`: each body has a derivation with `Ready`, under the
  rely read from the rights.
* `ACS.witness_central_acceptedInv`: the configuration after the creations is accepted from the
  states of the kernel invariant (C20), with `Ready`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## What a run gives -/

section Runs

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- The kernel invariant holds along every run of the instance with observed leaves (C20), under
`DDSound` (Spec 1 §80). -/
theorem orun_kInvCA {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hdd : DDSound ks.toK) (h : ERun P R pol cfg tr cfg') (hk : KInvCA cfg.st.1.1) :
    KInvCA cfg'.st.1.1 := by
  induction h with
  | nil => exact hk
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    refine ih ?_
    cases l with
    | ctl c => rw [estep_ctl_state hs.2 id]; exact hk
    | fail c r o => rw [estep_ctl_state hs.2 id]; exact hk
    | op c r o w =>
      have he : ObsStep ks L K T D r c o cfg.st cfg₁.st := hs.2.op_state
      exact lstep_kInvCA hdd he.2.1 hk

/-- The leaves of the region of an ordinary read are all observed leaves. -/
def readObservedB (ks : KShared) : EReq → Bool
  | .kernel (.read _ ls) _ => ls.all fun l => decide (Observed ks l)
  | _ => true

/-- An ordinary read of observed leaves reads no content of the logical store. -/
theorem readOKO_of_observed {Φ : Nat → Nat → Prop} {x : ObsRec ks K}
    (h : readObservedB ks x.req = true) : x.ReadOKO ks Φ := by
  intro a ls w he l hl hv
  rw [he] at h
  exact absurd (of_decide_eq_true (List.all_eq_true.1 h l hl)) hv.2.2.2

/-- **The hypothesis on the observations, from the recorded steps** (B1.7, P31; B1.4.7): when
the admissible observations are the results valid for the bounds, a run whose recorded steps
observe valid values and read valid contents satisfies `DomHyp`. -/
theorem domHyp_of_recs [DecidablePred ks.toK.SharedMutable] {pm : ProviderMeta}
    {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} :
    ∀ (st : EState)
      (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))),
      (∀ x ∈ obsRecs st tr, x.ObsOK Φ ∧ x.ReadOKO ks Φ) →
      DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) st
        (safeTrace pm tr)
  | _, [], _ => trivial
  | st, (l, cfg) :: tr, h => by
    cases l with
    | op c r o w =>
      refine ⟨fun d r' o' w' he _ => ?_, domHyp_of_recs cfg.st tr fun x hx =>
        h x (List.mem_cons_of_mem _ hx)⟩
      cases he
      exact (resDom_iff ⟨c, r, o, st, cfg.st⟩).2 (h _ (List.mem_cons_self ..))
    | ctl c => exact ⟨fun d r' o' w' he _ => (by cases he), domHyp_of_recs cfg.st tr h⟩
    | fail c r o => exact ⟨fun d r' o' w' he _ => (by cases he), domHyp_of_recs cfg.st tr h⟩

end Runs

section Executor

variable {I : OpInterface} (X : IExec I) (P : RealParams I) [DecidablePred P.fallible]
  [∀ r c st, Decidable (P.avail r c st)] (R : ResultFn I)

/-- The run of two schedules in sequence: the run of the first, then that of the second from the
last configuration of the first. -/
theorem IExec.erun_append {pol : TrapPolicy} :
    ∀ (ms₁ ms₂ : List (Move I)) (cfg m : Config I) (tr₁ : List (StepLabel I × Config I)),
      X.erun P R pol cfg ms₁ = some (tr₁, m) →
      X.erun P R pol cfg (ms₁ ++ ms₂) =
        (X.erun P R pol m ms₂).map fun x => (tr₁ ++ x.1, x.2)
  | [], ms₂, cfg, m, tr₁, h => by
    simp only [IExec.erun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases h₂ : X.erun P R pol cfg ms₂ <;> simp [h₂]
  | m₀ :: ms, ms₂, cfg, m, tr₁, h => by
    simp only [IExec.erun, List.cons_append] at h ⊢
    cases hn : X.enext P R pol cfg m₀ with
    | none => rw [hn] at h; cases h
    | some x =>
      obtain ⟨l, cfg₁⟩ := x
      rw [hn] at h
      simp only at h ⊢
      cases hr : X.erun P R pol cfg₁ ms with
      | none => rw [hr] at h; cases h
      | some y =>
        obtain ⟨tr', m'⟩ := y
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [IExec.erun_append ms ms₂ cfg₁ m' tr' hr]
        cases h₂ : X.erun P R pol m' ms₂ <;> simp

/-- The trace of two schedules the executor follows in sequence. -/
theorem IExec.etrace_append {pol : TrapPolicy} {cfg : Config I} {ms₁ ms₂ : List (Move I)}
    (h₁ : X.eok P R pol cfg ms₁ = true)
    (h₂ : X.eok P R pol (X.efinal P R pol cfg ms₁) ms₂ = true) :
    X.etrace P R pol cfg (ms₁ ++ ms₂) =
      X.etrace P R pol cfg ms₁ ++ X.etrace P R pol (X.efinal P R pol cfg ms₁) ms₂ := by
  unfold IExec.eok at h₁ h₂
  unfold IExec.etrace IExec.efinal at *
  cases hr : X.erun P R pol cfg ms₁ with
  | none => rw [hr] at h₁; cases h₁
  | some x =>
    obtain ⟨tr₁, m⟩ := x
    rw [hr] at h₂
    simp only at h₂ ⊢
    rw [X.erun_append P R ms₁ ms₂ cfg m tr₁ hr]
    cases hr₂ : X.erun P R pol m ms₂ with
    | none => rw [hr₂] at h₂; cases h₂
    | some y => rfl

end Executor

/-- Two runs with the same trace from the same configuration end in the same configuration. -/
theorem erun_end_unique {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {cfg a b : Config I} {tr : List (StepLabel I × Config I)} (h₁ : ERun P R pol cfg tr a)
    (h₂ : ERun P R pol cfg tr b) : a = b := by
  induction h₁ with
  | nil => cases h₂; rfl
  | cons _ _ ih => cases h₂ with | cons _ h' => exact ih h'

/-! ## The central witness on the safe instance (B1.7, P31, P33) -/

namespace ACS

/-- The type contract of the raw instance. -/
abbrev K₀ : TyContract := rawK (gK tyB)

/-- The safe instance of the central witness. -/
abbrev I (pm : ProviderMeta) : OpInterface :=
  safeInterface pm kAtomic mutexLayout K₀ OW42.T OW42.D
/-- Its result function. -/
abbrev R (pm : ProviderMeta) : ResultFn (I pm) :=
  safeResult pm kAtomic mutexLayout K₀ OW42.T OW42.D
/-- The map of the raw instance to it. -/
abbrev sm (pm : ProviderMeta) : IfaceMap AWC.I (I pm) :=
  safeMap pm kAtomic mutexLayout K₀ OW42.T OW42.D

/-- **The judgment of the context `c`** (B1.7, P31, P33): the written contents are valid for the
bounds; the admissible observations are the results valid for the bounds; the guarantee and the
rely are those read from the rights. -/
abbrev J (pm : ProviderMeta) (c : Nat) : Judgment (I pm) Nat :=
  safeJudg pm kAtomic mutexLayout K₀ OW42.T OW42.D AWC.Φ (RelyOf c) (GuarOf c)
    (resDom kAtomic AWC.Φ)

/-- The same judgment on the instance with observed leaves. -/
abbrev JO (c : Nat) : Judgment AWC.I Nat :=
  obsJudg kAtomic mutexLayout K₀ OW42.T OW42.D AWC.Φ (RelyOf c) (GuarOf c) (resDom kAtomic AWC.Φ)

/-- The analysis state of context 1 at its entry: it holds the authority 1, whose effective mode
permits `Observe` on the leaves 1 and 3; the leaf 1 is `Init`; no synchronization entry. -/
def A₁ : SState (gK tyB) :=
  [.ref (.held 1 1), .ref .quiet, .ref (.exer 1 .observe 1), .ref (.init 1),
    .ref (.exer 1 .observe 3)]

/-- The analysis state of context 1 after its read: the value read is valid for the bound. -/
def B₁ : SState (gK tyB) := .base (.valid 0 (2 : Nat)) :: A₁

/-- The analysis state of context 2 at its entry: it holds the authority 2, whose effective mode
permits `Observe` on the leaves 3 and 1; the leaf 3 is `Init`; no synchronization entry. -/
def A₂ : SState (gK tyB) :=
  [.ref (.held 2 2), .ref .quiet, .ref (.exer 2 .observe 3), .ref (.init 3),
    .ref (.exer 2 .observe 1)]

/-- The analysis state of context 2 after its read: the value read is valid for the bound. -/
def B₂ : SState (gK tyB) := .base (.valid 0 (2 : Nat)) :: A₂

/-- Every fact of `A₁` bears on what context 1 holds. -/
theorem sup_A₁ : ∀ f ∈ A₁, f.Supported 1 A₁ := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · trivial
  · show _ ∈ A₁; simp [A₁]
  · exact ⟨1, .observe, by simp [A₁], by simp [A₁]⟩
  · show _ ∈ A₁; simp [A₁]

/-- Every fact of `B₁` bears on what context 1 holds. -/
theorem sup_B₁ : ∀ f ∈ B₁, f.Supported 1 B₁ := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · rfl
  · exact (sup_A₁ f hf).mono fun g hg => List.mem_cons_of_mem _ hg

/-- Every fact of `A₂` bears on what context 2 holds. -/
theorem sup_A₂ : ∀ f ∈ A₂, f.Supported 2 A₂ := by
  intro f hf
  simp only [A₂, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · trivial
  · show _ ∈ A₂; simp [A₂]
  · exact ⟨2, .observe, by simp [A₂], by simp [A₂]⟩
  · show _ ∈ A₂; simp [A₂]

/-- Every fact of `B₂` bears on what context 2 holds. -/
theorem sup_B₂ : ∀ f ∈ B₂, f.Supported 2 B₂ := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · rfl
  · exact (sup_A₂ f hf).mono fun g hg => List.mem_cons_of_mem _ hg

/-- The facts of `A₁` read no environment. -/
theorem ref_A₁ : ∀ f ∈ A₁, f.isRef = true := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The facts of `A₂` read no environment. -/
theorem ref_A₂ : ∀ f ∈ A₂, f.isRef = true := by
  intro f hf
  simp only [A₂, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The image of the body of context 1 on the safe instance: the same requests. -/
theorem body₁_image (pm : ProviderMeta) : AWC.body₁.image (sm pm) =
    .seq (.op (fun _ => ⟨.readShared 1 1 .acquire, rfl⟩) (fun _ => 0) (some 0) .trap)
      (.op (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) (fun _ => 0) none .trap) :=
  rfl

/-- The image of the body of context 2 on the safe instance: the same requests. -/
theorem body₂_image (pm : ProviderMeta) : AWC.body₂.image (sm pm) =
    .seq (.op (fun _ => ⟨.kernel (.read 2 [3]) (), rfl⟩) (fun _ => 0) (some 0) .trap)
      (.op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
        .trap) :=
  rfl

/-- **The body of context 1 has a derivation with `Ready`** (B1.7, P31, P33), under the rely
read from the rights, from the analysis state `A₁` read on the states of the kernel invariant.
`Ready` is established for the `readShared` and for the `store` from the facts
(`ready_readShared_facts`, `ready_store_facts`); the steps are within the guarantee of the
context (`guar_readShared`, `guar_store`); the analysis states are stable
(`SState.stable_obs`). The protocol premise of the leaf 3 is recorded. -/
theorem body₁_derives (pm : ProviderMeta) :
    Derives (J pm 1) (R pm) 1 True A₁.inv (AWC.body₁.image (sm pm)) (fun _ _ => True) [3] := by
  rw [body₁_image]
  refine .seq (B := B₁.inv) (O₁ := []) (O₂ := [3]) (.opTrap ?_) (.opTrap ?_)
  · refine OpPrem.safe (rule_observe_shared (a := fun _ => 1) (l := fun _ => 1)
      (ord := fun _ => .acquire) (SState.stable_obs sup_A₁) (fun h => h.elim)
      (fun _ _ _ _ _ _ hs => guar_readShared hs.2.1) (fun _ _ _ hs => absurd hs (by decide)) ?_)
      fun _ => ready_readShared_facts (by simp [A₁]) (by simp [A₁]) (by simp [A₁])
        (by simp [A₁]) (by decide) ⟨_, _, rfl⟩ (by decide) (by decide) fun _ _ _ =>
          ⟨(⟨0, trivial⟩, ()), fun l v h => ?_, fun _ _ _ h => by cases h⟩
    · intro e s hA v hv s' hl
      obtain rfl : s' = s.1 := (lstep_readShared hl).1
      refine ⟨hA.1, SState.den_cons.2 ⟨?_, SState.den_env ref_A₁ hA.2⟩⟩
      show AWC.Φ 3 ((e.bindRes (some 0) (.vals [some v.1])) 0)
      rw [AW.bind_val]
      exact AWC.valid_13.1 (hv.1 1 v.1 (by simp [EReq.obsAtO, EReq.obsAt]))
    · simp only [EReq.obsAtO, EReq.obsAt, EReq.syncAt] at h
      split at h
      · rename_i h'
        split at h'
        · rename_i hl
          obtain rfl := hl
          cases h'
          cases h
          decide
        · cases h'
      · cases h
  · refine OpPrem.safe (rule_store (a := fun _ => 1) (ls := fun _ => [3]) (ord := fun _ => none)
      (w := fun e _ => e 0) (SState.stable_obs sup_B₁) (fun h => h.elim)
      (fun _ _ _ _ _ _ hs => guar_store (testKS_dd _ _ _) hs.2.1)
      (fun e s hA l hl => by
        obtain rfl := List.mem_singleton.1 hl
        exact hA.2 _ (List.mem_cons_self ..))
      (fun _ _ _ l hl _ => hl) fun _ _ _ _ _ => trivial)
      fun _ => ready_store_facts (by simp [B₁, A₁]) (by simp [B₁, A₁])
        (fun l hl => by obtain rfl := List.mem_singleton.1 hl; simp [B₁, A₁]) (by decide)
        (by decide) fun _ _ _ => ⟨((), ()), fun l v h => ?_, fun _ _ _ h => by cases h⟩
    simp [EReq.obsAtO, EReq.obsAt, EReq.syncAt] at h

/-- **The body of context 2 has a derivation with `Ready`** (B1.7, P31, P33), under the rely
read from the rights, from the analysis state `A₂` read on the states of the kernel invariant.
`Ready` is established for the ordinary read and for the `store` from the facts
(`ready_read_facts`, `ready_store_facts`); the steps are within the guarantee of the context
(`guar_read`, `guar_store`); the analysis states are stable (`SState.stable_obs`). The protocol
premise of the leaf 3 is recorded. -/
theorem body₂_derives (pm : ProviderMeta) :
    Derives (J pm 2) (R pm) 2 True A₂.inv (AWC.body₂.image (sm pm)) (fun _ _ => True) [3] := by
  rw [body₂_image]
  refine .seq (B := B₂.inv) (O₁ := [3]) (O₂ := []) (.opTrap ?_) (.opTrap ?_)
  · refine OpPrem.safe (rule_observe (a := fun _ => 2) (ls := fun _ => [3])
      (SState.stable_obs sup_A₂) (fun h => h.elim) (fun _ _ _ _ _ _ hs => guar_read hs.2.1)
      (fun _ _ _ l hl _ => hl) ?_)
      fun _ => ready_read_facts (by simp [A₂]) (by simp [A₂])
        (fun l hl => by
          obtain rfl := List.mem_singleton.1 hl
          exact ⟨by simp [A₂], by simp [A₂]⟩)
        (fun l hl => by obtain rfl := List.mem_singleton.1 hl; decide)
        (fun _ _ _ l hl hv => by
          obtain rfl := List.mem_singleton.1 hl
          exact absurd (.inr (by decide)) hv.2.2.2)
        fun _ _ _ => ⟨(fun _ _ _ => ⟨0, trivial⟩, fun _ _ _ => ⟨0, trivial⟩), fun l v h => ?_,
          fun _ _ _ h l hl hv => ?_⟩
    · intro e s hA o ho s' hl
      obtain rfl : s' = s.1 := (lstep_read hl).1
      refine ⟨hA.1, SState.den_cons.2 ⟨?_, SState.den_env ref_A₂ hA.2⟩⟩
      show AWC.Φ 1 ((e.bindRes (some 0) (.vals (readValsO kAtomic K₀ s.2 [3] o.1 o.2))) 0)
      rw [AWC.readVals_3, AW.bind_val]
      exact AWC.valid_13.2 (ho.1 3 _ (AWC.obsAt_3 o))
    · obtain rfl := List.mem_singleton.1 (obsAtO_mem h)
      rw [AWC.obsAt_3] at h
      cases h
      show AWC.Φ 3 0
      decide
    · cases h
      obtain rfl := List.mem_singleton.1 hl
      exact absurd (.inr (by decide)) hv.2.2.2
  · refine OpPrem.safe (rule_store (a := fun _ => 2) (ls := fun _ => [1])
      (ord := fun _ => some .release) (w := fun e _ => e 0) (SState.stable_obs sup_B₂)
      (fun h => h.elim) (fun _ _ _ _ _ _ hs => guar_store (testKS_dd _ _ _) hs.2.1)
      (fun e s hA l hl => by
        obtain rfl := List.mem_singleton.1 hl
        exact hA.2 _ (List.mem_cons_self ..))
      (fun _ _ _ l hl hs => by
        obtain rfl := List.mem_singleton.1 hl
        exact absurd hs (by decide)) fun _ _ _ _ _ => trivial)
      fun _ => ready_store_facts (by simp [B₂, A₂]) (by simp [B₂, A₂])
        (fun l hl => by obtain rfl := List.mem_singleton.1 hl; simp [B₂, A₂]) (by decide)
        (by decide) fun _ _ _ => ⟨((), ()), fun l v h => ?_, fun _ _ _ h => by cases h⟩
    simp [EReq.obsAtO, EReq.obsAt, EReq.syncAt] at h

/-! ## The configuration after the creations (B1.7, P31, P33) -/

/-- The state after the creations satisfies the kernel invariant (C20): the initial state does
(Spec 1 §47) and every step keeps it. -/
theorem kinvA : KInvCA AWC.cfgA.st.1.1 :=
  orun_kInvCA (testKS_dd _ _ _) (owPreExec AWC.creations_ok)
    (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1

set_option maxHeartbeats 4000000 in
/-- The facts of `A₁` hold in the state after the creations. -/
theorem facts₁ (e : Env) : A₁.den e AWC.cfgA.st := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (RFact.held 1 1).den AWC.cfgA.st.1)
  · exact (by decide +kernel : RFact.quiet.den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 1).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.init 1).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 3).den AWC.cfgA.st.1)

set_option maxHeartbeats 4000000 in
/-- The facts of `A₂` hold in the state after the creations. -/
theorem facts₂ (e : Env) : A₂.den e AWC.cfgA.st := by
  intro f hf
  simp only [A₂, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (RFact.held 2 2).den AWC.cfgA.st.1)
  · exact (by decide +kernel : RFact.quiet.den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 2 .observe 3).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.init 3).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 2 .observe 1).den AWC.cfgA.st.1)

/-- **Witness: the configuration after the creations of the central witness is accepted with
`Ready`, from the states of the kernel invariant** (B1.7, P31, P33; C20), once the protocol
premise of the leaf 3 is supplied for the contexts 1 and 2. The judgment of each context has the
guarantee and the rely read from the rights; the analysis states are made of facts on the state
of the reference and of the validity of the value read; the admissible observations are the
results valid for the bounds, whatever value is observed among them. `compat` holds in every
state; `ends` and the stability of the analysis states hold from the states of the invariant,
which holds after the creations and which every step keeps. The judgment derives neither the
creations nor the context ends. -/
theorem witness_central_acceptedInv (pm : ProviderMeta) (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    AcceptedInv (J pm) (R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun _ => [.finish])
      (fun _ _ _ => True) (fun s => KInvCA s.1.1) (AWC.cfgA.image (sm pm)) where
  cont := fun _ => .inr rfl
  body := fun c th hth => by
    obtain ⟨e₀, hthr⟩ := AWC.threadsA
    rw [thr_image] at hth
    unfold Config.thr at hth
    rw [hthr] at hth
    simp only [getT] at hth
    split at hth
    · next hc =>
      subst hc
      obtain rfl := Option.some.inj hth
      exact ⟨.inr (.inr rfl), .inr (.inr ⟨_, AWC.body₂.image (sm pm), [3], Env.empty, rfl,
        body₂_derives pm, ⟨kinvA, facts₂ _⟩, fun ob hob => by
          obtain rfl := List.mem_singleton.1 hob
          exact h₂⟩)⟩
    · split at hth
      · next hc =>
        subst hc
        obtain rfl := Option.some.inj hth
        exact ⟨.inr (.inl rfl), .inr (.inr ⟨_, AWC.body₁.image (sm pm), [3], Env.empty, rfl,
          body₁_derives pm, ⟨kinvA, facts₁ _⟩, fun ob hob => by
            obtain rfl := List.mem_singleton.1 hob
            exact h₁⟩)⟩
      · split at hth
        · next hc =>
          subst hc
          obtain rfl := Option.some.inj hth
          exact ⟨.inl rfl, .inr (.inl ⟨e₀, .inr rfl⟩)⟩
        · cases hth
  compat := fun c d _ _ hdc s s' _ hg => relyOf_compat c d hdc s s' hg
  ends := fun c d _ _ hdc o s s' hk hs => relyOf_ends (testKS_dd _ _ _) c d hdc o s s' hk hs
  entry := kinvA
  pres := fun c r o s s' hk hs => kInvCA_pres (testKS_dd _ _ _) c r o s s' hk hs

/-- **Witness: the same configuration is accepted, `Accepted` as it stands, for the judgments
read from the states of the kernel invariant** (B1.7, P31, P33). -/
theorem witness_central_accepted_under (pm : ProviderMeta) (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    Accepted (fun c => (J pm c).under fun s => KInvCA s.1.1) (R pm) True
      (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun _ => [.finish])
      (fun _ _ s => True ∧ KInvCA s.1.1) (AWC.cfgA.image (sm pm)) :=
  (witness_central_acceptedInv pm PC h₁ h₂).accepted

set_option maxHeartbeats 4000000 in
/-- **The rely read from the rights is not total** (B1.7, P33): no guarantee of another context
contains the transition from the state after the creations to the initial state, where the
authorities that the contexts 1 and 2 hold do not exist. -/
theorem rely_not_total :
    ¬ RelyOf 1 AWC.cfgA.st OW42.st₀ ∧ ¬ RelyOf 2 AWC.cfgA.st OW42.st₀ :=
  ⟨fun h => absurd ((SState.inv_rely sup_A₁ ⟨kinvA, facts₁ Env.empty⟩ h).2 _
      (List.mem_cons_self ..)) (by decide +kernel : ¬ (RFact.held 1 1).den OW42.st₀.1),
    fun h => absurd ((SState.inv_rely sup_A₂ ⟨kinvA, facts₂ Env.empty⟩ h).2 _
      (List.mem_cons_self ..)) (by decide +kernel : ¬ (RFact.held 2 2).den OW42.st₀.1)⟩

end ACS

end Ern.ControlFlow
