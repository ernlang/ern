import Ern.ControlFlow.RawImage
import Ern.ControlFlow.ObsValidity

/-!
# The typed image of the raw instance with observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.7 and B1.8
(P35, P36). The design text is not normative; the frozen specifications prevail.

The raw instance takes its observations in the domain of the contract `rawK K`, in which every
value is valid; the typed instance takes them in the domain of `K`. The two instances have the
same states, requests, type contracts and deferred effect.

* `OObs.typed`: a raw observation whose components, `Atomic` and `Synchronized`, are valid for
  `K` is an observation of the typed instance, with the same components.
* `obsStep_typed`, `oclasses_typed`, `oreal_typed`: under that observation the successful step,
  the classes `fail`, `reject` and "legal and not enabled" of the interface, and the classes `ok`
  and `fail` of the control layer under the same realization parameters, coincide.
* `ochain_typed`: a chain of successful steps of the raw instance whose observation components
  are all valid is the image of a chain of the typed instance, of the same requests and effects.
* `justified_chain_image`: under the hypotheses of `validity_coverageO`, a justified chain of the
  raw instance is typed, and it is the image of a chain of the typed instance.
* `raw_iface`, `typed_iface`: the conditions of the two interfaces that the statements on the
  control layer use, with the inhabitation they need.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract}

/-! ## The typed observation (B1.4.7; B1.8, P35) -/

/-- The `Synchronized` components of a raw observation, valid for `K`, as components of the typed
domain. -/
def SyncObs.typed (r : EReq) (o : SyncObs ks (rawK K) r)
    (h : ∀ l v, r.syncAt o l = some v → K.Valid (K.tyOf l) v) : SyncObs ks K r := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      exact fun l hl hs => ⟨(o l hl hs).1, h l _ (by simp [EReq.syncAt, hl, hs])⟩
    | _ => exact ()
  | _ => exact ()

/-- The typed `Synchronized` components have the same values. -/
theorem syncAt_typed {r : EReq} {o : SyncObs ks (rawK K) r}
    {h : ∀ l v, r.syncAt o l = some v → K.Valid (K.tyOf l) v} (l : Nat) :
    r.syncAt (SyncObs.typed r o h) l = r.syncAt o l := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- A `Synchronized` component of an observation is one of its components. -/
theorem obsAtO_of_syncAt {K' : TyContract} {r : EReq} {o : OObs ks K' r} {l v : Nat}
    (h : r.syncAt o.2 l = some v) : r.obsAtO o l = some v := by
  obtain ⟨hs, a, ls, w, rfl, hl⟩ := syncAt_some h
  have hn : ¬ (l ∈ ls ∧ AtomicLeaf ks l) := fun hc => not_atomic_sync hc.2 hs
  unfold EReq.obsAtO
  simp only [EReq.obsAt, hn, ↓reduceDIte]
  exact h

/-- An `Atomic` component of an observation is one of its components. -/
theorem obsAtO_of_obsAt {K' : TyContract} {r : EReq} {o : OObs ks K' r} {l v : Nat}
    (h : r.obsAt o.1 l = some v) : r.obsAtO o l = some v := by
  unfold EReq.obsAtO
  rw [h]

/-- A raw observation whose components are all valid for `K`, as an observation of the typed
instance (B1.4.7; B1.8, P35). -/
def OObs.typed (r : EReq) (o : OObs ks (rawK K) r)
    (h : ∀ l v, r.obsAtO o l = some v → K.Valid (K.tyOf l) v) : OObs ks K r :=
  (EObs.typed r o.1 fun l v hv => h l v (obsAtO_of_obsAt hv),
    SyncObs.typed r o.2 fun l v hv => h l v (obsAtO_of_syncAt hv))

section Typed

variable {r : EReq} {o : OObs ks (rawK K) r}
  {h : ∀ l v, r.obsAtO o l = some v → K.Valid (K.tyOf l) v}

/-- The typed observation has the same components, `Atomic` and `Synchronized`. -/
theorem obsAtO_typed (l : Nat) : r.obsAtO (OObs.typed r o h) l = r.obsAtO o l := by
  unfold EReq.obsAtO
  show (match r.obsAt (EObs.typed r o.1 _) l with
    | some v => some v
    | none => r.syncAt (SyncObs.typed r o.2 _) l) = _
  rw [obsAt_typed, syncAt_typed]
  rfl

/-- The update of the logical store is the same under the typed observation (B1.4.5). -/
theorem updateVO_typed (D : DeferredV) (c : Nat) (s s' : RefState) (V : VStore) :
    updateVO ks D r c (OObs.typed r o h) s s' V = updateVO ks D r c o s s' V := by
  unfold updateVO
  split
  · rfl
  · funext l
    show (match r.written (EObs.typed r o.1 _) l with
      | some w => if Observed ks l then V l else some w
      | none => V l) = _
    rw [written_typed]
    rfl

end Typed

/-! ## The image of a step and of its classes (B1.4.7; B1.2.4, B1.3.5) -/

/-- **B1.4.7; B1.8, P36**: a successful step of the raw instance whose observation components
are valid for `K` is a successful step of the typed instance, between the same states, under the
typed observation. Fragment: every type contracts, every deferred effect, every request. -/
theorem obsStep_typed {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat}
    {o : OObs ks (rawK K) r} {st st' : EState}
    (h : ∀ l v, r.obsAtO o l = some v → K.Valid (K.tyOf l) v) :
    ObsStep ks L (rawK K) T D r c o st st' ↔ ObsStep ks L K T D r c (OObs.typed r o h) st st' := by
  unfold ObsStep
  rw [updateVO_typed]
  show _ ↔ _ ∧ LStep ks L (eLabel r c (EObs.typed r o.1 _)) st.1 st'.1 ∧ _
  rw [eLabel_typed]

/-- **B1.4.7; B1.2.4; B1.8, P36**: for a raw observation valid for `K` and its typed image, with
the same request, context and state, the four classes of the interface coincide: a successful
step exists, `fail`, `reject`, and "legal and not enabled". -/
theorem oclasses_typed {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat}
    {o : OObs ks (rawK K) r} {st : EState}
    (h : ∀ l v, r.obsAtO o l = some v → K.Valid (K.tyOf l) v) :
    ((∃ st', (obsInterface ks L (rawK K) T D).step r c o st st') ↔
      ∃ st', (obsInterface ks L K T D).step r c (OObs.typed r o h) st st') ∧
    ((obsInterface ks L (rawK K) T D).fail r c o st ↔
      (obsInterface ks L K T D).fail r c (OObs.typed r o h) st) ∧
    ((obsInterface ks L (rawK K) T D).reject r c o st ↔
      (obsInterface ks L K T D).reject r c (OObs.typed r o h) st) ∧
    ((obsInterface ks L (rawK K) T D).notEnabled r c o st ↔
      (obsInterface ks L K T D).notEnabled r c (OObs.typed r o h) st) := by
  refine ⟨exists_congr fun st' => obsStep_typed h, ?_, ?_, ?_⟩ <;>
  · cases r with
    | kernel op w => cases op <;> exact Iff.rfl
    | _ => exact Iff.rfl

/-- **B1.3.5; B1.8, P36**: for a raw observation valid for `K` and its typed image, the classes
`ok` and `fail` of the control layer coincide, under realization parameters that agree on the
request, the context and the state. -/
theorem oreal_typed {T : TypeContracts} {D : DeferredV}
    {P : RealParams (obsInterface ks L (rawK K) T D)} {P' : RealParams (obsInterface ks L K T D)}
    {r : EReq} {c : Nat} {o : OObs ks (rawK K) r} {st : EState}
    (hf : P.fallible r ↔ P'.fallible r) (ha : P.avail r c st ↔ P'.avail r c st)
    (h : ∀ l v, r.obsAtO o l = some v → K.Valid (K.tyOf l) v) :
    (P.Ok r c o st ↔ P'.Ok r c (OObs.typed r o h) st) ∧
    (P.Fail r c o st ↔ P'.Fail r c (OObs.typed r o h) st) := by
  obtain ⟨h1, h2, -, -⟩ := oclasses_typed (L := L) (T := T) (D := D) (c := c) (st := st) h
  exact ⟨and_congr h1 (or_congr (not_congr hf) ha),
    or_congr h2 (and_congr h1 (and_congr hf (not_congr ha)))⟩

/-- **B1.1.7; B1.4.7; B1.8, P36**: the conditions of the raw interface that the statements on
the control layer use hold with no premise: every request has an observation, the classes do not
depend on the observation supplied, and the successful step is functional. -/
theorem raw_iface (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) :
    (obsInterface ks L (rawK K) T D).Regular ∧ (obsInterface ks L (rawK K) T D).StepFunctional :=
  ⟨obsInterface_regular ks L (rawK_inhabited K) T D, obsInterface_stepFunctional ks L _ T D⟩

/-- **B1.1.7; B1.4.7; B1.8, P36**: the same conditions of the typed interface need every type of
the contract to have a valid value (`TyContract.Inhabited`): without it a request has no
observation to be supplied. -/
theorem typed_iface (ks : KShared) (L : MutexLayout) {K : TyContract} (hK : K.Inhabited)
    (T : TypeContracts) (D : DeferredV) :
    (obsInterface ks L K T D).Regular ∧ (obsInterface ks L K T D).StepFunctional :=
  ⟨obsInterface_regular ks L hK T D, obsInterface_stepFunctional ks L _ T D⟩

/-! ## The image of a chain (B1.8, P36) -/

/-- The raw step `x` is the image of the typed step `x'` (B1.8, P36): the same context, request
and states, the same label of the reference, the same components observed, `Atomic` and
`Synchronized`, and the same contents written. -/
def ObsRec.ImageOf (x' : ObsRec ks K) (x : ObsRec ks (rawK K)) : Prop :=
  x'.ctx = x.ctx ∧ x'.req = x.req ∧ x'.pre = x.pre ∧ x'.post = x.post ∧
    eLabel x'.req x'.ctx x'.obs.1 = eLabel x.req x.ctx x.obs.1 ∧
    (∀ l, x'.req.obsAtO x'.obs l = x.req.obsAtO x.obs l) ∧
    ∀ l, x'.req.written x'.obs.1 l = x.req.written x.obs.1 l

/-- The steps of the raw list are, in order, the images of the steps of the typed list. -/
inductive OImageList : List (ObsRec ks K) → List (ObsRec ks (rawK K)) → Prop where
  | nil : OImageList [] []
  | cons {x' : ObsRec ks K} {x : ObsRec ks (rawK K)} {xs' : List (ObsRec ks K)}
      {xs : List (ObsRec ks (rawK K))} :
      x'.ImageOf x → OImageList xs' xs → OImageList (x' :: xs') (x :: xs)

/-- **B1.8, P36; B1.4.7**: a chain of successful steps of the raw instance whose observation
components are all valid for `K` is the image of a chain of the typed instance, step by step: the
same requests, states and effects. Fragment: every type contracts, every deferred effect. -/
theorem ochain_typed {T : TypeContracts} {D : DeferredV} {st₀ : EState}
    {steps : List (ObsRec ks (rawK K))} (hch : OChain L T D st₀ steps)
    (hv : TypedObs K steps) :
    ∃ steps' : List (ObsRec ks K), OChain L T D st₀ steps' ∧ OImageList steps' steps := by
  induction hch with
  | nil => exact ⟨[], .nil, .nil⟩
  | @cons x xs hs _ ih =>
    obtain ⟨ys, hch', hf⟩ := ih fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have hx := hv x List.mem_cons_self
    refine ⟨⟨x.ctx, x.req, OObs.typed x.req x.obs hx, x.pre, x.post⟩ :: ys,
      .cons (x := ⟨x.ctx, x.req, OObs.typed x.req x.obs hx, x.pre, x.post⟩)
        ((obsStep_typed hx).1 hs) hch',
      .cons ⟨rfl, rfl, rfl, rfl, eLabel_typed _, fun l => obsAtO_typed (h := hx) l,
        written_typed⟩ hf⟩

/-! ## A justified chain is typed (B1.8, P35, P36) -/

section Justified

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {D : DeferredV}

/-- **B1.8, P35, P36; B1.4.7**: a justified chain of the raw instance is the image of a chain of
the typed instance. Under the hypotheses of `validity_coverageO`, the observations of a chain of
successful steps of the raw instance whose contents are justified are typed
(`typedObs_of_justified`), and the chain is the image of a chain of the typed instance. The
statement supposes no link between the order of the trace and `hb`, neither the uniqueness of a
source nor `SafeConcurrentTrace`. -/
theorem justified_chain_image {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {st₀ : EState} {init0 : Nat → Nat} {steps : List (ObsRec ks (rawK K))}
    (hch : OChain L (obsContracts ks K) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hul : UnitLeaf ks L R₀ σ (olabels steps) G ρ)
    (hcj : ContentJustified ks st₀ steps G ρ init0)
    (hcov : StepCovered ks (steps.map ObsRec.toE) G ρ init)
    (hoc : ObsCovered ks (steps.map ObsRec.toE) G ρ) (hsc : SyncObsCovered steps ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOKO ks (fun l v => K.Valid (K.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K.Valid (K.tyOf l) v) (steps.map ObsRec.toE) G ρ init)
    (hi0 : ∀ l, SyncLeaf ks l → K.Valid (K.tyOf l) (init0 l))
    (hlwf : LocalWFO ks (fun l v => K.Valid (K.tyOf l) v) steps) :
    TypedObs K steps ∧
    ∃ steps' : List (ObsRec ks K), OChain L (obsContracts ks K) D st₀ steps' ∧
      OImageList steps' steps := by
  have ht := typedObs_of_justified hch hcons hfin hcor hul hcj hcov hoc hsc hone hnc hnon hiw
    hi0 hlwf
  exact ⟨ht, ochain_typed hch ht⟩

end Justified

end Ern.ControlFlow
