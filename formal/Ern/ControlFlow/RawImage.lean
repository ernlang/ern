import Ern.ControlFlow.Propagation

/-!
# Evaluation model: a raw trace with valid observations is a typed trace

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7. The design text is not normative; the frozen specifications prevail.

* `EObs.typed`, `evalStep_typed`, `reject_typed` (B1.4.7): a step of the raw machine whose
  observations are valid for the contract of values is a step of the typed machine, with the
  same label, the same states and the same class `reject`.
* `OpStep.ImageOf`, `ImageList`, `chain_typed` (B1.4.7): a chain of the raw machine whose
  observations are valid is the image of a chain of the typed machine.
* `raw_chain_image` (B1.4.1.4, B1.4.7; Spec 1 §66.3): under the premises of
  `validity_coverage`, which has no link between the order of the trace and `hb`, a chain of the
  raw machine is the image of a chain of the typed machine.

The statements are on chains of operation steps. They do not relate the programs of the two
instances.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

variable {ks : KShared} {K : TyContract} {L : MutexLayout}

/-! ## The typed observation of a raw step (B1.4.7) -/

/-- The typed observation that has the values of an observation of the raw machine, when these
values are valid for the contract `K` (B1.4.7). -/
def EObs.typed (r : EReq) (o : EObs ks (rawK K) r)
    (h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v) : EObs ks K r := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      exact fun l hl hat => ⟨(o l hl hat).1, h l _ (by simp [EReq.obsAt, hl, hat])⟩
    | _ => exact ()
  | readShared a l ord => exact ⟨o.1, h l o.1 (by simp [EReq.obsAt])⟩
  | rmw a l ord f => exact ⟨o.1, h l o.1 (by simp [EReq.obsAt])⟩
  | cas a l su fa e rep => exact ⟨o.1, h l o.1.1 (by simp [EReq.obsAt]), o.2.2.1, o.2.2.2⟩
  | _ => exact ()

section Typed

variable {r : EReq} {o : EObs ks (rawK K) r}
  {h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v}

/-- The typed observation projects onto the same label of the reference (B1.4.1.3). -/
theorem eLabel_typed (c : Nat) : eLabel r c (EObs.typed r o h) = eLabel r c o := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- The typed observation has the same components. -/
theorem obsAt_typed (l : Nat) : r.obsAt (EObs.typed r o h) l = r.obsAt o l := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- The step writes the same contents under the typed observation (C39). -/
theorem written_typed (l : Nat) : r.written (EObs.typed r o h) l = r.written o l := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- The update of the logical store is the same under the typed observation (B1.4.5). -/
theorem updateV_typed (D : DeferredV) (c : Nat) (s s' : RefState) (V : VStore) :
    updateV ks D r c (EObs.typed r o h) s s' V = updateV ks D r c o s s' V := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

end Typed

/-- **B1.4.7**: a successful step of the raw machine whose observations are valid for `K` is a
successful step of the typed machine, between the same states, under the typed observation.
Fragment: every type contracts, every deferred effect, every request. -/
theorem evalStep_typed {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat}
    {o : EObs ks (rawK K) r} {st st' : EState}
    (hs : EvalStep ks L (rawK K) T D r c o st st')
    (h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v) :
    EvalStep ks L K T D r c (EObs.typed r o h) st st' := by
  refine ⟨hs.1, ?_, ?_⟩
  · rw [eLabel_typed]; exact hs.2.1
  · rw [updateV_typed]; exact hs.2.2

/-- **B1.4.7; B1.2.4**: a request of the raw machine whose observation is valid for `K` is of
class `reject` exactly when it is of class `reject` on the typed machine, under the typed
observation. -/
theorem reject_typed {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat}
    {o : EObs ks (rawK K) r} {st : EState}
    (h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v) :
    (evalInterface ks L (rawK K) T D).reject r c o st ↔
      (evalInterface ks L K T D).reject r c (EObs.typed r o h) st := by
  cases r with
  | kernel op w => cases op <;> exact Iff.rfl
  | _ => exact Iff.rfl

/-! ## The image of a typed chain (B1.4.7) -/

/-- The raw step `x` is the image of the typed step `x'` (B1.4.7): the same context, request and
states, the same label of the reference, the same values observed and written. -/
def OpStep.ImageOf (x' : OpStep ks K) (x : OpStep ks (rawK K)) : Prop :=
  x'.ctx = x.ctx ∧ x'.req = x.req ∧ x'.pre = x.pre ∧ x'.post = x.post ∧
    eLabel x'.req x'.ctx x'.obs = eLabel x.req x.ctx x.obs ∧
    (∀ l, x'.req.obsAt x'.obs l = x.req.obsAt x.obs l) ∧
    ∀ l, x'.req.written x'.obs l = x.req.written x.obs l

/-- The steps of the raw list are, in order, the images of the steps of the typed list. -/
inductive ImageList : List (OpStep ks K) → List (OpStep ks (rawK K)) → Prop where
  | nil : ImageList [] []
  | cons {x' : OpStep ks K} {x : OpStep ks (rawK K)} {xs' : List (OpStep ks K)}
      {xs : List (OpStep ks (rawK K))} :
      x'.ImageOf x → ImageList xs' xs → ImageList (x' :: xs') (x :: xs)

/-- **B1.4.7**: a chain of the raw machine whose observations are all valid for `K` is the image
of a chain of the typed machine, step by step. Fragment: every type contracts, every deferred
effect. -/
theorem chain_typed {T : TypeContracts} {D : DeferredV} {st₀ : EState}
    {steps : List (OpStep ks (rawK K))} (hch : Chain L T D st₀ steps)
    (hv : ∀ x ∈ steps, x.ObsOK fun l v => K.Valid (K.tyOf l) v) :
    ∃ steps' : List (OpStep ks K), Chain L T D st₀ steps' ∧
      ImageList steps' steps := by
  induction hch with
  | nil => exact ⟨[], .nil, .nil⟩
  | @cons x xs hs _ ih =>
    obtain ⟨ys, hch', hf⟩ := ih fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have hx := hv x List.mem_cons_self
    refine ⟨⟨x.ctx, x.req, EObs.typed x.req x.obs hx, x.pre, x.post⟩ :: ys,
      .cons (x := ⟨x.ctx, x.req, EObs.typed x.req x.obs hx, x.pre, x.post⟩)
        (evalStep_typed hs hx) hch',
      .cons ⟨rfl, rfl, rfl, rfl, eLabel_typed _, obsAt_typed, written_typed⟩ hf⟩

/-! ## The image without a link between the trace and `hb` (B1.4.1.4, B1.4.7) -/

section Image

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}

/-- **B1.4.1.4, B1.4.7; Spec 1 §66.3; C34.1**: under the read contract of the fragment and the
premises of `validity_coverage`, a chain of the raw machine is the image of a chain of the typed
machine. No premise relates the order of the trace to `hb`. Fragment: requests with at most one
unit, none an operation of the reference mutex; every deferred effect. -/
theorem raw_chain_image {D : DeferredV} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {st₀ : EState} {steps : List (OpStep ks (rawK K))}
    (hch : Chain L (domContracts ks K) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOK ks (fun l v => K.Valid (K.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K.Valid (K.tyOf l) v) steps G ρ init)
    (hlwf : LocalWF ks (fun l v => K.Valid (K.tyOf l) v) steps) :
    ∃ steps' : List (OpStep ks K), Chain L (domContracts ks K) D st₀ steps' ∧
      ImageList steps' steps := by
  refine chain_typed hch fun x hx l v ho => ?_
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  by_cases hl : l ∈ x.req.units ks
  · obtain ⟨d, hd⟩ := hcov.step j x hj (.inl (List.ne_nil_of_mem hl))
    exact (validity_coverage hch hcons hfin hcor hul hvc hcov hoc hone hnc hnon hiw hlwf
      j x d hj hd).1 l v ho
  · exact hnon x hx l v hl ho

end Image

end Ern.ControlFlow
