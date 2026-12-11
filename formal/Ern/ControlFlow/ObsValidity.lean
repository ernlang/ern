import Ern.ControlFlow.SyncSourceOrder
import Ern.ControlFlow.ObsResults
import Ern.ControlFlow.ObsStoreValid

/-!
# Validity of the values of a justified execution of the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.7 and B1.8
(P36). The design text is not normative; the frozen specifications prevail.

`validity_coverageO` states that, on a chain of successful steps under the type contracts
`obsContracts`, every observation component, every content read in the logical store and every
content written by a step that has an event is valid for its declared type. The observation
contract of the instance is arbitrary: the statement covers the raw instance, whose observation
domain supposes nothing. The proof follows the causal past (`wf_causal`):

* the observation of an `Atomic` unit comes from its source `rf` (C34.1), as in
  `propagate_core`;
* the observation of a `Synchronized` leaf is justified (`SyncCorr`): it is the content fixed by
  a source, whose event is before for `hb`, hence in the causal past (`hb_causal`), or the
  declared initial content;
* the contents read in the logical store are guarded by the read contract (Spec 1 §66.3);
* the contents written come from the local well-formedness `LocalWFO` and from the results of
  the earlier steps of the context, which `po` puts in the causal past (C28).

No premise supposes an observation of a `Synchronized` leaf valid; the proof uses neither the
uniqueness of a source, nor `SafeConcurrentTrace`, nor an order between the trace and `hb`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV}

/-! ## Results of a step and local well-formedness (B1.4.7) -/

/-- The contents of the logical store that the step returns, as an ordinary read, satisfy `Φ`
(B1.4.7): the components of the leaves of its region that are in the domain `VDomO`. -/
def ObsRec.ReadOKO (ks : KShared) (Φ : Nat → Nat → Prop) (x : ObsRec ks K) : Prop :=
  ∀ a ls w, x.req = .kernel (.read a ls) w → ∀ l ∈ ls, VDomO ks x.pre.1.1 l →
    ∀ v, x.pre.2 l = some v → Φ l v

/-- **Local well-formedness along a list of steps of the instance** (B1.4.7): if every result that
the earlier steps of the context of a step returned satisfies `Φ`, observation components,
`Atomic` and `Synchronized`, and contents read in the logical store, then the contents that the
request of the step writes satisfy `Φ`. -/
def LocalWFO (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (ObsRec ks K)) : Prop :=
  ∀ (j : Nat) (x : ObsRec ks K), steps[j]? = some x →
    (∀ (i : Nat) (y : ObsRec ks K), i < j → steps[i]? = some y → y.ctx = x.ctx →
      y.ObsOK Φ ∧ y.ReadOKO ks Φ) →
    x.req.WritesOK Φ

/-- **Named premise of coverage of the `Synchronized` observations** (C27; B1.4.1.4): a step that
observes a `Synchronized` leaf has an event. -/
def SyncObsCovered {E : Type} (steps : List (ObsRec ks K)) (ρ : StepEvents E) : Prop :=
  ∀ i x l v, steps[i]? = some x → x.req.syncAt x.obs.2 l = some v → ∃ e, ρ.ev i = some e

/-- A step of the list is, with its `Atomic` observations, a step of the mapped list. -/
theorem toE_getElem {steps : List (ObsRec ks K)} {i : Nat} {x : ObsRec ks K}
    (h : steps[i]? = some x) : (steps.map ObsRec.toE)[i]? = some x.toE := by
  rw [List.getElem?_map, h]
  rfl

/-- A step of the mapped list comes from a step of the list. -/
theorem of_toE_getElem {steps : List (ObsRec ks K)} {i : Nat} {y : OpStep ks K}
    (h : (steps.map ObsRec.toE)[i]? = some y) : ∃ x, steps[i]? = some x ∧ x.toE = y := by
  rw [List.getElem?_map] at h
  cases hx : steps[i]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; exact ⟨x, rfl, Option.some.inj h⟩

/-- The observation components satisfy `Φ` when the `Atomic` ones and the `Synchronized` ones
do. -/
theorem ObsRec.obsOK_of {Φ : Nat → Nat → Prop} {x : ObsRec ks K} (h1 : x.toE.ObsOK Φ)
    (h2 : ∀ l v, x.req.syncAt x.obs.2 l = some v → Φ l v) : x.ObsOK Φ := by
  intro l v hv
  unfold EReq.obsAtO at hv
  split at hv
  · rename_i w hw
    cases hv
    exact h1 l _ hw
  · exact h2 l v hv

/-- The content that a step fixes in a `Synchronized` leaf is a content that it writes. -/
theorem fixS_written {steps : List (ObsRec ks K)} {l k v : Nat}
    (h : fixS ks steps l k = some v) :
    ∃ y, steps[k]? = some y ∧ y.req.written y.obs.1 l = some v := by
  unfold fixS at h
  split at h
  · cases hy : steps[k]? with
    | none => rw [hy] at h; cases h
    | some y => rw [hy] at h; exact ⟨y, rfl, plainW_written y.obs.1 h⟩
  · cases h

/-- **Spec 1 §66.3**: under the read contract of `obsContracts`, every content that a successful
read returns from the logical store is a valid value of the declared type of its leaf. Fragment:
every observation contract, hence the raw instance. -/
theorem oread_contract_ok {K₀ : TyContract} {x : ObsRec ks K}
    (h : ObsStep ks L K (obsContracts ks K₀) D x.req x.ctx x.obs x.pre x.post) :
    x.ReadOKO ks (fun l v => K₀.Valid (K₀.tyOf l) v) := by
  intro a ls w hr l hl hd v hv
  have hp := h.1
  rw [hr] at hp
  obtain ⟨v', hv', hval⟩ := (obsContracts_read_iff (ks := ks) (K := K₀)).1 hp l hl hd
  rw [hv] at hv'
  cases hv'
  exact hval

/-! ## The `Atomic` observations are on `Atomic` leaves (C37, C39) -/

/-- The leaf of an `ok` `readShared` is `Atomic` (C37.3). -/
theorem atomic_of_readShared {st st' : RefState} {c a l v : Nat} {ord : MemOrder}
    (h : LStep ks L (.readShared c a l ord v) st st') : AtomicLeaf ks l := by
  cases h with
  | readShared hk =>
    obtain ⟨sz, al, hd⟩ := (Guarded.ok_iff.1 hk).1.atomic
    unfold AtomicLeaf
    rw [hd]
    rfl

/-- The leaf of the failure branch of an `ok` compare-and-exchange is `Atomic` (C37.3, C39). -/
theorem atomic_of_cas_failure {st st' : RefState} {c a l v : Nat} {succ fail : MemOrder}
    (h : LStep ks L (.cas c a l succ fail (.failure v)) st st') : AtomicLeaf ks l := by
  cases h with
  | cas hk =>
    obtain (⟨-, h⟩ | ⟨-, h⟩) := hk
    · cases h
    · have hk' : Guarded (ReadSharedPre ks _ c a l fail) _ (.ok _) := h
      obtain ⟨sz, al, hd⟩ := (Guarded.ok_iff.1 hk').1.atomic
      unfold AtomicLeaf
      rw [hd]
      rfl

/-- **C36, C37, C39**: the leaf of an `Atomic` observation component of a successful step is
`Atomic`: the component of an ordinary read by definition, the value of a `readShared`, of an RMW
or of a compare-and-exchange because the reference machine accepts them on an `Atomic` leaf
only. -/
theorem obsAt_atomic {T : TypeContracts} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K T D r c o st st') {l v : Nat} (hv : r.obsAt o.1 l = some v) :
    AtomicLeaf ks l := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      simp only [EReq.obsAt] at hv
      split at hv
      · rename_i hc
        exact hc.2
      · cases hv
    | _ => cases hv
  | readShared a l' ord =>
    by_cases hl : l = l'
    · subst hl
      exact atomic_of_readShared h.2.1
    · simp [EReq.obsAt, hl] at hv
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · subst hl
      exact atomic_of_rmw h.2.1
    · simp [EReq.obsAt, hl] at hv
  | cas a l' su fa e rep =>
    obtain ⟨⟨⟨v', b⟩, ho⟩, os⟩ := o
    by_cases hl : l = l'
    · subst hl
      cases b with
      | false => exact atomic_of_cas_failure h.2.1
      | true => exact atomic_of_cas h.2.1
    · simp [EReq.obsAt, hl] at hv
  | _ => cases hv

/-- An `Atomic` leaf is not `Synchronized` (C35). -/
theorem not_sync_of_atomic {l : Nat} (h : AtomicLeaf ks l) : ¬ SyncLeaf ks l := by
  intro hs
  unfold AtomicLeaf at h
  rw [hs] at h
  cases h

/-- **Named premise of the observed leaves without unit** (C38; B1.4.5, B1.4.7): the `Atomic`
observation components on the leaves that have no unit and are not `Synchronized` satisfy `Φ`.
An `Atomic` leaf of zero size has no unit, hence no source `rf`. The premise supposes nothing of
an observation of a `Synchronized` leaf. -/
def NonUnitObsOKO (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (ObsRec ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l v, l ∉ x.req.units ks → ¬ SyncLeaf ks l →
    x.req.obsAt x.obs.1 l = some v → Φ l v

section Validity

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
  {Φ : Nat → Nat → Prop}

/-- **C28; B1.4.7**: the results of an earlier step of the context of a step that has an event
are covered and causally before. Either the earlier step has an event, which `po` puts before the
event of the step, or it has none, and then it observes neither a `Synchronized` leaf nor an
`Atomic` unit. -/
theorem prior_covered {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hoc : ObsCovered ks (steps.map ObsRec.toE) G ρ) (hsc : SyncObsCovered steps ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) {i j : Nat} {y x : ObsRec ks K} {d : E}
    (hy : steps[i]? = some y) (hj : steps[j]? = some x) (hij : i < j) (hc : y.ctx = x.ctx)
    (hd : ρ.ev j = some d) :
    (∃ a, ρ.ev i = some a ∧ G.po a d) ∨
    (ρ.ev i = none ∧ (∀ l v, y.req.syncAt y.obs.2 l ≠ some v) ∧
      ∀ l v, l ∈ y.req.units ks → y.req.obsAt y.obs.1 l ≠ some v) := by
  have hKE : Corresponds G σ ((steps.map ObsRec.toE).map fun x => eLabel x.req x.ctx x.obs)
      ρ := by rw [olabels_toE]; exact hcor
  cases he : ρ.ev i with
  | some a => exact .inl ⟨a, rfl, steps_po hKE (toE_getElem hy) (toE_getElem hj) hij hc he hd⟩
  | none =>
    refine .inr ⟨rfl, fun l v hv => ?_, fun l v hm hv => ?_⟩
    · obtain ⟨e', he'⟩ := hsc i y l v hy hv
      rw [he] at he'
      cases he'
    · have hu : y.toE.req.units ks = [l] :=
        units_eq_of_mem (hone y (List.mem_of_getElem? hy)) hm
      obtain ⟨e', v', he', -⟩ := hoc i y.toE l v (toE_getElem hy) hu hv
      rw [he] at he'
      cases he'

/-- The skeleton of the propagation on the instance (B1.4.7; C34.1; B1.8, P36), by well-founded
induction on the causal past (`wf_causal`): every observation component and every written
content of a step that has an event satisfies `Φ`, when the contents read in the logical store
do. -/
theorem propagate_coreO {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool} {st₀ : EState}
    {init0 : Nat → Nat} {steps : List (ObsRec ks K)}
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hul : UnitLeaf ks L R₀ σ (olabels steps) G ρ)
    (hcj : ContentJustified ks st₀ steps G ρ init0)
    (hcov : StepCovered ks (steps.map ObsRec.toE) G ρ init)
    (hoc : ObsCovered ks (steps.map ObsRec.toE) G ρ) (hsc : SyncObsCovered steps ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOKO ks Φ steps)
    (hat : ∀ (i : Nat) (x : ObsRec ks K), steps[i]? = some x → ∀ l v,
      x.req.obsAt x.obs.1 l = some v → ¬ SyncLeaf ks l)
    (hiw : InitWritesOK ks Φ (steps.map ObsRec.toE) G ρ init)
    (hi0 : ∀ l, SyncLeaf ks l → Φ l (init0 l)) (hlwf : LocalWFO ks Φ steps)
    (hread : ∀ (i : Nat) (x : ObsRec ks K), steps[i]? = some x → x.ReadOKO ks Φ) :
    ∀ d j x, steps[j]? = some x → ρ.ev j = some d → x.ObsOK Φ ∧ x.toE.WrOK Φ := by
  have hulE : UnitLeaf ks L R₀ σ ((steps.map ObsRec.toE).map fun x => eLabel x.req x.ctx x.obs)
      G ρ := by rw [olabels_toE]; exact hul
  have hmem : ∀ {i : Nat} {x : ObsRec ks K}, steps[i]? = some x → x ∈ steps :=
    fun h => List.mem_of_getElem? h
  intro d
  refine (G.wf_causal hcons.2.2.2.2.2.1 hfin).induction
    (C := fun d => ∀ j x, steps[j]? = some x → ρ.ev j = some d → x.ObsOK Φ ∧ x.toE.WrOK Φ) d ?_
  intro d ih j x hj hd
  have hpast : ∀ i y a, steps[i]? = some y → ρ.ev i = some a →
      Relation.TransGen G.PoSwRf a d → y.ObsOK Φ ∧ y.toE.WrOK Φ :=
    fun i y a hi ha hlt => ih a hlt i y hi ha
  have hjE := toE_getElem hj
  have hatom : x.toE.ObsOK Φ := by
    intro l v hv
    by_cases hm : l ∈ x.toE.req.units ks
    · have hu : x.toE.req.units ks = [l] := units_eq_of_mem (hone x (hmem hj)) hm
      obtain ⟨e', v', he', hv'⟩ := hoc j x.toE l v hjE hu hv
      rw [hd] at he'
      cases he'
      have hvv := (hcj.1 j x.toE d l hjE hd hu).1 v' hv'
      rw [hv] at hvv
      cases hvv
      obtain ⟨-, w, hrf, hvw, hsrc⟩ := rf_transport hcons hcj.1 hcov hjE hd hu hv'
      rcases hsrc with hi | ⟨i, y, hy, hw, hwr⟩
      · exact hiw w d j x.toE l v hi hrf hd hjE hu hvw
      · obtain ⟨y', hy', rfl⟩ := of_toE_getElem hy
        obtain ⟨u, hmo, hro⟩ := hcons.1.1 w d hrf
        obtain ⟨xa, ya, hxa, hya, hleaf, hat, hnz⟩ := hulE.leaf i j w d u hw hd hmo.1 hro.1
        have h1 : xa.leaf ∈ y'.toE.req.units ks :=
          stepAccess_units hy hxa (hnc y' (hmem hy')) hat hnz
        have h2 : ya.leaf ∈ x.toE.req.units ks :=
          stepAccess_units hjE hya (hnc x (hmem hj)) (hleaf ▸ hat) (hleaf ▸ hnz)
        rw [hu] at h2
        have e2 : ya.leaf = l := List.mem_singleton.1 h2
        have h1' : l ∈ y'.toE.req.units ks := by rw [← e2, ← hleaf]; exact h1
        have hyu : y'.toE.req.units ks = [l] := units_eq_of_mem (hone y' (hmem hy')) h1'
        exact (hpast i y' w hy' hw (.single (.inr (.inr hrf)))).2 l v (hwr l hyu)
    · exact hnon x (hmem hj) l v hm (hat j x hj l v hv) hv
  have hsync : ∀ l v, x.req.syncAt x.obs.2 l = some v → Φ l v := by
    intro l v hv
    rcases hcj.2 j x l v hj hv with ⟨k, hk, hfv⟩ | ⟨-, e⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hk.2.1
      rw [hd] at hb
      cases hb
      obtain ⟨y, hy, hw⟩ := fixS_written hfv
      exact (hpast k y a hy ha (hb_causal hab)).2 l v hw
    · rw [← e]
      exact hi0 l (syncAt_some hv).1
  refine ⟨ObsRec.obsOK_of hatom hsync, ?_⟩
  have hwok : x.req.WritesOK Φ := hlwf j x hj fun i y hij hy hc => by
    refine ⟨?_, hread i y hy⟩
    rcases prior_covered hcor hoc hsc hone hy hj hij hc hd with ⟨a, ha, hpo⟩ | ⟨-, hns, hnu⟩
    · exact (hpast i y a hy ha (.single (.inl hpo))).1
    · refine ObsRec.obsOK_of (fun l v hv => ?_) fun l v hv => absurd hv (hns l v)
      by_cases hm : l ∈ y.toE.req.units ks
      · exact absurd hv (hnu l v hm)
      · exact hnon y (hmem hy) l v hm (hat i y hy l v hv) hv
  exact fun l v hv => written_phi hwok hatom l v hv

/-- **B1.8, P36; B1.4.7; Spec 1 §66.3**: validity of the values of a justified chain. On a chain
of successful steps of the instance under the type contracts `obsContracts`, with a consistent
graph of finite causal past, the correspondence of the reference, the justification of the
contents (`ContentJustified`), the coverage premises, steps with at most one unit and no
controller operation, valid observations of the unit-less leaves that are not `Synchronized`,
valid initial writes, valid declared initial contents of the `Synchronized` leaves and local
well-formedness: every observation component, `Atomic` or `Synchronized`, every content read in
the logical store and every content written by a step that has an event is valid for its
declared type. The statement is about the steps of the chain: it says nothing of an observation
supplied to a pending request. Fragment: every observation contract, hence the raw instance;
every deferred effect. -/
theorem validity_coverageO {K₀ : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState}
    {init : E → Bool} {st₀ : EState} {init0 : Nat → Nat} {steps : List (ObsRec ks K)}
    (hch : OChain L (obsContracts ks K₀) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hul : UnitLeaf ks L R₀ σ (olabels steps) G ρ)
    (hcj : ContentJustified ks st₀ steps G ρ init0)
    (hcov : StepCovered ks (steps.map ObsRec.toE) G ρ init)
    (hoc : ObsCovered ks (steps.map ObsRec.toE) G ρ) (hsc : SyncObsCovered steps ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOKO ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) (steps.map ObsRec.toE) G ρ init)
    (hi0 : ∀ l, SyncLeaf ks l → K₀.Valid (K₀.tyOf l) (init0 l))
    (hlwf : LocalWFO ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps) :
    ∀ j x d, steps[j]? = some x → ρ.ev j = some d →
      x.ObsOK (fun l v => K₀.Valid (K₀.tyOf l) v) ∧
      x.ReadOKO ks (fun l v => K₀.Valid (K₀.tyOf l) v) ∧
      x.toE.WrOK (fun l v => K₀.Valid (K₀.tyOf l) v) := by
  intro j x d hj hd
  have h := propagate_coreO hcons hfin hcor hul hcj hcov hoc hsc hone hnc hnon
    (fun i x hx l v hv => not_sync_of_atomic (obsAt_atomic (hch.step_at hx) hv)) hiw hi0 hlwf
    (fun i x hx => oread_contract_ok (hch.step_at hx)) d j x hj hd
  exact ⟨h.1, oread_contract_ok (hch.step_at hj), h.2⟩

/-- **B1.8, P36; B1.4.7**: under the hypotheses of `validity_coverageO`, every observation
component of every step of the chain is valid for its declared type. A step without an event
observes neither a `Synchronized` leaf (`SyncObsCovered`) nor an `Atomic` unit (`ObsCovered`). -/
theorem obs_valid_all {K₀ : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState}
    {init : E → Bool} {st₀ : EState} {init0 : Nat → Nat} {steps : List (ObsRec ks K)}
    (hch : OChain L (obsContracts ks K₀) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hul : UnitLeaf ks L R₀ σ (olabels steps) G ρ)
    (hcj : ContentJustified ks st₀ steps G ρ init0)
    (hcov : StepCovered ks (steps.map ObsRec.toE) G ρ init)
    (hoc : ObsCovered ks (steps.map ObsRec.toE) G ρ) (hsc : SyncObsCovered steps ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOKO ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) (steps.map ObsRec.toE) G ρ init)
    (hi0 : ∀ l, SyncLeaf ks l → K₀.Valid (K₀.tyOf l) (init0 l))
    (hlwf : LocalWFO ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps) :
    ∀ x ∈ steps, x.ObsOK (fun l v => K₀.Valid (K₀.tyOf l) v) := by
  intro x hx
  obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.1 hx
  have hj : steps[j]? = some steps[j] := List.getElem?_eq_getElem hjlt
  cases hev : ρ.ev j with
  | some d =>
    exact (validity_coverageO hch hcons hfin hcor hul hcj hcov hoc hsc hone hnc hnon hiw hi0 hlwf
      j _ d hj hev).1
  | none =>
    refine ObsRec.obsOK_of (fun l v hv => ?_) fun l v hv => ?_
    · by_cases hm : l ∈ steps[j].toE.req.units ks
      · have hu : steps[j].toE.req.units ks = [l] := units_eq_of_mem (hone _ hx) hm
        obtain ⟨e, v', he, -⟩ := hoc j steps[j].toE l v (toE_getElem hj) hu hv
        rw [hev] at he
        cases he
      · exact hnon _ hx l v hm (not_sync_of_atomic (obsAt_atomic (hch.step_at hj) hv)) hv
    · obtain ⟨e, he⟩ := hsc j _ l v hj hv
      rw [hev] at he
      cases he

/-- **B1.8, P36**: a justified chain of the raw instance is typed. On a chain of successful steps
of the raw instance, whose observation domain supposes nothing, under the hypotheses of
`validity_coverageO`, the observations are typed (`TypedObs`). -/
theorem typedObs_of_justified {K₀ : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState}
    {init : E → Bool} {st₀ : EState} {init0 : Nat → Nat} {steps : List (ObsRec ks (rawK K₀))}
    (hch : OChain L (obsContracts ks K₀) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hul : UnitLeaf ks L R₀ σ (olabels steps) G ρ)
    (hcj : ContentJustified ks st₀ steps G ρ init0)
    (hcov : StepCovered ks (steps.map ObsRec.toE) G ρ init)
    (hoc : ObsCovered ks (steps.map ObsRec.toE) G ρ) (hsc : SyncObsCovered steps ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOKO ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) (steps.map ObsRec.toE) G ρ init)
    (hi0 : ∀ l, SyncLeaf ks l → K₀.Valid (K₀.tyOf l) (init0 l))
    (hlwf : LocalWFO ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps) : TypedObs K₀ steps :=
  obs_valid_all hch hcons hfin hcor hul hcj hcov hoc hsc hone hnc hnon hiw hi0 hlwf

end Validity

end Ern.ControlFlow
