import Ern.ControlFlow.VCoherence
import Ern.ControlFlow.ObsStoreHolder

/-!
# The effects of content of the steps that the reference does not classify

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with the
clauses C27, C36, C43–C46 of Spec 2 and the `ok` effect of Spec 1 §63, §65 and §77. The design
text is not normative; the frozen specifications prevail.

* `ObsRec.vMode`, `ObsRec.EndsValidityV`, `ObsRec.LeavesV`, `ObsRec.BeginsValidityV`,
  `EReq.Realized`, `ObsRec.vClass`: the mode a step employs on a leaf, the two ways a leaf leaves
  the domain of the store, the beginning of a validity, the requests whose effect of content the
  reference classifies as no access, and the class of an effect.
* `transfer_fixesV`, `transfer_readsVO`, `transfer_invalidatesV`, `transfer_reads_invalidates`,
  `transfer_content`: the effects of an `ok` transfer on the leaves of the store.
* `accFix_store`, `accFix_writeShared`: a concurrent `store` and an inherited `writeShared` that
  write a leaf that is not `Atomic` have a classified access that writes it.
* `transfer_cap`, `store_cap`, `endUse_cap`, `issue_cap`: on an `EncapsulatedTrace`, the
  capability of the context of the step on the leaves of the source and of the destination of a
  transfer, on the target of the storage of an authority and on the leaves of a place whose use
  ends, is `Modify`.
* `EffectHandoff`: the ordered handoff at a leaf and a mode, for the pairs in conflict one
  member of which has no classified access.
* `effect_marker`, `effect_pair_hb`, `transfer_early_hb`, `transfer_late_hb`: the loss marker
  of such a pair and the order of its events.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## Modes and classes of the effects (B1.4.1.4; C27, C36, C43) -/

/-- The mode a step employs on a leaf of the store (B1.4.1.4; C43): `Modify` when it fixes or
invalidates it, `Observe` when it only reads its content. -/
def ObsRec.vMode (ks : KShared) (x : ObsRec ks K) (l : Nat) : Mode :=
  if x.FixesV ks l ∨ x.InvalidatesV ks l then .modify else .observe

/-- A step that fixes or invalidates a leaf employs `Modify` on it. -/
theorem vMode_modify {x : ObsRec ks K} {l : Nat} (h : x.FixesV ks l ∨ x.InvalidatesV ks l) :
    x.vMode ks l = .modify := by
  unfold ObsRec.vMode
  split
  · rfl
  · contradiction

/-- The step ends the validity of the storage of the leaf `l` (C27): the leaf is in the domain
of the store before it and its place is not usable after it. -/
def ObsRec.EndsValidityV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.pre.1.1 l ∧ ¬ x.post.1.1.flat.Usable l

/-- The leaf `l` leaves the domain of the store by the step and its place stays usable (C27;
Spec 1 §63, §69): it is `Moved` or not initialized, and no validity ends. -/
def ObsRec.LeavesV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  x.InvalidatesV ks l ∧ x.post.1.1.flat.Usable l

/-- The step begins the validity of the storage of the leaf `l` with a content (C27): the leaf
is in the domain of the store after it and its place is not usable before it. -/
def ObsRec.BeginsValidityV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.post.1.1 l ∧ ¬ x.pre.1.1.flat.Usable l

/-- The step has an effect of content on the leaf `l` (B1.4.1.4): it fixes it, reads it or
invalidates it. -/
def ObsRec.Touches (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l

instance (x : ObsRec ks K) (l : Nat) : Decidable (x.EndsValidityV ks l) := by
  unfold ObsRec.EndsValidityV; infer_instance

instance (x : ObsRec ks K) (l : Nat) : Decidable (x.BeginsValidityV ks l) := by
  unfold ObsRec.BeginsValidityV; infer_instance

instance (x : ObsRec ks K) (l : Nat) : Decidable (x.LeavesV ks l) := by
  unfold ObsRec.LeavesV; infer_instance

/-- An invalidation ends the validity of the storage of the leaf, or takes the leaf out of the
domain with no end of validity (C27). -/
theorem invalidatesV_iff {x : ObsRec ks K} {l : Nat} :
    x.InvalidatesV ks l ↔ x.EndsValidityV ks l ∨ x.LeavesV ks l := by
  constructor
  · intro h
    by_cases hu : x.post.1.1.flat.Usable l
    · exact .inr ⟨h, hu⟩
    · exact .inl ⟨h.1, hu⟩
  · rintro (h | h)
    · exact ⟨h.1, fun hd => h.2 hd.2.1⟩
    · exact h.1

/-- The requests whose effect of content is that of the realization of an operation that the
reference classifies as no access (C36–C39, C48; `classify_unclassified`): the transfer, the
storage of an authority, `issue` and the by-value context creation. -/
def EReq.Realized : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | .kernel (.store _ _) _ => true
  | .issue .. => true
  | .spawnVal .. => true
  | _ => false

/-- The transfers (Spec 1 §63). -/
def EReq.IsTransfer : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | _ => false

/-- A request of `EReq.IsTransfer` is a transfer. -/
theorem isTransfer_iff {r : EReq} (h : r.IsTransfer = true) :
    ∃ src dst, ∃ w : KWritten (.transfer src dst), r = .kernel (.transfer src dst) w := by
  cases r with
  | kernel op w => cases op <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  | _ => cases h

/-- The classes of an effect of content (B1.4.1.4; C27, C36): carried by a classified access;
effect of the realization of an operation that has no classified access; beginning or end of the
validity of the storage; purely logical. -/
inductive VClass where
  | classified
  | realized
  | validity
  | logical
deriving DecidableEq, Repr

/-- The class of the effect of a step on a leaf (B1.4.1.4; C27, C36). -/
def ObsRec.vClass (ks : KShared) (x : ObsRec ks K) (l : Nat) : VClass :=
  if x.EndsValidityV ks l ∨ x.BeginsValidityV ks l then .validity
  else if x.req.Realized then .realized
  else if x.InvalidatesV ks l then .logical
  else .classified

/-- Step `i` has no classified access to the leaf `l` (C36, C38, C39). -/
def NoAccessOn (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) (σ : Nat → RefState)
    (lbls : List Label) (i l : Nat) : Prop :=
  ∀ ax, StepAccess ks L Rc σ lbls i ax → ax.leaf ≠ l

/-- **C36–C39, C48**: the label of a request of `EReq.Realized` has no classified access. -/
theorem classify_realized (Rc : CtlOrders) (st : RefState) {r : EReq} (c : Nat)
    (o : EObs ks K r) (h : r.Realized = true) :
    classify ks L Rc st (eLabel r c o) = some [] := by
  cases r with
  | kernel op w => cases op <;> first | rfl | cases h
  | issue a region dst => rfl
  | spawnVal ps ls vs => rfl
  | _ => cases h

/-- A step of a request of `EReq.Realized` has no classified access. -/
theorem noAccess_realized {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {x : ObsRec ks K} (hx : steps[i]? = some x) (h : x.req.Realized = true)
    (l : Nat) : NoAccessOn ks L Rc σ (olabels steps) i l := fun ax hax _ =>
  no_access_of_nil (fun hi => by
    obtain ⟨_, e, -⟩ := olabels_getElem hx
    rw [e]
    exact classify_realized Rc (σ i) x.ctx x.obs.1 h) ax hax

/-- The context of a step of the list of labels of the steps. -/
theorem ctxAt_olabels {steps : List (ObsRec ks K)} {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) : ctxAt (olabels steps) i = x.ctx := by
  obtain ⟨hi, -, e⟩ := olabels_getElem hx
  rw [ctxAt_eq hi, e]

/-! ## The effects of a transfer (Spec 1 §63 `ok` effect; C27) -/

section Transfer

variable {x : ObsRec ks K} {src dst l : Nat} {w : KWritten (.transfer src dst)}

/-- The precondition and the effect of the step of a transfer. -/
theorem transfer_step (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) :
    TransferPreC ks.toK x.pre.1.1 x.ctx src dst ∧
      x.post.1.1 = transferEffC x.pre.1.1 x.ctx src dst := by
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  have hk : opStepC ks.toK (.transfer src dst) c pre.1.1 (.ok post.1.1) := lstep_kernel hs.2.1
  have hk' : Guarded (TransferPreC ks.toK pre.1.1 c src dst) (transferEffC pre.1.1 c src dst)
      (.ok post.1.1) := hk
  exact Guarded.ok_iff.1 hk'

/-- A place usable before an `ok` transfer is usable after it (Spec 1 §63.14). -/
theorem transfer_usable_after {s : SC} {c : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) {q : Nat} (h : s.flat.Usable q) :
    (transferEffC s c src dst).flat.Usable q := by
  have hcl : s.Live c := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (s.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  exact (PreservationAux.set_usable (t := transferEff (s.view c) src dst)
    fun _ => SC.mem_view_F hcl).2
      (transfer_usable_fwd hwv hp.dstUsableAfter ((view_usable_iff hcl).2 h))

/-- A leaf of the source of an `ok` transfer is not in the domain after it: it is `Moved`
(Spec 1 §63 `ok` effect). -/
theorem transfer_source_out {s : SC} {c : Nat} (hp : TransferPreC ks.toK s c src dst)
    (hl : l ∈ footprint s.P src) : ¬ VDomO ks (transferEffC s c src dst) l := by
  intro hd
  have hI : (if l ∈ footprint s.P dst then InitSt.init
      else if l ∈ footprint s.P src then .moved else s.I l) = .init := hd.2.2.1
  simp only [transfer_disjoint hp hl, hl, ↓reduceIte] at hI
  cases hI

/-- **A transfer fixes leaves of its destination only** (Spec 1 §63 `ok` effect; B1.4.1.4). On
a well-formed state (C20). -/
theorem transfer_fixesV (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (hf : x.FixesV ks l) : l ∈ footprint x.pre.1.1.P dst := by
  obtain ⟨hp, e⟩ := transfer_step hs hr
  have hcl : x.pre.1.1.Live x.ctx := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (x.pre.1.1.view x.ctx) := SC.wf3_view hwf.1 hwf.2 hcl
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  rcases hf.2 with h | h | h | ⟨hpost, hpre⟩
  · exact absurd rfl h
  · cases hfd : (footprint pre.1.1.P src).find? fun l' =>
        decide (corr pre.1.1.P src dst l' = some l) with
    | none => exact absurd hfd h
    | some l₀ =>
      exact (SyncInitAux.corr_leaf' hwv hp.dstUsable.lt hp.sameShape
        (List.mem_of_find?_eq_some hfd) (of_decide_eq_true (List.find?_some
          (p := fun l' => decide (corr pre.1.1.P src dst l' = some l)) hfd))).1
  · exact absurd rfl h
  · exact Decidable.byContradiction fun hnd =>
      hpre (transfer_vdomO_back hwf hp (e ▸ hpost) hnd)

/-- **A transfer reads leaves of its source only** (Spec 1 §63 `ok` effect; B1.4.1.4). -/
theorem transfer_readsVO (hr : x.req = .kernel (.transfer src dst) w) (h : x.ReadsVO ks l) :
    l ∈ footprint x.pre.1.1.P src := by
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  rcases h.2 with ⟨a, ls, w', e, -⟩ | ⟨l', hl'⟩
  · cases e
  · exact List.mem_of_find?_eq_some hl'

/-- **A transfer invalidates leaves of its source only, and ends no validity** (Spec 1 §63 `ok`
effect, §63.14; C27): the leaf it takes out of the domain is a leaf of the source, whose place
stays usable. On a well-formed state (C20). -/
theorem transfer_invalidatesV (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (hi : x.InvalidatesV ks l) :
    l ∈ footprint x.pre.1.1.P src ∧ x.LeavesV ks l ∧ ¬ x.EndsValidityV ks l := by
  obtain ⟨hp, e⟩ := transfer_step hs hr
  have hu : x.post.1.1.flat.Usable l := by
    rw [e]; exact transfer_usable_after hwf hp hi.1.2.1
  refine ⟨Decidable.byContradiction fun hns => hi.2 ?_, ⟨hi, hu⟩, fun h => h.2 hu⟩
  have hnd : l ∉ footprint x.pre.1.1.P dst := fun hm => hp.dstNotInit l hm hi.1.2.2.1
  rw [e]
  refine ⟨(SyncPreserveAux.transfer_isLeaf (x.pre.1.1.view x.ctx) src dst l).2 hi.1.1,
    e ▸ hu, ?_, hi.1.2.2.2⟩
  show (if l ∈ footprint x.pre.1.1.P dst then InitSt.init
    else if l ∈ footprint x.pre.1.1.P src then .moved else x.pre.1.1.I l) = .init
  simp only [hnd, hns, ↓reduceIte]
  exact hi.1.2.2.1

/-- **A transfer invalidates the leaves it reads** (Spec 1 §63 `ok` effect): a leaf of the
source that is in the domain leaves it. -/
theorem transfer_reads_invalidates (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (h : x.ReadsVO ks l) : x.InvalidatesV ks l := by
  obtain ⟨hp, e⟩ := transfer_step hs hr
  exact ⟨h.1, e ▸ transfer_source_out hp (transfer_readsVO hr h)⟩

/-- Every effect of a transfer on a leaf of the store employs `Modify` (B1.4.1.4; C43). -/
theorem transfer_vMode (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w)
    (h : x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l) : x.vMode ks l = .modify := by
  have : x.FixesV ks l ∨ x.InvalidatesV ks l := by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (transfer_reads_invalidates hs hr h)
    · exact .inr h
  exact vMode_modify this

/-- Every leaf on which a transfer has an effect is a leaf of its source or of its destination
(Spec 1 §63 `ok` effect). On a well-formed state (C20). -/
theorem transfer_effect_leaf (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (h : x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l) :
    l ∈ footprint x.pre.1.1.P src ∨ l ∈ footprint x.pre.1.1.P dst := by
  rcases h with h | h | h
  · exact .inr (transfer_fixesV hs hr hwf h)
  · exact .inl (transfer_readsVO hr h)
  · exact .inl (transfer_invalidatesV hs hr hwf h).1

end Transfer

/-- **The content a transfer fixes is the content of the source before the step** (Spec 1 §63
`ok` effect; B1.4.5), under the deferred effect `obsD`: a leaf that is in the domain of the
store after the transfer and that has the source `l₀` has the content `l₀` had before the step.
On a well-formed state (C20). -/
theorem transfer_content {rep : Nat → Nat} {x : ObsRec ks K} {src dst l l₀ : Nat}
    {w : KWritten (.transfer src dst)}
    (hs : ObsStep ks L K T (obsD ks rep) x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (hx : xferSource x.req x.pre.1 x.post.1 l = some l₀) (hpo : VDomO ks x.post.1.1 l) :
    x.post.2 l = x.pre.2 l₀ := by
  obtain ⟨hp, e⟩ := transfer_step hs hr
  have hcl : x.pre.1.1.Live x.ctx := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (x.pre.1.1.view x.ctx) := SC.wf3_view hwf.1 hwf.2 hcl
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  have hf : ((footprint pre.1.1.P src).find? fun l' =>
      decide (corr pre.1.1.P src dst l' = some l)) = some l₀ := hx
  have hm : l ∈ footprint pre.1.1.P dst :=
    (SyncInitAux.corr_leaf' hwv hp.dstUsable.lt hp.sameShape (List.mem_of_find?_eq_some hf)
      (of_decide_eq_true (List.find?_some
        (p := fun l' => decide (corr pre.1.1.P src dst l' = some l)) hf))).1
  have hnd : ¬ VDomO ks pre.1.1 l := fun hd' => hp.dstNotInit l hm hd'.2.2.1
  have ev : post.2 l = obsD ks rep (.kernel (.transfer src dst) w) c pre.1 post.1 pre.2 l := by
    rw [hs.2.2]; rfl
  have hsi : storedIn (.kernel (.transfer src dst) w) pre.1 l = none := rfl
  rw [ev]
  simp only [obsD, hpo, ↓reduceIte, hsi, hnd, hx, Option.bind_some]

/-! ## The shared writes (C36; Spec 1 §68) -/

/-- **C36, C39; Spec 1 §68**: a concurrent `store` of a region that holds the leaf `l`, which is
not `Atomic`, has a classified access that writes `l` and is not atomic, in mode `Observe`. -/
theorem accFix_store {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w : Nat → Nat} (hy : steps[i]? = some y) (hr : y.req = .store a ls ord w) (hl : l ∈ ls)
    (hna : ¬ AtomicLeaf ks l) : AccFix ks L Rc σ (olabels steps) i l := by
  obtain ⟨hi, e, -⟩ := olabels_getElem hy
  obtain ⟨c, r, o, pre, post⟩ := y
  subst hr
  refine ⟨⟨l, .write, none, .observe⟩, ⟨hi, _, by rw [e]; rfl, ?_⟩, rfl, trivial, rfl⟩
  exact List.mem_map.2 ⟨l, hl, by simp only [hna, ↓reduceIte]⟩

/-- **C36, C51 item 2(e); Spec 1 §68**: an inherited `writeShared` of a region that holds the
leaf `l`, which is not `Atomic`, and that satisfies the discipline acceptance of a store
without annotation, has a classified access that writes `l` and is not atomic. Without that
acceptance the reference gives the step no classification. -/
theorem accFix_writeShared {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {w : KWritten (.writeShared a ls)}
    (hy : steps[i]? = some y) (hr : y.req = .kernel (.writeShared a ls) w) (hl : l ∈ ls)
    (hna : ¬ AtomicLeaf ks l) (hok : WriteDisciplineOK ks ls none .store) :
    AccFix ks L Rc σ (olabels steps) i l := by
  obtain ⟨hi, e, -⟩ := olabels_getElem hy
  obtain ⟨c, r, o, pre, post⟩ := y
  subst hr
  refine ⟨⟨l, .write, none, .observe⟩,
    ⟨hi, sharedWrites ks ls none .store, ?_, ?_⟩, rfl, trivial, rfl⟩
  · rw [e]
    show (if WriteDisciplineOK ks ls none .store then some (sharedWrites ks ls none .store)
      else none) = _
    simp only [hok, ↓reduceIte]
  · exact List.mem_map.2 ⟨l, hl, by simp only [hna, ↓reduceIte]⟩

/-! ## The capability of the context of an unclassified step (C22.6, C43; Spec 1 §63, §65) -/

/-- A guard-free right over a place gives the capability on each of its leaves (C22.6, C43). -/
theorem cap_of_hasRightFree {st : SC × SyncReg} {c q l : Nat} {m : Mode} (hF : FramesC st.1)
    (h : HasRightFree st c m q) (hl : l ∈ footprint st.1.P q) :
    Allows (cap st.1 st.2 c l) m := by
  obtain ⟨a, -, hx, hall⟩ := h
  exact cap_covers_of hF hx (hall l hl)

section Cap

variable {pm : ProviderMeta} {statics : Statics} {st₀ : EState} {steps : List (ObsRec ks K)}

/-- The rights that an `EncapsulatedTrace` reads at the step of rank `i` (C22.6), in the state
before the step, with the frame condition of that state (C20). -/
theorem encap_rights (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) :
    RightsReadFree ks L x.pre.1 (eLabel x.req x.ctx x.obs.1) ∧ KInvCA x.pre.1.1 ∧
      KInvCA x.post.1.1 := by
  obtain ⟨hi, e, -⟩ := olabels_getElem hx
  obtain ⟨hpre, hpost⟩ := ochain_named hch i x hx
  have h0' : oNamed st₀ steps 0 = (SC.ofS3 (S3.init statics), [], []) :=
    (oNamed_zero hch).trans h0
  have hr := (hrun i hi).1.2.2
  rw [e, hpre] at hr
  have hk := run_inv hdd hst h0' hrun (Nat.le_of_lt hi)
  have hk' := run_inv hdd hst h0' hrun (Nat.succ_le_of_lt hi)
  rw [hpre] at hk
  rw [hpost] at hk'
  exact ⟨hr, hk, hk'⟩

/-- **The capability of the context of a transfer on the leaves of its source and of its
destination is `Modify`** (Spec 1 §63.4; C22.6, C43), on an `EncapsulatedTrace` from the
initial state of Spec 1 §47. The rights are those the restriction C22.6 reads guard-free; the
precondition of Spec 1 §63 alone gives a right that may be grounded in a guarded authority,
which `cap` does not attribute. -/
theorem transfer_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {src dst l : Nat} {w : KWritten (.transfer src dst)}
    (hr : x.req = .kernel (.transfer src dst) w)
    (hl : l ∈ footprint x.pre.1.1.P src ∨ l ∈ footprint x.pre.1.1.P dst) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify := by
  obtain ⟨hrr, hk, -⟩ := encap_rights hdd hst h0 hch hrun hx
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  have hrr' : HasRightFree (pre.1.1, pre.1.2.1) c .modify src ∧
      HasRightFree (pre.1.1, pre.1.2.1) c .modify dst ∧ OutsideFree (pre.1.1, pre.1.2.1) c src :=
    hrr
  rcases hl with hl | hl
  · exact allows_modify (cap_of_hasRightFree hk.1.1.1 hrr'.1 hl)
  · exact allows_modify (cap_of_hasRightFree hk.1.1.1 hrr'.2.1 hl)

/-- **The capability of the context of the storage of an authority on its target is `Modify`,
before and after the step** (Spec 1 §65.3; C22.6, C43), on an `EncapsulatedTrace` from the
initial state of Spec 1 §47. -/
theorem store_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {a p l : Nat} {w : KWritten (.store a p)}
    (hr : x.req = .kernel (.store a p) w) (hl : l ∈ footprint x.pre.1.1.P p) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify := by
  obtain ⟨hrr, hk, -⟩ := encap_rights hdd hst h0 hch hrun hx
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  have hrr' : HasRightFree (pre.1.1, pre.1.2.1) c .modify p ∧
      HasRightFree (storeEffC pre.1.1 c a p, pre.1.2.1) c .modify p := hrr
  exact allows_modify (cap_of_hasRightFree hk.1.1.1 hrr'.1 hl)

/-- **The capability of the context of the end of use of a place on its leaves is `Modify`**
(Spec 1 §69; C22.6, C43), on an `EncapsulatedTrace` from the initial state of Spec 1 §47. -/
theorem endUse_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {p l : Nat} {w : KWritten (.endUse p)}
    (hr : x.req = .kernel (.endUse p) w) (hl : l ∈ footprint x.pre.1.1.P p) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify := by
  obtain ⟨hrr, hk, -⟩ := encap_rights hdd hst h0 hch hrun hx
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  have hrr' : HasRightFree (pre.1.1, pre.1.2.1) c .modify p ∧
      EndAccessFree (pre.1.1, pre.1.2.1) c p := hrr
  exact allows_modify (cap_of_hasRightFree hk.1.1.1 hrr'.1 hl)

/-- **The capability of the context of `issue` on its destination is `Modify`** (Spec 1 §77;
C22.6, C43), on an `EncapsulatedTrace` from the initial state of Spec 1 §47. -/
theorem issue_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {a dst l : Nat} {region : List Nat}
    (hr : x.req = .issue a region dst) (hl : l ∈ footprint x.pre.1.1.P dst) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify := by
  obtain ⟨hrr, hk, -⟩ := encap_rights hdd hst h0 hch hrun hx
  obtain ⟨c, r, o, pre, post⟩ := x
  subst hr
  have hrr' : OptP (pre.1.2.2[a]?) (fun E => MetaRightFree (pre.1.1, pre.1.2.1) c E ∧
      HasRightFree (pre.1.1, pre.1.2.1) c .modify dst ∧
      ExerFree pre.1.1 pre.1.2.1 c E.internal .modify ∧
      HasRightFree (issueMid pre.1.1 c E region, pre.1.2.1) c .modify dst ∧
      HasRightFree (storeEffC (issueMid pre.1.1 c E region) c pre.1.1.A.length dst, pre.1.2.1) c
        .modify dst) False := hrr
  cases hE : pre.1.2.2[a]? with
  | none => rw [hE] at hrr'; exact False.elim hrr'
  | some E =>
    rw [hE] at hrr'
    exact allows_modify (cap_of_hasRightFree hk.1.1.1 hrr'.2.1 hl)

end Cap

/-! ## The ordered handoff at a leaf and a mode (C43, C45, C46; B1.4.1.4) -/

/-- The ordered handoff of the steps `i` and `j` at the leaf `l` and the mode `m` (C45, C46), on
the model of `PairHandoff` and with no access: for the events `a` of step `i` and `d` of step
`j`, there is a first step `r`, `i ≤ r < j`, at the end of which the capability on `l` of the
context of step `i` is compatible with `m` under the `Modify` criterion of C43; step `r` has an
event `b`; and `hb(b, d)`. The existence of the marker is part of the obligation (C46). -/
def EffHandoff {E U V S : Type} (σ : Nat → RefState) (lbls : List Label)
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (i j l : Nat) (m : Mode) : Prop :=
  ∀ a d, ρ.ev i = some a → ρ.ev j = some d →
    ∃ r, r < j ∧ FirstCompatible IncompatModify σ i (ctxAt lbls i) l m r ∧
      ∃ b, ρ.ev r = some b ∧ G.HB b d

/-- Named premise `EffectHandoff` (C43, C45, C46; B1.4.1.4), of the form of `HandoffOrdered`
(C51 item 2(f)), which it neither modifies nor replaces for the pairs of classified accesses:
every pair `i < j` of steps of distinct contexts in conflict on a leaf `l`, one member of which
has no classified access to `l`, and such that the capability on `l` of the context of `i` in
the state of `i` is incompatible with the mode `j` employs, has its handoff ordered. The premise
bears on the loss marker, not on the two steps: the marker is the step `i` only when `i` itself
makes the capability compatible. -/
def EffectHandoff {E U V S : Type} (ks : KShared) (L : MutexLayout) (Rc : CtlOrders)
    (σ : Nat → RefState) (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S)
    (ρ : StepEvents E) : Prop :=
  ∀ i j x y l, i < j → steps[i]? = some x → steps[j]? = some y → x.ctx ≠ y.ctx →
    VConflictAt ks x y l →
    (NoAccessOn ks L Rc σ (olabels steps) i l ∨ NoAccessOn ks L Rc σ (olabels steps) j l) →
    IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l) →
    EffHandoff σ (olabels steps) G ρ i j l (y.vMode ks l)

/-- **The incompatibility of a pair in conflict** (C43; B1.4.1.4): when the capability of the
context of the early step covers the mode it employs, it is incompatible, under the `Modify`
criterion, with the mode the late step employs. Only the capability of the early member is
used. -/
theorem vconflict_incompat {x y : ObsRec ks K} {l : Nat} {v : Option Mode}
    (hc : VConflictAt ks x y l) (hx : Allows v (x.vMode ks l)) :
    IncompatModify v (y.vMode ks l) := by
  cases v with
  | none => exact hx
  | some v =>
    show v = .modify ∨ y.vMode ks l = .modify
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩
    · rw [vMode_modify h] at hx
      exact .inl (Option.some.inj (allows_modify hx))
    · exact .inr (vMode_modify h)

/-- A present capability is incompatible with `Modify` (C43). -/
theorem incompat_of_present {v : Option Mode} {m : Mode} (hv : v ≠ none) (hm : m = .modify) :
    IncompatModify v m := by
  cases v with
  | none => exact absurd rfl hv
  | some v => exact .inr hm

section Pair

variable {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics}
  {σ : Nat → RefState} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)}

/-- **The loss marker of a pair in conflict** (C45, L2; C46): on an `EncapsulatedTrace` from the
initial state of Spec 1 §47, for steps `i < j` of distinct contexts, when the capability of the
context of `j` covers the mode `j` employs on `l` and the capability of the context of `i` is
incompatible with it, there is a first step at the end of which the latter is compatible; it is
unique, it is at or after `i` and before `j`, and it is a step of the context of `i`. It is
`loss_marker_modify`. -/
theorem effect_marker (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hrun : EncapRun pm ks L σ (olabels steps)) {i j l : Nat} {x y : ObsRec ks K} (hij : i < j)
    (hy : steps[j]? = some y) (hctx : x.ctx ≠ y.ctx)
    (hm : Allows (cap (σ j).1 (σ j).2.1 y.ctx l) (y.vMode ks l))
    (hi : IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l)) :
    ∃ r, FirstCompatible IncompatModify σ i x.ctx l (y.vMode ks l) r ∧
      (∀ r', FirstCompatible IncompatModify σ i x.ctx l (y.vMode ks l) r' → r' = r) ∧ r < j ∧
      ∃ hr : r < (olabels steps).length, (olabels steps)[r].requester = x.ctx := by
  obtain ⟨hj, -, -⟩ := olabels_getElem hy
  exact loss_marker_modify hdd hst h0 hrun hij (Nat.le_of_lt hj) (fun e => hctx e.symm) hm hi

/-- **The order of a pair one member of which has no classified access** (C44–C46; B1.4.1.4).
On an `EncapsulatedTrace` from the initial state of Spec 1 §47, under the correspondence and
the premise `EffectHandoff`: two steps `i < j` of distinct contexts in conflict on a leaf, one
of which has no classified access to it, and such that the capability of the context of `i` is
incompatible with the mode `j` employs, have their events ordered by `hb`. The marker of the
premise is a step of the context of `i` by `local_loss`, and `hb_of_marker` composes. Neither
the reflexivity of `po` nor that of `hb` is used. -/
theorem effect_pair_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ) (hrun : EncapRun pm ks L σ (olabels steps))
    (heh : EffectHandoff ks L Rc σ steps G ρ) {i j l : Nat} {x y : ObsRec ks K} (hij : i < j)
    (hx : steps[i]? = some x) (hy : steps[j]? = some y) (hctx : x.ctx ≠ y.ctx)
    (hc : VConflictAt ks x y l)
    (hna : NoAccessOn ks L Rc σ (olabels steps) i l ∨ NoAccessOn ks L Rc σ (olabels steps) j l)
    (hinc : IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l)) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d := by
  obtain ⟨r, hrj, hfc, b, hb, hbd⟩ := heh i j x y l hij hx hy hctx hc hna hinc a d ha hd
  obtain ⟨hj, -, -⟩ := olabels_getElem hy
  have hrl : r < (olabels steps).length := Nat.lt_trans hrj hj
  obtain ⟨pre, hpre⟩ := encapRun_reach hrun r (Nat.le_of_lt hrl)
  rw [h0] at hpre
  obtain ⟨he, hs⟩ := hrun r hrl
  have hreq : (olabels steps)[r].requester = ctxAt (olabels steps) i :=
    local_loss hdd hst hpre he hs _ l
      (rank_drop_modify (hfc.2.2 r hfc.1 (Nat.le_refl _)) hfc.2.1)
  exact hb_of_marker hcor hfc.1 hrj hj ⟨hrl, hreq⟩ ha hb hbd

end Pair

section Positions

variable {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics}
  {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {st₀ : EState}
  {steps : List (ObsRec ks K)}

/-- **The early member is a transfer** (C44–C46; Spec 1 §63; B1.4.1.4): a transfer and a later
step of another context in conflict with it on a leaf have their events ordered by `hb`,
whatever the later step: a classified access, a transfer or an invalidation. -/
theorem transfer_early_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps))
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) {i j l : Nat}
    {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x) (hy : steps[j]? = some y)
    (hctx : x.ctx ≠ y.ctx) (hc : VConflictAt ks x y l) {src dst : Nat}
    {w : KWritten (.transfer src dst)} (hr : x.req = .kernel (.transfer src dst) w) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d := by
  have h0' : oNamed st₀ steps 0 = (SC.ofS3 (S3.init statics), [], []) :=
    (oNamed_zero hch).trans h0
  have hs := hch.step_at hx
  obtain ⟨-, hk, -⟩ := encap_rights hdd hst h0 hch hrun hx
  have heff : x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l := by
    rcases hc with ⟨h | h, -⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr (.inr h)
    · rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  have hcap := transfer_cap hdd hst h0 hch hrun hx hr (transfer_effect_leaf hs hr hk.1.1 heff)
  refine effect_pair_hb hdd hst h0' hcor hrun heh hij hx hy hctx hc
    (.inl (noAccess_realized hx (by rw [hr]; rfl) l)) ?_ ha hd
  rw [(ochain_named hch i x hx).1, hcap]
  exact .inl rfl

/-- **The late member is a transfer** (C44–C46; Spec 1 §63; B1.4.1.4): a step with a classified
access to a leaf and a later transfer of another context in conflict with it on that leaf have
their events ordered by `hb`. The transfer employs `Modify`, and the capability of the context
of the early step is present: it covers the access (`cap_of_access`), in whatever mode. -/
theorem transfer_late_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps))
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) {i j l : Nat}
    {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x) (hy : steps[j]? = some y)
    (hctx : x.ctx ≠ y.ctx) (hc : VConflictAt ks x y l) {src dst : Nat}
    {w : KWritten (.transfer src dst)} (hr : y.req = .kernel (.transfer src dst) w)
    {ax : LeafAccess} (hax : StepAccess ks L Rc (oNamed st₀ steps) (olabels steps) i ax)
    (hl : ax.leaf = l) {a d : E} (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d := by
  have h0' : oNamed st₀ steps 0 = (SC.ofS3 (S3.init statics), [], []) :=
    (oNamed_zero hch).trans h0
  have hs := hch.step_at hy
  have heff : y.FixesV ks l ∨ y.ReadsVO ks l ∨ y.InvalidatesV ks l := by
    rcases hc with ⟨-, h | h | h⟩ | ⟨h | h, -⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inr h)
  have hcap := cap_of_access hdd hst h0' hrun hax
  rw [hl, ctxAt_olabels hx] at hcap
  exact effect_pair_hb hdd hst h0' hcor hrun heh hij hx hy hctx hc
    (.inr (noAccess_realized hy (by rw [hr]; rfl) l))
    (incompat_of_present (allows_present hcap) (transfer_vMode hs hr heff)) ha hd

end Positions

end Ern.ControlFlow
