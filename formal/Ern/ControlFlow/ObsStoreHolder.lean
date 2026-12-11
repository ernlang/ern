import Ern.ControlFlow.ObsStoreRepr
import Ern.ControlFlow.ObsStoreFresh
import Ern.ControlFlow.Boot

/-!
# The leaves that hold a stored authority are initialized

Exploratory formalization of the design text of the evaluation model, section B1.4.3 (P09), with
the `ok` effects of Spec 1 §63, §65, §69, §71, §72 and §77. The design text is not normative; the
frozen specifications prevail.

* `HolderInit`: the place that holds an active derived authority is a leaf of the place
  structure, and this leaf is `Init`. The clause on the leaf is part of the invariant: the proof
  of the transfer needs it, since Spec 1 §63.3 speaks of the leaves of the source and of the
  destination only.
* `boot_holderInit`: it holds in the initial state of Spec 1 §47.
* `lstep_holderInit`, `fresh_holderInit`, `transfer_holderInit`: it is preserved by the steps of
  every family of the machine but the by-value context creation, which is not treated.
* `transfer_corr_inj`, `transfer_disjoint`: the correspondence of an `ok` transfer is injective
  on the leaves of the source, and no leaf is both a leaf of the source and of the destination.
* `transfer_storedBy`, `transfer_storedBy_fwd`, `transfer_storedUnique`: the stored authorities
  after an `ok` transfer, and the uniqueness of the stored authority of a leaf.
* `step_storedRepr_transfer`, `transfer_stored_follows`, `stored_follows_source`: the passive
  representation is preserved by an `ok` transfer, and a stored authority follows its leaf.
* `StoredInv`, `step_storedInv`, `ochain_storedInv`: the domain invariant, the passive
  representation, the uniqueness and `HolderInit` are preserved along a chain of steps.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-- `HolderInit` (B1.4.3, P09; Spec 1 §65.2, §65 `ok` effect, §77.2): the place that holds an
active derived authority is a leaf of the place structure, and this leaf is `Init`. Usability is
not part of it. -/
def HolderInit (s : SC) : Prop :=
  ∀ l a, StoredBy s l a → (l < s.P.length ∧ isLeaf s.P l) ∧ s.I l = .init

/-- Spec 1 §47: the initial state has no derived authority, hence `HolderInit` holds in it. -/
theorem boot_holderInit (statics : Statics) : HolderInit (bootSC statics) := by
  intro l a hs
  obtain ⟨y, hy, -, ho, -⟩ := storedBy_iff.1 hs
  exact absurd (boot_no_derived statics hy) ho

/-! ## The correspondence of a transfer (Spec 1 §63.2, §63.3) -/

/-- **Spec 1 §63.2**: the correspondence of a transfer whose precondition holds is injective on
the leaves of the source. The proof is that of the reference on the parts of the source, on a
well-formed state (C20). -/
theorem transfer_corr_inj {s : SC} {c src dst : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) {l₁ l₂ l' : Nat} (h₁ : l₁ ∈ footprint s.P src)
    (h₂ : l₂ ∈ footprint s.P src) (e₁ : corr s.P src dst l₁ = some l')
    (e₂ : corr s.P src dst l₂ = some l') : l₁ = l₂ :=
  have hcl : s.Live c := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (s.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  SyncInitAux.corr_inj hwv hp.dstUsable.lt (l₁ + l₂ + 1) l₁ l₂ (by omega) (by omega) e₁ e₂
    (mem_footprint.1 h₁).2.2 (mem_footprint.1 h₂).2.2

/-- **Spec 1 §63.3**: no leaf is both a leaf of the source and a leaf of the destination of a
transfer whose precondition holds: the leaves of the source are `Init`, those of the destination
are not. No well-formedness is needed. -/
theorem transfer_disjoint {s : SC} {c src dst l : Nat} (hp : TransferPreC ks.toK s c src dst)
    (h₁ : l ∈ footprint s.P src) : l ∉ footprint s.P dst :=
  fun h₂ => hp.dstNotInit l h₂ (hp.srcInit l h₁)

/-! ## The families that `domFam` treats (Spec 1 §60–§62, §64–§70, §73–§78; C7, C13–C18) -/

section Families

variable {c : Nat} {s s' : SC}

/-- The target of an `ok` controlled storage is a leaf, and it is `Init` after the step (Spec 1
§65.2, §65 `ok` effect). -/
theorem store_target {a p : Nat} (h : opStepC ks.toK (.store a p) c s (.ok s')) :
    (p < s.P.length ∧ isLeaf s.P p) ∧ s'.I p = .init := by
  have h' : Guarded (StorePreC s c a p) (storeEffC s c a p) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  have hd := hp.derivedHeld
  cases hy : (s.view c).A[a]? with
  | none => rw [hy] at hd; exact False.elim hd
  | some y =>
    refine ⟨⟨hp.usable.lt, hp.leaf⟩, ?_⟩
    show (storeEff (s.view c) a p).I p = _
    rw [(storeEff_facts (p := p) hy).2.2.1]
    simp only [↓reduceIte]

/-- A leaf that holds a stored authority after an `ok` `endUse` keeps its initialization state:
the authorities held within the place whose use ends are released (Spec 1 §69 `ok` effect). -/
theorem endUse_init_fwd {p l b : Nat} (h : opStepC ks.toK (.endUse p) c s (.ok s'))
    (hb : StoredBy s' l b) : s'.I l = s.I l := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (EndUsePre ks.toK (s.view c) p) (endUseEff (s.view c) p) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  obtain ⟨y', hy', hact, -, hh⟩ := storedBy_iff.1 hb
  obtain ⟨y, hy, hnh⟩ := SyncInitAux.endUse_active (v := s.view c) (p := p) hy' hact
  have e1 : (endUseEff (s.view c) p).A[b]? = ((endUseS (s.view c) p).A[b]?).map (fun y =>
      if HolderLive (endUseS (s.view c) p) y.holder then y else { y with active := false }) := by
    simp only [endUseEff, cleanup, List.getElem?_map]
  have e2 : (endUseS (s.view c) p).A[b]? = ((s.view c).A[b]?).map (fun y =>
      if heldIn (s.view c).P p y.holder then { y with active := false } else y) := by
    simp only [endUseS, List.getElem?_map]
  have hy'' : (endUseEff (s.view c) p).A[b]? = some y' := hy'
  rw [e1, e2, hy] at hy''
  have hhold : y.holder = .place l := by
    simp only [Option.map_some, hnh, ↓reduceIte, Option.some.injEq] at hy''
    subst hy''
    by_cases hL : HolderLive (endUseS (s.view c) p) y.holder
    · simpa [hL] using hh
    · simpa [hL] using hh
  show (if l ∈ footprint (s.view c).P p then InitSt.uninit else (s.view c).I l) = _
  have hl : l ∉ footprint (s.view c).P p := fun hl =>
    hnh (by rw [hhold]; exact (mem_footprint.1 hl).2.2)
  simp only [hl, ↓reduceIte]
  rfl

end Families

/-- **Spec 1 §62, §65, §69, §70, §73, §77, §78; C7, C13–C18**: a leaf that holds a stored
authority after a step of a family `loses` of `domFam`, and that is not the leaf in which the
step stores an authority, has the initialization state it had before the step. -/
theorem lstep_init_fwd {st st' : RefState} {lbl : Label} (h : LStep ks L lbl st st')
    (hf : domFam lbl = .loses) {l b : Nat} (ht : storeTarget lbl ≠ some l)
    (hb : StoredBy st'.1 l b) : st'.1.I l = st.1.I l := by
  cases lbl with
  | kernel c op =>
    have hk := lstep_kernel h
    cases op with
    | release a => exact congrFun (release_init hk) l
    | store a p => exact store_init hk fun e => ht (by rw [e]; rfl)
    | exit => exact congrFun (exit_init hk) l
    | endUse p => exact endUse_init_fwd hk hb
    | free p auth => exact congrFun (free_init hk) l
    | _ => cases hf
  | terminate c =>
    cases h with
    | @terminate s s' reg ar c hk =>
      have hk' : Guarded (TermPre ks.toK s c) (termEffC s c) (.ok s') := hk
      obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
      rfl
  | issue c a region dst =>
    cases h with
    | @issue s reg ar c i region dst st' hk =>
      obtain ⟨E, s₁, -, -, -, hsp, hsto, -⟩ := issueStepC_ok hk
      have hl : l ≠ dst := fun e => ht (by rw [e]; rfl)
      exact (store_init hsto hl).trans (congrFun (split_keeps hsp).init l)
  | reset c a =>
    cases h with
    | @reset s reg ar c i st' hk =>
      obtain ⟨o₃, hD, ho⟩ := hk
      cases hD with
      | noEntry _ => cases ho
      | derive _ _ => cases ho
      | release _ _ _ => cases ho
      | contract _ _ _ _ => cases ho
      | @ok E s₁ s₂ _ hder hrel _ =>
        have e : st' = (s.set s₂, ar.set a (Arena.resetMeta (s.view c) E)) := Outcome3.ok.inj ho
        subst e
        obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hder
        obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hrel
        have hg := releaseEff_ground (deriveEff (s.view c) E.internal
          (footprint (s.view c).P E.storage) .modify) (s.view c).A.length
        exact congrFun hg.2.2 l
  | deriveSync c g => exact congrFun (deriveSync_keeps h).init l
  | newMutex c g => exact congrFun (newMutex_keeps h).init l
  | acquire c i => exact congrFun (acquire_keeps h).init l
  | unlock c i =>
    cases h with
    | @unlock s reg ar c i st' hk =>
      obtain ⟨e, g, _, _, _, _, _, _, rfl⟩ := hk
      exact congrFun (releaseEff_ground (s.view c) g).2.2 l
  | resetLock c i => exact congrFun (resetLock_keeps h).init l
  | newArena c sto i => exact congrFun (newArena_keeps h).init l
  | _ => cases hf

/-- **Spec 1 §65.2, §77.2**: the leaf in which a step stores an authority is a leaf of the place
structure before the step, and it is `Init` after it. -/
theorem lstep_target_init {st st' : RefState} {lbl : Label} (h : LStep ks L lbl st st') {l : Nat}
    (ht : storeTarget lbl = some l) :
    (l < st.1.P.length ∧ isLeaf st.1.P l) ∧ st'.1.I l = .init := by
  cases lbl with
  | kernel c op =>
    cases op with
    | store a p =>
      obtain rfl : p = l := Option.some.inj ht
      exact store_target (lstep_kernel h)
    | _ => cases ht
  | issue c a region dst =>
    obtain rfl : dst = l := Option.some.inj ht
    cases h with
    | @issue s reg ar c i region dst st' hk =>
      obtain ⟨E, s₁, -, -, -, hsp, hsto, -⟩ := issueStepC_ok hk
      have hP : s₁.P = s.P := (split_keeps hsp).fwd.P
      have h1 := store_target hsto
      rw [hP] at h1
      exact h1
  | _ => cases ht

/-- **`HolderInit` is preserved by the families that `domFam` treats** (B1.4.3, P09; Spec 1
§60–§62, §64–§70, §73–§78; C7, C13–C18): every label but the frame entry, the allocation, the
context creations and the transfer. The places are kept; a leaf that holds a stored authority
after the step held it before and keeps its initialization state, or is the leaf in which the
step stores an authority, which is `Init`. On states whose frames are globally unique (C3). -/
theorem lstep_holderInit {st st' : RefState} {lbl : Label} (hnd : st.1.frames.Nodup)
    (h : LStep ks L lbl st st') (hf : domFam lbl ≠ .other) (hh : HolderInit st.1) :
    HolderInit st'.1 := by
  intro l b hb
  have key : st'.1.P = st.1.P ∧
      (storeTarget lbl ≠ some l → st.1.I l = .init → st'.1.I l = .init) := by
    cases hd : domFam lbl with
    | other => exact absurd hd hf
    | keeps =>
      have hk := lstep_keeps h hd
      exact ⟨hk.fwd.P, fun _ hi => by rw [hk.init]; exact hi⟩
    | loses =>
      exact ⟨(lstep_loses hnd h hd).ground.P, fun ht hi => by
        rw [lstep_init_fwd h hd ht hb]; exact hi⟩
    | writes =>
      rcases lstep_writes h hd with e | ⟨c, ls, _, e, _⟩
      · rw [e]; exact ⟨rfl, fun _ hi => hi⟩
      · rw [e]
        refine ⟨rfl, fun _ hi => ?_⟩
        show (if l ∈ ls then InitSt.init else st.1.I l) = .init
        split
        · rfl
        · exact hi
  by_cases ht : storeTarget lbl = some l
  · obtain ⟨hleaf, hI⟩ := lstep_target_init h ht
    exact ⟨by rw [key.1]; exact hleaf, hI⟩
  · rcases lstep_storedBy_back h hf hb with h0 | h0
    · obtain ⟨hleaf, hI⟩ := hh l b h0
      exact ⟨by rw [key.1]; exact hleaf, key.2 ht hI⟩
    · exact absurd h0 ht

/-! ## The frame entry, the allocation and the context creation (Spec 1 §71, §72; C4) -/

/-- A step that appends places, keeps the leaves and the initialization states of the former
places, and gives no authority to a leaf preserves `HolderInit`. -/
theorem holderInit_of_append {s s' : SC} (hsb : ∀ l b, StoredBy s' l b → StoredBy s l b)
    (hlen : s.P.length ≤ s'.P.length)
    (hleaf : ∀ l, l < s.P.length → (isLeaf s'.P l ↔ isLeaf s.P l))
    (hI : ∀ l, l < s.P.length → s'.I l = s.I l) (hh : HolderInit s) : HolderInit s' := by
  intro l b hb
  obtain ⟨⟨hlt, hlf⟩, hi⟩ := hh l b (hsb l b hb)
  exact ⟨⟨Nat.lt_of_lt_of_le hlt hlen, (hleaf l hlt).2 hlf⟩, by rw [hI l hlt]; exact hi⟩

/-- `HolderInit` after the effect of O6 on the view of `c`, whatever the contexts written with it
(Spec 1 §72 `ok` effect; C4): the locals are new places. -/
theorem push_holderInit {s : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {C' : List Ctx}
    (hsh : ShapeOK s.P.length ls.toShape) (hh : HolderInit s) :
    HolderInit ({ s.set (enterEff (s.view c) ps ls) with C := C' } : SC) :=
  holderInit_of_append
    (fun l b hb => enterEff_storedBy (t := s.view c) (ps := ps) (ls := ls) rfl rfl hb)
    (by
      show s.P.length ≤ (shapeP s.P (.frame s.nF) ls.toShape).length
      simp only [shapeP, List.length_append]; exact Nat.le_add_right _ _)
    (fun l hlt => Frames.enter_isLeaf_old (s := s.view c) hsh hlt)
    (fun l hlt => by
      show (if s.P.length ≤ l then InitSt.uninit else s.I l) = s.I l
      simp only [Nat.not_le.2 hlt, ↓reduceIte])
    hh

/-- **`HolderInit` is preserved by the frame entry, the allocation and the context creation
without transmitted value** (B1.4.3, P09; Spec 1 §71, §72; C4): they give no authority to a leaf,
and the places they add are new. No well-formedness is needed. -/
theorem fresh_holderInit {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st')
    (hr : (∃ ps ls w, r = .kernel (.enter ps ls) w) ∨
      (∃ pr ow ls w, r = .kernel (.alloc pr ow ls) w) ∨ ∃ ps ls, r = .spawn ps ls)
    (hh : HolderInit st.1.1) : HolderInit st'.1.1 := by
  rcases hr with ⟨ps, ls, w, rfl⟩ | ⟨pr, ow, ls, w, rfl⟩ | ⟨ps, ls, rfl⟩
  · have hk : opStepC ks.toK (.enter ps ls) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
    have h' : Guarded (EnterPreC st.1.1 c ps ls) (enterEffC st.1.1 c ps ls) (.ok st'.1.1) := hk
    obtain ⟨hp, e⟩ := Guarded.ok_iff.1 h'
    rw [e]
    exact push_holderInit hp.localsOK hh
  · have hk : opStepC ks.toK (.alloc pr ow ls) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
    obtain ⟨t, hR, e⟩ := viewStep_ok hk
    rw [e]
    have hR' : AllocStep ks.toK pr ow ls (st.1.1.view c) (.ok t) := hR
    cases hR' with
    | ok hst _ =>
      exact holderInit_of_append (s := st.1.1)
        (s' := st.1.1.set (allocEff (st.1.1.view c) ow ls))
        (fun l b hb => alloc_storedBy hk (e ▸ hb))
        (by
          show st.1.1.P.length ≤ (shapeP st.1.1.P (.place ow) ls.toShape).length
          simp only [shapeP, List.length_append]; exact Nat.le_add_right _ _)
        (fun l hlt => Alloc.isLeaf_old (s := st.1.1.view c) (ow := ow) hst.shapeOK hlt)
        (fun l hlt => by
          show (if st.1.1.P.length ≤ l then InitSt.uninit else st.1.1.I l) = st.1.1.I l
          simp only [Nat.not_le.2 hlt, ↓reduceIte])
        hh
  · have hk := lstep_spawn h.2.1
    obtain ⟨hp, e⟩ := Guarded.ok_iff.1 hk
    rw [e]
    exact push_holderInit hp.localsOK hh

/-! ## The transfer (Spec 1 §63) -/

/-- **The stored authorities after an `ok` transfer** (Spec 1 §63 `ok` effect, §63.2, §63.3). A
leaf that holds a stored authority after the transfer either held it before and is a leaf
neither of the source nor of the destination, or is the leaf of the destination that corresponds
to the leaf of the source that held it. Under `HolderInit`, on a well-formed state (C20). -/
theorem transfer_storedBy {s : SC} {c src dst l b : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) (hh : HolderInit s)
    (hb : StoredBy (transferEffC s c src dst) l b) :
    (StoredBy s l b ∧ l ∉ footprint s.P src ∧ l ∉ footprint s.P dst) ∨
      ∃ r, StoredBy s r b ∧ r ∈ footprint s.P src ∧ corr s.P src dst r = some l ∧
        l ∈ footprint s.P dst := by
  have hcl : s.Live c := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (s.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  obtain ⟨y', hy', hact, ho, hh'⟩ := storedBy_iff.1 hb
  have hy'' : (transferEff (s.view c) src dst).A[b]? = some y' := hy'
  rw [transfer_A_get] at hy''
  cases hy : (s.view c).A[b]? with
  | none => rw [hy] at hy''; cases hy''
  | some y =>
    rw [hy] at hy''
    have e : (if heldIn (s.view c).P src y.holder then
        { y with holder := mvTo (s.view c).P src dst y.holder } else y) = y' :=
      Option.some.inj hy''
    by_cases hin : heldIn (s.view c).P src y.holder
    · simp only [hin, ↓reduceIte] at e
      subst e
      cases hr : y.holder with
      | frame f => rw [hr] at hin; exact False.elim hin
      | place r =>
        rw [hr] at hin
        have hpart : partOf s.P r src := hin
        have hsb : StoredBy s r b := storedBy_iff.2 ⟨y, hy, hact, ho, hr⟩
        obtain ⟨⟨hrlt, hrleaf⟩, -⟩ := hh r b hsb
        have hrm : r ∈ footprint s.P src := mem_footprint.2 ⟨hrlt, hrleaf, hpart⟩
        have hk := hp.sameShape.1 r (List.mem_range.2 hrlt) hpart
        cases hc : corr (s.view c).P src dst r with
        | none => rw [hc] at hk; exact False.elim hk
        | some l' =>
          have hl : l' = l := by
            have e' : Holder.place ((corr (s.view c).P src dst r).getD dst) = .place l := by
              have := hh'
              simp only [hr, mvTo] at this
              exact this
            rw [hc] at e'
            exact Holder.place.inj e'
          subst hl
          exact .inr ⟨r, hsb, hrm, hc,
            (SyncInitAux.corr_leaf' hwv hp.dstUsable.lt hp.sameShape hrm hc).1⟩
    · simp only [hin, ↓reduceIte] at e
      subst e
      have hsb : StoredBy s l b := storedBy_iff.2 ⟨y, hy, hact, ho, hh'⟩
      refine .inl ⟨hsb, fun hm => hin ?_, fun hm => hp.dstNotInit l hm (hh l b hsb).2⟩
      rw [hh']
      exact (mem_footprint.1 hm).2.2

/-- **An authority stored in a leaf of the source follows its leaf** (Spec 1 §63 `ok` effect):
after an `ok` transfer, the corresponding leaf of the destination holds it. -/
theorem transfer_storedBy_fwd {s : SC} {c src dst r l b : Nat}
    (hb : StoredBy s r b) (hr : r ∈ footprint s.P src) (hc : corr s.P src dst r = some l) :
    StoredBy (transferEffC s c src dst) l b := by
  obtain ⟨y, hy, hact, ho, hh⟩ := storedBy_iff.1 hb
  have hin : heldIn (s.view c).P src y.holder := by
    rw [hh]; exact (mem_footprint.1 hr).2.2
  refine storedBy_iff.2 ⟨{ y with holder := mvTo (s.view c).P src dst y.holder }, ?_, hact, ho, ?_⟩
  · show (transferEff (s.view c) src dst).A[b]? = _
    rw [transfer_A_get]
    have hy' : (s.view c).A[b]? = some y := hy
    rw [hy']
    simp only [Option.map_some, hin, ↓reduceIte]
  · show mvTo (s.view c).P src dst y.holder = .place l
    rw [hh]
    have hc' : corr (s.view c).P src dst r = some l := hc
    simp only [mvTo, hc', Option.getD_some]

/-- **`HolderInit` is preserved by an `ok` transfer** (B1.4.3, P09; Spec 1 §63 `ok` effect): the
leaf that receives a stored authority is a leaf of the destination, which is `Init` after the
step. On a well-formed state (C20). -/
theorem transfer_holderInit {s s' : SC} {c src dst : Nat} (hwf : ConcurrentWF s)
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) (hh : HolderInit s) :
    HolderInit s' := by
  have h' : Guarded (TransferPreC ks.toK s c src dst) (transferEffC s c src dst) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  intro l b hb
  have hI : ∀ x, (transferEffC s c src dst).I x = if x ∈ footprint s.P dst then InitSt.init
      else if x ∈ footprint s.P src then .moved else s.I x := fun _ => rfl
  have hlen : (transferEffC s c src dst).P.length = s.P.length := transfer_len (s.view c) src dst
  have hleaf : ∀ x, isLeaf (transferEffC s c src dst).P x ↔ isLeaf s.P x :=
    SyncPreserveAux.transfer_isLeaf (s.view c) src dst
  rcases transfer_storedBy hwf hp hh hb with ⟨h0, hns, hnd⟩ | ⟨r, -, -, -, hm⟩
  · obtain ⟨⟨hlt, hlf⟩, hi⟩ := hh l b h0
    refine ⟨⟨by rw [hlen]; exact hlt, (hleaf l).2 hlf⟩, ?_⟩
    rw [hI]
    simp only [hnd, hns, ↓reduceIte]
    exact hi
  · obtain ⟨hlt, hlf, -⟩ := mem_footprint.1 hm
    refine ⟨⟨by rw [hlen]; exact hlt, (hleaf l).2 hlf⟩, ?_⟩
    rw [hI]
    simp only [hm, ↓reduceIte]

/-- **The uniqueness of the stored authority of a leaf is preserved by an `ok` transfer** (Spec 1
§63 `ok` effect, §63.2, §63.3, §65.2). Two authorities that a leaf of the destination holds after
the step were held by one leaf of the source, since the correspondence is injective; the
destination held none before, since none of its leaves is `Init`. Under `HolderInit`, on a
well-formed state (C20). -/
theorem transfer_storedUnique {s s' : SC} {c src dst : Nat} (hwf : ConcurrentWF s)
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) (hh : HolderInit s)
    (hu : StoredUnique s) : StoredUnique s' := by
  have h' : Guarded (TransferPreC ks.toK s c src dst) (transferEffC s c src dst) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  intro l a b ha hb
  rcases transfer_storedBy hwf hp hh ha with ⟨ha0, -, hnd⟩ | ⟨r₁, ha1, hr₁, hc₁, hm⟩
  · rcases transfer_storedBy hwf hp hh hb with ⟨hb0, -, -⟩ | ⟨r₂, -, -, -, hm⟩
    · exact hu l a b ha0 hb0
    · exact absurd hm hnd
  · rcases transfer_storedBy hwf hp hh hb with ⟨-, -, hnd⟩ | ⟨r₂, hb1, hr₂, hc₂, -⟩
    · exact absurd hm hnd
    · obtain rfl := transfer_corr_inj hwf hp hr₁ hr₂ hc₁ hc₂
      exact hu r₁ a b ha1 hb1

/-! ## The passive representation under a transfer (B1.4.3, P09; Spec 1 §63, §65, §82.3) -/

/-- A leaf of the domain after an `ok` transfer that is not a leaf of the destination is in the
domain before it (Spec 1 §63 `ok` effect). On a well-formed state (C20). -/
theorem transfer_vdomO_back {s : SC} {c src dst l : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) (hd' : VDomO ks (transferEffC s c src dst) l)
    (hnd : l ∉ footprint s.P dst) : VDomO ks s l := by
  have hcl : s.Live c := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (s.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  have hleaf : isLeaf s.P l := (SyncPreserveAux.transfer_isLeaf (s.view c) src dst l).1 hd'.1
  have hus : s.flat.Usable l := (view_usable_iff hcl).1 (transfer_usable_back hwv hp.srcUsable
    ((PreservationAux.set_usable (t := transferEff (s.view c) src dst)
      fun _ => SC.mem_view_F hcl).1 hd'.2.1))
  have hI : (if l ∈ footprint s.P dst then InitSt.init
      else if l ∈ footprint s.P src then .moved else s.I l) = .init := hd'.2.2.1
  simp only [hnd, ↓reduceIte] at hI
  by_cases hsrc : l ∈ footprint s.P src
  · simp only [hsrc, ↓reduceIte] at hI
    cases hI
  · simp only [hsrc, ↓reduceIte] at hI
    exact ⟨hleaf, hus, hI, hd'.2.2.2⟩

/-- A leaf of the source of an `ok` transfer whose corresponding leaf is not observed is in the
domain before the transfer, under `HXfer` (Spec 1 §63.1, §63.3). On a well-formed state (C20). -/
theorem transfer_source_vdomO {K' : TyContract} {s : SC} {c src dst r l : Nat}
    (hwf : ConcurrentWF s) (hp : TransferPreC ks.toK s c src dst)
    (hx : HXfer ks K' s.P src dst) (hr : r ∈ footprint s.P src)
    (hc : corr s.P src dst r = some l) (hno : ¬ Observed ks l) : VDomO ks s r := by
  have hcl : s.Live c := SC.live_of_hasRight hp.srcRight
  obtain ⟨_, hleaf, hpart⟩ := mem_footprint.1 hr
  exact ⟨hleaf, usable_of_partOf hwf.2 (r + 1) r src (Nat.lt_succ_self _) hpart
      ((view_usable_iff hcl).1 hp.srcUsable),
    hp.srcInit r hr, fun ho => hno ((hx.at hr hc).1.1 ho)⟩

/-- **The passive representation is preserved by an `ok` transfer** (B1.4.3, P09; Spec 1 §63
`ok` effect, §65, §82.3), under the deferred effect `obsD`, the premise `HXfer` and the invariant
`HolderInit`. A leaf of the destination that holds a stored authority after the step received it
from the leaf of the source that corresponds to it, with its content, which was its
representation; any other leaf that holds one held it before and keeps its content. Neither the
uniqueness of the stored authority of a leaf nor a type contract is needed. Fragment: every type
contract, every representation `rep`; well-formed states (C20). -/
theorem step_storedRepr_transfer {K' : TyContract} {rep : Nat → Nat} {c src dst : Nat}
    {w : KWritten (.transfer src dst)} {o : OObs ks K (.kernel (.transfer src dst) w)}
    {st st' : EState}
    (h : ObsStep ks L K T (obsD ks rep) (.kernel (.transfer src dst) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : HXfer ks K' st.1.1.P src dst) (hh : HolderInit st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) : StoredRepr rep ks st'.1.1 st'.2 := by
  have hk : opStepC ks.toK (.transfer src dst) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
  have hk' : Guarded (TransferPreC ks.toK st.1.1 c src dst) (transferEffC st.1.1 c src dst)
      (.ok st'.1.1) := hk
  obtain ⟨hp, e'⟩ := Guarded.ok_iff.1 hk'
  intro l b hb hd'
  have e : st'.2 l = obsD ks rep (.kernel (.transfer src dst) w) c st.1 st'.1 st.2 l := by
    rw [h.2.2]; rfl
  rw [e]
  have hb₁ : StoredBy (transferEffC st.1.1 c src dst) l b := e' ▸ hb
  have hd₁ : VDomO ks (transferEffC st.1.1 c src dst) l := e' ▸ hd'
  rcases transfer_storedBy hwf hp hh hb₁ with ⟨h0, -, hnd⟩ | ⟨r, h1, hr, hc, hm⟩
  · have hd : VDomO ks st.1.1 l := transfer_vdomO_back hwf hp hd₁ hnd
    rw [obsD_keep _ c _ hd hd' rfl]
    exact hrep l b h0 hd
  · have hnd : ¬ VDomO ks st.1.1 l := fun hd => hp.dstNotInit l hm hd.2.2.1
    obtain ⟨l₀, hf, hm₀, hc₀⟩ := transfer_source hp hm
    obtain rfl : l₀ = r := transfer_corr_inj hwf hp hm₀ hr hc₀ hc
    have hval : obsD ks rep (.kernel (.transfer src dst) w) c st.1 st'.1 st.2 l = st.2 l₀ := by
      have hs : storedIn (.kernel (.transfer src dst) w) st.1 l = none := rfl
      have hxs : xferSource (.kernel (.transfer src dst) w) st.1 st'.1 l = some l₀ := hf
      simp only [obsD, hd', ↓reduceIte, hs, hnd, hxs, Option.bind_some]
    rw [hval]
    exact hrep l₀ b h1 (transfer_source_vdomO hwf hp hx hr hc hd'.2.2.2)

/-- The holder of an authority is one place. -/
theorem storedBy_holder {s : SC} {l r a : Nat} (h₁ : StoredBy s l a) (h₂ : StoredBy s r a) :
    l = r := by
  obtain ⟨y, hy, -, -, hh⟩ := storedBy_iff.1 h₁
  obtain ⟨z, hz, -, -, hh'⟩ := storedBy_iff.1 h₂
  rw [hy] at hz
  cases hz
  rw [hh] at hh'
  exact Holder.place.inj hh'

/-- **A stored authority follows its leaf** (B1.4.3, P09; Spec 1 §63 `ok` effect, §65, §82.3). Let
the leaf `r` of the source of an `ok` transfer hold the stored authority `a`, and `l` be the leaf
of the destination that corresponds to it. After the step, `l` holds `a`; if `l` is in the domain
of the store, its content is `rep a`; `r` no longer holds `a` and is out of the domain. -/
theorem transfer_stored_follows {K' : TyContract} {rep : Nat → Nat} {c src dst : Nat}
    {w : KWritten (.transfer src dst)} {o : OObs ks K (.kernel (.transfer src dst) w)}
    {st st' : EState}
    (h : ObsStep ks L K T (obsD ks rep) (.kernel (.transfer src dst) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : HXfer ks K' st.1.1.P src dst) (hh : HolderInit st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) {r l a : Nat} (hb : StoredBy st.1.1 r a)
    (hr : r ∈ footprint st.1.1.P src) (hc : corr st.1.1.P src dst r = some l) :
    StoredBy st'.1.1 l a ∧ (VDomO ks st'.1.1 l → st'.2 l = some (rep a)) ∧
      ¬ StoredBy st'.1.1 r a ∧ ¬ VDomO ks st'.1.1 r := by
  have hk : opStepC ks.toK (.transfer src dst) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
  have hk' : Guarded (TransferPreC ks.toK st.1.1 c src dst) (transferEffC st.1.1 c src dst)
      (.ok st'.1.1) := hk
  obtain ⟨hp, e'⟩ := Guarded.ok_iff.1 hk'
  have hcl : st.1.1.Live c := SC.live_of_hasRight hp.srcRight
  have hwv : WF3 (st.1.1.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  have hsb : StoredBy st'.1.1 l a := by
    rw [e']; exact transfer_storedBy_fwd hb hr hc
  have hl : l ∈ footprint st.1.1.P dst :=
    (SyncInitAux.corr_leaf' hwv hp.dstUsable.lt hp.sameShape hr hc).1
  have hnr : r ∉ footprint st.1.1.P dst := transfer_disjoint hp hr
  refine ⟨hsb, fun hd => step_storedRepr_transfer h hwf hx hh hrep l a hsb hd,
    fun hrb => hnr (storedBy_holder hsb hrb ▸ hl), fun hd => ?_⟩
  have hI : (if r ∈ footprint st.1.1.P dst then InitSt.init
      else if r ∈ footprint st.1.1.P src then .moved else st.1.1.I r) = .init := by
    have := hd.2.2.1
    rw [e'] at this
    exact this
  simp only [hnr, hr, ↓reduceIte] at hI
  cases hI

/-- **A stored authority follows the content of its leaf** (B1.4.3, P09; Spec 1 §63 `ok` effect,
§65, §82.3), read on the request of a step: when the step moves the content of the leaf `l₀`
into the leaf `l` (`xferSource`) and `l₀` holds the stored authority `a`, then after the step
`l` holds `a` with the content `rep a` if it is in the domain, and `l₀` neither holds `a` nor is
in the domain. The by-value context creation is excluded by `DomReqO`. -/
theorem stored_follows_source {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState} (h : ObsStep ks L K T (obsD ks rep) r c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : DomReqO ks K' r st.1.1) (hh : HolderInit st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) {l₀ l a : Nat} (hb : StoredBy st.1.1 l₀ a)
    (hs : xferSource r st.1 st'.1 l = some l₀) :
    StoredBy st'.1.1 l a ∧ (VDomO ks st'.1.1 l → st'.2 l = some (rep a)) ∧
      ¬ StoredBy st'.1.1 l₀ a ∧ ¬ VDomO ks st'.1.1 l₀ := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst =>
      have hf : ((footprint st.1.1.P src).find? fun l' =>
          decide (corr st.1.1.P src dst l' = some l)) = some l₀ := hs
      exact transfer_stored_follows h hwf hx hh hrep hb (List.mem_of_find?_eq_some hf)
        (of_decide_eq_true
          (List.find?_some (p := fun l' => decide (corr st.1.1.P src dst l' = some l)) hf))
    | _ => cases hs
  | spawnVal ps ls vs => exact False.elim hx
  | _ => cases hs

/-! ## Along a chain of steps (B1.4.3, P09) -/

/-- The four invariants of the logical store and of the stored authorities (B1.4.1.4; B1.4.3,
P09): the domain invariant, the passive representation, the uniqueness of the stored authority
of a leaf, and `HolderInit`. -/
def StoredInv (rep : Nat → Nat) (ks : KShared) (st : EState) : Prop :=
  VInvO ks st.1.1 st.2 ∧ StoredRepr rep ks st.1.1 st.2 ∧ StoredUnique st.1.1 ∧
    HolderInit st.1.1

/-- **Every step of the instance preserves the four invariants** (B1.4.1.4; B1.4.3, P09), for
every request but the by-value context creation, under `DomReqO` (`HXfer` for a transfer) and
`SharedWriteFreeO`. The domain invariant is `step_vinvO_all`, which uses
`transfer_entryCovered` for a transfer. Fragment: the contracts `obsContracts`, the deferred
effect `obsD` of every representation; well-formed states (C20). -/
theorem step_storedInv {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K (obsContracts ks K') (obsD ks rep) r c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : DomReqO ks K' r st.1.1)
    (hfree : SharedWriteFreeO r st.1.1) (hinv : StoredInv rep ks st) : StoredInv rep ks st' := by
  obtain ⟨hv, hrep, hu, hh⟩ := hinv
  refine ⟨step_vinvO_all h hwf hx hv, ?_⟩
  have treated : domFam (eLabel r c o.1) ≠ .other →
      StoredRepr rep ks st'.1.1 st'.2 ∧ StoredUnique st'.1.1 ∧ HolderInit st'.1.1 := fun hf =>
    ⟨step_storedRepr h hf hwf hfree hu hrep, step_storedUnique h hf hwf.1.nodup hu,
      lstep_holderInit hwf.1.nodup h.2.1 hf hh⟩
  have fresh : ((∃ ps ls w, r = .kernel (.enter ps ls) w) ∨
      (∃ pr ow ls w, r = .kernel (.alloc pr ow ls) w) ∨ ∃ ps ls, r = .spawn ps ls) →
      StoredRepr rep ks st'.1.1 st'.2 ∧ StoredUnique st'.1.1 ∧ HolderInit st'.1.1 := fun hr =>
    ⟨(step_stored_fresh h hr hwf).2 hrep, (step_stored_fresh (rep := rep) h hr hwf).1 hu,
      fresh_holderInit h hr hh⟩
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst =>
      have hk : opStepC ks.toK (.transfer src dst) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
      exact ⟨step_storedRepr_transfer h hwf hx hh hrep, transfer_storedUnique hwf hk hh hu,
        transfer_holderInit hwf hk hh⟩
    | enter ps ls => exact fresh (.inl ⟨ps, ls, w, rfl⟩)
    | alloc pr ow ls => exact fresh (.inr (.inl ⟨pr, ow, ls, w, rfl⟩))
    | _ => exact treated (fun e => by cases e)
  | spawn ps ls => exact fresh (.inr (.inr ⟨ps, ls, rfl⟩))
  | spawnVal ps ls vs => exact False.elim hx
  | _ => exact treated (fun e => by cases e)

/-- **Along a chain of steps of the instance, the four invariants are preserved** (B1.4.3, P09;
B1.4.1.4). From a state that satisfies the kernel invariant of the reference (C20) and the four
invariants, along a chain of successful steps of every family but the by-value context creation
whose requests satisfy `DomReqO` and `SharedWriteFreeO` in the state they start from: the kernel
invariant and the four invariants hold before and after every step. The kernel invariant is that
of `lstep_kInvCA`, under its hypothesis on `DeclaredDisjoint`. Fragment: the contracts
`obsContracts`, the deferred effect `obsD` of every representation. -/
theorem ochain_storedInv {K' : TyContract} {rep : Nat → Nat} (hdd : DDSound ks.toK)
    {st : EState} {steps : List (ObsRec ks K)}
    (hch : OChain L (obsContracts ks K') (obsD ks rep) st steps)
    (hreq : ∀ x ∈ steps, DomReqO ks K' x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1)
    (hk : KInvCA st.1.1) (hinv : StoredInv rep ks st) :
    ∀ x ∈ steps, (KInvCA x.pre.1.1 ∧ StoredInv rep ks x.pre) ∧
      KInvCA x.post.1.1 ∧ StoredInv rep ks x.post := by
  induction hch with
  | nil => intro x hx; cases hx
  | @cons y ys hs _ ih =>
    have hy := hreq y List.mem_cons_self
    have hk' : KInvCA y.post.1.1 := lstep_kInvCA hdd hs.2.1 hk
    have hinv' : StoredInv rep ks y.post := step_storedInv hs hk.1.1 hy.1 hy.2 hinv
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨⟨hk, hinv⟩, hk', hinv'⟩
    · exact ih (fun z hz => hreq z (List.mem_cons_of_mem _ hz)) hk' hinv' x hx

end Ern.ControlFlow
