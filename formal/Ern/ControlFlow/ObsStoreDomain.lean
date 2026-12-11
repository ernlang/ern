import Ern.ControlFlow.ObsExec
import Ern.ControlFlow.StoreFamilies

/-!
# The domain of the logical store along the steps of the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.5. The design text is not normative; the frozen specifications prevail.

The invariant `VInvO` says that the logical store has exactly the leaves of `VDomO` for domain.
This module states what each step does to it.

* `WriteAccO`, `vinvO_of_writeAcc`: a request that is not deferred preserves the invariant exactly
  when its step brings into the domain the leaves it writes that are not observed, and changes
  the domain at no other leaf.
* `EntryCoveredO`, `vinvO_iff_entryCovered`: under the deferred effect `obsD`, a deferred request
  preserves the invariant exactly when every leaf that enters the domain, other than a leaf in
  which the step stores an authority, has a source leaf with a content.
* `storeTarget`, `lstep_init_back`: a step of a family `loses` of `domFam` makes `Init` no leaf
  other than the leaf in which it stores an authority (Spec 1 §65, §77). The statement has no
  exception for the leaves that hold a stored authority, unlike the field `Loses.init`.
* `step_vinvO`: every step of a family that `domFam` treats preserves the invariant, with no
  premise on the stored authorities.

The frame entry, the allocation and the context creation without transmitted value are not
deferred and write nothing; the transfer and the by-value context creation are deferred and
move contents. They are treated at the end of the module.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-! ## The domain on a kept ground (B1.4.1.4) -/

/-- On a ground kept both ways, a leaf with the same initialization state is in the domain after
exactly when it is before (B1.4.1.4). -/
theorem vdomO_iff_of {s s' : SC} {l : Nat} (h : Ground s s') (h' : Ground s' s)
    (hI : s'.I l = s.I l) : VDomO ks s' l ↔ VDomO ks s l :=
  ⟨fun hd => ⟨h.P ▸ hd.1, h.usable hd.2.1, hI ▸ hd.2.2.1, hd.2.2.2⟩,
   fun hd => ⟨h'.P ▸ hd.1, h'.usable hd.2.1, hI.symm ▸ hd.2.2.1, hd.2.2.2⟩⟩

/-- A step that keeps the ingredients keeps the domain (B1.4.1.4). -/
theorem Keeps.vdomO {s s' : SC} (h : Keeps s s') (l : Nat) : VDomO ks s' l ↔ VDomO ks s l :=
  vdomO_iff_of h.fwd h.bwd (congrFun h.init l)

/-! ## Requests that are not deferred (B1.4.1.3, B1.4.1.4) -/

/-- The condition on the step of a request that is not deferred (B1.4.1.4): the leaves it writes
that are not observed are in the domain of the successor, and the domain is the same before and
after at every leaf it does not write and at every observed leaf. -/
def WriteAccO (ks : KShared) (r : EReq) (o : OObs ks K r) (s s' : SC) : Prop :=
  (∀ l w, r.written o.1 l = some w → ¬ Observed ks l → VDomO ks s' l) ∧
  ∀ l, (r.written o.1 l = none ∨ Observed ks l) → (VDomO ks s' l ↔ VDomO ks s l)

/-- A request that is not deferred preserves the domain invariant under `WriteAccO`
(B1.4.1.4). Fragment: every type contract, every deferred effect. -/
theorem vinvO_of_writeAcc {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hacc : WriteAccO ks r o st.1.1 st'.1.1) (hv : VInvO ks st.1.1 st.2) :
    VInvO ks st'.1.1 st'.2 := by
  intro l
  rw [h.2.2]
  unfold updateVO
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  cases hw : r.written o.1 l with
  | none => exact (hv l).trans (hacc.2 l (.inl hw)).symm
  | some w =>
    by_cases hob : Observed ks l
    · simp only [hob, ↓reduceIte]
      exact (hv l).trans (hacc.2 l (.inr hob)).symm
    · simp only [hob, ↓reduceIte]
      exact ⟨fun _ => hacc.1 l w hw hob, fun _ => rfl⟩

/-- Under the domain invariant before and after, the step of a request that is not deferred
satisfies `WriteAccO` at the leaves it writes (B1.4.1.4): the condition is necessary there. -/
theorem written_dom_of_vinvO {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hv' : VInvO ks st'.1.1 st'.2) {l w : Nat} (hw : r.written o.1 l = some w)
    (hob : ¬ Observed ks l) : VDomO ks st'.1.1 l := by
  refine (hv' l).1 ?_
  rw [h.2.2]
  unfold updateVO
  simp only [hr, Bool.false_eq_true, ↓reduceIte, hw, hob]
  rfl

/-- The effect of a write, written back, is the condition `WriteAccO`, for a request that writes
the leaves of the region, when these are usable leaves (Spec 1 §67, §68 `ok` effects;
B1.4.1.4). No condition on the stored authorities is needed. -/
theorem writeAccO_write {r : EReq} {o : OObs ks K r} {s : SC} {c : Nat} {ls : List Nat}
    (hw : ∀ l, r.written o.1 l ≠ none ↔ l ∈ ls)
    (hu : ∀ l ∈ ls, isLeaf s.P l ∧ s.flat.Usable l) :
    WriteAccO ks r o s (s.set (write3Eff (s.view c) ls)) := by
  have hg := ground_set (s := s) (t := write3Eff (s.view c) ls) rfl rfl
  refine ⟨fun l w hl hob => ?_, fun l hl => ?_⟩
  · have hm : l ∈ ls := (hw l).1 (by rw [hl]; exact fun e => by cases e)
    refine ⟨(hu l hm).1, hg.2.usable (hu l hm).2, ?_, hob⟩
    show (if l ∈ ls then InitSt.init else (s.view c).I l) = .init
    simp only [hm, ↓reduceIte]
  · rcases hl with hl | hl
    · have hm : l ∉ ls := fun hm => (hw l).2 hm hl
      refine vdomO_iff_of hg.1 hg.2 ?_
      show (if l ∈ ls then InitSt.init else (s.view c).I l) = s.I l
      simp only [hm, ↓reduceIte]
      rfl
    · exact ⟨fun hd => absurd hl hd.2.2.2, fun hd => absurd hl hd.2.2.2⟩

/-- A write that is not deferred preserves the domain invariant, when its step is the O11 effect
on the region it writes and the leaves of the region belong to usable places of a well-formed
state (Spec 1 §67, §68; B1.4.1.4). -/
theorem vinvO_of_write {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    {ls : List Nat} (h : ObsStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hs : st'.1.1 = st.1.1.set (write3Eff (st.1.1.view c) ls))
    (hl : ∀ l ∈ ls, LeafOfUsable (st.1.1.view c) l) (hcl : st.1.1.Live c)
    (hw : ∀ l, r.written o.1 l ≠ none ↔ l ∈ ls) (hwf : WF3 st.1.1.flat)
    (hv : VInvO ks st.1.1 st.2) : VInvO ks st'.1.1 st'.2 := by
  refine vinvO_of_writeAcc h hr ?_ hv
  rw [hs]
  exact writeAccO_write hw fun l hm => leaf_usable_of hwf hcl (hl l hm)

/-! ## Deferred requests (B1.4.5) -/

/-- The condition on the step of a deferred request (B1.4.5): every leaf that enters the domain,
other than a leaf in which the step stores an authority, has a source leaf (`xferSource`) with a
content in the store. -/
def EntryCoveredO (ks : KShared) (r : EReq) (s s' : RefState) (V : VStore) : Prop :=
  ∀ l, VDomO ks s'.1 l → ¬ VDomO ks s.1 l → storedIn r s l = none →
    ((xferSource r s s' l).bind V).isSome = true

/-- **B1.4.5**: under the deferred effect `obsD`, the step of a deferred request preserves the
domain invariant exactly when it satisfies `EntryCoveredO`. The leaves that leave the domain lose
their entry, the leaves in which the step stores an authority receive its passive
representation: neither needs a condition. Fragment: every type contract, every representation
`rep`. -/
theorem vinvO_iff_entryCovered {rep : Nat → Nat} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T (obsD ks rep) r c o st st') (hr : r.Deferred = true)
    (hv : VInvO ks st.1.1 st.2) :
    VInvO ks st'.1.1 st'.2 ↔ EntryCoveredO ks r st.1 st'.1 st.2 := by
  have e : st'.2 = obsD ks rep r c st.1 st'.1 st.2 := by
    rw [h.2.2]
    unfold updateVO
    simp only [hr, ↓reduceIte]
  constructor
  · intro hv' l hd' hd hs
    have h1 := (hv' l).2 hd'
    rw [e] at h1
    unfold obsD at h1
    simp only [hd', ↓reduceIte, hs, hd] at h1
    exact h1
  · intro hc l
    rw [e]
    refine ⟨obsD_dom, fun hd' => ?_⟩
    cases hs : storedIn r st.1 l with
    | some a => rw [obsD_stored r c _ hd' hs]; rfl
    | none =>
      by_cases hd : VDomO ks st.1.1 l
      · rw [obsD_keep r c _ hd hd' hs]
        exact (hv l).2 hd
      · have h1 := hc l hd' hd hs
        unfold obsD
        simp only [hd', ↓reduceIte, hs, hd]
        exact h1

/-- A deferred step that brings into the domain no leaf other than those in which it stores an
authority satisfies `EntryCoveredO` (B1.4.5). -/
theorem entryCoveredO_of_noEntry {r : EReq} {s s' : RefState} {V : VStore}
    (h : ∀ l, VDomO ks s'.1 l → storedIn r s l = none → VDomO ks s.1 l) :
    EntryCoveredO ks r s s' V :=
  fun l hd' hd hs => absurd (h l hd' hs) hd

/-! ## The leaf in which a step stores an authority (Spec 1 §65, §77) -/

/-- The leaf in which the step of a label stores an authority: the target of an O8 `store`
(Spec 1 §65) and the destination of an `issue` (Spec 1 §77). -/
def storeTarget : Label → Option Nat
  | .kernel _ (.store _ p) => some p
  | .issue _ _ _ dst => some dst
  | _ => none

/-- `storedIn` names a leaf exactly when the label of the request has it for `storeTarget`. -/
theorem storedIn_none_iff (r : EReq) (c : Nat) (o : EObs ks K r) (s : RefState) (l : Nat) :
    storedIn r s l = none ↔ storeTarget (eLabel r c o) ≠ some l := by
  have key : ∀ (p a : Nat), (if l = p then some a else none) = none ↔ some p ≠ some l := by
    intro p a
    by_cases hl : l = p
    · subst hl; simp
    · simp only [hl, ↓reduceIte, true_iff]
      exact fun e => hl (Option.some.inj e).symm
  cases r with
  | kernel op w =>
    cases op with
    | store a p => exact key p a
    | _ => exact ⟨fun _ e => (by cases e), fun _ => rfl⟩
  | issue a region dst => exact key dst s.1.A.length
  | _ => exact ⟨fun _ e => (by cases e), fun _ => rfl⟩

section Init

variable {c : Nat} {s s' : SC}

/-- `release` keeps the initialization states (Spec 1 §62 `ok` effect). -/
theorem release_init {a : Nat} (h : opStepC ks.toK (.release a) c s (.ok s')) : s'.I = s.I := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (ReleasePre (s.view c) a) (releaseEff (s.view c) a) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  exact (releaseEff_ground (s.view c) a).2.2

/-- `store` changes the initialization state of its target only (Spec 1 §65 `ok` effect). -/
theorem store_init {a p l : Nat} (h : opStepC ks.toK (.store a p) c s (.ok s')) (hl : l ≠ p) :
    s'.I l = s.I l := by
  have h' : Guarded (StorePreC s c a p) (storeEffC s c a p) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  have hd := hp.derivedHeld
  cases hy : (s.view c).A[a]? with
  | none => rw [hy] at hd; exact False.elim hd
  | some y =>
    show (storeEff (s.view c) a p).I l = _
    rw [(storeEff_facts (p := p) hy).2.2.1]
    simp only [hl, ↓reduceIte]
    rfl

/-- `endUse` makes no leaf `Init` (Spec 1 §69 `ok` effect). -/
theorem endUse_init {p l : Nat} (h : opStepC ks.toK (.endUse p) c s (.ok s'))
    (hi : s'.I l = .init) : s.I l = .init := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (EndUsePre ks.toK (s.view c) p) (endUseEff (s.view c) p) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  have x' : (if l ∈ footprint (s.view c).P p then InitSt.uninit else (s.view c).I l) =
      .init := hi
  split at x'
  · cases x'
  · exact x'

/-- `free` keeps the initialization states (Spec 1 §70 `ok` effect). -/
theorem free_init {p auth : Nat} (h : opStepC ks.toK (.free p auth) c s (.ok s')) :
    s'.I = s.I := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (FreePre ks.toK (s.view c) p auth) (freeEff (s.view c) p) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  rfl

/-- `exitFrame` keeps the initialization states (Spec 1 §73 `ok` effect; C6). -/
theorem exit_init (h : opStepC ks.toK .exit c s (.ok s')) : s'.I = s.I := by
  have h' : Guarded (ExitPreC ks.toK s c) (exitEffC s c) (.ok s') := h
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h'
  rfl

end Init

/-- **Spec 1 §62, §65, §69, §70, §73, §77, §78; C7, C13–C18**: a step of a family `loses` of
`domFam` makes `Init` no leaf other than the leaf in which it stores an authority. Unlike
`Loses.init`, the statement has no exception for the leaves that hold a stored authority. -/
theorem lstep_init_back {st st' : RefState} {lbl : Label} (h : LStep ks L lbl st st')
    (hf : domFam lbl = .loses) {l : Nat} (ht : storeTarget lbl ≠ some l)
    (hi : st'.1.I l = .init) : st.1.I l = .init := by
  cases lbl with
  | kernel c op =>
    have hk := lstep_kernel h
    cases op with
    | release a => rw [← congrFun (release_init hk) l]; exact hi
    | store a p =>
      have hl : l ≠ p := fun e => ht (by rw [e]; rfl)
      rw [← store_init hk hl]; exact hi
    | exit => rw [← congrFun (exit_init hk) l]; exact hi
    | endUse p => exact endUse_init hk hi
    | free p auth => rw [← congrFun (free_init hk) l]; exact hi
    | _ => cases hf
  | terminate c =>
    cases h with
    | @terminate s s' reg ar c hk =>
      have hk' : Guarded (TermPre ks.toK s c) (termEffC s c) (.ok s') := hk
      obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
      exact hi
  | issue c a region dst =>
    cases h with
    | @issue s reg ar c i region dst st' hk =>
      obtain ⟨E, s₁, -, -, -, hsp, hsto, -⟩ := issueStepC_ok hk
      have hl : l ≠ dst := fun e => ht (by rw [e]; rfl)
      have h1 : s₁.I l = .init := by rw [← store_init hsto hl]; exact hi
      rw [← congrFun (split_keeps hsp).init l]
      exact h1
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
        exact (congrFun hg.2.2 l).symm.trans hi
  | deriveSync c g => rw [← congrFun (deriveSync_keeps h).init l]; exact hi
  | newMutex c g => rw [← congrFun (newMutex_keeps h).init l]; exact hi
  | acquire c i => rw [← congrFun (acquire_keeps h).init l]; exact hi
  | unlock c i =>
    cases h with
    | @unlock s reg ar c i st' hk =>
      obtain ⟨e, g, _, _, _, _, _, _, rfl⟩ := hk
      exact (congrFun (releaseEff_ground (s.view c) g).2.2 l).symm.trans hi
  | resetLock c i => rw [← congrFun (resetLock_keeps h).init l]; exact hi
  | newArena c sto i => rw [← congrFun (newArena_keeps h).init l]; exact hi
  | _ => cases hf

/-- A step of a family `loses` brings into the domain no leaf other than the leaf in which it
stores an authority (Spec 1 §59; B1.4.5), on states whose frames are globally unique (C3). -/
theorem lstep_noEntry {st st' : RefState} {lbl : Label} (hnd : st.1.frames.Nodup)
    (h : LStep ks L lbl st st') (hf : domFam lbl = .loses) {l : Nat}
    (ht : storeTarget lbl ≠ some l) (hd : VDomO ks st'.1 l) : VDomO ks st.1 l :=
  have hg := (lstep_loses hnd h hf).ground
  ⟨hg.P ▸ hd.1, hg.usable hd.2.1, lstep_init_back h hf ht hd.2.2.1, hd.2.2.2⟩

/-! ## The domain invariant, family by family (B1.4.1.4, B1.4.5) -/

/-- **B1.4.1.4, B1.4.5**: a step of the instance of a family that `domFam` treats preserves the
domain invariant, under the deferred effect `obsD`. No premise on the stored authorities is
needed: the presence of a stored authority does not enter `VDomO`. Fragment: every type contract,
every representation `rep`; every request but the frame entry, the allocation, the context
creations and the transfer; well-formed states (C20). -/
theorem step_vinvO {rep : Nat → Nat} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K T (obsD ks rep) r c o st st')
    (hfam : domFam (eLabel r c o.1) ≠ .other) (hwf : ConcurrentWF st.1.1)
    (hv : VInvO ks st.1.1 st.2) : VInvO ks st'.1.1 st'.2 := by
  have hnd := hwf.1.nodup
  have keeps : ∀ {r : EReq} {o : OObs ks K r} {st' : EState},
      ObsStep ks L K T (obsD ks rep) r c o st st' →
      r.Deferred = false → (∀ l, r.written o.1 l = none) → domFam (eLabel r c o.1) = .keeps →
      VInvO ks st'.1.1 st'.2 :=
    fun h hr hw hf => vinvO_of_writeAcc h hr
      ⟨fun l w hl => (by rw [hw l] at hl; cases hl),
        fun l _ => (lstep_keeps h.2.1 hf).vdomO l⟩ hv
  have loses : ∀ {r : EReq} {o : OObs ks K r} {st' : EState},
      ObsStep ks L K T (obsD ks rep) r c o st st' →
      r.Deferred = true → domFam (eLabel r c o.1) = .loses → VInvO ks st'.1.1 st'.2 :=
    fun {r o st'} h hr hf => (vinvO_iff_entryCovered h hr hv).2
      (entryCoveredO_of_noEntry fun l hd hs =>
        lstep_noEntry hnd h.2.1 hf ((storedIn_none_iff r c o.1 st.1 l).1 hs) hd)
  have write : ∀ {r : EReq} {o : OObs ks K r} {st' : EState} {a : Nat} {ls : List Nat},
      ObsStep ks L K T (obsD ks rep) r c o st st' → r.Deferred = false →
      opStepC ks.toK (.writeShared a ls) c st.1.1 (.ok st'.1.1) →
      (∀ l, r.written o.1 l ≠ none ↔ l ∈ ls) → VInvO ks st'.1.1 st'.2 :=
    fun h hr hk hw =>
      have hsl := writeShared_set hk
      vinvO_of_write h hr hsl.1 hsl.2 (opStepC_live hk) hw hwf.2 hv
  cases r with
  | kernel op w =>
    cases op with
    | derive src region m => exact keeps h rfl (fun _ => rfl) rfl
    | split src rs => exact keeps h rfl (fun _ => rfl) rfl
    | read a ls => exact keeps h rfl (fun _ => rfl) rfl
    | pin p => exact keeps h rfl (fun _ => rfl) rfl
    | unpin o => exact keeps h rfl (fun _ => rfl) rfl
    | depend q x => exact keeps h rfl (fun _ => rfl) rfl
    | release a => exact loses h rfl rfl
    | store a p => exact loses h rfl rfl
    | exit => exact loses h rfl rfl
    | endUse p => exact loses h rfl rfl
    | free p auth => exact loses h rfl rfl
    | write a ls =>
      have hk := lstep_kernel h.2.1
      obtain ⟨hs, hl⟩ := write_set hk
      exact vinvO_of_write h rfl hs hl (opStepC_live hk) (fun _ => ite_some_ne_none) hwf.2 hv
    | writeShared a ls =>
      exact write h rfl (lstep_kernel h.2.1) fun _ => ite_some_ne_none
    | transfer src dst => exact absurd rfl hfam
    | enter ps ls => exact absurd rfl hfam
    | alloc pr ow ls => exact absurd rfl hfam
  | spawn ps ls => exact absurd rfl hfam
  | spawnVal ps ls vs => exact absurd rfl hfam
  | terminate => exact loses h rfl rfl
  | join d => exact keeps h rfl (fun _ => rfl) rfl
  | deriveSync g => exact loses h rfl rfl
  | newMutex g => exact loses h rfl rfl
  | acquire i => exact loses h rfl rfl
  | unlock i => exact loses h rfl rfl
  | resetLock i => exact loses h rfl rfl
  | newArena sto i => exact loses h rfl rfl
  | issue a region dst => exact loses h rfl rfl
  | reset a => exact loses h rfl rfl
  | readShared a l ord => exact keeps h rfl (fun _ => rfl) rfl
  | store a region ord w =>
    exact write h rfl (lstep_writeShared h.2.1) fun _ => ite_some_ne_none
  | rmw a l ord f =>
    exact write h rfl (lstep_writeShared h.2.1)
      fun _ => ite_some_ne_none.trans List.mem_singleton.symm
  | cas a l succ fail e rep' =>
    obtain ⟨⟨⟨v, b⟩, ho⟩, os⟩ := o
    cases b with
    | false =>
      have e' : st'.1.1 = st.1.1 := lstep_cas_failure h.2.1
      refine vinvO_of_writeAcc h rfl ⟨fun l' w hl => ?_, fun l' _ => by rw [e']⟩ hv
      have hl' : (if l' = l ∧ false = true then some rep' else none) = some w := hl
      simp at hl'
    | true =>
      have hw : ∀ l', (if l' = l ∧ true = true then some rep' else none) ≠ none ↔ l' ∈ [l] :=
        fun l' => ite_some_ne_none.trans
          ⟨fun x => List.mem_singleton.2 x.1, fun x => ⟨List.mem_singleton.1 x, rfl⟩⟩
      exact write h rfl (lstep_cas_success h.2.1) hw

/-! ## Frame entry, allocation, context creation (Spec 1 §71, §72; C4) -/

section Fresh

open PreservationAux

/-- Usability is read on the view of a live context as on the flat state (Spec 1 §40; C2). -/
theorem view_usable_iff {s : SC} {c q : Nat} (hcl : s.Live c) :
    (s.view c).Usable q ↔ s.flat.Usable q :=
  usable_mem_congr (t := s.flat) (F' := (s.view c).F) fun _ => SC.mem_view_F hcl

/-- The domain after the effect of O6 on the view of `c` with a fresh frame added to the frame
structure (Spec 1 §72 `ok` effect; C4): the locals are `Uninit`, and a former place is a usable
`Init` leaf after exactly when it is before. -/
theorem push_vdomO {s : SC} {c top : Nat} {ps : List Nat} {ls : LocalShape} {C' : List Ctx}
    (hfr : FramesC s) (hw : WF3 s.flat) (hcl : s.Live c) (hsh : ShapeOK s.P.length ls.toShape)
    (hpush : Push s { s.set (enterEff (s.view c) ps ls) with C := C' } top) (l : Nat) :
    VDomO ks ({ s.set (enterEff (s.view c) ps ls) with C := C' } : SC) l ↔ VDomO ks s l := by
  have hwv : WF3 (s.view c) := SC.wf3_view hfr hw hcl
  have hmem : ∀ f, f ∈ (enterEff (s.view c) ps ls).F ↔
      f ∈ ({ s.set (enterEff (s.view c) ps ls) with C := C' } : SC).frames := fun f => by
    rw [hpush.mem]
    show f ∈ s.nF :: (s.view c).F ↔ _
    rw [List.mem_cons, SC.mem_view_F hcl]
  have hU : ∀ q, ({ s.set (enterEff (s.view c) ps ls) with C := C' } : SC).flat.Usable q ↔
      (enterEff (s.view c) ps ls).Usable q := fun q =>
    usable_mem_congr (t := enterEff (s.view c) ps ls) fun f => (hmem f).symm
  constructor
  · intro hd
    have hi : (if s.P.length ≤ l then InitSt.uninit else s.I l) = .init := hd.2.2.1
    by_cases hl : s.P.length ≤ l
    · simp only [hl, ↓reduceIte] at hi
      cases hi
    · simp only [hl, ↓reduceIte] at hi
      have hlt : l < (s.view c).P.length := Nat.lt_of_not_le hl
      exact ⟨(Frames.enter_isLeaf_old (s := s.view c) hsh hlt).1 hd.1,
        (view_usable_iff hcl).1 (Frames.enter_usable_back hwv ((hU l).1 hd.2.1) hlt), hi,
        hd.2.2.2⟩
  · intro hd
    have hlt : l < (s.view c).P.length := hd.2.1.lt
    refine ⟨(Frames.enter_isLeaf_old (s := s.view c) hsh hlt).2 hd.1,
      (hU l).2 (Frames.enter_usable_old ((view_usable_iff hcl).2 hd.2.1)), ?_, hd.2.2.2⟩
    have hl : ¬ s.P.length ≤ l := Nat.not_le.2 hlt
    show (if s.P.length ≤ l then InitSt.uninit else s.I l) = .init
    simp only [hl, ↓reduceIte]
    exact hd.2.2.1

/-- `enterFrame` keeps the domain (Spec 1 §72 `ok` effect), on well-formed states (C20). -/
theorem enter_vdomO {s s' : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}
    (hwf : ConcurrentWF s) (h : opStepC ks.toK (.enter ps ls) c s (.ok s')) (l : Nat) :
    VDomO ks s' l ↔ VDomO ks s l := by
  have h' : Guarded (EnterPreC s c ps ls) (enterEffC s c ps ls) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  exact push_vdomO hwf.1 hwf.2 (opStepC_live h) hp.localsOK (enter_push hwf.1 hp.callerLive) l

/-- `spawn` without transmitted value keeps the domain (C4 effect), on well-formed states
(C20). -/
theorem spawn_vdomO {s s' : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}
    (hwf : ConcurrentWF s) (h : SpawnStep s c ps ls (.ok s')) (l : Nat) :
    VDomO ks s' l ↔ VDomO ks s l := by
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
  exact push_vdomO hwf.1 hwf.2 (spawnStep_live h) hp.localsOK (spawn_push hwf.1 hp.creatorLive) l

/-- `alloc` keeps the domain (Spec 1 §71 `ok` outcome): the leaves of the new storage root are
`Uninit`. On well-formed states (C20). -/
theorem alloc_vdomO {s s' : SC} {c pr ow : Nat} {ls : LocalShape} (hwf : ConcurrentWF s)
    (h : opStepC ks.toK (.alloc pr ow ls) c s (.ok s')) (l : Nat) :
    VDomO ks s' l ↔ VDomO ks s l := by
  have hcl := opStepC_live h
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : AllocStep ks.toK pr ow ls (s.view c) (.ok t) := hR
  have hwv : WF3 (s.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  cases hR' with
  | ok hst _ =>
    have hU : ∀ q, (s.set (allocEff (s.view c) ow ls)).flat.Usable q ↔
        (allocEff (s.view c) ow ls).Usable q := fun q =>
      set_usable (t := allocEff (s.view c) ow ls) fun _ => SC.mem_view_F hcl
    constructor
    · intro hd
      have hi : (if s.P.length ≤ l then InitSt.uninit else s.I l) = .init := hd.2.2.1
      by_cases hl : s.P.length ≤ l
      · simp only [hl, ↓reduceIte] at hi
        cases hi
      · simp only [hl, ↓reduceIte] at hi
        have hlt : l < (s.view c).P.length := Nat.lt_of_not_le hl
        exact ⟨(Alloc.isLeaf_old (s := s.view c) (ow := ow) hst.shapeOK hlt).1 hd.1,
          (view_usable_iff hcl).1 (Alloc.usable_back hwv ((hU l).1 hd.2.1) hlt), hi, hd.2.2.2⟩
    · intro hd
      have hlt : l < (s.view c).P.length := hd.2.1.lt
      refine ⟨(Alloc.isLeaf_old (s := s.view c) (ow := ow) hst.shapeOK hlt).2 hd.1,
        (hU l).2 (Alloc.usable_old ((view_usable_iff hcl).2 hd.2.1)), ?_, hd.2.2.2⟩
      have hl : ¬ s.P.length ≤ l := Nat.not_le.2 hlt
      show (if s.P.length ≤ l then InitSt.uninit else s.I l) = .init
      simp only [hl, ↓reduceIte]
      exact hd.2.2.1

end Fresh

/-- The inherited operation of a `spawn` step without transmitted value (C4). -/
theorem lstep_spawn {st st' : RefState} {c : Nat} {ps : List Nat} {ls : LocalShape}
    (h : LStep ks L (.spawn c ps ls) st st') : SpawnStep st.1 c ps ls (.ok st'.1) := by
  cases h with
  | spawn hk => exact hk

/-- A request that is not deferred, writes nothing and whose step keeps the domain preserves the
domain invariant (B1.4.1.4). -/
theorem vinvO_of_same_dom {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hw : ∀ l, r.written o.1 l = none)
    (hd : ∀ l, VDomO ks st'.1.1 l ↔ VDomO ks st.1.1 l) (hv : VInvO ks st.1.1 st.2) :
    VInvO ks st'.1.1 st'.2 :=
  vinvO_of_writeAcc h hr ⟨fun l w hl => (by rw [hw l] at hl; cases hl), fun l _ => hd l⟩ hv

/-- **B1.4.1.4; Spec 1 §71, §72; C4**: the frame entry, the allocation and the context creation
without transmitted value preserve the domain invariant: they are not deferred, write nothing,
and their step keeps the domain. Fragment: every type contract, every deferred effect;
well-formed states (C20). -/
theorem step_vinvO_fresh {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st') (hwf : ConcurrentWF st.1.1)
    (hr : (∃ ps ls w, r = .kernel (.enter ps ls) w) ∨
      (∃ pr ow ls w, r = .kernel (.alloc pr ow ls) w) ∨ ∃ ps ls, r = .spawn ps ls)
    (hv : VInvO ks st.1.1 st.2) : VInvO ks st'.1.1 st'.2 := by
  rcases hr with ⟨ps, ls, w, rfl⟩ | ⟨pr, ow, ls, w, rfl⟩ | ⟨ps, ls, rfl⟩
  · exact vinvO_of_same_dom h rfl (fun _ => rfl) (enter_vdomO hwf (lstep_kernel h.2.1)) hv
  · exact vinvO_of_same_dom h rfl (fun _ => rfl) (alloc_vdomO hwf (lstep_kernel h.2.1)) hv
  · exact vinvO_of_same_dom h rfl (fun _ => rfl) (spawn_vdomO hwf (lstep_spawn h.2.1)) hv

/-! ## Transfer (Spec 1 §63; B1.4.5) -/

/-- **Named premise of the transfers** (B1.4.5; Spec 1 §63.2): the leaves that the transfer of
`src` to `dst` puts in correspondence have the same content regime, observed or not, and the
same declared type. The request of a transfer has no observation: nothing in the instance
relates the regimes or the types of the two leaves. -/
def HXfer (ks : KShared) (K : TyContract) (P : List Place) (src dst : Nat) : Prop :=
  ∀ l ∈ footprint P src, OptP (corr P src dst l)
    (fun l' => (Observed ks l ↔ Observed ks l') ∧ K.tyOf l = K.tyOf l') True

instance (ks : KShared) (K : TyContract) [DecidableEq K.Ty] (P : List Place) (src dst : Nat) :
    Decidable (HXfer ks K P src dst) := by
  unfold HXfer; infer_instance

/-- The two parts of `HXfer` at a pair of corresponding leaves. -/
theorem HXfer.at {K' : TyContract} {P : List Place} {src dst l l' : Nat}
    (h : HXfer ks K' P src dst) (hl : l ∈ footprint P src) (hc : corr P src dst l = some l') :
    (Observed ks l ↔ Observed ks l') ∧ K'.tyOf l = K'.tyOf l' := by
  have h1 := h l hl
  rw [hc] at h1
  exact h1

/-- The source leaf of a leaf of the destination of an `ok` transfer (Spec 1 §63.2, `SameShape`):
`xferSource` finds a leaf of the source that corresponds to it. -/
theorem transfer_source {s : SC} {c src dst l : Nat} (hp : TransferPreC ks.toK s c src dst)
    (hl : l ∈ footprint s.P dst) :
    ∃ l₀, ((footprint s.P src).find? fun l' => decide (corr s.P src dst l' = some l)) = some l₀ ∧
      l₀ ∈ footprint s.P src ∧ corr s.P src dst l₀ = some l := by
  obtain ⟨hlt, hleaf, hpart⟩ := mem_footprint.1 hl
  obtain ⟨r, hr, hrs, hcr⟩ := hp.sameShape.2 l (List.mem_range.2 hlt) hpart
  have hk := hp.sameShape.1 r hr hrs
  have hcr' : corr (s.view c).P src dst r = some l := hcr
  rw [hcr'] at hk
  have hk' : (kids s.P l).length = (kids s.P r).length := hk
  rw [kids_nil_iff.2 hleaf] at hk'
  have hrleaf : isLeaf s.P r := kids_nil_iff.1 (List.eq_nil_of_length_eq_zero hk'.symm)
  have hrm : r ∈ footprint s.P src := mem_footprint.2 ⟨List.mem_range.1 hr, hrleaf, hrs⟩
  cases hf : (footprint s.P src).find? fun l' => decide (corr s.P src dst l' = some l) with
  | none =>
    have h1 := List.find?_eq_none.1 hf r hrm
    exact absurd (decide_eq_true hcr) h1
  | some l₀ =>
    have h2 : decide (corr s.P src dst l₀ = some l) = true :=
      List.find?_some (p := fun l' => decide (corr s.P src dst l' = some l)) hf
    exact ⟨l₀, rfl, List.mem_of_find?_eq_some hf, of_decide_eq_true h2⟩

/-- **Spec 1 §63 `ok` effect; B1.4.5**: an `ok` transfer satisfies `EntryCoveredO` under `HXfer`
and the domain invariant: the only leaves that enter the domain are the leaves of the
destination that are not observed, and each has for source a leaf of the domain, usable, `Init`
(§63.3) and of the same regime. The leaves of the source leave the domain (`Moved`). On
well-formed states (C20). -/
theorem transfer_entryCovered {K' : TyContract} {s s' : SC} {x x' : SyncReg × ArenaReg}
    {V : VStore} {c src dst : Nat} {w : KWritten (.transfer src dst)} (hwf : ConcurrentWF s)
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) (hx : HXfer ks K' s.P src dst)
    (hv : VInvO ks s V) : EntryCoveredO ks (.kernel (.transfer src dst) w) (s, x) (s', x') V := by
  have hcl := opStepC_live h
  have h' : Guarded (TransferPreC ks.toK s c src dst) (transferEffC s c src dst) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  have hwv : WF3 (s.view c) := SC.wf3_view hwf.1 hwf.2 hcl
  intro l hd' hnd _
  have hleaf : isLeaf s.P l := (SyncPreserveAux.transfer_isLeaf (s.view c) src dst l).1 hd'.1
  have hus : s.flat.Usable l := (view_usable_iff hcl).1 (transfer_usable_back hwv hp.srcUsable
    ((PreservationAux.set_usable (t := transferEff (s.view c) src dst)
      fun _ => SC.mem_view_F hcl).1 hd'.2.1))
  have hI : (if l ∈ footprint s.P dst then InitSt.init
      else if l ∈ footprint s.P src then .moved else s.I l) = .init := hd'.2.2.1
  by_cases hdst : l ∈ footprint s.P dst
  · obtain ⟨l₀, hf, hm, hc₀⟩ := transfer_source hp hdst
    obtain ⟨_, hl₀, hp₀⟩ := mem_footprint.1 hm
    have hd₀ : VDomO ks s l₀ :=
      ⟨hl₀, usable_of_partOf hwf.2 (l₀ + 1) l₀ src (Nat.lt_succ_self _) hp₀
          ((view_usable_iff hcl).1 hp.srcUsable),
        hp.srcInit l₀ hm, fun ho => hd'.2.2.2 ((hx.at hm hc₀).1.1 ho)⟩
    show ((((footprint s.P src).find? fun l' => decide (corr s.P src dst l' = some l))).bind
      V).isSome = true
    rw [hf]
    exact (hv l₀).2 hd₀
  · simp only [hdst, ↓reduceIte] at hI
    by_cases hsrc : l ∈ footprint s.P src
    · simp only [hsrc, ↓reduceIte] at hI
      cases hI
    · simp only [hsrc, ↓reduceIte] at hI
      exact absurd ⟨hleaf, hus, hI, hd'.2.2.2⟩ hnd

/-- **B1.4.5; Spec 1 §63**: a transfer preserves the domain invariant under `HXfer`. Fragment:
every type contract, every representation `rep`; well-formed states (C20). -/
theorem step_vinvO_transfer {K' : TyContract} {rep : Nat → Nat} {c src dst : Nat}
    {w : KWritten (.transfer src dst)} {o : OObs ks K (.kernel (.transfer src dst) w)}
    {st st' : EState}
    (h : ObsStep ks L K T (obsD ks rep) (.kernel (.transfer src dst) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : HXfer ks K' st.1.1.P src dst)
    (hv : VInvO ks st.1.1 st.2) : VInvO ks st'.1.1 st'.2 :=
  (vinvO_iff_entryCovered h rfl hv).2
    (transfer_entryCovered (x := st.1.2) (x' := st'.1.2) hwf (lstep_kernel h.2.1) hx hv)

/-! ## Every request but the by-value context creation (B1.4.1.4, B1.4.5) -/

/-- The condition on a request for the domain invariant: `HXfer` for a transfer; the by-value
context creation is not treated; no condition for any other request. -/
def DomReqO (ks : KShared) (K' : TyContract) : EReq → SC → Prop
  | .kernel (.transfer src dst) _, s => HXfer ks K' s.P src dst
  | .spawnVal .., _ => False
  | _, _ => True

instance (ks : KShared) (K' : TyContract) [DecidableEq K'.Ty] (r : EReq) (s : SC) :
    Decidable (DomReqO ks K' r s) := by
  cases r with
  | kernel op w => cases op <;> unfold DomReqO <;> infer_instance
  | _ => unfold DomReqO <;> infer_instance

/-- **B1.4.1.4, B1.4.5**: every step of the instance preserves the domain invariant, for every
request but the by-value context creation, under `HXfer` for a transfer and no premise for the
other requests. For the by-value context creation, `vinvO_iff_entryCovered` states the condition
that remains. Fragment: every type contract, the deferred effect `obsD` of every representation;
well-formed states (C20). -/
theorem step_vinvO_all {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState} (h : ObsStep ks L K T (obsD ks rep) r c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : DomReqO ks K' r st.1.1) (hv : VInvO ks st.1.1 st.2) :
    VInvO ks st'.1.1 st'.2 := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst => exact step_vinvO_transfer h hwf hx hv
    | enter ps ls => exact step_vinvO_fresh h hwf (.inl ⟨ps, ls, w, rfl⟩) hv
    | alloc pr ow ls => exact step_vinvO_fresh h hwf (.inr (.inl ⟨pr, ow, ls, w, rfl⟩)) hv
    | _ => exact step_vinvO h (fun e => by cases e) hwf hv
  | spawn ps ls => exact step_vinvO_fresh h hwf (.inr (.inr ⟨ps, ls, rfl⟩)) hv
  | spawnVal ps ls vs => exact False.elim hx
  | _ => exact step_vinvO h (fun e => by cases e) hwf hv

/-! ## Along a run (B1.4.1.4) -/

/-- The condition on a step of a run for the domain invariant: `DomReqO` for an operation step,
in the configuration it starts from. -/
def DomStepO (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (K' : TyContract) (cfg : Config (obsInterface ks L K T D)) :
    StepLabel (obsInterface ks L K T D) → Prop
  | .op _ r _ _ => DomReqO ks K' r cfg.st.1.1
  | _ => True

instance (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV)
    (K' : TyContract) [DecidableEq K'.Ty] (cfg : Config (obsInterface ks L K T D))
    (l : StepLabel (obsInterface ks L K T D)) : Decidable (DomStepO ks L K T D K' cfg l) := by
  cases l <;> unfold DomStepO <;> infer_instance

/-- **B1.4.1.4**: along a run of the instance whose operation steps satisfy `DomReqO`, from a
state that satisfies the kernel invariant of the reference (C20) and the domain invariant, both
hold at the last configuration. The kernel invariant is that of `lstep_kInvCA`, under its
hypothesis on `DeclaredDisjoint`. Fragment: every type contract, the deferred effect `obsD`,
every result function, both readings of the scope of a trap; no by-value context creation. -/
theorem orun_vinvO {K' : TyContract} {rep : Nat → Nat}
    {P : RealParams (obsInterface ks L K T (obsD ks rep))}
    {R : ResultFn (obsInterface ks L K T (obsD ks rep))} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T (obsD ks rep))}
    {tr : List (StepLabel (obsInterface ks L K T (obsD ks rep)) ×
      Config (obsInterface ks L K T (obsD ks rep)))}
    (hdd : DDSound ks.toK) (h : ERun P R pol cfg tr cfg')
    (hg : StepsAll (DomStepO ks L K T (obsD ks rep) K') cfg tr)
    (hk : KInvCA cfg.st.1.1) (hv : VInvO ks cfg.st.1.1 cfg.st.2) :
    KInvCA cfg'.st.1.1 ∧ VInvO ks cfg'.st.1.1 cfg'.st.2 := by
  refine erun_inv (Inv := fun (st : EState) => KInvCA st.1.1 ∧ VInvO ks st.1.1 st.2)
    (fun cfg l cfg' hs hgl hi => ?_) h hg ⟨hk, hv⟩
  cases l with
  | ctl c => rw [estep_ctl_state hs id]; exact hi
  | fail c r o => rw [estep_ctl_state hs id]; exact hi
  | op c r o w =>
    have he : ObsStep ks L K T (obsD ks rep) r c o cfg.st cfg'.st := hs.op_state
    exact ⟨lstep_kInvCA hdd he.2.1 hi.1, step_vinvO_all he hi.1.1.1 hgl hi.2⟩

end Ern.ControlFlow
