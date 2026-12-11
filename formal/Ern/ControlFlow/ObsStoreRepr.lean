import Ern.ControlFlow.ObsStoreValid

/-!
# The passive representation of stored authorities along the steps

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.3 (P09). The design text is not normative; the frozen specifications prevail.

`StoredRepr` says that a leaf of the domain of the store that holds an active derived authority
`a` has the content `rep a`. This module states which steps preserve it, and under what.

* `lstep_storedBy_back`: after a step of a family that `domFam` treats, a leaf holds a stored
  authority only if it held it before, or if it is the leaf in which the step stores an
  authority (Spec 1 §65, §77).
* `lstep_stored_target`: the leaf in which a step stores an authority holds it afterwards.
* `SharedWriteFreeO`: the named premise that no inherited `writeShared` and no concurrent `store`
  writes a leaf that holds an active derived authority. The ordinary write has it as the second
  clause of its contract (Spec 1 §67.3); `TypeContracts` cannot carry it for the other writes.
* `step_storedRepr`: every step of a treated family preserves `StoredRepr`, under the write
  contract, `SharedWriteFreeO` and the uniqueness of the stored authority of a leaf.
* `step_storedUnique`: the same steps preserve the uniqueness, with no premise on the store:
  it is `lstep_unique`, a statement on the reference machine alone.

The transfer and the by-value context creation move a stored authority together with its leaf
(Spec 1 §63 `ok` effect); they are not treated here.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-! ## Stored authorities across a step (Spec 1 §60–§62, §65, §69, §70, §73, §76–§78) -/

/-- Stored authorities are read on the list of authorities only. -/
theorem storedBy_of_A {s s' : SC} (h : s'.A = s.A) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b := by
  unfold StoredBy at hb ⊢
  rw [← h]
  exact hb

/-- An authority stored after authorities held by frames were appended was stored before. -/
theorem storedBy_of_append {s s' : SC} {news : List Authority} (h : s'.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b := by
  obtain ⟨y, hy, hr⟩ := storedBy_iff.1 hb
  rw [h] at hy
  by_cases hlt : b < s.A.length
  · rw [List.getElem?_append_left hlt] at hy
    exact storedBy_iff.2 ⟨y, hy, hr⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hy
    exact absurd hr.2.2 (hn y (List.mem_of_getElem? hy) l)

/-- After an `ok` `store` of `a` into `p`, a stored authority was stored before in the same leaf,
or it is held by `p` (Spec 1 §65 `ok` effect). -/
theorem store_storedBy {c a p : Nat} {s s' : SC}
    (h : opStepC ks.toK (.store a p) c s (.ok s')) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b ∨ l = p := by
  have h' : Guarded (StorePreC s c a p) (storeEffC s c a p) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  have hd := hp.derivedHeld
  cases hy : (s.view c).A[a]? with
  | none => rw [hy] at hd; exact False.elim hd
  | some y =>
    have hy' : s.A[a]? = some y := hy
    have hA : (storeEffC s c a p).A = s.A.set a { y with holder := .place p } :=
      (storeEff_facts (p := p) hy).2.2.2
    by_cases hba : b = a
    · subst hba
      obtain ⟨z, hz, _, _, hh⟩ := storedBy_iff.1 hb
      rw [hA, List.getElem?_set_self (lt_of_getElem? hy')] at hz
      have e := Option.some.inj hz
      subst e
      exact .inr (Holder.place.inj hh).symm
    · refine .inl ?_
      unfold StoredBy at hb ⊢
      rw [hA, List.getElem?_set_ne (Ne.symm hba)] at hb
      exact hb

/-- The statement of `lstep_storedBy_back` for the inherited operations of the families `keeps`
and `loses`. -/
theorem kernel_storedBy_back {c : Nat} {op : KernelOp} {s s' : SC}
    (h : opStepC ks.toK op c s (.ok s'))
    (hf : domFam (.kernel c op) = .keeps ∨ domFam (.kernel c op) = .loses) {l b : Nat}
    (hb : StoredBy s' l b) : StoredBy s l b ∨ storeTarget (.kernel c op) = some l := by
  cases op with
  | derive src region m =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (DerivePre (s.view c) src region m) (deriveEff (s.view c) src region m)
        (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    exact .inl (storedBy_of_append
      (news := [⟨m, some src, region, .frame (s.view c).top, true⟩]) rfl
      (fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e) hb)
  | split src rs =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (SplitPre ks.toK (s.view c) src rs) (splitEff (s.view c) src rs)
        (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    refine .inl (storedBy_of_append
      (news := rs.map fun r => ⟨.modify, some src, r, .frame (s.view c).top, true⟩) rfl
      (fun y hy p => ?_) hb)
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hy
    exact fun e => by cases e
  | read a ls =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (Read3Pre (s.view c) a ls) (s.view c) (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    exact .inl (storedBy_of_A (s' := s.set (s.view c)) rfl hb)
  | pin p =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (PinPre (s.view c) p) (pinEff (s.view c) p) (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    exact .inl (storedBy_of_A (s' := s.set (pinEff (s.view c) p)) rfl hb)
  | unpin o =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (UnpinPre ks.toK (s.view c) o) (unpinEff (s.view c) o) (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    exact .inl (storedBy_of_A (s' := s.set (unpinEff (s.view c) o)) rfl hb)
  | depend q x =>
    have h' : Guarded (DependPreC s c q x) (dependEffC s c q x) (.ok s') := h
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h'
    exact .inl (storedBy_of_A (s' := dependEffC s c q x) rfl hb)
  | release a =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (ReleasePre (s.view c) a) (releaseEff (s.view c) a) (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    exact .inl (storedBy_of_deact (s := s) (s' := s.set (releaseEff (s.view c) a))
      (deact_release (s.view c) a) hb)
  | store a p =>
    rcases store_storedBy h hb with h1 | h1
    · exact .inl h1
    · exact .inr (by rw [h1]; rfl)
  | exit =>
    have h' : Guarded (ExitPreC ks.toK s c) (exitEffC s c) (.ok s') := h
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h'
    exact .inl (storedBy_of_deact (s := s) (s' := exitEffC s c)
      (deact_exit (s.view c) (s.view c).F.tail) hb)
  | endUse p =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (EndUsePre ks.toK (s.view c) p) (endUseEff (s.view c) p) (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    refine .inl (storedBy_of_deact (s := s) (s' := s.set (endUseEff (s.view c) p))
      (Deact.trans ?_ (deact_cleanup _)) hb)
    exact deact_map fun y => by
      split
      · exact ⟨rfl, fun h => (by cases h), fun h => h⟩
      · exact ⟨rfl, fun h => h, fun h => h⟩
  | free p auth =>
    obtain ⟨t, hR, rfl⟩ := viewStep_ok h
    have hR' : Guarded (FreePre ks.toK (s.view c) p auth) (freeEff (s.view c) p) (.ok t) := hR
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
    refine .inl (storedBy_of_deact (s := s) (s' := s.set (freeEff (s.view c) p))
      (Deact.trans ?_ (deact_cleanup _)) hb)
    exact deact_map fun y => by
      split
      · exact ⟨rfl, fun h => (by cases h), fun h => h⟩
      · exact ⟨rfl, fun h => h, fun h => h⟩
  | write a ls => rcases hf with hf | hf <;> cases hf
  | writeShared a ls => rcases hf with hf | hf <;> cases hf
  | transfer src dst => rcases hf with hf | hf <;> cases hf
  | enter ps ls => rcases hf with hf | hf <;> cases hf
  | alloc pr ow ls => rcases hf with hf | hf <;> cases hf

/-- **Spec 1 §60–§62, §65, §69, §70, §73, §76–§78; C7, C13–C18**: after a step of a family that
`domFam` treats, a leaf holds a stored authority only if it held it before the step, or if it is
the leaf in which the step stores an authority. -/
theorem lstep_storedBy_back {st st' : RefState} {lbl : Label} (h : LStep ks L lbl st st')
    (hf : domFam lbl ≠ .other) {l b : Nat} (hb : StoredBy st'.1 l b) :
    StoredBy st.1 l b ∨ storeTarget lbl = some l := by
  cases hd : domFam lbl with
  | other => exact absurd hd hf
  | writes =>
    rcases lstep_writes h hd with e | ⟨c, ls, _, e, _⟩
    · rw [e] at hb
      exact .inl hb
    · rw [e] at hb
      exact .inl (storedBy_of_A (s' := st.1.set (write3Eff (st.1.view c) ls)) rfl hb)
  | keeps =>
    cases lbl with
    | kernel c op => exact kernel_storedBy_back (lstep_kernel h) (.inl hd) hb
    | join c d =>
      cases h with
      | join hk => cases hk with
        | ok _ _ => exact .inl hb
    | readShared c a l' ord v =>
      cases h with
      | readShared _ => exact .inl hb
    | _ => cases hd
  | loses =>
    cases lbl with
    | kernel c op => exact kernel_storedBy_back (lstep_kernel h) (.inr hd) hb
    | terminate c =>
      cases h with
      | @terminate s s' reg ar c hk =>
        have hk' : Guarded (TermPre ks.toK s c) (termEffC s c) (.ok s') := hk
        obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
        exact .inl (storedBy_of_deact (s := s) (s' := termEffC s c)
          (deact_exit (s.view c) (s.view c).F.tail) hb)
    | issue c a region dst =>
      cases h with
      | @issue s reg ar c i region dst st' hk =>
        obtain ⟨E, s₁, -, -, -, hsp, hsto, -⟩ := issueStepC_ok hk
        rcases store_storedBy hsto hb with h1 | h1
        · rcases kernel_storedBy_back hsp (.inl rfl) h1 with h2 | h2
          · exact .inl h2
          · cases h2
        · exact .inr (by rw [h1]; rfl)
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
          have e : st' = (s.set s₂, ar.set a (Arena.resetMeta (s.view c) E)) :=
            Outcome3.ok.inj ho
          subst e
          obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hder
          obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hrel
          have h1 : StoredBy (s.set (deriveEff (s.view c) E.internal
              (footprint (s.view c).P E.storage) .modify)) l b :=
            storedBy_of_deact
              (s := s.set (deriveEff (s.view c) E.internal
                (footprint (s.view c).P E.storage) .modify))
              (s' := s.set (releaseEff (deriveEff (s.view c) E.internal
                (footprint (s.view c).P E.storage) .modify) (s.view c).A.length))
              (deact_release _ _) hb
          exact .inl (storedBy_of_append
            (news := [⟨.modify, some E.internal, footprint (s.view c).P E.storage,
              .frame (s.view c).top, true⟩]) rfl
            (fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e) h1)
    | deriveSync c g =>
      cases h with
      | @deriveSync s s' reg ar c g hk =>
        have hk' : Guarded (DeriveSyncPre (libKC ks L) reg s c g) (deriveSyncEff s c g)
            (.ok s') := hk
        obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
        exact .inl (storedBy_of_append (s' := deriveSyncEff s c g)
          (news := [⟨.modify, some g, (s.view c).afp g, .frame (s.view c).top, true⟩]) rfl
          (fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e) hb)
    | newMutex c g =>
      cases h with
      | @newMutex s reg ar c g st' hk =>
        obtain ⟨_, rfl⟩ := hk
        exact .inl hb
    | acquire c i =>
      cases h with
      | @acquire s reg ar c i st' hk =>
        obtain ⟨e, _, _, _, rfl⟩ := hk
        exact .inl (storedBy_of_append (s' := deriveSyncEff s c e.guarded)
          (news := [⟨.modify, some e.guarded, (s.view c).afp e.guarded,
            .frame (s.view c).top, true⟩]) rfl
          (fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e) hb)
    | unlock c i =>
      cases h with
      | @unlock s reg ar c i st' hk =>
        obtain ⟨e, g, _, _, _, _, _, _, rfl⟩ := hk
        exact .inl (storedBy_of_deact (s := s) (s' := s.set (releaseEff (s.view c) g))
          (deact_release (s.view c) g) hb)
    | resetLock c i =>
      cases h with
      | @resetLock s reg ar c i st' hk =>
        obtain ⟨e, _, _, _, _, _, rfl⟩ := hk
        exact .inl hb
    | newArena c sto i =>
      cases h with
      | @newArena s reg ar c sto i st' hk =>
        have hk' : Guarded (NewArenaPreC s reg ar c sto i)
          (s, ar ++ [⟨sto, i, footprint s.P sto, []⟩]) (.ok st') := hk
        obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
        exact .inl hb
    | _ => cases hd

/-- **Spec 1 §65, §77**: the leaf in which the step of a request stores an authority holds it
after the step: the target of an O8 `store`, and the destination of an `issue`, which holds the
fresh block authority. -/
theorem lstep_stored_target {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : RefState}
    (h : LStep ks L (eLabel r c o) st st') {l a : Nat} (hs : storedIn r st l = some a) :
    StoredBy st'.1 l a := by
  cases r with
  | kernel op w =>
    cases op with
    | store a' p =>
      have hs' : (if l = p then some a' else none) = some a := hs
      by_cases hl : l = p
      · simp only [hl, ↓reduceIte, Option.some.injEq] at hs'
        subst hs' hl
        exact (store_loses (lstep_kernel h)).2
      · simp [hl] at hs'
    | _ => cases hs
  | issue i region dst =>
    have hs' : (if l = dst then some st.1.A.length else none) = some a := hs
    by_cases hl : l = dst
    · simp only [hl, ↓reduceIte, Option.some.injEq] at hs'
      subst hs' hl
      obtain ⟨-, -, E, -, hy⟩ := issue_result h
      exact storedBy_iff.2 ⟨_, hy, rfl, fun e => (by cases e), rfl⟩
    · simp [hl] at hs'
  | _ => cases hs

/-! ## The premise on the shared writes (Spec 1 §68.3; B1.4.3) -/

/-- **Named premise of the shared writes** (Spec 1 §68.3; B1.4.3): no inherited `writeShared` and
no concurrent `store` writes a leaf that holds an active derived authority. The ordinary write has
this condition as the second clause of its contract (Spec 1 §67.3); the contracts of
`TypeContracts` read O9 and O10 only and cannot carry it for O11 and the concurrent `store`. An
RMW and a successful CAS need no premise: the reference accepts them on `Atomic` leaves only,
which are outside the domain of the store. -/
def SharedWriteFreeO : EReq → SC → Prop
  | .kernel (.writeShared _ ls) _, s => ∀ l ∈ ls, ¬ StoredAccess s l
  | .store _ region _ _, s => ∀ l ∈ region, ¬ StoredAccess s l
  | _, _ => True

instance (r : EReq) (s : SC) : Decidable (SharedWriteFreeO r s) := by
  cases r with
  | kernel op w => cases op <;> unfold SharedWriteFreeO <;> infer_instance
  | _ => unfold SharedWriteFreeO <;> infer_instance

/-- Under the write contract of `obsContracts` and `SharedWriteFreeO`, no leaf outside the observed
leaves that a successful step writes holds an active derived authority (Spec 1 §67.3, §68.3). -/
theorem written_free {K' : TyContract} {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K (obsContracts ks K') D r c o st st')
    (hfree : SharedWriteFreeO r st.1.1) (l : Nat) (hw : r.written o.1 l ≠ none)
    (hob : ¬ Observed ks l) : ¬ StoredAccess st.1.1 l := by
  cases r with
  | kernel op wv =>
    cases op with
    | write a ls => exact h.1.2 l (ite_some_ne_none.1 hw)
    | writeShared a ls => exact hfree l (ite_some_ne_none.1 hw)
    | _ => exact absurd rfl hw
  | store a region ord wv => exact hfree l (ite_some_ne_none.1 hw)
  | rmw a l' ord f =>
    have hl : l = l' := ite_some_ne_none.1 hw
    subst hl
    exact absurd (.inl (atomic_of_rmw h.2.1)) hob
  | cas a l' su fa e rep =>
    obtain ⟨⟨⟨v, b⟩, ho⟩, os⟩ := o
    cases b with
    | false =>
      have hw' : (if l = l' ∧ false = true then some rep else none) ≠ none := hw
      simp at hw'
    | true =>
      have hw' : (if l = l' ∧ true = true then some rep else none) ≠ none := hw
      have hl : l = l' := (ite_some_ne_none.1 hw').1
      subst hl
      exact absurd (.inl (atomic_of_cas h.2.1)) hob
  | _ => exact absurd rfl hw

/-! ## The domain at a leaf that a step does not write (B1.4.1.4) -/

/-- A request that is not deferred stores no authority. -/
theorem storedIn_of_not_deferred {r : EReq} (hr : r.Deferred = false) (s : RefState) (l : Nat) :
    storedIn r s l = none := by
  cases r with
  | kernel op w => cases op <;> first | rfl | cases hr
  | _ => first | rfl | cases hr

/-- A deferred request of a family that `domFam` treats is of a family `loses`. -/
theorem deferred_loses {r : EReq} {c : Nat} {o : EObs ks K r} (hr : r.Deferred = true)
    (hf : domFam (eLabel r c o) ≠ .other) : domFam (eLabel r c o) = .loses := by
  cases r with
  | kernel op w => cases op <;> first | rfl | exact absurd rfl hf | cases hr
  | _ => first | rfl | exact absurd rfl hf | cases hr

/-- **B1.4.1.4**: the step of a request that is not deferred, of a family that `domFam` treats,
satisfies `WriteAccO`. Fragment: every type contract, every deferred effect; well-formed states
(C20). -/
theorem step_writeAccO {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hfam : domFam (eLabel r c o.1) ≠ .other) (hwf : ConcurrentWF st.1.1) :
    WriteAccO ks r o st.1.1 st'.1.1 := by
  have keeps : ∀ {r : EReq} {o : OObs ks K r} {st' : EState},
      ObsStep ks L K T D r c o st st' → (∀ l, r.written o.1 l = none) →
      domFam (eLabel r c o.1) = .keeps → WriteAccO ks r o st.1.1 st'.1.1 :=
    fun h hw hf => ⟨fun l w hl => (by rw [hw l] at hl; cases hl),
      fun l _ => (lstep_keeps h.2.1 hf).vdomO l⟩
  have write : ∀ {r : EReq} {o : OObs ks K r} {st' : EState} {a : Nat} {ls : List Nat},
      opStepC ks.toK (.writeShared a ls) c st.1.1 (.ok st'.1.1) →
      (∀ l, r.written o.1 l ≠ none ↔ l ∈ ls) → WriteAccO ks r o st.1.1 st'.1.1 :=
    fun hk hw => by
      have hsl := writeShared_set hk
      rw [hsl.1]
      exact writeAccO_write hw fun l hm => leaf_usable_of hwf.2 (opStepC_live hk) (hsl.2 l hm)
  cases r with
  | kernel op w =>
    cases op with
    | derive src region m => exact keeps h (fun _ => rfl) rfl
    | split src rs => exact keeps h (fun _ => rfl) rfl
    | read a ls => exact keeps h (fun _ => rfl) rfl
    | pin p => exact keeps h (fun _ => rfl) rfl
    | unpin o => exact keeps h (fun _ => rfl) rfl
    | depend q x => exact keeps h (fun _ => rfl) rfl
    | write a ls =>
      have hk := lstep_kernel h.2.1
      obtain ⟨hs, hl⟩ := write_set hk
      rw [hs]
      exact writeAccO_write (fun _ => ite_some_ne_none)
        fun l hm => leaf_usable_of hwf.2 (opStepC_live hk) (hl l hm)
    | writeShared a ls => exact write (lstep_kernel h.2.1) fun _ => ite_some_ne_none
    | transfer src dst => cases hr
    | enter ps ls => exact absurd rfl hfam
    | alloc pr ow ls => exact absurd rfl hfam
    | release a => cases hr
    | store a p => cases hr
    | exit => cases hr
    | endUse p => cases hr
    | free p auth => cases hr
  | spawn ps ls => exact absurd rfl hfam
  | join d => exact keeps h (fun _ => rfl) rfl
  | readShared a l ord => exact keeps h (fun _ => rfl) rfl
  | store a region ord w => exact write (lstep_writeShared h.2.1) fun _ => ite_some_ne_none
  | rmw a l ord f =>
    exact write (lstep_writeShared h.2.1) fun _ => ite_some_ne_none.trans List.mem_singleton.symm
  | cas a l succ fail e rep' =>
    obtain ⟨⟨⟨v, b⟩, ho⟩, os⟩ := o
    cases b with
    | false =>
      have e' : st'.1.1 = st.1.1 := lstep_cas_failure h.2.1
      refine ⟨fun l' w hl => ?_, fun l' _ => by rw [e']⟩
      have hl' : (if l' = l ∧ false = true then some rep' else none) = some w := hl
      simp at hl'
    | true =>
      have hw : ∀ l', (if l' = l ∧ true = true then some rep' else none) ≠ none ↔ l' ∈ [l] :=
        fun l' => ite_some_ne_none.trans
          ⟨fun x => List.mem_singleton.2 x.1, fun x => ⟨List.mem_singleton.1 x, rfl⟩⟩
      exact write (lstep_cas_success h.2.1) hw
  | _ => cases hr

/-! ## The passive representation, family by family (B1.4.3, P09) -/

/-- **B1.4.3, P09; Spec 1 §65, §67.3, §68.3, §82.3**: a step of the instance of a family that
`domFam` treats preserves the passive representation of the stored authorities, under the
deferred effect `obsD`, the write contract of `obsContracts`, the premise `SharedWriteFreeO`
and the uniqueness of the stored authority of a leaf. A leaf in which the step stores an
authority receives its representation; the content of any other leaf of the domain that holds a
stored authority is kept, since no write reaches it; the release of an authority changes no
content. Fragment: every representation `rep`, every observation contract; every request but the
frame entry, the allocation, the context creations and the transfer; well-formed states (C20). -/
theorem step_storedRepr {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K (obsContracts ks K') (obsD ks rep) r c o st st')
    (hfam : domFam (eLabel r c o.1) ≠ .other) (hwf : ConcurrentWF st.1.1)
    (hfree : SharedWriteFreeO r st.1.1) (hu : StoredUnique st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) : StoredRepr rep ks st'.1.1 st'.2 := by
  have hnd := hwf.1.nodup
  intro l b hb hd'
  have hback := lstep_storedBy_back h.2.1 hfam hb
  cases hr : r.Deferred with
  | true =>
    have e : st'.2 = obsD ks rep r c st.1 st'.1 st.2 := by
      rw [h.2.2]
      unfold updateVO
      simp only [hr, ↓reduceIte]
    rw [e]
    cases hs : storedIn r st.1 l with
    | some a =>
      rw [obsD_stored r c _ hd' hs]
      have ha : StoredBy st'.1.1 l a := lstep_stored_target h.2.1 hs
      rw [lstep_unique hnd h.2.1 hfam hu l b a hb ha]
    | none =>
      have ht := (storedIn_none_iff r c o.1 st.1 l).1 hs
      have hd : VDomO ks st.1.1 l := lstep_noEntry hnd h.2.1 (deferred_loses hr hfam) ht hd'
      rw [obsD_keep r c _ hd hd' hs]
      exact hrep l b (hback.resolve_right ht) hd
  | false =>
    have ht := (storedIn_none_iff r c o.1 st.1 l).1 (storedIn_of_not_deferred hr st.1 l)
    have hb0 : StoredBy st.1.1 l b := hback.resolve_right ht
    have hsa : StoredAccess st.1.1 l := by
      obtain ⟨y, hy, _⟩ := storedBy_iff.1 hb0
      exact ⟨b, List.mem_range.2 (lt_of_getElem? hy), hb0⟩
    have hnw : r.written o.1 l = none := by
      cases hw : r.written o.1 l with
      | none => rfl
      | some w =>
        exact absurd hsa
          (written_free h hfree l (by rw [hw]; exact fun e => by cases e) hd'.2.2.2)
    have hd : VDomO ks st.1.1 l := ((step_writeAccO h hr hfam hwf).2 l (.inl hnw)).1 hd'
    have e : st'.2 l = st.2 l := by
      rw [h.2.2]
      unfold updateVO
      simp only [hr, Bool.false_eq_true, ↓reduceIte, hnw]
    rw [e]
    exact hrep l b hb0 hd

/-- **Spec 1 §65.2; B1.4.1.4**: a step of the instance of a family that `domFam` treats keeps the
uniqueness of the stored authority of a leaf. The statement reads the reference machine alone:
it needs neither a contract, nor a premise on the writes, nor the store. Fragment: the requests
of `step_storedRepr`; states whose frames are globally unique (C3). -/
theorem step_storedUnique {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st')
    (hfam : domFam (eLabel r c o.1) ≠ .other) (hnd : st.1.1.frames.Nodup)
    (hu : StoredUnique st.1.1) : StoredUnique st'.1.1 :=
  lstep_unique hnd h.2.1 hfam hu

end Ern.ControlFlow
