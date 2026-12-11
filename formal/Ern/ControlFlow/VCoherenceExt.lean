import Ern.ControlFlow.SafeCoherence
import Ern.ControlFlow.VEffects

/-!
# The coherence of the logical store with the moves of content

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4 and
section B1.8 (P36), with the clauses C27, C33, C43–C47 and C51 of Spec 2. The design text is not
normative; the frozen specifications prevail.

* `VEffectCorr`, `ValidityOnce`: the named premises on the effects of content, by class, and on
  the beginnings and the ends of the validity of a storage. With `EffectHandoff` they take the
  place of `VAccessed` and of `InvOrdered`.
* `vpair_ext_hb`: two steps in conflict on a leaf have their events ordered by `hb` in the order
  of the trace.
* `vcoherent_of_pairs`, `vcoherence_ext`: the four statements of `VCoherent`.
* `lastFix_stays`, `vread_content_transfer`: between the last step that fixes a leaf and a step
  that reads it no step invalidates the leaf; when that last step is a transfer, the content
  read is the content of the source before it.
* `vaccessed_new`, `not_vaccessed_of_realized`: the relation with the premise `VAccessed`.
* `accepted_vcoherence_ext`: the four statements from an accepted configuration.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The named premises (B1.4.1.4; C27–C29, C36, C43, C50) -/

/-- Named premise `VEffectCorr` (B1.4.1.4; C27–C29, C36, C43, C50): the correspondence of the
effects of content, by class.

* `cov`: every step with an effect has an event (`VCovered`).
* `fix`, `read`: an effect of the class of the classified accesses has the corresponding
  classified access of the reference; it is `VAccessed` restricted to that class.
* `realized`: a step of `EReq.Realized` other than a transfer has, on a leaf on which it has an
  effect, the capability `Modify`, and it fixes or invalidates the leaf. For a transfer both are
  theorems (`transfer_cap`, `transfer_vMode`) and the premise asks nothing.
* `logical`: a step that takes a leaf out of the domain with no end of validity, and that is not
  of `EReq.Realized`, has the capability `Modify` on the leaf and no classified access to it.
* `validity`: a step that ends the validity of the storage of a leaf has no classified access to
  the leaf.

No field relates two steps, and none mentions `hb`. -/
structure VEffectCorr {E : Type} (ks : KShared) (L : MutexLayout) (Rc : CtlOrders)
    (σ : Nat → RefState) (steps : List (ObsRec ks K)) (ρ : StepEvents E) : Prop where
  cov : VCovered ks steps ρ
  fix : ∀ i x l, steps[i]? = some x → x.FixesV ks l → x.vClass ks l = .classified →
    AccFix ks L Rc σ (olabels steps) i l
  read : ∀ i x l, steps[i]? = some x → x.ReadsVO ks l → x.vClass ks l = .classified →
    AccRead ks L Rc σ (olabels steps) i l
  realized : ∀ i x l, steps[i]? = some x → x.Touches ks l → x.vClass ks l = .realized →
    x.req.IsTransfer = false →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧ (x.FixesV ks l ∨ x.InvalidatesV ks l)
  logical : ∀ i x l, steps[i]? = some x → x.vClass ks l = .logical →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧ NoAccessOn ks L Rc σ (olabels steps) i l
  validity : ∀ i x l, steps[i]? = some x → x.EndsValidityV ks l →
    NoAccessOn ks L Rc σ (olabels steps) i l

/-- Named premise `ValidityOnce` (C27, C47; Spec 1 §40), on the states of the steps only.

* `ends`: no step has an effect on a leaf after the step that ends the validity of its storage.
* `birth`: the steps that have an effect on a leaf whose storage a step begins with a content
  are steps of the context of that step. It restricts the fragment: a storage that begins with
  a content and that another context then uses is outside it. -/
structure ValidityOnce (ks : KShared) (steps : List (ObsRec ks K)) : Prop where
  ends : ∀ (i j : Nat) (x y : ObsRec ks K) (l : Nat), i < j → steps[i]? = some x →
    steps[j]? = some y → x.EndsValidityV ks l → ¬ y.Touches ks l
  birth : ∀ (i j : Nat) (x y : ObsRec ks K) (l : Nat), steps[i]? = some x →
    steps[j]? = some y → x.BeginsValidityV ks l → y.Touches ks l → x.ctx = y.ctx

/-! ## The classes -/

section Classes

variable {x : ObsRec ks K} {l : Nat}

/-- An effect of the class of the classified accesses: the step neither begins nor ends a
validity, is not of `EReq.Realized` and does not invalidate the leaf. -/
theorem vClass_classified (h : x.vClass ks l = .classified) :
    ¬ x.EndsValidityV ks l ∧ ¬ x.BeginsValidityV ks l ∧ ¬ x.req.Realized = true ∧
      ¬ x.InvalidatesV ks l := by
  by_cases h1 : x.EndsValidityV ks l ∨ x.BeginsValidityV ks l
  · simp [ObsRec.vClass, h1] at h
  · by_cases h2 : x.req.Realized = true
    · simp [ObsRec.vClass, h1, h2] at h
    · by_cases h3 : x.InvalidatesV ks l
      · simp [ObsRec.vClass, h1, h2, h3] at h
      · exact ⟨fun h' => h1 (.inl h'), fun h' => h1 (.inr h'), h2, h3⟩

/-- An effect of the class of the realizations is one of a request of `EReq.Realized`. -/
theorem vClass_realized (h : x.vClass ks l = .realized) : x.req.Realized = true := by
  by_cases h1 : x.EndsValidityV ks l ∨ x.BeginsValidityV ks l
  · simp [ObsRec.vClass, h1] at h
  · by_cases h2 : x.req.Realized = true
    · exact h2
    · by_cases h3 : x.InvalidatesV ks l
      · simp [ObsRec.vClass, h1, h2, h3] at h
      · simp [ObsRec.vClass, h1, h2, h3] at h

/-- An effect of the logical class invalidates the leaf. -/
theorem vClass_logical (h : x.vClass ks l = .logical) : x.InvalidatesV ks l := by
  by_cases h1 : x.EndsValidityV ks l ∨ x.BeginsValidityV ks l
  · simp [ObsRec.vClass, h1] at h
  · by_cases h2 : x.req.Realized = true
    · simp [ObsRec.vClass, h1, h2] at h
    · by_cases h3 : x.InvalidatesV ks l
      · exact h3
      · simp [ObsRec.vClass, h1, h2, h3] at h

/-- The two steps of a conflict have an effect on the leaf. -/
theorem VConflictAt.touches {x y : ObsRec ks K} {l : Nat} (h : VConflictAt ks x y l) :
    x.Touches ks l ∧ y.Touches ks l := by
  have aux : ∀ {u v : ObsRec ks K}, (u.FixesV ks l ∨ u.InvalidatesV ks l) →
      (v.ReadsVO ks l ∨ v.FixesV ks l ∨ v.InvalidatesV ks l) →
      u.Touches ks l ∧ v.Touches ks l := fun hu hv =>
    ⟨hu.elim Or.inl fun h => Or.inr (Or.inr h),
      hv.elim (fun h => Or.inr (Or.inl h)) fun h => h.elim Or.inl fun h => Or.inr (Or.inr h)⟩
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact aux hu hv
  · exact (aux hu hv).symm

end Classes

/-! ## The order of two steps in conflict (B1.4.1.4; C44–C47, C51) -/

section Order

variable {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics}
  {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {st₀ : EState}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ}

/-- A step with an effect of the class of the classified accesses has a classified access to
the leaf. -/
theorem classified_access {σ : Nat → RefState} (hec : VEffectCorr ks L Rc σ steps ρ) {n l : Nat}
    {z : ObsRec ks K} (hz : steps[n]? = some z) (ht : z.Touches ks l)
    (hc : z.vClass ks l = .classified) :
    ∃ ax, StepAccess ks L Rc σ (olabels steps) n ax ∧ ax.leaf = l := by
  rcases ht with h | h | h
  · obtain ⟨ax, hax, hl, -⟩ := hec.fix n z l hz h hc
    exact ⟨ax, hax, hl⟩
  · obtain ⟨ax, hax, hl, -⟩ := hec.read n z l hz h hc
    exact ⟨ax, hax, hl⟩
  · exact absurd h (vClass_classified hc).2.2.2

/-- A step with an effect that is not of the class of the classified accesses, and that does not
begin a validity (C27, C36, C43): it has no classified access to the leaf, it employs `Modify`,
and, unless it ends the validity of the storage, the capability of its context on the leaf is
`Modify`. On an `EncapsulatedTrace` from the initial state of Spec 1 §47. -/
theorem unclassified_facts (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ) {n l : Nat} {z : ObsRec ks K}
    (hz : steps[n]? = some z) (ht : z.Touches ks l) (hb : ¬ z.BeginsValidityV ks l)
    (hc : z.vClass ks l ≠ .classified) :
    NoAccessOn ks L Rc (oNamed st₀ steps) (olabels steps) n l ∧ z.vMode ks l = .modify ∧
      (¬ z.EndsValidityV ks l →
        cap (oNamed st₀ steps n).1 (oNamed st₀ steps n).2.1 z.ctx l = some .modify) := by
  by_cases h1 : z.EndsValidityV ks l
  · exact ⟨hec.validity n z l hz h1, vMode_modify (.inr (invalidatesV_iff.2 (.inl h1))),
      fun h => absurd h1 h⟩
  · have h1' : ¬ (z.EndsValidityV ks l ∨ z.BeginsValidityV ks l) := fun h => h.elim h1 hb
    by_cases h2 : z.req.Realized = true
    · have hcl : z.vClass ks l = .realized := by simp [ObsRec.vClass, h1', h2]
      refine ⟨noAccess_realized hz h2 l, ?_⟩
      by_cases h3 : z.req.IsTransfer = true
      · obtain ⟨src, dst, w, hr⟩ := isTransfer_iff h3
        have hs := hch.step_at hz
        obtain ⟨-, hk, -⟩ := encap_rights hdd hst h0 hch hrun hz
        refine ⟨transfer_vMode hs hr ht, fun _ => ?_⟩
        rw [(ochain_named hch n z hz).1]
        exact transfer_cap hdd hst h0 hch hrun hz hr (transfer_effect_leaf hs hr hk.1.1 ht)
      · obtain ⟨hcap, hm⟩ := hec.realized n z l hz ht hcl (Bool.eq_false_iff.2 h3)
        exact ⟨vMode_modify hm, fun _ => hcap⟩
    · by_cases h3 : z.InvalidatesV ks l
      · have hcl : z.vClass ks l = .logical := by simp [ObsRec.vClass, h1', h2, h3]
        obtain ⟨hcap, hna⟩ := hec.logical n z l hz hcl
        exact ⟨hna, vMode_modify (.inr h3), fun _ => hcap⟩
      · exact absurd (by simp [ObsRec.vClass, h1', h2, h3]) hc

/-- **Two steps in conflict have their events ordered by `hb` in the order of the trace**
(B1.4.1.4; C44–C47, C51 items 2(c) and 2(f)). On a chain of steps from the initial state of
Spec 1 §47 that is a `SafeConcurrentTrace`, under `VEffectCorr`, `EffectHandoff` and
`ValidityOnce`. Two steps of one context are ordered by `po`. Two classified accesses are
ordered by the reference (`vpair_hb`). A pair one member of which has no classified access is
ordered by its loss marker (`effect_pair_hb`): the capability of the context of the early step
is `Modify` when that step has no classified access, and it is present, and the late step
employs `Modify`, when it has one. A step that begins a validity is of the context of the other
step, and no step follows the end of a validity. No premise relates the events of the two
steps. -/
theorem vpair_ext_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L (oNamed st₀ steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ)
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) (hvo : ValidityOnce ks steps)
    {i j l : Nat} {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x)
    (hy : steps[j]? = some y) (hc : VConflictAt ks x y l) {a d : E} (ha : ρ.ev i = some a)
    (hd : ρ.ev j = some d) : G.HB a d := by
  have h0' : oNamed st₀ steps 0 = (SC.ofS3 (S3.init statics), [], []) :=
    (oNamed_zero hch).trans h0
  have hrun := hS.run
  by_cases hctx : x.ctx = y.ctx
  · exact hb_of_po (osteps_po hcor hx hy hij hctx ha hd)
  · obtain ⟨htx, hty⟩ := hc.touches
    have hbx : ¬ x.BeginsValidityV ks l := fun h => hctx (hvo.birth i j x y l hx hy h hty)
    have hby : ¬ y.BeginsValidityV ks l := fun h =>
      hctx (hvo.birth j i y x l hy hx h htx).symm
    have hex : ¬ x.EndsValidityV ks l := fun h => hvo.ends i j x y l hij hx hy h hty
    by_cases hcx : x.vClass ks l = .classified
    · obtain ⟨ax, hax, hlx⟩ := classified_access hec hx htx hcx
      by_cases hcy : y.vClass ks l = .classified
      · obtain ⟨ay, hay, hly⟩ := classified_access hec hy hty hcy
        have hnix := (vClass_classified hcx).2.2.2
        have hniy := (vClass_classified hcy).2.2.2
        rcases hc with ⟨hf | hi, -⟩ | ⟨hf | hi, -⟩
        · obtain ⟨ax', hax', hl₁, hw, hn⟩ := hec.fix i x l hx hf hcx
          exact vpair_hb hdd hst h0' hcor hS h12 hij hax' hay (hl₁.trans hly.symm)
            (fun hs => hf.1 (.inr (hl₁ ▸ hs))) (.inl hw) (.inl hn) ha hd
        · exact absurd hi hnix
        · obtain ⟨ay', hay', hl₂, hw, hn⟩ := hec.fix j y l hy hf hcy
          exact vpair_hb hdd hst h0' hcor hS h12 hij hax hay' (hlx.trans hl₂.symm)
            (fun hs => hf.1 (.inr (hlx ▸ hs))) (.inr hw) (.inr hn) ha hd
        · exact absurd hi hniy
      · obtain ⟨hna, hmode, -⟩ := unclassified_facts hdd hst h0 hch hrun hec hy hty hby hcy
        have hcap := cap_of_access hdd hst h0' hrun hax
        rw [hlx, ctxAt_olabels hx] at hcap
        exact effect_pair_hb hdd hst h0' hcor hrun heh hij hx hy hctx hc (.inr hna)
          (incompat_of_present (allows_present hcap) hmode) ha hd
    · obtain ⟨hna, -, hcap⟩ := unclassified_facts hdd hst h0 hch hrun hec hx htx hbx hcx
      refine effect_pair_hb hdd hst h0' hcor hrun heh hij hx hy hctx hc (.inl hna) ?_ ha hd
      rw [hcap hex]
      exact .inl rfl

/-- **The four statements on the logical store from the order of the pairs in conflict**
(B1.4.1.4; C33, C34.5). When every pair of steps in conflict has its events ordered by `hb` in
the order of the trace, under the coverage `VCovered` and the law `VFrame` of the store, the
four statements of `VCoherent` hold. The premises `VAccessed` and `InvOrdered` on one side,
`VEffectCorr`, `EffectHandoff` and `ValidityOnce` on the other, are two ways to that order. -/
theorem vcoherent_of_pairs (hirr : G.HbIrrefl) (hcov : VCovered ks steps ρ)
    (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps)
    (hp : ∀ i j x y l, i < j → steps[i]? = some x → steps[j]? = some y → VConflictAt ks x y l →
      ∀ a d, ρ.ev i = some a → ρ.ev j = some d → G.HB a d) :
    VCoherent ks st₀ steps G ρ := by
  have h1 : ∀ (k j l : Nat) (y x : ObsRec ks K), k < j → steps[k]? = some y →
      steps[j]? = some x → y.FixesV ks l → x.ReadsVO ks l → StepPrec G ρ k j := by
    intro k j l y x hkj hy hx hf hr
    obtain ⟨a, ha⟩ := hcov k y hy ⟨l, .inl hf⟩
    obtain ⟨d, hd⟩ := hcov j x hx ⟨l, .inr (.inl hr)⟩
    exact ⟨a, d, ha, hd, hp k j y x l hkj hy hx (.inl ⟨.inl hf, .inl hr⟩) a d ha hd⟩
  have h2 : ∀ i j, VConflict ks steps i j → StepPrec G ρ i j → i < j := by
    intro i j hc hpq
    obtain ⟨x, y, l, hx, hy, hc⟩ := hc
    obtain ⟨a, d, ha, hd, hb⟩ := hpq
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      have e : a = d := Option.some.inj (ha.symm.trans hd)
      subst e
      exact absurd hb (hirr a)
    · exact absurd (G.hb_trans hb (hp j i y x l h hy hx hc.symm d a hd ha)) (hirr a)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro j k l x y hx hr hk hy
    obtain ⟨hkj, ⟨y', hy', hf⟩, hno⟩ := hk
    have ey : y' = y := Option.some.inj (hy'.symm.trans hy)
    subst ey
    refine ⟨?_, ⟨y', hy, hf⟩, h1 k j l y' x hkj hy hx hf hr, fun m w hw hfw hmj hkm => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hkj
      exact ochain_keep_from hch hfr n k y' x hy hx hr.1 hno
    · exact hno m w (h2 k m ⟨y', w, l, hy, hw, .inl ⟨.inl hf, .inr (.inl hfw)⟩⟩ hkm)
        (h2 m j ⟨w, x, l, hw, hx, .inl ⟨.inl hfw, .inl hr⟩⟩ hmj) hw hfw
  · intro j l x hx hr hno
    exact vread_content_init hch hfr hx hr fun m w hm hw hf =>
      hno m w hw hf (h1 m j l w x hm hw hx hf hr)

/-- **The coherence of the logical store with the moves of content** (B1.4.1.4; C33, C43–C47,
C51). On a chain of steps from the initial state of Spec 1 §47 that is a `SafeConcurrentTrace`
and satisfies the condition on the controller leaves, under the named premises `VEffectCorr`,
`EffectHandoff`, `ValidityOnce` and `VFrame`, the four statements of `VCoherent` hold. The
premises `VAccessed` and `InvOrdered` are not used: a step that fixes a leaf may be a transfer,
and no order of an invalidation is a premise. -/
theorem vcoherence_ext (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L (oNamed st₀ steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ)
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) (hvo : ValidityOnce ks steps)
    (hfr : VFrame ks steps) : VCoherent ks st₀ steps G ρ :=
  vcoherent_of_pairs hS.consistent.2.2.2.2.1 hec.cov hch hfr fun _ _ _ _ _ hij hx hy hc _ _ ha hd =>
    vpair_ext_hb hdd hst h0 hch hcor hS h12 hec heh hvo hij hx hy hc ha hd

end Order

/-! ## The last step that fixes a leaf (B1.4.1.4; Spec 1 §63) -/

section Last

variable {st₀ : EState} {steps : List (ObsRec ks K)} {l : Nat}

/-- Between a step and a later one before which the leaf is in the domain, when no step between
them fixes the leaf: the leaf is in the domain after the first, and no step between them
invalidates it. A leaf that leaves the domain returns to it only by a step that fixes it. -/
theorem ochain_stay (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) :
    ∀ n k z x, steps[k]? = some z → steps[k + n + 1]? = some x → VDomO ks x.pre.1.1 l →
      (∀ m w, k < m → m < k + n + 1 → steps[m]? = some w → ¬ w.FixesV ks l) →
      VDomO ks z.post.1.1 l ∧
        ∀ m w, k < m → m < k + n + 1 → steps[m]? = some w → ¬ w.InvalidatesV ks l := by
  intro n
  induction n with
  | zero =>
    intro k z x hz hx hd _
    rw [hch.adjacent k z x hz hx] at hd
    exact ⟨hd, fun m w hkm hm _ => absurd hm (Nat.not_lt.2 (Nat.succ_le_of_lt hkm))⟩
  | succ n ih =>
    intro k z x hz hx hd hno
    have hlt : k + n + 1 < steps.length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.1 hx).1
    have hw : steps[k + n + 1]? = some steps[k + n + 1] := List.getElem?_eq_getElem hlt
    have e : x.pre = steps[k + n + 1].post := hch.adjacent (k + n + 1) _ x hw hx
    have hpost : VDomO ks steps[k + n + 1].post.1.1 l := e ▸ hd
    have hnf : ¬ steps[k + n + 1].FixesV ks l :=
      hno (k + n + 1) _ (Nat.lt_succ_of_le (Nat.le_add_right k n)) (Nat.lt_succ_self _) hw
    obtain ⟨hpre, -⟩ := vframe_back hfr (List.mem_of_getElem? hw) hnf hpost
    obtain ⟨hzp, hni⟩ := ih k z _ hz hw hpre fun m u hkm hm hu =>
      hno m u hkm (Nat.lt_succ_of_lt hm) hu
    refine ⟨hzp, fun m u hkm hm hu hi => ?_⟩
    by_cases e' : m = k + n + 1
    · subst e'
      have eu : u = steps[k + n + 1] := Option.some.inj (hu.symm.trans hw)
      subst eu
      exact hi.2 hpost
    · exact hni m u hkm (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) e') hu hi

/-- **No invalidation between the last step that fixes a leaf and a step that reads it**
(B1.4.1.4; C27): the leaf is in the domain after the last step that fixes it before the reader,
and no step between the two invalidates it. A leaf that an intermediate step invalidates is
read only after a later step fixes it, and that step is then the last. -/
theorem lastFix_stays (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) {j k : Nat}
    {x y : ObsRec ks K} (hx : steps[j]? = some x) (hr : x.ReadsVO ks l)
    (hk : LastFixV ks steps l k j) (hy : steps[k]? = some y) :
    VDomO ks y.post.1.1 l ∧
      ∀ m w, k < m → m < j → steps[m]? = some w → ¬ w.InvalidatesV ks l := by
  obtain ⟨hkj, -, hno⟩ := hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hkj
  exact ochain_stay hch hfr n k y x hy hx hr.1 hno

/-- **The content read after a transfer is the content of the source before it** (Spec 1 §63
`ok` effect; B1.4.1.4, B1.4.5). Under the deferred effect `obsD`: when the last step that fixes
the leaf `l` before a step that reads it is a transfer whose source of `l` is `l₀`, the content
read is the content of `l₀` before the transfer. On a well-formed state (C20). -/
theorem vread_content_transfer {rep : Nat → Nat}
    (hch : OChain L T (obsD ks rep) st₀ steps) {j k l₀ : Nat} {x y : ObsRec ks K}
    (hx : steps[j]? = some x) (hr : x.ReadsVO ks l) (hk : LastFixV ks steps l k j)
    (hy : steps[k]? = some y) (hwf : ConcurrentWF y.pre.1.1) {src dst : Nat}
    {w : KWritten (.transfer src dst)} (hreq : y.req = .kernel (.transfer src dst) w)
    (hsrc : xferSource y.req y.pre.1 y.post.1 l = some l₀) : x.pre.2 l = y.pre.2 l₀ := by
  have hfr := vframe_obsD hch
  obtain ⟨hpo, -⟩ := lastFix_stays hch hfr hx hr hk hy
  obtain ⟨hkj, -, hno⟩ := hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hkj
  rw [ochain_keep_from hch hfr n k y x hy hx hr.1 hno]
  exact transfer_content (hch.step_at hy) hreq hwf hsrc hpo

end Last

/-! ## The relation with the premise `VAccessed` (B1.4.1.4) -/

section Relation

variable {E U V S : Type} {Rc : CtlOrders} {σ : Nat → RefState}
  {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {steps : List (ObsRec ks K)}

/-- **`VAccessed` gives the three premises on the traces with no invalidation and no beginning
of validity** (B1.4.1.4). There every effect has a classified access, no step of
`EReq.Realized` has an effect, and no pair has a member with no classified access:
`EffectHandoff` holds of every graph, with no pair. -/
theorem vaccessed_new (hacc : VAccessed ks L Rc σ steps) (hcov : VCovered ks steps ρ)
    (hni : ∀ x ∈ steps, ∀ l, ¬ x.InvalidatesV ks l)
    (hnb : ∀ x ∈ steps, ∀ l, ¬ x.BeginsValidityV ks l) :
    VEffectCorr ks L Rc σ steps ρ ∧ EffectHandoff ks L Rc σ steps G ρ ∧
      ValidityOnce ks steps := by
  have hsome : ∀ i x l, steps[i]? = some x → x.Touches ks l →
      ∃ ax, StepAccess ks L Rc σ (olabels steps) i ax ∧ ax.leaf = l := by
    intro i x l hx ht
    rcases ht with h | h | h
    · obtain ⟨ax, hax, hl, -⟩ := hacc.fix i x l hx h
      exact ⟨ax, hax, hl⟩
    · obtain ⟨ax, hax, hl, -⟩ := hacc.read i x l hx h
      exact ⟨ax, hax, hl⟩
    · exact absurd h (hni x (List.mem_of_getElem? hx) l)
  refine ⟨⟨hcov, fun i x l hx hf _ => hacc.fix i x l hx hf,
    fun i x l hx hr _ => hacc.read i x l hx hr, fun i x l hx ht hc _ => ?_,
    fun i x l hx hc => absurd (vClass_logical hc) (hni x (List.mem_of_getElem? hx) l),
    fun i x l hx he =>
      absurd (invalidatesV_iff.2 (.inl he)) (hni x (List.mem_of_getElem? hx) l)⟩, ?_,
    ⟨fun i j x y l _ hx _ he =>
      absurd (invalidatesV_iff.2 (.inl he)) (hni x (List.mem_of_getElem? hx) l),
    fun i j x y l hx _ hb => absurd hb (hnb x (List.mem_of_getElem? hx) l)⟩⟩
  · obtain ⟨ax, hax, hl⟩ := hsome i x l hx ht
    exact absurd hl (noAccess_realized hx (vClass_realized hc) l ax hax)
  · intro i j x y l _ hx hy _ hc hna _
    obtain ⟨htx, hty⟩ := hc.touches
    rcases hna with h | h
    · obtain ⟨ax, hax, hl⟩ := hsome i x l hx htx
      exact absurd hl (h ax hax)
    · obtain ⟨ay, hay, hl⟩ := hsome j y l hy hty
      exact absurd hl (h ay hay)

/-- **`VAccessed` fails as soon as a step of `EReq.Realized` fixes or reads a leaf** (B1.4.1.4;
C36): such a step has no classified access. The premises `VEffectCorr`, `EffectHandoff` and
`ValidityOnce` do not give `VAccessed`. -/
theorem not_vaccessed_of_realized {i l : Nat} {x : ObsRec ks K} (hx : steps[i]? = some x)
    (hR : x.req.Realized = true) (h : x.FixesV ks l ∨ x.ReadsVO ks l) :
    ¬ VAccessed ks L Rc σ steps := by
  intro hacc
  rcases h with h | h
  · obtain ⟨ax, hax, hl, -⟩ := hacc.fix i x l hx h
    exact noAccess_realized hx hR l ax hax hl
  · obtain ⟨ax, hax, hl, -⟩ := hacc.read i x l hx h
    exact noAccess_realized hx hR l ax hax hl

end Relation

/-! ## From an accepted configuration (B1.8, P36) -/

section Accepted

variable {pm : ProviderMeta} [DecidablePred ks.toK.SharedMutable] {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))}
  {Posts : Nat → APred (safeInterface pm ks L K T D)}

/-- **The coherence of the logical store with the moves of content, from an accepted
configuration** (B1.8, P36, P37; B1.4.1.4; C51). An execution of the instance reaches, after a
prefix whose operation steps satisfy the hypothesis of composition, a configuration accepted
with `Ready`, and its rest satisfies the two hypotheses of `accepted_transport`. Under the nine
named premises of the composition, the condition on the controller leaves, and the named
premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame`, the four statements of
`VCoherent` hold of its operation steps. The acceptance gives the hypothesis of composition and
nothing else. -/
theorem accepted_vcoherence_ext {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop}
    (hr : rdy) {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat W} {ρ : StepEvents E}
    {steps : List (ObsRec ks K)}
    (hx : OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ)
    (hsteps : steps = obsRecs (obsInit ks L K T D statics V₀ p).st tr)
    (htr : tr = tr₁ ++ tr₂)
    (hpre : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂))
    {A : AccessData G (olabels steps) ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hConfinedExcl : ConfinedExcl ks
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps))
    (hConfinedHandoff : ConfinedHandoff ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hSynchronized : SyncOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hHandoff : HandoffOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G (olabels steps) ρ)
    (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h12 : CtlAtomic ks L (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) steps ρ)
    (heh : EffectHandoff ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) steps G ρ)
    (hvo : ValidityOnce ks steps) (hfr : VFrame ks steps) :
    VCoherent ks (obsInit ks L K T D statics V₀ p).st steps G ρ := by
  subst hsteps
  have hs : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr) := by
    subst htr
    exact accepted_safeSteps hr hx.pre hpre hmid
  have hch := obsRecs_chain hx.pre
  have hcor : Corresponds G
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
      (olabels (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) ρ := by
    have e : olabels (obsRecs (obsInit ks L K T D statics V₀ p).st tr) = oprojLabels tr :=
      obsRecs_labels _ tr
    rw [e]
    exact hx.corresponds
  have hS := safeConcurrentTrace_of_chain (pm := pm) (Rc := Rc) (A := A) rfl hch hs
    hx.consistent hx.finitePast hcor hOrderLegal hStepOrders hUnitLeaf hConfinedExcl
    hConfinedHandoff hSynchronized hHandoff hLifetime hLockOrder
  exact vcoherence_ext hdd hst rfl hch hcor hS h12 hec heh hvo hfr

end Accepted

end Ern.ControlFlow
