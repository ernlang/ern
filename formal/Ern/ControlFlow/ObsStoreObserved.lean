import Ern.ControlFlow.ObsStoreRepr
import Ern.ControlFlow.SyncSource

/-!
# A stored name after the release of its authority, and the observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.3. The design text is not normative; the frozen specifications prevail.

* `store_release_content`: after an O8 `store` of `a` into a leaf of the domain of the store and
  the O3 `release` of `a`, the leaf is still in the domain with the content `rep a` (Spec 1 §62,
  §65); `readValsO_plain`: an ordinary read returns the content of the store for a leaf that is
  not observed.
* `read_released_reject`: a read through an authority that was released is of class `reject`
  (Spec 1 §43, §66.2); `store_held_reject`: an O8 `store` into a target that holds an active
  authority is of class `reject` (Spec 1 §65.2).
* `NoUncoveredObservedEffect`: the named premise that no request fixes or moves the content of an
  observed leaf without a classified access; `step_observedFree`: under it, no observed leaf
  comes to hold an active derived authority.
* `justified_init_of_no_fix`, `justified_init_of_eligible`: when no step fixes a `Synchronized`
  leaf, its only justified value is its declared initial content.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-! ## The content of a leaf after `store` then `release` (Spec 1 §62, §65; B1.4.3) -/

/-- `release` keeps the domain of the store (Spec 1 §62 `ok` effect). -/
theorem release_vdomO {c a : Nat} {s s' : SC} (h : opStepC ks.toK (.release a) c s (.ok s'))
    (l : Nat) : VDomO ks s' l ↔ VDomO ks s l := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (ReleasePre (s.view c) a) (releaseEff (s.view c) a) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  obtain ⟨eP, ed, eI⟩ := releaseEff_ground (s.view c) a
  have hP : (s.set (releaseEff (s.view c) a)).P = s.P := eP
  have hD : (s.set (releaseEff (s.view c) a)).dead = s.dead := ed
  exact vdomO_iff_of ⟨hP, fun q hq => by rw [← hD]; exact hq, fun f hf => hf⟩
    ⟨hP.symm, fun q hq => by rw [hD]; exact hq, fun f hf => hf⟩ (congrFun eI l)

/-- **B1.4.3; Spec 1 §62, §65**: after an O8 `store` of the authority `a` into a leaf `p` that is
in the domain of the store, then the O3 `release` of `a`, the leaf `p` is still in the domain and
its content is still the passive representation `rep a`. Fragment: every contract, the deferred
effect `obsD`; the two steps are consecutive. -/
theorem store_release_content {rep : Nat → Nat} {a p c c' : Nat}
    {w : KWritten (.store a p)} {w' : KWritten (.release a)}
    {o : OObs ks K (.kernel (.store a p) w)} {o' : OObs ks K (.kernel (.release a) w')}
    {st st₁ st₂ : EState}
    (h₁ : ObsStep ks L K T (obsD ks rep) (.kernel (.store a p) w) c o st st₁)
    (h₂ : ObsStep ks L K T (obsD ks rep) (.kernel (.release a) w') c' o' st₁ st₂)
    (hd : VDomO ks st₁.1.1 p) :
    st₁.2 p = some (rep a) ∧ VDomO ks st₂.1.1 p ∧ st₂.2 p = some (rep a) := by
  have hs : storedIn (.kernel (.store a p) w) st.1 p = some a := by
    show (if p = p then some a else none) = some a
    simp
  have e₁ : st₁.2 p = some (rep a) := by
    rw [h₁.2.2]
    unfold updateVO
    simp only [show (EReq.kernel (.store a p) w).Deferred = true from rfl, ↓reduceIte]
    exact obsD_stored _ c _ hd hs
  have hd₂ : VDomO ks st₂.1.1 p := (release_vdomO (lstep_kernel h₂.2.1) p).2 hd
  have e₂ : st₂.2 p = st₁.2 p := by
    rw [h₂.2.2]
    unfold updateVO
    simp only [show (EReq.kernel (.release a) w').Deferred = true from rfl, ↓reduceIte]
    exact obsD_keep _ c' _ hd hd₂ rfl
  exact ⟨e₁, hd₂, e₂.trans e₁⟩

/-- **B1.4.7, P19; Spec 1 §66**: the component that an ordinary read returns for a leaf that is
not observed is the content of the logical store. -/
theorem readValsO_plain (V : VStore) (ls : List Nat)
    (oa : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (os : (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls.length) (hn : ¬ Observed ks ls[i]) :
    (readValsO ks K V ls oa os)[i]? = some (V ls[i]) := by
  have e := readValsO_get (ks := ks) (K := K) V ls oa os i hi
  rw [e]
  have h1 : ¬ AtomicLeaf ks ls[i] := fun h => hn (.inl h)
  have h2 : ¬ SyncLeaf ks ls[i] := fun h => hn (.inr h)
  simp only [h1, h2, ↓reduceDIte]

/-! ## The name after the end of the authority; a target that holds an authority -/

/-- **Spec 1 §43, §62, §66.2**: after the `release` of the authority `a`, a read through `a`, by
any context and of any region, is of class `reject`: `a` is no longer active, hence not
exercisable. -/
theorem read_released_reject {c c' a : Nat} {s s' : SC} (ls : List Nat)
    (h : opStepC ks.toK (.release a) c s (.ok s')) : opStepC ks.toK (.read a ls) c' s' .reject := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (ReleasePre (s.view c) a) (releaseEff (s.view c) a) (.ok t) := hR
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hR'
  have hd := hp.derived
  cases hy : (s.view c).A[a]? with
  | none => rw [hy] at hd; exact hd.elim
  | some y =>
    have hA : (releaseEff (s.view c) a).A[a]? = some { y with active := false } := by
      unfold releaseEff
      simp only [hy]
      exact List.getElem?_set_self (lt_of_getElem? hy)
    refine ⟨.reject, .reject fun hp' => ?_, rfl⟩
    have he : ((s.set (releaseEff (s.view c) a)).view c').ExercisableAt a .observe :=
      hp'.exercisable
    cases he with
    | base h1 h2 _ _ =>
      have e : some _ = some _ := h1.symm.trans hA
      cases e
      cases h2
    | held h1 h2 _ _ _ _ =>
      have e : some _ = some _ := h1.symm.trans hA
      cases e
      cases h2

/-- **Spec 1 §65.2**: an O8 `store` into a target that holds an active authority is of class
`reject`. -/
theorem store_held_reject {c a p j : Nat} {s : SC} {z : Authority} (hz : s.A[j]? = some z)
    (hact : z.active = true) (hh : z.holder = .place p) :
    opStepC ks.toK (.store a p) c s .reject := by
  have key : ¬ StorePreC s c a p := fun hp => by
    have h := hp.free j (List.mem_range.2 (lt_of_getElem? hz))
    rw [show (s.view c).A[j]? = some z from hz] at h
    exact h hact hh
  exact Guarded.reject key

/-! ## The premise on the observed leaves (B1.4.1.4; C36) -/

/-- **Named premise of the observed leaves** (B1.4.1.4; C36): no request fixes or moves the
content of an observed leaf without a classified access. The target of an O8 `store` and the
destination of an `issue` are not observed; no leaf of the source or of the destination of a
`transfer`, or of a transfer of a by-value context creation, is observed. As in `xferSource`, the
places of a by-value context creation are read on the successor, where its destinations exist. -/
def NoUncoveredObservedEffect (ks : KShared) : EReq → RefState → RefState → Prop
  | .kernel (.store _ p) _, _, _ => ¬ Observed ks p
  | .kernel (.transfer src dst) _, s, _ =>
    ∀ l ∈ footprint s.1.P src ++ footprint s.1.P dst, ¬ Observed ks l
  | .issue _ _ dst, _, _ => ¬ Observed ks dst
  | .spawnVal _ _ vs, _, s' =>
    ∀ v ∈ vs, ∀ l ∈ footprint s'.1.P v.1 ++ footprint s'.1.P v.2, ¬ Observed ks l
  | _, _, _ => True

instance (r : EReq) (s s' : RefState) : Decidable (NoUncoveredObservedEffect ks r s s') := by
  cases r with
  | kernel op w => cases op <;> unfold NoUncoveredObservedEffect <;> infer_instance
  | _ => unfold NoUncoveredObservedEffect <;> infer_instance

/-- Under the premise, the leaf in which a step stores an authority is not observed. -/
theorem noUncovered_target {r : EReq} {c : Nat} {o : EObs ks K r} {s s' : RefState} {l : Nat}
    (h : NoUncoveredObservedEffect ks r s s') (ht : storeTarget (eLabel r c o) = some l) :
    ¬ Observed ks l := by
  cases r with
  | kernel op w =>
    cases op with
    | store a p => cases ht; exact h
    | _ => cases ht
  | issue i region dst => cases ht; exact h
  | _ => cases ht

/-- **B1.4.1.4; C36; Spec 1 §65, §77**: under `NoUncoveredObservedEffect`, a step of a family that
`domFam` treats keeps the property that no observed leaf holds an active derived authority.
Fragment: every contract and deferred effect; every request but the frame entry, the allocation,
the context creations and the transfer. -/
theorem step_observedFree {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st')
    (hfam : domFam (eLabel r c o.1) ≠ .other)
    (hn : NoUncoveredObservedEffect ks r st.1 st'.1)
    (hf : ∀ l, Observed ks l → ¬ StoredAccess st.1.1 l) :
    ∀ l, Observed ks l → ¬ StoredAccess st'.1.1 l := by
  intro l hob hs
  obtain ⟨b, _, hb⟩ := hs
  rcases lstep_storedBy_back h.2.1 hfam hb with h1 | h1
  · obtain ⟨y, hy, _⟩ := storedBy_iff.1 h1
    exact hf l hob ⟨b, List.mem_range.2 (lt_of_getElem? hy), h1⟩
  · exact noUncovered_target hn h1 hob

/-! ## A `Synchronized` leaf that no step fixes (B1.4.1.4; B1.6, P29; C36) -/

section Source

variable {E U V S : Type} {st₀ : EState} {steps : List (ObsRec ks K)}
  {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {init0 : Nat → Nat} {j l v : Nat}

/-- **B1.4.1.4; C36**: when no step fixes the `Synchronized` leaf `l`, every justified value of
`l` is its declared initial content, for every graph and every correspondence. -/
theorem justified_init_of_no_fix (hn : ∀ k ∈ List.range steps.length, fixS ks steps l k = none)
    (h : Justified ks st₀ steps G ρ init0 j l v) : v = init0 l := by
  rcases justified_iff.1 h with ⟨k, hk, _, hf⟩ | ⟨_, e⟩
  · rw [hn k hk] at hf
    cases hf
  · exact e.symm

/-- **B1.6, P29**: when no step fixes the leaf `l` and its initial content is still eligible at
the step `j`, the declared initial content of `l` is justified at `j`, for every graph and every
correspondence. -/
theorem justified_init_of_eligible
    (hn : ∀ k ∈ List.range steps.length, fixS ks steps l k = none)
    (he : InitEligible st₀ steps j l) : Justified ks st₀ steps G ρ init0 j l (init0 l) :=
  justified_iff.2 (.inr ⟨srcInit_iff.2 ⟨fun k hk hs => (by rw [hn k hk] at hs; cases hs), he⟩, rfl⟩)

end Source

end Ern.ControlFlow
