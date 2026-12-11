import Ern.ControlFlow.ObsStoreDomain
import Ern.ControlFlow.StoreValid

/-!
# Validity of the contents of the logical store on the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

* `HXferReq`: the premise `HXfer` read on a request, for a transfer and for each transfer of a
  by-value context creation.
* `HName`: the named premise that the passive representation of a stored authority is a valid
  content of the leaf it is stored in. The type contract of the leaves that hold an access is
  not stated by the frozen specifications cited here.
* `written_validO`: under the write contract and the premise `EReq.ValidWrites`, every content
  that a successful step writes into a leaf that is not observed is valid. The contents written
  by an RMW or a compare-and-exchange need no premise: the reference machine accepts them on
  `Atomic` leaves only (C39), and an observed leaf is not an entry of the store.
* `step_vvalidO`: every step keeps the validity of the contents of the store.
* `oread_total`: under the domain invariant, a successful ordinary read returns a component for
  every leaf of its region.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-! ## Named premises (Spec 1 §16.4, §63, §65, §82.3; C5) -/

/-- The premise `HXfer` read on a request (Spec 1 §63; C5; B1.4.5): for a transfer, on the places
of the inherited state; for a by-value context creation, for each of its transfers, on the places
of the successor, where the destinations exist. -/
def HXferReq (ks : KShared) (K' : TyContract) : EReq → RefState → RefState → Prop
  | .kernel (.transfer src dst) _, s, _ => HXfer ks K' s.1.P src dst
  | .spawnVal _ _ vs, _, s' => ∀ v ∈ vs, HXfer ks K' s'.1.P v.1 v.2
  | _, _, _ => True

/-- The source leaf that the deferred effect gives to a destination leaf has its regime and its
declared type, under `HXferReq` (Spec 1 §63; C5). -/
theorem xferSource_hxfer {K' : TyContract} {r : EReq} {s s' : RefState} {l l' : Nat}
    (hx : HXferReq ks K' r s s') (h : xferSource r s s' l = some l') :
    (Observed ks l' ↔ Observed ks l) ∧ K'.tyOf l' = K'.tyOf l := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst =>
      have h' : (footprint s.1.P src).find?
          (fun l' => decide (corr s.1.P src dst l' = some l)) = some l' := h
      have hc : decide (corr s.1.P src dst l' = some l) = true :=
        List.find?_some (p := fun l' => decide (corr s.1.P src dst l' = some l)) h'
      exact HXfer.at hx (List.mem_of_find?_eq_some h') (of_decide_eq_true hc)
    | _ => cases h
  | spawnVal ps ls vs =>
    obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some h
    have hc : decide (corr s'.1.P v.1 v.2 l' = some l) = true :=
      List.find?_some (p := fun l' => decide (corr s'.1.P v.1 v.2 l' = some l)) hf
    exact HXfer.at (hx v hv) (List.mem_of_find?_eq_some hf) (of_decide_eq_true hc)
  | _ => cases h

/-- **Named premise of the stored names** (Spec 1 §65, §82.3; B1.4.3, P09): the passive
representation of the authority that the step of a request stores in a leaf is a valid content
of the declared type of that leaf. -/
def HName (K' : TyContract) (rep : Nat → Nat) (r : EReq) (s : RefState) : Prop :=
  ∀ l a, storedIn r s l = some a → K'.Valid (K'.tyOf l) (rep a)

/-! ## The contents a step writes (Spec 1 §16.4, §67.3; C39) -/

/-- The label of an `ok` RMW or of the success branch of an `ok` compare-and-exchange is that of
a concurrent `writeShared` of kind RMW, which the reference machine accepts on an `Atomic` leaf
only (C39). -/
theorem atomic_of_rmw {st st' : RefState} {c a l v : Nat} {ord : Option MemOrder}
    (h : LStep ks L (.writeShared c a [l] ord (.rmw v)) st st') : AtomicLeaf ks l := by
  cases h with
  | writeShared hk =>
    have hk' : Guarded (WriteSharedCPre ks _ c a [l] ord (.rmw v)) _ (.ok _) := hk
    obtain ⟨l', sz, al, e, hd, -, -⟩ := (Guarded.ok_iff.1 hk').1.discipline
    have e' : l = l' := List.head_eq_of_cons_eq e
    subst e'
    unfold AtomicLeaf
    rw [hd]
    rfl

/-- The leaf of the success branch of an `ok` compare-and-exchange is `Atomic` (C39). -/
theorem atomic_of_cas {st st' : RefState} {c a l v : Nat} {succ fail : MemOrder}
    (h : LStep ks L (.cas c a l succ fail (.success v)) st st') : AtomicLeaf ks l := by
  cases h with
  | cas hk =>
    obtain (⟨-, h⟩ | ⟨-, h⟩) := hk
    · cases h
    · have hk' : Guarded (WriteSharedCPre ks _ c a [l] (some succ) (.rmw v)) _ (.ok _) := h
      obtain ⟨l', sz, al, e, hd, -, -⟩ := (Guarded.ok_iff.1 hk').1.discipline
      have e' : l = l' := List.head_eq_of_cons_eq e
      subst e'
      unfold AtomicLeaf
      rw [hd]
      rfl

/-- **Spec 1 §16.4, §67.3; C39; B1.4.3**: under the write contract of `obsContracts` and the
premise `EReq.ValidWrites`, every content that a successful step writes into a leaf that is not
observed is a valid value of the declared type of the leaf. The observation contract `K` of the
instance is arbitrary: the typed instance and the raw instance are both covered. -/
theorem written_validO {K' : TyContract} {D : DeferredV} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K (obsContracts ks K') D r c o st st') (hv : r.ValidWrites K')
    (l w : Nat) (hw : r.written o.1 l = some w) (hob : ¬ Observed ks l) :
    K'.Valid (K'.tyOf l) w := by
  cases r with
  | kernel op wv =>
    cases op with
    | write a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
        exact hw ▸ h.1.1 l hl
      · simp [EReq.written, hl] at hw
    | writeShared a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
        exact hw ▸ hv l hl
      · simp [EReq.written, hl] at hw
    | _ => simp [EReq.written] at hw
  | store a region ord wv =>
    by_cases hl : l ∈ region
    · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
      exact hw ▸ hv l hl
    · simp [EReq.written, hl] at hw
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · subst hl
      exact absurd (.inl (atomic_of_rmw h.2.1)) hob
    · simp [EReq.written, hl] at hw
  | cas a l' su fa e rep =>
    obtain ⟨⟨⟨v, b⟩, ho⟩, os⟩ := o
    cases b with
    | false => simp [EReq.written] at hw
    | true =>
      by_cases hl : l = l'
      · subst hl
        exact absurd (.inl (atomic_of_cas h.2.1)) hob
      · simp [EReq.written, hl] at hw
  | _ => simp [EReq.written] at hw

/-! ## Validity of the contents (Spec 1 §16.4; B1.4.3, B1.4.5) -/

/-- **Spec 1 §16.4; B1.4.3, B1.4.5**: a successful step of the instance, with the deferred effect
`obsD` and the type contracts `obsContracts`, keeps the validity of the contents of the logical
store, under the premises `EReq.ValidWrites`, `HName` and `HXferReq`. No request is excepted.
The observation contract `K` is arbitrary: the typed instance and the raw instance are both
covered. -/
theorem step_vvalidO {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K (obsContracts ks K') (obsD ks rep) r c o st st')
    (hw : r.ValidWrites K') (hn : HName K' rep r st.1) (hx : HXferReq ks K' r st.1 st'.1)
    (hv : VValid K' st.2) : VValid K' st'.2 := by
  intro l v hl
  rw [h.2.2] at hl
  unfold updateVO at hl
  cases hr : r.Deferred with
  | true =>
    simp only [hr, ↓reduceIte] at hl
    unfold obsD at hl
    split at hl
    · cases hs : storedIn r st.1 l with
      | some a =>
        rw [hs] at hl
        cases hl
        exact hn l a hs
      | none =>
        rw [hs] at hl
        simp only at hl
        split at hl
        · exact hv l v hl
        · cases hxs : xferSource r st.1 st'.1 l with
          | none => rw [hxs] at hl; cases hl
          | some l' =>
            rw [hxs] at hl
            rw [← (xferSource_hxfer hx hxs).2]
            exact hv l' v hl
    · cases hl
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hl
    cases hwr : r.written o.1 l with
    | none => rw [hwr] at hl; exact hv l v hl
    | some w' =>
      rw [hwr] at hl
      simp only at hl
      split at hl
      · exact hv l v hl
      · rename_i hob
        cases hl
        exact written_validO h hw l _ hwr hob

/-! ## The read contract and the result of a read (Spec 1 §66.3; B1.4.1.4) -/

/-- Under the domain invariant and the validity of the contents, the read contract of
`obsContracts` holds for every region (Spec 1 §15.4, §66.3). -/
theorem obsContracts_read_of_valid {K' : TyContract} {s : RefState} {V : VStore}
    (hv : VInvO ks s.1 V) (hval : VValid K' V) (c a : Nat) (ls : List Nat) :
    (obsContracts ks K').readOK s V c a ls :=
  obsContracts_read_iff.2 fun l _ hd => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hv l).2 hd)
    exact ⟨x, hx, hval l x hx⟩

/-- **B1.4.1.4; Spec 1 §66.1**: under the domain invariant, a successful ordinary read returns a
component for every leaf of its region: the observation of the step for an observed leaf, the
content of the store for another leaf, which the inherited preconditions make a usable `Init`
leaf. No component is absent. Fragment: every type contract, every deferred effect; well-formed
states (C20). -/
theorem oread_total {D : DeferredV} {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : OObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : ObsStep ks L K T D (.kernel (.read a ls) w) c o st st') (hwf : WF3 st.1.1.flat)
    (hv : VInvO ks st.1.1 st.2) (i : Nat) (hi : i < ls.length) :
    ∃ v, (readValsO ks K st.2 ls o.1 o.2)[i]? = some (some v) := by
  have hk := lstep_kernel h.2.1
  have hcl := opStepC_live hk
  obtain ⟨t, hR, -⟩ := viewStep_ok hk
  have hR' : Guarded (Read3Pre (st.1.1.view c) a ls) (st.1.1.view c) (.ok t) := hR
  obtain ⟨hp, -⟩ := Guarded.ok_iff.1 hR'
  have hm : ls[i] ∈ ls := List.getElem_mem hi
  have e := readValsO_get (ks := ks) (K := K) st.2 ls o.1 o.2 i hi
  rw [e]
  by_cases ha : AtomicLeaf ks ls[i]
  · simp only [ha, ↓reduceDIte]
    exact ⟨_, rfl⟩
  · by_cases hs : SyncLeaf ks ls[i]
    · simp only [ha, hs, ↓reduceDIte]
      exact ⟨_, rfl⟩
    · have hlu := leaf_usable_of hwf hcl (hp.usable _ hm)
      have hd : VDomO ks st.1.1 ls[i] :=
        ⟨hlu.1, hlu.2, hp.init _ hm, fun ho => ho.elim ha hs⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hv _).2 hd)
      simp only [ha, hs, ↓reduceDIte, hx]
      exact ⟨_, rfl⟩

end Ern.ControlFlow
