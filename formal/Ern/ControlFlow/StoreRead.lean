import Ern.ControlFlow.StoreFamilies

/-!
# Evaluation model: the components of a read, the inherited state, the classes and the store

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.3, B1.4.1.4,
B1.4.1.5 and B1.4.3. The design text is not normative; the frozen specifications prevail.

* `read_components` (B1.4.1.4, B1.4.1.5): under the domain invariant, a successful ordinary read
  returns a component for every leaf of its region, from the source of the class of the leaf.
* `inherited_succ_eq`, `estep_state_of_result` (B1.4.1.4, B1.4.3): the inherited successor of a
  step depends neither on the logical store, nor on the type contracts, nor on the deferred
  effect, nor on the result function.
* `classes_of_permits` (Spec 1 §66.3, §67.3): the class of a request depends on the logical store
  only through its type contract.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The components of an ordinary read (B1.4.1.4, B1.4.1.5) -/

/-- The completed result of an ordinary read is the list `readValsB` (B1.4.1.3). -/
theorem evalResultB_read (a c : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (o : EObs ks K (.kernel (.read a ls) w)) (st st' : EState) :
    evalResultB ks L K T D (.kernel (.read a ls) w) c o st st' =
      .vals (readValsB ks K st.1.1 st.2 ls o) := rfl

/-- **B1.4.1.4, B1.4.1.5; Spec 1 §66**: under the domain invariant, on a well-formed state, a
successful ordinary read returns a component for every leaf of its region; none is absent, and
each comes from the source of the class of its leaf: the observation of the step for an `Atomic`
unit; the name of an authority stored in the leaf, read from `S_C`, for a leaf that is not
`Atomic` and holds a stored authority; the content of the logical store for a leaf of the domain.
A leaf that is both `Atomic` and `StoredAccess` (`witness_atomic_stored`) gives the observation.
Fragment: every type contracts, every deferred effect. -/
theorem read_components {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }}
    {st st' : EState} (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hv : VInv ks st.1.1 st.2) (i : Nat) (hi : i < ls.length) :
    ∃ v, (readValsB ks K st.1.1 st.2 ls o)[i]? = some (some v) ∧
      ((∃ ha : AtomicLeaf ks ls[i], v = (o ls[i] (List.getElem_mem hi) ha).1) ∨
       (¬ AtomicLeaf ks ls[i] ∧ StoredBy st.1.1 ls[i] v) ∨
       (¬ AtomicLeaf ks ls[i] ∧ VDom ks st.1.1 ls[i] ∧ st.2 ls[i] = some v)) := by
  have hpre := (read_ok_pre h).2
  have hk : opStepC ks.toK (.read a ls) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
  have hm : ls[i] ∈ ls := List.getElem_mem hi
  obtain ⟨hleaf, husable⟩ := leaf_usable_of hwf.2 (opStepC_live hk) (hpre.usable _ hm)
  have hinit : st.1.1.I ls[i] = .init := hpre.init _ hm
  rw [readValsB_get _ _ _ _ _ hi]
  by_cases ha : AtomicLeaf ks ls[i]
  · exact ⟨_, by rw [dite_eq_left ha], .inl ⟨ha, rfl⟩⟩
  · by_cases hs : StoredAccess st.1.1 ls[i]
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (storedName_isSome.2 hs)
      exact ⟨n, by rw [dite_eq_right ha, ite_eq_left hs, hn], .inr (.inl ⟨ha, storedName_spec hn⟩)⟩
    · have hd : VDom ks st.1.1 ls[i] := ⟨hleaf, husable, hinit, ha, hs⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hv _).2 hd)
      exact ⟨x, by rw [dite_eq_right ha, ite_eq_right hs, hx], .inr (.inr ⟨ha, hd, hx⟩)⟩

/-- Under the uniqueness of the stored authority, the name a read returns for a leaf is the
identity of the stored authority of the leaf (Spec 1 §65.2; B1.4.1.4). -/
theorem storedName_unique {s : SC} {l a b : Nat} (hu : StoredUnique s) (h : storedName s l = some a)
    (hb : StoredBy s l b) : b = a :=
  hu l b a hb (storedName_spec h)

/-! ## The inherited state is the source of truth (B1.4.1.4, B1.4.3) -/

/-- **B1.4.1.4**: the inherited successor of a successful step of the enriched instance does not
depend on the logical store, on the type contracts or on the deferred effect: two steps of the
same request, context and observation from enriched states of the same inherited state reach the
same inherited state. Fragment: every request. -/
theorem inherited_succ_eq {T' : TypeContracts} {D' : DeferredV} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st st₁ st' st₁' : EState} (h : EvalStep ks L K T D r c o st st₁)
    (h' : EvalStep ks L K T' D' r c o st' st₁') (e : st.1 = st'.1) : st₁.1 = st₁'.1 := by
  have h2 := h'.2.1
  rw [← e] at h2
  exact lstep_det h.2.1 h2

/-- **B1.4.1.3, B1.4.3**: the state of the interface after an operation step does not depend on
the result function: binding a result in the local state of the context, in particular the name
of a stored authority, changes neither the inherited state nor the logical store. Fragment: the
enriched instance, every pair of result functions. -/
theorem estep_state_of_result {P : RealParams (evalInterface ks L K T D)}
    {R R' : ResultFn (evalInterface ks L K T D)} {cfg cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
    {c w : Nat} {r : EReq} {o : EObs ks K r} (h : EStep P R cfg (.op c r o w) cfg₁)
    (h' : EStep P R' cfg (.op c r o w) cfg₂) : cfg₁.st = cfg₂.st :=
  evalInterface_stepFunctional ks L K T D r c o cfg.st cfg₁.st cfg₂.st h.op_state h'.op_state

/-! ## The classes and the logical store (Spec 1 §66.3, §67.3) -/

/-- **Spec 1 §66.3, §67.3**: for every type contracts, the class of a request depends on the
logical store only through the type contract of the request: at two stores that agree on it, the
request has the same class, for the four classes of the interface. Fragment: every type contracts,
every deferred effect. -/
theorem classes_of_permits (T : TypeContracts) (D : DeferredV) {r : EReq} {c : Nat}
    {o : EObs ks K r} {s : RefState} {V V' : VStore}
    (hp : T.Permits r c s V ↔ T.Permits r c s V') :
    ((∃ st', EvalStep ks L K T D r c o (s, V) st') ↔
      ∃ st', EvalStep ks L K T D r c o (s, V') st') ∧
    ((evalInterface ks L K T D).fail r c o (s, V) ↔
      (evalInterface ks L K T D).fail r c o (s, V')) ∧
    ((evalInterface ks L K T D).reject r c o (s, V) ↔
      (evalInterface ks L K T D).reject r c o (s, V')) ∧
    ((evalInterface ks L K T D).notEnabled r c o (s, V) ↔
      (evalInterface ks L K T D).notEnabled r c o (s, V')) := by
  refine ⟨?_, and_congr_left fun _ => hp, or_congr_left (not_congr hp),
    and_congr_left fun _ => hp⟩
  rw [evalStep_exists_iff, evalStep_exists_iff]
  exact and_congr_left fun _ => hp

end Ern.ControlFlow
