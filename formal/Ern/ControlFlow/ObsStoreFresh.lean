import Ern.ControlFlow.ObsStoreRepr

/-!
# The passive representation across the creation of places

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.3 (P09). The design text is not normative; the frozen specifications prevail.

The frame entry, the allocation and the context creation without transmitted value create places
and root authorities; the frame entry and the context creation also give the parameters, which
are held by a frame, to the new frame (Spec 1 §71, §72; C4). None of them gives an authority to a
leaf: `step_stored_fresh` states that they preserve the uniqueness of the stored authority of a
leaf and the passive representation `StoredRepr`, with no premise beyond well-formed states.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-- An authority stored after root authorities were appended was stored before. -/
theorem storedBy_of_roots {s s' : SC} {news : List Authority} (h : s'.A = s.A ++ news)
    (hn : ∀ y ∈ news, y.origin = none) {l b : Nat} (hb : StoredBy s' l b) : StoredBy s l b := by
  obtain ⟨y, hy, hr⟩ := storedBy_iff.1 hb
  rw [h] at hy
  by_cases hlt : b < s.A.length
  · rw [List.getElem?_append_left hlt] at hy
    exact storedBy_iff.2 ⟨y, hy, hr⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hy
    exact absurd (hn y (List.mem_of_getElem? hy)) hr.2.1

/-- An authority stored after the effect of a frame entry was stored before: the effect changes
the holder of the parameters into a frame and appends root authorities (Spec 1 §72 `ok`
effect). -/
theorem enterEff_storedBy {t : S3} {ps : List Nat} {ls : LocalShape} {s s' : SC}
    (hA' : s'.A = (enterEff t ps ls).A) (hA : t.A = s.A) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b := by
  obtain ⟨y', hy', hact, ho, hh⟩ := storedBy_iff.1 hb
  have e : (enterEff t ps ls).A =
      mapI (fun j y => if j ∈ ps then { y with holder := .frame t.nF } else y) 0 t.A ++
        (rootIdx ls.toShape).map fun i =>
          (⟨.modify, none, footprint (enterP t ls) (t.P.length + i),
            shapeOwner ls.toShape (.frame t.nF) i, true⟩ : Authority) := rfl
  rw [hA', e] at hy'
  by_cases hlt : b < t.A.length
  · rw [List.getElem?_append_left (by rw [length_mapI]; exact hlt), getElem?_mapI] at hy'
    cases hy : t.A[b]? with
    | none => rw [hy] at hy'; cases hy'
    | some y =>
      rw [hy] at hy'
      have e' : (if 0 + b ∈ ps then { y with holder := .frame t.nF } else y) = y' :=
        Option.some.inj hy'
      by_cases hm : 0 + b ∈ ps
      · simp only [hm, ↓reduceIte] at e'
        subst e'
        cases hh
      · simp only [hm, ↓reduceIte] at e'
        subst e'
        exact storedBy_iff.2 ⟨y, by rw [← hA]; exact hy, hact, ho, hh⟩
  · rw [List.getElem?_append_right (by rw [length_mapI]; exact Nat.le_of_not_lt hlt)] at hy'
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy')
    exact absurd rfl ho

/-- **Spec 1 §72**: after a frame entry, a leaf holds a stored authority only if it held it
before. -/
theorem enter_storedBy {s s' : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}
    (h : opStepC ks.toK (.enter ps ls) c s (.ok s')) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b := by
  have h' : Guarded (EnterPreC s c ps ls) (enterEffC s c ps ls) (.ok s') := h
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h'
  exact enterEff_storedBy (t := s.view c) (ps := ps) (ls := ls) rfl rfl hb

/-- **C4**: after a context creation without transmitted value, a leaf holds a stored authority
only if it held it before. -/
theorem spawn_storedBy {s s' : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}
    (h : SpawnStep s c ps ls (.ok s')) {l b : Nat} (hb : StoredBy s' l b) : StoredBy s l b := by
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h
  exact enterEff_storedBy (t := s.view c) (ps := ps) (ls := ls) rfl rfl hb

/-- **Spec 1 §71**: after an allocation, a leaf holds a stored authority only if it held it
before: the root authority of the allocated storage has no origin. -/
theorem alloc_storedBy {s s' : SC} {c pr ow : Nat} {ls : LocalShape}
    (h : opStepC ks.toK (.alloc pr ow ls) c s (.ok s')) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : AllocStep ks.toK pr ow ls (s.view c) (.ok t) := hR
  cases hR' with
  | ok _ _ =>
    exact storedBy_of_roots (s' := s.set (allocEff (s.view c) ow ls))
      (news := (rootIdx ls.toShape).map fun i =>
        ⟨.modify, none, footprint (allocP (s.view c) ow ls) ((s.view c).P.length + i),
          shapeOwner ls.toShape (.place ow) i, true⟩) rfl
      (fun y hy => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; rfl) hb

/-- **B1.4.3, P09; Spec 1 §71, §72; C4**: the frame entry, the allocation and the context creation
without transmitted value preserve the uniqueness of the stored authority of a leaf and the
passive representation of the stored authorities. They give no authority to a leaf, keep the
domain of the store and write no content. Fragment: every contract, deferred effect and
representation; well-formed states (C20). -/
theorem step_stored_fresh {D : DeferredV} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState} (h : ObsStep ks L K T D r c o st st')
    (hr : (∃ ps ls w, r = .kernel (.enter ps ls) w) ∨
      (∃ pr ow ls w, r = .kernel (.alloc pr ow ls) w) ∨ ∃ ps ls, r = .spawn ps ls)
    (hwf : ConcurrentWF st.1.1) :
    (StoredUnique st.1.1 → StoredUnique st'.1.1) ∧
    (StoredRepr rep ks st.1.1 st.2 → StoredRepr rep ks st'.1.1 st'.2) := by
  have key : (∀ l b, StoredBy st'.1.1 l b → StoredBy st.1.1 l b) ∧
      (∀ l, VDomO ks st'.1.1 l → VDomO ks st.1.1 l) ∧ ∀ l, st'.2 l = st.2 l := by
    rcases hr with ⟨ps, ls, w, rfl⟩ | ⟨pr, ow, ls, w, rfl⟩ | ⟨ps, ls, rfl⟩
    · have hk := lstep_kernel h.2.1
      exact ⟨fun l b hb => enter_storedBy hk hb, fun l => (enter_vdomO hwf hk l).1,
        fun l => (congrFun h.2.2 l).trans rfl⟩
    · have hk := lstep_kernel h.2.1
      exact ⟨fun l b hb => alloc_storedBy hk hb, fun l => (alloc_vdomO hwf hk l).1,
        fun l => (congrFun h.2.2 l).trans rfl⟩
    · have hk := lstep_spawn h.2.1
      exact ⟨fun l b hb => spawn_storedBy hk hb, fun l => (spawn_vdomO hwf hk l).1,
        fun l => (congrFun h.2.2 l).trans rfl⟩
  exact ⟨fun hu l a b ha hb => hu l a b (key.1 l a ha) (key.1 l b hb),
    fun hrep l b hs hd => by rw [key.2.2 l]; exact hrep l b (key.1 l b hs) (key.2.1 l hd)⟩

end Ern.ControlFlow
