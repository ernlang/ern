import Ern.ControlFlow.UnitCapacity

/-!
# Scopes with automatic storage: ordinary requests keep the units and their provider

General statements on the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§40, §43, §49, §60–§75) for the units of block B2 of the control flow design text (B2.1.4):
an `ok` kernel step of a request that is hygienic for the provider and the slots (`HygOp`)
keeps every unit, every size and the load, and keeps `ProviderOK`.

* `Calm`: what such a step leaves unchanged; `calm_isUnit`, `calm_size`, `calm_load`,
  `calm_providerOK` derive the conclusions from it.
* `hygOp_calm`: every hygienic `ok` step is calm, operation by operation (§60–§69, §74, §75).
* `hygOp_keeps`: the statement for the fragment (B2.1.4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree

/-! ## Leaves (§40) -/

/-- A leaf is the structural ancestor of no place (§40). -/
theorem chain_not_leaf {P : List Place} {q : Nat} (hq : isLeaf P q) :
    ∀ n l, l < n → q ∉ chain (parentOf P) l
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, l, hl, h => by
    obtain ⟨o, ho, hol, h | h⟩ := mem_chain h
    · subst h
      have hlt : l < P.length := by
        apply Nat.lt_of_not_le; intro hge
        rw [parentOf, List.getElem?_eq_none hge] at ho; cases ho
      exact hq l hlt ho
    · exact chain_not_leaf hq n o (by omega) h

/-- The footprint of a leaf is the leaf itself (§40). -/
theorem footprint_leaf {P : List Place} {q l : Nat} (hq : isLeaf P q) (hl : l ∈ footprint P q) :
    l = q := by
  obtain ⟨-, -, -, h | h⟩ := mem_footprint.1 hl
  · exact h
  · exact absurd h (chain_not_leaf hq (l + 1) l (Nat.lt_succ_self l))

/-! ## Calm steps -/

/-- The owners `IsUnit` and `ProviderOK` read (B2.1.4): a frame, or the provider or a slot. -/
def KeyOwner (pr : Nat) (slots : List Nat) : Holder → Prop
  | .frame _ => True
  | .place o => o ∈ pr :: slots

/-- What an ordinary request leaves unchanged for the provider `pr` and the slots (B2.1.4; §40,
§43): the structure of the places; the owner and the death marker of every place owned by a
frame, the provider or a slot; the `Init` leaves of the provider; the absence of an active
derived authority over the provider and the slots; the active root authorities held by the
current frame. -/
structure Calm (pr : Nat) (slots : List Nat) (s s' : S3) : Prop where
  /-- §40: the number of places. -/
  len : s'.P.length = s.P.length
  /-- §40: the structural parents. -/
  par : parentOf s'.P = parentOf s.P
  /-- §39: the stack. -/
  frames : s'.F = s.F
  /-- §40: an owner a frame, the provider or a slot stays. -/
  ownFix : ∀ (q : Nat) (pl : Place), s.P[q]? = some pl → KeyOwner pr slots pl.owner →
    ∃ pl' : Place, s'.P[q]? = some pl' ∧ pl'.owner = pl.owner
  /-- §40: an owner a frame, the provider or a slot was there before. -/
  ownBack : ∀ (q : Nat) (pl' : Place), s'.P[q]? = some pl' → KeyOwner pr slots pl'.owner →
    ∃ pl : Place, s.P[q]? = some pl ∧ pl.owner = pl'.owner
  /-- §40: the death marker of a place owned by a frame, the provider or a slot. -/
  dead : ∀ (q : Nat) (pl : Place), s.P[q]? = some pl → KeyOwner pr slots pl.owner → s'.dead q = s.dead q
  /-- §41: the `Init` leaves of the provider stay `Init`. -/
  init : ∀ l ∈ footprint s.P pr, s.I l = .init → s'.I l = .init
  /-- §42: an active derived authority over the provider or a slot was already one. -/
  noDer : ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' → y'.active = true → y'.origin ≠ none →
    ∀ q ∈ pr :: slots, q ∈ y'.footprint →
      ∃ y : Authority, s.A[j]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ q ∈ y.footprint
  /-- §42: an active root authority held by the current frame stays, with its mode and
  footprint. -/
  root : ∀ (i : Nat) (z : Authority), s.A[i]? = some z → z.active = true → z.origin = none →
    z.holder = .frame s.top → ∃ z' : Authority, s'.A[i]? = some z' ∧ z'.active = true ∧ z'.mode = z.mode ∧
      z'.holder = z.holder ∧ z'.footprint = z.footprint

section Calm

variable {pr : Nat} {slots : List Nat} {s s' : S3}

/-- The current frame stays (§39). -/
theorem Calm.top (hc : Calm pr slots s s') : s'.top = s.top := by
  unfold S3.top; rw [hc.frames]

/-- Places with no structural parent stay so (§40). -/
theorem Calm.parent {hc : Calm pr slots s s'} {q : Nat} {pl pl' : Place} (hpl : s.P[q]? = some pl)
    (hpl' : s'.P[q]? = some pl') : pl'.parent = pl.parent := by
  have h := congrFun hc.par q
  simp only [parentOf, hpl, hpl', Option.bind_some] at h
  exact h

/-- A place owned by a frame stays usable (§40). -/
theorem Calm.usable_frame (hc : Calm pr slots s s') {q : Nat} {pl : Place} {f : Nat}
    (hpl : s.P[q]? = some pl) (ho : pl.owner = .frame f) (hq : s.Usable q) : s'.Usable q := by
  obtain ⟨pl', hpl', ho'⟩ := hc.ownFix q pl hpl (by rw [ho]; trivial)
  have hd := hc.dead q pl hpl (by rw [ho]; trivial)
  cases hq with
  | @frame _ f' pl0 hpl0 hd0 ho0 hf0 =>
    rw [hpl] at hpl0; cases hpl0
    exact .frame hpl' (by rw [hd]; exact hd0) (by rw [ho', ho0]) (by rw [hc.frames]; exact hf0)
  | @place _ _ pl0 hpl0 _ ho0 _ =>
    rw [hpl] at hpl0; cases hpl0
    rw [ho] at ho0; cases ho0

/-- A provider or slot place in `ProviderOK` is owned by the current frame (B2.1.4). -/
theorem ProviderOK.get {pr : Nat} {slots : List Nat} {s : S3} (hpo : ProviderOK s pr slots)
    {q : Nat} (hq : q ∈ pr :: slots) : ∃ pl, s.P[q]? = some pl ∧ pl.owner = .frame s.top := by
  have h := hpo.frameOwned q hq
  cases hpl : s.P[q]? with
  | none => rw [hpl] at h; exact h.elim
  | some pl => rw [hpl] at h; exact ⟨pl, rfl, h⟩

/-- **Units are kept** (B2.1.4; §40, §70.1): in both directions, for every place. -/
theorem calm_isUnit (hpo : ProviderOK s pr slots) (hc : Calm pr slots s s') (u : Nat) :
    IsUnit s' slots u ↔ IsUnit s slots u := by
  have hslot : ∀ sl ∈ slots, s'.Usable sl := by
    intro sl hsl
    obtain ⟨pl, hpl, ho⟩ := hpo.get (List.mem_cons_of_mem _ hsl)
    exact hc.usable_frame hpl ho (hpo.usable sl (List.mem_cons_of_mem _ hsl))
  constructor
  · rintro ⟨hr, ⟨sl, hsl, ho⟩, hu⟩
    obtain ⟨pl', hpl'⟩ : ∃ pl', s'.P[u]? = some pl' := by
      unfold OwnedRoot at hr
      cases h : s'.P[u]? with
      | none => rw [h] at hr; exact hr.elim
      | some pl' => exact ⟨pl', rfl⟩
    have hr' : pl'.parent = none ∧ pl'.owner.isPlace = true := by
      unfold OwnedRoot at hr; rw [hpl'] at hr; exact hr
    have ho' : pl'.owner = .place sl := (optP_some hpl' ho :)
    have hkey : KeyOwner pr slots pl'.owner := by
      rw [ho']; exact List.mem_cons_of_mem _ hsl
    obtain ⟨pl, hpl, hown⟩ := hc.ownBack u pl' hpl' hkey
    have hpar : pl.parent = none := by
      rw [← Calm.parent (hc := hc) hpl hpl']; exact hr'.1
    refine ⟨?_, ⟨sl, hsl, ?_⟩, ?_⟩
    · unfold OwnedRoot; rw [hpl]; exact ⟨hpar, by rw [hown]; exact hr'.2⟩
    · rw [hpl]; show pl.owner = _; rw [hown, ho']
    · cases hu with
      | @frame _ _ pl0 hpl0 _ ho0 _ =>
        rw [hpl'] at hpl0; cases hpl0; rw [ho'] at ho0; cases ho0
      | @place _ o pl0 hpl0 hd0 ho0 _ =>
        rw [hpl'] at hpl0; cases hpl0
        rw [ho'] at ho0; cases ho0
        refine .place hpl ?_ (by rw [hown, ho']) (hpo.usable sl (List.mem_cons_of_mem _ hsl))
        rw [← hc.dead u pl hpl (by rw [hown]; exact hkey)]; exact hd0
  · rintro ⟨hr, ⟨sl, hsl, ho⟩, hu⟩
    obtain ⟨pl, hpl⟩ : ∃ pl, s.P[u]? = some pl := by
      unfold OwnedRoot at hr
      cases h : s.P[u]? with
      | none => rw [h] at hr; exact hr.elim
      | some pl => exact ⟨pl, rfl⟩
    have hr0 : pl.parent = none ∧ pl.owner.isPlace = true := by
      unfold OwnedRoot at hr; rw [hpl] at hr; exact hr
    have ho0 : pl.owner = .place sl := (optP_some hpl ho :)
    have hkey : KeyOwner pr slots pl.owner := by
      rw [ho0]; exact List.mem_cons_of_mem _ hsl
    obtain ⟨pl', hpl', hown⟩ := hc.ownFix u pl hpl hkey
    have hpar : pl'.parent = none := by
      rw [Calm.parent (hc := hc) hpl hpl']; exact hr0.1
    refine ⟨?_, ⟨sl, hsl, ?_⟩, ?_⟩
    · unfold OwnedRoot; rw [hpl']; exact ⟨hpar, by rw [hown]; exact hr0.2⟩
    · rw [hpl']; show pl'.owner = _; rw [hown, ho0]
    · cases hu with
      | @frame _ _ pl1 hpl1 _ ho1 _ =>
        rw [hpl] at hpl1; cases hpl1; rw [ho0] at ho1; cases ho1
      | @place _ o pl1 hpl1 hd1 ho1 _ =>
        rw [hpl] at hpl1; cases hpl1
        rw [ho0] at ho1; cases ho1
        refine .place hpl' ?_ (by rw [hown, ho0]) (hslot sl hsl)
        rw [hc.dead u pl hpl hkey]; exact hd1

/-- **Sizes are kept** (B2.1.4; §40). -/
theorem calm_size (hc : Calm pr slots s s') (u : Nat) : size s' u = size s u := by
  have hp : ∀ q, partOf s'.P q u ↔ partOf s.P q u := by
    intro q; simp only [partOf, hc.len, hc.par]
  unfold size
  rw [hc.len]
  congr 1
  exact List.filter_congr fun q _ => decide_eq_decide.2 (hp q)

/-- **The load is kept** (B2.1.4). -/
theorem calm_load (hpo : ProviderOK s pr slots) (hc : Calm pr slots s s') :
    load s' slots = load s slots := by
  rw [load_eq, load_eq, hc.len]
  exact sum_range_congr fun u _ => by
    by_cases h : IsUnit s slots u
    · simp only [(calm_isUnit hpo hc u).2 h, h, ↓reduceIte, calm_size hc u]
    · simp only [mt (calm_isUnit hpo hc u).1 h, h, ↓reduceIte]

/-- **`ProviderOK` is kept** (B2.1.4; §40, §43): the right over the provider and the slots
rests, under `RootHeld` (§49.7), on their root authority, held by the current frame. -/
theorem calm_providerOK (hw : WF3 s) (hpo : ProviderOK s pr slots) (hc : Calm pr slots s s') :
    ProviderOK s' pr slots := by
  have hleaf : ∀ q, isLeaf s'.P q ↔ isLeaf s.P q := by
    intro q; simp only [isLeaf, hc.len, hc.par]
  have hfp : ∀ q, footprint s'.P q = footprint s.P q := footprint_congr hc.len hc.par
  have hnd : ∀ q ∈ pr :: slots, ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' →
      y'.active = true →
      y'.origin ≠ none → q ∉ y'.footprint := by
    intro q hq j y' hy' ha ho hqf
    obtain ⟨y, hy, ha0, ho0, hq0⟩ := hc.noDer j y' hy' ha ho q hq hqf
    have h := hpo.noDerived q hq j (List.mem_range.2 (lt_of_getElem? hy))
    rw [hy] at h
    exact h ha0 ho0 hq0
  refine ⟨fun q hq => (hleaf q).2 (hpo.leaf q hq),
    fun q hq => by rw [hc.par]; exact hpo.noParent q hq, ?_, ?_, ?_, ?_,
    fun l hl => hc.init l (by rw [← hfp]; exact hl) (hpo.init l (by rw [← hfp]; exact hl)),
    hpo.nodup⟩
  · intro q hq
    obtain ⟨pl, hpl, ho⟩ := hpo.get hq
    obtain ⟨pl', hpl', ho'⟩ := hc.ownFix q pl hpl (by rw [ho]; trivial)
    rw [hpl']; show pl'.owner = _; rw [ho', ho, hc.top]
  · intro q hq
    obtain ⟨pl, hpl, ho⟩ := hpo.get hq
    exact hc.usable_frame hpl ho (hpo.usable q hq)
  · intro q hq
    obtain ⟨pl, hpl, ho⟩ := hpo.get hq
    have hu := hpo.usable q hq
    obtain ⟨i, z, prq, hz, hza, hzo, hzm, hprq, hzh, hzf⟩ :=
      hw.rootHeld q ⟨hu.lt, hpo.noParent q hq⟩ hu
    rw [hpl] at hprq; cases hprq
    rw [ho] at hzh
    obtain ⟨z', hz', hz'a, hz'm, hz'h, hz'f⟩ := hc.root i z hz hza hzo hzh
    have hle : Mode.modify.le z'.mode := by rw [hz'm, hzm]; exact Mode.le_refl Mode.modify
    have hex : s'.ExercisableAt i .modify := .base hz' hz'a hle (by rw [hz'h, hzh, hc.top])
    refine ⟨i, List.mem_range.2 (lt_of_getElem? hz'), hex, fun l hl => ?_⟩
    have hl' : l ∈ footprint s.P q := by rw [← hfp]; exact hl
    have hlq : l = q := footprint_leaf (hpo.leaf q hq) hl'
    have hlz : l ∈ z'.footprint := by rw [hz'f]; exact (hzf l).2 hl'
    have hdesc : descModes s' i l = [] := by
      unfold descModes
      rw [List.filterMap_eq_nil_iff]
      intro j _
      cases hj : s'.A[j]? with
      | none => rfl
      | some y =>
        show (if y.active = true ∧ l ∈ y.footprint ∧ i ∈ s'.ancs j then some y.mode else none) = none
        have hn : ¬ (y.active = true ∧ l ∈ y.footprint ∧ i ∈ s'.ancs j) := by
          rintro ⟨ha, hly, hi⟩
          have horg : y.origin ≠ none := by
            intro e
            have : s'.org j = none := by simp only [S3.org, hj, Option.bind_some, e]
            rw [S3.ancs, chain_none this] at hi; cases hi
          rw [hlq] at hly
          exact hnd q hq j y hj ha horg hly
        simp only [hn, ↓reduceIte]
    unfold Allows effective
    rw [hz']
    simp only [hz'a, hlz, and_self, ↓reduceIte, hdesc, effOf, OptP]
    exact hle
  · intro q hq j _
    cases hj : s'.A[j]? with
    | none => trivial
    | some y' => exact fun ha ho => hnd q hq j y' hj ha ho

end Calm

/-! ## Every hygienic step is calm (§60–§69, §74, §75) -/

section Ops

variable {pr : Nat} {slots : List Nat} {s s' : S3}

/-- The current frame is on the stack (§49.1). -/
theorem top_mem (hw : WF3 s) : s.top ∈ s.F := by
  unfold S3.top
  cases h : s.F with
  | nil => exact absurd h hw.frames.1
  | cons f fs => exact .head _

/-- A place of `pr :: slots` is no part of another place (§40, `ProviderOK`). -/
theorem ProviderOK.partOf_eq (hpo : ProviderOK s pr slots) {q r : Nat} (hq : q ∈ pr :: slots)
    (h : partOf s.P q r) : q = r :=
  partOf_noParent (hpo.noParent q hq) h

/-- A leaf of the provider is the provider (§40, `ProviderOK`). -/
theorem ProviderOK.fp_pr (hpo : ProviderOK s pr slots) {l : Nat} (hl : l ∈ footprint s.P pr) :
    l = pr :=
  footprint_leaf (hpo.leaf pr (.head _)) hl

/-- An authority map that may only deactivate (§62, §69, §70). -/
def Deact (f : Authority → Authority) : Prop := ∀ y, f y = y ∨ f y = { y with active := false }

/-- What a deactivating map keeps of an authority (§42). -/
theorem deact_get {f : Authority → Authority} (hf : Deact f) {A : List Authority} {j : Nat}
    {y' : Authority} (h : (A.map f)[j]? = some y') :
    ∃ y, A[j]? = some y ∧ f y = y' ∧ (y'.active = true → y.active = true) ∧
      y'.origin = y.origin ∧ y'.footprint = y.footprint := by
  rw [List.getElem?_map] at h
  cases hj : A[j]? with
  | none => rw [hj] at h; cases h
  | some y =>
    rw [hj] at h; cases h
    refine ⟨y, rfl, rfl, ?_⟩
    rcases hf y with e | e <;> rw [e]
    · exact ⟨id, rfl, rfl⟩
    · exact ⟨fun h => (by cases h), rfl, rfl⟩

/-- `noDer` from a description of the authorities after the step (§42). -/
theorem noDer_of
    (h : ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' → y'.active = true →
      (∃ y : Authority, s.A[j]? = some y ∧ y.active = true ∧ y'.origin = y.origin ∧
        y'.footprint = y.footprint) ∨ Avoids (pr :: slots) y'.footprint) :
    ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' → y'.active = true → y'.origin ≠ none →
      ∀ q ∈ pr :: slots, q ∈ y'.footprint →
        ∃ y : Authority, s.A[j]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ q ∈ y.footprint := by
  intro j y' hy' ha ho q hq hqf
  rcases h j y' hy' ha with ⟨y, hy, hya, hyo, hyf⟩ | hav
  · exact ⟨y, hy, hya, by rw [← hyo]; exact ho, by rw [← hyf]; exact hqf⟩
  · exact absurd hq (hav q hqf)

/-- Calm from a step that keeps the places, the stack and the death markers (§40). -/
theorem calm_of (hP : s'.P = s.P) (hF : s'.F = s.F) (hd : s'.dead = s.dead)
    (hI : ∀ l ∈ footprint s.P pr, s.I l = .init → s'.I l = .init)
    (hN : ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' → y'.active = true →
      (∃ y : Authority, s.A[j]? = some y ∧ y.active = true ∧ y'.origin = y.origin ∧
        y'.footprint = y.footprint) ∨ Avoids (pr :: slots) y'.footprint)
    (hR : ∀ (i : Nat) (z : Authority), s.A[i]? = some z → z.active = true → z.origin = none →
      z.holder = .frame s.top → ∃ z' : Authority, s'.A[i]? = some z' ∧ z'.active = true ∧
        z'.mode = z.mode ∧ z'.holder = z.holder ∧ z'.footprint = z.footprint) :
    Calm pr slots s s' where
  len := by rw [hP]
  par := by rw [hP]
  frames := hF
  ownFix q pl h _ := ⟨pl, by rw [hP]; exact h, rfl⟩
  ownBack q pl h _ := ⟨pl, by rw [← hP]; exact h, rfl⟩
  dead _ _ _ _ := by rw [hd]
  init := hI
  noDer := noDer_of hN
  root := hR

/-- Calm from a step that keeps the authorities, the places, the stack and the death markers. -/
theorem calm_of_A (hP : s'.P = s.P) (hF : s'.F = s.F) (hd : s'.dead = s.dead) (hA : s'.A = s.A)
    (hI : ∀ l ∈ footprint s.P pr, s.I l = .init → s'.I l = .init) : Calm pr slots s s' :=
  calm_of hP hF hd hI
    (fun j y' h ha => .inl ⟨y', by rw [← hA]; exact h, ha, rfl, rfl⟩)
    (fun i z h ha _ _ => ⟨z, by rw [hA]; exact h, ha, rfl, rfl, rfl⟩)

/-- Calm from a step that appends authorities whose footprints avoid the provider and the slots
(§60, §61). -/
theorem calm_of_add (hP : s'.P = s.P) (hF : s'.F = s.F) (hd : s'.dead = s.dead) (hI : s'.I = s.I)
    {new : List Authority} (hA : s'.A = s.A ++ new) (hnew : ∀ y ∈ new, Avoids (pr :: slots) y.footprint) :
    Calm pr slots s s' :=
  calm_of hP hF hd (fun l _ h => by rw [hI]; exact h)
    (fun j y' h ha => by
      rw [hA] at h
      by_cases hj : j < s.A.length
      · rw [List.getElem?_append_left hj] at h
        exact .inl ⟨y', h, ha, rfl, rfl⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h
        exact .inr (hnew y' (List.mem_of_getElem? h)))
    (fun i z h ha _ _ => ⟨z, by rw [hA, List.getElem?_append_left (lt_of_getElem? h)]; exact h,
      ha, rfl, rfl, rfl⟩)

/-- A transfer that names neither the provider nor a slot is calm (§63; B2.1.4). -/
theorem calm_transfer (hw : WF3 s) (hpo : ProviderOK s pr slots) {src dst : Nat}
    (hav : Avoids (pr :: slots) [src, dst]) (hdst : dst < s.P.length) :
    Calm pr slots s (transferEff s src dst) where
  len := transfer_len s src dst
  par := transfer_parentOf s src dst
  frames := rfl
  ownFix q pl h hk := by
    refine ⟨_, by rw [transfer_P_get, h]; rfl, ?_⟩
    have hn : ¬ heldIn s.P src pl.owner := by
      cases ho : pl.owner with
      | frame f => exact id
      | place o =>
        intro hh
        rw [ho] at hk
        exact hav src (.head _) (hpo.partOf_eq hk hh ▸ hk)
    simp only [hn, ↓reduceIte]
  ownBack q pl' h hk := by
    rw [transfer_P_get] at h
    cases hq : s.P[q]? with
    | none => rw [hq] at h; cases h
    | some pl =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      by_cases hh : heldIn s.P src pl.owner
      · exfalso
        simp only [hh, ↓reduceIte] at h
        subst h
        cases ho : pl.owner with
        | frame f => rw [ho] at hh; exact hh
        | place r =>
          rw [ho] at hk
          simp only [mvTo, KeyOwner] at hk
          cases hc : corr s.P src dst r with
          | none =>
            rw [hc] at hk
            exact hav dst (.tail _ (.head _)) hk
          | some c =>
            rw [hc] at hk
            have hp := corr_partOf hw hdst (r + 1) r c (Nat.lt_succ_self r) hc
            exact hav dst (.tail _ (.head _)) (hpo.partOf_eq hk hp ▸ hk)
      · simp only [hh, ↓reduceIte] at h
        exact ⟨pl, rfl, by rw [h]⟩
  dead _ _ _ _ := rfl
  init l hl h := by
    have hlp := hpo.fp_pr hl
    subst hlp
    show (if l ∈ footprint s.P dst then _ else if l ∈ footprint s.P src then _ else _) = _
    have hns : l ∉ footprint s.P src := fun hm =>
      hav src (.head _) (hpo.partOf_eq (.head _) (mem_footprint.1 hm).2.2 ▸ .head _)
    by_cases hd : l ∈ footprint s.P dst
    · simp only [hd, ↓reduceIte]
    · simp only [hd, hns, ↓reduceIte]; exact h
  noDer := noDer_of fun j y' h ha => by
    rw [transfer_A_get] at h
    cases hj : s.A[j]? with
    | none => rw [hj] at h; cases h
    | some y =>
      rw [hj] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      by_cases hh : heldIn s.P src y.holder
      · simp only [hh, ↓reduceIte] at ha ⊢
        exact .inl ⟨y, rfl, ha, rfl, rfl⟩
      · simp only [hh, ↓reduceIte] at ha ⊢
        exact .inl ⟨y, rfl, ha, rfl, rfl⟩
  root i z h ha _ hh := by
    refine ⟨z, ?_, ha, rfl, rfl, rfl⟩
    rw [transfer_A_get, h]
    have : ¬ heldIn s.P src z.holder := by rw [hh]; exact id
    simp only [Option.map_some, this, ↓reduceIte]

/-- An `endUse` of a place that is neither the provider nor a slot is calm (§69; B2.1.4). -/
theorem calm_endUse (hw : WF3 s) (hpo : ProviderOK s pr slots) {p : Nat}
    (hav : Avoids (pr :: slots) [p]) : Calm pr slots s (endUseEff s p) := by
  have hown : ∀ q pl, s.P[q]? = some pl → KeyOwner pr slots pl.owner → ¬ OwnedIn s.P p q := by
    intro q pl hpl hk hin
    cases hin with
    | @direct _ o pl0 hpl0 ho0 hpart =>
      rw [hpl] at hpl0; cases hpl0
      rw [ho0] at hk
      exact hav p (.head _) (hpo.partOf_eq hk hpart ▸ hk)
    | @step _ o pl0 hpl0 ho0 hin' =>
      rw [hpl] at hpl0; cases hpl0
      rw [ho0] at hk
      obtain ⟨plo, hplo, hoo⟩ := hpo.get hk
      cases hin' with
      | direct h1 h2 _ => rw [hplo] at h1; cases h1; rw [hoo] at h2; cases h2
      | step h1 h2 _ => rw [hplo] at h1; cases h1; rw [hoo] at h2; cases h2
  have hdeact1 : Deact fun y : Authority =>
      if heldIn s.P p y.holder then { y with active := false } else y := by
    intro y; by_cases h : heldIn s.P p y.holder
    · exact .inr (by simp only [h, ↓reduceIte])
    · exact .inl (by simp only [h, ↓reduceIte])
  have hdeact2 : Deact fun y : Authority =>
      if HolderLive (endUseS s p) y.holder then y else { y with active := false } := by
    intro y; by_cases h : HolderLive (endUseS s p) y.holder
    · exact .inl (by simp only [h, ↓reduceIte])
    · exact .inr (by simp only [h, ↓reduceIte])
  have hA : ∀ j : Nat, (endUseEff s p).A[j]? =
      (((s.A.map fun y : Authority =>
        if heldIn s.P p y.holder then { y with active := false } else y).map fun y =>
          if HolderLive (endUseS s p) y.holder then y else { y with active := false })[j]?) :=
    fun _ => rfl
  exact {
    len := rfl
    par := rfl
    frames := rfl
    ownFix := fun q pl h _ => ⟨pl, h, rfl⟩
    ownBack := fun q pl h _ => ⟨pl, h, rfl⟩
    dead := fun q pl hpl hk => by
      show (s.dead q || decide (OwnedIn s.P p q)) = s.dead q
      simp only [hown q pl hpl hk, decide_false, Bool.or_false]
    init := fun l hl h => by
      have hlp := hpo.fp_pr hl
      subst hlp
      show (if l ∈ footprint s.P p then _ else s.I l) = _
      have hnp : l ∉ footprint s.P p := fun hm =>
        hav p (.head _) (hpo.partOf_eq (.head _) (mem_footprint.1 hm).2.2 ▸ .head _)
      simp only [hnp, ↓reduceIte]; exact h
    noDer := noDer_of fun j y' h ha => by
      rw [hA] at h
      obtain ⟨y1, h1, -, ha1, ho1, hf1⟩ := deact_get hdeact2 h
      obtain ⟨y, h0, -, ha0, ho0, hf0⟩ := deact_get hdeact1 h1
      exact .inl ⟨y, h0, ha0 (ha1 ha), by rw [ho1, ho0], by rw [hf1, hf0]⟩
    root := fun i z h ha _ hh => by
      refine ⟨z, ?_, ha, rfl, rfl, rfl⟩
      rw [hA, List.getElem?_map, List.getElem?_map, h]
      have h1 : ¬ heldIn s.P p z.holder := by rw [hh]; exact id
      have h2 : HolderLive (endUseS s p) z.holder := by
        rw [hh]; exact (top_mem hw : s.top ∈ s.F)
      simp only [Option.map_some, h1, h2, ↓reduceIte] }

/-- **Every hygienic `ok` step is calm** (B2.1.4; §60–§69, §74, §75), under `WF3` (§49). -/
theorem hygOp_calm {k : K} {op : KernelOp} (hw : WF3 s) (hpo : ProviderOK s pr slots)
    (hh : HygOp slots pr op) (h : op.Step k s (.ok s')) : Calm pr slots s s' := by
  cases op with
  | derive src region m =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_add rfl rfl rfl rfl rfl fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hh
  | split src rs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_add rfl rfl rfl rfl rfl fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy; exact hh r hr
  | release a =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    obtain ⟨x, hx, -⟩ := hpre.active
    have hxo : x.origin ≠ none := (optP_some hx hpre.derived :)
    have hA : (releaseEff s a).A = s.A.set a { x with active := false } := by
      simp only [releaseEff, hx]
    refine calm_of (by simp only [releaseEff, hx]) (by simp only [releaseEff, hx])
      (by simp only [releaseEff, hx]) (fun l _ h => by simp only [releaseEff, hx]; exact h)
      (fun j y' h ha => ?_) (fun i z h ha ho _ => ?_)
    · rw [hA] at h
      by_cases hj : a = j
      · subst hj
        rw [List.getElem?_set_self (lt_of_getElem? hx)] at h
        cases h; cases ha
      · rw [List.getElem?_set_ne hj] at h
        exact .inl ⟨y', h, ha, rfl, rfl⟩
    · have hia : a ≠ i := by
        rintro rfl; rw [hx] at h; cases h; exact hxo ho
      exact ⟨z, by rw [hA, List.getElem?_set_ne hia]; exact h, ha, rfl, rfl, rfl⟩
  | transfer src dst =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_transfer hw hpo hh hpre.dstUsable.lt
  | depend q x =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_A rfl rfl rfl rfl fun _ _ h => h
  | enter => exact hh.elim
  | exit => exact hh.elim
  | read a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_A rfl rfl rfl rfl fun _ _ h => h
  | write a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_A rfl rfl rfl rfl fun l _ h => by
      show (if l ∈ ls then _ else _) = _
      split <;> first | rfl | exact h
  | writeShared a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_A rfl rfl rfl rfl fun l _ h => by
      show (if l ∈ ls then _ else _) = _
      split <;> first | rfl | exact h
  | pin p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_A rfl rfl rfl rfl fun _ _ h => h
  | unpin o =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_of_A rfl rfl rfl rfl fun _ _ h => h
  | endUse p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact calm_endUse hw hpo hh
  | free => exact hh.elim
  | alloc => exact hh.elim
  | store a p =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have hdh := hpre.derivedHeld
    cases hx : s.A[a]? with
    | none => rw [hx] at hdh; exact hdh.elim
    | some x =>
    have hxo : x.origin ≠ none := by rw [hx] at hdh; exact hdh.2.1
    have hA : (storeEff s a p).A = s.A.set a { x with holder := .place p } := by
      simp only [storeEff, hx]
    refine calm_of (by simp only [storeEff, hx]) (by simp only [storeEff, hx])
      (by simp only [storeEff, hx]) (fun l _ h => ?_) (fun j y' h ha => ?_)
      (fun i z h ha ho _ => ?_)
    · simp only [storeEff, hx]
      show (if l = p then _ else _) = _
      split <;> first | rfl | exact h
    · rw [hA] at h
      by_cases hj : a = j
      · subst hj
        rw [List.getElem?_set_self (lt_of_getElem? hx)] at h
        cases h
        exact .inl ⟨x, hx, ha, rfl, rfl⟩
      · rw [List.getElem?_set_ne hj] at h
        exact .inl ⟨y', h, ha, rfl, rfl⟩
    · have hia : a ≠ i := by
        rintro rfl; rw [hx] at h; cases h; exact hxo ho
      exact ⟨z, by rw [hA, List.getElem?_set_ne hia]; exact h, ha, rfl, rfl, rfl⟩

/-- **Hygienic requests keep units, load and provider** (B2.1.4; §60–§69, §74, §75): an `ok` step of a request hygienic
for the provider and the slots keeps every unit in both directions, every size, the load and
`ProviderOK`, from `ProviderOK` and `WF3` (§49) before the step. -/
theorem hygOp_keeps {k : K} {op : KernelOp} (hw : WF3 s) (hpo : ProviderOK s pr slots)
    (hh : HygOp slots pr op) (h : op.Step k s (.ok s')) :
    (∀ u, IsUnit s' slots u ↔ IsUnit s slots u) ∧ (∀ u, size s' u = size s u) ∧
      load s' slots = load s slots ∧ ProviderOK s' pr slots :=
  have hc := hygOp_calm hw hpo hh h
  ⟨calm_isUnit hpo hc, calm_size hc, calm_load hpo hc, calm_providerOK hw hpo hc⟩

end Ops

end Ern.ControlFlow.B2
