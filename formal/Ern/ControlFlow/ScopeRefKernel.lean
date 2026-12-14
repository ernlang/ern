import Ern.ControlFlow.UnitCapacity
import Ern.ControlFlow.UnitHygiene
import Ern.ConcurrencyModel.Steps

/-!
# Units and provider across the steps of a scope, at the grain of the kernel

Exploratory formalization of B2.1.4 and B2.1.5 of the control flow design text, on the kernel of
Spec 1 and on the view of a context (Spec 2, C2):

* `providerOK_keep`: `ProviderOK` is kept by a step that keeps the provider and the slots, their
  root authority and their initialization (§40, §43, §71.2);
* `alloc_units`, `alloc_providerOK`: an allocation for a slot keeps the former units, creates
  one unit, its root, and keeps `ProviderOK` (§71);
* `free_units`, `free_providerOK`: the `free` of a unit removes it, keeps the other units and
  `ProviderOK` (§70);
* `hygC_calm`: a hygienic request executed by a context is calm on its view (C2; §60–§69, §74,
  §75).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree Ern.ConcurrencyModel

/-! ## `ProviderOK` across a step (§40, §43, §71.2) -/

/-- **`ProviderOK` is kept** (B2.1.4; §40, §43, §71.2) by a step that keeps, for the provider and
the slots, their place, their leaf status, the current frame, their usability, the initialization
of the provider, the absence of an active derived authority over them, and the root authority over
each of them held by the current frame. -/
theorem providerOK_keep {pr : Nat} {slots : List Nat} {s s' : S3} (hw : WF3 s)
    (hpo : ProviderOK s pr slots)
    (hget : ∀ q ∈ pr :: slots, s'.P[q]? = s.P[q]?)
    (hleaf : ∀ q ∈ pr :: slots, isLeaf s'.P q)
    (hpar : ∀ q ∈ pr :: slots, parentOf s'.P q = none)
    (htop : s'.top = s.top)
    (hus : ∀ q ∈ pr :: slots, s'.Usable q)
    (hinit : s'.I pr = s.I pr)
    (hnoDer : ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' → y'.active = true →
      y'.origin ≠ none → ∀ q ∈ pr :: slots, q ∈ y'.footprint →
      ∃ y : Authority, s.A[j]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ q ∈ y.footprint)
    (hroot : ∀ q ∈ pr :: slots, ∀ (i : Nat) (z : Authority), s.A[i]? = some z → z.active = true →
      z.origin = none → z.holder = .frame s.top → (∀ l, l ∈ z.footprint ↔ l ∈ footprint s.P q) →
      ∃ z' : Authority, s'.A[i]? = some z' ∧ z'.active = true ∧ z'.mode = z.mode ∧
        z'.holder = z.holder ∧ z'.footprint = z.footprint) :
    ProviderOK s' pr slots := by
  have hnd : ∀ q ∈ pr :: slots, ∀ (j : Nat) (y' : Authority), s'.A[j]? = some y' →
      y'.active = true → y'.origin ≠ none → q ∉ y'.footprint := by
    intro q hq j y' hy' ha ho hqf
    obtain ⟨y, hy, ha0, ho0, hq0⟩ := hnoDer j y' hy' ha ho q hq hqf
    have h := hpo.noDerived q hq j (List.mem_range.2 (lt_of_getElem? hy))
    rw [hy] at h
    exact h ha0 ho0 hq0
  refine ⟨hleaf, hpar, ?_, hus, ?_, ?_, ?_, hpo.nodup⟩
  · intro q hq
    rw [hget q hq, htop]; exact hpo.frameOwned q hq
  · intro q hq
    obtain ⟨pl, hpl, ho⟩ := hpo.get hq
    have hu := hpo.usable q hq
    obtain ⟨i, z, prq, hz, hza, hzo, hzm, hprq, hzh, hzf⟩ :=
      hw.rootHeld q ⟨hu.lt, hpo.noParent q hq⟩ hu
    rw [hpl] at hprq; cases hprq
    rw [ho] at hzh
    obtain ⟨z', hz', hz'a, hz'm, hz'h, hz'f⟩ := hroot q hq i z hz hza hzo hzh hzf
    have hle : Mode.modify.le z'.mode := by rw [hz'm, hzm]; exact Mode.le_refl Mode.modify
    have hex : s'.ExercisableAt i .modify := .base hz' hz'a hle (by rw [hz'h, hzh, htop])
    refine ⟨i, List.mem_range.2 (lt_of_getElem? hz'), hex, fun l hl => ?_⟩
    have hlq : l = q := footprint_leaf (hleaf q hq) hl
    have hqq : q ∈ footprint s.P q :=
      mem_footprint.2 ⟨hu.lt, hpo.leaf q hq, hu.lt, .inl rfl⟩
    have hlz : l ∈ z'.footprint := by rw [hz'f, hlq]; exact (hzf q).2 hqq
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
  · intro l hl
    have hpr : pr ∈ pr :: slots := List.mem_cons_self
    have hlq : l = pr := footprint_leaf (hleaf pr hpr) hl
    subst hlq
    have hu := hpo.usable l hpr
    rw [hinit]
    exact hpo.init l (mem_footprint.2 ⟨hu.lt, hpo.leaf l hpr, hu.lt, .inl rfl⟩)

/-! ## Allocation (§71) -/

/-- **An allocation for a slot and the units** (§71, `ok` effect; B2.1.4). Under `WF3` (§49): the
former places keep their unit status; the new root is a unit; no place beyond it is one. -/
theorem alloc_units {k : K} {slots : List Nat} {pr ow : Nat} {ls : LocalShape} {s s' : S3}
    (hw : WF3 s) (how : ow ∈ slots) (h : AllocStep k pr ow ls s (.ok s')) :
    (∀ u, u < s.P.length → (IsUnit s' slots u ↔ IsUnit s slots u)) ∧
      IsUnit s' slots s.P.length ∧ ∀ u, s.P.length < u → ¬ IsUnit s' slots u := by
  have hf := alloc_ok_facts h
  cases h with
  | ok hst _ =>
  have hlen : (allocEff s ow ls).P.length = s.P.length + ls.length := hf.2.1
  refine ⟨fun u hu => ?_, (alloc_load hw how (.ok hst ‹_›)).1, fun u hu hun => ?_⟩
  · have hget : (allocEff s ow ls).P[u]? = s.P[u]? := Alloc.allocP_lt hu
    unfold IsUnit OwnedRoot
    rw [hget]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => Alloc.usable_back hw h hu, Alloc.usable_old⟩
  · obtain ⟨hr, -, hus⟩ := hun
    have hpo : parentOf (allocEff s ow ls).P u = none := by
      unfold OwnedRoot at hr
      unfold parentOf
      cases hq : (allocEff s ow ls).P[u]? with
      | none => rfl
      | some pl => rw [hq] at hr; exact hr.1
    have := hf.2.2.2.2.2.1 u (Nat.le_of_lt hu) hus.lt hpo
    omega

/-- **An allocation keeps `ProviderOK`** (§71, `ok` effect; B2.1.4), under `WF3` (§49): the
places, parents, owners, usability and initialization of the provider and the slots are those of
the former places; the new authority is a root authority. -/
theorem alloc_providerOK {k : K} {slots : List Nat} {pr pr' ow : Nat} {ls : LocalShape}
    {s s' : S3} (hw : WF3 s) (hpo : ProviderOK s pr slots)
    (h : AllocStep k pr' ow ls s (.ok s')) : ProviderOK s' pr slots := by
  have hf := alloc_ok_facts h
  cases h with
  | ok hst _ =>
  have hlt : ∀ q ∈ pr :: slots, q < s.P.length := fun q hq => (hpo.usable q hq).lt
  have hget : ∀ q ∈ pr :: slots, (allocEff s ow ls).P[q]? = s.P[q]? :=
    fun q hq => Alloc.allocP_lt (hlt q hq)
  have hA : (allocEff s ow ls).A = s.A ++
      [⟨.modify, none, footprint (allocEff s ow ls).P s.P.length, .place ow, true⟩] := hf.2.2.2.2.2.2.1
  refine providerOK_keep hw hpo hget ?_ ?_ rfl
    (fun q hq => Alloc.usable_old (hpo.usable q hq)) ?_ ?_ ?_
  · intro q hq r hr hrq
    by_cases hrl : r < s.P.length
    · have : parentOf (allocEff s ow ls).P r = parentOf s.P r := by
        unfold parentOf
        rw [show (allocEff s ow ls).P[r]? = s.P[r]? from Alloc.allocP_lt hrl]
      rw [this] at hrq
      exact hpo.leaf q hq r hrl hrq
    · obtain ⟨hge, -⟩ := Alloc.parentOf_ge hst.shapeOK (Nat.le_of_not_lt hrl) hrq
      have := hlt q hq
      omega
  · intro q hq
    unfold parentOf; rw [hget q hq]; exact hpo.noParent q hq
  · show (if s.P.length ≤ pr then _ else s.I pr) = s.I pr
    simp only [Nat.not_le.2 (hlt pr List.mem_cons_self), ↓reduceIte]
  · intro j y' hy' ha ho q _ hq
    rw [hA] at hy'
    by_cases hj : j < s.A.length
    · rw [List.getElem?_append_left hj] at hy'
      exact ⟨y', hy', ha, ho, hq⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hy'
      cases e : j - s.A.length with
      | zero => rw [e] at hy'; cases hy'; exact absurd rfl ho
      | succ n => rw [e] at hy'; cases hy'
  · intro q _ i z hz ha _ _ _
    refine ⟨z, ?_, ha, rfl, rfl, rfl⟩
    rw [hA, List.getElem?_append_left (lt_of_getElem? hz)]; exact hz

/-! ## `free` (§70) -/

/-- **The `free` of a unit and the units** (§70, `ok` effect; B2.1.4). When the slots are places
with no structural parent owned by a frame: after an `ok` `free` of a unit `u`, `u` is no longer a
unit and every other place keeps its unit status. -/
theorem free_units {k : K} {slots : List Nat} {u auth : Nat} {s s' : S3}
    (hsl : ∀ sl ∈ slots, parentOf s.P sl = none ∧
      OptP (s.P[sl]?) (fun pl => pl.owner.isPlace = false) False)
    (hu : IsUnit s slots u) (h : FreeStep k u auth s (.ok s')) :
    ¬ IsUnit s' slots u ∧ ∀ v, v ≠ u → (IsUnit s' slots v ↔ IsUnit s slots v) := by
  refine ⟨free_not_unit h, ?_⟩
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  obtain ⟨hur, ⟨slu, hslu, huo⟩, huu⟩ := hu
  obtain ⟨plu, hplu⟩ : ∃ pl, s.P[u]? = some pl := by
    unfold OwnedRoot at hur
    cases hq : s.P[u]? with
    | none => rw [hq] at hur; exact hur.elim
    | some pl => exact ⟨pl, rfl⟩
  have hur' : plu.parent = none ∧ plu.owner.isPlace = true :=
    by unfold OwnedRoot at hur; rw [hplu] at hur; exact hur
  have hdead : ∀ q, (freeS s u).dead q = (s.dead q || decide (FreedPlace s.P u q)) := fun _ => rfl
  have hUs : ∀ q, (freeEff s u).Usable q ↔ (freeS s u).Usable q := fun q => cleanup_usable _ q
  have hnslot : ∀ sl ∈ slots, ¬ FreedPlace s.P u sl := by
    intro sl hsl' hfp
    obtain ⟨hsp, hso⟩ := hsl sl hsl'
    rcases hfp with hpo | hown
    · have e := partOf_noParent hsp hpo
      subst e
      have h' : plu.owner.isPlace = false := (optP_some hplu hso :)
      rw [hur'.2] at h'; cases h'
    · cases hown with
      | @direct _ _ pl hpl ho _ =>
        have h' : pl.owner.isPlace = false := (optP_some hpl hso :)
        rw [ho] at h'; cases h'
      | @step _ _ pl hpl ho _ =>
        have h' : pl.owner.isPlace = false := (optP_some hpl hso :)
        rw [ho] at h'; cases h'
  have hnv : ∀ v sl, v ≠ u → sl ∈ slots → parentOf s.P v = none →
      OptP (s.P[v]?) (fun pl => pl.owner = .place sl) False → ¬ FreedPlace s.P u v := by
    intro v sl hvu hsl' hvp hvo hfp
    rcases hfp with hpo | hown
    · exact hvu (partOf_noParent hvp hpo)
    · cases hown with
      | @direct _ o pl hpl ho hpart =>
        have h' : pl.owner = .place sl := (optP_some hpl hvo :)
        rw [h'] at ho; cases ho
        exact hnslot sl hsl' (.inl hpart)
      | @step _ o pl hpl ho hown' =>
        have h' : pl.owner = .place sl := (optP_some hpl hvo :)
        rw [h'] at ho; cases ho
        exact hnslot sl hsl' (.inr hown')
  have hback : ∀ q, (freeEff s u).Usable q → s.Usable q := fun q h =>
    S3.Usable.mono (s := s) (s' := freeS s u) rfl (fun _ h => h)
      (fun q h => by rw [hdead, Bool.or_eq_false_iff] at h; exact h.1) ((hUs q).1 h)
  have hslot : ∀ sl ∈ slots, s.Usable sl → (freeS s u).Usable sl := by
    intro sl hsl' h
    cases h with
    | frame hpl hd ho hf =>
      refine .frame hpl ?_ ho hf
      rw [hdead, hd, Bool.false_or, decide_eq_false_iff_not]
      exact hnslot sl hsl'
    | @place _ _ pl hpl _ ho _ =>
      obtain ⟨-, hso⟩ := hsl sl hsl'
      have h' : pl.owner.isPlace = false := (optP_some hpl hso :)
      rw [ho] at h'; cases h'
  have hfwd : ∀ v sl, v ≠ u → sl ∈ slots → parentOf s.P v = none →
      OptP (s.P[v]?) (fun pl => pl.owner = .place sl) False → s.Usable v →
      (freeS s u).Usable v := by
    intro v sl hvu hsl' hvp hvo hv
    have hnf := hnv v sl hvu hsl' hvp hvo
    cases hv with
    | @frame _ _ pl hpl _ ho _ =>
      have h' : pl.owner = .place sl := (optP_some hpl hvo :)
      rw [h'] at ho; cases ho
    | @place _ _ pl hpl hd ho hou =>
      have h' : pl.owner = .place sl := (optP_some hpl hvo :)
      rw [h'] at ho; cases ho
      refine .place hpl ?_ h' (hslot _ hsl' hou)
      rw [hdead, hd, Bool.false_or, decide_eq_false_iff_not]
      exact hnf
  intro v hvu
  constructor
  · rintro ⟨hr, ho, hv⟩
    exact ⟨hr, ho, hback v hv⟩
  · rintro ⟨hr, ⟨sl, hsl', ho⟩, hv⟩
    have hvp : parentOf s.P v = none := by
      unfold parentOf
      cases hq : s.P[v]? with
      | none => rfl
      | some pl =>
        unfold OwnedRoot at hr; rw [hq] at hr; exact hr.1
    exact ⟨hr, ⟨sl, hsl', ho⟩, (hUs v).2 (hfwd v sl hvu hsl' hvp ho hv)⟩

/-- The slots of `ProviderOK` are places with no structural parent owned by a frame (§40). -/
theorem ProviderOK.slots_frame {pr : Nat} {slots : List Nat} {s : S3}
    (hpo : ProviderOK s pr slots) : ∀ sl ∈ slots, parentOf s.P sl = none ∧
      OptP (s.P[sl]?) (fun pl => pl.owner.isPlace = false) False := by
  intro sl hsl
  have hq : sl ∈ pr :: slots := List.mem_cons_of_mem _ hsl
  refine ⟨hpo.noParent sl hq, ?_⟩
  obtain ⟨pl, hpl, ho⟩ := hpo.get hq
  rw [hpl]; show pl.owner.isPlace = false; rw [ho]; rfl

/-- An authority after `free` is one of the state before, with its origin, footprint, mode and
holder, active only if it was (§70, `ok` effect). -/
theorem freeEff_A_get {s : S3} {u j : Nat} {y' : Authority} (h : (freeEff s u).A[j]? = some y') :
    ∃ y, s.A[j]? = some y ∧ y'.origin = y.origin ∧ y'.footprint = y.footprint ∧
      y'.mode = y.mode ∧ y'.holder = y.holder ∧ (y'.active = true → y.active = true) := by
  have hA : (freeEff s u).A = (s.A.map fun y =>
      if (∃ l ∈ y.footprint, FreedPlace s.P u l) ∨ heldIn s.P u y.holder then
        { y with active := false } else y).map fun y =>
      if HolderLive (freeS s u) y.holder then y else { y with active := false } := rfl
  rw [hA, List.getElem?_map, List.getElem?_map] at h
  cases hj : s.A[j]? with
  | none => rw [hj] at h; cases h
  | some y =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨y, rfl, ?_⟩
    subst h
    by_cases h1 : (∃ l ∈ y.footprint, FreedPlace s.P u l) ∨ heldIn s.P u y.holder
    · simp only [h1, ↓reduceIte]
      split <;> exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · simp only [h1, ↓reduceIte]
      split
      · exact ⟨rfl, rfl, rfl, rfl, id⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩

/-- **The `free` of a unit keeps `ProviderOK`** (§70, `ok` effect; B2.1.4), under `WF3` (§49):
the provider and the slots are not released, and neither is the root authority over each of them,
held by the current frame. -/
theorem free_providerOK {k : K} {slots : List Nat} {pr u auth : Nat} {s s' : S3} (hw : WF3 s)
    (hpo : ProviderOK s pr slots) (hu : IsUnit s slots u) (h : FreeStep k u auth s (.ok s')) :
    ProviderOK s' pr slots := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  obtain ⟨hur, ⟨slu, -, huo⟩, -⟩ := hu
  obtain ⟨plu, hplu⟩ : ∃ pl, s.P[u]? = some pl := by
    unfold OwnedRoot at hur
    cases hq : s.P[u]? with
    | none => rw [hq] at hur; exact hur.elim
    | some pl => exact ⟨pl, rfl⟩
  have hplo : plu.owner = .place slu := (optP_some hplu huo :)
  have hdead : ∀ q, (freeS s u).dead q = (s.dead q || decide (FreedPlace s.P u q)) := fun _ => rfl
  -- the provider and the slots are not released
  have hnf : ∀ q ∈ pr :: slots, ¬ FreedPlace s.P u q := by
    intro q hq hfp
    obtain ⟨pl, hpl, ho⟩ := hpo.get hq
    rcases hfp with hpo' | hown
    · have e := partOf_noParent (hpo.noParent q hq) hpo'
      subst e
      rw [hplu] at hpl; cases hpl
      rw [hplo] at ho; cases ho
    · cases hown with
      | @direct _ _ pl' hpl' ho' _ => rw [hpl] at hpl'; cases hpl'; rw [ho] at ho'; cases ho'
      | @step _ _ pl' hpl' ho' _ => rw [hpl] at hpl'; cases hpl'; rw [ho] at ho'; cases ho'
  have hfS : (freeEff s u).F = s.F := rfl
  have hPS : (freeEff s u).P = s.P := rfl
  refine providerOK_keep hw hpo (fun _ _ => rfl) (fun q hq => hpo.leaf q hq)
    (fun q hq => hpo.noParent q hq) rfl ?_ rfl ?_ ?_
  · intro q hq
    obtain ⟨pl, hpl, ho⟩ := hpo.get hq
    have hu := hpo.usable q hq
    refine (cleanup_usable _ q).2 (.frame hpl ?_ ho (by
      show s.top ∈ s.F; exact top_mem hw))
    rw [hdead, EndFree.dead_false hu, Bool.false_or, decide_eq_false_iff_not]
    exact hnf q hq
  · intro j y' hy' ha ho q _ hq
    obtain ⟨y, hy, hyo, hyf, -, -, hya⟩ := freeEff_A_get hy'
    exact ⟨y, hy, hya ha, by rw [← hyo]; exact ho, by rw [← hyf]; exact hq⟩
  · intro q hq i z hz ha _ hzh hzf
    have hnz : ¬ ((∃ l ∈ z.footprint, FreedPlace s.P u l) ∨ heldIn s.P u z.holder) := by
      rintro (⟨l, hl, hfl⟩ | hh)
      · have hlq : l = q := footprint_leaf (hpo.leaf q hq) ((hzf l).1 hl)
        subst hlq; exact hnf l hq hfl
      · rw [hzh] at hh; exact hh
    have hlive : HolderLive (freeS s u) z.holder := by
      rw [hzh]; show s.top ∈ s.F; exact top_mem hw
    refine ⟨z, ?_, ha, rfl, rfl, rfl⟩
    show (cleanup (freeS s u)).A[i]? = some z
    simp only [cleanup, freeS, List.map_map, List.getElem?_map, hz, Option.map_some,
      Function.comp, hnz, ↓reduceIte]
    have : HolderLive { s with
        dead := fun q => s.dead q || decide (FreedPlace s.P u q)
        A := s.A.map fun y =>
          if (∃ l ∈ y.footprint, FreedPlace s.P u l) ∨ heldIn s.P u y.holder then
            { y with active := false } else y } z.holder := hlive
    simp only [this, ↓reduceIte]

/-! ## Hygienic requests of a context (C2) -/

/-- **A hygienic request of a context is calm on its view** (B2.1.4; C2; §60–§69, §74, §75): the
`ok` step of a hygienic kernel operation by `c` writes back into the state a state calm with
respect to the view of `c`, under `WF3` and `ProviderOK` in that view. -/
theorem hygC_calm {k : K} {op : KernelOp} {c pr : Nat} {slots : List Nat} {s s' : SC}
    (hw : WF3 (s.view c)) (hpo : ProviderOK (s.view c) pr slots) (hh : HygOp slots pr op)
    (h : opStepC k op c s (.ok s')) : ∃ t, s' = s.set t ∧ Calm pr slots (s.view c) t := by
  cases op
  case transfer src dst =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨_, rfl, calm_transfer hw hpo hh hpre.dstUsable.lt⟩
  case depend q x =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨_, rfl, calm_of_A rfl rfl rfl rfl fun _ _ h => h⟩
  case store a p =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    refine ⟨_, rfl, ?_⟩
    have hdh := hpre.derivedHeld
    generalize s.view c = v at hdh hw hpo ⊢
    cases hx : v.A[a]? with
    | none => rw [hx] at hdh; exact hdh.elim
    | some x =>
    have hxo : x.origin ≠ none := by rw [hx] at hdh; exact hdh.2.1
    have hA : (storeEff v a p).A = v.A.set a { x with holder := .place p } := by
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
  case enter => exact hh.elim
  case exit => exact hh.elim
  case free => exact hh.elim
  case alloc => exact hh.elim
  all_goals
    obtain ⟨o₃, hR, ho⟩ := h
    cases o₃ with
    | ok t => cases ho; exact ⟨t, rfl, hygOp_calm hw hpo hh hR⟩
    | reject => cases ho
    | fail => cases ho

end Ern.ControlFlow.B2
