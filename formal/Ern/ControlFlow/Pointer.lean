import Ern.ControlFlow.Outstanding
import Ern.ControlFlow.Domains

/-!
# The designation through a stored authority (B1.1.4–6, B1.4, B3.9.1, B6.3.5)

The callee of a closure receives an environment, whose pointer fields hold authorities that no plan knows. The head `follow` reads such a field:

* it is the O9 of its leaf: its legality, its label, its observation and its effect are those of `readV` (`follow_reads`); only its result differs, and the same transition binds it;
* its result designates something in one case (`follow_binds`): an authority is stored in the leaf, hence active and derived; it is the only one (`StoredUnique`), the contents are its passive representation (`StoredRepr`), and the place is the one whose
  leaves are its footprint and whose ordered shape is the declared one;
* `HasShape.unique`: there is one such place at most; `pointee_derived`, `pointee_step`: it is the place designated at the O1 that has created the authority, and it stays so. An authority of an O2 on several places can have none;
* in every other case the result is the contents: a root authority held by its owner gives nothing (`follow_root`), and no authority is deduced from contents (`follow_residue`);
* `follow_private`: no read reveals an authority that a frame holds: a due reservation, a replacement before its engagement, the authority of the result of a call. An O8 ends this protection (`follow_stored`).

The leaf is ordinary, as that of a discriminant: this is a restriction of the representation.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-! ## The place of an ordered shape with given leaves (S1 §40, §63.2) -/

section
variable {P : List Place} {s : UnitShape}

theorem laid_len : (s.laid P).length = P.length + s.length := by simp [UnitShape.laid, UnitShape.at]

theorem laid_old {q : Nat} (hq : q < P.length) : parentOf (s.laid P) q = parentOf P q := by
  unfold parentOf UnitShape.laid
  rw [List.getElem?_append_left (by simpa using hq), List.getElem?_map]
  cases P[q]? <;> rfl

theorem laid_new {i : Nat} : parentOf (s.laid P) (P.length + i) = (s.up i).map (P.length + ·) := by
  unfold parentOf UnitShape.laid UnitShape.up UnitShape.at
  rw [List.getElem?_append_right (by simp), List.getElem?_map, List.getElem?_map, List.length_map, Nat.add_sub_cancel_left]
  cases s[i]? <;> rfl

theorem laid_none {q : Nat} (hq : P.length + s.length ≤ q) : parentOf (s.laid P) q = none := by
  unfold parentOf
  rw [List.getElem?_eq_none (by rw [laid_len]; exact hq)]; rfl

theorem laid_extends : Extends P (s.laid P) := ⟨by rw [laid_len]; omega, fun _ => laid_old, fun q r hq h => by
  rcases Nat.lt_or_ge q (P.length + s.length) with hl | hl
  · obtain ⟨i, rfl⟩ : ∃ i, q = P.length + i := ⟨q - P.length, by omega⟩
    rw [laid_new] at h
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
    omega
  · rw [laid_none hl] at h; cases h⟩

theorem laid_down (hs : s.OneRoot) (hd : ∀ q r, parentOf P q = some r → r < q) : ∀ q r, parentOf (s.laid P) q = some r → r < q := fun q r h => by
  rcases Nat.lt_or_ge q P.length with hq | hq
  · rw [laid_old hq] at h; exact hd q r h
  · rcases Nat.lt_or_ge q (P.length + s.length) with hl | hl
    · obtain ⟨i, rfl⟩ : ∃ i, q = P.length + i := ⟨q - P.length, by omega⟩
      rw [laid_new] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      have := hs.up_lt (by omega) hj
      omega
    · rw [laid_none hl] at h; cases h

theorem laid_grafted (hs : s.OneRoot) (hd : ∀ q r, parentOf P q = some r → r < q) : Grafted (s.laid P) P.length s :=
  ⟨by rw [laid_len]; exact Nat.le_refl _, fun _ _ => laid_new, fun q r h hr hr' => by
    have hlt := laid_down hs hd q r h
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge q (P.length + s.length) with hl | hl
    · exact hl
    · rw [laid_none hl] at h; cases h⟩

/-- `HasShape` decides the shape of an existing place, wherever a later state places the shape (S1 §63.2). -/
theorem hasShape_iff (hd : ∀ q r, parentOf P q = some r → r < q) {q : Nat} (hq : q < P.length) : HasShape P q s ↔ s.OneRoot ∧ Shaped P q s :=
  ⟨fun ⟨hs, h⟩ => ⟨hs, fun _ _ he hg => (graft_moves hs (laid_grafted hs hd) hg (laid_down hs hd) laid_extends he hq).2 h⟩, fun ⟨hs, h⟩ => ⟨hs, h _ _ laid_extends (laid_grafted hs hd)⟩⟩

/-- The laid places, as a state without authorities: the lemmas on the correspondences of S1 §63.2 apply to them. -/
private def laidState (s : UnitShape) (P : List Place) : S3 := { S3.init [] with P := s.laid P, F := [0], nF := 1, A := [], dead := fun _ => true }

private theorem laid_owner {q : Nat} {pl : Place} (h : (s.laid P)[q]? = some pl) : pl.owner = .frame 0 := by
  unfold UnitShape.laid at h
  rcases List.mem_append.1 (List.mem_of_getElem? h) with h | h <;> (obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; rfl)

private theorem dead_all {q : Nat} (h : (laidState s P).Usable q) : False := by
  cases h with
  | frame _ h => cases h
  | place _ h => cases h

private theorem laid_wf (hs : s.OneRoot) (hd : ∀ q r, parentOf P q = some r → r < q) : WF3 (laidState s P) where
  frames := ⟨by show ([0] : List Nat) ≠ []; nofun, by show ([0] : List Nat).Nodup; decide, fun f hf => by cases List.mem_singleton.1 (show f ∈ [0] from hf); exact Nat.one_pos⟩
  places q pl r hq hr := by
    have hq : (s.laid P)[q]? = some pl := hq
    have hp : parentOf (s.laid P) q = some r := by unfold parentOf; rw [hq]; exact hr
    have hlt := laid_down hs hd q r hp
    have hrl : r < (s.laid P).length := Nat.lt_trans hlt (lt_of_getElem? hq)
    exact ⟨_, List.getElem?_eq_getElem hrl, hlt, (laid_owner (List.getElem?_eq_getElem hrl)).trans (laid_owner hq).symm, rfl⟩
  owners := by
    refine ⟨fun q pl f hq ho => ?_, fun q pl o hq ho => ?_, fun _ hu => (dead_all hu).elim⟩
    · rw [laid_owner hq] at ho; cases ho; exact Nat.one_pos
    · rw [laid_owner hq] at ho; cases ho
  footprints a x h := by cases h
  origins a x o h := by cases h
  rootChain a x l h := by cases h
  rootHeld r _ hu := (dead_all hu).elim
  holders a x h := by cases h

/-- The number of the parts of a place of the shape `s` is that of the elements of `s` (S1 §40, §63.2). -/
theorem HasShape.count (hd : ∀ q r, parentOf P q = some r → r < q) {q : Nat} (h : HasShape P q s) : ((List.range (s.laid P).length).filter fun r => decide (partOf (s.laid P) r q)).length = s.length := by
  have hs := h.1
  have hg := laid_grafted (P := P) hs hd
  have hpos : 0 < s.length := List.length_pos_iff.2 hs.1
  have hb : P.length < (s.laid P).length := by rw [laid_len]; omega
  let L := (List.range (s.laid P).length).filter fun r => decide (partOf (s.laid P) r q)
  have hL : ∀ {r}, r ∈ L ↔ partOf (s.laid P) r q := fun {r} => by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨(·.2), fun h => ⟨h.1, h⟩⟩
  have hto : ∀ r ∈ L, ∃ i, i < s.length ∧ corr (s.laid P) q P.length r = some (P.length + i) := fun r hr => by
    have := h.2.1 r (List.mem_range.2 (hL.1 hr).1) (hL.1 hr)
    cases hc : corr (s.laid P) q P.length r with
    | none => rw [hc] at this; exact this.elim
    | some x =>
      obtain ⟨h₁, h₂⟩ := (hg.part hs).1 (corr_partOf (laid_wf hs hd) (src := q) (dst := P.length) hb _ r _ (Nat.lt_succ_self r) hc)
      exact ⟨x - P.length, by omega, by rw [show P.length + (x - P.length) = x by omega]⟩
  let f : Nat → Nat := fun r => (corr (s.laid P) q P.length r).getD 0
  have hf : ∀ r ∈ L, corr (s.laid P) q P.length r = some (f r) := fun r hr => by obtain ⟨i, -, hc⟩ := hto r hr; simp only [f, hc]; rfl
  have hnd : L.Nodup := (List.nodup_range).filter _
  have hmap : (L.map f).Nodup := by
    refine List.pairwise_map.2 (hnd.imp_of_mem fun {a b} ha hb' hne e => hne ?_)
    exact SyncInitAux.corr_inj (t := laidState s P) (laid_wf hs hd) hb (a + b + 1) a b (by omega) (by omega) (hf a ha) ((hf b hb').trans (congrArg some e.symm)) (hL.1 ha) (hL.1 hb')
  have hsub : ∀ x, x ∈ L.map f ↔ x ∈ List.range' P.length s.length := fun x => by
    rw [List.mem_map, List.mem_range']
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, hi, hc⟩ := hto r hr
      exact ⟨i, hi, by have := (hf r hr).symm.trans hc; simpa using Option.some.inj this⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨r, -, hr, hc⟩ := h.2.2 (P.length + i) (List.mem_range.2 (by rw [laid_len]; omega)) ((hg.part hs).2 ⟨by omega, by omega⟩)
      refine ⟨r, hL.2 hr, ?_⟩
      have := (hf r (hL.2 hr)).symm.trans hc
      simpa using Option.some.inj this
  have h₁ := hmap.length_le_of_subset fun x hx => (hsub x).1 hx
  have h₂ := (List.nodup_range' (s := P.length) (n := s.length)).length_le_of_subset fun x hx => (hsub x).2 hx
  simp only [List.length_map, List.length_range'] at h₁ h₂
  exact Nat.le_antisymm h₁ h₂

/-- **Two places of one ordered shape with the same leaves are the same place** (S1 §40, §63.2): they are nested, since a leaf belongs to both, and a strict part has fewer parts. -/
theorem HasShape.unique {st : S3} (hw : WF3 st) {q₁ q₂ : Nat} (h₁ : HasShape st.P q₁ s) (h₂ : HasShape st.P q₂ s) (hq₁ : q₁ < st.P.length) (hq₂ : q₂ < st.P.length) {l : Nat} (hl₁ : l ∈ footprint st.P q₁) (hl₂ : l ∈ footprint st.P q₂) : q₁ = q₂ := by
  have hd : ∀ q r, parentOf st.P q = some r → r < q := fun q r h => (WF3.parent_lt hw h).1
  have strict : ∀ {a b : Nat}, a < st.P.length → b < st.P.length → HasShape st.P a s → HasShape st.P b s → partOf st.P a b → a = b := fun {a b} ha hb hsa hsb hab => by
    refine Classical.byContradiction fun hne => ?_
    have hw' := laid_wf hsa.1 hd
    have hab' : partOf (s.laid st.P) a b := (laid_extends.partOf ha).2 hab
    have hsubset : ∀ r, partOf (s.laid st.P) r a → partOf (s.laid st.P) r b := fun r hr => SyncInitAux.partOf_trans (t := laidState s st.P) hw' hr hab'
    have hnb : ¬ partOf (s.laid st.P) b a := fun hba => hne (Nat.le_antisymm (partOf_le ((laid_extends.partOf hb).1 hba)) (partOf_le hab))
    have hbl : b < (s.laid st.P).length := by rw [laid_len]; omega
    let La := (List.range (s.laid st.P).length).filter fun r => decide (partOf (s.laid st.P) r a)
    have hnd : (b :: La).Nodup := List.nodup_cons.2 ⟨fun h => hnb (by simpa [La] using (List.mem_filter.1 h).2), (List.nodup_range).filter _⟩
    have := hnd.length_le_of_subset (l₂ := (List.range (s.laid st.P).length).filter fun r => decide (partOf (s.laid st.P) r b)) fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact List.mem_filter.2 ⟨List.mem_range.2 hbl, decide_eq_true ⟨hbl, .inl rfl⟩⟩
      · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hr
        exact List.mem_filter.2 ⟨h₁, decide_eq_true (hsubset r (of_decide_eq_true h₂))⟩
    rw [List.length_cons, hsa.count hd, hsb.count hd] at this
    omega
  rcases SyncInitAux.footprint_comparable hw hl₁ hl₂ with h | h
  · exact strict hq₁ hq₂ h₁ h₂ h
  · exact (strict hq₂ hq₁ h₂ h₁ h).symm

end

/-! ## The place that an authority designates (S1 §40, §60) -/

section
variable {S : SC} {s : UnitShape} {x q : Nat} {y : Authority}

/-- **The designated place is determined** by the leaves of the authority and by the declared shape. -/
theorem pointee_iff (hw : WF3 S.flat) (hy : S.A[x]? = some y) : pointee S s x = some q ↔ q < S.P.length ∧ (∀ l, l ∈ y.footprint ↔ l ∈ region S q) ∧ HasShape S.P q s := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := pointee_spec hy h
    exact ⟨h₁, fun l => ⟨h₂ l, h₃ l⟩, h₄⟩
  · unfold pointee
    rw [hy, Option.bind_some]
    have hp : decide ((∀ l ∈ y.footprint, l ∈ region S q) ∧ (∀ l ∈ region S q, l ∈ y.footprint) ∧ HasShape S.P q s) = true := decide_eq_true ⟨fun l => (h₂ l).1, fun l => (h₂ l).2, h₃⟩
    cases hf : (List.range S.P.length).find? fun q => decide ((∀ l ∈ y.footprint, l ∈ region S q) ∧ (∀ l ∈ region S q, l ∈ y.footprint) ∧ HasShape S.P q s) with
    | none => exact absurd hp (List.find?_eq_none.1 hf q (List.mem_range.2 h₁))
    | some r =>
      have hr := List.find?_some hf
      obtain ⟨g₁, g₂, g₃⟩ := of_decide_eq_true hr
      have hlt := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      obtain ⟨l, hl⟩ := footprint_ne (P := S.P) (fun _ _ h => (WF3.parent_lt hw h).1) _ r (Nat.le_refl _) hlt
      exact congrArg some (HasShape.unique hw g₃ h₃ hlt h₁ hl ((h₂ l).1 (g₂ l hl)))

/-- **It is the place designated at the O1** that has created the authority (S1 §60; B6.3.4). -/
theorem pointee_derived {Θ : Contracts} {c a p : Nat} {m : Mode} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hw : WF3 st'.S.flat) (hs : Succ c (.derive a p m : Demand Θ) st o w st') (hp : p < st.S.P.length)
    (hsh : HasShape st.S.P p s) : pointee st'.S s st.S.A.length = some p := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hP : st'.S.P = st.S.P := by rw [hS]; rfl
  have hA : st'.S.A = st.S.A ++ [⟨m, some a, region st.S p, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  refine (pointee_iff hw (y := ⟨m, some a, region st.S p, .frame (st.S.view c).top, true⟩) (by rw [hA]; simp)).2 ⟨by rw [hP]; exact hp, fun l => ?_, by rw [hP]; exact hsh⟩
  unfold region; rw [hP]

/-- **No step changes the leaves nor the mode of an authority** (S1 §60–§75; S2 C4, C7): an O4 of its holder, the O7 of its frame and its own O8 included. -/
theorem succ_record {Θ : Contracts} {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {h : Nat} {y : Authority} (hy : st.S.A[h]? = some y) :
    ∃ y', st'.S.A[h]? = some y' ∧ y'.footprint = y.footprint ∧ y'.mode = y.mode := by
  have hlt := lt_of_getElem? hy
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have same : st'.S.A = st.S.A → ∃ y', st'.S.A[h]? = some y' ∧ y'.footprint = y.footprint ∧ y'.mode = y.mode := fun e => ⟨y, e ▸ hy, rfl, rfl⟩
  have append : ∀ l : List Authority, st'.S.A = st.S.A ++ l → ∃ y', st'.S.A[h]? = some y' ∧ y'.footprint = y.footprint ∧ y'.mode = y.mode := fun l e => ⟨y, by rw [e, List.getElem?_append_left hlt]; exact hy, rfl, rfl⟩
  have map : ∀ g : Authority → Authority, st'.S.A = st.S.A.map g → (∀ z, (g z).footprint = z.footprint ∧ (g z).mode = z.mode) → ∃ y', st'.S.A[h]? = some y' ∧ y'.footprint = y.footprint ∧ y'.mode = y.mode :=
    fun g e hg => ⟨g y, by rw [e, List.getElem?_map, hy]; rfl, hg y⟩
  have set : ∀ (a : Nat) (x x' : Authority), st.S.A[a]? = some x → st'.S.A = st.S.A.set a x' → x'.footprint = x.footprint ∧ x'.mode = x.mode → ∃ y', st'.S.A[h]? = some y' ∧ y'.footprint = y.footprint ∧ y'.mode = y.mode :=
    fun a x x' hx e hx' => by
      rw [e]
      by_cases hj : a = h
      · subst hj; cases Option.some.inj (hx.symm.trans hy); exact ⟨x', List.getElem?_set_self hlt, hx'⟩
      · exact ⟨y, by rw [List.getElem?_set_ne hj]; exact hy, rfl, rfl⟩
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → st'.S = enterEffC st.S c ps ls₀ → ∃ y', st'.S.A[h]? = some y' ∧ y'.footprint = y.footprint ∧ y'.mode = y.mode := by
    intro ps ls₀ hpre e
    have he := enterEffC_effect hpre
    rw [← e] at he
    by_cases hp : h ∈ ps
    · obtain ⟨z, hz, hz'⟩ := he.yielded h hp
      cases Option.some.inj (hz.symm.trans hy); exact ⟨_, hz', rfl, rfl⟩
    · exact ⟨y, by rw [he.others h hlt hp]; exact hy, rfl, rfl⟩
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl)
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | derive a p md | bootDerive a p md => exact append [_] (by rw [hS]; rfl)
  | split a p rs => exact append _ (by rw [hS]; rfl)
  | alloc pr ow s => exact append _ (by rw [hS]; rfl)
  | release a =>
    obtain ⟨x, hx, -⟩ := hpre.active
    exact set a x { x with active := false } hx (by rw [hS]; show (releaseEff (st.S.view c) a).A = st.S.A.set a { x with active := false }; rw [releaseEff_eq hx]; rfl) ⟨rfl, rfl⟩
  | install a b p =>
    have hd := hpre.derivedHeld
    unfold OptP at hd; split at hd
    · rename_i x hx
      exact set a x { x with holder := .place p } hx (by
        rw [hS]; show (storeEff (st.S.view c) a p).A = _; unfold storeEff; rw [hx]; rfl) ⟨rfl, rfl⟩
    · exact hd.elim
  | transfer a src a' dst => exact map _ (by rw [hS]; rfl) fun z => by split <;> exact ⟨rfl, rfl⟩
  | endV p =>
    exact map (fun z => if HolderLive (endUseS (st.S.view c) p) (if heldIn st.S.P p z.holder then { z with active := false } else z).holder
      then (if heldIn st.S.P p z.holder then { z with active := false } else z)
      else { (if heldIn st.S.P p z.holder then { z with active := false } else z) with active := false })
      (by rw [hS]; exact List.map_map ..) fun z => by split <;> split <;> exact ⟨rfl, rfl⟩
  | free p a =>
    exact map (fun z =>
      if HolderLive (freeS (st.S.view c) p) (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z).holder
      then (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z)
      else { (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z) with active := false })
      (by rw [hS]; exact List.map_map ..) fun z => by split <;> split <;> exact ⟨rfl, rfl⟩
  | bootEnter ps ls₀ => exact entered hpre hS
  | enter ps s => exact entered hpre hS
  | launch ps s vs =>
    obtain ⟨z, hz, hk, -⟩ := launch_auth_old (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
    exact ⟨z, by rw [hS]; exact hz, hk.footprint, hk.mode⟩
  | mutex op =>
    cases op with
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact same (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).A = _; rw [hg])
      | some g => exact append [_] (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).A = _; rw [hg]; rfl)
    | unlock m g =>
      cases hx : (st.S.view c).A[g.1]? with
      | none => exact same (by rw [hS]; show (releaseEff (st.S.view c) g.1).A = _; unfold releaseEff; rw [hx]; rfl)
      | some x => exact set g.1 x { x with active := false } hx (by rw [hS]; show (releaseEff (st.S.view c) g.1).A = _; rw [releaseEff_eq hx]; rfl) ⟨rfl, rfl⟩
    | _ => exact same (by rw [hS]; rfl)
  | bootExit | exit | finish =>
    have hsame := Frames.exitG_same (st.S.view c) (st.S.view c).F.tail h y
    refine ⟨_, ?_, hsame.2.1, hsame.1⟩
    have : (exitEff (st.S.view c)).A[h]? = _ := Frames.exit_A_get (st.S.view c) h
    rw [hS]; exact this.trans (by rw [show (st.S.view c).A[h]? = some y from hy]; rfl)

/-- The shape of an existing place does not change with the growth of the state (S1 §40). -/
theorem HasShape.grown {P P' : List Place} (hd : ∀ q r, parentOf P q = some r → r < q) (hd' : ∀ q r, parentOf P' q = some r → r < q) (he : Extends P P') {q : Nat} (hq : q < P.length) (h : HasShape P q s) : HasShape P' q s :=
  (hasShape_iff hd' (Nat.lt_of_lt_of_le hq he.len)).2 ⟨h.1, fun P'' b h₁ h₂ => ((hasShape_iff hd hq).1 h).2 P'' b (he.trans h₁) h₂⟩

/-- **The designated place stays the same** as long as the authority keeps its leaves, whatever the state becomes (S1 §40, §60; B6.3.4): the places of the state do not change their leaves nor their shape. -/
theorem pointee_kept {S S' : SC} (hw : WF3 S.flat) (hw' : WF3 S'.flat) (he : Extends S.P S'.P) {z : Authority} (hy : S.A[x]? = some y) (hz : S'.A[x]? = some z) (hl : z.footprint = y.footprint) (h : pointee S s x = some q) :
    pointee S' s x = some q := by
  obtain ⟨h₁, h₂, h₃⟩ := (pointee_iff hw hy).1 h
  refine (pointee_iff hw' hz).2 ⟨Nat.lt_of_lt_of_le h₁ he.len, fun l => ?_, h₃.grown (fun _ _ h => (WF3.parent_lt hw h).1) (fun _ _ h => (WF3.parent_lt hw' h).1) he h₁⟩
  rw [hl, h₂ l]; unfold region; rw [he.region_eq h₁]

/-- **No step changes the place that an authority designates** (B6.3.4–5): neither its O8, nor the O4 of its holder, nor an O7 that reanchors it. -/
theorem pointee_step {Θ : Contracts} {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hw : WF3 st.S.flat) (hw' : WF3 st'.S.flat) (hs : Succ c d st o w st') (h : pointee st.S s x = some q) : pointee st'.S s x = some q := by
  cases hy : st.S.A[x]? with
  | none => unfold pointee at h; rw [hy] at h; cases h
  | some y =>
    obtain ⟨z, hz, hl, -⟩ := succ_record hs hy
    exact pointee_kept hw hw' (succ_extends hs) hy hz hl h
end

/-! ## The read of a pointer field (B1.4; B6.3.5) -/

section
variable {Θ : Contracts} {m : Mach} {c a p : Nat} {s : UnitShape} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- **The read of a pointer field is the O9 of its leaf** (B1.4.2–5; B6.3.5): the same legality, the same labels, the same admissible observations on each machine and the same successor. Its result alone differs. -/
theorem follow_reads : (Legal c (.follow a p s : Demand Θ) st ↔ Legal c (.readV a p : Demand Θ) st) ∧ labels st c (.follow a p s : Demand Θ) o = labels st c (.readV a p : Demand Θ) o ∧
    (Adm m (.follow a p s : Demand Θ) st o ↔ Adm m (.readV a p : Demand Θ) st o) ∧ effect c (.follow a p s : Demand Θ) o st = effect c (.readV a p : Demand Θ) o st := by
  have hsh : ∀ o, Shape st.S (.follow a p s : Demand Θ) o ↔ Shape st.S (.readV a p : Demand Θ) o := fun o => by cases o <;> exact Iff.rfl
  refine ⟨and_congr Iff.rfl (and_congr ⟨fun h he o ho => h he o ((hsh o).2 ho), fun h he o ho => h he o ((hsh o).1 ho)⟩ Iff.rfl), rfl, ?_, rfl⟩
  cases o <;> exact Iff.rfl

/-- An authority that `stored` finds is stored in the leaf, and is the only one (B3.9.1, `StoredUnique`). -/
theorem stored_iff {S : SC} (hu : ∀ x y l, HeldBy S x l → HeldBy S y l → x = y) {l x : Nat} : stored S l = some x ↔ HeldBy S x l := by
  refine ⟨fun h => by have := List.find?_some h; exact of_decide_eq_true this, fun h => ?_⟩
  obtain ⟨y, hy, -⟩ := id h
  cases hf : stored S l with
  | none => exact absurd (decide_eq_true h) (List.find?_eq_none.1 hf x (List.mem_range.2 (lt_of_getElem? hy)))
  | some z => have := List.find?_some hf; exact congrArg some (hu z x l (of_decide_eq_true this) h)

/-- **What a read of a pointer field binds** (B1.1.4–6; B3.9.1; B6.3.5), on both machines, on the state of this transition, which it does not change. The result is a designation exactly when an authority is stored in the single leaf of the field and a place has
its leaves and the declared shape; the contents are then its passive representation. Otherwise it is the contents. -/
theorem follow_binds (hi : StoredInv Θ st) (hk : KInvCA st.S) (hord : ∀ l ∈ region st.S p, Ordinary Θ l) (ho : Adm m (.follow a p s : Demand Θ) st o) (h : Succ c (.follow a p s : Demand Θ) st o w st') :
    st' = st ∧ ∃ vs, o = .content vs ∧ (∀ l ∈ region st.S p, assoc (region st.S p) vs l = st.V l) ∧ w = (.normal, some (followed st.S p s vs)) ∧
      ((∃ l x y q, region st.S p = [l] ∧ HeldBy st.S x l ∧ st.S.A[x]? = some y ∧ q < st.S.P.length ∧ (∀ l, l ∈ y.footprint ↔ l ∈ region st.S q) ∧ HasShape st.S.P q s ∧ vs = [Θ.repr x] ∧ followed st.S p s vs = .desig x q) ∨
        (∀ l x q, region st.S p = [l] → HeldBy st.S x l → pointee st.S s x ≠ some q) ∧ followed st.S p s vs = .data vs) := by
  obtain ⟨hsh, -, hout, hV, hl, rfl⟩ := h
  obtain ⟨-, -, -, hS⟩ := kout_ok hsh hout
  have hst : st' = ⟨st'.S, st'.V, st'.L⟩ := rfl
  refine ⟨by rw [hst, hS, hV, hl]; rfl, ?_⟩
  obtain ⟨vs, rfl⟩ : ∃ vs, o = .content vs := by cases o <;> first | exact ⟨_, rfl⟩ | exact hsh.elim
  have hval : ∀ l ∈ region st.S p, assoc (region st.S p) vs l = st.V l := fun l hl => (ho.2 l hl).1 (hord l hl)
  refine ⟨vs, rfl, hval, rfl, ?_⟩
  have hw : WF3 st.S.flat := hk.1.1.2
  cases hf : ((unitOf (region st.S p)).bind (stored st.S)).bind fun x => (pointee st.S s x).map fun q => LVal.desig x q with
  | none =>
    refine .inr ⟨fun l x q hr hx hq => ?_, by unfold followed; rw [hf]; rfl⟩
    rw [hr, show unitOf [l] = some l from rfl, Option.bind_some, (stored_iff hi.storedUnique).2 hx, Option.bind_some, hq] at hf; cases hf
  | some v =>
    obtain ⟨x, hx, hq⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨l, hl, hx⟩ := Option.bind_eq_some_iff.1 hx
    have hr := unitOf_eq hl
    have hx := (stored_iff hi.storedUnique).1 hx
    obtain ⟨y, hy, ya, yo, yh⟩ := id hx
    obtain ⟨g₁, g₂, g₃⟩ := (pointee_iff hw hy).1 hq'
    refine .inl ⟨l, x, y, q, hr, hx, hy, g₁, g₂, g₃, ?_, by unfold followed; rw [hf]; rfl⟩
    have hlen : vs.length = 1 := (show vs.length = (region st.S p).length from hsh).trans (by rw [hr]; rfl)
    match vs, hlen with
    | [v], _ =>
      have hv := hval l (by rw [hr]; exact .head _)
      rw [hr, show assoc [l] [v] l = some v by simp [assoc]] at hv
      have := hi.storedRepr x l hx ((hi.vInvO l).1 (by rw [← hv]; nofun))
      rw [← hv] at this; cases this; rfl
end

/-! ## What no read reveals (B4.4.3; B6.3.3, B6.3.5) -/

section
variable {S : SC} {p : Nat} {s : UnitShape} {vs : List Nat}

/-- A designation that a read of a pointer field gives goes through an authority that is stored in a place, active and derived. -/
theorem followed_desig {x q : Nat} (h : followed S p s vs = .desig x q) : ∃ l, l ∈ region S p ∧ HeldBy S x l ∧ pointee S s x = some q := by
  unfold followed at h
  cases hf : ((unitOf (region S p)).bind (stored S)).bind fun x => (pointee S s x).map fun q => LVal.desig x q with
  | none => rw [hf] at h; cases h
  | some v =>
    rw [hf] at h
    cases (show v = .desig x q from h)
    obtain ⟨x', hx, hq⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨q', hq', e⟩ := Option.map_eq_some_iff.1 hq
    cases e
    obtain ⟨l, hl, hx⟩ := Option.bind_eq_some_iff.1 hx
    exact ⟨l, by rw [unitOf_eq hl]; exact .head _, by have := List.find?_some hx; exact of_decide_eq_true this, hq'⟩

/-- **No read reveals an authority that a frame holds** (B4.4.3; B6.3.3): neither a reservation that is due, nor the replacement of a direct transfer or of a `&mut` before its O8, nor the authority of a result, at any depth of the open calls. -/
theorem follow_private {h f : Nat} {m : Mode} {ls : List Nat} (hh : HeldAuth S h f m ls) : ∀ q, followed S p s vs ≠ .desig h q := fun q e => by
  obtain ⟨l, -, ⟨z, hz, -, -, zh⟩, -⟩ := followed_desig e
  obtain ⟨y, hy, -, -, yh, -⟩ := hh.get
  cases Option.some.inj (hy.symm.trans hz); rw [yh] at zh; cases zh

/-- Nor a root authority, even if a place holds it (S1 §49.7; B6.3.5): the owner of a storage holds no pointer to it. -/
theorem follow_root {h : Nat} {y : Authority} (hy : S.A[h]? = some y) (yo : y.origin = none) : ∀ q, followed S p s vs ≠ .desig h q := fun q e => by
  obtain ⟨l, -, ⟨z, hz, -, zo, -⟩, -⟩ := followed_desig e
  cases Option.some.inj (hy.symm.trans hz); exact zo yo

/-- No read reveals a reservation that is still due (B4.4.3; B6.3.3). -/
theorem Outstanding.unrevealed {f h q : Nat} (r : Outstanding S f h q) : ∀ q', followed S p s vs ≠ .desig h q' := by
  obtain ⟨_, hh, -⟩ := r.held; exact follow_private hh

/-- No read reveals the authority `r` of the destination of a call (B4.6.3), in the callee nor in a nested call: it is held by the frame of an open invocation. -/
theorem Destined.unrevealed {f h q : Nat} (d : Destined S h f q) : ∀ q', followed S p s vs ≠ .desig h q' := by
  obtain ⟨_, hh, -⟩ := d.auth; exact follow_private hh

/-- **No authority is deduced from contents** (B1.1.5; B6.3.5): without a stored authority the result is the contents, even when they are the representation of an authority that is active elsewhere. -/
theorem follow_residue (h : ∀ l ∈ region S p, ∀ x, ¬ HeldBy S x l) : followed S p s vs = .data vs := by
  unfold followed
  cases hf : ((unitOf (region S p)).bind (stored S)).bind fun x => (pointee S s x).map fun q => LVal.desig x q with
  | none => rfl
  | some v =>
    obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨l, hl, hx⟩ := Option.bind_eq_some_iff.1 hx
    have hx : HeldBy S x l := by have := List.find?_some hx; exact of_decide_eq_true this
    exact absurd hx (h l (by rw [unitOf_eq hl]; exact .head _) x)
/-- **Once stored, the same identity is designated by the field** (B6.3.3–5): its role has changed, and nothing hides it any more. -/
theorem follow_stored (hu : ∀ x y l, HeldBy S x l → HeldBy S y l → x = y) {l x q : Nat} (hr : region S p = [l]) (hx : HeldBy S x l) (hq : pointee S s x = some q) : followed S p s vs = .desig x q := by
  unfold followed
  rw [hr, show unitOf [l] = some l from rfl, Option.bind_some, (stored_iff hu).2 hx, Option.bind_some, hq]; rfl

/-- The O8 is what stores it (S1 §65). -/
theorem install_stores {Θ : Contracts} {c x a l : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.install x a l : Demand Θ) st o w st') : HeldBy st'.S x l := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hd := hpre.derivedHeld
  unfold OptP at hd; split at hd
  · rename_i y hy
    refine ⟨{ y with holder := .place l }, ?_, hd.1, hd.2.1, rfl⟩
    rw [hS]; show (storeEff (st.S.view c) x l).A[x]? = _
    unfold storeEff; rw [hy]
    exact List.getElem?_set_self (lt_of_getElem? hy)
  · exact hd.elim
end

end Ern.ControlFlow
