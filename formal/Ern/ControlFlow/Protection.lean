import Ern.ControlFlow.Protocol

/-!
# The entry of a call and its protection (B4.3, B4.5.1, B4.5.4)

`specs/ERN_Control_Flow_Specification_v0.md`, B4.3 (`EntryLocalSchemaIndependence`), B4.5.1, B4.5.4 (Q7); S1 §43, §62, §72.

* `suppresses`: an active derivative of own mode `Modify` takes the effective mode of each of its ancestors on each leaf that it covers;
  `release_modes` and `release_restores`: what the effective modes are after a legal O3, from the chains that remain. The effective mode of
  a leaf is not the exercise of an authority, which reads the whole of its holder;
* `enter_checks`: the O6 of a yielded set on a private frame of any well-formed shape is legal exactly when it is with an empty frame, which
  is the public check of a call (`EnterCheck`): G4 follows from the invariants of the state (`enter_anchored`), and the exercise of an
  existing authority in the candidate state does not depend on the frame (`enter_exercises`);
* `enter_projects`: two successful entries of one yielded set have the same projections on the existing identities;
* `origin_hidden`: an origin held by a frame is exercisable by the callee in no mode; one that a place holds is not, if no authority
  exercisable by the callee suffices on the whole holder.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-! ## Effective modes (S1 §43; B4.5.4) -/

/-- **An active derivative of own mode `Modify` takes the effective mode of its ancestors on the leaves that it covers** (S1 §43, case 3;
B4.5.4). It says nothing of their other leaves. -/
theorem suppresses {s : S3} {j a l : Nat} {z : Authority} (hz : s.A[j]? = some z) (ha : z.active = true) (hm : z.mode = .modify)
    (hl : l ∈ z.footprint) (hj : a ∈ s.ancs j) : effective s a l = none := by
  unfold effective
  split
  · split
    · have : z.mode ∈ descModes s a l := Access.mem_descModes.2 ⟨j, z, hz, ha, hl, hj, rfl⟩
      rw [hm] at this
      unfold effOf
      split
      · rename_i h; rw [h] at this; cases this
      · rfl
    · rfl
  · rfl

/-- The effective mode reads the modes of the active covering derivatives as a set. -/
theorem effOf_congr {m : Mode} {ds ds' : List Mode} (h : ∀ x, x ∈ ds ↔ x ∈ ds') : effOf m ds = effOf m ds' := by
  unfold effOf
  have h₁ : ds = [] ↔ ds' = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, h]
  simp only [h₁, h]

/-- **The effective modes after an O3** (S1 §43, §62; B4.5.4): the chains do not change, and the effective mode of every other authority is
computed from the derivatives that remain active. -/
theorem release_modes {s : S3} {a b l : Nat} (hab : b ≠ a) {y : Authority} (hy : s.A[b]? = some y) (ha : y.active = true)
    (hl : l ∈ y.footprint) : ∃ ds, effective (releaseEff s a) b l = effOf y.mode ds ∧
      ∀ m, m ∈ ds ↔ ∃ j z, j ≠ a ∧ s.A[j]? = some z ∧ z.active = true ∧ l ∈ z.footprint ∧ b ∈ s.ancs j ∧ z.mode = m := by
  have hA : ∀ j, j ≠ a → (releaseEff s a).A[j]? = s.A[j]? := fun j hj => by
    unfold releaseEff; split
    · exact List.getElem?_set_ne (Ne.symm hj)
    · rfl
  refine ⟨descModes (releaseEff s a) b l, ?_, fun m => ?_⟩
  · unfold effective; rw [hA b hab, hy]; simp [ha, hl]
  · rw [Access.mem_descModes]
    have hanc : ∀ j, (releaseEff s a).ancs j = s.ancs j := fun j => by unfold S3.ancs; rw [ConcurrencyModel.release_org]
    constructor
    · rintro ⟨j, z, hz, hza, hzl, hj, rfl⟩
      have hne : j ≠ a := by
        rintro rfl
        unfold releaseEff at hz
        split at hz
        · rename_i x hx
          rw [show ({ s with A := _, D := _ } : S3).A = s.A.set j { x with active := false } from rfl, List.getElem?_set_self (lt_of_getElem? hx)] at hz
          cases hz; cases hza
        · rename_i hx; rw [hx] at hz; cases hz
      exact ⟨j, z, hne, by rw [← hA j hne]; exact hz, hza, hzl, hanc j ▸ hj, rfl⟩
    · rintro ⟨j, z, hne, hz, hza, hzl, hj, rfl⟩
      exact ⟨j, z, by rw [hA j hne]; exact hz, hza, hzl, (hanc j).symm ▸ hj, rfl⟩

/-- **A provider whose last derivative on a leaf ends has its own mode again there** (S1 §43, case 2; B4.5.4). -/
theorem release_restores {s : S3} {a b l : Nat} (hab : b ≠ a) {y : Authority} (hy : s.A[b]? = some y) (ha : y.active = true)
    (hl : l ∈ y.footprint) (hfree : ∀ (j : Nat) (z : Authority), s.A[j]? = some z → z.active = true → l ∈ z.footprint → b ∈ s.ancs j → j = a) :
    effective (releaseEff s a) b l = some y.mode := by
  obtain ⟨ds, h, hds⟩ := release_modes hab hy ha hl
  have : ds = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by
    obtain ⟨j, z, hne, hz, hza, hzl, hj, -⟩ := (hds m).1 hm; exact hne (hfree j z hz hza hzl hj)
  rw [h, this]; rfl

/-! ## The candidate state of an entry (S1 §72; B4.5.1) -/

section
variable {S : SC} {c : Nat} {ps : List Nat} {ls ls' : LocalShape}

/-- The candidate state of the entry, as the callee sees it. -/
abbrev entered (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) : S3 := (enterEffC S c ps ls).view c

theorem entered_get {j : Nat} (hj : j < S.A.length) : (entered S c ps ls).A[j]? =
    (S.A[j]?).map fun y => if j ∈ ps then { y with holder := .frame S.nF } else y := enter_lt (s := S.view c) hj

theorem entered_ancs {j : Nat} (hj : j < S.A.length) : (entered S c ps ls).ancs j = S.flat.ancs j := enter_ancs_lt (s := S.view c) hj

theorem entered_top (hc : S.stk c ≠ []) : (entered S c ps ls).top = S.nF := by
  have := (PreservationAux.enter_stk (ps := ps) (ls := ls) hc) c
  refine SC.view_top (rest := S.stk c) ?_
  rw [this]; simp

/-- A new authority covers new leaves only (S1 §72). -/
theorem entered_new {j l : Nat} {y : Authority} (hj : S.A.length ≤ j) (hy : (entered S c ps ls).A[j]? = some y) (hl : l ∈ y.footprint) :
    S.P.length ≤ l := by
  rcases enter_get (s := S.view c) (ps := ps) (ls := ls) hy with ⟨h, -⟩ | ⟨-, i, -, rfl⟩
  · exact absurd h (Nat.not_lt.2 hj)
  · exact enter_root_fp_ge (s := S.view c) hl

/-- The entry changes the effective mode of no existing authority (S1 §43, §72): it derives nothing. -/
theorem entered_effective {b l : Nat} (hb : b < S.A.length) : effective (entered S c ps ls) b l = effective S.flat b l := by
  have hy' := entered_get (c := c) (ps := ps) (ls := ls) hb
  obtain ⟨y, hy⟩ : ∃ y, S.A[b]? = some y := ⟨_, List.getElem?_eq_getElem hb⟩
  rw [hy, Option.map_some] at hy'
  have hds : ∀ m, m ∈ descModes (entered S c ps ls) b l ↔ m ∈ descModes S.flat b l := fun m => by
    rw [Access.mem_descModes, Access.mem_descModes]
    constructor
    · rintro ⟨j, z, hz, hza, hzl, hj, rfl⟩
      rcases Nat.lt_or_ge j S.A.length with hlt | hge
      · rw [entered_get hlt] at hz
        obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
        rw [entered_ancs hlt] at hj
        refine ⟨j, z₀, hz₀, ?_, ?_, hj, ?_⟩ <;> split at hza <;> first | exact hza | (split at hzl <;> exact hzl) | (split <;> rfl)
      · exfalso
        rcases enter_get (s := S.view c) (ps := ps) (ls := ls) hz with ⟨h, -⟩ | ⟨-, i, -, rfl⟩
        · exact absurd h (Nat.not_lt.2 hge)
        · rw [S3.ancs, chain_none (by unfold S3.org; rw [hz]; rfl)] at hj; cases hj
    · rintro ⟨j, z, hz, hza, hzl, hj, rfl⟩
      have hlt : j < S.A.length := lt_of_getElem? hz
      refine ⟨j, _, by rw [entered_get hlt, show S.A[j]? = some z from hz]; rfl, ?_, ?_, by rw [entered_ancs hlt]; exact hj, ?_⟩ <;> split <;>
        first | exact hza | exact hzl | rfl
  unfold effective
  rw [hy', show S.flat.A[b]? = some y from hy]
  by_cases hbp : b ∈ ps <;> simp only [hbp, ite_true, ite_false, effOf_congr hds]

/-- The region of an existing place in the candidate state. -/
theorem entered_region (hls : ShapeOK S.P.length ls.toShape) {q : Nat} (hq : q < S.P.length) (l : Nat) :
    l ∈ footprint (entered S c ps ls).P q ↔ l ∈ region S q := enter_footprint_old (s := S.view c) hls hq l

private theorem parents_before (hw : WF3 S.flat) : ∀ q o, parentOf S.P q = some o → o < q := fun q o h => by
  unfold parentOf at h
  cases hq : S.P[q]? with
  | none => rw [hq] at h; cases h
  | some pl =>
    rw [hq] at h
    obtain ⟨-, -, hlt, -⟩ := hw.places q pl o hq h; exact hlt

/-- **The exercise of an existing authority by the callee does not depend on the private frame** (B4.3): a new root authority covers new
places only, so it is a provider for no holder that existed. -/
theorem enter_exercises (hw : WF3 S.flat) (hc : S.stk c ≠ []) (hls : ShapeOK S.P.length ls.toShape) (hls' : ShapeOK S.P.length ls'.toShape)
    {a : Nat} {m : Mode} (h : (entered S c ps ls).ExercisableAt a m) : a < S.A.length → (entered S c ps ls').ExercisableAt a m := by
  induction h with
  | base hy ha hm hh =>
    intro hlt
    rw [entered_get hlt] at hy
    refine .base ((entered_get hlt).trans hy) ha hm ?_
    rw [entered_top hc] at hh ⊢; exact hh
  | @held a p b m y hy ha hm hh hb hal ih =>
    intro hlt
    rw [entered_get hlt] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    have hp : p < S.P.length := by
      split at hh
      · cases hh
      · rename_i hn
        have ha₀ : y₀.active = true := by simp only [hn, ite_false] at ha; exact ha
        have := hw.holders a y₀ hy₀ ha₀
        rw [hh] at this; exact this.lt
    have hbl : b < S.A.length := Nat.lt_of_not_le fun hge => by
      obtain ⟨l, hl⟩ := footprint_ne (parents_before hw) _ p (Nat.le_refl _) hp
      obtain ⟨z, hz, -, hzl, -⟩ := eff_present (allows_present (hal l ((entered_region hls hp l).2 hl)))
      exact absurd (mem_footprint.1 hl).1 (Nat.not_lt.2 (entered_new hge hz hzl))
    refine .held ((entered_get hlt).trans hy) ha hm hh (ih hbl) fun l hl => ?_
    rw [entered_effective hbl, ← entered_effective (c := c) (ps := ps) (ls := ls) hbl]
    exact hal l ((entered_region hls hp l).2 ((entered_region hls' hp l).1 hl))

/-- **G4 in the candidate state follows from the invariants of the state** (S1 §72.4; B4.5.1): a yielded authority is held by the new frame, and
no other changes. -/
theorem enter_anchored (hk : KInvCA S) (hc : S.stk c ≠ [])
    (hps : ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False)
    : AnchorOrderHeldC (enterEffC S c ps ls) := by
  have hlive : S.Live c := SC.live_of_stk hc
  have hw : WF3 (S.view c) := (PreservationAux.view_facts hk hlive).1
  have hfr := hk.1.1.1
  have hpush := PreservationAux.enter_push (ps := ps) (ls := ls) hfr hc
  intro q hq x y hy ya hh
  have hqt : (enterEff (S.view c) ps ls).Usable q := (usable_mem_congr (t := enterEff (S.view c) ps ls)
    (F' := (enterEffC S c ps ls).frames) fun f => by
      rw [hpush.mem f]; show _ ↔ f ∈ S.nF :: (S.view c).F; rw [List.mem_cons, SC.mem_view_F hlive]).1 hq
  rcases enter_get (s := S.view c) hy with ⟨hx, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
  · have hxp : x ∉ ps := fun h => by rw [ite_eq_left h] at hh; cases hh
    simp only [hxp, ite_false] at ya hh
    have hyS : S.A[x]? = some y₀ := hy₀
    have hql : q < (S.view c).P.length := by have := hk.1.1.2.holders x y₀ hyS ya; rw [hh] at this; exact this.lt
    have hqf := PreservationAux.view_usable_flat hlive (enter_usable_back hw hqt hql)
    have hok := hk.1.2.2.1 q hqf x y₀ hyS ya hh
    obtain ⟨z, hz⟩ := PreservationAux.effAnchorOKC_get hok
    have he : (enterEff (S.view c) ps ls).effAnchor x = (S.view c).effAnchor x := effAnchor_congr (enter_ancs_lt hx)
    have hrl : (S.view c).effAnchor x < (S.view c).A.length := Nat.lt_of_le_of_lt (effAnchor_le _ x) hx
    have hz₀ : (S.view c).A[(S.view c).effAnchor x]? = some z := hz
    have hro := effAnchor_root hw x
    have hnp : (S.view c).effAnchor x ∉ ps := fun hp => by
      have := hps _ hp; simp only [OptP, hz₀] at this
      exact this.2.2 (by simpa [S3.org, hz₀] using hro)
    have hz' : (enterEffC S c ps ls).A[(enterEffC S c ps ls).flat.effAnchor x]? = some z := by
      show (enterEff (S.view c) ps ls).A[(enterEff (S.view c) ps ls).effAnchor x]? = some z
      rw [he, enter_lt hrl, hz₀]; simp [hnp]
    rw [S3.pframe_congr (s' := (enterEffC S c ps ls).flat) (s := enterEff (S.view c) ps ls) rfl q, enter_pframe_old hw hql,
      S3.pframe_congr (s' := S.view c) (s := S.flat) rfl q]
    refine PreservationAux.effAnchorOKC_of_same hz hz' ?_ (fun g f _ hg => hpush.ancestorC hfr hg) hok
    cases hzh : z.holder with
    | frame f => rfl
    | place p =>
      cases hg : S.flat.pframe p with
      | none =>
        exfalso; unfold EffAnchorOKC at hok; rw [hz] at hok
        simp [OptP, hzh, S3.hframe, hg] at hok
      | some g =>
        show (enterEffC S c ps ls).flat.pframe p = S.flat.pframe p
        rw [S3.pframe_congr (s' := (enterEffC S c ps ls).flat) (s := enterEff (S.view c) ps ls) rfl p,
          enter_pframe_old hw (q := p) (pframe_iff.1 hg).lt, S3.pframe_congr (s' := S.view c) (s := S.flat) rfl p]
  · cases hh

/-- The public check of an entry (B4.3, B4.5.1): the O6 of the yielded set on a frame without place. It names no private place. -/
def EnterCheck (S : SC) (c : Nat) (ps : List Nat) : Prop := EnterPreC S c ps []

instance (S : SC) (c : Nat) (ps : List Nat) : Decidable (EnterCheck S c ps) := by unfold EnterCheck; infer_instance

/-- **The entry of a call does not depend on the private schema of its callee** (B4.3, `EntryLocalSchemaIndependence`; B4-O03): for one state
and one yielded set, the O6 with a frame of any well-formed shape is legal exactly when the public check holds. So it is legal
for two well-formed frames together, or refused for both. -/
theorem enter_checks (hk : KInvCA S) (hls : ShapeOK S.P.length ls.toShape) : EnterPreC S c ps ls ↔ EnterCheck S c ps := by
  have h0 : ShapeOK S.P.length (LocalShape.toShape []) := by intro i hi; cases hi
  have key : ∀ {l l' : LocalShape}, ShapeOK S.P.length l.toShape → ShapeOK S.P.length l'.toShape → EnterPreC S c ps l → EnterPreC S c ps l' := by
    intro l l' hl hl' h
    refine ⟨h.callerLive, h.params, hl', fun p hp => ?_, enter_anchored hk h.callerLive h.params⟩
    have hh := h.originHidden p hp
    have hpar := h.params p hp
    unfold OptP at hpar
    split at hpar
    · rename_i y hy
      have hlt : p < S.A.length := lt_of_getElem? hy
      unfold ParamOriginHidden at hh ⊢
      rw [show ((enterEffC S c ps l).view c).A[p]? = _ from entered_get hlt] at hh
      rw [show ((enterEffC S c ps l').view c).A[p]? = _ from entered_get hlt]
      rw [show S.A[p]? = some y from hy] at hh ⊢
      simp only [Option.map_some, OptP, hp, ite_true] at hh ⊢
      intro hm
      have hh := hh hm
      cases ho : y.origin with
      | none => trivial
      | some o =>
        simp only [ho] at hh ⊢
        have hol : o < S.A.length := Nat.lt_trans (hk.1.1.2.origins p y o hy ho) hlt
        exact ⟨fun h' => hh.1 (enter_exercises hk.1.1.2 h.callerLive hl' hl h' hol), fun h' => hh.2 (enter_exercises hk.1.1.2 h.callerLive hl' hl h' hol)⟩
    · exact hpar.elim
  exact ⟨key hls h0, key h0 hls⟩

/-- **Two successful entries of one yielded set have the same projections on what existed** (B4.3; B4-O03): the authorities, the yielded ones
included, with their holder, and the places with their initialization, their anchors and their usability. -/
theorem enter_projects (hls : ShapeOK S.P.length ls.toShape) (hls' : ShapeOK S.P.length ls'.toShape) :
    (∀ a < S.A.length, (enterEffC S c ps ls).A[a]? = (enterEffC S c ps ls').A[a]?) ∧
      ∀ q < S.P.length, (enterEffC S c ps ls).P[q]? = (enterEffC S c ps ls').P[q]? ∧ (enterEffC S c ps ls).I q = (enterEffC S c ps ls').I q ∧
        (enterEffC S c ps ls).D q = (enterEffC S c ps ls').D q ∧ (enterEffC S c ps ls).dead q = (enterEffC S c ps ls').dead q ∧
        ∀ l, l ∈ region (enterEffC S c ps ls) q ↔ l ∈ region (enterEffC S c ps ls') q := by
  refine ⟨fun a ha => (entered_get (c := c) ha).trans (entered_get (c := c) ha).symm, fun q hq => ⟨?_, ?_, ?_, ?_, fun l => ?_⟩⟩
  · exact (enterP_lt (s := S.view c) (ls := ls) hq).trans (enterP_lt (s := S.view c) (ls := ls') hq).symm
  · exact (ite_eq_right (Nat.not_le.2 hq)).trans (ite_eq_right (Nat.not_le.2 hq)).symm
  · exact (ite_eq_right (Nat.not_le.2 hq)).trans (ite_eq_right (Nat.not_le.2 hq)).symm
  · exact (ite_eq_right (Nat.not_le.2 hq)).trans (ite_eq_right (Nat.not_le.2 hq)).symm
  · exact (entered_region (c := c) (ps := ps) hls hq l).trans (entered_region (c := c) (ps := ps) hls' hq l).symm

/-! ## The origins of the yielded authorities (S1 §72.3; B4.5.1, B4.5.4) -/

theorem observe_le (m : Mode) : Mode.observe.le m := by cases m <;> decide

/-- What an authority exercises in one mode it exercises in `Observe` (S1 §43). -/
theorem exercises_observe {s : S3} {a : Nat} {m : Mode} (h : s.ExercisableAt a m) : s.ExercisableAt a .observe := by
  induction h with
  | base hy ha _ hh => exact .base hy ha (observe_le _) hh
  | held hy ha _ hh _ hal ih => exact .held hy ha (observe_le _) hh ih fun l hl => allows_observe (allows_present (hal l hl))

/-- The direct origin of the yielded authority `a` is out of the reach of the callee (S1 §72.3; B4.5.1): it is not yielded with `a`, and it is
held by a frame, or no authority that the callee can exercise in the candidate state of the whole yielded set suffices on all of
its holder. -/
def Shielded (S : SC) (c : Nat) (ps : List Nat) (a : Nat) : Prop :=
  OptP (S.A[a]?) (fun y => y.mode = .modify → OptP y.origin (fun o => o ∉ ps ∧ OptP (S.A[o]?) (fun z => match z.holder with
    | .frame _ => True
    | .place q => ∀ b ∈ List.range S.A.length, (entered S c ps []).ExercisableAt b .observe →
        ¬ ∀ l ∈ region S q, Access.Allows (effective S.flat b l) .observe) True) True) True

instance (S : SC) (c : Nat) (ps : List Nat) (a : Nat) : Decidable (Shielded S c ps a) := by
  unfold Shielded
  have : ∀ z : Authority, Decidable (match z.holder with
      | .frame _ => True
      | .place q => ∀ b ∈ List.range S.A.length, (entered S c ps []).ExercisableAt b .observe →
          ¬ ∀ l ∈ region S q, Access.Allows (effective S.flat b l) .observe) := fun z => by split <;> infer_instance
  infer_instance

/-- **O6.3 on the whole yielded set** (S1 §72.3; B4.5.1): the direct origin of each yielded `Modify` is exercisable by the callee in no mode, if
each one is shielded. The condition reads the candidate state of the complete set: yielding one more authority can break it. -/
theorem origin_hidden (hk : KInvCA S) (hc : S.stk c ≠ []) {a : Nat} (ha : a ∈ ps) (hs : Shielded S c ps a)
    (hpar : OptP (S.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none) False) : ParamOriginHidden (entered S c ps []) a := by
  have h0 : ShapeOK S.P.length (LocalShape.toShape []) := by intro i hi; cases hi
  unfold OptP at hpar
  split at hpar
  · rename_i y hy
    have hlt := lt_of_getElem? hy
    unfold Shielded at hs
    unfold ParamOriginHidden
    rw [entered_get hlt, hy]
    rw [hy] at hs
    simp only [Option.map_some, OptP, ha, ite_true] at hs ⊢
    intro hm
    have hs := hs hm
    cases ho : y.origin with
    | none => trivial
    | some o =>
      simp only [ho] at hs ⊢
      have hol : o < S.A.length := Nat.lt_trans (hk.1.1.2.origins a y o hy ho) hlt
      suffices ¬ (entered S c ps []).ExercisableAt o .observe from ⟨this, fun h => this (exercises_observe h)⟩
      obtain ⟨z, hz⟩ : ∃ z, S.A[o]? = some z := ⟨_, List.getElem?_eq_getElem hol⟩
      obtain ⟨hop, hs⟩ := hs
      rw [hz] at hs; simp only at hs
      intro hex
      cases hex with
      | base hz' ha' _ hh =>
        rw [entered_get hol, hz] at hz'
        simp only [Option.map_some, hop, ite_false, Option.some.injEq] at hz'; subst hz'
        rw [entered_top hc] at hh
        have := hk.1.1.2.holders o z hz ha'
        rw [hh] at this
        exact Nat.lt_irrefl _ (hk.1.1.1.bound _ this)
      | @held _ q b _ _ hz' ha' _ hh hb hal =>
        rw [entered_get hol, hz] at hz'
        simp only [Option.map_some, hop, ite_false, Option.some.injEq] at hz'; subst hz'
        rw [hh] at hs
        have hq : q < S.P.length := by have := hk.1.1.2.holders o z hz ha'; rw [hh] at this; exact this.lt
        have hbl : b < S.A.length := Nat.lt_of_not_le fun hge => by
          obtain ⟨l, hl⟩ := footprint_ne (parents_before hk.1.1.2) _ q (Nat.le_refl _) hq
          obtain ⟨w, hw, -, hwl, -⟩ := eff_present (allows_present (hal l ((entered_region h0 hq l).2 hl)))
          exact absurd (mem_footprint.1 hl).1 (Nat.not_lt.2 (entered_new hge hw hwl))
        refine hs b (List.mem_range.2 hbl) hb fun l hl => ?_
        rw [← entered_effective (c := c) (ps := ps) (ls := []) hbl]
        exact hal l ((entered_region h0 hq l).2 hl)
  · exact hpar.elim

/-! ## The entry of an elaborated site (B4.4.2, phase 6; B4.5.1) -/

/-- The frame of a formed function has a well-formed shape wherever it is placed (S1 §72.2; B4.5.1): each part follows its parent, inside its
own place. -/
theorem Func.Formed.frame_shape {Θ : Contracts} {X : Type} {F : Func Θ X} (hF : F.Formed) (n : Nat) : ShapeOK n (F.frame.at n).toShape := by
  have key : ∀ (l : List UnitShape) (n : Nat), (∀ s ∈ l, s.OneRoot) → ∀ i : Nat, OptP (((Func.joined n l)[i]?).bind (·.1)) (fun r => n ≤ r ∧ r < n + i) True := by
    intro l
    induction l with
    | nil => intro n _ i; simp [Func.joined, OptP]
    | cons s l ih =>
      intro n h i
      unfold Func.joined
      rcases Nat.lt_or_ge i s.length with hi | hi
      · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map]
        have := (h s (.head _)).2 i (List.mem_range.2 hi)
        cases hs : s[i]? with
        | none => trivial
        | some e =>
          rw [hs] at this
          obtain ⟨r, k⟩ := e
          cases r with
          | none => trivial
          | some r => exact ⟨Nat.le_add_right .., Nat.add_lt_add_left this n⟩
      · rw [List.getElem?_append_right (by simpa using hi), List.length_map]
        have := ih (n + s.length) (fun s hs => h s (.tail _ hs)) (i - s.length)
        cases he : ((Func.joined (n + s.length) l)[i - s.length]?).bind (·.1) with
        | none => trivial
        | some r =>
          rw [he] at this
          have this : n + s.length ≤ r ∧ r < n + s.length + (i - s.length) := this
          exact ⟨by omega, by omega⟩
  intro i hi
  have hk := key F.parts 0 hF.2.2.2.1 i
  have hown : ∀ j : Nat, (((F.frame.at n).toShape)[j]?).bind (·.2.1) = none := by
    intro j
    simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map]
    cases F.frame[j]? <;> rfl
  refine ⟨?_, by rw [hown]; trivial⟩
  simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map] at hown ⊢
  unfold Func.frame at hown ⊢
  cases he : (Func.joined 0 F.parts)[i]? with
  | none => trivial
  | some e =>
    rw [he] at hk
    obtain ⟨r, k⟩ := e
    cases r with
    | none => trivial
    | some r =>
      have hk : 0 ≤ r ∧ r < 0 + i := hk
      exact ⟨Nat.le_add_right .., by show n + r < n + i; omega, by have := hown (n + r - n); have h' := hown i; rw [he] at h'; rw [h', this]⟩

/-- Every authority of the set that a site yields is a given one (B4.5.1). -/
theorem ceded_given {f N : Nat} {t : Entering} {g : Sig}
    (h₁ : ∀ v ∈ t.args, ∀ p₀, g.params[v.1]? = some p₀ → ∀ md, p₀.mode.yields = some md → ∃ a p, v.2 = .desig a p ∧ Given S f N md a p)
    (h₂ : ∀ i ∈ t.implicit.zip g.implicit, Given S f N i.2 i.1.1 i.1.2) (h₃ : ∀ d ∈ t.dest, Given S f N .modify d.1 d.2) (hf : t.Fits g) :
    ∀ a ∈ t.ceded g, ∃ md p, Given S f N md a p := by
  intro a ha
  simp only [Entering.ceded, List.mem_append, List.mem_filterMap, List.mem_map] at ha
  rcases ha with (⟨v, hv, ha⟩ | ⟨i, hi, rfl⟩) | ⟨d, hd, rfl⟩
  · obtain ⟨q, hq, ha⟩ := Option.bind_eq_some_iff.1 ha
    split at ha
    · cases ha
    · rename_i hm
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨md, hmd⟩ : ∃ md, q.mode.yields = some md := by cases h : q.mode <;> first | exact absurd h hm | exact ⟨_, rfl⟩
      obtain ⟨a, p, he, hg⟩ := h₁ v hv q hq md hmd
      rw [he] at hu; cases hu; exact ⟨md, p, hg⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
    have hk' : k < g.implicit.length := hf.2.2.1 ▸ hk
    exact ⟨g.implicit[k], _, h₂ (t.implicit[k], g.implicit[k]) (List.mem_iff_getElem.2
      ⟨k, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hk, hk'⟩, by simp⟩)⟩
  · exact ⟨_, _, h₃ d (by simpa using hd)⟩

/-- The part of O6.3 that an elaborated site does not decide alone (B4.5.4, CF-T47): where the direct origin of a yielded `Modify` is held by a
place, no authority that the callee can exercise in the candidate state suffices on this whole place. -/
def HoldersApart (S : SC) (c : Nat) (ps : List Nat) : Prop :=
  ∀ a ∈ ps, OptP (S.A[a]?) (fun y => y.mode = .modify → OptP y.origin (fun o => OptP (S.A[o]?) (fun z => match z.holder with
    | .frame _ => True
    | .place q => ∀ b ∈ List.range S.A.length, (entered S c ps []).ExercisableAt b .observe →
        ¬ ∀ l ∈ region S q, Access.Allows (effective S.flat b l) .observe) True) True) True

section
variable {Θ : Contracts} {P : Program Θ Empty} {g : Sig} {s : Site Θ Empty} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat}
  {au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} {t : Entering} {F : Func Θ Empty}

/-- **The O6 of an elaborated site is legal** (B4.4.2, phase 6; B4.5.1–2; S1 §72), for the complete yielded set in one request and the frame of the
callee, as soon as the direct origins that places hold are apart. The rest is a consequence of the protocol: each authority is
active, derived, held by the caller, and is the origin of no other one; the frame of a formed function has a well-formed
shape; and G4 follows from the state. -/
theorem site_enters (hs : s.Formed g) (hi : SiteInv g s c K f B N M (s.stages g) [] au v σ) (hq : σ.Q c = some q)
    (hcur : q.cur = .run (.call (s.call g))) (ht : (s.call g).bound q.env = some t) (hf : t.Fits g) (hF : F.Formed)
    (hap : HoldersApart σ.st.S c (t.ceded g)) :
    KPre c (.enter (t.ceded g) F.frame : Demand Θ) σ.st ∧ (σ.st.L = ⟨[], []⟩ → Legal c (.enter (t.ceded g) F.frame : Demand Θ) σ.st) := by
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := site_given hs hi hq hcur ht hf
  have hgiven := ceded_given h₁ h₂ h₃ hf
  obtain ⟨q₀, hq₀, -, hstk, hpos⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  obtain ⟨B', hB⟩ := hi.top
  have hstk' : σ.st.S.stk c = f :: B' := by
    rw [hstk]; unfold Ctl.calls
    cases hpos with
    | start _ h => rw [calls_bare h]; exact hB
    | passed h => rw [hcur] at h; cases h
  have hc : σ.st.S.stk c ≠ [] := by rw [hstk']; nofun
  have htop : (σ.st.S.view c).top = f := SC.view_top hstk'
  have hpar : ∀ a ∈ t.ceded g, OptP ((σ.st.S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (σ.st.S.view c).top ∧ y.origin ≠ none) False := by
    intro a ha
    obtain ⟨md, p, hg⟩ := hgiven a ha
    obtain ⟨ls, ⟨y, hy, ya, yo, yh, -⟩, -⟩ := hg.held
    rw [show (σ.st.S.view c).A[a]? = some y from hy]
    exact ⟨ya, by rw [htop]; exact yh, yo⟩
  have hshape := hF.frame_shape σ.st.S.P.length
  have hpre : KPre c (.enter (t.ceded g) F.frame : Demand Θ) σ.st := by
    refine (enter_checks hi.kernel hshape).2 ⟨hc, hpar, (by intro i hi; cases hi), fun a ha => origin_hidden hi.kernel hc ha ?_ ?_, enter_anchored hi.kernel hc hpar⟩
    · have hsh := hap a ha
      unfold Shielded
      cases hy : σ.st.S.A[a]? with
      | none => trivial
      | some y =>
        rw [hy] at hsh
        intro hm
        have hsh := hsh hm
        cases ho : y.origin with
        | none => trivial
        | some o =>
          rw [ho] at hsh
          refine ⟨fun hop => h₅ o hop a ?_, hsh⟩
          have hlt := hi.kernel.1.1.2.origins a y o hy ho
          rw [S3.ancs, chain_cons (by unfold S3.org; rw [show σ.st.S.flat.A[a]? = some y from hy]; exact ho) hlt]
          exact .head _
    · have := hpar a ha
      unfold OptP at this ⊢
      rw [show (σ.st.S.view c).A[a]? = σ.st.S.A[a]? from rfl] at this
      split at this
      · exact ⟨this.1, this.2.2⟩
      · exact this
  exact ⟨hpre, fun hL => ⟨hpre, encap_of_no_entry hL hpre, trivial⟩⟩

/-- **After the entry, each yielded authority is held by the new frame alone** (S1 §72; B4.5.1), with the mode, the leaves and the identity that it
had, and it is still the origin of no authority. -/
theorem entry_holds {m : Mach} {σ' : Config (Ctl Θ Empty)} {ps : List Nat} {ls : LocalShape} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (he : Enters? σ.st a ps ls) {b f : Nat} {md : Mode} {fp : List Nat} (hb : b ∈ ps) (hh : HeldAuth σ.st.S b f md fp) :
    HeldAuth σ'.st.S b σ.st.S.nF md fp ∧ (Childless σ.st.S b → Childless σ'.st.S b) := by
  have hef : EntryEffect σ.st.S σ'.st.S ps ls := entry_effect h he
  obtain ⟨y, hy, ya, yo, -, ym, yl⟩ := hh
  refine ⟨?_, fun hc j z hz => ?_⟩
  · obtain ⟨y', hy', hy''⟩ := hef.yielded b hb
    cases Option.some.inj (hy.symm.trans hy')
    exact ⟨_, hy'', ya, yo, rfl, ym, yl⟩
  · rcases Nat.lt_or_ge j σ.st.S.A.length with hj | hj
    · by_cases hjp : j ∈ ps
      · obtain ⟨z₀, hz₀, hz'⟩ := hef.yielded j hjp
        rw [hz] at hz'; cases hz'; exact hc j z₀ hz₀
      · rw [hef.others j hj hjp] at hz; exact hc j z hz
    · rw [(hef.roots j z hj hz).2.1]; nofun

/-- **O6.3 in the state of an accepted entry** (S1 §72.3; B4.5.4): the direct origin of each yielded `Modify`, that of a transfer, of an implicit access
or of the result included, is exercisable by the callee in no mode. -/
theorem entry_hides {m : Mach} {σ' : Config (Ctl Θ Empty)} {ps : List Nat} {ls : LocalShape} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (he : Enters? σ.st a ps ls) : ∀ b ∈ ps, ParamOriginHidden (σ'.st.S.view a.ctx) b := by
  obtain ⟨o, lbls, he⟩ := he
  cases h with
  | tau | complete | failed => rcases he with h | ⟨_, h, -⟩ <;> cases h
  | @op c q r o' out _ _ _ hout =>
    rcases he with h | ⟨s, h, rfl⟩ <;> simp only [Act.op.injEq] at h <;> obtain ⟨-, rfl, -⟩ := h <;>
      obtain ⟨res, hsucc, -⟩ := hout <;> obtain ⟨hpre, -, -, hS⟩ := kout_ok hsucc.1 hsucc.2.2.1 <;>
      (show ∀ b ∈ ps, ParamOriginHidden (out.st.S.view c) b) <;> rw [hS] <;> exact hpre.originHidden

end

end

end Ern.ControlFlow
