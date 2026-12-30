import Ern.Corpus.ControlFlowSentOff
import Ern.ControlFlow.Screened

/-!
# Control flow corpus: the values that a creator transfers, on its pattern (test module)

* `Pat.frees`: the place `k` of the pattern is a leaf of the current frame, initialized, that moves alone, and an authority of the frame has `Modify` on it;
* `Pat.boards`: the yields and the transfers of a creation; `Here.boards`: the C5 is then legal, with its discipline (B7.3–5; B7.33; S2 C5), and its C4 part too.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-! ## The only root of a leaf -/

section
variable {S : SC} {a l : Nat}

/-- An active authority that covers a leaf has an effective mode there, or an active one that descends from it has. -/
theorem effective_below (hk : KInvCA S) : ∀ (n x : Nat) (z : Authority), S.A.length - x ≤ n → S.A[x]? = some z → z.active = true → l ∈ z.footprint → ∃ x', (x' = x ∨ x ∈ S.flat.ancs x') ∧ effective S.flat x' l ≠ none
  | 0, x, z, hn, hz, _, _ => absurd (lt_of_getElem? hz) (by omega)
  | n + 1, x, z, hn, hz, za, hl => by
    have hw : WF3 S.flat := hk.1.1.2
    by_cases he : effective S.flat x l = none
    · rw [effective_eq (s := S.flat) hz za hl] at he
      have hm : Mode.modify ∈ descModes S.flat x l := Decidable.byContradiction fun h => by
        unfold effOf at he
        split at he
        · cases he
        · first | cases he | (rw [ite_eq_right h] at he; cases he)
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hm
      cases hy : S.flat.A[j]? with
      | none => rw [hy] at hj; cases hj
      | some y =>
        rw [hy] at hj
        dsimp only at hj
        split at hj
        · rename_i hc
          obtain ⟨ya, hyl, hx⟩ := hc
          have hlt : x < j := chain_lt hx
          have hjl := lt_of_getElem? (show S.A[j]? = some y from hy)
          obtain ⟨x', h₁, h₂⟩ := effective_below hk n j y (by omega) hy ya hyl
          refine ⟨x', .inr ?_, h₂⟩
          rcases h₁ with rfl | h₁
          · exact hx
          · exact chain_trans (fun i o h => by
              unfold S3.org at h
              obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
              exact hw.origins i y o hy h) _ _ (Nat.lt_succ_self _) _ h₁ _ hx
        · cases hj
    · exact ⟨x, .inl rfl, he⟩

/-- **What covers a leaf where `a` has `Modify` is `a`, or one of its origins** (S1 §43, §50), among the active authorities. -/
theorem sole_cover (hk : KInvCA S) (he : effective S.flat a l = some .modify) {x : Nat} {z : Authority} (hz : S.A[x]? = some z) (za : z.active = true) (hl : l ∈ z.footprint) : x = a ∨ x ∈ S.flat.ancs a := by
  obtain ⟨x', h₁, h₂⟩ := effective_below hk _ x z (Nat.le_refl _) hz za hl
  have e : x' = a := Decidable.byContradiction fun hne => h₂ (effective_exclusive hk.1.2.1.1.1 (Ne.symm hne) he)
  subst e
  exact h₁.imp Eq.symm id

end

/-! ## The checks on the pattern -/

/-- Such records give the same effective modes (S1 §43). -/
theorem Reheld.effective {S : SC} {A' : List Authority} {I : Nat → InitSt} (h : Reheld S.A A') (a l : Nat) : Access.effective ({ S with I := I, A := A' } : SC).flat a l = Access.effective S.flat a l := by
  have hanc : S3.ancs ({ S with I := I, A := A' } : SC).flat = S.flat.ancs := ancs_same fun b => congrFun (h.org (I := I)) b
  have hd : descModes ({ S with I := I, A := A' } : SC).flat a l = descModes S.flat a l := by
    unfold descModes
    rw [show ({ S with I := I, A := A' } : SC).flat.A.length = S.flat.A.length from h.1, hanc]
    refine filterMap_same fun j _ => ?_
    show (match A'[j]? with | some y => _ | none => _) = match S.A[j]? with | some y => _ | none => _
    cases hz : S.A[j]? with
    | none => rw [List.getElem?_eq_none (by rw [h.1]; exact List.getElem?_eq_none_iff.1 hz)]
    | some z => obtain ⟨z', k, a₁, a₂, -, a₄, -⟩ := h.2 j z hz; rw [k]; dsimp only; rw [a₁, a₂, a₄]
  unfold Access.effective
  rw [hd]
  show (match A'[a]? with | some y => _ | none => _) = match S.A[a]? with | some y => _ | none => _
  cases hz : S.A[a]? with
  | none => rw [List.getElem?_eq_none (by rw [h.1]; exact List.getElem?_eq_none_iff.1 hz)]
  | some z => obtain ⟨z', k, a₁, a₂, -, a₄, -⟩ := h.2 a z hz; rw [k]; dsimp only; rw [a₁, a₂, a₄]

/-- **The place `k` can be transferred** (B7.5; S1 §63; S2 C5): an initialized leaf that the current frame owns; no place is owned by it, no active role is held by it, and no anchor is there; and an authority of the frame has `Modify` on it: a root one, or the separate witness of the source, that derives from a root one which a frame holds (B7.3, R2). -/
def Pat.frees (p : Pat) (k : Nat) : Prop := ((k < p.P.length ∧ isLeaf p.P k) ∧ OptP (p.P[k]?) (fun z => z.owner = .frame 1) False ∧ p.s.I k = .init ∧ p.s.D k = [] ∧ p.s.Usable k) ∧ (∀ z ∈ p.P, z.owner ≠ .place k) ∧ (∀ y ∈ p.A, y.active = true → y.holder ≠ .place k) ∧
  ∃ a ∈ List.range p.A.length, p.holds a ∧ OptP (p.A[a]?) (fun y => y.mode = .modify ∧ k ∈ y.footprint ∧ ∀ t ∈ y.origin, p.Inner t ∧ OptP (p.A[t]?) (fun z => z.active = true ∧ z.origin = none ∧ z.holder.frame?.isSome) False) False ∧ effective p.s a k = some .modify

instance decFreightFrees (p : Pat) (k : Nat) : Decidable (p.frees k) := by unfold Pat.frees; infer_instance

/-- **The role `i` can be yielded beside the transfers of `ks`** (B7.4; S2 C4): the current frame holds it, it is derived, it covers no source; and if its mode is `Modify`, a frame holds its origin, which is not yielded. -/
def Pat.clears (p : Pat) (ys ks : List Nat) (i : Nat) : Prop := p.holds i ∧ OptP (p.A[i]?) (fun y => y.origin ≠ none ∧ (∀ k ∈ ks, k ∉ y.footprint) ∧
  (y.mode = .modify → ∀ t ∈ y.origin, t ∉ ys ∧ p.Inner t ∧ OptP (p.A[t]?) (fun z => z.active = true ∧ z.holder.frame?.isSome) False)) False

instance decFreightClears (p : Pat) (ys ks : List Nat) (i : Nat) : Decidable (p.clears ys ks i) := by unfold Pat.clears; infer_instance

section
variable {p : Pat} {α π κ : Nat → Nat} {st st' : Shared} {c : Nat} {ys ks : List Nat} {k : Nat}

/-- A leaf of the pattern without owned storage, held authority nor anchor moves alone in the state (S1 §40, §43). -/
theorem Here.loose (h : Here p α π st c) (hk₀ : k < p.P.length ∧ isLeaf p.P k) (hd : p.s.D k = []) (hP : ∀ z ∈ p.P, z.owner ≠ .place k) (hA : ∀ y ∈ p.A, y.active = true → y.holder ≠ .place k) : Loose st.S (π k) := by
  obtain ⟨hk₀, hlf⟩ := hk₀
  have hF := h.fit
  have hdeps : st.S.D (π k) = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨j, hj, -⟩ := ((hF.deps k hk₀).1 x).1 hx
    rw [hd] at hj; cases hj
  -- nothing is owned or held by it
  have owns : ∀ (q : Nat) (pl : Place), st.S.P[q]? = some pl → pl.owner ≠ .place (π k) := fun q pl hq e => by
    by_cases hin' : ∃ r < p.P.length, q = π r
    · obtain ⟨r, hr, rfl⟩ := hin'
      obtain ⟨y, hy⟩ : ∃ y, p.P[r]? = some y := ⟨_, List.getElem?_eq_getElem hr⟩
      obtain ⟨z', hz', -, him, -⟩ := hF.spot r y hy
      cases hq.symm.trans hz'
      cases ho : y.owner with
      | frame n =>
        rw [ho, e] at him
        by_cases hn : n = 1
        · rw [show Image π (st.S.view c).top (.frame n) (.place (π k)) = (Holder.place (π k) = .frame (st.S.view c).top) from ite_eq_left hn] at him; cases him
        · -- an external place is owned by no role
          obtain ⟨_, g₁, -, -, -, g₅⟩ := hF.spot r y hy
          cases hq.symm.trans g₁
          exact (g₅ ⟨n, ho, hn⟩).2.2 k hk₀ e
      | place t =>
        rw [ho, e] at him
        have : t < p.P.length := hF.owners r t y hy ho
        have : t = k := hF.injP t this k hk₀ (Holder.place.inj him).symm
        exact hP y (List.mem_of_getElem? hy) (by rw [ho, this])
    · exact (hF.apart q pl hq fun r hr e => hin' ⟨r, hr, e⟩).2.1 k hk₀ e
  have holds : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → y.active = true → y.holder ≠ .place (π k) := fun j y hy ya e => by
    by_cases hin' : ∃ i, p.Inner i ∧ j = α i
    · obtain ⟨i, hi, rfl⟩ := hin'
      obtain ⟨y₀, hy₀⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨z', hz', hza, hr⟩ := hF.row i y₀ hi.1 hy₀
      cases hy.symm.trans hz'
      have ya₀ := hza.symm.trans ya
      obtain ⟨-, -, k₃, k₄, -⟩ := hr ya₀
      cases hh : y₀.holder with
      | frame n =>
        rcases k₃ n hh with rfl | ⟨-, f, e'⟩
        · rw [hh] at k₄; rw [e] at k₄; cases (show Holder.place (π k) = .frame _ from k₄)
        · rw [e] at e'; cases e'
      | place t =>
        rw [hh, e] at k₄
        have : t < p.P.length := hF.holders i t y₀ hi.1 hy₀ hh
        have : t = k := hF.injP t this k hk₀ (Holder.place.inj k₄).symm
        exact hA y₀ (List.mem_of_getElem? hy₀) ya₀ (by rw [hh, this])
    · exact (hF.shut j y hy ya fun i hi e => hin' ⟨i, hi, e⟩).2.2 k hk₀ e
  exact ⟨⟨(hF.leaf hk₀).2 hlf, hF.lenP k hk₀⟩, owns, holds, hdeps⟩

/-- **A place that can be transferred, in the state** (S1 §43, §63). -/
theorem Here.fare (h : Here p α π st c) (hf : p.frees k) : Loose st.S (π k) ∧ (st.S.flat.pframe (π k) = some (st.S.view c).top ∧ region st.S (π k) = [π k]) ∧ (∃ a, Fare Θf.ks.toK st.S (st.S.view c).top a (π k)) ∧ ∀ (x : Nat) (z : Authority), st.S.A[x]? = some z → z.active = true → π k ∈ z.footprint → ∃ g, z.holder = .frame g := by
  obtain ⟨⟨⟨hk₀, hlf⟩, hown, hin, hd, hu⟩, hP, hA, a, -, ⟨ha, har⟩, hrow, he⟩ := hf
  have hk := h.kernel
  have hF := h.fit
  have hlf' := (hF.leaf hk₀).2 hlf
  have hlt := hF.lenP k hk₀
  obtain ⟨z, hz⟩ : ∃ z, p.P[k]? = some z := ⟨_, List.getElem?_eq_getElem hk₀⟩
  rw [hz] at hown
  have hreg : region st.S (π k) = [π k] := footprint_leaf hlf' hlt
  obtain ⟨-, owns, holds, hdeps⟩ := h.loose ⟨hk₀, hlf⟩ hd hP hA
  -- the authority that has `Modify`
  obtain ⟨y, hy⟩ : ∃ y, p.A[a]? = some y := ⟨_, List.getElem?_eq_getElem ha.2⟩
  rw [hy] at har hrow
  obtain ⟨ya, yh⟩ := har
  obtain ⟨ym, yl, yo⟩ := hrow
  obtain ⟨z', hz', hza, hr⟩ := hF.row a y ha.1 hy
  obtain ⟨g₁, g₂, -, g₄, -, g₆⟩ := hr ya
  have za := hza.trans ya
  have heff : effective st.S.flat (α a) (π k) = some .modify := by
    rw [hF.eff hk ha (fun hl => ?_) hk₀]; exact he
    have hl := hl.2
    rw [hy] at hl
    obtain ⟨-, n, hn, hne⟩ := hl
    rw [yh] at hn; cases hn; exact absurd rfl hne
  have hframed : ∀ (x : Nat) (z : Authority), st.S.A[x]? = some z → z.active = true → π k ∈ z.footprint → ∃ g, z.holder = .frame g := fun x z hx xa hxl => by
    have hzh : z'.holder = .frame (st.S.view c).top := by rw [yh] at g₄; exact g₄
    rcases sole_cover hk heff hx xa hxl with rfl | hm
    · cases hx.symm.trans hz'; exact ⟨_, hzh⟩
    · obtain ⟨o, ho, -, hm⟩ := mem_chain hm
      have ho : (st.S.A[α a]?).bind (·.origin) = some o := ho
      rw [hz', Option.bind_some, g₂] at ho
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ho
      obtain ⟨hti, hrt⟩ := yo t ht
      obtain ⟨u, hu⟩ : ∃ u, p.A[t]? = some u := ⟨_, List.getElem?_eq_getElem hti.2⟩
      rw [hu] at hrt
      obtain ⟨ua, uo, un⟩ := hrt
      obtain ⟨z₁, hz₁, hza₁, hr₁⟩ := hF.row t u hti.1 hu
      obtain ⟨-, m₂, m₃, m₄, -⟩ := hr₁ ua
      have : x = α t := hm.resolve_right fun h => by
        rw [chain_none (show st.S.flat.org (α t) = none by unfold S3.org; rw [show st.S.flat.A[α t]? = some z₁ from hz₁, Option.bind_some, m₂, uo]; rfl)] at h; cases h
      subst this
      cases hx.symm.trans hz₁
      cases hh : u.holder with
      | place => rw [hh] at un; cases un
      | frame n =>
        rcases m₃ n hh with rfl | ⟨-, f, e⟩
        · rw [hh] at m₄; exact ⟨_, m₄⟩
        · exact ⟨f, e⟩
  refine ⟨⟨⟨hlf', hlt⟩, owns, holds, hdeps⟩, ⟨hF.frame (.frame hz hown), hreg⟩, ⟨α a, ⟨⟨⟨z', hz', za, g₁.trans ym, by rw [yh] at g₄; exact g₄, fun l hl => ?_⟩, fun l hl j x hx xa hj hxl => ?_⟩, ⟨fun j x hx xa q hq hp => ?_, fun q _ pl r hq ho hp => ?_, fun r hp => ?_⟩, hF.usable h.live hu, fun l hl => ?_, fun l hl => ?_⟩⟩, hframed⟩
  · rw [hreg] at hl; cases List.mem_singleton.1 hl; exact (g₆ _).2 ⟨k, yl, hk₀, rfl⟩
  · rw [hreg] at hl; cases List.mem_singleton.1 hl
    have hja := chain_lt hj
    rcases sole_cover hk heff hx xa hxl with rfl | hm
    · exact Nat.lt_irrefl _ hja
    · exact Nat.lt_asymm hja (chain_lt hm)
  · cases partOf_leaf hlf' hp; exact holds j x hx xa hq
  · cases partOf_leaf hlf' hp; exact owns q pl hq ho
  · cases partOf_leaf hlf' hp; exact hdeps
  · rw [hreg] at hl; cases List.mem_singleton.1 hl; exact (hF.init k hk₀ hlf).trans hin
  · rw [hreg] at hl; cases List.mem_singleton.1 hl; exact ⟨unpinnedF _, hF.pins k hk₀⟩

/-- Two leaves have the same shape (S1 §63.2). -/
theorem same_leaves {P : List Place} {x y : Nat} (hx : isLeaf P x ∧ x < P.length) (hy : isLeaf P y ∧ y < P.length) : SameShape P x y := by
  refine ⟨fun r _ hp => ?_, fun z _ hp => ⟨x, List.mem_range.2 hx.2, ⟨hx.2, .inl rfl⟩, by rw [partOf_leaf hy.1 hp, corr_src]⟩⟩
  cases partOf_leaf hx.1 hp
  rw [corr_src]
  show (kids P y).length = (kids P x).length
  have none_ : ∀ {q}, isLeaf P q → kids P q = [] := fun hq => List.filter_eq_nil_iff.2 fun r hr => by simpa using hq r (List.mem_range.1 hr)
  rw [none_ hx.1, none_ hy.1]

theorem hxferF {P : List Place} {x y : Nat} : HXfer Θf P x y := fun l _ => by
  unfold OptP; split
  · exact ⟨⟨fun h => absurd (ordinaryF _) h, fun h => absurd (ordinaryF _) h⟩, rfl⟩
  · trivial

/-- **The creation is legal where each value can be transferred and each access yielded** (B7.3–5; S2 C4, C5), for every formed frame, with and without its values. -/
theorem Here.ships (h : Here p α π st c) (hys : ∀ i ∈ ys, p.clears ys ks i) (hks : ∀ k ∈ ks, p.frees k) {sh : UnitShape} (hsh : ∀ n, ShapeOK n (sh.at n).toShape) {vs : List (Nat × Nat × Nat)} (hvs : ∀ v ∈ vs, ∃ k ∈ ks, v.2.1 = π k) (hr : ∀ v ∈ vs, ∀ n, v.2.2 ∈ rootIdx (sh.at n).toShape)
    (hn : (vs.map (·.2.1)).Nodup ∧ (vs.map (·.2.2)).Nodup) (hdst : ∀ v ∈ vs, isLeaf (spawnCreate st.S c (sh.at st.S.P.length)).P (st.S.P.length + v.2.2) ∧ st.S.P.length + v.2.2 < (spawnCreate st.S c (sh.at st.S.P.length)).P.length) : Legal c (.launch (ys.map α) sh vs : Demand Θf) st := by
  have hk := h.kernel
  have hF := h.fit
  obtain ⟨B, hB⟩ := running_stack hk h.live
  have hc : st.S.stk c ≠ [] := by rw [hB]; nofun
  have hx : Extends st.S.P (spawnCreate st.S c (sh.at st.S.P.length)).P := launch_extends (c := c) (ps := []) (vs := []) (hsh _)
  have hbd : Boarding Θf.ks.toK st.S c (ys.map α) (sh.at st.S.P.length) (boards st.S vs) := by
    refine fares_board hk hc rfl (fun a ha => ?_) (hsh _) (fun v hv => ?_) ?_ (fun v hv => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hh, hrow⟩ := hys i hi
      obtain ⟨y, hy, ya, yh⟩ := hh.row
      rw [hy] at hrow
      obtain ⟨yo, yk, ym⟩ := hrow
      obtain ⟨z, hz, hza, hrw⟩ := hF.row i y hh.1.1 hy
      obtain ⟨g₁, g₂, -, g₄, g₅, g₆⟩ := hrw ya
      refine ⟨z, hz, hza.trans ya, by rw [yh] at g₄; exact g₄, by rw [g₂]; exact fun e => yo (Option.map_eq_none_iff.1 e), fun hm o ho => ?_, fun v hv l hl => ?_⟩
      · rw [Option.mem_def, g₂] at ho
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ho
        obtain ⟨k₁, k₂, k₃⟩ := ym (g₁ ▸ hm) t ht
        obtain ⟨u, hu⟩ : ∃ u, p.A[t]? = some u := ⟨_, List.getElem?_eq_getElem k₂.2⟩
        rw [hu] at k₃
        obtain ⟨ua, un⟩ := k₃
        refine ⟨fun hm' => ?_, ?_⟩
        · obtain ⟨j, hj, e⟩ := List.mem_map.1 hm'
          exact k₁ (hF.injA j (hys j hj).1.1.2 t k₂.2 e ▸ hj)
        · obtain ⟨z', hz', hza', hr'⟩ := hF.row t u k₂.1 hu
          obtain ⟨-, -, m₃, m₄, -⟩ := hr' ua
          cases hh' : u.holder with
          | place => rw [hh'] at un; cases un
          | frame n =>
            rcases m₃ n hh' with rfl | ⟨-, f, e⟩
            · rw [hh'] at m₄; exact ⟨z', _, hz', m₄⟩
            · exact ⟨z', f, hz', e⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        obtain ⟨k, hk', e⟩ := hvs u hu
        obtain ⟨-, ⟨-, hreg⟩, -⟩ := h.fare (hks k hk')
        show l ∉ region st.S u.2.1
        rw [e, hreg]
        intro hm
        cases List.mem_singleton.1 hm
        obtain ⟨t, ht, htl, e'⟩ := (g₆ _).1 hl
        exact yk k hk' (hF.injP t htl k (hks k hk').1.1.1 e' ▸ ht)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact ⟨u.2.2, hr u hu _, rfl⟩
    · have : (boards st.S vs).map (·.2) = (vs.map (·.2.2)).map (st.S.P.length + ·) := by simp [boards, Function.comp_def]
      rw [this]
      exact List.Pairwise.map _ (fun a b hab h => hab (Nat.add_left_cancel h)) hn.2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨k, hk', e⟩ := hvs u hu
      obtain ⟨hl, ⟨hp, -⟩, ⟨a, hfa⟩, -⟩ := h.fare (hks k hk')
      dsimp only
      rw [e]
      exact ⟨⟨a, hfa⟩, same_leaves ⟨(hx.leaf hl.leaf.2).2 hl.leaf.1, Nat.lt_of_lt_of_le hl.leaf.2 hx.len⟩ (hdst u hu), _, hp, ancestorC_refl h.live⟩
    · refine List.Pairwise.map _ (fun a b hab => hab) (List.Pairwise.imp_of_mem (fun {u v} hu hv hne => ?_) (List.pairwise_map.1 hn.1))
      obtain ⟨k, hk', e⟩ := hvs u hu
      obtain ⟨k', hk'', e'⟩ := hvs v hv
      rintro ⟨l, h₁, h₂⟩
      have h₁ : l ∈ region st.S (π k') := by rw [← e']; exact h₁
      have h₂ : l ∈ region st.S (π k) := by rw [← e]; exact h₂
      rw [(h.fare (hks k' hk'')).2.1.2] at h₁
      rw [(h.fare (hks k hk')).2.1.2] at h₂
      exact hne (by rw [e, e', ← List.mem_singleton.1 h₁, List.mem_singleton.1 h₂])
  have hpre : KPre c (.launch (ys.map α) sh vs : Demand Θf) st := boarding_legal hk hbd
  exact ⟨hpre, encap_of_no_entry h.lib hpre, fun _ _ => hxferF, fun _ _ _ _ h => nomatch h⟩

/-- **It satisfies the discipline** (B7.3, R2; B7.33, R1-M), if the entry needs of the contract are satisfied and no access is due back with an anchor (B7.2.2–3). -/
theorem Here.lades {Φ : List Nat} {V : Content} (h : Here p α π (st.over V) c) (hys : ∀ i ∈ ys, p.clears ys ks i) (hks : ∀ k ∈ ks, p.frees k) {sh : UnitShape} {vs : List (Nat × Nat × Nat)} (hvs : ∀ v ∈ vs, ∃ k ∈ ks, v.2.1 = π k) (hl : Legal c (.launch (ys.map α) sh vs : Demand Θf) (st.over V)) {W : Crew (Θo Φ) Empty}
    (hneeds : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ n ∈ K.needs (K.Lam u) u.creator u.args u.before, Access.Allows (cap (launchEff st.S c (ys.map α) (sh.at st.S.P.length) (boards st.S vs)) st.L.reg st.S.C.length n.1) n.2)
    (hreturns : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ v ∈ u.args.args, v.1 ∈ K.returns → ∀ d ∈ v.2.desig?, ∀ q ∈ List.range st.S.P.length, (launchEff st.S c (ys.map α) (sh.at st.S.P.length) (boards st.S vs)).flat.Usable q → d.1 ∉ (launchEff st.S c (ys.map α) (sh.at st.S.P.length) (boards st.S vs)).D q) :
    W.Lending c (ys.map α) sh vs st := by
  have hk : KInvCA st.S := h.kernel
  obtain ⟨B, hB⟩ : ∃ B, st.S.stk c = (st.S.view c).top :: B := running_stack hk h.live
  obtain ⟨w, st', hs⟩ := launch_succ hl
  have hS : st'.S = launchEff st.S c (ys.map α) (sh.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  refine plain_lending hk (by rw [← hS]; exact Quiet.succ_kernel (st := st.over V) (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs) (launchPre_same (k := Θf.ks.toK) (k' := (Θo Φ).ks.toK) (fun _ h => h) hl.1) (by rw [hB]; nofun) (fun v hv => ?_) (fun q hq l hlq hpj _ _ _ _ _ => ?_) hneeds hreturns
  · obtain ⟨k, hk', e⟩ := hvs v hv
    obtain ⟨-, -, ⟨a, hfa⟩, -⟩ := h.fare (hks k hk')
    rw [e]; exact ⟨hfa.usable, hfa.plain⟩
  · -- the created context reaches no source: what covers one is held by a frame, and is not yielded
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k, hk', e⟩ := hvs v hv
    obtain ⟨-, ⟨-, hreg⟩, -, hfr⟩ := h.fare (hks k hk')
    have hreg : region st.S (π k) = [π k] := hreg
    have hlq : l ∈ region st.S v.2.1 := hlq
    rw [e, hreg] at hlq
    cases List.mem_singleton.1 hlq
    rcases hpj with ⟨_, hm, -⟩ | ⟨x, -, hx, hxl⟩
    · cases hm
    · unfold S3.afp at hxl
      have key : ∀ {y : Authority}, st.S.A[x]? = some y → y.active = true → ∃ g, y.holder = .frame g := fun hy ya => hfr x _ hy ya (by rw [show st.S.flat.A[x]? = some _ from hy] at hxl; exact hxl)
      cases hx with
      | given hy ya hm =>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
        obtain ⟨hh, hrow⟩ := hys i hi
        obtain ⟨y₀, hy₀, ya₀, -⟩ := hh.row
        rw [hy₀] at hrow
        obtain ⟨z, hz, -, hrw⟩ := h.fit.row i y₀ hh.1.1 hy₀
        cases hy.symm.trans hz
        rw [show st.S.flat.A[α i]? = some _ from hz] at hxl
        obtain ⟨t, ht, htl, e'⟩ := ((hrw ya₀).2.2.2.2.2 _).1 hxl
        exact absurd (h.fit.injP t htl k (hks k hk').1.1.1 e' ▸ ht) (hrow.2.1 k hk')
      | moved hy ya hh | gifted hy ya hh | held hy ya hh => obtain ⟨g, e⟩ := key hy ya; rw [hh] at e; cases e

end

/-- **The place of a parameter by value whose type is a leaf is a leaf of the new frame** (B4.5.1; S1 §72), for every formed function of the signature. -/
theorem dock_leaf {Θ : Contracts} {F : Func Θ Empty} (hF : F.Formed) {S : SC} (hk : KInvCA S) {c i : Nat} {q : Param} (hq : F.sig.params[i]? = some q) (hm : q.mode.byValue = true) (hs : q.shape = [(none, 0)]) :
    isLeaf (spawnCreate S c (F.frame.at S.P.length)).P (S.P.length + F.place (F.home i)) ∧ S.P.length + F.place (F.home i) < (spawnCreate S c (F.frame.at S.P.length)).P.length := by
  have hp := parts_home hq hm
  rw [hs] at hp
  have hg : Grafted (spawnCreate S c (F.frame.at S.P.length)).P (S.P.length + F.place (F.home i)) [(none, 0)] := Func.grafted hF (S := S) (c := c) (ps := []) (parents_before hk.1.1.2) hp
  refine ⟨fun r _ h => ?_, hg.fits⟩
  obtain ⟨h₁, h₂⟩ := hg.only r _ h (Nat.le_refl _) (Nat.lt_succ_self _)
  have e : r = S.P.length + F.place (F.home i) + 0 := by simp only [List.length_cons, List.length_nil] at h₂; omega
  have := hg.parent 0 Nat.zero_lt_one
  rw [e, this] at h; cases h

/-- **A creation whose values are ordinary leaves that move alone touches no `Atomic` leaf** (B7.5; S2 C35): what it moves is ordinary, and what it creates is new. -/
theorem launch_dry {Φ : List Nat} {s : Shared} {c : Nat} {ps : List Nat} {t : Entering} {F : Func (Θo Φ) Empty} (hF : F.Formed) (hb : t.Boards F.sig) (hk : KInvCA s.S) (hc : s.S.stk c ≠ []) (hold : ∀ l ∈ Φ, l < s.S.P.length) (src : ∀ v ∈ F.moves t, Loose s.S v.2.1 ∧ v.2.1 ∉ Φ)
    (hsn : ((F.moves t).map (·.2.1)).Nodup) (hsh : ∀ q ∈ F.sig.params, q.mode.byValue = true → q.shape = [(none, 0)]) : (.launch ps F.frame (F.moves t) : Demand (Θo Φ)).Dry Φ s c := by
  obtain ⟨p₁, -, -, p₄⟩ := launch_positions hF hb
  have hE : Extends s.S.P (spawnCreate s.S c (F.frame.at s.S.P.length)).P := launch_extends (c := c) (ps := []) (vs := []) (hF.frame_shape _)
  have dst : ∀ v ∈ F.moves t, isLeaf (spawnCreate s.S c (F.frame.at s.S.P.length)).P (s.S.P.length + v.2.2) ∧ s.S.P.length + v.2.2 < (spawnCreate s.S c (F.frame.at s.S.P.length)).P.length := fun v hv => by
    obtain ⟨x, -, q, a, hq, hm, -, -, e⟩ := p₁ v hv
    rw [e]; exact dock_leaf hF hk hq hm (hsh q (List.mem_of_getElem? hq) hm)
  have bds : ∀ v ∈ boards s.S (F.moves t), ((isLeaf (spawnCreate s.S c (F.frame.at s.S.P.length)).P v.1 ∧ v.1 < (spawnCreate s.S c (F.frame.at s.S.P.length)).P.length) ∧ v.1 ∉ Φ) ∧
      (isLeaf (spawnCreate s.S c (F.frame.at s.S.P.length)).P v.2 ∧ v.2 < (spawnCreate s.S c (F.frame.at s.S.P.length)).P.length) ∧ v.2 ∉ Φ := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    obtain ⟨⟨⟨g₁, g₂⟩, -, -, -⟩, g₃⟩ := src u hu
    exact ⟨⟨⟨(hE.leaf g₂).2 g₁, Nat.lt_of_lt_of_le g₂ hE.len⟩, g₃⟩, dst u hu, fun hF => absurd (hold _ hF) (Nat.not_lt.2 (Nat.le_add_right ..))⟩
  refine ⟨⟨fun v hv l hl => ?_, hold⟩, fun v hv => (bds v hv).1.2, fun v hv _ l hl => ?_, fun V => ?_, fun v hv l hl => ?_⟩
  · obtain ⟨⟨⟨g₁, g₂⟩, -, -, -⟩, g₃⟩ := src v hv
    rw [show region s.S v.2.1 = _ from footprint_leaf g₁ g₂] at hl
    cases List.mem_singleton.1 hl; exact g₃
  · obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, -, g₄⟩ := bds v hv
    rw [footprint_leaf g₁ g₂] at hl
    cases List.mem_singleton.1 hl
    rw [corr_src]
    exact ⟨⟨fun hn => absurd (ordinary_iff.2 g₃) hn, fun hn => absurd (ordinary_iff.2 g₄) hn⟩, rfl⟩
  · obtain ⟨-, -, -, e⟩ := loads_phase (sh := F.frame) hk hc hE (fun v hv => (src v hv).1) dst ⟨hsn, p₄⟩ V
    exact e
  · obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, ⟨g₄, g₅⟩, g₆⟩ := bds v hv
    refine ordinary_iff.2 ?_
    rcases List.mem_append.1 hl with hl | hl
    · rw [show footprint (enterP s.S.flat (F.frame.at s.S.P.length)) v.1 = [v.1] from footprint_leaf g₁ g₂] at hl
      cases List.mem_singleton.1 hl; exact g₃
    · rw [show footprint (enterP s.S.flat (F.frame.at s.S.P.length)) v.2 = [v.2] from footprint_leaf g₄ g₅] at hl
      cases List.mem_singleton.1 hl; exact g₆

end Ern.Corpus.ControlFlow.Roles
