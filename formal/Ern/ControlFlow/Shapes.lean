import Ern.ControlFlow.Isolation

/-!
# Ordered shapes in a growing state (S1 §40, §63.2, §71, §72; B4.5.1–2)

An O4 requires two places of one ordered shape. The caller checks its source against the public shape of the parameter; the local that
receives it is created later, somewhere in a private frame.

* `Extends`: new places are roots or parts of new places. Then the parts, the leaves, the correspondences and the shapes of the
  existing places do not change (`Extends.sameShape`, `Extends.corr`);
* `Grafted P b s`: the static shape `s` is placed at `b`, and no other place is a part of it; `graft_moves` compares a source with one
  shape at two bases, in two states that extend the same one;
* `Func.grafted`: each place of the schema of a function is grafted in the frame of each of its activations.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-! ## Growing states -/

/-- The places of `P` are those of `P'` with the same parents, and a part of a place of `P` is one of them (S1 §40, §71, §72). -/
structure Extends (P P' : List Place) : Prop where
  len : P.length ≤ P'.length
  parent : ∀ q < P.length, parentOf P' q = parentOf P q
  fresh : ∀ q r, P.length ≤ q → parentOf P' q = some r → P.length ≤ r

section
variable {P P' P'' : List Place}

theorem Extends.refl (P : List Place) : Extends P P := ⟨Nat.le_refl _, fun _ _ => rfl, fun q r hq h => by
  have : q < P.length := by unfold parentOf at h; cases hp : P[q]? with
    | none => rw [hp] at h; cases h
    | some => exact lt_of_getElem? hp
  exact absurd hq (Nat.not_le.2 this)⟩

theorem Extends.trans (h : Extends P P') (h' : Extends P' P'') : Extends P P'' :=
  ⟨Nat.le_trans h.len h'.len, fun q hq => (h'.parent q (Nat.lt_of_lt_of_le hq h.len)).trans (h.parent q hq), fun q r hq hp => by
    rcases Nat.lt_or_ge q P'.length with hlt | hge
    · rw [h'.parent q hlt] at hp; exact h.fresh q r hq hp
    · exact Nat.le_trans h.len (h'.fresh q r hge hp)⟩

theorem Extends.partOf (h : Extends P P') {q r : Nat} (hq : q < P.length) : partOf P' q r ↔ partOf P q r := by
  have : chain (parentOf P') q = chain (parentOf P) q := chain_congr fun j hj => h.parent j (Nat.lt_of_le_of_lt hj hq)
  simp only [Access.partOf, this]
  exact ⟨fun h' => ⟨hq, h'.2⟩, fun h' => ⟨Nat.lt_of_lt_of_le hq h.len, h'.2⟩⟩

/-- A part of an existing place is an existing place. -/
theorem Extends.old (h : Extends P P') {r : Nat} (hr : r < P.length) : ∀ n q, q < n → Access.partOf P' q r → q < P.length
  | 0, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, q, hq, ⟨hl, hp⟩ => by
    rcases hp with rfl | hp
    · exact hr
    · refine Nat.lt_of_not_le fun hge => ?_
      obtain ⟨o, ho, hlt, hp⟩ := mem_chain hp
      have h₁ := h.fresh q o hge ho
      exact absurd (h.old hr n o (by omega) ⟨Nat.lt_trans hlt hl, hp.imp Eq.symm id⟩) (Nat.not_lt.2 h₁)

theorem Extends.kids (h : Extends P P') {x : Nat} (hx : x < P.length) : kids P' x = kids P x := by
  obtain ⟨d, hd⟩ : ∃ d, P'.length = P.length + d := ⟨P'.length - P.length, by have := h.len; omega⟩
  unfold Access.kids
  rw [hd, List.range_add, List.filter_append, List.filter_map]
  have h₁ : (List.range P.length).filter (fun r => decide (parentOf P' r = some x)) = (List.range P.length).filter fun r => decide (parentOf P r = some x) :=
    List.filter_congr fun r hr => by rw [h.parent r (List.mem_range.1 hr)]
  have h₂ : (List.range d).filter ((fun r => decide (parentOf P' r = some x)) ∘ (P.length + ·)) = [] := by
    refine List.filter_eq_nil_iff.2 fun i _ hi => ?_
    have := h.fresh (P.length + i) x (Nat.le_add_right ..) (by simpa using hi)
    omega
  rw [h₁, h₂]; simp

theorem Extends.leaf (h : Extends P P') {x : Nat} (hx : x < P.length) : isLeaf P' x ↔ isLeaf P x := by
  rw [← kids_nil_iff, ← kids_nil_iff, h.kids hx]

theorem Extends.footprint (h : Extends P P') {x : Nat} (hx : x < P.length) (l : Nat) : l ∈ footprint P' x ↔ l ∈ footprint P x := by
  rw [mem_footprint, mem_footprint]
  constructor
  · rintro ⟨-, h₂, h₃⟩
    have hl := h.old hx _ l (Nat.lt_succ_self l) h₃
    exact ⟨hl, (h.leaf hl).1 h₂, (h.partOf hl).1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨Nat.lt_of_lt_of_le h₁ h.len, (h.leaf h₁).2 h₂, (h.partOf h₁).2 h₃⟩

/-- The region of an existing place is the same list. -/
theorem Extends.region_eq (h : Extends P P') {x : Nat} (hx : x < P.length) : Access.footprint P' x = Access.footprint P x := by
  obtain ⟨d, hd⟩ : ∃ d, P'.length = P.length + d := ⟨P'.length - P.length, by have := h.len; omega⟩
  unfold Access.footprint
  rw [hd, List.range_add, List.filter_append, List.filter_map]
  have h₁ : (List.range P.length).filter (fun l => decide (isLeaf P' l ∧ Access.partOf P' l x)) =
      (List.range P.length).filter fun l => decide (isLeaf P l ∧ Access.partOf P l x) :=
    List.filter_congr fun l hl => by simp only [h.leaf (List.mem_range.1 hl), h.partOf (List.mem_range.1 hl)]
  have h₂ : (List.range d).filter ((fun l => decide (isLeaf P' l ∧ Access.partOf P' l x)) ∘ (P.length + ·)) = [] := by
    refine List.filter_eq_nil_iff.2 fun i _ hi => ?_
    have := h.old hx _ (P.length + i) (Nat.lt_succ_self _) (of_decide_eq_true hi).2
    omega
  rw [h₁, h₂]; simp

/-- A corresponding place is the destination, or a part of a corresponding place (S1 §63.2). -/
theorem corr_cases {src dst r x : Nat} (h : corr P src dst r = some x) :
    r = src ∧ x = dst ∨ r ≠ src ∧ ∃ p x', parentOf P r = some p ∧ p < r ∧ corr P src dst p = some x' ∧ x ∈ kids P x' ∧
      (kids P x')[posIn r (kids P p)]? = some x := by
  by_cases e : r = src
  · subst e; rw [corr_src] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨e, ?_⟩
    cases hp : parentOf P r with
    | none => unfold corr at h; cases r <;> simp [corrF, e, hp] at h
    | some p =>
      by_cases hlt : p < r
      · rw [corr_step e hp hlt] at h
        obtain ⟨x', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        exact ⟨p, x', rfl, hlt, h₁, List.mem_of_getElem? h₂, h₂⟩
      · unfold corr at h; cases r <;> simp [corrF, e, hp, hlt] at h

theorem corr_lt {src dst : Nat} (hd : dst < P.length) {r x : Nat} (h : corr P src dst r = some x) : x < P.length := by
  rcases corr_cases h with ⟨-, rfl⟩ | ⟨-, p, x', -, -, -, hx, -⟩
  · exact hd
  · exact (mem_kids.1 hx).1

theorem corr_out {src dst r : Nat} (hr : r ≠ src) (hp : ∀ p, parentOf P r = some p → ¬ p < r) : corr P src dst r = none := by
  cases h : corr P src dst r with
  | none => rfl
  | some x =>
    rcases corr_cases h with ⟨e, -⟩ | ⟨-, p, x', h₁, h₂, -⟩
    · exact absurd e hr
    · exact absurd h₂ (hp p h₁)

theorem Extends.corr (h : Extends P P') {src dst : Nat} (hd : dst < P.length) : ∀ n r, r < n → r < P.length → corr P' src dst r = corr P src dst r
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, r, hn, hr => by
    by_cases e : r = src
    · subst e; rw [corr_src, corr_src]
    · cases hp : parentOf P r with
      | none => rw [corr_out e (by rw [h.parent r hr, hp]; nofun), corr_out e (by rw [hp]; nofun)]
      | some p =>
        by_cases hlt : p < r
        · have hpl := Nat.lt_trans hlt hr
          rw [corr_step e ((h.parent r hr).trans hp) hlt, corr_step e hp hlt, h.corr hd n p (by omega) hpl, h.kids hpl]
          cases hc : Access.corr P src dst p with
          | none => rfl
          | some x => rw [Option.bind_some, Option.bind_some, h.kids (corr_lt hd hc)]
        · rw [corr_out e (by rw [h.parent r hr, hp]; intro q hq; cases hq; exact hlt), corr_out e (by rw [hp]; intro q hq; cases hq; exact hlt)]

/-- **Two existing places keep their common shape, and their correspondence** (S1 §63.2). -/
theorem Extends.sameShape (h : Extends P P') {src dst : Nat} (hs : src < P.length) (hd : dst < P.length) :
    SameShape P' src dst ↔ SameShape P src dst := by
  have key : ∀ r, r < P.length → (OptP (Access.corr P' src dst r) (fun r' => (Access.kids P' r').length = (Access.kids P' r).length) False ↔
      OptP (Access.corr P src dst r) (fun r' => (Access.kids P r').length = (Access.kids P r).length) False) := fun r hr => by
    rw [h.corr hd _ r (Nat.lt_succ_self r) hr, h.kids hr]
    cases hc : Access.corr P src dst r with
    | none => rfl
    | some x => simp only [OptP]; rw [h.kids (corr_lt hd hc)]
  unfold SameShape
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun r hr hp => ?_, fun z hz hp => ?_⟩
    · have hr := List.mem_range.1 hr
      exact (key r hr).1 (h₁ r (List.mem_range.2 (Nat.lt_of_lt_of_le hr h.len)) ((h.partOf hr).2 hp))
    · have hz := List.mem_range.1 hz
      obtain ⟨r, -, hp', hc⟩ := h₂ z (List.mem_range.2 (Nat.lt_of_lt_of_le hz h.len)) ((h.partOf hz).2 hp)
      have hr := h.old hs _ r (Nat.lt_succ_self r) hp'
      exact ⟨r, List.mem_range.2 hr, (h.partOf hr).1 hp', by rw [← h.corr hd _ r (Nat.lt_succ_self r) hr]; exact hc⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun r _ hp => ?_, fun z _ hp => ?_⟩
    · have hr := h.old hs _ r (Nat.lt_succ_self r) hp
      exact (key r hr).2 (h₁ r (List.mem_range.2 hr) ((h.partOf hr).1 hp))
    · have hz := h.old hd _ z (Nat.lt_succ_self z) hp
      obtain ⟨r, hr, hp', hc⟩ := h₂ z (List.mem_range.2 hz) ((h.partOf hz).1 hp)
      have hr := List.mem_range.1 hr
      exact ⟨r, List.mem_range.2 (Nat.lt_of_lt_of_le hr h.len), (h.partOf hr).2 hp', by rw [h.corr hd _ r (Nat.lt_succ_self r) hr]; exact hc⟩

end

/-- Every step of the represented operations extends the places (S1 §60–§75). -/
theorem succ_extends {Θ : Contracts} {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') :
    Extends st.S.P st'.S.P := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have same : st'.S.P = st.S.P → Extends st.S.P st'.S.P := fun e => by rw [e]; exact .refl _
  have shape : ∀ {s : S3} {ls : LocalShape} {hd : Holder}, ShapeOK s.P.length ls.toShape → Extends s.P (shapeP s.P hd ls.toShape) := by
    intro s ls hd hls
    refine ⟨by simp [shapeP], fun q hq => by simp only [parentOf, shapeP, List.getElem?_append_left hq], fun q r hq hp => ?_⟩
    unfold parentOf shapeP at hp
    rw [List.getElem?_append_right hq] at hp
    cases hi : (List.range ls.toShape.length)[q - s.P.length]? with
    | none => rw [List.getElem?_map, hi] at hp; cases hp
    | some i =>
      rw [List.getElem?_map, hi] at hp
      have hi' := List.getElem?_eq_some_iff.1 hi
      have : q - s.P.length = i := by simpa using hi'.2
      have hlt : i < ls.toShape.length := by simpa [this] using hi'.1
      have := (hls i (List.mem_range.2 hlt)).1
      have hp : (ls.toShape[i]?).bind (·.1) = some r := hp
      rw [hp] at this; exact this.1
  cases d with
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | release => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
  | install => exact same (by rw [hS]; show (storeEff _ _ _).P = _; unfold storeEff; split <;> rfl)
  | transfer a src a' dst =>
    rw [hS]
    have := grow_transfer (st.S.view c) src dst
    have hl : (transferEffC st.S c src dst).P.length = st.S.P.length := transfer_len (st.S.view c) src dst
    refine ⟨this.len, this.parent, fun q r hq hp => ?_⟩
    have : q < (transferEffC st.S c src dst).P.length := by
      have hp : ((transferEffC st.S c src dst).P[q]?).bind (·.parent) = some r := hp
      cases hq' : (transferEffC st.S c src dst).P[q]? with
      | none => rw [hq'] at hp; cases hp
      | some => exact lt_of_getElem? hq'
    omega
  | alloc pr ow s => rw [hS]; exact shape (s := st.S.view c) (hd := .place ow) hpre.shapeOK
  | bootEnter ps ls => rw [hS]; exact shape (s := st.S.view c) (hd := .frame st.S.nF) hpre.localsOK
  | enter ps s => rw [hS]; exact shape (s := st.S.view c) (hd := .frame st.S.nF) hpre.localsOK
  | launch ps s vs =>
    have h := shape (s := st.S.view c) (hd := .frame st.S.nF) hpre.shaped
    obtain ⟨h₁, h₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
    rw [hS]
    exact ⟨by rw [show (effS st.S c (.launch ps s vs : Demand Θ) o).P.length = _ from h₁]; exact h.len, fun q hq => (congrFun h₂ q).trans (h.parent q hq), fun q r hq hp => h.fresh q r hq ((congrFun h₂ q).symm.trans hp)⟩
  | mutex op =>
    cases op with
    | acquire => exact same (by rw [hS]; simp only [effS]; split <;> rfl)
    | unlock m g => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
    | _ => exact same (by rw [hS]; rfl)
  | _ => exact same (by rw [hS]; rfl)

/-! ## A static shape placed in a state -/

/-- The shape `s` is placed at `b`, and no other place is a part of it (S1 §71, §72). -/
structure Grafted (P : List Place) (b : Nat) (s : UnitShape) : Prop where
  fits : b + s.length ≤ P.length
  parent : ∀ i < s.length, parentOf P (b + i) = (s.up i).map (b + ·)
  only : ∀ q r, parentOf P q = some r → b ≤ r → r < b + s.length → b ≤ q ∧ q < b + s.length

section
variable {P P' : List Place} {b b' : Nat} {s : UnitShape}

theorem UnitShape.OneRoot.up_lt (h : s.OneRoot) {i j : Nat} (hi : i < s.length) (hj : s.up i = some j) : j < i := by
  have := h.2 i (List.mem_range.2 hi)
  rw [show (s[i]?).bind (·.1) = some j from hj] at this; exact this

theorem UnitShape.OneRoot.up_some (h : s.OneRoot) {i : Nat} (hi : i < s.length) (h0 : i ≠ 0) : ∃ j, s.up i = some j := by
  cases hj : s.up i with
  | some j => exact ⟨j, rfl⟩
  | none =>
    have := h.2 i (List.mem_range.2 hi)
    rw [show (s[i]?).bind (·.1) = none from hj] at this; exact absurd this h0

/-- Growing keeps a grafted shape. -/
theorem Grafted.extends (h : Grafted P b s) (he : Extends P P') : Grafted P' b s :=
  ⟨Nat.le_trans h.fits he.len, fun i hi => by
    have := h.fits
    rw [he.parent _ (by omega)]; exact h.parent i hi, fun q r hp hr hr' => by
    have := h.fits
    rcases Nat.lt_or_ge q P.length with hq | hq
    · rw [he.parent q hq] at hp; exact h.only q r hp hr hr'
    · have := he.fresh q r hq hp; omega⟩

/-- The children of an element of a grafted shape are read on the shape. -/
theorem Grafted.kids (h : Grafted P b s) {j : Nat} (hj : j < s.length) :
    kids P (b + j) = ((List.range s.length).filter fun i => decide (s.up i = some j)).map (b + ·) := by
  obtain ⟨d, hd⟩ : ∃ d, P.length = b + (s.length + d) := ⟨P.length - (b + s.length), by have := h.fits; omega⟩
  have out : ∀ q, parentOf P q = some (b + j) → b ≤ q ∧ q < b + s.length := fun q hq => h.only q _ hq (Nat.le_add_right ..) (by omega)
  unfold Access.kids
  rw [hd, List.range_add, List.range_add, List.map_append, List.filter_append, List.filter_append]
  have h₁ : (List.range b).filter (fun r => decide (parentOf P r = some (b + j))) = [] :=
    List.filter_eq_nil_iff.2 fun q hq hp => by
      have := (out q (by simpa using hp)).1; have := List.mem_range.1 hq; omega
  have h₂ : (((List.range d).map (s.length + ·)).map (b + ·)).filter (fun r => decide (parentOf P r = some (b + j))) = [] :=
    List.filter_eq_nil_iff.2 fun q hq hp => by
      have := (out q (by simpa using hp)).2
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨q'', -, rfl⟩ := List.mem_map.1 hq'
      omega
  rw [h₁, h₂, List.append_nil, List.nil_append, List.filter_map]
  congr 1
  refine List.filter_congr fun i hi => ?_
  simp only [Function.comp_apply]
  rw [h.parent i (List.mem_range.1 hi)]
  cases s.up i <;> simp

/-- Every element of a grafted shape is a part of its root, and no other place is. -/
theorem Grafted.part (h : Grafted P b s) (hs : s.OneRoot) {q : Nat} :
    partOf P q b ↔ b ≤ q ∧ q < b + s.length := by
  constructor
  · have key : ∀ n q, q < n → partOf P q b → b ≤ q ∧ q < b + s.length := by
      intro n
      induction n with
      | zero => exact fun q hq => absurd hq (Nat.not_lt_zero _)
      | succ n ih =>
        rintro q hq ⟨hl, rfl | hp⟩
        · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (List.length_pos_iff.2 hs.1)⟩
        · obtain ⟨o, ho, hlt, hp⟩ := mem_chain hp
          obtain ⟨h₁, h₂⟩ := ih o (by omega) ⟨Nat.lt_trans hlt hl, hp.imp Eq.symm id⟩
          exact h.only q o ho h₁ h₂
    exact key _ q (Nat.lt_succ_self q)
  · rintro ⟨h₁, h₂⟩
    obtain ⟨i, rfl⟩ : ∃ i, q = b + i := ⟨q - b, by omega⟩
    have key : ∀ n i, i < n → i < s.length → partOf P (b + i) b := by
      intro n
      induction n with
      | zero => exact fun i hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        intro i hi hil
        have hl : b + i < P.length := by have := h.fits; omega
        by_cases h0 : i = 0
        · subst h0; exact ⟨hl, .inl rfl⟩
        · obtain ⟨j, hj⟩ := hs.up_some hil h0
          have hji := hs.up_lt hil hj
          have hp : parentOf P (b + i) = some (b + j) := by rw [h.parent i hil, hj]; rfl
          refine ⟨hl, .inr ?_⟩
          rw [chain_cons hp (by omega)]
          rcases (ih j (by omega) (by omega)).2 with e | hm
          · rw [e]; exact .head _
          · exact .tail _ hm
    exact key _ i (Nat.lt_succ_self i) (by omega)

/-- **A source has the shape of a parameter wherever this shape is placed** (S1 §63.2; B4.5.2): if it corresponds to the shape `s` at a base, in a
state that extends that of the source, it corresponds to it at any other base, in any other such state, element by element. -/
theorem graft_moves {Q : List Place} {src : Nat} (hs : s.OneRoot) (h : Grafted P b s) (h' : Grafted P' b' s) (hd : ∀ q r, parentOf P q = some r → r < q)
    (hQ : Extends Q P) (hQ' : Extends Q P') (hsrc : src < Q.length) :
    (∀ r < Q.length, corr P' src b' r = (corr P src b r).map fun x => b' + (x - b)) ∧ (SameShape P src b → SameShape P' src b') := by
  have hpos : 0 < s.length := List.length_pos_iff.2 hs.1
  have hb : b < P.length := by have := h.fits; omega
  have hb' : b' < P'.length := by have := h'.fits; omega
  -- the correspondents are elements of the shape
  have inside : ∀ {r x}, corr P src b r = some x → ∃ i, i < s.length ∧ x = b + i := fun {r x} hc => by
    have : ∀ n r x, r < n → corr P src b r = some x → b ≤ x ∧ x < b + s.length := by
      intro n
      induction n with
      | zero => exact fun r _ hr => absurd hr (Nat.not_lt_zero _)
      | succ n ih =>
        intro r x hr hc
        rcases corr_cases hc with ⟨-, rfl⟩ | ⟨-, p, x', hp, hlt, hc', hx, -⟩
        · omega
        · obtain ⟨h₁, h₂⟩ := ih p x' (by omega) hc'
          exact h.only x x' (mem_kids.1 hx).2 h₁ h₂
    obtain ⟨h₁, h₂⟩ := this _ r x (Nat.lt_succ_self r) hc
    exact ⟨x - b, by omega, by omega⟩
  have kid : ∀ {j}, j < s.length → kids P' (b' + j) = (kids P (b + j)).map fun x => b' + (x - b) := fun hj => by
    rw [h.kids hj, h'.kids hj, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]; omega
  have hcorr : ∀ n r, r < n → r < Q.length → corr P' src b' r = (corr P src b r).map fun x => b' + (x - b) := by
    intro n
    induction n with
    | zero => exact fun r hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      intro r hr hrQ
      by_cases e : r = src
      · subst e; rw [corr_src, corr_src]; simp
      · have hpp : parentOf P' r = parentOf P r := (hQ'.parent r hrQ).trans (hQ.parent r hrQ).symm
        cases hp : parentOf P r with
        | none => rw [corr_out e (by rw [hpp, hp]; nofun), corr_out e (by rw [hp]; nofun)]; rfl
        | some p =>
          have hlt := hd r p hp
          have hpQ := Nat.lt_trans hlt hrQ
          rw [corr_step e (hpp.trans hp) hlt, corr_step e hp hlt, ih p (by omega) hpQ, hQ'.kids hpQ, hQ.kids hpQ]
          cases hc : corr P src b p with
          | none => rfl
          | some x =>
            obtain ⟨i, hi, rfl⟩ := inside hc
            simp only [Option.map_some, Option.bind_some, Nat.add_sub_cancel_left]
            rw [kid hi, List.getElem?_map]
  refine ⟨fun r hr => hcorr _ r (Nat.lt_succ_self r) hr, fun ⟨h₁, h₂⟩ => ⟨fun r _ hp => ?_, fun z hz hp => ?_⟩⟩
  · have hr := hQ'.old hsrc _ r (Nat.lt_succ_self r) hp
    have := h₁ r (List.mem_range.2 (Nat.lt_of_lt_of_le hr hQ.len)) ((hQ.partOf hr).2 ((hQ'.partOf hr).1 hp))
    rw [hcorr _ r (Nat.lt_succ_self r) hr]
    cases hc : corr P src b r with
    | none => rw [hc] at this; exact this
    | some x =>
      rw [hc] at this
      obtain ⟨i, hi, rfl⟩ := inside hc
      simp only [Option.map_some, OptP, Nat.add_sub_cancel_left] at this ⊢
      rw [kid hi, List.length_map, this, hQ.kids hr, hQ'.kids hr]
  · obtain ⟨h₃, h₄⟩ := (h'.part hs).1 hp
    obtain ⟨i, rfl⟩ : ∃ i, z = b' + i := ⟨z - b', by omega⟩
    have hi : i < s.length := by omega
    obtain ⟨r, -, hpr, hc⟩ := h₂ (b + i) (List.mem_range.2 (by have := h.fits; omega)) ((h.part hs).2 ⟨Nat.le_add_right .., by omega⟩)
    have hr := hQ.old hsrc _ r (Nat.lt_succ_self r) hpr
    refine ⟨r, List.mem_range.2 (Nat.lt_of_lt_of_le hr hQ'.len), (hQ'.partOf hr).2 ((hQ.partOf hr).1 hpr), ?_⟩
    rw [hcorr _ r (Nat.lt_succ_self r) hr, hc]; simp

end

/-! ## The frame of a function (B4.5.1) -/

section
variable {Θ : Contracts} {X : Type}

private theorem joined_get : ∀ {l : List UnitShape} {m k i : Nat} {s : UnitShape}, l[k]? = some s → i < s.length →
    (Func.joined m l)[((l.take k).map List.length).sum + i]? = (s[i]?).map fun e => (e.1.map (m + ((l.take k).map List.length).sum + ·), e.2)
  | [], _, _, _, _, h, _ => by cases h
  | t :: l, m, 0, i, s, h, hi => by
    cases h
    unfold Func.joined
    rw [List.getElem?_append_left (by simpa using hi)]; simp
  | t :: l, m, k + 1, i, s, h, hi => by
    have ih := joined_get (m := m + t.length) (l := l) (k := k) (i := i) h hi
    unfold Func.joined
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp; omega), List.length_map,
      show t.length + ((l.take k).map List.length).sum + i - t.length = ((l.take k).map List.length).sum + i by omega, ih]
    cases s[i]? <;> simp [Nat.add_assoc]

private theorem joined_split : ∀ {l : List UnitShape} {q : Nat}, q < (l.map List.length).sum →
    ∃ k s i, l[k]? = some s ∧ i < s.length ∧ q = ((l.take k).map List.length).sum + i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | s :: l, q, h => by
    rcases Nat.lt_or_ge q s.length with hq | hq
    · exact ⟨0, s, q, rfl, hq, by simp⟩
    · obtain ⟨k, t, i, h₁, h₂, h₃⟩ := joined_split (l := l) (q := q - s.length) (by simp only [List.map_cons, List.sum_cons] at h; omega)
      exact ⟨k + 1, t, i, h₁, h₂, by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩

private theorem sums_apart : ∀ {l : List UnitShape} {k k' : Nat} {s : UnitShape}, l[k]? = some s → k < k' →
    ((l.take k).map List.length).sum + s.length ≤ ((l.take k').map List.length).sum
  | [], _, _, _, h, _ => by cases h
  | t :: l, 0, k' + 1, s, h, _ => by cases h; simp
  | t :: l, k + 1, k' + 1, s, h, hk => by
    have := sums_apart (l := l) (k := k) (k' := k') h (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
  | _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)

/-- **Each place of the schema of a function is a grafted shape of each of its frames** (B4.5.1): the local of a parameter has the public shape
of this parameter, and no part of another place. -/
theorem Func.grafted {F : Func Θ X} (hF : F.Formed) {S : SC} (hd : ∀ q r, parentOf S.P q = some r → r < q) {c : Nat} {ps : List Nat} {k : Nat} {s : UnitShape} (hk : F.parts[k]? = some s) :
    Grafted (enterEffC S c ps (F.frame.at S.P.length)).P (S.P.length + F.place k) s := by
  have hls := hF.frame_shape S.P.length
  have hlen : (enterEffC S c ps (F.frame.at S.P.length)).P.length = S.P.length + F.frame.length := by
    show (enterP (S.view c) _).length = _
    rw [enterP_len]; simp [UnitShape.at, SC.view, SC.flat]
  have hfl : F.frame.length = (F.parts.map List.length).sum := joined_length
  have hup : ∀ {k s i}, F.parts[k]? = some s → i < s.length →
      parentOf (enterEffC S c ps (F.frame.at S.P.length)).P (S.P.length + (F.place k + i)) = (s.up i).map (S.P.length + F.place k + ·) := by
    intro k s i hk hi
    have hk' := (List.getElem?_eq_some_iff.1 hk)
    have hlt : F.place k + i < (F.frame.at S.P.length).length := by
      have := sums_apart hk (Nat.lt_add_one k)
      have h₂ : ((F.parts.take (k + 1)).map List.length).sum ≤ (F.parts.map List.length).sum := by
        have : F.parts = F.parts.take (k + 1) ++ F.parts.drop (k + 1) := (List.take_append_drop ..).symm
        calc _ ≤ ((F.parts.take (k + 1)).map List.length).sum + ((F.parts.drop (k + 1)).map List.length).sum := Nat.le_add_right ..
          _ = _ := by rw [← List.sum_append, ← List.map_append, ← this]
      rw [show (F.frame.at S.P.length).length = F.frame.length by simp [UnitShape.at], hfl]
      unfold Func.place; omega
    show parentOf (enterP (S.view c) _) ((S.view c).P.length + (F.place k + i)) = _
    rw [enter_parentOf_new hlt]
    simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map]
    unfold Func.frame Func.place
    rw [joined_get hk hi]
    unfold UnitShape.up
    cases s[i]? with
    | none => rfl
    | some e => cases h : e.1 <;> simp [h, Nat.add_assoc]
  refine ⟨?_, fun i hi => ?_, fun q r hp h₁ h₂ => ?_⟩
  · rw [hlen, hfl]
    have := sums_apart hk (Nat.lt_add_one k)
    have h₂ : ((F.parts.take (k + 1)).map List.length).sum ≤ (F.parts.map List.length).sum := by
      have : F.parts = F.parts.take (k + 1) ++ F.parts.drop (k + 1) := (List.take_append_drop ..).symm
      calc _ ≤ ((F.parts.take (k + 1)).map List.length).sum + ((F.parts.drop (k + 1)).map List.length).sum := Nat.le_add_right ..
        _ = _ := by rw [← List.sum_append, ← List.map_append, ← this]
    unfold Func.place; omega
  · rw [Nat.add_assoc, hup hk hi]
  · have hq : q < (enterEffC S c ps (F.frame.at S.P.length)).P.length := by
      unfold parentOf at hp; cases hq' : (enterEffC S c ps (F.frame.at S.P.length)).P[q]? with
      | none => rw [hq'] at hp; cases hp
      | some => exact lt_of_getElem? hq'
    rw [hlen] at hq
    rcases Nat.lt_or_ge q S.P.length with hqo | hqn
    · have : parentOf (enterEffC S c ps (F.frame.at S.P.length)).P q = parentOf S.P q := enter_parentOf_lt (s := S.view c) hqo
      rw [this] at hp
      have := hd q r hp
      omega
    · obtain ⟨k', s', i, hk', hi, hqe⟩ := joined_split (l := F.parts) (q := q - S.P.length) (by rw [← hfl]; omega)
      have hqe : q = S.P.length + (F.place k' + i) := by unfold Func.place; omega
      rw [hqe, hup hk' hi] at hp
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
      have hji := (hF.2.2.2.1 s' (List.mem_of_getElem? hk')).up_lt hi hj
      have : k' = k := by
        rcases Nat.lt_trichotomy k' k with h | h | h
        · have := sums_apart hk' h; unfold Func.place at *; omega
        · exact h
        · have := sums_apart hk h; unfold Func.place at *; omega
      subst this
      rw [hk] at hk'; cases hk'
      constructor <;> omega

private theorem joined_roots : ∀ (l : List UnitShape) (m : Nat), (∀ s ∈ l, s.OneRoot) →
    ((List.range (Func.joined m l).length).filter fun i => (((Func.joined m l)[i]?).bind (·.1)).isNone) =
      (List.range l.length).map fun k => ((l.take k).map List.length).sum
  | [], _, _ => rfl
  | s :: l, m, h => by
    have ih := joined_roots l (m + s.length) fun s hs => h s (.tail _ hs)
    have hs := h s (.head _)
    have hpos : 0 < s.length := List.length_pos_iff.2 hs.1
    have hlen : (Func.joined m (s :: l)).length = s.length + (Func.joined (m + s.length) l).length := by simp [Func.joined]
    rw [hlen, List.range_add, List.filter_append, List.filter_map]
    have h₁ : (List.range s.length).filter (fun i => (((Func.joined m (s :: l))[i]?).bind (·.1)).isNone) = [0] := by
      have : (List.range s.length).filter (fun i => (((Func.joined m (s :: l))[i]?).bind (·.1)).isNone) = (List.range s.length).filter fun i => decide (i = 0) :=
        List.filter_congr fun i hi => by
          have hi := List.mem_range.1 hi
          unfold Func.joined
          rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map]
          have := hs.2 i (List.mem_range.2 hi)
          cases he : s[i]? with
          | none => rw [List.getElem?_eq_getElem hi] at he; cases he
          | some e =>
            rw [he] at this
            cases h' : e.1 with
            | none => have : i = 0 := by simpa [OptP, h'] using this
                      simp [h', this]
            | some r => have : r < i := by simpa [OptP, h'] using this
                        have : i ≠ 0 := by omega
                        simp [h', this]
      rw [this]
      obtain ⟨d, hd⟩ : ∃ d, s.length = d + 1 := ⟨s.length - 1, by omega⟩
      rw [hd, List.range_succ_eq_map]
      simp [List.filter_map, Function.comp_def]
    have h₂ : (List.range (Func.joined (m + s.length) l).length).filter ((fun i => (((Func.joined m (s :: l))[i]?).bind (·.1)).isNone) ∘ (s.length + ·)) =
        (List.range (Func.joined (m + s.length) l).length).filter fun i => (((Func.joined (m + s.length) l)[i]?).bind (·.1)).isNone :=
      List.filter_congr fun i _ => by
        have e : Func.joined m (s :: l) = s.map (fun e => (e.1.map (m + ·), e.2)) ++ Func.joined (m + s.length) l := rfl
        simp only [Function.comp_apply]
        rw [e, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
    rw [h₁, h₂, ih, List.length_cons, List.range_succ_eq_map]
    simp [Function.comp_def]

/-- The `k`-th root element of the frame is the first one of its `k`-th place (B4.5.1; S1 §72). -/
theorem Func.frame_roots {F : Func Θ X} (hF : F.Formed) (n : Nat) {k : Nat} (hkl : k < F.parts.length) : (rootIdx (F.frame.at n).toShape)[k]? = some (F.place k) := by
  have e : rootIdx (F.frame.at n).toShape = (List.range F.parts.length).map F.place := by
    unfold Func.place
    rw [← joined_roots F.parts 0 hF.2.2.2.1]
    unfold rootIdx
    rw [show (F.frame.at n).toShape.length = (Func.joined 0 F.parts).length by simp [LocalShape.toShape, UnitShape.at, Func.frame]]
    refine List.filter_congr fun i _ => ?_
    simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map, Func.frame]
    cases (Func.joined 0 F.parts)[i]? <;> simp
  rw [e, List.getElem?_map, List.getElem?_range hkl]; rfl

/-- **The frame of an activation** (B4.5.1): the `k`-th place of the schema is a root place of the new frame, with the `k`-th new root authority on all of
its leaves, which are `Uninit`; it is a plain place, and no authority derives from its root authority. -/
theorem frame_placed {F : Func Θ X} (hF : F.Formed) {S : SC} (hk : KInvCA S) {c : Nat} {ps : List Nat} (h : EnterPreC S c ps (F.frame.at S.P.length))
    {k : Nat} (hkl : k < F.parts.length) :
    Local (enterEffC S c ps (F.frame.at S.P.length)) S.nF (S.A.length + k) (S.P.length + F.place k) ∧
      ∀ l ∈ region (enterEffC S c ps (F.frame.at S.P.length)) (S.P.length + F.place k), S.P.length ≤ l ∧
        (enterEffC S c ps (F.frame.at S.P.length)).I l = .uninit := by
  obtain ⟨s, hs⟩ : ∃ s, F.parts[k]? = some s := ⟨_, List.getElem?_eq_getElem hkl⟩
  have hso := hF.2.2.2.1 s (List.mem_of_getElem? hs)
  have hpos : 0 < s.length := List.length_pos_iff.2 hso.1
  have hg := Func.grafted (c := c) (ps := ps) hF (parents_before hk.1.1.2) hs
  have hw' : WF3 (enterEffC S c ps (F.frame.at S.P.length)).flat := by
    have := opStepC_preservesC (k := ⟨fun _ _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ _ => False, fun _ _ _ => False⟩)
      (fun _ _ h => h.elim) hk (op := .enter ps (F.frame.at S.P.length)) (c := c) nofun (.ok h)
    exact this.1.1.2
  have hlen : (F.frame.at S.P.length).length = F.frame.length := by simp [UnitShape.at]
  have hroots := Func.frame_roots hF S.P.length hkl
  have hA : (enterEffC S c ps (F.frame.at S.P.length)).A[S.A.length + k]? =
      some ⟨.modify, none, footprint (enterP (S.view c) (F.frame.at S.P.length)) (S.P.length + F.place k), .frame S.nF, true⟩ := by
    have hlt : S.A.length + k < (enterEffC S c ps (F.frame.at S.P.length)).A.length := by
      have := (enterEffC_effect h).auths
      rw [this, Func.roots hF]; omega
    obtain ⟨z, hz⟩ : ∃ z, (enterEffC S c ps (F.frame.at S.P.length)).A[S.A.length + k]? = some z := ⟨_, List.getElem?_eq_getElem hlt⟩
    rcases enter_get (s := S.view c) hz with ⟨hlt, -⟩ | ⟨-, i, hi, rfl⟩
    · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_right ..))
    · have hi : (rootIdx (F.frame.at S.P.length).toShape)[k]? = some i := by
        have : S.A.length + k - (S.view c).A.length = k := Nat.add_sub_cancel_left ..
        rwa [this] at hi
      rw [hroots] at hi; cases hi; exact hz
  have hpl : ∃ pl, (enterEffC S c ps (F.frame.at S.P.length)).P[S.P.length + F.place k]? = some pl ∧ pl.owner = .frame S.nF := by
    have hlt : F.place k < (F.frame.at S.P.length).length := by rw [hlen]; exact Func.place_lt hF hkl
    exact ⟨_, enterP_new (s := S.view c) hlt, rfl⟩
  obtain ⟨pl, hpl, hpo⟩ := hpl
  have hparent : parentOf (enterEffC S c ps (F.frame.at S.P.length)).P (S.P.length + F.place k) = none := by
    have := hg.parent 0 hpos
    rw [Nat.add_zero] at this; rw [this]
    cases h0 : s.up 0 with
    | none => rfl
    | some j => exact absurd (hso.up_lt hpos h0) (Nat.not_lt_zero _)
  refine ⟨⟨⟨pl, hpl, ?_, hpo⟩, ?_, ⟨_, hA, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩, fun j z hz ho => ?_⟩, fun l hl => ?_⟩
  · unfold parentOf at hparent; rw [hpl] at hparent; exact hparent
  · exact ite_eq_left (Nat.le_add_right ..)
  · have h₁ := hw'.origins j z _ hz ho
    rcases enter_get (s := S.view c) hz with ⟨hj, -⟩ | ⟨-, i, -, rfl⟩
    · have hj : j < S.A.length := hj
      omega
    · cases ho
  · have := ((hg.part hso).1 (mem_footprint.1 hl).2.2).1
    have hge : S.P.length ≤ l := by omega
    exact ⟨hge, ite_eq_left hge⟩

end

end Ern.ControlFlow
