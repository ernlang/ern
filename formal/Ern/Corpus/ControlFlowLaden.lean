import Ern.Corpus.ControlFlowAside
import Ern.ControlFlow.Ferried

/-!
# Control flow corpus: what a creation changes, with or without scalars that it carries (test module)

* `spawn_facts`: what a C4 changes, for the creator and for the others;
* `Loose`: a leaf that moves alone: nothing is held by it, owned by it nor anchored at it;
* `loads_facts`: a C5 that carries such leaves differs from the C4 with the same yields by the initialization and the contents of the sources and of the destinations only (B7.5; S1 §63; S2 C5);
* `Fit.painted`, `Here.painted`: a pattern goes through such a change, with the initialization of its places.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {st st' : Shared} {c : Nat} {ps : List Nat} {sh : UnitShape} {o : Obs} {w : Edge × Option LVal}

/-- What a C4 without transfer changes (S2 C4). -/
structure Spawned (S S' : SC) (c : Nat) (ps : List Nat) (sh : UnitShape) : Prop where
  old : ∀ b < S.A.length, S'.A[b]? = (S.A[b]?).map fun y => if b ∈ ps then { y with holder := .frame S.nF } else y
  new : ∀ (b : Nat) (y : Authority), S.A.length ≤ b → S'.A[b]? = some y → y.origin = none ∧ y.holder = .frame S.nF
  auths : S.A.length ≤ S'.A.length
  places : S'.P = grafts S.P (.frame S.nF) sh
  init : ∀ l, S'.I l = if S.P.length ≤ l then .uninit else S.I l
  deps : ∀ l, S'.D l = if S.P.length ≤ l then [] else S.D l
  dead : ∀ l, S'.dead l = if S.P.length ≤ l then false else S.dead l
  pins : S'.pins = S.pins
  len : S'.C.length = S.C.length + 1
  stk : ∀ b, S'.stk b = if b < S.C.length then S.stk b else if b = S.C.length then [S.nF] else []
  life : ∀ b, lifeOf S b ≠ none → lifeOf S' b = lifeOf S b
  fresh : lifeOf S' S.C.length = some .live
  frames : ∀ f, f ∈ S'.frames ↔ f = S.nF ∨ f ∈ S.frames
  creator : c < S.C.length

/-- The records of the authorities after a C4 (S2 C4): the yielded ones change holder, and the roots of the new frame are there. -/
theorem spawn_rows {S : SC} : (spawnEff S c ps (sh.at S.P.length)).A = mapI (fun j y => if j ∈ ps then { y with holder := .frame S.nF } else y) 0 S.A ++ (tops sh).map fun i => ⟨.modify, none, footprint (grafts S.P (.frame S.nF) sh) (S.P.length + i), .frame S.nF, true⟩ := by
  obtain ⟨-, h₂, h₃, -⟩ := enter_grafts S c ps sh
  rw [h₂] at h₃
  exact Eq.trans h₃ (congrArg (· ++ _) (List.append_nil _))

theorem spawned_eff {S : SC} (hF : FramesC S) (hc : S.stk c ≠ []) : Spawned S (spawnEff S c ps (sh.at S.P.length)) c ps sh := by
  obtain ⟨h₁, h₂, -, h₄, h₅, h₆⟩ := enter_grafts S c ps sh
  have hA := spawn_rows (S := S) (c := c) (ps := ps) (sh := sh)
  have hlt : c < S.C.length := Nat.lt_of_not_le fun h => hc (by unfold SC.stk; rw [List.getElem?_eq_none h])
  have hC : (spawnEff S c ps (sh.at S.P.length)).C = S.C ++ [⟨[S.nF], .live, (S.stk c).head?⟩] := rfl
  refine ⟨fun b hb => ?_, fun b y hb hy => ?_, ?_, ?_, fun l => ?_, fun l => ?_, fun l => ?_, rfl, by rw [hC]; simp, fun b => PreservationAux.spawn_stk b, fun b hb => ?_, ?_, fun f => (PreservationAux.spawn_push hF hc).mem f, hlt⟩
  · rw [hA, List.getElem?_append_left (by rw [length_mapI]; exact hb), getElem?_mapI]; simp
  · rw [hA, List.getElem?_append_right (by rw [length_mapI]; exact hb), List.getElem?_map] at hy
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨rfl, rfl⟩
  · rw [hA]; simp [length_mapI]
  · exact h₁.trans (by rw [h₂])
  · refine (h₄ l).trans ?_
    rw [h₂]; split
    · rfl
    · exact ite_eq_right ‹_›
  · refine (h₅ l).trans ?_
    rw [h₂]; split
    · rfl
    · exact ite_eq_right ‹_›
  · refine (h₆ l).trans ?_
    rw [h₂]; split
    · rfl
    · exact ite_eq_right ‹_›
  · have hbl := lifeOf_ne_none.1 hb
    unfold lifeOf; rw [hC, List.getElem?_append_left hbl]
  · unfold lifeOf; rw [hC, List.getElem?_append_right (Nat.le_refl _)]; simp

theorem spawn_facts (hk : KInvCA st.S) (hc : st.S.stk c ≠ []) (hs : Succ c (.launch ps sh [] : Demand Θf) st o w st') :
    Spawned st.S st'.S c ps sh ∧ st'.V = st.V ∧ st'.L = st.L ∧ w = (.normal, some (.data [st.S.C.length])) := by
  have hS : st'.S = spawnEff st.S c ps (sh.at st.S.P.length) := (kout_ok hs.1 hs.2.2.1).2.2.2
  exact ⟨by rw [hS]; exact spawned_eff hk.1.1.1 hc, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

end

/-- The leaf `x` moves alone: no place is owned by it, usable or not, it holds no active authority, and it has no anchor. -/
structure Loose (S : SC) (x : Nat) : Prop where
  leaf : isLeaf S.P x ∧ x < S.P.length
  owns : ∀ (q : Nat) (pl : Place), S.P[q]? = some pl → pl.owner ≠ .place x
  holds : ∀ (j : Nat) (y : Authority), S.A[j]? = some y → y.active = true → y.holder ≠ .place x
  deps : S.D x = []

/-- The record of an authority after the move of the leaf `x` to `y`. -/
def rehold (x y : Nat) (z : Authority) : Authority := if z.holder = .place x then { z with holder := .place y } else z

section
variable {T : SC} {c x y : Nat} {V : Content}

theorem heldIn_loose (h : isLeaf T.P x ∧ x < T.P.length) (hd : Holder) : heldIn T.P x hd ↔ hd = .place x := by
  cases hd with
  | frame => exact ⟨False.elim, nofun⟩
  | place r => exact ⟨fun hp => congrArg _ (partOf_leaf h.1 hp), fun e => by cases e; exact ⟨h.2, .inl rfl⟩⟩

/-- **The transfer of a leaf that moves alone** (S1 §63) changes its initialization and that of its destination, and the holder of what has ended there. -/
theorem loose_phase (hx : Loose T x) (hy : isLeaf T.P y ∧ y < T.P.length) (hne : x ≠ y) : transferEffC T c x y = { T with I := fun l => if l = y then .init else if l = x then .moved else T.I l, A := T.A.map (rehold x y) } ∧
    moveContents T x y V = fun l => if l = y then V x else if l = x then none else V l := by
  have fx : ∀ l, l ∈ footprint T.P x ↔ l = x := fun l => by rw [footprint_leaf hx.leaf.1 hx.leaf.2]; exact List.mem_singleton
  have fy : ∀ l, l ∈ footprint T.P y ↔ l = y := fun l => by rw [footprint_leaf hy.1 hy.2]; exact List.mem_singleton
  constructor
  · have hP : (transferEff (T.view c) x y).P = T.P := (List.map_congr_left fun pl hpl => by
      obtain ⟨q, hq⟩ := List.getElem?_of_mem hpl
      exact ite_eq_right fun h => hx.owns q pl hq ((heldIn_loose hx.leaf _).1 h)).trans (List.map_id' _)
    have hA : (transferEff (T.view c) x y).A = T.A.map (rehold x y) := List.map_congr_left fun z _ => by
      show (if heldIn T.P x z.holder then ({ z with holder := mvTo T.P x y z.holder } : Authority) else z) = _
      unfold rehold
      by_cases h : z.holder = .place x
      · rw [ite_eq_left ((heldIn_loose hx.leaf _).2 h), ite_eq_left h]
        rw [h]; show ({ z with holder := .place ((corr T.P x y x).getD y) } : Authority) = _
        rw [corr_src]; rfl
      · rw [ite_eq_right fun h' => h ((heldIn_loose hx.leaf _).1 h'), ite_eq_right h]
    have hD : (transferEff (T.view c) x y).D = T.D := funext fun q => by
      have hm : movedTo (T.view c) x y q = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
        obtain ⟨r, hr, -, ha⟩ := PreservationAux.mem_movedTo'.1 ha
        cases partOf_leaf hx.leaf.1 hr
        rw [show (T.view c).D x = [] from hx.deps] at ha; cases ha
      show (if partOf T.P q x then [] else T.D q ++ movedTo (T.view c) x y q) = _
      rw [hm, List.append_nil]
      split
      · rename_i h; rw [partOf_leaf hx.leaf.1 h, hx.deps]
      · rfl
    have hI : (transferEff (T.view c) x y).I = fun l => if l = y then .init else if l = x then .moved else T.I l := funext fun l => by
      show (if l ∈ footprint T.P y then _ else if l ∈ footprint T.P x then _ else _) = _
      simp only [fx, fy]; rfl
    show T.set (transferEff (T.view c) x y) = _
    unfold SC.set
    rw [hP, hA, hD, hI]; rfl
  · funext l
    unfold moveContents
    cases hs : sourceOf T x y l with
    | some l₀ =>
      obtain ⟨h₁, h₂⟩ := sourceOf_some hs
      cases (fx l₀).1 h₁
      rw [corr_src] at h₂
      dsimp only
      rw [ite_eq_left (Option.some.inj h₂).symm]
    | none =>
      dsimp only
      have hl : l ≠ y := fun e => by
        subst e
        have := List.find?_eq_none.1 (show (region T x).find? _ = none from hs) x ((fx x).2 rfl)
        rw [corr_src] at this; simp at this
      rw [ite_eq_right hl]
      show (if l ∈ footprint T.P x then none else V l) = _
      by_cases e : l = x
      · rw [ite_eq_left e, ite_eq_left ((fx l).2 e)]
      · rw [ite_eq_right e, ite_eq_right fun h => e ((fx l).1 h)]

/-- What a list of such moves gives to the initialization and to the contents (S1 §63). -/
def loadI (vs : List (Nat × Nat)) (I : Nat → InitSt) : Nat → InitSt := fun l => if l ∈ vs.map (·.2) then .init else if l ∈ vs.map (·.1) then .moved else I l
def loadV (vs : List (Nat × Nat)) (V : Content) : Content := fun l => match vs.find? fun v => decide (v.2 = l) with
  | some v => V v.1
  | none => if l ∈ vs.map (·.1) then none else V l

/-- The records of the authorities after them: the active ones do not change, the other ones keep all but their holder. -/
def Reheld (A A' : List Authority) : Prop := A'.length = A.length ∧ ∀ (j : Nat) (z : Authority), A[j]? = some z → ∃ z', A'[j]? = some z' ∧ z'.active = z.active ∧ z'.mode = z.mode ∧ z'.origin = z.origin ∧ z'.footprint = z.footprint ∧ (z.active = true → z' = z)

theorem Reheld.refl (A : List Authority) : Reheld A A := ⟨rfl, fun _ z h => ⟨z, h, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩

theorem Reheld.trans {A B C : List Authority} (h : Reheld A B) (h' : Reheld B C) : Reheld A C := ⟨h'.1.trans h.1, fun j z hz => by
  obtain ⟨z₁, k₁, a₁, m₁, o₁, f₁, e₁⟩ := h.2 j z hz
  obtain ⟨z₂, k₂, a₂, m₂, o₂, f₂, e₂⟩ := h'.2 j z₁ k₁
  exact ⟨z₂, k₂, a₂.trans a₁, m₂.trans m₁, o₂.trans o₁, f₂.trans f₁, fun za => (e₂ (a₁.trans za)).trans (e₁ za)⟩⟩

theorem Reheld.back {A B : List Authority} (h : Reheld A B) {j : Nat} {z : Authority} (hz : B[j]? = some z) : ∃ z₀, A[j]? = some z₀ ∧ z.active = z₀.active ∧ z.origin = z₀.origin ∧ (z.active = true → z = z₀) := by
  have hl : j < A.length := by rw [← h.1]; exact lt_of_getElem? hz
  obtain ⟨z', k, a, -, o, -, e⟩ := h.2 j _ (List.getElem?_eq_getElem hl)
  cases hz.symm.trans k
  exact ⟨_, List.getElem?_eq_getElem hl, a, o, fun za => e (a.symm.trans za)⟩

/-- **The transfers of leaves that move alone** (B7.5, phase 2; S2 C5.2), one after the other. -/
theorem loose_phases : ∀ {vs : List (Nat × Nat)} {T : SC} {V : Content}, (∀ v ∈ vs, Loose T v.1 ∧ isLeaf T.P v.2 ∧ v.2 < T.P.length) → (vs.map (·.1) ++ vs.map (·.2)).Nodup → 
    ∃ A', Reheld T.A A' ∧ transfersEff c T vs = { T with I := loadI vs T.I, A := A' } ∧ carryContents c T vs V = loadV vs V
  | [], T, V, _, _ => ⟨T.A, .refl _, by show T = _; congr, by
      show V = _
      funext l; simp [loadV]⟩
  | v :: vs, T, V, h, hn => by
    obtain ⟨x, y⟩ := v
    obtain ⟨hx, hy⟩ := h (x, y) (.head _)
    have hn' : x ∉ vs.map (·.1) ∧ x ≠ y ∧ x ∉ vs.map (·.2) ∧ y ∉ vs.map (·.1) ∧ y ∉ vs.map (·.2) ∧ (vs.map (·.1) ++ vs.map (·.2)).Nodup := by
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hn
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hn
      rw [List.nodup_append] at h₄
      obtain ⟨k₁, k₂, k₃⟩ := h₄
      rw [List.nodup_cons] at k₂
      exact ⟨h₁, h₂, h₃, fun hm => k₃ _ hm _ (.head _) rfl, k₂.1, List.nodup_append.2 ⟨k₁, k₂.2, fun a ha b hb => k₃ a ha b (.tail _ hb)⟩⟩
    obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := hn'
    obtain ⟨e₁, e₂⟩ := loose_phase (c := c) (V := V) hx hy g₂
    have hr : Reheld T.A (T.A.map (rehold x y)) := ⟨List.length_map _, fun j z hz => by
      refine ⟨rehold x y z, by rw [List.getElem?_map, hz]; rfl, ?_⟩
      unfold rehold
      split
      · rename_i hh; exact ⟨rfl, rfl, rfl, rfl, fun za => absurd hh (hx.holds j z hz za)⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
    obtain ⟨A', k₁, k₂, k₃⟩ := loose_phases (vs := vs) (T := transferEffC T c x y) (V := moveContents T x y V) (fun v hv => by
      obtain ⟨hv₁, hv₂⟩ := h v (.tail _ hv)
      rw [e₁]
      exact ⟨⟨hv₁.leaf, hv₁.owns, fun j z hz za => by
        obtain ⟨z₀, k, ha, -, e⟩ := hr.back hz
        rw [e za]; exact hv₁.holds j z₀ k (ha.symm.trans za), hv₁.deps⟩, hv₂⟩) g₆
    refine ⟨A', hr.trans (by rw [e₁] at k₁; exact k₁), ?_, ?_⟩
    · show transfersEff c (transferEffC T c x y) vs = _
      rw [k₂, e₁]
      congr 1
      funext l
      show (if l ∈ vs.map (·.2) then _ else if l ∈ vs.map (·.1) then _ else if l = y then _ else if l = x then _ else _) = if l ∈ y :: vs.map (·.2) then _ else if l ∈ x :: vs.map (·.1) then _ else _
      simp only [List.mem_cons]
      by_cases a₁ : l ∈ vs.map (·.2)
      · simp only [a₁, or_true, ite_true]
      · by_cases a₃ : l = y
        · subst a₃; simp only [g₅, g₄, ite_false, ite_true, true_or]
        · by_cases a₂ : l ∈ vs.map (·.1)
          · simp only [a₁, a₂, a₃, or_true, or_false, ite_false, ite_true]
          · simp only [a₁, a₂, a₃, or_false, ite_false]
    · show carryContents c (transferEffC T c x y) vs (moveContents T x y V) = _
      rw [k₃, e₂]
      funext l
      unfold loadV
      rw [List.find?_cons]
      cases hf : vs.find? fun v => decide (v.2 = l) with
      | some v =>
        have hv := List.mem_of_find?_eq_some hf
        have hvl : v.2 = l := by simpa using List.find?_some hf
        have hly : y ≠ l := fun e => g₅ (by rw [e, ← hvl]; exact List.mem_map_of_mem hv)
        have h₁ : v.1 ≠ y := fun e => g₄ (by rw [← e]; exact List.mem_map_of_mem hv)
        have h₂ : v.1 ≠ x := fun e => g₁ (by rw [← e]; exact List.mem_map_of_mem hv)
        simp [hly, h₁, h₂]
      | none =>
        by_cases hly : y = l
        · subst hly; simp [g₄]
        · by_cases hlx : l = x
          · subst hlx; simp [hly, g₂]
          · have hm : l ∈ ((x, y) :: vs).map (·.1) ↔ l ∈ vs.map (·.1) := ⟨fun h => (List.mem_cons.1 h).resolve_left hlx, .tail _⟩
            rw [show decide ((x, y).2 = l) = false from decide_eq_false hly]
            dsimp only
            rw [ite_eq_right (Ne.symm hly), ite_eq_right hlx]
            exact ite_congr (propext hm.symm) (fun _ => rfl) fun _ => rfl

end

/-! ## A creation with such values -/

section
variable {st st₀ st' : Shared} {c : Nat} {ps : List Nat} {sh : UnitShape} {vs : List (Nat × Nat × Nat)} {o o₀ : Obs} {w w₀ : Edge × Option LVal}

/-- The state `s'` is the state `s` where the values `vs` have moved: the initialization and the contents of their leaves differ, and the holders of what has ended. -/
structure Moved (vs : List (Nat × Nat)) (s s' : Shared) : Prop where
  kernel : ∃ A', Reheld s.S.A A' ∧ s'.S = { s.S with I := loadI vs s.S.I, A := A' }
  cells : s'.V = loadV vs s.V
  lib : s'.L = s.L

/-- The transfers of a creation that carries leaves that move alone, from the state where the new frame is there (B7.5, phase 2; S2 C5.2). -/
theorem loads_phase (hk : KInvCA st.S) (hc : st.S.stk c ≠ []) (hE : Extends st.S.P (spawnCreate st.S c (sh.at st.S.P.length)).P) (hsrc : ∀ v ∈ vs, Loose st.S v.2.1)
    (hdst : ∀ v ∈ vs, isLeaf (spawnCreate st.S c (sh.at st.S.P.length)).P (st.S.P.length + v.2.2) ∧ st.S.P.length + v.2.2 < (spawnCreate st.S c (sh.at st.S.P.length)).P.length) (hn : (vs.map (·.2.1)).Nodup ∧ (vs.map (·.2.2)).Nodup) (V : Content) :
    ∃ A', Reheld (spawnCreate st.S c (sh.at st.S.P.length)).A A' ∧ transfersEff c (spawnCreate st.S c (sh.at st.S.P.length)) (boards st.S vs) = { spawnCreate st.S c (sh.at st.S.P.length) with I := loadI (boards st.S vs) (spawnCreate st.S c (sh.at st.S.P.length)).I, A := A' } ∧
      carryContents c (spawnCreate st.S c (sh.at st.S.P.length)) (boards st.S vs) V = loadV (boards st.S vs) V := by
  have F : Spawned st.S (spawnCreate st.S c (sh.at st.S.P.length)) c [] sh := spawned_eff hk.1.1.1 hc
  have loose : ∀ v ∈ vs, Loose (spawnCreate st.S c (sh.at st.S.P.length)) v.2.1 := fun v hv => by
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃, h₄⟩ := hsrc v hv
    refine ⟨⟨(hE.leaf h₁).2 h₀, Nat.lt_of_lt_of_le h₁ hE.len⟩, fun q pl hq => ?_, fun j z hz za => ?_, by rw [F.deps]; exact (ite_eq_right (Nat.not_le.2 h₁)).trans h₄⟩
    · rw [F.places] at hq
      rcases old_or_new st.S.P.length q with hl | ⟨i, rfl⟩
      · rw [grafts_old hl] at hq; exact h₂ q pl hq
      · rw [grafts_new] at hq
        obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hq
        nofun
    · rcases Nat.lt_or_ge j st.S.A.length with hl | hl
      · rw [F.old j hl] at hz
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hz
        rw [ite_eq_right List.not_mem_nil] at e; subst e
        exact h₃ j y hy za
      · rw [(F.new j z hl hz).2]; nofun
  refine loose_phases (c := c) (vs := boards st.S vs) (T := spawnCreate st.S c (sh.at st.S.P.length)) (V := V) (fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact ⟨loose u hu, hdst u hu⟩) ?_
  unfold boards
  rw [List.map_map, List.map_map]
  refine List.nodup_append.2 ⟨hn.1, ?_, fun a ha b hb e => ?_⟩
  · have : vs.map ((fun v : Nat × Nat => v.2) ∘ fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) = (vs.map (·.2.2)).map (st.S.P.length + ·) := by rw [List.map_map]; rfl
    rw [this]
    exact List.Pairwise.map _ (fun a b h e => h (Nat.add_left_cancel e)) hn.2
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨u', -, rfl⟩ := List.mem_map.1 hb
    have := (hsrc u hu).leaf.2
    have e : u.2.1 = st.S.P.length + u'.2.2 := e
    omega

/-- **A creation that carries leaves that move alone is the creation without them, and their moves** (B7.5; S1 §63; S2 C4, C5). -/
theorem loads_facts (hk : KInvCA st.S) (hc : st.S.stk c ≠ []) (hs : Succ c (.launch ps sh vs : Demand Θf) st o w st') (hs₀ : Succ c (.launch ps sh [] : Demand Θf) st o₀ w₀ st₀) (hps : ∀ p ∈ ps, p < st.S.A.length) (hsrc : ∀ v ∈ vs, Loose st.S v.2.1)
    (hdst : ∀ v ∈ vs, isLeaf st₀.S.P (st.S.P.length + v.2.2) ∧ st.S.P.length + v.2.2 < st₀.S.P.length) (hn : (vs.map (·.2.1)).Nodup ∧ (vs.map (·.2.2)).Nodup) : Moved (boards st.S vs) st₀ st' ∧ w = w₀ := by
  have hS : st'.S = launchEff st.S c ps (sh.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hS₀ : st₀.S = spawnEff st.S c ps (sh.at st.S.P.length) := (kout_ok hs₀.1 hs₀.2.2.1).2.2.2
  have hV : st'.V = carryContents c (spawnCreate st.S c (sh.at st.S.P.length)) (boards st.S vs) st.V := hs.2.2.2.1
  have hV₀ : st₀.V = st.V := hs₀.2.2.2.1
  refine ⟨?_, hs.2.2.2.2.2.trans hs₀.2.2.2.2.2.symm⟩
  have F : Spawned st.S (spawnCreate st.S c (sh.at st.S.P.length)) c [] sh := spawned_eff hk.1.1.1 hc
  have F₀ : Spawned st.S st₀.S c ps sh := by rw [hS₀]; exact spawned_eff hk.1.1.1 hc
  have hPP : st₀.S.P = (spawnCreate st.S c (sh.at st.S.P.length)).P := F₀.places.trans F.places.symm
  have hA : (spawnCreate st.S c (sh.at st.S.P.length)).A = _ := spawn_rows (S := st.S) (c := c) (ps := []) (sh := sh)
  have hA₀ := spawn_rows (S := st.S) (c := c) (ps := ps) (sh := sh)
  rw [← hS₀] at hA₀
  obtain ⟨A', hr, k₂, k₃⟩ := loads_phase (sh := sh) hk hc (hPP ▸ succ_extends hs₀) hsrc (fun v hv => by rw [← hPP]; exact hdst v hv) hn st.V
  refine ⟨?_, by rw [hV, k₃, hV₀], hs.2.2.2.2.1.trans hs₀.2.2.2.2.1.symm⟩
  cases hb : boards st.S vs with
  | nil =>
    refine ⟨st₀.S.A, .refl _, ?_⟩
    have e : st'.S = st₀.S := by rw [hS, hb, hS₀]; rfl
    rw [e]
    have : loadI [] st₀.S.I = st₀.S.I := funext fun l => by simp [loadI]
    rw [this]
  | cons b bs =>
    have e : st'.S = yieldEff (transfersEff c (spawnCreate st.S c (sh.at st.S.P.length)) (boards st.S vs)) ps st.S.nF := by rw [hS, hb]; rfl
    refine ⟨mapI (fun j y => if j ∈ ps then { y with holder := .frame st.S.nF } else y) 0 A', ⟨?_, fun j z hz => ?_⟩, by rw [← hb, e, k₂, hS₀]; rfl⟩
    · rw [length_mapI, hr.1, hA, hA₀]; simp [length_mapI]
    · rw [getElem?_mapI, Nat.zero_add]
      rcases Nat.lt_or_ge j st.S.A.length with hl | hl
      · -- an old authority: its holder is the new frame if it is yielded
        rw [F₀.old j hl] at hz
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
        obtain ⟨y', k, a, m, o, f, e'⟩ := hr.2 j y (by rw [F.old j hl, hy]; exact congrArg some (ite_eq_right List.not_mem_nil))
        rw [k]
        by_cases hj : j ∈ ps
        · refine ⟨_, rfl, ?_⟩
          simp only [ite_eq_left hj]
          exact ⟨a, m, o, f, fun _ => by obtain ⟨m', o', f', h', a'⟩ := y'; cases a; cases m; cases o; cases f; rfl⟩
        · refine ⟨_, rfl, ?_⟩
          simp only [ite_eq_right hj]
          exact ⟨a, m, o, f, e'⟩
      · have hj : j ∉ ps := fun h => absurd (hps j h) (Nat.not_lt.2 hl)
        obtain ⟨y', k, r₁⟩ := hr.2 j z (by rw [hA]; rw [hA₀] at hz; rw [List.getElem?_append_right (by rw [length_mapI]; exact hl), length_mapI] at hz ⊢; exact hz)
        refine ⟨_, by rw [k]; rfl, ?_⟩
        simp only [ite_eq_right hj]; exact r₁

/-! ## The pattern after the moves -/

/-- The pattern where the places `dst` are initialized and the places `src` are moved. -/
def Pat.paint (p : Pat) (src dst : List Nat) : Pat := { p with I := (List.range p.P.length).map fun k => if k ∈ dst then .init else if k ∈ src then .moved else p.s.I k }

theorem Reheld.org {S : SC} {A' : List Authority} {I : Nat → InitSt} (h : Reheld S.A A') : (S3.org ({ S with I := I, A := A' } : SC).flat) = S.flat.org := funext fun j => by
  show (A'[j]?).bind _ = (S.A[j]?).bind _
  cases hz : S.A[j]? with
  | none => rw [List.getElem?_eq_none (by rw [h.1]; exact List.getElem?_eq_none_iff.1 hz)]
  | some z => obtain ⟨z', k, -, -, o, -⟩ := h.2 j z hz; rw [k]; exact o

/-- **A pattern goes through a change of the initialization and of the holders of what has ended** (S1 §41, §63). -/
theorem Fit.painted {p : Pat} {α π : Nat → Nat} {S : SC} (h : Fit p α π S c) {f : Nat} {B : List Nat} (hB : S.stk c = f :: B) {A' : List Authority} (hr : Reheld S.A A') {I : Nat → InitSt} {src dst : List Nat} (hI : ∀ k < p.P.length, isLeaf p.P k → I (π k) = if k ∈ dst then .init else if k ∈ src then .moved else p.s.I k) :
    Fit (p.paint src dst) α π { S with I := I, A := A' } c := by
  have horg := hr.org (I := I)
  have hanc : S3.ancs ({ S with I := I, A := A' } : SC).flat = S.flat.ancs := ancs_same fun b => congrFun horg b
  have hact : ∀ {b}, S.flat.Active b → ({ S with I := I, A := A' } : SC).flat.Active b := fun {b} ⟨z, hz, za⟩ => by
    obtain ⟨z', k, a, -⟩ := hr.2 b z hz; exact ⟨z', k, a.trans za⟩
  have htop : (({ S with I := I, A := A' } : SC).view c).top = (S.view c).top := (SC.view_top (rest := B) (show ({ S with I := I, A := A' } : SC).stk c = f :: B from hB)).trans (SC.view_top hB).symm
  have hus : ∀ {q}, S.flat.Usable q → ({ S with I := I, A := A' } : SC).flat.Usable q := fun {q} hu => (S3.Usable.congr (s := S.flat) (s' := ({ S with I := I, A := A' } : SC).flat) rfl rfl rfl).2 hu
  have hpf : ∀ q, ({ S with I := I, A := A' } : SC).flat.pframe q = S.flat.pframe q := fun q => S3.pframe_congr (s := S.flat) (s' := ({ S with I := I, A := A' } : SC).flat) rfl q
  exact {
    down := h.down
    lenA := by show ∀ i < _, _ < A'.length; rw [hr.1]; exact h.lenA
    injA := h.injA
    lenP := h.lenP
    injP := h.injP
    extern := fun i hi => ⟨(h.extern i hi).1, hact (h.extern i hi).2⟩
    base := fun hs o ho i hi => by rw [hanc]; exact h.base hs o ho i hi
    row := fun i y hi hy => by
      obtain ⟨z, hz, hza, hrow⟩ := h.row i y hi hy
      obtain ⟨z', k, a, -, -, -, e⟩ := hr.2 _ z hz
      exact ⟨z', k, a.trans hza, fun ya => by rw [e (hza.trans ya), htop]; exact hrow ya⟩
    spot := fun q x hx => by
      obtain ⟨z, h₁, h₂, h₃, h₄, h₅⟩ := h.spot q x hx
      exact ⟨z, h₁, h₂, by rw [htop]; exact h₃, h₄, fun hn => let ⟨m₁, m₂, m₃⟩ := h₅ hn; ⟨hus m₁, by rw [hpf, htop]; exact m₂, m₃⟩⟩
    owners := h.owners
    holders := h.holders
    kids := h.kids
    order := h.order
    init := fun k hk hlf => by
      show I (π k) = (p.paint src dst).s.I k
      rw [hI k hk hlf]
      exact (getD_range (f := fun k => if k ∈ dst then InitSt.init else if k ∈ src then .moved else p.s.I k) hk).symm
    deps := h.deps
    pins := h.pins
    shut := fun b y hy ya hn => by
      obtain ⟨z₀, k, -, -, e⟩ := hr.back hy
      cases e ya
      rw [htop]; exact h.shut b _ k ya hn
    apart := fun x z hz hn => by rw [htop]; exact h.apart x z hz hn }

/-- The initialization of a role after the moves `vs` whose sources and destinations are the roles `src` and `dst`, or are outside. -/
theorem loadI_role {p : Pat} {π : Nat → Nat} {vs : List (Nat × Nat)} {src dst : List Nat}
    (h₁ : ∀ k < p.P.length, π k ∈ vs.map (·.1) → k ∈ src) (h₂ : ∀ k < p.P.length, π k ∈ vs.map (·.2) → k ∈ dst) (h₃ : ∀ k ∈ src, π k ∈ vs.map (·.1)) (h₄ : ∀ k ∈ dst, π k ∈ vs.map (·.2)) {I : Nat → InitSt} {k : Nat} (hk : k < p.P.length) (hI : I (π k) = p.s.I k) :
    loadI vs I (π k) = if k ∈ dst then .init else if k ∈ src then .moved else p.s.I k := by
  unfold loadI
  rw [hI]
  exact ite_congr (propext ⟨h₂ k hk, h₄ k⟩) (fun _ => rfl) fun _ => ite_congr (propext ⟨h₁ k hk, h₃ k⟩) (fun _ => rfl) fun _ => rfl

/-- **The state after the moves contains the painted pattern** (B7.5; S1 §63), beside the other contexts. -/
theorem Among.painted {p : Pat} {α π κ : Nat → Nat} {s s' : Shared} (h : Among p α π κ s c) {vs : List (Nat × Nat)} (hm : Moved vs s s') (hk' : KInvCA s'.S) (hst : StoredInv Θf s' ∧ HeldAtLeaf s'.S) (hsolo : p.solo = false) {src dst : List Nat}
    (h₁ : ∀ k < p.P.length, π k ∈ vs.map (·.1) → k ∈ src) (h₂ : ∀ k < p.P.length, π k ∈ vs.map (·.2) → k ∈ dst) (h₃ : ∀ k ∈ src, π k ∈ vs.map (·.1)) (h₄ : ∀ k ∈ dst, π k ∈ vs.map (·.2)) : Among (p.paint src dst) α π κ s' c := by
  obtain ⟨A', hr, hS⟩ := hm.kernel
  have hH := h.here
  obtain ⟨B, hB⟩ := running_stack hH.kernel hH.live
  have hstk : ∀ b, s'.S.stk b = s.S.stk b := fun b => by rw [hS]; rfl
  have htop : (s'.S.view c).top = (s.S.view c).top := SC.view_top ((hstk c).trans hB)
  have hfr : s'.S.frames = s.S.frames := by rw [hS]; rfl
  have hP : s'.S.P = s.S.P := by rw [hS]
  have hus : ∀ q, s.S.flat.Usable q → s'.S.flat.Usable q := fun q hu => (S3.Usable.congr (s := s.S.flat) (s' := s'.S.flat) hP hfr (by rw [hS]; rfl)).2 hu
  refine ⟨⟨?_, hk', hm.lib.trans hH.lib, by rw [htop, hfr]; exact hH.live, fun e => ?_, hst, ⟨fun x hx l hl => ?_, fun e => ?_⟩, fun r hr' x hx => ?_⟩, fun i y n hi hy ya hh => ?_, fun k hk hne => ?_, h.low, fun r hr' hu => ?_, fun hn => ?_⟩
  rotate_right
  · obtain ⟨f, rest, e, g₁, g₂, g₃⟩ := h.nested hn
    have back : ∀ {b : Nat} {y : Authority}, s'.S.A[b]? = some y → y.active = true → s.S.A[b]? = some y := fun hy ya => by
      rw [hS] at hy
      obtain ⟨z₀, k, -, -, e⟩ := hr.back hy
      cases e ya; exact k
    refine ⟨f, rest, by rw [hstk, htop]; exact e, fun k hk hne => ?_, fun o ho => ?_, ⟨fun b y hy ya hh => g₃.held b y (back hy ya) ya hh, fun b y hy ya o ho hyo => g₃.born b y (back hy ya) ya o ho hyo, fun r z hz hzo => g₃.owned r z (hP ▸ hz) hzo, fun r hr' o ho hx => g₃.tied r (hP ▸ hr') o ho (by rw [hS] at hx; exact hx)⟩⟩
    · obtain ⟨z, hz, hzo, hzp⟩ := g₁ k hk ((S3.pframe_congr (s := p.s) (s' := (p.paint src dst).s) rfl k) ▸ hne)
      exact ⟨z, by rw [hP]; exact hz, hzo, hzp⟩
    · obtain ⟨z, hz, ⟨za, zh, zo⟩, hzy⟩ := g₂ o ho
      obtain ⟨z', k, -, -, -, -, e⟩ := hr.2 _ z hz
      exact ⟨z', by rw [hS]; exact k, by rw [e za]; exact ⟨za, zh, zo⟩, by rw [e za]; exact hzy⟩
  · rw [hS]
    exact hH.fit.painted hB hr fun k hk hlf => loadI_role h₁ h₂ h₃ h₄ hk (hH.fit.init k hk hlf)
  · rw [show (p.paint src dst).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [hP]; exact hH.pinned.1 x (by rw [hS] at hx; exact hx) l hl
  · rw [show (p.paint src dst).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [hP] at hr'; rw [hS] at hx ⊢
    show x < A'.length
    rw [hr.1]; exact hH.known r hr' x hx
  · obtain ⟨f, hf, z, hz, hzh⟩ := h.yielded i y n hi hy ya hh
    obtain ⟨z₀, hz₀, hza, -⟩ := hH.fit.row i y hi hy
    cases hz.symm.trans hz₀
    obtain ⟨z', k, -, -, -, -, e⟩ := hr.2 _ z hz
    refine ⟨f, by rw [hstk]; exact hf, z', by rw [hS]; exact k, ?_⟩
    rw [e (hza.trans ya)]; exact hzh
  · obtain ⟨z, f, hz, hzo⟩ := h.far k hk ((S3.pframe_congr (s := p.s) (s' := (p.paint src dst).s) rfl k) ▸ hne)
    exact ⟨z, f, by rw [hP]; exact hz, hzo⟩
  · rw [hP] at hr'
    have := h.clean r hr' fun h' => hu (hus r h')
    rw [hS]; exact this

/-- **The moves out of the own leaves of a context touch its own things only** (B7.1; B7.5), if their destinations are its own, or new. -/
theorem Aside.painted {s s₀ s' : Shared} (h : Aside c [] [] s s₀) {vs : List (Nat × Nat)} (hm : Moved vs s₀ s') (hsrc : ∀ v ∈ vs, Ours s.S c (.place v.1)) (hdst : ∀ v ∈ vs, Ours s.S c (.place v.2) ∨ s.S.P.length ≤ v.2) : Aside c [] [] s s' := by
  obtain ⟨A', hr, hS⟩ := hm.kernel
  have hfr : s'.S.frames = s₀.S.frames := by rw [hS]; rfl
  have hP : s'.S.P = s₀.S.P := by rw [hS]
  have hus : ∀ q, s'.S.flat.Usable q ↔ s₀.S.flat.Usable q := fun q => S3.Usable.congr (s := s₀.S.flat) (s' := s'.S.flat) hP hfr (by rw [hS]; rfl)
  refine ⟨fun b y hy ya hno => ?_, fun b y hy ya => ?_, by rw [hP]; exact h.sites, fun r hr' hno => ?_, fun r hr' x hx => ?_, by rw [hS]; exact h.pins, hm.lib.trans h.lib, nofun, fun b hb hl => ?_, fun hc r hr' hu => ?_, nofun⟩
  · obtain ⟨z', k, -, -, -, -, e⟩ := hr.2 _ y (h.rows b y hy ya hno)
    rw [hS]; exact k.trans (congrArg some (e ya))
  · rw [hS] at hy
    obtain ⟨z₀, k, -, -, e⟩ := hr.back (show A'[b]? = some y from hy)
    cases e ya
    exact h.made b _ k ya
  · obtain ⟨h₁, h₂, h₃⟩ := h.cells r hr' hno
    refine ⟨by rw [hS]; exact h₁, fun x => by rw [hS]; exact h₂ x, fun hlf => ?_⟩
    obtain ⟨g₁, g₂, g₃⟩ := h₃ hlf
    have n₁ : r ∉ vs.map (·.1) := fun hm' => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm'; exact hno (hsrc v hv)
    have n₂ : r ∉ vs.map (·.2) := fun hm' => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm'; exact (hdst v hv).elim hno fun h' => absurd hr' (Nat.not_lt.2 h')
    have eI : s'.S.I r = s₀.S.I r := by rw [hS]; exact (ite_eq_right n₂).trans (ite_eq_right n₁)
    have eV : s'.V r = s₀.V r := by
      rw [hm.cells]; unfold loadV
      have : (vs.find? fun v => decide (v.2 = r)) = none := List.find?_eq_none.2 fun v hv e => n₂ (by rw [← of_decide_eq_true e]; exact List.mem_map_of_mem hv)
      rw [this]; exact ite_eq_right n₁
    rw [eI, eV]; exact ⟨g₁, g₂, g₃⟩
  · rw [hP] at hr'
    exact h.anchors r hr' x (by rw [hS] at hx; exact hx)
  · rw [show lifeOf s'.S b = lifeOf s₀.S b by rw [hS]; rfl]; exact h.lives b hb hl
  · rw [hP] at hr'
    have := h.clean hc r hr' fun h' => hu ((hus r).2 h')
    rw [hS]; exact this

end

end Ern.Corpus.ControlFlow.Roles
