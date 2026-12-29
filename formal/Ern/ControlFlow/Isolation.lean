import Ern.ControlFlow.Protection

/-!
# What an exclusive right isolates (S1 §43, §50; B4.5.2–3, B4.6.3)

* `Sole`: an active authority of own mode `Modify`, held by a frame, from which no authority derives. On each leaf that it covers it is the only
  one with an effective mode (`sole_guards`), so a request of a context whose current frame is another one touches none of
  these leaves (`sole_untouched`), whatever the rights that it exercises, directly or through places;
* `Local`: a root place of a live frame with its root authority, without derivative. No step of any context changes it, unless it
  derives from its root authority (`local_step`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## An exclusive right without derivative -/

/-- `h` is the only right on the leaf `l` (S1 §43, §50): active, of own mode `Modify`, held by the frame `f`, and the origin of no authority. -/
structure Sole (S : SC) (h f l : Nat) : Prop where
  get : ∃ y, S.A[h]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ l ∈ y.footprint
  childless : Childless S h

/-- **No other authority has an effective mode on the leaf** (S1 §43, §50, §57): a derivative is excluded, an unrelated one would break I1, and an
ancestor has lost its mode to `h`. The leaf is usable, and `h` has its own mode there. -/
theorem sole_guards {S : SC} (hk : KInvCA S) {h f l : Nat} (hs : Sole S h f l) :
    S.flat.Usable l ∧ effective S.flat h l = some .modify ∧ ∀ b, b ≠ h → effective S.flat b l = none := by
  obtain ⟨⟨y, hy, ya, ym, -, yl⟩, hc⟩ := hs
  obtain ⟨⟨⟨-, hw⟩, ⟨⟨h1, -⟩, -, hnd⟩, -⟩, -⟩ := hk
  refine ⟨Decidable.byContradiction fun hu => ?_, ?_, fun b hb => ?_⟩
  · obtain ⟨hl, hlf⟩ := hw.footprints h y hy l yl
    exact hnd h y hy ya l hu l (mem_footprint.2 ⟨hl, hlf, hl, .inl rfl⟩) yl
  · have : descModes S.flat h l = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by
      obtain ⟨j, z, -, -, -, hj, -⟩ := Access.mem_descModes.1 hm; exact hc.not_anc _ j (Nat.lt_succ_self j) hj
    unfold effective; rw [show S.flat.A[h]? = some y from hy]; simp [ya, yl, this, effOf, ym]
  · refine Classical.byContradiction fun hne => ?_
    obtain ⟨z, hz, za, zl, -⟩ := eff_present hne
    by_cases hba : b ∈ S.flat.ancs h
    · exact hne (suppresses hy ya ym yl hba)
    · have := (h1 h b y z l (Ne.symm hb) hy hz ya za yl zl (hc.not_anc _ b (Nat.lt_succ_self b)) hba).1
      rw [ym] at this; cases this

/-- The right that a context exercises over a place with this leaf is `h` itself, so the frame that holds `h` is its current one. -/
theorem Sole.exercised {S : SC} (hk : KInvCA S) {h f l c : Nat} (hs : Sole S h f l) {b : Nat} {m : Mode} (he : (S.view c).ExercisableAt b m)
    (hl : effective S.flat b l ≠ none) : b = h ∧ (S.view c).top = f := by
  have hb : b = h := Decidable.byContradiction fun hne => hl ((sole_guards hk hs).2.2 b hne)
  refine ⟨hb, ?_⟩
  obtain ⟨⟨y, hy, -, -, yh, -⟩, -⟩ := hs
  subst hb
  cases he with
  | base hz _ _ hh => cases Option.some.inj (hz.symm.trans hy); rw [yh] at hh; cases hh; rfl
  | held hz _ _ hh => cases Option.some.inj (hz.symm.trans hy); rw [yh] at hh; cases hh

/-- **A request of another frame touches no leaf of an exclusive right** (S1 §43, §60–§75; B4.6.3), the O11 included, which needs a present mode:
every right that a touch requires would be `h`. No discipline is asked of this frame. -/
theorem sole_untouched {S : SC} {st : Shared} (hS : st.S = S) (hk : KInvCA S) {h f l c : Nat} (hs : Sole S h f l) {d : Demand Θ} (hp : KPre c d st)
    (ht : (S.view c).top ≠ f) : ¬ ActsOn S d l := by
  subst hS
  have right : ∀ {p}, HasRight (st.S.view c) .modify p → l ∉ region st.S p := fun ⟨b, _, hb, hall⟩ hl =>
    ht (hs.exercised hk hb (allows_present (hall l hl))).2
  cases d with
  | write a p vs => exact fun hl => ht (hs.exercised hk hp.exercisable (by rw [show effective st.S.flat a l = _ from hp.effectiveModify l hl]; nofun)).2
  | store a p ord vs => exact fun hl => ht (hs.exercised hk hp.o11.exercisable (hp.o11.effectivePresent l hl)).2
  | rmw a p ord f' args => exact fun hl => ht (hs.exercised hk (hp 0).o11.exercisable ((hp 0).o11.effectivePresent l hl)).2
  | cas a p sc fl q e n =>
    intro hl
    have hp := hp.2
    cases hu : unitOf (region st.S p) with
    | none => rw [hu] at hp; exact hp
    | some l' =>
      rw [hu] at hp
      have hl : l ∈ region st.S p := hl
      rw [unitOf_eq hu, List.mem_singleton] at hl
      exact ht (hs.exercised hk hp.read.exercisable (hp.read.effectivePresent l (by rw [hl]; exact .head _))).2
  | endV p => exact right hp.right
  | pin a p => exact right hp.right
  | install x a p => exact right hp.right
  | transfer a src a' dst => exact fun hl => hl.elim (right hp.srcRight) (right hp.dstRight)
  | _ => exact id

/-! ## A root place of a live frame -/

/-- `x` is a root place of the frame `f`, alive, and `a` is its root authority, active, with its own mode on all of its leaves and the origin of
no authority (S1 §40, §49.7; B4.5.1, B4.5.3). -/
structure Local (S : SC) (f a x : Nat) : Prop where
  place : ∃ pl, S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f
  alive : S.dead x = false
  root : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.origin = none ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l, l ∈ y.footprint ↔ l ∈ region S x
  childless : Childless S a

/-- The same without the condition on the derivatives: a place of a live frame with its root authority, from which the plan of the frame may derive others
(B4.5.1). -/
structure Lodged (S : SC) (f a x : Nat) : Prop where
  place : ∃ pl, S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f
  alive : S.dead x = false
  root : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.origin = none ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l, l ∈ y.footprint ↔ l ∈ region S x

section
variable {S : SC} {f a x : Nat}

theorem Local.lodged (h : Local S f a x) : Lodged S f a x := ⟨h.place, h.alive, h.root⟩

theorem Lodged.lt (h : Lodged S f a x) : x < S.P.length := by obtain ⟨pl, h, -⟩ := h.place; exact lt_of_getElem? h

theorem Lodged.usable (h : Lodged S f a x) (hf : f ∈ S.frames) : S.flat.Usable x := by
  obtain ⟨pl, h₁, -, h₂⟩ := h.place; exact .frame h₁ h.alive h₂ hf

theorem Local.lt (h : Local S f a x) : x < S.P.length := by obtain ⟨pl, h, -⟩ := h.place; exact lt_of_getElem? h

theorem Local.usable (h : Local S f a x) (hf : f ∈ S.frames) : S.flat.Usable x := by
  obtain ⟨pl, h₁, -, h₂⟩ := h.place; exact .frame h₁ h.alive h₂ hf

theorem Local.sole (h : Local S f a x) {l : Nat} (hl : l ∈ region S x) : Sole S a f l := by
  obtain ⟨y, hy, ya, -, ym, yh, yl⟩ := h.root
  exact ⟨⟨y, hy, ya, ym, yh, (yl l).2 hl⟩, h.childless⟩

/-- No active authority but the root one covers a leaf of the place (S1 §50): a stored authority, which is derived, covers none (B6.3.5). -/
theorem Local.clear (hk : KInvCA S) (h : Local S f a x) {j : Nat} {y : Authority} (hy : S.A[j]? = some y) (ya : y.active = true) (yo : y.origin ≠ none) {l : Nat} (hl : l ∈ region S x) : l ∉ y.footprint := fun yl => by
  obtain ⟨⟨z, hz, za, zm, -, zl⟩, hc⟩ := h.sole hl
  obtain ⟨z', hz', -, zo, -⟩ := h.root
  cases Option.some.inj (hz.symm.trans hz')
  have hj : a ≠ j := fun e => by subst e; cases Option.some.inj (hz.symm.trans hy); exact yo zo
  have hanc : j ∉ S.flat.ancs a := by
    rw [S3.ancs, chain_none (by simp [S3.org, SC.flat, hz, zo])]; exact List.not_mem_nil
  have := (hk.1.2.1.1.1 a j z y l hj hz hy za ya zl yl (hc.not_anc _ j (Nat.lt_succ_self j)) hanc).1
  rw [zm] at this; cases this

/-- The frame exercises `Modify` over the place through its root authority when it is the current one (S1 §43): on the first entry, and again after
each nested call. -/
theorem Local.right (h : Local S f a x) (hk : KInvCA S) {c : Nat} (ht : (S.view c).top = f) :
    (S.view c).ExercisableAt a .modify ∧ (∀ l ∈ region S x, effective S.flat a l = some .modify) ∧ HasRight (S.view c) .modify x := by
  obtain ⟨y, hy, ya, -, ym, yh, -⟩ := h.root
  have he : (S.view c).ExercisableAt a .modify := .base hy ya (by rw [ym]; decide) (by rw [yh, ht])
  have hm : ∀ l ∈ region S x, effective S.flat a l = some .modify := fun l hl => (sole_guards hk (h.sole hl)).2.1
  exact ⟨he, hm, a, List.mem_range.2 (lt_of_getElem? hy), he, fun l hl => by rw [show effective (S.view c) a l = _ from hm l hl]; decide⟩

/-- **A root place of a live frame goes through every step** (S1 §60–§75; B4.5.1, B4.5.3), whatever its context: it is owned by the frame, so the end of no other
storage ends it, and its root authority is neither yielded, nor stored, nor released. -/
theorem lodged_step {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st')
    (h : Lodged st.S f a x) (hf : f ∈ st'.S.frames) : Lodged st'.S f a x := by
  have hx := h.lt
  have hreg := succ_region hk hs hx
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨⟨pl, hpl, hpp, hpo⟩, hal, ⟨y, hy, ya, yo, ym, yh, yl⟩⟩ := h
  have hlt := lt_of_getElem? hy
  have hw : WF3 st.S.flat := hk.1.1.2
  have hfl : f ∈ st.S.frames := by have := hw.holders a y hy ya; rw [yh] at this; exact this
  have mk : (∃ pl, st'.S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f) → st'.S.dead x = false → st'.S.A[a]? = some y → Lodged st'.S f a x :=
    fun h₁ h₂ h₃ => ⟨h₁, h₂, ⟨y, h₃, ya, yo, ym, yh, fun l => (yl l).trans (hreg l).symm⟩⟩
  have hroot : RootPlace st.S.P x := ⟨hx, by simp [parentOf, hpl, hpp]⟩
  have cleaned : ∀ (t : S3), st.S.Live c → t.F = (st.S.view c).F → (if HolderLive t y.holder then y else { y with active := false }) = y :=
    fun t hl hF => by
      refine ite_eq_left ?_
      rw [yh]; show f ∈ t.F; rw [hF]; exact (SC.mem_view_F hl).2 hfl
  have derived : ∀ {b : Nat}, OptP (st.S.A[b]?) (fun z => z.origin ≠ none) False → b ≠ a := fun hb e => by
    rw [e, hy] at hb; exact hb yo
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → st'.S = enterEffC st.S c ps ls₀ → Lodged st'.S f a x := by
    intro ps ls₀ hpre e
    have he := enterEffC_effect hpre
    rw [← e] at he
    refine mk ⟨pl, by rw [e]; exact (enterP_lt (s := st.S.view c) hx).trans hpl, hpp, hpo⟩ (by rw [e]; exact (ite_eq_right (Nat.not_le.2 hx)).trans hal) ?_
    rw [he.others a hlt fun hm => ?_]
    · exact hy
    · have := hpre.params a hm
      rw [show (st.S.view c).A[a]? = some y from hy] at this; exact this.2.2 yo
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin =>
    exact mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) (by rw [hS]; exact hy)
  | cas =>
    refine mk ⟨pl, ?_, hpp, hpo⟩ ?_ ?_ <;> rw [hS] <;> cases o <;> first | exact hpl | exact hal | exact hy | (rename_i b; cases b <;> first | exact hpl | exact hal | exact hy)
  | derive | split | bootDerive =>
    exact mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) (by rw [hS]; exact (List.getElem?_append_left hlt).trans hy)
  | alloc pr ow s =>
    exact mk ⟨pl, by rw [hS]; exact (Alloc.allocP_lt (s := st.S.view c) hx).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (ite_eq_right (Nat.not_le.2 hx)).trans hal)
      (by rw [hS]; exact (List.getElem?_append_left hlt).trans hy)
  | release b =>
    have hb : b ≠ a := derived hpre.derived
    have e : (releaseEff (st.S.view c) b).P = st.S.P ∧ (releaseEff (st.S.view c) b).dead = st.S.dead := by unfold releaseEff; split <;> exact ⟨rfl, rfl⟩
    refine mk ⟨pl, by rw [hS]; exact (congrArg (·[x]?) e.1).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (congrFun e.2 x).trans hal) ?_
    rw [hS]; show (releaseEff (st.S.view c) b).A[a]? = _
    unfold releaseEff; split
    · exact (List.getElem?_set_ne hb).trans hy
    · exact hy
  | install b b' p =>
    have hb : b ≠ a := derived (by
      have := hpre.derivedHeld
      unfold OptP at this ⊢
      rw [show (st.S.view c).A[b]? = st.S.A[b]? from rfl] at this
      split at this
      · exact this.2.1
      · exact this)
    have e : (storeEff (st.S.view c) b p).P = st.S.P ∧ (storeEff (st.S.view c) b p).dead = st.S.dead := by unfold storeEff; split <;> exact ⟨rfl, rfl⟩
    refine mk ⟨pl, by rw [hS]; exact (congrArg (·[x]?) e.1).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (congrFun e.2 x).trans hal) ?_
    rw [hS]; show (storeEff (st.S.view c) b p).A[a]? = _
    unfold storeEff; split
    · exact (List.getElem?_set_ne hb).trans hy
    · exact hy
  | transfer b src b' dst =>
    refine mk ⟨pl, ?_, hpp, hpo⟩ (by rw [hS]; exact hal) ?_
    · rw [hS]; show (transferEff (st.S.view c) src dst).P[x]? = _
      rw [transfer_P_get, show (st.S.view c).P[x]? = some pl from hpl, Option.map_some, ite_eq_right (by rw [hpo]; exact id)]
    · rw [hS]; show (st.S.A.map _)[a]? = _
      rw [List.getElem?_map, hy, Option.map_some, ite_eq_right (by rw [yh]; exact id)]
  | endV p =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ ?_ ?_
    · rw [hS]; show (st.S.dead x || decide (OwnedIn st.S.P p x)) = false
      rw [hal]; simpa using frame_owned_apart hpl hpo
    · rw [hS]; show ((st.S.A.map _).map _)[a]? = _
      rw [List.getElem?_map, List.getElem?_map, hy]
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (show ¬ heldIn (st.S.view c).P p y.holder by rw [yh]; exact id)]
      exact cleaned (endUseS (st.S.view c) p) hl rfl
  | free p b =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    have hpx : p ≠ x := fun e => by
      have := hpre.ownedRoot
      unfold OwnedRoot at this
      rw [e, show (st.S.view c).P[x]? = some pl from hpl] at this
      have := this.2; rw [hpo] at this; cases this
    have hproot : RootPlace st.S.P p := by
      have := hpre.ownedRoot
      unfold OwnedRoot at this
      cases hp : (st.S.view c).P[p]? with
      | none => rw [hp] at this; exact this.elim
      | some q => rw [hp] at this; exact ⟨lt_of_getElem? hp, by simp [parentOf, show st.S.P[p]? = some q from hp, this.1]⟩
    have hno : ∀ q, partOf st.S.P q x → ¬ FreedPlace st.S.P p q := fun q hq hfr => by
      rcases hfr with h' | h'
      · exact hpx (rootOf_unique hproot hroot h' hq)
      · obtain ⟨plq, plx, h₁, h₂, h₃⟩ := hw.ownerOf hq
        rw [show st.S.flat.P[x]? = some pl from hpl] at h₂; cases h₂
        exact frame_owned_apart h₁ (h₃.trans hpo) h'
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ ?_ ?_
    · rw [hS]; show (st.S.dead x || decide (FreedPlace st.S.P p x)) = false
      rw [hal]; simpa using hno x ⟨hx, .inl rfl⟩
    · rw [hS]; show ((st.S.A.map _).map _)[a]? = _
      rw [List.getElem?_map, List.getElem?_map, hy]
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (show ¬ ((∃ l ∈ y.footprint, FreedPlace (st.S.view c).P p l) ∨ heldIn (st.S.view c).P p y.holder) from ?_)]
      · exact cleaned (freeS (st.S.view c) p) hl rfl
      · rintro (⟨l, hl, hfr⟩ | h')
        · exact hno l (mem_footprint.1 ((yl l).1 hl)).2.2 hfr
        · rw [yh] at h'; exact h'
  | bootEnter ps ls₀ => exact entered hpre hS
  | enter ps s => exact entered hpre hS
  | bootExit | exit =>
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) ?_
    rw [hS]; show (exitEff (st.S.view c)).A[a]? = _
    rw [exit_A_get, show (st.S.view c).A[a]? = some y from hy, Option.map_some]
    unfold exitG
    rw [ite_eq_left (exit_survives hk hpre.hasCaller hy ya yh (by rw [hS] at hf; exact hf)), yo]

/-- The same place, with no derivative of its root authority, unless the step derives one from it. -/
theorem local_step {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st')
    (h : Local st.S f a x) (hn : ¬ d.Derives a) (hf : f ∈ st'.S.frames) : Local st'.S f a x :=
  have h' := lodged_step hk hs h.lodged hf
  ⟨h'.place, h'.alive, h'.root, childless_step hs h.childless hn⟩

end

end Ern.ControlFlow
