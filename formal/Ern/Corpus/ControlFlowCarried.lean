import Ern.Corpus.ControlFlowMoves

/-!
# Control flow corpus: the O4 on a pattern of roles (test module)

The transfer of a value between two places of a pattern (S1 §63; B6.5.1), whatever the value holds, owns and depends on: its conditions are those of `Movement`, read on the pattern, and the state after it contains the pattern where the holders, the owners, the anchors and the contents are at the corresponding parts.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {p : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- What goes with the value at `a` in the pattern: its parts, and what they own. -/
def Pat.goes (p : Pat) (a q : Nat) : Prop := partOf p.P q a ∨ OwnedIn p.P a q

instance (p : Pat) (a q : Nat) : Decidable (p.goes a q) := by unfold Pat.goes; infer_instance

/-- The authorities on which the value at `a` rests: those that its parts hold, or have as anchors. -/
def Pat.bears (p : Pat) (a k : Nat) : Prop := ∃ q < p.P.length, p.goes a q ∧ (k ∈ p.s.D q ∨ (p.ext ≤ k ∧ ∃ y ∈ p.A[k]?, y.active = true ∧ y.holder = .place q))

instance (p : Pat) (a k : Nat) : Decidable (p.bears a k) := by unfold Pat.bears; infer_instance

/-- What the parts of the value at `a` hold: derived authorities only, none of which covers a leaf of the part of `b` that will hold it (S1 §63.8). -/
def Pat.lone (p : Pat) (a b : Nat) (y : Authority) : Prop := match y.holder with
  | .frame _ => True
  | .place r => (p.goes a r → y.origin ≠ none) ∧ (partOf p.P r a → OptP (Access.corr p.P a b r) (fun r' => ∀ l ∈ y.footprint, ¬ partOf p.P l r') True)

instance (p : Pat) (a b : Nat) (y : Authority) : Decidable (p.lone a b y) := by unfold Pat.lone; split <;> infer_instance

def Pat.lonely (p : Pat) (a b : Nat) : Prop := ∀ k < p.A.length, p.ext ≤ k → ∀ y ∈ p.A[k]?, y.active = true → p.lone a b y

instance (p : Pat) (a b : Nat) : Decidable (p.lonely a b) := by unfold Pat.lonely; infer_instance

theorem Pat.lonely.at {p : Pat} {a b : Nat} (h : p.lonely a b) {k r : Nat} {y : Authority} (hk : k < p.A.length) (hx : p.ext ≤ k) (hy : p.A[k]? = some y) (ya : y.active = true) (hh : y.holder = .place r) :
    (p.goes a r → y.origin ≠ none) ∧ (partOf p.P r a → ∀ r', Access.corr p.P a b r = some r' → ∀ l ∈ y.footprint, ¬ partOf p.P l r') := by
  have := h k hk hx y hy ya
  unfold Pat.lone at this; rw [hh] at this
  exact ⟨this.1, fun hp r' hr => by have := this.2 hp; rw [hr] at this; exact this⟩

/-- The condition of an O4 from `a`, through the role `i`, to `b`, through the role `j`. -/
def Pat.shifts (p : Pat) (i a j b : Nat) : Prop := (a < p.P.length ∧ b < p.P.length ∧ p.s.Usable a ∧ p.s.Usable b) ∧ (p.Inner i ∧ p.Inner j ∧ Grounds p.s .modify a i ∧ Grounds p.s .modify b j) ∧ SameShape p.P a b ∧ (∀ l ∈ footprint p.P a, p.s.I l = .init) ∧
  (∀ l ∈ footprint p.P b, p.s.I l ≠ .init) ∧ ¬ OwnedIn p.P a b ∧ ¬ overlap p.P a b ∧ p.lonely a b ∧ (p.solo = true ∨ p.s.pframe a = some 1 ∨ p.nest = true) ∧ ∀ k < p.A.length, p.s.ExercisableAt k .modify → p.ext ≤ k

instance (p : Pat) (i a j b : Nat) : Decidable (p.shifts i a j b) := by unfold Pat.shifts; infer_instance

theorem Fit.goes (h : Fit p α π st.S c) (hk : KInvCA st.S) {a : Nat} (ha : a < p.P.length) {q : Nat} (hu : st.S.flat.Usable q) (hg : GoesWith st.S.P (π a) q) : ∃ k < p.P.length, q = π k ∧ p.goes a k := by
  rcases hg with hg | hg
  · obtain ⟨k, rfl, hp⟩ := (h.part hk ha).1 hg
    exact ⟨k, hp.1, rfl, .inl hp⟩
  · obtain ⟨k, hk', rfl, hp⟩ := h.ownedIn hk ha hu hg
    exact ⟨k, hk', rfl, .inr hp⟩

/-- What a role bears in the state is what it bears in the pattern. -/
theorem Fit.bearing (h : Fit p α π st.S c) {q : Nat} (hq : q < p.P.length) {x : Nat} (hx : Bearing st.S x (π q)) : ∃ k < p.A.length, x = α k ∧ (k ∈ p.s.D q ∨ (p.ext ≤ k ∧ ∃ y ∈ p.A[k]?, y.active = true ∧ y.holder = .place q)) := by
  rcases hx with hx | ⟨z, hz, za, zh⟩
  · obtain ⟨h₁, h₂⟩ := h.deps q hq
    obtain ⟨k, hk, rfl⟩ := (h₁ _).1 hx
    exact ⟨k, h₂ k hk, rfl, .inl hk⟩
  · rcases inside_or p α x with ⟨j, hj, rfl⟩ | hout
    · obtain ⟨y, hy⟩ : ∃ y, p.A[j]? = some y := ⟨_, List.getElem?_eq_getElem hj.2⟩
      obtain ⟨z', hz', hza, hr⟩ := h.row j y hj.1 hy
      cases hz.symm.trans hz'
      have ya := hza.symm.trans za
      obtain ⟨-, -, h₃, h₄, -⟩ := hr ya
      exact ⟨j, hj.2, rfl, .inr ⟨hj.1, y, hy, ya, (image_place h₄ h hq (fun r e => h.holders j r y hj.1 hy e) h₃).1 zh⟩⟩
    · exact absurd zh ((h.shut x z hz za hout).2.2 q hq)

/-- **The O4 is legal** (S1 §63.1–9), towards a place of the current frame, or towards a place that outlives what the value rests on. -/
theorem Here.shift_legal (h : Here p α π st c) {i a j b : Nat} (hp : p.shifts i a j b) (hfar : (p.s.pframe b = some 1 ∧ (p.solo = true ∨ p.s.pframe a = some 1)) ∨ ∀ k < p.A.length, p.bears a k → EffAnchorOKC st.S (α k) (st.S.flat.pframe (π b))) :
    Legal c (.transfer (α i) (π a) (α j) (π b) : Demand Θf) st := by
  obtain ⟨⟨ha, hb, hua, hub⟩, ⟨hi, hj, hga, hgb⟩, hsh, hin, hbl, hap, hov, hal, -, hext⟩ := hp
  have hf := h.fit
  have hk := h.kernel
  have hia : st.S.flat.Usable (π a) := hf.usable h.live hua
  have hib : st.S.flat.Usable (π b) := hf.usable h.live hub
  have hlf : ∀ {q l : Nat}, l ∈ footprint p.P q → l < p.P.length ∧ isLeaf p.P l := fun hl => ⟨(mem_footprint.1 hl).1, (mem_footprint.1 hl).2.1⟩
  refine Movement.request hk h.lib ?_ (fun l hl => ?_) ⟨fun l _ => unsyncedF l, fun l _ => unsyncedF l⟩
  · refine ⟨⟨hia, hib⟩, ⟨_, hf.grounds hk (in_ext hext) ha hga⟩, ?_, hf.sameShape hk ha hb hsh, fun l hl => ?_, fun l hl => ?_, fun l hl => ⟨unpinnedF l, ?_⟩, fun q hq hg x hx _ => ?_, fun q hq hg x hx z r hz hh hgr => ?_, fun ho => ?_, fun k r r' z hz za zh hr hc l hl hlr => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hf.grounds hk (in_ext hext) hb hgb
      exact ⟨_, h₁, h₂, h₃⟩
    · obtain ⟨k, hk', rfl⟩ := (hf.region hk ha).1 hl
      rw [hf.init k (hlf hk').1 (hlf hk').2]; exact hin k hk'
    · obtain ⟨k, hk', rfl⟩ := (hf.region hk hb).1 hl
      rw [hf.init k (hlf hk').1 (hlf hk').2]; exact hbl k hk'
    · obtain ⟨k, hk', rfl⟩ := (hf.region hk ha).1 hl
      exact hf.pins k (hlf hk').1
    · obtain ⟨k, hk', rfl, hgk⟩ := hf.goes hk ha hq hg
      rcases hfar with ⟨hfar, hnear⟩ | hfar
      · rw [hf.frame (pframe_iff.1 hfar)]
        rcases hnear with hnear | hnear
        · exact (h.above hnear).anchor hk (carried_active hk hq hx)
        · rw [← hf.frame (pframe_iff.1 hnear), ← goes_frame hk hq hg]
          exact carried_ordered hk hq hx
      · obtain ⟨t, ht, rfl, hbt⟩ := hf.bearing hk' hx
        exact hfar t ht ⟨k, hk', hgk, hbt⟩
    · exfalso
      obtain ⟨z', g, hz', za, zo, -⟩ := anchor_active hk (carried_active hk hq hx)
      cases hz.symm.trans hz'
      have hur : st.S.flat.Usable r := by have := hk.1.1.2.holders _ z hz za; rw [hh] at this; exact this
      obtain ⟨k, hk', rfl, hgk⟩ := hf.goes hk ha hur hgr
      rcases inside_or p α (st.S.flat.effAnchor x) with ⟨t, ht, e⟩ | hout
      · obtain ⟨y, hy⟩ : ∃ y, p.A[t]? = some y := ⟨_, List.getElem?_eq_getElem ht.2⟩
        obtain ⟨z', hz', hza, hr⟩ := hf.row t y ht.1 hy
        rw [e] at hz; cases hz.symm.trans hz'
        have ya := hza.symm.trans za
        obtain ⟨-, h₂, h₃, h₄, -⟩ := hr ya
        have hy₀ := (image_place h₄ hf hk' (fun r e => hf.holders t r y ht.1 hy e) h₃).1 hh
        refine (hal.at ht.2 ht.1 hy ya hy₀).1 hgk ?_
        rw [h₂] at zo; exact Option.map_eq_none_iff.1 zo
      · exact (hf.shut _ z hz za hout).2.2 k hk' hh
    · obtain ⟨k, hk', e, hop⟩ := hf.ownedIn hk ha hib ho
      exact hap (hf.injP b hb k hk' e ▸ hop)
    · obtain ⟨r₀, rfl, hpr⟩ := (hf.part hk ha).1 hr
      rcases inside_or p α k with ⟨t, ht, rfl⟩ | hout
      · obtain ⟨y, hy⟩ : ∃ y, p.A[t]? = some y := ⟨_, List.getElem?_eq_getElem ht.2⟩
        obtain ⟨z', hz', hza, hr'⟩ := hf.row t y ht.1 hy
        cases hz.symm.trans hz'
        have ya := hza.symm.trans za
        obtain ⟨-, -, h₃, h₄, -, h₆⟩ := hr' ya
        have hy₀ := (image_place h₄ hf hpr.1 (fun r e => hf.holders t r y ht.1 hy e) h₃).1 zh
        obtain ⟨e₁, e₂⟩ := hf.corr hk ha hb _ r₀ (Nat.lt_succ_self _) hpr.1
        rw [e₁] at hc
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
        obtain ⟨l₀, hl₀, hl₁, rfl⟩ := (h₆ l).1 hl
        obtain ⟨l₁, e₃, hp₁⟩ := (hf.part hk (e₂ x hx)).1 hlr
        exact (hal.at ht.2 ht.1 hy ya hy₀).2 hpr x hx l₀ hl₀ (hf.injP l₀ hl₁ l₁ hp₁.1 e₃ ▸ hp₁)
      · exact (hf.shut k z hz za hout).2.2 r₀ hpr.1 zh
  · cases hc : Access.corr st.S.P (π a) (π b) l with
    | none => trivial
    | some l' => exact ⟨⟨fun h => absurd (ordinaryF l) h, fun h => absurd (ordinaryF l') h⟩, rfl⟩

/-! ## The pattern after the O4 -/

/-- The pattern after the O4 of `a` to `b`: the kernel effect, on the pattern. -/
def Pat.shift (p : Pat) (a b : Nat) : Pat := { p with
  P := (transferEff p.s a b).P
  A := (transferEff p.s a b).A
  I := (List.range p.P.length).map (transferEff p.s a b).I
  D := (List.range p.P.length).map (transferEff p.s a b).D }

theorem shift_len {a b : Nat} : (p.shift a b).P.length = p.P.length ∧ (p.shift a b).A.length = p.A.length := ⟨by simp [Pat.shift, transferEff, Pat.s], by simp [Pat.shift, transferEff, Pat.s]⟩

theorem getD_range {β : Type} {f : Nat → β} {n q : Nat} {d : β} (hq : q < n) : ((List.range n).map f).getD q d = f q := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]; rfl

/-- The image of a holder goes with the O4 as its role does. -/
theorem image_moves (hf : Fit p α π st.S c) (hk : KInvCA st.S) {a b : Nat} (ha : a < p.P.length) (hb : b < p.P.length) {h h' : Holder} (hl : ∀ r, h = .place r → r < p.P.length) (hi : Image π (st.S.view c).top h h') :
    (heldIn st.S.P (π a) h' ↔ heldIn p.P a h ∨ (∃ n, h = .frame n ∧ n ≠ 1 ∧ heldIn st.S.P (π a) h')) ∧ (heldIn p.P a h → Image π (st.S.view c).top (mvTo p.P a b h) (mvTo st.S.P (π a) (π b) h')) := by
  cases h with
  | frame n =>
    refine ⟨?_, fun h => h.elim⟩
    by_cases hn : n = 1
    · subst hn
      have hi : h' = .frame (st.S.view c).top := hi
      subst hi
      exact ⟨fun h => h.elim, fun h => h.elim id fun ⟨_, _, _, h⟩ => h⟩
    · exact ⟨fun h => .inr ⟨n, rfl, hn, h⟩, fun h => h.elim (fun h => h.elim) fun ⟨_, _, _, h⟩ => h⟩
  | place r =>
    have hi : h' = .place (π r) := hi
    subst hi
    have hr := hl r rfl
    have hiff : partOf st.S.P (π r) (π a) ↔ partOf p.P r a := (hf.part hk ha).trans ⟨fun ⟨k, e, hp⟩ => hf.injP r hr k hp.1 e ▸ hp, fun hp => ⟨r, rfl, hp⟩⟩
    refine ⟨⟨fun h => .inl (hiff.1 h), fun h => h.elim hiff.2 fun ⟨_, e, _⟩ => nomatch e⟩, fun hp => ?_⟩
    have hp : partOf p.P r a := hp
    obtain ⟨e₁, -⟩ := hf.corr hk ha hb _ r (Nat.lt_succ_self _) hr
    show Holder.place ((Access.corr st.S.P (π a) (π b) (π r)).getD (π b)) = .place (π ((Access.corr p.P a b r).getD b))
    rw [e₁]
    cases Access.corr p.P a b r <;> rfl

/-- **The state after an O4 on roles contains the pattern after it** (S1 §63, effect), and the contents are at the corresponding leaves. -/
theorem Here.shift (h : Here p α π st c) {i a j b : Nat} (hp : p.shifts i a j b) (hs : Succ c (.transfer (α i) (π a) (α j) (π b) : Demand Θf) st o w st') :
    w = (.normal, none) ∧ Here (p.shift a b) α π st' c ∧ (∀ k ∈ footprint p.P a, ∀ l, Access.corr p.P a b k = some l → st'.V (π l) = st.V (π k)) ∧ (∀ k ∈ footprint p.P a, st'.V (π k) = none) ∧
      ∀ l, (∀ k ∈ footprint p.P a, l ≠ π k) → (∀ k ∈ footprint p.P b, l ≠ π k) → st'.V l = st.V l := by
  obtain ⟨⟨ha, hb, hua, hub⟩, ⟨hi, hj, hga, hgb⟩, hsh, hin, hbl, hap, hov, hal, hnear, hext⟩ := hp
  have hf := h.fit
  have hk := h.kernel
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨hk', hL', htop, hfr, hlv, hab, hst⟩ := h.next hs trivial
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (transferEff (st.S.view c) (π a) (π b)) := hS
  have hV := (succ_transfer hk hs).1
  have hreg := fun {q l} (hq : q < p.P.length) => hf.region hk hq (l := l)
  refine ⟨hs.2.2.2.2.2, ⟨?_, hk', hL', hlv, hab, hst.1, ⟨hst.2.1.1, fun hb r hr x hx => ?_⟩, hst.2.2⟩, fun k hk₁ l hl => ?_, fun k hk₁ => hV.2.1 _ ((hreg ha).2 ⟨k, hk₁, rfl⟩), fun l h₁ h₂ => hV.2.2 l (fun hl => ?_) fun hl => ?_⟩
  rotate_left
  · obtain ⟨y, hy, ya⟩ := hst.2.1.2 hb r hr x hx
    exact ⟨_, by rw [hS]; exact (transfer_A_get (st.S.view c) _ _ x).trans (by rw [show (st.S.view c).A[x]? = some y from hy]; rfl), by dsimp only; split <;> exact ya⟩
  · refine hV.1 _ ((hreg ha).2 ⟨k, hk₁, rfl⟩) _ ?_
    rw [(hf.corr hk ha hb _ k (Nat.lt_succ_self _) (region_lt hk₁)).1, hl]; rfl
  · obtain ⟨k, hk₁, rfl⟩ := (hreg ha).1 hl; exact h₁ k hk₁ rfl
  · obtain ⟨k, hk₁, rfl⟩ := (hreg hb).1 hl; exact h₂ k hk₁ rfl
  · obtain ⟨lp, la⟩ := shift_len (p := p) (a := a) (b := b)
    have hSP : ∀ q : Nat, st'.S.P[q]? = (st.S.P[q]?).map fun pl => if heldIn st.S.P (π a) pl.owner then { pl with owner := mvTo st.S.P (π a) (π b) pl.owner } else pl := fun q => by rw [hS]; exact transfer_P_get (st.S.view c) _ _ q
    have hSA : ∀ q : Nat, st'.S.A[q]? = (st.S.A[q]?).map fun y => if heldIn st.S.P (π a) y.holder then { y with holder := mvTo st.S.P (π a) (π b) y.holder } else y := fun q => by rw [hS]; exact transfer_A_get (st.S.view c) _ _ q
    have hPP : ∀ q : Nat, (p.shift a b).P[q]? = (p.P[q]?).map fun pl => if heldIn p.P a pl.owner then { pl with owner := mvTo p.P a b pl.owner } else pl := fun q => transfer_P_get p.s a b q
    have hPA : ∀ q : Nat, (p.shift a b).A[q]? = (p.A[q]?).map fun y => if heldIn p.P a y.holder then { y with holder := mvTo p.P a b y.holder } else y := fun q => transfer_A_get p.s a b q
    have hlenA : st'.S.A.length = st.S.A.length := by rw [hS]; simp [SC.set, transferEff, SC.view]; rfl
    have hlenP : st'.S.P.length = st.S.P.length := by rw [hS]; simp [SC.set, transferEff, SC.view]; rfl
    have hpar : ∀ q, parentOf st'.S.P q = parentOf st.S.P q := fun q => by
      unfold parentOf; rw [hSP]; cases st.S.P[q]? with
      | none => rfl
      | some pl => simp only [Option.map_some, Option.bind_some]; split <;> rfl
    have hparP : ∀ q, parentOf (p.shift a b).P q = parentOf p.P q := fun q => by
      unfold parentOf; rw [hPP]; cases p.P[q]? with
      | none => rfl
      | some pl => simp only [Option.map_some, Option.bind_some]; split <;> rfl
    have hchP : ∀ r, chain (parentOf (p.shift a b).P) r = chain (parentOf p.P) r := fun r => chain_congr fun q _ => hparP q
    have hpart : ∀ r q, partOf (p.shift a b).P r q ↔ partOf p.P r q := fun r q => by unfold partOf; rw [lp, hchP]
    have hleaf : ∀ q, isLeaf (p.shift a b).P q ↔ isLeaf p.P q := fun q => by unfold isLeaf; rw [lp]; simp only [hparP]
    have hin' : ∀ i, (p.shift a b).Inner i ↔ p.Inner i := fun i => by unfold Pat.Inner; rw [la]; exact Iff.rfl
    have lent : ∀ {i}, p.Lent i → (p.shift a b).Lent i := fun {i} hl => by
      refine ⟨hl.1, ?_⟩
      have h₁ := hl.2
      rw [hPA]
      cases hy : p.A[i]? with
      | none => rw [hy] at h₁; exact h₁
      | some y =>
        rw [hy] at h₁
        obtain ⟨k₁, n, k₂, k₃⟩ := h₁
        cases hh : y.holder with
        | place => rw [hh] at k₂; cases k₂
        | frame f =>
          have : ¬ heldIn p.P a y.holder := by rw [hh]; exact id
          simp only [Option.map_some, ite_eq_right this]
          exact ⟨k₁, n, k₂, k₃⟩
    have husb : ∀ q, st'.S.flat.Usable q → st.S.flat.Usable q := fun q hq => by
      have : (transferEff st.S.flat (π a) (π b)).Usable q := by rw [hS] at hq; exact hq
      exact transfer_usable_back hw (hf.usable h.live hua) this
    have husf : ∀ q, st.S.flat.Usable q → ¬ OwnedIn st.S.P (π a) q → st'.S.flat.Usable q ∧ st'.S.flat.pframe q = st.S.flat.pframe q := fun q hq hn => by
      have h₁ : (transferEff st.S.flat (π a) (π b)).Usable q := usable_stays hq hn
      obtain ⟨g, hg, -⟩ := hq.frameOf
      have h₂ := frame_stays (src := π a) (dst := π b) hg hn
      rw [hS]
      exact ⟨h₁, (pframe_iff.2 (show FrameOf (transferEff st.S.flat (π a) (π b)) q g from h₂) : _).trans (pframe_iff.2 hg).symm⟩
    -- the holder of an authority that is no role does not move
    have still : ∀ {h : Holder}, (∀ q < p.P.length, h ≠ .place (π q)) → ¬ heldIn st.S.P (π a) h := fun {h} hn hh => by
      cases h with
      | frame => exact hh
      | place r => obtain ⟨k, rfl, hp⟩ := (hf.part hk ha).1 hh; exact hn k hp.1 rfl
    exact {
      down := ⟨fun i x hx => hf.down.1 i x (by
          unfold S3.org at hx ⊢
          rw [show (p.shift a b).s.A[i]? = (p.shift a b).A[i]? from rfl, hPA] at hx
          show (p.A[i]?).bind _ = _
          cases hi' : p.A[i]? with
          | none => rw [hi'] at hx; cases hx
          | some y => rw [hi'] at hx; simp only [Option.map_some, Option.bind_some] at hx ⊢; split at hx <;> exact hx), fun q r hr => hf.down.2 q r (by rw [← hparP]; exact hr)⟩
      lenA := by rw [la, hlenA]; exact hf.lenA
      injA := by rw [la]; exact hf.injA
      lenP := by rw [lp, hlenP]; exact hf.lenP
      injP := by rw [lp]; exact hf.injP
      extern := fun i hi => by
        obtain ⟨h₁, y, hy, ya⟩ := hf.extern i hi
        refine ⟨by rw [la]; exact h₁, _, by show st'.S.A[_]? = _; rw [hSA, show st.S.A[α i]? = some y from hy]; rfl, ?_⟩
        dsimp only; split <;> exact ya
      base := fun hb o ho i hi => by
        have e : st'.S.flat.ancs = st.S.flat.ancs := ancs_same fun b => by
          show (st'.S.A[b]?).bind _ = (st.S.A[b]?).bind _
          rw [hSA b]
          cases st.S.A[b]? with
          | none => rfl
          | some y => simp only [Option.map_some, Option.bind_some]; split <;> rfl
        rw [e]; exact hf.base hb o ho i ((hin' i).1 hi)
      row := by
        intro i y' hi hy'
        rw [hPA] at hy'
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
        obtain ⟨z, hz, hza, hr⟩ := hf.row i y hi hy
        refine ⟨_, by rw [hSA, hz]; rfl, by dsimp only; split <;> split <;> exact hza, fun ya => ?_⟩
        dsimp only at ya ⊢
        have ya : y.active = true := by split at ya <;> exact ya
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr ya
        obtain ⟨h₇, h₈⟩ := image_moves hf hk ha hb (fun r e => hf.holders i r y hi hy e) h₄
        have h₇ : heldIn st.S.P (π a) z.holder ↔ heldIn p.P a y.holder := h₇.trans ⟨fun h => h.elim id fun ⟨n, e, hn, h⟩ => ((h₃ n e).elim (fun e => absurd e hn) fun ⟨_, f, e⟩ => by rw [e] at h; exact h.elim), .inl⟩
        rw [htop, la, lp]
        by_cases e : heldIn p.P a y.holder
        · rw [ite_eq_left e, ite_eq_left (h₇.2 e)]
          refine ⟨h₁, h₂, fun n hn => ?_, h₈ e, h₅, h₆⟩
          cases hh : y.holder with
          | frame => rw [hh] at e; exact e.elim
          | place => rw [hh] at hn; cases hn
        · rw [ite_eq_right e, ite_eq_right (fun h => e (h₇.1 h))]; exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
      spot := by
        intro q r' hr'
        rw [hPP] at hr'
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hr'
        obtain ⟨z, hz, h₁, h₂, h₃, h₄⟩ := hf.spot q r hr
        obtain ⟨h₇, h₈⟩ := image_moves hf hk ha hb (fun o' e => hf.owners q o' r hr e) h₂
        have hdd : st'.S.dead (π q) = (p.shift a b).s.dead q := by rw [hS]; exact h₃
        have hnm : (∃ n, r.owner = .frame n ∧ n ≠ 1) → ¬ heldIn st.S.P (π a) z.owner := fun hn => still (h₄ hn).2.2
        have h₇ : heldIn st.S.P (π a) z.owner ↔ heldIn p.P a r.owner := h₇.trans ⟨fun h => h.elim id fun ⟨n, e, hn, h⟩ => absurd h (hnm ⟨n, e, hn⟩), .inl⟩
        refine ⟨_, by rw [hSP, hz]; rfl, ?_, ?_, hdd, fun hn => ?_⟩ <;> dsimp only
        · by_cases e : heldIn p.P a r.owner
          · rw [ite_eq_left e, ite_eq_left (h₇.2 e)]; exact h₁.same rfl rfl (fun n hn => by rw [hn] at e; exact e.elim) (show List.length (List.map _ _) = _ from List.length_map _)
          · rw [ite_eq_right e, ite_eq_right (fun h => e (h₇.1 h))]; exact h₁.same rfl rfl (fun _ h => h) (show List.length (List.map _ _) = _ from List.length_map _)
        · rw [htop]
          by_cases e : heldIn p.P a r.owner
          · rw [ite_eq_left e, ite_eq_left (h₇.2 e)]; exact h₈ e
          · rw [ite_eq_right e, ite_eq_right (fun h => e (h₇.1 h))]; exact h₂
        · have e : ¬ heldIn p.P a r.owner := fun e => by
            obtain ⟨n, hn, -⟩ := hn
            rw [ite_eq_left e] at hn
            cases ho : r.owner with
            | frame => rw [ho] at e; exact e
            | place => rw [ho] at hn; cases hn
          rw [ite_eq_right e] at hn
          rw [ite_eq_right (fun h => e (h₇.1 h)), htop, lp]
          obtain ⟨h₅, h₆, h₉⟩ := h₄ hn
          have hno : ¬ OwnedIn st.S.P (π a) (π q) := fun ho => by
            cases ho with
            | direct k₁ k₂ k₃ => cases hz.symm.trans k₁; obtain ⟨t, rfl, hp⟩ := (hf.part hk ha).1 k₃; exact h₉ t hp.1 k₂
            | @step _ u _ k₁ k₂ k₃ =>
              cases hz.symm.trans k₁
              have hut : st.S.flat.Usable u := by
                cases h₅ with
                | frame m₁ _ m₂ => cases (show st.S.P[π q]? = _ from m₁).symm.trans hz; rw [k₂] at m₂; cases m₂
                | place m₁ _ m₂ m₃ => cases (show st.S.P[π q]? = _ from m₁).symm.trans hz; rw [k₂] at m₂; cases m₂; exact m₃
              obtain ⟨t, ht, rfl, -⟩ := hf.ownedIn hk ha hut k₃
              exact h₉ t ht k₂
          obtain ⟨m₁, m₂⟩ := husf _ h₅ hno
          exact ⟨m₁, by rw [m₂]; exact h₆, h₉⟩
      owners := by
        intro q o' r' hr' ho'
        rw [hPP] at hr'
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hr'
        rw [lp]
        split at ho'
        · rename_i e
          cases ho : r.owner with
          | frame => rw [ho] at e; exact e.elim
          | place t =>
            have ho' : mvTo p.P a b r.owner = .place o' := ho'
            rw [ho] at ho'
            cases ho'
            cases hc : Access.corr p.P a b t with
            | none => exact hb
            | some x => exact (hf.corr hk ha hb _ t (Nat.lt_succ_self _) (hf.owners q t r hr ho)).2 x hc
        · exact hf.owners q o' r hr ho'
      holders := by
        intro i q y' hi hy' hh
        rw [hPA] at hy'
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
        rw [lp]
        split at hh
        · rename_i e
          cases ho : y.holder with
          | frame => rw [ho] at e; exact e.elim
          | place t =>
            have hh : mvTo p.P a b y.holder = .place q := hh
            rw [ho] at hh
            cases hh
            cases hc : Access.corr p.P a b t with
            | none => exact hb
            | some x => exact (hf.corr hk ha hb _ t (Nat.lt_succ_self _) (hf.holders i t y hi hy ho)).2 x hc
        · exact hf.holders i q y hi hy hh
      kids := fun r q hq hr => by rw [lp] at hq ⊢; rw [hpar] at hr; exact hf.kids r q hq hr
      order := fun q r t h₁ h₂ => by rw [hparP] at h₁ h₂; exact hf.order q r t h₁ h₂
      init := by
        intro q hq hl
        rw [lp] at hq
        rw [show (p.shift a b).s.I q = (transferEff p.s a b).I q from getD_range hq, hS]
        show (if π q ∈ footprint st.S.P (π b) then InitSt.init else if π q ∈ footprint st.S.P (π a) then .moved else st.S.I (π q)) = if q ∈ footprint p.P b then .init else if q ∈ footprint p.P a then .moved else p.s.I q
        have hm : ∀ {t}, t < p.P.length → (π q ∈ footprint st.S.P (π t) ↔ q ∈ footprint p.P t) := fun ht => (hreg ht).trans ⟨fun ⟨k, h₁, h₂⟩ => hf.injP k (region_lt h₁) q hq h₂ ▸ h₁, fun h => ⟨q, h, rfl⟩⟩
        simp only [hm ha, hm hb, hf.init q hq ((hleaf q).1 hl)]
      deps := by
        intro q hq
        rw [lp] at hq; rw [la]
        obtain ⟨h₁, h₂⟩ := hf.deps q hq
        have hpD : (p.shift a b).s.D q = (transferEff p.s a b).D q := getD_range hq
        have hSD : st'.S.D (π q) = (transferEff (st.S.view c) (π a) (π b)).D (π q) := by rw [hS]; rfl
        have hpm : ∀ x, x ∈ (transferEff p.s a b).D q ↔ ¬ partOf p.P q a ∧ (x ∈ p.s.D q ∨ ∃ r, partOf p.P r a ∧ Access.corr p.P a b r = some q ∧ x ∈ p.s.D r) := fun x => by
          show (x ∈ if partOf p.P q a then [] else p.s.D q ++ movedTo p.s a b q) ↔ _
          by_cases e : partOf p.P q a
          · simp [e]
          · simp only [e, ite_false, List.mem_append, not_false_eq_true, true_and]; exact or_congr Iff.rfl PreservationAux.mem_movedTo'
        have hiff : partOf st.S.P (π q) (π a) ↔ partOf p.P q a := (hf.part hk ha).trans ⟨fun ⟨k, e, hp⟩ => hf.injP q hq k hp.1 e ▸ hp, fun hp => ⟨q, rfl, hp⟩⟩
        refine ⟨fun x => ?_, fun x hx => ?_⟩
        · rw [(succ_transfer hk hs).2.2.2, hpD, hiff]
          constructor
          · rintro ⟨hn, hx | ⟨r, hr, hc, hx⟩⟩
            · obtain ⟨k, hk₁, rfl⟩ := (h₁ x).1 hx
              exact ⟨k, (hpm k).2 ⟨hn, .inl hk₁⟩, rfl⟩
            · obtain ⟨r, rfl, hp⟩ := (hf.part hk ha).1 hr
              obtain ⟨e₁, e₂⟩ := hf.corr hk ha hb _ r (Nat.lt_succ_self _) hp.1
              rw [e₁] at hc
              obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 hc
              have := hf.injP t (e₂ t ht) q hq e
              subst this
              obtain ⟨k, hk₁, rfl⟩ := ((hf.deps r hp.1).1 x).1 hx
              exact ⟨k, (hpm k).2 ⟨hn, .inr ⟨r, hp, ht, hk₁⟩⟩, rfl⟩
          · rintro ⟨k, hk₁, rfl⟩
            obtain ⟨hn, hx | ⟨r, hr, hc, hx⟩⟩ := (hpm k).1 hk₁
            · exact ⟨hn, .inl ((h₁ _).2 ⟨k, hx, rfl⟩)⟩
            · exact ⟨hn, .inr ⟨π r, (hf.part hk ha).2 ⟨r, rfl, hr⟩, by rw [(hf.corr hk ha hb _ r (Nat.lt_succ_self _) hr.1).1, hc]; rfl, ((hf.deps r hr.1).1 _).2 ⟨k, hx, rfl⟩⟩⟩
        · rw [hpD] at hx
          obtain ⟨-, hx | ⟨r, hr, -, hx⟩⟩ := (hpm x).1 hx
          · exact h₂ x hx
          · exact (hf.deps r hr.1).2 x hx
      pins := by
        rw [lp]
        intro q hq
        have : st'.S.flat.pin (π q) = st.S.flat.pin (π q) := by rw [hS]; rfl
        rw [this]; exact hf.pins q hq
      shut := by
        intro b' y' hy' ya hn
        rw [hSA] at hy'
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
        have ya : y.active = true := by split at ya <;> exact ya
        obtain ⟨h₁, h₂, h₃⟩ := hf.shut b' y hy ya fun i hi => hn i ((hin' i).2 hi)
        rw [ite_eq_right (still h₃), htop, lp]
        exact ⟨fun x hx i hi e => lent (h₁ x hx i ((hin' i).1 hi) e), h₂, h₃⟩
      apart := by
        intro r z' hz' hn
        rw [hSP] at hz'
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hz'
        rw [lp] at hn ⊢
        obtain ⟨h₁, h₂, h₃⟩ := hf.apart r z hz hn
        rw [ite_eq_right (still h₂), htop]
        refine ⟨h₁, h₂, fun x hx i hi e => lent (h₃ x ?_ i ((hin' i).1 hi) e)⟩
        obtain ⟨-, hx | ⟨t, ht, hc, -⟩⟩ := ((succ_transfer hk hs).2.2.2 r x).1 hx
        · exact hx
        · obtain ⟨t, rfl, hp⟩ := (hf.part hk ha).1 ht
          rw [(hf.corr hk ha hb _ t (Nat.lt_succ_self _) hp.1).1] at hc
          obtain ⟨u, hu', e⟩ := Option.map_eq_some_iff.1 hc
          exact absurd e.symm (hn u ((hf.corr hk ha hb _ t (Nat.lt_succ_self _) hp.1).2 u hu')) }

end

end Ern.Corpus.ControlFlow.Roles
