import Ern.ControlFlow.Abandonment
import Ern.ControlFlow.Boarding

/-!
# The committed suffix of a launch, in the state (B7.3–5, B7.7; S1 §60, §62; S2 C4, C5)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.2.5, B7.3, B7.4; `specs/ERN_Memory_Model_Specification_v0.1.md`, §43, §60, §62.

From the boundary of a launch, up to the last O3 that the creator owes for it:

* `Swayed`: what a provider needs so that a fresh O1 on its place is legal once the reservations that are still due have ended;
* `Casting`: the invariant of the suffix, indexed by what remains: the reservations to end, the accesses to acquire, the reservations to yield, and what has been acquired;
* `casting_release`, `casting_derive`: each own request is legal at its turn, and gives the next position;
* `casting_foreign`: a step of another context keeps the position, at any point of the suffix, if it attaches nothing to what the creator keeps for itself (P4);
* `casting_witness`: the same after the publication, up to the O3 of each kept witness.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **The provider `a` gives `Modify` on the place `p` as soon as the reservations `R` have ended** (B7.3; S1 §43, §60): the frame `f` holds it, with its own mode `Modify`, it covers the place, and each active derivative of it that covers a leaf of this place is one of these reservations. Nothing is said of its present effective mode.

`firm`: it is a root authority of the frame, or the frames of this context hold each active derivative of it: no other context ends it. -/
structure Swayed (S : SC) (c f : Nat) (R : List Nat) (a p : Nat) : Prop where
  get : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l ∈ region S p, l ∈ y.footprint
  clear : ∀ l ∈ region S p, ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.active = true → a ∈ S.flat.ancs j → l ∈ z.footprint → j ∈ R
  firm : (∀ y, S.A[a]? = some y → y.origin = none) ∨ Secluded S c a
  place : p < S.P.length

section
variable {S : SC} {c f a p : Nat} {R : List Nat}

/-- Without remaining reservation, the provider has its own mode on each leaf (S1 §43). -/
theorem Swayed.effective (h : Swayed S c f [] a p) : ∀ l ∈ region S p, effective S.flat a l = some .modify := fun l hl => by
  obtain ⟨y, hy, ya, ym, -, hc⟩ := h.get
  rw [effective_eq (s := S.flat) hy ya (hc l hl), ym]
  have : descModes S.flat a l = [] := by
    unfold descModes
    rw [List.filterMap_eq_nil_iff]
    intro j _
    cases hz : S.flat.A[j]? with
    | none => rfl
    | some z =>
      refine ite_eq_right fun hj => ?_
      exact absurd (h.clear l hl j z hz hj.1 hj.2.2 hj.2.1) List.not_mem_nil
  rw [this]; rfl

/-- **The fresh O1 is legal once the reservations have ended** (S1 §60.1–3), in either mode. -/
theorem Swayed.derives (hk : KInvCA S) (h : Swayed S c f [] a p) (ht : (S.view c).top = f) (m : Mode) : DerivePre (S.view c) a (region S p) m := by
  obtain ⟨y, hy, ya, ym, yh, hcov⟩ := h.get
  have hw : WF3 S.flat := hk.1.1.2
  have hx : (S.view c).ExercisableAt a m := .base hy ya (by rw [ym]; cases m <;> decide) (by rw [yh, ht])
  have hlive : S.Live c := by
    refine SC.live_of_top_mem ?_
    have := hw.holders a y hy ya
    rw [yh] at this; rw [ht]; exact this
  refine ⟨⟨y, hy, ya⟩, hx, fun x hm => I2.ancs_active hk.1.2.1.1.2.1 ⟨y, hy, ya⟩ x hm, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun b _ => ?_, ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := mem_footprint.1 hl; exact ⟨h₁, h₂⟩
  · unfold S3.afp; rw [show (S.view c).A[a]? = some y from hy]; exact hcov l hl
  · rw [show Access.effective (S.view c) a l = _ from h.effective l hl]; cases m <;> decide
  · cases hz : (S.view c).A[b]? with
    | none => trivial
    | some z =>
      intro za hn ⟨l, hl, hlz⟩
      exfalso
      have hne : a ≠ b := fun e => hn (by rw [e]; exact .head _)
      have hz : S.A[b]? = some z := hz
      by_cases hd : a ∈ S.flat.ancs b
      · exact absurd (h.clear l hl b z hz za hd hlz) List.not_mem_nil
      · have := (hk.1.2.1.1.1 a b y z l hne hy hz ya za (hcov l hl) hlz hd fun h => hn (.tail _ h)).1
        rw [ym] at this; cases this
  · exact (SC.mem_view_F hlive).2 (SC.mem_frames_of (c := c) (by
      cases e : S.stk c with
      | nil => exact absurd e (hk.1.1.1.nonempty c hlive)
      | cons g l => rw [SC.view_top e]; exact .head _))

end

/-- **A root authority that a frame of `c` holds goes through each step of another context** (S1 §70; B7.2.2): an O13 frees a storage that a place owns, and this authority covers places of the frame only. -/
theorem foreign_root {a c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {x f : Nat} {y : Authority} (hy : st.S.A[x]? = some y) (ya : y.active = true) (yo : y.origin = none) (yh : y.holder = .frame f) (hf : f ∈ st.S.stk c) :
    ∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder := by
  refine (foreign_held hk hs hac hy ya yh hf).resolve_right ?_
  rintro ⟨-, p, b, g, rfl, ⟨l, hl, hfr⟩, -, -⟩
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨hll, hlf⟩ := hw.footprints x y hy l hl
  obtain ⟨x', z, r, hx', hz, zo, hr, hpr, -⟩ := hw.rootChain x y l hy hl hlf
  have hxx : x' = x := by
    rcases hx' with h | h
    · exact h
    · have : st.S.flat.ancs x = [] := chain_none (by unfold S3.org; rw [show st.S.flat.A[x]? = some y from hy]; exact yo)
      rw [this] at h; cases h
  subst hxx
  cases hy.symm.trans hz
  obtain ⟨pr, hprr, hh⟩ := hk.2.1 x' y l r hy yo hl hr hpr
  rw [yh] at hh
  have hown : OwnedRoot (st.S.view a) p := ((kout_ok hs.1 hs.2.2.1).1 : FreePre Θ.ks.toK (st.S.view a) p b).ownedRoot
  unfold OwnedRoot at hown
  cases hpp : (st.S.view a).P[p]? with
  | none => rw [hpp] at hown; exact hown
  | some pp =>
    rw [hpp] at hown
    have hpp : st.S.P[p]? = some pp := hpp
    obtain ⟨o, ho⟩ : ∃ o, pp.owner = .place o := by
      have := hown.2
      cases h : pp.owner with
      | place o => exact ⟨o, rfl⟩
      | frame g => rw [h] at this; cases this
    rcases hfr with hlp | hlo
    · -- `p` and the root place of the leaf are roots with a common part
      obtain ⟨pl, pr', h₁, h₂, h₃⟩ := hw.ownerOf hpr
      obtain ⟨pl', pp', g₁, g₂, g₃⟩ := hw.ownerOf hlp
      cases (show st.S.P[r]? = _ from h₂).symm.trans hprr
      cases (show st.S.P[p]? = _ from g₂).symm.trans hpp
      cases h₁.symm.trans g₁
      rw [h₃, ← hh] at g₃; rw [ho] at g₃; cases g₃
    · obtain ⟨pl, pr', h₁, h₂, h₃⟩ := hw.ownerOf hpr
      cases (show st.S.P[r]? = _ from h₂).symm.trans hprr
      cases hlo with
      | direct g₁ g₂ => cases h₁.symm.trans g₁; rw [h₃, ← hh] at g₂; cases g₂
      | step g₁ g₂ => cases h₁.symm.trans g₁; rw [h₃, ← hh] at g₂; cases g₂

section
variable {c f a p : Nat} {R R' : List Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- A step that keeps the provider, and adds no active derivative of it on the place, keeps what it gives; a reservation that has ended is not due any more. -/
theorem swayed_step {b : Nat} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ b d st o w st') (h : Swayed st.S c f R a p)
    (hkeep : ∀ y, st.S.A[a]? = some y → ∃ z, st'.S.A[a]? = some z ∧ z.active = true ∧ z.holder = y.holder)
    (hnew : ∀ l ∈ region st.S p, ∀ (j : Nat) (z : Authority), st.S.A.length ≤ j → st'.S.A[j]? = some z → z.active = true → a ∈ st'.S.flat.ancs j → l ∈ z.footprint → False)
    (hold : ∀ j ∈ R, st'.S.flat.Active j → j ∈ R') (hfirm : Secluded st.S c a → Secluded st'.S c a) : Swayed st'.S c f R' a p := by
  obtain ⟨y, hy, ya, ym, yh, hcov⟩ := h.get
  obtain ⟨z, hz, za, zh⟩ := hkeep y hy
  have hsv := succ_auth hs hy hz za
  have hreg := succ_region hk hs h.place
  refine ⟨⟨z, hz, za, hsv.mode.trans ym, zh.trans yh, fun l hl => ?_⟩, fun l hl j x hx xa ha hlx => ?_, ?_, Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩
  · rw [hsv.footprint]; exact hcov l ((hreg l).1 hl)
  · have hl := (hreg l).1 hl
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · obtain ⟨x₀, hx₀, xa₀⟩ := active_before hs hj ⟨x, hx, xa⟩
      rw [ancs_survive hk hk' hs hj ⟨x, hx, xa⟩] at ha
      have hsx := succ_auth hs hx₀ hx xa
      exact hold j (h.clear l hl j x₀ hx₀ xa₀ (List.mem_filter.1 ha).1 (by rw [← hsx.footprint]; exact hlx)) ⟨x, hx, xa⟩
    · exact (hnew l hl j x hj hx xa ha hlx).elim
  · rcases h.firm with h | h
    · refine .inl fun z' hz' => ?_
      cases hz.symm.trans hz'
      rcases hsv.origin with e | ⟨-, -, hn, -⟩
      · exact e.trans (h y hy)
      · exact absurd (h y hy) hn
    · exact .inr (hfirm h)

/-- **A step of another context keeps what the provider gives** (B7.2.5; B7.3): it reaches neither the provider, that a frame of `c` holds, nor a derivative of it on this place, since the only ones are reservations of the same frame. So it adds none. -/
theorem swayed_foreign {b : Nat} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ b d st o w st') (hbc : b ≠ c) (h : Swayed st.S c f R a p) (hf : f ∈ st.S.stk c) (hR : ∀ r ∈ R, ∀ z, st.S.A[r]? = some z → z.holder = .frame f) : Swayed st'.S c f R a p := by
  obtain ⟨y, hy, ya, -, yh, hcov⟩ := h.get
  have hself : ∀ {m : Mode}, ∀ {s : Nat} {z : Authority}, st.S.A[s]? = some z → z.holder = .frame f → ¬ (st.S.view b).ExercisableAt s m := fun {m s z} hz zh hx => by
    cases hx with
    | base hz' _ _ hh =>
      cases (show st.S.A[s]? = _ from hz').symm.trans hz
      rw [zh] at hh
      have hl := SC.live_of_top_mem (s := st.S) (c := b) (by cases hh; exact SC.mem_frames_of hf)
      have hm : f ∈ st.S.stk b := by
        cases e : st.S.stk b with
        | nil => exact absurd e (hk.1.1.1.nonempty b hl)
        | cons g l => rw [SC.view_top e] at hh; cases hh; exact .head _
      exact hbc (ReparentAux.stk_unique hk.1.1.1.nodup hm hf)
    | held hz' _ _ hh => cases (show st.S.A[s]? = _ from hz').symm.trans hz; rw [zh] at hh; cases hh
  refine swayed_step hk hk' hs h (fun y' hy' => ?_) (fun l hl j z hj hz za ha hlz => ?_) (fun j hj _ => hj) (secluded_step hk hk' hs hbc)
  · cases hy.symm.trans hy'
    rcases h.firm with hr | hsec
    · exact foreign_root hk hs (Ne.symm hbc) hy ya (hr y hy) yh hf
    · have := secluded_step hk hk' hs hbc hsec
      obtain ⟨z, g, hz, za, zh, hg⟩ := this.held
      refine ⟨z, hz, za, ?_⟩
      rcases foreign_held hk hs (Ne.symm hbc) hy ya yh hf with ⟨z', hz', -, h⟩ | ⟨hn, -⟩
      · cases hz.symm.trans hz'; exact h
      · exact absurd ⟨z, hz, za⟩ hn
  · rcases succ_new hs hj hz with ho | ⟨s, ho, hsrc, -, -⟩
    · have : st'.S.flat.ancs j = [] := chain_none (by unfold S3.org; rw [show st'.S.flat.A[j]? = some z from hz]; exact ho)
      rw [this] at ha; cases ha
    · -- the origin of the new authority is the provider, or a derivative of it on this place
      obtain ⟨x, hx, -, hsub, hact⟩ := hk'.1.2.1.1.2.1 j z s hz ho
      have hsl : s < st.S.A.length := by
        rcases hsrc with ⟨m, h⟩ | ⟨_, _, _, h⟩
        · cases h with
          | base h₁ => exact lt_of_getElem? (show st.S.A[s]? = _ from h₁)
          | held h₁ => exact lt_of_getElem? (show st.S.A[s]? = _ from h₁)
        · obtain ⟨_, y₀, h₁, -⟩ := guardOf_stored h; exact lt_of_getElem? h₁
      have hanc : st'.S.flat.ancs j = s :: st'.S.flat.ancs s := chain_cons (by unfold S3.org; rw [show st'.S.flat.A[j]? = some z from hz]; exact ho) (Nat.lt_of_lt_of_le hsl hj)
      obtain ⟨x₀, hx₀, xa₀⟩ := active_before hs hsl ⟨x, hx, hact za⟩
      have hsx := succ_auth hs hx₀ hx (hact za)
      have hheld : ∃ z, st.S.A[s]? = some z ∧ z.holder = .frame f := by
        rw [hanc] at ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨y, hy, yh⟩
        · rw [ancs_survive hk hk' hs hsl ⟨x, hx, hact za⟩] at ha
          have := h.clear l hl s x₀ hx₀ xa₀ (List.mem_filter.1 ha).1 (by rw [← hsx.footprint]; exact hsub l hlz)
          exact ⟨x₀, hx₀, hR s this x₀ hx₀⟩
      obtain ⟨z₀, hz₀, zh₀⟩ := hheld
      rcases hsrc with ⟨m, h⟩ | ⟨_, _, _, h⟩
      · exact hself hz₀ zh₀ h
      · obtain ⟨_, y₀, h₁, -, h₂, h₃⟩ := guardOf_stored h
        cases hz₀.symm.trans h₁
        rw [zh₀] at h₃; cases h₃

/-- The own O3 of a due reservation leaves one obstacle less to each provider (B7.3, step 3). -/
theorem swayed_release {r q : Nat} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c (.release r : Demand Θ) st o w st') (hr : Outstanding st.S f r q) (h : Swayed st.S c f (r :: R) a p) : Swayed st'.S c f R a p := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨_, ⟨y, hy, ya, yo, yh, ym, -⟩, -⟩ := hr.held
  have hA : st'.S.A = st.S.A.set r { y with active := false } := by rw [hS]; exact congrArg S3.A (releaseEff_eq (s := st.S.view c) hy)
  obtain ⟨ya₀, hya₀, -, ym₀, -, -⟩ := h.get
  have hne : r ≠ a := fun e => by subst e; cases hy.symm.trans hya₀; rw [ym] at ym₀; cases ym₀
  refine swayed_step hk hk' hs h (fun y' hy' => ⟨y', by rw [hA, List.getElem?_set_ne hne]; exact hy', ?_, rfl⟩) (fun l hl j z hj hz _ _ _ => ?_) (fun j hj ha => ?_) (fun hsec => ?_)
  · obtain ⟨y₁, hy₁, ya₁, -⟩ := h.get; cases hy'.symm.trans hy₁; exact ya₁
  · have := lt_of_getElem? hz; rw [hA, List.length_set] at this; omega
  · refine (List.mem_cons.1 hj).resolve_left fun e => ?_
    subst e
    obtain ⟨z, hz, za⟩ := ha
    have hz : st'.S.A[j]? = some z := hz
    rw [hA, List.getElem?_set_self (lt_of_getElem? hy)] at hz; cases hz; cases za
  · obtain ⟨y₁, hy₁, ya₁, -⟩ := h.get
    exact secluded_own hk hk' hs hsec id ⟨y₁, by show st'.S.A[a]? = _; rw [hA, List.getElem?_set_ne hne]; exact hy₁, ya₁⟩

/-- The own fresh O1 on a place that has no common leaf keeps what another operand gives (B7.3, step 3). -/
theorem swayed_derive {b q : Nat} {m : Mode} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c (.derive b q m : Demand Θ) st o w st') (hap : ∀ l ∈ region st.S p, l ∉ region st.S q) (h : Swayed st.S c f R a p) : Swayed st'.S c f R a p := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hA : st'.S.A = st.S.A ++ [⟨m, some b, region st.S q, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  have get : ∀ {y'}, st.S.A[a]? = some y' → st'.S.A[a]? = some y' := fun hy' => by rw [hA, List.getElem?_append_left (lt_of_getElem? hy')]; exact hy'
  obtain ⟨y₁, hy₁, ya₁, -⟩ := h.get
  refine swayed_step hk hk' hs h (fun y' hy' => ⟨y', get hy', by cases hy'.symm.trans hy₁; exact ya₁, rfl⟩) (fun l hl j z hj hz _ _ hlz => ?_) (fun j hj _ => hj) fun hsec => secluded_own hk hk' hs hsec id ⟨y₁, get hy₁, ya₁⟩
  have hj' := lt_of_getElem? hz
  rw [hA, List.length_append, List.length_singleton] at hj'
  obtain rfl : j = st.S.A.length := by omega
  rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hz
  cases hz
  exact hap l hl hlz

/-! ## What the creator has acquired -/

/-- **An authority that the protocol has acquired and keeps for itself** (B7.2.5, first row; B7.3): the frame `f` holds it, on the leaves of the place `p`, with the mode `m`; nothing derives from it, and nothing depends on it. A due reservation is one, in mode `Observe`. -/
structure Acquired (S : SC) (f t p : Nat) (m : Mode) : Prop where
  held : ∃ ls, HeldAuth S t f m ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S p
  childless : Childless S t
  unanchored : Unanchored S t
  place : p < S.P.length

theorem acquired_outstanding {S : SC} {f t p : Nat} : Acquired S f t p .observe ↔ Outstanding S f t p := ⟨fun h => ⟨h.held, h.childless, h.unanchored, h.place⟩, fun h => ⟨h.held, h.childless, h.unanchored, h.place⟩⟩

theorem Acquired.destined {S : SC} {f t p : Nat} (h : Acquired S f t p .modify) : Destined S t f p := ⟨h.held, h.childless, h.place⟩

theorem Acquired.lt {S : SC} {f t p : Nat} {m : Mode} (h : Acquired S f t p m) : t < S.A.length := by
  obtain ⟨_, ⟨y, hy, -⟩, -⟩ := h.held; exact lt_of_getElem? hy

/-- A step that does not engage it, and does not free its place from its frame, keeps it. -/
theorem acquired_step {b t : Nat} {m : Mode} (hk : KInvCA st.S) (hs : Succ b d st o w st') (h : Acquired st.S f t p m) (hn : ¬ d.Engages t) (hfree : (st.S.view b).top = f → ∀ p a, d ≠ .free p a) (hf : f ∈ st'.S.frames) : Acquired st'.S f t p m := by
  obtain ⟨ls, hh, hls⟩ := h.held
  obtain ⟨h₁, h₂⟩ := keeps_auth hk hs hh h.childless (Demand.Engages.of_names hn).1 (fun p a e _ ht _ => hfree ht p a e) hf
  exact ⟨⟨ls, h₁, fun l => (hls l).trans (succ_region hk hs h.place l).symm⟩, h₂, unanchored_step hs h.unanchored h.childless hn, Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩

/-- The O3 of an acquired authority is legal when its frame is current (S1 §62.1–5; B7.3, step 5). -/
theorem acquired_admitted (hE : ReservationsEnd Θ) {t : Nat} {m : Mode} (r : Acquired st.S f t p m) (ht : (st.S.view c).top = f) : Legal c (.release t : Demand Θ) st := by
  obtain ⟨ls, ⟨y, hy, ya, yo, yh, -, -⟩, -⟩ := r.held
  have hy' : (st.S.view c).A[t]? = some y := hy
  have hpre : KPre c (.release t : Demand Θ) st :=
    ⟨⟨y, hy, ya⟩, by rw [hy']; exact yo, by rw [hy']; show HolderRight _ y.holder; rw [yh]; exact ht.symm, fun j _ hj => absurd hj (r.childless.not_anc _ j (Nat.lt_succ_self j)), fun q _ _ hq => absurd hq (r.unanchored q)⟩
  refine ⟨hpre, release_encapsulated hy (yh.trans (by rw [ht])), ?_⟩
  show Θ.EndAdmissible ⟨c, st⟩ (carrier st t) (.release t)
  have : carrier st t = .authority t := by
    unfold carrier; rw [hy]
    obtain ⟨m, og, fp, hd, ac⟩ := y
    simp only at yh; subst yh; rfl
  rw [this]; exact hE _ _

/-- The fresh O1 of the protocol acquires an authority (S1 §60, effect). -/
theorem acquired_fresh {b : Nat} {m : Mode} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hb : IdsBound st.S) (hs : Succ c (.derive b p m : Demand Θ) st o w st') (hp : p < st.S.P.length) : Acquired st'.S (st.S.view c).top st.S.A.length p m := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hA : st'.S.A = st.S.A ++ [⟨m, some b, region st.S p, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  refine ⟨⟨region st.S p, ⟨_, by rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl, by nofun, rfl, rfl, rfl⟩, fun l => (succ_region hk hs hp l).symm⟩,
    fun j z hz ho => ?_, fun q hq => ?_, Nat.lt_of_lt_of_le hp (succ_extends hs).len⟩
  · have h₁ := hk'.1.1.2.origins j z _ hz ho
    have h₂ := lt_of_getElem? hz
    rw [hA, List.length_append] at h₂
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h₁ (Nat.le_of_lt_succ h₂))
  · rw [show st'.S.D q = st.S.D q by rw [hS]; rfl] at hq
    exact Nat.lt_irrefl _ (hb.deps q _ hq)

end

/-! ## The positions of the suffix (B7.3, steps 3 to 5) -/

/-! ## The encapsulation of the suffix, where locks are registered (S2 C22) -/

/-- An authority that a frame holds is the `guarded` of no live entry (S2 C12, C21.1): a place holds each of these. -/
theorem frame_unguarded {st : Shared} (hL : LibInv Θ.L st.kern) {a f : Nat} (h : ∃ z, st.S.A[a]? = some z ∧ z.holder = .frame f) : NotGuarded st.S st.L.reg a := fun e he hl e' => by
  obtain ⟨z, hz, zh⟩ := h
  have := ((syncState_part.1 hL.1).1.1.1 e he).guarded hl
  rw [← e', show (st.kern.1.A[a]? : Option Authority) = some z from hz] at this
  have h₂ : PlaceUsable st.S.flat z.holder := this.2
  rw [zh] at h₂; exact h₂

/-- The O1 from an authority that the current frame holds satisfies the encapsulation, whatever locks are registered (S2 C22.1, C22.6). -/
theorem derive_encapsulated {st : Shared} {c a p : Nat} {m : Mode} (hL : LibInv Θ.L st.kern) (h : ∃ z, st.S.A[a]? = some z ∧ z.holder = .frame (st.S.view c).top) (hx : (st.S.view c).ExercisableAt a m) : Encap c (.derive a p m : Demand Θ) st := by
  intro _ o _ lbl hl
  cases List.mem_singleton.1 (show lbl ∈ [Label.kernel c (.derive a (region st.S p) m)] from hl)
  have hn := frame_unguarded hL h
  refine ⟨fun e he hl => hn e he hl, ?_, ?_⟩
  · intro i _
    cases hi : st.kern.2.1[i]? with
    | none => trivial
    | some e =>
      intro _
      cases hc : ControlOf Θ.L st.kern.1 e with
      | none => trivial
      | some ctl => exact fun h => False.elim h
  · show ExerFree st.S st.L.reg c a m
    obtain ⟨z, hz, zh⟩ := h
    cases hx with
    | base h₁ h₂ h₃ h₄ => exact .base hn h₁ h₂ h₃ h₄
    | held h₁ _ _ h₄ => cases (show st.S.A[a]? = _ from h₁).symm.trans hz; rw [zh] at h₄; cases h₄

/-- **The locks that a launch can meet, in this criterion**: the registry satisfies its invariant (S2 C21); and if a value is transferred, no lock is registered. A C4 alone moves no storage, so it meets no controller (S2 C22.3, C22.4). -/
def Lockless (Θ : Contracts) (st : Shared) (vs : List (Nat × Nat × Nat)) : Prop := LibInv Θ.L st.kern ∧ (st.L = ⟨[], []⟩ ∨ vs = [])

theorem Lockless.empty {st : Shared} {vs : List (Nat × Nat × Nat)} (h : Lockless Θ st vs) {v : Nat × Nat × Nat} (hv : v ∈ vs) : st.L = ⟨[], []⟩ := h.2.resolve_right fun e => by rw [e] at hv; cases hv

theorem Lockless.launch {st : Shared} {c : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (h : Lockless Θ st vs) (hpre : KPre c (.launch ps s vs : Demand Θ) st) : Encap c (.launch ps s vs : Demand Θ) st := by
  rcases h.2 with hL | rfl
  · exact encap_of_no_entry hL hpre
  · intro _ o _ lbl hl
    cases List.mem_singleton.1 (show lbl ∈ [Label.spawn c ps (s.at st.S.P.length)] from hl)
    refine ⟨trivial, ?_, trivial⟩
    intro i _
    cases hi : st.kern.2.1[i]? with
    | none => trivial
    | some e =>
      intro hlive
      cases hc : ControlOf Θ.L st.kern.1 e with
      | none => trivial
      | some ctl =>
        intro hf
        have := ((syncState_part.1 h.1.1).1.1.1 e (List.mem_of_getElem? hi)).control hlive
        rw [hc] at this
        exact absurd (show st.S.P.length ≤ ctl from hf) (Nat.not_le.2 this.1.lt)

/-- **The position of a launch between its boundary and its last O3** (B7.3; B7.4), by what remains: `ends`, the reservations that are still to end; `takes`, the accesses that are still to acquire, each with its provider, its place and its mode; `kept`, the reservations that the launch yields themselves; `got`, what has been acquired, to yield it or to keep it as a separate witness.

* a provider gives its access as soon as the reservations that are still due have ended: no reservation of the protocol that is kept covers its place;
* the places of two accesses have no common leaf, and no provider is an authority that the protocol has acquired. -/
structure Casting (st : Shared) (c f : Nat) (ends : List (Nat × Nat)) (takes : List (Nat × Nat × Mode)) (kept : List (Nat × Nat)) (got : List (Nat × Nat × Mode)) : Prop where
  frame : f ∈ st.S.stk c
  due : ∀ x ∈ ends, Outstanding st.S f x.1 x.2
  once : (ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1))).Nodup
  providers : ∀ x ∈ takes, Swayed st.S c f (ends.map (·.1)) x.1 x.2.1
  yields : ∀ x ∈ kept, Outstanding st.S f x.1 x.2
  acquired : ∀ x ∈ got, Acquired st.S f x.1 x.2.1 x.2.2
  apart : takes.Pairwise fun x y => (∀ l ∈ region st.S x.2.1, l ∉ region st.S y.2.1) ∧ ∀ l ∈ region st.S y.2.1, l ∉ region st.S x.2.1
  given : ∀ x ∈ takes, ∀ y ∈ got, x.1 ≠ y.1

section
variable {c f : Nat} {d : Demand Θ} {st : Shared} {ends : List (Nat × Nat)} {takes : List (Nat × Nat × Mode)} {kept : List (Nat × Nat)} {got : List (Nat × Nat × Mode)}

/-- The own steps of the suffix keep the stack. -/
theorem suffix_stack {st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st') (hd : (∃ r, d = .release r) ∨ ∃ b q m, d = .derive b q m) : st'.S.stk c = st.S.stk c := by
  have := succ_stk hk hs
  rcases hd with ⟨r, rfl⟩ | ⟨b, q, m, rfl⟩ <;> exact this c

/-- **The next end is legal, and gives the next position** (B7.3, step 3; B7.4): the ends of all the reservations to replace come first, one after the other. -/
theorem casting_release {x : Nat × Nat} (hE : ReservationsEnd Θ) (hk : KInvCA st.S) (ht : (st.S.view c).top = f) (h : Casting st c f (x :: ends) takes kept got) :
    Legal c (.release x.1 : Demand Θ) st ∧ ∀ {st' : Shared} {o : Obs} {w : Edge × Option LVal}, KInvCA st'.S → Succ c (.release x.1 : Demand Θ) st o w st' → Casting st' c f ends takes kept got := by
  have hx := h.due x (.head _)
  refine ⟨outstanding_admitted hE hx ht, fun {st' o w} hk' hs => ?_⟩
  have hstk := suffix_stack hk hs (.inl ⟨_, rfl⟩)
  have hf' : f ∈ st'.S.stk c := by rw [hstk]; exact h.frame
  have hon := h.once
  rw [List.map_cons, List.cons_append, List.nodup_cons] at hon
  have other : ∀ {t : Nat}, t ∈ ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1)) → ¬ (Demand.release x.1 : Demand Θ).Engages t := fun ht (e : x.1 = _) => hon.1 (by rw [e]; exact ht)
  have hreg : ∀ {p : Nat}, p < st.S.P.length → ∀ l, l ∈ region st'.S p ↔ l ∈ region st.S p := fun hp => succ_region hk hs hp
  refine ⟨hf', fun z hz => outstanding_step hk hs (h.due z (.tail _ hz)) (other (List.mem_append_left _ (List.mem_map_of_mem hz))) (SC.mem_frames_of hf'), hon.2, fun z hz => swayed_release hk hk' hs hx (h.providers z hz),
    fun z hz => outstanding_step hk hs (h.yields z hz) (other (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hz)))) (SC.mem_frames_of hf'),
    fun z hz => acquired_step hk hs (h.acquired z hz) (other (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hz)))) (fun _ _ _ => nofun) (SC.mem_frames_of hf'), ?_, h.given⟩
  exact h.apart.imp_of_mem fun {z z'} hz hz' hd => ⟨fun l hl hl' => hd.1 l ((hreg (h.providers z hz).place l).1 hl) ((hreg (h.providers z' hz').place l).1 hl'), fun l hl hl' => hd.2 l ((hreg (h.providers z' hz').place l).1 hl) ((hreg (h.providers z hz).place l).1 hl')⟩

/-- **The next acquisition is legal once every end is done, and gives the next position** (B7.3, step 3; B7.4), on the state that the earlier acquisitions have left. -/
theorem casting_derive {y : Nat × Nat × Mode} (hk : KInvCA st.S) (hL : LibInv Θ.L st.kern) (hb : IdsBound st.S) (ht : (st.S.view c).top = f) (h : Casting st c f [] (y :: takes) kept got) (hu : st.S.flat.Usable y.2.1) :
    Legal c (.derive y.1 y.2.1 y.2.2 : Demand Θ) st ∧ ∀ {st' : Shared} {o : Obs} {w : Edge × Option LVal}, KInvCA st'.S → Succ c (.derive y.1 y.2.1 y.2.2 : Demand Θ) st o w st' → Casting st' c f [] takes kept (got ++ [(st.S.A.length, y.2.1, y.2.2)]) := by
  have hy := h.providers y (.head _)
  have hpre : KPre c (.derive y.1 y.2.1 y.2.2 : Demand Θ) st := hy.derives hk ht y.2.2
  refine ⟨⟨hpre, derive_encapsulated hL (let ⟨z, hz, _, _, zh, _⟩ := hy.get; ⟨z, hz, by rw [ht]; exact zh⟩) hpre.exercisable, hu⟩, fun {st' o w} hk' hs => ?_⟩
  have hstk := suffix_stack hk hs (.inr ⟨_, _, _, rfl⟩)
  have hf' : f ∈ st'.S.stk c := by rw [hstk]; exact h.frame
  have hreg : ∀ {p : Nat}, p < st.S.P.length → ∀ l, l ∈ region st'.S p ↔ l ∈ region st.S p := fun hp => succ_region hk hs hp
  obtain ⟨ya, hya, -, ym, -, -⟩ := hy.get
  have hap := List.pairwise_cons.1 h.apart
  -- the provider has the mode `Modify`: it is none of the reservations; and what is acquired is no provider that is named here
  have other : ∀ {t : Nat}, t ∈ kept.map (·.1) ++ got.map (·.1) → ¬ (Demand.derive y.1 y.2.1 y.2.2 : Demand Θ).Engages t := fun {t} hm (e : y.1 = t) => by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, ⟨yz, hyz, -, -, -, hmz, -⟩, -⟩ := (h.yields z hz).held
      rw [← e] at hyz; cases hya.symm.trans hyz
      rw [ym] at hmz; cases hmz
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      exact h.given y (.head _) z hz e
  have below : ∀ {t : Nat}, t ∈ kept.map (·.1) ++ got.map (·.1) → t < st.S.A.length := fun {t} hm => by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm; exact (h.yields z hz).lt
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm; exact (h.acquired z hz).lt
  refine ⟨hf', nofun, ?_, fun z hz => swayed_derive hk hk' hs (hap.1 z hz).2 (h.providers z (.tail _ hz)), fun z hz => acquired_outstanding.1 (acquired_step hk hs (acquired_outstanding.2 (h.yields z hz)) (other (List.mem_append_left _ (List.mem_map_of_mem hz))) (fun _ _ _ => nofun) (SC.mem_frames_of hf')),
    fun z hz => ?_, ?_, fun z hz x hx => ?_⟩
  · have := h.once
    rw [List.map_nil, List.nil_append] at this ⊢
    rw [List.map_append, ← List.append_assoc]
    exact List.nodup_append.2 ⟨this, by simp, fun a ha b hb e => by cases List.mem_singleton.1 hb; exact Nat.ne_of_lt (below ha) e⟩
  · rcases List.mem_append.1 hz with hz | hz
    · exact acquired_step hk hs (h.acquired z hz) (other (List.mem_append_right _ (List.mem_map_of_mem hz))) (fun _ _ _ => nofun) (SC.mem_frames_of hf')
    · cases List.mem_singleton.1 hz
      have := acquired_fresh hk hk' hb hs hy.place
      rwa [ht] at this
  · exact hap.2.imp_of_mem fun {z z'} hz hz' hd => ⟨fun l hl hl' => hd.1 l ((hreg (h.providers z (.tail _ hz)).place l).1 hl) ((hreg (h.providers z' (.tail _ hz')).place l).1 hl'), fun l hl hl' => hd.2 l ((hreg (h.providers z' (.tail _ hz')).place l).1 hl) ((hreg (h.providers z (.tail _ hz)).place l).1 hl')⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.given z (.tail _ hz) x hx
    · cases List.mem_singleton.1 hx
      obtain ⟨yz, hyz, -⟩ := (h.providers z (.tail _ hz)).get
      exact Nat.ne_of_lt (lt_of_getElem? hyz)

/-- **A step of another context keeps the position** (B7.2.5; B7.3; B7.4), at any point of the suffix, between two replacements included, and after the publication for the kept witnesses. The interference that the plan has to exclude is exposed: an O5 to an authority that the protocol keeps for itself; P4 excludes it, since none of them is available to another
context (`secluded_unattached`). The other effects are excluded by the holders: another context neither names, ends, moves nor derives from what a frame of `c` holds. -/
theorem casting_foreign {a : Nat} {st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : a ≠ c) (hP4 : ∀ b q x, d = .depend b q x → x ∉ ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1)))
    (h : Casting st c f ends takes kept got) : Casting st' c f ends takes kept got := by
  have hstk := foreign_stack hk hs (Ne.symm hac) (List.ne_nil_of_mem h.frame)
  have hf' : f ∈ st'.S.stk c := by rw [hstk]; exact h.frame
  have hpre := (kout_ok hs.1 hs.2.2.1).1
  have ht : (st.S.view a).top ≠ f := fun ht => by
    have hl := SC.live_of_top_mem (s := st.S) (c := a) (by rw [ht]; exact SC.mem_frames_of h.frame)
    have hm : f ∈ st.S.stk a := by
      cases e : st.S.stk a with
      | nil => exact absurd e (hk.1.1.1.nonempty a hl)
      | cons g l => rw [SC.view_top e] at ht; rw [← ht]; exact .head _
    exact hac (ReparentAux.stk_unique hk.1.1.1.nodup hm h.frame)
  have other : ∀ {t p : Nat} {m : Mode}, Acquired st.S f t p m → t ∈ ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1)) → ¬ d.Engages t := fun {t p m} ha hm he => by
    obtain ⟨ls, hh, -⟩ := ha.held
    obtain ⟨h₁, h₂⟩ := foreign_spares hpre hh ht
    cases d with
    | depend b q x => cases (show x = t from he); exact hP4 _ _ _ rfl hm
    | mutex op => cases op <;> first | exact h₁ he | exact he
    | _ => first | exact h₁ he | exact he
  have hreg : ∀ {p : Nat}, p < st.S.P.length → ∀ l, l ∈ region st'.S p ↔ l ∈ region st.S p := fun hp => succ_region hk hs hp
  have keep : ∀ {t p : Nat} {m : Mode}, Acquired st.S f t p m → t ∈ ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1)) → Acquired st'.S f t p m := fun ha hm =>
    acquired_step hk hs ha (other ha hm) (fun e => absurd e ht) (SC.mem_frames_of hf')
  refine ⟨hf', fun z hz => acquired_outstanding.1 (keep (acquired_outstanding.2 (h.due z hz)) (List.mem_append_left _ (List.mem_map_of_mem hz))), h.once, fun z hz => swayed_foreign hk hk' hs hac (h.providers z hz) h.frame fun r hr y hy => ?_,
    fun z hz => acquired_outstanding.1 (keep (acquired_outstanding.2 (h.yields z hz)) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hz)))),
    fun z hz => keep (h.acquired z hz) (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hz))), ?_, h.given⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    obtain ⟨_, ⟨y', hy', -, -, yh, -⟩, -⟩ := (h.due z hz).held
    cases hy.symm.trans hy'; exact yh
  · exact h.apart.imp_of_mem fun {z z'} hz hz' hd => ⟨fun l hl hl' => hd.1 l ((hreg (h.providers z hz).place l).1 hl) ((hreg (h.providers z' hz').place l).1 hl'), fun l hl hl' => hd.2 l ((hreg (h.providers z' hz').place l).1 hl) ((hreg (h.providers z hz).place l).1 hl')⟩

/-- **The publication keeps the witnesses** (B7.3, steps 4 and 5; S2 C4, C5): after the single request that creates the context, the position of the creator is that of the witnesses that it has not yielded. The frame of the creator stays the current one, and it does not wait. -/
theorem casting_launch {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {st' : Shared} {o : Obs} {w : Edge × Option LVal} {W : List (Nat × Nat × Mode)} (hk : KInvCA st.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (h : Casting st c f [] [] kept got)
    (hW : W.Sublist got) (hps : ∀ x ∈ W, x.1 ∉ ps) : Casting st' c f [] [] [] W := by
  have hpre := (kout_ok hs.1 hs.2.2.1).1
  have hstk : st'.S.stk c = st.S.stk c := (succ_stk hk hs) c (Nat.ne_of_lt (ReparentAux.stk_lt h.frame))
  have hf' : f ∈ st'.S.stk c := by rw [hstk]; exact h.frame
  have hon := h.once
  simp only [List.map_nil, List.nil_append] at hon
  exact ⟨hf', nofun, by simpa using ((List.nodup_append.1 hon).2.1).sublist (hW.map _), nofun, nofun, fun z hz => acquired_step hk hs (h.acquired z (hW.subset hz)) (hps z hz) (fun _ _ _ => nofun) (SC.mem_frames_of hf'), .nil, nofun⟩

/-- What the protocol keeps for itself is secluded in its context (B7.2.5, first row): so P4 excludes the attachment that `casting_foreign` exposes. -/
theorem Acquired.secluded {S : SC} {f t p : Nat} {m : Mode} (r : Acquired S f t p m) (hf : f ∈ S.stk c) : Secluded S c t := by
  obtain ⟨_, ⟨y, hy, ya, -, yh, -⟩, -⟩ := r.held
  exact ⟨⟨y, f, hy, ya, yh, hf⟩, fun b z _ _ hb => absurd hb (r.childless.not_anc _ b (Nat.lt_succ_self b))⟩

/-- **The O3 of each kept witness is legal at its place** (B7.3, step 5; B7.3, R2, third consequence), whatever the steps of the created context and of the others since the publication: `got` are the witnesses that are still due. The creator does not wait, and the created context has no route to them. -/
theorem casting_witness {y : Nat × Nat × Mode} (hE : ReservationsEnd Θ) (hk : KInvCA st.S) (ht : (st.S.view c).top = f) (h : Casting st c f [] [] [] (y :: got)) :
    Legal c (.release y.1 : Demand Θ) st ∧ ∀ {st' : Shared} {o : Obs} {w : Edge × Option LVal}, Succ c (.release y.1 : Demand Θ) st o w st' → Casting st' c f [] [] [] got := by
  refine ⟨acquired_admitted hE (h.acquired y (.head _)) ht, fun {st' o w} hs => ?_⟩
  have hstk := suffix_stack hk hs (.inl ⟨_, rfl⟩)
  have hf' : f ∈ st'.S.stk c := by rw [hstk]; exact h.frame
  have hon := h.once
  simp only [List.map_nil, List.nil_append, List.map_cons, List.nodup_cons] at hon
  exact ⟨hf', nofun, by simpa using hon.2, nofun, nofun, fun z hz => acquired_step hk hs (h.acquired z (.tail _ hz)) (fun (e : y.1 = z.1) => hon.1 (by rw [e]; exact List.mem_map_of_mem hz)) (fun _ _ _ => nofun) (SC.mem_frames_of hf'), .nil, nofun⟩

/-! ## The sources of the transfers, and the creation (B7.3; B7.4; B7.5) -/

/-- The value at `p` moves alone: usable, initialized, without pin; it holds no active authority, owns no usable storage and has no dependence. Nothing is said of its provider. -/
structure Cargo (k : K) (S : SC) (p : Nat) : Prop where
  usable : S.flat.Usable p
  plain : Plain S p
  init : ∀ l ∈ region S p, S.I l = .init
  pins : ∀ l ∈ region S p, ¬ k.Pinned l ∧ S.flat.pin l = false

theorem Cargo.fare {k : K} {S : SC} {f a p : Nat} (h : Cargo k S p) (hm : Master S f a p) : Fare k S f a p := ⟨hm, h.plain, h.usable, h.init, h.pins⟩

/-- A step whose targets have no leaf of it, and after which it is usable, keeps it. -/
theorem cargo_step {b p : Nat} {st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ b d st o w st') (h : Cargo Θ.ks.toK st.S p) (hap : ∀ t ∈ d.targets, ¬ overlap st.S.P t p) (hu : st'.S.flat.Usable p) (hk' : KInvCA st'.S) : Cargo Θ.ks.toK st'.S p := by
  have he := succ_extends hs
  have hlt := h.usable.lt
  have hreg : region st'.S p = region st.S p := he.region_eq hlt
  have hl : ∀ l ∈ region st.S p, st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) ∧ (st.S.flat.pin l = false → st'.S.flat.pin l = false) := fun l hl => by
    obtain ⟨h₁, h₂, -⟩ := mem_footprint.1 hl
    refine untouched_step hk hs h₁ h₂ ?_ (targets_acts hap hl)
    exact usable_of_partOf hk'.1.1.2 _ l p (Nat.lt_succ_self _) ((he.partOf h₁).2 (mem_footprint.1 hl).2.2) hu
  refine ⟨hu, plain_step hk hs hlt h.plain hap, fun l hm => ?_, fun l hm => ?_⟩
  · rw [hreg] at hm; rw [(hl l hm).1]; exact h.init l hm
  · rw [hreg] at hm; exact ⟨(h.pins l hm).1, (hl l hm).2.2 (h.pins l hm).2⟩

/-- **A step of another context keeps the value** (B7.2.2; B7.4), as long as the creator has a capability on each leaf of it: that of its reservation is enough. No one else has a `Modify` there. -/
theorem cargo_foreign {a p : Nat} {st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : a ≠ c) (h : Cargo Θ.ks.toK st.S p) (hcf : ConfinedOnce Θ.ks st) (ho : ∀ l ∈ region st.S p, Ordinary Θ l) (hc : ∀ l ∈ region st.S p, cap st.S st.L.reg c l ≠ none) (hc' : ∃ l ∈ region st'.S p, cap st'.S st'.L.reg c l ≠ none) :
    Cargo Θ.ks.toK st'.S p := by
  have hF := hk.1.1.1
  have hI : I1 st.S.flat := hk.1.2.1.1.1
  have hw : WF3 st.S.flat := hk.1.1.2
  have hpre := (kout_ok hs.1 hs.2.2.1).1
  have right : ∀ {q}, HasRight (st.S.view a) .modify q → ¬ overlap st.S.P q p := fun hr ⟨l, h₁, h₂⟩ =>
    hc l h₂ (right_excludes hF.nodup hI hw (Ne.symm hac) (hF.nonempty a (SC.live_of_hasRight hr)) hr h₁)
  have shared : ∀ {q}, (∀ l, l ∈ region st.S q → d.Alters st.S l) → ¬ overlap st.S.P q p := fun ha ⟨l, h₁, h₂⟩ => foreign_apart hk hs hcf (Ne.symm hac) (hc l h₂) (ho l h₂) (ha l h₁)
  refine cargo_step hk hs h (fun t ht => ?_) ?_ hk'
  · cases d <;> first | exact absurd ht List.not_mem_nil | skip
    case write | store | rmw | cas | endV => cases List.mem_singleton.1 ht; exact shared fun _ h => h
    case transfer =>
      rcases List.mem_cons.1 ht with rfl | ht
      · exact right hpre.srcRight
      · cases List.mem_singleton.1 ht; exact right hpre.dstRight
    case depend | install | pin | free => cases List.mem_singleton.1 ht; exact right hpre.right
    case alloc => cases List.mem_singleton.1 ht; exact right hpre.ownerRight
    case launch ps s vs =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      refine shared fun l hl => ⟨_, List.mem_map_of_mem hv, ?_⟩
      have hpre : LaunchPre Θ.ks.toK st.S a ps (s.at st.S.P.length) (boards st.S vs) := hpre
      have hx : Extends st.S.P (Placing st.S (s.at st.S.P.length)).P := launch_extends (c := a) (ps := []) (vs := []) hpre.loaded.locals
      obtain ⟨h₁, -, h₂⟩ := mem_footprint.1 hl
      show l ∈ footprint (Placing st.S (s.at st.S.P.length)).P v.2.1
      rw [hx.region_eq (Nat.lt_of_le_of_lt (partOf_le h₂) h₁)]; exact hl
  · obtain ⟨l, hl, hcl⟩ := hc'
    exact usable_of_part hk'.1.1.2 (mem_footprint.1 hl).2.2 (cap_usable hk' hcl)

/-- **The creation is legal at its turn** (B7.3, step 4; B7.4; B7.5; S2 C4, C5), once every end and every acquisition is done: each yielded authority is a reservation that is kept or an access that has been acquired, whose provider a frame holds and is not yielded; no yielded access has a leaf of a source; the values move alone, from the ancestry of the frame, and no two of them have a
common leaf. Each condition of C4 and of C5 follows, the final checks included: neither `SpawnPre`, nor `SpawnValPre`, nor their stability is a premise. -/
theorem casting_creates {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S) (hL : Lockless Θ st vs) (ht : (st.S.view c).top = f) (h : Casting st c f [] [] kept got)
    (hps : ∀ p ∈ ps, (∃ x ∈ kept, x.1 = p ∧ ∀ v ∈ vs, ∀ l ∈ region st.S x.2, l ∉ region st.S v.2.1) ∨
      ∃ x ∈ got, x.1 = p ∧ (∀ y o, st.S.A[p]? = some y → y.origin = some o → o ∉ ps ∧ ∃ z g, st.S.A[o]? = some z ∧ z.holder = .frame g) ∧ ∀ v ∈ vs, ∀ l ∈ region st.S x.2.1, l ∉ region st.S v.2.1)
    (hls : ShapeOK st.S.P.length (s.at st.S.P.length).toShape) (hfr : ∀ v ∈ vs, v.2.2 ∈ rootIdx (s.at st.S.P.length).toShape) (hd : (vs.map (·.2.2)).Nodup)
    (hcargo : ∀ v ∈ vs, Cargo Θ.ks.toK st.S v.2.1 ∧ (∃ a, Master st.S f a v.2.1) ∧ SameShape (spawnCreate st.S c (s.at st.S.P.length)).P v.2.1 (st.S.P.length + v.2.2) ∧ ∃ g, st.S.flat.pframe v.2.1 = some g ∧ st.S.ancestorC g f)
    (hap : vs.Pairwise fun v w => ¬ overlap st.S.P w.2.1 v.2.1) (hx : ∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2) (hu : ∀ v ∈ vs, Unsynced Θ st.S v.2.1) : Legal c (.launch ps s vs : Demand Θ) st := by
  have hne : st.S.stk c ≠ [] := List.ne_nil_of_mem h.frame
  have hbd : Boarding Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := by
    refine fares_board hk hne ht (fun p hp => ?_) hls (fun v hv => ?_) ?_ (fun v hv => ?_) ?_
    · rcases hps p hp with ⟨x, hx, rfl, h₂⟩ | ⟨x, hx, rfl, h₁, h₂⟩
      · obtain ⟨ls, ⟨y, hy, ya, yo, yh, ym, rfl⟩, hls'⟩ := (h.yields x hx).held
        refine ⟨y, hy, ya, yh, yo, (fun hm => by rw [ym] at hm; cases hm), fun v hv l hl => ?_⟩
        obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
        exact h₂ v₀ hv₀ l ((hls' l).1 hl)
      · obtain ⟨ls, ⟨y, hy, ya, yo, yh, ym, rfl⟩, hls'⟩ := (h.acquired x hx).held
        refine ⟨y, hy, ya, yh, yo, fun _ o ho => h₁ y o hy ho, fun v hv l hl => ?_⟩
        obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
        exact h₂ v₀ hv₀ l ((hls' l).1 hl)
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
      exact ⟨v₀.2.2, hfr v₀ hv₀, rfl⟩
    · have : (boards st.S vs).map (·.2) = (vs.map (·.2.2)).map (st.S.P.length + ·) := by simp [boards, Function.comp_def]
      rw [this]
      exact List.Pairwise.map _ (fun a b hab h => hab (Nat.add_left_cancel h)) hd
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
      obtain ⟨h₁, ⟨a, h₂⟩, h₃, h₄⟩ := hcargo v₀ hv₀
      exact ⟨⟨a, h₁.fare h₂⟩, h₃, h₄⟩
    · exact List.Pairwise.map _ (fun a b hab => hab) hap
  have hpre : KPre c (.launch ps s vs : Demand Θ) st := boarding_legal hk hbd
  exact ⟨hpre, hL.launch hpre, hx, fun v hv l hl h' => absurd h' (hu v hv l hl)⟩

end

end Ern.ControlFlow
