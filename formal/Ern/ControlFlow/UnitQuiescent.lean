import Ern.ControlFlow.UnitKernel

/-!
# Scopes with automatic storage: the right of `free` and quiescence

General statements on the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§43, §50, §57, §69, §70, §71, §74) for block B2 of the control flow design text (B2.1.5,
B2.8.1, B2.8.3).

* `free_covering_in_chain` (§70.3, §50): under `I1`, the preconditions of `free u` leave no
  active authority over a leaf of `u` outside the origin chain of an authority grounding the
  `Modify` right over `u`; `free_covering_in_chain_reachable` on a reachable state (§57).
* `PinsExisting`, `reachable_pinsExisting` (§74, §57): the dynamic pinning obligations cover
  existing places; a named premise of `alloc_new_quiescentStrong`, established on reachable
  states.
* `alloc_new_quiescentStrong` (§71; B2.8.3): after an `ok` allocation every new place is
  `QuiescentStrong`, under `WF3`, `I3`, `PinsExisting` and the absence of static pinning
  (`K.Pinned`) on the new leaves.
* `endUseEff_idem` (§69): the effect of `endUse p` applied to its own result changes nothing; the
  effect half of the repetition of an end of use (B2.8.1, step 4; B2.3.2).
* `EndUseRepeat`, `endUse_repeat_of_right` (§69; B2.8.1, step 4): the statement that an `ok` end
  of use can be repeated with no effect, and its reduction to the exercisable `Modify` right over
  the place after the first end of use.
* `endUse_quiescent` (§69; B2.8.3): after an `ok` end of use whose `Modify` right is grounded by
  an authority without origin, the place is `Quiescent`, under `WF3` and `I1`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree

/-! ## The right of `free` (§70.3) -/

/-- An effective mode that allows `Modify` is `Modify` (§43). -/
theorem allows_modify {e : Option Mode} (h : Allows e .modify) : e = some .modify := by
  cases e with
  | none => exact absurd h id
  | some m =>
    simp only [Allows, OptP, Mode.le] at h
    rcases h with h | h
    · cases h
    · rw [h]

/-- Under `I1` (§50), an active authority covering a leaf on which an authority `g` has the
effective mode `Modify` is `g` or an authority of its origin chain (§43, case 3: an active
descendant covering the leaf takes the effective mode from `g`). -/
theorem covering_in_chain {s : S3} (h1 : I1 s) {g l : Nat} (hg : effective s g l = some .modify)
    {j : Nat} {y : Authority} (hy : s.A[j]? = some y) (ya : y.active = true)
    (hly : l ∈ y.footprint) : RightChain s g j := by
  obtain ⟨x, hx, xa, hlx, he⟩ := effective_some hg
  by_cases hjg : j = g
  · exact .inl hjg
  · by_cases hgj : g ∈ s.ancs j
    · have hm : y.mode ∈ descModes s g l := mem_descModes.2 ⟨j, y, hy, ya, hly, hgj, rfl⟩
      rcases effOf_cases he with ⟨h0, -⟩ | ⟨-, hnm, -⟩
      · rw [h0] at hm; cases hm
      · cases hmode : y.mode with
        | modify => rw [hmode] at hm; exact absurd hm hnm
        | observe =>
          rcases effOf_cases he with ⟨h0, -⟩ | ⟨-, -, hobs⟩
          · rw [h0] at hm; cases hm
          · cases hobs
    · by_cases hjgc : j ∈ s.ancs g
      · exact .inr hjgc
      · have hxm : x.mode = .modify := by
          rcases effOf_cases he with ⟨-, h⟩ | ⟨-, -, h⟩
          · exact h.symm
          · cases h
        have := (h1 g j x y l (fun e => hjg e.symm) hx hy xa ya hlx hly hgj hjgc).1
        rw [hxm] at this; cases this

/-- **O13 and the authorities over the unit** (§70.3, §50). Under `I1`, when the preconditions of
`free u auth` hold, some authority `g` grounds the `Modify` right over `u` (`Grounds`), and every
active derived authority covering a leaf of `u` is `g` or in the origin chain of `g`
(`RightChain`). -/
theorem free_covering_in_chain {k : K} {s : S3} {u auth : Nat} (h1 : I1 s)
    (hpre : FreePre k s u auth) :
    ∃ g, Grounds s .modify u g ∧ ∀ (j : Nat) (y : Authority), s.A[j]? = some y →
      y.active = true → y.origin ≠ none → (∃ l ∈ footprint s.P u, l ∈ y.footprint) →
      RightChain s g j := by
  obtain ⟨g, -, hg, -⟩ := hpre.access
  refine ⟨g, hg, fun j y hy ya _ ⟨l, hl, hly⟩ => ?_⟩
  exact covering_in_chain h1 (allows_modify (hg.2.2 l hl)) hy ya hly

/-- `free_covering_in_chain` on a reachable state (§57): `I1` holds there under `DDSound` (§80)
and `StaticsOK` (§47), the premises of `reachable_kinv`. -/
theorem free_covering_in_chain_reachable {k : K} {statics : Statics} {s : S3} {u auth : Nat}
    (hdd : DDSound k) (hst : StaticsOK statics) (hr : Reachable k statics s)
    (hpre : FreePre k s u auth) :
    ∃ g, Grounds s .modify u g ∧ ∀ (j : Nat) (y : Authority), s.A[j]? = some y →
      y.active = true → y.origin ≠ none → (∃ l ∈ footprint s.P u, l ∈ y.footprint) →
      RightChain s g j :=
  free_covering_in_chain (reachable_kinv hdd hst hr).2.1.1.1 hpre

/-! ## Dynamic pinning obligations (§74) -/

/-- The dynamic pinning obligations cover existing places (§74: `pin` installs the leaves of a
place of the state). -/
def PinsExisting (s : S3) : Prop :=
  ∀ (i : Nat) (ob : PinOb), s.pins[i]? = some ob → ∀ l ∈ ob.leaves, l < s.P.length

/-- `PinsExisting` holds on every reachable state (§47, §57, §74, §75). -/
theorem reachable_pinsExisting {k : K} {statics : Statics} {s : S3}
    (h : Reachable k statics s) : PinsExisting s := by
  induction h with
  | init => intro i ob hob; simp [S3.init] at hob
  | @step s s' _ hk ih =>
    have hlen := (kstep_ids hk).1
    have keep : s'.pins = s.pins → PinsExisting s' := fun hp i ob hob l hl =>
      Nat.lt_of_lt_of_le (ih i ob (hp ▸ hob) l hl) hlen
    cases hk with
    | derive h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | split h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | release h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep (pins_releaseEff _ _)
    | transfer h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | depend h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | enter h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | exit h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | read h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | write h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | writeShared h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | @pin p h =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
      intro i ob hob l hl
      have hob' : (s.pins ++ [⟨p, footprint s.P p, true⟩])[i]? = some ob := hob
      rw [List.getElem?_append] at hob'
      split at hob'
      · exact ih i ob hob' l hl
      · rw [List.getElem?_singleton] at hob'
        split at hob'
        · cases hob'; exact (mem_footprint.1 hl).1
        · cases hob'
    | @unpin o h =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
      intro i ob hob l hl
      rw [pins_unpinEff] at hob
      split at hob
      · cases hpi : s.pins[i]? with
        | none => rw [hpi] at hob; cases hob
        | some ob₀ =>
          rw [hpi] at hob; simp only [Option.map_some, Option.some.injEq] at hob
          subst hob
          exact ih i ob₀ hpi l hl
      · exact ih i ob hob l hl
    | endUse h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | free h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep rfl
    | alloc h => cases h with | ok => exact keep rfl
    | store h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact keep (pins_storeEff _ _ _)

/-! ## Quiescence (B2.8.3) -/

/-- A place of `s` holds no new place of an allocation as a part (§40: chains decrease). -/
theorem not_partOf_new {P : List Place} {n r q : Nat} (hr : r < n) (hq : n ≤ q) :
    ¬ partOf P r q := by
  rintro ⟨-, h | h⟩
  · omega
  · have := chain_lt h; omega

/-- **Fresh storage is quiescent** (§71, `ok` outcome; B2.8.3). After
`AllocStep k pr ow ls s (.ok s')`, every new place is `QuiescentStrong`, under `WF3` (§49), `I3`
(§52), `PinsExisting` (§74) and the absence of static pinning (`K.Pinned`, §48) on the new
leaves. -/
theorem alloc_new_quiescentStrong {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3}
    (hw : WF3 s) (h3 : I3 s) (hpins : PinsExisting s)
    (hstat : ∀ l, s.P.length ≤ l → l < s.P.length + ls.length → ¬ k.Pinned l)
    (h : AllocStep k pr ow ls s (.ok s')) :
    ∀ q, s.P.length ≤ q → q < s'.P.length → QuiescentStrong k s' q := by
  have hf := alloc_ok_facts h
  cases h with
  | ok hst _ =>
    intro q hq hq'
    have hP : (allocEff s ow ls).P = allocP s ow ls := rfl
    have hge : ∀ l ∈ footprint (allocEff s ow ls).P q, s.P.length ≤ l := by
      intro l hl
      obtain ⟨-, -, -, hlq | hlq⟩ := mem_footprint.1 hl
      · omega
      · have := chain_lt hlq; omega
    have howl : ow < s.P.length := hst.ownerUsable.lt
    have hheld : ∀ (y : Authority), y.active = true → HolderLive s y.holder →
        ¬ heldIn (allocEff s ow ls).P q y.holder := by
      intro y _ hl hh
      cases hy : y.holder with
      | frame f => rw [hy] at hh; exact hh
      | place r =>
        rw [hy] at hh hl
        exact not_partOf_new (n := s.P.length) hl.lt hq hh
    have hold : ∀ (y : Authority) (j : Nat), s.A[j]? = some y → ∀ l ∈ footprint
        (allocEff s ow ls).P q, l ∉ y.footprint := fun y j hy l hl hly =>
      absurd (hw.footprints j y hy l hly).1 (Nat.not_lt.2 (hge l hl))
    refine ⟨⟨(hf.2.2.1 q hq hq').1, (hf.2.2.1 q hq hq').2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro j _
      cases hz : (allocEff s ow ls).A[j]? with
      | none => trivial
      | some z =>
        rcases Alloc.allocA_get hst hz with ⟨-, hz'⟩ | ⟨-, rfl⟩
        · exact fun _ _ => hold z j hz'
        · exact fun _ ho => absurd rfl ho
    · intro q' _ hu x hx
      have hq'l : q' < s.P.length := by
        apply Nat.lt_of_not_le; intro hc
        have : (allocEff s ow ls).D q' = [] := by
          show (if s.P.length ≤ q' then [] else s.D q') = []
          simp only [hc, ↓reduceIte]
        rw [this] at hx; cases hx
      have hx' : x ∈ s.D q' := by
        have : (allocEff s ow ls).D q' = s.D q' := by
          show (if s.P.length ≤ q' then [] else s.D q') = s.D q'
          simp only [Nat.not_le.2 hq'l, ↓reduceIte]
        rw [this] at hx; exact hx
      obtain ⟨y, hy, ya⟩ := h3 q' (Alloc.usable_back hw hu hq'l) x hx'
      rw [Alloc.A_lt (lt_of_getElem? hy), hy]
      exact ⟨fun ⟨_, l, hl, hly⟩ => hold y x hy l hl hly,
        hheld y ya (hw.holders x y hy ya)⟩
    · intro l hl
      have hlt : l < s.P.length + ls.length := by
        have := (mem_footprint.1 hl).1; rw [hf.2.1] at this; exact this
      refine ⟨?_, hstat l (hge l hl) hlt⟩
      cases hp : (allocEff s ow ls).pin l with
      | false => rfl
      | true =>
        rw [S3.pin_congr (pins_allocEff s ow ls)] at hp
        obtain ⟨i, ob, hob, -, hlo⟩ := S3.pin_iff.1 hp
        exact absurd (hpins i ob hob l hlo) (Nat.not_lt.2 (hge l hl))
    · intro r hr0 hr
      exfalso
      clear hr0
      induction hr with
      | @direct r o pl hpl ho hpart =>
        rcases Alloc.allocP_get hpl with ⟨hrl, hpl'⟩ | ⟨-, -, -, how⟩
        · exact not_partOf_new (hw.owners.2.1 r pl o hpl' ho) hq hpart
        · rw [ho] at how; cases how
          exact not_partOf_new howl hq hpart
      | step _ _ _ ih => exact ih
    · intro j _
      cases hz : (allocEff s ow ls).A[j]? with
      | none => trivial
      | some z =>
        intro za
        rcases Alloc.allocA_get hst hz with ⟨-, hz'⟩ | ⟨-, rfl⟩
        · exact hheld z za (hw.holders j z hz' za)
        · exact not_partOf_new howl hq
    · intro j hj _ a ha
      rw [Alloc.ancs_eq hst] at ha
      have hjl : j < s.A.length + 1 := by
        have := List.mem_range.1 hj
        rw [Alloc.allocEff_A hst, List.length_append] at this; simpa using this
      have hal : a < s.A.length := by
        have := chain_lt ha
        by_cases hje : j = s.A.length
        · subst hje
          have : s.ancs s.A.length = [] := by
            apply chain_none
            simp [S3.org]
          rw [this] at ha; cases ha
        · omega
      rw [Alloc.A_lt hal]
      cases hy : s.A[a]? with
      | none => trivial
      | some y => exact fun ⟨_, l, hl, hly⟩ => hold y a hy l hl hly

/-- **End of use and quiescence** (§69, `ok` effect; B2.8.3). Under `WF3` (§49) and `I1` (§50), after
`EndUseStep k p s (.ok s')` whose `Modify` right over `p` is grounded by an authority without
origin, the place `p` is `Quiescent`. -/
theorem endUse_quiescent {k : K} {p : Nat} {s s' : S3} (hw : WF3 s) (h1 : I1 s)
    (hroot : ∃ g, Grounds s .modify p g ∧ OptP (s.A[g]?) (fun y => y.origin = none) False)
    (h : EndUseStep k p s (.ok s')) : Quiescent k s' p := by
  have he := endUse_ok_effects hw h
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  have hrel : OnlyReleases s (endUseEff s p) :=
    (endUseS_releases s p).trans (cleanup_releases _)
  have hP : (endUseEff s p).P = s.P := rfl
  refine ⟨he.1, fun l hl => he.2.1 l hl, ?_, ?_, ?_, fun q _ hq => (he.2.2.1 q hq).2, ?_⟩
  · intro j _
    cases hz : (endUseEff s p).A[j]? with
    | none => trivial
    | some z =>
      intro za zo l hl hlz
      obtain ⟨hy, hnh, hlive⟩ := EndFree.endUse_active hz za
      obtain ⟨g₀, -, hg₀, hall⟩ := hpre.access
      obtain ⟨g, hg, hgo⟩ := hroot
      have hgl := allows_modify (hg.2.2 l hl)
      have hg₀l := allows_modify (hg₀.2.2 l hl)
      have hgg : g₀ = g := by
        by_cases e : g₀ = g
        · exact e
        · rw [effective_exclusive h1 e hg₀l] at hgl; cases hgl
      subst hgg
      rcases hall j (List.mem_range.2 (lt_of_getElem? hy)) with hc | hc
      · have hnil : s.ancs g₀ = [] := by
          apply chain_none
          show (s.A[g₀]?).bind (·.origin) = none
          cases hy₀ : s.A[g₀]? with
          | none => rfl
          | some y₀ => rw [hy₀] at hgo; exact hgo
        rcases hc with rfl | hc
        · rw [hy] at hgo; exact zo hgo
        · rw [hnil] at hc; cases hc
      · simp only [EndUseAccessOK, hy, OptP] at hc
        rcases hc za zo ⟨l, hlz, .inl hl⟩ with hc | hc
        · exact hnh hc
        · exact hc hlive
  · intro q hq hu x hx
    have hu' : (endUseS s p).Usable q := (cleanup_usable _ q).1 hu
    have hx' : x ∈ (endUseS s p).D q := hx
    have ha := hpre.anchors q (List.mem_range.2 hu'.lt) hu' x hx'
    cases hz : (endUseEff s p).A[x]? with
    | none => trivial
    | some z =>
      obtain ⟨y, hy, -, ho, hfp, hh, -⟩ := hrel.2 x z hz
      simp only [EndUseAnchorOK, hy, OptP] at ha
      refine ⟨fun hr => ha.2.1 ?_, fun hh' => ha.1 (hh ▸ hh')⟩
      exact ⟨ho ▸ hr.1, by obtain ⟨l, hl, hly⟩ := hr.2; exact ⟨l, hl, hfp ▸ hly⟩⟩
  · intro l hl
    have := hpre.notPinned l (List.mem_range.2 (mem_footprint.1 hl).1) (.inl hl)
    rw [S3.pin_congr (pins_endUseEff s p)]
    exact this
  · intro j _
    cases hz : (endUseEff s p).A[j]? with
    | none => trivial
    | some z =>
      intro za hh
      rw [he.2.2.2 j z hz hh] at za; cases za

/-! ## Repeating an end of use (§69) -/

/-- **The effect of `endUse` is idempotent** (§69, `ok` effect): `endUseEff` applied to its own
result changes nothing, without hypothesis. The leaves of `p` are already `Uninit`, the anchors of
`p` and its parts already removed, the places owned by `p` already dead, and the authorities held
within `p` or by a dead holder already inactive. -/
theorem endUseEff_idem (s : S3) (p : Nat) : endUseEff (endUseEff s p) p = endUseEff s p := by
  have hdead : (endUseS (endUseEff s p) p).dead = (endUseS s p).dead := by
    funext q
    show ((s.dead q || decide (OwnedIn s.P p q)) || decide (OwnedIn s.P p q)) =
      (s.dead q || decide (OwnedIn s.P p q))
    rw [Bool.or_assoc, Bool.or_self]
  have hlive : ∀ h, HolderLive (endUseS (endUseEff s p) p) h ↔ HolderLive (endUseS s p) h := by
    intro h
    cases h with
    | frame f => exact Iff.rfl
    | place q =>
      exact S3.Usable.congr (s := endUseS s p) (s' := endUseS (endUseEff s p) p) rfl rfl hdead
  have hA : (endUseEff (endUseEff s p) p).A = (endUseEff s p).A := by
    show List.map _ (List.map _ (List.map _ (List.map _ s.A))) =
      List.map _ (List.map _ s.A)
    simp only [List.map_map]
    apply List.map_congr_left
    intro y _
    have hP : (endUseEff s p).P = s.P := rfl
    simp only [Function.comp, hP]
    by_cases hh : heldIn s.P p y.holder
    · by_cases hl : HolderLive (endUseS s p) y.holder
      · simp [hh, hl, hlive]
      · simp [hh, hl, hlive]
    · by_cases hl : HolderLive (endUseS s p) y.holder
      · simp [hh, hl, hlive]
      · simp [hh, hl, hlive]
  have hI : (endUseEff (endUseEff s p) p).I = (endUseEff s p).I := by
    funext l
    show (if l ∈ footprint s.P p then InitSt.uninit else
      (if l ∈ footprint s.P p then InitSt.uninit else s.I l)) =
      (if l ∈ footprint s.P p then InitSt.uninit else s.I l)
    by_cases hl : l ∈ footprint s.P p <;> simp [hl]
  have hD : (endUseEff (endUseEff s p) p).D = (endUseEff s p).D := by
    funext q
    show (if partOf s.P q p then [] else (if partOf s.P q p then [] else s.D q)) =
      (if partOf s.P q p then [] else s.D q)
    by_cases hq : partOf s.P q p <;> simp [hq]
  have hd : (endUseEff (endUseEff s p) p).dead = (endUseEff s p).dead := hdead
  have hF : (endUseEff (endUseEff s p) p).F = (endUseEff s p).F := rfl
  have hn : (endUseEff (endUseEff s p) p).nF = (endUseEff s p).nF := rfl
  have hP : (endUseEff (endUseEff s p) p).P = (endUseEff s p).P := rfl
  have hpins : (endUseEff (endUseEff s p) p).pins = (endUseEff s p).pins := rfl
  generalize endUseEff (endUseEff s p) p = t at *
  generalize endUseEff s p = t' at *
  cases t; cases t'
  simp only [S3.mk.injEq] at *
  exact ⟨hF, hn, hP, hI, hA, hD, hd, hpins⟩

/-- **Repeating an end of use** (§69; B2.8.1, step 4): on every state reachable under `k` and
`statics` (§57), after `EndUseStep k p s (.ok s')`, the end of use of `p` is `ok` again from `s'`
and leaves `s'` unchanged. -/
def EndUseRepeat (k : K) (statics : Statics) : Prop :=
  ∀ s s' p, Reachable k statics s → EndUseStep k p s (.ok s') → EndUseStep k p s' (.ok s')

/-- **Reduction of the repetition of an end of use to the right** (§69). Under `WF3 s` (§49) and
`I1 s'` (§50), after `EndUseStep k p s (.ok s')`, if `s'` has an exercisable `Modify` right over
`p` (§69.1), then `EndUseStep k p s' (.ok s')`: the other preconditions of §69 hold on `s'`, and
the effect is the identity (`endUseEff_idem`). -/
theorem endUse_repeat_of_right {k : K} {p : Nat} {s s' : S3} (hw : WF3 s) (h1 : I1 s')
    (h : EndUseStep k p s (.ok s')) (hr : HasRight s' .modify p) :
    EndUseStep k p s' (.ok s') := by
  have hus := (endUse_ok_effects hw h).1
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  have hrel : OnlyReleases s (endUseEff s p) :=
    (endUseS_releases s p).trans (cleanup_releases _)
  have hdead : (endUseS (endUseEff s p) p).dead = (endUseEff s p).dead := by
    funext q
    show ((s.dead q || decide (OwnedIn s.P p q)) || decide (OwnedIn s.P p q)) =
      (s.dead q || decide (OwnedIn s.P p q))
    rw [Bool.or_assoc, Bool.or_self]
  have hU : ∀ q, (endUseS (endUseEff s p) p).Usable q ↔ (endUseEff s p).Usable q := fun q =>
    S3.Usable.congr (s := endUseEff s p) (s' := endUseS (endUseEff s p) p) rfl rfl hdead
  have hUt : ∀ q, (endUseEff s p).Usable q ↔ (endUseS s p).Usable q := fun q =>
    cleanup_usable _ q
  refine Guarded.ok_iff.2 ⟨⟨hus, hr, ?_, ?_, ?_, ?_⟩, (endUseEff_idem s p).symm⟩
  · obtain ⟨g, hgm, hex, hall⟩ := hr
    refine ⟨g, hgm, ⟨hgm, hex, hall⟩, fun j _ => ?_⟩
    cases hy : (endUseEff s p).A[j]? with
    | none => right; show OptP ((endUseEff s p).A[j]?) _ True; rw [hy]; trivial
    | some y =>
      by_cases hc : y.active = true ∧ ∃ l ∈ y.footprint, l ∈ footprint (endUseEff s p).P p
      · obtain ⟨ya, l, hly, hl⟩ := hc
        exact .inl (covering_in_chain h1 (allows_modify (hall l hl)) hy ya hly)
      · right
        show OptP ((endUseEff s p).A[j]?) _ True
        rw [hy]
        intro ya _ ⟨l, hly, hend⟩
        exfalso
        rcases hend with hl | ⟨_, hu, hnu⟩
        · exact hc ⟨ya, l, hly, hl⟩
        · exact hnu ((hU l).2 hu)
  · intro a _ j _ ha hna
    rw [endUseEff_idem] at hna
    exact absurd ha hna
  · intro q hq hu x hx
    have hDq : (endUseS (endUseEff s p) p).D q = (endUseS s p).D q := by
      show (if partOf s.P q p then ([] : List Nat) else
        (if partOf s.P q p then [] else s.D q)) = (if partOf s.P q p then [] else s.D q)
      by_cases hpq : partOf s.P q p <;> simp [hpq]
    rw [hDq] at hx
    have ha := hpre.anchors q hq ((hUt q).1 ((hU q).1 hu)) x hx
    show OptP ((endUseEff s p).A[x]?) _ True
    cases hz : (endUseEff s p).A[x]? with
    | none => trivial
    | some z =>
      obtain ⟨y, hy, -, ho, hfp, hh, -⟩ := hrel.2 x z hz
      simp only [EndUseAnchorOK, hy, OptP] at ha
      refine ⟨fun hh' => ha.1 (hh ▸ hh'), fun hro => ha.2.1 ?_, ?_⟩
      · obtain ⟨hro1, l, hl, hly⟩ := hro
        exact ⟨ho ▸ hro1, l, hl, hfp ▸ hly⟩
      · rw [hh]
        have hl := ha.2.2
        cases hyh : y.holder with
        | frame f => rw [hyh] at hl; exact hl
        | place r => rw [hyh] at hl; exact (hU r).2 ((hUt r).2 hl)
  · intro l hl hend
    rcases hend with hlp | ⟨_, hu, hnu⟩
    · rw [S3.pin_congr (pins_endUseEff s p)]
      exact hpre.notPinned l hl (.inl hlp)
    · exact absurd ((hU l).2 hu) hnu

end Ern.ControlFlow.B2
