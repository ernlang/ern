import Ern.MemoryModel.Access.Main

/-!
# Reuse of a place after its value ends (B2.8.3, B3.3.3)

* `Quiescent` and `QuiescentStrong`, the two candidate predicates on a usable place
  (`specs/ERN_Control_Flow_Specification_v0.1.md`, B2.8.3, fourth paragraph), and `LogicalFreshness`, which is
  distinct (B3.3.3);
* the effect of O12 is idempotent (`endUseEff_idem`), apart from the legality of its repetition
  (`endUse_repeat`);
* a place created by O14 or O6 is `QuiescentStrong` (`alloc_quiescent`, `enter_quiescent`), and a place is
  `Quiescent` after an O12 whose right rests on an authority without origin (`endUse_quiescent`).

These predicates describe a state. No operation of the kernel or of the machine takes them as a
precondition (B3.3.3, last paragraph).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree

/-- `Quiescent` (B2.8.3) of the place `p`, in the state `s`. -/
structure Quiescent (k : K) (s : S3) (p : Nat) : Prop where
  usable : s.Usable p
  uninit : ∀ l ∈ footprint s.P p, s.I l = .uninit
  /-- No active derived authority covers a leaf. -/
  noDerived : ∀ (j : Nat) (y : Authority), s.A[j]? = some y → y.active = true → y.origin ≠ none →
    ∀ l ∈ footprint s.P p, l ∉ y.footprint
  /-- No usable place depends on a root of the place or on an authority held within it. -/
  noAnchor : ∀ q, s.Usable q → ∀ x ∈ s.D q, ∀ y, s.A[x]? = some y →
    ¬ IsRootOf s p y ∧ ¬ heldIn s.P p y.holder
  notPinned : ∀ l ∈ footprint s.P p, s.pin l = false ∧ ¬ k.Pinned l
  /-- No storage that the place owns, transitively, is usable. -/
  noOwned : ∀ q, OwnedIn s.P p q → ¬ s.Usable q
  /-- No active authority is held within the place. -/
  noHeld : ∀ (j : Nat) (y : Authority), s.A[j]? = some y → y.active = true → ¬ heldIn s.P p y.holder

/-- `QuiescentStrong` (B2.8.3): the roots of the place have no active descendant either, whatever its
footprint. -/
structure QuiescentStrong (k : K) (s : S3) (p : Nat) : Prop extends Quiescent k s p where
  noDescendant : ∀ (r : Nat) (y : Authority), s.A[r]? = some y → IsRootOf s p y → ∀ j, r ∈ s.ancs j →
    ¬ s.Active j

/-- `LogicalFreshness` (B2.8.3, last sentences of the fourth paragraph; B3.3.3): no leaf is `Init` and the
place holds no active authority. A `Moved` leaf qualifies. -/
def LogicalFreshness (s : S3) (p : Nat) : Prop :=
  (∀ l ∈ footprint s.P p, s.I l ≠ .init) ∧
    ∀ (j : Nat) (y : Authority), s.A[j]? = some y → y.active = true → ¬ heldIn s.P p y.holder

/-- `Quiescent` implies `LogicalFreshness`, on their common domain (B2.8.3). -/
theorem Quiescent.logicalFreshness {k : K} {s : S3} {p : Nat} (h : Quiescent k s p) :
    LogicalFreshness s p :=
  ⟨fun l hl => by rw [h.uninit l hl]; decide, h.noHeld⟩

/-- A second application of the effect of O12 on the places and their death (S1 §69). -/
theorem endUseS_endUseEff_dead (s : S3) (p : Nat) : (endUseS (endUseEff s p) p).dead = (endUseS s p).dead := by
  funext q; simp [endUseEff, cleanup, endUseS]

/-- The liveness of a holder is the same in both states (S1 §49.8). -/
theorem endUseS_endUseEff_live (s : S3) (p : Nat) (h : Holder) :
    HolderLive (endUseS (endUseEff s p) p) h ↔ HolderLive (endUseS s p) h :=
  HolderLive.congr (s := endUseS s p) (s' := endUseS (endUseEff s p) p) rfl rfl (endUseS_endUseEff_dead s p) h

/-- The effect of O12 is idempotent (B3.3.3; S1 §69). This says nothing of the legality of a second O12. -/
theorem endUseEff_idem (s : S3) (p : Nat) : endUseEff (endUseEff s p) p = endUseEff s p := by
  have hA : ∀ j : Nat, (endUseEff (endUseEff s p) p).A[j]? = (endUseEff s p).A[j]? := by
    intro j
    have e : ∀ t : S3, (endUseEff t p).A[j]? = (t.A[j]?).map fun y =>
        if heldIn t.P p y.holder ∨ ¬ HolderLive (endUseS t p) y.holder then { y with active := false } else y := by
      intro t
      simp only [endUseEff, cleanup_get, EndFree.endUseS_get, Option.map_map]
      congr 1; funext y
      simp only [Function.comp_apply]
      by_cases h₁ : heldIn t.P p y.holder <;> by_cases h₂ : HolderLive (endUseS t p) y.holder <;>
        simp [h₁, h₂]
    rw [e (endUseEff s p), e s, Option.map_map]
    congr 1; funext y
    have hP : (endUseEff s p).P = s.P := rfl
    simp only [Function.comp_apply, hP, endUseS_endUseEff_live]
    by_cases h : heldIn s.P p y.holder ∨ ¬ HolderLive (endUseS s p) y.holder <;> simp [h]
  have hI : (endUseEff (endUseEff s p) p).I = (endUseEff s p).I := by
    funext l; simp only [endUseEff, cleanup, endUseS]; split <;> simp_all
  have hD : (endUseEff (endUseEff s p) p).D = (endUseEff s p).D := by
    funext q; simp only [endUseEff, cleanup, endUseS]; split <;> simp_all
  have hd : (endUseEff (endUseEff s p) p).dead = (endUseEff s p).dead := endUseS_endUseEff_dead s p
  have hA' := List.ext_getElem? hA
  cases h₁ : endUseEff (endUseEff s p) p
  cases h₂ : endUseEff s p
  rw [h₁, h₂] at hI hD hd hA'
  have hF : (endUseEff (endUseEff s p) p).F = (endUseEff s p).F := rfl
  have hn : (endUseEff (endUseEff s p) p).nF = (endUseEff s p).nF := rfl
  have hP : (endUseEff (endUseEff s p) p).P = (endUseEff s p).P := rfl
  have hp : (endUseEff (endUseEff s p) p).pins = (endUseEff s p).pins := rfl
  rw [h₁, h₂] at hF hn hP hp
  simp_all

/-- A place stays usable after its O12 (S1 §69): its own chain of owners contains no storage that it owns. -/
theorem endUse_usable {k : K} {s : S3} {p : Nat} (hw : WF3 s) (h : EndUsePre k s p) :
    (endUseEff s p).Usable p := by
  refine Classical.byContradiction fun hn => ?_
  have := EndFree.owned_of_endUseS h.usable fun hu => hn ((cleanup_usable _ _).2 hu)
  exact not_ownedIn_chain hw h.usable (.inl rfl) this

/-- After a successful O12, a second one is legal and changes nothing (B3.3.3), under the exact premises of the
clause: `WF3` before the first, `I1` after it, and the exercisable `Modify` after it. -/
theorem endUse_repeat {k : K} {s s' : S3} {p : Nat} (hw : WF3 s) (h : EndUseStep k p s (.ok s')) (h1 : I1 s')
    (hr : HasRight s' .modify p) : EndUseStep k p s' (.ok s') := by
  obtain ⟨hp, rfl⟩ := endUse_ok_iff.1 h
  refine endUse_ok_iff.2 ⟨?_, (endUseEff_idem s p).symm⟩
  have hu := endUse_usable hw hp
  have hlive := endUseS_endUseEff_live s p
  have husable : ∀ q, (endUseS (endUseEff s p) p).Usable q ↔ (endUseS s p).Usable q := fun q =>
    S3.Usable.congr (s := endUseS s p) (s' := endUseS (endUseEff s p) p) rfl rfl (endUseS_endUseEff_dead s p)
  have hend : ∀ l, EndingLeaf (endUseEff s p) p l → l ∈ footprint s.P p := by
    rintro l (hl | ⟨-, hl, hn⟩)
    · exact hl
    · exact absurd ((husable l).2 ((cleanup_usable _ _).1 hl)) hn
  refine ⟨hu, hr, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hge, hgl⟩ := hr
    refine ⟨g, hg, ⟨hg, hge, hgl⟩, fun j _ => ?_⟩
    by_cases hc : RightChain (endUseEff s p) g j
    · exact .inl hc
    refine .inr ?_
    unfold EndUseAccessOK OptP
    split
    · rename_i y hy
      rintro ya - ⟨l, hly, hl⟩
      exfalso
      have hl' := hend l hl
      have hal := hgl l hl'
      cases he : effective (endUseEff s p) g l with
      | none => rw [he] at hal; exact hal
      | some m =>
        rw [he] at hal
        have hm : m = .modify := by
          rcases hal with h | h
          · cases h
          · exact h
        subst hm
        obtain ⟨x, hx, hxa, hxl, hxe⟩ := effective_some he
        have hjg : j ≠ g := fun e => hc (.inl e)
        have hnd : g ∉ (endUseEff s p).ancs j := by
          intro hgj
          have : y.mode ∈ descModes (endUseEff s p) g l := mem_descModes.2 ⟨j, y, hy, ya, hly, hgj, rfl⟩
          rcases effOf_cases hxe with ⟨h0, -⟩ | ⟨-, -, h0⟩
          · rw [h0] at this; cases this
          · cases h0
        have hmode : x.mode = .modify := by
          have := effective_le hx he
          rcases this with h | h
          · cases h
          · exact h
        have := (h1 j g y x l hjg hy hx ya hxa hly hxl (fun h => hc (.inr h)) hnd).2
        rw [hmode] at this; cases this
    · trivial
  · intro a _ j _ ha hna
    rw [endUseEff_idem] at hna; exact absurd ha hna
  · intro q hq hqu x hx
    have hx' : x ∈ (endUseS s p).D q := by
      simp only [endUseS, endUseEff, cleanup] at hx ⊢
      split at hx
      · cases hx
      · rename_i hn; rw [ite_eq_right hn]; exact hx
    have := hp.anchors q hq ((husable q).1 hqu) x hx'
    unfold EndUseAnchorOK OptP at this ⊢
    have hA : (endUseEff s p).A[x]? = (s.A[x]?).map fun y =>
        if HolderLive (endUseS s p) y.holder then (if heldIn s.P p y.holder then { y with active := false } else y)
        else { (if heldIn s.P p y.holder then { y with active := false } else y) with active := false } := by
      simp only [endUseEff, cleanup_get, EndFree.endUseS_get, Option.map_map]
      congr 1; funext y; simp only [Function.comp_apply]
      by_cases h₁ : heldIn s.P p y.holder <;> simp [h₁]
    rw [hA]
    cases hy : s.A[x]? with
    | none => trivial
    | some y =>
      rw [hy] at this
      obtain ⟨h₁, h₂, h₃⟩ := this
      simp only [Option.map_some, h₃, h₁, ite_true, ite_false]
      exact ⟨h₁, h₂, (hlive _).2 h₃⟩
  · intro l hl he
    exact hp.notPinned l hl (.inl (hend l he))

/-- After a successful O12 whose `Modify` right rests on an authority without origin, the place is
`Quiescent` (B2.8.3, B3.3.3), under `WF3` and `I1` before the operation. The premise on the origin is needed: an O12
through a derived authority keeps the origins of this authority active. -/
theorem endUse_quiescent {k : K} {s s' : S3} {p : Nat} (hw : WF3 s) (h1 : I1 s)
    (h : EndUseStep k p s (.ok s')) (hg : ∃ g, Grounds s .modify p g ∧ s.org g = none) :
    Quiescent k s' p := by
  obtain ⟨hp, rfl⟩ := endUse_ok_iff.1 h
  have hback : ∀ {j : Nat} {y : Authority}, (endUseEff s p).A[j]? = some y → y.active = true →
      s.A[j]? = some y ∧ ¬ heldIn s.P p y.holder ∧ HolderLive (endUseS s p) y.holder :=
    fun hy ya => EndFree.endUse_active hy ya
  refine ⟨endUse_usable hw hp, endUse_uninit (s := s) h, ?_, ?_, ?_, ?_, ?_⟩
  · intro j y hy ya yo l hl hly
    obtain ⟨g, ⟨-, -, hgl⟩, hgo⟩ := hg
    obtain ⟨hy, -, -⟩ := hback hy ya
    have hal := hgl l hl
    cases he : effective s g l with
    | none => rw [he] at hal; exact hal
    | some m =>
      rw [he] at hal
      have hm : m = .modify := by
        rcases hal with h | h
        · cases h
        · exact h
      subst hm
      obtain ⟨x, hx, hxa, hxl, hxe⟩ := effective_some he
      have hjg : j ≠ g := by
        rintro rfl
        simp only [S3.org, hy, Option.bind_some] at hgo
        exact yo hgo
      have hnd : g ∉ s.ancs j := by
        intro hgj
        have : y.mode ∈ descModes s g l := mem_descModes.2 ⟨j, y, hy, ya, hly, hgj, rfl⟩
        rcases effOf_cases hxe with ⟨h0, -⟩ | ⟨-, -, h0⟩
        · rw [h0] at this; cases this
        · cases h0
      have hna : j ∉ s.ancs g := by
        have : s.ancs g = [] := chain_none hgo
        rw [this]; simp
      have hmode : x.mode = .modify := by
        rcases effective_le hx he with h | h
        · cases h
        · exact h
      have := (h1 j g y x l hjg hy hx ya hxa hly hxl hna hnd).2
      rw [hmode] at this; cases this
  · intro q hq x hx y hy
    have hq' : (endUseS s p).Usable q := (cleanup_usable _ _).1 hq
    have hlt : q ∈ List.range s.P.length := List.mem_range.2 hq'.lt
    have ha := hp.anchors q hlt hq' x hx
    obtain ⟨y', hy', e⟩ : ∃ y', s.A[x]? = some y' ∧ y.holder = y'.holder ∧ y.origin = y'.origin ∧
        y.footprint = y'.footprint := by
      have := (EndFree.endUseS_releases s p).trans (cleanup_releases (endUseS s p))
      cases hy' : s.A[x]? with
      | none =>
        have hn : (endUseEff s p).A[x]? = none := by
          simp only [endUseEff, cleanup_get, EndFree.endUseS_get, hy', Option.map_none]
        rw [hn] at hy; cases hy
      | some y' =>
        obtain ⟨z, hz, -, h₁, h₂, h₃⟩ := this.get' hy'
        rw [show (cleanup (endUseS s p)).A[x]? = some y from hy] at hz; cases hz
        exact ⟨y', rfl, h₃, h₁, h₂⟩
    unfold EndUseAnchorOK OptP at ha
    rw [hy'] at ha
    refine ⟨fun hr => ha.2.1 ?_, fun hh => ha.1 (e.1 ▸ hh)⟩
    exact ⟨e.2.1 ▸ hr.1, e.2.2 ▸ hr.2⟩
  · intro l hl
    have hlt : l ∈ List.range s.P.length := List.mem_range.2 (mem_footprint.1 hl).1
    exact hp.notPinned l hlt (.inl hl)
  · exact fun q hq => (endUse_owned_dead h hq).2
  · exact fun j y hy ya => (hback hy ya).2.1

/-- Every dynamic pin names existing places only (B2.8.3, `PinsExisting`). -/
def PinsExisting (s : S3) : Prop := ∀ o ∈ s.pins, ∀ l ∈ o.leaves, l < s.P.length

/-- No dynamic pin covers a leaf that does not exist (B2.8.3). -/
theorem not_pin_new {s : S3} (h : PinsExisting s) {l : Nat} (hl : s.P.length ≤ l) : s.pin l = false := by
  unfold S3.pin
  rw [List.any_eq_false]
  intro o ho hc
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
  exact absurd (h o ho l hc.2) (Nat.not_lt.2 hl)

/-- The creation of places at the end of a state (S1 §71, §72), read on what the two operations have in
common: the new leaves are `Uninit`, every owning place existed, an authority of the new state is one of the old
state, whose holder is kept or becomes a frame, or a root held outside of the new places. -/
theorem quiescent_of_new {k : K} {s s' : S3} {p : Nat} (hw : WF3 s) (h3 : I3 s) (hpin : PinsExisting s)
    (hstat : ∀ l, s.P.length ≤ l → l < s'.P.length → ¬ k.Pinned l) (hp : s.P.length ≤ p) (hu : s'.Usable p)
    (hge : ∀ q r, partOf s'.P q r → s.P.length ≤ r → s.P.length ≤ q)
    (hI : ∀ l, s.P.length ≤ l → s'.I l = .uninit) (hpins : s'.pins = s.pins)
    (howner : ∀ (q : Nat) (pl : Place) (o : Nat), s'.P[q]? = some pl → pl.owner = .place o → o < s.P.length)
    (hback : ∀ q, q < s.P.length → s'.Usable q → s.Usable q)
    (hD : ∀ q, s'.D q = if s.P.length ≤ q then [] else s.D q)
    (hA : ∀ (j : Nat) (y : Authority), s'.A[j]? = some y →
      (∃ y₀, s.A[j]? = some y₀ ∧ y.active = y₀.active ∧ y.origin = y₀.origin ∧ y.footprint = y₀.footprint ∧
        (y.holder = y₀.holder ∨ ∃ f, y.holder = .frame f)) ∨
      s.A.length ≤ j ∧ y.origin = none ∧ ∀ q, y.holder = .place q → q < s.P.length)
    (hanc : ∀ j r, r ∈ s'.ancs j → r < s.A.length) : QuiescentStrong k s' p := by
  have hfp : ∀ l ∈ footprint s'.P p, s.P.length ≤ l ∧ l < s'.P.length := fun l hl =>
    ⟨hge l p (mem_footprint.1 hl).2.2 hp, (mem_footprint.1 hl).1⟩
  have hheld : ∀ (h : Holder), (∀ q, h = .place q → q < s.P.length) → ¬ heldIn s'.P p h := by
    intro h hq hh
    cases h with
    | frame f => exact hh
    | place q => exact absurd (hge q p hh hp) (Nat.not_le.2 (hq q rfl))
  have hroot : ∀ {j : Nat} {y y₀ : Authority}, s.A[j]? = some y₀ → y.footprint = y₀.footprint →
      ∀ l ∈ footprint s'.P p, l ∉ y.footprint := by
    intro j y y₀ hy e l hl hly
    exact absurd (hw.footprints j y₀ hy l (e ▸ hly)).1 (Nat.not_lt.2 (hfp l hl).1)
  have hnew : ∀ (j : Nat) (y : Authority), s'.A[j]? = some y → y.active = true →
      ¬ heldIn s'.P p y.holder := by
    intro j y hy ya
    rcases hA j y hy with ⟨y₀, hy₀, ea, -, -, e | ⟨f, e⟩⟩ | ⟨-, -, hq⟩
    · refine hheld _ fun q hq => ?_
      have := hw.holders j y₀ hy₀ (ea ▸ ya)
      rw [← e, hq] at this
      exact S3.Usable.lt this
    · exact e ▸ id
    · exact hheld _ hq
  refine ⟨⟨hu, fun l hl => hI l (hfp l hl).1, ?_, ?_, ?_, ?_, hnew⟩, ?_⟩
  · intro j y hy ya yo l hl
    rcases hA j y hy with ⟨y₀, hy₀, -, -, e, -⟩ | ⟨-, h, -⟩
    · exact hroot hy₀ e l hl
    · exact absurd h yo
  · intro q hq x hx y hy
    rw [hD] at hx
    split at hx
    · cases hx
    · rename_i hlt
      obtain ⟨y₀, hy₀, ya⟩ := h3 q (hback q (Nat.lt_of_not_le hlt) hq) x hx
      rcases hA x y hy with ⟨y₁, hy₁, ea, -, e, -⟩ | ⟨hge', -, -⟩
      · rw [hy₀] at hy₁; cases hy₁
        exact ⟨fun hr => by obtain ⟨-, l, hl, hly⟩ := hr; exact hroot hy₀ e l hl hly, hnew x y hy (ea.trans ya)⟩
      · exact absurd (List.getElem?_eq_some_iff.1 hy₀).1 (Nat.not_lt.2 hge')
  · intro l hl
    have h := hfp l hl
    have : s'.pin l = s.pin l := by unfold S3.pin; rw [hpins]
    exact ⟨this.trans (not_pin_new hpin h.1), hstat l h.1 h.2⟩
  · intro q hq _
    induction hq with
    | direct hpl ho hpo => exact absurd (hge _ _ hpo hp) (Nat.not_le.2 (howner _ _ _ hpl ho))
    | step hpl ho _ ih => exact ih (by cases ‹s'.Usable _› <;> simp_all)
  · intro r y hy hr j hj _
    obtain ⟨-, l, hl, hly⟩ := hr
    rcases hA r y hy with ⟨y₀, hy₀, -, -, e, -⟩ | ⟨hge', -, -⟩
    · exact hroot hy₀ e l hl hly
    · exact absurd (hanc j r hj) (Nat.not_lt.2 hge')

/-- An ancestor of an authority exists (S1 §49.5). -/
theorem ancs_lt_length {s : S3} {j r : Nat} (h : r ∈ s.ancs j) : r < s.A.length := by
  cases hj : s.A[j]? with
  | none =>
    have : s.ancs j = [] := chain_none (by simp [S3.org, hj])
    rw [this] at h; cases h
  | some y => exact Nat.lt_trans (chain_lt h) (List.getElem?_eq_some_iff.1 hj).1

/-- Each place of a new unit is `QuiescentStrong` after its O14 (B2.8.3, B3.3.3), under `WF3`, `I3`, pins that
name existing places, and no static pin at any new index. -/
theorem alloc_quiescent {k : K} {s s' : S3} {pr ow p : Nat} {ls : LocalShape} (hw : WF3 s) (h3 : I3 s)
    (hpin : PinsExisting s) (hstat : ∀ l, s.P.length ≤ l → l < s.P.length + ls.length → ¬ k.Pinned l)
    (h : AllocStep k pr ow ls s (.ok s')) (hp : s.P.length ≤ p) (hp' : p < s.P.length + ls.length) :
    QuiescentStrong k s' p := by
  cases h with
  | ok hst _ =>
  have hlen : (allocEff s ow ls).P.length = s.P.length + ls.length := Alloc.allocP_len s ow ls
  refine quiescent_of_new hw h3 hpin (fun l h₁ h₂ => hstat l h₁ (hlen ▸ h₂)) hp
    (Alloc.usable_new hst.ownerUsable hp hp') ?_ (fun l hl => by simp [allocEff, hl]) rfl ?_
    (fun q hq h => Alloc.usable_back hw h hq) (fun q => rfl) ?_ ?_
  · intro q r hq hr; exact Nat.le_trans hr (Frames.partOf_le hq)
  · intro q pl o hq ho
    rcases Alloc.allocP_get hq with ⟨-, h⟩ | ⟨-, -, -, h⟩
    · exact hw.owners.2.1 q pl o h ho
    · rw [h] at ho; cases ho; exact hst.ownerUsable.lt
  · intro j y hy
    rcases Alloc.allocA_get hst hy with ⟨-, h⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨y, h, rfl, rfl, rfl, .inl rfl⟩
    · exact .inr ⟨Nat.le_refl _, rfl, fun q hq => by cases hq; exact hst.ownerUsable.lt⟩
  · intro j r hr
    rw [Alloc.ancs_eq hst] at hr
    exact ancs_lt_length hr

/-- Each local of a new frame is `QuiescentStrong` after its O6 (B2.8.3, B3.3.3), under the same premises. -/
theorem enter_quiescent {k : K} {s s' : S3} {ps : List Nat} {p : Nat} {ls : LocalShape} (hw : WF3 s) (h3 : I3 s)
    (hpin : PinsExisting s) (hstat : ∀ l, s.P.length ≤ l → l < s.P.length + ls.length → ¬ k.Pinned l)
    (h : EnterStep ps ls s (.ok s')) (hp : s.P.length ≤ p) (hp' : p < s.P.length + ls.length) :
    QuiescentStrong k s' p := by
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  have hlen : (enterEff s ps ls).P.length = s.P.length + ls.length := Frames.enterP_len s ls
  refine quiescent_of_new hw h3 hpin (fun l h₁ h₂ => hstat l h₁ (hlen ▸ h₂)) hp ?_ ?_
    (fun l hl => by simp [enterEff, hl]) rfl ?_ (fun q hq h => Frames.enter_usable_back hw h hq) (fun q => rfl) ?_ ?_
  · obtain ⟨i, rfl⟩ : ∃ i, p = s.P.length + i := ⟨p - s.P.length, by omega⟩
    exact Frames.enter_usable_new (by omega)
  · intro q r hq hr; exact Nat.le_trans hr (Frames.partOf_le hq)
  · intro q pl o hq ho
    rcases Frames.enterP_get hq with ⟨-, h⟩ | ⟨-, i, -, -, h⟩
    · exact hw.owners.2.1 q pl o h ho
    · rw [h] at ho; cases ho
  · intro j y hy
    rcases Frames.enter_get hy with ⟨-, y₀, h, e⟩ | ⟨hj, h⟩
    · refine .inl ⟨y₀, h, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> split <;> simp
    · obtain ⟨i, -, e⟩ := h
      exact .inr ⟨hj, by rw [e], fun q hq => by rw [e] at hq; cases hq⟩
  · intro j r hr
    by_cases hj : j < s.A.length
    · rw [Frames.enter_ancs_lt hj] at hr
      exact ancs_lt_length hr
    · have : (enterEff s ps ls).ancs j = [] := chain_none (by
        cases hy : (enterEff s ps ls).A[j]? with
        | none => simp [S3.org, hy]
        | some y =>
          rcases Frames.enter_get hy with ⟨h, -⟩ | ⟨-, i, -, e⟩
          · exact absurd h hj
          · simp [S3.org, hy, e])
      rw [this] at hr; cases hr

end Ern.ControlFlow
