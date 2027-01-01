import Ern.ControlFlow.Owned
import Ern.ControlFlow.Residue

/-!
# The O4 of a value that carries authorities, owns storage or has dependences (B6.5.1–3; S1 §63)

`plain_transfer` is about the values that move alone. An environment does not: its fields hold authorities, own storage and have dependences. The conditions of its O4 are stated here on the state of the request (`Movement`), and each of the nine points of S1 §63 is derived from them, those on the state after the effect included.
The conditions on the anchors are read before the effect; they hold for any two places of one frame (`Movement.within`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-- The place goes with the value at `src`: it is a part of it, or a storage that it owns, directly or not (S1 §63.6–7). The storage stays where it is; its owner is a part of the destination afterwards. -/
def GoesWith (P : List Place) (src q : Nat) : Prop := partOf P q src ∨ OwnedIn P src q

instance (P : List Place) (src q : Nat) : Decidable (GoesWith P src q) := by unfold GoesWith; infer_instance

/-- The place `q` depends on the authority `x`, or holds it (S1 §44, §49): a root authority that `q` holds is included. -/
def Bearing (S : SC) (x q : Nat) : Prop := x ∈ S.D q ∨ ∃ y, S.A[x]? = some y ∧ y.active = true ∧ y.holder = .place q

/-! ## The frames of the places after the effect -/

section
variable {s : S3} {src dst : Nat}

/-- The frame of a place that the value does not own is the same. -/
theorem frame_stays {q f : Nat} (h : FrameOf s q f) (hn : ¬ OwnedIn s.P src q) : FrameOf (transferEff s src dst) q f := by
  induction h with
  | @frame q f pl hpl ho => exact .frame (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn]) ho
  | @place q o f pl hpl ho hf ih =>
    have h₁ : ¬ partOf s.P o src := fun hp => hn (.direct hpl ho hp)
    exact .place (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, h₁]) ho (ih fun ho' => hn (.step hpl ho ho'))

/-- A place that the value does not own stays usable. -/
theorem usable_stays {q : Nat} (h : s.Usable q) (hn : ¬ OwnedIn s.P src q) : (transferEff s src dst).Usable q := by
  induction h with
  | @frame q f pl hpl hd ho hf => exact .frame (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn]) hd ho hf
  | @place q o pl hpl hd ho _ ih =>
    have h₁ : ¬ partOf s.P o src := fun h => hn (.direct hpl ho h)
    exact .place (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, h₁]) hd ho (ih fun h => hn (.step hpl ho h))

/-- The storage that the value owns has the frame of the destination. -/
theorem frame_goes (hw : WF3 s) {q g : Nat} (hq : s.Usable q) (ho : OwnedIn s.P src q) (hd : dst < s.P.length) (hg : FrameOf (transferEff s src dst) dst g) : FrameOf (transferEff s src dst) q g := by
  induction hq with
  | frame hpl _ ho' _ => cases ho with | direct h₁ h₂ | step h₁ h₂ => rw [hpl] at h₁; cases h₁; rw [ho'] at h₂; cases h₂
  | @place q o pl hpl _ ho' _ ih =>
    by_cases hp : partOf s.P o src
    · obtain ⟨r', e, hr'⟩ := mvTo_part (h := .place o) hw hd hp
      refine .place (pl := { pl with owner := .place r' }) (by rw [transfer_P_get, hpl]; simp [ho', heldIn, hp, e]) rfl ?_
      have := transfer_pframe_part (src := src) hw hr'
      rw [pframe_iff.2 hg] at this; exact pframe_iff.1 this
    · refine .place (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho', heldIn, hp]) ho' (ih ?_)
      cases ho with
      | direct h₁ h₂ h₃ => rw [hpl] at h₁; cases h₁; rw [ho'] at h₂; cases h₂; exact absurd h₃ hp
      | step h₁ h₂ h₃ => rw [hpl] at h₁; cases h₁; rw [ho'] at h₂; cases h₂; exact h₃

/-- A part of the destination is a storage of the value only if the destination is one. -/
theorem owned_part (hw : WF3 s) {r : Nat} (hr : partOf s.P r dst) (hn : ¬ OwnedIn s.P src dst) : ¬ OwnedIn s.P src r := fun ho => by
  obtain ⟨pr, pd, h₁, h₂, h₃⟩ := hw.ownerOf hr
  refine hn ?_
  cases ho with
  | direct g₁ g₂ g₃ => rw [h₁] at g₁; cases g₁; exact .direct h₂ (h₃.symm.trans g₂) g₃
  | step g₁ g₂ g₃ => rw [h₁] at g₁; cases g₁; exact .step h₂ (h₃.symm.trans g₂) g₃

end

/-! ## The conditions (S1 §63.1–9) -/

/-- **What the state has to satisfy for the O4 of `src` to `dst`** by the current frame of `c`, whatever the value carries. Nothing is said of the state after the effect: the anchors of what goes with the value are ordered with the frame of the destination, and those that go with it are ordered with the places that stay and depend on them.

* `right`, `into`: the two exercised rights (§63.1); the first one has its own effective mode on each leaf, so that a reference to the value, even an internal one, prevents it;
* `apart`: the destination is no storage that the value owns (§63.9);
* `alone`: no authority that a part of the value holds covers a leaf of the part of the destination that will hold it (§63.8). -/
structure Movement (k : K) (S : SC) (c src dst : Nat) : Prop where
  usable : S.flat.Usable src ∧ S.flat.Usable dst
  right : ∃ g, Grounds (S.view c) .modify src g
  into : HasRight (S.view c) .modify dst
  shape : SameShape S.P src dst
  init : ∀ l ∈ region S src, S.I l = .init
  blank : ∀ l ∈ region S dst, S.I l ≠ .init
  pins : ∀ l ∈ region S src, ¬ k.Pinned l ∧ S.flat.pin l = false
  inner : ∀ q, S.flat.Usable q → GoesWith S.P src q → ∀ x, Bearing S x q → (∀ z, S.A[S.flat.effAnchor x]? = some z → ∀ p, z.holder = .place p → ¬ GoesWith S.P src p) → EffAnchorOKC S x (S.flat.pframe dst)
  outer : ∀ q, S.flat.Usable q → ¬ GoesWith S.P src q → ∀ x, Bearing S x q → ∀ z p, S.A[S.flat.effAnchor x]? = some z → z.holder = .place p → GoesWith S.P src p → ∀ f g, S.flat.pframe dst = some g → S.flat.pframe q = some f → S.ancestorC g f
  apart : ¬ OwnedIn S.P src dst
  alone : ∀ (j r r' : Nat) (y : Authority), S.A[j]? = some y → y.active = true → y.holder = .place r → partOf S.P r src → corr S.P src dst r = some r' → ∀ l ∈ y.footprint, ¬ partOf S.P l r'

section
variable {k : K} {S : SC} {c src dst : Nat}

/-- An authority in the dependences of a usable place, or held by it, is active (S1 §52). -/
theorem carried_active (hk : KInvCA S) {q x : Nat} (hq : S.flat.Usable q) (hx : Bearing S x q) : S.flat.Active x := by
  rcases hx with hx | ⟨y, hy, ya, -⟩
  · exact hk.1.2.1.1.2.2.1 q hq x hx
  · exact ⟨y, hy, ya⟩

/-- Its anchor is ordered with the frame of this place (S1 §44, §54). -/
theorem carried_ordered (hk : KInvCA S) {q x : Nat} (hq : S.flat.Usable q) (hx : Bearing S x q) : EffAnchorOKC S x (S.flat.pframe q) := by
  rcases hx with hx | ⟨y, hy, ya, yh⟩
  · exact hk.1.2.1.2.1 q hq x hx
  · exact hk.1.2.2.1 q hq x y hy ya yh

/-- What goes with the value has its frame. -/
theorem goes_frame (hk : KInvCA S) {q : Nat} (hq : S.flat.Usable q) (h : GoesWith S.P src q) : S.flat.pframe q = S.flat.pframe src := by
  have part : ∀ {r}, partOf S.P r src → S.flat.pframe r = S.flat.pframe src := fun hr => by
    obtain ⟨pr, ps, h₁, h₂, h₃⟩ := hk.1.1.2.ownerOf hr
    exact pframe_eq_of_owner h₂ h₁ h₃
  rcases h with h | h
  · exact part h
  · induction hq with
    | frame hpl _ ho' _ => cases h with | direct h₁ h₂ | step h₁ h₂ => rw [show S.P[_]? = _ from hpl] at h₁; cases h₁; rw [ho'] at h₂; cases h₂
    | @place q o pl hpl _ ho' hu ih =>
      obtain ⟨g, hg, -⟩ := hu.frameOf
      have : S.flat.pframe q = S.flat.pframe o := (pframe_iff.2 (.place hpl ho' hg)).trans (pframe_iff.2 hg).symm
      rw [this]
      cases h with
      | direct h₁ h₂ h₃ => rw [show S.P[q]? = _ from hpl] at h₁; cases h₁; rw [ho'] at h₂; cases h₂; exact part h₃
      | step h₁ h₂ h₃ => rw [show S.P[q]? = _ from hpl] at h₁; cases h₁; rw [ho'] at h₂; cases h₂; exact ih h₃

/-- **Between two places of one frame, the conditions on the anchors hold** (S1 §44, §54): the value keeps its frame, and so does what it owns. This is the case of a local, of a parameter transferred to a local, of a field of an environment and of the place of a result. -/
theorem Movement.within (hk : KInvCA S) (hu : S.flat.Usable src ∧ S.flat.Usable dst) (hf : S.flat.pframe src = S.flat.pframe dst) (hr : ∃ g, Grounds (S.view c) .modify src g) (hd : HasRight (S.view c) .modify dst) (hs : SameShape S.P src dst)
    (hi : ∀ l ∈ region S src, S.I l = .init) (hb : ∀ l ∈ region S dst, S.I l ≠ .init) (hp : ∀ l ∈ region S src, ¬ k.Pinned l ∧ S.flat.pin l = false) (ha : ¬ OwnedIn S.P src dst)
    (hl : ∀ (j r r' : Nat) (y : Authority), S.A[j]? = some y → y.active = true → y.holder = .place r → partOf S.P r src → corr S.P src dst r = some r' → ∀ l ∈ y.footprint, ¬ partOf S.P l r') : Movement k S c src dst where
  usable := hu
  right := hr
  into := hd
  shape := hs
  init := hi
  blank := hb
  pins := hp
  apart := ha
  alone := hl
  inner q hq hg x hx _ := by rw [← hf, ← goes_frame hk hq hg]; exact carried_ordered hk hq hx
  outer q hq _ x hx z p hz hh hg f g hgd hfq := by
    have := carried_ordered hk hq hx
    unfold EffAnchorOKC at this
    rw [hz] at this
    obtain ⟨z', g', hz', za, -, hg', -⟩ := anchor_active hk (carried_active hk hq hx)
    cases Option.some.inj (hz.symm.trans hz')
    have hup : S.flat.Usable p := by have := hk.1.1.2.holders _ z hz za; rw [hh] at this; exact this
    have hpf : S.flat.hframe z.holder = some g := by rw [hh]; show S.flat.pframe p = _; rw [goes_frame hk hup hg, hf]; exact hgd
    simp only [OptP] at this
    rw [hpf, hfq] at this; exact this

/-- The conditions of `Movement`, without the ordinary exercise of the destination: those that a transfer of a creation shares with an O4 (S2 C5, items 1 to 4; B7.5, phase 2). -/
structure Passage (k : K) (S : SC) (c src dst : Nat) : Prop where
  usable : S.flat.Usable src ∧ S.flat.Usable dst
  right : ∃ g, Grounds (S.view c) .modify src g
  shape : SameShape S.P src dst
  init : ∀ l ∈ region S src, S.I l = .init
  blank : ∀ l ∈ region S dst, S.I l ≠ .init
  pins : ∀ l ∈ region S src, ¬ k.Pinned l ∧ S.flat.pin l = false
  inner : ∀ q, S.flat.Usable q → GoesWith S.P src q → ∀ x, Bearing S x q → (∀ z, S.A[S.flat.effAnchor x]? = some z → ∀ p, z.holder = .place p → ¬ GoesWith S.P src p) → EffAnchorOKC S x (S.flat.pframe dst)
  outer : ∀ q, S.flat.Usable q → ¬ GoesWith S.P src q → ∀ x, Bearing S x q → ∀ z p, S.A[S.flat.effAnchor x]? = some z → z.holder = .place p → GoesWith S.P src p → ∀ f g, S.flat.pframe dst = some g → S.flat.pframe q = some f → S.ancestorC g f
  apart : ¬ OwnedIn S.P src dst
  alone : ∀ (j r r' : Nat) (y : Authority), S.A[j]? = some y → y.active = true → y.holder = .place r → partOf S.P r src → corr S.P src dst r = some r' → ∀ l ∈ y.footprint, ¬ partOf S.P l r'

theorem Movement.passage (h : Movement k S c src dst) : Passage k S c src dst := ⟨h.usable, h.right, h.shape, h.init, h.blank, h.pins, h.inner, h.outer, h.apart, h.alone⟩

/-- What the nine points of S1 §63 ask for, but the exercise of the destination (S2 C5, items 1 to 4). -/
structure PassageOK (k : K) (S : SC) (c src dst : Nat) : Prop where
  srcUsable : (S.view c).Usable src
  dstUsable : (S.view c).Usable dst
  srcRight : HasRight (S.view c) .modify src
  sameShape : SameShape (S.view c).P src dst
  srcInit : ∀ l ∈ footprint (S.view c).P src, (S.view c).I l = .init
  dstNotInit : ∀ l ∈ footprint (S.view c).P dst, (S.view c).I l ≠ .init
  disjoint : ¬ overlap (S.view c).P src dst
  noOutsideDerived : ∃ g ∈ List.range (S.view c).A.length, Grounds (S.view c) .modify src g ∧ ∀ j ∈ List.range (S.view c).A.length, ActiveDerivedOutside (S.view c) src j → RightChain (S.view c) g j
  notPinned : ∀ l ∈ footprint (S.view c).P src, ¬ k.Pinned l ∧ (S.view c).pin l = false
  depsValid : ∀ x ∈ movedDeps (S.view c) src, (S.view c).Active x
  anchorOrder : AnchorOrderC (transferEffC S c src dst)
  anchorOrderHeld : ∀ x ∈ List.range (S.view c).A.length, AnchorMoves (S.view c) src x → ∀ q ∈ List.range (S.view c).P.length, (transferEff (S.view c) src dst).Usable q →
    OptP ((transferEff (S.view c) src dst).A[x]?) (fun y => y.active = true → y.holder = .place q → EffAnchorOKC (transferEffC S c src dst) x ((transferEff (S.view c) src dst).pframe q)) True
  noSelfLock : NoLocalSelfLock (S.view c) src dst
  dstUsableAfter : (transferEff (S.view c) src dst).Usable dst

/-- **The nine points of S1 §63 from these conditions** (B6.5.1), whatever the value carries.

* §63.4 is derived from the right itself (`grounds_cover_rightChain`): an active derivative on a leaf of the source, held inside or outside, would take the effective mode of the exercised authority, unless it is this one or one of its origins;
* §63.6–7: the frame of what goes with the value becomes that of the destination, and no other frame changes; the origins do not change, so that the four cases of an anchor and of the place that bears it are `inner`, `outer`, the reflexivity of the order, and the order before the effect;
* §63.8 is read on the footprints, which the effect keeps; §63.9 on the owners. -/
theorem Passage.clauses (hk : KInvCA S) (hlive : S.Live c) (h : Passage k S c src dst) : PassageOK k S c src dst := by
  have hw : WF3 S.flat := hk.1.1.2
  have hvw : WF3 (S.view c) := (PreservationAux.view_facts hk hlive).1
  obtain ⟨hsu, hdu⟩ := h.usable
  have hv : ∀ {q}, S.flat.Usable q → (S.view c).Usable q := fun h => (usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).2 h
  have hv' : ∀ {q}, (S.view c).Usable q → S.flat.Usable q := PreservationAux.view_usable_flat hlive
  obtain ⟨g, hg⟩ := h.right
  -- the destination stays usable, in its frame
  obtain ⟨fd, hfd, hfdl⟩ := hdu.frameOf
  have hfd' : FrameOf (transferEff (S.view c) src dst) dst fd := frame_stays ((FrameOf.congr (s := S.flat) (s' := S.view c) rfl).2 hfd) h.apart
  have husable : (transferEff (S.view c) src dst).Usable dst := usable_stays (hv hdu) h.apart
  have hflat : ∀ q, (transferEffC S c src dst).flat.pframe q = (transferEff (S.view c) src dst).pframe q := fun q => S3.pframe_congr (s := transferEff (S.view c) src dst) (s' := (transferEffC S c src dst).flat) rfl q
  have hdf : S.flat.pframe dst = some fd := pframe_iff.2 hfd
  -- the frames of the places afterwards
  have owned : ∀ {q}, S.flat.Usable q → OwnedIn S.P src q → (transferEff (S.view c) src dst).pframe q = some fd := fun hq ho => pframe_iff.2 (frame_goes hvw (hv hq) ho hdu.lt hfd')
  have stays : ∀ {q}, S.flat.Usable q → ¬ OwnedIn S.P src q → (transferEff (S.view c) src dst).pframe q = S.flat.pframe q := fun hq hn => by
    obtain ⟨f, hf, -⟩ := hq.frameOf
    rw [pframe_iff.2 (frame_stays (src := src) (dst := dst) ((FrameOf.congr (s := S.flat) (s' := S.view c) rfl).2 hf) hn), pframe_iff.2 hf]
  have onDst : ∀ {r}, partOf S.P r dst → (transferEff (S.view c) src dst).pframe r = some fd := fun hr => (transfer_pframe_part (s := S.view c) (src := src) hvw hr).trans (pframe_iff.2 hfd')
  have hcorr : ∀ {r}, partOf S.P r src → ∃ r', corr S.P src dst r = some r' ∧ partOf S.P r' dst := fun {r} hr => by
    have := h.shape.1 r (List.mem_range.2 hr.1) hr
    cases hc : corr S.P src dst r with
    | none => rw [hc] at this; exact this.elim
    | some r' => exact ⟨r', rfl, corr_partOf hw hdu.lt _ _ _ (Nat.lt_succ_self _) hc⟩
  -- the holder of an active authority, and its frame
  have hA : ∀ {j : Nat} {z : Authority}, S.A[j]? = some z → (transferEffC S c src dst).A[j]? = some (if heldIn S.P src z.holder then { z with holder := mvTo S.P src dst z.holder } else z) := fun {j z} hz => by
    show (S.A.map _)[j]? = _; rw [List.getElem?_map, show S.A[j]? = some z from hz]; rfl
  have holders : ∀ {z : Authority}, HolderLive S.flat z.holder → (transferEff (S.view c) src dst).hframe (if heldIn S.P src z.holder then { z with holder := mvTo S.P src dst z.holder } else z).holder =
      if HolderMoves S.flat src z.holder then some fd else S.flat.hframe z.holder := fun {z} hl => by
    cases hh : z.holder with
    | frame f => rw [ite_eq_right (fun h : heldIn S.P src (.frame f) => h), ite_eq_right (fun h : HolderMoves S.flat src (.frame f) => h), hh]; rfl
    | place p =>
      rw [hh] at hl
      by_cases hp : partOf S.P p src
      · obtain ⟨r', hc, hr'⟩ := hcorr hp
        rw [ite_eq_left (show heldIn S.P src (.place p) from hp), ite_eq_left (show HolderMoves S.flat src (.place p) from .inl hp)]
        show (transferEff (S.view c) src dst).pframe ((corr S.P src dst p).getD dst) = _
        rw [hc]; exact onDst hr'
      · rw [ite_eq_right (show ¬ heldIn S.P src (.place p) from hp), hh]
        show (transferEff (S.view c) src dst).pframe p = _
        by_cases ho : OwnedIn S.P src p
        · rw [ite_eq_left (show HolderMoves S.flat src (.place p) from .inr ho)]; exact owned hl ho
        · rw [ite_eq_right (fun h : HolderMoves S.flat src (.place p) => h.elim hp ho)]; exact stays hl ho
  -- the order of an anchor after the effect
  have ordered : ∀ {q x : Nat}, S.flat.Usable q → Bearing S x q → ∀ {fq : Option Nat}, fq = (if GoesWith S.P src q then some fd else S.flat.pframe q) → EffAnchorOKC (transferEffC S c src dst) x fq := by
    intro q x hq hx fq hfq
    obtain ⟨z, g₀, hz, za, zo, hzf, hzl⟩ := anchor_active hk (carried_active hk hq hx)
    have he : (transferEffC S c src dst).flat.effAnchor x = S.flat.effAnchor x := effAnchor_congr (congrFun (transfer_skel (S.view c) src dst).ancs x)
    have hbefore := carried_ordered hk hq hx
    unfold EffAnchorOKC at hbefore ⊢
    rw [hz] at hbefore
    rw [he, hA hz]
    simp only [OptP] at hbefore ⊢
    have hsame : ∀ hh : Holder, (transferEffC S c src dst).flat.hframe hh = (transferEff (S.view c) src dst).hframe hh := fun hh => by
      cases hh with
      | frame => rfl
      | place p => exact hflat p
    rw [hsame, holders (hw.holders _ z hz za)]
    obtain ⟨f, hf, hfl⟩ := hq.frameOf
    have hf : S.flat.pframe q = some f := pframe_iff.2 hf
    subst hfq
    by_cases hzg : HolderMoves S.flat src z.holder <;> by_cases hqg : GoesWith S.P src q
    · rw [ite_eq_left hzg, ite_eq_left hqg]; exact (ancestorC_refl hfdl : S.ancestorC fd fd)
    · rw [ite_eq_left hzg, ite_eq_right hqg, hf]
      cases hzh : z.holder with
      | frame => rw [hzh] at hzg; exact hzg.elim
      | place p => rw [hzh] at hzg; exact h.outer q hq hqg x hx z p hz hzh hzg f fd hdf hf
    · rw [ite_eq_right hzg, ite_eq_left hqg]
      have := h.inner q hq hqg x hx fun z' hz' p hp hpg => hzg (by cases Option.some.inj (hz.symm.trans hz'); rw [hp]; exact hpg)
      unfold EffAnchorOKC at this
      rw [hz, hdf] at this; simp only [OptP] at this
      rw [hzf] at this ⊢; exact this
    · rw [ite_eq_right hzg, ite_eq_right hqg]
      rw [hzf, hf] at hbefore ⊢; exact hbefore
  -- the places that bear the authority afterwards
  have back : ∀ {q}, (transferEff (S.view c) src dst).Usable q → S.flat.Usable q := fun hq => hv' (transfer_usable_back hvw (hv hsu) hq)
  have after : ∀ {q}, S.flat.Usable q → ¬ partOf S.P q src → (transferEff (S.view c) src dst).pframe q = if GoesWith S.P src q then some fd else S.flat.pframe q := fun {q} hq hn => by
    by_cases ho : OwnedIn S.P src q
    · rw [ite_eq_left (.inr ho)]; exact owned hq ho
    · rw [ite_eq_right fun h => h.elim hn ho]; exact stays hq ho
  refine ⟨hv hsu, hv hdu, ⟨g, hg.1, hg.2.1, hg.2.2⟩, h.shape, h.init, h.blank, ?_, ⟨g, hg.1, hg, ?_⟩, h.pins, ?_, ?_, ?_, ?_, husable⟩
  · rintro ⟨l, hl, hl'⟩; exact h.blank l hl' (h.init l hl)
  · intro j _ hj
    unfold ActiveDerivedOutside at hj
    cases hz : (S.view c).A[j]? with
    | none => rw [hz] at hj; exact hj.elim
    | some z =>
      rw [hz] at hj
      obtain ⟨l, hl, hl'⟩ := hj.2.2.2
      exact grounds_cover_rightChain (s := S.view c) hk.1.2.1.1.1 hg hz hj.1 hl hl'
  · intro b hb
    obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
    refine hk.1.2.1.1.2.2.1 q ?_ b hb
    rcases of_decide_eq_true (List.mem_filter.1 hq).2 with h | ⟨-, hu⟩
    · exact usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) h hsu
    · exact hv' hu
  · intro q hq x hx
    have hq₀ : (transferEff (S.view c) src dst).Usable q := (usable_mem_congr (t := (transferEffC S c src dst).flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).2 hq
    rw [hflat]
    have hx : x ∈ (if partOf S.P q src then [] else S.D q ++ movedTo (S.view c) src dst q) := hx
    split at hx
    · cases hx
    · rename_i hn
      rcases List.mem_append.1 hx with hx | hx
      · exact ordered (back hq₀) (.inl hx) (after (back hq₀) hn)
      · obtain ⟨r, hr, hc, hx⟩ := PreservationAux.mem_movedTo'.1 hx
        refine ordered (q := r) (usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr hsu) (.inl hx) ?_
        rw [ite_eq_left (.inl hr)]
        exact onDst (corr_partOf hw hdu.lt _ _ _ (Nat.lt_succ_self _) hc)
  · intro x _ _ q _ hq
    cases hz : S.A[x]? with
    | none =>
      have : (transferEff (S.view c) src dst).A[x]? = none := by show (S.A.map _)[x]? = _; rw [List.getElem?_map, hz]; rfl
      rw [this]; trivial
    | some z =>
      rw [show (transferEff (S.view c) src dst).A[x]? = _ from hA hz]
      intro za hh
      have za : z.active = true := by split at za <;> exact za
      by_cases hp : heldIn S.P src z.holder
      · rw [ite_eq_left hp] at hh
        cases hzh : z.holder with
        | frame => rw [hzh] at hp; exact hp.elim
        | place r =>
          rw [hzh] at hp hh
          obtain ⟨r', hc, hr'⟩ := hcorr hp
          have hh : Holder.place ((corr S.P src dst r).getD dst) = .place q := hh
          rw [hc] at hh
          obtain rfl : r' = q := Holder.place.inj hh
          refine ordered (q := r) (usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hp hsu) (.inr ⟨z, hz, za, hzh⟩) ?_
          rw [ite_eq_left (.inl hp)]; exact onDst hr'
      · rw [ite_eq_right hp] at hh
        have hn : ¬ partOf S.P q src := fun h => hp (by rw [hh]; exact h)
        exact ordered (back hq) (.inr ⟨z, hz, za, hh⟩) (after (back hq) hn)
  · intro j _ hj hself
    cases hz : (S.view c).A[j]? with
    | none => rw [hz] at hj; exact hj
    | some z =>
      rw [hz] at hj
      have hj : heldIn S.P src z.holder := hj
      unfold SelfLock at hself
      rw [show (transferEff (S.view c) src dst).A[j]? = _ from hA hz, ite_eq_left hj] at hself
      obtain ⟨za, l, hl, hl'⟩ := hself
      cases hzh : z.holder with
      | frame => rw [hzh] at hj; exact hj
      | place r =>
        rw [hzh] at hj hl'
        obtain ⟨r', hc, -⟩ := hcorr hj
        have hl' : l ∈ footprint (transferEff (S.view c) src dst).P ((corr S.P src dst r).getD dst) := hl'
        rw [hc, transfer_footprint] at hl'
        exact h.alone j r r' z hz za hzh hj hc l hl (mem_footprint.1 hl').2.2

/-- The same for an O4, with the exercise of its destination. -/
theorem Movement.legal (hk : KInvCA S) (h : Movement k S c src dst) : TransferPreC k S c src dst :=
  have g := h.passage.clauses hk (SC.live_of_hasRight h.into)
  ⟨g.srcUsable, g.dstUsable, g.srcRight, h.into, g.sameShape, g.srcInit, g.dstNotInit, g.disjoint, g.noOutsideDerived, g.notPinned, g.depsValid, g.anchorOrder, g.anchorOrderHeld, g.noSelfLock, g.dstUsableAfter⟩

end

/-! ## The request (B6.5.1) -/

section
variable {Θ : Contracts} {st st' : Shared} {c src dst a a' : Nat} {o : Obs} {w : Edge × Option LVal}

/-- **The O4 of an environment is legal** (S1 §63.1–9; B6.5.1), contract included: the contents go between leaves of one class and type (B3.9.1), and none relies on a protocol. No success is assumed. -/
theorem Movement.request (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (h : Movement Θ.ks.toK st.S c src dst) (hx : HXfer Θ st.S.P src dst) (hu : Unsynced Θ st.S src ∧ Unsynced Θ st.S dst) : Legal c (.transfer a src a' dst : Demand Θ) st :=
  have hpre : KPre c (.transfer a src a' dst : Demand Θ) st := h.legal hk
  ⟨hpre, encap_of_no_entry hL hpre, hx, fun l hl h => absurd h (hu.1 l hl), fun l hl h => absurd h (hu.2 l hl)⟩

/-- **An active derivative that covers the source is never the first obstacle** (S1 §63.4): with the exercised right of §63.1, it is this right or one of its origins. A reference to the value, held outside or inside, is refused by §63.1 already, because it takes the effective mode of every other right on its leaves. -/
theorem outside_subsumed {S : SC} (hk : KInvCA S) {g : Nat} (hg : Grounds (S.view c) .modify src g) : ∀ j, ActiveDerivedOutside (S.view c) src j → RightChain (S.view c) g j := fun j hj => by
  unfold ActiveDerivedOutside at hj
  cases hz : (S.view c).A[j]? with
  | none => rw [hz] at hj; exact hj.elim
  | some z => rw [hz] at hj; obtain ⟨l, hl, hl'⟩ := hj.2.2.2; exact grounds_cover_rightChain (s := S.view c) hk.1.2.1.1.1 hg hz hj.1 hl hl'

/-! ## What goes with the value (S1 §63, effect; B6.5.1) -/

/-- **The transport is positional** (S1 §63, effect): each part `r` of the source has one part of the destination, which receives its authorities, the property of its storages, its dependences and its content. An authority that a part does not hold keeps its holder; a storage that is only owned stays where it is, with its parts
and its contents. The source can be a part of a larger value: the rest of this value keeps what it has. -/
theorem moved_whole (hk : KInvCA st.S) (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') : ∀ r, partOf st.S.P r src → ∃ r', corr st.S.P src dst r = some r' ∧ partOf st.S.P r' dst ∧
    (∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → y.holder = .place r → st'.S.A[j]? = some { y with holder := .place r' }) ∧
    (∀ (q : Nat) (pl : Place), st.S.P[q]? = some pl → pl.owner = .place r → st'.S.P[q]? = some { pl with owner := .place r' }) ∧
    (st'.S.D r = [] ∧ ∀ x ∈ st.S.D r, x ∈ st'.S.D r') ∧ (isLeaf st.S.P r → st'.V r' = st.V r ∧ st'.S.I r' = .init ∧ st'.S.I r = .moved) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = transferEffC st.S c src dst := hS
  have hw : WF3 st.S.flat := hk.1.1.2
  have hd : dst < st.S.P.length := hpre.dstUsable.lt
  intro r hr
  obtain ⟨r', hc⟩ : ∃ r', corr st.S.P src dst r = some r' := by
    have := hpre.sameShape.1 r (List.mem_range.2 hr.1) hr
    cases hc : corr st.S.P src dst r with
    | none => rw [show corr (st.S.view c).P src dst r = none from hc] at this; exact this.elim
    | some r' => exact ⟨r', rfl⟩
  have hr' : partOf st.S.P r' dst := corr_partOf hw hd _ _ _ (Nat.lt_succ_self _) hc
  refine ⟨r', hc, hr', fun j y hy hh => ?_, fun q pl hp ho => ?_, ⟨?_, fun x hx => ?_⟩, fun hl => ?_⟩
  · rw [hS]
    show (st.S.A.map _)[j]? = _
    rw [List.getElem?_map, hy, Option.map_some]
    refine congrArg some ((ite_eq_left (show heldIn st.S.P src y.holder by rw [hh]; exact hr)).trans ?_)
    rw [hh]; show { y with holder := Holder.place ((corr st.S.P src dst r).getD dst) } = _; rw [hc]; rfl
  · rw [hS, moved_place hp, ite_eq_left (show heldIn st.S.P src pl.owner by rw [ho]; exact hr), ho]
    show some { pl with owner := Holder.place ((corr st.S.P src dst r).getD dst) } = _; rw [hc]; rfl
  · rw [hS]; exact ite_eq_left hr
  · have hn : ¬ partOf st.S.P r' src := PreservationAux.not_partOf_src' hw hpre.disjoint hr'
    rw [hS]
    show x ∈ (if partOf st.S.P r' src then [] else st.S.D r' ++ movedTo (st.S.view c) src dst r')
    rw [ite_eq_right hn]
    exact List.mem_append_right _ (PreservationAux.mem_movedTo'.2 ⟨r, hr, hc, hx⟩)
  · have hrs : r ∈ region st.S src := mem_footprint.2 ⟨hr.1, hl, hr⟩
    have hrd := (SyncInitAux.corr_leaf' (t := st.S.flat) hw hd hpre.sameShape hrs hc).1
    refine ⟨?_, ?_, ?_⟩
    · rw [hs.2.2.2.1]; show moveContents st.S src dst st.V r' = _
      unfold moveContents; rw [sourceOf_corr hw hd hrs hc]
    · rw [hS]; exact ite_eq_left hrd
    · rw [hS]; exact (ite_eq_right fun h => hpre.disjoint ⟨r, hrs, h⟩).trans (ite_eq_left hrs)

/-- What the value does not hold keeps its holder, and what it does not own keeps its owner. -/
theorem moved_apart (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') : (∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → ¬ heldIn st.S.P src y.holder → st'.S.A[j]? = some y) ∧
    (∀ (q : Nat) (pl : Place), st.S.P[q]? = some pl → ¬ heldIn st.S.P src pl.owner → st'.S.P[q]? = some pl) ∧ ∀ l, l ∉ region st.S src → l ∉ region st.S dst → st'.S.I l = st.S.I l := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = transferEffC st.S c src dst := hS
  refine ⟨fun j y hy hh => ?_, fun q pl hp ho => ?_, fun l h₁ h₂ => ?_⟩
  · rw [hS]; show (st.S.A.map _)[j]? = _; rw [List.getElem?_map, hy, Option.map_some]; exact congrArg some (ite_eq_right hh)
  · rw [hS, moved_place hp, ite_eq_right ho]
  · rw [hS]; exact (ite_eq_right h₂).trans (ite_eq_right h₁)

/-- A place is a part of `r` when it is `r` or when its parent is a part of it. -/
theorem part_step {s : S3} (hw : WF3 s) {l p r : Nat} (hp : parentOf s.P l = some p) (hl : l < s.P.length) : partOf s.P l r ↔ l = r ∨ partOf s.P p r := by
  have hlt := WF3.parent_lt hw hp
  constructor
  · rintro ⟨-, h⟩
    refine h.imp_right fun h => ?_
    rw [chain_cons hp hlt.1] at h
    exact ⟨Nat.lt_trans hlt.1 hl, (List.mem_cons.1 h).imp Eq.symm id⟩
  · rintro (rfl | ⟨-, h⟩)
    · exact ⟨hl, .inl rfl⟩
    · refine ⟨hl, .inr ?_⟩
      rw [chain_cons hp hlt.1]
      rcases h with rfl | h
      · exact .head _
      · exact .tail _ h

/-- **The correspondence of an O4 keeps the parts, in both directions** (S1 §63.2). -/
theorem corr_parts {s : S3} (hw : WF3 s) {src dst : Nat} (hd : dst < s.P.length) {r r' : Nat} (hr : partOf s.P r src) (hc : corr s.P src dst r = some r') :
    ∀ n l l', l < n → partOf s.P l src → corr s.P src dst l = some l' → (partOf s.P l r ↔ partOf s.P l' r')
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, l, l', hn, hl, hcl => by
    have hr' := corr_partOf hw hd _ r r' (Nat.lt_succ_self _) hc
    have hl' := corr_partOf hw hd _ l l' (Nat.lt_succ_self _) hcl
    have hinj : l' = r' → l = r := fun e => SyncInitAux.corr_inj hw hd (l + r + 1) l r (by omega) (by omega) hcl (e ▸ hc) hl hr
    by_cases hls : l = src
    · subst hls
      rw [corr_src] at hcl; cases hcl
      constructor
      · intro h
        obtain rfl : l = r := Nat.le_antisymm (partOf_le hr) (partOf_le h)
        rw [corr_src] at hc; cases hc; exact ⟨hd, .inl rfl⟩
      · intro h
        exact hinj (Nat.le_antisymm (partOf_le hr') (partOf_le h)) ▸ ⟨hl.1, .inl rfl⟩
    · obtain ⟨p, hp, hpl, -⟩ := mem_chain (hl.2.resolve_left hls)
      obtain ⟨p', hcp, hp', hlt'⟩ := SyncInitAux.corr_parent hls hp hpl hcl
      have ih := corr_parts hw hd hr hc n p p' (by omega) ((part_step hw hp hl.1).1 hl |>.resolve_left hls) hcp
      rw [part_step hw hp hl.1, part_step hw hp' hlt', ih]
      exact or_congr ⟨fun e => by subst e; exact Option.some.inj (hcl.symm.trans hc), hinj⟩ Iff.rfl

theorem region_nodup (S : SC) (q : Nat) : (region S q).Nodup := List.nodup_range.sublist List.filter_sublist

/-- The termination contract reads the contents of the leaves, whatever the places and the state (Spec 4): the declared condition for a duty to go with its value. -/
def ByContents (Θ : Contracts) : Prop := ∀ (e e' : EndPoint) (q q' : Nat) (ls ls' : List (Nat × Option Nat)) (k : Boundary), (ls.map (·.2)).Perm (ls'.map (·.2)) → (Θ.EndAdmissible e (.place q ls) k ↔ Θ.EndAdmissible e' (.place q' ls') k)

/-- **A duty goes with its value** (B2.3.2; B5.6.4; B6.8.1): it is due at the part of the destination exactly when it was at the part of the source. -/
theorem moved_duty (hk : KInvCA st.S) (hT : ByContents Θ) (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') {r r' : Nat} (hr : partOf st.S.P r src) (hc : corr st.S.P src dst r = some r') : Owing Θ st r ↔ Owing Θ st' r' := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hpre : TransferPreC Θ.ks.toK st.S c src dst := hpre
  have hS : st'.S = transferEffC st.S c src dst := hS
  have hw : WF3 st.S.flat := hk.1.1.2
  have hd : dst < st.S.P.length := hpre.dstUsable.lt
  obtain ⟨-, -, fR, fU, -, -⟩ := transfer_facts hk hpre
  have hlive : st.S.Live c := SC.live_of_hasRight hpre.srcRight
  have hr' : partOf st.S.P r' dst := corr_partOf hw hd _ _ _ (Nat.lt_succ_self _) hc
  have hu : st.S.flat.Usable r := usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr (PreservationAux.view_usable_flat hlive hpre.srcUsable)
  have hu' : st'.S.flat.Usable r' := by rw [hS, fU]; exact usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr' (PreservationAux.view_usable_flat hlive hpre.dstUsable)
  -- the leaves of the two parts, with their contents
  have hin : ∀ {l}, l ∈ region st.S r → l ∈ region st.S src := fun hl => footprint_sub hw hr hl
  have hcorr : ∀ l ∈ region st.S r, ∃ l', corr st.S.P src dst l = some l' := fun l hl => by
    have := hpre.sameShape.1 l (List.mem_range.2 (mem_footprint.1 hl).1) (mem_footprint.1 (hin hl)).2.2
    cases hc : corr st.S.P src dst l with
    | none => rw [show corr (st.S.view c).P src dst l = none from hc] at this; exact this.elim
    | some r' => exact ⟨r', rfl⟩
  let φ : Nat → Nat := fun l => (corr st.S.P src dst l).getD 0
  have hφ : ∀ l ∈ region st.S r, corr st.S.P src dst l = some (φ l) := fun l hl => by obtain ⟨l', h⟩ := hcorr l hl; show _ = some ((corr st.S.P src dst l).getD 0); rw [h]; rfl
  have hperm : ((region st.S r).map φ).Perm (region st'.S r') := by
    refine (List.perm_ext_iff_of_nodup ?_ (region_nodup _ _)).2 fun l' => ?_
    · refine List.pairwise_map.2 ((region_nodup _ _).imp_of_mem fun {l q} hl hq hne e => hne ?_)
      exact SyncInitAux.corr_inj (t := st.S.flat) hw hd (l + q + 1) l q (by omega) (by omega) (hφ l hl) (e ▸ hφ q hq) (mem_footprint.1 (hin hl)).2.2 (mem_footprint.1 (hin hq)).2.2
    · rw [hS, fR, List.mem_map]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨h₁, h₂⟩ := SyncInitAux.corr_leaf' (t := st.S.flat) hw hd hpre.sameShape (hin hl) (hφ l hl)
        refine mem_footprint.2 ⟨(mem_footprint.1 h₁).1, h₂, ?_⟩
        exact (corr_parts (s := st.S.flat) hw hd hr hc _ l _ (Nat.lt_succ_self _) (mem_footprint.1 (hin hl)).2.2 (hφ l hl)).1 (mem_footprint.1 hl).2.2
      · intro hl'
        obtain ⟨l, e⟩ := sourceOf_dst hw hpre.sameShape hd (footprint_sub hw hr' hl')
        obtain ⟨h₁, h₂⟩ := sourceOf_some e
        have hl : l ∈ region st.S r := mem_footprint.2 ⟨(mem_footprint.1 h₁).1, (mem_footprint.1 h₁).2.1,
          (corr_parts (s := st.S.flat) hw hd hr hc _ l l' (Nat.lt_succ_self _) (mem_footprint.1 h₁).2.2 h₂).2 (mem_footprint.1 hl').2.2⟩
        exact ⟨l, hl, by show (corr st.S.P src dst l).getD 0 = l'; rw [h₂]; rfl⟩
  have hcont : ∀ l ∈ region st.S r, st'.V (φ l) = st.V l := fun l hl => by
    rw [hs.2.2.2.1]; show moveContents st.S src dst st.V (φ l) = _
    unfold moveContents; rw [sourceOf_corr hw hd (hin hl) (hφ l hl)]
  have hsame : (((region st.S r).map fun l => (l, st.V l)).map (·.2)).Perm (((region st'.S r').map fun l => (l, st'.V l)).map (·.2)) := by
    rw [List.map_map, List.map_map]
    refine (List.Perm.of_eq ?_).trans (hperm.map st'.V)
    rw [List.map_map]
    exact List.map_congr_left fun l hl => (hcont l hl).symm
  unfold Owing
  constructor
  · rintro ⟨-, c', k, h⟩; exact ⟨hu', c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).2 h')⟩
  · rintro ⟨-, c', k, h⟩; exact ⟨hu, c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).1 h')⟩

end

/-! ## The exercise of what was moved (B3.2.3; B6.5.1; B6.6.3) -/

section
variable {s : S3} {src dst : Nat} {m : Mode}

/-- A route reads the authorities, the places and the current frame only. -/
theorem route_same {s s' : S3} (hA : s'.A = s.A) (hP : s'.P = s.P) (ht : s'.top = s.top) {m : Mode} : ∀ {l : List Nat} {b : Nat}, RouteTo s m b l → RouteTo s' m b l
  | [], _, ⟨y, h₁, h₂, h₃, h₄⟩ => ⟨y, by rw [hA]; exact h₁, h₂, h₃, by rw [ht]; exact h₄⟩
  | _ :: _, _, ⟨⟨y, p, h₁, h₂, h₃, h₄, h₅⟩, hl⟩ => ⟨⟨y, p, by rw [hA]; exact h₁, h₂, h₃, h₄, fun k hk => by rw [hP] at hk; rw [effective_of_A hA]; exact h₅ k hk⟩, route_same hA hP ht hl⟩

/-- A route goes through the O4 when the value holds none of its links (S1 §43, §63): no effective mode depends on a holder. -/
theorem route_moved : ∀ {l : List Nat} {b : Nat}, RouteTo s m b l → (∀ a ∈ b :: l, ∀ y, s.A[a]? = some y → ¬ heldIn s.P src y.holder) → RouteTo (transferEff s src dst) m b l := by
  have same : ∀ {b : Nat} {y : Authority}, s.A[b]? = some y → ¬ heldIn s.P src y.holder → (transferEff s src dst).A[b]? = some y := fun hy hn => by rw [transfer_A_get, hy, Option.map_some, ite_eq_right hn]
  intro l
  induction l with
  | nil => rintro b ⟨y, h₁, h₂, h₃, h₄⟩ hn; exact ⟨y, same h₁ (hn b (.head _) y h₁), h₂, h₃, h₄⟩
  | cons a l ih =>
    rintro b ⟨⟨y, p, h₁, h₂, h₃, h₄, h₅⟩, hl⟩ hn
    refine ⟨⟨y, p, same h₁ (hn b (.head _) y h₁), h₂, h₃, h₄, fun k hk => ?_⟩, ih hl fun a' ha => hn a' (.tail _ ha)⟩
    rw [transfer_footprint] at hk
    rw [(transfer_skel s src dst).effective]; exact h₅ k hk

/-- **The entry of the route of a moved authority is replaced by the place that holds it now** (B3.2.3; B6.5.1): an authority that the part `r` of the value holds is exercised after the O4 through the part `r'` of the destination, when the frame has, before the O4, a route of the mode `m` to an authority that covers `r'`, and the value
holds no link of this route. The effective mode on each leaf is the one before. Nothing is assumed of the exercise afterwards. -/
theorem moved_exercise {x b r r' : Nat} {l : List Nat} {y : Authority} (hy : s.A[x]? = some y) (ya : y.active = true) (ym : m.le y.mode) (hh : y.holder = .place r) (hr : partOf s.P r src) (hc : corr s.P src dst r = some r')
    (hl : RouteTo s m b l) (hn : ∀ a ∈ b :: l, ∀ y, s.A[a]? = some y → ¬ heldIn s.P src y.holder) (hcov : ∀ k ∈ footprint s.P r', Access.Allows (effective s b k) m) :
    RouteTo (transferEff s src dst) m x (b :: l) ∧ ∀ k, effective (transferEff s src dst) x k = effective s x k := by
  refine ⟨⟨⟨{ y with holder := .place r' }, r', ?_, ya, ym, rfl, fun k hk => ?_⟩, route_moved hl hn⟩, fun k => (transfer_skel s src dst).effective x k⟩
  · rw [transfer_A_get, hy, Option.map_some, ite_eq_left (show heldIn s.P src y.holder by rw [hh]; exact hr), hh]
    show some { y with holder := Holder.place ((corr s.P src dst r).getD dst) } = _; rw [hc]; rfl
  · rw [transfer_footprint] at hk
    rw [(transfer_skel s src dst).effective]; exact hcov k hk

end

/-- An effect that keeps the stacks keeps the current frame of a live context (S2 C2). -/
theorem view_top_kept {S : SC} {t : S3} {c : Nat} (hl : S.Live c) : ((S.set t).view c).top = (S.view c).top := by
  have : ((S.set t).view c).F = (S.view c).F := by
    show (if (S.set t).Live c then _ else _) = if S.Live c then _ else _
    rw [ite_eq_left (show (S.set t).Live c from hl), ite_eq_left hl]; rfl
  unfold S3.top; rw [this]

/-- The same on the state after an O4 of the machine: the frame exercises the moved authority, whose identity, origin and footprint are the same. -/
theorem moved_usable {Θ : Contracts} {st st' : Shared} {c src dst a a' : Nat} {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') {m : Mode} {x b r r' : Nat} {l : List Nat} {y : Authority}
    (hy : st.S.A[x]? = some y) (ya : y.active = true) (ym : m.le y.mode) (hh : y.holder = .place r) (hr : partOf st.S.P r src) (hc : corr st.S.P src dst r = some r') (hl : RouteTo (st.S.view c) m b l)
    (hn : ∀ a ∈ b :: l, ∀ y, st.S.A[a]? = some y → ¬ heldIn st.S.P src y.holder) (hcov : ∀ k ∈ region st.S r', Access.Allows (effective st.S.flat b k) m) :
    (st'.S.view c).ExercisableAt x m ∧ ∀ k, effective st'.S.flat x k = effective st.S.flat x k := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = transferEffC st.S c src dst := hS
  obtain ⟨h₁, h₂⟩ := moved_exercise (s := st.S.view c) hy ya ym hh hr hc hl hn hcov
  rw [hS]; exact ⟨exercise_route.2 ⟨_, route_same (s := transferEff (st.S.view c) src dst) (s' := (transferEffC st.S c src dst).view c) rfl rfl (view_top_kept (SC.live_of_hasRight hpre.srcRight)) h₁⟩, h₂⟩

end Ern.ControlFlow
