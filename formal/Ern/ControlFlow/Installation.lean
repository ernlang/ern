import Ern.ControlFlow.Shapes
import Ern.MemoryModel.Access.TransferSource

/-!
# The installation of the operands (B4.4.1, B4.5.2–3; S1 §63, §67)

* `Plain`: the place holds no active authority, owns no usable storage and has no dependency. It is the fragment of the direct moves
  represented here: what is outside is not said to be illegal;
* `move_legal`: the O4 of such a place to a fresh local, through an exclusive right, satisfies each condition of S1 §63. The exception of §63.4
  is exact: the only derived authorities that cover the source are the right that the O4 exercises and its origins;
* `plain_step`: a step that acts on no place overlapping it keeps it plain.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The sources that carry no resource (B4.5.2) -/

/-- The value at `x` moves alone (S1 §63.6–§63.8; B4.5.2): no part of it holds an active authority, owns a usable storage or has an anchor. -/
structure Plain (S : SC) (x : Nat) : Prop where
  holds : ∀ (j : Nat) (y : Authority), S.A[j]? = some y → y.active = true → ∀ q, y.holder = .place q → ¬ partOf S.P q x
  owns : ∀ q, S.flat.Usable q → ∀ pl r, S.P[q]? = some pl → pl.owner = .place r → ¬ partOf S.P r x
  deps : ∀ r, partOf S.P r x → S.D r = []

section
variable {S : SC} {x : Nat}

/-- No usable storage is owned by a plain value, directly or transitively. -/
theorem Plain.not_owned (h : Plain S x) {q : Nat} (hu : S.flat.Usable q) : ¬ OwnedIn S.P x q := by
  induction hu with
  | frame hp _ ho _ =>
    intro how
    cases how with
    | direct h₁ h₂ | step h₁ h₂ => rw [show S.flat.P = S.P from rfl] at hp; rw [hp] at h₁; cases h₁; rw [ho] at h₂; cases h₂
  | @place q o pl hp hd ho hu ih =>
    intro how
    cases how with
    | direct h₁ h₂ h₃ =>
      rw [show S.flat.P = S.P from rfl] at hp; rw [hp] at h₁; cases h₁; rw [ho] at h₂; cases h₂
      exact h.owns q (.place hp hd ho hu) pl _ hp ho h₃
    | step h₁ h₂ h₃ =>
      rw [show S.flat.P = S.P from rfl] at hp; rw [hp] at h₁; cases h₁; rw [ho] at h₂; cases h₂
      exact ih h₃

/-! ## The O4 of a plain source (S1 §63) -/

theorem moved_place {c src dst q : Nat} {pl : Place} (hp : S.P[q]? = some pl) :
    (transferEffC S c src dst).P[q]? = some (if heldIn S.P src pl.owner then { pl with owner := mvTo S.P src dst pl.owner } else pl) := by
  show (transferEff (S.view c) src dst).P[q]? = _
  rw [transfer_P_get, show (S.view c).P[q]? = some pl from hp]; rfl

/-- The O4 of a plain value changes no usable place (S1 §63, effect): the storage that moves would be owned by the value. -/
theorem Plain.moves_none (h : Plain S x) (hw : WF3 S.flat) (hx : S.flat.Usable x) {c dst q : Nat} :
    ((transferEffC S c x dst).flat.Usable q ↔ S.flat.Usable q) ∧ (S.flat.Usable q → (transferEffC S c x dst).P[q]? = S.P[q]?) := by
  have keep : ∀ {q : Nat} {pl : Place}, S.flat.Usable q → S.P[q]? = some pl → ¬ heldIn S.P x pl.owner := fun {q pl} hu hp hh => by
    cases ho : pl.owner with
    | frame f => rw [ho] at hh; exact hh
    | place r => rw [ho] at hh; exact h.owns q hu pl r hp ho hh
  have same : ∀ {q}, S.flat.Usable q → (transferEffC S c x dst).P[q]? = S.P[q]? := fun {q} hu => by
    obtain ⟨pl, hp⟩ : ∃ pl, S.P[q]? = some pl := ⟨_, List.getElem?_eq_getElem hu.lt⟩
    rw [moved_place hp, ite_eq_right (keep hu hp), hp]
  refine ⟨⟨fun hu => ?_, fun hu => ?_⟩, same⟩
  · induction hu with
    | @frame q f pl hp hd ho hf =>
      have hlt : q < S.P.length := by have := lt_of_getElem? hp; rwa [show (transferEffC S c x dst).flat.P.length = S.P.length from transfer_len (S.view c) x dst] at this
      obtain ⟨pl₀, hp₀⟩ : ∃ pl, S.P[q]? = some pl := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [show (transferEffC S c x dst).flat.P[q]? = _ from moved_place hp₀] at hp
      cases hp
      split at ho
      · rename_i hh
        cases hw' : pl₀.owner with
        | frame g => rw [hw'] at hh; exact hh.elim
        | place r => rw [hw'] at ho; cases ho
      · exact .frame hp₀ hd ho hf
    | @place q o pl hp hd ho _ ih =>
      have hlt : q < S.P.length := by have := lt_of_getElem? hp; rwa [show (transferEffC S c x dst).flat.P.length = S.P.length from transfer_len (S.view c) x dst] at this
      obtain ⟨pl₀, hp₀⟩ : ∃ pl, S.P[q]? = some pl := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [show (transferEffC S c x dst).flat.P[q]? = _ from moved_place hp₀] at hp
      cases hp
      split at ho
      · rename_i hh
        cases hw' : pl₀.owner with
        | frame g => rw [hw'] at hh; exact hh.elim
        | place r =>
          rw [hw'] at hh
          have hu : S.flat.Usable q := .place hp₀ hd hw' (usable_of_partOf hw _ r x (Nat.lt_succ_self r) hh hx)
          exact absurd hh (h.owns q hu pl₀ r hp₀ hw')
      · exact .place hp₀ hd ho ih
  · induction hu with
    | frame hp hd ho hf => exact .frame ((same (.frame hp hd ho hf)).trans hp) hd ho hf
    | place hp hd ho hu ih => exact .place ((same (.place hp hd ho hu)).trans hp) hd ho ih

theorem Plain.frame_same (h : Plain S x) (hw : WF3 S.flat) (hx : S.flat.Usable x) {c dst q : Nat} (hq : S.flat.Usable q) :
    (transferEffC S c x dst).flat.pframe q = S.flat.pframe q := by
  obtain ⟨f, hf, -⟩ := hq.frameOf
  have : FrameOf (transferEffC S c x dst).flat q f := by
    induction hq with
    | frame hp hd ho hF =>
      have := hf.det (.frame hp ho); subst this
      exact .frame ((h.moves_none hw hx).2 (.frame hp hd ho hF) |>.trans hp) ho
    | @place q o pl hp hd ho hu ih =>
      cases hf with
      | frame hp' ho' => rw [hp] at hp'; cases hp'; rw [ho] at ho'; cases ho'
      | place hp' ho' hf' =>
        rw [hp] at hp'; cases hp'; rw [ho] at ho'; cases ho'
        exact .place ((h.moves_none hw hx).2 (.place hp hd ho hu) |>.trans hp) ho (ih hf')
  rw [pframe_iff.2 this, pframe_iff.2 hf]

/-- **The O4 of a plain value is legal** (S1 §63.1–§63.9; B4.5.2): from an exercised `Modify` with its own effective mode on each leaf of the source, a right over the
destination, one ordered shape, `Init` leaves without a pin in the source and none in the destination. Each other condition is derived, that of S1 §63.4
included: an active derivative on a leaf would take the effective mode of the exercised authority, and an ancestor is in its chain. -/
theorem plain_transfer {k : K} (hk : KInvCA S) {c a src dst : Nat} (hlive : S.Live c) (hg : Grounds (S.view c) .modify src a) (hsu : S.flat.Usable src)
    (hdr : HasRight (S.view c) .modify dst) (hdu : S.flat.Usable dst)
    (hshape : SameShape S.P src dst) (hinit : ∀ l ∈ region S src, S.I l = .init) (hblank : ∀ l ∈ region S dst, S.I l ≠ .init)
    (hpin : ∀ l ∈ region S src, ¬ k.Pinned l ∧ S.flat.pin l = false) (hpl : Plain S src) : TransferPreC k S c src dst := by
  have hw : WF3 S.flat := hk.1.1.2
  have hv : ∀ {q}, S.flat.Usable q → (S.view c).Usable q := fun h => (usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).2 h
  have hv' : ∀ {q}, (S.view c).Usable q → S.flat.Usable q := PreservationAux.view_usable_flat hlive
  have hsr : HasRight (S.view c) .modify src := ⟨a, hg.1, hg.2.1, hg.2.2⟩
  -- the origins and the effective anchors do not change
  have hanc : ∀ j, (transferEff (S.view c) src dst).ancs j = (S.view c).ancs j := fun j => congrFun (transfer_skel (S.view c) src dst).ancs j
  have hactive : ∀ {j : Nat} {z : Authority}, S.A[j]? = some z → z.active = true → ¬ heldIn S.P src z.holder := fun {j z} hz za hh => by
    cases ho : z.holder with
    | frame g => rw [ho] at hh; exact hh
    | place q => rw [ho] at hh; exact hpl.holds j z hz za q ho hh
  have hA : ∀ {j : Nat} {z : Authority}, S.A[j]? = some z → z.active = true → (transferEffC S c src dst).A[j]? = some z := fun {j z} hz za => by
    show (S.A.map _)[j]? = _
    rw [List.getElem?_map, hz, Option.map_some]; exact congrArg some (ite_eq_right (hactive hz za))
  have anchored : ∀ {j : Nat} {z : Authority} {q : Nat}, S.A[j]? = some z → z.active = true → S.flat.Usable q → EffAnchorOKC S j (S.flat.pframe q) →
      EffAnchorOKC (transferEffC S c src dst) j ((transferEffC S c src dst).flat.pframe q) := by
    intro j z q hz za hq hok
    obtain ⟨r, hr⟩ := PreservationAux.effAnchorOKC_get hok
    have hra : r.active = true := by
      have hr' := effAnchor_mem S.flat j
      rcases hr' with e | hm
      · rw [e, hz] at hr; cases hr; exact za
      · obtain ⟨w, hw', wa⟩ := I2.ancs_active hk.1.2.1.1.2.1 ⟨z, hz, za⟩ _ hm
        rw [show S.flat.A[_]? = some r from hr] at hw'; cases hw'; exact wa
    have he : (transferEffC S c src dst).flat.effAnchor j = S.flat.effAnchor j := effAnchor_congr (hanc j)
    rw [hpl.frame_same hw hsu hq]
    refine PreservationAux.effAnchorOKC_of_same hr (by rw [he]; exact hA hr hra) ?_ (fun g f _ h => h) hok
    cases hh : r.holder with
    | frame g => rfl
    | place p =>
      have := hw.holders _ r hr hra
      rw [hh] at this
      exact hpl.frame_same hw hsu this
  refine ⟨hv hsu, hv hdu, hsr, hdr, hshape, hinit, hblank, ?_, ⟨a, hg.1, hg, ?_⟩, hpin, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨l, hl, hl'⟩; exact hblank l hl' (hinit l hl)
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
    rcases of_decide_eq_true (List.mem_filter.1 hq).2 with h | ⟨h, hu⟩
    · rw [show (S.view c).D q = [] from hpl.deps q h] at hb; cases hb
    · exact absurd h (hpl.not_owned (hv' hu))
  · intro q hq b hb
    have hq' := (hpl.moves_none hw hsu).1.1 hq
    have hb' : b ∈ S.D q := by
      have hb : b ∈ (if partOf S.P q src then [] else S.D q ++ movedTo (S.view c) src dst q) := hb
      split at hb
      · cases hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact hb
        · obtain ⟨r, hr, hb⟩ := List.mem_flatMap.1 hb
          rw [show (S.view c).D r = [] from hpl.deps r (of_decide_eq_true (List.mem_filter.1 hr).2).1] at hb; cases hb
    obtain ⟨z, hz, za⟩ := hk.1.2.1.1.2.2.1 q hq' b hb'
    exact anchored hz za hq' (hk.1.2.1.2.1 q hq' b hb')
  · intro b _ hm q _ hq
    have hq' : S.flat.Usable q := (hpl.moves_none (c := c) (dst := dst) hw hsu).1.1 ((usable_mem_congr (t := (transferEffC S c src dst).flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).1 hq)
    unfold AnchorMoves at hm
    cases hz : (S.view c).A[b]? with
    | none => rw [hz] at hm; exact hm.elim
    | some z =>
      rw [hz] at hm
      have hb' : (transferEff (S.view c) src dst).A[b]? = some (if heldIn S.P src z.holder then { z with holder := mvTo S.P src dst z.holder } else z) := by
        show (S.A.map _)[b]? = _; rw [List.getElem?_map, show S.A[b]? = some z from hz]; rfl
      rw [hb']
      intro za _
      exfalso
      have za : z.active = true := by split at za <;> exact za
      have hm : HolderMoves (S.view c) src z.holder := hm
      cases hh : z.holder with
      | frame g => rw [hh] at hm; exact hm
      | place p =>
        rw [hh] at hm
        rcases hm with hm | hm
        · exact hpl.holds b z hz za p hh hm
        · have := hw.holders b z hz za; rw [hh] at this; exact hpl.not_owned this hm
  · intro j _ hj hself
    cases hz : (S.view c).A[j]? with
    | none => rw [hz] at hj; exact hj
    | some z =>
      rw [hz] at hj
      unfold SelfLock at hself
      have hj' : (transferEff (S.view c) src dst).A[j]? = some (if heldIn S.P src z.holder then { z with holder := mvTo S.P src dst z.holder } else z) := by
        show (S.A.map _)[j]? = _; rw [List.getElem?_map, show S.A[j]? = some z from hz]; rfl
      rw [hj'] at hself
      have za : z.active = true := by have := hself.1; split at this <;> exact this
      exact hactive hz za hj
  · exact (usable_mem_congr (t := (transferEffC S c src dst).flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).2 ((hpl.moves_none hw hsu).1.2 hdu)

/-- **The O4 of a direct move is legal** (S1 §63.1–§63.9; B4.5.2), for a plain source that an exclusive right covers and a root place of the current
frame, of the same ordered shape, whose leaves are not `Init`. Each condition is derived: nothing is assumed of the O4. -/
theorem move_legal {k : K} (hk : KInvCA S) {c f a a' src dst : Nat} (htop : (S.view c).top = f) (hf : f ∈ S.frames)
    (hsrc : ∀ l ∈ region S src, Sole S a f l) (hsu : S.flat.Usable src) (hdst : Local S f a' dst)
    (hshape : SameShape S.P src dst) (hinit : ∀ l ∈ region S src, S.I l = .init) (hblank : ∀ l ∈ region S dst, S.I l ≠ .init)
    (hpin : ∀ l ∈ region S src, ¬ k.Pinned l ∧ S.flat.pin l = false) (hpl : Plain S src) : TransferPreC k S c src dst := by
  have hlive : S.Live c := Decidable.byContradiction fun hn => by
    rw [SC.view_top_dead hn] at htop; exact SC.noFrame_not_mem (htop ▸ hf)
  obtain ⟨l₀, hl₀⟩ : ∃ l, l ∈ region S src := footprint_ne (parents_before hk.1.1.2) _ src (Nat.le_refl _) hsu.lt
  obtain ⟨⟨y, hy, ya, ym, yh, -⟩, -⟩ := hsrc l₀ hl₀
  refine plain_transfer hk hlive ⟨List.mem_range.2 (lt_of_getElem? hy), .base hy ya (by rw [ym]; decide) (by rw [yh, htop]), fun l hl => ?_⟩ hsu
    (hdst.right hk htop).2.2 (hdst.usable hf) hshape hinit hblank hpin hpl
  rw [show effective (S.view c) a l = _ from (sole_guards hk (hsrc l hl)).2.1]; decide

end

/-! ## What a step leaves alone -/

/-- The places on which the request acts by the rights that it exercises (S1 §63–§71, §74; S2 C5). The operations of a mutex are left out, as in `ActsOn`. -/
def Demand.targets : Demand Θ → List Nat
  | .write _ p _ | .store _ p _ _ | .rmw _ p _ _ _ | .cas _ p _ _ _ _ _ | .endV p | .pin _ p | .install _ _ p | .depend _ p _ | .free p _ => [p]
  | .alloc _ ow _ => [ow]
  | .transfer _ src _ dst => [src, dst]
  | .launch _ _ vs => vs.map (·.2.1)
  | _ => []

/-- A leaf of an existing place is a leaf of a source of a creation only as a leaf of this source before it (S1 §40; S2 C5). -/
theorem placing_region {S : SC} {ls : LocalShape} {p l : Nat} (hlt : l < S.P.length) (hlf : isLeaf S.P l) (h : l ∈ region (Placing S ls) p) : l ∈ region S p := by
  refine mem_footprint.2 ⟨hlt, hlf, hlt, ?_⟩
  have hp := (mem_footprint.1 h).2.2.2
  rwa [chain_congr (org' := parentOf S.P) fun j hj => by
    show ((enterP S.flat ls)[j]?).bind (·.parent) = _
    rw [enterP_lt (s := S.flat) (Nat.lt_of_le_of_lt hj hlt)]; rfl] at hp

theorem targets_acts {S : SC} {d : Demand Θ} {x l : Nat} (h : ∀ p ∈ d.targets, ¬ overlap S.P p x) (hl : l ∈ region S x) : ¬ ActsOn S d l := by
  have one : ∀ {p}, p ∈ d.targets → l ∉ region S p := fun hp h' => h _ hp ⟨l, h', hl⟩
  cases d with
  | transfer => exact fun h' => h'.elim (one (.head _)) (one (.tail _ (.head _)))
  | write | store | rmw | cas | endV | pin | install => exact one (.head _)
  | launch ps s vs =>
    rintro ⟨v, hv, hl'⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hlt, hlf, -⟩ := mem_footprint.1 hl
    exact h w.2.1 (List.mem_map_of_mem hw) ⟨l, placing_region hlt hlf hl', hl⟩
  | _ => exact id

/-- A step of another frame acts on no place that shares a leaf with an exclusive right (S1 §43; B4.6.3). -/
theorem sole_apart {st : Shared} (hk : KInvCA st.S) {h f c x : Nat} (hs : ∀ l ∈ region st.S x, Sole st.S h f l) {d : Demand Θ} (hp : KPre c d st)
    (ht : (st.S.view c).top ≠ f) : ∀ p ∈ d.targets, ¬ overlap st.S.P p x := by
  have right : ∀ {p}, HasRight (st.S.view c) .modify p → ¬ overlap st.S.P p x := fun ⟨b, _, hb, hall⟩ ⟨l, hl, hl'⟩ =>
    ht ((hs l hl').exercised hk hb (allows_present (hall l hl))).2
  intro p hpt ⟨l, hl, hl'⟩
  have acts := sole_untouched rfl hk (hs l hl') hp ht
  cases d <;> simp only [Demand.targets, List.mem_cons, List.not_mem_nil, or_false] at hpt
  case depend => subst hpt; exact right hp.right ⟨l, hl, hl'⟩
  case alloc => subst hpt; exact right hp.ownerRight ⟨l, hl, hl'⟩
  case free => subst hpt; exact right hp.right ⟨l, hl, hl'⟩
  case transfer => exact acts (hpt.imp (fun e => by rw [← e]; exact hl) fun e => by rw [← e]; exact hl)
  case launch ps s vs =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hpt
    refine acts ⟨_, List.mem_map_of_mem hv, ?_⟩
    have hlt : v.2.1 < st.S.P.length := Nat.lt_of_not_le fun hge => by
      have := (mem_footprint.1 hl).2.2.2.elim (fun e => Nat.le_of_eq e.symm) fun h => Nat.le_of_lt (chain_lt h)
      exact absurd (mem_footprint.1 hl).1 (Nat.not_lt.2 (Nat.le_trans hge this))
    exact (enter_footprint_old (s := st.S.view c) (LaunchPre.shaped hp) hlt l).2 hl
  all_goals subst hpt; exact acts hl

/-- **A step that acts on no place overlapping a plain value keeps it plain** (S1 §60–§75): it puts there no authority, no storage and no anchor. -/
theorem plain_step {c x : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st')
    (hx : x < st.S.P.length) (h : Plain st.S x) (hap : ∀ p ∈ d.targets, ¬ overlap st.S.P p x) : Plain st'.S x := by
  have he := succ_extends hs
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hw : WF3 st.S.flat := hk.1.1.2
  -- a place with a part of `x` below it, that is acted on, would overlap `x`
  have over : ∀ {q p}, partOf st.S.P q x → partOf st.S.P q p → p ∈ d.targets → False := fun {q p} h₁ h₂ hp => by
    obtain ⟨l, hl⟩ := footprint_ne (parents_before hw) _ q (Nat.le_refl _) h₁.1
    obtain ⟨hll, hlf, hlq⟩ := mem_footprint.1 hl
    have tr : ∀ {r}, partOf st.S.P q r → partOf st.S.P l r := fun {r} hr => ⟨hll, by
      rcases hlq.2 with rfl | hm
      · exact hr.2
      · rcases hr.2 with rfl | hm'
        · exact .inr hm
        · exact .inr (chain_trans (parents_before hw) _ l (Nat.lt_succ_self l) q hm r hm')⟩
    exact hap p hp ⟨l, mem_footprint.2 ⟨hll, hlf, tr h₂⟩, mem_footprint.2 ⟨hll, hlf, tr h₁⟩⟩
  have old : ∀ {q}, partOf st'.S.P q x → partOf st.S.P q x := fun {q} h' =>
    (he.partOf (he.old hx _ q (Nat.lt_succ_self q) h')).1 h'
  have self : ∀ {q}, partOf st.S.P q x → partOf st.S.P q q := fun h => ⟨h.1, .inl rfl⟩
  have intoDst : ∀ {s d r : Nat}, d < st.S.P.length → partOf st.S.P ((corr st.S.P s d r).getD d) d := fun {s d r} hd => by
    cases hc : corr st.S.P s d r with
    | none => exact ⟨hd, .inl rfl⟩
    | some r' => exact corr_partOf (s := st.S.flat) hw hd _ _ _ (Nat.lt_succ_self _) hc
  constructor
  · -- no authority comes to be held there
    intro j y hy ya q hh hq
    have hq := old hq
    have same : st'.S.A = st.S.A → False := fun e => h.holds j y (e ▸ hy) ya q hh hq
    have entered : ∀ {ps : List Nat} {ls : LocalShape}, EnterPreC st.S c ps ls → st'.S = enterEffC st.S c ps ls → False := fun {ps ls} hpre e => by
      have hy : (enterEff (st.S.view c) ps ls).A[j]? = some y := by rw [e] at hy; exact hy
      rcases enter_get (s := st.S.view c) hy with ⟨-, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
      · split at hh
        · cases hh
        · rename_i hn; simp only [hn, ite_false] at ya; exact h.holds j y₀ hy₀ ya q hh hq
      · cases hh
    have appended : ∀ l : List Authority, st'.S.A = st.S.A ++ l → (∀ z ∈ l, z.holder = .place q → False) → False := fun l e hl => by
      rw [e] at hy
      rcases Nat.lt_or_ge j st.S.A.length with hj | hj
      · rw [List.getElem?_append_left hj] at hy; exact h.holds j y hy ya q hh hq
      · rw [List.getElem?_append_right hj] at hy; exact hl y (List.mem_of_getElem? hy) hh
    cases d with
    | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl)
    | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
    | derive | bootDerive => exact appended [_] (by rw [hS]; rfl) fun z hz e => by rw [List.mem_singleton.1 hz] at e; cases e
    | split => exact appended _ (by rw [hS]; rfl) fun z hz e => by obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; cases e
    | alloc pr ow s =>
      rw [hS] at hy
      rcases Alloc.allocA_get hpre hy with ⟨-, hy₀⟩ | ⟨-, rfl⟩
      · exact h.holds j y hy₀ ya q hh hq
      · cases hh; exact over hq (self hq) (.head _)
    | release b =>
      obtain ⟨z, hz, -⟩ := hpre.active
      have hy : (releaseEff (st.S.view c) b).A[j]? = some y := by rw [hS] at hy; exact hy
      rw [releaseEff_eq hz] at hy
      by_cases hj : b = j
      · subst hj
        rw [show ({ st.S.view c with A := _, D := _ } : S3).A = (st.S.view c).A.set b { z with active := false } from rfl, List.getElem?_set_self (lt_of_getElem? hz)] at hy
        cases hy; cases ya
      · exact h.holds j y ((List.getElem?_set_ne hj).symm.trans hy) ya q hh hq
    | install b b' p =>
      have hd := hpre.derivedHeld
      unfold OptP at hd
      split at hd
      · rename_i z hz
        have hy : (storeEff (st.S.view c) b p).A[j]? = some y := by rw [hS] at hy; exact hy
        unfold storeEff at hy; rw [hz] at hy
        have hy : ((st.S.view c).A.set b { z with holder := .place p })[j]? = some y := hy
        by_cases hj : b = j
        · subst hj
          rw [List.getElem?_set_self (lt_of_getElem? hz)] at hy; cases hy
          cases hh; exact over hq (self hq) (.head _)
        · rw [List.getElem?_set_ne hj] at hy; exact h.holds j y hy ya q hh hq
      · exact hd.elim
    | transfer a s' a' d' =>
      have hy : (st.S.A.map fun y => if heldIn st.S.P s' y.holder then { y with holder := mvTo st.S.P s' d' y.holder } else y)[j]? = some y := by rw [hS] at hy; exact hy
      rw [List.getElem?_map] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      split at hh
      · rename_i hhs
        cases hzh : z.holder with
        | frame g => rw [hzh] at hhs; exact hhs
        | place r =>
          have hh : mvTo st.S.P s' d' z.holder = .place q := hh
          rw [hzh] at hh; cases hh
          exact over hq (intoDst hpre.dstUsable.lt) (.tail _ (.head _))
      · rename_i hn; simp only [hn, ite_false] at ya; exact h.holds j z hz ya q hh hq
    | endV p =>
      rw [hS] at hy
      exact h.holds j y (EndFree.endUse_active (s := st.S.view c) (p := p) hy ya).1 ya q hh hq
    | free p b =>
      rw [hS] at hy
      exact h.holds j y (EndFree.free_active (s := st.S.view c) hy ya).1 ya q hh hq
    | bootEnter ps ls => exact entered hpre hS
    | enter ps s => exact entered hpre hS
    | launch ps s vs =>
      rw [hS] at hy
      rcases (launch_beyond_all hk hpre).1 j y q hy hh with ⟨z, hz, hz'⟩ | h'
      · rcases launch_auth hy with ⟨z', hz₁, k, -⟩ | ⟨h₁, -⟩
        · cases Option.some.inj (hz.symm.trans hz₁)
          exact h.holds j z hz (k.active.symm.trans ya) q hz' hq
        · exact absurd (lt_of_getElem? hz) (Nat.not_lt.2 h₁)
      · exact absurd hq.1 (Nat.not_lt.2 h')
    | mutex op =>
      cases op with
      | create | recover => exact same (by rw [hS]; rfl)
      | acquire m s =>
        cases hg : guardOf Θ.L st.S m.2 with
        | none => exact same (by rw [hS]; simp only [effS, hg])
        | some g => exact appended [_] (by rw [hS]; simp only [effS, hg]; rfl) fun z hz e => by rw [List.mem_singleton.1 hz] at e; cases e
      | unlock m g =>
        have hy : (releaseEff (st.S.view c) g.1).A[j]? = some y := by rw [hS] at hy; exact hy
        cases hz : (st.S.view c).A[g.1]? with
        | none => unfold releaseEff at hy; rw [hz] at hy; exact h.holds j y hy ya q hh hq
        | some z =>
          rw [releaseEff_eq hz] at hy
          by_cases hj : g.1 = j
          · subst hj
            rw [show ({ st.S.view c with A := _, D := _ } : S3).A = (st.S.view c).A.set g.1 { z with active := false } from rfl, List.getElem?_set_self (lt_of_getElem? hz)] at hy
            cases hy; cases ya
          · exact h.holds j y ((List.getElem?_set_ne hj).symm.trans hy) ya q hh hq
    | bootExit | exit | finish =>
      rw [hS] at hy
      obtain ⟨z, hz, rfl⟩ := exit_get (s := st.S.view c) hy
      exact h.holds j z hz (exitG_active' hz ya) q ((exitG_same _ _ _ _).2.2.symm.trans hh) hq
  · -- no storage comes to be owned there
    intro q hu pl r hp ho hr
    have hr := old hr
    have keep : q < st.S.P.length → st'.S.P[q]? = st.S.P[q]? → False := fun hq e =>
      h.owns q ((succ_usable hk hs hq).1 hu).1 pl r (e ▸ hp) ho hr
    have same : st'.S.P = st.S.P → False := fun e => keep (by have := lt_of_getElem? hp; rwa [e] at this) (by rw [e])
    have entered : ∀ {ps : List Nat} {ls : LocalShape}, st'.S = enterEffC st.S c ps ls → False := fun {ps ls} e => by
      have hp : (enterP (st.S.view c) ls)[q]? = some pl := by rw [e] at hp; exact hp
      rcases enterP_get (s := st.S.view c) hp with ⟨hq, -⟩ | ⟨-, i, -, -, rfl⟩
      · exact keep hq (by rw [e]; exact enterP_lt (s := st.S.view c) hq)
      · cases ho
    cases d with
    | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
    | release => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
    | install => exact same (by rw [hS]; show (storeEff _ _ _).P = _; unfold storeEff; split <;> rfl)
    | transfer a s' a' d' =>
      have hlt : q < st.S.P.length := by
        have := lt_of_getElem? hp; rw [hS] at this
        rwa [show (effS st.S c (.transfer a s' a' d' : Demand Θ) o).P.length = st.S.P.length from transfer_len (st.S.view c) s' d'] at this
      obtain ⟨pl₀, hp₀⟩ : ∃ pl, st.S.P[q]? = some pl := ⟨_, List.getElem?_eq_getElem hlt⟩
      by_cases hh : heldIn st.S.P s' pl₀.owner
      · have hp' := moved_place (S := st.S) (c := c) (src := s') (dst := d') hp₀
        rw [ite_eq_left hh, show (transferEffC st.S c s' d').P[q]? = some pl by rw [hS] at hp; exact hp] at hp'
        cases hp'
        cases how : pl₀.owner with
        | frame g => rw [how] at hh; exact hh
        | place r₀ =>
          have ho : mvTo st.S.P s' d' pl₀.owner = .place r := ho
          rw [how] at ho; cases ho
          exact over hr (intoDst hpre.dstUsable.lt) (.tail _ (.head _))
      · exact keep hlt (by rw [hS]; exact (moved_place (c := c) (dst := d') hp₀).trans (by rw [ite_eq_right hh, hp₀]))
    | alloc pr ow s =>
      rcases Nat.lt_or_ge q st.S.P.length with hq | hq
      · exact keep hq (by rw [hS]; exact Alloc.allocP_lt (s := st.S.view c) hq)
      · obtain ⟨i, rfl⟩ : ∃ i, q = st.S.P.length + i := ⟨q - st.S.P.length, by omega⟩
        have hlt := lt_of_getElem? hp
        rw [hS] at hp hlt
        have hi : i < (s.at st.S.P.length).length := by
          have : (effS st.S c (.alloc pr ow s : Demand Θ) o).P.length = st.S.P.length + (s.at st.S.P.length).length := Alloc.allocP_len ..
          rw [this] at hlt; omega
        rw [show (effS st.S c (.alloc pr ow s : Demand Θ) o).P[st.S.P.length + i]? = _ from Alloc.allocP_new (s := st.S.view c) hi] at hp
        cases hp; cases ho; exact over hr (self hr) (.head _)
    | bootEnter ps ls => exact entered hS
    | enter ps s => exact entered hS
    | launch ps s vs =>
      rw [hS] at hp
      rcases (launch_beyond_all hk hpre).2.1 q pl r hp ho with ⟨pl₀, hp₀, ho₀⟩ | h'
      · have hq := lt_of_getElem? hp₀
        exact h.owns q ((succ_usable hk hs hq).1 hu).1 pl₀ r hp₀ ho₀ hr
      · exact absurd hr.1 (Nat.not_lt.2 h')
    | mutex op =>
      cases op with
      | acquire => exact same (by rw [hS]; simp only [effS]; split <;> rfl)
      | unlock m g => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
      | _ => exact same (by rw [hS]; rfl)
    | _ => exact same (by rw [hS]; rfl)
  · -- no anchor is attached there
    intro r hr
    have hr := old hr
    have hd := h.deps r hr
    have same : st'.S.D r = st.S.D r → st'.S.D r = [] := fun e => e.trans hd
    have entered : ∀ {ps : List Nat} {ls : LocalShape}, st'.S = enterEffC st.S c ps ls → st'.S.D r = [] := fun e => by
      rw [e]; show (if st.S.P.length ≤ r then [] else st.S.D r) = []; rw [hd]; split <;> rfl
    cases d with
    | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
    | release b =>
      rw [hS]; show (releaseEff (st.S.view c) b).D r = []
      unfold releaseEff; split
      · show (if _ then (st.S.D r).filter _ else st.S.D r) = []; rw [hd]; split <;> rfl
      · exact hd
    | install b b' p =>
      rw [hS]; show (storeEff (st.S.view c) b p).D r = []
      unfold storeEff; split
      · show (if r = p then st.S.D p ++ [b] else st.S.D r) = []
        rw [ite_eq_right fun e : r = p => over hr (by rw [← e]; exact self hr) (.head _), hd]
      · exact hd
    | depend a p b =>
      rw [hS]; show (if r = p then st.S.D p ++ [b] else st.S.D r) = []
      rw [ite_eq_right fun e : r = p => over hr (by rw [← e]; exact self hr) (.head _), hd]
    | transfer a s' a' d' =>
      rw [hS]; show (if partOf st.S.P r s' then [] else st.S.D r ++ movedTo (st.S.view c) s' d' r) = []
      split
      · rfl
      · rw [hd, List.nil_append]
        refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
        obtain ⟨r₀, hr₀, -⟩ := List.mem_flatMap.1 hb
        have hc := (of_decide_eq_true (List.mem_filter.1 hr₀).2).2
        have := intoDst (s := s') (r := r₀) hpre.dstUsable.lt
        rw [show corr st.S.P s' d' r₀ = some r from hc] at this
        exact over hr this (.tail _ (.head _))
    | endV p => rw [hS]; show (if _ then [] else st.S.D r) = []; rw [hd]; split <;> rfl
    | alloc => rw [hS]; show (if st.S.P.length ≤ r then [] else st.S.D r) = []; rw [hd]; split <;> rfl
    | bootEnter ps ls => exact entered hS
    | enter ps s => exact entered hS
    | bootExit | exit | finish => rw [hS]; show (st.S.D r).map _ = []; rw [hd]; rfl
    | launch ps s vs => rw [hS]; exact (launch_beyond_all hk hpre).2.2 r hr.1 hd
    | mutex op =>
      cases op with
      | acquire => exact same (by rw [hS]; simp only [effS]; split <;> rfl)
      | unlock m g =>
        rw [hS]; show (releaseEff (st.S.view c) g.1).D r = []
        unfold releaseEff; split
        · show (if _ then (st.S.D r).filter _ else st.S.D r) = []; rw [hd]; split <;> rfl
        · exact hd
      | _ => exact same (by rw [hS]; rfl)
    | _ => exact same (by rw [hS]; rfl)

end Ern.ControlFlow
