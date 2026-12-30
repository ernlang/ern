import Ern.ControlFlow.Installation
import Ern.ControlFlow.Destination
import Ern.ControlFlow.Exercise

/-!
# The O8 of an authority to a leaf that the frame prepares (B6.3.2–3; S1 §65)

The conditions are read in the state before the request: the leaf holds nothing and owns nothing, the frame has another right on it, the
authority does not cover it, and every live frame is an ancestor of the frame. Each clause of S1 §65 is derived from them, those on the
state after the effect included.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The place `q` holds no active authority, of any origin, and owns no usable storage (S1 §65.2–3): the state of its content says nothing of either. -/
structure Vacant (S : SC) (q : Nat) : Prop where
  holds : ∀ (j : Nat) (y : Authority), S.A[j]? = some y → y.active = true → y.holder ≠ .place q
  owns : ∀ r, S.flat.Usable r → ∀ pl, S.P[r]? = some pl → pl.owner ≠ .place q

/-- Every live frame is `f` or one of its ancestors (S2 C3): `f` is the current frame of the only live context. -/
def Topmost (S : SC) (f : Nat) : Prop := ∀ g ∈ S.frames, S.ancestorC g f

section
variable {Θ : Contracts} {S : SC} {st st' : Shared} {c f : Nat}

theorem leaf_not_above {P : List Place} {q : Nat} (hq : isLeaf P q) : ∀ {n r : Nat}, r < n → r < P.length → q ∉ chain (parentOf P) r
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, r, h, hr => fun hm => by
    obtain ⟨o, ho, hlt, e | hm⟩ := mem_chain hm
    · exact hq r hr (e ▸ ho)
    · exact leaf_not_above hq (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ h)) (Nat.lt_trans hlt hr) hm

/-- No usable storage is owned by a vacant leaf, directly or transitively. -/
theorem Vacant.not_owned {q : Nat} (h : Vacant S q) (hq : isLeaf S.P q) {r : Nat} (hu : S.flat.Usable r) : ¬ OwnedIn S.P q r := by
  induction hu with
  | frame hp _ ho _ =>
    intro how
    cases how with
    | direct h₁ h₂ | step h₁ h₂ => rw [show S.flat.P = S.P from rfl] at hp; rw [hp] at h₁; cases h₁; rw [ho] at h₂; cases h₂
  | @place r o pl hp hd ho hu ih =>
    intro how
    cases how with
    | direct h₁ h₂ h₃ =>
      rw [show S.flat.P = S.P from rfl] at hp; rw [hp] at h₁; cases h₁; rw [ho] at h₂; cases h₂
      exact h.owns r (.place hp hd ho hu) pl hp (by rw [ho, h₃.2.resolve_right (leaf_not_above hq (Nat.lt_succ_self _) h₃.1)])
    | step h₁ h₂ h₃ => rw [show S.flat.P = S.P from rfl] at hp; rw [hp] at h₁; cases h₁; rw [ho] at h₂; cases h₂; exact ih h₃

/-- With one live context, its current frame is above every other (S2 C3, C24). -/
theorem topmost_alone {B : List Nat} (hk : KInvCA S) (hstk : S.stk c = f :: B) (ha : ∀ d, d ≠ c → S.stk d = []) : Topmost S f := by
  have h₀ : c = 0 := Classical.byContradiction fun hne => by
    have := hk.1.1.1.nonempty 0 (live_zero hk)
    exact this (ha 0 fun e => hne e.symm)
  subst h₀
  have hs : S.Sole := by
    refine ⟨?_, fun d hd => Classical.byContradiction fun hne => hk.1.1.1.nonempty d hd (ha d hne)⟩
    have := hk.1.1.1.initial
    cases h : S.C[0]? with
    | none => rw [h] at this; exact this.elim
    | some x =>
      rw [h] at this
      obtain ⟨stk, life, par⟩ := x
      obtain ⟨h₁, h₂⟩ : life = .live ∧ par = none := this
      subst h₁; subst h₂; exact ⟨stk, rfl⟩
  intro g hg
  rw [single_ancestorC hs (single_decreasing hs hk.1.1.1)]
  rw [single_frames hs] at hg
  unfold ancestor
  rw [hstk] at hg ⊢
  rw [List.dropWhile_cons_of_neg (by simp)]; exact hg

/-- The root of the chain of an active authority is active, and it has a live holder (S1 §44, §50, §51). -/
theorem anchor_active (hk : KInvCA S) {x : Nat} (hx : S.flat.Active x) : ∃ z g, S.A[S.flat.effAnchor x]? = some z ∧ z.active = true ∧ z.origin = none ∧ S.flat.hframe z.holder = some g ∧ g ∈ S.frames := by
  have hw : WF3 S.flat := hk.1.1.2
  obtain ⟨z, hz, za⟩ : S.flat.Active (S.flat.effAnchor x) := by
    rcases Frames.effAnchor_mem S.flat x with e | hm
    · rw [e]; exact hx
    · exact I2.ancs_active hk.1.2.1.1.2.1 hx _ hm
  have hzo : z.origin = none := by have := Frames.effAnchor_root hw x; simpa [S3.org, hz] using this
  have hl := hw.holders _ z hz za
  cases hh : z.holder with
  | frame g => rw [hh] at hl; exact ⟨z, g, hz, za, hzo, by rw [hh]; rfl, hl⟩
  | place q => rw [hh] at hl; obtain ⟨g, h₁, h₂⟩ := S3.Usable.frameOf hl; exact ⟨z, g, hz, za, hzo, by rw [hh]; exact pframe_iff.2 h₁, h₂⟩

/-- **The anchor of an active authority is ordered with the places of the current frame** (S1 §44; S2 C3) when every live frame is one of its ancestors. -/
theorem Topmost.anchor (hk : KInvCA S) (ht : Topmost S f) {x : Nat} (hx : S.flat.Active x) : EffAnchorOKC S x (some f) := by
  obtain ⟨z, g, hz, -, -, hg, hm⟩ := anchor_active hk hx
  unfold EffAnchorOKC
  rw [hz]; simp only [OptP]; rw [hg]; exact ht g hm

/-- The current frame of the context `c` can store `x` at `q` (S1 §65.1–5; B6.3.2): it holds `x`, which is active and derived and does not cover `q`; `q` is a vacant leaf of a storage of this frame; and a route that does not go through `x` gives it the effective mode `Modify` on `q`. Nothing is said of the state after
the request. The other leaves of the same storage can be covered by `x` (B6.5.3). -/
structure Stowable (S : SC) (c x q : Nat) : Prop where
  held : ∃ y, S.A[x]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame (S.view c).top ∧ q ∉ y.footprint
  leaf : isLeaf S.P q ∧ S.flat.pframe q = some (S.view c).top
  vacant : Vacant S q
  right : ∃ b l, RouteTo (S.view c) .modify b l ∧ x ∉ b :: l ∧ effective S.flat b q = some .modify

/-- What an authority covers is a usable leaf (S1 §49.4, §54). -/
theorem covered_usable (hk : KInvCA S) {b q : Nat} {y : Authority} (hy : S.A[b]? = some y) (ya : y.active = true) (hq : q ∈ y.footprint) : q < S.P.length ∧ isLeaf S.P q ∧ S.flat.Usable q := by
  obtain ⟨h₁, h₂⟩ := hk.1.1.2.footprints _ _ hy q hq
  exact ⟨h₁, h₂, Classical.byContradiction fun hn => hk.1.2.1.2.2 b y hy ya q hn q (mem_footprint.2 ⟨h₁, h₂, h₁, .inl rfl⟩) hq⟩

theorem Stowable.lt {x q : Nat} (h : Stowable S c x q) (hk : KInvCA S) : q < S.P.length ∧ S.flat.Usable q := by
  obtain ⟨b, l, hr, -, he⟩ := h.right
  obtain ⟨y, hy, ya, -⟩ := route_links hr b (.head _)
  have hq : q ∈ y.footprint := Decidable.byContradiction fun hn => by
    unfold effective at he; rw [show S.flat.A[b]? = some y from hy] at he; simp [hn] at he
  exact ⟨(covered_usable hk hy ya hq).1, (covered_usable hk hy ya hq).2.2⟩

/-- A route goes through the O8 of an authority that is not one of its links (S1 §43, §65): its holders are where they were, and the effective modes do not depend on the holder of the stored authority. -/
theorem route_stored {s : S3} {x q : Nat} {y : Authority} (hy : s.A[x]? = some y) {m : Mode} : ∀ {l : List Nat} {b : Nat}, RouteTo s m b l → x ∉ b :: l → RouteTo (storeEff s x q) m b l := by
  have htop : (storeEff s x q).top = s.top := by rw [PreservationAux.storeEff_eq hy]; rfl
  have same : ∀ {b : Nat} {z : Authority}, x ≠ b → s.A[b]? = some z → (storeEff s x q).A[b]? = some z := fun hne hz => by rw [PreservationAux.store_get hy, ite_eq_right hne]; exact hz
  intro l
  induction l with
  | nil => rintro b ⟨z, h₁, h₂, h₃, h₄⟩ hn; exact ⟨z, same (fun e => hn (e ▸ .head _)) h₁, h₂, h₃, by rw [htop]; exact h₄⟩
  | cons a l ih =>
    rintro b ⟨⟨z, p, h₁, h₂, h₃, h₄, h₅⟩, hl⟩ hn
    refine ⟨⟨z, p, same (fun e => hn (e ▸ .head _)) h₁, h₂, h₃, h₄, fun k hk => ?_⟩, ih hl fun hm => hn (.tail _ hm)⟩
    rw [(PreservationAux.store_skel (p := q) hy).effective]
    rw [storeEff_P] at hk; exact h₅ k hk

/-- **An O8 to a vacant leaf that the frame prepares is legal** (S1 §65.1–5; B6.3.2–3), contract included. The clauses on the state after the effect are derived: the other authority keeps its holder and its mode, so that the leaf stays under an
exercised `Modify`; and the anchor of the stored authority, whose chain is unchanged and which is ordered with the frame, is ordered with the leaf. The conditions of the representation are those of the leaf (B1.4.2–5). No success is assumed. -/
theorem Stowable.legal_at (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) {x a q : Nat} (hanc : EffAnchorOKC st.S x (some (st.S.view c).top)) (h : Stowable st.S c x q)
    (hp : Θ.ks.SharedDiscipline q ≠ some .synchronized) (hv : Ordinary Θ q → Θ.Valid q (Θ.repr x)) : Legal c (.install x a q : Demand Θ) st := by
  obtain ⟨hlt, hu⟩ := h.lt hk
  obtain ⟨⟨y, hy, ya, yo, yh, yn⟩, ⟨hlf, hpf⟩, hvac, b, r, hroute, hbx, he⟩ := h
  have hlive : st.S.Live c := Decidable.byContradiction fun hn => by
    have := hk.1.1.2.holders _ y hy ya
    rw [yh, SC.view_top_dead hn] at this; exact SC.noFrame_not_mem this
  obtain ⟨z, hz, -⟩ := route_links hroute b (.head _)
  have hex := exercise_route.2 ⟨r, hroute⟩
  have hex' := exercise_route.2 ⟨r, route_stored (q := q) hy hroute hbx⟩
  have hself : ∀ {r}, partOf st.S.P r q → r = q := fun {r} h => h.2.resolve_right fun hm => leaf_not_above hlf (Nat.lt_succ_self _) h.1 hm
  have hreg : ∀ {l}, l ∈ footprint st.S.P q ↔ l = q := fun {l} => ⟨fun h => hself (mem_footprint.1 h).2.2, fun e => by subst e; exact mem_footprint.2 ⟨hlt, hlf, hlt, .inl rfl⟩⟩
  have hsk : SameSkel (st.S.view c) (storeEff (st.S.view c) x q) := PreservationAux.store_skel (t := st.S.view c) hy
  have hroot : ∀ (i : Nat) (z : Authority), z.origin = none → ((storeEff (st.S.view c) x q).A[i]? = some z ↔ st.S.A[i]? = some z) := fun i z => PreservationAux.store_root (t := st.S.view c) hy yo i z
  have hP : (storeEff (st.S.view c) x q).P = st.S.P := storeEff_P _ _ _
  have hpre : StorePreC st.S c x q := by
    refine ⟨?_, (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive).2 hu, hlf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (st.S.view c).A[x]? = some y from hy]; exact ⟨ya, yo, yh⟩
    · exact ⟨b, List.mem_range.2 (lt_of_getElem? hz), hex, fun l hl => by rw [hreg.1 hl, show effective (st.S.view c) b q = _ from he]; decide⟩
    · intro j _
      cases hj : (st.S.view c).A[j]? with
      | none => trivial
      | some w => exact fun wa => hvac.holds j w hj wa
    · intro l hl
      have hl : l ∈ y.footprint := by simpa only [S3.afp, show (st.S.view c).A[x]? = some y from hy] using hl
      refine ⟨fun h => yn (hreg.1 h ▸ hl), fun r _ hr hlr => ?_⟩
      have hur : st.S.flat.Usable r := Classical.byContradiction fun hn => hk.1.2.1.2.2 x y hy ya r hn l hlr hl
      exact hvac.not_owned hlf hur hr
    · rw [show (st.S.view c).pframe q = some (st.S.view c).top from (S3.pframe_congr (s := st.S.flat) (s' := st.S.view c) rfl q).trans hpf]; exact hanc
    · refine ⟨b, List.mem_range.2 ?_, hex', fun l hl => ?_⟩
      · rw [hsk.1]; exact lt_of_getElem? hz
      · rw [hP] at hl; rw [hreg.1 hl, hsk.effective, show effective (st.S.view c) b q = _ from he]; decide
    · intro r hr j w hj wa hw
      have hr : st.S.flat.Usable r := (PreservationAux.set_usable_iff (s := st.S) hP (by rw [PreservationAux.storeEff_eq (t := st.S.view c) hy]; rfl)).1 hr
      have hpr : (storeEffC st.S c x q).flat.pframe r = st.S.flat.pframe r := S3.pframe_congr hP r
      rw [hpr]
      refine PreservationAux.effAnchorOKC_skel hk.1.1.2 hsk hP hroot ?_
      have hj : (storeEff (st.S.view c) x q).A[j]? = some w := hj
      rw [PreservationAux.store_get (t := st.S.view c) hy] at hj
      split at hj
      · rename_i e
        cases hj; cases hw; subst e
        rw [hpf]; exact hanc
      · exact hk.1.2.2.1 r hr j w hj wa hw
  exact ⟨hpre, encap_of_no_entry hL hpre, fun l hl hs => absurd hs (hreg.1 hl ▸ hp), hv⟩

/-- The same where every live frame is an ancestor of the current one: the anchor of an active authority is then ordered with it. -/
theorem Stowable.legal (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (ht : Topmost st.S (st.S.view c).top) {x a q : Nat} (h : Stowable st.S c x q)
    (hp : Θ.ks.SharedDiscipline q ≠ some .synchronized) (hv : Ordinary Θ q → Θ.Valid q (Θ.repr x)) : Legal c (.install x a q : Demand Θ) st :=
  have ⟨_, hy, ya, _⟩ := h.held
  Stowable.legal_at hk hL (ht.anchor hk ⟨_, hy, ya⟩) h hp hv

/-- **A vacant leaf stays vacant** (S1 §60–§65) through an O3, an O1, an O10, the O4 of a value that moves alone and the O8 of another leaf. -/
theorem vacant_step {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st') {q : Nat} (h : Vacant st.S q)
    (hd : match d with
      | .release _ | .derive _ _ _ | .write _ _ _ => True
      | .transfer _ src _ _ => Plain st.S src ∧ st.S.flat.Usable src
      | .install _ _ p => p ≠ q
      | _ => False) : Vacant st'.S q := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  -- the places are as before
  have places : ∀ {S' : SC}, S'.P = st.S.P → S'.dead = st.S.dead → S'.frames = st.S.frames → (∀ r, S'.flat.Usable r → ∀ pl, S'.P[r]? = some pl → pl.owner ≠ .place q) := fun {S'} hP hD hF r hr pl hp =>
    h.owns r ((S3.Usable.congr (s := st.S.flat) (s' := S'.flat) hP hF hD).1 hr) pl (hP ▸ hp)
  cases d with
  | release b =>
    obtain ⟨z, hz, -⟩ := hpre.active
    have hS : st'.S = st.S.set (releaseEff (st.S.view c) b) := hS
    rw [releaseEff_eq hz] at hS
    refine ⟨fun j y hy ya => ?_, by rw [hS]; exact places rfl rfl rfl⟩
    rw [hS] at hy
    have hy : ((st.S.view c).A.set b { z with active := false })[j]? = some y := hy
    by_cases hb : b = j
    · subst hb; rw [List.getElem?_set_self (lt_of_getElem? hz)] at hy; cases hy; cases ya
    · rw [List.getElem?_set_ne hb] at hy; exact h.holds j y hy ya
  | derive b p m =>
    refine ⟨fun j y hy ya => ?_, by rw [hS]; exact places rfl rfl rfl⟩
    rw [hS] at hy
    have hy : (st.S.A ++ [_])[j]? = some y := hy
    by_cases hj : j < st.S.A.length
    · rw [List.getElem?_append_left hj] at hy; exact h.holds j y hy ya
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hy
      have := List.mem_of_getElem? hy
      rw [List.mem_singleton.1 this]; nofun
  | write => exact ⟨fun j y hy ya => h.holds j y (by rw [hS] at hy; exact hy) ya, by rw [hS]; exact places rfl rfl rfl⟩
  | transfer b src b' dst =>
    obtain ⟨hpl, hu⟩ := hd
    have hS : st'.S = transferEffC st.S c src dst := hS
    refine ⟨fun j y hy ya => ?_, fun r hr pl hp => ?_⟩
    · rw [hS] at hy
      have hy : (st.S.A.map fun y => if heldIn st.S.P src y.holder then { y with holder := mvTo st.S.P src dst y.holder } else y)[j]? = some y := hy
      rw [List.getElem?_map] at hy
      cases hz : st.S.A[j]? with
      | none => rw [hz] at hy; cases hy
      | some z =>
        rw [hz, Option.map_some] at hy
        split at hy
        · rename_i hh
          cases hy
          cases ho : z.holder with
          | frame g => rw [ho] at hh; exact hh.elim
          | place r => rw [ho] at hh; exact absurd hh (hpl.holds j z hz ya r ho)
        · cases hy; exact h.holds j _ hz ya
    · rw [hS] at hr hp
      obtain ⟨h₁, h₂⟩ := hpl.moves_none hk.1.1.2 hu (c := c) (dst := dst) (q := r)
      exact h.owns r (h₁.1 hr) pl ((h₂ (h₁.1 hr)).symm.trans hp)
  | install b b' p =>
    have hz := hpre.derivedHeld
    unfold OptP at hz
    split at hz
    · rename_i z hz'
      have hS : st'.S = st.S.set (storeEff (st.S.view c) b p) := hS
      rw [PreservationAux.storeEff_eq (t := st.S.view c) hz'] at hS
      refine ⟨fun j y hy ya => ?_, by rw [hS]; exact places rfl rfl rfl⟩
      rw [hS] at hy
      have hy : ((st.S.view c).A.set b { z with holder := .place p })[j]? = some y := hy
      by_cases hb : b = j
      · subst hb; rw [List.getElem?_set_self (lt_of_getElem? hz')] at hy; cases hy; exact fun e => hd (Holder.place.inj e)
      · rw [List.getElem?_set_ne hb] at hy; exact h.holds j y hy ya
    · exact hz.elim
  | _ => exact hd.elim

end

end Ern.ControlFlow
