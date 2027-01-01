import Ern.ControlFlow.Promised
import Ern.ControlFlow.Abandonment

/-!
# The checks of a creation, from its criterion (B7.2.2–3; B7.3, R2; B7.33, R1-M; B7.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.2.3, B7.3, B7.4 and B7.33. The criterion of the committed suffix (`Warranted`) gives the legality of the creation; here it gives the checks of the discipline too.

* `plain_phase`: a value that moves alone still does after the transfer of another one, and so does its destination;
* `plain_untrailed`: no active derivative reaches the storage that follows a value that moves alone;
* `Consigned.lending`: the filter R1-M at the start of each transfer and on the published state, and R2, from conditions on the state before the creation. What remains is a matter of the public contract of the created context: its entry needs, and the promised ends;
* `concurrent_forbears`: in an accepted program, the other contexts respect the suffix.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {T : SC} {c src dst p : Nat}

/-- **The transfer of a value that moves alone makes no other value less alone** (S1 §63, effect), its destination included. -/
theorem plain_phase (hw : WF3 T.flat) (hv : Plain T src) (hu : T.flat.Usable src) (h : Plain T p) : Plain (transferEffC T c src dst) p := by
  have hpart : ∀ {r q}, partOf (transferEffC T c src dst).P r q ↔ partOf T.P r q := fun {r q} => transfer_partOf T.flat src dst r q
  refine ⟨fun j z hz za q hh hp => ?_, fun q hq pl r hpl ho hp => ?_, fun r hr => ?_⟩
  · have hz : (transferEff T.flat src dst).A[j]? = some z := hz
    rw [transfer_A_get] at hz
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
    split at hh
    · rename_i hin
      cases hh₀ : y.holder with
      | frame g => rw [hh₀] at hin; exact hin
      | place o => rw [hh₀] at hin; exact hv.holds j y hy (by split at za <;> exact za) o hh₀ hin
    · rename_i hin
      rw [ite_eq_right hin] at za
      exact h.holds j y hy za q hh (hpart.1 hp)
  · have hq₀ : T.flat.Usable q := transfer_usable_back (s := T.flat) hw hu hq
    have hpl : (transferEff T.flat src dst).P[q]? = some pl := hpl
    rw [transfer_P_get] at hpl
    obtain ⟨pl₀, hpl₀, rfl⟩ := Option.map_eq_some_iff.1 hpl
    split at ho
    · rename_i hin
      cases hh : pl₀.owner with
      | frame g => rw [hh] at hin; exact hin.elim
      | place o => rw [hh] at hin; exact hv.owns q hq₀ pl₀ o hpl₀ hh hin
    · exact h.owns q hq₀ pl₀ r hpl₀ ho (hpart.1 hp)
  · show (if partOf T.P r src then [] else T.D r ++ movedTo T.flat src dst r) = []
    split
    · rfl
    · rw [h.deps r (hpart.1 hr), List.nil_append]
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      obtain ⟨r₀, hr₀, -, hx⟩ := PreservationAux.mem_movedTo'.1 hx
      rw [show T.flat.D r₀ = [] from hv.deps r₀ hr₀] at hx; cases hx

/-- **No active derivative reaches the storage that follows a value that moves alone** (B7.33; S1 §63.4): it owns no usable storage, and holds no active authority. -/
theorem plain_untrailed (hk : TransferPreserveAux.KBase T) (h : Plain T p) {x : Nat} (hx : T.flat.Active x) : ¬ Trailed T p x := by
  rintro (⟨l, hl, ho⟩ | ⟨w, -, hr⟩)
  · refine h.not_owned ?_ ho
    obtain ⟨y, hy, ya⟩ := hx
    unfold S3.afp at hl
    rw [hy] at hl
    obtain ⟨hll, hlf⟩ := hk.2.1.footprints x y hy l hl
    exact Decidable.byContradiction fun hu => hk.2.2.2.2.2.1 x y hy ya l hu l (mem_footprint.2 ⟨hll, hlf, hll, .inl rfl⟩) hl
  · cases hz : T.A[w]? with
    | none => rw [hz] at hr; exact hr
    | some z =>
      rw [hz] at hr
      obtain ⟨za, -, q, -, hh, hq | hq⟩ := hr
      · exact h.holds w z hz za q hh hq
      · have := hk.2.1.holders w z hz za
        rw [hh] at this
        exact h.not_owned this hq

/-- An old place that is usable once the new frame has been made was usable before (S2 C4). -/
theorem created_back {S : SC} {ls : LocalShape} (hk : KInvCA S) (hc : S.stk c ≠ []) {q : Nat} (hu : (spawnCreate S c ls).flat.Usable q) : q < S.P.length → S.flat.Usable q := by
  have hold : ∀ {q}, q < S.P.length → (spawnCreate S c ls).P[q]? = S.P[q]? := fun hq => List.getElem?_append_left hq
  have hdead : ∀ {q}, q < S.P.length → (spawnCreate S c ls).dead q = S.dead q := fun hq => ite_eq_right (Nat.not_le.2 hq)
  induction hu with
  | @frame q n pl h₁ h₂ h₃ h₄ =>
    intro hq
    have h₁' := (hold hq).symm.trans h₁
    refine .frame h₁' ((hdead hq).symm.trans h₂) h₃ ((((PreservationAux.spawn_push (ps := []) (ls := ls) hk.1.1.1 hc).mem _).1 h₄).resolve_left fun e => ?_)
    exact absurd (e ▸ hk.1.1.2.owners.1 q pl n h₁' h₃) (Nat.lt_irrefl _)
  | place h₁ h₂ h₃ _ ih =>
    intro hq
    have h₁' := (hold hq).symm.trans h₁
    exact .place h₁' ((hdead hq).symm.trans h₂) h₃ (ih (hk.1.1.2.owners.2.1 _ _ _ h₁' h₃))

/-- The transfers of values that move alone, one after the other (B7.5, phase 2): each state has them, and what was alone, still alone. -/
theorem phases_plain {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) → (∀ v ∈ vs, Plain T v.1) → ∀ {p : Nat}, Plain T p →
    Plain (transfersEff c T vs) p ∧ ∀ x ∈ transferPoints c T vs, TransferPreserveAux.KBase x.1 ∧ Plain x.1 p
  | [], _, _, _, _, _, _, h => ⟨h, nofun⟩
  | v :: vs, T, ⟨hp, hrest⟩, hk, hown, hv, p, h => by
    have hu : T.flat.Usable v.1 := PreservationAux.view_usable_flat (SC.live_of_hasRight hp.srcRight) hp.srcUsable
    have next : ∀ {q}, Plain T q → Plain (transferEffC T c v.1 v.2) q := fun hq => plain_phase hk.2.1 (hv v (.head _)) hu hq
    obtain ⟨g₁, g₂⟩ := phases_plain (T := transferEffC T c v.1 v.2) hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (fun w hw => next (hv w (.tail _ hw))) (next h)
    refine ⟨g₁, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hk, h⟩
    · exact g₂ x hx

end

section
variable {X : Type} {W : Crew Θ X} {st : Shared} {c f : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {kept : List (Nat × Nat)} {got : List (Nat × Nat × Mode)}

/-- **The rule R2 on the state before the creation** (B7.3): no frame of the creator keeps a derivative on an old leaf of a source that the created context will reach. A separate witness is one of these derivatives, so it is kept for an `Unreached` source only. -/
def Unmasked (S : SC) (c : Nat) (ps : List Nat) (srcs : List Nat) : Prop := ∀ p ∈ srcs, ∀ l ∈ region S p, Projected S srcs ps [] l → ∀ x ∈ List.range S.A.length, x ∉ ps → Withheld S (S.stk c) x → l ∉ S.flat.afp x

instance (S : SC) (c : Nat) (ps srcs : List Nat) : Decidable (Unmasked S c ps srcs) := by
  unfold Unmasked
  refine @List.decidableBAll _ _ (fun p => @List.decidableBAll _ _ (fun l => @instDecidableForall _ _ _ (@List.decidableBAll _ _ (fun x => ?_) _)) _) _
  infer_instance

/-- **A creation whose values move alone satisfies the discipline** (B7.4; B7.33, R1-M; B7.3, R2): at the start of each transfer, no derivative of another context reaches what the value owns; on the published state, no frame of the creator keeps one; and no derivative that it keeps masks a route of the created context. The two last hypotheses are a matter of the public contract of the created context alone (B7.2.2–3). -/
theorem plain_lending (hk : KInvCA st.S) (hk' : KInvCA (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs))) (hpre : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs)) (hc : st.S.stk c ≠ []) (hval : ∀ v ∈ vs, st.S.flat.Usable v.2.1 ∧ Plain st.S v.2.1) (hm : Unmasked st.S c ps ((boards st.S vs).map (·.1)))
    (hneeds : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ n ∈ K.needs (K.Lam u) u.creator u.args u.before, Access.Allows (cap (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) st.L.reg st.S.C.length n.1) n.2)
    (hreturns : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ v ∈ u.args.args, v.1 ∈ K.returns → ∀ d ∈ v.2.desig?, ∀ q ∈ List.range st.S.P.length, (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).flat.Usable q → d.1 ∉ (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).D q) :
    W.Lending c ps s vs st := by
  obtain ⟨hb₁, hb₂⟩ := hpre.loaded.base hk
  obtain ⟨fin, htr⟩ := hpre.loaded.transfers
  have hx : Extends st.S.P (spawnCreate st.S c (s.at st.S.P.length)).P := launch_extends (c := c) (ps := []) (vs := []) hpre.loaded.locals
  -- the old values and the new places are alone in the new frame
  have auth : ∀ {j : Nat} {z : Authority}, (spawnCreate st.S c (s.at st.S.P.length)).A[j]? = some z → ∀ {q}, z.holder = .place q → st.S.A[j]? = some z := fun {j z} hz {q} hh => by
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · have hz : (mapI _ 0 st.S.A ++ _)[j]? = some z := hz
      rw [List.getElem?_append_left (by rw [length_mapI]; exact hj), getElem?_mapI] at hz
      obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hz
      rw [← e] at hh ⊢; simpa using hy
    · rcases launch_auth (ps := []) (vs := []) (show (launchEff st.S c [] (s.at st.S.P.length) []).A[j]? = some z from hz) with ⟨y, hy, -⟩ | ⟨-, hr⟩
      · exact absurd (lt_of_getElem? hy) (Nat.not_lt.2 hj)
      · rw [hr.holder] at hh; cases hh
  have place : ∀ {q : Nat} {pl : Place}, (spawnCreate st.S c (s.at st.S.P.length)).P[q]? = some pl → ∀ {r}, pl.owner = .place r → st.S.P[q]? = some pl := fun {q pl} hq {r} ho => by
    rcases Nat.lt_or_ge q st.S.P.length with hl | hl
    · exact (List.getElem?_append_left hl).symm.trans hq
    · have hq : (shapeP st.S.P (.frame st.S.nF) (s.at st.S.P.length).toShape)[q]? = some pl := hq
      unfold shapeP at hq
      rw [List.getElem?_append_right hl, List.getElem?_map] at hq
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exfalso
      have : shapeOwner (s.at st.S.P.length).toShape (.frame st.S.nF) i = .frame st.S.nF := by
        unfold shapeOwner LocalShape.toShape
        rw [List.getElem?_map]
        cases (s.at st.S.P.length)[i]? <;> rfl
      rw [show shapeOwner (s.at st.S.P.length).toShape (.frame st.S.nF) i = .place r from ho] at this
      cases this
  have low : ∀ {q r : Nat} {pl : Place}, st.S.P[q]? = some pl → pl.owner = .place r → r < st.S.P.length := fun hq ho => hk.1.1.2.owners.2.1 _ _ _ hq ho
  have back : ∀ {q}, (spawnCreate st.S c (s.at st.S.P.length)).flat.Usable q → q < st.S.P.length → st.S.flat.Usable q := fun hu hq => created_back hk hc hu hq
  have old : ∀ {p}, p < st.S.P.length → Plain st.S p → Plain (spawnCreate st.S c (s.at st.S.P.length)) p := fun {p} hp hpl => by
    refine ⟨fun j z hz za q hh hq => hpl.holds j z (auth hz hh) za q hh ((hx.partOf ?_).1 hq), fun q hq pl r hq' ho hr => ?_, fun r hr => ?_⟩
    · have := hk.1.1.2.holders j z (auth hz hh) za
      rw [hh] at this; exact this.lt
    · have h₀ := place hq' ho
      exact hpl.owns q (back hq (lt_of_getElem? h₀)) pl r h₀ ho ((hx.partOf (low h₀ ho)).1 hr)
    · have hlt : r < st.S.P.length := hx.old hp _ r (Nat.lt_succ_self _) hr
      show (if st.S.P.length ≤ r then [] else st.S.D r) = []
      split
      · rfl
      · exact hpl.deps r ((hx.partOf hlt).1 hr)
  have fresh : ∀ {p}, st.S.P.length ≤ p → Plain (spawnCreate st.S c (s.at st.S.P.length)) p := fun {p} hp => by
    refine ⟨fun j z hz za q hh hq => ?_, fun q _ pl r hq' ho hr => ?_, fun r hr => ite_eq_left (Nat.le_trans hp (partOf_le hr))⟩
    · have := hk.1.1.2.holders j z (auth hz hh) za
      rw [hh] at this
      exact absurd (Nat.le_trans hp (partOf_le hq)) (Nat.not_le.2 this.lt)
    · exact absurd (Nat.le_trans hp (partOf_le hr)) (Nat.not_le.2 (low (place hq' ho) ho))
  have hsrc : ∀ v ∈ boards st.S vs, Plain (spawnCreate st.S c (s.at st.S.P.length)) v.1 := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact old (hval x hx).1.lt (hval x hx).2
  refine ⟨fun x hx y hy hw => ?_, fun v hv y hy hw => ?_, hneeds, hreturns, fun v hv l hl hpj y hy hw => ?_⟩
  · have hv : x.2 ∈ boards st.S vs := by
      have : ∀ {us : List (Nat × Nat)} {T : SC}, ∀ x ∈ transferPoints c T us, x.2 ∈ us := by
        intro us
        induction us with
        | nil => exact fun x hx => by cases hx
        | cons u us ih => exact fun x hx => (List.mem_cons.1 hx).elim (fun e => by rw [e]; exact .head _) fun hx => .tail _ (ih x hx)
      exact this x hx
    obtain ⟨g₁, g₂⟩ := (phases_plain htr hb₁ hb₂ hsrc (hsrc x.2 hv)).2 x hx
    refine plain_untrailed g₁ g₂ ?_
    unfold Withheld at hw
    cases hz : x.1.A[y]? with
    | none => rw [hz] at hw; exact hw.elim
    | some z => rw [hz] at hw; exact ⟨z, hz, hw.1⟩
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hv
    have g := (phases_plain htr hb₁ hb₂ hsrc (fresh (p := st.S.P.length + x.2.2) (Nat.le_add_right _ _))).1
    have hE : launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) = yieldEff (transfersEff c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs)) ps st.S.nF := by
      cases hb : boards st.S vs with
      | nil => rw [hb] at hv; cases hv
      | cons b bs => rfl
    have g' : Plain (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) (st.S.P.length + x.2.2) := by
      rw [hE]
      refine ⟨fun j z hz za q hh hq => ?_, fun q hq pl r hpl ho hr => ?_, g.deps⟩
      · rw [SyncInitAux.yield_get] at hz
        obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
        unfold TransferPreserveAux.yieldF at hh za
        split at hh
        · cases hh
        · rename_i hj; rw [ite_eq_right hj] at za; exact g.holds j z₀ hz₀ za q hh hq
      · exact g.owns q ((S3.Usable.congr (s := (transfersEff c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs)).flat) (s' := (yieldEff (transfersEff c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs)) ps st.S.nF).flat) rfl rfl rfl).1 hq) pl r hpl ho hr
    refine plain_untrailed ⟨hk'.1.1.1, hk'.1.1.2, hk'.1.2.1.1.1, hk'.1.2.1.1.2.1, hk'.1.2.1.1.2.2.1, hk'.1.2.1.2.2, hk'.2.1, hk'.2.2⟩ g' ?_
    unfold Withheld at hw
    cases hz : (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).A[y]? with
    | none => rw [hz] at hw; exact hw.elim
    | some z => rw [hz] at hw; exact ⟨z, hz, hw.1⟩
  · unfold Withheld at hw
    cases hz : (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).A[y]? with
    | none => rw [hz] at hw; exact hw.elim
    | some z =>
      rw [hz] at hw
      obtain ⟨za, zo, g, hg, zh⟩ := hw
      rcases launch_auth hz with ⟨y₀, hy₀, ⟨u₁, u₂, u₃, u₄⟩, hh⟩ | ⟨-, hr⟩
      · have hyp : y ∉ ps := fun hp => by
          rcases hh with ⟨-, h₁⟩ | ⟨h₁, -⟩
          · rw [zh] at h₁; cases h₁; exact absurd (hk.1.1.1.bound _ (SC.mem_frames_of hg)) (Nat.lt_irrefl _)
          · exact h₁ hp
        have hh' := (hh.resolve_left fun h => hyp h.1).2
        rw [zh] at hh'
        have hh₀ : y₀.holder = .frame g := by
          rcases hh' with e | ⟨_, _, -, e⟩
          · exact e.symm
          · cases e
        have := hm v.1 (List.mem_map_of_mem hv) l hl hpj y (List.mem_range.2 (lt_of_getElem? hy₀)) hyp (by unfold Withheld; rw [hy₀]; exact ⟨u₁ ▸ za, u₂ ▸ zo, g, hg, hh₀⟩)
        intro hm'
        refine this ?_
        unfold S3.afp at hm' ⊢
        rw [show (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).flat.A[y]? = some z from hz] at hm'
        rw [show st.S.flat.A[y]? = some y₀ from hy₀]
        show l ∈ y₀.footprint; rw [← u₄]; exact hm'
      · exact absurd hr.origin zo

/-- **The creation of the criterion satisfies the discipline** (B7.4; B7.33, R1-M; B7.3, R2): at the start of each transfer, no derivative of another context reaches what the value owns; on the published state, no frame of the creator keeps one; and no derivative that it keeps masks a route of the created context. The two last hypotheses are a matter of the public contract of the created context alone (B7.2.2–3). -/
theorem Consigned.lending (hk : KInvCA st.S) (hk' : KInvCA (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs))) (hB : Billed Θ st.S.P c s vs) (h : Consigned Θ st c f ps s vs kept got) (hm : Unmasked st.S c ps ((boards st.S vs).map (·.1)))
    (hneeds : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ n ∈ K.needs (K.Lam u) u.creator u.args u.before, Access.Allows (cap (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) st.L.reg st.S.C.length n.1) n.2)
    (hreturns : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ v ∈ u.args.args, v.1 ∈ K.returns → ∀ d ∈ v.2.desig?, ∀ q ∈ List.range st.S.P.length, (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).flat.Usable q → d.1 ∉ (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).D q) :
    W.Lending c ps s vs st :=
  plain_lending hk hk' (h.legal hk hB).1 (List.ne_nil_of_mem h.casting.frame) (fun v hv => let ⟨h₁, _⟩ := h.values v hv; ⟨h₁.usable, h₁.plain⟩) hm hneeds hreturns

end

/-! ## The list of the witnesses of a plan (B7.3, R2) -/

/-- **The witnesses of the launch `L` are those of the rule R2** (B7.3; B7.6), in the state `S` where its operands are resolved, before any acquisition: `srcs` are the sources in the order of the transfers, `ps` the reservations to yield, `gifts` the leaves of the accesses that are still to be acquired, and `place` gives the source of each direct move. The creator keeps a separate witness exactly for a source that the created context will not reach. The state after the preparation gives the same answer (`Prepares.unreached`), so no witness justifies itself. -/
def Launch.Ruled {X : Type} (g : Sig) (L : Launch Θ X) (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (place : Nat → Option Nat) : Prop :=
  ∀ w ∈ L.site.args, Site.modeOf g w = some .move → OptP (place w.param) (fun p => w.param ∈ L.kept ↔ Unreached S srcs ps gifts p) False

instance {X : Type} (g : Sig) (L : Launch Θ X) (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (place : Nat → Option Nat) : Decidable (L.Ruled g S srcs ps gifts place) := by unfold Launch.Ruled; infer_instance

/-- The rule gives the same list on the state of the request (B7.3, R2, last paragraph). -/
theorem Launch.Ruled.prepared {X : Type} {g : Sig} {L : Launch Θ X} {S₀ S₁ : SC} {srcs ps₀ ps₁ : List Nat} {gifts : List (List Nat)} {place : Nat → Option Nat} (h : L.Ruled g S₀ srcs ps₀ gifts place) (hp : Prepares S₀ S₁ ps₀ ps₁ gifts) : L.Ruled g S₁ srcs ps₁ [] place := fun w hw hm => by
  have := h w hw hm
  cases hq : place w.param with
  | none => rw [hq] at this; exact this
  | some p => rw [hq] at this; exact Iff.trans this hp.unreached.symm

/-! ## In an accepted program (B7.2.5; B7.22) -/

section
variable {N : Concert Θ Empty} {D : Roster → Dom Θ Empty} {m : Mach} {P : Program Θ Empty}

/-- The authority `x` was made by an O1 of the context `c`, which has since neither yielded it, nor stored it, nor ended it: it is what a protocol holds between its acquisition and its use (B7.3). This speaks of the operations of `c` only. -/
def HeldSince (c : Nat) (rs : List (Rec Θ Empty)) (x : Nat) : Prop := ∃ rs₁ r₀ rs₂ e p md o, rs = rs₁ ++ r₀ :: rs₂ ∧ r₀ = Rec.of c (.derive e p md) o r₀.pre r₀.post ∧ x = r₀.pre.S.A.length ∧
  ∀ r ∈ rs₂, ∀ d o, r = Rec.of c d o r.pre r.post → ¬ d.Exposes r.pre.S x ∧ r.post.S.flat.Active x

/-- **The other contexts of an accepted program respect the suffix** (B7.2.5; B7.22; B7.4): what `suite_legal` asks of them is a fact there, for what the protocol has made. Only the absence of registered lock, if a value is transferred, is left to the program. -/
theorem concurrent_forbears (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {i : Itinerary} {kept : List (Nat × Nat)} (hi : ∀ x ∈ i.names kept, HeldSince c (records h σ.st) x)
    {a : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hac : a ≠ c) (hq : σ.Q a = some q) (hreq : request P q = some (.core d)) {vs : List (Nat × Nat × Nat)} {o : Obs} {w : Edge × Option LVal} {st' : Shared} (hs : Succ a d σ.st o w st') (hL : st'.L = ⟨[], []⟩ ∨ vs = []) : Forbears Θ vs kept σ.st i d st' := by
  have hf := (hS.accepted fun _ => none).formed
  have hdd := hf.disjoint
  have hk₀ : KInvCA P.initShared.S := (init_contentInv hf).1.kernel
  have hinv := trace_inv hdd (run_public (Ext.empty_lawful m) hr rfl _ (.inl rfl)).restricted hk₀ (init_library hf)
  refine ⟨concurrent_confined hS hr, ⟨(trace_inv hdd (succ_trace hs).restricted hinv.1 hinv.2).2, hL⟩, fun b q' x hd hx => ?_⟩
  subst hd
  obtain ⟨rs₁, r₀, rs₂, e, p, md, o', h₁, h₂, rfl, h₃⟩ := hi x hx
  exact (concurrent_unattached hS hr h₁ h₂ h₃).2 a q b q' _ hac hq hreq (.inl rfl)

end

end Ern.ControlFlow
