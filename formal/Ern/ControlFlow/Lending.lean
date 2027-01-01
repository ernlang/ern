import Ern.ControlFlow.Contested

/-!
# The capability of the creator on what it moves (B7.2.2; B7.5; B7.22; S2 C5, C22.6, C43)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.2.2, B7.5 and B7.22, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C5, C22.6 and C43. A creation judges each transfer in the state that the earlier ones have left. Its right there was one before the creation: a transfer moves authorities into the new frame only, and the creator has no right on it.

* `lends_holds`: before a creation, its context has the capability `Modify` on each leaf of the sources;
* `Soundly.holds`: so each pending request has a capability, for the mode that it uses, on each existing leaf that it accesses, a creation included.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

section
variable {T : SC} {reg : SyncReg} {c n N : Nat}

/-- The authorities on the new storage, from `N` on, are those of the new frame `n`, which is not the current one of `c` (S2 C4). -/
def Berth (T : SC) (c n N : Nat) : Prop := (T.view c).top ≠ n ∧ ∀ (a : Nat) (y : Authority), T.A[a]? = some y → (∃ l ∈ y.footprint, N ≤ l) → y.holder = .frame n

/-- What a right that `c` exercises covers is no new storage (S1 §43). -/
theorem Berth.old (h : Berth T c n N) {b l : Nat} (hx : ExerFree T reg c b .modify) (he : Access.Allows (effective T.flat b l) .modify) : l < N := Nat.lt_of_not_le fun hl => by
  obtain ⟨y, hy, ya, yl, -⟩ := eff_present (fun e => by rw [e] at he; exact he)
  have hh := h.2 b y hy ⟨l, yl, hl⟩
  cases hx with
  | base _ hy' _ _ h' => cases Option.some.inj (hy.symm.trans hy'); rw [hh] at h'; exact h.1 (Holder.frame.inj h').symm
  | held _ hy' _ _ h' => cases Option.some.inj (hy.symm.trans hy'); rw [hh] at h'; cases h'

/-- **A right that `c` exercises after such a transfer was one before it** (S1 §43, §63; S2 C5). -/
theorem exercise_back (hlv : T.Live c) (h : Berth T c n N) (hw : WF3 T.flat) {src dst : Nat} (hd : N ≤ dst) (hdl : dst < T.P.length) {a : Nat} (hx : ExerFree (transferEffC T c src dst) reg c a .modify) : ExerFree T reg c a .modify := by
  have hsk := transfer_skel T.flat src dst
  have heff : ∀ b l, effective (transferEffC T c src dst).flat b l = effective T.flat b l := fun b l => hsk.effective b l
  have hfp : ∀ q, footprint (transferEffC T c src dst).P q = footprint T.P q := fun q => transfer_footprint T.flat src dst q
  have hget : ∀ {j : Nat} {z : Authority}, (transferEffC T c src dst).A[j]? = some z → ∃ y : Authority, T.A[j]? = some y ∧ z = if heldIn T.P src y.holder then { y with holder := mvTo T.P src dst y.holder } else y := fun {j z} hz => by
    have hz : (transferEff T.flat src dst).A[j]? = some z := hz
    rw [transfer_A_get] at hz
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hz; exact ⟨y, hy, e.symm⟩
  have hng : ∀ {b}, NotGuarded (transferEffC T c src dst) reg b → NotGuarded T reg b := fun {b} hn e he ⟨z, hz, za⟩ => hn e he (by
    show ∃ y, (transferEff T.flat src dst).A[e.guarded]? = some y ∧ _
    rw [transfer_A_get, show T.flat.A[e.guarded]? = some z from hz]
    exact ⟨_, rfl, by dsimp only; split <;> exact za⟩)
  generalize hmd : Mode.modify = md at hx
  induction hx with
  | @base a m z hn hz za hm hh =>
    subst hmd
    obtain ⟨y, hy, rfl⟩ := hget hz
    by_cases hin : heldIn T.P src y.holder
    · rw [ite_eq_left hin] at hh
      cases hq : y.holder with
      | frame f => rw [hq] at hin; exact hin.elim
      | place q => rw [hq] at hh; cases hh
    · rw [ite_eq_right hin] at za hm hh
      exact .base (hng hn) hy za hm (hh.trans (congrArg Holder.frame (view_top_kept hlv)))
  | @held a p b m z hn hz za hm hh hb hl ih =>
    subst hmd
    have ih := ih rfl
    obtain ⟨y, hy, rfl⟩ := hget hz
    by_cases hin : heldIn T.P src y.holder
    · -- it would be stored in the new storage
      exfalso
      rw [ite_eq_left hin] at hh
      cases hq : y.holder with
      | frame f => rw [hq] at hin; exact hin.elim
      | place q =>
        rw [hq] at hh
        have hh : (corr T.P src dst q).getD dst = p := Holder.place.inj hh
        have hp : partOf T.P p dst := by
          rw [← hh]
          cases hc : corr T.P src dst q with
          | none => exact ⟨hdl, .inl rfl⟩
          | some r => exact corr_partOf (s := T.flat) hw hdl _ q r (Nat.lt_succ_self q) hc
        obtain ⟨l, hlp⟩ := exists_mem_footprint (s := T.flat) hw _ p (Nat.lt_succ_self _) hp.1
        have := h.old ih (by have := hl l (by rw [hfp]; exact hlp); rwa [heff] at this)
        have h₁ := Frames.partOf_le (mem_footprint.1 hlp).2.2
        have h₂ := Frames.partOf_le hp
        omega
    · rw [ite_eq_right hin] at za hm hh
      exact .held (hng hn) hy za hm hh ih fun l hlp => by have := hl l (by rw [hfp]; exact hlp); rwa [heff] at this

/-- The new storage keeps its authorities after such a transfer. -/
theorem Berth.transfer (hlv : T.Live c) (h : Berth T c n N) {src dst : Nat} : Berth (transferEffC T c src dst) c n N := by
  refine ⟨fun e => h.1 ((view_top_kept hlv).symm.trans e), fun a z hz ⟨l, hl, hN⟩ => ?_⟩
  have hz : (transferEff T.flat src dst).A[a]? = some z := hz
  rw [transfer_A_get] at hz
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
  have := h.2 a y hy ⟨l, by split at hl <;> exact hl, hN⟩
  rw [this, ite_eq_right (show ¬ heldIn T.flat.P src (.frame n) from id)]; exact this

/-- **The right of each transfer of a list was one before the list** (S2 C5, C22.6). -/
theorem lends_back {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → ValRightsFree reg c T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) → Berth T c n N → (∀ v ∈ vs, N ≤ v.2) →
    ∀ v ∈ vs, ∃ a, ExerFree T reg c a .modify ∧ ∀ l ∈ footprint T.P v.1, Access.Allows (effective T.flat a l) .modify
  | v :: vs, T, ⟨hp, hrest⟩, ⟨⟨hr, _⟩, hr'⟩, hk, hown, hb, hN, w, hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · obtain ⟨a, -, h₁, h₂⟩ := hr; exact ⟨a, h₁, h₂⟩
    · have hla := SC.live_of_hasRight hp.srcRight
      have hdl : v.2 < T.P.length := (PreservationAux.view_usable_flat (SC.live_of_hasRight hp.srcRight) hp.dstUsable).lt
      obtain ⟨a, h₁, h₂⟩ := lends_back hrest hr' (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (hb.transfer hla) (fun w hw => hN w (.tail _ hw)) w hw
      refine ⟨a, exercise_back hla hb hk.2.1 (hN v (.head _)) hdl h₁, fun l hl => ?_⟩
      have := h₂ l (by rw [show footprint (transferEffC T c v.1 v.2).P w.1 = footprint T.P w.1 from transfer_footprint T.flat v.1 v.2 w.1]; exact hl)
      rwa [show effective (transferEffC T c v.1 v.2).flat a l = effective T.flat a l from (transfer_skel T.flat v.1 v.2).effective a l] at this

end

section
variable {S : SC} {reg : SyncReg} {c : Nat} {ls : LocalShape}

/-- The authorities when the new frame has been made: the earlier ones, and those of its storage (S2 C4). -/
theorem created_get {j : Nat} {z : Authority} (h : (spawnCreate S c ls).A[j]? = some z) : (j < S.A.length ∧ S.A[j]? = some z) ∨ S.A.length ≤ j ∧ z.holder = .frame S.nF ∧ ∀ l ∈ z.footprint, S.P.length ≤ l := by
  rcases Frames.enter_get (s := S.view c) (ps := []) (ls := ls) h with ⟨h₁, y, h₂, rfl⟩ | ⟨h₁, i, -, rfl⟩
  · exact .inl ⟨h₁, h₂⟩
  · refine .inr ⟨h₁, rfl, fun l hl => ?_⟩
    exact Nat.le_trans (Nat.le_add_right _ _) (Frames.partOf_le (mem_footprint.1 hl).2.2)

theorem created_view (hc : S.stk c ≠ []) : ((spawnCreate S c ls).view c).top = (S.view c).top := by
  obtain ⟨f, r, hf⟩ := List.exists_cons_of_ne_nil hc
  have hcl : c < S.C.length := Nat.lt_of_not_le fun h => hc (by unfold SC.stk; rw [List.getElem?_eq_none h])
  rw [SC.view_top hf, SC.view_top (rest := r) (by rw [spawnCreate, PreservationAux.spawn_stk, ite_eq_left hcl]; exact hf)]

theorem current_old (hk : KInvCA S) (hc : S.stk c ≠ []) : (S.view c).top ≠ S.nF := fun e => absurd (hk.1.1.1.bound _ (SC.mem_frames_of (view_top_mem hc))) (by rw [e]; exact Nat.lt_irrefl _)

/-- The new storage is under the authorities of the new frame (S2 C4). -/
theorem created_berth (hk : KInvCA S) (hc : S.stk c ≠ []) : Berth (spawnCreate S c ls) c S.nF S.P.length := by
  refine ⟨by rw [created_view hc]; exact current_old hk hc, fun a y hy ⟨l, hl, hN⟩ => ?_⟩
  rcases created_get hy with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact absurd (hk.1.1.2.footprints a y h l hl).1 (Nat.not_lt.2 hN)
  · exact h

theorem created_effective {b l : Nat} {m : Mode} (hb : b < S.A.length) (h : Access.Allows (effective (spawnCreate S c ls).flat b l) m) : Access.Allows (effective S.flat b l) m := by
  have hold : ∀ {j : Nat}, j < S.A.length → (spawnCreate S c ls).A[j]? = S.A[j]? := fun {j} h => by
    show (enterEff (S.view c) [] ls).A[j]? = _
    rw [Frames.enter_lt (s := S.view c) h]; show Option.map _ S.A[j]? = _; simp
  refine eff_keep_sub (fun z hz => ⟨z, (hold hb).symm.trans hz, rfl, rfl, rfl⟩) (fun j y hy hya hyl hj => ?_) h
  have hj' := lt_of_getElem? hy
  exact ⟨y, (hold hj').trans hy, hya, hyl, by
    show b ∈ (enterEff (S.view c) [] ls).ancs j
    rw [Frames.enter_ancs_lt (s := S.view c) hj']; exact hj, rfl⟩

/-- A right that the creator exercises when the new frame has been made was one before it (S2 C4). -/
theorem created_exercise (hk : KInvCA S) (hc : S.stk c ≠ []) (hls : ShapeOK S.P.length ls.toShape) {a : Nat} (hx : ExerFree (spawnCreate S c ls) reg c a .modify) : a < S.A.length ∧ ExerFree S reg c a .modify := by
  have hold : ∀ {j : Nat} {y : Authority}, S.A[j]? = some y → (spawnCreate S c ls).A[j]? = some y := fun {j y} h => by
    show (enterEff (S.view c) [] ls).A[j]? = _
    rw [Frames.enter_lt (s := S.view c) (lt_of_getElem? h), show (S.view c).A[j]? = some y from h]; rfl
  have hng : ∀ {b}, NotGuarded (spawnCreate S c ls) reg b → NotGuarded S reg b := fun {b} hn e he ⟨z, hz, za⟩ => hn e he ⟨z, hold hz, za⟩
  generalize hmd : Mode.modify = md at hx
  induction hx with
  | @base a m z hn hz za hm hh =>
    rw [created_view hc] at hh
    rcases created_get hz with ⟨h₁, h₂⟩ | ⟨-, h, -⟩
    · exact ⟨h₁, .base (hng hn) h₂ za hm hh⟩
    · exact absurd (Holder.frame.inj (hh.symm.trans h)) (current_old hk hc)
  | @held a p b m z hn hz za hm hh hb hl ih =>
    subst hmd
    obtain ⟨hbl, ih⟩ := ih rfl
    rcases created_get hz with ⟨h₁, h₂⟩ | ⟨-, h, -⟩
    · refine ⟨h₁, .held (hng hn) h₂ za hm hh ih fun l hlp => ?_⟩
      have hp := mem_footprint.1 hlp
      have hpl : p < S.P.length := Nat.lt_of_le_of_lt (Frames.partOf_le hp.2.2) hp.1
      exact created_effective hbl (hl l ((Frames.enter_footprint_old (s := S.view c) hls hpl l).2 hlp))
    · rw [hh] at h; cases h

end

/-- **Before a creation, its context has the capability `Modify` on each leaf that it moves** (B7.2.2; B7.5; S2 C5, C22.6, C43). -/
theorem lends_holds {st : Shared} {c l : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S) (hl : Legal c (.launch ps s vs : Demand Θ) st) {v : Nat × Nat} (hv : v ∈ boards st.S vs) (hm : l ∈ region (Placing st.S (s.at st.S.P.length)) v.1) :
    Access.Allows (cap st.S st.L.reg c l) .modify := by
  obtain ⟨hpre, henc, -⟩ := hl
  cases hb : boards st.S vs with
  | nil => rw [hb] at hv; cases hv
  | cons v₀ vs₀ =>
    have hp : SpawnValPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := by have h := hpre; simp only [KPre] at h; rw [hb] at h ⊢; exact h
    have hfree : ValRightsFree st.L.reg c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs) := by
      obtain ⟨o, ho⟩ := relays_inhabited (Demand.relayed st.S (.launch ps s vs : Demand Θ))
      have h := (henc trivial o ho (launchLabel c ps (s.at st.S.P.length) (boards st.S vs)) (.head _)).2.2
      rw [hb] at h ⊢; exact h
    obtain ⟨hb₁, hb₂⟩ := launch_base hk hp
    obtain ⟨a, h₁, h₂⟩ := lends_back hp.transfers hfree hb₁ hb₂ (created_berth hk hp.creatorLive) (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Nat.le_add_right _ _) v hv
    obtain ⟨hal, h₃⟩ := created_exercise hk hp.creatorLive hp.localsOK h₁
    exact cap_covers_of hk.1.1.1 h₃ (created_effective hal (h₂ l hm))

/-- **The context of a pending request has, on each existing leaf that the request accesses, a capability** (B7.2.2; B7.22; S2 C22.6, C42, C43), for the mode that it uses there; a creation is included. -/
theorem Soundly.holds {σ : Config (Ctl Θ Empty)} {c l : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (h : Soundly Γ P B σ) (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (ht : d.Touches σ.st l) (hlt : l < σ.st.S.P.length) : Access.Allows (cap σ.st.S σ.st.L.reg c l) (d.exerts Θ l) := by
  by_cases hd : d.Launches
  · cases d with
    | launch ps s vs =>
      obtain ⟨v, hv, hm⟩ := ht.resolve_right fun h' => absurd hlt (Nat.not_lt.2 h'.1)
      exact lends_holds h.kernel (h.legal _ _ _ hq hr).1 hv hm
    | _ => exact hd.elim
  · exact h.reach hq hr ht hd

end Ern.ControlFlow
