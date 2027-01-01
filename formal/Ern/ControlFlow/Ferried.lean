import Ern.ControlFlow.Positions

/-!
# What a creation carries to the new frame (B7.5, phase 2; S2 C5; S1 §63)

* `Ferried`: a part of a source and the corresponding part of its destination: the contents, the authorities, the owned storages and the dependences have gone from the first one to the second one, in the same relation, and nothing is on both;
* `launch_ferries`: for each value of a creation, each part of it, whatever the other values and their order;
* `launch_duty`: the duties go with the values.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **What was at the part `r` of a source is at the part `r'` of its destination** (S1 §63, effect; S2 C5.2; B1.4.5), between the state `T` with the contents `V` and the state `T'` with the contents `V'`.

* each authority that `r` held is held by `r'`, with the same identity, mode, origin and leaves;
* each storage that `r` owned is owned by `r'`, and stays where it is;
* the dependences of `r` are those of `r'`, and `r` has none left;
* if `r` is a leaf, `r'` is `Init` with its content, and `r` is `Moved` without content. -/
structure Ferried (T T' : SC) (V V' : Content) (r r' : Nat) : Prop where
  holds : ∀ (j : Nat) (y : Authority), T.A[j]? = some y → y.holder = .place r → ∃ z, T'.A[j]? = some z ∧ Upheld y z ∧ z.holder = .place r'
  owns : ∀ (q : Nat) (pl : Place), T.P[q]? = some pl → pl.owner = .place r → ∃ pl', T'.P[q]? = some pl' ∧ pl'.owner = .place r'
  deps : (∀ x, x ∈ T'.D r' ↔ x ∈ T.D r) ∧ T'.D r = []
  leaf : isLeaf T.P r → T'.I r' = .init ∧ V' r' = V r ∧ T'.I r = .moved ∧ V' r = none

section
variable {k : K} {fin : S3} {c N : Nat}

/-- What a transfer does not touch: a place that is a part neither of its source nor of its destination (S1 §63, effect). -/
theorem phase_spares {T : SC} {V : Content} {v : Nat × Nat} (hw : WF3 T.flat) (hd : v.2 < T.P.length) {q : Nat} (h₁ : ¬ partOf T.P q v.1) (h₂ : ¬ partOf T.P q v.2) :
    (∀ (j : Nat) (y : Authority), T.A[j]? = some y → y.holder = .place q → (transferEffC T c v.1 v.2).A[j]? = some y) ∧ (∀ (x : Nat) (pl : Place), T.P[x]? = some pl → pl.owner = .place q → (transferEffC T c v.1 v.2).P[x]? = some pl) ∧
      (transferEffC T c v.1 v.2).D q = T.D q ∧ (transferEffC T c v.1 v.2).I q = T.I q ∧ moveContents T v.1 v.2 V q = V q := by
  have no : ∀ {r}, corr T.P v.1 v.2 r ≠ some q := fun {r} h => h₂ (corr_partOf (s := T.flat) hw hd _ _ _ (Nat.lt_succ_self _) h)
  refine ⟨fun j y hy hh => ?_, fun x pl hpl ho => ?_, ?_, ?_, ?_⟩
  · show (transferEff T.flat v.1 v.2).A[j]? = _
    rw [transfer_A_get, show T.flat.A[j]? = some y from hy, Option.map_some, ite_eq_right (by rw [hh]; exact h₁)]
  · show (transferEff T.flat v.1 v.2).P[x]? = _
    rw [transfer_P_get, show T.flat.P[x]? = some pl from hpl, Option.map_some, ite_eq_right (by rw [ho]; exact h₁)]
  · show (if partOf T.P q v.1 then [] else T.D q ++ movedTo T.flat v.1 v.2 q) = _
    rw [ite_eq_right h₁]
    have : movedTo T.flat v.1 v.2 q = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      obtain ⟨r, -, hc, -⟩ := PreservationAux.mem_movedTo'.1 hx; exact no hc
    rw [this, List.append_nil]
  · show (if q ∈ footprint T.P v.2 then InitSt.init else if q ∈ footprint T.P v.1 then .moved else T.I q) = _
    rw [ite_eq_right fun h => h₂ (mem_footprint.1 h).2.2, ite_eq_right fun h => h₁ (mem_footprint.1 h).2.2]
  · unfold moveContents
    cases hs : sourceOf T v.1 v.2 q with
    | some l₀ => exact absurd (sourceOf_some hs).2 no
    | none => exact ite_eq_right fun h => h₁ (mem_footprint.1 h).2.2

/-- One transfer carries each part of its source, if its destination has no dependence yet (S1 §63, effect). -/
theorem phase_ferries {T : SC} {V : Content} {v : Nat × Nat} (hw : WF3 T.flat) (hp : ValTransferPre k fin T c v.1 v.2) (hd : ∀ r', partOf T.P r' v.2 → T.D r' = []) {r r' : Nat} (hr : partOf T.P r v.1) (hc : corr T.P v.1 v.2 r = some r') :
    Ferried T (transferEffC T c v.1 v.2) V (moveContents T v.1 v.2 V) r r' := by
  have hdl : v.2 < T.P.length := hp.dstUsable.lt
  have hr' : partOf T.P r' v.2 := corr_partOf (s := T.flat) hw hdl _ _ _ (Nat.lt_succ_self _) hc
  have hmv : mvTo T.P v.1 v.2 (.place r) = .place r' := by show Holder.place ((corr T.P v.1 v.2 r).getD v.2) = _; rw [hc]; rfl
  have hinj : ∀ {r₀}, partOf T.P r₀ v.1 → corr T.P v.1 v.2 r₀ = some r' → r₀ = r := fun {r₀} h₀ h => SyncInitAux.corr_inj (t := T.flat) hw hdl (r₀ + r + 1) r₀ r (by omega) (by omega) h hc h₀ hr
  refine ⟨fun j y hy hh => ?_, fun q pl hpl ho => ?_, ⟨fun x => ?_, ?_⟩, fun hl => ?_⟩
  · refine ⟨{ y with holder := .place r' }, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    show (transferEff T.flat v.1 v.2).A[j]? = _
    rw [transfer_A_get, show T.flat.A[j]? = some y from hy, Option.map_some, ite_eq_left (by rw [hh]; exact hr)]
    rw [hh]; exact congrArg some (by rw [show mvTo T.flat.P v.1 v.2 (.place r) = _ from hmv])
  · refine ⟨{ pl with owner := .place r' }, ?_, rfl⟩
    show (transferEff T.flat v.1 v.2).P[q]? = _
    rw [transfer_P_get, show T.flat.P[q]? = some pl from hpl, Option.map_some, ite_eq_left (by rw [ho]; exact hr)]
    rw [ho]; exact congrArg some (by rw [show mvTo T.flat.P v.1 v.2 (.place r) = _ from hmv])
  · show x ∈ (if partOf T.P r' v.1 then [] else T.D r' ++ movedTo T.flat v.1 v.2 r') ↔ _
    have hn : ¬ partOf T.P r' v.1 := fun h => by
      obtain ⟨l, hl⟩ := exists_mem_footprint (s := T.flat) hw _ r' (Nat.lt_succ_self _) hr'.1
      exact hp.disjoint ⟨l, footprint_sub (s := T.flat) hw h hl, footprint_sub (s := T.flat) hw hr' hl⟩
    rw [ite_eq_right hn, hd r' hr', List.nil_append]
    constructor
    · intro hx
      obtain ⟨r₀, h₀, h₁, h₂⟩ := PreservationAux.mem_movedTo'.1 hx
      rw [← hinj h₀ h₁]; exact h₂
    · exact fun hx => PreservationAux.mem_movedTo'.2 ⟨r, hr, hc, hx⟩
  · exact ite_eq_left hr
  · have hlr : r ∈ footprint T.P v.1 := mem_footprint.2 ⟨hr.1, hl, hr⟩
    have hlr' : r' ∈ footprint T.P v.2 := Refinement.corr_leaf (s3 := T.flat) hw hdl hp.sameShape hlr hc
    have hnr : r ∉ footprint T.P v.2 := fun h => hp.disjoint ⟨r, hlr, h⟩
    refine ⟨ite_eq_left hlr', ?_, (ite_eq_right hnr).trans (ite_eq_left hlr), ?_⟩
    · unfold moveContents; rw [sourceOf_corr hw hdl hlr hc]
    · unfold moveContents
      cases hs : sourceOf T v.1 v.2 r with
      | none => exact ite_eq_left hlr
      | some l₀ => exact absurd (Refinement.corr_leaf (s3 := T.flat) hw hdl hp.sameShape (sourceOf_some hs).1 (sourceOf_some hs).2) hnr

/-- A common part gives a common leaf. -/
theorem part_overlap {T : SC} (hw : WF3 T.flat) {q a b : Nat} (h₁ : partOf T.P q a) (h₂ : partOf T.P q b) : overlap T.P a b := by
  obtain ⟨l, hl⟩ := exists_mem_footprint (s := T.flat) hw _ q (Nat.lt_succ_self _) h₁.1
  exact ⟨l, footprint_sub (s := T.flat) hw h₁ hl, footprint_sub (s := T.flat) hw h₂ hl⟩

/-- The operands of the transfers of a creation are apart (S2 C5): no two sources, no two destinations, and no source and destination, have a common leaf. -/
structure Sundered (P : List Place) (vs : List (Nat × Nat)) : Prop where
  sources : vs.Pairwise fun v w => ¬ overlap P v.1 w.1
  targets : vs.Pairwise fun v w => ¬ overlap P v.2 w.2
  across : ∀ v ∈ vs, ∀ w ∈ vs, ¬ overlap P v.1 w.2

theorem overlap_same {P P' : List Place} (hl : P'.length = P.length) (hp : parentOf P' = parentOf P) {a b : Nat} : overlap P' a b ↔ overlap P a b := by
  unfold overlap; rw [footprint_congr hl hp, footprint_congr hl hp]

/-- The later transfers spare a place that is apart from their operands. -/
theorem phases_spare : ∀ {vs : List (Nat × Nat)} {T : SC} {V : Content} {q : Nat}, ValTransfersPre k fin c T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) → (∀ w ∈ vs, ¬ partOf T.P q w.1 ∧ ¬ partOf T.P q w.2) →
    (∀ (j : Nat) (y : Authority), T.A[j]? = some y → y.holder = .place q → (transfersEff c T vs).A[j]? = some y) ∧ (∀ (x : Nat) (pl : Place), T.P[x]? = some pl → pl.owner = .place q → (transfersEff c T vs).P[x]? = some pl) ∧
      (transfersEff c T vs).D q = T.D q ∧ (transfersEff c T vs).I q = T.I q ∧ carryContents c T vs V q = V q
  | [], _, _, _, _, _, _, _ => ⟨fun _ _ h _ => h, fun _ _ h _ => h, rfl, rfl, rfl⟩
  | v :: vs, T, V, q, ⟨hp, hrest⟩, hk, hown, hq => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := phase_spares (c := c) (V := V) hk.2.1 hp.dstUsable.lt (hq v (.head _)).1 (hq v (.head _)).2
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := phases_spare (T := transferEffC T c v.1 v.2) (V := moveContents T v.1 v.2 V) (q := q) hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw)))
      fun w hw => ⟨fun h => (hq w (.tail _ hw)).1 ((transfer_partOf T.flat v.1 v.2 _ _).1 h), fun h => (hq w (.tail _ hw)).2 ((transfer_partOf T.flat v.1 v.2 _ _).1 h)⟩
    exact ⟨fun j y hy hh => g₁ j y (h₁ j y hy hh) hh, fun x pl hpl ho => g₂ x pl (h₂ x pl hpl ho) ho, g₃.trans h₃, g₄.trans h₄, g₅.trans h₅⟩

/-- **Each value of a creation goes to its destination, part by part** (B7.5, phase 2; S2 C5.2), whatever the other values and their order. -/
theorem phases_ferry : ∀ {vs : List (Nat × Nat)} {T : SC} {V : Content}, ValTransfersPre k fin c T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) → Sundered T.P vs → (∀ v ∈ vs, ∀ r', partOf T.P r' v.2 → T.D r' = []) →
    ∀ v ∈ vs, ∀ r r', partOf T.P r v.1 → corr T.P v.1 v.2 r = some r' → Ferried T (transfersEff c T vs) V (carryContents c T vs V) r r'
  | [], _, _, _, _, _, _, _, _, hv, _, _, _, _ => by cases hv
  | u :: vs, T, V, ⟨hp, hrest⟩, hk, hown, hs, hd, v, hv, r, r', hr, hc => by
    have hw := hk.2.1
    have hk₁ := valTransfer_base hk hp (hown u (.head _))
    have hown₁ : ∀ w ∈ vs, TransferPreserveAux.FrameOwned (transferEffC T c u.1 u.2).P w.2 := fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))
    have hpart : ∀ {a b}, partOf (transferEffC T c u.1 u.2).P a b ↔ partOf T.P a b := fun {a b} => transfer_partOf T.flat u.1 u.2 a b
    have hl : (transferEffC T c u.1 u.2).P.length = T.P.length := transfer_len T.flat u.1 u.2
    have hpp : parentOf (transferEffC T c u.1 u.2).P = parentOf T.P := transfer_parentOf T.flat u.1 u.2
    have hs₁ := List.pairwise_cons.1 hs.sources
    have hs₂ := List.pairwise_cons.1 hs.targets
    rcases List.mem_cons.1 hv with rfl | hv
    · have h := phase_ferries (c := c) (V := V) hw hp (hd v (.head _)) hr hc
      have hr' : partOf T.P r' v.2 := corr_partOf (s := T.flat) hw hp.dstUsable.lt _ _ _ (Nat.lt_succ_self _) hc
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := phases_spare (V := moveContents T v.1 v.2 V) (q := r') hrest hk₁ hown₁ fun w hw' =>
        ⟨fun h => hs.across w (.tail _ hw') v (.head _) (part_overlap hw (hpart.1 h) hr'), fun h => hs₂.1 w hw' (part_overlap hw hr' (hpart.1 h))⟩
      obtain ⟨-, -, f₃, f₄, f₅⟩ := phases_spare (V := moveContents T v.1 v.2 V) (q := r) hrest hk₁ hown₁ fun w hw' =>
        ⟨fun h => hs₁.1 w hw' (part_overlap hw hr (hpart.1 h)), fun h => hs.across v (.head _) w (.tail _ hw') (part_overlap hw hr (hpart.1 h))⟩
      refine ⟨fun j y hy hh => ?_, fun q pl hpl ho => ?_, ⟨fun x => ?_, ?_⟩, fun hl => ?_⟩
      · obtain ⟨z, hz, hu, hh'⟩ := h.holds j y hy hh; exact ⟨z, g₁ j z hz hh', hu, hh'⟩
      · obtain ⟨pl', hpl', ho'⟩ := h.owns q pl hpl ho; exact ⟨pl', g₂ q pl' hpl' ho', ho'⟩
      · show x ∈ (transfersEff c (transferEffC T c v.1 v.2) vs).D r' ↔ _
        rw [g₃]; exact h.deps.1 x
      · exact f₃.trans h.deps.2
      · obtain ⟨a₁, a₂, a₃, a₄⟩ := h.leaf hl
        exact ⟨g₄.trans a₁, g₅.trans a₂, f₄.trans a₃, f₅.trans a₄⟩
    · -- the first transfer spares both parts
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := phase_spares (c := c) (V := V) hw hp.dstUsable.lt (q := r) (fun h => hs₁.1 v hv (part_overlap hw h hr)) (fun h => hs.across v (.tail _ hv) u (.head _) (part_overlap hw hr h))
      have h := phases_ferry (T := transferEffC T c u.1 u.2) (V := moveContents T u.1 u.2 V) hrest hk₁ hown₁
        ⟨hs₁.2.imp fun h h' => h ((overlap_same hl hpp).1 h'), hs₂.2.imp fun h h' => h ((overlap_same hl hpp).1 h'), fun a ha b hb h' => hs.across a (.tail _ ha) b (.tail _ hb) ((overlap_same hl hpp).1 h')⟩
        (fun w hw' q hq => ?_) v hv r r' (hpart.2 hr) (by rw [corr_congr hl hpp]; exact hc)
      · refine ⟨fun j y hy hh => h.holds j y (h₁ j y hy hh) hh, fun q pl hpl ho => h.owns q pl (h₂ q pl hpl ho) ho, ⟨fun x => (h.deps.1 x).trans (by rw [h₃]), h.deps.2⟩, fun hlf => ?_⟩
        obtain ⟨a₁, a₂, a₃, a₄⟩ := h.leaf (by unfold isLeaf at hlf ⊢; rw [hl, hpp]; exact hlf)
        exact ⟨a₁, a₂.trans h₅, a₃, a₄⟩
      · have hq := hpart.1 hq
        rw [(phase_spares (c := c) (V := V) hw hp.dstUsable.lt (q := q) (fun h => hs.across u (.head _) w (.tail _ hw') (part_overlap hw h hq)) (fun h => hs₂.1 w hw' (part_overlap hw h hq))).2.2.1]
        exact hd w (.tail _ hw') q hq

end

/-! ## The creation (B7.5; S2 C5) -/

section
variable {c : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- A leaf that a transfer has taken is never `Init` again in the phases, so no later value has it (S2 C5, item 3): the sources of a legal creation are apart. -/
theorem sources_apart {k : K} {fin : S3} {N : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → (∀ v ∈ vs, N ≤ v.2) → (∀ v ∈ vs, ∀ l ∈ footprint T.P v.1, l < N) → vs.Pairwise fun v w => ¬ overlap T.P v.1 w.1
  | [], _, _, _, _ => .nil
  | v :: vs, T, ⟨hp, hrest⟩, hN, hlt => by
    have hreg : ∀ q, footprint (transferEffC T c v.1 v.2).P q = footprint T.P q := fun q => transfer_footprint T.flat v.1 v.2 q
    -- a taken leaf stays taken
    have stays : ∀ {us : List (Nat × Nat)} {U : SC} {l : Nat}, ValTransfersPre k fin c U us → (∀ u ∈ us, N ≤ u.2) → U.I l = .moved → l < N → ∀ u ∈ us, l ∉ footprint U.P u.1 := by
      intro us
      induction us with
      | nil => exact fun _ _ _ _ u hu => by cases hu
      | cons u us ih =>
        intro U l ⟨h₁, h₂⟩ hN hl hlt x hx hm
        rcases List.mem_cons.1 hx with rfl | hx
        · have := h₁.srcInit l hm; rw [show (U.view c).I l = U.I l from rfl, hl] at this; cases this
        · refine ih (U := transferEffC U c u.1 u.2) h₂ (fun y hy => hN y (.tail _ hy)) ?_ hlt x hx (by rw [show footprint (transferEffC U c u.1 u.2).P x.1 = _ from transfer_footprint U.flat u.1 u.2 x.1]; exact hm)
          show (if l ∈ footprint U.P u.2 then InitSt.init else if l ∈ footprint U.P u.1 then .moved else U.I l) = _
          rw [ite_eq_right fun h => by have := partOf_le (mem_footprint.1 h).2.2; have := hN u (.head _); omega]
          split
          · rfl
          · exact hl
    refine List.pairwise_cons.2 ⟨fun w hw ⟨l, h₁, h₂⟩ => ?_, ?_⟩
    · refine stays (U := transferEffC T c v.1 v.2) hrest (fun y hy => hN y (.tail _ hy)) ?_ (hlt v (.head _) l h₁) w hw (by rw [hreg]; exact h₂)
      show (if l ∈ footprint T.P v.2 then InitSt.init else if l ∈ footprint T.P v.1 then .moved else T.I l) = _
      exact (ite_eq_right fun h => hp.disjoint ⟨l, h₁, h⟩).trans (ite_eq_left h₁)
    · have := sources_apart (T := transferEffC T c v.1 v.2) hrest (fun y hy => hN y (.tail _ hy)) fun w hw l hl => hlt w (.tail _ hw) l (by rwa [hreg] at hl)
      exact this.imp fun h h' => h (by unfold overlap at h' ⊢; rw [hreg, hreg]; exact h')

/-- **What a creation carries to the new frame** (B7.5; S2 C5; S1 §63; B1.4.5): for each transfer of a creation that succeeds, each part of the source and the corresponding part of the destination, whatever the other transfers and their order. The leaves are the old ones of the source; the storages that are only owned stay in place; the registries do not change. -/
theorem launch_ferries (hk : KInvCA st.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (hold : ∀ v ∈ vs, v.2.1 < st.S.P.length) (hroot : ∀ v ∈ vs, ∀ v' ∈ vs, v ≠ v' → v.2.2 ≠ v'.2.2) (hnd : vs.Nodup) :
    st'.L = st.L ∧ ∀ v ∈ vs, ∀ r r', partOf st.S.P r v.2.1 → corr st'.S.P v.2.1 (st.S.P.length + v.2.2) r = some r' → Ferried st.S st'.S st.V st'.V r r' := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  refine ⟨hs.2.2.2.2.1, fun v hv r r' hr hc => ?_⟩
  have hpre : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := hS
  have hV : st'.V = carryContents c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs) st.V := hs.2.2.2.1
  have hl := hpre.loaded
  obtain ⟨hb₁, hb₂⟩ := hl.base hk
  obtain ⟨fin, htr⟩ := hl.transfers
  have hx : Extends st.S.P (spawnCreate st.S c (s.at st.S.P.length)).P := launch_extends (c := c) (ps := []) (vs := []) hl.locals
  have hw₀ := hb₁.2.1
  have hbs : ∀ {b}, b ∈ boards st.S vs → ∃ x ∈ vs, b = (x.2.1, st.S.P.length + x.2.2) := fun h => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; exact ⟨x, hx, rfl⟩
  have hvb : (v.2.1, st.S.P.length + v.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv
  have hdis : ((boards st.S vs).map (·.2)).Nodup := by
    have : (boards st.S vs).map (·.2) = vs.map fun v => st.S.P.length + v.2.2 := by simp [boards, Function.comp_def]
    rw [this]
    exact List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb hne e => hroot a ha b hb hne (Nat.add_left_cancel e)) hnd)
  have hu := underway_start hk hl.live hl.locals hl.fresh hdis
  have oldLeaf : ∀ b ∈ boards st.S vs, ∀ l ∈ footprint (spawnCreate st.S c (s.at st.S.P.length)).P b.1, l < st.S.P.length := fun b hb l hl => by
    obtain ⟨x, hxv, rfl⟩ := hbs hb
    exact hx.old (hold x hxv) _ l (Nat.lt_succ_self _) (mem_footprint.1 hl).2.2
  have newLeaf : ∀ b ∈ boards st.S vs, ∀ l, partOf (spawnCreate st.S c (s.at st.S.P.length)).P l b.2 → st.S.P.length ≤ l := fun b hb l hl => by
    obtain ⟨x, hxv, rfl⟩ := hbs hb
    exact Nat.le_trans (Nat.le_add_right _ _) (partOf_le hl)
  have hsund : Sundered (spawnCreate st.S c (s.at st.S.P.length)).P (boards st.S vs) := by
    refine ⟨sources_apart htr (fun b hb => (hu.vacant b hb).2) oldLeaf, ?_, fun a ha b hb ⟨l, h₁, h₂⟩ => ?_⟩
    · refine (List.pairwise_map.1 hdis).imp_of_mem fun {a b} ha hb hne ⟨l, h₁, h₂⟩ => ?_
      rcases SyncInitAux.partOf_total hw₀ _ l (Nat.lt_succ_self _) (mem_footprint.1 h₁).2.2 (mem_footprint.1 h₂).2.2 with h | h
      · exact hne (berthed_root (hu.vacant a ha).1 h).symm
      · exact hne (berthed_root (hu.vacant b hb).1 h)
    · have := oldLeaf a ha l h₁
      have := newLeaf b hb l (mem_footprint.1 h₂).2.2
      omega
  have hlt : r < st.S.P.length := hr.1
  have hr₀ : partOf (spawnCreate st.S c (s.at st.S.P.length)).P r v.2.1 := (hx.partOf hlt).2 hr
  obtain ⟨hp₁, hp₂⟩ := transfers_parents c (boards st.S vs) (spawnCreate st.S c (s.at st.S.P.length))
  have hE : st'.S = yieldEff (transfersEff c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs)) ps st.S.nF := by
    rw [hS]
    cases hb : boards st.S vs with
    | nil => rw [hb] at hvb; cases hvb
    | cons b bs => rfl
  have hc₀ : corr (spawnCreate st.S c (s.at st.S.P.length)).P v.2.1 (st.S.P.length + v.2.2) r = some r' := by
    rw [hE] at hc
    rw [← corr_congr hp₁ hp₂]; exact hc
  have hF := phases_ferry (V := st.V) htr hb₁ hb₂ hsund (fun b hb q hq => ite_eq_left (newLeaf b hb q hq)) _ hvb r r' hr₀ hc₀
  have hget : ∀ {j : Nat} {y : Authority}, st.S.A[j]? = some y → (spawnCreate st.S c (s.at st.S.P.length)).A[j]? = some y := fun {j y} hy => by
    show (mapI _ 0 st.S.A ++ _)[j]? = _
    rw [List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, hy]; simp
  have hDr : (spawnCreate st.S c (s.at st.S.P.length)).D r = st.S.D r := ite_eq_right (Nat.not_le.2 hlt)
  refine ⟨fun j y hy hh => ?_, fun q pl hpl ho => ?_, ⟨fun x => ?_, ?_⟩, fun hlf => ?_⟩
  · obtain ⟨z, hz, hu', hh'⟩ := hF.holds j y (hget hy) hh
    refine ⟨z, ?_, hu', hh'⟩
    have hjp : j ∉ ps := fun hj => by
      have := hl.params j hj
      rw [show (st.S.view c).A[j]? = some y from hy] at this
      have := this.2.1; rw [hh] at this; cases this
    rw [hE, SyncInitAux.yield_get, hz]; simp [TransferPreserveAux.yieldF, hjp]
  · obtain ⟨pl', h₁, h₂⟩ := hF.owns q pl (by show (st.S.P ++ _)[q]? = _; rw [List.getElem?_append_left (lt_of_getElem? hpl)]; exact hpl) ho
    exact ⟨pl', by rw [hE]; exact h₁, h₂⟩
  · rw [hE, ← hDr]; exact hF.deps.1 x
  · rw [hE]; exact hF.deps.2
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hF.leaf ((hx.leaf hlt).2 hlf)
    exact ⟨by rw [hE]; exact h₁, by rw [hV]; exact h₂, by rw [hE]; exact h₃, by rw [hV]; exact h₄⟩

/-- The phases of a legal creation have the shapes of its values (S1 §63.2; S2 C5.2). -/
theorem phases_shape {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → ∀ v ∈ vs, SameShape T.P v.1 v.2
  | [], _, _, _, hv => by cases hv
  | u :: vs, T, ⟨hp, hrest⟩, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hp.sameShape
    · have h := phases_shape (T := transferEffC T c u.1 u.2) hrest v hv
      have hl : (transferEffC T c u.1 u.2).P.length = T.P.length := transfer_len T.flat u.1 u.2
      have hpp : parentOf (transferEffC T c u.1 u.2).P = parentOf T.P := transfer_parentOf T.flat u.1 u.2
      have hk : ∀ x, kids (transferEffC T c u.1 u.2).P x = kids T.P x := fun x => by unfold kids; rw [hl, hpp]
      have hpart : ∀ {a b}, partOf (transferEffC T c u.1 u.2).P a b ↔ partOf T.P a b := fun {a b} => transfer_partOf T.flat u.1 u.2 a b
      unfold SameShape at h ⊢
      simpa only [hl, hk, hpart, corr_congr hl hpp] using h

/-- After a legal creation each source has the shape of its destination, in the state that it gives (S1 §63.2; S2 C5.2). -/
theorem launch_shape (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') {v : Nat × Nat × Nat} (hv : v ∈ vs) : SameShape st'.S.P v.2.1 (st.S.P.length + v.2.2) := by
  have hpre : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).1
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  obtain ⟨fin, htr⟩ := hpre.loaded.transfers
  obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
  have h := phases_shape htr _ (List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv)
  have hk₀ : ∀ x, kids st'.S.P x = kids (spawnCreate st.S c (s.at st.S.P.length)).P x := fun x => by unfold kids; rw [hS, hp₁, hp₂]; rfl
  have hl : st'.S.P.length = (spawnCreate st.S c (s.at st.S.P.length)).P.length := by rw [hS]; exact hp₁
  have hpp : parentOf st'.S.P = parentOf (spawnCreate st.S c (s.at st.S.P.length)).P := by rw [hS]; exact hp₂
  have hpart : ∀ {a b}, partOf st'.S.P a b ↔ partOf (spawnCreate st.S c (s.at st.S.P.length)).P a b := fun {a b} => by unfold partOf; rw [hl, hpp]
  unfold SameShape at h ⊢
  simpa only [hl, hk₀, hpart, corr_congr hl hpp] using h

/-- **A duty goes with its value into the new frame** (B2.3.2; B5.6.4; B7.5): it is due at the part of the destination exactly when it was at the part of the source; the creation discharges none, and makes none. -/
theorem launch_duty (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hT : ByContents Θ) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (hold : ∀ v ∈ vs, v.2.1 < st.S.P.length) (hroot : ∀ v ∈ vs, ∀ v' ∈ vs, v ≠ v' → v.2.2 ≠ v'.2.2) (hnd : vs.Nodup)
    {v : Nat × Nat × Nat} (hv : v ∈ vs) (hu₀ : st.S.flat.Usable v.2.1) (hu₁ : st'.S.flat.Usable (st.S.P.length + v.2.2)) {r r' : Nat} (hr : partOf st.S.P r v.2.1) (hc : corr st'.S.P v.2.1 (st.S.P.length + v.2.2) r = some r') : Owing Θ st r ↔ Owing Θ st' r' := by
  have hpre : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).1
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  obtain ⟨fin, htr⟩ := hpre.loaded.transfers
  obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
  have hw : WF3 st'.S.flat := hk'.1.1.2
  have he := succ_extends hs
  have hd : st.S.P.length + v.2.2 < st'.S.P.length := hu₁.lt
  have hsh : SameShape st'.S.P v.2.1 (st.S.P.length + v.2.2) := launch_shape hs hv
  have hreg : region st'.S r = region st.S r := he.region_eq hr.1
  have hr₀ : partOf st'.S.P r v.2.1 := (he.partOf hr.1).2 hr
  have hr' : partOf st'.S.P r' (st.S.P.length + v.2.2) := corr_partOf (s := st'.S.flat) hw hd _ _ _ (Nat.lt_succ_self _) hc
  have hu : st.S.flat.Usable r := usable_of_partOf hk.1.1.2 _ _ _ (Nat.lt_succ_self _) hr hu₀
  have hu' : st'.S.flat.Usable r' := usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr' hu₁
  have hin : ∀ {l}, l ∈ region st'.S r → l ∈ region st'.S v.2.1 := fun hl => footprint_sub (s := st'.S.flat) hw hr₀ hl
  have hcorr : ∀ l ∈ region st'.S r, ∃ l', corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l = some l' := fun l hl => by
    have := hsh.1 l (List.mem_range.2 (mem_footprint.1 hl).1) (mem_footprint.1 (hin hl)).2.2
    cases hc : corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l with
    | none => rw [hc] at this; exact this.elim
    | some r' => exact ⟨r', rfl⟩
  let φ : Nat → Nat := fun l => (corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l).getD 0
  have hφ : ∀ l ∈ region st'.S r, corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l = some (φ l) := fun l hl => by obtain ⟨l', h⟩ := hcorr l hl; show _ = some ((corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l).getD 0); rw [h]; rfl
  have hperm : ((region st'.S r).map φ).Perm (region st'.S r') := by
    refine (List.perm_ext_iff_of_nodup ?_ (region_nodup _ _)).2 fun l' => ?_
    · refine List.pairwise_map.2 ((region_nodup _ _).imp_of_mem fun {l q} hl hq hne e => hne ?_)
      exact SyncInitAux.corr_inj (t := st'.S.flat) hw hd (l + q + 1) l q (by omega) (by omega) (hφ l hl) (e ▸ hφ q hq) (mem_footprint.1 (hin hl)).2.2 (mem_footprint.1 (hin hq)).2.2
    · rw [List.mem_map]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨h₁, h₂⟩ := SyncInitAux.corr_leaf' (t := st'.S.flat) hw hd hsh (hin hl) (hφ l hl)
        refine mem_footprint.2 ⟨(mem_footprint.1 h₁).1, h₂, ?_⟩
        exact (corr_parts (s := st'.S.flat) hw hd hr₀ hc _ l _ (Nat.lt_succ_self _) (mem_footprint.1 (hin hl)).2.2 (hφ l hl)).1 (mem_footprint.1 hl).2.2
      · intro hl'
        obtain ⟨l, e⟩ := sourceOf_dst (S := st'.S) hw hsh hd (footprint_sub (s := st'.S.flat) hw hr' hl')
        obtain ⟨h₁, h₂⟩ := sourceOf_some e
        have hl : l ∈ region st'.S r := mem_footprint.2 ⟨(mem_footprint.1 h₁).1, (mem_footprint.1 h₁).2.1,
          (corr_parts (s := st'.S.flat) hw hd hr₀ hc _ l l' (Nat.lt_succ_self _) (mem_footprint.1 h₁).2.2 h₂).2 (mem_footprint.1 hl').2.2⟩
        exact ⟨l, hl, by show (corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l).getD 0 = l'; rw [h₂]; rfl⟩
  have hF := (launch_ferries hk hs hold hroot hnd).2 v hv
  have hcont : ∀ l ∈ region st'.S r, st'.V (φ l) = st.V l := fun l hl => by
    have hl₀ : l ∈ region st.S r := by rw [← hreg]; exact hl
    exact ((hF l (φ l) (SyncInitAux.partOf_trans (t := st.S.flat) hk.1.1.2 (mem_footprint.1 hl₀).2.2 hr) (hφ l hl)).leaf (mem_footprint.1 hl₀).2.1).2.1
  have hsame : (((region st.S r).map fun l => (l, st.V l)).map (·.2)).Perm (((region st'.S r').map fun l => (l, st'.V l)).map (·.2)) := by
    rw [List.map_map, List.map_map, ← hreg]
    refine (List.Perm.of_eq ?_).trans (hperm.map st'.V)
    rw [List.map_map]
    exact List.map_congr_left fun l hl => (hcont l hl).symm
  unfold Owing
  constructor
  · rintro ⟨-, c', k, h⟩; exact ⟨hu', c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).2 h')⟩
  · rintro ⟨-, c', k, h⟩; exact ⟨hu, c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).1 h')⟩

end

end Ern.ControlFlow
