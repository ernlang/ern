import Ern.ControlFlow.Sourcing

/-!
# The ordinary contents and their sources (B1.4.2–8; B3.9.2; B7.28–30; B8.4, point 5; P36, `VCoherent`; S2 C27, C36, C44–C46)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.4.2–8, B3.9.2, B7.28–30, B8.4 and Appendix A, P36. After the safety of the events, and without the justification of any value, the content that the machine gives to an ordinary read is the one that the graph gives.

* `Records.content_earlier`: two operations of two contexts that concern the content of one leaf, one of which uses `Modify`, are in the order of the history: the source of a transfer and an O12 are among them, that no conflict of S2 C30 shows;
* `read_present`, `write_content`, `empties_none`: the content of each component of an O4 and of a C5 is there; a write leaves its value; a source has no content after;
* `Resets`: the events that act on a content; `Supplies`, `Sourced`: the source of an ordinary read, unique and the last one for `hb`;
* `coherent`, `adequate`: **the contents and the graph agree**, on each element of `Exec_type(P)`.

The observations of the leaves of the classes `Synchronized` and `Atomic` have their own obligations: an eligible source (`Justified`), and an `rf` source with its value (S2 C34.1); `valued` gives their validity, and `typed` observations alone give none of the two. No content of these leaves is in `V`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-- The mode that a request uses does not depend on the renaming (B1.5). -/
theorem Demand.exerts_over {d : Demand Θ} {φ : Relabel} {l : Nat} : (d.over φ).exerts Θ l = d.exerts Θ l := by
  cases d with
  | mutex op => cases op <;> rfl
  | _ => rfl

/-- The request accesses the leaf, or it is the O12 of a place that has it, which ends its value and has no access (S1 §69; S2 C27). -/
def Demand.Concerns (st : Shared) (d : Demand Θ) (l : Nat) : Prop := d.Touches st l ∨ ∃ p, d = .endV p ∧ l ∈ region st.S p

/-- The request uses `Modify` on the leaf that it concerns (S1 §69.1; S2 C42, C43). -/
def Demand.Commands (Θ : Contracts) (d : Demand Θ) (l : Nat) : Prop := d.exerts Θ l = .modify ∨ ∃ p, d = .endV p

/-- **The context of a pending request has a capability on each existing leaf that the request concerns**, and `Modify` if it uses it (S2 C22.6, C42, C43): the O12 included. -/
theorem Soundly.grips {σ : Config (Ctl Θ Empty)} (h : Soundly Γ P B σ) {c l : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (ht : d.Concerns σ.st l) (hlt : l < σ.st.S.P.length) :
    cap σ.st.S σ.st.L.reg c l ≠ none ∧ (d.Commands Θ l → cap σ.st.S σ.st.L.reg c l = some .modify) := by
  rcases ht with ht | ⟨p, rfl, hl⟩
  · have hh := h.holds hq hr ht hlt
    refine ⟨Allows.ne_none hh, fun hm => ?_⟩
    rcases hm with hm | ⟨p, rfl⟩
    · rw [hm] at hh; exact ConcurrencyModel.allows_modify hh
    · exact ht.elim
  · obtain ⟨hl', hf⟩ := h.legal c q _ hq hr
    have hh := grasps_cap (m := .modify) h.kernel h.content.heldAtLeaf hl' hf (l := l) hl
    exact ⟨Allows.ne_none hh, fun _ => ConcurrencyModel.allows_modify hh⟩

/-- **Two operations of two contexts that concern the content of one leaf are in the order of the history, if one of them uses `Modify`** (B7.22; B7.26–30; S1 §69; S2 C42–C46): a reading, a write, the source of a transfer, or an O12, that no conflict of S2 C30 shows. -/
theorem Records.content_earlier {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {i j l : Nat} {x y : Happening Θ} (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hij : i < j)
    (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hne : x.source.1 ≠ y.source.1) (htx : x.source.2.1.Concerns (cfg i).st l) (hty : y.source.2.1.Concerns (cfg j).st l) (hl : l < (cfg (i + 1)).st.S.P.length) (hm : x.source.2.1.Commands Θ l ∨ y.source.2.1.Commands Θ l) :
    Earlier (doer acts more) (annals cfg acts more) i j := by
  refine Classical.byContradiction fun hn => ?_
  have hu := h.unrolled hA.contract ht
  have asks : ∀ {z : Happening Θ} {st : Shared}, z.source.2.1.Concerns st l → ¬ z.Opens := fun hz ho => by
    rw [ho.request] at hz; rcases hz with h | ⟨p, h, -⟩
    · exact h
    · cases h
  have hox := asks htx
  have hoy := asks hty
  obtain ⟨φ, R, σ, hf, hT, har, hR, -⟩ := h.faces hA hB hbl ht hij hx hy hne hn
  obtain ⟨-, wi, q₀, hq₀, hr₀⟩ := h.pending hA.contract ht hx
  obtain ⟨-, wj, qy, hqy, -⟩ := h.pending hA.contract ht hy
  obtain ⟨q₁, -, hq₁, hr₁⟩ := hf.first
  obtain ⟨q₂, -, hq₂, hr₂⟩ := hf.second
  have hsi := (hu.arrives i).soundly hA hB
  have hsj := (hu.arrives j).soundly hA hB
  have hlj : l < (cfg j).st.S.P.length := Nat.lt_of_lt_of_le hl (hu.widens (Nat.succ_le_of_lt hij)).len
  have hli : l < (cfg i).st.S.P.length := hu.remaining hn hl ((hR l).1 (by
    rcases hty with hty | ⟨p, e, hp⟩
    · exact hty.remains hT hsj.kernel hf.inside hlj (h.shaped hA hB ht hy)
    · have hin := hf.inside; rw [e] at hin; exact hT.region_mem hin hp))
  have hC : 2 ≤ (cfg i).st.S.C.length := hu.crowded hA hB hij wi wj ⟨_, hq₀⟩ ⟨_, hqy⟩ hne hn
  have hnm := hsi.names hA hB hC hq₀ hr₀
  have t₁ : x.source.2.1.Concerns σ.st l := by
    rcases htx with htx | ⟨p, e, hp⟩
    · exact .inl (htx.grow hf.extends_ hnm hli fun ps s vs e => ⟨h.shaped hA hB ht hx ps s vs e, hf.sound.shaped hq₁ hr₁ ps s vs e⟩).1
    · rw [e] at hnm; exact .inr ⟨p, e, by rw [show region σ.st.S p = _ from hf.extends_.region_eq hnm]; exact hp⟩
  have t₂ : (y.source.2.1.over φ).Concerns σ.st l := by
    rcases hty with hty | ⟨p, e, hp⟩
    · have := (hty.image hT hsj.kernel hf.inside hlj (h.shaped hA hB ht hy) (hf.sound.shaped hq₂ hr₂)).1
      rw [hf.fixed l hli] at this; exact .inl this
    · have hin := hf.inside
      rw [e] at hin ⊢
      refine .inr ⟨φ.place p, rfl, ?_⟩
      rw [hf.regions p hin]
      exact List.mem_map.2 ⟨l, hp, hf.fixed l hli⟩
  have hlt := Nat.lt_of_lt_of_le hli hf.extends_.len
  obtain ⟨g₁, g₂⟩ := hf.sound.grips hq₁ hr₁ t₁ hlt
  obtain ⟨g₃, g₄⟩ := hf.sound.grips hq₂ hr₂ t₂ hlt
  refine no_rival hf.sound.kernel hf.sound.confined hne ⟨g₁, g₃, hm.elim (fun h' => .inl (g₂ h')) fun h' => .inr (.inl (g₄ ?_))⟩
  rcases h' with h' | ⟨p, e⟩
  · exact .inl (by rw [Demand.exerts_over]; exact h')
  · exact .inr ⟨φ.place p, by rw [e]; rfl⟩

/-! ## The contents of the transfers (B1.4.5; B3.9.1; B7.5, phase 2) -/

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- A source of a list of transfers into a new storage is initialized before the list (S2 C5, item 1). -/
theorem sources_init {k : K} {fin : S3} {N : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → (∀ v ∈ vs, N ≤ v.2) → ∀ v ∈ vs, ∀ l ∈ footprint T.P v.1, l < N → T.I l = .init
  | v :: vs, T, ⟨hp, hrest⟩, hN, w, hw, l, hl, hlt => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hp.srcInit l hl
    · have h := sources_init hrest (fun y hy => hN y (.tail _ hy)) w hw l (by rw [show footprint (transferEffC T c v.1 v.2).P w.1 = _ from transfer_footprint T.flat v.1 v.2 w.1]; exact hl) hlt
      have h : (if l ∈ footprint T.P v.2 then InitSt.init else if l ∈ footprint T.P v.1 then .moved else T.I l) = .init := h
      rw [ite_eq_right fun h => by have := Frames.partOf_le (mem_footprint.1 h).2.2; have := hN v (.head _); omega] at h
      split at h
      · cases h
      · exact h

/-- **What an operation reads of an ordinary leaf is there** (B1.4.5–8; B3.9.1): in an ordinary read, and in each component of an O4 and of a C5, whose sources are initialized. -/
theorem read_present (hk : KInvCA st.S) (hi : ContentInv Θ st) (hs : Succ c d st o w st') (hold : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, v.2.1 < st.S.P.length) {l v : Nat} (hm : Trait.read l v ∈ (ρ.beat c st st' d o).all) (ho : Ordinary Θ l) : ∃ x, st.V l = some x := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hc := hs.2.1.2
  have hw : WF3 st.S.flat := hk.1.1.2
  -- an initialized leaf has a content
  have there : isLeaf st.S.P l → st.S.flat.Usable l → st.S.I l = .init → ∃ x, st.V l = some x := fun h₁ h₂ h₃ => Option.ne_none_iff_exists'.1 ((hi.stored.vInvO l).2 ⟨h₁, h₂, h₃, ho⟩)
  have read : ∀ {p : Nat}, (∀ l ∈ region st.S p, Ordinary Θ l → OptP (st.V l) (fun v => Θ.Valid l v) False) → l ∈ region st.S p → ∃ x, st.V l = some x := fun h hl => by
    have := h l hl ho
    cases hv : st.V l with
    | none => rw [hv] at this; exact this.elim
    | some x => exact ⟨x, rfl⟩
  have copied : ∀ {Q : List Place} {V : Content} {src dst : Nat}, Trait.read l v ∈ copies Q V src dst → l ∈ footprint Q src := fun h => by
    obtain ⟨l₀, hl₀, h⟩ := List.mem_flatMap.1 h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> cases h; exact hl₀
    · cases h
  have no : ∀ {ls : List Trait}, (∀ x ∈ ls, x.leaf = none) → Trait.read l v ∈ ls → ∃ x, st.V l = some x := fun h hm => absurd (h _ hm) nofun
  cases d with
  | readV a p | follow a p x =>
    cases o with
    | content vs =>
      have hm := (Beat.of_mem (Beat.mem_on.1 hm)).resolve_right nofun
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      cases e; exact read hc.2.2.2 hy
    | _ => exact no (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm
  | transfer a src a' dst =>
    have hl := copied ((Beat.of_mem ((Realization.transfer_mem hm).resolve_right nofun)).resolve_right nofun)
    have hcv := transferPre_conveys hpre
    exact there (mem_footprint.1 hl).2.1 (usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hl).2.2 (PreservationAux.view_usable_flat hcv.live hcv.srcUsable)) (hcv.srcInit l hl)
  | launch ps s vs =>
    rcases List.mem_append.1 ((Realization.launch_mem hm).resolve_right nofun) with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
      · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
        have hl := copied h
        have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
        have hvb : (x.2.1, st.S.P.length + x.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hx
        obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
        have hl₁ : l ∈ region (Placing st.S (s.at st.S.P.length)) x.2.1 := by
          rw [hS] at hl
          have hl : l ∈ footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P x.2.1 := hl
          rwa [footprint_congr hp₁ hp₂] at hl
        have hlo : l ∈ region st.S x.2.1 := by rwa [placing_old hp.loaded.locals (hold ps s vs rfl x hx)] at hl₁
        have hlt := (mem_footprint.1 hlo).1
        obtain ⟨fin, htr⟩ := hp.loaded.transfers
        obtain ⟨hb₁, hb₂⟩ := hp.loaded.base hk
        have hu := (phases_usable htr hb₁ hb₂ _ hvb).1
        have hui := created_back hk hp.loaded.live (usable_of_partOf hb₁.2.1 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hl₁).2.2 hu) hlt
        have hin := sources_init (N := st.S.P.length) htr (fun w hw => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hw; exact Nat.le_add_right _ _) _ hvb l hl₁ hlt
        have hin : (if st.S.P.length ≤ l then InitSt.uninit else st.S.I l) = .init := hin
        rw [ite_eq_right (Nat.not_le.2 hlt)] at hin
        exact there (mem_footprint.1 hlo).2.1 hui hin
    · cases List.mem_singleton.1 h
  | write a p vs => obtain ⟨y, -, e⟩ := List.mem_map.1 ((Beat.of_mem (Beat.mem_on.1 hm)).resolve_right nofun); cases e
  | store a p ord vs =>
    have hm := (Beat.of_mem hm).resolve_right nofun
    rcases List.mem_append.1 hm with h | h <;> · obtain ⟨y, -, e⟩ := List.mem_map.1 h; unfold stores at e; split at e <;> cases e
  | install x a p => rcases Realization.install_mem.1 hm with h | h <;> cases h
  | observe | rmw | cas =>
    exfalso
    cases o <;> first | (cases List.mem_singleton.1 hm; done) | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> have := List.mem_singleton.1 hm <;> first | (cases this; done) | (split at this <;> cases this))
  | mutex op =>
    exfalso
    cases op <;> · unfold Realization.beat at hm; dsimp only at hm; split at hm <;> simp [Beat.all] at hm
  | endV | free | exit | bootExit => exact no (fun x hx => by rcases List.mem_append.1 hx with h | h <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl) | (cases List.mem_singleton.1 h; rfl)) (show _ ∈ shuts st st' ++ [.loss] from hm)
  | alloc | enter | bootEnter => exact no (fun x hx => by rcases List.mem_append.1 hx with h | h <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl) | (cases List.mem_singleton.1 h; rfl)) (show _ ∈ opens st st' ++ [.loss] from hm)
  | finish =>
    exact no (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl) (show _ ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm)
  | join e => cases List.mem_singleton.1 (show _ ∈ [Trait.role (.join e)] from hm)
  | _ => cases List.mem_singleton.1 hm

/-- **The destinations of a list of transfers into a new storage are distinct** (S2 C5, item 2): a filled one is not free any more. -/
theorem targets_distinct {k : K} {fin : S3} {N : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) → (∀ v ∈ vs, N ≤ v.2) → (∀ v ∈ vs, ∀ l ∈ footprint T.P v.1, l < N) → (vs.map (·.2)).Nodup
  | [], _, _, _, _, _, _ => .nil
  | v :: vs, T, ⟨hp, hrest⟩, hk, hown, hN, hlt => by
    have hreg : ∀ q, footprint (transferEffC T c v.1 v.2).P q = footprint T.P q := fun q => transfer_footprint T.flat v.1 v.2 q
    have stays : ∀ {us : List (Nat × Nat)} {U : SC} {l : Nat}, ValTransfersPre k fin c U us → (∀ u ∈ us, ∀ l ∈ footprint U.P u.1, l < N) → U.I l = .init → N ≤ l → ∀ u ∈ us, l ∉ footprint U.P u.2 := by
      intro us
      induction us with
      | nil => exact fun _ _ _ _ u hu => by cases hu
      | cons u us ih =>
        intro U l ⟨h₁, h₂⟩ hs hl hge x hx hm
        rcases List.mem_cons.1 hx with rfl | hx
        · have := h₁.dstUninit l hm; rw [show (U.view c).I l = U.I l from rfl, hl] at this; cases this
        · have hr : ∀ q, footprint (transferEffC U c u.1 u.2).P q = footprint U.P q := fun q => transfer_footprint U.flat u.1 u.2 q
          refine ih (U := transferEffC U c u.1 u.2) h₂ (fun y hy l hl => hs y (.tail _ hy) l (by rwa [hr] at hl)) ?_ hge x hx (by rw [hr]; exact hm)
          show (if l ∈ footprint U.P u.2 then InitSt.init else if l ∈ footprint U.P u.1 then .moved else U.I l) = _
          split
          · rfl
          · rw [ite_eq_right fun h => by have := hs u (.head _) l h; omega]; exact hl
    refine List.nodup_cons.2 ⟨fun h => ?_, targets_distinct hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (fun w hw => hN w (.tail _ hw)) fun w hw l hl => hlt w (.tail _ hw) l (by rwa [hreg] at hl)⟩
    obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    have hdl : v.2 < T.P.length := (PreservationAux.view_usable_flat (SC.live_of_hasRight hp.srcRight) hp.dstUsable).lt
    obtain ⟨l, hl⟩ := exists_mem_footprint (s := T.flat) hk.2.1 _ v.2 (Nat.lt_succ_self _) hdl
    have hge := Nat.le_trans (hN v (.head _)) (Frames.partOf_le (mem_footprint.1 hl).2.2)
    refine stays (U := transferEffC T c v.1 v.2) hrest (fun y hy l hl => hlt y (.tail _ hy) l (by rwa [hreg] at hl)) ?_ hge w hw (by rw [hreg, e]; exact hl)
    exact ite_eq_left hl

/-- `launch_ferries` for each legal creation (S2 C5): its destinations are distinct. -/
theorem launch_carries {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (hold : ∀ v ∈ vs, v.2.1 < st.S.P.length) {v : Nat × Nat × Nat} (hv : v ∈ vs) {r r' : Nat} (hr : partOf st.S.P r v.2.1) (hc : corr st'.S.P v.2.1 (st.S.P.length + v.2.2) r = some r') :
    Ferried st.S st'.S st.V st'.V r r' := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
  obtain ⟨fin, htr⟩ := hp.loaded.transfers
  obtain ⟨hb₁, hb₂⟩ := hp.loaded.base hk
  have hnd := targets_distinct (N := st.S.P.length) htr hb₁ hb₂ (fun w hw => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hw; exact Nat.le_add_right _ _) fun w hw l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    have hl : l ∈ region (Placing st.S (s.at st.S.P.length)) y.2.1 := hl
    rw [placing_old hp.loaded.locals (hold y hy)] at hl; exact (mem_footprint.1 hl).1
  have hpw : vs.Pairwise fun a b => a.2.2 ≠ b.2.2 := by
    have : (boards st.S vs).map (·.2) = vs.map fun v => st.S.P.length + v.2.2 := by simp [boards, Function.comp_def]
    rw [this] at hnd
    exact (List.pairwise_map.1 hnd).imp fun h e => h (by rw [e])
  refine (launch_ferries hk hs hold (fun a ha b hb hne e => ?_) (hpw.imp fun h e => h (by rw [e]))).2 v hv r r' hr hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact List.pairwise_iff_getElem.1 hpw i j hi hj hij e
  · exact hne rfl
  · exact List.pairwise_iff_getElem.1 hpw j i hj hi hij e.symm

/-- **A write leaves its value** (B1.4.2–5; B3.9.1; B7.5): the content of an ordinary leaf after an operation is the value of its write event, those of an O4, of an O8 and of a C5 included. -/
theorem write_content (hk : KInvCA st.S) (hi : ContentInv Θ st) (hs : Succ c d st o w st') (hold : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, v.2.1 < st.S.P.length) {l v : Nat} (hm : Trait.write l v ∈ (ρ.beat c st st' d o).all) (ho : Ordinary Θ l) : st'.V l = some v := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hc := hs.2.1.2
  have hw : WF3 st.S.flat := hk.1.1.2
  have hV := hs.2.2.2.1
  have set : ∀ {p : Nat} {vs : List Nat}, WriteOK (Θ := Θ) st.S (region st.S p) vs → l ∈ region st.S p → v = (assoc (region st.S p) vs l).getD 0 → setContents Θ st.V (region st.S p) vs l = some v := fun {p vs} h hl e => by
    rw [(setContents_eq h.1 l).1 hl ho, e]
    obtain ⟨u, hu⟩ := assoc_some h.1 hl; rw [hu]; rfl
  -- a copy
  have copied : ∀ {Q : List Place} {V : Content} {src dst : Nat}, Trait.write l v ∈ copies Q V src dst → ∃ l₀, l₀ ∈ footprint Q src ∧ corr Q src dst l₀ = some l ∧ v = (V l₀).getD 0 ∧ Trait.read l₀ ((V l₀).getD 0) ∈ copies Q V src dst := fun h => by
    obtain ⟨l₀, hl₀, h'⟩ := List.mem_flatMap.1 h
    split at h'
    · rename_i l' hcr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with e | e <;> cases e
      exact ⟨l₀, hl₀, hcr, rfl, List.mem_flatMap.2 ⟨l₀, hl₀, by rw [hcr]; exact .head _⟩⟩
    · cases h'
  have no : ∀ {ls : List Trait}, (∀ x ∈ ls, ∀ l v, x ≠ .write l v) → Trait.write l v ∈ ls → st'.V l = some v := fun h hm => absurd rfl (h _ hm l v)
  cases d with
  | write a p vs =>
    obtain ⟨y, hy, e⟩ := List.mem_map.1 ((Beat.of_mem (Beat.mem_on.1 hm)).resolve_right nofun)
    cases e; rw [hV]; exact set hc.2.2 hy rfl
  | store a p ord vs =>
    have hm := (Beat.of_mem hm).resolve_right nofun
    rcases List.mem_append.1 hm with h | h <;> · obtain ⟨y, hy, e⟩ := List.mem_map.1 h; unfold stores at e; split at e <;> cases e; rw [hV]; exact set hc.2.2 (List.mem_filter.1 hy).1 rfl
  | install x a p =>
    rcases Realization.install_mem.1 hm with h | h <;> cases h
    rw [hV]
    show setContents Θ st.V [l] [Θ.repr x] l = _
    rw [(setContents_eq (ls := [l]) (vs := [Θ.repr x]) rfl l).1 (.head _) ho]; simp [assoc]
  | transfer a src a' dst =>
    have hm' := hm
    obtain ⟨l₀, hl₀, hcr, hv, hrd⟩ := copied ((Beat.of_mem ((Realization.transfer_mem hm).resolve_right nofun)).resolve_right nofun)
    have ho₀ : Ordinary Θ l₀ := Classical.byContradiction fun hn => by
      have := (show HXfer Θ st.S.P src dst from hc.1) l₀ hl₀
      rw [hcr] at this; exact this.1.1 hn ho
    obtain ⟨x, hx⟩ := read_present (ρ := ρ) hk hi hs hold (Realization.transfer_in (Beat.mem_of hrd)) ho₀
    have hcv := transferPre_conveys hpre
    rw [hV, hv, conveyed_some hx]
    show moveContents st.S src dst st.V l = _
    unfold moveContents
    rw [sourceOf_corr hw (PreservationAux.view_usable_flat hcv.live hcv.dstUsable).lt hl₀ hcr]
    exact hx
  | launch ps s vs =>
    rcases List.mem_append.1 ((Realization.launch_mem hm).resolve_right nofun) with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
      · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
        obtain ⟨l₀, hl₀, hcr, hv, hrd⟩ := copied h
        have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
        obtain ⟨fin, htr⟩ := hp.loaded.transfers
        have hxt := succ_extends hs
        have hold := hold ps s vs rfl
        obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
        have hlo : l₀ ∈ footprint st.S.P x.2.1 := (hxt.footprint (hold x hx) l₀).1 hl₀
        have ho₀ : Ordinary Θ l₀ := Classical.byContradiction fun hn => by
          have hvb : (x.2.1, st.S.P.length + x.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hx
          have hl₁ : l₀ ∈ footprint (spawnCreate st.S c (s.at st.S.P.length)).P x.2.1 := by
            rw [hS] at hl₀
            have hl₀ : l₀ ∈ footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P x.2.1 := hl₀
            rwa [footprint_congr hp₁ hp₂] at hl₀
          have := (show ∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2 from hc.1) _ hvb l₀ hl₁
          have hcr' : corr (spawnCreate st.S c (s.at st.S.P.length)).P x.2.1 (st.S.P.length + x.2.2) l₀ = some l := by
            rw [hS] at hcr
            have hcr : corr (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P x.2.1 (st.S.P.length + x.2.2) l₀ = some l := hcr
            rwa [corr_congr hp₁ hp₂] at hcr
          rw [hcr'] at this; exact this.1.1 hn ho
        obtain ⟨y, hy⟩ := read_present (ρ := ρ) hk hi hs (fun ps' s' vs' e => by cases e; exact hold) (l := l₀) (v := ((Demand.launch ps s vs : Demand Θ).conveyed st o l₀).getD 0) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hrd⟩)))) ho₀
        have hf := launch_carries hk hs hold hx (mem_footprint.1 hlo).2.2 hcr
        rw [(hf.leaf (mem_footprint.1 hlo).2.1).2.1, hv, conveyed_some hy, hy]; rfl
    · cases List.mem_singleton.1 h
  | mutex op =>
    exfalso
    cases op with
    | create m =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        cases (List.mem_cons.1 hm).resolve_right fun h => by cases List.mem_singleton.1 h
        replace hc : OptP (controllerAt Θ.L st.S m.2) (fun l => AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l) False := hc
        rw [hu] at hc; exact ho.1 hc.1
      · cases List.mem_singleton.1 hm
    | _ => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> simp [Beat.all] at hm
  | readV | follow =>
    exfalso
    cases o with
    | content vs => obtain ⟨y, -, e⟩ := List.mem_map.1 ((Beat.of_mem (Beat.mem_on.1 hm)).resolve_right nofun); cases e
    | _ => cases List.mem_singleton.1 hm
  | observe | rmw | cas =>
    exfalso
    cases o <;> first | (cases List.mem_singleton.1 hm; done) | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> have := List.mem_singleton.1 hm <;> first | (cases this; done) | (split at this <;> cases this))
  | endV | free | exit | bootExit => exact no (fun x hx l v => by rcases List.mem_append.1 hx with h | h <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; exact nofun) | (cases List.mem_singleton.1 h; exact nofun)) (show _ ∈ shuts st st' ++ [.loss] from hm)
  | alloc | enter | bootEnter => exact no (fun x hx l v => by rcases List.mem_append.1 hx with h | h <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; exact nofun) | (cases List.mem_singleton.1 h; exact nofun)) (show _ ∈ opens st st' ++ [.loss] from hm)
  | finish =>
    exact no (fun x hx l v => by
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; exact nofun
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact nofun) (show _ ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm)
  | join e => cases List.mem_singleton.1 (show _ ∈ [Trait.role (.join e)] from hm)
  | _ => cases List.mem_singleton.1 hm

theorem _root_.Ern.ControlFlow.Beat.of_all {ls : List Trait} : (Beat.of ls).all = ls ∨ ls = [] ∧ (Beat.of ls).all = [.marker] := by
  unfold Beat.of Beat.all
  split
  · rename_i e; exact .inr ⟨List.reverse_eq_nil_iff.1 e, rfl⟩
  · rename_i y t e; refine .inl ?_; show t.reverse ++ [y] = ls; rw [← List.reverse_reverse ls, e]; simp

/-- **An operation reads each leaf once, and writes none that it reads** (B1.4.5–8; B3.9.1; S1 §63; S2 C5): the source and the destination of a transfer are apart, and so are the sources of a creation. -/
theorem single_reads (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hold : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, v.2.1 < st.S.P.length) {l v : Nat} (hm : Trait.read l v ∈ (ρ.beat c st st' d o).all) :
    ((ρ.beat c st st' d o).all.Pairwise fun m m' => ∀ l v v', m = .read l v → m' ≠ .read l v') ∧ ∀ v', Trait.write l v' ∉ (ρ.beat c st st' d o).all := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hw : WF3 st.S.flat := hk.1.1.2
  -- the copies of one value
  have once : ∀ {Q : List Place} {V : Content} {src dst : Nat}, (copies Q V src dst).Pairwise fun m m' => ∀ l v v', m = .read l v → m' ≠ .read l v' := fun {Q V src dst} => by
    have hrd : ∀ {l₀ : Nat} {m : Trait}, m ∈ (match corr Q src dst l₀ with | some l' => [Trait.read l₀ ((V l₀).getD 0), Trait.write l' ((V l₀).getD 0)] | none => []) → ∀ l v, m = .read l v → l = l₀ := fun {l₀ m} h l v e => by
      subst e
      split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> cases h; rfl
      · cases h
    refine List.pairwise_flatMap.2 ⟨fun l₀ _ => ?_, ?_⟩
    · split
      · exact .cons (fun m hm l v v' _ e => by cases List.mem_singleton.1 hm; cases e) (.cons nofun .nil)
      · exact .nil
    · exact (List.nodup_range.filter _).imp fun hne m hm m' hm' l v v' e e' => hne ((hrd hm l v e).symm.trans (hrd hm' l v' e'))
  have src_of : ∀ {Q : List Place} {V : Content} {src dst l v : Nat}, Trait.read l v ∈ copies Q V src dst → l ∈ footprint Q src := fun h => by
    obtain ⟨l₀, hl₀, h⟩ := List.mem_flatMap.1 h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> cases h; exact hl₀
    · cases h
  have dst_of : ∀ {Q : List Place} {V : Content} {src dst l v : Nat}, Trait.write l v ∈ copies Q V src dst → ∃ l₀, corr Q src dst l₀ = some l := fun h => by
    obtain ⟨l₀, hl₀, h⟩ := List.mem_flatMap.1 h
    split at h
    · rename_i hcr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> cases h; exact ⟨_, hcr⟩
    · cases h
  cases d with
  | readV a p | follow a p x =>
    cases o with
    | content vs =>
      change (Beat.on (Trait.onUnit Θ) ((region st.S p).map fun l => Trait.read l ((assoc (region st.S p) vs l).getD 0))).all.Pairwise _ ∧ ∀ v', _ ∉ (Beat.on (Trait.onUnit Θ) ((region st.S p).map fun l => Trait.read l ((assoc (region st.S p) vs l).getD 0))).all
      rw [Beat.on_all]
      refine ⟨?_, fun v' h => ?_⟩
      · rcases Beat.of_all (ls := (region st.S p).map fun l => Trait.read l ((assoc (region st.S p) vs l).getD 0)) with h | ⟨-, h⟩ <;> rw [h]
        · exact List.pairwise_map.2 ((List.nodup_range.filter _).imp fun hne l v v' e e' => by cases e; cases e'; exact hne rfl)
        · exact .cons nofun .nil
      · obtain ⟨y, -, e⟩ := List.mem_map.1 ((Beat.of_mem h).resolve_right nofun); cases e
    | _ => cases List.mem_singleton.1 hm
  | transfer a src a' dst =>
    have hcv := transferPre_conveys hpre
    have hm := src_of ((Beat.of_mem ((Realization.transfer_mem hm).resolve_right nofun)).resolve_right nofun)
    refine ⟨?_, fun v' h => ?_⟩
    · rw [Realization.transfer_all]
      refine List.pairwise_append.2 ⟨?_, .cons nofun .nil, fun _ _ m' hm' l v v' _ e => by cases List.mem_singleton.1 hm'; cases e⟩
      rcases Beat.of_all (ls := copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst) with h | ⟨-, h⟩ <;> rw [h]
      · exact once
      · exact .cons nofun .nil
    · obtain ⟨l₀, hl₀⟩ := dst_of ((Beat.of_mem ((Realization.transfer_mem h).resolve_right nofun)).resolve_right nofun)
      exact hcv.disjoint ⟨l, hm, mem_footprint.2 ⟨(mem_footprint.1 hm).1, (mem_footprint.1 hm).2.1, corr_partOf (s := st.S.flat) hw (PreservationAux.view_usable_flat hcv.live hcv.dstUsable).lt _ _ _ (Nat.lt_succ_self _) hl₀⟩⟩
  | launch ps s vs =>
    have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
    have hold := hold ps s vs rfl
    obtain ⟨fin, htr⟩ := hp.loaded.transfers
    obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
    have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := hS
    have hxt := succ_extends hs
    have hge : ∀ v ∈ boards st.S vs, st.S.P.length ≤ v.2 := fun w hw => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hw; exact Nat.le_add_right _ _
    have hap := sources_apart htr hge fun w hw l hl => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      have hl : l ∈ region (Placing st.S (s.at st.S.P.length)) y.2.1 := hl
      rw [placing_old hp.loaded.locals (hold y hy)] at hl; exact (mem_footprint.1 hl).1
    have hap : vs.Pairwise fun v v' => ¬ overlap st'.S.P v.2.1 v'.2.1 := (List.pairwise_map.1 hap).imp fun h h' => h (by
      unfold overlap at h' ⊢
      rw [hS] at h'
      have e : ∀ p, footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P p = footprint (spawnCreate st.S c (s.at st.S.P.length)).P p := fun p => footprint_congr hp₁ hp₂ p
      rwa [e, e] at h')
    have split_ : ∀ {m : Trait}, m ∈ (ρ.beat c st st' (.launch ps s vs) o).all → (∃ l, m = .begins l) ∨ (∃ v ∈ vs, m ∈ copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ∨ m = .loss ∨ ∃ n, m = .role (.spawn n) := fun {m} h => by
      by_cases hx : m = .loss
      · exact .inr (.inr (.inl hx))
      replace h := (Realization.launch_mem h).resolve_right hx
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨y, -, e⟩ := List.mem_map.1 h; exact .inl ⟨y, e.symm⟩
        · exact .inr (.inl (List.mem_flatMap.1 h))
      · exact .inr (.inr (.inr ⟨_, List.mem_singleton.1 h⟩))
    refine ⟨?_, fun v' h => ?_⟩
    · show ((opens st st' ++ vs.flatMap fun (v : Nat × Nat × Nat) => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [Trait.loss] ++ [Trait.role (.spawn st.S.C.length)]).Pairwise _
      rw [List.append_assoc]
      refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, List.pairwise_flatMap.2 ⟨fun _ _ => once, ?_⟩, fun m hm m' _ l v v' e => ?_⟩, .cons nofun (.cons nofun .nil), fun m _ m' hm' l v v' _ e => by simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm'; rcases hm' with rfl | rfl <;> cases e⟩
      · exact List.pairwise_iff_forall_sublist.2 fun h l v v' e => by
          obtain ⟨y, -, e'⟩ := List.mem_map.1 (h.subset (.head _)); rw [e] at e'; cases e'
      · exact hap.imp fun h m hm m' hm' l v v' e e' => h ⟨l, src_of (e ▸ hm), src_of (e' ▸ hm')⟩
      · obtain ⟨y, -, e'⟩ := List.mem_map.1 hm; rw [e] at e'; cases e'
    · obtain ⟨x, hx, h₁⟩ := ((split_ hm).resolve_left nofun).resolve_right (by rintro (h | ⟨_, h⟩) <;> cases h)
      obtain ⟨x', hx', h₂⟩ := ((split_ h).resolve_left nofun).resolve_right (by rintro (h | ⟨_, h⟩) <;> cases h)
      have h₁ := (mem_footprint.1 ((hxt.footprint (hold x hx) l).1 (src_of h₁))).1
      obtain ⟨l₀, hl₀⟩ := dst_of h₂
      have := Frames.partOf_le (corr_partOf (s := st'.S.flat) hk'.1.1.2 (launch_dst hk hs hx') _ _ _ (Nat.lt_succ_self _) hl₀)
      omega
  | write a p vs => obtain ⟨y, -, e⟩ := List.mem_map.1 ((Beat.of_mem (Beat.mem_on.1 hm)).resolve_right nofun); cases e
  | store a p ord vs =>
    exfalso
    rcases List.mem_append.1 ((Beat.of_mem hm).resolve_right nofun) with h | h <;> · obtain ⟨y, -, e⟩ := List.mem_map.1 h; unfold stores at e; split at e <;> cases e
  | install x a p => rcases Realization.install_mem.1 hm with h | h <;> cases h
  | observe | rmw | cas =>
    exfalso
    cases o <;> first | (cases List.mem_singleton.1 hm; done) | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> have := List.mem_singleton.1 hm <;> first | (cases this; done) | (split at this <;> cases this))
  | mutex op =>
    exfalso
    cases op <;> · unfold Realization.beat at hm; dsimp only at hm; split at hm <;> simp [Beat.all] at hm
  | endV | free | exit | bootExit =>
    rcases List.mem_append.1 (show _ ∈ shuts st st' ++ [.loss] from hm) with h | h
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
    · cases List.mem_singleton.1 h
  | alloc | enter | bootEnter =>
    rcases List.mem_append.1 (show _ ∈ opens st st' ++ [.loss] from hm) with h | h
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
    · cases List.mem_singleton.1 h
  | finish =>
    rcases List.mem_append.1 (show _ ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm) with h | h
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
    · simp at h
  | join e => cases List.mem_singleton.1 (show _ ∈ [Trait.role (.join e)] from hm)
  | _ => cases List.mem_singleton.1 hm

/-- An operation that reads a leaf and changes its content empties it (B1.4.5; S1 §63; S2 C5): it is an O4 or a C5, and the leaf is one of its source. -/
theorem reads_emptied (hs : Succ c d st o w st') {l v : Nat} (hm : Trait.read l v ∈ (ρ.beat c st st' d o).all) (hne : st'.V l ≠ st.V l) : Empties st.S d l := by
  have hS := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hV := hs.2.2.2.1
  have src_of : ∀ {Q : List Place} {V : Content} {src dst l v : Nat}, Trait.read l v ∈ copies Q V src dst → l ∈ footprint Q src := fun h => by
    obtain ⟨l₀, hl₀, h⟩ := List.mem_flatMap.1 h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> cases h; exact hl₀
    · cases h
  have no : ∀ {ls : List Trait}, (∀ x ∈ ls, ∀ l v, x ≠ .read l v) → Trait.read l v ∈ ls → Empties st.S d l := fun h hm => absurd rfl (h _ hm l v)
  cases d with
  | readV a p | follow a p x => exact absurd (by rw [hV]; rfl) hne
  | transfer a src a' dst => exact src_of ((Beat.of_mem ((Realization.transfer_mem hm).resolve_right nofun)).resolve_right nofun)
  | launch ps s vs =>
    rcases List.mem_append.1 ((Realization.launch_mem hm).resolve_right nofun) with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
      · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
        obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
        have hl := src_of h
        rw [hS] at hl
        have hl : l ∈ footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P x.2.1 := hl
        rw [footprint_congr hp₁ hp₂] at hl
        exact ⟨_, List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hx, hl⟩
    · cases List.mem_singleton.1 h
  | write a p vs => obtain ⟨y, -, e⟩ := List.mem_map.1 ((Beat.of_mem (Beat.mem_on.1 hm)).resolve_right nofun); cases e
  | store a p ord vs =>
    exfalso
    rcases List.mem_append.1 ((Beat.of_mem hm).resolve_right nofun) with h | h <;> · obtain ⟨y, -, e⟩ := List.mem_map.1 h; unfold stores at e; split at e <;> cases e
  | install x a p => rcases Realization.install_mem.1 hm with h | h <;> cases h
  | observe | rmw | cas =>
    exfalso
    cases o <;> first | (cases List.mem_singleton.1 hm; done) | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> have := List.mem_singleton.1 hm <;> first | (cases this; done) | (split at this <;> cases this))
  | mutex op =>
    exfalso
    cases op <;> · unfold Realization.beat at hm; dsimp only at hm; split at hm <;> simp [Beat.all] at hm
  | endV | free | exit | bootExit => exact no (fun x hx l v => by rcases List.mem_append.1 hx with h | h <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; exact nofun) | (cases List.mem_singleton.1 h; exact nofun)) (show _ ∈ shuts st st' ++ [.loss] from hm)
  | alloc | enter | bootEnter => exact no (fun x hx l v => by rcases List.mem_append.1 hx with h | h <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; exact nofun) | (cases List.mem_singleton.1 h; exact nofun)) (show _ ∈ opens st st' ++ [.loss] from hm)
  | finish =>
    exact no (fun x hx l v => by
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; exact nofun
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact nofun) (show _ ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm)
  | join e => cases List.mem_singleton.1 (show _ ∈ [Trait.role (.join e)] from hm)
  | _ => cases List.mem_singleton.1 hm

/-- **What an operation empties has no content after it** (B1.4.5; B3.9.2; S1 §§63, 69): the place of an O12, the source of an O4, and those of a C5. -/
theorem empties_none (hk : KInvCA st.S) (hs : Succ c d st o w st') (hold : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, v.2.1 < st.S.P.length) {l : Nat} (he : Empties st.S d l) : st'.V l = none := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hV := hs.2.2.2.1
  cases d with
  | endV p => rw [hV]; exact ite_eq_left (.inl he)
  | transfer a src a' dst =>
    rw [hV]
    have hcv := transferPre_conveys hpre
    show moveContents st.S src dst st.V l = none
    unfold moveContents
    cases e : sourceOf st.S src dst l with
    | none => exact ite_eq_left he
    | some l₀ =>
      obtain ⟨h₁, h₂⟩ := sourceOf_some e
      exact absurd ⟨l, he, mem_footprint.2 ⟨(mem_footprint.1 he).1, (mem_footprint.1 he).2.1, corr_partOf (s := st.S.flat) hk.1.1.2 (PreservationAux.view_usable_flat hcv.live hcv.dstUsable).lt _ _ _ (Nat.lt_succ_self _) h₂⟩⟩ hcv.disjoint
  | launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
    have hlo : l ∈ region st.S x.2.1 := by rwa [placing_old hp.loaded.locals (hold ps s vs rfl x hx)] at hl
    obtain ⟨hlt, hlf, hp'⟩ := mem_footprint.1 hlo
    have hxt := succ_extends hs
    cases hc : corr st'.S.P x.2.1 (st.S.P.length + x.2.2) l with
    | some r => exact ((launch_carries hk hs (hold ps s vs rfl) hx hp' hc).leaf hlf).2.2.2
    | none =>
      have := (launch_shape hs hx).1 l (List.mem_range.2 (Nat.lt_of_lt_of_le hlt hxt.len)) ((hxt.partOf hlt).2 hp')
      rw [hc] at this; exact this.elim
  | _ => exact he.elim

end

/-! ## The events that act on a content (B1.4.5; B3.9.2; P36; S2 C27, C36) -/

/-- The sources of the values of a creation exist when it is requested (B1.5; S2 C5). -/
theorem Soundly.sources {σ : Config (Ctl Θ Empty)} (hA : Accepted Γ P) (hB : Fragment B P) (hσ : Soundly Γ P B σ) {c : Nat} {q : Ctl Θ Empty} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hq : σ.Q c = some q) (hr : request P q = some (.core (.launch ps s vs))) : ∀ v ∈ vs, v.2.1 < σ.st.S.P.length := by
  have hbg : q.phase.Begun := fun n hp => by
    obtain ⟨ph, env, pay, cur, kk, nx⟩ := q
    simp only at hp; subst hp
    simp only [request] at hr
    split at hr <;> cases hr
  have hb₀ : ∀ q, σ.Q 0 = some q → q.phase.Begun := fun q₀ hq₀ => by
    by_cases hc : c = 0
    · subst hc; cases hq.symm.trans hq₀; exact hbg
    · refine hσ.begun (fun h => ?_) hq₀
      have := Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hσ.live c).1 (by rw [hq]; nofun))
      omega
  have hsc := hσ.scope hb₀
  have := asks_inside ((hσ.seated c q hq).inside.mono (free_ids _)) hbg (fun t ht => by
    obtain ⟨h₁, h₂⟩ := hB.status t ht
    obtain ⟨h₃, h₄⟩ := hA.status t ht
    exact ⟨⟨hsc.auth _ h₁, hsc.place _ h₃⟩, hsc.auth _ h₂, hsc.place _ h₄⟩) hr
  exact fun v hv => (this.2 v hv).2

section
variable (ρ : Realization Θ) (H : Nat → Option (Happening Θ))

/-- **The event acts on the content of the leaf `l`** (B1.4.5; B3.9.2; P36, the fixing history; S2 C27, C36): it writes it; it ends its validity; it is the read by which an O4 or a C5 empties its source; or it is one of an O12 on a place that has the leaf, which has no access. The state `Moved` that a transfer leaves is the effect of its read, and no write. -/
def Resets (l : Nat) (e : (ρ.chronicle H).Ev) : Prop := (∃ v, traitAt ρ H e = some (.write l v)) ∨ traitAt ρ H e = some (.ends l) ∨ ∃ c d o st st', H e.1 = some (.done c d o st st') ∧ Empties st.S d l ∧ ((∃ v, traitAt ρ H e = some (.read l v)) ∨ ∃ p, d = .endV p)

/-- **The event `w` gives the value `v` of the leaf `l` to the event `r`** (P35; P36, `OrdAt`; S2 C44–C46): it writes this value, it comes before `r` for `hb`, and no event that acts on the content of the leaf is between them for `hb`. -/
structure Supplies (G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat) (l v : Nat) (w r : (ρ.chronicle H).Ev) : Prop where
  writes : traitAt ρ H w = some (.write l v)
  before : G.HB w r
  last : ∀ x, Resets ρ H l x → G.HB w x → ¬ G.HB x r

end

/-! ## The source of an ordinary read (B7.28–30; B8.4, point 5; P36, `VCoherent`) -/

namespace Enacted
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

theorem irrefl (E : Enacted Γ P B t cfg acts more ρ rf mo) (a : (ρ.chronicle (annals cfg acts more)).Ev) : ¬ (ρ.graph (annals cfg acts more) rf mo).HB a a := E.consistent.2.2.2.2.1 a

/-- The operation of an access event, or of an interrupted one, with what it needs. -/
theorem operated (E : Enacted Γ P B t cfg acts more ρ rf mo) {i c : Nat} {d : Demand Θ} {o : Obs} {st' : Shared} (h : Operates (annals cfg acts more) (fun i => (cfg i).st) i c d o st') : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, v.2.1 < (cfg i).st.S.P.length := fun ps s vs e => by
  have key : ∀ {x}, annals cfg acts more i = some x → x.source.2.1 = d → ∀ v ∈ vs, v.2.1 < (cfg i).st.S.P.length := fun hx hd => by
    obtain ⟨-, -, q, hq, hr⟩ := E.records.pending E.accepted.contract E.run hx fun ho => by rw [ho.request, e] at hd; cases hd
    rw [hd, e] at hr
    exact (E.sound i).sources E.accepted E.fragment hq hr
  rcases h with ⟨h, -⟩ | ⟨n, h, -⟩ <;> exact key h rfl

/-- Two events of two entries, of the contexts that act there, are in the order of the history if those of two contexts are (S2 C28; B8.4). -/
theorem follows (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} {x y : Happening Θ} (hx : annals cfg acts more a.1 = some x) (hy : annals cfg acts more b.1 = some y) (ha : (ρ.graph (annals cfg acts more) rf mo).ctx a = x.source.1) (hb : (ρ.graph (annals cfg acts more) rf mo).ctx b = y.source.1) (hab : a.1 < b.1) (hox : ¬ x.Opens) (hoy : ¬ y.Opens)
    (h : x.source.1 ≠ y.source.1 → Earlier (doer acts more) (annals cfg acts more) a.1 b.1) : (ρ.graph (annals cfg acts more) rf mo).HB a b := by
  by_cases hne : x.source.1 = y.source.1
  · exact .single (.inl ⟨by show (ρ.graph (annals cfg acts more) rf mo).ctx a = _; rw [ha, hne]; exact hb.symm, .inl hab⟩)
  · refine E.conveyed (h hne) a b (Nat.le_refl _) ?_ (Nat.le_refl _) ?_
    · rw [ha]; exact (E.records.pending E.accepted.contract E.run hx).2.1
    · rw [hb]; exact (E.records.pending E.accepted.contract E.run hy).2.1

/-- **The order of `hb` between an effect on a content and an access to it is that of the history** (P36, `OrdAt`, `EffectHandoff`; B7.28–30; S1 §69; S2 C33, C43–C47), in both directions: for the writes, the ends of the validity, the sources of the transfers, and the O12. -/
theorem ordained (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} {l v : Nat} {m : Trait} (ha : Resets ρ (annals cfg acts more) l a) (hb : traitAt ρ (annals cfg acts more) b = some m) (hm : m = .read l v ∨ m = .write l v) :
    ((ρ.chronicle (annals cfg acts more)).Before a b → (ρ.graph (annals cfg acts more) rf mo).HB a b) ∧ ((ρ.chronicle (annals cfg acts more)).Before b a → (ρ.graph (annals cfg acts more) rf mo).HB b a) := by
  have hml : m.leaf = some l := by rcases hm with rfl | rfl <;> rfl
  -- the initial writes come first
  have start : ∀ {e e' : (ρ.chronicle (annals cfg acts more)).Ev}, Opening ρ (annals cfg acts more) e → (ρ.chronicle (annals cfg acts more)).Before e' e → Opening ρ (annals cfg acts more) e' := fun {e e'} ⟨ws, st, hx⟩ h => by
    have h₀ := (E.unfolding.initial _ _ _ hx).1
    exact ⟨ws, st, by rw [show e'.1 = e.1 by rcases h with h | ⟨h, -⟩ <;> omega]; exact hx⟩
  have zero : ∀ {e}, Opening ρ (annals cfg acts more) e → (ρ.graph (annals cfg acts more) rf mo).ctx e = 0 := fun ⟨_, _, h⟩ => (E.unfolding.opens_at h).2.1
  by_cases hoa : Opening ρ (annals cfg acts more) a
  · by_cases hob : Opening ρ (annals cfg acts more) b
    · exact ⟨fun h => .single (.inl ⟨(zero hoa).trans (zero hob).symm, h⟩), fun h => .single (.inl ⟨(zero hob).trans (zero hoa).symm, h⟩)⟩
    · exact ⟨fun _ => E.opened hoa hob, fun h => absurd (start hoa h) hob⟩
  by_cases hob : Opening ρ (annals cfg acts more) b
  · exact ⟨fun h => absurd (start hob h) hoa, fun _ => E.opened hob hoa⟩
  obtain ⟨y, hy⟩ := (E.accesses (rf := rf) (mo := mo) hb hml).resolve_right hob
  have hny : ¬ y.source.2.1.Shares Θ l := fun h => by
    have h := hy.atomic.2 h
    rcases hm with rfl | rfl
    · cases (access_attrs (rf := rf) (mo := mo) hb rfl).2.1.1 h
    · cases (access_attrs (rf := rf) (mo := mo) hb rfl).2.1.1 h
  have gen : ∀ {x}, annals cfg acts more a.1 = some x → (ρ.graph (annals cfg acts more) rf mo).ctx a = x.source.1 → (a.1 < b.1 → x.source.1 ≠ y.source.1 → Earlier (doer acts more) (annals cfg acts more) a.1 b.1) → (b.1 < a.1 → y.source.1 ≠ x.source.1 → Earlier (doer acts more) (annals cfg acts more) b.1 a.1) →
      ((ρ.chronicle (annals cfg acts more)).Before a b → (ρ.graph (annals cfg acts more) rf mo).HB a b) ∧ ((ρ.chronicle (annals cfg acts more)).Before b a → (ρ.graph (annals cfg acts more) rf mo).HB b a) := fun {x} hx hc h₁ h₂ => by
    have hox : ¬ x.Opens := fun ho => hoa (by cases x <;> first | exact ⟨_, _, hx⟩ | exact ho.elim)
    constructor <;> rintro (h | ⟨h, hp⟩)
    · exact E.follows hx hy.entry hc hy.ctx h hox hy.asked (h₁ h)
    · refine .single (.inl ⟨?_, .inr ⟨h, hp⟩⟩)
      have := hy.entry; rw [← h, hx] at this; cases this
      exact hc.trans hy.ctx.symm
    · exact E.follows hy.entry hx hy.ctx hc h hy.asked hox (h₂ h)
    · refine .single (.inl ⟨?_, .inr ⟨h, hp⟩⟩)
      have := hy.entry; rw [h, hx] at this; cases this
      exact hy.ctx.trans hc.symm
  have old : ∀ {e : (ρ.chronicle (annals cfg acts more)).Ev} {x : Happening Θ} {j : Nat}, Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo e l x → e.1 < j → annals cfg acts more j ≠ none → l < (cfg (e.1 + 1)).st.S.P.length := fun hx h hj => hx.exists_ fun n c d o st st' e' => E.not_begun h hj (e' ▸ hx.entry)
  have some_ : ∀ {j : Nat} {z : Happening Θ}, annals cfg acts more j = some z → annals cfg acts more j ≠ none := fun h => by rw [h]; nofun
  rcases ha with ⟨v', ha⟩ | ha | ⟨c, d, o, st, st', hd, he, ha⟩
  · obtain ⟨x, hx⟩ := (E.accesses (rf := rf) (mo := mo) ha rfl).resolve_right hoa
    have hw := hx.writes ⟨.write, (access_attrs (rf := rf) (mo := mo) ha rfl).1, trivial⟩
    exact gen hx.entry hx.ctx
      (fun h hne => E.records.contest_earlier E.accepted E.fragment E.blind E.excludes E.run h hx.entry hy.entry hne hx.touches hy.touches (old hx h (some_ hy.entry)) (.inl hw) (.inr hny))
      (fun h hne => E.records.contest_earlier E.accepted E.fragment E.blind E.excludes E.run h hy.entry hx.entry hne hy.touches hx.touches (old hy h (some_ hx.entry)) (.inr hw) (.inl hny))
  · refine ⟨fun h => ?_, fun _ => (E.lives hb hml).2 ha⟩
    have h' := (E.within hb hml).2 a ha
    rcases h with h | ⟨h, hp⟩ <;> rcases h' with h' | ⟨h', hp'⟩ <;> omega
  · obtain ⟨rfl, rfl, -, w, hs⟩ := E.unfolding.done _ _ _ _ _ _ hd
    rcases ha with ⟨v', ha⟩ | ⟨p, rfl⟩
    · obtain ⟨x, hx⟩ := (E.accesses (rf := rf) (mo := mo) ha rfl).resolve_right hoa
      have hcm : x.source.2.1.Commands Θ l := by
        cases hd.symm.trans hx.entry
        cases d <;> first | exact he.elim | exact .inl rfl | exact .inr ⟨_, rfl⟩
      exact gen hx.entry hx.ctx
        (fun h hne => E.records.content_earlier E.accepted E.fragment E.blind E.run h hx.entry hy.entry hne (.inl hx.touches) (.inl hy.touches) (old hx h (some_ hy.entry)) (.inl hcm))
        (fun h hne => E.records.content_earlier E.accepted E.fragment E.blind E.run h hy.entry hx.entry hne (.inl hy.touches) (.inl hx.touches) (old hy h (some_ hx.entry)) (.inr hcm))
    · have hca : (ρ.graph (annals cfg acts more) rf mo).ctx a = c := by
        obtain ⟨x', hx', hk, -⟩ := Realization.event a
        cases hd.symm.trans hx'
        rw [graph_ctx (rf := rf) (mo := mo) hd hk]
        have hg := List.getElem_mem hk
        generalize (ρ.events _)[a.2.1] = z at hg
        rcases List.mem_append.1 (show z ∈ (ρ.beat c _ _ (.endV p) o).all.map (c, ·) ++ [] from hg) with hg | hg
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hg; rfl
        · cases hg
      have hl₀ : l < (cfg a.1).st.S.P.length := (mem_footprint.1 (show l ∈ footprint _ _ from he)).1
      exact gen hd hca
        (fun h hne => E.records.content_earlier E.accepted E.fragment E.blind E.run h hd hy.entry hne (.inr ⟨p, rfl, he⟩) (.inl hy.touches) (Nat.lt_of_lt_of_le hl₀ (E.unrolled.widens (Nat.le_succ _)).len) (.inl (.inr ⟨p, rfl⟩)))
        (fun h hne => E.records.content_earlier E.accepted E.fragment E.blind E.run h hy.entry hd hne (.inl hy.touches) (.inr ⟨p, rfl, he⟩) (old hy h (some_ hd)) (.inr (.inr ⟨p, rfl⟩)))

/-- Two events of a history are the same, or one is before the other. -/
theorem _root_.Ern.ControlFlow.before_cases {H : Nat → Option (Happening Θ)} (a b : (ρ.chronicle H).Ev) : a = b ∨ (ρ.chronicle H).Before a b ∨ (ρ.chronicle H).Before b a := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, k'⟩ := b
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact .inr (.inl (.inl h))
  · rcases Nat.lt_trichotomy k.1 k'.1 with h | h | h
    · exact .inr (.inl (.inr ⟨rfl, h⟩))
    · exact .inl (by rw [Fin.ext h])
    · exact .inr (.inr (.inr ⟨rfl, h⟩))
  · exact .inr (.inr (.inl h))

end Enacted

/-- **The source of an ordinary read** (B1.4.5–8; B7.28–30; Appendix A, P36, `VCoherent`): the event `b` reads the value `v` of the leaf `l`, which is the content that the machine has there.

* `fixed`: the last entry that acts on the content has the event `a`, which supplies this value; and no other event supplies any value: the source that `hb` shows is that of the machine;
* `initial`: no entry has acted on it, the content is that of the start, and no write of the leaf comes before `b` for `hb`. -/
inductive Sourced (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat) (b : (ρ.chronicle H).Ev) (l v : Nat) : Prop
  | fixed (a : (ρ.chronicle H).Ev) (hj : LastFixed ρ H s l b.1 a.1) (hw : Supplies ρ H G l v a b) (hv : (s b.1).V l = some v) (hu : ∀ w v', Supplies ρ H G l v' w b → w = a)
  | initial (hn : ∀ k, k < b.1 → ¬ FixedAt ρ H s l k) (hv : (s 0).V l = some v) (hv' : (s b.1).V l = some v) (hno : ∀ w v', traitAt ρ H w = some (.write l v') → ¬ G.HB w b)

namespace Enacted
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

/-- Each observation of an operation is one that a machine makes, the raw one or the typed one (B1.4.6–8; B1.8). -/
theorem seen (E : Enacted Γ P B t cfg acts more ρ rf mo) : ∀ i c d o st', Operates (annals cfg acts more) (fun i => (cfg i).st) i c d o st' → ∃ m, Adm m d (cfg i).st o := fun i c d o st' h => by
  rcases h with ⟨h, -⟩ | ⟨n, h, -⟩ <;> replace h : (more i).or (historyOf cfg (going acts) i) = some _ := h <;> cases hm : more i with
  | some x =>
    rw [hm] at h; cases h
    first
      | exact absurd hm (E.records.added.only _ _ _ _ _ _)
      | exact ⟨_, E.records.added.seen _ _ _ _ _ _ _ hm⟩
  | none =>
    rw [hm] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 (show historyOf cfg (going acts) i = some _ from h)
    cases a with
    | op c r o lbls new =>
      cases r with
      | ext x => exact x.elim
      | core d => cases h <;> exact ⟨_, (E.unrolled.asked ha).choose_spec.choose_spec.2.2.1⟩
    | _ => cases h

/-- What an ordinary read finds (B1.4.5–8): the content of the state is there, and it is the value of the event. -/
theorem read_value (E : Enacted Γ P B t cfg acts more ρ rf mo) {b : (ρ.chronicle (annals cfg acts more)).Ev} {l v : Nat} (hb : traitAt ρ (annals cfg acts more) b = some (.read l v)) (ho : Ordinary Θ l) : (cfg b.1).st.V l = some v := by
  rcases (trait_cases E.unfolding hb).2 with ⟨c, d, u, -, ht⟩ | ⟨c, d, o, st', w, hop, hs, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩
  · obtain ⟨y, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
  · obtain ⟨x, hx⟩ := read_present (E.sound b.1).kernel (E.sound b.1).content hs (E.operated hop) (List.mem_of_getElem? ht) ho
    rw [hx]
    exact congrArg some (read_content E.unfolding E.seen hb ho hx)
  · cases e
  · cases e

/-- The leaf of an initial write is of the class `Atomic` or `Synchronized` (B1.6): no content of `V` comes from it. -/
theorem opening_leaf (E : Enacted Γ P B t cfg acts more ρ rf mo) {a : (ρ.chronicle (annals cfg acts more)).Ev} (ho : Opening ρ (annals cfg acts more) a) {l v : Nat} (ha : traitAt ρ (annals cfg acts more) a = some (.write l v)) : ¬ Ordinary Θ l := by
  obtain ⟨ws, st, hx⟩ := ho
  obtain ⟨-, -, -, l', v', hm, -, ht⟩ := E.unfolding.opens_at (rf := rf) (mo := mo) hx
  cases ha.symm.trans ht
  cases (E.records.at_start E.accepted.contract E.run hx trivial).2.1
  exact ((E.accepted.contract.observed l).1 (by rw [(Program.mem_founds.1 hm).2]; nofun)).2.2.2

/-- Two events of one entry, one of which reads or writes without order, are those of one operation, at their positions (B7.23–25). -/
theorem together (E : Enacted Γ P B t cfg acts more ρ rf mo) {x a : (ρ.chronicle (annals cfg acts more)).Ev} (h : x.1 = a.1) {m m' : Trait} {l v : Nat} (hx : traitAt ρ (annals cfg acts more) x = some m) (ha : traitAt ρ (annals cfg acts more) a = some m') (hm : ∀ n, m ≠ .role (.start n)) (hm' : m' = .read l v ∨ m' = .write l v) (hoa : ¬ Opening ρ (annals cfg acts more) a) :
    ∃ c d o st' w, Operates (annals cfg acts more) (fun i => (cfg i).st) a.1 c d o st' ∧ Succ c d (cfg a.1).st o w st' ∧ (ρ.beat c (cfg a.1).st st' d o).all[x.2.1]? = some m ∧ (ρ.beat c (cfg a.1).st st' d o).all[a.2.1]? = some m' := by
  obtain ⟨i, k⟩ := x
  dsimp only at h; subst h
  rcases (trait_cases E.unfolding ha).2 with ⟨c, d, u, -, ht⟩ | ⟨c, d, o, st', w, hop, hs, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, h', -⟩
  · obtain ⟨y, o, e, -⟩ := ρ.loads _ _ _ _ ht; rcases hm' with e' | e' <;> cases e.symm.trans e'
  · refine ⟨c, d, o, st', w, hop, hs, ?_, ht⟩
    rcases (trait_cases E.unfolding hx).2 with ⟨c', d', u, h', -⟩ | ⟨c', d', o', s', w', hop', -, ht'⟩ | ⟨n, e⟩ | ⟨_, _, _, h', -⟩
    · rcases hop with ⟨h, -⟩ | ⟨n, h, -⟩ <;> cases h'.symm.trans h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop.unique hop'; exact ht'
    · exact absurd e (hm n)
    · rcases hop with ⟨h, -⟩ | ⟨n, h, -⟩ <;> cases h'.symm.trans h
  · rcases hm' with e' | e' <;> cases e.symm.trans e'
  · exact absurd ⟨_, _, h'⟩ hoa

/-- **No effect of an operation on a content is between it and an earlier write, or before a read, of this very operation** (B1.4.5; B3.9.1; S1 §§63, 69): it writes none that it reads, it reads each one once, and an operation that ends a value has no access. -/
theorem apart_effects (E : Enacted Γ P B t cfg acts more ρ rf mo) {x a : (ρ.chronicle (annals cfg acts more)).Ev} {l v : Nat} (h : x.1 = a.1) (hx : Resets ρ (annals cfg acts more) l x) :
    (traitAt ρ (annals cfg acts more) a = some (.read l v) → ¬ x.2.1 < a.2.1) ∧ (traitAt ρ (annals cfg acts more) a = some (.write l v) → ∃ v', traitAt ρ (annals cfg acts more) x = some (.write l v')) := by
  have kernel' : ∀ {c d o st' w}, Succ c d (cfg a.1).st o w st' → KInvCA st'.S := fun hs => lrun_kInvCA E.unfolding.disjoint (succ_trace hs).restricted.run (E.sound a.1).kernel
  by_cases hoa : Opening ρ (annals cfg acts more) a
  · -- the initial writes: each one is a write, and nothing else is there
    obtain ⟨_, _, hwa⟩ := hoa.write E.unfolding
    have hox : Opening ρ (annals cfg acts more) x := let ⟨ws, st, h'⟩ := hoa; ⟨ws, st, by rw [h]; exact h'⟩
    obtain ⟨_, _, hwx⟩ := hox.write E.unfolding
    refine ⟨fun ha => (by cases ha.symm.trans hwa), fun _ => ?_⟩
    rcases hx with hx | hx | ⟨c, d, o, st, st', hd, -⟩
    · exact hx
    · cases hx.symm.trans hwx
    · obtain ⟨_, _, h'⟩ := hox; cases hd.symm.trans h'
  -- an O12 has no access
  have quiet : ∀ {c d o st' w m}, Operates (annals cfg acts more) (fun i => (cfg i).st) a.1 c d o st' → Succ c d (cfg a.1).st o w st' → m ∈ (ρ.beat c (cfg a.1).st st' d o).all → m = .read l v ∨ m = .write l v → ∀ {c' p o' s s'}, annals cfg acts more x.1 = some (.done c' (.endV p) o' s s') → False := fun {c d o st' w m} hop hs hm hm' {c' p o' s s'} hd => by
    rw [h] at hd
    rcases hop with ⟨h', -⟩ | ⟨n, h', -⟩ <;> cases hd.symm.trans h'
    rcases List.mem_append.1 (show m ∈ shuts _ _ ++ [.loss] from hm) with h | h
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h; rcases hm' with e' | e' <;> cases e.trans e'
    · cases List.mem_singleton.1 h; rcases hm' with e' | e' <;> cases e'
  have anyway : ∀ {m m'}, traitAt ρ (annals cfg acts more) x = some m → traitAt ρ (annals cfg acts more) a = some m' → (∀ n, m ≠ .role (.start n)) → m' = .read l v ∨ m' = .write l v → ∃ c d o st' w, Operates (annals cfg acts more) (fun i => (cfg i).st) a.1 c d o st' ∧ Succ c d (cfg a.1).st o w st' ∧ (ρ.beat c (cfg a.1).st st' d o).all[x.2.1]? = some m ∧ (ρ.beat c (cfg a.1).st st' d o).all[a.2.1]? = some m' := fun h₁ h₂ h₃ h₄ => E.together h h₁ h₂ h₃ h₄ hoa
  rcases hx with ⟨v', hx⟩ | hx | ⟨c, d, o, st, st', hd, he, hx⟩
  · refine ⟨fun ha _ => ?_, fun _ => ⟨v', hx⟩⟩
    obtain ⟨c, d, o, st', w, hop, hs, h₁, h₂⟩ := anyway hx ha nofun (.inl rfl)
    exact (single_reads (E.sound a.1).kernel (kernel' hs) hs (E.operated hop) (List.mem_of_getElem? h₂)).2 v' (List.mem_of_getElem? h₁)
  · constructor
    · intro ha _
      obtain ⟨c, d, o, st', w, hop, hs, h₁, h₂⟩ := anyway hx ha nofun (.inl rfl)
      cases ((trait_validity (List.mem_of_getElem? h₁) (l := l)).2 rfl).2 _ (List.mem_of_getElem? h₂)
    · intro ha
      obtain ⟨c, d, o, st', w, hop, hs, h₁, h₂⟩ := anyway hx ha nofun (.inr rfl)
      cases ((trait_validity (List.mem_of_getElem? h₁) (l := l)).2 rfl).2 _ (List.mem_of_getElem? h₂)
  · rcases hx with ⟨v', hx⟩ | ⟨p, rfl⟩
    · constructor
      · intro ha hp
        obtain ⟨c, d, o, st', w, hop, hs, h₁, h₂⟩ := anyway hx ha nofun (.inl rfl)
        have hn := (single_reads (E.sound a.1).kernel (kernel' hs) hs (E.operated hop) (List.mem_of_getElem? h₂)).1
        obtain ⟨g₁, e₁⟩ := List.getElem?_eq_some_iff.1 h₁
        obtain ⟨g₂, e₂⟩ := List.getElem?_eq_some_iff.1 h₂
        exact List.pairwise_iff_getElem.1 hn _ _ g₁ g₂ hp l v' v e₁ e₂
      · intro ha
        obtain ⟨c, d, o, st', w, hop, hs, h₁, h₂⟩ := anyway hx ha nofun (.inr rfl)
        exact absurd (List.mem_of_getElem? h₂) ((single_reads (E.sound a.1).kernel (kernel' hs) hs (E.operated hop) (List.mem_of_getElem? h₁)).2 v)
    · have no : ∀ {m'}, traitAt ρ (annals cfg acts more) a = some m' → m' = .read l v ∨ m' = .write l v → False := fun ha hm' => by
        obtain ⟨c, d, o, st', w, hop, hs, -, h₂⟩ := E.together rfl ha ha (fun n e => by rw [e] at hm'; rcases hm' with h | h <;> cases h) hm' hoa
        exact quiet hop hs (List.mem_of_getElem? h₂) hm' hd
      exact ⟨fun ha _ => no ha (.inl rfl), fun ha => (no ha (.inr rfl)).elim⟩

/-- **Each ordinary read has its source** (B8.4, point 5; B7.28–30; P36, `VCoherent`; S2 C27, C36, C43–C47), those of an O4 and of a C5 included, whatever the operation that has fixed the content. -/
theorem sourced (E : Enacted Γ P B t cfg acts more ρ rf mo) {b : (ρ.chronicle (annals cfg acts more)).Ev} {l v : Nat} (hb : traitAt ρ (annals cfg acts more) b = some (.read l v)) (ho : Ordinary Θ l) :
    Sourced ρ (annals cfg acts more) (fun i => (cfg i).st) (ρ.graph (annals cfg acts more) rf mo) b l v := by
  have hU := E.unfolding
  have hV := E.read_value hb ho
  have hbn : annals cfg acts more b.1 ≠ none := (trait_cases hU hb).1
  -- the content stays where no entry acts on it
  have still : ∀ {m n : Nat}, m ≤ n → (∀ k, m ≤ k → k < n → ¬ FixedAt ρ (annals cfg acts more) (fun i => (cfg i).st) l k) → (cfg n).st.V l = (cfg m).st.V l := fun {m n} hmn => by
    induction hmn with
    | refl => exact fun _ => rfl
    | @step n hmn ih => exact fun h => (Classical.byContradiction fun hc => h n hmn (Nat.lt_succ_self _) (.inl hc) : (cfg (n + 1)).st.V l = (cfg n).st.V l).trans (ih fun k h₁ h₂ => h k h₁ (Nat.lt_succ_of_lt h₂))
  rcases content_source (ρ := ρ) (H := annals cfg acts more) (s := fun i => (cfg i).st) l b.1 with ⟨j, hj, hjv⟩ | ⟨hn, h₀⟩
  · -- the last entry has a write
    have hw : ∃ a : (ρ.chronicle (annals cfg acts more)).Ev, a.1 = j ∧ ∃ v', traitAt ρ (annals cfg acts more) a = some (.write l v') := by
      by_cases hc : (cfg (j + 1)).st.V l = (cfg j).st.V l
      · exact hj.fixed.resolve_left fun h => h hc
      · rcases hU.step j with ⟨c', d', o', w', hd, hs'⟩ | ⟨e, -⟩
        · rcases fix_event (ρ := ρ) hs' hc with ⟨m, hm, -, hm'⟩ | ⟨p, -, -, hnone⟩
          · obtain ⟨v', rfl⟩ := hm' v (hjv.symm.trans hV)
            obtain ⟨e, he, het⟩ := event_of hd hm; exact ⟨e, he, v', het⟩
          · cases hV.symm.trans (hjv.trans hnone)
        · exact absurd (congrArg (fun s : Shared => s.V l) e) hc
    -- the last one of its operation
    obtain ⟨a, haj, ⟨v', hat⟩, hmax⟩ : ∃ a : (ρ.chronicle (annals cfg acts more)).Ev, a.1 = j ∧ (∃ v', traitAt ρ (annals cfg acts more) a = some (.write l v')) ∧ ∀ a' : (ρ.chronicle (annals cfg acts more)).Ev, a'.1 = j → (∃ v', traitAt ρ (annals cfg acts more) a' = some (.write l v')) → a'.2.1 ≤ a.2.1 := by
      obtain ⟨a, haj, hq⟩ := hw
      generalize hN : (ρ.chronicle (annals cfg acts more) j).length - a.2.1 = N
      induction N using Nat.strongRecOn generalizing a with
      | _ N ih =>
        by_cases h : ∃ a' : (ρ.chronicle (annals cfg acts more)).Ev, a'.1 = j ∧ (∃ v', traitAt ρ (annals cfg acts more) a' = some (.write l v')) ∧ a.2.1 < a'.2.1
        · obtain ⟨a', h₁, h₂, h₃⟩ := h
          have : a'.2.1 < (ρ.chronicle (annals cfg acts more) j).length := by subst h₁; exact a'.2.2
          exact ih _ (by omega) a' h₁ h₂ rfl
        · exact ⟨a, haj, hq, fun a' h₁ h₂ => Nat.le_of_not_lt fun h₃ => h ⟨a', h₁, h₂, h₃⟩⟩
    subst haj
    obtain rfl : v' = v := by
      obtain ⟨c, d, o, st', w, hop, hs, -, h₂⟩ := E.together rfl hat hat nofun (.inr rfl) fun h => E.opening_leaf h hat ho
      have hc := write_content (E.sound a.1).kernel (E.sound a.1).content hs (E.operated hop) (List.mem_of_getElem? h₂) ho
      rw [hop.next hj.before hbn] at hc
      exact Option.some.inj (hc.symm.trans (hjv.symm.trans hV))
    have hab := (E.ordained (.inl ⟨_, hat⟩) hb (.inl rfl)).1 (.inl hj.before)
    have hlast : ∀ x, Resets ρ (annals cfg acts more) l x → (ρ.graph (annals cfg acts more) rf mo).HB a x → ¬ (ρ.graph (annals cfg acts more) rf mo).HB x b := fun x hx h₁ h₂ => by
      rcases before_cases x b with rfl | h | h
      · exact E.irrefl _ h₂
      · rcases before_cases x a with rfl | h' | h'
        · exact E.irrefl _ h₁
        · exact E.irrefl _ (((E.ordained hx hat (.inr rfl)).1 h').trans h₁)
        · rcases h with h | ⟨h, hp⟩
          · rcases h' with h' | ⟨h', hp'⟩
            · rcases hx with hx | hx | ⟨c, d, o, st, st', hd, he, -⟩
              · exact hj.last x.1 h' h (.inr ⟨x, rfl, hx⟩)
              · rcases (E.within hb rfl).2 x hx with g | ⟨g, -⟩ <;> omega
              · obtain ⟨rfl, rfl, -, w, hs⟩ := hU.done _ _ _ _ _ _ hd
                have := empties_none (E.sound x.1).kernel hs (E.operated (.inl ⟨hd, rfl⟩)) he
                rw [still (Nat.succ_le_of_lt h) fun k h₁ h₂ => hj.last k (by omega) h₂, this] at hV
                cases hV
            · have := hmax x h'.symm ((E.apart_effects h'.symm hx).2 hat); omega
          · exact (E.apart_effects h hx).1 hb hp
      · exact E.irrefl _ (((E.ordained hx hb (.inl rfl)).2 h).trans h₂)
    refine .fixed a hj ⟨hat, hab, hlast⟩ hV fun w v₁ hw => ?_
    rcases before_cases w a with h | h | h
    · exact h
    · exact absurd hab (hw.last a (.inl ⟨_, hat⟩) ((E.ordained (.inl ⟨_, hw.writes⟩) hat (.inr rfl)).1 h))
    · exact absurd hw.before (hlast w (.inl ⟨_, hw.writes⟩) ((E.ordained (.inl ⟨_, hw.writes⟩) hat (.inr rfl)).2 h))
  · refine .initial hn (h₀.symm.trans hV) hV fun w v' hw hwb => ?_
    rcases before_cases w b with rfl | h | h
    · exact E.irrefl _ hwb
    · rcases h with h | ⟨h, hp⟩
      · exact hn w.1 h (.inr ⟨w, rfl, v', hw⟩)
      · exact (E.apart_effects h (.inl ⟨v', hw⟩)).1 hb hp
    · exact E.irrefl _ (((E.ordained (.inl ⟨v', hw⟩) hb (.inl rfl)).2 h).trans hwb)

end Enacted

/-- **The ordinary contents and the graph agree** (B8.4, point 5; Appendix A, P36, `VCoherent`), on the whole producing history, finite or infinite.

* `covered`: each change of a content has an event of the very step that makes it, that acts on it, and a new content is the value of a write (B1.4.5; P36, the effects that an observation can see). The effects without a write have their own event: the read of a source, the end of a validity, the loss of an O12;
* `ordained`: between such an event and an access to the leaf, `hb` has the order of the history, and no other one (`OrdAt`);
* `handoff`: the effect of the last entry that has acted on the leaf comes before each read of it (`EffectHandoff`), of any class;
* `sourced`: each ordinary read has the content of the machine, from a source that is unique and the last one for `hb`, or from the start;
* `ends`: after the end of the validity of a leaf there is no access, no content and no other end (`ValidityOnce`, `ends`). Nothing is said of the births: a leaf that a context has created can be used by another one. -/
structure ContentCoherent (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) : Prop where
  covered : ∀ i l, (s (i + 1)).V l ≠ (s i).V l → ∃ e : (ρ.chronicle H).Ev, e.1 = i ∧ Resets ρ H l e ∧ ∀ v, (s (i + 1)).V l = some v → traitAt ρ H e = some (.write l v)
  ordained : ∀ a b l v, Resets ρ H l a → traitAt ρ H b = some (.read l v) ∨ traitAt ρ H b = some (.write l v) → ((ρ.graph H rf mo).HB a b ↔ (ρ.chronicle H).Before a b) ∧ ((ρ.graph H rf mo).HB b a ↔ (ρ.chronicle H).Before b a)
  handoff : EffectHandoff ρ H s rf mo
  sourced : ∀ b l v, traitAt ρ H b = some (.read l v) → Ordinary Θ l → Sourced ρ H s (ρ.graph H rf mo) b l v
  ends : ∀ x l, traitAt ρ H x = some (.ends l) → (∀ a m, traitAt ρ H a = some m → m.leaf = some l → (ρ.chronicle H).Before a x) ∧ (∀ x', traitAt ρ H x' = some (.ends l) → x'.1 = x.1) ∧ ∀ j, x.1 < j → H j ≠ none → (s j).V l = none

namespace Enacted
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

/-- Each change of a content has its event in its step (B1.4.5; B3.9.2; P36). -/
theorem effect_event (E : Enacted Γ P B t cfg acts more ρ rf mo) {i l : Nat} (h : (cfg (i + 1)).st.V l ≠ (cfg i).st.V l) : ∃ e : (ρ.chronicle (annals cfg acts more)).Ev, e.1 = i ∧ Resets ρ (annals cfg acts more) l e ∧ ∀ v, (cfg (i + 1)).st.V l = some v → traitAt ρ (annals cfg acts more) e = some (.write l v) := by
  -- a leaf whose content changes is ordinary
  have ho : Ordinary Θ l := by
    by_cases h₀ : (cfg i).st.V l = none
    · exact (((E.sound (i + 1)).content.stored.vInvO l).1 (by rw [h₀] at h; exact h)).2.2.2
    · exact (((E.sound i).content.stored.vInvO l).1 h₀).2.2.2
  rcases E.unfolding.step i with ⟨c, d, o, w, hd, hs⟩ | ⟨e, -⟩
  · rcases fix_event (ρ := ρ) hs h with ⟨m, hm, hf, hv⟩ | ⟨p, rfl, hl, hnone⟩
    · obtain ⟨e, rfl, het⟩ := event_of hd hm
      refine ⟨e, rfl, ?_, fun v hv' => ?_⟩
      · rcases hf with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
        · exact .inl ⟨v, het⟩
        · exact .inr (.inr ⟨_, _, _, _, _, hd, reads_emptied hs hm h, .inl ⟨v, het⟩⟩)
        · exact .inr (.inl het)
      · obtain ⟨v', rfl⟩ := hv v hv'
        have := write_content (E.sound e.1).kernel (E.sound e.1).content hs (E.operated (.inl ⟨hd, rfl⟩)) hm ho
        rw [het, Option.some.inj (this.symm.trans hv')]
    · obtain ⟨e, he, het⟩ := event_of hd (m := .loss) (List.mem_append_right _ (.head _))
      exact ⟨e, he, .inr (.inr ⟨c, .endV p, o, _, _, by rw [he]; exact hd, hl, .inr ⟨p, rfl⟩⟩), fun v hv => by rw [hnone] at hv; cases hv⟩
  · exact absurd (congrArg (fun s : Shared => s.V l) e) h

/-- **`VCoherent`, after the safety of the events** (B8.4, point 5; P36): no value is supposed justified. -/
theorem coherent (E : Enacted Γ P B t cfg acts more ρ rf mo) : ContentCoherent ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo where
  covered _ _ h := E.effect_event h
  ordained a b l v ha hb := by
    obtain ⟨m, hb, hm⟩ : ∃ m, traitAt ρ (annals cfg acts more) b = some m ∧ (m = .read l v ∨ m = .write l v) := by rcases hb with h | h <;> exact ⟨_, h, by simp⟩
    obtain ⟨h₁, h₂⟩ := E.ordained ha hb hm
    refine ⟨⟨fun h => ?_, h₁⟩, ⟨fun h => ?_, h₂⟩⟩ <;> rcases before_cases a b with rfl | h' | h'
    · exact absurd h (E.irrefl _)
    · exact h'
    · exact absurd (h.trans (h₂ h')) (E.irrefl _)
    · exact absurd h (E.irrefl _)
    · exact absurd (h.trans (h₁ h')) (E.irrefl _)
    · exact h'
  handoff b l v j hb hj a haj hf := by
    subst haj
    have hbn : annals cfg acts more b.1 ≠ none := (trait_cases E.unfolding hb).1
    obtain ⟨m, hat, ⟨v', rfl⟩ | ⟨v', rfl⟩ | rfl⟩ := hf
    · exact (E.ordained (.inl ⟨_, hat⟩) hb (.inl rfl)).1 (.inl hj.before)
    · exfalso
      have hoa : ¬ Opening ρ (annals cfg acts more) a := fun h => by obtain ⟨_, _, h⟩ := h.write E.unfolding; cases hat.symm.trans h
      obtain ⟨c, d, o, st', w, hop, hs, -, hm⟩ := E.together rfl hat hat nofun (.inl rfl) hoa
      have hm := List.mem_of_getElem? hm
      have hnw := (single_reads (E.sound a.1).kernel (lrun_kInvCA E.unfolding.disjoint (succ_trace hs).restricted.run (E.sound a.1).kernel) hs (E.operated hop) hm).2
      have hst := hop.next hj.before hbn
      have now : ∀ {x : (ρ.chronicle (annals cfg acts more)).Ev} {v'' : Nat}, x.1 = a.1 → traitAt ρ (annals cfg acts more) x ≠ some (.write l v'') := fun {x v''} hx hw => by
        obtain ⟨c₁, d₁, o₁, s₁, w₁, hop₁, -, h₁, -⟩ := E.together hx hw hat nofun (.inl rfl) hoa
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hop.unique hop₁
        exact hnw _ (List.mem_of_getElem? h₁)
      have hc : (cfg (a.1 + 1)).st.V l ≠ (cfg a.1).st.V l := hj.fixed.resolve_right fun ⟨x, hx, v'', hw⟩ => now hx hw
      obtain ⟨x, hx, -, hw⟩ := E.effect_event hc
      cases hv : (cfg (a.1 + 1)).st.V l with
      | some u => exact now hx (hw u hv)
      | none =>
        have ho : Ordinary Θ l := (((E.sound a.1).content.stored.vInvO l).1 fun h => hc (hv.trans h.symm)).2.2.2
        rcases content_source (ρ := ρ) (H := annals cfg acts more) (s := fun i => (cfg i).st) l b.1 with ⟨j, hj', hjv⟩ | ⟨hn, -⟩
        · cases hj.unique hj'
          cases (hv.symm.trans hjv.symm).trans (E.read_value hb ho)
        · exact hn _ hj.before hj.fixed
    · have := (E.within hb rfl).2 a hat
      have := hj.before
      rcases ‹(ρ.chronicle (annals cfg acts more)).Before b a› with h | ⟨h, -⟩ <;> omega
  sourced _ _ _ hb ho := E.sourced hb ho
  ends x l hx := by
    refine ⟨fun a m ha hl => (E.within ha hl).2 x hx, ?_⟩
    -- the leaf is not usable any more
    have dead : ∀ {x : (ρ.chronicle (annals cfg acts more)).Ev}, traitAt ρ (annals cfg acts more) x = some (.ends l) → (cfg x.1).st.S.flat.Usable l ∧ ∀ j, x.1 < j → annals cfg acts more j ≠ none → ¬ (cfg j).st.S.flat.Usable l := fun {x} hx => by
      rcases (trait_cases E.unfolding hx).2 with ⟨c, d, v', h', hm'⟩ | ⟨c, d, o, st', w, hop, hs, hm'⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩
      · obtain ⟨u, o, e, -⟩ := ρ.loads _ d v' _ hm'; cases e
      · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 ((trait_validity (List.mem_of_getElem? hm') (l := l)).2 rfl).1
        obtain ⟨-, hu, hnu⟩ := of_decide_eq_true h₂
        refine ⟨hu, fun j hj hjn huj => hnu ?_⟩
        have hst := hop.next hj hjn
        subst hst
        exact E.unfolding.gone (Nat.succ_le_of_lt hj) (Nat.lt_of_lt_of_le (List.mem_range.1 h₁) (E.unfolding.places (Nat.le_succ x.1))) huj
      · cases e
      · cases e
    refine ⟨fun x' hx' => ?_, fun j hj hjn => Classical.byContradiction fun hv => (dead hx).2 j hj hjn (((E.sound j).content.stored.vInvO l).1 hv).2.1⟩
    rcases Nat.lt_trichotomy x'.1 x.1 with h | h | h
    · exact absurd (dead hx).1 ((dead hx').2 x.1 h (trait_cases E.unfolding hx).1)
    · exact h
    · exact absurd (dead hx').1 ((dead hx).2 x'.1 h (trait_cases E.unfolding hx').1)

end Enacted

/-- `ContentCoherent`, on the data of a triple. -/
inductive Adequate (ρ : Realization Θ) : {Ev : Type} → Graph Ev Nat Nat Nat Nat → Produced ρ Ev → Prop where
  | mk {hist : Nat → Option (Happening Θ)} {states : Nat → Shared} {rf mo : (ρ.chronicle hist).Ev → (ρ.chronicle hist).Ev → Prop} (h : ContentCoherent ρ hist states rf mo) : Adequate ρ (ρ.graph hist rf mo) ⟨hist, states, rfl⟩

/-- **The contents of each element of `Exec_type(P)` agree with its graph** (B8.4, point 5; P36, `VCoherent`), under the acceptance, the fragment and the contracts of others. The justification of the values is not a premise: the domain `Exec_val(P)`, which is a part of `Exec_type(P)` (`valued`), has it too. -/
theorem adequate (hA : Accepted Γ P) (hB : Fragment B P) {ρ : Realization Θ} (hE : Aim.Established ρ) : ∀ e : Exec (side P ρ), ExecType P (Ext.empty Θ) (side P ρ) e → Adequate ρ e.G e.ρ := by
  rintro ⟨t, Ev, G, d⟩ he
  obtain ⟨⟨hpre, hcorr, hcons, hpast⟩, hobs⟩ := id he
  have hcorr : Mirrors P ρ t G d := hcorr
  cases hcorr with
  | mk h rf mo hmo => exact .mk (Enacted.of hA hB hE h he).coherent

end Ern.ControlFlow
