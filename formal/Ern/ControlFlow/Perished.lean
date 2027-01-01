import Ern.ControlFlow.Arbitrated

/-!
# Each access to a storage precedes its end (B3.9.2; B7.11; B7.28–30; S1 §40, §69, §70, §73; S2 C7, C51.2(f))

`specs/ERN_Control_Flow_Specification_v0.1.md`, B3.9.2, B7.11 and B7.28–30. A storage ends with the frame, or with the unit or the value, that owns it, through a chain of owners that transfers can change.

* `Depth`: the length of this chain; `Dies.part`: the parts of a place end with it; `Under.over`: what a step ends, its image ends the image;
* `claim_earlier`: an access precedes the O12 or the O13 of a later step on the same leaf;
* `moves_earlier`: a change of an owner of a leaf precedes the end of this leaf;
* `end_later`: an access precedes the step that ends the leaf, whatever this step is: a change of owner on the way precedes it too, because it writes in an owner that ends with the leaf.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-! ## The chain of the owners (S1 §40) -/

section
variable {S : SC} {l m o p q : Nat}

/-- The number of the owning places above a storage. -/
inductive Depth (P : List Place) : Nat → Nat → Prop
  | top {q f : Nat} (h : ownerOf P q = some (.frame f)) : Depth P q 0
  | within {q o n : Nat} (h : ownerOf P q = some (.place o)) (hn : Depth P o n) : Depth P q (n + 1)

theorem ownerOf_eq {P : List Place} {pl : Place} (h : P[q]? = some pl) : ownerOf P q = some pl.owner := by unfold ownerOf; rw [h]; rfl

theorem FrameOf.depth {s : S3} {f : Nat} (h : FrameOf s q f) : ∃ n, Depth s.P q n := by
  induction h with
  | frame h₁ h₂ => exact ⟨0, .top (by rw [ownerOf_eq h₁, h₂])⟩
  | place h₁ h₂ _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .within (by rw [ownerOf_eq h₁, h₂]) hn⟩

/-- The parts of a place have its owner (S1 §49.2). -/
theorem owner_part (hw : WF3 S.flat) : ∀ n m, m < n → partOf S.P m o → ownerOf S.P m = ownerOf S.P o
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, m, hm, ⟨hl, hp⟩ => by
    rcases hp with rfl | hp
    · rfl
    · obtain ⟨r, hr, hlt, hp⟩ := mem_chain hp
      have hpl : S.P[m]? = some S.P[m] := List.getElem?_eq_getElem hl
      have hpar : S.P[m].parent = some r := by unfold parentOf at hr; rw [hpl] at hr; exact hr
      obtain ⟨pr, h₁, h₂, h₃, -⟩ := hw.places m _ r hpl hpar
      rw [ownerOf_eq hpl, ← h₃, ← ownerOf_eq h₁]
      exact owner_part hw n r (by omega) ⟨lt_of_getElem? h₁, hp.elim (fun e => .inl e.symm) .inr⟩

theorem Depth.part (hw : WF3 S.flat) (hp : partOf S.P m o) {n : Nat} (h : Depth S.P o n) : Depth S.P m n := by
  have e := owner_part hw _ m (Nat.lt_succ_self m) hp
  cases h with
  | top h => exact .top (e.trans h)
  | within h hn => exact .within (e.trans h) hn

theorem ownedIn_iff {P : List Place} : OwnedIn P p q ↔ ∃ o, ownerOf P q = some (.place o) ∧ (partOf P o p ∨ OwnedIn P p o) := by
  constructor
  · intro h
    cases h with
    | direct h₁ h₂ h₃ => exact ⟨_, by rw [ownerOf_eq h₁, h₂], .inl h₃⟩
    | step h₁ h₂ h₃ => exact ⟨_, by rw [ownerOf_eq h₁, h₂], .inr h₃⟩
  · rintro ⟨o, h₁, h₂⟩
    unfold ownerOf at h₁
    obtain ⟨pl, h₃, h₄⟩ := Option.map_eq_some_iff.1 h₁
    exact h₂.elim (.direct h₃ h₄) (.step h₃ h₄)

theorem frameOf_iff {f : Nat} : FrameOf S.flat q f ↔ ownerOf S.P q = some (.frame f) ∨ ∃ o, ownerOf S.P q = some (.place o) ∧ FrameOf S.flat o f := by
  constructor
  · intro h
    cases h with
    | frame h₁ h₂ => exact .inl (by rw [ownerOf_eq (P := S.P) h₁, h₂])
    | place h₁ h₂ h₃ => exact .inr ⟨_, by rw [ownerOf_eq (P := S.P) h₁, h₂], h₃⟩
  · rintro (h | ⟨o, h, h'⟩)
    · obtain ⟨pl, h₃, h₄⟩ := Option.map_eq_some_iff.1 h; exact .frame h₃ h₄
    · obtain ⟨pl, h₃, h₄⟩ := Option.map_eq_some_iff.1 h; exact .place h₃ h₄ h'

/-- The step ends the parts of a place with it (S1 §69, §70, §73). -/
theorem Dies.part {c : Nat} {d : Demand Θ} (hw : WF3 S.flat) (hp : partOf S.P m o) (h : Dies S c d o) : Dies S c d m := by
  have e := owner_part hw _ m (Nat.lt_succ_self m) hp
  have owned : ∀ {p}, OwnedIn S.P p o → OwnedIn S.P p m := fun h => by obtain ⟨o', h₁, h₂⟩ := ownedIn_iff.1 h; exact ownedIn_iff.2 ⟨o', e.trans h₁, h₂⟩
  cases d with
  | endV p => exact owned h
  | free p a => exact h.imp (fun h => SyncInitAux.partOf_trans (t := S.flat) hw hp h) owned
  | bootExit | exit | finish => exact frameOf_iff.2 ((frameOf_iff.1 h).imp e.trans fun ⟨o', h₁, h₂⟩ => ⟨o', e.trans h₁, h₂⟩)
  | _ => exact h.elim

end

/-! ## A change of owner writes in the new owner (S1 §63; S2 C5) -/

/-- The owner after the transfers that move it is in the destination of one of them. -/
theorem moved_into {P : List Place} (hw : ∀ v r r', v < P.length → ∀ s, corr P s v r = some r' → partOf P r' v) : ∀ {vs : List (Nat × Nat)} {o : Nat}, (∀ v ∈ vs, v.2 < P.length) → (∃ v ∈ vs, partOf P o v.1) → ∃ v ∈ vs, ∃ o', ownerAfter P vs (.place o) = .place o' ∧ partOf P o' v.2
  | [], _, _, h => by obtain ⟨v, hv, -⟩ := h; cases hv
  | v :: vs, o, hd, ⟨x, hx, hp⟩ => by
    have rest : ∀ {o₁}, (∃ w ∈ vs, partOf P o₁ w.1) → ∃ w ∈ v :: vs, ∃ o', ownerAfter P vs (.place o₁) = .place o' ∧ partOf P o' w.2 := fun h => by
      obtain ⟨w, h₁, h₂⟩ := moved_into hw (fun w hw => hd w (.tail _ hw)) h
      exact ⟨w, .tail _ h₁, h₂⟩
    by_cases hh : partOf P o v.1
    · have e : ownerAfter P (v :: vs) (.place o) = ownerAfter P vs (.place ((corr P v.1 v.2 o).getD v.2)) := by
        simp only [ownerAfter]; rw [ite_eq_left (show heldIn P v.1 (.place o) from hh)]; rfl
      rw [e]
      have h₁ : partOf P ((corr P v.1 v.2 o).getD v.2) v.2 := by
        cases hc : corr P v.1 v.2 o with
        | none => exact ⟨hd v (.head _), .inl rfl⟩
        | some r => exact hw _ _ _ (hd v (.head _)) _ hc
      by_cases hn : ∃ w ∈ vs, partOf P ((corr P v.1 v.2 o).getD v.2) w.1
      · exact rest hn
      · exact ⟨v, .head _, _, ownerAfter_same fun w hw h => hn ⟨w, hw, h⟩, h₁⟩
    · have e : ownerAfter P (v :: vs) (.place o) = ownerAfter P vs (.place o) := by
        simp only [ownerAfter]; rw [ite_eq_right (show ¬ heldIn P v.1 (.place o) from hh)]
      rw [e]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hp hh
      · exact rest ⟨x, hx, hp⟩

section
variable {st s : Shared} {c m o p : Nat} {d : Demand Θ} {ob : Obs} {w : Edge × Option LVal}

/-- The two sides of the transfers of a request are accesses of this request, and it writes the destinations (B7.5; S1 §63). -/
theorem carried_touches (hs : Succ c d st ob w s) (hub : d.Unbooted) {v : Nat × Nat} (hv : v ∈ d.carries st.S) : v.2 < (d.where_ st.S).P.length ∧ (m ∈ region (d.where_ st.S) v.1 → d.Touches st m) ∧ (m ∈ region (d.where_ st.S) v.2 → d.Touches st m ∧ d.Writes st m) ∧ ¬ d.Shares Θ m := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | transfer a src a' dst => cases List.mem_singleton.1 hv; exact ⟨hpre.dstUsable.lt, .inl, fun h => ⟨.inr h, h⟩, id⟩
  | launch ps u vs =>
    have hv : v ∈ boards st.S vs := hv
    have hp : LaunchPre Θ.ks.toK st.S c ps (u.at st.S.P.length) (boards st.S vs) := hpre
    have hlen : (Placing st.S (u.at st.S.P.length)).P.length = st.S.P.length + u.length := by
      show (shapeP _ _ _).length = _; rw [shapeP_length, shape_at_length]; rfl
    have hge : st.S.P.length ≤ v.2 := by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact Nat.le_add_right _ _
    have hlt : v.2 < st.S.P.length + u.length := by
      cases hb : boards st.S vs with
      | nil => rw [hb] at hv; cases hv
      | cons w' ws =>
        rw [hb] at hv hp
        obtain ⟨i, hi, e⟩ := (show SpawnValPre Θ.ks.toK st.S c ps _ (w' :: ws) from hp).freshDst _ hv
        have hi := List.mem_range.1 (List.mem_filter.1 hi).1
        rw [shape_at_length] at hi
        omega
    refine ⟨by show _ < (Placing _ _).P.length; rw [hlen]; exact hlt, fun h => .inl ⟨v, hv, h⟩, fun h => ?_, id⟩
    have h₁ := mem_footprint.1 h
    have h₂ := Frames.partOf_le h₁.2.2
    have h₃ : m < (Placing st.S (u.at st.S.P.length)).P.length := h₁.1
    rw [hlen] at h₃
    exact ⟨.inr ⟨by omega, h₃⟩, show st.S.P.length ≤ m by omega⟩
  | _ => cases hv

/-- The places where the transfers of a request take place are those after it (S1 §63; S2 C5). -/
theorem staged_places (hs : Succ c d st ob w s) {v : Nat × Nat} (hv : v ∈ d.carries st.S) : (d.where_ st.S).P.length = s.S.P.length ∧ parentOf (d.where_ st.S).P = parentOf s.S.P := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | transfer a src a' dst => rw [hS]; exact ⟨(transfer_len (st.S.view c) src dst).symm, (transfer_parentOf (st.S.view c) src dst).symm⟩
  | launch ps u vs =>
    obtain ⟨e₁, e₂⟩ := launch_parents st.S c ps (u.at st.S.P.length) (boards st.S vs)
    rw [hS]; exact ⟨e₁.symm, e₂.symm⟩
  | _ => cases hv

/-- **A request that gives a storage to another owner writes each leaf of this owner** (S1 §63; S2 C5). -/
theorem reowned (hks : KInvCA s.S) (hs : Succ c d st ob w s) (hub : d.Unbooted) (h : d.Reowns st.S p) : ∃ o, ownerOf s.S.P p = some (.place o) ∧ ∃ m, m ∈ region s.S o ∧ d.Touches st m ∧ d.Writes st m ∧ ¬ d.Shares Θ m := by
  obtain ⟨o₀, h₁, v₀, hv₀, h₂⟩ := h
  have hp : p < st.S.P.length := by
    unfold ownerOf at h₁; obtain ⟨pl, h, -⟩ := Option.map_eq_some_iff.1 h₁; exact lt_of_getElem? h
  obtain ⟨e₁, e₂⟩ := staged_places hs hv₀
  have hcp : ∀ v r r', v < (d.where_ st.S).P.length → ∀ s₀, corr (d.where_ st.S).P s₀ v r = some r' → partOf (d.where_ st.S).P r' v := fun v r r' hv s₀ hc => by
    have := corr_partOf (s := s.S.flat) hks.1.1.2 (src := s₀) (show v < s.S.P.length by omega) _ r r' (Nat.lt_succ_self r) (by rw [show s.S.flat.P = s.S.P from rfl, corr_congr e₁.symm e₂.symm]; exact hc)
    have h' : partOf s.S.P r' v := this
    unfold Access.partOf at h' ⊢; rw [e₁, e₂]; exact h'
  obtain ⟨v, hv, o, h₃, h₄⟩ := moved_into hcp (fun v hv => (carried_touches (m := 0) hs hub hv).1) ⟨v₀, hv₀, h₂⟩
  refine ⟨o, by rw [succ_owner hs hp, h₁]; exact congrArg some h₃, ?_⟩
  have hol : o < s.S.P.length := by have := h₄.1; omega
  obtain ⟨m, hm⟩ := exists_mem_footprint (s := s.S.flat) hks.1.1.2 _ o (Nat.lt_succ_self _) hol
  have hm' : m ∈ region (d.where_ st.S) v.2 := by
    obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hm
    unfold region
    rw [footprint_congr (P := s.S.P) e₁ e₂]
    refine mem_footprint.2 ⟨g₁, g₂, SyncInitAux.partOf_trans (t := s.S.flat) hks.1.1.2 g₃ ?_⟩
    show partOf s.S.P o v.2
    unfold Access.partOf at h₄ ⊢; rw [← e₁, ← e₂]; exact h₄
  obtain ⟨-, -, t₁, t₂⟩ := carried_touches (m := m) hs hub hv
  exact ⟨m, hm, (t₁ hm').1, (t₁ hm').2, t₂⟩

/-- Such a request reads each leaf of the previous owner (S1 §63; S2 C5). -/
theorem mover_touches (hks : KInvCA s.S) (hs : Succ c d st ob w s) (hub : d.Unbooted) (h : d.Reowns st.S p) (ho : ownerOf st.S.P p = some (.place o)) (hm : m ∈ region st.S o) : d.Touches st m := by
  obtain ⟨o₀, h₁, v, hv, h₂⟩ := h
  cases Option.some.inj (h₁.symm.trans ho)
  refine (carried_touches hs hub hv).2.1 ?_
  obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hm
  have hx : Extends st.S.P (d.where_ st.S).P := by
    cases d with
    | launch ps u vs => exact launch_extends (c := 0) (ps := []) (vs := []) (LaunchPre.loaded (kout_ok hs.1 hs.2.2.1).1).locals
    | _ => exact .refl _
  have hm₁ : m < (d.where_ st.S).P.length := Nat.lt_of_lt_of_le g₁ hx.len
  have hd : ∀ i o, parentOf (d.where_ st.S).P i = some o → o < i := fun i o h => by rw [(staged_places hs hv).2] at h; exact descends_of hks i o h
  refine mem_footprint.2 ⟨hm₁, (hx.leaf g₁).2 g₂, hm₁, ?_⟩
  rcases ((hx.partOf g₁).2 g₃).2 with rfl | h₃
  · exact h₂.2
  · rcases h₂.2 with rfl | h₄
    · exact .inr h₃
    · exact .inr (chain_trans hd (m + 1) m (Nat.lt_succ_self m) _ h₃ _ h₄)

end

/-! ## Along the history (B7.28–30) -/

section
variable {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {t : Trace Θ Empty} {i j l : Nat} {x y : Happening Θ}

/-- The owner of a storage changes with a transfer of the previous one only (S1 §63). -/
theorem Unrolled.owner_between (h : Unrolled P cfg acts more) {a b p : Nat} (hab : a ≤ b) (hp : p < (cfg a).st.S.P.length) (hn : ∀ k, a ≤ k → k < b → ∀ c d o lbls new, going acts k = some (.op c (.core d) o lbls new) → ¬ d.Reowns (cfg k).st.S p) : ownerOf (cfg b).st.S.P p = ownerOf (cfg a).st.S.P p := by
  induction hab with
  | refl => rfl
  | @step b hab ih =>
    replace hab : a ≤ b := hab
    show ownerOf (cfg (b + 1)).st.S.P p = _
    rw [← ih fun k h₁ h₂ => hn k h₁ (Nat.lt_succ_of_lt h₂)]
    cases ha : going acts b with
    | none => rw [h.rest b ha]
    | some e =>
      rcases step_shapes (h.step b e ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
      · rw [e]; rfl
      · rw [succ_owner hsu (Nat.lt_of_lt_of_le hp (h.widens hab).len)]
        cases ho : ownerOf (cfg b).st.S.P p with
        | none => rfl
        | some hd =>
          refine congrArg some (ownerAfter_same fun v hv hh => hn b hab (Nat.lt_succ_self b) _ _ _ _ _ ha ?_)
          cases hd with
          | frame => exact hh.elim
          | place o' => exact ⟨o', ho, v, hv, hh⟩

/-- A frame is one of the same context at each earlier entry where it exists (S2 C2, C4, C6). -/
theorem Unrolled.frame_back (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {a b f e : Nat} (hab : a ≤ b) (hf : f < (cfg a).st.S.nF) (hs : f ∈ (cfg b).st.S.stk e) : f ∈ (cfg a).st.S.stk e := by
  induction hab with
  | refl => exact hs
  | @step b hab ih =>
    replace hab : a ≤ b := hab
    replace hs : f ∈ (cfg (b + 1)).st.S.stk e := hs
    refine ih ?_
    have hfb : f < (cfg b).st.S.nF := Nat.lt_of_lt_of_le hf (by
      clear ih hs
      induction hab with
      | refl => exact Nat.le_refl _
      | step _ ih' => exact Nat.le_trans ih' (h.counted _).frames)
    cases ha : going acts b with
    | none => rw [h.rest b ha] at hs; exact hs
    | some z =>
      rcases step_shapes (h.step b z ha) with ⟨_, _, _, _, _, e'⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
      · rw [e'] at hs; exact hs
      · obtain ⟨g₁, g₂, g₃⟩ := succ_stacks ((h.arrives b).soundly hA hB).kernel hsu
        by_cases hec : e = c
        · subst hec
          rw [g₁] at hs
          cases d with
          | enter | bootEnter => rcases List.mem_cons.1 hs with rfl | hs <;> first | exact absurd hfb (Nat.lt_irrefl _) | exact hs
          | exit | bootExit => exact List.mem_of_mem_tail hs
          | finish => cases hs
          | _ => exact hs
        · by_cases hl : d.Launches ∧ e = (cfg b).st.S.C.length
          · obtain ⟨hl, rfl⟩ := hl
            rw [g₂ hl] at hs
            cases List.mem_singleton.1 hs; exact absurd hfb (Nat.lt_irrefl _)
          · rw [g₃ e hec fun hl' he => hl ⟨hl', he⟩] at hs; exact hs

/-- **An access precedes a later O12 or O13 of the leaf** (B3.9.2; B7.28–30; S1 §69, §70; S2 C43–C46): this step exercises `Modify` there. -/
theorem Records.claim_earlier (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hij : i < j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y)
    (htx : x.source.2.1.Touches (cfg i).st l) (hl : l < (cfg (i + 1)).st.S.P.length) {p : Nat} (hd : y.source.2.1 = .endV p ∨ ∃ a, y.source.2.1 = .free p a) (hr : l ∈ region (cfg j).st.S p) : Earlier (doer acts more) (annals cfg acts more) i j := by
  have hu := h.unrolled hA.contract ht
  have hoy : ¬ y.Opens := fun ho => by rw [ho.request] at hd; rcases hd with hd | ⟨a, hd⟩ <;> cases hd
  obtain ⟨-, wi, q₀, hq₀, hr₀⟩ := h.pending hA.contract ht hx
  obtain ⟨-, wj, qy, hqy, -⟩ := h.pending hA.contract ht hy
  by_cases hne : x.source.1 = y.source.1
  · exact .single (.own hij wi (by rw [hne]; exact wj))
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨φ, R, σ, hf, hT, -, hR, -⟩ := h.faces hA hB hbl ht hij hx hy hne hn
  have hsi := (hu.arrives i).soundly hA hB
  have hRp : R.place p := by
    have := hf.inside
    rcases hd with hd | ⟨a, hd⟩ <;> rw [hd] at this
    · exact this
    · exact this.2
  have hli := hu.remaining hn hl ((hR l).1 (hT.region_mem hRp hr))
  obtain ⟨q₁, hq₁', hq₁, hr₁⟩ := hf.first
  obtain ⟨q₂, -, hq₂, hr₂⟩ := hf.second
  have hC : 2 ≤ (cfg i).st.S.C.length := hu.crowded hA hB hij wi wj ⟨_, hq₀⟩ ⟨_, hqy⟩ hne hn
  obtain ⟨t₁, -⟩ := htx.grow hf.extends_ (hsi.names hA hB hC hq₀ hr₀) hli fun ps s vs e => ⟨h.shaped hA hB ht hx ps s vs e, hf.sound.shaped hq₁ hr₁ ps s vs e⟩
  obtain ⟨hl₂, hf₂⟩ := hf.sound.legal _ _ _ hq₂ hr₂
  have hm : l ∈ region σ.st.S (φ.place p) := by
    have : φ.place l ∈ region σ.st.S (φ.place p) := by rw [hf.regions p hRp]; exact List.mem_map_of_mem hr
    rwa [hf.fixed l hli] at this
  have hcap : Access.Allows (cap σ.st.S σ.st.L.reg y.source.1 l) .modify := by
    refine grasps_cap hf.sound.kernel hf.sound.content.heldAtLeaf hl₂ hf₂ ?_
    rcases hd with hd | ⟨a, hd⟩ <;> rw [hd] <;> exact hm
  obtain ⟨h₁, -⟩ := hf.sound.free hq₁ hr₁ t₁ (Nat.lt_of_lt_of_le hli hf.extends_.len) (Ne.symm hne)
  rw [ConcurrencyModel.allows_modify hcap] at h₁
  exact h₁ (.inl rfl)

/-- What the step reads of the chain of the owners to end the storage `p` (S1 §69, §70, §73). -/
def Under (S : SC) (c : Nat) : Demand Θ → Nat → Prop
  | .endV q, p | .free q _, p => OwnedIn S.P q p
  | .bootExit, p | .exit, p | .finish, p => FrameOf S.flat p ((S.stk c).headD 0)
  | _, _ => False

/-- An owner of such a storage is claimed by the step, or ends with it. -/
theorem Under.up {S : SC} {c p o m : Nat} {d : Demand Θ} (hw : WF3 S.flat) (h : Under S c d p) (ho : ownerOf S.P p = some (.place o)) (hm : m ∈ region S o) : (∃ q, (d = .endV q ∨ ∃ a, d = .free q a) ∧ m ∈ region S q) ∨ Dies S c d m := by
  obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hm
  have owned : ∀ {q}, OwnedIn S.P q p → m ∈ region S q ∨ OwnedIn S.P q o := fun {q} h => by
    obtain ⟨o', h₁, h₂⟩ := ownedIn_iff.1 h
    cases Option.some.inj (h₁.symm.trans ho)
    exact h₂.imp_left fun h => mem_footprint.2 ⟨g₁, g₂, SyncInitAux.partOf_trans (t := S.flat) hw g₃ h⟩
  have frame : ∀ {f}, FrameOf S.flat p f → FrameOf S.flat o f := fun {f} h => by
    rcases frameOf_iff.1 h with h' | ⟨o', h₁, h₂⟩
    · rw [ho] at h'; cases h'
    · cases Option.some.inj (h₁.symm.trans ho); exact h₂
  cases d with
  | endV q => exact (owned h).imp (fun h => ⟨q, .inl rfl, h⟩) fun h => Dies.part (d := (.endV q : Demand Θ)) (c := c) hw g₃ h
  | free q a => exact (owned h).imp (fun h => ⟨q, .inr ⟨a, rfl⟩, h⟩) fun h => Dies.part (d := (.free q a : Demand Θ)) (c := c) hw g₃ (.inr h)
  | bootExit => exact .inr (Dies.part (d := (.bootExit : Demand Θ)) hw g₃ (frame h))
  | exit => exact .inr (Dies.part (d := (.exit : Demand Θ)) hw g₃ (frame h))
  | finish => exact .inr (Dies.part (d := (.finish : Demand Θ)) hw g₃ (frame h))
  | _ => exact h.elim

/-- **What a step ends, its image ends the image** (B1.5; S1 §69, §70, §73), if no step that is left out has moved the owners. -/
theorem Under.over {φ : Relabel} {R W : Nat → Prop} {S S' : SC} {RA : Nat → Prop} (hdd : Descends S.P) (hT : Trees φ.place R S.P S'.P) (hH : Housed φ R W S S') {c : Nat} {d : Demand Θ} (hin : d.Inside ⟨RA, R⟩) (hst : S'.stk c = (S.stk c).map φ.frame) (hne : S.stk c ≠ []) :
    ∀ {n p : Nat}, Depth S.P p n → Under S c d p → R p → (∀ m ≤ n, ∀ q, Depth S.P q m → Under S c d q → W q) → Under S' c (d.over φ) (φ.place p) := by
  intro n p hn
  induction hn with
  | @top p f ho =>
    intro hu hp hW
    obtain ⟨hd, g₁, g₂, -⟩ := hH p hp (hW 0 (Nat.le_refl _) p (.top ho) hu)
    cases Option.some.inj (g₁.symm.trans ho)
    have own : ∀ {q}, ¬ OwnedIn S.P q p := fun h => by obtain ⟨o, h, -⟩ := ownedIn_iff.1 h; rw [ho] at h; cases h
    have fr : FrameOf S.flat p ((S.stk c).headD 0) → FrameOf S'.flat (φ.place p) ((S'.stk c).headD 0) := fun h => by
      rcases frameOf_iff.1 h with h | ⟨o, h, -⟩
      · refine frameOf_iff.2 (.inl ?_)
        rw [ho] at h; cases h
        rw [g₂, hst]
        cases hs : S.stk c with
        | nil => exact absurd hs hne
        | cons f fs => rfl
      · rw [ho] at h; cases h
    cases d with
    | endV | free => exact absurd hu own
    | bootExit | exit | finish => exact fr hu
    | _ => exact hu.elim
  | @within p o n ho hn ih =>
    intro hu hp hW
    obtain ⟨hd, g₁, g₂, g₃⟩ := hH p hp (hW (n + 1) (Nat.le_refl _) p (.within ho hn) hu)
    cases Option.some.inj (g₁.symm.trans ho)
    have hRo := g₃ o rfl
    have hW' : ∀ m ≤ n, ∀ q, Depth S.P q m → Under S c d q → W q := fun m hm => hW m (by omega)
    have own : ∀ {q}, R q → (OwnedIn S.P q o → OwnedIn S'.P (φ.place q) (φ.place o)) → OwnedIn S.P q p → OwnedIn S'.P (φ.place q) (φ.place p) := fun {q} hq hr h => by
      obtain ⟨o', h₁, h₂⟩ := ownedIn_iff.1 h
      rw [ho] at h₁; cases h₁
      exact ownedIn_iff.2 ⟨_, g₂, h₂.imp (hT.partOf hdd hq _ _ (Nat.lt_succ_self _) hRo).2 hr⟩
    have fr : (FrameOf S.flat o ((S.stk c).headD 0) → FrameOf S'.flat (φ.place o) ((S'.stk c).headD 0)) → FrameOf S.flat p ((S.stk c).headD 0) → FrameOf S'.flat (φ.place p) ((S'.stk c).headD 0) := fun hr h => by
      rcases frameOf_iff.1 h with h | ⟨o', h₁, h₂⟩
      · rw [ho] at h; cases h
      · rw [ho] at h₁; cases h₁; exact frameOf_iff.2 (.inr ⟨_, g₂, hr h₂⟩)
    cases d with
    | endV q => exact own hin (fun h => ih h hRo hW') hu
    | free q a => exact own hin.2 (fun h => ih h hRo hW') hu
    | bootExit | exit | finish => exact fr (fun h => ih h hRo hW') hu
    | _ => exact hu.elim

/-- A storage that a step ends is a part of the one that it frees, or ends with an owner (S1 §69, §70, §73). -/
theorem dies_cases {S : SC} {c l : Nat} {d : Demand Θ} (h : Dies S c d l) : (∃ p, (d = .endV p ∨ ∃ a, d = .free p a) ∧ partOf S.P l p) ∨ Under S c d l := by
  cases d with
  | free p a => exact h.imp (fun h => ⟨p, .inr ⟨a, rfl⟩, h⟩) id
  | endV | bootExit | exit | finish => exact .inr h
  | _ => exact h.elim

theorem Demand.Reowns.unbooted {d : Demand Θ} {S : SC} {p : Nat} (h : d.Reowns S p) : d.Unbooted := by
  obtain ⟨o, -, v, hv, -⟩ := h
  cases d <;> first | trivial | cases hv

/-- **A change of an owner of a leaf that ends precedes this end** (B7.28–30; S1 §63; S2 C5, C43–C46): it writes the new owner, which the next one reads, and the last one ends or is claimed there. -/
theorem Records.moves_earlier (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (hex : Excludes Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hy : annals cfg acts more j = some y) {n : Nat}
    (ih : ∀ m < n, ∀ l, Depth (cfg j).st.S.P l m → Dies (cfg j).st.S y.source.1 y.source.2.1 l → isLeaf (cfg j).st.S.P l → ∀ i x, i < j → annals cfg acts more i = some x → x.source.2.1.Touches (cfg i).st l → l < (cfg (i + 1)).st.S.P.length → Earlier (doer acts more) (annals cfg acts more) i j)
    {q : Nat} (hq : Depth (cfg j).st.S.P q n) (hu : Under (cfg j).st.S y.source.1 y.source.2.1 q) : ∀ r k, j - k ≤ r → k < j → ∀ c d o lbls new, going acts k = some (.op c (.core d) o lbls new) → d.Reowns (cfg k).st.S q → Earlier (doer acts more) (annals cfg acts more) k j
  | 0, k, hr, hkj, _, _, _, _, _, _, _ => absurd hkj (by omega)
  | r + 1, k, hr, hkj, c, d, o, lbls, new, ha, hm => by
    have hu' := h.unrolled hA.contract ht
    have sound := fun k => (hu'.arrives k).soundly hA hB
    have stepped : ∀ {k c d o lbls new}, going acts k = some (.op c (.core d) o lbls new) → ∃ w, Succ c d (cfg k).st o w (cfg (k + 1)).st := fun {k c d o lbls new} ha => by
      rcases step_shapes (hu'.step k _ ha) with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, _, _, _, w, e, -, -, -, hs, -⟩ <;> cases e
      exact ⟨w, hs⟩
    obtain ⟨w, hs⟩ := stepped ha
    have hlog := hu'.log k _ _ _ _ _ ha
    obtain ⟨o', ho', m, hmr, htm, hwm, hsm⟩ := reowned (sound (k + 1)).kernel hs hm.unbooted hm
    have hqk : q < (cfg (k + 1)).st.S.P.length := by
      unfold ownerOf at ho'; obtain ⟨pl, h, -⟩ := Option.map_eq_some_iff.1 ho'; exact lt_of_getElem? h
    have hmk : m < (cfg (k + 1)).st.S.P.length := (mem_footprint.1 hmr).1
    have hok : o' < (cfg (k + 1)).st.S.P.length := by
      unfold ownerOf at ho'; obtain ⟨pl, h, h'⟩ := Option.map_eq_some_iff.1 ho'; exact (sound (k + 1)).kernel.1.1.2.owners.2.1 q pl o' h h'
    have hreg : ∀ {k'}, k + 1 ≤ k' → m ∈ region (cfg k').st.S o' := fun h => ((hu'.widens h).footprint hok m).2 hmr
    by_cases hnext : ∃ k', k < k' ∧ k' < j ∧ ∃ c d o lbls new, going acts k' = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg k').st.S q
    · -- the next change
      obtain ⟨k', ⟨h₁, h₂, c', d', o₂, l₂, n₂, ha', hm'⟩, hmin⟩ : ∃ k', (k < k' ∧ k' < j ∧ ∃ c d o lbls new, going acts k' = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg k').st.S q) ∧ ∀ i, k < i → i < k' → ¬ ∃ c d o lbls new, going acts i = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg i).st.S q := by
        have key : ∀ n k', k' ≤ n → (k < k' ∧ k' < j ∧ ∃ c d o lbls new, going acts k' = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg k').st.S q) → ∃ k', (k < k' ∧ k' < j ∧ ∃ c d o lbls new, going acts k' = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg k').st.S q) ∧ ∀ i, k < i → i < k' → ¬ ∃ c d o lbls new, going acts i = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg i).st.S q := by
          intro n
          induction n with
          | zero => intro k' h₁ h₂; exact absurd h₂.1 (by omega)
          | succ n ih =>
            intro k' h₁ h₂
            by_cases hx : ∃ i, k < i ∧ i < k' ∧ ∃ c d o lbls new, going acts i = some (.op c (.core d) o lbls new) ∧ d.Reowns (cfg i).st.S q
            · obtain ⟨i, g₁, g₂, g₃⟩ := hx; exact ih i (by omega) ⟨g₁, by omega, g₃⟩
            · exact ⟨k', h₂, fun i g₁ g₂ g₃ => hx ⟨i, g₁, g₂, g₃⟩⟩
        obtain ⟨k', hk'⟩ := hnext; exact key k' k' (Nat.le_refl _) hk'
      obtain ⟨w', hs'⟩ := stepped ha'
      have hlog' := hu'.log k' _ _ _ _ _ ha'
      have ho₂ : ownerOf (cfg k').st.S.P q = some (.place o') := (hu'.owner_between (show k + 1 ≤ k' from h₁) hqk fun i g₁ g₂ c d o l n g₃ g₄ => hmin i (by omega) g₂ ⟨c, d, o, l, n, g₃, g₄⟩).trans ho'
      have ht' := mover_touches (sound (k' + 1)).kernel hs' hm'.unbooted hm' ho₂ (hreg h₁)
      refine Relation.TransGen.trans ?_ (moves_earlier hA hB hbl hex ht h hy ih hq hu r k' (by omega) h₂ _ _ _ _ _ ha' hm')
      by_cases hne : c = c'
      · exact .single (.own h₁ (hu'.who _ _ ha) (by rw [hu'.who _ _ ha']; exact congrArg some hne.symm))
      · exact h.contest_earlier hA hB hbl hex ht h₁ hlog hlog' hne htm ht' hmk (.inl hwm) (.inl hsm)
    · -- the last one
      have ho₂ : ownerOf (cfg j).st.S.P q = some (.place o') := (hu'.owner_between (show k + 1 ≤ j from hkj) hqk fun i g₁ g₂ c d o l n g₃ g₄ => hnext ⟨i, by omega, g₂, c, d, o, l, n, g₃, g₄⟩).trans ho'
      have hmj := hreg (show k + 1 ≤ j from hkj)
      rcases hu.up (sound j).kernel.1.1.2 ho₂ hmj with ⟨p, hd, hp⟩ | hd
      · exact h.claim_earlier hA hB hbl ht hkj hlog hy htm hmk hd hp
      · cases hq with
        | top hf => rw [ho₂] at hf; cases hf
        | @within _ o n hf hn =>
          rw [ho₂] at hf; cases hf
          obtain ⟨-, g₂, g₃⟩ := mem_footprint.1 hmj
          exact ih n (Nat.lt_succ_self n) m (hn.part (sound j).kernel.1.1.2 g₃) hd g₂ k _ hkj hlog htm hmk

/-- **Each access to a leaf precedes its end** (B3.9.2; B7.28–30; S1 §40, §69, §70, §73; S2 C7, C43–C46, C51.2(f)), for a leaf with a chain of `n` owners: the end of its owner, the reset of an arena, the exit of a frame and the end of a context. -/
theorem Records.end_deep (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (hex : Excludes Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hy : annals cfg acts more j = some y) (n : Nat) :
    ∀ l, Depth (cfg j).st.S.P l n → Dies (cfg j).st.S y.source.1 y.source.2.1 l → isLeaf (cfg j).st.S.P l → ∀ i x, i < j → annals cfg acts more i = some x → x.source.2.1.Touches (cfg i).st l → l < (cfg (i + 1)).st.S.P.length → Earlier (doer acts more) (annals cfg acts more) i j := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro l hn hd hleaf i x hij hx htx hl
  have hu := h.unrolled hA.contract ht
  have hsj := (hu.arrives j).soundly hA hB
  have hsi := (hu.arrives i).soundly hA hB
  have hlj : l < (cfg j).st.S.P.length := Nat.lt_of_lt_of_le hl (hu.widens (Nat.succ_le_of_lt hij)).len
  have hoy : ¬ y.Opens := fun ho => by rw [ho.request] at hd; exact hd
  rcases dies_cases hd with ⟨p, hd', hp⟩ | hun
  · exact h.claim_earlier hA hB hbl ht hij hx hy htx hl hd' (mem_footprint.2 ⟨hlj, hleaf, hp⟩)
  obtain ⟨-, wi, q₀, hq₀, hr₀⟩ := h.pending hA.contract ht hx
  obtain ⟨-, wj, qy, hqy, hry⟩ := h.pending hA.contract ht hy
  by_cases hne : x.source.1 = y.source.1
  · exact .single (.own hij wi (by rw [hne]; exact wj))
  have hstk : (cfg j).st.S.stk y.source.1 ≠ [] := hsj.kernel.1.1.1.nonempty _ ((hsj.live y.source.1).1 (by rw [hqy]; nofun))
  refine Classical.byContradiction fun hno => ?_
  by_cases hli : l < (cfg i).st.S.P.length
  · obtain ⟨φ, R, σ, hf, hT, harr, hR, hH, hst⟩ := h.faces hA hB hbl ht hij hx hy hne hno
    have hun' := hun.over (descends_of hsj.kernel) hT hH hf.inside hst hstk hn ((hR l).2 (.inl hli)) fun m hm q hq hu' k g₁ g₂ hK c d o lbls new ha hre => hK (h.moves_earlier hA hB hbl hex ht hy (fun m' hm' => ih m' (Nat.lt_of_lt_of_le hm' hm)) hq hu' _ k (Nat.le_refl _) g₂ c d o lbls new ha hre)
    rw [hf.fixed l hli] at hun'
    obtain ⟨q₁, hq₁', hq₁, hr₁⟩ := hf.first
    obtain ⟨q₂, -, hq₂, hr₂⟩ := hf.second
    generalize hdd : y.source.2.1.over φ = d' at hr₂ hun'
    obtain ⟨he, ha, hsh, hbo, hd'⟩ : Enabled d' σ.st ∧ Adm .typed d' σ.st .none ∧ Shape σ.st.S d' .none ∧ (∀ ps s vs, d' ≠ .launch ps s vs) ∧ Dies σ.st.S y.source.1 d' l := by
      cases d' <;> first | exact hun'.elim | exact ⟨trivial, ⟨rfl, trivial⟩, rfl, nofun, hun'⟩ | exact ⟨trivial, ⟨rfl, trivial⟩, rfl, nofun, Or.inr hun'⟩
    obtain ⟨w, s, hsu⟩ := hf.sound.doable hq₂ hr₂ he hsh
    obtain ⟨hl₂, hf₂⟩ := hf.sound.legal _ _ _ hq₂ hr₂
    -- the image of the end is done first, and the access is still pending there
    have hst' := step_native (E := Ext.empty Θ) (m := .typed) hq₂ hr₂ hl₂ he hf₂ ha
    have hs'' := (harr.next hst').soundly hA hB
    have hsu' : Succ y.source.1 d' σ.st .none (result σ.st.S d' .none) (effect y.source.1 d' .none σ.st) := ⟨hsh, hl₂.2, ((kout_agrees hsh he).1 hl₂.1 hf₂ _).2 rfl, rfl, rfl, rfl⟩
    have hkeep : (σ.next y.source.1 ⟨if d'.retires then none else some (resumeDone P (q₂.over φ) (result σ.st.S d' .none).1 (result σ.st.S d' .none).2), P.born (q₂.over φ) σ.st.S⟩ (effect y.source.1 d' .none σ.st)).Q x.source.1 = some q₁ := by
      rcases born_cases hr₂ σ.st.S with ⟨e, -⟩ | ⟨_, _, _, -, -, -, e, -⟩
      · rw [e]; exact Eq.trans (by show setAt _ _ _ _ = _; exact setAt_ne _ _ hne) hq₁
      · cases e; exact absurd rfl (hbo _ _ _)
    have hx' := succ_extends hsu'
    have hlσ : l < σ.st.S.P.length := Nat.lt_of_lt_of_le hli hf.extends_.len
    obtain ⟨t₁, -⟩ := htx.grow (hf.extends_.trans hx') (hsi.names hA hB (hu.crowded hA hB hij wi wj ⟨_, hq₀⟩ ⟨_, hqy⟩ hne hno) hq₀ hr₀) hli fun ps s vs e => ⟨h.shaped hA hB ht hx ps s vs e, hs''.shaped hkeep hr₁ ps s vs e⟩
    exact ((succ_usable hf.sound.kernel hsu' hlσ).1 (hs''.touched_usable hkeep hr₁ t₁ (Nat.lt_of_lt_of_le hlσ hx'.len))).2 hd'
  · -- the leaf is one of the frame that the step has opened: its context ends it
    obtain ⟨a, ha⟩ : ∃ a, going acts i = some a := by
      cases ha : going acts i with
      | none => rw [hu.rest i ha] at hl; exact absurd hl hli
      | some a => exact ⟨a, rfl⟩
    rcases step_shapes (hu.step i a ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, _, d, o, w, rfl, -, -, -, hs, -⟩
    · rw [e] at hl; exact hli hl
    cases Option.some.inj (hx.symm.trans (hu.log i _ _ _ _ _ ha))
    have hla : d.Launches := by
      cases d with
      | launch => trivial
      | alloc | enter | bootEnter => exact htx.elim
      | _ => have := (succ_grows hs trivial).2.1; simp only [Demand.laid, List.length_nil] at this; omega
    have hown : ownerOf (cfg (i + 1)).st.S.P l = some (.frame (cfg i).st.S.nF) := by
      cases d with
      | launch ps u vs => rw [succ_owners hs trivial, ite_eq_right hli, ite_eq_left hl]; rfl
      | _ => exact hla.elim
    have hoj : ownerOf (cfg j).st.S.P l = some (.frame (cfg i).st.S.nF) := by
      have key : ∀ k, i + 1 ≤ k → ownerOf (cfg k).st.S.P l = some (.frame (cfg i).st.S.nF) := fun k hk => by
        induction hk with
        | refl => exact hown
        | @step k hk ih => exact (hu.owner_between (Nat.le_succ k) (Nat.lt_of_lt_of_le hl (hu.widens hk).len) fun k' g₁ g₂ c d o l n _ ⟨o', g₃, _⟩ => by
            cases Nat.le_antisymm g₁ (Nat.le_of_lt_succ g₂); rw [ih] at g₃; cases g₃).trans ih
      exact key j hij
    have own : ∀ {q}, ¬ OwnedIn (cfg j).st.S.P q l := fun h => by obtain ⟨o, h, -⟩ := ownedIn_iff.1 h; rw [hoj] at h; cases h
    have hmem : (cfg i).st.S.nF ∈ (cfg j).st.S.stk y.source.1 := by
      have fr : FrameOf (cfg j).st.S.flat l (((cfg j).st.S.stk y.source.1).headD 0) → (cfg i).st.S.nF ∈ (cfg j).st.S.stk y.source.1 := fun h => by
        rcases frameOf_iff.1 h with h | ⟨o, h, -⟩
        · rw [hoj] at h
          cases hs : (cfg j).st.S.stk y.source.1 with
          | nil => exact absurd hs hstk
          | cons f fs => rw [hs] at h; cases h; exact .head _
        · rw [hoj] at h; cases h
      generalize y.source.2.1 = d at hun
      cases d with
      | endV | free => exact absurd hun own
      | bootExit | exit | finish => exact fr hun
      | _ => exact hun.elim
    have hnF : (cfg i).st.S.nF < (cfg (i + 1)).st.S.nF := by
      cases d with
      | launch ps u vs => have := (succ_grows hs trivial).2.2.1; simp only [Demand.frames] at this; omega
      | _ => exact hla.elim
    have hb := hu.frame_back hA hB (show i + 1 ≤ j from hij) hnF hmem
    obtain ⟨-, g₂, g₃⟩ := succ_stacks hsi.kernel hs
    by_cases hc : y.source.1 = (cfg i).st.S.C.length
    · cases d with
      | launch ps u vs => exact hno (.single (.created hij hx (by rw [← hc]; exact wj)))
      | _ => exact hla.elim
    · rw [g₃ _ (Ne.symm hne) fun _ => hc] at hb
      exact absurd (hsi.kernel.1.1.1.bound _ (SC.mem_frames_of hb)) (Nat.lt_irrefl _)

/-- A storage that a step has ended is not usable afterwards (B3.9.2; S1 §40): no identity comes back. -/
theorem Unrolled.ended (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {a b p : Nat} (hab : a ≤ b) (hp : p < (cfg a).st.S.P.length) (hn : ¬ (cfg a).st.S.flat.Usable p) : ¬ (cfg b).st.S.flat.Usable p := by
  induction hab with
  | refl => exact hn
  | @step b hab ih =>
    replace hab : a ≤ b := hab
    show ¬ (cfg (b + 1)).st.S.flat.Usable p
    cases ha : going acts b with
    | none => rw [h.rest b ha]; exact ih
    | some e =>
      rcases step_shapes (h.step b e ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
      · rw [e]; exact ih
      · exact fun hu => ih ((succ_usable ((h.arrives b).soundly hA hB).kernel hsu (Nat.lt_of_lt_of_le hp (h.widens hab).len)).1 hu).1

/-- **Each access to a leaf precedes the step that ends it, or is one of this step** (B3.9.2; B7.28–30; S1 §40, §69, §70, §73; S2 C7, C43–C46, C51.2(f)). No access comes after it. -/
theorem Records.end_later (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (hex : Excludes Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hx : annals cfg acts more i = some x) {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hy : annals cfg acts more j = some (.done c d o st st'))
    (hd : Dies st.S c d l) (hul : st.S.flat.Usable l) (hleaf : isLeaf st.S.P l) (htx : x.source.2.1.Touches (cfg i).st l) (hl : l < (cfg (i + 1)).st.S.P.length) : i = j ∨ Earlier (doer acts more) (annals cfg acts more) i j := by
  have hu := h.unrolled hA.contract ht
  obtain ⟨⟨lbls, new, ha⟩, rfl, rfl⟩ := hu.logged j _ _ _ _ _ hy
  have hk := ((hu.arrives j).soundly hA hB).kernel
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨f, hf, -⟩ := hul.frameOf
    obtain ⟨n, hn⟩ := FrameOf.depth hf
    exact .inr (h.end_deep hA hB hbl hex ht hy n l hn hd hleaf i x hij hx htx hl)
  · exact .inl rfl
  · obtain ⟨pl, hpl⟩ : ∃ pl, (cfg j).st.S.P[l]? = some pl := by cases hul <;> exact ⟨_, by assumption⟩
    have hlj := lt_of_getElem? hpl
    rcases step_shapes (hu.step j _ ha) with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, _, _, _, w, e, -, -, -, hs, -⟩ <;> cases e
    have hx' := (hu.widens (Nat.le_succ j)).len
    obtain ⟨-, -, q, hq, hr⟩ := h.pending hA.contract ht hx
    exact absurd (((hu.arrives i).soundly hA hB).touched_usable hq hr htx (Nat.lt_of_lt_of_le hlj (hu.widens (Nat.le_of_lt hij)).len))
      (hu.ended hA hB (show j + 1 ≤ i from hij) (Nat.lt_of_lt_of_le hlj hx') fun h' => ((succ_usable hk hs hlj).1 h').2 hd)

end

end Ern.ControlFlow
