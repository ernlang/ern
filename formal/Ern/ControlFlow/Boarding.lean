import Ern.ControlFlow.Delivery
import Ern.ControlFlow.HeadLink
import Ern.ControlFlow.Movement
import Ern.ControlFlow.Sending

/-!
# The conditions of a creation, before its success (B7.4, B7.5; S2 C4, C5)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.2.2, B7.3–5; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C4, C5; `specs/ERN_Memory_Model_Specification_v0.1.md`, §63, §72.

`SpawnValPre` reads its conditions partly on the final state, and asks for the anchor orders there. `Boarding` asks for the operands, for each transfer on the state that the earlier ones leave (a calculated state, whose legality is not supposed), and for the projection of the origins (`Attained`), and for nothing of the final state.

* `Embarks`: the conditions of one transfer to a root local of the new frame;
* `boarding_legal`: each condition of C4 and of C5 follows, those on the final state included.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-- **What the state of a transfer phase has to satisfy for the source `src` and the root local `dst` of the frame `n`** (B7.4; B7.5, phase 2; S2 C5, items 1 to 4). Nothing is said of the state after it.

* `right`: the creator exercises `Modify` on the whole source, by one provider, with its own effective mode on each leaf (§63.1, §63.4);
* `home`: the frame of the source is the current one of the creator, or an ancestor of it: the new frame descends from it, so that each anchor of what goes with the value stays above (§63.6–7);
* `alongside`: what depends on an anchor that goes with the value, or holds one, goes with it, or is in the new frame already (§63.6–7). -/
structure Embarks (k : K) (T : SC) (c n src dst : Nat) : Prop where
  usable : T.flat.Usable src
  right : ∃ g, Grounds (T.view c) .modify src g
  shape : SameShape T.P src dst
  init : ∀ l ∈ region T src, T.I l = .init
  pins : ∀ l ∈ region T src, ¬ k.Pinned l ∧ T.flat.pin l = false
  home : ∃ f, T.flat.pframe src = some f ∧ T.ancestorC f n
  alongside : ∀ q, T.flat.Usable q → ¬ GoesWith T.P src q → ∀ x, Bearing T x q → ∀ z p, T.A[T.flat.effAnchor x]? = some z → z.holder = .place p → GoesWith T.P src p → T.flat.pframe q = some n

/-- **The conditions of a creation** (B7.3–5; S2 C4.1–C4.5, C5, items 1 to 5), on the state `S` of its request: `ps` are the yielded authorities, `vs` the transfers with their destinations.

* the creator is live; each yielded authority is an active derivative that its current frame holds;
* the places of the new frame are well formed, and the destinations are distinct root locals of it;
* no yielded authority covers a leaf of a source, before any consumption;
* each transfer embarks, on the state that the earlier ones leave;
* the origin of each yielded `Modify` is not in the projection: the new frame has no route to it, whatever the modes. -/
structure Boarding (k : K) (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Prop where
  live : S.stk c ≠ []
  params : ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False
  locals : ShapeOK S.P.length ls.toShape
  fresh : ∀ v ∈ vs, FreshRootLocal S ls v.2
  distinct : (vs.map (·.2)).Nodup
  apart : ∀ a ∈ ps, ∀ v ∈ vs, ∀ l ∈ (S.view c).afp a, l ∉ footprint S.P v.1
  embarks : ∀ x ∈ transferPoints c (spawnCreate S c ls) vs, Embarks k x.1 c S.nF x.2.1 x.2.2
  hidden : ∀ p ∈ ps, OptP (S.A[p]?) (fun y => y.mode = .modify → OptP y.origin (fun o => ¬ Attained S (vs.map (·.1)) ps [] o) True) True

section
variable {k : K} {S T : SC} {c n : Nat} {ls : LocalShape}

/-- A root local of the frame `n` that no transfer has filled yet. -/
structure Berthed (T : SC) (n d : Nat) : Prop where
  root : ∃ pl, T.P[d]? = some pl ∧ pl.owner = .frame n ∧ pl.parent = none
  alive : T.flat.Usable d
  blank : ∀ l ∈ region T d, T.I l = .uninit

/-- The state of a transfer phase, on the way of the creation of the frame `n` by `c`: `N` is the number of the places before it. -/
structure Underway (T : SC) (c n N : Nat) (vs : List (Nat × Nat)) : Prop where
  kernel : KInvCA T
  live : T.Live c
  frame : n ∈ T.frames
  vacant : ∀ v ∈ vs, Berthed T n v.2 ∧ N ≤ v.2
  distinct : (vs.map (·.2)).Nodup
  old : ∀ (j p : Nat) (y : Authority), T.A[j]? = some y → y.holder = .place p → ∀ l ∈ y.footprint, l < N

theorem berthed_root {d r : Nat} (h : Berthed T n d) (hr : partOf T.P d r) : r = d := by
  obtain ⟨pl, h₁, -, h₃⟩ := h.root
  rcases hr.2 with h | h
  · exact h.symm
  · exfalso
    obtain ⟨o, ho, -⟩ := mem_chain h
    have ho : (T.P[d]?).bind (·.parent) = some o := ho
    rw [h₁] at ho; rw [show (some pl).bind (·.parent) = pl.parent from rfl, h₃] at ho; cases ho

/-- An anchor stays above when the frame goes down the ancestry (S1 §39, §44; S2 C3). -/
theorem effAnchor_below (hfr : FramesC T) {x f g : Nat} (h : EffAnchorOKC T x (some f)) (hf : T.ancestorC f g) : EffAnchorOKC T x (some g) := by
  unfold EffAnchorOKC at h ⊢
  cases hz : T.A[T.flat.effAnchor x]? with
  | none => rw [hz] at h; exact h.elim
  | some z =>
    rw [hz] at h
    simp only [OptP] at h ⊢
    cases hh : T.flat.hframe z.holder with
    | none => rw [hh] at h; exact h.elim
    | some e => rw [hh] at h; exact ancestorC_trans hfr h hf

/-- **One phase** (B7.5, phase 2): the next state on the way, and the conditions of the inherited transfer; that on the self-blocking reads the final state (S2 C5.4). -/
theorem embarks_phase {N : Nat} {v : Nat × Nat} {vs : List (Nat × Nat)} (hu : Underway T c n N (v :: vs)) (h : Embarks k T c n v.1 v.2) :
    Underway (transferEffC T c v.1 v.2) c n N vs ∧ ∀ fin : S3, (∀ j ∈ List.range (T.view c).A.length, OptP ((T.view c).A[j]?) (fun y => heldIn (T.view c).P v.1 y.holder) False → ¬ SelfLock fin j) → ValTransferPre k fin T c v.1 v.2 := by
  obtain ⟨src, dst⟩ := v
  have hk := hu.kernel
  have hw : WF3 T.flat := hk.1.1.2
  obtain ⟨hb, hN⟩ := hu.vacant _ (.head _)
  obtain ⟨pd, hpd, hod, -⟩ := hb.root
  have hfd : T.flat.pframe dst = some n := pframe_iff.2 (.frame hpd hod)
  obtain ⟨f, hf, hfn⟩ := h.home
  have hnd : ¬ OwnedIn T.P src dst := fun ho => by
    cases ho with
    | direct h₁ h₂ => cases hpd.symm.trans h₁; rw [hod] at h₂; cases h₂
    | step h₁ h₂ => cases hpd.symm.trans h₁; rw [hod] at h₂; cases h₂
  have hpass : Passage k T c src dst := {
    usable := ⟨h.usable, hb.alive⟩
    right := h.right
    shape := h.shape
    init := h.init
    blank := fun l hl e => by rw [hb.blank l hl] at e; cases e
    pins := h.pins
    inner := fun q hq hg x hx _ => by
      have h₁ := carried_ordered hk hq hx
      rw [goes_frame hk hq hg, hf] at h₁
      rw [hfd]; exact effAnchor_below hk.1.1.1 h₁ hfn
    outer := fun q hq hg x hx z p hz hh hp f' g' hg' hf' => by
      have := h.alongside q hq hg x hx z p hz hh hp
      rw [this] at hf'; rw [hfd] at hg'
      cases hf'; cases hg'
      exact ancestorC_refl hu.frame
    apart := hnd
    alone := fun j r r' y hy _ hh _ hc l hl hp => by
      have h₁ := hu.old j r y hy hh l hl
      have h₂ := partOf_le hp
      have h₃ := partOf_le (corr_partOf (s := T.flat) hw hb.alive.lt _ _ _ (Nat.lt_succ_self _) hc)
      omega }
  have ok := hpass.clauses hk hu.live
  refine ⟨?_, fun fin hself => ⟨ok.srcUsable, ok.dstUsable, ok.srcRight, ok.sameShape, ok.srcInit, hb.blank, ok.disjoint, ok.noOutsideDerived, ok.notPinned, ok.depsValid, hself⟩⟩
  have hkb : TransferPreserveAux.KBase T := ⟨hk.1.1.1, hw, hk.1.2.1.1.1, hk.1.2.1.1.2.1, hk.1.2.1.1.2.2.1, hk.1.2.1.2.2, hk.2.1, hk.2.2⟩
  have hkb' := TransferPreserveAux.transfer_base hkb hu.live ok.srcUsable ok.dstUsable ok.depsValid ok.sameShape ok.disjoint ok.dstUsableAfter
  have hd := hu.distinct
  rw [List.map_cons, List.nodup_cons] at hd
  refine ⟨PreservationAux.kInvCA_of hkb'.1 hkb'.2 ok.anchorOrder (held_of_order ok.anchorOrder hkb'.2.2.2.2.2.2.2), hu.live, hu.frame, fun w hw' => ?_, hd.2, fun j p y hy hh l hl => ?_⟩
  · obtain ⟨hbw, hNw⟩ := hu.vacant w (.tail _ hw')
    obtain ⟨pw, hpw, how, hrw⟩ := id hbw.root
    have hne : w.2 ≠ dst := fun e => hd.1 (List.mem_map.2 ⟨w, hw', e⟩)
    have hnw : ¬ OwnedIn T.P src w.2 := fun ho => by
      cases ho with
      | direct h₁ h₂ => cases hpw.symm.trans h₁; rw [how] at h₂; cases h₂
      | step h₁ h₂ => cases hpw.symm.trans h₁; rw [how] at h₂; cases h₂
    refine ⟨⟨⟨pw, ?_, how, hrw⟩, usable_stays (s := T.flat) hbw.alive hnw, fun l hl => ?_⟩, hNw⟩
    · show (transferEff T.flat src dst).P[w.2]? = _
      rw [transfer_P_get, show T.flat.P[w.2]? = some pw from hpw]; simp [how, heldIn]
    · have hl : l ∈ region T w.2 := by have := hl; unfold region at this ⊢; rwa [show footprint (transferEffC T c src dst).P w.2 = footprint T.P w.2 from transfer_footprint (T.view c) src dst w.2] at this
      show (if l ∈ footprint T.P dst then InitSt.init else if l ∈ footprint T.P src then .moved else T.I l) = _
      rw [ite_eq_right fun h' => ?_, ite_eq_right fun h' => ?_]
      · exact hbw.blank l hl
      · have h₁ := h.init l h'; rw [hbw.blank l hl] at h₁; cases h₁
      · rcases SyncInitAux.partOf_total hw _ l (Nat.lt_succ_self _) (mem_footprint.1 hl).2.2 (mem_footprint.1 h').2.2 with h₁ | h₁
        · exact hne (berthed_root hbw h₁).symm
        · exact hne (berthed_root hb h₁)
  · have hy' : (transferEff T.flat src dst).A[j]? = some y := hy
    rw [transfer_A_get] at hy'
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy'
    split at hh
    · rename_i hin
      cases hh₀ : y₀.holder with
      | frame g => rw [hh₀] at hin; exact hin.elim
      | place r => exact hu.old j r y₀ hy₀ hh₀ l (by split at hl <;> exact hl)
    · exact hu.old j p y₀ hy₀ hh l (by split at hl <;> exact hl)

/-- **All the phases** (B7.5, phase 2; S2 C5.2), one after the other: `fin` is a final state where the places hold what the last phase has left them. -/
theorem embarks_all {fin : S3} {N : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, Underway T c n N vs → (∀ x ∈ transferPoints c T vs, Embarks k x.1 c n x.2.1 x.2.2) →
    (∀ (j r : Nat) (z : Authority), fin.A[j]? = some z → z.holder = .place r → (transfersEff c T vs).A[j]? = some z) →
    ValTransfersPre k fin c T vs ∧ Underway (transfersEff c T vs) c n N [] ∧ ∀ (j r : Nat) (z : Authority), (transfersEff c T vs).A[j]? = some z → z.holder = .place r → (∃ y, T.A[j]? = some y ∧ y.holder = .place r) ∨ N ≤ r
  | [], T, hu, _, _ => ⟨trivial, ⟨hu.kernel, hu.live, hu.frame, nofun, .nil, hu.old⟩, fun _ _ z hz hh => .inl ⟨z, hz, hh⟩⟩
  | v :: vs, T, hu, he, hfin => by
    obtain ⟨hu₁, hpre⟩ := embarks_phase hu (he _ (.head _))
    obtain ⟨h₁, h₂, h₃⟩ := embarks_all (T := transferEffC T c v.1 v.2) hu₁ (fun x hx => he x (.tail _ hx)) hfin
    obtain ⟨hb, hN⟩ := hu.vacant v (.head _)
    have hget : ∀ {j : Nat} {y₁ : Authority} {r : Nat}, (transferEffC T c v.1 v.2).A[j]? = some y₁ → y₁.holder = .place r → ∃ y, T.A[j]? = some y ∧ (heldIn T.P v.1 y.holder ∧ N ≤ r ∨ ¬ heldIn T.P v.1 y.holder ∧ y.holder = .place r) := fun {j y₁ r} h hh => by
      have h : (transferEff T.flat v.1 v.2).A[j]? = some y₁ := h
      rw [transfer_A_get] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨y, hy, ?_⟩
      split at hh
      · rename_i hin
        cases hyh : y.holder with
        | frame g => rw [hyh] at hin; exact hin.elim
        | place p =>
          rw [show (_ : Authority).holder = mvTo T.P v.1 v.2 y.holder from rfl, hyh] at hh
          rw [hyh] at hin
          exact .inl ⟨hin, Nat.le_trans hN (mvTo_beyond hu.kernel.1.1.2 hb.alive.lt hh)⟩
      · rename_i hin; exact .inr ⟨hin, hh⟩
    refine ⟨⟨hpre fin fun j _ hj hself => ?_, h₁⟩, h₂, fun j r z hz hh => ?_⟩
    · unfold SelfLock at hself
      cases hz : fin.A[j]? with
      | none => rw [hz] at hself; exact hself
      | some z =>
        rw [hz] at hself
        obtain ⟨-, l, hl, hl'⟩ := hself
        cases hh : z.holder with
        | frame g => rw [hh] at hl'; cases hl'
        | place r =>
          rw [hh] at hl'
          have hz' := hfin j r z hz hh
          have hNr : N ≤ r := by
            rcases h₃ j r z hz' hh with ⟨y₁, hy₁, hh₁⟩ | h
            · obtain ⟨y, hy, ⟨-, h⟩ | ⟨hn, -⟩⟩ := hget hy₁ hh₁
              · exact h
              · rw [show (T.view c).A[j]? = some y from hy] at hj; exact absurd hj hn
            · exact h
          have h₄ := h₂.old j r z hz' hh l hl
          have h₅ := partOf_le (mem_footprint.1 (show l ∈ footprint fin.P r from hl')).2.2
          omega
    · rcases h₃ j r z hz hh with ⟨y₁, hy₁, hh₁⟩ | h
      · obtain ⟨y, hy, ⟨-, h⟩ | ⟨-, h⟩⟩ := hget hy₁ hh₁
        · exact .inr h
        · exact .inl ⟨y, hy, h⟩
      · exact .inr h

variable {ps : List Nat} {vs : List (Nat × Nat)}

/-- The state after the phase of creation is on the way (S2 C4, C5.1; B7.5, phase 1). -/
theorem underway_start (hk : KInvCA S) (hlv : S.stk c ≠ []) (hls : ShapeOK S.P.length ls.toShape) (hfr : ∀ v ∈ vs, FreshRootLocal S ls v.2) (hd : (vs.map (·.2)).Nodup) : Underway (spawnCreate S c ls) c S.nF S.P.length vs := by
  have hlive : S.Live c := SC.live_of_stk hlv
  have hpre : SpawnPre S c [] ls := ⟨hlv, nofun, hls, nofun, spawn_anchored hk hlv nofun⟩
  have hc : c < S.C.length := Classical.byContradiction fun hn => hlv (by unfold SC.stk; rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)])
  refine ⟨spawn_preservesC hk (Guarded.ok_iff.2 ⟨hpre, rfl⟩), ?_, ?_, fun v hv => ?_, hd, fun j p y hy hh l hl => ?_⟩
  · refine SC.live_of_stk ?_
    rw [spawnCreate, PreservationAux.spawn_stk, ite_eq_left hc]; exact hlv
  · exact ((PreservationAux.spawn_push (ps := []) (ls := ls) hk.1.1.1 hlv).mem _).2 (.inl rfl)
  · have hN : S.P.length ≤ v.2 := by obtain ⟨i, -, e⟩ := hfr v hv; omega
    obtain ⟨pl, hpl, ho⟩ := fresh_root (a := c) (hfr v hv)
    have hpar : pl.parent = none := by
      obtain ⟨i, hi, e⟩ := hfr v hv
      have hil : i < ls.toShape.length := List.mem_range.1 (List.mem_filter.1 hi).1
      rw [e] at hpl
      have hpl : (enterP (S.view c) ls)[S.P.length + i]? = some pl := hpl
      simp only [enterP, shapeP, SC.view, SC.flat] at hpl
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hil] at hpl
      cases hpl
      simpa using (List.mem_filter.1 hi).2
    refine ⟨⟨⟨pl, hpl, ho, hpar⟩, ?_, fun l hl => ?_⟩, hN⟩
    · refine .frame hpl ?_ ho ?_
      · show (if S.P.length ≤ v.2 then false else S.dead v.2) = false
        exact ite_eq_left hN
      · exact ((PreservationAux.spawn_push (ps := []) (ls := ls) hk.1.1.1 hlv).mem _).2 (.inl rfl)
    · have := partOf_le (mem_footprint.1 hl).2.2
      show (if S.P.length ≤ l then InitSt.uninit else S.I l) = _
      exact ite_eq_left (Nat.le_trans hN this)
  · rcases launch_auth (vs := []) (show (launchEff S c [] ls []).A[j]? = some y from hy) with ⟨y₀, hy₀, hu, -⟩ | ⟨-, hr⟩
    · rw [hu.footprint] at hl; exact (hk.1.1.2.footprints j y₀ hy₀ l hl).1
    · rw [hr.holder] at hh; cases hh

theorem Boarding.underway (hk : KInvCA S) (h : Boarding k S c ps ls vs) : Underway (spawnCreate S c ls) c S.nF S.P.length vs := underway_start hk h.live h.locals h.fresh h.distinct

/-- The new frame is the current one of the created context (S2 C4). -/
theorem created_top : ((launchEff S c ps ls vs).view S.C.length).top = S.nF := by
  refine SC.view_top (rest := []) ?_
  have hC : (launchEff S c ps ls vs).C = (spawnEff S c ps ls).C := by
    cases vs with
    | nil => rfl
    | cons v vs => exact transfersEff_C c (spawnCreate S c ls) (v :: vs)
  have : (launchEff S c ps ls vs).stk S.C.length = (spawnEff S c ps ls).stk S.C.length := by unfold SC.stk; rw [hC]
  rw [this, PreservationAux.spawn_stk, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

/-- An origin that the projection does not reach is protected (S1 §72.3; S2 C4.5, C5.4): the new frame has no exercise of it, in either mode. -/
theorem unattained_hidden (hk : KInvCA S) (hp : Loaded k S c ps ls vs) (hh : ∀ p ∈ ps, OptP (S.A[p]?) (fun y => y.mode = .modify → OptP y.origin (fun o => ¬ Attained S (vs.map (·.1)) ps [] o) True) True) :
    ∀ p ∈ ps, ParamOriginHidden ((launchEff S c ps ls vs).view S.C.length) p := by
  intro p hpm
  obtain ⟨y, hy⟩ : ∃ y, S.A[p]? = some y := by
    have := hp.params p hpm
    cases h : S.A[p]? with
    | none => rw [show (S.view c).A[p]? = none from h] at this; exact this.elim
    | some y => exact ⟨y, rfl⟩
  have hh := hh p hpm
  rw [hy] at hh
  obtain ⟨z, hz, hu, -⟩ := launch_auth_old (c := c) (ps := ps) (ls := ls) (vs := vs) hy
  unfold ParamOriginHidden
  rw [show ((launchEff S c ps ls vs).view S.C.length).A[p]? = some z from hz]
  intro hm
  have hh := hh (hu.mode ▸ hm)
  rw [hu.origin]
  cases ho : y.origin with
  | none => trivial
  | some b =>
    rw [ho] at hh
    have hbl : b < S.A.length := Nat.lt_trans (hk.1.1.2.origins p y b hy ho) (lt_of_getElem? hy)
    have no : ∀ {m : Mode}, ¬ ((launchEff S c ps ls vs).view S.C.length).ExercisableAt b m := fun he => by
      have := grasped_of_exercise he
      rw [created_top] at this
      exact hh (grasped_attained hk hp hbl this)
    exact ⟨no, no⟩

/-- **Each condition of C4 and of C5 follows from the conditions of the creation** (B7.4; B7.5; S2 C4.1–C4.5, C5): the phases, the check of the yielded authorities after the transfers, both anchor orders, the usability of the destinations and the protection of the origins on the final state. No condition on the final state is a premise, and no success is. -/
theorem boarding_legal (hk : KInvCA S) (h : Boarding k S c ps ls vs) : LaunchPre k S c ps ls vs := by
  have hlive : S.Live c := SC.live_of_stk h.live
  have hc : c < S.C.length := Classical.byContradiction fun hn => h.live (by unfold SC.stk; rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)])
  have hu := h.underway hk
  cases hvs : vs with
  | nil =>
    subst hvs
    have hl : Loaded k S c ps ls [] := ⟨h.live, h.params, h.locals, nofun, S.flat, trivial⟩
    exact ⟨h.live, h.params, h.locals, unattained_hidden hk hl h.hidden, spawn_anchored hk h.live h.params⟩
  | cons v₀ vs₀ =>
    rw [← hvs]
    have hE : launchEff S c ps ls vs = spawnValEff S c ps ls vs := by rw [hvs]; rfl
    suffices SpawnValPre k S c ps ls vs by rw [hvs] at this ⊢; exact this
    obtain ⟨h₁, h₂, h₃⟩ := embarks_all (k := k) (fin := (spawnValEff S c ps ls vs).flat) hu h.embarks fun j r z hz hh => by
      have hz : (yieldEff (transfersEff c (spawnCreate S c ls) vs) ps S.nF).A[j]? = some z := hz
      rw [SyncInitAux.yield_get] at hz
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
      unfold TransferPreserveAux.yieldF at hh ⊢
      split at hh
      · cases hh
      · rename_i hn; rw [ite_eq_right hn]; exact hy
    have hl : Loaded k S c ps ls vs := ⟨h.live, h.params, h.locals, h.fresh, _, h₁⟩
    obtain ⟨hb₁, hb₂⟩ := hl.base hk
    -- the yielded authorities after the transfers
    have hstk : (transfersEff c (spawnCreate S c ls) vs).stk c = S.stk c := by
      have : (transfersEff c (spawnCreate S c ls) vs).stk c = (spawnCreate S c ls).stk c := by unfold SC.stk; rw [transfersEff_C]
      rw [this, spawnCreate, PreservationAux.spawn_stk, ite_eq_left hc]
    obtain ⟨t, rest, ht⟩ := List.exists_cons_of_ne_nil h.live
    have htop : (S.view c).top = t := SC.view_top ht
    have htop' : ((transfersEff c (spawnCreate S c ls) vs).view c).top = t := SC.view_top (hstk.trans ht)
    have param : ∀ a ∈ ps, ∃ y, (transfersEff c (spawnCreate S c ls) vs).A[a]? = some y ∧ y.active = true ∧ y.holder = .frame t ∧ y.origin ≠ none := fun a ha => by
      have hpa := h.params a ha
      cases hy : S.A[a]? with
      | none => rw [show (S.view c).A[a]? = none from hy] at hpa; exact hpa.elim
      | some y =>
        rw [show (S.view c).A[a]? = some y from hy, htop] at hpa
        obtain ⟨ya, yh, yo⟩ := hpa
        obtain ⟨z₀, hz₀, hu₀, h₀⟩ := launch_auth_old (c := c) (ps := []) (ls := ls) (vs := []) hy
        have hh₀ : z₀.holder = .frame t := by
          rcases h₀ with ⟨hm, -⟩ | ⟨-, hr⟩
          · cases hm
          · rw [yh] at hr; exact hr.frame
        have hlen : a < (transfersEff c (spawnCreate S c ls) vs).A.length := by rw [(transfers_deps c vs _).1]; exact lt_of_getElem? hz₀
        obtain ⟨z, hz⟩ : ∃ z, (transfersEff c (spawnCreate S c ls) vs).A[a]? = some z := ⟨_, List.getElem?_eq_getElem hlen⟩
        obtain ⟨z₁, hz₁, hu₁, hr₁⟩ := transfers_auth c vs (spawnCreate S c ls) a z hz
        cases (show (spawnCreate S c ls).A[a]? = some z₀ from hz₀).symm.trans hz₁
        rw [hh₀] at hr₁
        exact ⟨z, hz, hu₁.active.trans (hu₀.active.trans ya), hr₁.frame, by rw [hu₁.origin, hu₀.origin]; exact yo⟩
    have hyb : TransferPreserveAux.KBase (spawnValEff S c ps ls vs) := by
      refine TransferPreserveAux.transfers_base (spawnCreate S c ls) vs h₁ ?_ hb₂ fun a ha y hy => ?_
      · rw [TransferPreserveAux.create_yield fun a ha => by
          have := h.params a ha
          cases hy : S.A[a]? with
          | none => rw [show (S.view c).A[a]? = none from hy] at this; exact this.elim
          | some y => exact lt_of_getElem? hy]
        exact TransferPreserveAux.spawn_base hk h.live h.params h.locals
      · rcases launch_auth (vs := []) (show (launchEff S c [] ls []).A[a]? = some y from hy) with ⟨y₀, hy₀, -, ⟨hm, -⟩ | ⟨-, hr⟩⟩ | ⟨-, hr⟩
        · cases hm
        · have := h.params a ha
          rw [show (S.view c).A[a]? = some y₀ from hy₀] at this
          rw [this.2.1] at hr
          exact ⟨_, hr.frame⟩
        · exact ⟨_, hr.holder⟩
    have horder : AnchorOrderC (spawnValEff S c ps ls vs) := by
      intro q hq x hx
      have hq₁ : (transfersEff c (spawnCreate S c ls) vs).flat.Usable q := (S3.Usable.congr (s := (transfersEff c (spawnCreate S c ls) vs).flat) (s' := (spawnValEff S c ps ls vs).flat) rfl rfl rfl).1 hq
      have h₄ := h₂.kernel.1.2.1.2.1 q hq₁ x hx
      obtain ⟨z, g, hz, za, zo, -⟩ := anchor_active h₂.kernel (h₂.kernel.1.2.1.1.2.2.1 q hq₁ x hx)
      have hsk := yield_skel (transfersEff c (spawnCreate S c ls) vs) ps S.nF
      have he : (spawnValEff S c ps ls vs).flat.effAnchor x = (transfersEff c (spawnCreate S c ls) vs).flat.effAnchor x := effAnchor_congr (congrFun hsk.ancs x)
      have hz' : (spawnValEff S c ps ls vs).A[(spawnValEff S c ps ls vs).flat.effAnchor x]? = some z := by
        rw [he]
        show (yieldEff (transfersEff c (spawnCreate S c ls) vs) ps S.nF).A[_]? = _
        rw [SyncInitAux.yield_get, hz, Option.map_some]
        unfold TransferPreserveAux.yieldF
        rw [ite_eq_right fun hm => ?_]
        obtain ⟨y, hy, -, -, yo⟩ := param _ hm
        cases hz.symm.trans hy; exact yo zo
      rw [show (spawnValEff S c ps ls vs).flat.pframe q = (transfersEff c (spawnCreate S c ls) vs).flat.pframe q from S3.pframe_congr (s := (transfersEff c (spawnCreate S c ls) vs).flat) (s' := (spawnValEff S c ps ls vs).flat) rfl q]
      exact (ReparentAux.effAnchorOKC_of_same hz hz' (by cases z.holder with
        | frame => rfl
        | place p => exact S3.pframe_congr (s := (transfersEff c (spawnCreate S c ls) vs).flat) (s' := (spawnValEff S c ps ls vs).flat) rfl p) fun _ _ _ _ => Iff.rfl).2 h₄
    exact {
      creatorLive := h.live
      params := h.params
      localsOK := h.locals
      freshDst := h.fresh
      transfers := h₁
      paramsApart := h.apart
      paramsAtYield := fun a ha => by
        obtain ⟨y, hy, ya, yh, yo⟩ := param a ha
        rw [show ((transfersEff c (spawnCreate S c ls) vs).view c).A[a]? = some y from hy, htop']
        exact ⟨ya, yh, yo⟩
      anchorOrder := horder
      dstUsableAfter := fun v hv => by
        have := (transfers_usable h₁ hb₁ hb₂ (q := v.2)).2 (hu.vacant v hv).1.alive
        exact (S3.Usable.congr (s := (transfersEff c (spawnCreate S c ls) vs).flat) (s' := (spawnValEff S c ps ls vs).flat) rfl rfl rfl).2 this
      originHidden := by have := unattained_hidden hk hl h.hidden; rwa [hE] at this
      anchorOrderHeld := held_of_order horder hyb.2.2.2.2.2.2.2 }

end

/-! ## The values that move alone (B7.3; B5.4.1) -/

/-- **The authority `a` has its own mode `Modify` on the place `p`** (S1 §43): the frame `f` holds it, it covers the place, and no active authority that derives from it covers a leaf of it. A derivative that has ended does not count, nor one on other leaves. -/
structure Master (S : SC) (f a p : Nat) : Prop where
  get : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l ∈ region S p, l ∈ y.footprint
  clear : ∀ l ∈ region S p, ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.active = true → a ∈ S.flat.ancs j → l ∉ z.footprint

theorem Master.effective {S : SC} {f a p : Nat} (h : Master S f a p) : ∀ l ∈ region S p, Access.effective S.flat a l = some .modify := fun l hl => by
  obtain ⟨y, hy, ya, ym, -, hc⟩ := h.get
  rw [effective_eq (s := S.flat) hy ya (hc l hl), ym]
  have : descModes S.flat a l = [] := by
    unfold descModes
    rw [List.filterMap_eq_nil_iff]
    intro j _
    cases hz : S.flat.A[j]? with
    | none => rfl
    | some z => exact ite_eq_right fun hj => h.clear l hl j z hz hj.1 hj.2.2 hj.2.1
  rw [this]; rfl

/-- The root authority of a local and the authority of a place that nothing derives from are two cases of it. -/
theorem master_of_sway {S : SC} {f a p : Nat} (h : Destined S a f p ∨ Local S f a p) : Master S f a p := by
  have hc : Childless S a := h.elim (·.childless) (·.childless)
  refine ⟨?_, fun l _ j z _ _ hj => absurd hj (hc.not_anc _ j (Nat.lt_succ_self j))⟩
  rcases h with h | h
  · obtain ⟨ls, ⟨y, hy, ya, -, yh, ym, rfl⟩, hls⟩ := h.auth
    exact ⟨y, hy, ya, ym, yh, fun l hl => (hls l).2 hl⟩
  · obtain ⟨y, hy, ya, -, ym, yh, hls⟩ := h.root
    exact ⟨y, hy, ya, ym, yh, fun l hl => (hls l).2 hl⟩

/-- **A source that moves alone** (B7.3, direct move; S1 §63): the frame `f` holds its provider, which has its own mode on it; the value holds no active authority, owns no usable storage and has no dependence. -/
structure Fare (k : K) (T : SC) (f a p : Nat) : Prop where
  sway : Master T f a p
  plain : Plain T p
  usable : T.flat.Usable p
  init : ∀ l ∈ region T p, T.I l = .init
  pins : ∀ l ∈ region T p, ¬ k.Pinned l ∧ T.flat.pin l = false

section
variable {k : K} {T : SC} {c n f a p : Nat} {v : Nat × Nat}

/-- The phase of another value that moves alone changes nothing of it (S1 §63, effect; S2 C5.2). -/
theorem Fare.phase (h : Fare k T f a p) (hv : Plain T v.1) (hvu : T.flat.Usable v.1) (hb : Berthed T n v.2) (hw : WF3 T.flat) (hap : ¬ overlap T.P p v.1) : Fare k (transferEffC T c v.1 v.2) f a p := by
  obtain ⟨src, dst⟩ := v
  have hA : ∀ {j : Nat} {y : Authority}, T.A[j]? = some y → (transferEffC T c src dst).A[j]? = some (if heldIn T.P src y.holder then { y with holder := mvTo T.P src dst y.holder } else y) := fun {j y} hy => by
    show (transferEff T.flat src dst).A[j]? = _
    rw [transfer_A_get, show T.flat.A[j]? = some y from hy]; rfl
  have hA' : ∀ {j : Nat} {z : Authority}, (transferEffC T c src dst).A[j]? = some z → ∃ y, T.A[j]? = some y ∧ z.active = y.active ∧ z.origin = y.origin ∧ (y.active = true → z = y) := fun {j z} hz => by
    have hz : (transferEff T.flat src dst).A[j]? = some z := hz
    rw [transfer_A_get] at hz
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
    refine ⟨y, hy, by split <;> rfl, by split <;> rfl, fun ya => ite_eq_right fun hin => ?_⟩
    cases hh : y.holder with
    | frame g => rw [hh] at hin; exact hin
    | place q => rw [hh] at hin; exact hv.holds j y hy ya q hh hin
  have hreg : ∀ q, region (transferEffC T c src dst) q = region T q := fun q => transfer_footprint T.flat src dst q
  have hpart : ∀ {r q}, partOf (transferEffC T c src dst).P r q ↔ partOf T.P r q := fun {r q} => transfer_partOf T.flat src dst r q
  have hanc : ∀ j, (transferEffC T c src dst).flat.ancs j = T.flat.ancs j := fun j => congrFun (transfer_skel T.flat src dst).ancs j
  have hrootp : ∀ {l}, l ∈ region T p → l ∉ footprint T.P dst ∧ l ∉ footprint T.P src := fun {l} hl => by
    refine ⟨fun h' => ?_, fun h' => hap ⟨l, hl, h'⟩⟩
    have h₁ := h.init l hl
    rw [hb.blank l h'] at h₁; cases h₁
  refine ⟨?_, ⟨fun j z hz za q hh hp => ?_, fun q hq pl r hpl ho hp => ?_, fun r hr => ?_⟩, ?_, fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨y, hy, ya, ym, yh, hcov⟩ := h.sway.get
    refine ⟨⟨y, by rw [hA hy, ite_eq_right (by rw [yh]; exact id)], ya, ym, yh, fun l hl => hcov l (by rwa [hreg] at hl)⟩, fun l hl j z hz za hj hlz => ?_⟩
    obtain ⟨y', hy', hya, -, hzy⟩ := hA' hz
    cases hzy (hya ▸ za)
    rw [hreg] at hl; rw [hanc] at hj
    exact h.sway.clear l hl j _ hy' za hj hlz
  · obtain ⟨y, hy, hya, -, hzy⟩ := hA' hz
    have ya : y.active = true := hya ▸ za
    cases hzy ya
    exact h.plain.holds j _ hy ya q hh (hpart.1 hp)
  · have hq₀ : T.flat.Usable q := transfer_usable_back (s := T.flat) hw hvu hq
    have hpl : (transferEff T.flat src dst).P[q]? = some pl := hpl
    rw [transfer_P_get] at hpl
    obtain ⟨pl₀, hpl₀, rfl⟩ := Option.map_eq_some_iff.1 hpl
    split at ho
    · rename_i hin
      cases hh : pl₀.owner with
      | frame g => rw [hh] at hin; exact hin.elim
      | place o => rw [hh] at hin; exact hv.owns q hq₀ pl₀ o hpl₀ hh hin
    · exact h.plain.owns q hq₀ pl₀ r hpl₀ ho (hpart.1 hp)
  · show (if partOf T.P r src then [] else T.D r ++ movedTo T.flat src dst r) = []
    split
    · rfl
    · rw [h.plain.deps r (hpart.1 hr), List.nil_append]
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      obtain ⟨r₀, hr₀, -, hx⟩ := PreservationAux.mem_movedTo'.1 hx
      rw [show T.flat.D r₀ = [] from hv.deps r₀ hr₀] at hx; cases hx
  · exact usable_stays (s := T.flat) h.usable (hv.not_owned h.usable)
  · rw [hreg] at hl
    show (if l ∈ footprint T.P dst then InitSt.init else if l ∈ footprint T.P src then .moved else T.I l) = _
    rw [ite_eq_right (hrootp hl).1, ite_eq_right (hrootp hl).2]; exact h.init l hl
  · rw [hreg] at hl; exact h.pins l hl

/-- **A value that moves alone embarks** (B7.4; S1 §63.1–§63.7): its provider is its only effective right, nothing goes with it, and nothing depends on it. -/
theorem Fare.embarks (h : Fare k T f a p) (hk : KInvCA T) (ht : (T.view c).top = f) {dst : Nat} (hsh : SameShape T.P p dst) (hhome : ∃ g, T.flat.pframe p = some g ∧ T.ancestorC g n) : Embarks k T c n p dst where
  usable := h.usable
  right := by
    have : HasRight (T.view c) .modify p := by
      obtain ⟨y, hy, ya, ym, yh, -⟩ := h.sway.get
      exact ⟨a, List.mem_range.2 (lt_of_getElem? hy), .base hy ya (by rw [ym]; decide) (by rw [yh, ht]), fun l hl => by rw [show Access.effective (T.view c) a l = _ from h.sway.effective l hl]; decide⟩
    obtain ⟨g, h₁, h₂, h₃⟩ := this
    exact ⟨g, h₁, h₂, h₃⟩
  shape := hsh
  init := h.init
  pins := h.pins
  home := hhome
  alongside := fun q hq hn x hx z r hz hh hg => by
    exfalso
    obtain ⟨z', g, hz', za, zo, -⟩ := anchor_active hk (carried_active hk hq hx)
    cases hz.symm.trans hz'
    have hr : T.flat.Usable r := by have := hk.1.1.2.holders _ z hz za; rw [hh] at this; exact this
    rcases hg with hg | hg
    · exact h.plain.holds _ z hz za r hh hg
    · exact h.plain.not_owned hr hg

/-- A transfer keeps the parts of the places (S1 §40, §63). -/
theorem transfer_extends {src dst : Nat} : Extends T.P (transferEffC T c src dst).P := by
  have hl : (transferEffC T c src dst).P.length = T.P.length := transfer_len T.flat src dst
  have hp : parentOf (transferEffC T c src dst).P = parentOf T.P := transfer_parentOf T.flat src dst
  exact ⟨Nat.le_of_eq hl.symm, fun q _ => congrFun hp q, fun q r hq h => (Extends.refl T.P).fresh q r hq (by rw [← congrFun hp q]; exact h)⟩

/-- **All the values of a creation that move alone embark, each one on the state that the earlier ones have left** (B7.4; B7.5, phase 2), in their order, if no two of them have a common leaf. The conditions are read on the state before the first one. -/
theorem fares_embark {N : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, Underway T c n N vs → (T.view c).top = f → (∀ v ∈ vs, (∃ a, Fare k T f a v.1) ∧ SameShape T.P v.1 v.2 ∧ ∃ g, T.flat.pframe v.1 = some g ∧ T.ancestorC g n) → (vs.Pairwise fun v w => ¬ overlap T.P w.1 v.1) →
    ∀ x ∈ transferPoints c T vs, Embarks k x.1 c n x.2.1 x.2.2
  | [], _, _, _, _, _, x, hx => by cases hx
  | v :: vs, T, hu, ht, hf, hd, x, hx => by
    obtain ⟨⟨a, hv⟩, hsh, hh⟩ := hf v (.head _)
    have he := hv.embarks hu.kernel ht hsh hh
    rcases List.mem_cons.1 hx with rfl | hx
    · exact he
    · have hd := List.pairwise_cons.1 hd
      have hb := (hu.vacant v (.head _)).1
      have hP : ∀ {r q}, partOf (transferEffC T c v.1 v.2).P r q ↔ partOf T.P r q := fun {r q} => transfer_partOf T.flat v.1 v.2 r q
      have ht' : ((transferEffC T c v.1 v.2).view c).top = f := by
        obtain ⟨g, rest, hg⟩ := List.exists_cons_of_ne_nil (hu.kernel.1.1.1.nonempty c hu.live)
        rw [SC.view_top hg] at ht; subst ht
        exact SC.view_top (s := transferEffC T c v.1 v.2) hg
      refine fares_embark (T := transferEffC T c v.1 v.2) (embarks_phase hu he).1 ht' (fun w hw => ?_) (hd.2.imp fun h h' => h ?_) x hx
      · obtain ⟨⟨b, hw₁⟩, hw₂, g, hw₃, hw₄⟩ := hf w (.tail _ hw)
        refine ⟨⟨b, hw₁.phase hv.plain hv.usable hb hu.kernel.1.1.2 (hd.1 w hw)⟩, ?_, g, ?_, hw₄⟩
        · exact (transfer_extends.sameShape hw₁.usable.lt (hu.vacant w (.tail _ hw)).1.alive.lt).2 hw₂
        · exact pframe_iff.2 (frame_stays (s := T.flat) (pframe_iff.1 hw₃) (hv.plain.not_owned hw₁.usable))
      · obtain ⟨l, h₁, h₂⟩ := h'
        exact ⟨l, by rwa [show footprint (transferEffC T c v.1 v.2).P _ = _ from transfer_footprint T.flat v.1 v.2 _] at h₁, by rwa [show footprint (transferEffC T c v.1 v.2).P _ = _ from transfer_footprint T.flat v.1 v.2 _] at h₂⟩

/-- The phase of creation changes nothing of a value that moves alone (S2 C4; S1 §72). -/
theorem Fare.created {S : SC} {ls : LocalShape} (h : Fare k S f a p) (hc : S.stk c ≠ []) (hk : KInvCA S) (hls : ShapeOK S.P.length ls.toShape) : Fare k (spawnCreate S c ls) f a p := by
  have hx : Extends S.P (spawnCreate S c ls).P := launch_extends (c := c) (ps := []) (vs := []) hls
  have hpl := h.usable.lt
  have hA : ∀ {j : Nat} {y : Authority}, S.A[j]? = some y → (spawnCreate S c ls).A[j]? = some y := fun {j y} hy => by
    show (mapI _ 0 S.A ++ _)[j]? = _
    rw [List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, hy]; simp
  have hA' : ∀ {j : Nat} {z : Authority}, (spawnCreate S c ls).A[j]? = some z → S.A[j]? = some z ∨ NewRoot S z := fun {j z} hz => by
    rcases launch_auth (vs := []) (show (launchEff S c [] ls []).A[j]? = some z from hz) with ⟨y, hy, -⟩ | ⟨-, hr⟩
    · exact .inl (hy.trans (by have := (hA hy).symm.trans hz; exact this))
    · exact .inr hr
  have hP : ∀ {q : Nat}, q < S.P.length → (spawnCreate S c ls).P[q]? = S.P[q]? := fun {q} hq => by
    show (S.P ++ _)[q]? = _
    exact List.getElem?_append_left hq
  have hreg : region (spawnCreate S c ls) p = region S p := hx.region_eq hpl
  have hold : ∀ {r}, partOf (spawnCreate S c ls).P r p → r < S.P.length := fun {r} hr => hx.old hpl _ r (Nat.lt_succ_self _) hr
  have hle : ∀ {q : Nat}, q < S.P.length → ¬ S.P.length ≤ q := fun h => Nat.not_le.2 h
  have hus : ∀ {q : Nat}, q < S.P.length → ((spawnCreate S c ls).flat.Usable q ↔ S.flat.Usable q) := fun hq => launch_usable (k := k) (ps := []) (vs := []) hk (⟨hc, nofun, hls, nofun, spawn_anchored hk hc nofun⟩ : SpawnPre S c [] ls) hq
  refine ⟨?_, ⟨fun j y hy ya q hh hp => ?_, fun q hq pl r hpq ho hp => ?_, fun r hr => ?_⟩, ?_, fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨y, hy, ya, ym, yh, hcov⟩ := h.sway.get
    refine ⟨⟨y, hA hy, ya, ym, yh, fun l hl => hcov l (by rwa [hreg] at hl)⟩, fun l hl j z hz za hj hlz => ?_⟩
    rw [hreg] at hl
    rcases hA' hz with h' | h'
    · refine h.sway.clear l hl j z h' za ?_ hlz
      have : (spawnCreate S c ls).flat.ancs j = S.flat.ancs j := chain_congr fun i hi => by
        have hil : i < S.A.length := Nat.lt_of_le_of_lt hi (lt_of_getElem? h')
        obtain ⟨x, hx⟩ : ∃ x, S.A[i]? = some x := ⟨_, List.getElem?_eq_getElem hil⟩
        show ((spawnCreate S c ls).A[i]?).bind (·.origin) = (S.A[i]?).bind (·.origin)
        rw [hA hx, hx]
      rwa [this] at hj
    · have : (spawnCreate S c ls).flat.ancs j = [] := chain_none (by unfold S3.org; rw [show (spawnCreate S c ls).flat.A[j]? = some z from hz]; exact h'.origin)
      rw [this] at hj; cases hj
  · rcases hA' hy with h' | h'
    · exact h.plain.holds j y h' ya q hh ((hx.partOf (hold hp)).1 hp)
    · rw [h'.holder] at hh; cases hh
  · rcases Nat.lt_or_ge q S.P.length with hql | hql
    · rw [hP hql] at hpq
      have hr : r < S.P.length := hk.1.1.2.owners.2.1 q pl r hpq ho
      exact h.plain.owns q ((hus hql).1 hq) pl r hpq ho ((hx.partOf hr).1 hp)
    · exfalso
      have hpq : (enterP (S.view c) ls)[q]? = some pl := hpq
      rcases enterP_get hpq with ⟨h', -⟩ | ⟨-, i, -, -, rfl⟩
      · exact absurd h' (Nat.not_lt.2 hql)
      · cases ho
  · have := hold hr
    show (if S.P.length ≤ r then [] else S.D r) = []
    rw [ite_eq_right (hle this)]; exact h.plain.deps r ((hx.partOf this).1 hr)
  · exact (hus hpl).2 h.usable
  · rw [hreg] at hl
    show (if S.P.length ≤ l then InitSt.uninit else S.I l) = _
    rw [ite_eq_right (hle (mem_footprint.1 hl).1)]; exact h.init l hl
  · rw [hreg] at hl; exact h.pins l hl

/-- **A creation whose values move alone satisfies its conditions** (B7.3–5), read on the state `S` of the request: the values are in the ancestry of the current frame, no two of them have a common leaf, and the origin of each yielded `Modify` is held by a frame and is not yielded itself. -/
theorem fares_board {S : SC} {ls : LocalShape} {ps : List Nat} {vs : List (Nat × Nat)} (hk : KInvCA S) (hc : S.stk c ≠ []) (ht : (S.view c).top = f)
    (hps : ∀ a ∈ ps, ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ y.origin ≠ none ∧ (y.mode = .modify → ∀ o ∈ y.origin, o ∉ ps ∧ ∃ z g, S.A[o]? = some z ∧ z.holder = .frame g) ∧ ∀ v ∈ vs, ∀ l ∈ y.footprint, l ∉ region S v.1)
    (hls : ShapeOK S.P.length ls.toShape) (hfr : ∀ v ∈ vs, FreshRootLocal S ls v.2) (hd : (vs.map (·.2)).Nodup)
    (hf : ∀ v ∈ vs, (∃ a, Fare k S f a v.1) ∧ SameShape (spawnCreate S c ls).P v.1 v.2 ∧ ∃ g, S.flat.pframe v.1 = some g ∧ S.ancestorC g f) (hap : vs.Pairwise fun v w => ¬ overlap S.P w.1 v.1) : Boarding k S c ps ls vs := by
  have hparams : ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False := fun a ha => by
    obtain ⟨y, hy, ya, yh, yo, -⟩ := hps a ha
    rw [show (S.view c).A[a]? = some y from hy, ht]; exact ⟨ya, yh, yo⟩
  have hu : Underway (spawnCreate S c ls) c S.nF S.P.length vs := underway_start hk hc hls hfr hd
  have hx : Extends S.P (spawnCreate S c ls).P := launch_extends (c := c) (ps := []) (vs := []) hls
  have hpush := PreservationAux.spawn_push (ps := []) (ls := ls) hk.1.1.1 hc
  have htop : ((spawnCreate S c ls).view c).top = f := by
    obtain ⟨g, rest, hg⟩ := List.exists_cons_of_ne_nil hc
    rw [SC.view_top hg] at ht; subst ht
    have hcl : c < S.C.length := Classical.byContradiction fun hn => hc (by unfold SC.stk; rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)])
    exact SC.view_top (rest := rest) (by rw [spawnCreate, PreservationAux.spawn_stk, ite_eq_left hcl]; exact hg)
  have hem := fares_embark (k := k) hu htop (fun v hv => by
    obtain ⟨⟨a, h₁⟩, h₂, g, h₃, h₄⟩ := hf v hv
    refine ⟨⟨a, h₁.created hc hk hls⟩, h₂, g, ?_, ?_⟩
    · exact (S3.pframe_congr (s := enterEff (S.view c) [] ls) (s' := (spawnCreate S c ls).flat) rfl v.1).trans ((enter_pframe_old (s := S.view c) (ps := []) (ls := ls) (SC.wf3_view hk.1.1.1 hk.1.1.2 (SC.live_of_stk hc)) h₁.usable.lt).trans ((S3.pframe_congr (s := S.flat) (s' := S.view c) rfl v.1).trans h₃))
    · refine ancestorC_trans hu.kernel.1.1.1 (hpush.ancestorC hk.1.1.1 h₄) ⟨hu.frame, .inr ?_⟩
      obtain ⟨t, rest, hg⟩ := List.exists_cons_of_ne_nil hc
      have htf : t = f := (SC.view_top hg).symm.trans ht
      have hpar : (spawnCreate S c ls).parC S.nF = some t := by have := hpush.parNew; rwa [hg] at this
      rw [chain_cons hpar (hk.1.1.1.bound t (SC.mem_frames_of (c := c) (by rw [hg]; exact .head _))), htf]
      exact .head _) (hap.imp_of_mem fun {v w} hv hw h h' => h (by
      obtain ⟨l, h₁, h₂⟩ := h'
      obtain ⟨⟨_, hv₁⟩, -⟩ := hf v hv
      obtain ⟨⟨_, hw₁⟩, -⟩ := hf w hw
      exact ⟨l, by rwa [hx.region_eq hw₁.usable.lt] at h₁, by rwa [hx.region_eq hv₁.usable.lt] at h₂⟩))
  refine ⟨hc, hparams, hls, hfr, hd, fun a ha v hv l hl => ?_, hem, fun p hp => ?_⟩
  · obtain ⟨y, hy, -, -, -, -, h⟩ := hps a ha
    unfold S3.afp at hl
    rw [show (S.view c).A[a]? = some y from hy] at hl
    exact h v hv l hl
  · obtain ⟨y, hy, -, -, -, hor, -⟩ := hps p hp
    rw [hy]
    intro hm
    cases ho : y.origin with
    | none => trivial
    | some o =>
      obtain ⟨h₁, z, g, hz, zh⟩ := hor hm o ho
      intro hat
      cases hat with
      | given _ _ h => exact h₁ h
      | moved hz' _ hh | gifted hz' _ hh | held hz' _ hh => cases hz.symm.trans hz'; rw [zh] at hh; cases hh

end

end Ern.ControlFlow
