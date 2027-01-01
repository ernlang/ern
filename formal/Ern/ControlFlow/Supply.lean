import Ern.ControlFlow.Capacity
import Ern.ControlFlow.Prologue

/-!
# The automatic storage of an activation, through its calls (B2.1.4, B4.5.3)

* `Local.reserved`: an installed internal place is isolated;
* `units_spared`: a step that acts on no slot and frees no due unit keeps the units, whatever its context: the O6 and the O7 of the calls included;
* `UnitsApart`: a live unit belongs to one activation of one context;
* `Part`: the part of a control that belongs to one activation, suspended by a call or not;
* `Supplier`: the provider of an activation, from its installation to the end of its body, with the due units of this activation (`supplier_step`);
* `supplier_alloc`: its automatic O14 are legal and do not fail, within a bound that is that of its own body.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The internal places (B2.1.4) -/

/-- An internal place installed in the frame is isolated (B2.1.4): no active derivative covers it, since its root authority would have lost its exclusivity. -/
theorem Local.reserved {S : SC} (hk : KInvCA S) {f a x : Nat} (h : Local S f a x) (hl : isLeaf S.P x) : Reserved S f x := by
  refine ⟨h.place, hl, h.alive, fun j y hy ya yl => ?_⟩
  have hx : x ∈ region S x := mem_footprint.2 ⟨h.lt, hl, h.lt, .inl rfl⟩
  have hs := h.sole hx
  by_cases hj : j = a
  · subst hj
    obtain ⟨z, hz, -, zo, -⟩ := h.root
    cases Option.some.inj (hz.symm.trans hy); exact zo
  · obtain ⟨⟨z, hz, za, zm, -, zl⟩, hc⟩ := hs
    obtain ⟨z', hz', -, zo, -⟩ := h.root
    cases Option.some.inj (hz.symm.trans hz')
    have hanc : j ∉ S.flat.ancs a := by
      rw [S3.ancs, chain_none (by simp [S3.org, SC.flat, hz, zo])]; exact List.not_mem_nil
    have := (hk.1.2.1.1.1 a j z y x (Ne.symm hj) hz hy za ya zl yl (hc.not_anc _ j (Nat.lt_succ_self j)) hanc).1
    rw [zm] at this; cases this

/-! ## The units of the slots -/

section
variable {R : Reserve} {L : List (UnitRef × Nat)} {f : Nat}

/-- What keeps the storage of the slots keeps their units. -/
theorem Units.through {S S' : SC} (h : Units R S L) (hf : f ∈ S.frames) (hf' : f ∈ S'.frames) (hs : ∀ o ∈ R.slots, Reserved S f o)
    (hs' : ∀ o ∈ R.slots, Reserved S' f o) (he : Extends S.P S'.P)
    (hown : ∀ o ∈ R.slots, ∀ x : Nat, (∃ pl : Place, S'.P[x]? = some pl ∧ pl.owner = .place o) ↔ ∃ pl : Place, S.P[x]? = some pl ∧ pl.owner = .place o)
    (hdead : ∀ (x : Nat) (pl : Place) (o : Nat), S.P[x]? = some pl → o ∈ R.slots → pl.owner = .place o → S'.dead x = S.dead x) : Units R S' L := by
  refine ⟨fun x => ?_, fun t ht x => ?_, h.apart, fun t ht => ⟨Nat.lt_of_lt_of_le (h.old t ht).1 he.len, Nat.le_trans (h.old t ht).2 he.len⟩⟩
  · rw [← h.supplied x, Reserved.supplied hf' hs', Reserved.supplied hf hs]
    constructor
    · rintro ⟨pl, o, h₁, h₂, h₃, h₄⟩
      obtain ⟨pl', h₅, h₆⟩ := (hown o h₂ x).1 ⟨pl, h₁, h₃⟩
      exact ⟨pl', o, h₅, h₂, h₆, (hdead x pl' o h₅ h₂ h₆).symm.trans h₄⟩
    · rintro ⟨pl, o, h₁, h₂, h₃, h₄⟩
      obtain ⟨pl', h₅, h₆⟩ := (hown o h₂ x).2 ⟨pl, h₁, h₃⟩
      exact ⟨pl', o, h₅, h₂, h₆, (hdead x pl o h₁ h₂ h₃).trans h₄⟩
  · rw [← h.parts t ht x]
    have hr := (h.old t ht).1
    refine ⟨fun hp => ?_, fun hp => (he.partOf hp.1).2 hp⟩
    exact (he.partOf (he.old hr _ x (Nat.lt_succ_self x) hp)).1 hp

/-- **A step that acts on no slot and frees no due unit keeps the units** (S1 §63, §69–§73; B2.1.4, B4.5.3), whatever its context and its frame. -/
theorem units_spared {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hsu : Succ c d st o w st')
    (hf : f ∈ st.S.frames) (hf' : f ∈ st'.S.frames) (hs : ∀ o ∈ R.slots, Reserved st.S f o) (hs' : ∀ o ∈ R.slots, Reserved st'.S f o)
    (h : Units R st.S L) (ht : ∀ p ∈ d.targets, p ∉ R.slots) (hfree : ∀ p a, d = .free p a → ∀ t ∈ L, t.1.root ≠ p) : Units R st'.S L := by
  have hext := succ_extends hsu
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsu.1 hsu.2.2.1
  -- the storage that a slot owns is in none that an O12 or an O13 ends, unless its owner is a part of it
  have spare : ∀ {x o' p : Nat} {pl : Place}, st.S.P[x]? = some pl → o' ∈ R.slots → pl.owner = .place o' → p ∉ R.slots → ¬ OwnedIn st.S.P p x := by
    intro x o' p pl h₁ h₂ h₃ hp h'
    cases h' with
    | direct h₄ h₅ h' => rw [h₁] at h₄; cases h₄; rw [h₃] at h₅; cases h₅; exact (hs _ h₂).not_part (p := p) (fun e => hp (e ▸ h₂)) h'
    | step h₄ h₅ h' => rw [h₁] at h₄; cases h₄; rw [h₃] at h₅; cases h₅; exact (hs _ h₂).not_owned _ h'
  have same : st'.S.P = st.S.P → (∀ (x : Nat) (pl : Place) (o' : Nat), st.S.P[x]? = some pl → o' ∈ R.slots → pl.owner = .place o' → st'.S.dead x = st.S.dead x) →
      Units R st'.S L := fun hP hd => h.through hf hf' hs hs' hext (fun o' _ x => by rw [hP]) hd
  -- the new places of a shape have the owner of its roots
  have grown : ∀ n, st'.S.P.length = st.S.P.length + n → (∀ x < st.S.P.length, st'.S.P[x]? = st.S.P[x]?) →
      (∀ i < n, ∀ pl : Place, st'.S.P[st.S.P.length + i]? = some pl → ∀ o' ∈ R.slots, pl.owner ≠ .place o') →
      (∀ x < st.S.P.length, st'.S.dead x = st.S.dead x) → Units R st'.S L := by
    intro n hlen hold hnew hd
    refine h.through hf hf' hs hs' hext (fun o' ho x => ?_) fun x pl o' h₁ _ _ => hd x (lt_of_getElem? h₁)
    rcases Nat.lt_or_ge x st.S.P.length with hx | hx
    · rw [hold x hx]
    · refine ⟨fun ⟨pl, h₁, h₂⟩ => ?_, fun ⟨pl, h₁, _⟩ => absurd (lt_of_getElem? h₁) (Nat.not_lt.2 hx)⟩
      have := lt_of_getElem? h₁
      obtain ⟨i, rfl⟩ : ∃ i, x = st.S.P.length + i := ⟨x - st.S.P.length, by omega⟩
      exact absurd h₂ (hnew i (by omega) pl h₁ o' ho)
  have entered : ∀ (ps : List Nat) (ls : LocalShape), st'.S = enterEffC st.S c ps ls → Units R st'.S L := fun ps ls e => by
    refine grown ls.length (by rw [e]; exact enterP_len _ _) (fun x hx => by rw [e]; exact enterP_lt (s := st.S.view c) hx) (fun i hi pl h₁ o' _ h₂ => ?_)
      fun x hx => by rw [e]; exact ite_eq_right (Nat.not_le.2 hx)
    rw [e] at h₁
    rw [show (enterEffC st.S c ps ls).P[st.S.P.length + i]? = _ from enterP_new (s := st.S.view c) hi] at h₁
    cases h₁; cases h₂
  cases d with
  | alloc pr ow s =>
    have hS : st'.S = st.S.set (allocEff (st.S.view c) ow (s.at st.S.P.length)) := hS
    refine grown (s.at st.S.P.length).length (by rw [hS]; exact Alloc.allocP_len (st.S.view c) ow _) (fun x hx => by rw [hS]; exact Alloc.allocP_lt (s := st.S.view c) hx)
      (fun i hi pl h₁ o' ho h₂ => ?_) fun x hx => by rw [hS]; exact ite_eq_right (Nat.not_le.2 hx)
    rw [hS] at h₁
    rw [show (st.S.set (allocEff (st.S.view c) ow (s.at st.S.P.length))).P[st.S.P.length + i]? = _ from Alloc.allocP_new (s := st.S.view c) hi] at h₁
    cases h₁; cases h₂; exact ht _ (.head _) ho
  | enter ps s => exact entered _ _ hS
  | bootEnter ps ls => exact entered _ _ hS
  | endV p =>
    refine same (by rw [hS]; rfl) fun x pl o' h₁ h₂ h₃ => ?_
    rw [hS]
    show (st.S.dead x || decide (OwnedIn st.S.P p x)) = st.S.dead x
    simp [spare h₁ h₂ h₃ (ht p (.head _))]
  | free p a =>
    refine same (by rw [hS]; rfl) fun x pl o' h₁ h₂ h₃ => ?_
    rw [hS]
    show (st.S.dead x || decide (FreedPlace st.S.P p x)) = st.S.dead x
    have hns := ht p (.head _)
    cases hd : st.S.dead x with
    | true => rfl
    | false =>
      have hnp : ¬ partOf st.S.P x p := fun hp => by
        have hown : OptP (st.S.flat.P[p]?) (fun pl => pl.parent = none ∧ pl.owner.isPlace = true) False := hpre.ownedRoot
        obtain ⟨pl₁, pr, h₄, h₅, h₆⟩ := hk.1.1.2.ownerOf hp
        rw [show st.S.flat.P[x]? = some pl from h₁] at h₄; cases h₄
        have h₅ : st.S.P[p]? = some pr := h₅
        have hroot : pr.parent = none := by
          rw [show st.S.flat.P[p]? = some pr from h₅] at hown; exact hown.1
        have hdp : st.S.dead p = false := (hk.1.1.2.deadOf hp).symm.trans hd
        obtain ⟨t, ht', h₇, h₈⟩ := (h.supplied p).1 ((Reserved.supplied hf hs).2 ⟨pr, o', h₅, h₂, h₆.symm.trans h₃, hdp⟩)
        have := (h.parts t ht' p).2 ⟨h₇, h₈⟩
        exact hfree p a rfl t ht' (EndFree.eq_of_partOf_root (P := st.S.P) ⟨lt_of_getElem? h₅, by simp [parentOf, h₅, hroot]⟩ this).symm
      simp [FreedPlace, hnp, spare h₁ h₂ h₃ hns]
  | transfer a src a' dst =>
    have hS : st'.S = transferEffC st.S c src dst := hS
    rw [hS] at hs' ⊢
    exact h.transfer hf hs hs' (fun o' ho e => ht src (.head _) (e ▸ ho)) fun o' ho e => ht dst (.tail _ (.head _)) (e ▸ ho)
  | cas =>
    cases o with
    | cas _ b => cases b <;> exact same (by rw [hS]; rfl) fun _ _ _ _ _ _ => by rw [hS]; rfl
    | _ => exact same (by rw [hS]; rfl) fun _ _ _ _ _ _ => by rw [hS]; rfl
  | release a =>
    exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl) fun _ _ _ _ _ _ => by
      rw [hS]; show (releaseEff _ _).dead _ = _; unfold releaseEff; split <;> rfl
  | install =>
    exact same (by rw [hS]; show (storeEff _ _ _).P = _; unfold storeEff; split <;> rfl) fun _ _ _ _ _ _ => by
      rw [hS]; show (storeEff _ _ _).dead _ = _; unfold storeEff; split <;> rfl
  | launch ps s vs =>
    have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := hS
    have hb := (launch_beyond_all hk hpre).2.1
    have kept : ∀ {x o' : Nat} {pl : Place}, st.S.P[x]? = some pl → o' ∈ R.slots → pl.owner = .place o' → st'.S.P[x]? = some pl ∧ st'.S.dead x = st.S.dead x := by
      intro x o' pl h₁ h₂ h₃
      rw [hS]
      refine launch_owner h₁ fun v hv h => ?_
      rw [h₃] at h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      have hlt := (hs _ h₂).place.elim fun _ h => lt_of_getElem? h.1
      have hp : partOf st.S.P o' w.2.1 := by
        have h : partOf (enterP (st.S.view c) (s.at st.S.P.length)) o' w.2.1 := h
        refine ⟨hlt, h.2.imp id fun h => ?_⟩
        rwa [chain_congr (org' := parentOf st.S.P) fun j hj => by
          show ((enterP (st.S.view c) (s.at st.S.P.length))[j]?).bind (·.parent) = _
          rw [enterP_lt (s := st.S.view c) (Nat.lt_of_le_of_lt hj hlt)]; rfl] at h
      exact (hs _ h₂).not_part (fun e => ht w.2.1 (List.mem_map.2 ⟨w, hw, rfl⟩) (by rw [← e]; exact h₂)) hp
    refine h.through hf hf' hs hs' hext (fun o' ho x => ⟨fun ⟨pl, h₁, h₂⟩ => ?_, fun ⟨pl, h₁, h₂⟩ => ⟨pl, (kept h₁ ho h₂).1, h₂⟩⟩) fun x pl o' h₁ h₂ h₃ => (kept h₁ h₂ h₃).2
    rw [hS] at h₁
    exact (hb x pl o' h₁ h₂).resolve_right (Nat.not_le.2 ((hs _ ho).place.elim fun _ h => lt_of_getElem? h.1))
  | mutex op =>
    have hm : st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead := by
      rw [hS]
      cases op with
      | acquire m s =>
        show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).P = _ ∧ (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).dead = _
        split <;> exact ⟨rfl, rfl⟩
      | unlock v g =>
        show (prospectiveUnlock st.S c g.1).P = _ ∧ (prospectiveUnlock st.S c g.1).dead = _
        show (releaseEff _ _).P = _ ∧ (releaseEff _ _).dead = _
        unfold releaseEff; split <;> exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    exact same hm.1 fun _ _ _ _ _ _ => by rw [hm.2]
  | _ => exact same (by rw [hS]; rfl) fun _ _ _ _ _ _ => by rw [hS]; rfl

end

/-! ## The units of the controls -/

section
variable {P : Program Θ Empty} {m : Mach} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty}

/-- Each live unit belongs to one activation of one context (B2.1.4, B2.2.2): the units that the controls hold have distinct roots, which exist. -/
structure UnitsApart (σ : Config (Ctl Θ Empty)) : Prop where
  own : ∀ d q, σ.Q d = some q → (q.dues.map (·.1.root)).Nodup ∧ ∀ t ∈ q.dues, t.1.root < σ.st.S.P.length
  apart : ∀ d d' q q', d ≠ d' → σ.Q d = some q → σ.Q d' = some q' → ∀ t ∈ q.dues, ∀ t' ∈ q'.dues, t.1.root ≠ t'.1.root
  opening : ∀ d q A p, σ.Q d = some q → q.cur = .opening A p → A.unit = none

/-- One transition changes the units of its control by one at most (B2.1.4–5): an O14 adds the unit that it creates, whose root is the first new place,
and nothing else adds any. An activation has no unit before its O14. -/
theorem dues_step (h : Step P (Ext.empty Θ) m σ a (.running σ')) {q q' : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) (hq' : σ'.Q a.ctx = some q')
    (hn : ∀ A p, q.cur = .opening A p → A.unit = none) :
    (q'.dues.Sublist q.dues ∨ σ.st.S.P.length < σ'.st.S.P.length ∧ ∃ u n, u.root = σ.st.S.P.length ∧ q'.dues = (u, n) :: q.dues) ∧
      ∀ A p, q'.cur = .opening A p → A.unit = none := by
  have move : ∀ {e : Option (Ev Θ Empty)}, Move Θ Empty q e q' → (∀ i u, e = some (.create i u) → σ.st.S.P.length < σ'.st.S.P.length ∧ u.root = σ.st.S.P.length) →
      (q'.dues.Sublist q.dues ∨ σ.st.S.P.length < σ'.st.S.P.length ∧ ∃ u n, u.root = σ.st.S.P.length ∧ q'.dues = (u, n) :: q.dues) ∧
        ∀ A p, q'.cur = .opening A p → A.unit = none := by
    intro e hm he
    refine ⟨?_, ?_⟩
    · obtain ⟨m₁, m₂, m₃⟩ := move_dues hm hn
      by_cases h₁ : ∃ i u, e = some (.create i u)
      · obtain ⟨i, u, rfl⟩ := h₁
        obtain ⟨A, p, -, h⟩ := m₁ i u rfl
        exact .inr ⟨(he i u rfl).1, u, _, (he i u rfl).2, h⟩
      · by_cases h₂ : ∃ i u, e = some (.free i u)
        · obtain ⟨i, u, rfl⟩ := h₂
          obtain ⟨n, h⟩ := m₂ i u rfl
          exact .inl (by rw [h]; exact List.sublist_cons_self ..)
        · exact .inl (by rw [m₃ fun i u => ⟨fun h => h₁ ⟨i, u, h⟩, fun h => h₂ ⟨i, u, h⟩⟩]; exact List.Sublist.refl _)
    · cases hm with
      | enter => intro A p h; cases h; rfl
      | retire => rename_i w _ _ _ _ _; intro A p h; cases w <;> cases h
      | op _ _ hp => intro A p h; cases h
      | cond => intro A p h; cases h
      | complete => exact hn
      | _ => intro A p h; first | cases h | exact hn A p h
  cases h with
  | tau hq₀ ht =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases Option.some.inj ((setAt_same ..).symm.trans hq')
    refine move (tau_move ht) fun i u he => ?_
    simp only [tauEvent] at he
    split at he <;> first | (cases he; done) | (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he)
  | complete hq₀ hp =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases Option.some.inj ((setAt_same σ.Q 0 _).symm.trans hq')
    exact ⟨.inl (List.Sublist.refl _), hn⟩
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr ho hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core d' =>
      have hout' := hout
      obtain ⟨res, hs, hw, -, hf, hrt⟩ := hout
      have hq' : (if d'.retires then none else some (resume P q out.w)) = some q' := by
        have h := (next_core hr hout' (st := out.st)).symm.trans hq'
        rw [hw, hs.2.2.2.2.2]; exact h
      split at hq'
      · cases hq'
      simp only [Option.some.injEq] at hq'
      by_cases hb : q.phase.Begun
      · refine move (e := opEvent q σ.st.S o (.core d')) ?_ fun i u he => ?_
        · have := op_move (Ext.empty_lawful m) (P := P) hb hr hout'
          rwa [hq'] at this
        · obtain ⟨A, p, d₁, pr, -, -, -, h, hroot, -⟩ := ((unit_event hb hr).1 i u).1 he
          cases h
          obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
          refine ⟨?_, hroot⟩
          show _ < out.st.S.P.length
          rw [hS]
          show _ < (allocP (σ.st.S.view d) _ _).length
          rw [Alloc.allocP_len]
          exact Nat.lt_add_of_pos_right (Alloc.len_pos hpre)
      · obtain ⟨n, hn'⟩ : ∃ n, q.phase = .prep n := Classical.byContradiction fun h => hb fun n hn' => h ⟨n, hn'⟩
        subst hq'
        rw [hw]
        show ((resumeDone P q _ _).dues.Sublist _ ∨ _) ∧ ∀ A p, (resumeDone P q _ _).cur = _ → _
        unfold resumeDone; rw [hn']
        simp only
        split
        · exact ⟨.inl (List.Sublist.refl _), hn⟩
        · exact ⟨.inl (List.nil_sublist _), nofun⟩

/-- **Every transition keeps the units apart** (B2.1.4, B2.2.2), whatever its context. -/
theorem unitsApart_step (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hi : UnitsApart σ) : UnitsApart σ' := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  -- an existing control of another context is the same, and that of a created context has no unit
  have old : ∀ {d q}, d ≠ a.ctx → σ'.Q d = some q → σ.Q d = some q ∨ q.dues = [] ∧ ∀ A p, q.cur ≠ .opening A p := fun hd hq => by
    rcases others_cases h hd with e | ⟨-, -, _, _, _, t, -, -, -, -, -, -, e⟩
    · exact .inl (e.symm.trans hq)
    · cases Option.some.inj (hq.symm.trans e); exact .inr ⟨rfl, nofun⟩
  obtain ⟨hn₀, hl₀⟩ := hi.own _ _ hq₀
  have mine : ∀ {q₁}, σ'.Q a.ctx = some q₁ → ∀ t ∈ q₁.dues, t ∈ q₀.dues ∨ t.1.root = σ.st.S.P.length := fun hq₁ t ht => by
    rcases (dues_step h hq₀ hq₁ fun A p => hi.opening _ _ A p hq₀).1 with hd | ⟨-, u, n, hu, hd⟩
    · exact .inl (hd.subset ht)
    · rw [hd] at ht; rcases List.mem_cons.1 ht with rfl | ht
      · exact .inr hu
      · exact .inl ht
  have foreign : ∀ {d q q₁}, d ≠ a.ctx → σ'.Q a.ctx = some q₁ → σ'.Q d = some q → ∀ t ∈ q₁.dues, ∀ t' ∈ q.dues, t.1.root ≠ t'.1.root := fun hd hq₁ hq t ht t' ht' => by
    rcases old hd hq with hq | ⟨h, -⟩
    · have hl := (hi.own _ _ hq).2 t' ht'
      rcases mine hq₁ t ht with h | h
      · exact hi.apart _ _ _ _ (Ne.symm hd) hq₀ hq t h t' ht'
      · omega
    · rw [h] at ht'; cases ht'
  refine ⟨fun d q hq => ?_, fun d d' q q' hne hq hq' t ht t' ht' => ?_, fun d q A p hq hcur => ?_⟩
  · by_cases hda : d = a.ctx
    · subst hda
      rcases (dues_step h hq₀ hq fun A p => hi.opening _ _ A p hq₀).1 with hd | ⟨hlt, u, n, hu, hd⟩
      · exact ⟨hn₀.sublist (hd.map _), fun t ht => Nat.lt_of_lt_of_le (hl₀ t (hd.subset ht)) hc.places⟩
      · rw [hd]
        refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hn₀⟩, List.forall_mem_cons.2 ⟨by simp only; omega, fun t ht => Nat.lt_of_lt_of_le (hl₀ t ht) hc.places⟩⟩
        obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
        have := hl₀ t ht; simp only at e; omega
    · rcases old hda hq with hq | ⟨h, -⟩
      · exact (hi.own _ _ hq).imp_right fun h t ht => Nat.lt_of_lt_of_le (h t ht) hc.places
      · rw [h]; exact ⟨.nil, nofun⟩
  · by_cases hda : d = a.ctx
    · subst hda; exact foreign (Ne.symm hne) hq hq' t ht t' ht'
    · by_cases hda' : d' = a.ctx
      · subst hda'; exact Ne.symm (foreign hda hq' hq t' ht' t ht)
      · rcases old hda hq with hq | ⟨h, -⟩
        · rcases old hda' hq' with hq' | ⟨h, -⟩
          · exact hi.apart _ _ _ _ hne hq hq' t ht t' ht'
          · rw [h] at ht'; cases ht'
        · rw [h] at ht; cases ht
  · by_cases hda : d = a.ctx
    · subst hda; exact (dues_step h hq₀ hq fun A p => hi.opening _ _ A p hq₀).2 A p hcur
    · rcases old hda hq with hq | ⟨-, h⟩
      · exact hi.opening _ _ A p hq hcur
      · exact absurd hcur (h A p)

/-- The units are apart on every execution from the start of the program (B1.6, B2.1.4). -/
theorem unitsApart_run {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : UnitsApart σ := by
  refine (hr.invariant (Inv := UnitsApart) (fun σ a σ' hσ h => ?_) fun σ₁ h => ?_).2 σ (.inl rfl)
  · rcases h with h | h
    · exact unitsApart_step h hσ
    · cases h <;> exact hσ
  · have init : ∀ d q, P.init.Q d = some q → q.dues = [] ∧ ∀ A p, q.cur ≠ .opening A p := fun d q hq => by
      by_cases hd : d = 0
      · subst hd
        have : q = bootCtl := by simpa [Program.init] using hq.symm
        subst this; exact ⟨rfl, nofun⟩
      · simp [Program.init, hd] at hq
    rcases h with h | h <;> cases h
    refine ⟨fun d q hq => ?_, fun d d' q q' _ hq _ t ht => ?_, fun d q A p hq hc => absurd hc ((init d q hq).2 A p)⟩
    · rw [(init d q hq).1]; exact ⟨.nil, nofun⟩
    · rw [(init d q hq).1] at ht; cases ht

end

/-! ## The part of one activation -/

section
variable {N : List (Kont Θ Empty)} {q v : Ctl Θ Empty}

/-- `v` is the part of the control `q` that belongs to the activation at the end of the continuations `N` (B4.6.1): its active evaluation, or, while a
callee runs, what the call has set aside. -/
inductive Part : List (Kont Θ Empty) → Ctl Θ Empty → Ctl Θ Empty → Prop where
  | here {N : List (Kont Θ Empty)} {q : Ctl Θ Empty} : framesOf N = [] → Part N q { q with kont := N }
  | under {N₁ N₂ : List (Kont Θ Empty)} {q : Ctl Θ Empty} {J : Invocation} : framesOf N₂ = [] → Part (N₁ ++ .frame J :: N₂) q ⟨q.phase, J.env, J.pay, .run .skip, N₂, q.next⟩

/-- The units of the part are those of the control. -/
theorem Part.dues (h : Part N q v) {K : List (Kont Θ Empty)} (hk : q.kont = N ++ K) : v.dues.Sublist q.dues ∧
    (framesOf N ≠ [] → ∃ l l', q.dues = l ++ v.dues ++ l' ∧ ∀ w A u, q.cur = .close w A [] → A.unit = some u → ∃ n, (u, n) ∈ l) := by
  have e : ∀ q : Ctl Θ Empty, q.dues = (q.cur.live.flatMap (·.1.due)) ++ (liveK q.kont).flatMap (·.1.due) := fun q => List.flatMap_append ..
  cases h with
  | here hN =>
    refine ⟨?_, fun h => absurd hN h⟩
    rw [e, e, hk, liveK_append, List.flatMap_append]
    exact (List.Sublist.refl _).append (List.sublist_append_left ..)
  | @under N₁ N₂ _ J hN =>
    have hd : q.dues = (q.cur.live.flatMap (·.1.due) ++ (liveK N₁).flatMap (·.1.due)) ++ (liveK N₂).flatMap (·.1.due) ++ (liveK K).flatMap (·.1.due) := by
      rw [e, hk, List.append_assoc, List.cons_append, liveK_append]
      simp only [liveK, liveK_append, List.flatMap_append, List.append_assoc]
    have hv : (⟨q.phase, J.env, J.pay, .run .skip, N₂, q.next⟩ : Ctl Θ Empty).dues = (liveK N₂).flatMap (·.1.due) := rfl
    rw [hd, hv]
    refine ⟨(List.sublist_append_right ..).trans (List.sublist_append_left ..), fun _ => ⟨_, _, rfl, fun w A u hc hu => ⟨A.decl.size, ?_⟩⟩⟩
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨(A, _), by rw [hc]; exact .head _, ?_⟩)
    simp [Activation.due, hu]

end

/-! ## The provider of an activation (B4.5.3) -/

/-- **The provider of an activation**, installed, with its owner slots (B2.1.4, B4.5.3), above the continuations `K`: it is `Init`; the internal places are
distinct leaves without parent, owned by the frame, alive, each with its root authority; no control names them, but the O14 of the units of the activation;
the units due by this activation are what the slots hold, and their number of places is within `M`. The activation may be suspended by a call. -/
structure Supplier (R : Reserve) (au : Nat → Nat) (M c f : Nat) (K : List (Kont Θ Empty)) (σ : Config (Ctl Θ Empty)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  apart : UnitsApart σ
  names : AllIn (shown σ.st.S (fun b => ∃ x, R.Has x ∧ b = au x) R.Has) c ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ K σ
  places : ∀ x, R.Has x → Local σ.st.S f (au x) x ∧ isLeaf σ.st.S.P x
  init : σ.st.S.I R.prov = .init
  part : ∃ q N v, σ.Q c = some q ∧ q.phase.User ∧ q.kont = N ++ K ∧ Part N q v ∧ v.Room M ∧
    Units R σ.st.S (v.dues.filter fun t => decide (t.1.owner ∈ R.slots)) ∧ ∃ B, σ.st.S.stk c = (framesOf N).map (·.frame) ++ f :: B

section
variable {P : Program Θ Empty} {m : Mach} {R : Reserve} {au : Nat → Nat} {M c f : Nat} {K : List (Kont Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty}

theorem Supplier.mem (h : Supplier R au M c f K σ) : f ∈ σ.st.S.frames := by
  obtain ⟨q, N, v, -, -, -, -, -, -, B, hB⟩ := h.part
  exact SC.mem_frames_of (c := c) (by rw [hB]; simp)

/-- The read of a pointer field reveals neither the provider, nor a slot, nor their root authorities (B2.1.4; B6.3.5): a stored authority is derived, and covers none of these places. -/
theorem Supplier.masked (h : Supplier R au M c f K σ) : Open σ.st.S (shown σ.st.S (fun b => ∃ x, R.Has x ∧ b = au x) R.Has) :=
  open_shown h.kernel.1.1.2 (fun p q hq hp => by
      obtain ⟨pl, h₁, h₂, -⟩ := (h.places q hq).1.place
      rwa [← EndFree.eq_of_partOf_root ⟨lt_of_getElem? h₁, by simp [parentOf, h₁, h₂]⟩ hp]) (fun b l ⟨y, hy, _, yo, _⟩ ⟨x, hx, e⟩ => by
    subst e
    obtain ⟨z, hz, -, zo, -⟩ := (h.places x hx).1.root
    cases Option.some.inj (hz.symm.trans hy); exact yo zo) fun _ _ _ _ hy ya yo hp hl => (h.places _ hp).1.clear h.kernel hy ya yo hl

theorem Supplier.reserved (h : Supplier R au M c f K σ) : ∀ x, R.Has x → Reserved σ.st.S f x := fun x hx =>
  (h.places x hx).1.reserved h.kernel (h.places x hx).2

/-- **The exercise of the internal places by the current frame** (S1 §43; B4.5.3): at the first O14, and again at each return of a callee, the activation has `Modify`
over its provider and its slots, through their root authorities. While it is suspended it has the places and not the exercise. -/
theorem supplier_right (h : Supplier R au M c f K σ) (ht : (σ.st.S.view c).top = f) : ∀ x, R.Has x →
    σ.st.S.flat.Usable x ∧ (σ.st.S.view c).ExercisableAt (au x) .modify ∧ HasRight (σ.st.S.view c) .modify x := fun x hx =>
  have h' := (h.places x hx).1
  ⟨h'.usable h.mem, (h'.right h.kernel ht).1, (h'.right h.kernel ht).2.2⟩

/-- A step that derives from no internal authority keeps the internal places. -/
theorem Supplier.placed (h : Supplier R au M c f K σ) {e : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {st' : Shared} (hs : Succ e d σ.st o w st')
    (hf' : f ∈ st'.S.frames) (hder : ∀ x, R.Has x → ¬ d.Derives (au x)) : ∀ x, R.Has x → Local st'.S f (au x) x ∧ isLeaf st'.S.P x := fun x hx =>
  have ⟨h₁, h₂⟩ := h.places x hx
  ⟨local_step h.kernel hs h₁ (hder x hx) hf', ((succ_extends hs).leaf h₁.lt).2 h₂⟩

/-- A step that acts on no internal place keeps the content state of the provider. -/
theorem Supplier.filled (h : Supplier R au M c f K σ) {e : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {st' : Shared} (hs : Succ e d σ.st o w st')
    (hf' : f ∈ st'.S.frames) (hder : ∀ x, R.Has x → ¬ d.Derives (au x)) (ht : ¬ ActsOn σ.st.S d R.prov) : st'.S.I R.prov = .init := by
  obtain ⟨h₁, h₂⟩ := h.places _ (.inl rfl)
  rw [(untouched_step h.kernel hs h₁.lt h₂ ((h.placed hs hf' hder _ (.inl rfl)).1.usable hf') ht).1]
  exact h.init

/-- A request that has no internal place among its targets acts on none. -/
theorem Supplier.spared (h : Supplier R au M c f K σ) {d : Demand Θ} (ht : ∀ p ∈ d.targets, ¬ R.Has p) {x : Nat} (hR : R.Has x) : ¬ ActsOn σ.st.S d x := by
  obtain ⟨h₁, h₂⟩ := h.places x hR
  refine targets_acts (x := x) (fun p hp ⟨l, hl, hl'⟩ => ht p hp ?_) (mem_footprint.2 ⟨h₁.lt, h₂, h₁.lt, .inl rfl⟩)
  have e : l = x := (Arena.mem_footprint_leaf h₂ h₁.lt).1 hl'
  subst e
  have : l = p := Decidable.byContradiction fun hne => (h.reserved _ hR).not_part hne (mem_footprint.1 hl).2.2
  exact this ▸ hR

/-- What a step does to the units of the slots, once it derives from no internal authority, has no internal place among its targets and frees none
of these units. -/
theorem Supplier.kept (h : Supplier R au M c f K σ) {L : List (UnitRef × Nat)} (hU : Units R σ.st.S L) {e : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}
    {st' : Shared} (hs : Succ e d σ.st o w st') (hf' : f ∈ st'.S.frames) (hk' : KInvCA st'.S) (hder : ∀ x, R.Has x → ¬ d.Derives (au x))
    (ht : ∀ p ∈ d.targets, p ∉ R.slots) (hfree : ∀ p a, d = .free p a → ∀ t ∈ L, t.1.root ≠ p) : Units R st'.S L :=
  units_spared h.kernel hs h.mem hf' (fun o ho => h.reserved o (.inr ho))
    (fun o ho => (h.placed hs hf' hder o (.inr ho)).1.reserved hk' (h.placed hs hf' hder o (.inr ho)).2) hU ht hfree

/-- The stack of the followed context above the frame of the activation, along one step (B2.9.1; S1 §72, §73). -/
theorem stack_part {q q' : Ctl Θ Empty} {N N' : List (Kont Θ Empty)} {B : List Nat} (hl : ControlLive σ) (hk : KInvCA σ.st.S)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hq : σ.Q c = some q) (hu : q.phase.User) (hq' : σ'.Q c = some q') (hu' : q'.phase.User)
    (hN : q.kont = N ++ K) (hN' : q'.kont = N' ++ K) (hB : σ.st.S.stk c = (framesOf N).map (·.frame) ++ f :: B) :
    σ'.st.S.stk c = (framesOf N').map (·.frame) ++ f :: B := by
  have e : q.calls = (framesOf N).map (·.frame) ++ (framesOf K).map (·.frame) := by unfold Ctl.calls; rw [hN, framesOf_append, List.map_append]
  have e' : q'.calls = (framesOf N').map (·.frame) ++ (framesOf K).map (·.frame) := by unfold Ctl.calls; rw [hN', framesOf_append, List.map_append]
  rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hl hk h hq hu hq' hu' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨f', h₂, h₁⟩
  · rw [e, e'] at h₂; rw [h₁, hB, List.append_cancel_right h₂]
  · rw [e, e', ← List.cons_append] at h₂; rw [h₁, hB, List.append_cancel_right h₂]; rfl
  · rw [e, e', ← List.cons_append] at h₂; rw [h₁, hB, List.append_cancel_right h₂]; rfl

/-- What a request of a control in the shown identities does not do (B2.1.4): it derives from no hidden authority. -/
theorem inside_derives {S : SC} {HA HP : Nat → Prop} {d : Demand Θ} (hd : d.Inside (shown S HA HP)) {b : Nat} (hb : HA b) : ¬ d.Derives b := by
  cases d <;> first
    | exact id
    | exact fun h => hd.elim
    | exact fun h => hd.1.1.2 (h ▸ hb)
    | exact fun h => hd.1.2 (h ▸ hb)

/-- The targets of a request in the shown identities are shown. -/
theorem inside_targets {S : SC} {HA HP : Nat → Prop} {d : Demand Θ} (hd : d.Inside (shown S HA HP)) : ∀ p ∈ d.targets, ¬ HP p := by
  intro p hp
  cases d <;> simp only [Demand.targets, List.mem_cons, List.not_mem_nil, or_false] at hp
  case transfer => rcases hp with rfl | rfl; exact hd.1.2.2; exact hd.2.2.2
  case alloc => subst hp; exact hd.2.2
  case rmw => subst hp; exact hd.1.2.2
  case depend => subst hp; exact hd.1.2.2
  case launch => obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp; exact (hd.2 v hv).2.2
  case install => subst hp; exact hd.2.2.2
  case endV => subst hp; exact hd.2
  all_goals (subst hp; exact hd.2.2)

/-- A step of user code stays in it, but the O7 of the epilogue of the entry. -/
theorem Move.user {q q' : Ctl Θ Empty} {e : Option (Ev Θ Empty)} (h : Move Θ Empty q e q') (hu : q.phase.User) :
    q'.phase.User ∨ q.cur = .run .skip ∧ q.kont = [] := by
  cases h <;> first | exact .inl hu | exact .inr ⟨rfl, rfl⟩ | exact hu.elim

/-- No transfer crosses the end of an invocation (B2.6.1). -/
theorem Move.stays {q q' : Ctl Θ Empty} {e : Option (Ev Θ Empty)} (h : Move Θ Empty q e q') {w : Way} {I : Invocation} {k : List (Kont Θ Empty)}
    (hc : q.cur = .leave w) (hk : q.kont = .frame I :: k) (hu : q.phase.User) : False := by
  cases h <;> first | (cases hc; done) | (cases hk; done) | exact hu.elim

/-- A step at a prepared call starts the callee (B4.4.2, B4.5.1). -/
theorem Move.called {q q' : Ctl Θ Empty} {e : Option (Ev Θ Empty)} (h : Move Θ Empty q e q') {c : Call} (hc : q.cur = .run (.call c)) (hu : q.phase.User) :
    ∃ t f a p, q' = q.call c t f a p := by
  cases h <;> first | (cases hc; exact ⟨_, _, _, _, rfl⟩) | (cases hc; done) | exact hu.elim

/-- Only a call opens an invocation (B4.6.1). -/
theorem Move.inner {q q' : Ctl Θ Empty} {e : Option (Ev Θ Empty)} (h : Move Θ Empty q e q') (hc : ∀ cl, q.cur ≠ .run (.call cl))
    (hN : framesOf q.kont = []) : framesOf q'.kont = [] := by
  cases h <;> first
    | exact absurd rfl (hc _)
    | exact hN
    | (cases hN; done)
    | (rename_i hl; exact (onLexical_frames hl).1.trans hN)

/-- The variation of the load of the slots along a transition (B2.1.4): none, or the places of a unit that this O14 creates for one of them, or those of a unit
that this O13 releases. -/
def Loads (R : Reserve) (c : Nat) (σ : Config (Ctl Θ Empty)) (a : Act Θ Empty) (σ' : Config (Ctl Θ Empty)) : Prop :=
  load R σ'.st.S.flat = load R σ.st.S.flat ∨ a.ctx = c ∧ ∃ q i u n, σ.Q c = some q ∧ u.owner ∈ R.slots ∧
    (eventOf q σ.st.S a = some (.create i u) ∧ load R σ'.st.S.flat = load R σ.st.S.flat + n ∨
      eventOf q σ.st.S a = some (.free i u) ∧ load R σ.st.S.flat = load R σ'.st.S.flat + n)

/-- **Every transition keeps the provider of an activation** (B2.1.4, B4.5.3), whatever its context, until the evaluation above `K` is complete: a step of
another context, or of a callee, has another current frame and touches no internal place; a step of the activation names none, but at the O14 of its units,
deferred bodies included. The load of its slots grows at the O14 of a unit of this activation only, and decreases at the O13 of one only. -/
theorem supplier_move (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hK : K = [] ∨ ∃ I k, K = .frame I :: k) (hi : Supplier R au M c f K σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    Supplier R au M c f K σ' ∧ Loads R c σ a σ' ∨ a.ctx = c ∧ ∃ q, σ.Q c = some q ∧ q.kont = K ∧ q.cur = .run .skip := by
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel
  have hl' := controlLive_step (Ext.empty_lawful m) hi.live h
  have hap' := unitsApart_step h hi.apart
  obtain ⟨q, N, v, hq, hu, hN, hv, hroom, hU, B, hB⟩ := hi.part
  have hHA : ∀ b, (∃ x, R.Has x ∧ b = au x) → b < σ.st.S.A.length := fun b ⟨x, hx, e⟩ => by
    obtain ⟨y, hy, -⟩ := (hi.places x hx).1.root; exact e ▸ lt_of_getElem? hy
  have hHP : ∀ x, R.Has x → x < σ.st.S.P.length := fun x hx => (hi.places x hx).1.lt
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  -- the kernel part, for a request of a frame which is not that of the activation
  have foreign : ∀ {d : Demand Θ} {o : Obs}, request P q₀ = some (.core d) → Succ a.ctx d σ.st o (result σ.st.S d o) σ'.st → f ∈ σ'.st.S.frames →
      (σ.st.S.view a.ctx).top ≠ f → (∀ x, R.Has x → ¬ d.Derives (au x)) →
      (∀ p b, d = .free p b → ∀ t ∈ v.dues, t.1.root ≠ p) →
      (∀ x, R.Has x → Local σ'.st.S f (au x) x ∧ isLeaf σ'.st.S.P x) ∧ σ'.st.S.I R.prov = .init ∧
        Units R σ'.st.S (v.dues.filter fun t => decide (t.1.owner ∈ R.slots)) := fun {d o} _ hs hf' hnt hder hfree => by
    have ht : ∀ p ∈ d.targets, ¬ R.Has p := fun p hp hR => ?_
    · exact ⟨hi.placed hs hf' hder, hi.filled hs hf' hder (hi.spared ht (.inl rfl)), hi.kept hU hs hf' hk' hder (fun p hp hn => ht p hp (.inr hn))
        fun p b e t ht => hfree p b e t (List.mem_filter.1 ht).1⟩
    obtain ⟨h₁, h₂⟩ := hi.places p hR
    have hx : p ∈ region σ.st.S p := mem_footprint.2 ⟨h₁.lt, h₂, h₁.lt, .inl rfl⟩
    exact sole_apart hi.kernel (fun l hl => h₁.sole hl) (kout_ok hs.1 hs.2.2.1).1 hnt p hp ⟨p, hx, hx⟩
  by_cases hac : a.ctx = c
  · subst hac
    cases Option.some.inj (hq₀.symm.trans hq)
    obtain ⟨q', hq'⟩ : (∃ q', σ'.Q a.ctx = some q') ∨ (q.cur = .run .skip ∧ q.kont = []) := by
      by_cases he : q.cur = .run .skip ∧ q.kont = []
      · exact .inr he
      · exact .inl ((step_effect h hq₀).1 fun h₁ h₂ => he ⟨h₁, h₂⟩)
    rotate_left
    · rename_i he; exact .inr ⟨rfl, q, hq, by rw [he.2] at hN ⊢; exact (List.append_eq_nil_iff.1 hN.symm).2.symm, he.1⟩
    rcases step_move (Ext.empty_lawful m) hi.live h hq hu.begun with ⟨h', -⟩ | ⟨-, q₂, hm, h'⟩
    · exact absurd rfl h'
    cases h' q' hq'
    -- the evaluation above `K` is complete, or the step is one of it
    have cut : (N = [] ∧ q.cur = .run .skip) ∨ (∃ N', q'.kont = N' ++ K ∧ Move Θ Empty { q with kont := N } (eventOf q σ.st.S a) { q' with kont := N' }) := by
      rcases hK with rfl | ⟨I, k, rfl⟩
      · refine .inr ⟨q'.kont, (List.append_nil _).symm, ?_⟩
        rw [List.append_nil] at hN; subst hN; exact hm
      · rcases move_invocation hm hN with ⟨h₁, h₂, -⟩ | h
        · exact .inl ⟨h₁, h₂⟩
        · exact .inr h
    rcases cut with ⟨rfl, hc⟩ | ⟨N', hN', hm'⟩
    · exact .inr ⟨rfl, q, hq, hN, hc⟩
    by_cases hend : q.kont = K ∧ q.cur = .run .skip
    · exact .inr ⟨rfl, q, hq, hend⟩
    have hu' : q'.phase.User := by
      rcases Move.user hm hu with h | ⟨h₁, h₂⟩
      · exact h
      · exact absurd ⟨by rw [h₂] at hN; rw [h₂, (List.append_eq_nil_iff.1 hN.symm).2], h₁⟩ hend
    have hstk := stack_part hi.live hi.kernel h hq hu hq' hu' hN hN' hB
    have hf' : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by rw [hstk]; simp)
    have hnames : AllIn (shown σ'.st.S (fun b => ∃ x, R.Has x ∧ b = au x) R.Has) a.ctx ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ K σ' := by
      rcases allIn_step hP h hHA hHP (fun _ => hi.masked) hi.names (hi.live.known hq) with h | ⟨-, q₁, hq₁, hne, hbare, hc⟩
      · exact h
      · exfalso
        cases Option.some.inj (hq.symm.trans hq₁)
        have hlen := congrArg List.length hbare
        rw [hN, List.length_map, List.length_map, List.length_append] at hlen
        have hN0 : N = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hN0
        rcases hc with hc | ⟨w, hc⟩
        · exact hend ⟨hN, hc⟩
        · obtain ⟨I, k, rfl⟩ := hK.resolve_left hne
          exact Move.stays hm hc hN hu
    -- the request of the control, in the shown identities
    have asked : ∀ {d : Demand Θ}, request P q = some (.core d) → d.Inside (shown σ.st.S (fun b => ∃ x, R.Has x ∧ b = au x) R.Has) ∨
        q.OwnUnit ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ d := fun {d} hr => by
      rcases ((hi.names.own q hq).2 hu).request hu hr with ⟨d', hd, h | h | h⟩ | ⟨⟨hne, hbare, hc⟩, -⟩ | ⟨t, ⟨-, -, h₁, h₂⟩, -⟩
      · cases hd; exact .inl h
      · cases hd; exact .inr h
      · exact (h.none fun _ h => h).elim
      rotate_left
      · exact absurd ⟨by rw [h₂]; rw [h₂] at hN; exact (List.append_eq_nil_iff.1 hN.symm).2.symm, h₁⟩ hend
      · exfalso
        have hlen := congrArg List.length hbare
        rw [hN, List.length_map, List.length_map, List.length_append] at hlen
        have hN0 : N = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hN0
        rcases hc with hc | ⟨w, hc⟩
        · exact hend ⟨hN, hc⟩
        · obtain ⟨I, k, rfl⟩ := hK.resolve_left hne
          exact Move.stays hm hc hN hu
    have hder : ∀ {d : Demand Θ}, request P q = some (.core d) → ∀ x, R.Has x → ¬ d.Derives (au x) := fun {d} hr x hx => by
      rcases asked hr with h | ⟨A, p, u, -, -, -, h⟩
      · exact inside_derives h ⟨x, hx, rfl⟩
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact id
    by_cases hNf : framesOf N = []
    · -- the activation itself
      have hv' : v = { q with kont := N } := by
        cases hv with
        | here => rfl
        | @under N₁ N₂ _ J _ => rw [framesOf_append] at hNf; exact absurd (List.append_eq_nil_iff.1 hNf).2 nofun
      subst hv'
      by_cases hcall : ∃ cl, q.cur = .run (.call cl)
      · -- a call suspends it
        obtain ⟨cl, hcl⟩ := hcall
        have ht : tauStep q = none := by
          obtain ⟨ph, env, pay, cur, k, n⟩ := q
          simp only at hcl; subst hcl; cases ph <;> rfl
        obtain ⟨d, o, hr, hs, -⟩ := step_request h hq hu ht
        have hd : ∃ ps s, d = .enter ps s := by
          rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, t, -, -, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
          any_goals (rw [hcl] at h; cases h)
          cases h; exact ⟨_, _, rfl⟩
        obtain ⟨ps, s, rfl⟩ := hd
        have hpart : ∃ v', Part N' q' v' ∧ v'.Room M ∧ v'.dues = ({ q with kont := N } : Ctl Θ Empty).dues := by
          obtain ⟨t, f₁, a₁, p₁, rfl⟩ := Move.called hm hcl hu
          obtain ⟨J, hJ⟩ : ∃ J : Invocation, N' = .frame J :: N := by
            have : (.frame ⟨f₁, cl.site, t.1.name, t.2.ceded t.1.sig, q.env, q.pay, t.1.delivery a₁ p₁ t.2, false⟩ :: q.kont : List (Kont Θ Empty)) = N' ++ K := hN'
            rw [hN, ← List.cons_append] at this
            exact ⟨_, (List.append_cancel_right this).symm⟩
          subst hJ
          refine ⟨_, Part.under (N₁ := []) hNf, ?_, ?_⟩
          · unfold Ctl.Room at hroom; simp only [hcl] at hroom; exact hroom
          · unfold Ctl.dues Ctl.live; simp only [hcl]; rfl
        obtain ⟨v', h₁, h₂, h₃⟩ := hpart
        have hn₀ : ∀ p ∈ (Demand.enter ps s : Demand Θ).targets, ¬ R.Has p := nofun
        have hU' := hi.kept hU hs hf' hk' (hder hr) nofun nofun
        exact .inl ⟨⟨hl', hk', hap', hnames, hi.placed hs hf' (hder hr), hi.filled hs hf' (hder hr) id, q', N', v', hq', hu', hN', h₁, h₂,
          by rw [h₃]; exact hU', B, hstk⟩, .inl (by rw [hU'.load_eq, hU.load_eq])⟩
      · have hcall : ∀ cl, q.cur ≠ .run (.call cl) := fun cl h => hcall ⟨cl, h⟩
        have hNf' : framesOf N' = [] := Move.inner hm' hcall hNf
        have hroom' : ({ q' with kont := N' } : Ctl Θ Empty).Room M := move_room hm' hroom hcall
        have hn : ∀ A p, q.cur = .opening A p → A.unit = none := fun A p => hi.apart.opening _ _ A p hq
        obtain ⟨m₁, m₂, m₃⟩ := move_dues hm' hn
        suffices (∀ x, R.Has x → Local σ'.st.S f (au x) x ∧ isLeaf σ'.st.S.P x) ∧ σ'.st.S.I R.prov = .init ∧
            Units R σ'.st.S (({ q' with kont := N' } : Ctl Θ Empty).dues.filter fun t => decide (t.1.owner ∈ R.slots)) ∧ Loads R a.ctx σ a σ' from
          .inl ⟨⟨hl', hk', hap', hnames, this.1, this.2.1, q', N', _, hq', hu', hN', .here hNf', hroom', this.2.2.1, B, hstk⟩, this.2.2.2⟩
        cases h with
        | tau hq₁ ht =>
          rw [m₃ fun i u => ?_]
          · exact ⟨hi.places, hi.init, hU, .inl rfl⟩
          · simp only [eventOf, tauEvent]
            constructor <;> split <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff]
        | complete hq₁ hp => cases Option.some.inj (hq₁.symm.trans hq); rw [hp] at hu; exact hu.elim
        | failed => exact (by assumption : Empty).elim
        | @op e q₁ r o out hq₁ hr _ hout =>
          cases Option.some.inj (hq₁.symm.trans hq)
          cases r with
          | ext x => exact x.elim
          | core d =>
            obtain ⟨res, hs, -⟩ := hout
            have hs : Succ e d σ.st o res out.st := hs
            have hd := hder hr
            obtain ⟨u₁, u₂, u₃, u₄⟩ := unit_event (S := σ.st.S) (o := o) hu.begun hr
            have hpl := hi.placed hs hf' hd
            have hS := (kout_ok hs.1 hs.2.2.1).2.2.2
            have hpre := (kout_ok hs.1 hs.2.2.1).1
            have hslots : ∀ o ∈ R.slots, Reserved σ.st.S f o := fun o ho => hi.reserved o (.inr ho)
            have hslots' : ∀ o ∈ R.slots, Reserved out.st.S f o := fun o ho => (hpl o (.inr ho)).1.reserved hk' (hpl o (.inr ho)).2
            by_cases hal : ∃ pr ow s, d = .alloc pr ow s
            · obtain ⟨pr, ow, s, rfl⟩ := hal
              obtain ⟨i, u, he⟩ := u₃ _ _ _ rfl
              obtain ⟨A, p, d', pr', hc, -, hau, hd', hroot, -⟩ := (u₁ i u).1 he
              cases hd'
              obtain ⟨A', p', hc', hdues⟩ := m₁ i u he
              rw [show q.cur = _ from hc] at hc'; cases hc'
              refine ⟨hpl, hi.filled hs hf' hd id, ?_⟩
              rw [hdues]
              by_cases how : u.owner ∈ R.slots
              · rw [List.filter_cons_of_pos (by simpa using how)]
                have := hU.alloc (S := σ.st.S) hpre how hi.mem hslots (by have h := hslots'; rw [hS] at h; exact h) u.auth
                have hU' : Units R out.st.S ((u, A.decl.size) :: ({ q with kont := N } : Ctl Θ Empty).dues.filter fun t => decide (t.1.owner ∈ R.slots)) := by
                  rw [hS, show A.decl.size = d'.shape.length by simp [ScopeDecl.size, hau]]
                  obtain ⟨r, b, ow⟩ := u
                  simp only at hroot; subst hroot
                  exact this
                refine ⟨hU', .inr ⟨rfl, q, i, u, A.decl.size, hq, how, .inl ⟨he, ?_⟩⟩⟩
                show load R out.st.S.flat = _
                rw [hU'.load_eq, hU.load_eq]; simp [total, Nat.add_comm]
              · rw [List.filter_cons_of_neg (by simpa using how)]
                have hU' := hi.kept hU hs hf' hk' hd (fun p hp => by rw [List.mem_singleton.1 hp]; exact how) nofun
                exact ⟨hU', .inl (hU'.load_eq.trans hU.load_eq.symm)⟩
            · have hin : d.Inside (shown σ.st.S (fun b => ∃ x, R.Has x ∧ b = au x) R.Has) := by
                rcases asked hr with h | ⟨A, p, u, -, -, -, h⟩
                · exact h
                · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
                  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
                  exact absurd ⟨_, _, _, rfl⟩ hal
              have htar := inside_targets hin
              refine ⟨hpl, hi.filled hs hf' hd (hi.spared htar (.inl rfl)), ?_⟩
              by_cases hfr : ∃ p b, d = .free p b
              · obtain ⟨p, b, rfl⟩ := hfr
                obtain ⟨i, u, he⟩ := u₄ _ _ rfl
                obtain ⟨w, A, -, -, -, hd'⟩ := (u₂ i u).1 he
                cases hd'
                obtain ⟨n, hdues⟩ := m₂ i u he
                rw [hdues] at hU
                by_cases how : u.owner ∈ R.slots
                · rw [List.filter_cons_of_pos (by simpa using how)] at hU
                  have := hU.free (S := σ.st.S) hpre hi.mem hslots (by have h := hslots'; rw [hS] at h; exact h)
                  have hU' : Units R out.st.S (({ q' with kont := N' } : Ctl Θ Empty).dues.filter fun t => decide (t.1.owner ∈ R.slots)) := by rw [hS]; exact this
                  refine ⟨hU', .inr ⟨rfl, q, i, u, n, hq, how, .inr ⟨he, ?_⟩⟩⟩
                  show _ = load R out.st.S.flat + n
                  rw [hU'.load_eq, hU.load_eq]; simp [total, Nat.add_comm]
                · rw [List.filter_cons_of_neg (by simpa using how)] at hU
                  suffices hU' : Units R out.st.S (({ q' with kont := N' } : Ctl Θ Empty).dues.filter fun t => decide (t.1.owner ∈ R.slots)) from ⟨hU', .inl (hU'.load_eq.trans hU.load_eq.symm)⟩
                  refine hi.kept hU hs hf' hk' hd (fun p hp hn => htar p hp (.inr hn)) fun p b e t ht => ?_
                  cases e
                  have hnd := (hi.apart.own _ _ hq).1.sublist ((Part.dues hv hN).1.map _)
                  rw [hdues] at hnd
                  exact fun e => (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨t, (List.mem_filter.1 ht).1, e⟩)
              · rw [m₃ fun i u => ⟨fun he => ?_, fun he => ?_⟩]
                · have hU' := hi.kept hU hs hf' hk' hd (fun p hp hn => htar p hp (.inr hn)) fun p b e => absurd ⟨p, b, e⟩ hfr
                  exact ⟨hU', .inl (hU'.load_eq.trans hU.load_eq.symm)⟩
                · obtain ⟨_, _, _, _, -, -, -, h, -⟩ := (u₁ i u).1 he
                  cases h; exact hal ⟨_, _, _, rfl⟩
                · obtain ⟨_, _, -, -, -, h⟩ := (u₂ i u).1 he
                  cases h; exact hfr ⟨_, _, rfl⟩
    · -- a callee
      cases hv with
      | here h => exact absurd h hNf
      | @under N₁ N₂ _ J hN₂ =>
        have hpart : ∃ v', Part N' q' v' ∧ v'.Room M ∧ v'.dues = (⟨q.phase, J.env, J.pay, .run .skip, N₂, q.next⟩ : Ctl Θ Empty).dues := by
          have hk₁ : q.kont = N₁ ++ .frame J :: (N₂ ++ K) := by rw [hN]; simp
          rcases move_invocation hm hk₁ with ⟨rfl, hc, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨N₁', hN₁', -⟩
          · have : N' = .frame { J with sent := true } :: N₂ := List.append_cancel_right (hN'.symm : N' ++ K = .frame { J with sent := true } :: N₂ ++ K)
            subst this
            exact ⟨_, Part.under (N₁ := []) hN₂, hroom, rfl⟩
          · have : N' = N₂ := List.append_cancel_right (hN'.symm : N' ++ K = N₂ ++ K)
            subst this
            refine ⟨_, Part.here hN₂, ?_, ?_⟩
            · show Ctl.Room M ⟨q.phase, J.env, J.pay, q.cur, N', q.next⟩; rw [hc]; exact hroom
            · show Ctl.dues ⟨q.phase, J.env, J.pay, q.cur, N', q.next⟩ = _; rw [hc]
          · have : N' = N₁' ++ .frame J :: N₂ := List.append_cancel_right (bs := K) (by rw [← hN', hN₁']; simp)
            subst this
            exact ⟨_, Part.under hN₂, hroom, rfl⟩
        obtain ⟨v', h₁, h₂, h₃⟩ := hpart
        rcases (step_effect h hq).2 with e | ⟨d, o, hr, hs⟩
        · exact .inl ⟨⟨hl', hk', hap', hnames, by rw [e]; exact hi.places, by rw [e]; exact hi.init, q', N', v', hq', hu', hN', h₁, h₂,
            by rw [h₃, e]; exact hU, B, hstk⟩, .inl (by rw [e])⟩
        · have hnt : (σ.st.S.view a.ctx).top ≠ f := by
            have hnd := hi.kernel.1.1.1.nodup
            obtain ⟨I, l, hI⟩ := List.exists_cons_of_ne_nil hNf
            rw [hI] at hB
            rw [SC.view_top (rest := l.map (·.frame) ++ f :: B) hB]
            intro e
            have hsn : (I.frame :: (l.map (·.frame) ++ f :: B)).Nodup := by have := SC.stk_nodup hnd a.ctx; rw [hB] at this; exact this
            exact (List.nodup_cons.1 hsn).1 (by rw [show I.frame = f from e]; simp)
          have := foreign hr hs hf' hnt (hder hr) fun p b e t ht => by
            subst e
            obtain ⟨i, u, he⟩ := (unit_event (S := σ.st.S) (o := o) hu.begun hr).2.2.2 _ _ rfl
            obtain ⟨w, A, hc, -, hau, hd⟩ := ((unit_event (S := σ.st.S) (o := o) hu.begun hr).2.1 i u).1 he
            cases hd
            obtain ⟨l, l', hdues, hmem⟩ := (Part.dues (.under hN₂) hN).2 hNf
            obtain ⟨n, hn⟩ := hmem w A u hc hau
            have hnd := (hi.apart.own _ _ hq).1
            rw [hdues, List.map_append, List.map_append, List.append_assoc] at hnd
            exact fun e => (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem hn) _ (List.mem_append_left _ (List.mem_map_of_mem ht)) e.symm
          exact .inl ⟨⟨hl', hk', hap', hnames, this.1, this.2.1, q', N', v', hq', hu', hN', h₁, h₂, by rw [h₃]; exact this.2.2, B, hstk⟩,
            .inl (by rw [this.2.2.load_eq, hU.load_eq])⟩
  · -- another context
    have hq' : σ'.Q c = some q := others_kept hi.live h (Ne.symm hac) hq
    have hstk := stack_part hi.live hi.kernel h hq hu hq' hu hN hN hB
    have hf' : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := c) (by rw [hstk]; simp)
    have hnames := (allIn_step hP h hHA hHP (fun _ => hi.masked) hi.names (hi.live.known hq)).resolve_right fun h => hac h.1
    rcases (step_effect h hq₀).2 with e | ⟨d, o, hr, hs⟩
    · exact .inl ⟨⟨hl', hk', hap', hnames, by rw [e]; exact hi.places, by rw [e]; exact hi.init, q, N, v, hq', hu, hN, hv, hroom, by rw [e]; exact hU, B, hstk⟩,
        .inl (by rw [e])⟩
    · have hb := (hi.names.others _ hac _ hq₀).1
      have hd := OthersIn.asks hi.names.others hac hq₀ hr
      have hnt : (σ.st.S.view a.ctx).top ≠ f := fun e => by
        have hlive : σ.st.S.Live a.ctx := (hi.live _).1 (by rw [hq₀]; nofun)
        have := view_top_mem (hi.kernel.1.1.1.nonempty _ hlive)
        rw [e] at this
        exact hac (ReparentAux.stk_unique hi.kernel.1.1.1.nodup this (by rw [hB]; simp))
      have := foreign hr hs hf' hnt (fun x hx => hd.elim (fun hd => inside_derives hd ⟨x, hx, rfl⟩) fun ⟨_, h⟩ => h ▸ id) fun p b e t ht => by
        subst e
        obtain ⟨i, u, he⟩ := (unit_event (S := σ.st.S) (o := o) hb hr).2.2.2 _ _ rfl
        obtain ⟨w, A, hc, -, hau, hd⟩ := ((unit_event (S := σ.st.S) (o := o) hb hr).2.1 i u).1 he
        cases hd
        have hm : (u, A.decl.size) ∈ q₀.dues := List.mem_flatMap.2 ⟨(A, _), List.mem_append_left _ (by rw [hc]; exact .head _), by simp [Activation.due, hau]⟩
        exact fun e => hi.apart.apart _ _ _ _ hac hq₀ hq _ hm _ ((Part.dues hv hN).1.subset ht) e.symm
      exact .inl ⟨⟨hl', hk', hap', hnames, this.1, this.2.1, q, N, v, hq', hu, hN, hv, hroom, this.2.2, B, hstk⟩, .inl (by rw [this.2.2.load_eq, hU.load_eq])⟩

/-- Every transition keeps the provider of an activation, until the evaluation above `K` is complete. -/
theorem supplier_step (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hK : K = [] ∨ ∃ I k, K = .frame I :: k) (hi : Supplier R au M c f K σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    Supplier R au M c f K σ' ∨ a.ctx = c ∧ ∃ q, σ.Q c = some q ∧ q.kont = K ∧ q.cur = .run .skip :=
  (supplier_move hP hdd hK hi h).imp_left And.left

/-- **The provider lasts as long as the body** (B4.5.3), on every prefix of every execution, the calls that the activation makes, its deferred actions and
the steps of the other contexts included: every configuration has it, up to the one where the evaluation above `K` is complete. -/
theorem supplier_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hK : K = [] ∨ ∃ I k, K = .frame I :: k) {s₀ s : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s₀ h s) : ∀ {σ : Config (Ctl Θ Empty)}, s₀ = .running σ →
    Supplier R au M c f K σ →
    ((∀ x ∈ h, Supplier R au M c f K x.1) ∧ ∀ σ', s = .running σ' ∨ s = .stopped σ' → Supplier R au M c f K σ') ∨
      ∃ h₁ h₂ σ₁, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ s ∧
        (∀ x ∈ h₁, Supplier R au M c f K x.1) ∧ Supplier R au M c f K σ₁ ∧ ∃ q, σ₁.Q c = some q ∧ q.kont = K ∧ q.cur = .run .skip := by
  induction hr with
  | nil =>
    intro σ e hi
    subst e
    exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact hi⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ e hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      cases hst <;> cases hr
      all_goals exact .inl ⟨by simpa using hi, fun σ' h => by rcases h with h | h <;> cases h; exact hi⟩
    | running σ₁ =>
      rcases supplier_step hP hdd hK hi hst with hi' | ⟨-, hend⟩
      · rcases ih rfl hi' with ⟨h₁, h₂⟩ | ⟨h₁, h₂, σ₂, rfl, hr₁, hr₂, h₃, h₄⟩
        · exact .inl ⟨List.forall_mem_cons.2 ⟨hi, h₁⟩, h₂⟩
        · exact .inr ⟨(σ₀, a) :: h₁, h₂, σ₂, rfl, .cons hst hr₁, hr₂, List.forall_mem_cons.2 ⟨hi, h₃⟩, h₄⟩
      · exact .inr ⟨[], _, σ₀, rfl, .nil _, .cons hst hr, nofun, hi, hend⟩

/-- The load of the slots is the size of the units that the activation has due in them, and fits its bound (B2.1.4), the activation being suspended or not. -/
theorem supplier_load (h : Supplier R au M c f K σ) : ∃ q N v, σ.Q c = some q ∧ q.kont = N ++ K ∧ Part N q v ∧
    load R σ.st.S.flat = total (v.dues.filter fun t => decide (t.1.owner ∈ R.slots)) ∧ total v.dues ≤ M := by
  obtain ⟨q, N, v, hq, -, hN, hv, hroom, hU, -⟩ := h.part
  exact ⟨q, N, v, hq, hN, hv, hU.load_eq, hroom.due_le⟩

/-- **The provider of an activation at the start of a plan** (B2.1.4), the entry of a program for `K = []`: the internal places are in place, the provider is `Init`,
the slots hold nothing, and no control names these places. Nothing is asked of the future: neither margin, nor success, nor legality. -/
theorem supplier_entry {p : Plan Θ Empty} (hl : ControlLive σ) (hk : KInvCA σ.st.S) (hap : UnitsApart σ)
    (hnames : AllIn (shown σ.st.S (fun b => ∃ x, R.Has x ∧ b = au x) R.Has) c ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ K σ)
    (hpl : ∀ x, R.Has x → Local σ.st.S f (au x) x ∧ isLeaf σ.st.S.P x) (hin : σ.st.S.I R.prov = .init) (hempty : ∀ x, ¬ Supplied R σ.st.S.flat x)
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run p) (hkt : q.kont = K) (hstk : ∃ B, σ.st.S.stk c = f :: B) :
    Supplier R au p.peak c f K σ := by
  obtain ⟨B, hB⟩ := hstk
  have hd : ({ q with kont := [] } : Ctl Θ Empty).dues = [] := by unfold Ctl.dues Ctl.live; simp only [hcur]; rfl
  refine ⟨hl, hk, hap, hnames, hpl, hin, q, [], _, hq, hu, hkt, .here rfl, ?_, ?_, B, hB⟩
  · unfold Ctl.Room; simp only [hcur]; exact ⟨by simp [dueK, liveK, total], trivial⟩
  · rw [hd]; exact ⟨fun x => ⟨fun h => absurd h (hempty x), fun ⟨_, h, _⟩ => (nomatch h)⟩, nofun, .nil, nofun⟩

private theorem over_frames : ∀ {M : List (Kont Θ Empty)} {O : Own}, framesOf M ≠ [] → O.over M = .none
  | [], _, h => absurd rfl h
  | .frame _ :: _, _, _ => rfl
  | .seq _ :: M, _, h | .loop _ :: M, _, h | .block _ _ :: M, _, h | .scope _ :: M, _, h => over_frames (M := M) h
  | .closing .. :: M, _, h => congrArg Own.strict (over_frames (M := M) h)

/-- **The automatic O14 of an activation are legal and do not fail** (S1 §71; B2.1.4, B4.5.3), on every prefix of its body, whatever the depth of the calls
and the contexts that act. The capacity contract is that of the provider of this activation, and the bound `M` is that of its own plan: the units of its
callers and of its callees do not count. The inequality comes from the correspondence of the control with the state: no margin is assumed, and
only the O13 that were done have released anything. -/
theorem supplier_alloc (hi : Supplier R au M c f K σ) {cap : Nat} (hcap : Capacity Θ.ks.toK R cap) (hM : M ≤ cap) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    {ow : Nat} {s : UnitShape} (hr : request P q = some (.core (.alloc R.prov ow s))) :
    KPre c (.alloc R.prov ow s : Demand Θ) σ.st ∧ load R (σ.st.S.view c) + s.length ≤ M ∧
      Θ.ks.toK.Satisfiable R.prov (s.at σ.st.S.P.length) (σ.st.S.view c) ∧ ¬ Fails c (.alloc R.prov ow s : Demand Θ) σ.st := by
  obtain ⟨q₁, N, v, hq₁, hu, hN, hv, hroom, hU, B, hB⟩ := hi.part
  cases Option.some.inj (hq.symm.trans hq₁)
  obtain ⟨M', K', hkt, hbare, he, hp, hc, hkk⟩ := (hi.names.own q hq).2 hu
  obtain ⟨A, p, u, hcur, hau, hreq⟩ : ∃ A p u, q.cur = .opening A p ∧ A.decl.unit = some u ∧ u.request q.env = some (.alloc R.prov ow s : Demand Θ) := by
    obtain ⟨i, u, he⟩ := (unit_event (S := σ.st.S) (o := .none) hu.begun hr).2.2.1 _ _ _ rfl
    rcases request_user hu hr with ⟨hd, _, _, _, h, h'⟩ | ⟨-, -, -, h⟩ | ⟨A, p, u, d, h, h', h'', h₃⟩ | ⟨_, _, e, _, d, _, h', h₃⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨I, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨-, -, -, h⟩
    · exfalso
      obtain ⟨_, _, _, _, hc', -⟩ := ((unit_event (S := σ.st.S) (o := .none) hu.begun hr).1 i u).1 he
      rw [h] at hc'; cases hc'
    · rcases epilogue_cases P with ⟨-, h'⟩ | ⟨t, -, h'⟩ <;> rw [h'] at h <;> cases h
    · cases h₃; exact ⟨A, p, u, h, h', h''⟩
    · cases h₃; cases e <;> obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h' <;> cases h
    · cases h
    · cases h
    · unfold Invocation.request at h; split at h <;> cases h
    · cases h
    · cases h
  obtain ⟨t, ht, hreq⟩ := Option.bind_eq_some_iff.1 hreq
  obtain ⟨t', ht', hd⟩ := Option.map_eq_some_iff.1 hreq
  obtain ⟨e₁, rfl, rfl⟩ : t.2 = R.prov ∧ t'.2 = ow ∧ u.shape = s := by
    simp only [Demand.alloc.injEq] at hd; exact hd
  rw [hcur] at hc
  -- the unit is one of the activation, which is the current one
  have huse : (Own.over ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ M').unit u := by
    rcases hc.1.decl.unit u hau with h | ⟨h, -⟩
    · exact h
    · have := (Opd.Inside.desig he h ht).2
      rw [e₁] at this; exact absurd (.inl rfl) this.2
  have hlen : N = M' := by
    have h := congrArg List.length hbare
    simp only [List.length_map] at h
    exact (List.append_inj' (hN.symm.trans hkt) h.symm).1
  subst hlen
  have hNf : framesOf N = [] := Classical.byContradiction fun h => by rw [over_frames h] at huse; exact huse
  have huse : u.Uses R := by
    have key : ∀ {N : List (Kont Θ Empty)}, framesOf N = [] → Own.over ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ N = ⟨[], fun _ => none, (·.Uses R), fun _ => False⟩ := by
      intro N h
      induction N with
      | nil => rfl
      | cons κ N ih => cases κ <;> first | exact ih h | exact congrArg Own.strict (ih h) | cases h
    rw [key hNf] at huse; exact huse
  have hv' : v = { q with kont := N } := by
    cases hv with
    | here => rfl
    | @under N₁ N₂ _ J _ => rw [framesOf_append] at hNf; exact absurd (List.append_eq_nil_iff.1 hNf).2 nofun
  subst hv'
  obtain ⟨-, ⟨a₂, o₂, ho, how⟩, hshape⟩ := huse
  have how : t'.2 ∈ R.slots := by rw [how] at ht'; cases ht'; exact ho
  have hl : σ.st.S.Live c := (hi.live _).1 (by rw [hq]; nofun)
  have htop : (σ.st.S.view c).top = f := SC.view_top (rest := B) (by rw [hB, hNf]; rfl)
  have hview : ∀ {x}, σ.st.S.flat.Usable x → (σ.st.S.view c).Usable x := fun h =>
    (usable_mem_congr (t := σ.st.S.flat) (F' := (σ.st.S.view c).F) fun _ => SC.mem_view_F hl).2 h
  obtain ⟨r₁, -, r₃⟩ := supplier_right hi htop _ (.inl rfl)
  obtain ⟨o₁, -, o₃⟩ := supplier_right hi htop _ (.inr how)
  obtain ⟨h₁, h₂, h₃⟩ := hshape.at σ.st.S.P.length
  have hle : load R (σ.st.S.view c) + u.shape.length ≤ M := by
    rw [load_view hl, hU.load_eq]
    unfold Ctl.Room at hroom
    simp only [hcur] at hroom
    obtain ⟨hn, hroom, -⟩ := hroom
    have h₁ : total ({ q with kont := N } : Ctl Θ Empty).dues = dueK N := by
      simp [Ctl.dues, Ctl.live, Cur.live, hcur, Activation.due, hn, dueK]
    have h₂ : A.decl.size = u.shape.length := by simp [ScopeDecl.size, hau]
    have h₃ : ∀ l : List (UnitRef × Nat), total (l.filter fun t => decide (t.1.owner ∈ R.slots)) ≤ total l := fun l => by
      induction l with
      | nil => exact Nat.le_refl _
      | cons t l ih =>
        by_cases h : t.1.owner ∈ R.slots
        · rw [List.filter_cons_of_pos (by simpa using h)]; simp only [total, List.map_cons, List.sum_cons] at ih ⊢; omega
        · rw [List.filter_cons_of_neg (by simpa using h)]; simp only [total, List.map_cons, List.sum_cons] at ih ⊢; omega
    have := h₃ ({ q with kont := N } : Ctl Θ Empty).dues
    omega
  have hsat : Θ.ks.toK.Satisfiable R.prov (u.shape.at σ.st.S.P.length) (σ.st.S.view c) := by
    rw [hcap]; simp only [UnitShape.at, List.length_map]; omega
  refine ⟨⟨h₁, h₂, h₃, hview r₁, fun l hl' => ?_, .inl r₃, o₃, hview o₁⟩, hle, hsat, fun hn => hn hsat⟩
  obtain rfl := (Arena.mem_footprint_leaf (hi.places _ (.inl rfl)).2 (hi.places _ (.inl rfl)).1.lt).1 hl'
  exact hi.init

/-- The conclusion of `IF-02` (B1.1.6), where the class `fail` is excluded, in an activation whose provider keeps its capacity contract, calls included: a legal and
enabled request of the control, that is not the O14 of another provider, has a transition for every admissible observation (B2.1.4). -/
theorem supplier_if02 (hi : Supplier R au M c f K σ) {cap : Nat} (hcap : Capacity Θ.ks.toK R cap) (hM : M ≤ cap) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    {d : Demand Θ} (hr : request P q = some (.core d)) (hown : ∀ pr ow s, d = .alloc pr ow s → pr = R.prov) {o : Obs}
    (hl : Legal c d σ.st) (he : (reqIface (Ext.empty Θ)).Enabled c (.core d) σ.st) (ho : Adm m d σ.st o) :
    ∃ a σ', a.ctx = c ∧ Step P (Ext.empty Θ) m σ a (.running σ') := by
  have hf : ¬ Fails c d σ.st := by
    cases d with
    | alloc pr ow s => cases hown _ _ _ rfl; exact (supplier_alloc hi hcap hM hq hr).2.2.2
    | _ => exact id
  exact ⟨_, _, rfl, step_native hq hr hl he hf ho⟩

end

/-! ## Its installation (B4.5.1, B4.5.3) -/

/-- The internal places of the activation of a function whose frame starts at `p`: the first ones of its schema (B4.5.1). -/
def Func.reserve (F : Func Θ Empty) (p : Nat) : Reserve := ⟨p, (List.range F.schema.slots).map (p + 1 + ·)⟩

/-- The hygiene of a function (B2.1.4, B4.5.3), on its body alone: it names no internal place of its frame, in its operands, branches, preparations,
deferred bodies and lists of ends; only the units of its scopes use them. -/
def Func.Tidy (F : Func Θ Empty) : Prop :=
  F.body.Inside ⟨fun i => 1 + F.schema.slots ≤ i ∧ i < F.parts.length, fun j => 1 + F.schema.slots ≤ j ∧ j < F.frame.length⟩ ⟨[], fun _ => none, (·.Uses (F.reserve 0)), fun _ => False⟩

instance decDesigAt (o : Opd) (p : Nat) : Decidable (∃ a, o = .lit (.desig a p)) := match o with
  | .lit (.desig a q) => if h : q = p then isTrue ⟨a, by rw [h]⟩ else isFalse fun ⟨_, e⟩ => h (by cases e; rfl)
  | .lit (.data _) | .lit (.desigs _) | .var _ | .nth _ _ => isFalse fun ⟨_, e⟩ => (nomatch e)

instance decDesigIn (o : Opd) (l : List Nat) : Decidable (∃ a p, p ∈ l ∧ o = .lit (.desig a p)) := match o with
  | .lit (.desig a q) => if h : q ∈ l then isTrue ⟨a, q, h, rfl⟩ else isFalse fun ⟨_, _, h', e⟩ => h (by cases e; exact h')
  | .lit (.data _) | .lit (.desigs _) | .var _ | .nth _ _ => isFalse fun ⟨_, _, _, e⟩ => (nomatch e)

instance decUses (R : Reserve) (u : UnitDecl) : Decidable (u.Uses R) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance Func.decTidy [∀ h : Head Θ Empty, Decidable h.Honest] (F : Func Θ Empty) : Decidable F.Tidy :=
  haveI : DecidablePred (Own.mk [] (fun _ => none) (·.Uses (F.reserve 0)) (fun _ => False)).unit := fun u => inferInstanceAs (Decidable (u.Uses (F.reserve 0)))
  haveI : DecidablePred (Own.mk [] (fun _ => none) (·.Uses (F.reserve 0)) (fun _ => False)).op := fun _ => isFalse id
  haveI : DecidablePred (IdSet.mk (fun i => 1 + F.schema.slots ≤ i ∧ i < F.parts.length) fun j => 1 + F.schema.slots ≤ j ∧ j < F.frame.length).auth := fun i =>
    inferInstanceAs (Decidable (1 + F.schema.slots ≤ i ∧ i < F.parts.length))
  haveI : DecidablePred (IdSet.mk (fun i => 1 + F.schema.slots ≤ i ∧ i < F.parts.length) fun j => 1 + F.schema.slots ≤ j ∧ j < F.frame.length).place := fun j =>
    inferInstanceAs (Decidable (1 + F.schema.slots ≤ j ∧ j < F.frame.length))
  inferInstanceAs (Decidable (Plan.Inside _ _ F.body))

section
variable {P : Program Θ Empty} {m : Mach} {c f : Nat} {σ : Config (Ctl Θ Empty)} {F : Func Θ Empty}

theorem Func.has_reserve {p x : Nat} : (F.reserve p).Has x ↔ ∃ i, i < 1 + F.schema.slots ∧ x = p + i := by
  unfold Reserve.Has Func.reserve
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1 + i, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i, by omega, by omega⟩

theorem Func.internal_part {i : Nat} (hi : i < 1 + F.schema.slots) : F.parts[i]? = some [(none, 0)] ∧ F.place i = i := by
  have key : ∀ n i, i < n → ∀ l : List UnitShape, ((List.replicate n [(none, 0)] ++ l)[i]? = some [(none, 0)]) ∧
      (((List.replicate n ([(none, 0)] : UnitShape) ++ l).take i).map List.length).sum = i := by
    intro n i h l
    refine ⟨by rw [List.getElem?_append_left (by simpa using h)]; simp [h], ?_⟩
    rw [List.take_append_of_le_length (by simpa using Nat.le_of_lt h), List.take_replicate, List.map_replicate, List.sum_replicate_nat, Nat.min_eq_left (Nat.le_of_lt h)]
    simp
  have e : F.parts = List.replicate (1 + F.schema.slots) [(none, 0)] ++ (F.homes ++ (F.sig.result.toList ++ F.schema.locals.map (·.2))) := by
    unfold Func.parts; rw [Nat.add_comm, List.replicate_succ, List.cons_append]
  unfold Func.place
  rw [e]; exact key _ _ hi _

theorem Func.place_ge (hF : F.Formed) : ∀ k, k ≤ F.parts.length → k ≤ F.place k
  | 0, _ => Nat.zero_le _
  | k + 1, h => by
    have ih := place_ge hF k (by omega)
    have hk : k < F.parts.length := h
    have hpos : 0 < (F.parts[k]).length := List.length_pos_iff.2 (hF.2.2.2.1 _ (List.getElem_mem hk)).1
    unfold Func.place at ih ⊢
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem Plan.rebase_bounds (a p : Nat) : ∀ q : Plan Θ Empty, (q.rebase a p).bounds = q.bounds
  | .skip | .trap | .exit _ _ | .intro _ _ | .call _ | .launch _ _ => rfl
  | .op _ _ q r | .seq q r | .cond _ q r | .edge _ q r => by simp only [Plan.rebase, Plan.bounds, rebase_bounds a p q, rebase_bounds a p r]
  | .loop q | .block _ _ q => rebase_bounds a p q
  | .scope d q => by
    have hs : (d.rebase a p).size = d.size := by unfold ScopeDecl.size ScopeDecl.rebase; cases d.unit <;> rfl
    simp only [Plan.rebase, Plan.bounds, rebase_bounds a p q, ScopeDecl.around, hs]; rfl
  | .register d q => by
    have hs : (d.region.rebase a p).size = d.region.size := by unfold ScopeDecl.size ScopeDecl.rebase; cases d.region.unit <;> rfl
    simp only [Plan.rebase, Plan.bounds, rebase_bounds a p q, ScopeDecl.around, ActDecl.rebase, hs]; rfl

/-- **The prologue leaves the provider of the activation installed** (B2.1.4, B4.5.1, B4.5.3), created by the O6 and initialized by the O10 of the prologue, before the
body starts, so before any O14; and its slots hold nothing. The bound is that of the body. -/
theorem supplier_start (hF : F.Formed) (ht : F.Tidy) {a p : Nat} {I : Invocation} {k : List (Kont Θ Empty)} {st₀ : Shared} {t : Entering} {done : List Inst} {fl : List Inst}
    (hi : PrologueInv c f (afterPrologue F a p I k) st₀ (F.env a p t) (F.lodging a p) done [] σ) (hdone : done = .fill a p [F.schema.cell] :: fl)
    (hfl : ∀ i < 1 + F.schema.slots, 0 < i → a + i ∉ done.flatMap Inst.auths) (hap : UnitsApart σ) (hin : t.Inside (upTo a p))
    (hg : ∀ k s, F.parts[k]? = some s → Grafted st₀.S.P (p + F.place k) s)
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) (hen : q.env = F.env a p t ∧ q.pay = none) (hcur : q.cur = .run .skip)
    (hk : q.kont = afterPrologue F a p I k) : Supplier (F.reserve p) (fun x => a + (x - p)) F.body.peak c f (.frame I :: k) σ := by
  have hlen := F.parts_length
  have hkept : ∀ i, i < F.parts.length → Local σ.st.S f (a + i) (p + F.place i) := fun i hi' =>
    hi.kept (a + i, p + F.place i) (List.mem_map.2 ⟨i, List.mem_range.2 hi', rfl⟩)
  have hplace : ∀ x, (F.reserve p).Has x → Local σ.st.S f (a + (x - p)) x ∧ isLeaf σ.st.S.P x := fun x hx => by
    obtain ⟨i, hi', rfl⟩ := Func.has_reserve.1 hx
    obtain ⟨h₁, h₂⟩ := Func.internal_part hi'
    have h := hkept i (by omega)
    rw [h₂] at h
    rw [Nat.add_sub_cancel_left]
    refine ⟨h, (kids_nil_iff ..).1 ?_⟩
    have hgr := (hg i _ h₁).extends hi.grown
    have := hgr.kids (j := 0) Nat.one_pos
    rw [h₂, Nat.add_zero] at this
    rw [this]; rfl
  -- what is shown: the frame but its internal places, and what existed before the entry
  have hshA : ∀ i, 1 + F.schema.slots ≤ i → i < F.parts.length → (shown σ.st.S (fun b => ∃ x, (F.reserve p).Has x ∧ b = a + (x - p)) (F.reserve p).Has).auth (a + i) :=
    fun i h₁ h₂ => ⟨by obtain ⟨y, hy, -⟩ := (hkept i h₂).root; exact lt_of_getElem? hy, fun ⟨x, hx, e⟩ => by
      obtain ⟨j, hj, rfl⟩ := Func.has_reserve.1 hx; omega⟩
  have hfl' : ∀ j, j < F.frame.length → p + j < σ.st.S.P.length := fun j hj => by
    have hgr : ∀ (l : List UnitShape) (b : Nat), (∀ k s, l[k]? = some s → b + ((l.take k).map List.length).sum + s.length ≤ σ.st.S.P.length) → b ≤ σ.st.S.P.length →
        b + (l.map List.length).sum ≤ σ.st.S.P.length := by
      intro l
      induction l with
      | nil => exact fun b _ h => by simpa using h
      | cons s l ih =>
        intro b h hb
        have h₀ := h 0 s rfl
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at h₀
        have := ih (b + s.length) (fun k s' hs' => by
          have := h (k + 1) s' hs'
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this; omega) h₀
        simp only [List.map_cons, List.sum_cons]; omega
    have := hgr F.parts p (fun k s hs => ((hg k s hs).extends hi.grown).fits) (Nat.le_of_lt (hplace p (.inl rfl)).1.lt)
    unfold Func.frame at hj; rw [joined_length] at hj; omega
  have hshP : ∀ j, 1 + F.schema.slots ≤ j → j < F.frame.length → (shown σ.st.S (fun b => ∃ x, (F.reserve p).Has x ∧ b = a + (x - p)) (F.reserve p).Has).place (p + j) :=
    fun j h₁ h₂ => ⟨hfl' j h₂, fun hx => by obtain ⟨i, hi', e⟩ := Func.has_reserve.1 hx; omega⟩
  have hold : (upTo a p).Le (shown σ.st.S (fun b => ∃ x, (F.reserve p).Has x ∧ b = a + (x - p)) (F.reserve p).Has) := by
    obtain ⟨h₀, -⟩ := hplace p (.inl rfl)
    refine ⟨fun b hb => ⟨?_, fun ⟨x, hx, e⟩ => ?_⟩, fun x hx => ⟨Nat.lt_trans hx h₀.lt, fun h => ?_⟩⟩
    · obtain ⟨y, hy, -⟩ := h₀.root
      have := lt_of_getElem? hy; have hb : b < a := hb; omega
    · have hb : b < a := hb; omega
    · obtain ⟨i, -, rfl⟩ := Func.has_reserve.1 h; have hx : p + i < p := hx; omega
  have hbody : (Plan.block F.schema.ret none (F.body.rebase a p)).Inside (shown σ.st.S (fun b => ∃ x, (F.reserve p).Has x ∧ b = a + (x - p)) (F.reserve p).Has)
      ⟨[], fun _ => none, (·.Uses (F.reserve p)), fun _ => False⟩ := by
    refine ⟨fun _ h => (nomatch h), Plan.Inside.rebase (R₀ := ⟨fun i => 1 + F.schema.slots ≤ i ∧ i < F.parts.length, fun j => 1 + F.schema.slots ≤ j ∧ j < F.frame.length⟩)
      (O₀ := ⟨[], fun _ => none, (·.Uses (F.reserve 0)), fun _ => False⟩) (O := ⟨[], fun _ => none, (·.Uses (F.reserve p)), fun _ => False⟩)
      (fun i h => hshA i h.1 h.2) (fun j h => hshP j h.1 h.2) ⟨rfl, fun u hu => ?_, fun _ h => False.elim h⟩ ht⟩
    obtain ⟨⟨a₁, h₁⟩, ⟨a₂, o, ho, h₂⟩, h₃⟩ := hu
    refine ⟨⟨a + a₁, by rw [h₁]; rfl⟩, ⟨a + a₂, p + o, ?_, by rw [h₂]; rfl⟩, h₃⟩
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 ho
    exact List.mem_map.2 ⟨i, hi', by omega⟩
  have henv : EnvIn (shown σ.st.S (fun b => ∃ x, (F.reserve p).Has x ∧ b = a + (x - p)) (F.reserve p).Has) .none (F.env a p t) :=
    Func.env_in (fun k h₁ h₂ => ⟨hshA k h₁ h₂, hshP _ (Nat.le_trans h₁ (Func.place_ge hF k (Nat.le_of_lt h₂))) (Func.place_lt hF h₂)⟩) (hin.mono hold)
  obtain ⟨B, hB⟩ := hi.frame
  refine ⟨hi.live, hi.kernel, hap, ⟨fun q' hq' => ?_, fun d hd q' hq' => ?_⟩, hplace, ?_, q, [.seq (.block F.schema.ret none (F.body.rebase a p))], _, hq, hu, hk, .here rfl, ?_, ?_, B, hB⟩
  · cases Option.some.inj (hq.symm.trans hq')
    refine ⟨hu.begun, fun _ => ⟨[.seq (.block F.schema.ret none (F.body.rebase a p))], .frame I :: k, hk, rfl, ?_, ?_, ?_, hbody, trivial⟩⟩
    · rw [hen.1]; exact ⟨fun x _ v hv => henv.1 x List.not_mem_nil v hv, nofun⟩
    · rw [hen.2]; nofun
    · rw [hcur]; trivial
  · have hle : (shown σ.st.S (withheld (done ++ []) (F.lodging a p)) fun x => x ∈ (F.lodging a p).map (·.2)).Le
        (shown σ.st.S (fun b => ∃ x, (F.reserve p).Has x ∧ b = a + (x - p)) (F.reserve p).Has) := by
      refine ⟨fun b hb => ⟨hb.1, fun ⟨x, hx, e⟩ => hb.2 (.inr ?_)⟩, fun x hx => ⟨hx.1, fun h => hx.2 ?_⟩⟩
      · obtain ⟨i, hi', rfl⟩ := Func.has_reserve.1 hx
        exact List.mem_map.2 ⟨(a + i, p + F.place i), List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, by simp only [e]; omega⟩
      · obtain ⟨i, hi', rfl⟩ := Func.has_reserve.1 h
        exact List.mem_map.2 ⟨(a + i, p + F.place i), List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, by simp only [(Func.internal_part hi').2]⟩
    exact (hi.others d hd q' hq').imp_right fun h hu => (h hu).mono hle
  · have := hi.done (.fill a p [F.schema.cell]) (by rw [hdone]; exact .head _)
    obtain ⟨h₀, h₁⟩ := hplace p (.inl rfl)
    exact this.2.2.1 p (mem_footprint.2 ⟨h₀.lt, h₁, h₀.lt, .inl rfl⟩)
  · unfold Ctl.Room; simp only [hcur]
    refine ⟨by simp [dueK, liveK, total, Plan.peak, Plan.bounds], ?_, trivial⟩
    show dueK [] + ((F.body.rebase a p).bounds).1 ≤ F.body.bounds.1
    rw [Plan.rebase_bounds]; simp [dueK, liveK, total]
  · have hd : ({ q with kont := [.seq (.block F.schema.ret none (F.body.rebase a p))] } : Ctl Θ Empty).dues = [] := by
      unfold Ctl.dues Ctl.live; simp only [hcur]; rfl
    rw [hd]
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨t, h, _⟩ => (nomatch h)⟩, nofun, .nil, nofun⟩
    exfalso
    obtain ⟨hux, pl, o, hpl, ho, how⟩ := supplied_iff.1 hx
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 ho
    have hi' := List.mem_range.1 hi'
    have hpar := hi.idle (a + (1 + i), p + F.place (1 + i)) (List.mem_map.2 ⟨1 + i, List.mem_range.2 (by omega), rfl⟩) (by
      rw [List.append_nil]; exact hfl (1 + i) (by omega) (by omega))
    rw [(Func.internal_part (F := F) (i := 1 + i) (by omega)).2] at hpar
    have hlt := (hplace (p + 1 + i) (.inr ho)).1.lt
    exact hpar.owns x hux pl (p + 1 + i) hpl how ⟨hlt, .inl (by omega)⟩

/-- The authorities of a prologue (B4.5.1–3): the root authority of the provider, those of the direct sources, and those of the locals of the parameters. -/
theorem steps_auths {a p : Nat} {t : Entering} : ∀ b ∈ (F.steps a p t).flatMap Inst.auths,
    b = a ∨ (∃ v ∈ t.args, ∃ src, v.2 = .desig b src) ∨ ∃ i, 1 + F.schema.slots ≤ i ∧ b = a + i := by
  intro b hb
  obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
  rcases List.mem_cons.1 hi with rfl | hi
  · exact .inl (List.mem_singleton.1 hb)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
    have hh : 1 + F.schema.slots ≤ F.home v.1 := by unfold Func.home; omega
    unfold Func.inst at hb
    split at hb
    · rename_i src _ hd
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr (.inl ⟨v, hv, _, hd⟩)
      · exact .inr (.inr ⟨_, hh, List.mem_singleton.1 hb⟩)
    · exact .inr (.inr ⟨_, hh, List.mem_singleton.1 hb⟩)
    · cases hb

/-- **The provider of a callee, from the O6 of an elaborated site** (B4.4.2, B4.5.1–3; B4-O08, B4-O09): on every execution that goes on from this entry, whatever the contexts
that act, either the prologue is not over, or it has left the provider installed (`supplier_start`), which then lasts as long as the body (`supplier_run`). -/
theorem site_supplies {g : Sig} {s : Site Θ Empty} {K : List (Kont Θ Empty)} {B : List Nat} {N M : Nat} {au : List (Nat × Nat)} {v : Env}
    {q : Ctl Θ Empty} {t : Entering} {a : Act Θ Empty} {σ' : Config (Ctl Θ Empty)} (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hs : s.Formed g)
    (hi : SiteInv g s c K f B N M (s.stages g) [] au v σ) (hq : σ.Q c = some q) (hcur : q.cur = .run (.call (s.call g)))
    (hent : P.entering q.env (s.call g) = some (F, t)) (hsig : F.sig = g) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hac : a.ctx = c)
    (hop : OperandsReady Θ σ.st.S F.sig t) (hrep : Represented σ'.st σ.st.S.A.length σ.st.S.P.length F t) (ht : F.Tidy) (hap : UnitsApart σ) :
    ∃ I : Invocation, I.frame = σ.st.S.nF ∧ ∀ {s : RunState (Ctl Θ Empty)} {h₀ : List (Config (Ctl Θ Empty) × Act Θ Empty)},
      Run (Step P (Ext.empty Θ) m) (.running σ') h₀ s →
      ((∀ x ∈ h₀, ∃ done l, PrologueInv c σ.st.S.nF (afterPrologue F σ.st.S.A.length σ.st.S.P.length I q.kont) σ'.st (F.env σ.st.S.A.length σ.st.S.P.length t)
          (F.lodging σ.st.S.A.length σ.st.S.P.length) done l x.1) ∧
        ∀ σ₁, s = .running σ₁ ∨ s = .stopped σ₁ → ∃ done l, PrologueInv c σ.st.S.nF (afterPrologue F σ.st.S.A.length σ.st.S.P.length I q.kont) σ'.st
          (F.env σ.st.S.A.length σ.st.S.P.length t) (F.lodging σ.st.S.A.length σ.st.S.P.length) done l σ₁) ∨
      ∃ h₁ h₂ σ₁, h₀ = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ') h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ s ∧
        (∀ x ∈ h₁, ∃ done l, PrologueInv c σ.st.S.nF (afterPrologue F σ.st.S.A.length σ.st.S.P.length I q.kont) σ'.st (F.env σ.st.S.A.length σ.st.S.P.length t)
          (F.lodging σ.st.S.A.length σ.st.S.P.length) done l x.1) ∧
        Supplier (F.reserve σ.st.S.P.length) (fun x => σ.st.S.A.length + (x - σ.st.S.P.length)) F.body.peak c σ.st.S.nF (.frame I :: q.kont) σ₁ := by
  obtain ⟨I, hI, hpro⟩ := site_installs hdd hs hi hq hcur hent hsig h hac hop hrep
  refine ⟨I, hI, fun {s h₀} hr => ?_⟩
  subst hsig
  obtain ⟨hres, hbd, hfit⟩ := entering_some.1 hent
  have hF := (resolve_some (select_some.1 hres).2.1).2.2.1
  obtain ⟨g₁, g₂, g₃, -, -, -⟩ := site_given hs hi hq hcur hbd hfit
  have hin : t.Inside (upTo σ.st.S.A.length σ.st.S.P.length) := by
    have given : ∀ {md a p}, Given σ.st.S f N md a p → a < σ.st.S.A.length ∧ p < σ.st.S.P.length := fun h => by
      obtain ⟨ls, ⟨y, hy, -⟩, -⟩ := h.held
      exact ⟨lt_of_getElem? hy, h.place⟩
    refine ⟨fun v hv => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · have h' := hfit.2.1 v hv
      cases hp : F.sig.params[v.1]? with
      | none => rw [hp] at h'; exact h'.elim
      | some q' =>
        rw [hp] at h'
        cases hy : q'.mode.yields with
        | none =>
          have hm : q'.mode = .copy := by cases hm : q'.mode <;> rw [hm] at hy <;> first | rfl | cases hy
          have h' : v.2.data?.isSome := by have h'' := h'; simp only [OptP, hm, ite_true] at h''; exact h''
          cases hv' : v.2 with
          | data => trivial
          | desig => rw [hv'] at h'; cases h'
          | desigs => rw [hv'] at h'; cases h'
        | some md =>
          obtain ⟨a, p, e, hgv⟩ := g₁ v hv q' hp md hy
          rw [e]; exact given hgv
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
      have hk' : k < F.sig.implicit.length := hfit.2.2.1 ▸ hk
      exact given (g₂ (t.implicit[k], F.sig.implicit[k]) (List.mem_iff_getElem.2 ⟨k, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hk, hk'⟩, by simp⟩))
    · exact given (g₃ u hu)
  have hap' := unitsApart_step h hap
  have hpre : ∃ ps, EnterPreC σ.st.S a.ctx ps (F.frame.at σ.st.S.P.length) ∧ σ'.st.S = enterEffC σ.st.S a.ctx ps (F.frame.at σ.st.S.P.length) := by
    subst hac
    obtain ⟨q₀, hq₀, hu, -⟩ := hi.pos
    cases Option.some.inj (hq.symm.trans hq₀)
    have ht : tauStep q = none := by
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur; subst hcur; cases ph <;> rfl
    obtain ⟨d, o, hr, hsucc, -⟩ := step_request h hq hu ht
    have hreq : d = .enter (t.ceded F.sig) F.frame := by
      rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
        ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, hent', hd⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
      any_goals (rw [hcur] at h; cases h)
      rw [hent] at hent'; cases hent'; cases hd; rfl
    subst hreq
    exact ⟨_, (kout_ok hsucc.1 hsucc.2.2.1).1, (kout_ok hsucc.1 hsucc.2.2.1).2.2.2⟩
  obtain ⟨ps, -, hS⟩ := hpre
  rcases prologue_run hP hdd hr rfl hpro with ⟨h₁, h₂⟩ | ⟨h₁, h₂, σ₁, rfl, hr₁, hr₂, h₃, h₄, q₁, hq₁, hu₁, hen, hc₁, hk₁⟩
  · exact .inl ⟨fun x hx => let ⟨_, _, _, h⟩ := h₁ x hx; ⟨_, _, h⟩, fun σ₁ h => let ⟨_, _, _, h⟩ := h₂ σ₁ h; ⟨_, _, h⟩⟩
  · refine .inr ⟨h₁, h₂, σ₁, rfl, hr₁, hr₂, fun x hx => let ⟨_, _, _, h⟩ := h₃ x hx; ⟨_, _, h⟩, ?_⟩
    have hapr : UnitsApart σ₁ := by
      refine (hr₁.invariant (Inv := UnitsApart) (fun σ a σ' hσ h => ?_) (fun σ₁ h => by rcases h with h | h <;> cases h; exact hap')).2 σ₁ (.inl rfl)
      rcases h with h | h
      · exact unitsApart_step h hσ
      · cases h <;> exact hσ
    refine supplier_start hF ht (fl := t.args.map (F.inst σ.st.S.A.length σ.st.S.P.length)) h₄ rfl (fun i hi' h0 hm => ?_) hapr hin (fun k s hs => ?_) hq₁ hu₁ hen hc₁ hk₁
    · have hi' : i < 1 + F.schema.slots := hi'
      rcases steps_auths _ hm with e | ⟨v, hv, src, hd⟩ | ⟨j, hj, e⟩
      · omega
      · have := hin.args v hv
        rw [hd] at this
        have : σ.st.S.A.length + i < σ.st.S.A.length := this.1
        omega
      · omega
    · rw [hS]; exact Func.grafted hF (parents_before hi.kernel.1.1.2) hs

/-- **No automatic O14 of a callee fails** (B2.1.4, B4.5.3; B4-O08, B4-O09), on every execution that goes on from the O6 of an elaborated site, up to the end of its body: with the
capacity contract of the provider of this activation, and the bound of the function within this capacity. The bound is that of the body: neither the depth of the
calls, nor the units of the other activations, are in it. -/
theorem site_never_fails {g : Sig} {s : Site Θ Empty} {K : List (Kont Θ Empty)} {B : List Nat} {N M : Nat} {au : List (Nat × Nat)} {v : Env}
    {q : Ctl Θ Empty} {t : Entering} {a : Act Θ Empty} {σ' : Config (Ctl Θ Empty)} (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hs : s.Formed g)
    (hi : SiteInv g s c K f B N M (s.stages g) [] au v σ) (hq : σ.Q c = some q) (hcur : q.cur = .run (.call (s.call g)))
    (hent : P.entering q.env (s.call g) = some (F, t)) (hsig : F.sig = g) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hac : a.ctx = c)
    (hop : OperandsReady Θ σ.st.S F.sig t) (hrep : Represented σ'.st σ.st.S.A.length σ.st.S.P.length F t) (ht : F.Tidy) (hap : UnitsApart σ)
    {cap : Nat} (hcap : Capacity Θ.ks.toK (F.reserve σ.st.S.P.length) cap) (hbound : F.body.peak ≤ cap) {r : RunState (Ctl Θ Empty)}
    {h₀ : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ') h₀ r) : ∃ h₁ h₂, h₀ = h₁ ++ h₂ ∧
      (∀ x ∈ h₁, ∀ q₁ ow sh, x.1.Q c = some q₁ → request P q₁ = some (.core (.alloc σ.st.S.P.length ow sh)) → ¬ Fails c (.alloc σ.st.S.P.length ow sh : Demand Θ) x.1.st) ∧
      (h₂ ≠ [] → ∃ σ₁ q₁, Run (Step P (Ext.empty Θ) m) (.running σ') h₁ (.running σ₁) ∧ σ₁.Q c = some q₁ ∧ q₁.cur = .run .skip ∧ q₁.kont.length = q.kont.length + 1) := by
  obtain ⟨I, -, hall⟩ := site_supplies hP hdd hs hi hq hcur hent hsig h hac hop hrep ht hap
  have pro : ∀ {done l σ₁}, PrologueInv c σ.st.S.nF (afterPrologue F σ.st.S.A.length σ.st.S.P.length I q.kont) σ'.st (F.env σ.st.S.A.length σ.st.S.P.length t)
      (F.lodging σ.st.S.A.length σ.st.S.P.length) done l σ₁ → ∀ q₁ ow sh, σ₁.Q c = some q₁ → request P q₁ = some (.core (.alloc σ.st.S.P.length ow sh)) →
      ¬ Fails c (.alloc σ.st.S.P.length ow sh : Demand Θ) σ₁.st := fun hi q₁ ow sh hq₁ hr₁ => by
    obtain ⟨_, _, d, _, e, -, h⟩ := prologue_asks hi ⟨_, _, rfl⟩ hq₁ hr₁
    cases e; exact h
  rcases hall hr with ⟨h₁, -⟩ | ⟨h₁, h₂, σ₁, rfl, hr₁, hr₂, hbef, hsup⟩
  · exact ⟨h₀, [], (List.append_nil _).symm, fun x hx => let ⟨_, _, h⟩ := h₁ x hx; pro h, fun h => absurd rfl h⟩
  · have before : ∀ x ∈ h₁, ∀ q₁ ow sh, x.1.Q c = some q₁ → request P q₁ = some (.core (.alloc σ.st.S.P.length ow sh)) →
        ¬ Fails c (.alloc σ.st.S.P.length ow sh : Demand Θ) x.1.st := fun x hx => let ⟨_, _, h⟩ := hbef x hx; pro h
    have during : ∀ {σ₂}, Supplier (F.reserve σ.st.S.P.length) (fun x => σ.st.S.A.length + (x - σ.st.S.P.length)) F.body.peak c σ.st.S.nF (.frame I :: q.kont) σ₂ →
        ∀ q₁ ow sh, σ₂.Q c = some q₁ → request P q₁ = some (.core (.alloc σ.st.S.P.length ow sh)) → ¬ Fails c (.alloc σ.st.S.P.length ow sh : Demand Θ) σ₂.st :=
      fun hi q₁ ow sh hq₁ hr₁ => (supplier_alloc hi hcap hbound hq₁ hr₁).2.2.2
    rcases supplier_run hP hdd (.inr ⟨I, _, rfl⟩) hr₂ rfl hsup with ⟨h₃, -⟩ | ⟨h₃, h₄, σ₂, rfl, hr₃, hr₄, h₅, -, q₂, hq₂, hk₂, hc₂⟩
    · exact ⟨h₁ ++ h₂, [], (List.append_nil _).symm, fun x hx => (List.mem_append.1 hx).elim (before x) fun h => during (h₃ x h), fun h => absurd rfl h⟩
    · exact ⟨h₁ ++ h₃, h₄, (List.append_assoc ..).symm, fun x hx => (List.mem_append.1 hx).elim (before x) fun h => during (h₅ x h),
        fun _ => ⟨σ₂, q₂, hr₁.append hr₃, hq₂, hc₂, by rw [hk₂]; rfl⟩⟩

end

end Ern.ControlFlow
