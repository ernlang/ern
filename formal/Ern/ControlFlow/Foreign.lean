import Ern.ControlFlow.Lineage
import Ern.ControlFlow.Isolation
import Ern.ControlFlow.Governed
import Ern.ControlFlow.Boot

/-!
# What a step of another context leaves to a context (B7.2.2; S2 C43, C45)

A step of the context `a`, for a context `c` other than `a`. The kernel, the encapsulation and the contents are apart:

* `foreign_stack`: the frames of `c` are the same;
* `foreign_auth`: an active authority that a frame of `c` holds keeps its holder, its mode and its footprint; its origin is the same, or the first one of its chain that survives. It ends only by an O13 of `a`, whose exercised right descends from it and which frees a leaf that it covers;
* `foreign_rank`: the capability of `c` on a leaf does not decrease (S2 C45, L1), under the exact premises of the inherited result. This says nothing of the authority that gives it;
* `foreign_leaf`: an ordinary leaf on which `c` has a capability stays usable, with its initialization and its content;
* `foreign_anchors`, `foreign_depends`: the anchors of a place that has such a leaf are the same, up to the substitutions of an O7; those of all its parts, if each part has such a leaf.

Nothing is said of the identities that `c` has yielded, nor of an `Atomic` or `Synchronized` leaf, nor of the anchors that others attach to an authority of `c`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {a c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- The frames of another context (S2 C2, C3): a step changes the stack of its own context only. -/
theorem foreign_stack (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) (hc : st.S.stk c ≠ []) : st'.S.stk c = st.S.stk c := by
  have h := succ_stk hk hs
  have hlt : c < st.S.C.length := Nat.lt_of_not_le fun h => hc (by unfold SC.stk; rw [List.getElem?_eq_none h])
  cases d <;> first
    | exact (h.2 c).trans (ite_eq_right hac)
    | exact h c (Nat.ne_of_lt hlt)
    | exact h c hac
    | exact h c

/-! ## The authorities (S1 §60–§75) -/

/-- A root authority that a frame holds covers no leaf of an owned storage (S1 §40, §49.7), so no O13 frees one of its leaves. -/
theorem root_not_freed {S : SC} (hk : KInvCA S) {p x l f : Nat} {y : Authority} (hp : OwnedRoot S.flat p) (hy : S.A[x]? = some y) (yo : y.origin = none) (yh : y.holder = .frame f) (hl : l ∈ y.footprint) : ¬ FreedPlace S.P p l := by
  intro hf
  have hw : WF3 S.flat := hk.1.1.2
  have hll : l < S.flat.P.length := (hw.footprints x y hy l hl).1
  obtain ⟨r, hr, hlr⟩ := exists_rootPlace hw (l + 1) l (Nat.lt_succ_self l) hll
  obtain ⟨pr, hpr, hh⟩ := hk.2.1 x y l r hy yo hl hr hlr
  have key : ∃ o, pr.owner = .place o := by
    rcases hf with h | h
    · have hproot := EndFree.rootPlace_of_ownedRoot hp
      cases rootOf_unique hproot hr h hlr
      unfold OwnedRoot at hp
      rw [hpr] at hp
      have := hp.2
      cases ho : pr.owner with
      | frame => rw [ho] at this; cases this
      | place o => exact ⟨o, rfl⟩
    · obtain ⟨pl, pr', h₁, h₂, h₃⟩ := hw.ownerOf hlr
      cases hpr.symm.trans h₂
      cases h with
      | direct hq ho => cases h₁.symm.trans hq; exact ⟨_, h₃.symm.trans ho⟩
      | step hq ho => cases h₁.symm.trans hq; exact ⟨_, h₃.symm.trans ho⟩
  obtain ⟨o, ho⟩ := key
  rw [yh, ho] at hh; cases hh

/-- What a step of another context does of the holder of such an authority (S1 §60–§75; S2 C4–C7, C16, C17). -/
theorem foreign_held (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {x f : Nat} {y : Authority} (hy : st.S.A[x]? = some y) (ya : y.active = true) (yh : y.holder = .frame f) (hf : f ∈ st.S.stk c) :
    (∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder) ∨
      ¬ st'.S.flat.Active x ∧ ∃ p b g, d = .free p b ∧ (∃ l ∈ y.footprint, FreedPlace st.S.P p l) ∧ Grounds (st.S.view a) .modify p g ∧ x ∈ st.S.flat.ancs g := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hlt := lt_of_getElem? hy
  have hw : WF3 st.S.flat := hk.1.1.2
  have hnd := hk.1.1.1.nodup
  have hfl : f ∈ st.S.frames := SC.mem_frames.2 ⟨c, hf⟩
  have hlc : st.S.stk c ≠ [] := fun e => by rw [e] at hf; cases hf
  have top : ∀ {g}, g ∈ st.S.stk a → g ≠ f := fun hg e => hac (ReparentAux.stk_unique hnd (e ▸ hf) hg)
  have hta : (st.S.view a).top ≠ f := by
    by_cases hl : st.S.stk a = []
    · intro e
      have : ¬ st.S.Live a := fun h => hk.1.1.1.nonempty a h hl
      rw [SC.view_top_dead this] at e
      rw [← e] at hfl; exact SC.noFrame_not_mem hfl
    · exact top (view_top_mem hl)
  have quiet : st'.S.A = st.S.A → ∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder := fun e => ⟨y, by rw [e]; exact hy, ya, rfl⟩
  have grown : ∀ {l}, st'.S.A = st.S.A ++ l → ∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder := fun e => ⟨y, by rw [e]; exact (List.getElem?_append_left hlt).trans hy, ya, rfl⟩
  have released : ∀ {b}, HolderRight (st.S.view a) ((st.S.A[b]?).elim (.frame f) (·.holder)) → st'.S.A = (releaseEff (st.S.view a) b).A → ∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder := fun {b} hr e => by
    have hb : b ≠ x := fun e => by subst e; rw [hy] at hr; exact hta (by have : HolderRight (st.S.view a) y.holder := hr; rw [yh] at this; exact this.symm)
    refine ⟨y, ?_, ya, rfl⟩
    rw [e]; unfold releaseEff; split
    · exact (List.getElem?_set_ne hb).trans hy
    · exact hy
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S a ps ls₀ → st'.S = enterEffC st.S a ps ls₀ → ∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder := by
    intro ps ls₀ hpre e
    have he := enterEffC_effect hpre
    rw [← e] at he
    refine ⟨y, ?_, ya, rfl⟩
    rw [he.others x hlt fun hm => ?_]
    · exact hy
    · have := hpre.params x hm
      rw [show (st.S.view a).A[x]? = some y from hy] at this
      exact hta (by have := this.2.1; rw [yh] at this; injection this with this; exact this.symm)
  have left : ∀ {S' : SC} {p : Nat}, st.S.stk a ≠ [] → ReparentAux.Pop st.S S' a ((st.S.stk a).headD 0) p → st'.S = S' → st'.S.A = (exitEff (st.S.view a)).A → ∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.holder = y.holder := fun hl hp e hA => by
    have hm : f ∈ st'.S.frames := SC.mem_frames.2 ⟨c, by rw [foreign_stack hk hs hac hlc]; exact hf⟩
    have hsv := leave_survives hk hl hp hy ya yh (e ▸ hm)
    refine ⟨_, by rw [hA, exit_A_get, show (st.S.view a).A[x]? = some y from hy, Option.map_some], exitG_surv hy hsv, (exitG_same _ _ _ _).2.2⟩
  have cleaned : ∀ (t : S3), st.S.Live a → t.F = (st.S.view a).F → (if HolderLive t y.holder then y else { y with active := false }) = y := fun t hl hF => by
    refine ite_eq_left ?_
    rw [yh]; show f ∈ t.F; rw [hF]; exact (SC.mem_view_F hl).2 hfl
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact .inl (quiet (by rw [hS]; rfl))
  | cas a' p sc fl q e n =>
    refine .inl (quiet ?_)
    rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)
  | derive | split | bootDerive | alloc => exact .inl (grown (by rw [hS]; rfl))
  | release b =>
    refine .inl (released (b := b) ?_ (by rw [hS]; rfl))
    · have := hpre.holderRight
      cases hb : st.S.A[b]? with
      | none => rw [show (st.S.view a).A[b]? = none from hb] at this; exact this.elim
      | some z => rw [show (st.S.view a).A[b]? = some z from hb] at this; exact this
  | install b b' p =>
    have hd := hpre.derivedHeld
    have hb : b ≠ x := fun e => by
      subst e
      rw [show (st.S.view a).A[b]? = some y from hy] at hd
      exact hta (by have := hd.2.2; rw [yh] at this; injection this with this; exact this.symm)
    refine .inl ⟨y, ?_, ya, rfl⟩
    rw [hS]; show (storeEff (st.S.view a) b p).A[x]? = _
    unfold storeEff; split
    · exact (List.getElem?_set_ne hb).trans hy
    · exact hy
  | transfer b src b' dst =>
    refine .inl ⟨y, ?_, ya, rfl⟩
    rw [hS]; show (st.S.A.map _)[x]? = _
    rw [List.getElem?_map, hy, Option.map_some, ite_eq_right (by rw [yh]; exact id)]
  | endV p =>
    have hl : st.S.Live a := SC.live_of_hasRight hpre.right
    refine .inl ⟨y, ?_, ya, rfl⟩
    rw [hS]; show ((st.S.A.map _).map _)[x]? = _
    rw [List.getElem?_map, List.getElem?_map, hy]
    simp only [Option.map_some, Option.some.injEq]
    rw [ite_eq_right (show ¬ heldIn (st.S.view a).P p y.holder by rw [yh]; exact id)]
    exact cleaned (endUseS (st.S.view a) p) hl rfl
  | free p b =>
    have hl : st.S.Live a := SC.live_of_hasRight hpre.right
    by_cases hc : ∃ l ∈ y.footprint, FreedPlace st.S.P p l
    · refine .inr ⟨?_, p, b, ?_⟩
      · rintro ⟨z, hz, za⟩
        have hz : st'.S.A[x]? = some z := hz
        rw [hS] at hz
        have hz : ((st.S.A.map _).map _)[x]? = some z := hz
        rw [List.getElem?_map, List.getElem?_map, hy] at hz
        simp only [Option.map_some, Option.some.injEq] at hz
        rw [ite_eq_left (show (∃ l ∈ y.footprint, FreedPlace (st.S.view a).P p l) ∨ heldIn (st.S.view a).P p y.holder from .inl hc)] at hz
        subst hz
        split at za <;> cases za
      · obtain ⟨g, hg, hgr, hall⟩ := hpre.access
        refine ⟨g, rfl, hc, hgr, ?_⟩
        rcases hall x (List.mem_range.2 hlt) with h | h
        · rcases h with h | h
          · exfalso
            subst h
            obtain ⟨-, hx, -⟩ := hgr
            cases hx with
            | base hy' _ _ hh => cases hy.symm.trans hy'; rw [yh] at hh; injection hh with hh; exact hta hh.symm
            | held hy' _ _ hh => cases hy.symm.trans hy'; rw [yh] at hh; cases hh
          · exact h
        · exfalso
          unfold FreeAccessOK at h
          rw [show (st.S.view a).A[x]? = some y from hy] at h
          by_cases yo : y.origin = none
          · obtain ⟨l, h₁, h₂⟩ := hc
            exact root_not_freed hk hpre.ownedRoot hy yo yh h₁ h₂
          · obtain ⟨l, h₁, h₂⟩ := hc
            have freed : FreedLeaf (st.S.view a) p l := by
              obtain ⟨hll, hlf⟩ := hw.footprints x y hy l h₁
              rcases h₂ with h₂ | h₂
              · exact .inl (mem_footprint.2 ⟨hll, hlf, h₂⟩)
              · have hu : st.S.flat.Usable l := Decidable.byContradiction fun hu => hk.1.2.1.2.2 x y hy ya l hu l (mem_footprint.2 ⟨hll, hlf, hll, .inl rfl⟩) h₁
                refine .inr ⟨hlf, (usable_mem_congr (t := st.S.flat) (F' := (st.S.view a).F) fun _ => SC.mem_view_F hl).2 hu, fun hu' => ?_⟩
                have := usable_dead hu'
                rw [show (freeS (st.S.view a) p).dead l = (st.S.dead l || decide (FreedPlace st.S.P p l)) from rfl] at this
                rw [decide_eq_true (show FreedPlace st.S.P p l from .inr h₂), Bool.or_true] at this; cases this
            rcases h ya yo ⟨l, h₁, freed⟩ with h | h
            · rw [yh] at h; exact h
            · rw [yh] at h; exact h ((SC.mem_view_F hl).2 hfl)
    · refine .inl ⟨y, ?_, ya, rfl⟩
      rw [hS]; show ((st.S.A.map _).map _)[x]? = _
      rw [List.getElem?_map, List.getElem?_map, hy]
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (show ¬ ((∃ l ∈ y.footprint, FreedPlace (st.S.view a).P p l) ∨ heldIn (st.S.view a).P p y.holder) from fun h => h.elim hc fun h => by rw [yh] at h; exact h)]
      exact cleaned (freeS (st.S.view a) p) hl rfl
  | bootEnter ps ls₀ => exact .inl (entered hpre hS)
  | enter ps s => exact .inl (entered hpre hS)
  | launch ps s vs =>
    obtain ⟨z, hz, k, hr⟩ := launch_auth_old (c := a) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
    have hr := (hr.resolve_left fun h => by
      have := LaunchPre.params hpre x h.1
      rw [hy] at this
      exact hta (by have := this.2.1; rw [yh] at this; injection this with this; exact this.symm)).2
    rw [yh] at hr
    exact .inl ⟨z, by rw [hS]; exact hz, k.active.trans ya, hr.frame.trans yh.symm⟩
  | mutex op =>
    cases op with
    | create | recover => exact .inl (quiet (by rw [hS]; rfl))
    | acquire m s =>
      refine .inl ?_
      simp only [effS] at hS
      split at hS
      · exact grown (by rw [hS]; rfl)
      · exact quiet (by rw [hS])
    | unlock m g =>
      refine .inl (released (b := g.1) ?_ (by rw [hS]; rfl))
      simp only [KPre] at hpre
      cases hi : lockAt Θ.L st.S st.L.reg m.2 with
      | none => rw [hi] at hpre; exact hpre.elim
      | some i =>
        rw [hi] at hpre
        obtain ⟨⟨e, g', he, -, hg', hrel, -⟩, hg⟩ := hpre
        rw [he] at hg
        cases Option.some.inj (hg'.symm.trans hg)
        have := hrel.holderRight
        cases hb : st.S.A[g.1]? with
        | none => rw [show (st.S.view a).A[g.1]? = none from hb] at this; exact this.elim
        | some z => rw [show (st.S.view a).A[g.1]? = some z from hb] at this; exact this
  | finish =>
    have hpar : st.S.ctxParent a ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
    exact .inl (left (fun e => by have := hpre.initialOnly; rw [e] at this; cases this) (termEffC_pop hk.1.1.1.nodup hpre.initialOnly hpar) hS (by rw [hS]; rfl))
  | bootExit | exit => exact .inl (left (fun e => hpre.hasCaller (by rw [e]; rfl)) (exitEffC_pop hk.1.1.1.nodup hpre.hasCaller) hS (by rw [hS]; rfl))

/-- **An active authority that a frame of `c` holds, after a step of another context** (B7.2.2; S1 §62–§75): it has the same holder, the same mode and the same footprint, and its origin is the first authority of its previous chain that is still active; or an O13 of the acting context has ended it, which exercises `Modify` over the freed unit through a
strict descendant of it, and it covered a leaf of this unit. No other family of steps ends it, whatever its footprint is, empty included. -/
theorem foreign_auth (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : c ≠ a) {x f : Nat} {y : Authority} (hy : st.S.A[x]? = some y) (ya : y.active = true) (yh : y.holder = .frame f) (hf : f ∈ st.S.stk c) :
    (∃ z, st'.S.A[x]? = some z ∧ z.active = true ∧ z.mode = y.mode ∧ z.footprint = y.footprint ∧ z.holder = y.holder ∧ z.origin = (st.S.flat.ancs x).find? fun x => decide (st'.S.flat.Active x)) ∨
      ¬ st'.S.flat.Active x ∧ ∃ p b g, d = .free p b ∧ (∃ l ∈ y.footprint, FreedPlace st.S.P p l) ∧ Grounds (st.S.view a) .modify p g ∧ x ∈ st.S.flat.ancs g :=
  (foreign_held hk hs hac hy ya yh hf).imp_left fun ⟨z, hz, za, zh⟩ =>
    have h := succ_auth hs hy hz za
    ⟨z, hz, za, h.mode, h.footprint, zh, succ_origin hk hk' hs hy hz za⟩

/-- An authority that covers no leaf goes through every step of another context (S1 §70.3): an O13 ends an authority of a frame only by a leaf. -/
theorem foreign_empty (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {x f : Nat} {y : Authority} (hy : st.S.A[x]? = some y) (ya : y.active = true) (yh : y.holder = .frame f) (hf : f ∈ st.S.stk c) (he : y.footprint = []) : st'.S.flat.Active x := by
  rcases foreign_held hk hs hac hy ya yh hf with ⟨z, hz, za, -⟩ | ⟨-, _, _, _, -, ⟨l, hl, -⟩, -⟩
  · exact ⟨z, hz, za⟩
  · rw [he] at hl; cases hl

/-! ## The capability (S2 C43, C45) -/

/-- **The capability of `c` on a leaf does not decrease at a step of another context** (B7.2.2, `cap_stable`; S2 C45, L1), under the premises of the inherited result: the static contracts, an encapsulated history from the initial state with empty registries, and an encapsulated step. It is the greatest mode of C43: the authority that gives it can be another one. -/
theorem foreign_rank {statics : Statics} {l : Nat} {lbls : List Label} {s s' : SC × SyncReg × ArenaReg} {lbl : Label} (hdd : DDSound Θ.ks.toK) (hst : StaticsOK statics)
    (htr : EncapsulatedTrace Θ.pm Θ.ks Θ.L (SC.ofS3 (S3.init statics), [], []) lbls s) (he : EncapStep Θ.pm Θ.ks Θ.L s lbl s') (h : LStep Θ.ks Θ.L lbl s s') (hc : lbl.requester ≠ c) :
    capRank (cap s.1 s.2.1 c l) ≤ capRank (cap s'.1 s'.2.1 c l) := Nat.le_of_not_lt fun hd => hc (local_loss hdd hst htr he h c l hd)

/-- The same along an encapsulated extension in which every requester differs from `c`. -/
theorem foreign_rank_trace {statics : Statics} {l : Nat} (hdd : DDSound Θ.ks.toK) (hst : StaticsOK statics) {lbls : List Label} {s s' : SC × SyncReg × ArenaReg} (h : EncapsulatedTrace Θ.pm Θ.ks Θ.L s lbls s') :
    ∀ {ls : List Label}, EncapsulatedTrace Θ.pm Θ.ks Θ.L (SC.ofS3 (S3.init statics), [], []) ls s → (∀ x ∈ lbls, x.requester ≠ c) → capRank (cap s.1 s.2.1 c l) ≤ capRank (cap s'.1 s'.2.1 c l) := by
  induction h with
  | nil => exact fun _ _ => Nat.le_refl _
  | cons he hs _ ih =>
    exact fun htr hn => Nat.le_trans (foreign_rank hdd hst htr he hs (hn _ (.head _))) (ih (encapTrace_append htr (.cons he hs .nil)) fun x hx => hn x (.tail _ hx))

/-- A context that has a capability on a leaf reaches it by an authority with an effective mode there (S2 C43). -/
theorem cap_reached {S : SC} {reg : SyncReg} {l : Nat} (h : cap S reg c l ≠ none) : ∃ m x, UnrestrictedAttr S c x m ∧ Access.Allows (effective S.flat x l) m := by
  obtain ⟨m, x, -, hx, he⟩ := cap_present h
  exact ⟨m, x, hx.unrestricted, he⟩

/-- A leaf on which a context has a capability is usable (S1 §54). -/
theorem cap_usable {S : SC} (hk : KInvCA S) {reg : SyncReg} {l : Nat} (h : cap S reg c l ≠ none) : S.flat.Usable l := by
  obtain ⟨m, x, -, he⟩ := cap_reached h
  obtain ⟨y, hy, ya, yl, -⟩ := eff_present (allows_present he)
  obtain ⟨hll, hlf⟩ := hk.1.1.2.footprints x y hy l yl
  exact Decidable.byContradiction fun hu => hk.1.2.1.2.2 x y hy ya l hu l (mem_footprint.2 ⟨hll, hlf, hll, .inl rfl⟩) yl

/-! ## The leaves that a request can change (B1.4.2–8) -/

/-- The existing leaves whose content or state the request changes: those that it writes, those of the source and of the destination of an O4, those that it ends by an O12, those of the sources of a creation. The leaves of a storage that dies are apart. -/
def Demand.Alters (S : SC) : Demand Θ → Nat → Prop
  | .write _ p _, l | .store _ p _ _, l | .rmw _ p _ _ _, l | .cas _ p _ _ _ _ _, l | .endV p, l => l ∈ region S p
  | .install _ _ p, l => l = p
  | .transfer _ src _ dst, l => l ∈ region S src ∨ l ∈ region S dst
  | .launch _ s vs, l => ∃ v ∈ boards S vs, l ∈ region (Placing S (s.at S.P.length)) v.1
  | _, _ => False

/-- A right `Modify` of `a` over a place excludes a capability of another context on its leaves (S2 C45, L2). -/
theorem right_excludes {S : SC} (hnd : S.frames.Nodup) (hI : I1 S.flat) (hw : WF3 S.flat) {reg : SyncReg} {q l : Nat} (hac : c ≠ a) (hne : S.stk a ≠ []) (hr : HasRight (S.view a) .modify q) (hl : l ∈ region S q) : cap S reg c l = none := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨g, -, hx, hall⟩ := hr
  obtain ⟨m, x, hxu, he⟩ := cap_reached hc
  exact attr_compat hnd hI hw (Ne.symm hac) (attr_of_exercisable hne hx) rfl x l m (allows_modify (hall l hl)) hxu he

/-- The sources of the transfers of a creation by `a` have no leaf on which another context has a capability (S2 C5, C45): each transfer is judged in the state that the earlier ones have left, where this capability remains. -/
theorem transfers_exclude {k : K} {fin : S3} {reg : SyncReg} {l : Nat} (hac : c ≠ a) : ∀ {vs : List (Nat × Nat)} {S : SC}, ValTransfersPre k fin a S vs → TransferPreserveAux.KBase S → (∀ v ∈ vs, TransferPreserveAux.FrameOwned S.P v.2) → cap S reg c l ≠ none →
    ∀ v ∈ vs, l ∉ region S v.1
  | v :: vs, S, ⟨hp, hrest⟩, hk, hown, hc, w, hw => by
    have hla := SC.live_of_hasRight hp.srcRight
    have hne := hk.1.nonempty a hla
    rcases List.mem_cons.1 hw with rfl | hw
    · exact fun hl => hc (right_excludes hk.1.nodup hk.2.2.1 hk.2.1 hac hne hp.srcRight hl)
    · obtain ⟨g, -, hx, hall⟩ := hp.srcRight
      have hr := transfer_cap_mono_g (reg := reg) (src := v.1) (dst := v.2) (c' := a) hk.1 hk.2.2.1 hk.2.1 hac (attr_of_exercisable hne hx) (fun l hl => hall l hl) l
      have hc' : cap (transferEffC S a v.1 v.2) reg c l ≠ none := fun e => hc (by
        rw [e] at hr
        cases h : cap S reg c l with
        | none => rfl
        | some m => rw [h] at hr; cases m <;> exact absurd hr (by decide))
      have := transfers_exclude hac hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) hc' w hw
      unfold region at this ⊢
      have hlen : (transferEffC S a v.1 v.2).P.length = S.P.length := transfer_len (S.view a) v.1 v.2
      have hpar : parentOf (transferEffC S a v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view a) v.1 v.2
      rwa [footprint_congr hlen hpar] at this

/-- A creation by another context takes no leaf on which `c` has a capability (S2 C5, C45). -/
theorem launch_excludes (hk : KInvCA st.S) {reg : SyncReg} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hpre : KPre a (.launch ps s vs : Demand Θ) st) (hac : c ≠ a) {l : Nat} (hc : cap st.S reg c l ≠ none) :
    ∀ v ∈ boards st.S vs, l ∉ region (Placing st.S (s.at st.S.P.length)) v.1 := by
  intro v hv hl
  have hvs : boards st.S vs ≠ [] := fun e => by rw [e] at hv; cases hv
  obtain ⟨v₀, vs₀, hb⟩ := List.exists_cons_of_ne_nil hvs
  have hp : SpawnValPre Θ.ks.toK st.S a ps (s.at st.S.P.length) (boards st.S vs) := by have h := hpre; simp only [KPre] at h; rw [hb] at h ⊢; exact h
  obtain ⟨hb₁, hb₂⟩ := launch_base hk hp
  have hcl : c < st.S.C.length := Nat.lt_of_not_le fun h => hc (cap_nil (by unfold SC.stk; rw [List.getElem?_eq_none h]))
  have hstk : ∀ f ∈ st.S.stk c, f ∈ (spawnCreate st.S a (s.at st.S.P.length)).stk c := fun f hf => by rw [spawnCreate, PreservationAux.spawn_stk, ite_eq_left hcl]; exact hf
  have hr := enter_cap_mono (reg := reg) (s' := spawnCreate st.S a (s.at st.S.P.length)) (ps := []) (ls := s.at st.S.P.length) hk.1.1.1 hk.1.1.2 hac hp.creatorLive nofun hp.localsOK ⟨rfl, rfl⟩ hstk l
  refine transfers_exclude (reg := reg) hac hp.transfers hb₁ hb₂ (fun e => hc ?_) v hv hl
  rw [e] at hr
  cases h : cap st.S reg c l with
  | none => rfl
  | some m => rw [h] at hr; cases m <;> exact absurd hr (by decide)

/-- **A step of another context does not change the ordinary leaves on which `c` has a capability** (B7.2.2; S2 C35, C38, C45). A `Confined` leaf can be written through an `Observe`: the exclusion of its discipline (`ConfinedOnce`) covers it. An `Atomic` or a `Synchronized` leaf is not in this result. -/
theorem foreign_apart (hk : KInvCA st.S) (hs : Succ a d st o w st') (hcf : ConfinedOnce Θ.ks st) (hac : c ≠ a) {l : Nat} (hc : cap st.S st.L.reg c l ≠ none) (ho : Ordinary Θ l) : ¬ d.Alters st.S l := by
  obtain ⟨hpre, he, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hF := hk.1.1.1
  have hI : I1 st.S.flat := hk.1.2.1.1.1
  have hw : WF3 st.S.flat := hk.1.1.2
  have right : ∀ {q}, HasRight (st.S.view a) .modify q → l ∉ region st.S q := fun hr hl =>
    hc (right_excludes hF.nodup hI hw hac (hF.nonempty a (SC.live_of_hasRight hr)) hr hl)
  cases d <;> first | exact id | skip
  case write b p vs =>
    refine right ⟨b, List.mem_range.2 ?_, hpre.exercisable, fun l hl => ?_⟩
    · cases hpre.exercisable <;> exact lt_of_getElem? ‹_›
    · rw [hpre.effectiveModify l hl]; exact .inr rfl
  case endV p => exact right hpre.right
  case store b p ord vs =>
    intro hl
    have hx : ExerFree st.S st.L.reg a b .observe := (hs.2.1.1 he o hs.1 _ (List.mem_singleton.2 rfl)).2.2
    have h₁ := hpre.o11.effectivePresent l hl
    have h₂ : cap st.S st.L.reg a l ≠ none := allows_present (cap_covers_of hF hx (allows_observe h₁))
    refine hac (hcf l ?_ c a hc h₂)
    cases hd : Θ.ks.SharedDiscipline l with
    | none => exact absurd hd (hpre.discipline.1 l hl)
    | some k => cases k with
      | atomic sz al => exact absurd (by unfold AtomicLeaf; rw [hd]; rfl) ho.1
      | synchronized => exact absurd hd ho.2
      | confined => rfl
  case rmw b p ord f args =>
    intro hl
    obtain ⟨l', sz, al, hr, hd, -⟩ := (hpre 0).discipline
    have hl : l ∈ region st.S p := hl
    rw [hr] at hl
    cases List.mem_singleton.1 hl
    exact ho.1 (by unfold AtomicLeaf; rw [hd]; rfl)
  case cas b p sc fl q e n =>
    intro hl
    have hl : l ∈ region st.S p := hl
    have h := hpre.2
    cases hu : unitOf (region st.S p) with
    | none => rw [hu] at h; exact h
    | some l' =>
      rw [hu] at h
      rw [unitOf_eq hu] at hl
      cases List.mem_singleton.1 hl
      obtain ⟨sz, al, hd⟩ := h.atomic
      exact ho.1 (by unfold AtomicLeaf; rw [hd]; rfl)
  case transfer b src b' dst => exact fun h => h.elim (right hpre.srcRight) (right hpre.dstRight)
  case install x b p =>
    intro e
    have e : l = p := e
    subst e
    exact right hpre.right (mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩)
  case launch ps s vs =>
    exact fun ⟨v, hv, hl⟩ => launch_excludes hk hpre hac hc v hv hl

/-- **An existing leaf that the request does not change, and whose storage it does not end, keeps its initialization and its content** (B1.4.2–8; B3.9.2). -/
theorem unaltered (hk : KInvCA st.S) (hs : Succ a d st o w st') {l : Nat} (hlf : isLeaf st.S.P l) (hl : l < st.S.P.length) (hn : ¬ d.Alters st.S l) (hu' : st'.S.flat.Usable l) : st'.S.I l = st.S.I l ∧ st'.V l = st.V l := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hV := hs.2.2.2.1
  have nassoc : ∀ {ls vs : List Nat}, l ∉ ls → assoc ls vs l = none := fun {ls} => by
    induction ls with
    | nil => exact fun _ => rfl
    | cons x ls ih =>
      intro vs h
      cases vs with
      | nil => rfl
      | cons v vs => show (if l = x then _ else _) = _; rw [ite_eq_right fun e => h (by rw [e]; exact .head _)]; exact ih fun h' => h (.tail _ h')
  have keep : ∀ {ls vs : List Nat}, l ∉ ls → setContents Θ st.V ls vs l = st.V l := fun h => by unfold setContents; rw [nassoc h]; split <;> rfl
  have drop : ∀ {ls : List Nat}, l ∉ ls → dropContents st.S st'.S ls st.V l = st.V l := fun h => ite_eq_right fun h' => h'.elim h fun h' => h'.2.2 hu'
  have written : ∀ {ls : List Nat}, l ∉ ls → (write3Eff (st.S.view a) ls).I l = st.S.I l := fun h => ite_eq_right h
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, (enterEff (st.S.view a) ps ls₀).I l = st.S.I l := fun {_ _} => ite_eq_right (Nat.not_le.2 hl)
  cases d with
  | value | pure | readV | follow | observe | join | depend | pin | unpin | derive | split | bootDerive => exact ⟨by rw [hS]; rfl, by rw [hV]; rfl⟩
  | release b =>
    refine ⟨?_, by rw [hV]; rfl⟩
    rw [hS]; show (releaseEff (st.S.view a) b).I l = _
    unfold releaseEff; split <;> rfl
  | write b p vs => exact ⟨by rw [hS]; exact written hn, by rw [hV]; exact keep hn⟩
  | store b p ord vs => exact ⟨by rw [hS]; exact written hn, by rw [hV]; exact keep hn⟩
  | rmw b p ord f args => exact ⟨by rw [hS]; exact written hn, by rw [hV]; rfl⟩
  | cas b p sc fl q e n =>
    refine ⟨?_, by rw [hV]; rfl⟩
    rw [hS]
    cases o <;> first | rfl | (rename_i b'; cases b' <;> first | rfl | exact written hn)
  | endV p =>
    refine ⟨by rw [hS]; exact ite_eq_right hn, ?_⟩
    rw [hV]
    show dropContents st.S (effS st.S a (.endV p : Demand Θ) o) (region st.S p) st.V l = _
    rw [← hS]; exact drop hn
  | free p b =>
    refine ⟨by rw [hS]; rfl, ?_⟩
    rw [hV]
    show dropContents st.S (effS st.S a (.free p b : Demand Θ) o) [] st.V l = _
    rw [← hS]; exact drop List.not_mem_nil
  | bootExit =>
    refine ⟨by rw [hS]; rfl, ?_⟩
    rw [hV]
    show dropContents st.S (effS st.S a (.bootExit : Demand Θ) o) [] st.V l = _
    rw [← hS]; exact drop List.not_mem_nil
  | exit =>
    refine ⟨by rw [hS]; rfl, ?_⟩
    rw [hV]
    show dropContents st.S (effS st.S a (.exit : Demand Θ) o) [] st.V l = _
    rw [← hS]; exact drop List.not_mem_nil
  | finish =>
    refine ⟨by rw [hS]; rfl, ?_⟩
    rw [hV]
    show dropContents st.S (effS st.S a (.finish : Demand Θ) o) [] st.V l = _
    rw [← hS]; exact drop List.not_mem_nil
  | transfer b src b' dst =>
    have hsrc : l ∉ region st.S src := fun h => hn (.inl h)
    have hdst : l ∉ region st.S dst := fun h => hn (.inr h)
    refine ⟨?_, ?_⟩
    · rw [hS]; show (if l ∈ footprint st.S.P dst then InitSt.init else if l ∈ footprint st.S.P src then .moved else st.S.I l) = _
      exact (ite_eq_right hdst).trans (ite_eq_right hsrc)
    · rw [hV]; show moveContents st.S src dst st.V l = _
      unfold moveContents
      cases e : sourceOf st.S src dst l with
      | none => exact ite_eq_right hsrc
      | some l₀ =>
        exfalso
        obtain ⟨h₁, h₂⟩ := sourceOf_some e
        have hw : WF3 st.S.flat := hk.1.1.2
        exact hdst (mem_footprint.2 ⟨hl, hlf, corr_partOf (s := st.S.flat) hw hpre.dstUsable.lt _ _ _ (Nat.lt_succ_self _) h₂⟩)
  | install x b p =>
    have hne : l ≠ p := hn
    refine ⟨?_, by rw [hV]; exact keep (ls := [p]) (by simpa using hne)⟩
    rw [hS]; show (storeEff (st.S.view a) x p).I l = _
    unfold storeEff; split
    · exact ite_eq_right hne
    · rfl
  | alloc pr ow s => exact ⟨by rw [hS]; exact ite_eq_right (Nat.not_le.2 hl), by rw [hV]; rfl⟩
  | bootEnter ps ls₀ => exact ⟨by rw [hS]; exact entered (ps := ps) (ls₀ := ls₀), by rw [hV]; rfl⟩
  | enter ps s => exact ⟨by rw [hS]; exact entered (ps := ps) (ls₀ := s.at st.S.P.length), by rw [hV]; rfl⟩
  | launch ps s vs =>
    have hfr := launch_fresh hk hpre hl
    have hn' : ∀ v ∈ boards st.S vs, l ∉ region (Placing st.S (s.at st.S.P.length)) v.1 := fun v hv h => hn ⟨v, hv, h⟩
    refine ⟨?_, by rw [hV]; exact carry_same (c := a) (S₀ := Placing st.S (s.at st.S.P.length)) (S := spawnCreate st.S a (s.at st.S.P.length)) rfl rfl fun v hv => ⟨hfr v hv, hn' v hv⟩⟩
    have hP : (Placing st.S (s.at st.S.P.length)).P = (spawnCreate st.S a (s.at st.S.P.length)).P := rfl
    have hold : (spawnCreate st.S a (s.at st.S.P.length)).I l = st.S.I l := entered (ps := []) (ls₀ := s.at st.S.P.length)
    rw [hS]
    show (launchEff st.S a ps (s.at st.S.P.length) (boards st.S vs)).I l = _
    have hb := launch_beyond hpre
    cases hvs : boards st.S vs with
    | nil => exact entered (ps := ps) (ls₀ := s.at st.S.P.length)
    | cons v₀ vs₀ =>
      rw [hvs] at hn' hb
      show (transfersEff a (spawnCreate st.S a (s.at st.S.P.length)) (v₀ :: vs₀)).I l = _
      refine (transfers_init (c := a) (S := spawnCreate st.S a (s.at st.S.P.length)) fun v hv => ⟨hn' v hv, fun h => ?_⟩).trans hold
      have h₁ := (mem_footprint.1 h).2.2
      have : v.2 ≤ l := h₁.2.elim (fun e => Nat.le_of_eq e.symm) fun h => Nat.le_of_lt (chain_lt h)
      have := hb v hv
      omega
  | mutex op =>
    refine ⟨?_, by rw [hV]; rfl⟩
    rw [hS]
    cases op with
    | create | recover => rfl
    | acquire m s => simp only [effS]; split <;> rfl
    | unlock m g => show (releaseEff (st.S.view a) g.1).I l = _; unfold releaseEff; split <;> rfl


/-- **What a step of another context changes on a leaf where `c` has a capability is then initialized** (B7.2.2; S2 C35, C39, C45): it is a shared write; an `Atomic` leaf allows it, and an ordinary one does not (`foreign_apart`). -/
theorem foreign_alters (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {l : Nat} (hc : cap st.S st.L.reg c l ≠ none) (h : d.Alters st.S l) : st'.S.I l = .init := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hF := hk.1.1.1
  have hI : I1 st.S.flat := hk.1.2.1.1.1
  have hw : WF3 st.S.flat := hk.1.1.2
  have right : ∀ {q}, HasRight (st.S.view a) .modify q → l ∉ region st.S q := fun hr hl =>
    hc (right_excludes hF.nodup hI hw hac (hF.nonempty a (SC.live_of_hasRight hr)) hr hl)
  have written : ∀ {ls : List Nat}, l ∈ ls → (writeSharedCEff st.S a ls).I l = .init := fun hl => ite_eq_left hl
  cases d <;> first | exact h.elim | skip
  case write b p vs =>
    refine absurd h (right ⟨b, List.mem_range.2 ?_, hpre.exercisable, fun l hl => ?_⟩)
    · cases hpre.exercisable <;> exact lt_of_getElem? ‹_›
    · rw [hpre.effectiveModify l hl]; exact .inr rfl
  case endV p => exact absurd h (right hpre.right)
  case store b p ord vs => rw [hS]; exact written h
  case rmw b p ord f args => rw [hS]; exact written h
  case cas b p sc fl q e n =>
    have h : l ∈ region st.S p := h
    have hi : st.S.I l = .init := by
      have h' := hpre.2
      cases hu : unitOf (region st.S p) with
      | none => rw [hu] at h'; exact h'.elim
      | some l' =>
        rw [hu] at h'
        rw [unitOf_eq hu] at h
        cases List.mem_singleton.1 h
        exact h'.read.init l (.head _)
    rw [hS]
    cases o with
    | cas v b => cases b with
      | true => exact written h
      | false => exact hi
    | _ => exact hi
  case transfer b src b' dst => exact h.elim (fun h => absurd h (right hpre.srcRight)) fun h => absurd h (right hpre.dstRight)
  case install x b p =>
    have e : l = p := h
    subst e
    exact absurd (mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩) (right hpre.right)
  case launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := h
    exact absurd hl (launch_excludes hk hpre hac hc v hv)

/-- **An initialized leaf where `c` has a capability stays initialized through the steps of the others** (B7.2.2), an `Atomic` one included, as long as its storage lives. -/
theorem foreign_init (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {l : Nat} (hlf : isLeaf st.S.P l) (hl : l < st.S.P.length) (hc : cap st.S st.L.reg c l ≠ none) (hi : st.S.I l = .init) (hu' : st'.S.flat.Usable l) : st'.S.I l = .init := by
  by_cases h : d.Alters st.S l
  · exact foreign_alters hk hs hac hc h
  · rw [(unaltered hk hs hlf hl h hu').1]; exact hi

/-- **An ordinary leaf on which `c` has a capability, after a step of another context** (B7.2.2; S2 C43, C45): it is still usable, with the same initialization and the same content. The rank is that of `foreign_rank`: this result asks that the capability remains, not that its provider does. -/
theorem foreign_leaf (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hcf : ConfinedOnce Θ.ks st) (hac : c ≠ a) {l : Nat} (hc : cap st.S st.L.reg c l ≠ none) (hc' : cap st'.S st'.L.reg c l ≠ none) (ho : Ordinary Θ l) :
    st'.S.flat.Usable l ∧ st'.S.I l = st.S.I l ∧ st'.V l = st.V l := by
  have hu' := cap_usable hk' hc'
  obtain ⟨m, x, -, he⟩ := cap_reached hc
  obtain ⟨y, hy, -, yl, -⟩ := eff_present (allows_present he)
  obtain ⟨hll, hlf⟩ := hk.1.1.2.footprints x y hy l yl
  exact ⟨hu', unaltered hk hs hlf hll (foreign_apart hk hs hcf hac hc ho) hu'⟩

/-! ## The anchors (B7.2.1; S1 §64, §73.4) -/

/-- The anchors of a place after a step that attaches, moves and removes none: the same, each one replaced by its first surviving origin if the step ends a frame. -/
def Reanchored (d : Demand Θ) (S S' : SC) (q : Nat) : Prop := S'.D q = if d.Pops then (S.D q).map fun x => ((x :: S.flat.ancs x).find? fun z => decide (S'.flat.Active z)).getD x else S.D q

/-- The transfers of a creation leave the anchors of a place that they neither take nor fill (S2 C5; S1 §63). -/
theorem transfers_anchors {q : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, (∀ v ∈ vs, ¬ partOf S.P q v.1 ∧ ∀ r, corr S.P v.1 v.2 r ≠ some q) → (transfersEff a S vs).D q = S.D q
  | [], _, _ => rfl
  | v :: vs, S, h => by
    have hlen : (transferEffC S a v.1 v.2).P.length = S.P.length := transfer_len (S.view a) v.1 v.2
    have hpar : parentOf (transferEffC S a v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view a) v.1 v.2
    obtain ⟨h₁, h₂⟩ := h v (.head _)
    refine (transfers_anchors (S := transferEffC S a v.1 v.2) fun w hw => ?_).trans ?_
    · obtain ⟨g₁, g₂⟩ := h w (.tail _ hw)
      refine ⟨fun hp => g₁ ?_, fun r => ?_⟩
      · unfold partOf at hp ⊢; rw [hlen, hpar] at hp; exact hp
      · rw [show corr (transferEffC S a v.1 v.2).P w.1 w.2 r = corr S.P w.1 w.2 r from corr_congr hlen hpar _ _ _]; exact g₂ r
    · show (if partOf S.P q v.1 then [] else S.D q ++ movedTo (S.view a) v.1 v.2 q) = _
      rw [ite_eq_right h₁]
      have : movedTo (S.view a) v.1 v.2 q = [] := by
        unfold movedTo
        rw [List.filter_eq_nil_iff.2 fun r _ => by simp only [decide_eq_true_eq, not_and]; exact fun _ => h₂ r]; rfl
      rw [this, List.append_nil]

/-- **The anchors of a place that has a leaf on which `c` has a capability, after a step of another context** (B7.2.1–2; S1 §62–§65, §69, §73): its own list is the same, up to the substitutions of an O7. No O5, O4, O8, O3 nor O12 of another context reaches it. -/
theorem foreign_anchors (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {reg : SyncReg} {q l : Nat} (hq : q < st.S.P.length) (hl : l ∈ region st.S q) (hc : cap st.S reg c l ≠ none) : Reanchored d st.S st'.S q := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hF := hk.1.1.1
  have hI : I1 st.S.flat := hk.1.2.1.1.1
  have hw : WF3 st.S.flat := hk.1.1.2
  have right : ∀ {q'}, HasRight (st.S.view a) .modify q' → ¬ partOf st.S.P q q' := fun hr hp =>
    hc (right_excludes hF.nodup hI hw hac (hF.nonempty a (SC.live_of_hasRight hr)) hr (footprint_sub hw hp hl))
  have self : partOf st.S.P q q := ⟨hq, .inl rfl⟩
  have released : ∀ {b}, HolderRight (st.S.view a) ((st.S.A[b]?).elim (.frame 0) (·.holder)) ∨ st.S.A[b]? = none → (releaseEff (st.S.view a) b).D q = st.S.D q := fun {b} hr => by
    unfold releaseEff
    split
    · rename_i x hx
      have hx : st.S.A[b]? = some x := hx
      refine ite_eq_right fun e => ?_
      rcases hr with hr | hr
      · rw [hx] at hr
        have hr : HolderRight (st.S.view a) x.holder := hr
        rw [e] at hr; exact right hr self
      · rw [hx] at hr; cases hr
    · rfl
  have popped : d.Pops → st'.S.D = (exitEff (st.S.view a)).D → Reanchored d st.S st'.S q := fun hd e => by
    unfold Reanchored
    rw [ite_eq_left hd, e]
    refine List.map_congr_left fun x _ => ?_
    unfold firstSurv
    exact congrArg (fun p => ((x :: st.S.flat.ancs x).find? p).getD x) (funext fun z => decide_eq_decide.2 (pops_active hd hs z).symm)
  cases d with
  | bootExit | exit | finish => exact popped trivial (by rw [hS]; rfl)
  | value | pure | readV | follow | observe | join | pin | unpin | derive | split | bootDerive | write | store | rmw | free => show st'.S.D q = _; rw [hS]; rfl
  | cas b p sc fl f e n =>
    show st'.S.D q = _; rw [hS]
    cases o <;> first | rfl | (rename_i b'; cases b' <;> rfl)
  | release b =>
    show st'.S.D q = _; rw [hS]
    refine released ?_
    have := hpre.holderRight
    cases hb : st.S.A[b]? with
    | none => exact .inr rfl
    | some z => rw [show (st.S.view a).A[b]? = some z from hb] at this; exact .inl this
  | depend b p x =>
    show st'.S.D q = _; rw [hS]
    exact ite_eq_right fun e => right hpre.right (by rw [← e]; exact self)
  | endV p =>
    show st'.S.D q = _; rw [hS]
    exact ite_eq_right (right hpre.right)
  | install x b p =>
    show st'.S.D q = _; rw [hS]
    show (storeEff (st.S.view a) x p).D q = _
    unfold storeEff; split
    · exact ite_eq_right fun e => right hpre.right (by rw [← e]; exact self)
    · rfl
  | transfer b src b' dst =>
    show st'.S.D q = _; rw [hS]
    refine transfers_anchors (a := a) (vs := [(src, dst)]) (S := st.S) fun v hv => ?_
    cases List.mem_singleton.1 hv
    refine ⟨right hpre.srcRight, fun r h => right hpre.dstRight ?_⟩
    exact corr_partOf (s := st.S.flat) hw hpre.dstUsable.lt _ _ _ (Nat.lt_succ_self _) h
  | alloc pr ow s => show st'.S.D q = _; rw [hS]; exact ite_eq_right (Nat.not_le.2 hq)
  | bootEnter ps ls₀ => show st'.S.D q = _; rw [hS]; exact ite_eq_right (Nat.not_le.2 hq)
  | enter ps s => show st'.S.D q = _; rw [hS]; exact ite_eq_right (Nat.not_le.2 hq)
  | launch ps s vs =>
    show st'.S.D q = _; rw [hS]
    have hold : ∀ ps, (spawnEff st.S a ps (s.at st.S.P.length)).D q = st.S.D q := fun _ => ite_eq_right (Nat.not_le.2 hq)
    have hex := launch_excludes hk hpre hac hc
    have hb := launch_beyond hpre
    have hP : (Placing st.S (s.at st.S.P.length)).P = (spawnCreate st.S a (s.at st.S.P.length)).P := rfl
    show (launchEff st.S a ps (s.at st.S.P.length) (boards st.S vs)).D q = _
    cases hvs : boards st.S vs with
    | nil => exact hold ps
    | cons v₀ vs₀ =>
      rw [hvs] at hex hb
      have hp : SpawnValPre Θ.ks.toK st.S a ps (s.at st.S.P.length) (v₀ :: vs₀) := by have h := hpre; simp only [KPre] at h; rw [hvs] at h; exact h
      obtain ⟨hb₁, hb₂⟩ := launch_base hk hp
      have hw' : WF3 (spawnCreate st.S a (s.at st.S.P.length)).flat := hb₁.2.1
      refine (transfers_anchors (a := a) (S := spawnCreate st.S a (s.at st.S.P.length)) fun v hv => ⟨fun hp' => hex v hv ?_, fun r hr => ?_⟩).trans (hold [])
      · have hl' : l ∈ footprint (spawnCreate st.S a (s.at st.S.P.length)).P q := (enter_footprint_old (s := st.S.view a) hp.localsOK hq l).2 hl
        exact footprint_sub (s := (spawnCreate st.S a (s.at st.S.P.length)).flat) hw' hp' hl'
      · obtain ⟨i, hi, hd⟩ := hp.freshDst v hv
        have hdl : v.2 < (spawnCreate st.S a (s.at st.S.P.length)).P.length := by
          have := (List.mem_range.1 (List.mem_filter.1 hi).1)
          rw [hd]
          show st.S.P.length + i < (enterP (st.S.view a) (s.at st.S.P.length)).length
          rw [show (enterP (st.S.view a) (s.at st.S.P.length)).length = st.S.P.length + (s.at st.S.P.length).toShape.length by simp [enterP, shapeP, SC.view, SC.flat]]
          exact Nat.add_lt_add_left this _
        have hpo := corr_partOf (s := (spawnCreate st.S a (s.at st.S.P.length)).flat) hw' hdl _ _ _ (Nat.lt_succ_self _) hr
        have : v.2 ≤ q := hpo.2.elim (fun e => Nat.le_of_eq e.symm) fun h => Nat.le_of_lt (chain_lt h)
        have := hb v hv
        omega
  | mutex op =>
    show st'.S.D q = _; rw [hS]
    cases op with
    | create | recover => rfl
    | acquire m s =>
      refine Eq.trans ?_ (ite_eq_right (c := (Demand.mutex (.acquire m s) : Demand Θ).Pops) id).symm
      simp only [effS]; split <;> rfl
    | unlock m g =>
      refine released ?_
      simp only [KPre] at hpre
      cases hi : lockAt Θ.L st.S st.L.reg m.2 with
      | none => rw [hi] at hpre; exact hpre.elim
      | some i =>
        rw [hi] at hpre
        obtain ⟨⟨e, g', he, -, hg', hrel, -⟩, hg⟩ := hpre
        rw [he] at hg
        cases Option.some.inj (hg'.symm.trans hg)
        have := hrel.holderRight
        cases hb : st.S.A[g.1]? with
        | none => exact .inr rfl
        | some z => rw [show (st.S.view a).A[g.1]? = some z from hb] at this; exact .inl this

/-- **The anchors of all the parts of a place, after a step of another context** (B7.2.1; S1 §44, `depsOf`): they are the same, up to the substitutions of an O7, if `c` has a capability on a leaf of each part. One protected leaf does not protect the whole place: another part can receive an O5. -/
theorem foreign_depends (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) {reg : SyncReg} {q : Nat} (hc : ∀ r, partOf st.S.P r q → ∃ l ∈ region st.S r, cap st.S reg c l ≠ none) : ∀ r, partOf st.S.P r q → Reanchored d st.S st'.S r := fun r hr =>
  let ⟨_, hl, hcl⟩ := hc r hr
  foreign_anchors hk hs hac hr.1 hl hcl

/-- A place all of whose leaves are protected is protected in all its parts (S1 §40, §49): each part has a leaf. -/
theorem protected_parts {S : SC} (hk : KInvCA S) {q : Nat} {Q : Nat → Prop} (h : ∀ l ∈ region S q, Q l) : ∀ r, partOf S.P r q → ∃ l ∈ region S r, Q l := fun r hr => by
  have hw : WF3 S.flat := hk.1.1.2
  obtain ⟨l, hl⟩ := exists_mem_footprint hw (S.P.length - r + 1) r (by show S.P.length - r < _; omega) hr.1
  exact ⟨l, hl, h l (footprint_sub hw hr hl)⟩

/-- **No place of a well-formed state is without leaf** (S1 §40, §49.2; `exists_mem_footprint`): a usable place without leaf is impossible under `ConcurrentWF`. An authority can have an empty footprint, and a leaf no byte: these are other matters. -/
theorem usable_has_leaf {S : SC} (hk : KInvCA S) {q : Nat} (hu : S.flat.Usable q) : region S q ≠ [] := fun e => by
  obtain ⟨l, hl⟩ := exists_mem_footprint hk.1.1.2 (S.P.length - q + 1) q (by show S.P.length - q < _; omega) hu.lt
  have hl : l ∈ region S q := hl
  rw [e] at hl; cases hl

end Ern.ControlFlow
