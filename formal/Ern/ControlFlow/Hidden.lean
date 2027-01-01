import Ern.ControlFlow.Capacity
import Ern.ControlFlow.Nameable
import Ern.ControlFlow.Reservation

/-!
# An identity that no control names (B4.4.3, B4.5.1–3, B4.6.2–3)

* `keeps_auth`: an authority held by a live frame, and that the request of a step does not name, keeps its activity, its holder, its mode and
  its footprint through this step; if no authority derives from it, none does after the step. The reanchoring of an O7 does not
  change this, since an authority without derivative is the origin of nothing;
* `AllIn`: all the controls of a configuration name identities of the state only, outside a set of hidden ones;
* `allIn_step`: every transition keeps it, whatever its context, and the identities that it creates are not hidden. The control that is
  followed may leave the part of its plan that is considered (`Crosses`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The state -/

/-- No authority has `h` as its origin (S1 §42). -/
def Childless (S : SC) (h : Nat) : Prop := ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.origin ≠ some h

/-- An authority without derivative is in no origin chain. -/
theorem Childless.not_anc {S : SC} {h : Nat} (hc : Childless S h) : ∀ n j, j < n → h ∉ S.flat.ancs j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => fun hm => by
    obtain ⟨o, ho, hlt, hm⟩ := mem_chain hm
    rcases hm with rfl | hm
    · obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.1 ho
      exact hc j z hz ho
    · exact hc.not_anc n o (by omega) hm

/-- The authority `h` is active, derived, held by the frame `f`, with the mode `m` and the footprint `ls`. -/
structure HeldAuth (S : SC) (h f : Nat) (m : Mode) (ls : List Nat) : Prop where
  get : ∃ y, S.A[h]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame f ∧ y.mode = m ∧ y.footprint = ls

/-- The authority that a mutex value guards is stored in its slot (S2 C12). -/
theorem guardOf_stored {L : MutexLayout} {S : SC} {v h : Nat} (e : guardOf L S v = some h) : ∃ l, HeldBy S h l := by
  obtain ⟨l, -, hl⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨l, by have := List.find?_some hl; exact of_decide_eq_true this⟩

/-- An authority that a frame holds is stored in no place (S1 §42; S2 C12): no mutex value guards it. -/
theorem HeldAuth.unguarded {S : SC} {h f : Nat} {m : Mode} {ls : List Nat} (hh : HeldAuth S h f m ls) (L : MutexLayout) (v : Nat) : guardOf L S v ≠ some h := fun e => by
  obtain ⟨y, hy, -, -, yh, -⟩ := hh
  obtain ⟨l, y', hy', -, -, yh'⟩ := guardOf_stored e
  cases Option.some.inj (hy.symm.trans hy'); rw [yh] at yh'; cases yh'

/-- The request yields the authority `h` or ends it, by its name. The unlock of a mutex ends the grant that it designates (S2 C17). -/
def Demand.Names (h : Nat) : Demand Θ → Prop
  | .derive a _ _ | .split a _ _ | .release a | .install a _ _ | .bootDerive a _ _ => a = h
  | .enter ps _ | .bootEnter ps _ | .launch ps _ _ => h ∈ ps
  | .mutex (.unlock _ g) => g.1 = h
  | _ => False

/-- The request derives an authority from `h`, by its name. The acquisition of a mutex derives its grant from the authority that the value stores, which it does not name (S2 C15, C16). -/
def Demand.Derives (h : Nat) : Demand Θ → Prop
  | .derive a _ _ | .split a _ _ | .bootDerive a _ _ => a = h
  | _ => False

/-- A request that names identities of `R` only names no other authority, and derives from none by its name. -/
theorem Demand.Inside.not_named {R : IdSet} {d : Demand Θ} (hd : d.Inside R) {b : Nat} (hb : ¬ R.auth b) : ¬ d.Names b ∧ ¬ d.Derives b := by
  cases d with
  | mutex op =>
    refine ⟨?_, id⟩
    cases op with
    | unlock m g => exact fun h => hb (h ▸ (hd g (.tail _ (.head _))).1)
    | _ => exact id
  | launch ps s vs => exact ⟨fun h => hb (hd.1 _ h), id⟩
  | _ =>
    constructor <;> first
      | exact id
      | exact fun h => hd.elim
      | exact fun h => hb (h ▸ hd.1.1)
      | exact fun h => hb (h ▸ hd.1)
      | exact fun h => hb (h ▸ hd)
      | exact fun h => hb (hd _ h)

/-- **No authority derives from `h` after a step that does not derive one from it** (S1 §60–§75): the reanchoring of an O7 or of a C7 takes its new
origins in the chains that exist, and the roots of the locals of a new context have no origin. -/
theorem childless_step {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st')
    {h : Nat} (hc : Childless st.S h) (hn : ¬ d.Derives h) (hm : ∀ m s, d = .mutex (.acquire m s) → guardOf Θ.L st.S m.2 ≠ some h) : Childless st'.S h := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have same : st'.S.A = st.S.A → Childless st'.S h := fun e j z hz => hc j z (e ▸ hz)
  have append : ∀ l : List Authority, st'.S.A = st.S.A ++ l → (∀ z ∈ l, z.origin ≠ some h) → Childless st'.S h := fun l e hl j z hz => by
    rw [e] at hz
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hz; exact hc j z hz
    · rw [List.getElem?_append_right hj] at hz; exact hl z (List.mem_of_getElem? hz)
  have map : ∀ g : Authority → Authority, st'.S.A = st.S.A.map g → (∀ z, (g z).origin = z.origin) → Childless st'.S h := fun g e ho j z hz => by
    rw [e, List.getElem?_map] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [ho]; exact hc j z₀ hz₀
  have set : ∀ (a : Nat) (x x' : Authority), st.S.A[a]? = some x → x'.origin = x.origin → st'.S.A = st.S.A.set a x' →
      Childless st'.S h := fun a x x' hx ho e j z hz => by
    rw [e] at hz
    by_cases hj : a = j
    · subst hj
      rw [List.getElem?_set_self (lt_of_getElem? hx)] at hz; cases hz
      rw [ho]; exact hc a x hx
    · rw [List.getElem?_set_ne hj] at hz; exact hc j z hz
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → st'.S = enterEffC st.S c ps ls₀ → Childless st'.S h := by
    intro ps ls₀ hpre e j z hz
    have he := enterEffC_effect hpre
    rw [← e] at he
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · by_cases hjp : j ∈ ps
      · obtain ⟨z₀, hz₀, hz'⟩ := he.yielded j hjp
        rw [hz] at hz'; cases hz'; exact hc j z₀ hz₀
      · rw [he.others j hj hjp] at hz; exact hc j z hz
    · rw [(he.roots j z hj hz).2.1]; nofun
  have ended : st'.S.A = (exitEff (st.S.view c)).A → Childless st'.S h := by
    intro e j z hz
    rw [e] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := exit_get (s := st.S.view c) hz
    rcases exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := j) (y := z₀) with e | ⟨-, -, e⟩
    · rw [e]; exact hc j z₀ hz₀
    · rw [e]; intro hfs
      exact hc.not_anc _ j (Nat.lt_succ_self j) (List.mem_of_find?_eq_some hfs)
  have released : ∀ a, st'.S.A = (releaseEff (st.S.view c) a).A → Childless st'.S h := by
    intro a e
    cases hx : (st.S.view c).A[a]? with
    | none => exact same (e.trans (by unfold releaseEff; rw [hx]; rfl))
    | some x => exact set a x { x with active := false } hx rfl (e.trans (by rw [releaseEff_eq hx]; rfl))
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl)
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | launch ps s vs =>
    intro j z hz
    rw [hS] at hz
    rcases launch_auth hz with ⟨y, hy, k, -⟩ | ⟨-, hr⟩
    · rw [k.origin]; exact hc j y hy
    · rw [hr.origin]; nofun
  | mutex op =>
    cases op with
    | create | recover => exact same (by rw [hS]; rfl)
    | unlock m g => exact released g.1 (by rw [hS]; rfl)
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact same (by rw [hS]; simp only [effS, hg])
      | some g =>
        refine append [_] (by rw [hS]; simp only [effS, hg]; rfl) fun z hz => ?_
        rw [List.mem_singleton.1 hz]; exact fun e => hm m s rfl (by rw [hg]; exact e)
  | finish => exact ended (by rw [hS]; rfl)
  | derive a p md | bootDerive a p md =>
    refine append [_] (by rw [hS]; rfl) fun z hz => ?_
    rw [List.mem_singleton.1 hz]; exact fun e => hn (Option.some.inj e)
  | split a p rs =>
    refine append _ (by rw [hS]; rfl) fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; exact fun e => hn (Option.some.inj e)
  | alloc pr ow s =>
    refine append _ (by rw [hS]; rfl) fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; nofun
  | release a =>
    obtain ⟨x, hx, -⟩ := hpre.active
    exact set a x { x with active := false } hx rfl (by rw [hS]; show (releaseEff (st.S.view c) a).A = st.S.A.set a { x with active := false }; rw [releaseEff_eq hx]; rfl)
  | install a b p =>
    have hd := hpre.derivedHeld
    unfold OptP at hd; split at hd
    · rename_i x hx
      exact set a x { x with holder := .place p } hx rfl (by
        rw [hS]; show (storeEff (st.S.view c) a p).A = _; unfold storeEff; rw [hx]; rfl)
    · exact hd.elim
  | transfer a src a' dst => exact map _ (by rw [hS]; rfl) (fun z => by split <;> rfl)
  | endV p => exact map _ (by rw [hS]; exact List.map_map ..) (fun z => by dsimp only [Function.comp_apply]; split <;> split <;> rfl)
  | free p a => exact map _ (by rw [hS]; exact List.map_map ..) (fun z => by dsimp only [Function.comp_apply]; split <;> split <;> rfl)
  | bootEnter ps ls₀ => exact entered hpre hS
  | enter ps s => exact entered hpre hS
  | bootExit | exit => exact ended (by rw [hS]; rfl)

/-- An active derived authority of a live frame, without derivative, that covers storage freed by a legal O13 is the authority through which
this O13 exercises `Modify` over the whole unit (S1 §70.3): any other one blocks it. -/
theorem free_through {k : K} {S : SC} {c p a : Nat} (hk : KInvCA S) (hp : FreePre k (S.view c) p a) {h f : Nat} {m : Mode} {ls : List Nat}
    (hh : HeldAuth S h f m ls) (hc : Childless S h) {l : Nat} (hl : l ∈ ls) (hfr : FreedPlace S.P p l) :
    m = .modify ∧ (∀ l ∈ region S p, l ∈ ls) ∧ (S.view c).ExercisableAt h .modify := by
  obtain ⟨y, hy, ya, yo, yh, ym, yl⟩ := hh
  have hlive : S.Live c := SC.live_of_hasRight hp.right
  have hlt := lt_of_getElem? hy
  obtain ⟨g, -, hg, hall⟩ := hp.access
  have hw : WF3 S.flat := hk.1.1.2
  obtain ⟨hll, hlf⟩ := hw.footprints h y hy l (yl ▸ hl)
  have hul : S.flat.Usable l := Decidable.byContradiction fun hu =>
    hk.1.2.1.2.2 h y hy ya l hu l (mem_footprint.2 ⟨hll, hlf, hll, .inl rfl⟩) (yl ▸ hl)
  have hchain : RightChain (S.view c) g h := by
    refine (hall h (List.mem_range.2 hlt)).resolve_right fun hok => ?_
    unfold FreeAccessOK at hok
    rw [show (S.view c).A[h]? = some y from hy] at hok
    have hleaf : FreedLeaf (S.view c) p l := by
      rcases hfr with hpt | how
      · exact .inl (mem_footprint.2 ⟨hll, hlf, hpt⟩)
      · refine .inr ⟨hlf, (usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).2 hul, fun hu => ?_⟩
        have := EndFree.dead_false hu
        simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
        exact this.2 (.inr how)
    rcases hok ya yo ⟨l, yl ▸ hl, hleaf⟩ with h' | h'
    · rw [yh] at h'; exact h'
    · rw [yh] at h'
      have : f ∈ S.frames := by have := hw.holders h y hy ya; rw [yh] at this; exact this
      exact h' ((SC.mem_view_F hlive).2 this)
  rcases hchain with rfl | hanc
  · have hall' : ∀ l ∈ region S p, l ∈ ls ∧ y.mode = .modify := fun l' hl' => by
      have := hg.2.2 l' hl'
      obtain ⟨z, hz, -, hzl, -⟩ := eff_present (allows_present this)
      have hz : S.A[h]? = some z := hz
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      refine ⟨yl ▸ hzl, ?_⟩
      have he := exer_mode hg.2.1 hy
      cases hm : y.mode with
      | modify => rfl
      | observe => rw [hm] at he; exact absurd he (by decide)
    refine ⟨?_, fun l hl => (hall' l hl).1, hg.2.1⟩
    have he := exer_mode hg.2.1 hy
    rw [← ym]; cases hm : y.mode with
    | modify => rfl
    | observe => rw [hm] at he; exact absurd he (by decide)
  · exact absurd hanc (hc.not_anc _ g (Nat.lt_succ_self g))

/-- The frame that an O7 leaves is not live after it (S2 C6). -/
theorem exit_top_dead {S : SC} {c : Nat} (hnd : S.frames.Nodup) (hcall : (S.stk c).tail ≠ []) :
    (S.stk c).headD 0 ∉ (exitEffC S c).frames := by
  intro hm
  have hp := exitEffC_pop hnd hcall
  have hc := hp.stk_c
  have hcn : (S.stk c).Nodup := SC.stk_nodup hnd c
  obtain ⟨d, hd⟩ := SC.mem_frames.1 hm
  rw [hp.stk d] at hd
  split at hd
  · rw [hc] at hcn; exact (List.nodup_cons.1 hcn).1 hd
  · rename_i hdc
    have h₁ : (S.stk c).headD 0 ∈ S.stk c := by
      generalize (S.stk c).headD 0 = t at hc ⊢; rw [hc]; exact List.mem_cons_self ..
    exact hdc (ReparentAux.stk_unique hnd hd h₁)

/-- An active authority of a frame that is live after the end of the current frame of a context survives it (S1 §73.4; S2 C6, C7). -/
theorem leave_survives {S S' : SC} {c h f p : Nat} {y : Authority} (hk : KInvCA S) (hl : S.stk c ≠ []) (hp : ReparentAux.Pop S S' c ((S.stk c).headD 0) p) (hy : S.A[h]? = some y)
    (ya : y.active = true) (yh : y.holder = .frame f) (hf : f ∈ S'.frames) : Survives (S.view c) (S.view c).F.tail h := by
  obtain ⟨hfl, hne⟩ := (hp.mem_frames hk.1.1.1.nodup).1 hf
  unfold Survives
  rw [show (S.view c).A[h]? = some y from hy]
  refine ⟨ya, ?_⟩
  rw [yh]
  show f ∈ (S.view c).F.tail
  obtain ⟨t, r, htr⟩ : ∃ t r, S.stk c = t :: r := List.exists_cons_of_ne_nil hl
  have hfv : f ∈ (S.view c).F := (SC.mem_view_F (SC.live_of_stk hl)).2 hfl
  have htop : (S.view c).top = t := SC.view_top htr
  rw [htr] at hne
  cases hF : (S.view c).F with
  | nil => rw [hF] at hfv; cases hfv
  | cons g F =>
    rw [hF] at hfv
    have hg : g = t := by rw [← htop]; unfold S3.top; rw [hF]; rfl
    exact (List.mem_cons.1 hfv).resolve_left (hg ▸ hne)

/-- An active authority of a frame that is live after an O7 survives it (S1 §73.4). -/
theorem exit_survives {S : SC} {c h f : Nat} {y : Authority} (hk : KInvCA S) (hcall : (S.stk c).tail ≠ []) (hy : S.A[h]? = some y)
    (ya : y.active = true) (yh : y.holder = .frame f) (hf : f ∈ (exitEffC S c).frames) : Survives (S.view c) (S.view c).F.tail h :=
  leave_survives hk (fun e => hcall (by rw [e]; rfl)) (exitEffC_pop hk.1.1.1.nodup hcall) hy ya yh hf

/-- **A step that does not name an authority held by a live frame keeps it** (S1 §60–§75), whatever its context: neither the death of a
storage, nor the O7 of another frame, nor an O4 of a holder changes it, and an O13 does not unless it frees a unit through it
(`free_through`). No authority derives from it if none did. -/
theorem keeps_auth {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S)
    (hs : Succ c d st o w st') {h f : Nat} {m : Mode} {ls : List Nat} (hh : HeldAuth st.S h f m ls) (hc : Childless st.S h)
    (hn : ¬ d.Names h)
    (hfree : ∀ p a, d = .free p a → m = .modify → (st.S.view c).top = f → ¬ ∀ l ∈ region st.S p, l ∈ ls) (hf : f ∈ st'.S.frames) : HeldAuth st'.S h f m ls ∧ Childless st'.S h := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨y, hy, ya, yo, yh, ym, yl⟩ := hh
  have hlt := lt_of_getElem? hy
  have same : st'.S.A = st.S.A → HeldAuth st'.S h f m ls ∧ Childless st'.S h := fun e =>
    ⟨⟨y, by rw [e]; exact hy, ya, yo, yh, ym, yl⟩, fun j z hz => hc j z (e ▸ hz)⟩
  have append : ∀ l : List Authority, st'.S.A = st.S.A ++ l → (∀ z ∈ l, z.origin ≠ some h) →
      HeldAuth st'.S h f m ls ∧ Childless st'.S h := fun l e hl => by
    refine ⟨⟨y, by rw [e, List.getElem?_append_left hlt]; exact hy, ya, yo, yh, ym, yl⟩, fun j z hz => ?_⟩
    rw [e] at hz
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hz; exact hc j z hz
    · rw [List.getElem?_append_right hj] at hz; exact hl z (List.mem_of_getElem? hz)
  have map : ∀ g : Authority → Authority, st'.S.A = st.S.A.map g → (∀ z, (g z).origin = z.origin) → g y = y →
      HeldAuth st'.S h f m ls ∧ Childless st'.S h := fun g e ho hg => by
    refine ⟨⟨y, by rw [e, List.getElem?_map, hy]; exact congrArg some hg, ya, yo, yh, ym, yl⟩, fun j z hz => ?_⟩
    rw [e, List.getElem?_map] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [ho]; exact hc j z₀ hz₀
  have set : ∀ (a : Nat) (x x' : Authority), st.S.A[a]? = some x → a ≠ h → x'.origin = x.origin → st'.S.A = st.S.A.set a x' →
      HeldAuth st'.S h f m ls ∧ Childless st'.S h := fun a x x' hx ha ho e => by
    refine ⟨⟨y, by rw [e, List.getElem?_set_ne ha]; exact hy, ya, yo, yh, ym, yl⟩, fun j z hz => ?_⟩
    rw [e] at hz
    by_cases hj : a = j
    · subst hj
      rw [List.getElem?_set_self (lt_of_getElem? hx)] at hz; cases hz
      rw [ho]; exact hc a x hx
    · rw [List.getElem?_set_ne hj] at hz; exact hc j z hz
  -- the frame that holds `h` was live
  have hfl : f ∈ st.S.frames := by have := hk.1.1.2.holders h y hy ya; rw [yh] at this; exact this
  have cleaned : ∀ (t : S3), st.S.Live c → t.F = (st.S.view c).F → ∀ z : Authority, z.holder = .frame f →
      (if HolderLive t z.holder then z else { z with active := false }) = z := fun t hl hF z hz => by
    refine ite_eq_left ?_
    rw [hz]; show f ∈ t.F; rw [hF]; exact (SC.mem_view_F hl).2 hfl
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → h ∉ ps → st'.S = enterEffC st.S c ps ls₀ →
      HeldAuth st'.S h f m ls ∧ Childless st'.S h := by
    intro ps ls₀ hpre hps e
    have he := enterEffC_effect hpre
    rw [← e] at he
    refine ⟨⟨y, by rw [he.others h hlt hps]; exact hy, ya, yo, yh, ym, yl⟩, fun j z hz => ?_⟩
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · by_cases hjp : j ∈ ps
      · obtain ⟨z₀, hz₀, hz'⟩ := he.yielded j hjp
        rw [hz] at hz'; cases hz'; exact hc j z₀ hz₀
      · rw [he.others j hj hjp] at hz; exact hc j z hz
    · rw [(he.roots j z hj hz).2.1]; nofun
  have ended : st.S.stk c ≠ [] → st'.S.A = (exitEff (st.S.view c)).A → (∃ p, ReparentAux.Pop st.S st'.S c ((st.S.stk c).headD 0) p) →
      (∀ a ∈ List.range st.S.A.length, Survives (st.S.view c) (st.S.view c).F.tail a → (st.S.view c).org a ≠ none → firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs a) ≠ none) →
      HeldAuth st'.S h f m ls ∧ Childless st'.S h := by
    intro hl e ⟨p, hp⟩ horig
    have hget : ∀ j, st'.S.A[j]? = (st.S.A[j]?).map (exitG (st.S.view c) (st.S.view c).F.tail j) := fun j => by
      rw [e]; exact Frames.exit_A_get (st.S.view c) j
    have hsurv := leave_survives hk hl hp hy ya yh hf
    have hsame := Frames.exitG_same (st.S.view c) (st.S.view c).F.tail h y
    refine ⟨⟨_, by rw [hget, hy]; rfl, Frames.exitG_surv hy hsurv, ?_, hsame.2.2.trans yh, hsame.1.trans ym, hsame.2.1.trans yl⟩,
      fun j z hz => ?_⟩
    · rcases Frames.exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := h) (y := y) with e | ⟨-, -, e⟩
      · rw [e]; exact yo
      · rw [e]
        refine horig h (List.mem_range.2 hlt) hsurv ?_
        unfold S3.org; rw [show (st.S.view c).A[h]? = some y from hy]; exact yo
    · rw [hget] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
      rcases Frames.exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := j) (y := z₀) with e | ⟨-, -, e⟩
      · rw [e]; exact hc j z₀ hz₀
      · rw [e]; intro hfs
        exact hc.not_anc _ j (Nat.lt_succ_self j) (List.mem_of_find?_eq_some hfs)
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl)
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | launch ps s vs =>
    obtain ⟨z, hz, k, hz'⟩ := launch_auth_old (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
    have hr := (hz'.resolve_left fun e => hn e.1).2
    rw [yh] at hr
    refine ⟨⟨z, by rw [hS]; exact hz, k.active.trans ya, by rw [k.origin]; exact yo, hr.frame, k.mode.trans ym, k.footprint.trans yl⟩, childless_step hs hc id nofun⟩
  | mutex op =>
    have hg := fun v => (show HeldAuth st.S h f m ls from ⟨y, hy, ya, yo, yh, ym, yl⟩).unguarded Θ.L v
    refine ⟨?_, childless_step hs hc id fun m s _ => hg m.2⟩
    cases op with
    | create | recover => exact ⟨y, by rw [hS]; exact hy, ya, yo, yh, ym, yl⟩
    | unlock m g =>
      have e : st'.S.A = (releaseEff (st.S.view c) g.1).A := by rw [hS]; rfl
      refine ⟨y, ?_, ya, yo, yh, ym, yl⟩
      rw [e]
      unfold releaseEff
      split
      · show (st.S.A.set g.1 _)[h]? = _; rw [List.getElem?_set_ne hn]; exact hy
      · exact hy
    | acquire m s =>
      refine ⟨y, ?_, ya, yo, yh, ym, yl⟩
      rw [hS]
      cases hg : guardOf Θ.L st.S m.2 with
      | none => simp only [effS, hg]; exact hy
      | some g => simp only [effS, hg]; show (st.S.A ++ [_])[h]? = _; rw [List.getElem?_append_left hlt]; exact hy
  | finish =>
    have hpar : st.S.ctxParent c ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
    exact ended (fun e => by have := hpre.initialOnly; rw [e] at this; cases this) (by rw [hS]; rfl) ⟨_, by rw [hS]; exact termEffC_pop hk.1.1.1.nodup hpre.initialOnly hpar⟩ hpre.origins
  | derive a p md | bootDerive a p md =>
    refine append [_] (by rw [hS]; rfl) fun z hz => ?_
    rw [List.mem_singleton.1 hz]; exact fun e => hn (Option.some.inj e)
  | split a p rs =>
    refine append _ (by rw [hS]; rfl) fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; exact fun e => hn (Option.some.inj e)
  | alloc pr ow s =>
    refine append _ (by rw [hS]; rfl) fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; nofun
  | release a =>
    obtain ⟨x, hx, -⟩ := hpre.active
    exact set a x { x with active := false } hx (fun e => hn e) rfl (by rw [hS]; show (releaseEff (st.S.view c) a).A = st.S.A.set a { x with active := false }; rw [releaseEff_eq hx]; rfl)
  | install a b p =>
    have hd := hpre.derivedHeld
    unfold OptP at hd; split at hd
    · rename_i x hx
      exact set a x { x with holder := .place p } hx (fun e => hn e) rfl (by
        rw [hS]; show (storeEff (st.S.view c) a p).A = _; unfold storeEff; rw [hx]; rfl)
    · exact hd.elim
  | transfer a src a' dst =>
    refine map _ (by rw [hS]; rfl) (fun z => by split <;> rfl) ?_
    rw [yh]; rfl
  | endV p =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    refine map (fun z => if HolderLive (endUseS (st.S.view c) p) (if heldIn st.S.P p z.holder then { z with active := false } else z).holder
      then (if heldIn st.S.P p z.holder then { z with active := false } else z)
      else { (if heldIn st.S.P p z.holder then { z with active := false } else z) with active := false })
      (by rw [hS]; exact List.map_map ..) (fun z => by split <;> split <;> rfl) ?_
    have : (if heldIn st.S.P p y.holder then { y with active := false } else y) = y := ite_eq_right (by rw [yh]; exact id)
    rw [this]
    exact cleaned (endUseS (st.S.view c) p) hl rfl y yh
  | free p a =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    have hno : ¬ ((∃ l ∈ y.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p y.holder) := by
      rintro (⟨l, hl', hfr⟩ | hh)
      · have := free_through hk hpre ⟨y, hy, ya, yo, yh, ym, yl⟩ hc (yl ▸ hl') hfr
        refine hfree p a rfl this.1 ?_ this.2.1
        cases this.2.2 with
        | base hz _ _ hh => cases Option.some.inj (hz.symm.trans hy); rw [yh] at hh; cases hh; rfl
        | held hz _ _ hh => cases Option.some.inj (hz.symm.trans hy); rw [yh] at hh; cases hh
      · rw [yh] at hh; exact hh
    refine map (fun z =>
      if HolderLive (freeS (st.S.view c) p) (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z).holder
      then (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z)
      else { (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z) with active := false })
      (by rw [hS]; exact List.map_map ..) (fun z => by split <;> split <;> rfl) ?_
    simp only [ite_eq_right hno]
    exact cleaned (freeS (st.S.view c) p) hl rfl y yh
  | bootEnter ps ls₀ => exact entered hpre hn hS
  | enter ps s => exact entered hpre hn hS
  | bootExit | exit =>
    exact ended (fun e => hpre.hasCaller (by rw [e]; rfl)) (by rw [hS]; rfl) ⟨_, by rw [hS]; exact exitEffC_pop hk.1.1.1.nodup hpre.hasCaller⟩ hpre.origins

/-- **An authority that no place holds is stored by an O8 only** (S1 §63, §65, §72, §73): an O4 moves the stored ones, and an O6 gives those that it yields to a frame. -/
theorem unstored_step {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {h : Nat} (hlt : h < st.S.A.length)
    (hu : ∀ l, ¬ HeldBy st.S h l) (hn : ∀ a p, d ≠ .install h a p) : ∀ l, ¬ HeldBy st'.S h l := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have same : st'.S.A = st.S.A → ∀ l, ¬ HeldBy st'.S h l := fun e l ⟨y, hy, r⟩ => hu l ⟨y, e ▸ hy, r⟩
  have append : ∀ l : List Authority, st'.S.A = st.S.A ++ l → ∀ l, ¬ HeldBy st'.S h l := fun l e l' ⟨y, hy, r⟩ => by
    rw [e, List.getElem?_append_left hlt] at hy; exact hu l' ⟨y, hy, r⟩
  have map : ∀ g : Authority → Authority, st'.S.A = st.S.A.map g → (∀ z, (g z).active = true → z.active = true) → (∀ z, (g z).origin = z.origin) → (∀ z l, (g z).holder = .place l → ∃ l', z.holder = .place l') →
      ∀ l, ¬ HeldBy st'.S h l := fun g e ha ho hh l ⟨y, hy, ya, yo, yh⟩ => by
    rw [e, List.getElem?_map] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨l', hl⟩ := hh z l yh
    exact hu l' ⟨z, hz, ha z ya, by rw [← ho z]; exact yo, hl⟩
  have set : ∀ (a : Nat) (x x' : Authority), st.S.A[a]? = some x → st'.S.A = st.S.A.set a x' → (a = h → ∀ l, ¬ (x'.active = true ∧ x'.origin ≠ none ∧ x'.holder = .place l)) → ∀ l, ¬ HeldBy st'.S h l :=
    fun a x x' hx e hx' l ⟨y, hy, r⟩ => by
      rw [e] at hy
      by_cases hj : a = h
      · subst hj; rw [List.getElem?_set_self (lt_of_getElem? hx)] at hy; cases hy; exact hx' rfl l r
      · rw [List.getElem?_set_ne hj] at hy; exact hu l ⟨y, hy, r⟩
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → st'.S = enterEffC st.S c ps ls₀ → ∀ l, ¬ HeldBy st'.S h l := by
    intro ps ls₀ hpre e l ⟨y, hy, ya, yo, yh⟩
    have he := enterEffC_effect hpre
    rw [← e] at he
    by_cases hp : h ∈ ps
    · obtain ⟨z, hz, hz'⟩ := he.yielded h hp
      rw [hy] at hz'; cases hz'; cases yh
    · rw [he.others h hlt hp] at hy; exact hu l ⟨y, hy, ya, yo, yh⟩
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl)
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | derive a p md | bootDerive a p md => exact append [_] (by rw [hS]; rfl)
  | split a p rs => exact append _ (by rw [hS]; rfl)
  | alloc pr ow s => exact append _ (by rw [hS]; rfl)
  | release a =>
    obtain ⟨x, hx, -⟩ := hpre.active
    exact set a x { x with active := false } hx (by rw [hS]; show (releaseEff (st.S.view c) a).A = st.S.A.set a { x with active := false }; rw [releaseEff_eq hx]; rfl) fun _ _ h => nomatch h.1
  | install a b p =>
    have hd := hpre.derivedHeld
    unfold OptP at hd; split at hd
    · rename_i x hx
      exact set a x { x with holder := .place p } hx (by
        rw [hS]; show (storeEff (st.S.view c) a p).A = _; unfold storeEff; rw [hx]; rfl) fun e => absurd (e ▸ rfl) (hn b p)
    · exact hd.elim
  | transfer a src a' dst =>
    refine map _ (by rw [hS]; rfl) (fun z => ?_) (fun z => by split <;> rfl) fun z l hz => ?_
    · split <;> exact id
    · cases hh : z.holder with
      | place l' => exact ⟨l', rfl⟩
      | frame f => exfalso; revert hz; simp [hh, heldIn]
  | endV p =>
    refine map (fun z => if HolderLive (endUseS (st.S.view c) p) (if heldIn st.S.P p z.holder then { z with active := false } else z).holder
      then (if heldIn st.S.P p z.holder then { z with active := false } else z)
      else { (if heldIn st.S.P p z.holder then { z with active := false } else z) with active := false })
      (by rw [hS]; exact List.map_map ..) (fun z => ?_) (fun z => by split <;> split <;> rfl) fun z l hz => ⟨l, by revert hz; split <;> split <;> exact id⟩
    split <;> split <;> first | exact id | nofun
  | free p a =>
    refine map (fun z =>
      if HolderLive (freeS (st.S.view c) p) (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z).holder
      then (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z)
      else { (if (∃ l ∈ z.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p z.holder then { z with active := false } else z) with active := false })
      (by rw [hS]; exact List.map_map ..) (fun z => ?_) (fun z => by split <;> split <;> rfl) fun z l hz => ⟨l, by revert hz; split <;> split <;> exact id⟩
    split <;> split <;> first | exact id | nofun
  | bootEnter ps ls₀ => exact entered hpre hS
  | enter ps s => exact entered hpre hS
  | launch ps s vs =>
    intro l ⟨z, hz, za, zo, zh⟩
    rw [hS] at hz
    rcases launch_auth hz with ⟨y, hy, k, ⟨-, e⟩ | ⟨-, r⟩⟩ | ⟨h', -⟩
    · rw [e] at zh; cases zh
    · have ⟨l', yh⟩ : ∃ l', y.holder = .place l' := by
        rcases r with e | ⟨a, b, e, -⟩
        · exact ⟨l, e.symm.trans zh⟩
        · exact ⟨a, e⟩
      exact hu l' ⟨y, hy, k.active.symm.trans za, by rw [← k.origin]; exact zo, yh⟩
    · exact absurd hlt (Nat.not_lt.2 h')
  | mutex op =>
    cases op with
    | create | recover => exact same (by rw [hS]; rfl)
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact same (by rw [hS]; simp only [effS, hg])
      | some g => exact append [_] (by rw [hS]; simp only [effS, hg]; rfl)
    | unlock m g =>
      cases hx : (st.S.view c).A[g.1]? with
      | none => exact same (by rw [hS]; show (releaseEff (st.S.view c) g.1).A = _; unfold releaseEff; rw [hx]; rfl)
      | some x => exact set g.1 x { x with active := false } hx (by rw [hS]; show (releaseEff (st.S.view c) g.1).A = _; rw [releaseEff_eq hx]; rfl) fun _ _ h => nomatch h.1
  | bootExit | exit | finish =>
    intro l ⟨y, hy, ya, yo, yh⟩
    have hy : (exitEff (st.S.view c)).A[h]? = some y := by rw [hS] at hy; exact hy
    rw [Frames.exit_A_get (st.S.view c) h] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    have hsame := Frames.exitG_same (st.S.view c) (st.S.view c).F.tail h z
    refine hu l ⟨z, hz, Frames.exitG_active' (s := st.S.view c) hz ya, ?_, hsame.2.2.symm.trans yh⟩
    rcases Frames.exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := h) (y := z) with e | ⟨-, e, -⟩
    · rw [← e]; exact yo
    · exact e

/-- The leaves of an existing place never change (S1 §40): the parts of a new place are new. -/
theorem succ_region {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S)
    (hs : Succ c d st o w st') {p : Nat} (hp : p < st.S.P.length) (l : Nat) : l ∈ region st'.S p ↔ l ∈ region st.S p := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have same : st'.S.P = st.S.P → (l ∈ region st'.S p ↔ l ∈ region st.S p) := fun e => by unfold region; rw [e]
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, EnterPreC st.S c ps ls → st'.S = enterEffC st.S c ps ls →
      (l ∈ region st'.S p ↔ l ∈ region st.S p) := fun hpre e => by
    rw [e]; exact enter_footprint_old (s := st.S.view c) hpre.localsOK hp l
  cases d with
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | transfer a src a' dst => rw [hS]; exact (transfer_facts hk hpre).2.2.1 p l
  | alloc pr ow s => rw [hS]; exact Alloc.footprint_old (s := st.S.view c) hpre.shapeOK hp l
  | bootEnter => exact entered hpre hS
  | enter => exact entered hpre hS
  | release => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
  | install => exact same (by rw [hS]; show (storeEff _ _ _).P = _; unfold storeEff; split <;> rfl)
  | launch ps s vs => rw [hS]; exact launch_region hpre hp l
  | mutex op =>
    cases op with
    | acquire => exact same (by rw [hS]; simp only [effS]; split <;> rfl)
    | unlock m g => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
    | _ => exact same (by rw [hS]; rfl)
  | _ => exact same (by rw [hS]; rfl)

/-! ## The configuration -/

/-- The identities of the state, but the hidden authorities `HA` and the hidden places `HP`. -/
def shown (S : SC) (HA HP : Nat → Prop) : IdSet := ⟨fun a => a < S.A.length ∧ ¬ HA a, fun p => p < S.P.length ∧ ¬ HP p⟩

/-- Every control names identities of `R` only: that of context `c` down to the continuations `K`, its activation at this point owning
`O`; and those of the other contexts entirely. -/
structure AllIn (R : IdSet) (c : Nat) (O : Own) (K : List (Kont Θ X)) (σ : Config (Ctl Θ X)) : Prop where
  own : ∀ q, σ.Q c = some q → q.phase.Begun ∧ (q.phase.User → q.Inside R O K)
  others : ∀ d, d ≠ c → ∀ q, σ.Q d = some q → q.phase.Begun ∧ (q.phase.User → q.Inside R .none [])

/-- The functions of a program name identities of their own frames only (B4.5.1). -/
def Program.Local (P : Program Θ X) : Prop := ∀ g ∈ P.funs, g.Local

private theorem range_count {α : Type} (f : α → Bool) : ∀ l : List α,
    ((List.range l.length).filter fun i => (l[i]?).any f).length = l.countP f
  | [] => rfl
  | a :: l => by
    have := range_count f l
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.countP_cons]
    simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.any_some]
    split <;> simp [*]

/-- The root authorities of a static shape are its elements without parent (S1 §71, §72). -/
theorem roots_count (s : UnitShape) (n : Nat) : (rootIdx (s.at n).toShape).length = s.countP fun e => e.1.isNone := by
  rw [← range_count]
  unfold rootIdx
  have hlen : (s.at n).toShape.length = s.length := by simp [UnitShape.at, LocalShape.toShape]
  rw [hlen]
  refine congrArg List.length (List.filter_congr fun i hi => ?_)
  have hi := List.mem_range.1 hi
  simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map, List.getElem?_eq_getElem hi]
  cases (s[i]).1 <;> simp

/-- An O6 creates one root authority for each place of the schema of a function (B4.5.1). -/
theorem Func.roots {g : Func Θ X} (hg : g.Formed) (n : Nat) : (rootIdx (g.frame.at n).toShape).length = g.parts.length := by
  rw [roots_count]
  have key : ∀ (l : List UnitShape) (n : Nat), (∀ s ∈ l, s.OneRoot) → (Func.joined n l).countP (fun e => e.1.isNone) = l.length := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons s l ih =>
      intro n h
      have h₁ := ((h s (.head _)).at 0).2.2
      rw [roots_count] at h₁
      unfold Func.joined
      rw [List.countP_append, ih _ fun s hs => h s (.tail _ hs), List.countP_map]
      have : ((fun e : Option Nat × Nat => e.1.isNone) ∘ fun e : Option Nat × Nat => (e.1.map (n + ·), e.2)) = fun e => e.1.isNone := by
        funext e; simp
      rw [this, h₁, List.length_cons, Nat.add_comm]
  exact key _ _ hg.2.2.2.1

section
variable {P : Program Θ Empty} {m : Mach} {HA HP : Nat → Prop} {O : Own} {K : List (Kont Θ Empty)} {c : Nat}

/-- The transition is the read of a pointer field, whose result can designate an authority that the request does not name (B6.3.5), the acquisition of a mutex, whose result designates the protected storage (S2 C16), or a pure operation whose result is a designation, which
can be a part that the request does not name (B1.4.2–5). -/
def Act.Follows : Act Θ Empty → Prop
  | .op _ (.core (.follow _ _ _)) _ _ _ => True
  | .op _ (.core (.mutex (.acquire _ _))) _ _ _ => True
  | .op _ (.core (.pure f vs)) _ _ _ => (Θ.pureFn f vs).designs ≠ []
  | _ => False

/-- A set of the identities of a state grows with it. -/
theorem shown_le {S S' : SC} (h : Counted S S') : (shown S HA HP).Le (shown S' HA HP) :=
  ⟨fun _ ha => ⟨Nat.lt_of_lt_of_le ha.1 h.auths, ha.2⟩, fun _ hp => ⟨Nat.lt_of_lt_of_le hp.1 h.places, hp.2⟩⟩

/-- The stored authorities show no hidden authority (B6.3.5), if none is stored: the places that they designate exist. -/
theorem open_free {S : SC} (hA : ∀ x l, HeldBy S x l → ¬ HA x) : Open S (shown S HA fun _ => False) := ⟨fun x l hx => by
  obtain ⟨y, hy, -⟩ := id hx
  exact ⟨⟨lt_of_getElem? hy, hA x l hx⟩, fun s q hq => ⟨(pointee_spec hy hq).1, id⟩⟩, fun _ _ _ h => ⟨h.1, id⟩⟩

/-- The stored authorities and the projections show nothing hidden (B1.4.2–5; B6.3.5), if a place with a hidden part is hidden, no hidden authority is stored, and no stored authority covers a leaf of a hidden place. -/
theorem open_shown {S : SC} (hw : WF3 S.flat) (hU : ∀ p q, HP q → partOf S.P q p → HP p) (hA : ∀ x l, HeldBy S x l → ¬ HA x)
    (hP : ∀ (x : Nat) (y : Authority) (p l : Nat), S.A[x]? = some y → y.active = true → y.origin ≠ none → HP p → l ∈ region S p → l ∉ y.footprint) : Open S (shown S HA HP) := .mk (parts := fun p q hp h => ⟨h.1, fun hq => hp.2 (hU p q hq h)⟩) fun x l hx => by
  obtain ⟨y, hy, ya, yo, -⟩ := id hx
  refine ⟨⟨lt_of_getElem? hy, hA x l hx⟩, fun s q hq => ?_⟩
  obtain ⟨hlt, -, h₂, -⟩ := pointee_spec hy hq
  obtain ⟨l', hl'⟩ := footprint_ne (P := S.P) (fun _ _ h => (WF3.parent_lt hw h).1) _ q (Nat.le_refl _) hlt
  exact ⟨hlt, fun hh => hP x y q l' hy ya yo hh hl' (h₂ l' hl')⟩

/-- One transition of a control that names shown identities only. -/
theorem ctl_step (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) {q q' : Ctl Θ Empty} (hq : σ.Q a.ctx = some q)
    (hq' : σ'.Q a.ctx = some q') (hb : q.phase.Begun) (hu : q.phase.User) (hS' : a.Follows → Open σ.st.S (shown σ.st.S HA HP)) (hi : q.Inside (shown σ.st.S HA HP) O K) :
    (q'.phase.Begun ∧ q'.Inside (shown σ'.st.S HA HP) O K) ∨ Crosses K q := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  cases h with
  | tau hq₀ ht =>
    cases Option.some.inj (hq₀.symm.trans hq)
    simp only [Act.ctx, Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
    subst hq'
    refine (tau_in ht hi).imp_left fun h => ⟨?_, h⟩
    rw [tauStep_phase ht]; exact hb
  | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hu; exact hu.elim
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core d =>
      replace hq' := (next_core hr hout (st := out.st)).symm.trans hq'
      obtain ⟨res, hs, -, -, -, -⟩ := hout
      split at hq'
      · cases hq'
      cases hq'
      have hres := hs.2.2.2.2.2
      rw [← hres]
      obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
      rcases hi.request hu hr with ⟨d', hd, hin⟩ | ⟨hx, -⟩ | ⟨t, ht, hd⟩
      · cases hd
        have hnew : PayIn (shown out.st.S HA HP) (result σ.st.S d o).2 := by
          have use : ((d.Inside (shown out.st.S HA HP)) ∨ ∃ pr ow s, d = .alloc pr ow s) → PayIn (shown out.st.S HA HP) (result σ.st.S d o).2 := fun h =>
            result_in h hpre o (fun b h₁ h₂ => ⟨by rw [hS]; exact h₂, fun hn =>
              absurd (hA b hn) (Nat.not_lt.2 h₁)⟩) (fun b h₁ h₂ => ⟨by rw [hS]; exact h₂, fun hn => absurd (hPl b hn) (Nat.not_lt.2 h₁)⟩) (fun h => by
              rcases h with ⟨_, _, _, e⟩ | ⟨mv, sh, e⟩
              · subst e; rw [hS]; exact hS' trivial
              · subst e
                have hP' : out.st.S.P = σ.st.S.P := by rw [hS]; simp only [effS]; split <;> rfl
                exact (hS' trivial).grow (shown_le hc).auth fun p => by unfold shown; dsimp only; rw [show out.st.S.P.length = σ.st.S.P.length by rw [hP']]) fun f vs e => by
              subst e
              by_cases hn : (Θ.pureFn f vs).designs = []
              · exact LVal.inside_iff.2 (by rw [hn]; exact nofun)
              · have h : (Demand.pure f vs : Demand Θ).Inside (shown out.st.S HA HP) := h.resolve_right nofun
                rw [hS] at h ⊢
                exact projects_in (hS' hn) h hs.2.1.2.2.2
          rcases hin with h | ⟨A, p, u, _, _, _, h⟩ | ⟨_, _, hd, _, _, _, -, -, -, hw, -, h⟩
          · exact use (.inl (h.mono (shown_le hc)))
          · refine use (.inr ?_)
            obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨t', -, rfl⟩ := Option.map_eq_some_iff.1 h
            exact ⟨_, _, _, rfl⟩
          · exact hw.1.result h _ _
        have key := done_in (P := P) (e := res.1) (res := res.2) hu hi (shown_le hc) (by rw [hres]; exact hnew) ?_ ?_
        · exact key.imp_left fun h => ⟨resumeDone_begun hu _ _, h⟩
        · intro A p u hcur hau a r hr' i hi'
          rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨A', p', u', d'', h, hau', hreq, hd⟩ |
            ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
          any_goals (rw [hcur] at h; cases h)
          rw [hau] at hau'; cases hau'; cases hd
          obtain ⟨t, -, hreq⟩ := Option.bind_eq_some_iff.1 hreq
          obtain ⟨t', -, rfl⟩ := Option.map_eq_some_iff.1 hreq
          rw [hres] at hr'; cases hr'
          refine ⟨?_, fun hn => absurd (hPl _ hn) (Nat.not_lt.2 (Nat.le_add_right ..))⟩
          show _ < out.st.S.P.length
          rw [hS]; show _ < (allocP (σ.st.S.view d) t'.2 (u.shape.at σ.st.S.P.length)).length
          rw [allocP, shapeP, List.length_append, List.length_map, List.length_range]
          simp only [List.length_map, LocalShape.toShape, UnitShape.at]
          exact Nat.add_lt_add_left hi' _
        · intro cl t hcur hent f a p hr'
          rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
            ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, hent', hd⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
          any_goals (rw [hcur] at h; cases h)
          rw [hent] at hent'; cases hent'; cases hd
          rw [hres] at hr'; cases hr'
          have hg := resolve_some (select_some.1 (entering_some.1 hent).1).2.1
          have he := enterEffC_effect hpre
          have hA' : out.st.S.A.length = σ.st.S.A.length + t.1.parts.length := by rw [hS, ← Func.roots hg.2.2.1]; exact he.auths
          have hP' : out.st.S.P.length = σ.st.S.P.length + t.1.frame.length := by
            rw [hS]; exact he.places.trans (by simp [UnitShape.at])
          exact ⟨hP _ hg.1, fun i hi => ⟨by show _ < out.st.S.A.length; rw [hA']; exact Nat.add_lt_add_left hi _, fun hn =>
            absurd (hA _ hn) (Nat.not_lt.2 (Nat.le_add_right ..))⟩, fun i hi => ⟨by show _ < out.st.S.P.length; rw [hP']; exact Nat.add_lt_add_left hi _, fun hn =>
            absurd (hPl _ hn) (Nat.not_lt.2 (Nat.le_add_right ..))⟩⟩
      · exact .inr hx
      · -- the delivery of the status of the entry
        cases hd
        have hcur : q.cur = .run .skip := ht.2.2.1
        have key := done_in (P := P) (e := res.1) (res := res.2) hu hi (shown_le hc) (by rw [hres]; exact nofun)
          (fun A p u h => by rw [hcur] at h; cases h) (fun cl t h => by rw [hcur] at h; cases h)
        exact key.imp_left fun h => ⟨resumeDone_begun hu _ _, h⟩

/-- **The controls of the other contexts do not change** (B1.1.3), except that a launch installs the one of the context that it creates (B7.3, B7.5). -/
theorem others_cases {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) {d : Nat} (hd : d ≠ a.ctx) :
    σ'.Q d = σ.Q d ∨ a.Launches ∧ d = σ.st.S.C.length ∧ ∃ q cl x t, σ.Q a.ctx = some q ∧ q.phase.User ∧ q.cur = .run (.launch cl x) ∧ P.launching q.env cl = some t ∧
      σ'.st.S.A.length = σ.st.S.A.length + t.1.parts.length ∧ σ'.st.S.P.length = σ.st.S.P.length + t.1.frame.length ∧
      σ'.Q d = some (t.1.launched σ.st.S.A.length σ.st.S.P.length t.2) := by
  cases h with
  | tau | complete => exact .inl (setAt_ne _ _ hd)
  | failed => exact (by assumption : Empty).elim
  | @op _ q₀ r o out hq hr _ hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      refine (next_others hr hout hd).imp id ?_
      rintro ⟨cl, x, t, hu, hc, ht, rfl, hdc, he⟩
      obtain ⟨res, hs, -⟩ := hout
      obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
      have hg := resolve_some (select_some.1 (launching_some.1 ht).1).2.1
      refine ⟨trivial, hdc, q₀, cl, x, t, hq, hu, hc, ht, ?_, ?_, he⟩
      · show out.st.S.A.length = _
        rw [hS, ← Func.roots hg.2.2.1]; exact launch_auths ..
      · show out.st.S.P.length = _
        rw [hS]; exact (launch_places ..).trans (by simp [UnitShape.at])

/-- `others_cases` for a transition that creates no context. -/
theorem others_same {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hn : ¬ a.Launches) :
    ∀ d, d ≠ a.ctx → σ'.Q d = σ.Q d := fun _ hd => (others_cases h hd).resolve_right fun h => hn h.1

/-- A context that has a control exists (B1.1.3). -/
theorem ControlLive.known {σ : Config (Ctl Θ Empty)} (hσ : ControlLive σ) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) : lifeOf σ.st.S c ≠ none :=
  lifeOf_ne_none.2 (Decidable.byContradiction fun h => not_live_of_ge (Nat.le_of_not_lt h) ((hσ c).1 (by rw [hq]; nofun)))

/-- An existing control of another context does not change (B1.1.3). -/
theorem others_kept {σ σ' : Config (Ctl Θ Empty)} (hσ : ControlLive σ) {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) {d : Nat} (hd : d ≠ a.ctx) {q : Ctl Θ Empty}
    (hq : σ.Q d = some q) : σ'.Q d = some q := by
  rcases others_cases h hd with e | ⟨-, e, -⟩
  · rw [e, hq]
  · exact absurd ((hσ d).1 (by rw [hq]; nofun)) (not_live_of_ge (Nat.le_of_eq e.symm))

/-- One transition of a control whose user code names shown identities only, in any phase after the boot. -/
theorem ctl_next (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) (hS' : a.Follows → Open σ.st.S (shown σ.st.S HA HP)) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q)
    (hi : q.phase.Begun ∧ (q.phase.User → q.Inside (shown σ.st.S HA HP) O K)) :
    (∀ q', σ'.Q a.ctx = some q' → q'.phase.Begun ∧ (q'.phase.User → q'.Inside (shown σ'.st.S HA HP) O K)) ∨ Crosses K q := by
  obtain ⟨hb, hi⟩ := hi
  by_cases hu : q.phase.User
  · by_cases hx : Crosses K q
    · exact .inr hx
    · refine .inl fun q' hq' => ?_
      obtain ⟨h₁, h₂⟩ := (ctl_step hP h hA hPl hq hq' hb hu hS' (hi hu)).resolve_right hx
      exact ⟨h₁, fun _ => h₂⟩
  · refine .inl fun q' hq' => ?_
    -- the epilogue of the entry
    have hphase : q.phase = .delivered ∨ q.phase = .returned ∨ q.phase = .completed := by
      cases hp : q.phase with
      | prep n => exact absurd hp (hb n)
      | entry | body => rw [hp] at hu; exact absurd trivial hu
      | delivered => exact .inl rfl
      | returned => exact .inr (.inl rfl)
      | completed => exact .inr (.inr rfl)
    cases h with
    | tau hq₀ ht =>
      cases Option.some.inj (hq₀.symm.trans hq)
      exact absurd (tauStep_iff.1 ht).1 hu
    | failed => exact (by assumption : Empty).elim
    | @op d q₀ r o out hq₀ hr _ hout =>
      cases Option.some.inj (hq₀.symm.trans hq)
      rcases hphase with e | e | e
      · -- the O7 that follows the delivery of a status
        rcases request_position hr with ⟨n, h, -⟩ | ⟨h, -⟩ | ⟨-, hcur, -, rfl⟩ | ⟨h, -⟩
        · exact absurd h (hb n)
        · rw [e] at h; cases h
        · have hself := (next_core hr hout (st := out.st)).symm.trans hq'
          obtain ⟨ph, env, pay, cur, k, n⟩ := q
          simp only at e hcur; subst e; subst hcur; cases hself
          exact ⟨fun _ h => (nomatch h), fun h => h.elim⟩
        · exact absurd h hu
      all_goals
        obtain ⟨ph, env, pay, cur, k, n⟩ := q
        simp only at e; subst e; cases hr
    | complete hq₀ hp =>
      cases Option.some.inj (hq₀.symm.trans hq)
      simp only [Act.ctx, Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      subst hq'
      exact ⟨fun _ h => (nomatch h), fun h => h.elim⟩

/-- **The control of a created context names shown identities only** if that of its creator does (B7.3; B4.5.1–3): what its creator gives it is shown, and its frame is new. -/
theorem born_in (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length)
    (hc : Counted σ.st.S σ'.st.S) {q : Ctl Θ Empty} (hi : q.Inside (shown σ.st.S HA HP) O K) {cl : Call} {x : Option Nat} (hcur : q.cur = .run (.launch cl x))
    {t : Func Θ Empty × Entering} (ht : P.launching q.env cl = some t) (hA' : σ'.st.S.A.length = σ.st.S.A.length + t.1.parts.length)
    (hP' : σ'.st.S.P.length = σ.st.S.P.length + t.1.frame.length) :
    (t.1.launched σ.st.S.A.length σ.st.S.P.length t.2 : Ctl Θ Empty).Inside (shown σ'.st.S HA HP) .none [] := by
  obtain ⟨h₁, h₂, -⟩ := launching_some.1 ht
  have hg := resolve_some (select_some.1 h₁).2.1
  obtain ⟨M, K', -, -, he, -, hin, -⟩ := hi
  rw [hcur] at hin
  exact Func.launched_in (R := shown σ'.st.S HA HP) hg.2.2.1 (hP _ hg.1)
    ⟨fun i hi => ⟨by show _ < σ'.st.S.A.length; rw [hA']; exact Nat.add_lt_add_left hi _, fun hn => absurd (hA _ hn) (Nat.not_lt.2 (Nat.le_add_right ..))⟩,
      fun i hi => ⟨by show _ < σ'.st.S.P.length; rw [hP']; exact Nat.add_lt_add_left hi _, fun hn => absurd (hPl _ hn) (Nat.not_lt.2 (Nat.le_add_right ..))⟩⟩
    ((Call.bound_in he hin.2 h₂).mono (shown_le hc))

/-- What a launch does to the contexts (S2 C4, C5): the new one is live, its stack is its initial frame, and it is attached to the current frame of its creator. -/
theorem launch_contexts {c : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (h : Succ c (.launch ps s vs : Demand Θ) st o w st') :
    st'.S.C = st.S.C ++ [⟨[st.S.nF], .live, (st.S.stk c).head?⟩] := by
  obtain ⟨-, -, -, hS⟩ := kout_ok h.1 h.2.2.1
  rw [hS]; exact launchEff_C _ _ _ _ _

/-- A transition that launches performs the C4 or the C5 of its context (B7.3, B7.5). -/
theorem launches_succ {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hl : a.Launches) :
    ∃ ps s vs o w, Succ a.ctx (.launch ps s vs : Demand Θ) σ.st o w σ'.st := by
  cases h with
  | tau | complete => exact hl.elim
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      obtain ⟨res, hs, -⟩ := hout
      cases dm <;> first | exact ⟨_, _, _, _, _, hs⟩ | exact hl.elim

/-- A transition that creates a context is that of a control at a launch (B7.3). -/
theorem launches_at {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) (hl : a.Launches) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) :
    q.phase.User ∧ ∃ cl x, q.cur = .run (.launch cl x) := by
  cases h with
  | tau | complete | trap | exhausted => exact hl.elim
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ _ =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core dm =>
      cases dm with
      | launch ps s vs =>
        rcases born_cases hr σ.st.S with ⟨-, h⟩ | ⟨cl, x, _, hu, hc, -⟩
        · exact absurd rfl (h ps s vs)
        · exact ⟨hu, cl, x, hc⟩
      | _ => exact hl.elim

/-- The transition is an operation of a mutex (B7.19–21). -/
def Act.Locks {X : Type} : Act Θ X → Prop
  | .op _ (.core (.mutex _)) _ _ _ => True
  | _ => False

/-- **Only the operations of a mutex change the administration** (B1.1.1–3; S2 C13, C16–C18). -/
theorem admin_step {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) (hn : ¬ a.Locks) : (sharedAt s).L = σ.st.L := by
  cases h with
  | tau | complete | trap | exhausted => rfl
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      obtain ⟨res, hs, -⟩ := hout
      refine hs.2.2.2.2.1.trans ?_
      cases dm <;> first | rfl | exact absurd trivial hn

/-- `admin_step` along a history that has none of these operations: the administration is the same in each of its states. -/
theorem admin_run {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') (hn : ∀ x ∈ h, ¬ x.2.Locks) :
    (∀ x ∈ h, x.1.st.L = (sharedAt s).L) ∧ (sharedAt s').L = (sharedAt s).L := by
  induction hr with
  | nil => exact ⟨nofun, rfl⟩
  | @cons σ a s₁ s₂ h hst hr ih =>
    have h₁ := admin_step hst (hn _ (.head _))
    obtain ⟨h₂, h₃⟩ := ih fun x hx => hn x (.tail _ hx)
    exact ⟨List.forall_mem_cons.2 ⟨rfl, fun x hx => (h₂ x hx).trans h₁⟩, h₃.trans h₁⟩

/-- The controls of the contexts other than `c` name shown identities only. -/
def OthersIn (R : IdSet) (c : Nat) (σ : Config (Ctl Θ Empty)) : Prop :=
  ∀ d, d ≠ c → ∀ q, σ.Q d = some q → q.phase.Begun ∧ (q.phase.User → q.Inside R .none [])

/-- **A control that names shown identities only derives nothing from a hidden authority** (B4.6.1; B6.3.5): neither its own heads, which are without result, nor the control of the units, the calls and the deliveries. -/
theorem Ctl.Inside.not_derives {S : SC} {q : Ctl Θ Empty} (hi : q.Inside (shown S HA HP) O K) (hu : q.phase.User) {d : Demand Θ} (hr : ControlFlow.request P q = some (.core d)) {b : Nat} (hb : HA b) : ¬ d.Derives b := by
  rcases hi.request hu hr with ⟨d', hd, h | ⟨_, _, u, -, -, -, h⟩ | ⟨_, _, hd', _, _, _, -, -, -, hw, -, h⟩⟩ | ⟨-, I, _, -, hd⟩ | ⟨t, -, hd⟩
  · cases hd
    cases d <;> first
      | exact id
      | exact h.elim
      | exact fun h' => h.1.1.2 (h' ▸ hb)
      | exact fun h' => h.1.2 (h' ▸ hb)
  · cases hd
    unfold UnitDecl.request at h
    obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact id
  · cases hd
    have hm := hw.1
    cases hd' <;> first | exact hm.elim | skip
    case readV | endV => obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact id
    case write | transfer | install =>
      obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, -, h⟩ := Option.map_eq_some_iff.1 h
      cases h; exact id
  · cases hd; unfold Invocation.request; split <;> exact id
  · cases hd; exact id

/-- What another context asks names shown identities only, but the delivery of the status of the entry (B5.9.1). -/
theorem OthersIn.asks {R : IdSet} {σ : Config (Ctl Θ Empty)} (h : OthersIn R c σ) {e : Nat} (he : e ≠ c) {q : Ctl Θ Empty} (hq : σ.Q e = some q)
    {d : Demand Θ} (hr : request P q = some (.core d)) : d.Inside R ∨ ∃ t : Delivery, d = .transfer t.a t.p t.r t.d := by
  obtain ⟨hb, hin⟩ := h e he q hq
  rcases request_position hr with ⟨n, hn, -⟩ | ⟨hp, -⟩ | ⟨-, -, -, h⟩ | ⟨hu, -⟩
  · exact absurd hn (hb n)
  all_goals first
    | (cases h; exact .inl trivial)
    | (have hu : q.phase.User := by first | exact hu | (rw [hp]; trivial)
       rcases (hin hu).request hu hr with ⟨d', hd, h | ⟨_, _, _, -, -, h, -⟩ | h⟩ | ⟨hx, -⟩ | ⟨t, -, h⟩
       · cases hd; exact .inl h
       · exact h.elim
       · exact (h.none fun _ h => h).elim
       · exact absurd rfl hx.1
       · cases h; exact .inr ⟨t.toDelivery, rfl⟩)

/-- Every transition keeps it, whatever its context. The control of a context that the followed one creates names what its creator gives it, which must be shown. -/
theorem others_step (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) (hS' : a.Follows → Open σ.st.S (shown σ.st.S HA HP)) (hi : OthersIn (shown σ.st.S HA HP) c σ)
    (hown : a.Launches → a.ctx = c → ∃ q O K, σ.Q c = some q ∧ q.Inside (shown σ.st.S HA HP) O K) :
    OthersIn (shown σ'.st.S HA HP) c σ' := by
  have hc := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have hle := shown_le (HA := HA) (HP := HP) hc
  intro d hdc q' hq'
  by_cases hda : d = a.ctx
  · subst hda
    obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases h with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    exact ((ctl_next hP h hA hPl hS' hq (hi _ hdc q hq)).resolve_right fun hx => hx.1 rfl) q' hq'
  · rcases others_cases h hda with e | ⟨hl, -, q, cl, x, t, hq, hu, hcur, ht, hA', hP', e⟩
    · rw [e] at hq'; exact (hi d hdc q' hq').imp_right fun h hu => (h hu).mono hle
    · rw [e] at hq'; cases hq'
      refine ⟨nofun, fun _ => ?_⟩
      by_cases hac : a.ctx = c
      · obtain ⟨q₁, O, K, hq₁, hin⟩ := hown hl hac
        rw [hac] at hq; cases Option.some.inj (hq₁.symm.trans hq)
        exact born_in hP hA hPl hc hin hcur ht hA' hP'
      · exact born_in hP hA hPl hc ((hi _ hac q hq).2 hu) hcur ht hA' hP'

/-- **Every transition keeps the hidden identities hidden** (B2.1.4, B4.5.1), whatever its context: what it creates is new. The followed
control, that of an existing context, goes on in the continuations below when the part of its plan is over. -/
theorem allIn_step (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) (hS' : a.Follows → Open σ.st.S (shown σ.st.S HA HP))
    (hi : AllIn (shown σ.st.S HA HP) c O K σ) (hk : lifeOf σ.st.S c ≠ none) :
    AllIn (shown σ'.st.S HA HP) c O K σ' ∨ a.ctx = c ∧ ∃ q, σ.Q c = some q ∧ Crosses K q := by
  have hle := shown_le (HA := HA) (HP := HP) (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have ho := others_step hP h hA hPl hS' hi.others fun hl hac => by
    subst hac
    obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases h with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    exact ⟨q, O, K, hq, (hi.own q hq).2 (launches_at h hl hq).1⟩
  by_cases hd : c = a.ctx
  · subst hd
    obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases h with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    rcases ctl_next hP h hA hPl hS' hq (hi.own q hq) with h₁ | hx
    · exact .inl ⟨h₁, ho⟩
    · exact .inr ⟨rfl, q, hq, hx⟩
  · refine .inl ⟨fun q' hq' => ?_, ho⟩
    rcases others_cases h hd with e | ⟨-, e, -⟩
    · rw [e] at hq'; exact (hi.own q' hq').imp_right fun h hu => (h hu).mono hle
    · exact absurd (lifeOf_ne_none.1 hk) (Nat.not_lt.2 (Nat.le_of_eq e.symm))

end

end Ern.ControlFlow
