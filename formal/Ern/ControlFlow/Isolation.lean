import Ern.ControlFlow.Protection

/-!
# What an exclusive right isolates (S1 §43, §50; B4.5.2–3, B4.6.3)

* `Sole`: an active authority of own mode `Modify`, held by a frame, from which no authority derives. On each leaf that it covers it is the only
  one with an effective mode (`sole_guards`), so a request of a context whose current frame is another one touches none of
  these leaves (`sole_untouched`), whatever the rights that it exercises, directly or through places;
* `Local`: a root place of a live frame with its root authority, without derivative. No step of any context changes it, unless it
  derives from its root authority (`local_step`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## An exclusive right without derivative -/

/-- `h` is the only right on the leaf `l` (S1 §43, §50): active, of own mode `Modify`, held by the frame `f`, and the origin of no authority. -/
structure Sole (S : SC) (h f l : Nat) : Prop where
  get : ∃ y, S.A[h]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ l ∈ y.footprint
  childless : Childless S h

/-- **No other authority has an effective mode on the leaf** (S1 §43, §50, §57): a derivative is excluded, an unrelated one would break I1, and an
ancestor has lost its mode to `h`. The leaf is usable, and `h` has its own mode there. -/
theorem sole_guards_base {S : SC} (hk : TransferPreserveAux.KBase S) {h f l : Nat} (hs : Sole S h f l) :
    S.flat.Usable l ∧ effective S.flat h l = some .modify ∧ ∀ b, b ≠ h → effective S.flat b l = none := by
  obtain ⟨⟨y, hy, ya, ym, -, yl⟩, hc⟩ := hs
  obtain ⟨-, hw, h1, -, -, hnd, -⟩ := hk
  refine ⟨Decidable.byContradiction fun hu => ?_, ?_, fun b hb => ?_⟩
  · obtain ⟨hl, hlf⟩ := hw.footprints h y hy l yl
    exact hnd h y hy ya l hu l (mem_footprint.2 ⟨hl, hlf, hl, .inl rfl⟩) yl
  · have : descModes S.flat h l = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by
      obtain ⟨j, z, -, -, -, hj, -⟩ := Access.mem_descModes.1 hm; exact hc.not_anc _ j (Nat.lt_succ_self j) hj
    unfold effective; rw [show S.flat.A[h]? = some y from hy]; simp [ya, yl, this, effOf, ym]
  · refine Classical.byContradiction fun hne => ?_
    obtain ⟨z, hz, za, zl, -⟩ := eff_present hne
    by_cases hba : b ∈ S.flat.ancs h
    · exact hne (suppresses hy ya ym yl hba)
    · have := (h1 h b y z l (Ne.symm hb) hy hz ya za yl zl (hc.not_anc _ b (Nat.lt_succ_self b)) hba).1
      rw [ym] at this; cases this

theorem sole_guards {S : SC} (hk : KInvCA S) {h f l : Nat} (hs : Sole S h f l) :
    S.flat.Usable l ∧ effective S.flat h l = some .modify ∧ ∀ b, b ≠ h → effective S.flat b l = none := sole_guards_base (base_of_inv hk) hs

/-- The right that a frame exercises over a place with this leaf is `h` itself, so this frame is the one that holds `h`: in the view of a context, or at a requesting frame (S1 §43; S2 C14). It holds between the phases of a creation too. -/
theorem Sole.exercised_at {S : SC} (hk : TransferPreserveAux.KBase S) {h f l : Nat} (hs : Sole S h f l) {t : S3} (ht : t.A = S.A) {b : Nat} {m : Mode} (he : t.ExercisableAt b m)
    (hl : effective S.flat b l ≠ none) : b = h ∧ t.top = f := by
  have hb : b = h := Decidable.byContradiction fun hne => hl ((sole_guards_base hk hs).2.2 b hne)
  refine ⟨hb, ?_⟩
  obtain ⟨⟨y, hy, -, -, yh, -⟩, -⟩ := hs
  subst hb
  cases he with
  | base hz _ _ hh => rw [ht] at hz; cases Option.some.inj (hz.symm.trans hy); rw [yh] at hh; cases hh; rfl
  | held hz _ _ hh => rw [ht] at hz; cases Option.some.inj (hz.symm.trans hy); rw [yh] at hh; cases hh

/-- `Sole.exercised_at` for the right that a context exercises: the frame that holds `h` is its current one. -/
theorem Sole.exercised {S : SC} (hk : KInvCA S) {h f l c : Nat} (hs : Sole S h f l) {b : Nat} {m : Mode} (he : (S.view c).ExercisableAt b m)
    (hl : effective S.flat b l ≠ none) : b = h ∧ (S.view c).top = f := hs.exercised_at (base_of_inv hk) (t := S.view c) rfl he hl

/-- **The leaf of an exclusive right is in no source of a creation by another frame** (S1 §43; B7.5; S2 C5, item 1). -/
theorem Sole.not_sent {k : K} {fin : S3} {c h f l : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, Sole S h f l → (S.view c).top ≠ f → ValTransfersPre k fin c S vs → TransferPreserveAux.KBase S →
    (∀ v ∈ vs, TransferPreserveAux.FrameOwned S.P v.2) → ∀ v ∈ vs, l ∉ region S v.1
  | v :: vs, S, hs, ht, ⟨hp, hrest⟩, hk, hown, w, hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact fun hl => let ⟨b, _, hb, hall⟩ := hp.srcRight; ht (hs.exercised_at hk (t := S.view c) rfl hb (allows_present (hall l hl))).2
    · have hlen : (transferEffC S c v.1 v.2).P.length = S.P.length := transfer_len (S.view c) v.1 v.2
      have hpar : parentOf (transferEffC S c v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view c) v.1 v.2
      have hget : ∀ j, (transferEffC S c v.1 v.2).A[j]? = (S.A[j]?).map fun (y : Authority) => if heldIn S.P v.1 y.holder then { y with holder := mvTo S.P v.1 v.2 y.holder } else y := fun j => transfer_A_get (S.view c) v.1 v.2 j
      have h' : Sole (transferEffC S c v.1 v.2) h f l := by
        obtain ⟨⟨y, hy, ya, ym, yh, yl⟩, hc⟩ := hs
        refine ⟨⟨y, ?_, ya, ym, yh, yl⟩, fun j z hz => ?_⟩
        · rw [hget, hy, Option.map_some, ite_eq_right (by rw [yh]; exact id)]
        · rw [hget] at hz
          obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
          have := hc j z₀ hz₀
          split <;> exact this
      have htop : ((transferEffC S c v.1 v.2).view c).top = (S.view c).top := by
        obtain ⟨t, r, htr⟩ := List.exists_cons_of_ne_nil (hk.1.nonempty c (SC.live_of_hasRight hp.srcRight))
        exact (SC.view_top (s := transferEffC S c v.1 v.2) (show (transferEffC S c v.1 v.2).stk c = _ from htr)).trans (SC.view_top htr).symm
      have := h'.not_sent (htop ▸ ht) hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) w hw
      unfold region at this ⊢
      rwa [footprint_congr hlen hpar] at this

/-- `Sole.not_sent` for the sources of a launch (B7.5). -/
theorem Sole.not_boarded {k : K} {S : SC} {c h f l : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} (hk : KInvCA S) (hs : Sole S h f l) (ht : (S.view c).top ≠ f)
    (hp : LaunchPre k S c ps ls vs) : ∀ v ∈ vs, l ∉ region (Placing S ls) v.1 := by
  intro v hv
  cases vs with
  | nil => cases hv
  | cons w vs =>
    have hp : SpawnValPre k S c ps ls (w :: vs) := hp
    obtain ⟨hb, hown⟩ := launch_base hk hp
    have hold : ∀ {j z}, (spawnCreate S c ls).A[j]? = some z → (∃ y, S.A[j]? = some y ∧ Upheld y z ∧ Rehoused y.holder z.holder) ∨ S.A.length ≤ j ∧ NewRoot S z := fun h =>
      (launch_auth (vs := []) h).imp (fun ⟨y, hy, k, h⟩ => ⟨y, hy, k, (h.resolve_left fun h => List.not_mem_nil h.1).2⟩) id
    have hstk : ((spawnCreate S c ls).view c).top = (S.view c).top := by
      have hc := hp.creatorLive
      have hlt : c < S.C.length := Nat.lt_of_not_le fun hge => hc (by unfold SC.stk; rw [List.getElem?_eq_none hge])
      have e : (spawnCreate S c ls).stk c = S.stk c := by rw [spawnCreate, PreservationAux.spawn_stk, ite_eq_left hlt]
      obtain ⟨t, r, htr⟩ := List.exists_cons_of_ne_nil hc
      rw [SC.view_top htr, SC.view_top (e.trans htr)]
    refine Sole.not_sent (h := h) (f := f) (S := spawnCreate S c ls) ?_ (hstk ▸ ht) hp.transfers hb hown v hv
    obtain ⟨⟨y, hy, ya, ym, yh, yl⟩, hc⟩ := hs
    obtain ⟨z, hz, k, hr⟩ := launch_auth_old (c := c) (ps := []) (ls := ls) (vs := []) hy
    have hr := (hr.resolve_left fun h => List.not_mem_nil h.1).2
    rw [yh] at hr
    refine ⟨⟨z, hz, k.active.trans ya, k.mode.trans ym, hr.frame, k.footprint ▸ yl⟩, fun j z' hz' => ?_⟩
    rcases hold hz' with ⟨y', hy', k', -⟩ | ⟨-, hn⟩
    · rw [k'.origin]; exact hc j y' hy'
    · rw [hn.origin]; nofun

/-- The controller of the mutex value that a request designates is the one of the authority that it guards (S2 C12). -/
theorem controller_of {L : MutexLayout} {S : SC} {v : Nat} {e : SyncEntry} (h : guardOf L S v = some e.guarded) : ControlOf L S e = controllerAt L S v := by
  obtain ⟨l, hs, hl⟩ := Option.bind_eq_some_iff.1 h
  have hl : HeldBy S e.guarded l := by have := List.find?_some hl; exact of_decide_eq_true this
  obtain ⟨y, hy, -, -, yh⟩ := hl
  have hp : parentOf S.P l = some v := by simpa using (List.mem_filter.1 (List.mem_of_getElem? hs)).2
  unfold ControlOf controllerAt
  rw [hy, Option.map_some, yh]
  dsimp only
  rw [hp]
  dsimp only
  exact ite_eq_left hs

/-- **Every operation of a mutex exercises a right over its controller** (S2 C13.11, C14.3, C17.4, C18.4): of the requesting frame, with a present effective mode there. -/
theorem mutex_reaches {c : Nat} {st : Shared} {op : MutexOp (Nat × Nat)} (hp : KPre c (.mutex op : Demand Θ) st) {l : Nat} (hl : controllerAt Θ.L st.S op.value.2 = some l) :
    ∃ (t : S3) (b : Nat) (m : Mode), t.A = st.S.A ∧ t.top = (st.S.view c).top ∧ t.ExercisableAt b m ∧ effective st.S.flat b l ≠ none := by
  have ctl : ∀ {i e}, lockAt Θ.L st.S st.L.reg op.value.2 = some i → st.L.reg[i]? = some e → CtrlRight Θ.L st.S e (st.S.view c).top → ∃ (t : S3) (b : Nat) (m : Mode), t.A = st.S.A ∧ t.top = (st.S.view c).top ∧ t.ExercisableAt b m ∧ effective st.S.flat b l ≠ none := by
    intro i e hi he hr
    obtain ⟨e', he', hg⟩ := lockAt_some hi
    cases Option.some.inj (he.symm.trans he')
    unfold CtrlRight at hr
    rw [controller_of hg, hl] at hr
    obtain ⟨b, -, hb, hb'⟩ := hr
    exact ⟨st.S.viewAt (st.S.view c).top, b, .observe, rfl, by simp [SC.viewAt, S3.top], hb, hb'⟩
  cases op with
  | create m =>
    simp only [KPre] at hp
    cases hg : guardOf Θ.L st.S m.2 with
    | none => rw [hg] at hp; exact hp.elim
    | some g =>
      rw [hg] at hp
      have hp : NewMutexPre Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g := hp
      have := hp.ctlRight
      rw [controller_of (e := ⟨g, none⟩) hg, show controllerAt Θ.L st.S m.2 = some l from hl] at this
      obtain ⟨b, -, hb, hb', -⟩ := this
      exact ⟨st.S.view c, b, .modify, rfl, rfl, hb, by rw [show effective st.S.flat b l = _ from hb']; nofun⟩
  | acquire m s =>
    simp only [KPre] at hp
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => rw [hi] at hp; exact hp.elim
    | some i => rw [hi] at hp; obtain ⟨e, he, -, hr, -⟩ := hp; exact ctl hi he hr
  | unlock m g =>
    simp only [KPre] at hp
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => rw [hi] at hp; exact hp.elim
    | some i => rw [hi] at hp; obtain ⟨⟨e, _, he, -, -, -, hr, -⟩, -⟩ := hp; exact ctl hi he hr
  | recover m =>
    simp only [KPre] at hp
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => rw [hi] at hp; exact hp.elim
    | some i => rw [hi] at hp; obtain ⟨e, he, -, -, -, hr⟩ := hp; exact ctl hi he hr

/-- **A request of another frame touches no leaf of an exclusive right** (S1 §43, §60–§75; B4.6.3), the O11 included, which needs a present mode:
every right that a touch requires would be `h`. No discipline is asked of this frame. -/
theorem sole_untouched {S : SC} {st : Shared} (hS : st.S = S) (hk : KInvCA S) {h f l c : Nat} (hs : Sole S h f l) {d : Demand Θ} (hp : KPre c d st)
    (ht : (S.view c).top ≠ f) : ¬ ActsOn S d l := by
  subst hS
  have right : ∀ {p}, HasRight (st.S.view c) .modify p → l ∉ region st.S p := fun ⟨b, _, hb, hall⟩ hl =>
    ht (hs.exercised hk hb (allows_present (hall l hl))).2
  cases d with
  | write a p vs => exact fun hl => ht (hs.exercised hk hp.exercisable (by rw [show effective st.S.flat a l = _ from hp.effectiveModify l hl]; nofun)).2
  | store a p ord vs => exact fun hl => ht (hs.exercised hk hp.o11.exercisable (hp.o11.effectivePresent l hl)).2
  | rmw a p ord f' args => exact fun hl => ht (hs.exercised hk (hp 0).o11.exercisable ((hp 0).o11.effectivePresent l hl)).2
  | cas a p sc fl q e n =>
    intro hl
    have hp := hp.2
    cases hu : unitOf (region st.S p) with
    | none => rw [hu] at hp; exact hp
    | some l' =>
      rw [hu] at hp
      have hl : l ∈ region st.S p := hl
      rw [unitOf_eq hu, List.mem_singleton] at hl
      exact ht (hs.exercised hk hp.read.exercisable (hp.read.effectivePresent l (by rw [hl]; exact .head _))).2
  | endV p => exact right hp.right
  | pin a p => exact right hp.right
  | install x a p => exact right hp.right
  | transfer a src a' dst => exact fun hl => hl.elim (right hp.srcRight) (right hp.dstRight)
  | launch ps s vs => exact fun ⟨v, hv, hl⟩ => hs.not_boarded hk ht hp v hv hl
  | _ => exact id

/-- **A request of another frame operates on no mutex whose controller is under an exclusive right** (S2 C13.11, C14.3; S1 §43). -/
theorem sole_controller {st : Shared} (hk : KInvCA st.S) {h f l c : Nat} (hs : Sole st.S h f l) {op : MutexOp (Nat × Nat)} (hp : KPre c (.mutex op : Demand Θ) st)
    (ht : (st.S.view c).top ≠ f) : controllerAt Θ.L st.S op.value.2 ≠ some l := fun hl => by
  obtain ⟨t, b, m, hA, htop, hb, hb'⟩ := mutex_reaches hp hl
  exact ht (htop.symm.trans (hs.exercised_at (base_of_inv hk) hA hb hb').2)

/-! ## A root place of a live frame -/

/-- `x` is a root place of the frame `f`, alive, and `a` is its root authority, active, with its own mode on all of its leaves and the origin of
no authority (S1 §40, §49.7; B4.5.1, B4.5.3). -/
structure Local (S : SC) (f a x : Nat) : Prop where
  place : ∃ pl, S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f
  alive : S.dead x = false
  root : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.origin = none ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l, l ∈ y.footprint ↔ l ∈ region S x
  childless : Childless S a

/-- The same without the condition on the derivatives: a place of a live frame with its root authority, from which the plan of the frame may derive others
(B4.5.1). -/
structure Lodged (S : SC) (f a x : Nat) : Prop where
  place : ∃ pl, S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f
  alive : S.dead x = false
  root : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.origin = none ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l, l ∈ y.footprint ↔ l ∈ region S x

section
variable {S : SC} {f a x : Nat}

theorem Local.lodged (h : Local S f a x) : Lodged S f a x := ⟨h.place, h.alive, h.root⟩

theorem Lodged.lt (h : Lodged S f a x) : x < S.P.length := by obtain ⟨pl, h, -⟩ := h.place; exact lt_of_getElem? h

theorem Lodged.usable (h : Lodged S f a x) (hf : f ∈ S.frames) : S.flat.Usable x := by
  obtain ⟨pl, h₁, -, h₂⟩ := h.place; exact .frame h₁ h.alive h₂ hf

theorem Local.lt (h : Local S f a x) : x < S.P.length := by obtain ⟨pl, h, -⟩ := h.place; exact lt_of_getElem? h

theorem Local.usable (h : Local S f a x) (hf : f ∈ S.frames) : S.flat.Usable x := by
  obtain ⟨pl, h₁, -, h₂⟩ := h.place; exact .frame h₁ h.alive h₂ hf

theorem Local.sole (h : Local S f a x) {l : Nat} (hl : l ∈ region S x) : Sole S a f l := by
  obtain ⟨y, hy, ya, -, ym, yh, yl⟩ := h.root
  exact ⟨⟨y, hy, ya, ym, yh, (yl l).2 hl⟩, h.childless⟩

/-- No active authority but the root one covers a leaf of the place (S1 §50): a stored authority, which is derived, covers none (B6.3.5). -/
theorem Local.clear (hk : KInvCA S) (h : Local S f a x) {j : Nat} {y : Authority} (hy : S.A[j]? = some y) (ya : y.active = true) (yo : y.origin ≠ none) {l : Nat} (hl : l ∈ region S x) : l ∉ y.footprint := fun yl => by
  obtain ⟨⟨z, hz, za, zm, -, zl⟩, hc⟩ := h.sole hl
  obtain ⟨z', hz', -, zo, -⟩ := h.root
  cases Option.some.inj (hz.symm.trans hz')
  have hj : a ≠ j := fun e => by subst e; cases Option.some.inj (hz.symm.trans hy); exact yo zo
  have hanc : j ∉ S.flat.ancs a := by
    rw [S3.ancs, chain_none (by simp [S3.org, SC.flat, hz, zo])]; exact List.not_mem_nil
  have := (hk.1.2.1.1.1 a j z y l hj hz hy za ya zl yl (hc.not_anc _ j (Nat.lt_succ_self j)) hanc).1
  rw [zm] at this; cases this

/-- The frame exercises `Modify` over the place through its root authority when it is the current one (S1 §43): on the first entry, and again after
each nested call. -/
theorem Local.right (h : Local S f a x) (hk : KInvCA S) {c : Nat} (ht : (S.view c).top = f) :
    (S.view c).ExercisableAt a .modify ∧ (∀ l ∈ region S x, effective S.flat a l = some .modify) ∧ HasRight (S.view c) .modify x := by
  obtain ⟨y, hy, ya, -, ym, yh, -⟩ := h.root
  have he : (S.view c).ExercisableAt a .modify := .base hy ya (by rw [ym]; decide) (by rw [yh, ht])
  have hm : ∀ l ∈ region S x, effective S.flat a l = some .modify := fun l hl => (sole_guards hk (h.sole hl)).2.1
  exact ⟨he, hm, a, List.mem_range.2 (lt_of_getElem? hy), he, fun l hl => by rw [show effective (S.view c) a l = _ from hm l hl]; decide⟩

/-- The grant that a legal unlock ends is a derived authority (S2 C17.2; S1 §62). -/
theorem unlock_derived {c : Nat} {st : Shared} {v g : Nat × Nat} (hp : KPre c (.mutex (.unlock v g) : Demand Θ) st) : OptP (st.S.A[g.1]?) (fun z => z.origin ≠ none) False := by
  simp only [KPre] at hp
  cases hi : lockAt Θ.L st.S st.L.reg v.2 with
  | none => rw [hi] at hp; exact hp.elim
  | some i =>
    rw [hi] at hp
    obtain ⟨⟨e, g', he, -, hg', hr, -⟩, hg⟩ := hp
    rw [he] at hg
    cases Option.some.inj (hg'.symm.trans hg)
    exact hr.derived

/-- **A root place of a live frame goes through every step** (S1 §60–§75; B4.5.1, B4.5.3), whatever its context: it is owned by the frame, so the end of no other
storage ends it, and its root authority is neither yielded, nor stored, nor released. -/
theorem lodged_step {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st')
    (h : Lodged st.S f a x) (hf : f ∈ st'.S.frames) : Lodged st'.S f a x := by
  have hx := h.lt
  have hreg := succ_region hk hs hx
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨⟨pl, hpl, hpp, hpo⟩, hal, ⟨y, hy, ya, yo, ym, yh, yl⟩⟩ := h
  have hlt := lt_of_getElem? hy
  have hw : WF3 st.S.flat := hk.1.1.2
  have hfl : f ∈ st.S.frames := by have := hw.holders a y hy ya; rw [yh] at this; exact this
  have mk : (∃ pl, st'.S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f) → st'.S.dead x = false → st'.S.A[a]? = some y → Lodged st'.S f a x :=
    fun h₁ h₂ h₃ => ⟨h₁, h₂, ⟨y, h₃, ya, yo, ym, yh, fun l => (yl l).trans (hreg l).symm⟩⟩
  have hroot : RootPlace st.S.P x := ⟨hx, by simp [parentOf, hpl, hpp]⟩
  have cleaned : ∀ (t : S3), st.S.Live c → t.F = (st.S.view c).F → (if HolderLive t y.holder then y else { y with active := false }) = y :=
    fun t hl hF => by
      refine ite_eq_left ?_
      rw [yh]; show f ∈ t.F; rw [hF]; exact (SC.mem_view_F hl).2 hfl
  have derived : ∀ {b : Nat}, OptP (st.S.A[b]?) (fun z => z.origin ≠ none) False → b ≠ a := fun hb e => by
    rw [e, hy] at hb; exact hb yo
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → st'.S = enterEffC st.S c ps ls₀ → Lodged st'.S f a x := by
    intro ps ls₀ hpre e
    have he := enterEffC_effect hpre
    rw [← e] at he
    refine mk ⟨pl, by rw [e]; exact (enterP_lt (s := st.S.view c) hx).trans hpl, hpp, hpo⟩ (by rw [e]; exact (ite_eq_right (Nat.not_le.2 hx)).trans hal) ?_
    rw [he.others a hlt fun hm => ?_]
    · exact hy
    · have := hpre.params a hm
      rw [show (st.S.view c).A[a]? = some y from hy] at this; exact this.2.2 yo
  have left : ∀ {S' : SC} {p : Nat}, st.S.stk c ≠ [] → ReparentAux.Pop st.S S' c ((st.S.stk c).headD 0) p → st'.S = S' → st'.S.A = (exitEff (st.S.view c)).A → st'.S.A[a]? = some y := fun hl hp e hA => by
    rw [hA, exit_A_get, show (st.S.view c).A[a]? = some y from hy, Option.map_some]
    unfold exitG
    rw [ite_eq_left (leave_survives hk hl hp hy ya yh (e ▸ hf)), yo]
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin =>
    exact mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) (by rw [hS]; exact hy)
  | cas =>
    refine mk ⟨pl, ?_, hpp, hpo⟩ ?_ ?_ <;> rw [hS] <;> cases o <;> first | exact hpl | exact hal | exact hy | (rename_i b; cases b <;> first | exact hpl | exact hal | exact hy)
  | derive | split | bootDerive =>
    exact mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) (by rw [hS]; exact (List.getElem?_append_left hlt).trans hy)
  | alloc pr ow s =>
    exact mk ⟨pl, by rw [hS]; exact (Alloc.allocP_lt (s := st.S.view c) hx).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (ite_eq_right (Nat.not_le.2 hx)).trans hal)
      (by rw [hS]; exact (List.getElem?_append_left hlt).trans hy)
  | release b =>
    have hb : b ≠ a := derived hpre.derived
    have e : (releaseEff (st.S.view c) b).P = st.S.P ∧ (releaseEff (st.S.view c) b).dead = st.S.dead := by unfold releaseEff; split <;> exact ⟨rfl, rfl⟩
    refine mk ⟨pl, by rw [hS]; exact (congrArg (·[x]?) e.1).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (congrFun e.2 x).trans hal) ?_
    rw [hS]; show (releaseEff (st.S.view c) b).A[a]? = _
    unfold releaseEff; split
    · exact (List.getElem?_set_ne hb).trans hy
    · exact hy
  | install b b' p =>
    have hb : b ≠ a := derived (by
      have := hpre.derivedHeld
      unfold OptP at this ⊢
      rw [show (st.S.view c).A[b]? = st.S.A[b]? from rfl] at this
      split at this
      · exact this.2.1
      · exact this)
    have e : (storeEff (st.S.view c) b p).P = st.S.P ∧ (storeEff (st.S.view c) b p).dead = st.S.dead := by unfold storeEff; split <;> exact ⟨rfl, rfl⟩
    refine mk ⟨pl, by rw [hS]; exact (congrArg (·[x]?) e.1).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (congrFun e.2 x).trans hal) ?_
    rw [hS]; show (storeEff (st.S.view c) b p).A[a]? = _
    unfold storeEff; split
    · exact (List.getElem?_set_ne hb).trans hy
    · exact hy
  | transfer b src b' dst =>
    refine mk ⟨pl, ?_, hpp, hpo⟩ (by rw [hS]; exact hal) ?_
    · rw [hS]; show (transferEff (st.S.view c) src dst).P[x]? = _
      rw [transfer_P_get, show (st.S.view c).P[x]? = some pl from hpl, Option.map_some, ite_eq_right (by rw [hpo]; exact id)]
    · rw [hS]; show (st.S.A.map _)[a]? = _
      rw [List.getElem?_map, hy, Option.map_some, ite_eq_right (by rw [yh]; exact id)]
  | endV p =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ ?_ ?_
    · rw [hS]; show (st.S.dead x || decide (OwnedIn st.S.P p x)) = false
      rw [hal]; simpa using frame_owned_apart hpl hpo
    · rw [hS]; show ((st.S.A.map _).map _)[a]? = _
      rw [List.getElem?_map, List.getElem?_map, hy]
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (show ¬ heldIn (st.S.view c).P p y.holder by rw [yh]; exact id)]
      exact cleaned (endUseS (st.S.view c) p) hl rfl
  | free p b =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    have hpx : p ≠ x := fun e => by
      have := hpre.ownedRoot
      unfold OwnedRoot at this
      rw [e, show (st.S.view c).P[x]? = some pl from hpl] at this
      have := this.2; rw [hpo] at this; cases this
    have hproot : RootPlace st.S.P p := by
      have := hpre.ownedRoot
      unfold OwnedRoot at this
      cases hp : (st.S.view c).P[p]? with
      | none => rw [hp] at this; exact this.elim
      | some q => rw [hp] at this; exact ⟨lt_of_getElem? hp, by simp [parentOf, show st.S.P[p]? = some q from hp, this.1]⟩
    have hno : ∀ q, partOf st.S.P q x → ¬ FreedPlace st.S.P p q := fun q hq hfr => by
      rcases hfr with h' | h'
      · exact hpx (rootOf_unique hproot hroot h' hq)
      · obtain ⟨plq, plx, h₁, h₂, h₃⟩ := hw.ownerOf hq
        rw [show st.S.flat.P[x]? = some pl from hpl] at h₂; cases h₂
        exact frame_owned_apart h₁ (h₃.trans hpo) h'
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ ?_ ?_
    · rw [hS]; show (st.S.dead x || decide (FreedPlace st.S.P p x)) = false
      rw [hal]; simpa using hno x ⟨hx, .inl rfl⟩
    · rw [hS]; show ((st.S.A.map _).map _)[a]? = _
      rw [List.getElem?_map, List.getElem?_map, hy]
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (show ¬ ((∃ l ∈ y.footprint, FreedPlace (st.S.view c).P p l) ∨ heldIn (st.S.view c).P p y.holder) from ?_)]
      · exact cleaned (freeS (st.S.view c) p) hl rfl
      · rintro (⟨l, hl, hfr⟩ | h')
        · exact hno l (mem_footprint.1 ((yl l).1 hl)).2.2 hfr
        · rw [yh] at h'; exact h'
  | bootEnter ps ls₀ => exact entered hpre hS
  | enter ps s => exact entered hpre hS
  | launch ps s vs =>
    obtain ⟨h₁, h₂⟩ := launch_owned (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hpl hpo
    refine mk ⟨pl, by rw [hS]; exact h₁, hpp, hpo⟩ (by rw [hS]; exact h₂.trans hal) ?_
    obtain ⟨z, hz, k, hr⟩ := launch_auth_old (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
    have hr := (hr.resolve_left fun h => by have := LaunchPre.params hpre a h.1; rw [hy] at this; exact this.2.2 yo).2
    rw [yh] at hr
    have e₅ := hr.frame
    have : z = y := by
      obtain ⟨m₁, o₁, f₁, h₁, a₁⟩ := z
      obtain ⟨m₂, o₂, f₂, h₂, a₂⟩ := y
      obtain ⟨e₁, e₂, e₃, e₄⟩ := k
      simp only at e₁ e₂ e₃ e₄ e₅ yh; subst e₁ e₂ e₃ e₄ e₅ yh; rfl
    rw [hS]; exact this ▸ hz
  | mutex op =>
    cases op with
    | create | recover => exact mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) (by rw [hS]; exact hy)
    | acquire m s =>
      refine mk ⟨pl, ?_, hpp, hpo⟩ ?_ ?_ <;> rw [hS] <;> simp only [effS] <;> split <;> first | exact hpl | exact hal | exact hy | exact (List.getElem?_append_left hlt).trans hy
    | unlock m g =>
      have hb : g.1 ≠ a := derived (unlock_derived hpre)
      have e : (releaseEff (st.S.view c) g.1).P = st.S.P ∧ (releaseEff (st.S.view c) g.1).dead = st.S.dead := by unfold releaseEff; split <;> exact ⟨rfl, rfl⟩
      refine mk ⟨pl, by rw [hS]; exact (congrArg (·[x]?) e.1).trans hpl, hpp, hpo⟩ (by rw [hS]; exact (congrFun e.2 x).trans hal) ?_
      rw [hS]; show (releaseEff (st.S.view c) g.1).A[a]? = _
      unfold releaseEff; split
      · exact (List.getElem?_set_ne hb).trans hy
      · exact hy
  | finish =>
    have hpar : st.S.ctxParent c ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) ?_
    exact left (fun e => by have := hpre.initialOnly; rw [e] at this; cases this) (termEffC_pop hk.1.1.1.nodup hpre.initialOnly hpar) hS (by rw [hS]; rfl)
  | bootExit | exit =>
    refine mk ⟨pl, by rw [hS]; exact hpl, hpp, hpo⟩ (by rw [hS]; exact hal) ?_
    exact left (fun e => hpre.hasCaller (by rw [e]; rfl)) (exitEffC_pop hk.1.1.1.nodup hpre.hasCaller) hS (by rw [hS]; rfl)

/-- The same place, with no derivative of its root authority, unless the step derives one from it. -/
theorem local_step {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st')
    (h : Local st.S f a x) (hn : ¬ d.Derives a) (hf : f ∈ st'.S.frames) : Local st'.S f a x :=
  have h' := lodged_step hk hs h.lodged hf
  ⟨h'.place, h'.alive, h'.root, childless_step hs h.childless hn fun _ _ _ hg => by
    obtain ⟨l, y, hy, -, -, yh⟩ := guardOf_stored hg
    obtain ⟨z, hz, -, -, -, zh, -⟩ := h.root
    cases Option.some.inj (hy.symm.trans hz); rw [yh] at zh; cases zh⟩

end

end Ern.ControlFlow
