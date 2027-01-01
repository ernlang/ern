import Ern.Corpus.ControlFlowItems

/-!
# Control flow corpus: states with ended units (test module)

The states of `ControlFlowQuiet` have no storage that a place owns. Here a unit can have ended: its place is dead, and its root authority is inactive (S1 §70). So a function with an automatic unit can be verified for each state of its caller, that which a previous call
has left included (B2.1.4–5; B4.3; B5.6.1).

* `Rested`: no active authority is stored, no live place is owned by a place, and there is neither dependency nor pin;
* `Near`: what the state of an activation has in common with the state before its O6, whether a unit is live or not; `Clear`: no unit is live;
* `near_enter`, `near_step`, `near_exit_legal`, `left_exit`: the entry, an operation and the exit of an activation;
* `unit_legal`, `unit_opened`, `free_legal`, `unit_closed`: the O14 and the O13 of a unit of one leaf, whose root authority is held by its owner (B2.1.4);
* `Left`: the public effect of a completed call.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Crossed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow
open Quiet (Cell Grip local_grip grip_enter cell_enter same_leaf hxfer_leaf root_alone live_of_top usable_view succ_kernel)
open Items (Θc ordinary unsynced)

/-! ## The states -/

/-- The kernel invariants, an empty library, and neither dependency nor pin. -/
structure Tidy (st : Shared) : Prop where
  kernel : KInvCA st.S
  lib : st.L = ⟨[], []⟩
  deps : ∀ q, st.S.D q = []
  pins : st.S.pins = []

/-- Each active authority is held by a frame, and each live place is owned by a frame; an inactive one names an existing place. -/
structure Rested (st : Shared) : Prop extends Tidy st where
  held : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → y.active = true → ∃ g, y.holder = .frame g
  owned : ∀ (q : Nat) (pl : Place), st.S.P[q]? = some pl → st.S.dead q = false → ∃ g, pl.owner = .frame g
  bound : ∀ (j : Nat) (y : Authority) (q : Nat), st.S.A[j]? = some y → y.holder = .place q → q < st.S.P.length

theorem Tidy.pin {st : Shared} (h : Tidy st) (l : Nat) : st.S.flat.pin l = false := by
  unfold S3.pin; rw [show st.S.flat.pins = [] from h.pins]; rfl

theorem usable_alive {s : S3} {q : Nat} (h : s.Usable q) : s.dead q = false := by cases h <;> assumption

theorem Rested.usable {st : Shared} (h : Rested st) {q : Nat} : st.S.flat.Usable q ↔ ∃ pl g, st.S.P[q]? = some pl ∧ st.S.dead q = false ∧ pl.owner = .frame g ∧ g ∈ st.S.frames := by
  constructor
  · intro hu
    cases hu with
    | frame h₁ h₂ h₃ h₄ => exact ⟨_, _, h₁, h₂, h₃, h₄⟩
    | place h₁ h₂ h₃ _ => obtain ⟨g, hg⟩ := h.owned _ _ h₁ h₂; rw [hg] at h₃; cases h₃
  · rintro ⟨pl, g, h₁, h₂, h₃, h₄⟩; exact .frame h₁ h₂ h₃ h₄

section
variable {st₀ st st' : Shared} {c f a p : Nat} {m : Mode} {d : Demand Θc} {o : Obs} {w : Edge × Option LVal} {ps : List Nat} {T : Nat → Prop}

/-! ## The requests of a frame -/

theorem read_legal (hs : Tidy st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a m p) (hi : st.S.I p = .init) (hv : OptP (st.V p) (· < 100) False) : Legal c (.readV a p : Demand Θc) st := by
  have hu := h.usable hs.kernel hc
  have hpre : KPre c (.readV a p : Demand Θc) st := by
    refine ⟨fun l hl => ⟨p, List.mem_range.2 hc.lt, usable_view ht hf hu, hl⟩, fun l hl => by rw [hc.mem.1 hl]; exact hi, h.exercised ht (by cases m <;> decide), fun l hl => ?_, fun l _ q _ _ x hx => ?_⟩
    · rw [hc.mem.1 hl, show effective (st.S.view c) a p = _ from h.eff hs.kernel]; nofun
    · rw [show (st.S.view c).D q = [] from hs.deps q] at hx; cases hx
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hu, fun l _ hsy => absurd hsy (unsynced l), fun l _ hat => absurd hat (ordinary l).1, fun l hl _ => by rw [hc.mem.1 hl]; exact hv⟩

/-- An O10 on a leaf that the frame holds exclusively, and on which no authority is stored. -/
theorem write_legal (hs : Tidy st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a .modify p) {v : Nat} (hv : v < 100)
    (hh : ∀ (b : Nat) (y : Authority), st.S.A[b]? = some y → y.active = true → y.holder ≠ .place p) : Legal c (.write a p [v] : Demand Θc) st := by
  have hu := h.usable hs.kernel hc
  have hpre : KPre c (.write a p [v] : Demand Θc) st := by
    refine ⟨fun l hl => ⟨p, List.mem_range.2 hc.lt, usable_view ht hf hu, hl⟩, h.exercised ht (by decide), fun l hl => ?_, fun l hl b _ hb => ?_, fun l _ q _ _ x hx => ?_⟩
    · rw [hc.mem.1 hl]; exact h.eff hs.kernel
    · rw [hc.mem.1 hl]; exact h.alone hs.kernel hb
    · rw [show (st.S.view c).D q = [] from hs.deps q] at hx; cases hx
  refine ⟨hpre, encap_of_no_entry hs.lib hpre, hu, fun l _ hs' => absurd hs' (unsynced l), by rw [show region st.S p = [p] from hc]; rfl, fun l hl v' h' => ?_, ?_⟩
  · rw [show region st.S p = [p] from hc] at h'
    rw [hc.mem.1 hl] at h'
    simp [assoc] at h'; exact h' ▸ hv
  · intro l hl _ b _ hb
    obtain ⟨y, hy, ya, -, yh⟩ := hb
    rw [hc.mem.1 hl] at yh
    exact absurd yh (hh b y hy ya)

theorem derive_legal (hs : Tidy st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a m p) {m' : Mode} (hm : m'.le m) : Legal c (.derive a p m' : Demand Θc) st := by
  have hk := hs.kernel
  have hu := h.usable hk hc
  obtain ⟨y, hy, ya, ym, yh, yp⟩ := h.get
  have hact : st.S.flat.Active a := ⟨y, hy, ya⟩
  have hpre : KPre c (.derive a p m' : Demand Θc) st := by
    refine ⟨hact, h.exercised ht hm, I2.ancs_active hk.1.2.1.1.2.1 hact, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun b hb => ?_, ?_⟩
    · rw [hc.mem.1 hl]; exact ⟨hc.lt, hc.leaf⟩
    · rw [hc.mem.1 hl]; unfold S3.afp; rw [show (st.S.view c).A[a]? = some y from hy]; exact yp
    · rw [hc.mem.1 hl, show effective (st.S.view c) a p = _ from h.eff hk]; exact hm
    · show OptP (st.S.A[b]?) _ True
      cases hz : st.S.A[b]? with
      | none => trivial
      | some z =>
        intro za hna ⟨l, hl, zl⟩
        rw [hc.mem.1 hl] at zl
        have hne : b ≠ a := fun e => hna (e ▸ .head _)
        obtain ⟨h₁, h₂⟩ := hk.1.2.1.1.1 b a z y p hne hz hy za ya zl yp (fun h' => hna (.tail _ h')) (h.clear hk (b + 1) b z (Nat.lt_succ_self _) hz za)
        rw [ym] at h₂; subst h₂
        exact ⟨h₁, by cases m' <;> simp_all [Mode.le]⟩
    · rw [ht]; exact (SC.mem_view_F (live_of_top ht hf)).2 hf
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hu⟩

/-! ## An activation -/

/-- What a state has in common with the state `st₀` before the O6 of the current activation of `c`, which has yielded `ps` (B4.3, "Prefix effects"; B4.6.3), a live unit of the activation included. The leaves outside `T` keep their initialization and their content. -/
structure Near (st₀ : Shared) (c : Nat) (ps : List Nat) (T : Nat → Prop) (st : Shared) : Prop where
  tidy : Tidy st
  stack : st.S.stk c = st₀.S.nF :: st₀.S.stk c
  others : ∀ d, d ≠ c → st.S.stk d = st₀.S.stk d
  next : st₀.S.nF < st.S.nF
  grown : Extends st₀.S.P st.S.P
  places : ∀ q < st₀.S.P.length, st.S.P[q]? = st₀.S.P[q]?
  dead : ∀ q < st₀.S.P.length, st.S.dead q = st₀.S.dead q
  auths : st₀.S.A.length ≤ st.S.A.length
  old : ∀ j < st₀.S.A.length, j ∉ ps → st.S.A[j]? = st₀.S.A[j]?
  ceded : ∀ j ∈ ps, ∃ y, st₀.S.A[j]? = some y ∧ st.S.A[j]? = some { y with holder := .frame st₀.S.nF }
  origins : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st.S.A[j]? = some y → ∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o
  cells : ∀ l < st₀.S.P.length, isLeaf st₀.S.P l → st₀.S.flat.Usable l → ¬ T l → st.S.I l = st₀.S.I l ∧ st.V l = st₀.V l

/-- No unit of the activation is live: its new places that are not dead, and its new active authorities, are those of its frame. -/
structure Clear (st₀ st : Shared) : Prop where
  fresh : ∀ (q : Nat) (pl : Place), st₀.S.P.length ≤ q → st.S.P[q]? = some pl → st.S.dead q = false → pl.owner = .frame st₀.S.nF
  news : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st.S.A[j]? = some y → y.active = true → y.holder = .frame st₀.S.nF
  bound : ∀ (j : Nat) (y : Authority) (q : Nat), st₀.S.A.length ≤ j → st.S.A[j]? = some y → y.holder = .place q → q < st.S.P.length

theorem Near.frames (h : Near st₀ c ps T st) {g : Nat} : g ∈ st.S.frames ↔ g = st₀.S.nF ∨ g ∈ st₀.S.frames := by
  rw [SC.mem_frames, SC.mem_frames]
  constructor
  · rintro ⟨d, hd⟩
    by_cases hc : d = c
    · subst hc; rw [h.stack] at hd
      rcases List.mem_cons.1 hd with h | h
      · exact .inl h
      · exact .inr ⟨_, h⟩
    · rw [h.others d hc] at hd; exact .inr ⟨d, hd⟩
  · rintro (rfl | ⟨d, hd⟩)
    · exact ⟨c, by rw [h.stack]; exact .head _⟩
    · by_cases hc : d = c
      · subst hc; exact ⟨d, by rw [h.stack]; exact .tail _ hd⟩
      · exact ⟨d, by rw [h.others d hc]; exact hd⟩

theorem Near.top (h : Near st₀ c ps T st) : (st.S.view c).top = st₀.S.nF := SC.view_top h.stack
theorem Near.inFrames (h : Near st₀ c ps T st) : st₀.S.nF ∈ st.S.frames := h.frames.2 (.inl rfl)

/-- A place of the caller that was usable is usable. -/
theorem Near.usable (h : Near st₀ c ps T st) (h₀ : Rested st₀) {q : Nat} (hu : st₀.S.flat.Usable q) : st.S.flat.Usable q := by
  obtain ⟨pl, g, h₁, h₂, h₃, h₄⟩ := h₀.usable.1 hu
  have hq := lt_of_getElem? h₁
  exact .frame (show st.S.P[q]? = some pl by rw [h.places q hq]; exact h₁) (show st.S.dead q = false by rw [h.dead q hq]; exact h₂) h₃ (h.frames.2 (.inr h₄))

/-- Outside a unit the state is at rest. -/
theorem Near.rested (h : Near st₀ c ps T st) (hc : Clear st₀ st) (h₀ : Rested st₀) : Rested st := by
  refine ⟨h.tidy, fun j y hy ya => ?_, fun q pl hq hd => ?_, fun j y q hy hq => ?_⟩
  · rcases Nat.lt_or_ge j st₀.S.A.length with hj | hj
    · by_cases hm : j ∈ ps
      · obtain ⟨z, -, hz⟩ := h.ceded j hm
        rw [hy] at hz; cases hz; exact ⟨_, rfl⟩
      · rw [h.old j hj hm] at hy; exact h₀.held j y hy ya
    · exact ⟨_, hc.news j y hj hy ya⟩
  · rcases Nat.lt_or_ge q st₀.S.P.length with hj | hj
    · rw [h.places q hj] at hq; rw [h.dead q hj] at hd; exact h₀.owned q pl hq hd
    · exact ⟨_, hc.fresh q pl hj hq hd⟩
  · rcases Nat.lt_or_ge j st₀.S.A.length with hj | hj
    · by_cases hm : j ∈ ps
      · obtain ⟨z, -, hz⟩ := h.ceded j hm
        rw [hy] at hz; cases hz; cases hq
      · rw [h.old j hj hm] at hy; exact Nat.lt_of_lt_of_le (h₀.bound j y q hy hq) h.grown.len
    · exact hc.bound j y q hj hy hq

/-- An operation of the activation, that leaves what it does not make, keeps the relation. -/
theorem near_step (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hs : Succ c d st o w st') (ht : Tidy st') (hstk : ∀ d, st'.S.stk d = st.S.stk d) (hnF : st'.S.nF = st.S.nF) (hP : ∀ q < st.S.P.length, st'.S.P[q]? = st.S.P[q]?)
    (hdead : ∀ q < st₀.S.P.length, st'.S.dead q = st.S.dead q) (hA : st.S.A.length ≤ st'.S.A.length) (hAo : ∀ j < st₀.S.A.length, st'.S.A[j]? = st.S.A[j]?)
    (hor : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st'.S.A[j]? = some y → ∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o) (hact : ∀ l < st₀.S.P.length, ActsOn st.S d l → T l) : Near st₀ c ps T st' := by
  have hpl : ∀ q < st₀.S.P.length, st'.S.P[q]? = st₀.S.P[q]? := fun q hq => (hP q (Nat.lt_of_lt_of_le hq h.grown.len)).trans (h.places q hq)
  have hfr : ∀ {g}, g ∈ st'.S.frames ↔ g ∈ st.S.frames := fun {g} => by
    rw [SC.mem_frames, SC.mem_frames]; exact ⟨fun ⟨d, hd⟩ => ⟨d, by rw [← hstk]; exact hd⟩, fun ⟨d, hd⟩ => ⟨d, by rw [hstk]; exact hd⟩⟩
  refine ⟨ht, (hstk c).trans h.stack, fun d hd => (hstk d).trans (h.others d hd), by rw [hnF]; exact h.next, h.grown.trans (succ_extends hs), hpl, fun q hq => (hdead q hq).trans (h.dead q hq), Nat.le_trans h.auths hA,
    fun j hj hp => (hAo j hj).trans (h.old j hj hp), fun j hj => ?_, hor, fun l hl hlf hu hT => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := h.ceded j hj
    exact ⟨y, hy, (hAo j (lt_of_getElem? hy)).trans hy'⟩
  · obtain ⟨g₁, g₂⟩ := h.cells l hl hlf hu hT
    obtain ⟨pl, g, k₁, k₂, k₃, k₄⟩ := h₀.usable.1 hu
    have hu' : st'.S.flat.Usable l := .frame (show st'.S.P[l]? = some pl by rw [hpl l hl]; exact k₁) (show st'.S.dead l = false by rw [hdead l hl, h.dead l hl]; exact k₂) k₃ (hfr.2 (h.frames.2 (.inr k₄)))
    obtain ⟨i₁, i₂, -⟩ := untouched_step h.tidy.kernel hs (Nat.lt_of_lt_of_le hl h.grown.len) ((h.grown.leaf hl).2 hlf) hu' fun ha => hT (hact l hl ha)
    exact ⟨i₁.trans g₁, (i₂ (ordinary l)).trans g₂⟩

/-- The O10 and the O9 change neither the authorities nor the places. -/
theorem same_step (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hs : Succ c d st o w st') (hd : (∃ a p v, d = .write a p v) ∨ ∃ a p, d = .readV a p) (hact : ∀ l < st₀.S.P.length, ActsOn st.S d l → T l) :
    Near st₀ c ps T st' ∧ st'.S.A = st.S.A ∧ st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead ∧ (∀ d, st'.S.stk d = st.S.stk d) ∧ st'.S.nF = st.S.nF := by
  have hk := succ_kernel (wΘ_dd _) h.tidy.kernel hs
  have hs' := hs
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have key : ∀ S' : SC, S' = (effect c d o st).S → S'.A = st.S.A ∧ S'.P = st.S.P ∧ S'.dead = st.S.dead ∧ (∀ d, S'.stk d = st.S.stk d) ∧ S'.nF = st.S.nF ∧ S'.D = st.S.D ∧ S'.pins = st.S.pins := fun S' e => by
    rcases hd with ⟨a, p, v, rfl⟩ | ⟨a, p, rfl⟩ <;> subst e <;> exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := key _ rfl
  refine ⟨near_step h₀ h hs' ⟨hk, by rcases hd with ⟨a, p, v, rfl⟩ | ⟨a, p, rfl⟩ <;> exact h.tidy.lib, by rw [e₆]; exact h.tidy.deps, by rw [e₇]; exact h.tidy.pins⟩ e₄ e₅ (by rw [e₂]; exact fun _ _ => rfl) (by rw [e₃]; exact fun _ _ => rfl) (by rw [e₁]; exact Nat.le_refl _) (by rw [e₁]; exact fun _ _ => rfl)
    (by rw [e₁]; exact h.origins) hact, e₁, e₂, e₃, e₄, e₅⟩

theorem Clear.same (h : Clear st₀ st) (hA : st'.S.A = st.S.A) (hP : st'.S.P = st.S.P) (hd : st'.S.dead = st.S.dead) : Clear st₀ st' := ⟨by rw [hP, hd]; exact h.fresh, by rw [hA]; exact h.news, by rw [hA, hP]; exact h.bound⟩

/-- The O6 starts the relation (S1 §72; B4.5.1). -/
theorem near_enter (h₀ : Rested st₀) {s : UnitShape} (hs : Succ c (.enter ps s : Demand Θc) st₀ o w st) : Near st₀ c ps T st ∧ Clear st₀ st := by
  have hpre : EnterPreC st₀.S c ps (s.at st₀.S.P.length) := (kout_ok hs.1 hs.2.2.1).1
  have hk := succ_kernel (wΘ_dd _) h₀.kernel hs
  have hstk := (succ_stk h₀.kernel hs).2
  have hg := succ_extends hs
  have hS : st.S = enterEffC st₀.S c ps (s.at st₀.S.P.length) := by rw [(succ_effect hs).2.2.2]; rfl
  have hV : st.V = st₀.V := by rw [(succ_effect hs).2.2.2]; rfl
  have hL : st.L = st₀.L := by rw [(succ_effect hs).2.2.2]; rfl
  have he := enterEffC_effect hpre
  rw [← hS] at he
  have hP : st.S.P = st₀.S.P ++ (List.range (s.at st₀.S.P.length).toShape.length).map fun i =>
      ⟨((s.at st₀.S.P.length).toShape[i]?).bind (·.1), shapeOwner (s.at st₀.S.P.length).toShape (.frame st₀.S.nF) i, (((s.at st₀.S.P.length).toShape[i]?).map (·.2.2)).getD 0⟩ := by rw [hS]; rfl
  refine ⟨⟨⟨hk, hL.trans h₀.lib, fun q => ?_, he.pins.trans h₀.pins⟩, by rw [hstk]; simp, fun d hd => by rw [hstk]; simp [hd], by rw [he.frame]; omega, hg, fun q hq => by rw [hP, List.getElem?_append_left hq], fun q hq => ?_, by rw [he.auths]; omega, he.others,
    he.yielded, fun j y hj hy o ho => ?_, fun l hl _ _ _ => ⟨?_, by rw [hV]⟩⟩, fun q pl hq hpl _ => ?_, fun j y hj hy _ => (he.roots j y hj hy).2.2.1, fun j y q hj hy hq => by rw [(he.roots j y hj hy).2.2.1] at hq; cases hq⟩
  · rw [hS]; show (if st₀.S.P.length ≤ q then [] else st₀.S.D q) = []
    split
    · rfl
    · exact h₀.deps q
  · rw [hS]; show (if st₀.S.P.length ≤ q then false else st₀.S.dead q) = _
    exact ite_eq_right (by omega)
  · rw [(he.roots j y hj hy).2.1] at ho; cases ho
  · rw [hS]; show (if st₀.S.P.length ≤ l then .uninit else st₀.S.I l) = _
    exact ite_eq_right (by omega)
  · rw [hP, List.getElem?_append_right hq] at hpl
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hpl)
    show shapeOwner _ _ i = _
    unfold shapeOwner LocalShape.toShape
    cases hi : (s.at st₀.S.P.length)[i]? <;> simp [List.getElem?_map, hi]

/-! ## A unit of one leaf -/

/-- `st` is `st₁` with one live unit more, of one leaf, owned by the place `ow`, which holds its root authority (S1 §71; B2.1.4). -/
structure Opened (st₁ st : Shared) (ow : Nat) : Prop where
  places : st.S.P = st₁.S.P ++ [⟨none, .place ow, 0⟩]
  auths : st.S.A = st₁.S.A ++ [⟨.modify, none, [st₁.S.P.length], .place ow, true⟩]
  live : st.S.dead st₁.S.P.length = false
  dead : ∀ q < st₁.S.P.length, st.S.dead q = st₁.S.dead q
  stacks : ∀ d, st.S.stk d = st₁.S.stk d
  frame : st.S.nF = st₁.S.nF

/-- `st` is `st₁` with one ended unit more: its place is dead, and its root authority inactive (S1 §70). -/
structure Closed (st₁ st : Shared) (ow : Nat) : Prop where
  places : st.S.P = st₁.S.P ++ [⟨none, .place ow, 0⟩]
  auths : st.S.A = st₁.S.A ++ [⟨.modify, none, [st₁.S.P.length], .place ow, false⟩]
  gone : st.S.dead st₁.S.P.length = true
  dead : ∀ q < st₁.S.P.length, st.S.dead q = st₁.S.dead q
  stacks : ∀ d, st.S.stk d = st₁.S.stk d
  frame : st.S.nF = st₁.S.nF

variable {st₁ : Shared} {ow a' : Nat}

/-- The O14 of the unit is legal (S1 §71), and it does not fail under these contracts. -/
theorem unit_legal (hs : Tidy st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hp : Cell st.S p) (hg : Grip st.S f a .modify p) (hi : st.S.I p = .init) (ho : Cell st.S ow) (hg' : Grip st.S f a' .modify ow) :
    Legal c (.alloc p ow [(none, 0)] : Demand Θc) st ∧ ¬ Fails c (.alloc p ow [(none, 0)] : Demand Θc) st := by
  have hpre : KPre c (.alloc p ow [(none, 0)] : Demand Θc) st :=
    ⟨nofun, (by intro i hi; cases List.mem_singleton.1 (show i ∈ [0] from hi); exact ⟨trivial, trivial⟩), rfl, usable_view ht hf (hg.usable hs.kernel hp), fun l hl => by rw [hp.mem.1 hl]; exact hi, .inl (hg.right hs.kernel ht hp (by decide)),
      hg'.right hs.kernel ht ho (by decide), usable_view ht hf (hg'.usable hs.kernel ho)⟩
  exact ⟨⟨hpre, encap_of_no_entry hs.lib hpre, trivial⟩, fun h => h trivial⟩

theorem unit_opened (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hs : Succ c (.alloc p ow [(none, 0)] : Demand Θc) st o w st') :
    Near st₀ c ps T st' ∧ Opened st st' ow ∧ w = (.normal, some (.desig st.S.A.length st.S.P.length)) := by
  have hk := succ_kernel (wΘ_dd _) h.tidy.kernel hs
  have hstk : ∀ d, st'.S.stk d = st.S.stk d := succ_stk h.tidy.kernel hs
  have hs' := hs
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  have eP : (effect c (.alloc p ow [(none, 0)] : Demand Θc) o st).S.P = st.S.P ++ [⟨none, .place ow, 0⟩] := rfl
  have hcell : region (effect c (.alloc p ow [(none, 0)] : Demand Θc) o st).S st.S.P.length = [st.S.P.length] := by
    refine Quiet.cell_of_leaf (fun q _ hq => ?_) (by rw [eP]; simp)
    unfold parentOf at hq
    rw [eP] at hq
    rcases Nat.lt_or_ge q st.S.P.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hq
      obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨_, -, hr, -⟩ := h.tidy.kernel.1.1.2.places q pl _ hpl hpp
      omega
    · rw [List.getElem?_append_right hge] at hq
      obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hq
      rw [List.mem_singleton.1 (List.mem_of_getElem? hpl)] at hpp; cases hpp
  have eA : (effect c (.alloc p ow [(none, 0)] : Demand Θc) o st).S.A = st.S.A ++ [⟨.modify, none, [st.S.P.length], .place ow, true⟩] := by
    show st.S.A ++ [(⟨.modify, none, region (effect c (.alloc p ow [(none, 0)] : Demand Θc) o st).S (st.S.P.length + 0), .place ow, true⟩ : Authority)] = _
    rw [Nat.add_zero, hcell]
  have ed : ∀ q, (effect c (.alloc p ow [(none, 0)] : Demand Θc) o st).S.dead q = if st.S.P.length ≤ q then false else st.S.dead q := fun _ => rfl
  have hd : ∀ q < st.S.P.length, (effect c (.alloc p ow [(none, 0)] : Demand Θc) o st).S.dead q = st.S.dead q := fun q hq => by rw [ed]; exact ite_eq_right (by omega)
  refine ⟨near_step h₀ h hs' ⟨hk, h.tidy.lib, fun q => ?_, h.tidy.pins⟩ hstk rfl (fun q hq => by rw [eP, List.getElem?_append_left hq]) (fun q hq => hd q (Nat.lt_of_lt_of_le hq h.grown.len)) (by rw [eA]; simp)
    (fun j hj => by rw [eA, List.getElem?_append_left (Nat.lt_of_lt_of_le hj h.auths)]) (fun j y hj hy o ho => ?_) (fun _ _ ha => ha.elim), ⟨eP, eA, by rw [ed]; exact ite_eq_left (Nat.le_refl _), hd, hstk, rfl⟩, rfl⟩
  · show (if st.S.P.length ≤ q then [] else st.S.D q) = []
    split
    · rfl
    · exact h.tidy.deps q
  · rw [eA] at hy
    rcases Nat.lt_or_ge j st.S.A.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hy; exact h.origins j y hj hy o ho
    · rw [List.getElem?_append_right hge] at hy
      rw [List.mem_singleton.1 (List.mem_of_getElem? hy)] at ho; cases ho

section
variable (h₁ : Rested st₁) (hu : Opened st₁ st ow)
include h₁ hu

/-- The place of the unit is a leaf, and nothing else belongs to the unit. -/
theorem Opened.leaf : isLeaf st.S.P st₁.S.P.length := by
  intro q _ hq
  unfold parentOf at hq
  rw [hu.places] at hq
  rcases Nat.lt_or_ge q st₁.S.P.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hq
    obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨_, -, hr, -⟩ := h₁.kernel.1.1.2.places q pl _ hpl hpp
    omega
  · rw [List.getElem?_append_right hge] at hq
    obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hq
    rw [List.mem_singleton.1 (List.mem_of_getElem? hpl)] at hpp; cases hpp

theorem Opened.cell : Cell st.S st₁.S.P.length := Quiet.cell_of_leaf (hu.leaf h₁) (by rw [hu.places]; simp)

theorem Opened.freed (how : ow < st₁.S.P.length) {q : Nat} : FreedPlace st.S.P st₁.S.P.length q ↔ q = st₁.S.P.length := by
  constructor
  · rintro (h | h)
    · exact partOf_leaf (hu.leaf h₁) h
    · exfalso
      have key : ∀ {q o : Nat} {pl : Place}, st.S.P[q]? = some pl → pl.owner = .place o → o ≠ st₁.S.P.length := fun {q o pl} hpl ho => by
        rw [hu.places] at hpl
        rcases Nat.lt_or_ge q st₁.S.P.length with hlt | hge
        · rw [List.getElem?_append_left hlt] at hpl
          have := h₁.kernel.1.1.2.owners.2.1 q pl o hpl ho
          have : o < st₁.S.P.length := this
          omega
        · rw [List.getElem?_append_right hge] at hpl
          rw [List.mem_singleton.1 (List.mem_of_getElem? hpl)] at ho
          cases ho; omega
      induction h with
      | direct hpl ho hp => exact key hpl ho (partOf_leaf (hu.leaf h₁) hp)
      | step _ _ _ ih => exact ih
  · rintro rfl; exact .inl ⟨by rw [hu.places]; simp, .inl rfl⟩

/-- An authority of the state before the unit is as it was, and covers no part of it. -/
theorem Opened.get {j : Nat} {y : Authority} (hy : st.S.A[j]? = some y) : (j < st₁.S.A.length ∧ st₁.S.A[j]? = some y ∧ st₁.S.P.length ∉ y.footprint) ∨ (j = st₁.S.A.length ∧ y = ⟨.modify, none, [st₁.S.P.length], .place ow, true⟩) := by
  have hlt := lt_of_getElem? hy
  rw [hu.auths] at hy hlt
  rcases Nat.lt_or_ge j st₁.S.A.length with hj | hj
  · rw [List.getElem?_append_left hj] at hy
    exact .inl ⟨hj, hy, fun hm => Nat.lt_irrefl _ (h₁.kernel.1.1.2.footprints j y hy _ hm).1⟩
  · rw [List.getElem?_append_right hj] at hy
    simp at hlt
    exact .inr ⟨by omega, List.mem_singleton.1 (List.mem_of_getElem? hy)⟩

omit h₁ in
theorem Opened.root : st.S.A[st₁.S.A.length]? = some ⟨.modify, none, [st₁.S.P.length], .place ow, true⟩ := by rw [hu.auths]; simp

/-- What the frame holds is as it was. -/
theorem Opened.grip {f a p : Nat} {m : Mode} (h : Grip st₁.S f a m p) : Grip st.S f a m p := by
  obtain ⟨y, hy, h'⟩ := h.get
  refine ⟨⟨y, by rw [hu.auths, List.getElem?_append_left (lt_of_getElem? hy)]; exact hy, h'⟩, fun j z hz za => ?_⟩
  rcases hu.get h₁ hz with ⟨-, hz', -⟩ | ⟨-, rfl⟩
  · exact h.idle j z hz' za
  · exact nofun

/-- The root authority of the unit is exercised through the authority that the frame has on its owner, in full. -/
theorem Opened.right (ht : (st.S.view c).top = f) (hk : KInvCA st.S) (ho : Cell st₁.S ow) (hg : Grip st₁.S f a' .modify ow) :
    ExercisedVia (st.S.view c) .modify st₁.S.A.length [a'] ∧ effective (st.S.view c) st₁.S.A.length st₁.S.P.length = some .modify := by
  have hg' := hu.grip h₁ hg
  have ho' : Cell st.S ow := (show region st.S ow = [ow] by
    have hx : Extends st₁.S.P st.S.P := ⟨by rw [hu.places]; simp, fun q hq => by unfold parentOf; rw [hu.places, List.getElem?_append_left hq], fun q r hq hr => by
      unfold parentOf at hr; rw [hu.places, List.getElem?_append_right hq] at hr
      obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hr
      rw [List.mem_singleton.1 (List.mem_of_getElem? hpl)] at hpp; cases hpp⟩
    exact (hx.region_eq ho.lt).trans ho)
  obtain ⟨y, hy, ya, ym, yh, -⟩ := hg'.get
  refine ⟨.held (hu.root) rfl (show Mode.le .modify .modify by decide) rfl (.base hy ya (by rw [ym]; decide) (by rw [yh, ht])) fun l hl => ?_, ?_⟩
  · rw [ho'.mem.1 hl, show effective (st.S.view c) a' ow = _ from hg'.eff hk]; decide
  · have : descModes st.S.flat st₁.S.A.length st₁.S.P.length = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      obtain ⟨j, z, hz, za, zl, hj, -⟩ := mem_descModes.1 hx
      rcases hu.get h₁ hz with ⟨-, -, hn⟩ | ⟨rfl, -⟩
      · exact hn zl
      · exact Nat.lt_irrefl _ (chain_lt hj)
    show effective st.S.flat _ _ = _
    rw [effective_eq (show st.S.flat.A[st₁.S.A.length]? = some _ from hu.root) rfl (.head _), this]; rfl

/-- **The O13 of the unit is legal** (S1 §70; B2.1.5), whatever the activation has done with it. -/
theorem free_legal (ht : Tidy st) (htop : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (ho : Cell st₁.S ow) (hg : Grip st₁.S f a' .modify ow) : Legal c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) st := by
  obtain ⟨hv, he⟩ := hu.right h₁ htop ht.kernel ho hg
  have hlt : st₁.S.A.length < st.S.A.length := by rw [hu.auths]; simp
  have hfr : ∀ {q}, FreedPlace st.S.P st₁.S.P.length q ↔ q = st₁.S.P.length := hu.freed h₁ ho.lt
  have hlive := live_of_top htop hf
  have hleaf : ∀ {l}, FreedLeaf (st.S.view c) st₁.S.P.length l → l = st₁.S.P.length := fun {l} h => by
    rcases h with h | ⟨-, h₂, h₃⟩
    · exact (hu.cell h₁).mem.1 h
    · refine Decidable.byContradiction fun hn => h₃ ?_
      have := (free_usable (S := st.S) (p := st₁.S.P.length) (q := l) hlive).2 ⟨h₂, fun h => hn (hfr.1 h)⟩
      exact (EndFree.cleanup_usable (freeS (st.S.view c) st₁.S.P.length) l).1 ((PreservationAux.set_usable (t := freeEff (st.S.view c) st₁.S.P.length) fun f => SC.mem_view_F hlive).1 this)
  have hanc : ∀ {j a}, j < st.S.A.length → a ∈ st.S.flat.ancs j → a < st₁.S.A.length := fun {j a} hj ha => by
    have := chain_lt ha
    rw [hu.auths] at hj; simp at hj
    omega
  have hpre : KPre c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) st := by
    refine ⟨?_, trivial, trivial, ⟨_, List.mem_range.2 hlt, hv.exercisable, fun l hl => ?_⟩, ⟨_, List.mem_range.2 hlt, ⟨List.mem_range.2 hlt, hv.exercisable, fun l hl => ?_⟩, fun j _ => .inr ?_⟩, fun a ha j hj h₂ h₃ h₄ => ?_, fun q _ _ x hx => ?_, fun l _ _ => ⟨ht.pin l, id⟩⟩
    · show OptP (st.S.P[st₁.S.P.length]?) _ False
      rw [hu.places]; simp [OptP, Holder.isPlace]
    · rw [(hu.cell h₁).mem.1 hl, he]; decide
    · rw [(hu.cell h₁).mem.1 hl, he]; decide
    · show OptP (st.S.A[j]?) _ True
      cases hz : st.S.A[j]? with
      | none => trivial
      | some z =>
        rintro - ho' ⟨l, hl, hl'⟩
        rcases hu.get h₁ hz with ⟨-, -, hn⟩ | ⟨-, rfl⟩
        · exact absurd (hleaf hl' ▸ hl) hn
        · exact absurd rfl ho'
    · -- no other authority is ended
      have halt := hanc (List.mem_range.1 hj) h₄
      exfalso
      obtain ⟨y, hy, ya⟩ := h₂
      rcases hu.get h₁ hy with ⟨-, hy', hn⟩ | ⟨rfl, -⟩
      · refine h₃ ⟨y, ?_, ya⟩
        show ((st.S.A.map _).map _)[a]? = some y
        rw [List.getElem?_map, List.getElem?_map, show st.S.A[a]? = some y from hy]
        obtain ⟨g, hg'⟩ := h₁.held a y hy' ya
        have hl := h₁.kernel.1.1.2.holders a y hy' ya
        rw [hg'] at hl
        have hnot : ¬ ((∃ l ∈ y.footprint, FreedPlace (st.S.view c).P st₁.S.P.length l) ∨ heldIn (st.S.view c).P st₁.S.P.length y.holder) := by
          rw [hg']; rintro (⟨l, hl, h⟩ | h)
          · exact hn (hfr.1 h ▸ hl)
          · exact h
        have hliv : HolderLive (freeS (st.S.view c) st₁.S.P.length) y.holder := by
          rw [hg']
          refine (SC.mem_view_F hlive).2 (SC.mem_frames.2 ?_)
          obtain ⟨d, hd⟩ := SC.mem_frames.1 hl
          exact ⟨d, by rw [hu.stacks]; exact hd⟩
        simp only [Option.map_some, ite_eq_right hnot, ite_eq_left hliv]
      · exact Nat.lt_irrefl _ halt
    · rw [show (st.S.view c).D q = [] from ht.deps q] at hx; cases hx
  exact ⟨hpre, encap_of_no_entry ht.lib hpre, fun q _ _ => trivial⟩

/-- **The effect of the O13** (S1 §70): the state before the O14, with an ended unit. -/
theorem unit_closed (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hn : st₀.S.P.length ≤ st₁.S.P.length) (hna : st₀.S.A.length ≤ st₁.S.A.length) (ho : ow < st₁.S.P.length) (hs : Succ c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) st o w st') :
    Near st₀ c ps T st' ∧ Closed st₁ st' ow := by
  have hk := succ_kernel (wΘ_dd _) h.tidy.kernel hs
  have hstk : ∀ d, st'.S.stk d = st.S.stk d := succ_stk h.tidy.kernel hs
  have hlive := live_of_top h.top h.inFrames
  have hfr : ∀ {q}, FreedPlace st.S.P st₁.S.P.length q ↔ q = st₁.S.P.length := hu.freed h₁ ho
  have hs' := hs
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have eP : (effect c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) o st).S.P = st.S.P := rfl
  have ed : ∀ q, (effect c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) o st).S.dead q = (st.S.dead q || decide (FreedPlace st.S.P st₁.S.P.length q)) := fun _ => rfl
  have eA : (effect c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) o st).S.A = st₁.S.A ++ [⟨.modify, none, [st₁.S.P.length], .place ow, false⟩] := by
    show ((st.S.A.map fun y => if (∃ l ∈ y.footprint, FreedPlace st.S.P st₁.S.P.length l) ∨ heldIn st.S.P st₁.S.P.length y.holder then { y with active := false } else y).map
      fun y => if HolderLive (freeS (st.S.view c) st₁.S.P.length) y.holder then y else { y with active := false }) = _
    have hunit : ∃ l ∈ [st₁.S.P.length], FreedPlace st.S.P st₁.S.P.length l := ⟨_, .head _, hfr.2 rfl⟩
    rw [hu.auths, List.map_append, List.map_append]
    congr 1
    · conv => rhs; rw [← List.map_id st₁.S.A]
      rw [List.map_map]
      refine List.map_congr_left fun y hy => ?_
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      by_cases ya : y.active = true
      · obtain ⟨g, hg'⟩ := h₁.held j y hj ya
        have hl := h₁.kernel.1.1.2.holders j y hj ya
        rw [hg'] at hl
        have hnot : ¬ ((∃ l ∈ y.footprint, FreedPlace st.S.P st₁.S.P.length l) ∨ heldIn st.S.P st₁.S.P.length y.holder) := by
          rw [hg']; rintro (⟨l, hl, h⟩ | h)
          · exact Nat.lt_irrefl _ (hfr.1 h ▸ (h₁.kernel.1.1.2.footprints j y hj _ hl).1)
          · exact h
        have hliv : HolderLive (freeS (st.S.view c) st₁.S.P.length) y.holder := by
          rw [hg']
          refine (SC.mem_view_F hlive).2 (SC.mem_frames.2 ?_)
          obtain ⟨d, hd⟩ := SC.mem_frames.1 hl
          exact ⟨d, by rw [hu.stacks]; exact hd⟩
        simp only [Function.comp, ite_eq_right hnot, ite_eq_left hliv, id]
      · have e : ({ y with active := false } : Authority) = y := by cases y; simp_all
        simp only [Function.comp, e, ite_self, id]
    · rw [List.map_singleton, ite_eq_left (.inl hunit), List.map_singleton]
      split <;> rfl
  have hd : ∀ q < st₁.S.P.length, (effect c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) o st).S.dead q = st.S.dead q := fun q hq => by
    rw [ed, decide_eq_false (fun h => by have := hfr.1 h; omega), Bool.or_false]
  refine ⟨near_step h₀ h hs' ⟨hk, h.tidy.lib, h.tidy.deps, h.tidy.pins⟩ hstk rfl (fun _ _ => rfl) (fun q hq => hd q (Nat.lt_of_lt_of_le hq hn)) (by rw [eA, hu.auths]; simp) (fun j hj => ?_) (fun j y hj hy o ho => ?_) (fun _ _ ha => ha.elim),
    ⟨eP.trans hu.places, eA, by rw [ed, decide_eq_true (hfr.2 rfl), Bool.or_true], fun q hq => (hd q hq).trans (hu.dead q hq), fun d => (hstk d).trans (hu.stacks d), hu.frame⟩⟩
  · rw [eA, hu.auths, List.getElem?_append_left (Nat.lt_of_lt_of_le hj hna), List.getElem?_append_left (Nat.lt_of_lt_of_le hj hna)]
  · rw [eA] at hy
    rcases Nat.lt_or_ge j st₁.S.A.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hy
      exact h.origins j y hj (by rw [hu.auths, List.getElem?_append_left hlt]; exact hy) o ho
    · rw [List.getElem?_append_right hge] at hy
      rw [List.mem_singleton.1 (List.mem_of_getElem? hy)] at ho; cases ho

end

section
variable (hz : Closed st₁ st ow)
include hz

/-- What the frame holds is as it was. -/
theorem Closed.grip {f a p : Nat} {m : Mode} (h : Grip st₁.S f a m p) : Grip st.S f a m p := by
  obtain ⟨y, hy, h'⟩ := h.get
  refine ⟨⟨y, by rw [hz.auths, List.getElem?_append_left (lt_of_getElem? hy)]; exact hy, h'⟩, fun j z hz' za => ?_⟩
  rw [hz.auths] at hz'
  rcases Nat.lt_or_ge j st₁.S.A.length with hj | hj
  · rw [List.getElem?_append_left hj] at hz'; exact h.idle j z hz' za
  · rw [List.getElem?_append_right hj] at hz'
    rw [List.mem_singleton.1 (List.mem_of_getElem? hz')] at za; cases za

/-- An ended unit is no live one. -/
theorem Closed.clear (h : Clear st₀ st₁) (ho : ow < st₁.S.P.length) : Clear st₀ st := by
  refine ⟨fun q pl hq hpl hd => ?_, fun j y hj hy ya => ?_, fun j y q hj hy hq => ?_⟩
  · rw [hz.places] at hpl
    rcases Nat.lt_or_ge q st₁.S.P.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hpl; exact h.fresh q pl hq hpl ((hz.dead q hlt).symm.trans hd)
    · have hql : q < (st₁.S.P ++ [(⟨none, .place ow, 0⟩ : Place)]).length := lt_of_getElem? hpl
      simp at hql
      obtain rfl : q = st₁.S.P.length := by omega
      rw [hz.gone] at hd; cases hd
  · rw [hz.auths] at hy
    rcases Nat.lt_or_ge j st₁.S.A.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hy; exact h.news j y hj hy ya
    · rw [List.getElem?_append_right hge] at hy
      rw [List.mem_singleton.1 (List.mem_of_getElem? hy)] at ya; cases ya
  · rw [hz.auths] at hy
    rw [hz.places, List.length_append]
    rcases Nat.lt_or_ge j st₁.S.A.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hy; exact Nat.lt_of_lt_of_le (h.bound j y q hj hy hq) (Nat.le_add_right _ _)
    · rw [List.getElem?_append_right hge] at hy
      rw [List.mem_singleton.1 (List.mem_of_getElem? hy)] at hq; cases hq; exact Nat.lt_of_lt_of_le ho (Nat.le_add_right _ _)

end

/-! ## The delivery and the exit -/

/-- The final O4 of an activation (B4.6.1, step 3), from a place of its frame that no authority and no storage names. -/
theorem delivers {r D v : Nat} (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hcl : Clear st₀ st) (hp : Lodged st.S st₀.S.nF a p) (hg : Grip st.S st₀.S.nF a .modify p) (hc : Cell st.S p) (hi : st.S.I p = .init) (hv : st.V p = some v)
    (hpn : st₀.S.P.length ≤ p) (hh : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → y.holder ≠ .place p) (ho : ∀ (q : Nat) (pl : Place), st.S.P[q]? = some pl → pl.owner ≠ .place p) (hd : Destined st.S r st₀.S.nF D) (hD : Cell st₀.S D)
    (hb : st.S.I D ≠ .init) (hT : T D) : Legal c (.transfer a p r D : Demand Θc) st ∧ ∀ o w st', Succ c (.transfer a p r D : Demand Θc) st o w st' → Near st₀ c ps T st' ∧ Clear st₀ st' ∧ st'.S.I D = .init ∧ st'.V D = some v := by
  have hk := h.tidy.kernel
  have hr := h.rested hcl h₀
  have hDc : Cell st.S D := hD.grown h.grown
  have hpl : Plain st.S p := ⟨fun j y hy ya q hq => (by obtain ⟨g, hg⟩ := hr.held j y hy ya; rw [hg] at hq; cases hq),
    fun q hu pl r hpl ho => (by obtain ⟨g, hg⟩ := hr.owned q pl hpl (usable_alive hu); rw [hg] at ho; cases ho), fun r _ => h.tidy.deps r⟩
  have hacts : ∀ l < st₀.S.P.length, ActsOn st.S (.transfer a p r D : Demand Θc) l → T l := fun l hl' ha => by
    rcases ha with ha | ha
    · have := hc.mem.1 ha; omega
    · rw [hDc.mem.1 ha]; exact hT
  refine ⟨(delivery_legal (Θ := Θc) hk h.tidy.lib h.top h.inFrames hp (root_alone hk hp hg hc) (fun l hl' => by rw [hc.mem.1 hl']; exact hi) (fun l _ => ⟨fun h : False => h, h.tidy.pin l⟩) hpl hd (fun l hl' => by rw [hDc.mem.1 hl']; exact hb)
    (same_leaf hc.leaf hDc.leaf hc.lt) (hxfer_leaf hk hc hDc (ordinary _) (ordinary _) rfl) (fun l _ => unsynced l) fun l _ => unsynced l).1, fun o w st' hs => ?_⟩
  have hk' := succ_kernel (wΘ_dd _) hk hs
  have hstk : ∀ d, st'.S.stk d = st.S.stk d := succ_stk hk hs
  have hfr : st₀.S.nF ∈ st'.S.frames := by
    obtain ⟨d, hd⟩ := SC.mem_frames.1 h.inFrames
    exact SC.mem_frames.2 ⟨d, by rw [hstk]; exact hd⟩
  obtain ⟨g₁, g₂, -⟩ := delivered hk hs hfr hd
  have hx := succ_extends hs
  have hs' := hs
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have hin : ∀ h' : Holder, h' ≠ .place p → ¬ heldIn st.S.P p h' := fun h' hn hin => by
    cases h' with
    | frame => exact hin
    | place q => exact hn (congrArg _ (partOf_leaf hc.leaf hin))
  have eP : (effect c (.transfer a p r D : Demand Θc) o st).S.P = st.S.P := by
    show st.S.P.map _ = st.S.P
    conv => rhs; rw [← List.map_id st.S.P]
    refine List.map_congr_left fun pl hpl => ?_
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hpl
    exact ite_eq_right (hin _ (ho q pl hq))
  have eA : (effect c (.transfer a p r D : Demand Θc) o st).S.A = st.S.A := by
    show st.S.A.map _ = st.S.A
    conv => rhs; rw [← List.map_id st.S.A]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
    exact ite_eq_right (hin _ (hh j y hj))
  refine ⟨near_step h₀ h hs' ⟨hk', h.tidy.lib, fun q => ?_, h.tidy.pins⟩ hstk rfl (by rw [eP]; exact fun _ _ => rfl) (fun _ _ => rfl) (by rw [eA]; exact Nat.le_refl _) (by rw [eA]; exact fun _ _ => rfl) (by rw [eA]; exact h.origins) hacts,
    hcl.same eA eP rfl, g₁ D ((hDc.grown hx).mem.2 rfl), ((g₂ _ (hc.mem.2 rfl)).2 D (corr_src ..) (ordinary _)).trans hv⟩
  show (if partOf st.S.P q p then [] else st.S.D q ++ movedTo (st.S.view c) p D q) = []
  split
  · rfl
  · rw [h.tidy.deps q, List.nil_append]
    unfold movedTo
    exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hx
      rw [show (st.S.view c).D r = [] from h.tidy.deps r] at hr; cases hr

/-- The yielded authorities are the origin of no active one. -/
def Idle (S : SC) (ps : List Nat) : Prop := ∀ p ∈ ps, ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.active = true → z.origin ≠ some p

/-- The public effect of a completed call (B4.3, "Outcome relations"; B4.5.4): the stacks are those of before; the old places and the authorities that were not yielded are the same; the yielded ones are extinguished; nothing new is active nor usable; and the leaves outside
`T` keep their initialization and their content. It names no private place. -/
structure Left (st₀ : Shared) (c : Nat) (ps : List Nat) (T : Nat → Prop) (st : Shared) : Prop where
  rested : Rested st
  stack : ∀ d, st.S.stk d = st₀.S.stk d
  next : st₀.S.nF ≤ st.S.nF
  grown : Extends st₀.S.P st.S.P
  places : ∀ q < st₀.S.P.length, st.S.P[q]? = st₀.S.P[q]?
  dead : ∀ q < st₀.S.P.length, st.S.dead q = st₀.S.dead q
  auths : st₀.S.A.length ≤ st.S.A.length
  old : ∀ j < st₀.S.A.length, j ∉ ps → st.S.A[j]? = st₀.S.A[j]?
  ceded : ∀ j ∈ ps, ∃ y y', st₀.S.A[j]? = some y ∧ st.S.A[j]? = some y' ∧ y'.active = false ∧ y'.origin = y.origin
  news : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st.S.A[j]? = some y → (∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o) ∧ y.active = false
  cells : ∀ l < st₀.S.P.length, isLeaf st₀.S.P l → st₀.S.flat.Usable l → ¬ T l → st.S.I l = st₀.S.I l ∧ st.V l = st₀.V l

/-- No active dependence remains after such a call. -/
theorem Left.bare (h : Left st₀ c ps T st) (r : Nat) (x : Dependence) : ¬ OwnDep Θc st r x := by
  intro hx
  cases x with
  | owns u =>
    obtain ⟨⟨pl, h₁, h₂⟩, hu⟩ := hx
    obtain ⟨g, hg⟩ := h.rested.owned u pl h₁ (usable_alive hu); rw [hg] at h₂; cases h₂
  | duty u => exact undue _ hx.2.1
  | holds a => obtain ⟨y, h₁, h₂, h₃⟩ := hx; obtain ⟨g, hg⟩ := h.rested.held _ _ h₁ h₂; rw [hg] at h₃; cases h₃
  | origin x => obtain ⟨a, y, h₁, h₂, h₃, -⟩ := hx; obtain ⟨g, hg⟩ := h.rested.held _ _ h₁ h₂; rw [hg] at h₃; cases h₃
  | direct l => obtain ⟨a, y, h₁, h₂, h₃, -⟩ := hx; obtain ⟨g, hg⟩ := h.rested.held _ _ h₁ h₂; rw [hg] at h₃; cases h₃
  | anchor x => have hx : x ∈ st.S.D r := hx; rw [h.rested.deps r] at hx; cases hx
  | pin o => obtain ⟨ob, h₁, -⟩ := hx; rw [h.rested.pins] at h₁; cases h₁
  | indirect | parent => exact hx

/-- What such a call leaves is covered by every bound, the empty one included (B4.7.2; B6.9.4). -/
theorem Left.covers {B : Allowance} (h : Left st₀ c ps T st) : Covers Θc B st₀ st := Quiet.covers_unburdened h.rested.kernel h.bare h.stack

/-- The O7 of an activation without a live unit is legal (S1 §73; B4.6.1, step 4). -/
theorem near_exit_legal (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hcl : Clear st₀ st) (hi : Idle st₀.S ps) (hc : st₀.S.stk c ≠ []) : Legal c (.exit : Demand Θc) st := by
  obtain ⟨g, rest, hgr⟩ := List.exists_cons_of_ne_nil hc
  have hk := h.tidy.kernel
  have hstk : st.S.stk c = st₀.S.nF :: g :: rest := by rw [h.stack, hgr]
  have hpop := exitEffC_pop hk.1.1.1.nodup (c := c) (s := st.S) (by rw [hstk]; nofun)
  rw [hstk] at hpop
  have htail : ∀ {h}, h ∈ (st.S.view c).F.tail ↔ h ∈ st.S.frames ∧ h ≠ st₀.S.nF := fun {h} => (ReparentAux.Pop.view_tail hk.1.1.1.nodup hpop).trans (ReparentAux.Pop.mem_frames hk.1.1.1.nodup hpop)
  refine exit_legal hk h.tidy.lib hstk (last_of_greatest fun g hg => ?_) (fun j z e hz za zo zh hne => ?_) (fun q _ _ l _ => ⟨h.tidy.pin l, id⟩) fun q _ _ => trivial
  · rcases h.frames.1 hg with rfl | hg
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (h₀.kernel.1.1.1.bound g hg)
  · have hj : j < st₀.S.A.length ∧ j ∉ ps := by
      refine ⟨Nat.lt_of_not_le fun hge => ?_, fun hm => ?_⟩
      · have := hcl.news j z hge hz za; rw [zh] at this; exact hne (Holder.frame.inj this)
      · obtain ⟨y, -, hy'⟩ := h.ceded j hm
        rw [hz] at hy'; cases hy'; exact hne (Holder.frame.inj zh).symm
    have hz₀ : st₀.S.A[j]? = some z := (h.old j hj.1 hj.2).symm.trans hz
    cases ho : z.origin with
    | none => exact absurd ho zo
    | some o =>
      have hlt : o < j := h₀.kernel.1.1.2.origins j z o hz₀ ho
      obtain ⟨x, hx, -, -, hxa⟩ := h₀.kernel.1.2.1.1.2.1 j z o hz₀ ho
      have hop : o ∉ ps := fun hm => hi o hm j z hz₀ za ho
      have hx' : st.S.A[o]? = some x := (h.old o (Nat.lt_trans hlt hj.1) hop).trans hx
      refine ⟨o, ?_, ?_⟩
      · show o ∈ chain st.S.flat.org j
        rw [chain_cons (show st.S.flat.org j = some o by simp [S3.org, show st.S.flat.A[j]? = some z from hz, ho]) hlt]; exact .head _
      · unfold Survives
        rw [show (st.S.view c).A[o]? = some x from hx']
        refine ⟨hxa za, ?_⟩
        obtain ⟨g', hg'⟩ := h₀.held o x hx (hxa za)
        have hlive' := h₀.kernel.1.1.2.holders o x hx (hxa za)
        rw [hg'] at hlive' ⊢
        exact htail.2 ⟨h.frames.2 (.inr hlive'), fun e => Nat.lt_irrefl _ (e ▸ h₀.kernel.1.1.1.bound g' hlive')⟩

/-- **The public effect of the O7** (S1 §73; B4.5.4; B4.6.1, step 5). -/
theorem left_exit (h₀ : Rested st₀) (h : Near st₀ c ps T st) (hcl : Clear st₀ st) (hi : Idle st₀.S ps) (hs : Succ c (.exit : Demand Θc) st o w st') : Left st₀ c ps T st' := by
  have hk := h.tidy.kernel
  have hk' := succ_kernel (wΘ_dd _) hk hs
  have hr := h.rested hcl h₀
  obtain ⟨hne, hstk⟩ : (st.S.stk c).tail ≠ [] ∧ ∀ d, st'.S.stk d = if d = c then (st.S.stk c).tail else st.S.stk d := succ_stk hk hs
  have hstk₀ : ∀ d, st'.S.stk d = st₀.S.stk d := fun d => by
    rw [hstk]; split
    · rename_i hd; subst hd; rw [h.stack]; rfl
    · rename_i hd; exact h.others d hd
  have hframes : ∀ {g}, g ∈ st'.S.frames ↔ g ∈ st₀.S.frames := fun {g} => by
    rw [SC.mem_frames, SC.mem_frames]; exact ⟨fun ⟨d, hd⟩ => ⟨d, by rw [← hstk₀]; exact hd⟩, fun ⟨d, hd⟩ => ⟨d, by rw [hstk₀]; exact hd⟩⟩
  have hpop := exitEffC_pop hk.1.1.1.nodup hne
  have htail : ∀ {h'}, h' ∈ (st.S.view c).F.tail ↔ h' ∈ st.S.frames ∧ h' ≠ st₀.S.nF := fun {h'} => by
    have h₁ := ReparentAux.Pop.view_tail (y := h') hk.1.1.1.nodup hpop
    have h₂ := ReparentAux.Pop.mem_frames (y := h') hk.1.1.1.nodup hpop
    rw [h.stack] at h₂
    exact h₁.trans h₂
  have hg := succ_extends hs
  have hs' := hs
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have hA : ∀ j, (effect c (.exit : Demand Θc) o st).S.A[j]? = (st.S.A[j]?).map (exitG (st.S.view c) (st.S.view c).F.tail j) := fun j => by
    show (mapI _ 0 st.S.A)[j]? = _
    rw [getElem?_mapI, Nat.zero_add]
  have ended : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → (y.active = true → y.holder = .frame st₀.S.nF) →
      (exitG (st.S.view c) (st.S.view c).F.tail j y).active = false ∧ (exitG (st.S.view c) (st.S.view c).F.tail j y).origin = y.origin := by
    intro j y hy hh
    have : ¬ Survives (st.S.view c) (st.S.view c).F.tail j := fun hsv => by
      unfold Survives at hsv
      rw [show (st.S.view c).A[j]? = some y from hy] at hsv
      obtain ⟨ya, hl⟩ := hsv
      rw [hh ya] at hl
      exact (htail.1 hl).2 rfl
    unfold exitG; rw [ite_eq_right this]; exact ⟨rfl, rfl⟩
  have kept : ∀ j y, (exitG (st.S.view c) (st.S.view c).F.tail j y).holder = y.holder := fun j y => by
    unfold exitG; split
    · split <;> rfl
    · rfl
  have hold : ∀ j < st₀.S.A.length, j ∉ ps → (effect c (.exit : Demand Θc) o st).S.A[j]? = st₀.S.A[j]? := fun j hj hp => by
    rw [hA, h.old j hj hp]
    cases hz : st₀.S.A[j]? with
    | none => rfl
    | some z =>
      have hz' : st.S.A[j]? = some z := (h.old j hj hp).trans hz
      show some (exitG _ _ j z) = some z
      congr 1
      by_cases za : z.active = true
      · obtain ⟨g', hg'⟩ := h₀.held j z hz za
        have hl := h₀.kernel.1.1.2.holders j z hz za
        rw [hg'] at hl
        have surv : ∀ {i : Nat} {x : Authority} {g : Nat}, st.S.A[i]? = some x → x.active = true → x.holder = .frame g → g ∈ st₀.S.frames → Survives (st.S.view c) (st.S.view c).F.tail i := fun {i x g} hx xa xh hg => by
          unfold Survives
          rw [show (st.S.view c).A[i]? = some x from hx]
          refine ⟨xa, ?_⟩
          rw [xh]
          exact htail.2 ⟨h.frames.2 (.inr hg), fun e => Nat.lt_irrefl _ (e ▸ h₀.kernel.1.1.1.bound g hg)⟩
        unfold exitG
        rw [ite_eq_left (surv hz' za hg' hl)]
        cases ho : z.origin with
        | none => rfl
        | some o₁ =>
          have hlt : o₁ < j := h₀.kernel.1.1.2.origins j z o₁ hz ho
          obtain ⟨x, hx, -, -, hxa⟩ := h₀.kernel.1.2.1.1.2.1 j z o₁ hz ho
          have hop : o₁ ∉ ps := fun hm => hi o₁ hm j z hz za ho
          have hx' : st.S.A[o₁]? = some x := (h.old o₁ (Nat.lt_trans hlt hj) hop).trans hx
          obtain ⟨g₁, hg₁⟩ := h₀.held o₁ x hx (hxa za)
          have hl₁ := h₀.kernel.1.1.2.holders o₁ x hx (hxa za)
          rw [hg₁] at hl₁
          have hanc : (st.S.view c).ancs j = o₁ :: (st.S.view c).ancs o₁ := chain_cons (show (st.S.view c).org j = some o₁ by simp [S3.org, show (st.S.view c).A[j]? = some z from hz', ho]) hlt
          have hf : firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs j) = some o₁ := by
            unfold firstSurv; rw [hanc, List.find?_cons, decide_eq_true (surv hx' (hxa za) hg₁ hl₁)]
          simp only [hf]
          rw [← ho]
      · have : ¬ Survives (st.S.view c) (st.S.view c).F.tail j := fun hsv => by
          unfold Survives at hsv
          rw [show (st.S.view c).A[j]? = some z from hz'] at hsv
          exact za hsv.1
        unfold exitG; rw [ite_eq_right this]
        cases z; simp_all
  have hced : ∀ j ∈ ps, ∃ y y', st₀.S.A[j]? = some y ∧ (effect c (.exit : Demand Θc) o st).S.A[j]? = some y' ∧ y'.active = false ∧ y'.origin = y.origin := fun j hj => by
    obtain ⟨y, hy, hy'⟩ := h.ceded j hj
    obtain ⟨e₁, e₂⟩ := ended j _ hy' fun _ => rfl
    exact ⟨y, _, hy, by rw [hA, hy']; rfl, e₁, e₂⟩
  have hnew : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → (effect c (.exit : Demand Θc) o st).S.A[j]? = some y → (∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o) ∧ y.active = false := fun j y hj hy => by
    rw [hA] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨e₁, e₂⟩ := ended j z hz (hcl.news j z hj hz)
    exact ⟨fun o ho => h.origins j z hj hz o (e₂ ▸ ho), e₁⟩
  refine ⟨⟨⟨hk', h.tidy.lib, fun q => ?_, h.tidy.pins⟩, fun j y hy ya => ?_, hr.owned, fun j y q hy hq => ?_⟩, hstk₀, ?_, h.grown.trans hg, h.places, h.dead, ?_, hold, hced, hnew, fun l hl hlf hu hT => ?_⟩
  · show (st.S.D q).map _ = []
    rw [h.tidy.deps q]; rfl
  · rcases Nat.lt_or_ge j st₀.S.A.length with hj | hj
    · by_cases hm : j ∈ ps
      · obtain ⟨_, y', -, hy', hya, -⟩ := hced j hm
        rw [hy] at hy'; cases hy'; rw [ya] at hya; cases hya
      · rw [hold j hj hm] at hy; exact h₀.held j y hy ya
    · have := (hnew j y hj hy).2; rw [ya] at this; cases this
  · rw [hA] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [kept] at hq
    exact hr.bound j z q hz hq
  · show st₀.S.nF ≤ st.S.nF; exact Nat.le_of_lt h.next
  · show _ ≤ (mapI _ 0 st.S.A).length; rw [length_mapI]; exact h.auths
  · obtain ⟨g₁, g₂⟩ := h.cells l hl hlf hu hT
    obtain ⟨pl, g, k₁, k₂, k₃, k₄⟩ := h₀.usable.1 hu
    have hu' : (effect c (.exit : Demand Θc) o st).S.flat.Usable l := .frame (show st.S.P[l]? = some pl from (h.places l hl).trans k₁) (show st.S.dead l = false from (h.dead l hl).trans k₂) k₃ (hframes.2 k₄)
    obtain ⟨i₁, i₂, -⟩ := untouched_step hk hs' (Nat.lt_of_lt_of_le hl h.grown.len) ((h.grown.leaf hl).2 hlf) hu' id
    exact ⟨i₁.trans g₁, (i₂ (ordinary l)).trans g₂⟩

end

end Ern.Corpus.ControlFlow.Crossed
