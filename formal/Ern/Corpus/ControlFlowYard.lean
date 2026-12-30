import Ern.Corpus.ControlFlowRegistered
import Ern.Corpus.ControlFlowSeated
import Ern.ControlFlow.Locks

/-!
# Control flow corpus: a durable lock value and what it protects (test module)

The common invariant of a program whose contexts share one lock value (B7.1; B7.19–21; S2 C12–C22). The lock value, the place 0, and the storage that it protects, the place 3, are statics: they outlive every frame of the program (S1 §47). The lock value owns the protected storage, which is no part of it (S2 C13.4–5).

* `Yard`: what holds of these places, of their authorities and of the registry between any two steps, whatever contexts live;
* `Yard.usable`, `Yard.region_at`, `Yard.apart`, `Yard.above`: what it gives;
* `Yard.guarded`, `Yard.locked`: the lock value designates its only entry.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Yard

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles

/-- The controller of the lock value, the place 2, is the only `Atomic` leaf. -/
abbrev Φ : List Nat := [2]
abbrev Θy : Contracts := Θo Φ

/-- The statics: the lock value, 0, with its slot, 1, and its controller, 2; and the protected storage, 3, which the lock value owns, with the counter, 4, and the two marks, 5 and 6. Nothing is initialized. -/
def durable : Statics := [((none, none, 0), false), ((some 0, none, 0), false), ((some 0, none, 0), false), ((none, some 0, 0), false), ((some 3, some 0, 0), false), ((some 3, some 0, 0), false), ((some 3, some 0, 0), false)]

/-- Their places. -/
def ground : List Place := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .place 0, 0⟩, ⟨some 3, .place 0, 0⟩, ⟨some 3, .place 0, 0⟩, ⟨some 3, .place 0, 0⟩]

theorem ground_of : (S3.init durable).P = ground := by decide

/-- **The common invariant of the lock value** (B7.19–21; S2 C12, C13, C21), on the kernel, the registry and the contents.

* `kernel`, `ids`, `library`: the inherited invariants;
* `base`, `places`, `whole`: the statics are there, with the same parts and owners;
* `first`, `root`, `slot`: the root authorities of the lock value, which the base frame holds, and of the protected storage, which the lock value holds; and `guarded`, 3, in its slot; `lent`: the access of the entry, 2, derives from the first one;
* `init`: their leaves are initialized;
* `reg`: `guarded` has the only entry;
* `deps`, `pins`, `stores`, `kin`: no place has an anchor but the slot, no place is pinned, only the lock value and its slot hold an authority, and each derived authority derives from one of the first four, those of the construction; `shares`: what derives from the access of the entry is in observation;
* `small`: no content is one that owes an end. -/
structure Yard (s : Shared) : Prop where
  kernel : KInvCA s.S
  ids : IdsBound s.S
  library : LibInv Θy.L s.kern
  base : Extends ground s.S.P
  places : ∀ q < 7, s.S.P[q]? = ground[q]?
  whole : ∀ q < 7, s.S.dead q = false
  first : s.S.A[0]? = some ⟨.modify, none, [1, 2], .frame 0, true⟩
  root : s.S.A[1]? = some ⟨.modify, none, [4, 5, 6], .place 0, true⟩
  lent : ∀ y : Authority, s.S.A[2]? = some y → y.active = true → y.origin = some 0
  slot : s.S.A[3]? = some ⟨.modify, some 1, [4, 5, 6], .place 1, true⟩
  init : ∀ q < 7, q ≠ 0 → q ≠ 3 → s.S.I q = .init
  reg : ∃ x, s.L = ⟨[⟨3, x⟩], []⟩
  deps : ∀ q, ∀ x ∈ s.S.D q, q = 1 ∧ x = 3
  pins : s.S.pins = []
  stores : ∀ (j : Nat) (z : Authority) (q : Nat), s.S.A[j]? = some z → z.active = true → z.holder = .place q → j = 1 ∧ q = 0 ∨ j = 3 ∧ q = 1
  kin : ∀ (j : Nat) (z : Authority) (o : Nat), s.S.A[j]? = some z → z.active = true → z.origin = some o → o < 4
  shares : ∀ (j : Nat) (z : Authority), s.S.A[j]? = some z → z.active = true → z.origin = some 2 → z.mode = .observe
  small : ∀ l, s.V l ≠ some 49

/-- No leaf is `Synchronized`. -/
theorem nosync {l : Nat} : Θy.ks.SharedDiscipline l ≠ some .synchronized := fun h => by
  have h : (if l ∈ Φ then some (Discipline.atomic 4 4) else none) = some .synchronized := h
  split at h <;> cases h

namespace Yard
variable {s : Shared} (h : Yard s)
include h

/-- The base frame lives (S2 C3). -/
theorem frame₀ : 0 ∈ s.S.frames := by
  have hw : WF3 s.S.flat := h.kernel.1.1.2
  have hu : s.S.flat.Usable 0 := hw.holders 1 _ h.root rfl
  cases hu with
  | frame h₁ _ h₃ h₄ => cases h₁.symm.trans (show s.S.P[0]? = _ from h.places 0 (by decide)); cases h₃; exact h₄
  | place h₁ _ h₃ => cases h₁.symm.trans (show s.S.P[0]? = _ from h.places 0 (by decide)); cases h₃

/-- The statics are of the base frame. -/
theorem framed {q : Nat} (hq : q < 7) : s.S.flat.pframe q = some 0 := by
  have h₀ : FrameOf s.S.flat 0 0 := .frame (show s.S.P[0]? = _ from h.places 0 (by decide)) rfl
  have hp : s.S.flat.P[q]? = ground[q]? := h.places q hq
  refine pframe_iff.2 ?_
  match q, hq with
  | 0, _ => exact h₀
  | 1, _ | 2, _ => exact .frame hp rfl
  | 3, _ | 4, _ | 5, _ | 6, _ => exact .place hp rfl h₀

theorem usable {q : Nat} (hq : q < 7) : s.S.flat.Usable q := by
  have h₀ : s.S.flat.Usable 0 := .frame (show s.S.P[0]? = _ from h.places 0 (by decide)) (h.whole 0 (by decide)) rfl h.frame₀
  have hp : s.S.flat.P[q]? = ground[q]? := h.places q hq
  have hd : s.S.flat.dead q = false := h.whole q hq
  match q, hq with
  | 0, _ => exact h₀
  | 1, _ | 2, _ => exact .frame hp hd rfl h.frame₀
  | 3, _ | 4, _ | 5, _ | 6, _ => exact .place hp hd rfl h₀

theorem region_at {q : Nat} (hq : q < 7) : region s.S q = footprint ground q := h.base.region_eq hq

theorem leaf_at {q : Nat} (hq : q < 7) : isLeaf s.S.P q ↔ isLeaf ground q := h.base.leaf hq

/-- A place of a frame that is not the base frame is none of the statics. -/
theorem apart {q f : Nat} (hf : f ≠ 0) (hq : s.S.flat.pframe q = some f) : 7 ≤ q :=
  Nat.le_of_not_lt fun hlt => hf (Option.some.inj (hq.symm.trans (h.framed hlt)))

/-- Nothing derives from an authority that is none of the first four. -/
theorem above {a j : Nat} (ha : 4 ≤ a) (hj : s.S.flat.Active j) : a ∉ s.S.flat.ancs j := fun hm => by
  have key : ∀ n j, j < n → s.S.flat.Active j → a ∉ s.S.flat.ancs j := fun n => by
    induction n with
    | zero => exact fun _ hn => absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro j hn hj hm
      obtain ⟨o, ho, hlt, hm⟩ := mem_chain hm
      obtain ⟨z, hz, za⟩ := hj
      have hzo : z.origin = some o := by unfold S3.org at ho; rw [hz] at ho; exact ho
      rcases hm with rfl | hm
      · exact absurd (h.kin j z _ hz za hzo) (Nat.not_lt.2 ha)
      · exact ih o (by omega) (I2.origin_active h.kernel.1.2.1.1.2.1 hz hzo za) hm
  exact key _ j (Nat.lt_succ_self j) hj hm

/-- An active authority of a frame, from which nothing derives, has its own mode on each leaf that it covers (S1 §43). -/
theorem effective_at {a l : Nat} {y : Authority} (ha : 4 ≤ a) (hy : s.S.A[a]? = some y) (ya : y.active = true) (hl : l ∈ y.footprint) : effective s.S.flat a l = some y.mode :=
  (effective_iff hy ya hl).1 fun j hj => by
    obtain ⟨z, hz, za, hm, -⟩ := outstandingUse_iff.1 hj
    exact h.above ha ⟨z, hz, za⟩ hm

/-! ## The lock value designates its entry (S2 C12) -/

theorem kids_at {q : Nat} (hq : q < 7) : kids s.S.P q = kids ground q := h.base.kids hq

theorem guarded : guardOf Θy.L s.S 0 = some 3 := by
  have hs : Ern.ControlFlow.slotAt Θy.L s.S 0 = some 1 := by unfold Ern.ControlFlow.slotAt; rw [h.kids_at (by decide)]; rfl
  unfold guardOf; rw [hs, Option.bind_some]
  have hg : HeldBy s.S 3 1 := ⟨_, h.slot, rfl, nofun, rfl⟩
  unfold stored
  cases hf : (List.range s.S.A.length).find? fun x => decide (HeldBy s.S x 1) with
  | none => exact absurd (decide_eq_true hg) (List.find?_eq_none.1 hf 3 (List.mem_range.2 (lt_of_getElem? h.slot)))
  | some x =>
    obtain ⟨z, hz, za, -, zh⟩ : HeldBy s.S x 1 := of_decide_eq_true (List.find?_some (p := fun x => decide (HeldBy s.S x 1)) hf)
    rcases h.stores x z 1 hz za zh with ⟨-, e⟩ | ⟨e, -⟩
    · cases e
    · rw [e]

theorem locked {x : Option Nat} (hr : s.L = ⟨[⟨3, x⟩], []⟩) : lockAt Θy.L s.S s.L.reg 0 = some 0 := by
  unfold lockAt; rw [h.guarded, hr]; rfl

theorem controlled {x : Option Nat} : ControlOf Θy.L s.S ⟨3, x⟩ = some 2 := by
  have hp : parentOf s.S.P 1 = some 0 := (h.base.parent 1 (by decide)).trans (by decide)
  unfold ControlOf
  rw [show (s.S.A[(⟨3, x⟩ : SyncEntry).guarded]?).map (·.holder) = some (.place 1) by rw [show s.S.A[(⟨3, x⟩ : SyncEntry).guarded]? = _ from h.slot]; rfl]
  dsimp only
  rw [hp]
  dsimp only
  rw [h.kids_at (by decide)]; rfl

/-- The shape of the protected storage. -/
abbrev frameT : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- The protected storage is the only place that has its leaves and its shape (B6.3.4). -/
theorem pointed : pointee s.S frameT 3 = some 3 := by
  have hd : ∀ {q r}, parentOf s.S.P q = some r → r < q := fun {q r} hp => (WF3.parent_lt h.kernel.1.1.2 hp).1
  have hlen : 3 < s.S.P.length := Nat.lt_of_lt_of_le (by decide : 3 < ground.length) h.base.len
  have hs : HasShape s.S.P 3 frameT := HasShape.grown (P := ground) (fun q r hp => (by
    have : q < ground.length := parent_in hp
    exact (by decide : ∀ q < ground.length, ∀ r ∈ parentOf ground q, r < q) q this r hp)) (fun _ _ => hd) h.base (by decide) (by decide)
  have hreg : region s.S 3 = [4, 5, 6] := (h.region_at (by decide)).trans (by decide)
  exact (pointee_iff h.kernel.1.1.2 h.slot).2 ⟨hlen, fun l => by rw [hreg], hs⟩

theorem live {x : Option Nat} : SyncEntry.Live s.S ⟨3, x⟩ := ⟨_, h.slot, rfl⟩

/-! ## What a context can do beside the lock (S2 C22) -/

variable {c f : Nat}

/-- The authority `a` is active, and the current frame `f` of `c` holds it, with the mode `m` and the leaves `ls`. -/
structure Holds (s : Shared) (c f a : Nat) (m : Mode) (ls : List Nat) : Prop where
  top : (s.S.view c).top = f
  live : f ∈ s.S.stk c
  row : ∃ y, s.S.A[a]? = some y ∧ y.active = true ∧ y.mode = m ∧ y.holder = .frame f ∧ y.footprint = ls

omit h in
theorem Holds.exercised {a : Nat} {m : Mode} {ls : List Nat} (hh : Holds s c f a m ls) : (s.S.view c).ExercisableAt a m := by
  obtain ⟨y, hy, ya, ym, yh, -⟩ := hh.row
  exact .base hy ya (ym ▸ Mode.le_refl _) (by rw [yh, hh.top])

theorem unguarded {a : Nat} {m : Mode} {ls : List Nat} (hh : Holds s c f a m ls) : NotGuarded s.S s.L.reg a := let ⟨y, hy, _, _, yh, _⟩ := hh.row; frame_unguarded h.library ⟨y, hy, yh⟩

theorem free {a : Nat} {m m' : Mode} {ls : List Nat} (hh : Holds s c f a m ls) (hm : m'.le m) : ExerFree s.S s.L.reg c a m' := by
  have hg := h.unguarded hh
  obtain ⟨y, hy, ya, ym, yh, -⟩ := hh.row
  exact .base hg hy ya (ym ▸ hm) (by rw [yh, hh.top])

/-- **A request whose labels are allowed, whose rights avoid `guarded`, and that does not reach the controller is encapsulated** (S2 C22). -/
theorem encapsulated {d : Demand Θy} (hl : ∀ o, ∀ lbl ∈ labels s c d o, RestrictedStep Θy.L s.kern lbl ∧ (∀ l, ActualFootprint Θy.pm Θy.L s.kern lbl l → l ≠ 2) ∧ RightsReadFree Θy.ks Θy.L s.kern lbl) : Encap c d s := fun _ o _ lbl hm => by
  obtain ⟨h₁, h₂, h₃⟩ := hl o lbl hm
  refine ⟨h₁, fun i _ => ?_, h₃⟩
  obtain ⟨x, hr⟩ := h.reg
  have hreg : s.kern.2.1 = [⟨3, x⟩] := by show s.L.reg = _; rw [hr]
  rw [hreg]
  cases i with
  | succ i => trivial
  | zero =>
    intro _
    show OptP (ControlOf Θy.L s.S ⟨3, x⟩) _ True
    rw [h.controlled]
    exact fun hf => absurd rfl (h₂ 2 hf)

theorem leaves_usable {q : Nat} (hu : s.S.flat.Usable q) {l : Nat} (hl : l ∈ region s.S q) : s.S.flat.Usable l := usable_leaf h.kernel hu hl

/-- **An ordinary write under a right of the current frame** (O10; B1.4.2–5). -/
theorem writes {a p : Nat} {vs ls : List Nat} (hh : Holds s c f a .modify ls) (ha : 4 ≤ a) (hu : s.S.flat.Usable p) (hin : ∀ l ∈ region s.S p, l ∈ ls ∧ l ≠ 2 ∧ l ≠ 1) (hlen : vs.length = (region s.S p).length) (hv : ∀ v ∈ vs, v < 100) :
    Legal c (.write a p vs : Demand Θy) s := by
  have hk := h.kernel
  have hf : (s.S.view c).top ∈ s.S.frames := by rw [hh.top]; exact SC.mem_frames.2 ⟨c, hh.live⟩
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  have hm : ∀ l ∈ region s.S p, effective s.S.flat a l = some .modify := fun l hl => by rw [h.effective_at ha hy ya (yl ▸ (hin l hl).1), ym]
  have hpre : KPre c (.write a p vs : Demand Θy) s := ⟨fun l hl => ⟨p, List.mem_range.2 hu.lt, in_view hf hu, hl⟩, hh.exercised, hm,
    fun l hl b _ hb => effective_exclusive hk.1.2.1.1.1 (Ne.symm hb) (hm l hl), fun l hl => anchors_valid hk (h.leaves_usable hu hl)⟩
  refine ⟨hpre, h.encapsulated fun o lbl hl => ?_, hu, fun l _ e => absurd e nosync, hlen, fun l _ v e => hv v (assoc_mem e), fun l hl _ b _ hb => ?_⟩
  · cases List.mem_singleton.1 hl
    exact ⟨trivial, fun l hl => (hin l hl).2.1, h.free hh (Mode.le_refl _)⟩
  · obtain ⟨z, hz, za, -, zh⟩ := hb
    rcases h.stores b z l hz za zh with ⟨-, e⟩ | ⟨-, e⟩
    · subst e
      exact absurd (mem_footprint.1 hl).2.1 (by rw [h.leaf_at (by decide)]; decide)
    · exact absurd e (hin l hl).2.2

/-- **An ordinary read** (O9; B1.4.2–5). -/
theorem reads {a p : Nat} {m : Mode} {ls : List Nat} (hh : Holds s c f a m ls) (ha : 4 ≤ a) (hu : s.S.flat.Usable p) (hin : ∀ l ∈ region s.S p, l ∈ ls ∧ l ≠ 2 ∧ s.S.I l = .init ∧ ∃ v < 100, s.V l = some v) : Legal c (.readV a p : Demand Θy) s := by
  have hk := h.kernel
  have hf : (s.S.view c).top ∈ s.S.frames := by rw [hh.top]; exact SC.mem_frames.2 ⟨c, hh.live⟩
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  have hle : Mode.observe.le m := .inl rfl
  have hx : (s.S.view c).ExercisableAt a .observe := .base hy ya (ym ▸ hle) (by rw [yh, hh.top])
  have hpre : KPre c (.readV a p : Demand Θy) s := ⟨fun l hl => ⟨p, List.mem_range.2 hu.lt, in_view hf hu, hl⟩, fun l hl => (hin l hl).2.2.1, hx, fun l hl => (by
    show effective s.S.flat a l ≠ none
    rw [h.effective_at ha hy ya (yl ▸ (hin l hl).1)]; nofun), fun l hl => anchors_valid hk (h.leaves_usable hu hl)⟩
  refine ⟨hpre, h.encapsulated fun o lbl hl => ?_, hu, fun l _ e => absurd e nosync, fun l hl hat => ?_, fun l hl _ => ?_⟩
  · cases List.mem_singleton.1 hl
    exact ⟨trivial, fun l hl => (hin l hl).2.1, h.free hh hle⟩
  · exact absurd (Classical.byContradiction fun hn => (ordinary_iff.2 hn).1 hat) (fun hm => (hin l hl).2.1 (List.mem_singleton.1 hm))
  · obtain ⟨v, hv, e⟩ := (hin l hl).2.2.2
    rw [e]; exact hv

/-- The access to the controller that an acquisition and a release need (S2 C14.3, C22.6). -/
theorem steers {a : Nat} (hh : Holds s c f a .observe [1, 2]) (ha : 4 ≤ a) {x : Option Nat} : CtrlRightFree Θy.L (s.S, s.L.reg) ⟨3, x⟩ c := by
  show OptP (ControlOf Θy.L s.S ⟨3, x⟩) _ False
  rw [h.controlled]
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := hh.row
  refine ⟨a, List.mem_range.2 (lt_of_getElem? hy), h.free hh (Mode.le_refl _), ?_⟩
  rw [h.effective_at ha hy ya (by rw [yl]; decide)]; nofun

/-- **An acquisition of the available lock** (B7.19–20; S2 C16). -/
theorem acquires {a : Nat} (hh : Holds s c f a .observe [1, 2]) (ha : 4 ≤ a) {x : Option Nat} (hr : s.L = ⟨[⟨3, x⟩], []⟩) : Legal c (.mutex (.acquire (a, 0) [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]) : Demand Θy) s := by
  have hi := h.locked hr
  have hc := h.steers hh ha (x := x)
  have hs : ((guardOf Θy.L s.S 0).bind (pointee s.S frameT)).isSome := by rw [h.guarded, Option.bind_some, h.pointed]; rfl
  have he : s.L.reg[0]? = some ⟨3, x⟩ := by rw [hr]; rfl
  have hk := h.kernel
  cases x with
  | none => exact (acquire_ready hk h.library (m := (a, 0)) hi he h.live rfl hc hs).1
  | some g =>
    -- the request waits: what does not depend on the grant is there
    have hf : (s.S.view c).top ∈ s.S.frames := by rw [hh.top]; exact SC.mem_frames.2 ⟨c, hh.live⟩
    have hsl : (s.S.view c).A[3]? = some ⟨.modify, some 1, [4, 5, 6], .place 1, true⟩ := h.slot
    have hin : AcquireIndependent s.S c 3 := ⟨by rw [hsl]; exact .inr rfl, I2.ancs_active hk.1.2.1.1.2.1 ⟨_, h.slot, rfl⟩, fun l hl => hk.1.1.2.footprints 3 _ h.slot l (by unfold S3.afp at hl; rw [hsl] at hl; exact hl), hf⟩
    have hen : ¬ Enabled (.mutex (.acquire (a, 0) frameT) : Demand Θy) s := fun e => by have := (acquire_waits hi he).1 e; cases this
    refine ⟨?_, fun e => absurd e hen, ?_, hs⟩
    · show OptP (lockAt Θy.L s.S s.L.reg 0) _ False
      rw [hi]; exact ⟨_, he, h.live, ctrlRight_of_free hc, hin, nofun⟩
    · show OptP ((lockAt Θy.L s.S s.L.reg 0).bind (s.L.reg[·]?)) _ False
      rw [hi, Option.bind_some, he]; exact hc

/-- **The release of the grant** (B7.21; S2 C17). -/
theorem unlocks {a g : Nat} (hh : Holds s c f a .observe [1, 2]) (ha : 4 ≤ a) (hg : Holds s c f g .modify [4, 5, 6]) (ho : s.S.flat.org g = some 3) (hg4 : 4 ≤ g) (hne : a ≠ g) (hr : s.L = ⟨[⟨3, some g⟩], []⟩) : Legal c (.mutex (.unlock (a, 0) (g, 3)) : Demand Θy) s := by
  have hi := h.locked hr
  have hc := h.steers hh ha (x := some g)
  have he : s.L.reg[0]? = some ⟨3, some g⟩ := by rw [hr]; rfl
  have hk := h.kernel
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hg.row
  obtain ⟨z, hz, za, zm, zh, zl⟩ := id hh.row
  have hyo : y.origin = some 3 := by unfold S3.org at ho; rw [show s.S.flat.A[g]? = some y from hy] at ho; exact ho
  have hrel : ReleasePre (s.S.view c) g := ⟨⟨y, hy, ya⟩, by rw [show (s.S.view c).A[g]? = some y from hy, OptP, hyo]; nofun, by rw [show (s.S.view c).A[g]? = some y from hy, OptP, yh, ← hg.top]; rfl,
    fun j _ hm hj => h.above hg4 hj hm, fun q _ _ hx => absurd (h.deps q g hx).2 (by omega)⟩
  -- the state after the end of the grant
  have hA : (prospectiveUnlock s.S c g).A = s.S.A.set g { y with active := false } := by
    show (releaseEff (s.S.view c) g).A = _
    unfold releaseEff; rw [show (s.S.view c).A[g]? = some y from hy]; rfl
  have hA3 : (prospectiveUnlock s.S c g).A[3]? = s.S.A[3]? := by rw [hA, List.getElem?_set_ne (by omega)]
  have hAa : (prospectiveUnlock s.S c g).A[a]? = some z := by rw [hA, List.getElem?_set_ne (Ne.symm hne)]; exact hz
  have hP : (prospectiveUnlock s.S c g).P = s.S.P := by
    show (releaseEff (s.S.view c) g).P = _
    unfold releaseEff; rw [show (s.S.view c).A[g]? = some y from hy]; rfl
  have hct : ControlOf Θy.L (prospectiveUnlock s.S c g) ⟨3, some g⟩ = some 2 := by
    have := h.controlled (x := some g)
    unfold ControlOf at this ⊢
    rw [show (prospectiveUnlock s.S c g).A[(⟨3, some g⟩ : SyncEntry).guarded]? = _ from hA3, hP]; exact this
  have ht : ((prospectiveUnlock s.S c g).view c).top = f := by
    obtain ⟨B, R, hB⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hh.live)
    have : (prospectiveUnlock s.S c g).stk c = s.S.stk c := rfl
    rw [SC.view_top (this.trans hB)]; rw [← hh.top, SC.view_top hB]
  have horg : ∀ b, (prospectiveUnlock s.S c g).flat.org b = s.S.flat.org b := fun b => by
    unfold S3.org
    rw [show (prospectiveUnlock s.S c g).flat.A = _ from hA, List.getElem?_set]
    split
    · rename_i e; subst e
      rw [ite_eq_left (lt_of_getElem? hy), show s.S.flat.A[g]? = some y from hy]; rfl
    · rfl
  have heff : effective (prospectiveUnlock s.S c g).flat a 2 = some .observe := by
    rw [← zm]
    refine (effective_iff hAa za (by rw [zl]; decide)).1 fun j hj => ?_
    obtain ⟨u, hu, ua, hm, -⟩ := outstandingUse_iff.1 hj
    rw [ancs_same horg] at hm
    refine h.above ha ?_ hm
    rw [hA, List.getElem?_set] at hu
    split at hu
    · split at hu
      · cases hu; cases ua
      · cases hu
    · exact ⟨u, hu, ua⟩
  have hcf : CtrlRightFree Θy.L (prospectiveUnlock s.S c g, s.L.reg) ⟨3, some g⟩ c := by
    show OptP (ControlOf Θy.L (prospectiveUnlock s.S c g) ⟨3, some g⟩) _ False
    rw [hct]
    refine ⟨a, List.mem_range.2 (lt_of_getElem? hAa), .base (fun e he' _ => ?_) hAa za (zm ▸ Mode.le_refl _) (by rw [zh, ht]), by rw [heff]; nofun⟩
    rw [show (s.L.reg : SyncReg) = [⟨3, some g⟩] by rw [hr]] at he'
    cases List.mem_singleton.1 he'
    exact Nat.ne_of_gt ha
  have hcr : CtrlRight Θy.L (prospectiveUnlock s.S c g) ⟨3, some g⟩ (s.S.view c).top := by
    have := ctrlRight_of_free hcf
    rwa [show ((prospectiveUnlock s.S c g).view c).top = (s.S.view c).top by rw [ht, hh.top]] at this
  refine ⟨?_, fun _ o _ lbl hl => ?_, trivial⟩
  · show OptP (lockAt Θy.L s.S s.L.reg 0) _ False
    rw [hi]; exact ⟨⟨_, g, he, h.live, rfl, hrel, ctrlRight_of_free hc, hcr⟩, by rw [he]; rfl⟩
  · have hl : lbl ∈ (lockAt Θy.L s.S s.L.reg 0).toList.map (.unlock c ·) := hl
    rw [hi] at hl
    cases List.mem_singleton.1 hl
    refine ⟨trivial, fun i hi' => ?_, ?_⟩
    · have hreg : s.kern.2.1 = [⟨3, some g⟩] := by show s.L.reg = _; rw [hr]
      rw [hreg]
      cases i with
      | succ i => trivial
      | zero =>
        intro _
        show OptP (ControlOf Θy.L s.S ⟨3, some g⟩) _ True
        rw [h.controlled]; exact fun _ => .inl rfl
    · show OptP (s.L.reg[0]?) _ False
      rw [he]
      exact ⟨by rw [show s.kern.1.A[g]? = some y from hy, OptP, yh, ← hg.top]; rfl, hc, hcf⟩

/-! ## What the steps leave -/

variable {s' : Shared} {d : Demand Θy} {o : Obs} {w : Edge × Option LVal}

/-- The inherited invariants go through each step; the rest is to be said of the state after it. -/
theorem next (hs : Succ c d s o w s') (hP : ∃ l, s'.S.P = s.S.P ++ l) (whole : ∀ q < 7, s'.S.dead q = false) (first : s'.S.A[0]? = s.S.A[0]?) (root : s'.S.A[1]? = s.S.A[1]?) (lent : ∀ y : Authority, s'.S.A[2]? = some y → y.active = true → y.origin = some 0) (slot : s'.S.A[3]? = s.S.A[3]?) (init : ∀ q < 7, q ≠ 0 → q ≠ 3 → s'.S.I q = .init) (reg : ∃ x, s'.L = ⟨[⟨3, x⟩], []⟩)
    (deps : ∀ q, ∀ x ∈ s'.S.D q, q = 1 ∧ x = 3) (pins : s'.S.pins = []) (stores : ∀ (j : Nat) (z : Authority) (q : Nat), s'.S.A[j]? = some z → z.active = true → z.holder = .place q → j = 1 ∧ q = 0 ∨ j = 3 ∧ q = 1)
    (kin : ∀ (j : Nat) (z : Authority) (o : Nat), s'.S.A[j]? = some z → z.active = true → z.origin = some o → o < 4) (shares : ∀ (j : Nat) (z : Authority), s'.S.A[j]? = some z → z.active = true → z.origin = some 2 → z.mode = .observe) (small : ∀ l, s'.V l ≠ some 49) : Yard s' where
  kernel := Ern.ConcurrencyModel.lrun_kInvCA (show DDSound Θy.ks.toK from fun _ _ h => h.elim) (succ_trace hs).restricted.run h.kernel
  ids := succ_idsBound (show DDSound Θy.ks.toK from fun _ _ h => h.elim) h.kernel hs h.ids
  library := (trace_inv (show DDSound Θy.ks.toK from fun _ _ h => h.elim) (succ_trace hs).restricted h.kernel h.library).2
  base := h.base.trans (succ_extends hs)
  places q hq := by
    obtain ⟨l, e⟩ := hP
    rw [e, List.getElem?_append_left (Nat.lt_of_lt_of_le hq h.base.len)]; exact h.places q hq
  whole := whole
  first := first.trans h.first
  root := root.trans h.root
  lent := lent
  slot := slot.trans h.slot
  init := init
  reg := reg
  deps := deps
  pins := pins
  stores := stores
  kin := kin
  shares := shares
  small := small

omit h in
/-- A step that changes neither the kernel nor the registry nor the contents. -/
theorem still (hS : s'.S = s.S) (hV : s'.V = s.V) (hL : s'.L = s.L) : s' = s := by
  obtain ⟨S₁, V₁, L₁⟩ := s'
  cases (show S₁ = _ from hS); cases (show V₁ = _ from hV); cases (show L₁ = _ from hL); rfl

/-- The contents after a write are the written ones on its leaves, and the same elsewhere. -/
theorem wrote {a p : Nat} {vs : List Nat} (hs : Succ c (.write a p vs : Demand Θy) s o w s') (h2 : 2 ∉ region s.S p) (hv : ∀ v ∈ vs, v ≠ 49) :
    Yard s' ∧ w = (.normal, none) ∧ s'.S.A = s.S.A ∧ s'.S.C = s.S.C ∧ s'.L = s.L ∧ ∀ l, s'.V l = if l ∈ region s.S p then (assoc (region s.S p) vs l).or (s.V l) else s.V l := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : s'.S = s.S.set (write3Eff (s.S.view c) (region s.S p)) := hS
  have hL : s'.L = s.L := hs.2.2.2.2.1
  have hV : ∀ l, s'.V l = if l ∈ region s.S p then (assoc (region s.S p) vs l).or (s.V l) else s.V l := fun l => by
    rw [show s'.V l = setContents Θy s.V (region s.S p) vs l from congrFun hs.2.2.2.1 l]
    unfold setContents
    by_cases hl : l ∈ region s.S p
    · rw [ite_eq_left hl, ite_eq_left (ordinary_iff.2 fun e => h2 (by rw [← List.mem_singleton.1 e]; exact hl))]
    · rw [ite_eq_right hl, assoc_none hl]
      split <;> rfl
  refine ⟨h.next hs ⟨[], by rw [hS]; exact (List.append_nil _).symm⟩ (by rw [hS]; exact h.whole) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; exact h.lent) (by rw [hS]; rfl) (fun q hq h₀ h₃ => ?_) (by rw [hL]; exact h.reg) (by rw [hS]; exact h.deps) (by rw [hS]; exact h.pins) (by rw [hS]; exact h.stores) (by rw [hS]; exact h.kin) (by rw [hS]; exact h.shares) fun l => ?_, hs.2.2.2.2.2, by rw [hS]; rfl, by rw [hS]; rfl, hL, hV⟩
  · rw [hS]
    show (if q ∈ region s.S p then InitSt.init else s.S.I q) = _
    split
    · rfl
    · exact h.init q hq h₀ h₃
  · rw [hV]
    split
    · cases e : assoc (region s.S p) vs l with
      | none => exact h.small l
      | some v => exact fun e' => hv v (assoc_mem e) (Option.some.inj e')
    · exact h.small l

/-- After an acquisition (S2 C16): the grant, held by the frame, is the last authority, and the entry records it. -/
theorem acquired {a : Nat} {sh : UnitShape} (hs : Succ c (.mutex (.acquire (a, 0) sh) : Demand Θy) s o w s') (hsh : sh = frameT) :
    Yard s' ∧ w = (.normal, some (.desig s.S.A.length 3)) ∧ s.L = ⟨[⟨3, none⟩], []⟩ ∧ s'.L = ⟨[⟨3, some s.S.A.length⟩], []⟩ ∧ s'.S.A = s.S.A ++ [⟨.modify, some 3, [4, 5, 6], .frame (s.S.view c).top, true⟩] ∧ s'.S.C = s.S.C ∧ s'.V = s.V := by
  subst hsh
  obtain ⟨x, hr⟩ := h.reg
  have hi := h.locked hr
  have hk' : KInvCA s'.S := Ern.ConcurrencyModel.lrun_kInvCA (show DDSound Θy.ks.toK from fun _ _ h => h.elim) (succ_trace hs).restricted.run h.kernel
  obtain ⟨i, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := acquire_gain h.kernel hk' hs
  cases hi.symm.trans h₁
  rw [hr] at h₂
  cases h₂
  cases (show x = none from h₃)
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : s'.S = deriveSyncEff s.S c 3 := by rw [hS]; simp only [effS]; rw [show guardOf Θy.L s.S (a, 0).2 = some 3 from h.guarded]
  have hfp : s.S.flat.afp 3 = [4, 5, 6] := by unfold S3.afp; rw [show s.S.flat.A[3]? = _ from h.slot]
  have hA : s'.S.A = s.S.A ++ [⟨.modify, some 3, [4, 5, 6], .frame (s.S.view c).top, true⟩] := by rw [h₅]; show s.S.A ++ [⟨.modify, some 3, s.S.flat.afp 3, _, true⟩] = _; rw [hfp]
  have hL : s'.L = ⟨[⟨3, some s.S.A.length⟩], []⟩ := by
    have h₆ : s'.L.reg = [⟨3, some s.S.A.length⟩] := by rw [h₆, hr]; rfl
    have h₈ : s'.L.ar = [] := by rw [hs.2.2.2.2.1]; show s.L.ar = _; rw [hr]
    rw [show s'.L = ⟨s'.L.reg, s'.L.ar⟩ from rfl, h₆, h₈]
  have h1 := lt_of_getElem? h.root
  have h3 := lt_of_getElem? h.slot
  -- the new authority is the only new record
  have old : ∀ {j : Nat} {z : Authority}, s'.S.A[j]? = some z → s.S.A[j]? = some z ∨ z = ⟨.modify, some 3, [4, 5, 6], .frame (s.S.view c).top, true⟩ := fun {j z} hz => by
    rw [hA] at hz
    by_cases hj : j < s.S.A.length
    · rw [List.getElem?_append_left hj] at hz; exact .inl hz
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hz
      cases hn : j - s.S.A.length with
      | zero => rw [hn] at hz; cases hz; exact .inr rfl
      | succ n => rw [hn] at hz; cases hz
  refine ⟨h.next hs ⟨[], by rw [hS]; exact (List.append_nil _).symm⟩ (by rw [hS]; exact h.whole) (by rw [hA, List.getElem?_append_left (by omega)]) (by rw [hA, List.getElem?_append_left h1]) (by rw [hA, List.getElem?_append_left (by omega)]; exact h.lent) (by rw [hA, List.getElem?_append_left h3]) (by rw [hS]; exact h.init) ⟨_, hL⟩ (by rw [hS]; exact h.deps) (by rw [hS]; exact h.pins)
    (fun j z q hz za zh => (old hz).elim (fun hz => h.stores j z q hz za zh) fun e => by subst e; cases zh) (fun j z o hz za zo => (old hz).elim (fun hz => h.kin j z o hz za zo) fun e => by subst e; cases zo; decide) (fun j z hz za zo => (old hz).elim (fun hz => h.shares j z hz za zo) fun e => by subst e; cases zo) (by rw [h₇]; exact h.small), ?_, hr, hL, hA, by rw [hS]; rfl, h₇⟩
  rw [hs.2.2.2.2.2]
  show (Edge.normal, ((guardOf Θy.L s.S 0).bind (pointee s.S frameT)).map (LVal.desig s.S.A.length ·)) = _
  rw [h.guarded, Option.bind_some, h.pointed]; rfl

/-- After a release (S2 C17): the grant has ended, and the entry records none. -/
theorem released {a g : Nat} (hs : Succ c (.mutex (.unlock (a, 0) (g, 3)) : Demand Θy) s o w s') {y : Authority} (hy : s.S.A[g]? = some y) (hg : y.holder = .frame f) (hg4 : 4 ≤ g) :
    Yard s' ∧ w = (.normal, none) ∧ s'.L = ⟨[⟨3, none⟩], []⟩ ∧ s'.S.A = s.S.A.set g { y with active := false } ∧ s'.S.C = s.S.C ∧ s'.V = s.V := by
  obtain ⟨x, hr⟩ := h.reg
  have hi := h.locked hr
  obtain ⟨i, e, h₁, h₂, h₃, -, -, -, hS, h₆, h₇⟩ := unlock_effect hs
  cases hi.symm.trans h₁
  rw [hr] at h₂
  cases h₂
  have hE : releaseEff (s.S.view c) g = { s.S.view c with A := s.S.A.set g { y with active := false } } := by
    unfold releaseEff; rw [show (s.S.view c).A[g]? = some y from hy]; dsimp only; rw [hg]; rfl
  have hS : s'.S = s.S.set { s.S.view c with A := s.S.A.set g { y with active := false } } := by rw [hS]; show s.S.set (releaseEff (s.S.view c) g) = _; rw [hE]
  have hA : s'.S.A = s.S.A.set g { y with active := false } := by rw [hS]; rfl
  have hL : s'.L = ⟨[⟨3, none⟩], []⟩ := by
    have h₆ : s'.L.reg = [⟨3, none⟩] := by rw [h₆, hr]; rfl
    have h₈ : s'.L.ar = [] := by rw [hs.2.2.2.2.1]; show s.L.ar = _; rw [hr]
    rw [show s'.L = ⟨s'.L.reg, s'.L.ar⟩ from rfl, h₆, h₈]
  have old : ∀ {j : Nat} {z : Authority}, s'.S.A[j]? = some z → z.active = true → s.S.A[j]? = some z := fun {j z} hz za => by
    rw [hA, List.getElem?_set] at hz
    split at hz
    · split at hz
      · cases hz; cases za
      · cases hz
    · exact hz
  exact ⟨h.next hs ⟨[], by rw [hS]; exact (List.append_nil _).symm⟩ (by rw [hS]; exact h.whole) (by rw [hA, List.getElem?_set_ne (by omega)]) (by rw [hA, List.getElem?_set_ne (by omega)]) (by rw [hA, List.getElem?_set_ne (by omega)]; exact h.lent) (by rw [hA, List.getElem?_set_ne (by omega)]) (by rw [hS]; exact h.init) ⟨_, hL⟩ (by rw [hS]; exact h.deps) (by rw [hS]; exact h.pins)
    (fun j z q hz za zh => h.stores j z q (old hz za) za zh) (fun j z o hz za zo => h.kin j z o (old hz za) za zo) (fun j z hz za zo => h.shares j z (old hz za) za zo) (by rw [h₇]; exact h.small), hs.2.2.2.2.2, hL, hA, by rw [hS]; rfl, h₇⟩

/-- The first authorities survive the end of the frame `f` of `c`, which is not the base frame (S1 §73.4). -/
theorem remains (hf : f ≠ 0) {R : List Nat} (hstk : s.S.stk c = f :: R) : Survives (s.S.view c) (s.S.view c).F.tail 0 ∧ Survives (s.S.view c) (s.S.view c).F.tail 1 ∧ Survives (s.S.view c) (s.S.view c).F.tail 3 := by
  have hlive : s.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  -- the frames that remain
  have hF : (s.S.view c).F = f :: (R ++ s.S.frames.filter fun g => decide (g ∉ s.S.stk c)) := by
    show (if s.S.Live c then s.S.stk c ++ _ else _) = _
    rw [ite_eq_left hlive, hstk]; rfl
  have h0 : 0 ∈ (s.S.view c).F.tail := by
    have := (SC.mem_view_F hlive).2 h.frame₀
    rw [hF] at this ⊢
    exact (List.mem_cons.1 this).resolve_left (Ne.symm hf)
  have hu0 : ({ s.S.view c with F := (s.S.view c).F.tail } : S3).Usable 0 := .frame (show s.S.P[0]? = _ from h.places 0 (by decide)) (h.whole 0 (by decide)) rfl h0
  have hu1 : ({ s.S.view c with F := (s.S.view c).F.tail } : S3).Usable 1 := .frame (show s.S.P[1]? = _ from h.places 1 (by decide)) (h.whole 1 (by decide)) rfl h0
  have hs1 : Survives (s.S.view c) (s.S.view c).F.tail 1 := by unfold Survives; rw [show (s.S.view c).A[1]? = _ from h.root]; exact ⟨rfl, hu0⟩
  have hs3 : Survives (s.S.view c) (s.S.view c).F.tail 3 := by unfold Survives; rw [show (s.S.view c).A[3]? = _ from h.slot]; exact ⟨rfl, hu1⟩
  exact ⟨by unfold Survives; rw [show (s.S.view c).A[0]? = _ from h.first]; exact ⟨rfl, h0⟩, hs1, hs3⟩

/-- **After the end of the frame `f`** (S2 C6, C7), which is not the base frame: the lock value, its storage and its registry are the same, with their contents. -/
theorem popped (hd : d.Pops) (hf : f ≠ 0) {R : List Nat} (hstk : s.S.stk c = f :: R) (hs : Succ c d s o w s') : Yard s' ∧ s'.L = s.L ∧ ∀ q < 7, s'.V q = s.V q := by
  have hk := h.kernel
  have hk' : KInvCA s'.S := Ern.ConcurrencyModel.lrun_kInvCA (show DDSound Θy.ks.toK from fun _ _ h => h.elim) (succ_trace hs).restricted.run hk
  have hw : WF3 s.S.flat := hk.1.1.2
  have hlive : s.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨hs0, hs1, hs3⟩ := h.remains hf hstk
  have hA := pops_auths hd hs
  have get : ∀ j, s'.S.A[j]? = (s.S.A[j]?).map (exitG (s.S.view c) (s.S.view c).F.tail j) := fun j => by rw [hA, getElem?_mapI, Nat.zero_add]
  have hanc : (s.S.view c).ancs 3 = [1] := by
    show chain (s.S.view c).org 3 = _
    have h₃ : (s.S.view c).org 3 = some 1 := by unfold S3.org; rw [show (s.S.view c).A[3]? = _ from h.slot]; rfl
    have h₁ : (s.S.view c).org 1 = none := by unfold S3.org; rw [show (s.S.view c).A[1]? = _ from h.root]; rfl
    rw [chain_cons h₃ (by decide), chain_none h₁]
  have r1 : s'.S.A[1]? = s.S.A[1]? := by
    rw [get, h.root, Option.map_some]; unfold exitG; rw [ite_eq_left hs1]
  have r0 : s'.S.A[0]? = s.S.A[0]? := by
    rw [get, h.first, Option.map_some]; unfold exitG; rw [ite_eq_left hs0]
  have r2 : ∀ y : Authority, s'.S.A[2]? = some y → y.active = true → y.origin = some 0 := fun y hy ya => by
    rw [get] at hy
    obtain ⟨y₀, hy₀, e⟩ := Option.map_eq_some_iff.1 hy
    unfold exitG at e
    split at e
    · rename_i hsv
      have ya₀ : y₀.active = true := by unfold Survives at hsv; rw [show (s.S.view c).A[2]? = _ from hy₀] at hsv; exact hsv.1
      have ho := h.lent y₀ hy₀ ya₀
      rw [ho] at e
      subst e
      have hanc : (s.S.view c).ancs 2 = [0] := by
        show chain (s.S.view c).org 2 = _
        have h₂ : (s.S.view c).org 2 = some 0 := by unfold S3.org; rw [show (s.S.view c).A[2]? = _ from hy₀]; exact ho
        have h₀ : (s.S.view c).org 0 = none := by unfold S3.org; rw [show (s.S.view c).A[0]? = _ from h.first]; rfl
        rw [chain_cons h₂ (by decide), chain_none h₀]
      show firstSurv _ _ _ = _
      rw [hanc]; simp [firstSurv, hs0]
    · subst e; cases ya
  have r3 : s'.S.A[3]? = s.S.A[3]? := by
    rw [get, h.slot, Option.map_some]; unfold exitG
    rw [ite_eq_left hs3, hanc]
    show some (Authority.mk .modify (firstSurv (s.S.view c) (s.S.view c).F.tail [1]) [4, 5, 6] (.place 1) true) = _
    rw [show firstSurv (s.S.view c) (s.S.view c).F.tail [1] = some 1 by simp [firstSurv, hs1]]
  -- each surviving record comes from one with the same holder
  have old : ∀ {j : Nat} {z : Authority}, s'.S.A[j]? = some z → z.active = true → ∃ y, s.S.A[j]? = some y ∧ y.active = true ∧ z.holder = y.holder ∧ z.mode = y.mode ∧ (∀ x, z.origin = some x → x ∈ s.S.flat.ancs j) ∧ (z.origin = some 2 → y.origin = some 2) := fun {j z} hz za => by
    rw [get] at hz
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hz
    unfold exitG at e
    split at e
    · split at e
      · rename_i ho; subst e; exact ⟨y, hy, za, rfl, rfl, fun x hx => (by rw [ho] at hx; cases hx), id⟩
      · subst e; refine ⟨y, hy, za, rfl, rfl, fun x hx => (Frames.firstSurv_some hx).1, fun hx => ?_⟩
        -- only a direct origin can be the access of the entry
        rename_i x₀ ho
        have hm : 2 ∈ s.S.flat.ancs j := (Frames.firstSurv_some hx).1
        have hoj : s.S.flat.org j = some x₀ := by unfold S3.org; rw [show s.S.flat.A[j]? = _ from hy]; exact ho
        have hm : 2 ∈ chain s.S.flat.org j := hm
        rw [chain_cons hoj (hw.origins j y x₀ hy ho), List.mem_cons] at hm
        rcases hm with e | hm
        · rw [ho, ← e]
        · exfalso
          have hx₀ := h.kin j y x₀ hy za ho
          have h₃ : s.S.flat.org 3 = some 1 := by unfold S3.org; rw [show s.S.flat.A[3]? = _ from h.slot]; rfl
          have h₁ : s.S.flat.org 1 = none := by unfold S3.org; rw [show s.S.flat.A[1]? = _ from h.root]; rfl
          have := (chain_lt hm : 2 < x₀)
          have e : x₀ = 3 := by omega
          subst e
          rw [chain_cons h₃ (by decide), chain_none h₁] at hm
          cases List.mem_singleton.1 hm
    · subst e; cases za
  have hP : s'.S.P = s.S.P := by rw [hS]; cases d <;> first | exact hd.elim | rfl
  have hdead : s'.S.dead = s.S.dead := by rw [hS]; cases d <;> first | exact hd.elim | rfl
  have hI : s'.S.I = s.S.I := by rw [hS]; cases d <;> first | exact hd.elim | rfl
  have hpin : s'.S.pins = s.S.pins := by rw [hS]; cases d <;> first | exact hd.elim | rfl
  have hD : ∀ q, s'.S.D q = (s.S.D q).map fun x => (firstSurv (s.S.view c) (s.S.view c).F.tail (x :: (s.S.view c).ancs x)).getD x := fun q => by rw [hS]; cases d <;> first | exact hd.elim | rfl
  have hL : s'.L = s.L := by rw [hs.2.2.2.2.1]; cases d <;> first | exact hd.elim | rfl
  have hV : ∀ l, s'.V l = if Dying s.S s'.S l then none else s.V l := fun l => by
    have : s'.V = dropContents s.S (effS s.S c d o) [] s.V := by rw [hs.2.2.2.1]; cases d <;> first | exact hd.elim | rfl
    rw [this, ← hS]; unfold dropContents; simp
  have hy : Yard s' := h.next hs ⟨[], by rw [hP]; exact (List.append_nil _).symm⟩ (by rw [hdead]; exact h.whole) r0 r1 r2 r3 (by rw [hI]; exact h.init) (by rw [hL]; exact h.reg) (fun q x hx => ?_) (hpin.trans h.pins)
    (fun j z q hz za zh => ?_) (fun j z x hz za zo => ?_) (fun j z hz za zo => ?_) fun l => ?_
  · refine ⟨hy, hL, fun q hq => ?_⟩
    rw [hV, ite_eq_right fun hdy => ?_]
    exact absurd (hy.usable hq) hdy.2.2
  · rw [hD] at hx
    obtain ⟨x₀, hx₀, e⟩ := List.mem_map.1 hx
    obtain ⟨rfl, rfl⟩ := h.deps q x₀ hx₀
    rw [show firstSurv (s.S.view c) (s.S.view c).F.tail (3 :: (s.S.view c).ancs 3) = some 3 by simp [firstSurv, hs3]] at e
    exact ⟨rfl, e.symm⟩
  · obtain ⟨y, hy, ya, e, -⟩ := old hz za
    exact h.stores j y q hy ya (e ▸ zh)
  · obtain ⟨y, hy, ya, -, -, ho, -⟩ := old hz za
    exact Nat.lt_of_not_le fun hx => h.above hx ⟨y, hy, ya⟩ (ho x zo)
  · obtain ⟨y, hy, ya, -, e, -, ho⟩ := old hz za
    rw [e]; exact h.shares j y hy ya (ho zo)
  · rw [hV]
    split
    · nofun
    · exact h.small l

/-- After a derivation from the access to the lock value: the new authority is the last one, and the frame holds it. -/
theorem derived {p : Nat} (hs : Succ c (.derive 2 p .observe : Demand Θy) s o w s') :
    Yard s' ∧ w = (.normal, some (.desig s.S.A.length p)) ∧ s'.L = s.L ∧ s'.V = s.V ∧ s'.S.C = s.S.C ∧ s'.S.A = s.S.A ++ [⟨.observe, some 2, region s.S p, .frame (s.S.view c).top, true⟩] := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : s'.S = s.S.set (deriveEff (s.S.view c) 2 (region s.S p) .observe) := hS
  have hA : s'.S.A = s.S.A ++ [⟨.observe, some 2, region s.S p, .frame (s.S.view c).top, true⟩] := by rw [hS]; rfl
  have hL : s'.L = s.L := hs.2.2.2.2.1
  have hV : s'.V = s.V := hs.2.2.2.1
  have old : ∀ {j : Nat} {z : Authority}, s'.S.A[j]? = some z → s.S.A[j]? = some z ∨ z = ⟨.observe, some 2, region s.S p, .frame (s.S.view c).top, true⟩ := fun {j z} hz => by
    rw [hA] at hz
    by_cases hj : j < s.S.A.length
    · rw [List.getElem?_append_left hj] at hz; exact .inl hz
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hz
      cases hn : j - s.S.A.length with
      | zero => rw [hn] at hz; cases hz; exact .inr rfl
      | succ n => rw [hn] at hz; cases hz
  exact ⟨h.next hs ⟨[], by rw [hS]; exact (List.append_nil _).symm⟩ (by rw [hS]; exact h.whole) (by rw [hA, List.getElem?_append_left (lt_of_getElem? h.first)]) (by rw [hA, List.getElem?_append_left (lt_of_getElem? h.root)]) (by rw [hA, List.getElem?_append_left (Nat.lt_trans (by decide) (lt_of_getElem? h.slot))]; exact h.lent) (by rw [hA, List.getElem?_append_left (lt_of_getElem? h.slot)]) (by rw [hS]; exact h.init) (by rw [hL]; exact h.reg) (by rw [hS]; exact h.deps) (by rw [hS]; exact h.pins)
    (fun j z q hz za zh => (old hz).elim (fun hz => h.stores j z q hz za zh) fun e => by subst e; cases zh) (fun j z x hz za zo => (old hz).elim (fun hz => h.kin j z x hz za zo) fun e => by subst e; cases zo; decide) (fun j z hz za zo => (old hz).elim (fun hz => h.shares j z hz za zo) fun e => by subst e; rfl) (by rw [hV]; exact h.small), hs.2.2.2.2.2, hL, hV, by rw [hS]; rfl, hA⟩

/-- **After a creation that yields one access** (S2 C4), whatever the private frame: the created context has one frame, which holds the access, and the other authorities are the same. -/
theorem created {a : Nat} {sh : UnitShape} (hs : Succ c (.launch [a] sh [] : Demand Θy) s o w s') {y : Authority} (hy : s.S.A[a]? = some y) (ha : 4 ≤ a) :
    Yard s' ∧ s'.L = s.L ∧ s'.V = s.V ∧ s'.S.stk s.S.C.length = [s.S.nF] ∧ s'.S.A[a]? = some { y with holder := .frame s.S.nF } ∧ (∀ j z, j ≠ a → s.S.A[j]? = some z → s'.S.A[j]? = some z) ∧ s'.S.C = s.S.C ++ [⟨[s.S.nF], .live, (s.S.stk c).head?⟩] := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : s'.S = spawnEff s.S c [a] (sh.at s.S.P.length) := hS
  have hL : s'.L = s.L := hs.2.2.2.2.1
  have hV : s'.V = s.V := hs.2.2.2.1
  have hC : s'.S.C = s.S.C ++ [⟨[s.S.nF], .live, (s.S.stk c).head?⟩] := by rw [hS]; rfl
  have howner : ∀ i, shapeOwner (sh.at s.S.P.length).toShape (.frame s.S.nF) i = .frame s.S.nF := fun i => by
    unfold shapeOwner LocalShape.toShape
    rw [List.getElem?_map]
    cases (sh.at s.S.P.length)[i]? <;> rfl
  obtain ⟨roots, hroots, hA⟩ : ∃ roots : List Authority, (∀ z ∈ roots, z.origin = none ∧ z.holder = .frame s.S.nF) ∧ s'.S.A = mapI (fun j y => if j ∈ [a] then { y with holder := .frame s.S.nF } else y) 0 s.S.A ++ roots :=
    ⟨(rootIdx (sh.at s.S.P.length).toShape).map fun i => ⟨.modify, none, footprint s'.S.P (s.S.P.length + i), shapeOwner (sh.at s.S.P.length).toShape (.frame s.S.nF) i, true⟩,
      fun z hz => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact ⟨rfl, howner i⟩, by rw [hS]; rfl⟩
  have get : ∀ {j : Nat}, j < s.S.A.length → s'.S.A[j]? = (s.S.A[j]?).map fun y => if j ∈ [a] then { y with holder := .frame s.S.nF } else y := fun {j} hj => by
    rw [hA, List.getElem?_append_left (by rw [length_mapI]; exact hj), getElem?_mapI, Nat.zero_add]
  have same : ∀ (j : Nat) (z : Authority), j ≠ a → s.S.A[j]? = some z → s'.S.A[j]? = some z := fun j z hj hz => by
    rw [get (lt_of_getElem? hz), hz, Option.map_some, ite_eq_right (by simpa using hj)]
  have mine : s'.S.A[a]? = some { y with holder := .frame s.S.nF } := by rw [get (lt_of_getElem? hy), hy, Option.map_some, ite_eq_left (by simp)]
  have old : ∀ {j : Nat} {z : Authority}, s'.S.A[j]? = some z → (∃ x, s.S.A[j]? = some x ∧ z.active = x.active ∧ z.origin = x.origin ∧ z.mode = x.mode ∧ (z.holder = x.holder ∨ z.holder = .frame s.S.nF)) ∨ z.origin = none ∧ z.holder = .frame s.S.nF := fun {j z} hz => by
    by_cases hj : j < s.S.A.length
    · rw [get hj, List.getElem?_eq_getElem hj, Option.map_some] at hz
      refine .inl ⟨_, List.getElem?_eq_getElem hj, ?_⟩
      cases hz
      split
      · exact ⟨rfl, rfl, rfl, .inr rfl⟩
      · exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · rw [hA, List.getElem?_append_right (by rw [length_mapI]; exact Nat.le_of_not_lt hj)] at hz
      exact .inr (hroots z (List.mem_of_getElem? hz))
  have hold : ∀ {q : Nat}, q < 7 → ¬ s.S.P.length ≤ q := fun hq => by have : ground.length ≤ _ := h.base.len; have : ground.length = 7 := rfl; omega
  have hy' : Yard s' := h.next hs ⟨_, by rw [hS]; rfl⟩ (fun q hq => ?_) ((same 0 _ (by omega) h.first).trans h.first.symm) ((same 1 _ (by omega) h.root).trans h.root.symm) (fun z hz za => ?_) ((same 3 _ (by omega) h.slot).trans h.slot.symm) (fun q hq h₀ h₃ => ?_) (by rw [hL]; exact h.reg) (fun q x hx => ?_) (by rw [hS]; exact h.pins)
    (fun j z q hz za zh => ?_) (fun j z x hz za zo => ?_) (fun j z hz za zo => ?_) (by rw [hV]; exact h.small)
  · refine ⟨hy', hL, hV, ?_, mine, same, hC⟩
    unfold SC.stk; rw [hC]; simp
  · rw [hS]; show (if s.S.P.length ≤ q then false else s.S.dead q) = _
    rw [ite_eq_right (hold hq)]; exact h.whole q hq
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀, s.S.A[2]? = some z₀ := ⟨_, List.getElem?_eq_getElem (Nat.lt_trans (by decide) (lt_of_getElem? h.slot))⟩
    cases (same 2 _ (by omega) hz₀).symm.trans hz
    exact h.lent _ hz₀ za
  · rw [hS]; show (if s.S.P.length ≤ q then InitSt.uninit else s.S.I q) = _
    rw [ite_eq_right (hold hq)]; exact h.init q hq h₀ h₃
  · rw [hS] at hx
    have hx : x ∈ (if s.S.P.length ≤ q then [] else s.S.D q) := hx
    split at hx
    · cases hx
    · exact h.deps q x hx
  · rcases old hz with ⟨x, hx, e₁, -, -, e₃⟩ | ⟨-, e⟩
    · rw [zh] at e₃
      rcases e₃ with e₃ | e₃
      · exact h.stores j x q hx (e₁ ▸ za) e₃.symm
      · cases e₃
    · rw [e] at zh; cases zh
  · rcases old hz with ⟨x', hx, e₁, e₂, -⟩ | ⟨e, -⟩
    · exact h.kin j x' x hx (e₁ ▸ za) (e₂ ▸ zo)
    · rw [e] at zo; cases zo
  · rcases old hz with ⟨x', hx, e₁, e₂, e₃, -⟩ | ⟨e, -⟩
    · rw [e₃]; exact h.shares j x' hx (e₁ ▸ za) (e₂ ▸ zo)
    · rw [e] at zo; cases zo

/-- The cell of a created context whose private frame is this cell only: its root authority and its place. -/
theorem celled {a : Nat} (hs : Succ c (.launch [a] [(none, 0)] [] : Demand Θy) s o w s') : s'.S.A[s.S.A.length]? = some ⟨.modify, none, [s.S.P.length], .frame s.S.nF, true⟩ ∧ region s'.S s.S.P.length = [s.S.P.length] ∧ s'.S.flat.Usable s.S.P.length := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : s'.S = spawnEff s.S c [a] [(none, 0)] := hS
  have hP : s'.S.P = s.S.P ++ [⟨none, .frame s.S.nF, 0⟩] := by rw [hS]; rfl
  have hE := succ_extends hs
  have hnew : s'.S.P[s.S.P.length]? = some ⟨none, .frame s.S.nF, 0⟩ := by rw [hP]; simp
  have hlf : isLeaf s'.S.P s.S.P.length := fun r hr hp => by
    by_cases hlt : r < s.S.P.length
    · rw [hE.parent r hlt] at hp; exact absurd (WF3.parent_lt h.kernel.1.1.2 hp).1 (Nat.lt_asymm hlt)
    · have : r = s.S.P.length := by rw [hP] at hr; simp at hr; omega
      subst this; unfold parentOf at hp; rw [hnew] at hp; cases hp
  have hfp : footprint s'.S.P s.S.P.length = [s.S.P.length] := footprint_leaf hlf (by rw [hP]; simp)
  have hA : s'.S.A = mapI (fun j y => if j ∈ [a] then { y with holder := .frame s.S.nF } else y) 0 s.S.A ++ [⟨.modify, none, [s.S.P.length], .frame s.S.nF, true⟩] := by
    rw [← hfp, hS]; rfl
  refine ⟨by rw [hA, List.getElem?_append_right (by rw [length_mapI]; exact Nat.le_refl _), length_mapI, Nat.sub_self]; rfl, hfp, .frame hnew ?_ rfl (SC.mem_frames.2 ⟨s.S.C.length, ?_⟩)⟩
  · rw [hS]; show (if s.S.P.length ≤ s.S.P.length then false else _) = _; simp
  · rw [hS]; unfold SC.stk spawnEff; simp

/-- **A derivation in observation from the access of the entry, which its frame holds** (O1; B7.3). -/
theorem derives (hh : Holds s c f 2 .modify [1, 2]) : Legal c (.derive 2 0 .observe : Demand Θy) s := by
  have hk := h.kernel
  have hf : (s.S.view c).top ∈ s.S.frames := by rw [hh.top]; exact SC.mem_frames.2 ⟨c, hh.live⟩
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  have hx : (s.S.view c).ExercisableAt 2 .observe := .base hy ya (.inl rfl) (by rw [yh, hh.top])
  have hu := h.usable (show 0 < 7 by decide)
  have hreg : region s.S 0 = [1, 2] := (h.region_at (by decide)).trans (by decide)
  have hm : ∀ l ∈ region s.S 0, Access.Allows (effective s.S.flat 2 l) .observe := fun l hl => by
    have hl : l ∈ y.footprint := by rw [yl, ← hreg]; exact hl
    obtain ⟨h₁, -, h₃⟩ := effective_iff hy ya hl
    by_cases hj : ∃ j, OutstandingUse s.S 2 l j
    · rw [h₃ hj fun j z hz hj => ?_]
      · exact .inl rfl
      · -- what descends from the access derives from it directly
        obtain ⟨z', hz', za, hm, -⟩ := outstandingUse_iff.1 hj
        cases hz.symm.trans hz'
        obtain ⟨o, ho, hlt, hm⟩ := mem_chain hm
        have hzo : z.origin = some o := by unfold S3.org at ho; rw [show s.S.flat.A[j]? = _ from hz] at ho; exact ho
        rcases hm with e | hm
        · exact h.shares j z hz za (e ▸ hzo)
        · exfalso
          have ho4 := h.kin j z o hz za hzo
          have h₃ : s.S.flat.org 3 = some 1 := by unfold S3.org; rw [show s.S.flat.A[3]? = _ from h.slot]; rfl
          have h₁ : s.S.flat.org 1 = none := by unfold S3.org; rw [show s.S.flat.A[1]? = _ from h.root]; rfl
          have := (chain_lt hm : 2 < o)
          have e : o = 3 := by omega
          subst e
          rw [chain_cons h₃ (by decide), chain_none h₁] at hm
          cases List.mem_singleton.1 hm
    · rw [h₁ fun j hj' => hj ⟨j, hj'⟩]; exact .inl rfl
  -- the kernel conditions do not read the registry
  have hpre : KPre c (.derive 2 0 .observe : Demand Θy) s := (derive_ok (st := { s with L := ⟨[], []⟩ }) hk rfl hf hu hx hm).1
  exact ⟨hpre, derive_encapsulated h.library ⟨y, hy, by rw [yh, hh.top]⟩ hx, hu⟩

/-- **A creation that yields such an access** (B7.3–5; S2 C4), for every private frame. -/
theorem launches {a : Nat} {sh : UnitShape} (hsh : ShapeOK s.S.P.length (sh.at s.S.P.length).toShape) (hh : Holds s c f a .observe [1, 2]) (ho : s.S.flat.org a = some 2) : Legal c (.launch [a] sh [] : Demand Θy) s := by
  have hk := h.kernel
  have hne : s.S.stk c ≠ [] := List.ne_nil_of_mem hh.live
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  have hyo : y.origin = some 2 := by unfold S3.org at ho; rw [show s.S.flat.A[a]? = _ from hy] at ho; exact ho
  have hpar : ∀ x ∈ [a], OptP ((s.S.view c).A[x]?) (fun y => y.active = true ∧ y.holder = .frame (s.S.view c).top ∧ y.origin ≠ none) False := fun x hx => by
    cases List.mem_singleton.1 hx
    rw [show (s.S.view c).A[a]? = _ from hy]; exact ⟨ya, by rw [yh, hh.top], by rw [hyo]; nofun⟩
  have hck : EnterCheck s.S c [a] := ⟨hne, hpar, fun i hi => (by cases hi), fun x hx => (by
    cases List.mem_singleton.1 hx
    have hg : (enterEffC s.S c [a] []).A[a]? = some { y with holder := .frame s.S.nF } := by
      show (mapI (fun j y => if j ∈ [a] then { y with holder := .frame s.S.nF } else y) 0 s.S.A ++ _)[a]? = _
      rw [List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, Nat.zero_add, hy, Option.map_some, ite_eq_left (by simp)]
    unfold ParamOriginHidden
    rw [show ((enterEffC s.S c [a] []).view c).A[a]? = _ from hg]
    intro e; rw [show ({ y with holder := .frame s.S.nF } : Authority).mode = y.mode from rfl, ym] at e; cases e), enter_anchored hk hne hpar⟩
  refine ⟨(spawn_checks hk hsh).2 hck, h.encapsulated fun o lbl hl => ?_, nofun, nofun⟩
  cases List.mem_singleton.1 hl
  exact ⟨trivial, fun l hl e => (by
    subst e
    have : s.S.P.length ≤ 2 := hl
    have h₁ : ground.length ≤ _ := h.base.len
    have h₂ : ground.length = 7 := rfl
    omega), trivial⟩

/-! ## The end of a frame -/

/-- What survives a frame that is not the base frame has its anchor and its origin (S1 §73.2, §73.4). -/
theorem vacates (hf : f ≠ 0) {R : List Nat} (hstk : s.S.stk c = f :: R) : Vacates Θy s.S c f := by
  obtain ⟨hs0, hs1, hs3⟩ := h.remains hf hstk
  refine ⟨fun q _ _ x hx => ?_, fun j z hz ho hsv => ?_, fun q _ _ l _ => ⟨by unfold S3.pin; rw [show s.S.flat.pins = [] from h.pins]; rfl, id⟩⟩
  · obtain ⟨-, rfl⟩ := h.deps q x hx
    exact ⟨3, .head _, hs3⟩
  · have za : z.active = true := by unfold Survives at hsv; rw [show (s.S.view c).A[j]? = _ from hz] at hsv; exact hsv.1
    obtain ⟨o, hzo⟩ := Option.ne_none_iff_exists'.1 ho
    have hoj : s.S.flat.org j = some o := by unfold S3.org; rw [show s.S.flat.A[j]? = _ from hz]; exact hzo
    have hlt : o < j := h.kernel.1.1.2.origins j z o hz hzo
    have hm : ∀ x, x = o ∨ x ∈ s.S.flat.ancs o → x ∈ s.S.flat.ancs j := fun x hx => by
      show x ∈ chain s.S.flat.org j
      rw [chain_cons hoj hlt, List.mem_cons]; exact hx
    match o, h.kin j z o hz za hzo, hm with
    | 0, _, hm => exact ⟨0, hm 0 (.inl rfl), hs0⟩
    | 1, _, hm => exact ⟨1, hm 1 (.inl rfl), hs1⟩
    | 3, _, hm => exact ⟨3, hm 3 (.inl rfl), hs3⟩
    | 2, _, hm =>
      obtain ⟨y, hy, ya⟩ : s.S.flat.Active 2 := I2.origin_active h.kernel.1.2.1.1.2.1 hz hzo za
      refine ⟨0, hm 0 (.inr ?_), hs0⟩
      show 0 ∈ chain s.S.flat.org 2
      rw [chain_cons (show s.S.flat.org 2 = some 0 by unfold S3.org; rw [hy]; exact h.lent y hy ya) (by decide)]
      exact .head _

/-- The controller does not die with such a frame. -/
theorem stays (hf : f ≠ 0) {S' : SC} {p : Nat} (hp : ReparentAux.Pop s.S S' c f p) (hP : S'.P = s.S.P) (hd : S'.dead = s.S.dead) : ¬ Dying s.S S' 2 := fun hdy =>
  hdy.2.2 (.frame (show S'.P[2]? = _ by rw [hP]; exact h.places 2 (by decide)) (show S'.dead 2 = false by rw [hd]; exact h.whole 2 (by decide)) rfl ((ReparentAux.Pop.mem_frames h.kernel.1.1.1.nodup hp).2 ⟨h.frame₀, Ne.symm hf⟩))

/-- No content owes an end, so each value can end (B2.3.2). -/
theorem ending {d : Demand Θy} : EndsOK c d s .exit := fun q _ _ l hl => by
  obtain ⟨⟨l', v⟩, hm, rfl⟩ := List.mem_map.1 hl
  obtain ⟨x, -, e⟩ := List.mem_map.1 hm
  cases e; exact h.small l'

/-- Each value can end, at each boundary. -/
theorem ends_any (c : Nat) {q : Nat} {k : Boundary} : Θy.EndAdmissible ⟨c, s⟩ (partAt s q) k := by
  have key : ∀ v ∈ ((region s.S q).map fun l => (l, s.V l)).map (·.2), v ≠ some 49 := fun v hv => by
    obtain ⟨⟨l', v'⟩, hm, rfl⟩ := List.mem_map.1 hv
    obtain ⟨x, -, e⟩ := List.mem_map.1 hm
    cases e; exact h.small l'
  show dueF ⟨c, s⟩ (partAt s q) k
  cases k <;> first | exact key | exact trivial

/-- **The C7 of a context that has one frame is legal** (B7.11; S2 C7, C22). -/
theorem finishes (hc : c ≠ 0) (hf : f ≠ 0) (hstk : s.S.stk c = [f]) : Legal c (.finish : Demand Θy) s := by
  have hk := h.kernel
  have hlive : s.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hpar := hk.1.1.1.rooted c hc hlive
  have hp := termEffC_pop hk.1.1.1.nodup (by rw [hstk]; rfl) hpar
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl] at hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (h.vacates hf hstk).clauses hk hp rfl
  have hparent : OptP (s.S.ctxParent c) (fun p => p ∈ s.S.frames ∧ p ∉ s.S.stk c) False := by
    cases e : s.S.ctxParent c with
    | none => exact absurd e hpar
    | some p =>
      have hpf := hp.pf
      rw [e] at hpf
      have hfm : f ∈ s.S.frames := SC.mem_frames.2 ⟨c, by rw [hstk]; exact .head _⟩
      obtain ⟨m₁, m₂⟩ := hk.1.1.1.parent f hfm p hpf
      exact ⟨m₁, fun hm => by rw [hstk] at hm; have := List.mem_singleton.1 hm; omega⟩
  refine ⟨⟨hc, by rw [hstk]; rfl, hparent, h₁, h₂, h₃, h₄⟩, h.encapsulated fun o lbl hl => ?_, h.ending⟩
  cases List.mem_singleton.1 hl
  exact ⟨trivial, fun l hl e => (by subst e; exact h.stays hf hp rfl rfl hl), trivial⟩

/-- **The O7 of the entry is legal** (B4.6.1; S1 §73; S2 C6, C22). -/
theorem leaves {R : List Nat} {g : Nat} (hf : f ≠ 0) (hstk : s.S.stk c = f :: g :: R) : Legal c (.bootExit : Demand Θy) s := by
  have hk := h.kernel
  have hcall : (s.S.stk c).tail ≠ [] := by rw [hstk]; nofun
  have hp := exitEffC_pop hk.1.1.1.nodup hcall
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl] at hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (h.vacates hf hstk).clauses hk hp rfl
  refine ⟨⟨hcall, h₁, h₂, h₃, h₄⟩, h.encapsulated fun o lbl hl => ?_, h.ending⟩
  cases List.mem_singleton.1 hl
  exact ⟨trivial, fun l hl e => (by subst e; exact h.stays hf hp rfl rfl hl), trivial⟩

/-! ## What the steps make of the places (B4.7.2) -/

theorem line : s.S.flat.ancs 3 = [1] ∧ s.S.flat.ancs 1 = [] := by
  have h₃ : s.S.flat.org 3 = some 1 := by unfold S3.org; rw [show s.S.flat.A[3]? = _ from h.slot]; rfl
  have h₁ : s.S.flat.org 1 = none := by unfold S3.org; rw [show s.S.flat.A[1]? = _ from h.root]; rfl
  have e : chain s.S.flat.org 1 = [] := chain_none h₁
  exact ⟨(chain_cons h₃ (by decide)).trans (by rw [e]), e⟩

/-- **Between two states of the invariant with the same places, no place gets a dependence**: only the lock value and its slot bear some, and they are the same. -/
theorem same_seats (h' : Yard s') (hs : Succ c d s o w s') (hP : s'.S.P = s.S.P) {q r : Nat} {x : Dependence} (hx : Seat Θy s' q r x) : Seat Θy s q r x := by
  -- an authority that a place holds is one of the two
  have held : ∀ {b : Nat} {y : Authority}, s'.S.A[b]? = some y → y.active = true → y.holder = .place r → s.S.A[b]? = some y ∧ s'.S.flat.ancs b = s.S.flat.ancs b := fun {b y} hy ya hh => by
    rcases h'.stores b y r hy ya hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.root.trans (h'.root.symm.trans hy), h'.line.2.trans h.line.2.symm⟩
    · exact ⟨h.slot.trans (h'.slot.symm.trans hy), h'.line.1.trans h.line.1.symm⟩
  refine ⟨by have := hx.belongs; unfold Belongs at this ⊢; rwa [hP] at this, ?_, fun a e => ?_⟩
  · have ho := hx.own
    cases x with
    | holds b => obtain ⟨y, hy, ya, hh⟩ := ho; exact ⟨y, (held hy ya hh).1, ya, hh⟩
    | origin z => obtain ⟨b, y, hy, ya, hh, hz⟩ := ho; exact ⟨b, y, (held hy ya hh).1, ya, hh, (held hy ya hh).2 ▸ hz⟩
    | direct l => obtain ⟨b, y, hy, ya, hh, hl⟩ := ho; exact ⟨b, y, (held hy ya hh).1, ya, hh, hl⟩
    | owns u =>
      obtain ⟨⟨pl, hu, hpo⟩, hus⟩ := ho
      have hu : s.S.P[u]? = some pl := hP ▸ hu
      exact ⟨⟨pl, hu, hpo⟩, ((succ_usable h.kernel hs (lt_of_getElem? hu)).1 hus).1⟩
    | anchor z =>
      obtain ⟨rfl, rfl⟩ := h'.deps r z ho
      exact h.kernel.2.2 3 _ 1 h.slot rfl nofun rfl (h.usable (by decide))
    | duty u =>
      obtain ⟨-, ⟨-, c', k, hn⟩, -⟩ := ho
      exact absurd (h'.ends_any c') hn
    | pin b => obtain ⟨ob, h₁, -⟩ := ho; rw [h'.pins] at h₁; cases h₁
    | indirect | parent => exact ho.elim
  · subst e
    obtain ⟨-, rfl⟩ := h'.deps r a hx.own
    exact ⟨_, h.slot, rfl⟩

end Yard

end Ern.Corpus.ControlFlow.Yard
