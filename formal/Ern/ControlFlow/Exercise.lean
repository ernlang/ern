import Ern.ControlFlow.Pointer

/-!
# The exercise of a stored authority (S1 §43, §66–§68, §72.3; B6.6.3–4)

An authority stored in a place is exercised through accesses to this place, up to the current frame:

* `exercise_stored`, `exercise_framed`: one link, in both directions: the authority is active and its own mode permits the request, and the current frame has a right of this mode on its holder, with an effective mode on **all** its leaves;
  `exercise_route`: the whole route, whose length is any;
* `Borrowed`: the route of two links, through a receiver of the mode `mr` and a stored authority of the mode `ms`, without another obstacle. `table_read`, `table_write`: an `Observe` receiver is enough to read, and an ordinary write asks for both `Modify`. The five
  lines of B6.6.3 follow. `table_shared`: a shared modification (O11) asks for no `Modify`, but for its own contract;
* `no_holder`: without a sufficient access to its holder, the frame does not exercise the authority, whatever else holds of the environment; `exercise_framed` gives the converse case of a derivative that the frame has received apart;
* `entry_reveals`, `entry_observes`, `entry_conceals`: the condition O6.3 on the successor of the entry.

The effective mode on the leaves of the final operation is another condition than the exercise.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {s : S3} {x p : Nat} {y : Authority} {m : Mode}

/-! ## One link, and the whole route (S1 §43) -/

/-- **A stored authority is exercised through its holder** (S1 §43; B6.6.3): it is active, its own mode permits the request, and the current frame has a right of this mode on every leaf of the holder. -/
theorem exercise_stored (hy : s.A[x]? = some y) (hh : y.holder = .place p) : s.ExercisableAt x m ↔ y.active = true ∧ m.le y.mode ∧ HasRight s m p := by
  constructor
  · intro h
    cases h with
    | base h₁ _ _ h₂ => cases Option.some.inj (hy.symm.trans h₁); rw [hh] at h₂; cases h₂
    | held h₁ h₂ h₃ h₄ h₅ h₆ =>
      cases Option.some.inj (hy.symm.trans h₁); rw [hh] at h₄; cases h₄
      refine ⟨h₂, h₃, _, List.mem_range.2 ?_, h₅, h₆⟩
      cases h₅ with
      | base h _ _ _ => exact lt_of_getElem? h
      | held h _ _ _ _ _ => exact lt_of_getElem? h
  · rintro ⟨h₁, h₂, b, -, h₃, h₄⟩
    exact .held hy h₁ h₂ hh h₃ h₄

/-- An authority that a frame holds is exercised by this frame alone, in its own name (S1 §43): no holder intervenes. -/
theorem exercise_framed {f : Nat} (hy : s.A[x]? = some y) (hh : y.holder = .frame f) : s.ExercisableAt x m ↔ y.active = true ∧ m.le y.mode ∧ f = s.top := by
  constructor
  · intro h
    cases h with
    | base h₁ h₂ h₃ h₄ => cases Option.some.inj (hy.symm.trans h₁); rw [hh] at h₄; cases h₄; exact ⟨h₂, h₃, rfl⟩
    | held h₁ _ _ h₄ _ _ => cases Option.some.inj (hy.symm.trans h₁); rw [hh] at h₄; cases h₄
  · rintro ⟨h₁, h₂, rfl⟩
    exact .base hy h₁ h₂ hh

/-- A route of the mode `m` to the authority `x`, from the one that the current frame holds: the accesses to the successive holders, the last one first (S1 §43). -/
def RouteTo (s : S3) (m : Mode) : Nat → List Nat → Prop
  | x, [] => ∃ y, s.A[x]? = some y ∧ y.active = true ∧ m.le y.mode ∧ y.holder = .frame s.top
  | x, b :: l => (∃ y p, s.A[x]? = some y ∧ y.active = true ∧ m.le y.mode ∧ y.holder = .place p ∧ ∀ l ∈ footprint s.P p, Access.Allows (effective s b l) m) ∧ RouteTo s m b l

/-- **The recursive rule** (S1 §43; B6.6.3): an authority is exercised at a mode exactly when a finite route leads to it from the current frame, and each of its links is active, has an own mode that permits the request, and covers the next holder entirely. -/
theorem exercise_route : s.ExercisableAt x m ↔ ∃ l, RouteTo s m x l := by
  constructor
  · intro h
    induction h with
    | base h₁ h₂ h₃ h₄ => exact ⟨[], _, h₁, h₂, h₃, h₄⟩
    | held h₁ h₂ h₃ h₄ _ h₆ ih => obtain ⟨l, hl⟩ := ih; exact ⟨_ :: l, ⟨_, _, h₁, h₂, h₃, h₄, h₆⟩, hl⟩
  · rintro ⟨l, hl⟩
    induction l generalizing x with
    | nil => obtain ⟨y, h₁, h₂, h₃, h₄⟩ := hl; exact .base h₁ h₂ h₃ h₄
    | cons b l ih => obtain ⟨⟨y, p, h₁, h₂, h₃, h₄, h₅⟩, hl⟩ := hl; exact .held h₁ h₂ h₃ h₄ (ih hl) h₅

/-- Each link of a route is active, and its own mode permits the request: an intermediate access of a lesser mode stops it. -/
theorem route_links : ∀ {l : List Nat} {x : Nat}, RouteTo s m x l → ∀ b ∈ x :: l, ∃ y, s.A[b]? = some y ∧ y.active = true ∧ m.le y.mode
  | [], _, ⟨y, h₁, h₂, h₃, _⟩, b, hb => by cases List.mem_singleton.1 hb; exact ⟨y, h₁, h₂, h₃⟩
  | _ :: _, _, ⟨⟨y, _, h₁, h₂, h₃, _⟩, hl⟩, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨y, h₁, h₂, h₃⟩
    · exact route_links hl b hb

/-- **Without a sufficient access to its holder, a stored authority is not exercised** (S1 §43; B6.6.3, B6.7.3): the integrity of the environment does not give this access. -/
theorem no_holder (hy : s.A[x]? = some y) (hh : y.holder = .place p) (hn : ¬ HasRight s m p) : ¬ s.ExercisableAt x m := fun h => hn ((exercise_stored hy hh).1 h).2.2

/-! ## The route of two links (B6.6.3) -/

/-- **A capture reached through a borrowed receiver**, without another obstacle (B6.6.3): the current frame holds the access `r` of the own mode `mr`, whose effective mode on the holder `p` is the same; it is the only one through which the frame can modify `p`; the
authority `x`, of the own mode `ms`, is stored in `p`, with the same effective mode on the leaves `ls` of the use. The rows of the table differ by the two modes only. -/
structure Borrowed (s : S3) (mr ms : Mode) (r p x : Nat) (ls : List Nat) : Prop where
  receiver : ∃ y, s.A[r]? = some y ∧ y.active = true ∧ y.mode = mr ∧ y.holder = .frame s.top
  clear : ∀ l ∈ footprint s.P p, effective s r l = some mr
  only : ∀ b, s.ExercisableAt b .modify → (∀ l ∈ footprint s.P p, Access.Allows (effective s b l) .modify) → b = r
  stored : ∃ y, s.A[x]? = some y ∧ y.active = true ∧ y.mode = ms ∧ y.holder = .place p
  effect : ∀ l ∈ ls, effective s x l = some ms

variable {mr ms : Mode} {r : Nat} {ls : List Nat}

theorem Borrowed.observes (h : Borrowed s mr ms r p x ls) : s.ExercisableAt x .observe := by
  obtain ⟨y, hy, ya, -, yh⟩ := h.receiver
  obtain ⟨z, hz, za, -, zh⟩ := h.stored
  refine .held hz za (.inl rfl) zh (.base hy ya (.inl rfl) yh) fun l hl => ?_
  rw [h.clear l hl]; exact .inl rfl

/-- The capture is exercised for a modification exactly when both accesses are of the mode `Modify` (S1 §43). -/
theorem Borrowed.modifies (h : Borrowed s mr ms r p x ls) : s.ExercisableAt x .modify ↔ mr = .modify ∧ ms = .modify := by
  obtain ⟨y, hy, ya, ym, yh⟩ := h.receiver
  obtain ⟨z, hz, za, zm, zh⟩ := h.stored
  rw [exercise_stored hz zh, zm]
  constructor
  · rintro ⟨-, h₂, b, -, h₃, h₄⟩
    cases h.only b h₃ h₄
    obtain ⟨-, h₅, -⟩ := (exercise_framed hy yh).1 h₃
    rw [ym] at h₅
    exact ⟨h₅.resolve_left nofun, h₂.resolve_left nofun⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨za, .inr rfl, r, List.mem_range.2 (lt_of_getElem? hy), .base hy ya (.inr ym) yh, fun l hl => ?_⟩
    rw [h.clear l hl]; exact .inr rfl

/-- **The reads of the table** (B6.6.3; S1 §66): whatever the two modes are, only the conditions on the leaves remain. -/
theorem table_read (h : Borrowed s mr ms r p x ls) : Read3Pre s x ls ↔ (∀ l ∈ ls, LeafOfUsable s l) ∧ (∀ l ∈ ls, s.I l = .init) ∧ ∀ l ∈ ls, DepsValid s l :=
  ⟨fun k => ⟨k.usable, k.init, k.anchorsValid⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h.observes, fun l hl => by rw [h.effect l hl]; nofun, h₃⟩⟩

/-- **The ordinary writes of the table** (B6.6.3; S1 §67): both modes are `Modify`, and the conditions on the leaves hold. -/
theorem table_write (h : Borrowed s mr ms r p x ls) : Write3Pre s x ls ↔ (mr = .modify ∧ ms = .modify) ∧ (∀ l ∈ ls, LeafOfUsable s l) ∧
    (∀ l ∈ ls, ∀ b ∈ List.range s.A.length, b ≠ x → effective s b l = none) ∧ ∀ l ∈ ls, DepsValid s l :=
  ⟨fun k => ⟨h.modifies.1 k.exercisable, k.usable, k.exclusive, k.anchorsValid⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h.modifies.2 h₁, fun l hl => by rw [h.effect l hl, h₁.2], h₃, h₄⟩⟩

/-- The row `Observe`, `Observe`, read: admitted. -/
theorem line_observe_observe (h : Borrowed s .observe .observe r p x ls) (h₁ : ∀ l ∈ ls, LeafOfUsable s l) (h₂ : ∀ l ∈ ls, s.I l = .init) (h₃ : ∀ l ∈ ls, DepsValid s l) : Read3Pre s x ls := (table_read h).2 ⟨h₁, h₂, h₃⟩

/-- The row `Observe`, `Modify`, read: admitted. -/
theorem line_observe_modify (h : Borrowed s .observe .modify r p x ls) (h₁ : ∀ l ∈ ls, LeafOfUsable s l) (h₂ : ∀ l ∈ ls, s.I l = .init) (h₃ : ∀ l ∈ ls, DepsValid s l) : Read3Pre s x ls := (table_read h).2 ⟨h₁, h₂, h₃⟩

/-- The row `Observe`, `Modify`, write: rejected, whatever the leaves are. -/
theorem line_observe_modify_write (h : Borrowed s .observe .modify r p x ls) : ¬ Write3Pre s x ls := fun k => nomatch ((table_write h).1 k).1.1

/-- The row `Modify`, `Modify`, write: admitted, if the write is compatible with the other rights on its leaves. -/
theorem line_modify_modify (h : Borrowed s .modify .modify r p x ls) (h₁ : ∀ l ∈ ls, LeafOfUsable s l) (h₂ : ∀ l ∈ ls, ∀ b ∈ List.range s.A.length, b ≠ x → effective s b l = none) (h₃ : ∀ l ∈ ls, DepsValid s l) : Write3Pre s x ls :=
  (table_write h).2 ⟨⟨rfl, rfl⟩, h₁, h₂, h₃⟩

/-- The row `Modify`, `Observe`, write through the observation: rejected, whatever the leaves are. -/
theorem line_modify_observe (h : Borrowed s .modify .observe r p x ls) : ¬ Write3Pre s x ls := fun k => nomatch ((table_write h).1 k).1.2

/-- **A shared modification** (O11; S1 §68; S2 C39) is not an ordinary write: no mode of the route is asked for beyond `Observe`, and the leaves are those that their contract declares shared. -/
theorem table_shared {k : K} (h : Borrowed s mr ms r p x ls) : WriteSharedPre k s x ls ↔ (∀ l ∈ ls, LeafOfUsable s l) ∧ (∀ l ∈ ls, k.SharedMutable l) ∧ ∀ l ∈ ls, DepsValid s l :=
  ⟨fun q => ⟨q.usable, q.shared, q.depsValid⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h.observes, fun l hl => by rw [h.effect l hl]; nofun, h₃⟩⟩

/-! ## The entry of a call (S1 §72.3; B6.6.4) -/

/-- **A receiver that gives access to the holder defeats O6.3** (S1 §72.3; B6.6.4), in the successor `s` of the entry: if the callee has a right, of any mode, on the place that holds the direct origin `x` of a `Modify` parameter, this origin is exercisable there, even without an
effective mode on a leaf of the parameter. -/
theorem entry_reveals {b : Nat} {z : Authority} (hz : s.A[b]? = some z) (zm : z.mode = .modify) (zo : z.origin = some x) (hy : s.A[x]? = some y) (ya : y.active = true) (hh : y.holder = .place p) (hm : m.le y.mode) (hr : HasRight s m p) : ¬ ParamOriginHidden s b := by
  unfold ParamOriginHidden
  rw [hz]
  intro h
  have h := h zm
  rw [zo] at h
  have hx : s.ExercisableAt x m := (exercise_stored hy hh).2 ⟨ya, hm, hr⟩
  cases m with
  | observe => exact h.1 hx
  | modify => exact h.2 hx

/-- The condition bears on the `Modify` parameters only: an `Observe` parameter says nothing of its own origin (B6.6.4). -/
theorem entry_observes {b : Nat} {z : Authority} (hz : s.A[b]? = some z) (zm : z.mode = .observe) : ParamOriginHidden s b := by
  unfold ParamOriginHidden
  rw [hz]
  exact fun h => by rw [zm] at h; cases h

/-- Without a right of the callee on the holder, the origin stays hidden (S1 §72.3): this is the positive contrast of B6.6.4, for a derivative transmitted alone or with an access to an independent part. -/
theorem entry_conceals {b : Nat} {z : Authority} (hz : s.A[b]? = some z) (zo : z.origin = some x) (hy : s.A[x]? = some y) (hh : y.holder = .place p) (ho : ¬ HasRight s .observe p) (hm : ¬ HasRight s .modify p) : ParamOriginHidden s b := by
  unfold ParamOriginHidden
  rw [hz]
  intro _
  rw [zo]
  exact ⟨no_holder hy hh ho, no_holder hy hh hm⟩

end

end Ern.ControlFlow
