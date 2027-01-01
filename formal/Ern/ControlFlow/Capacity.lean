import Ern.ControlFlow.Closed

/-!
# The capacity of the local provider (B2.1.4)

* the static bound of a plan (`Plan.peak`), computed on the plan alone: the units that are due together
  add up, exclusive alternatives take their maximum, and the closing of a scope counts the bound of each
  action that its body may register while the unit of the scope is still due;
* its invariant on the control (`Ctl.Room`), kept by every step of the control (`move_room`): one turn of a
  repetition is enough, since the due units at its start are those of its entry;
* the isolation of the reserved places, provider and owner slots, at elaboration (`Plan.Tidy`) and in the
  state (`Reserved`), and its preservation, for the direct and the indirect effects of each operation;
* the load of a state (`load`), equal to the size of the due units of the control on every reached prefix
  (`fragment_held`), without any hypothesis on the success or on the legality of an operation;
* **`capacity_suffices`**: at each automatic O14 of the fragment, on both machines, the static
  preconditions hold, the load and the demand fit the bound, and the class `fail` is excluded;
* `if02_on_fragment`: on this domain every legal and enabled request is in the class `ok` of `IF-02` (B1.1.6).

The fragment is a finite structured plan without extension head, in one invocation of the only live context,
whose automatic units use one provider and slots of its frame, with static shapes. The bound counts
structural places. It is neither a number of bytes nor a bound for calls, recursion, alignment or
fragmentation (B2.1.4). A payload and a prepared value are bindings of the control and take no place; the
storage of their evaluation is that of the regions which the plan opens for it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The static bound of a plan (B2.1.4) -/

/-- The number of structural places of the unit that a scope or region requires (B2.1.3–4). -/
def ScopeDecl.size (d : ScopeDecl) : Nat :=
  match d.unit with
  | some u => u.shape.length
  | none => 0

/-- The bound of a scope, from that of its body and from that of the actions which its body may leave
registered: the closing of a lexical scope runs them with its unit still due, and a region leaves them to
the enclosing lexical scope (B2.7.1, B2.8.1). -/
def ScopeDecl.around (d : ScopeDecl) (b : Nat × Nat) : Nat × Nat :=
  if d.region then (d.size + b.1, b.2) else (d.size + max b.1 b.2, 0)

/-- The bounds of a plan (B2.1.4): the units due at once during its run, and those due at once during one of
the actions that it leaves registered in the enclosing activation. A call adds nothing: the units of the callee are supplied by
its own provider to its own slots (B4.5.3). -/
def Plan.bounds : Plan Θ X → Nat × Nat
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => (0, 0)
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q =>
      (max p.bounds.1 q.bounds.1, max p.bounds.2 q.bounds.2)
  | .loop p | .block _ _ p => p.bounds
  | .scope d p => d.around p.bounds
  | .register a p => (0, (a.region.around p.bounds).1)

theorem ScopeDecl.around_mono (d : ScopeDecl) {b b' : Nat × Nat} (h₁ : b.1 ≤ b'.1) (h₂ : b.2 ≤ b'.2) :
    (d.around b).1 ≤ (d.around b').1 ∧ (d.around b).2 ≤ (d.around b').2 := by
  unfold ScopeDecl.around; split <;> constructor <;> simp only <;> omega

/-- The body of an action placed on an edge is within the bounds of the body (B2.1.4). -/
theorem Plan.atEdge_bounds (v : Option Way) : ∀ (p : Plan Θ X),
    (p.atEdge v).bounds.1 ≤ p.bounds.1 ∧ (p.atEdge v).bounds.2 ≤ p.bounds.2
  | .op _ _ p q | .seq p q | .cond _ p q => by
    have h₁ := atEdge_bounds v p
    have h₂ := atEdge_bounds v q
    simp only [Plan.atEdge, Plan.bounds]; omega
  | .edge w p q => by
    have h₁ := atEdge_bounds v p
    have h₂ := atEdge_bounds v q
    unfold Plan.atEdge
    split <;> simp only [Plan.bounds] <;> omega
  | .loop p | .block _ _ p => atEdge_bounds v p
  | .scope d p => d.around_mono (atEdge_bounds v p).1 (atEdge_bounds v p).2
  | .register _ _ | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- The bound of the units due at once during the run of a plan (B2.1.4). -/
def Plan.peak (p : Plan Θ X) : Nat := p.bounds.1

/-- The bound of the actions that a plan leaves registered (B2.1.4, B2.7.1). -/
def Plan.left (p : Plan Θ X) : Nat := p.bounds.2

/-- The bound of the run of a registered action, in its own region (B2.7.3). -/
def Action.peak (a : Action Θ X) : Nat := (a.decl.region.around a.body.bounds).1

/-! ## The due units and the remaining control -/

/-- The due unit of an activation with its number of places (B2.2.2, B2.8.1). -/
def Activation.due (A : Activation Θ X) : List (UnitRef × Nat) := A.unit.toList.map (·, A.decl.size)

/-- The due units of the live activations of a control, the innermost first (B2.2.2). -/
def Ctl.dues (q : Ctl Θ X) : List (UnitRef × Nat) := q.live.flatMap (·.1.due)

/-- The number of places of a list of units. -/
def total (l : List (UnitRef × Nat)) : Nat := (l.map (·.2)).sum

/-- The number of places of the due units held by continuations. -/
def dueK (k : List (Kont Θ X)) : Nat := total ((liveK k).flatMap (·.1.due))

theorem total_append (l l' : List (UnitRef × Nat)) : total (l ++ l') = total l + total l' := by
  simp [total]

theorem Activation.due_le (A : Activation Θ X) : total A.due ≤ A.decl.size := by
  unfold Activation.due total
  cases A.unit <;> simp

/-- The room that the continuations `k` need within `M`, with `g` the bound of the actions that the active
evaluation leaves registered: each remaining plan fits with the units due at its start, and so does each
registered or selected action with the unit of its activation. The continuations are those of one invocation: each one has its
own bound (B4.5.3). -/
def RoomK (M : Nat) : Nat → List (Kont Θ X) → Prop
  | _, [] => True
  | g, .seq p :: k | g, .loop p :: k => dueK k + p.peak ≤ M ∧ RoomK M (max g p.left) k
  | g, .block _ _ :: k => RoomK M g k
  | g, .scope A :: k => dueK k + A.decl.size + (if A.decl.region then 0 else g) ≤ M ∧
      (∀ a ∈ A.acts, dueK k + A.decl.size + a.peak ≤ M) ∧ RoomK M (if A.decl.region then g else 0) k
  | _, .closing _ _ A _ t :: k => dueK k + A.decl.size ≤ M ∧
      (∀ a, .act a ∈ t → dueK k + A.decl.size + a.peak ≤ M) ∧ RoomK M 0 k
  | _, .frame _ :: _ => False

/-- The room that a control needs within `M` (B2.1.4). An entered activation has no unit yet. -/
def Ctl.Room (M : Nat) (q : Ctl Θ X) : Prop :=
  match q.cur with
  | .run p => dueK q.kont + p.peak ≤ M ∧ RoomK M p.left q.kont
  | .leave _ => RoomK M 0 q.kont
  | .opening A p => A.unit = none ∧ dueK q.kont + A.decl.size + p.peak ≤ M ∧
      RoomK M p.left (.scope A :: q.kont)
  | .close _ A t => dueK q.kont + A.decl.size ≤ M ∧
      (∀ a, .act a ∈ t → dueK q.kont + A.decl.size + a.peak ≤ M) ∧ RoomK M 0 q.kont

theorem RoomK.mono {M : Nat} : ∀ {k : List (Kont Θ X)} {g g' : Nat}, g' ≤ g → RoomK M g k → RoomK M g' k
  | [], _, _, _, _ => trivial
  | .seq p :: k, g, g', h, ⟨h₁, h₂⟩ | .loop p :: k, g, g', h, ⟨h₁, h₂⟩ => ⟨h₁, RoomK.mono (by omega) h₂⟩
  | .block _ _ :: k, _, _, h, h₁ => RoomK.mono (k := k) h h₁
  | .scope A :: k, g, g', h, ⟨h₁, h₂, h₃⟩ => by
    refine ⟨?_, h₂, RoomK.mono ?_ h₃⟩ <;> revert h₁ <;> split <;> omega
  | .closing .. :: k, _, _, _, h => h
  | .frame _ :: _, _, _, _, h => h

/-- The units due at the end of an evaluation fit (B2.1.4). -/
theorem RoomK.due_le {M : Nat} : ∀ {k : List (Kont Θ X)} {g : Nat}, RoomK M g k → dueK k ≤ M
  | [], _, _ => by simp [dueK, liveK, total]
  | .seq p :: k, _, h | .loop p :: k, _, h => by
    show dueK k ≤ M
    have := h.1; omega
  | .block _ _ :: k, _, h => RoomK.due_le (k := k) h
  | .scope A :: k, _, h => by
    have h₁ := h.1
    have : dueK (.scope A :: k) = total A.due + dueK k := total_append ..
    have := A.due_le; omega
  | .closing w v A a t :: k, _, h => by
    have h₁ := h.1
    have : dueK (.closing w v A a t :: k) = total A.due + dueK k := total_append ..
    have := A.due_le; omega
  | .frame _ :: _, _, h => h.elim

/-- The due units of a control fit in its room (B2.1.4). -/
theorem Ctl.Room.due_le {M : Nat} {q : Ctl Θ X} (h : q.Room M) : total q.dues ≤ M := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  cases cur with
  | run p => exact RoomK.due_le h.2
  | leave w => exact RoomK.due_le h
  | opening A p =>
    have : total (Ctl.dues ⟨ph, env, pay, .opening A p, k, n⟩) = total A.due + dueK k := total_append ..
    have := A.due_le; have h := h.2.1; simp only at h; omega
  | close w A t =>
    have : total (Ctl.dues ⟨ph, env, pay, .close w A t, k, n⟩) = total A.due + dueK k := total_append ..
    have := A.due_le; have h := h.1; simp only at h; omega

/-- An update of the enclosing lexical activation that keeps its declaration and its unit, and adds only
actions counted by `g`, keeps the due units and the room. -/
theorem onLexical_room {M : Nat} {f : Activation Θ X → Activation Θ X} (hd : ∀ A, (f A).decl = A.decl)
    (hu : ∀ A, (f A).unit = A.unit) {b : Nat} (ha : ∀ A, ∀ a ∈ (f A).acts, a ∈ A.acts ∨ a.peak ≤ b) :
    ∀ {k k' : List (Kont Θ X)} {g : Nat}, b ≤ g → onLexical f k = some k' →
      (liveK k').flatMap (·.1.due) = (liveK k).flatMap (·.1.due) ∧ (RoomK M g k → RoomK M g k')
  | .scope A :: k, k', g, hb, h => by
    have hdue : (f A).due = A.due := by simp [Activation.due, hd, hu]
    unfold onLexical at h
    split at h
    · rename_i hr
      obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h₁, h₂⟩ := onLexical_room (M := M) hd hu ha hb h'
      refine ⟨by simp [liveK, h₁], fun ⟨h₃, h₄, h₅⟩ => ?_⟩
      simp only [RoomK, hr, ite_true, dueK, h₁] at h₃ h₄ h₅ ⊢
      exact ⟨h₃, h₄, h₂ h₅⟩
    · rename_i hr
      cases h
      refine ⟨by simp [liveK, hdue], fun ⟨h₃, h₄, h₅⟩ => ?_⟩
      simp only [RoomK, hr, hd] at h₃ h₄ h₅ ⊢
      refine ⟨h₃, fun a h => (ha A a h).elim (h₄ a) fun h => ?_, h₅⟩
      simp only [Bool.false_eq_true, ite_false] at h₃
      omega
  | .seq p :: k, k', g, hb, h | .loop p :: k, k', g, hb, h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, h₂⟩ := onLexical_room (M := M) (g := max g p.left) hd hu ha (by omega) h'
    exact ⟨h₁, fun ⟨h₃, h₄⟩ => ⟨by simpa only [dueK, h₁] using h₃, h₂ h₄⟩⟩
  | .block ℓ x :: k, k', g, hb, h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact onLexical_room (M := M) (k := k) (k' := k₁) hd hu ha hb h'
  | [], _, _, _, h | .closing .. :: _, _, _, _, h | .frame _ :: _, _, _, _, h => by cases h

theorem mem_agenda {A : Activation Θ X} {w : Option Way} {a : Action Θ X} (h : .act a ∈ A.agenda w) :
    a ∈ A.acts := by
  have : a ∈ (A.agenda w).filterMap Todo.act? := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [agenda_acts] at this
  exact (List.mem_filter.1 this).1

/-- Every step of a control inside one invocation keeps the room it needs (B2.1.4): a turn of a repetition starts with the
units due at its entry, and a registered action is counted at the closing of its activation. A call starts another
invocation, with its own bound (B4.5.3). -/
theorem move_room {M : Nat} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') (hq : q.Room M)
    (hc : ∀ c, q.cur ≠ .run (.call c)) : q'.Room M := by
  have zero : ∀ {k : List (Kont Θ X)} {g : Nat}, RoomK M g k → dueK k + (Plan.skip : Plan Θ X).peak ≤ M ∧
      RoomK M (Plan.skip : Plan Θ X).left k := fun h => ⟨h.due_le, h.mono (Nat.zero_le _)⟩
  have two : ∀ {k : List (Kont Θ X)} {x x' y y' : Nat}, dueK k + max x x' ≤ M ∧ RoomK M (max y y') k →
      (dueK k + x ≤ M ∧ RoomK M y k) ∧ (dueK k + x' ≤ M ∧ RoomK M y' k) := fun h =>
    ⟨⟨by omega, h.2.mono (by omega)⟩, ⟨by omega, h.2.mono (by omega)⟩⟩
  have enter : ∀ {A A' : Activation Θ X} {k : List (Kont Θ X)} {p : Plan Θ X}, A'.decl = A.decl →
      A'.acts = A.acts → dueK k + A.decl.size + p.peak ≤ M → RoomK M p.left (.scope A :: k) →
      dueK (.scope A' :: k) + p.peak ≤ M ∧ RoomK M p.left (.scope A' :: k) := by
    intro A A' k p hd ha h h'
    have h₁ : dueK (.scope A' :: k) = total A'.due + dueK k := total_append ..
    have h₂ := A'.due_le
    rw [hd] at h₂
    exact ⟨by omega, by simpa only [RoomK, hd, ha] using h'⟩
  cases h
  case next => exact hq.2
  case again =>
    obtain ⟨-, h₁, h₂⟩ := hq
    exact ⟨h₁, h₁, h₂.mono (by omega)⟩
  case blockEnd => exact hq
  case seq p q k =>
    obtain ⟨h₁, h₂⟩ := two hq
    exact ⟨h₁.1, h₂.1, hq.2⟩
  case cond b _ _ =>
    cases b
    · exact (two hq).2
    · exact (two hq).1
  case edge => exact (two hq).2
  case loop => exact ⟨hq.1, hq.1, RoomK.mono (Nat.le_of_eq (Nat.max_self _)) hq.2⟩
  case block => exact hq
  case exit => exact hq.2
  case passSeq => exact hq.2.mono (Nat.zero_le _)
  case passLoop => exact hq.2.mono (Nat.zero_le _)
  case passBlock => exact hq
  case land => exact zero hq
  case intro x _ _ _ _ _ _ _ hk =>
    obtain ⟨h₁, h₂⟩ := onLexical_room (M := M) (f := (·.introduce x)) (b := 0) (g := 0) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ h => .inl h) (Nat.le_refl _) hk
    exact zero (h₂ hq.2)
  case register a p vs A k k' n _ _ _ hk =>
    obtain ⟨h₁, h₂⟩ := onLexical_room (M := M) (f := (·.enroll ⟨a, vs, p⟩)) (b := (Plan.register a p).left)
      (g := (Plan.register a p).left) (fun _ => rfl) (fun _ => rfl) (fun _ b h => (List.mem_cons.1 h).elim
        (fun h => .inr (by rw [h]; exact Nat.le_refl _)) .inl) (Nat.le_refl _) hk
    exact zero (h₂ hq.2)
  case enter ph env pay d p k n _ =>
    obtain ⟨h₁, h₂⟩ := hq
    simp only [Plan.peak, Plan.left, Plan.bounds, ScopeDecl.around] at h₁ h₂
    refine ⟨rfl, ?_, ?_⟩
    · show dueK k + d.size + p.bounds.1 ≤ M
      split at h₁ <;> simp only at h₁ <;> omega
    · show dueK k + d.size + (if d.region then 0 else p.bounds.2) ≤ M ∧ (∀ a ∈ [], _) ∧
        RoomK M (if d.region then p.bounds.2 else 0) k
      refine ⟨?_, by simp, ?_⟩ <;> split <;> rename_i hr <;> simp only [hr, ite_true] at h₁ h₂
      · omega
      · simp only [Bool.false_eq_true, ite_false] at h₁; omega
      · exact h₂
      · exact h₂.mono (Nat.zero_le _)
  case opened => exact enter rfl rfl hq.2.1 hq.2.2
  case created => exact enter rfl rfl hq.2.1 hq.2.2
  case bodyEnd =>
    obtain ⟨-, h₁, h₂, h₃⟩ := hq
    exact ⟨Nat.le_trans (Nat.le_add_right ..) h₁, fun a h => h₂ a (mem_agenda h), h₃.mono (Nat.zero_le _)⟩
  case bodyLeft =>
    obtain ⟨h₁, h₂, h₃⟩ := hq
    exact ⟨Nat.le_trans (Nat.le_add_right ..) h₁, fun a h => h₂ a (mem_agenda h), h₃.mono (Nat.zero_le _)⟩
  case fin => exact ⟨hq.1, fun a h => hq.2.1 a (.tail _ h), hq.2.2⟩
  case start ph env pay w A a t k n _ =>
    obtain ⟨h₁, h₂, h₃⟩ := hq
    have h := h₂ a (.head _)
    have h₄ : dueK (.closing w pay A a t :: k) = total A.due + dueK k := total_append ..
    have h₅ := A.due_le
    simp only at h
    have h₆ : (Plan.scope a.decl.region (a.body.atEdge w)).peak ≤ a.peak :=
      (a.decl.region.around_mono (a.body.atEdge_bounds w).1 (a.body.atEdge_bounds w).2).1
    exact ⟨show dueK (.closing w pay A a t :: k) + _ ≤ M by omega, h₁, fun a h => h₂ a (.tail _ h), h₃⟩
  case finish => exact ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩
  case free => exact hq
  case retire w _ _ _ _ _ =>
    cases w
    · exact zero hq.2.2
    · exact hq.2.2
  case op hp =>
    obtain ⟨h₁, h₂⟩ := two hq
    rcases hp with rfl | rfl | rfl | ⟨z, y, a, b, -, rfl⟩
    · exact zero hq.2
    · exact h₁
    · exact h₂
    · exact hq
  case call => exact absurd rfl (hc _)
  case launch => exact hq
  case ended => exact hq
  case deliver => exact hq.2.elim
  case back => exact hq.2.elim
  case epilogue => exact hq
  case status => exact hq
  case quit => exact hq
  case complete => exact hq

/-- The due units change at the O14 of a unit, which adds it, and at its O13, which removes it, and at no other
step (B2.1.4–5, B2.8.1). -/
theorem move_dues {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q')
    (hn : ∀ A p, q.cur = .opening A p → A.unit = none) :
    (∀ i u, e = some (.create i u) → ∃ A p, q.cur = .opening A p ∧ q'.dues = (u, A.decl.size) :: q.dues) ∧
    (∀ i u, e = some (.free i u) → ∃ n, q.dues = (u, n) :: q'.dues) ∧
    ((∀ i u, e ≠ some (.create i u) ∧ e ≠ some (.free i u)) → q'.dues = q.dues) := by
  cases h
  case created ph env env' pay A p u d k n _ _ =>
    refine ⟨fun i u' h => ?_, by simp, fun h => absurd rfl (h A.id u).1⟩
    cases h
    exact ⟨A, p, rfl, by simp [Ctl.dues, Ctl.live, Cur.live, liveK, Activation.due, hn A p rfl]⟩
  case free ph env pay w A u k n _ hu =>
    refine ⟨by simp, fun i u' h => ?_, fun h => absurd rfl (h A.id u).2⟩
    cases h
    exact ⟨A.decl.size, by simp [Ctl.dues, Ctl.live, Cur.live, Activation.due, hu]⟩
  case intro x _ _ _ _ _ _ _ hk =>
    exact ⟨by simp, by simp, fun _ => (onLexical_room (M := 0) (f := (·.introduce x)) (b := 0) (g := 0)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ h => .inl h) (Nat.le_refl _) hk).1⟩
  case register a p vs A k k' n _ _ _ hk =>
    exact ⟨by simp, by simp, fun _ => (onLexical_room (M := 0) (f := (·.enroll ⟨a, vs, p⟩))
      (b := (Plan.register a p).left) (g := (Plan.register a p).left) (fun _ => rfl) (fun _ => rfl)
      (fun _ b h => (List.mem_cons.1 h).elim (fun h => .inr (by rw [h]; exact Nat.le_refl _)) .inl)
      (Nat.le_refl _) hk).1⟩
  case retire w A _ _ _ hu =>
    refine ⟨by simp, by simp, fun _ => ?_⟩
    cases w <;> simp [Ctl.dues, Ctl.live, Cur.live, afterClose, Activation.due, hu]
  case op hp => exact ⟨by simp, by simp, fun _ => rfl⟩
  case call | deliver | back => exact ⟨by simp, by simp, fun _ => rfl⟩
  all_goals exact ⟨by simp, by simp, fun _ => by
    simp [Ctl.dues, Ctl.live, Cur.live, liveK, Activation.due]⟩

/-! ## The reserved places at elaboration (B2.1.4) -/

/-- The internal places of the automatic storage of an invocation (B2.1.4): the local provider and the owner
slots. -/
structure Reserve where
  prov : Nat
  slots : List Nat

/-- The place `p` is reserved. -/
def Reserve.Has (R : Reserve) (p : Nat) : Prop := p = R.prov ∨ p ∈ R.slots

/-- The passive value does not designate a reserved place (B2.1.4: an internal name is not a source binding). -/
def LVal.Tidy (R : Reserve) : LVal → Prop
  | .desig _ p => ¬ R.Has p
  | .desigs l => ∀ t ∈ l, ¬ R.Has t.2
  | .data _ => True

/-- The operand is not the literal designation of a reserved place. -/
def Opd.Tidy (R : Reserve) : Opd → Prop
  | .lit v => v.Tidy R
  | .var _ | .nth _ _ => True

/-- No binding designates a reserved place. -/
def TidyEnv (R : Reserve) (env : Env) : Prop := ∀ x v, env x = some v → v.Tidy R

/-- The payload does not designate a reserved place. -/
def TidyPay (R : Reserve) (pay : Option LVal) : Prop := ∀ v, pay = some v → v.Tidy R

/-- The unit uses the reserved provider and one of the slots, with a static shape (B2.1.4). -/
def UnitDecl.Uses (R : Reserve) (u : UnitDecl) : Prop :=
  (∃ a, u.prov = .lit (.desig a R.prov)) ∧ (∃ a o, o ∈ R.slots ∧ u.owner = .lit (.desig a o)) ∧
    u.shape.OneRoot

/-- An end of rights does not name a reserved place. -/
def EndOp.Tidy (R : Reserve) : EndOp → Prop
  | .release d | .endV d => d.Tidy R

/-- A scope or region uses the reserved places for its unit only (B2.1.4): its lists of ends do not name
them. -/
def ScopeDecl.Tidy (R : Reserve) (d : ScopeDecl) : Prop :=
  (∀ u, d.unit = some u → u.Uses R) ∧ ∀ e ∈ d.ends, e.2.Tidy R

/-- An operation head does not name a reserved place, and its pure function yields no designation of one. The
calls, actions and creations are outside the fragment: their effects are those of an extension. -/
def Head.Tidy (R : Reserve) : Head Θ X → Prop
  | .value _ v => v.Tidy R
  | .pure f args => (∀ o ∈ args, o.Tidy R) ∧ ∀ vs, (∀ v ∈ vs, v.Tidy R) → (Θ.pureFn f vs).Tidy R
  | .readV d | .write d _ | .endV d | .observe d _ | .store d _ _ | .cas d _ _ _ _ _ | .derive d _
  | .release d => d.Tidy R
  | .rmw d _ f _ => d.Tidy R ∧ ∀ vs v v', (Θ.modRes f vs v v').Tidy R
  | .split d rs => d.Tidy R ∧ ∀ r ∈ rs, ∀ o ∈ r, o.Tidy R
  | .transfer s d => s.Tidy R ∧ d.Tidy R
  | .depend d _ | .install _ d | .pin d | .unpin d _ => d.Tidy R
  | .fin e => e.Tidy R
  | .join _ => True
  | .follow _ _ | .mutex _ | .ext _ _ => False

/-- The hygiene of a plan (B2.1.4), checked at elaboration on the resolved operands, the regions, the branches,
the preparations, the deferred bodies and the lists of ends. It is that of one invocation without calls. -/
def Plan.Tidy (R : Reserve) : Plan Θ X → Prop
  | .skip | .trap => True
  | .call _ | .launch _ _ => False
  | .op h _ p q => h.Tidy R ∧ p.Tidy R ∧ q.Tidy R
  | .seq p q | .cond _ p q | .edge _ p q => p.Tidy R ∧ q.Tidy R
  | .loop p | .block _ _ p => p.Tidy R
  | .exit _ o => ∀ e, o = some e → e.Tidy R
  | .scope d p => d.Tidy R ∧ p.Tidy R
  | .intro _ o => o.Tidy R
  | .register a p => (∀ e ∈ a.prep, e.2.Tidy R) ∧ a.region.Tidy R ∧ p.Tidy R

/-- A tidy body stays tidy once placed on an edge (B2.1.4). -/
theorem Plan.Tidy.atEdge {R : Reserve} (v : Option Way) : ∀ {p : Plan Θ X}, p.Tidy R → (p.atEdge v).Tidy R
  | .op _ _ _ _, h => ⟨h.1, atEdge v h.2.1, atEdge v h.2.2⟩
  | .seq _ _, h | .cond _ _ _, h => ⟨atEdge v h.1, atEdge v h.2⟩
  | .loop p, h | .block _ _ p, h => atEdge (p := p) v h
  | .scope _ _, h => ⟨h.1, atEdge v h.2⟩
  | .edge w _ _, h => by
    unfold Plan.atEdge
    split
    · exact atEdge v h.1
    · exact atEdge v h.2
  | .register _ _, h | .skip, h | .exit _ _, h | .trap, h | .intro _ _, h | .call _, h | .launch _ _, h => h

/-! ## The hygiene of a control -/

/-- A registered action, with its captured values. -/
def Action.Tidy (R : Reserve) (a : Action Θ X) : Prop :=
  a.decl.region.Tidy R ∧ (∀ p ∈ a.vals, p.2.Tidy R) ∧ a.body.Tidy R

/-- A live activation, with its registered actions. -/
def Activation.Tidy (R : Reserve) (A : Activation Θ X) : Prop :=
  A.decl.Tidy R ∧ ∀ a ∈ A.acts, a.Tidy R

/-- What remains to do in a closing. -/
def Todo.Tidy (R : Reserve) : Todo Θ X → Prop
  | .fin e => e.Tidy R
  | .act a => a.Tidy R

/-- A continuation. -/
def Kont.Tidy (R : Reserve) : Kont Θ X → Prop
  | .seq p | .loop p => p.Tidy R
  | .block _ _ => True
  | .frame _ => False
  | .scope A => A.Tidy R
  | .closing _ v A _ t => TidyPay R v ∧ A.Tidy R ∧ ∀ x ∈ t, x.Tidy R

/-- An active evaluation. -/
def Cur.Tidy (R : Reserve) : Cur Θ X → Prop
  | .run p => p.Tidy R
  | .leave _ => True
  | .opening A p => A.Tidy R ∧ p.Tidy R
  | .close _ A t => A.Tidy R ∧ ∀ x ∈ t, x.Tidy R

/-- The hygiene of a control (B2.1.4): its bindings, its payload, its active evaluation and its
continuations. -/
structure Ctl.Tidy (R : Reserve) (q : Ctl Θ X) : Prop where
  env : TidyEnv R q.env
  pay : TidyPay R q.pay
  cur : q.cur.Tidy R
  kont : ∀ κ ∈ q.kont, κ.Tidy R

section
variable {R : Reserve}

theorem Opd.Tidy.eval {env : Env} (he : TidyEnv R env) {o : Opd} (h : o.Tidy R) {v : LVal}
    (hv : o.eval env = some v) : v.Tidy R := by
  cases o with
  | lit w => cases hv; exact h
  | var x => exact he x v hv
  | nth x i =>
    simp only [Opd.eval] at hv
    split at hv
    · rename_i l hl
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact he x _ hl t (List.mem_of_getElem? ht)
    · cases hv

theorem evalAll_tidy {env : Env} (he : TidyEnv R env) : ∀ {os : List Opd} {vs : List LVal},
    (∀ o ∈ os, o.Tidy R) → evalAll env os = some vs → ∀ v ∈ vs, v.Tidy R
  | [], _, _, h => by cases h; simp
  | o :: os, vs, ho, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (ho o (.head _)).eval he hv
    · exact evalAll_tidy he (fun o h => ho o (.tail _ h)) h' w hw

theorem capture_tidy {env : Env} (he : TidyEnv R env) : ∀ {l : List (Nat × Opd)} {vs : List (Nat × LVal)},
    (∀ e ∈ l, e.2.Tidy R) → capture env l = some vs → ∀ p ∈ vs, p.2.Tidy R
  | [], _, _, h => by cases h; simp
  | (x, o) :: l, vs, ho, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (ho (x, o) (.head _)).eval he hv
    · exact capture_tidy he (fun o h => ho o (.tail _ h)) h' w hw

theorem bind_tidy {env : Env} (he : TidyEnv R env) (x : Option Nat) {res : Option LVal}
    (h : TidyPay R res) : TidyEnv R (bind env x res) := by
  unfold bind
  split
  · intro y w hw
    simp only at hw
    split at hw
    · cases hw; exact h _ rfl
    · exact he y w hw
  · exact he

theorem install_tidy : ∀ {vs : List (Nat × LVal)} {env : Env}, TidyEnv R env → (∀ p ∈ vs, p.2.Tidy R) →
    TidyEnv R (install env vs)
  | [], _, he, _ => he
  | p :: vs, env, he, h => install_tidy (vs := vs) (bind_tidy he (some p.1) (res := some p.2)
      fun v hv => by cases hv; exact h p (.head _)) fun p' h' => h p' (.tail _ h')

theorem onLexical_tidy {f : Activation Θ X → Activation Θ X} (hf : ∀ A, A.Tidy R → (f A).Tidy R) :
    ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → (∀ κ ∈ k, κ.Tidy R) → ∀ κ ∈ k', κ.Tidy R
  | .scope A :: k, k', h, hk => by
    have h₁ := hk _ (.head _)
    have h₂ : ∀ κ ∈ k, κ.Tidy R := fun κ h => hk κ (.tail _ h)
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact List.forall_mem_cons.2 ⟨h₁, onLexical_tidy hf h' h₂⟩
    · cases h
      exact List.forall_mem_cons.2 ⟨hf A h₁, h₂⟩
  | .seq p :: k, k', h, hk | .loop p :: k, k', h, hk | .block _ _ :: k, k', h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨hk _ (.head _), onLexical_tidy hf h' fun κ h => hk κ (.tail _ h)⟩
  | [], _, h, _ | .closing .. :: _, _, h, _ | .frame _ :: _, _, h, _ => by cases h

theorem agenda_tidy {A : Activation Θ X} (h : A.Tidy R) (w : Option Way) : ∀ x ∈ A.agenda w, x.Tidy R := by
  intro x hx
  cases x with
  | act a => exact h.2 a (mem_agenda hx)
  | fin e =>
    have at_ : ∀ {p : Pos}, e ∈ A.decl.endsAt w p → e.Tidy R := by
      intro p he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact h.1.2 e' (List.mem_filter.1 he').1
    simp only [Activation.agenda, ScopeDecl.toClose, List.mem_append, List.mem_map, List.mem_flatMap,
      Todo.fin.injEq, exists_eq_right] at hx
    rcases hx with ((h | ⟨a, -, h | h⟩) | h) | h
    · exact at_ h
    · split at h <;> simp at h
    · exact at_ h
    · exact at_ h
    · split at h
      · simp only [List.mem_map, Todo.fin.injEq, exists_eq_right] at h; exact at_ h
      · cases h

/-- A local step keeps the hygiene of the control (B2.1.4). -/
theorem tau_tidy {q q' : Ctl Θ X} (h : tauStep q = some q') (hq : q.Tidy R) : q'.Tidy R := by
  obtain ⟨hu, ⟨d, p, hc, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
  · have := hq.cur
    rw [hc] at this
    exact ⟨hq.env, hq.pay, ⟨⟨this.1, by simp⟩, this.2⟩, hq.kont⟩
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    obtain ⟨he, hp, hc, hk⟩ := hq
    clear h
    have h : tauCur env pay cur k = some (env', pay', cur', k') := h'
    clear h'
    simp only at he hp hc hk hu ⊢
    have none_ : TidyPay R none := fun _ h => by cases h
    unfold tauCur at h
    split at h <;> try simp only [List.forall_mem_cons] at hk
    case h_1 => cases h; exact ⟨he, hp, hk.1, hk.2⟩
    case h_2 => cases h; exact ⟨he, hp, hk.1, List.forall_mem_cons.2 hk⟩
    case h_3 => cases h; exact ⟨he, hp, trivial, hk.2⟩
    case h_4 => cases h; exact ⟨he, hp, hc.1, List.forall_mem_cons.2 ⟨hc.2, hk⟩⟩
    case h_5 =>
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      refine ⟨he, hp, ?_, hk⟩
      cases b
      · exact hc.2
      · exact hc.1
    case h_6 => cases h; exact ⟨he, hp, hc.2, hk⟩
    case h_7 => cases h; exact ⟨he, hp, hc, List.forall_mem_cons.2 ⟨hc, hk⟩⟩
    case h_8 => cases h; exact ⟨he, hp, hc, List.forall_mem_cons.2 ⟨trivial, hk⟩⟩
    case h_9 => cases h; exact ⟨he, none_, trivial, hk⟩
    case h_10 =>
      obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact ⟨he, fun w hw => by cases hw; exact (hc _ rfl).eval he hv, trivial, hk⟩
    case h_11 => cases h; exact ⟨he, hp, trivial, hk.2⟩
    case h_12 => cases h; exact ⟨he, hp, trivial, hk.2⟩
    case h_13 =>
      split at h
      · cases h; exact ⟨bind_tidy he _ hp, none_, trivial, hk.2⟩
      · cases h; exact ⟨he, hp, trivial, hk.2⟩
    case h_14 =>
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k₁, hk', h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have hv' : TidyPay R (some v) := fun w hw => by cases hw; exact Opd.Tidy.eval he hc hv
      exact ⟨bind_tidy he (some _) hv', hp, trivial, onLexical_tidy (f := (·.introduce _)) (fun A h => h) hk' hk⟩
    case h_15 =>
      obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k₁, hk', h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact ⟨he, hp, trivial, onLexical_tidy (f := (·.enroll ⟨_, vs, _⟩)) (fun A h => ⟨h.1,
        List.forall_mem_cons.2 ⟨⟨hc.2.1, capture_tidy he hc.1 hv, hc.2.2⟩, h.2⟩⟩) hk' hk⟩
    case h_16 =>
      split at h
      · cases h; exact ⟨he, hp, hc.2, List.forall_mem_cons.2 ⟨hc.1, hk⟩⟩
      · cases h
    case h_17 => cases h; exact ⟨he, hp, ⟨hk.1, agenda_tidy hk.1 _⟩, hk.2⟩
    case h_18 => cases h; exact ⟨he, hp, ⟨hk.1, agenda_tidy hk.1 _⟩, hk.2⟩
    case h_19 =>
      cases h
      obtain ⟨hA, ht⟩ := hc
      obtain ⟨ha, ht⟩ := List.forall_mem_cons.1 ht
      exact ⟨install_tidy he ha.2.1, none_, ⟨ha.1, ha.2.2.atEdge _⟩, List.forall_mem_cons.2 ⟨⟨hp, hA, ht⟩, hk⟩⟩
    case h_20 => cases h; exact ⟨he, hk.1.1, hk.1.2, hk.2⟩
    case h_21 =>
      split at h
      · cases h
        refine ⟨fun x v hv => ?_, hp, ?_, hk⟩
        · simp only [unbind] at hv
          split at hv
          · cases hv
          · exact he x v hv
        · cases ‹Option Way› <;> exact trivial
      · cases h
    case h_22 => cases h

/-! ## The requests of the fragment -/

/-- A request of the fragment (B2.1.4): it designates no reserved place, its pure functions yield no
designation of one, and only the control allocates from the provider, for a slot. O6, O1 of the boot, the requests of a call or of a launch, the operations of a mutex
and the extensions are not in the fragment, nor is the read of a pointer field, whose designation depends on the stored authorities. -/
def Demand.Within (R : Reserve) : Demand Θ → Prop
  | .value _ v => v.Tidy R
  | .pure f vs => (Θ.pureFn f vs).Tidy R
  | .readV _ p | .write _ p _ | .endV p | .observe _ p _ | .store _ p _ _ | .cas _ p _ _ _ _ _
  | .derive _ p _ => ¬ R.Has p
  | .rmw _ p _ f _ => ¬ R.Has p ∧ ∀ vs v v', (Θ.modRes f vs v v').Tidy R
  | .split _ p rs => ¬ R.Has p ∧ ∀ r ∈ rs, ∀ q ∈ r, ¬ R.Has q
  | .transfer _ src _ dst => ¬ R.Has src ∧ ¬ R.Has dst
  | .depend _ p _ | .install _ _ p | .pin _ p | .unpin _ p _ => ¬ R.Has p
  | .alloc pr ow s => pr = R.prov ∧ ow ∈ R.slots ∧ s.OneRoot
  | .join _ | .release _ | .free _ _ | .bootExit | .finish => True
  | .follow _ _ _ | .bootDerive _ _ _ | .bootEnter _ _ | .enter _ _ | .exit | .launch _ _ _ | .mutex _ => False

theorem Opd.Tidy.desig {env : Env} (he : TidyEnv R env) {o : Opd} (h : o.Tidy R) {t : Nat × Nat}
    (hv : (o.eval env).bind LVal.desig? = some t) : ¬ R.Has t.2 := by
  obtain ⟨v, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hv
  have := h.eval he h₁
  cases v with
  | desig a p => cases h₂; exact this
  | data | desigs => cases h₂

theorem placesOf_tidy {env : Env} (he : TidyEnv R env) : ∀ {os : List Opd} {ps : List Nat},
    (∀ o ∈ os, o.Tidy R) → placesOf env os = some ps → ∀ q ∈ ps, ¬ R.Has q
  | [], _, _, h => by cases h; simp
  | o :: os, ps, ho, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨Opd.Tidy.desig he (ho o (.head _)) ht,
      placesOf_tidy he (fun o h => ho o (.tail _ h)) h'⟩

theorem regionsOf_tidy {env : Env} (he : TidyEnv R env) : ∀ {rs : List (List Opd)} {ps : List (List Nat)},
    (∀ r ∈ rs, ∀ o ∈ r, o.Tidy R) → regionsOf env rs = some ps → ∀ r ∈ ps, ∀ q ∈ r, ¬ R.Has q
  | [], _, _, h => by cases h; simp
  | r :: rs, ps, ho, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨placesOf_tidy he (ho r (.head _)) ht,
      regionsOf_tidy he (fun r h => ho r (.tail _ h)) h'⟩

theorem Head.Tidy.within {env : Env} (he : TidyEnv R env) {h : Head Θ X} (hh : h.Tidy R) {r : Req Θ X}
    (hr : h.request env = some r) : ∃ d, r = .core d ∧ d.Within R ∧ ∀ pr ow s, d ≠ .alloc pr ow s := by
  cases h with
  | value τ v => cases hr; exact ⟨_, rfl, hh, by simp⟩
  | pure f args =>
    obtain ⟨vs, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, hh.2 _ (evalAll_tidy he hh.1 h), by simp⟩
  | ext | mutex => exact hh.elim
  | join t => obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.1 hr; exact ⟨_, rfl, trivial, by simp⟩
  | split =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, ⟨Opd.Tidy.desig he hh.1 h, regionsOf_tidy he hh.2 hp⟩, by simp⟩
  | transfer =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h', rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, ⟨Opd.Tidy.desig he hh.1 h, Opd.Tidy.desig he hh.2 h'⟩, by simp⟩
  | depend | unpin =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h', rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Tidy.desig he hh h, by simp⟩
  | install =>
    obtain ⟨u, h', hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Tidy.desig he hh h, by simp⟩
  | fin e =>
    obtain ⟨d, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    cases e with
    | release o => obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl, trivial, by simp⟩
    | endV o =>
      obtain ⟨t, h', rfl⟩ := Option.map_eq_some_iff.1 h
      have hh : o.Tidy R := hh
      exact ⟨_, rfl, Opd.Tidy.desig he hh h', by simp⟩
  | follow => exact hh.elim
  | readV | endV | observe | derive | release | pin =>
    obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    first
      | exact ⟨_, rfl, Opd.Tidy.desig he hh h, by simp⟩
      | exact ⟨_, rfl, trivial, by simp⟩
  | write | store =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Tidy.desig he hh h, by simp⟩
  | rmw =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, ⟨Opd.Tidy.desig he hh.1 h, hh.2⟩, by simp⟩
  | cas =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Tidy.desig he hh h, by simp⟩

/-- Every request of a control of the fragment is one of the fragment, and the O14 of a unit is that of the
entered activation (B2.1.4). The delivery of the status of the entry is not one of the plan (B5.9.1). -/
theorem Ctl.Tidy.request {P : Program Θ X} {q : Ctl Θ X} (hq : q.Tidy R) (hu : q.phase.User) {r : Req Θ X}
    (hr : request P q = some r) (hs : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] → P.status = none) : ∃ d, r = .core d ∧ d.Within R ∧
      ∀ pr ow s, d = .alloc pr ow s → ∃ A p u, q.cur = .opening A p ∧ A.decl.unit = some u ∧ u.shape = s := by
  rcases request_user hu hr with ⟨hd, x, alt, fail, hcur, hreq⟩ | ⟨h₁, h₂, h₃, rfl⟩ |
    ⟨A, p, u, d, hcur, hau, hreq, rfl⟩ | ⟨w, A, e, t, d, hcur, hreq, rfl⟩ | ⟨w, A, u, hcur, hau, rfl⟩ |
    ⟨c, t, hcur, -, rfl⟩ | ⟨I, k, -, hk, rfl⟩ | ⟨c, x, t, hcur, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · have hc := hq.cur
    rw [hcur] at hc
    obtain ⟨d, h₁, h₂, h₃⟩ := Head.Tidy.within hq.env hc.1 hreq
    exact ⟨d, h₁, h₂, fun _ _ _ h => absurd h (h₃ _ _ _)⟩
  · rw [epilogue_none (hs ⟨h₁, h₂, h₃⟩)]; exact ⟨_, rfl, trivial, by simp⟩
  · have hc := hq.cur
    rw [hcur] at hc
    obtain ⟨⟨a, h₁⟩, ⟨b, o, ho, h₂⟩, h₃⟩ := hc.1.1.1 u hau
    simp only [UnitDecl.request, h₁, h₂, Opd.eval, Option.bind_some, LVal.desig?, Option.map_some,
      Option.some.injEq] at hreq
    subst hreq
    exact ⟨_, rfl, ⟨rfl, ho, h₃⟩, fun _ _ _ h => by cases h; exact ⟨A, p, u, hcur, hau, rfl⟩⟩
  · have hc := hq.cur
    rw [hcur] at hc
    have he : e.Tidy R := hc.2 _ (.head _)
    cases e <;> obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hreq
    · exact ⟨_, rfl, trivial, by simp⟩
    · exact ⟨_, rfl, Opd.Tidy.desig hq.env he h, by simp⟩
  · exact ⟨_, rfl, trivial, by simp⟩
  · have hc := hq.cur
    rw [hcur] at hc; exact hc.elim
  · exact (hq.kont (.frame I) (by rw [hk]; exact .head _)).elim
  · have hc := hq.cur
    rw [hcur] at hc; exact hc.elim
  · exact ⟨_, rfl, trivial, by simp⟩

theorem splitDesigs_tidy {n p : Nat} {rs : List (List Nat)} (hp : ¬ R.Has p)
    (hr : ∀ r ∈ rs, ∀ q ∈ r, ¬ R.Has q) : (LVal.desigs (splitDesigs n p rs)).Tidy R := by
  intro t ht
  obtain ⟨⟨r, i⟩, hm, rfl⟩ := List.mem_map.1 ht
  have hm : r ∈ rs := by rw [(List.mem_zipIdx hm).2.2]; exact List.getElem_mem _
  match r, hm with
  | [q], hm => exact hr _ hm _ (.head _)
  | [], _ | _ :: _ :: _, _ => exact hp

/-- The result of a request of the fragment designates no reserved place: an O1 keeps its region, the regions of
an O2 are among those it names, and an O14 returns a new place (S1 §60, §61, §71). -/
theorem Demand.Within.result {S : SC} (hlt : ∀ p, R.Has p → p < S.P.length) {d : Demand Θ} (hd : d.Within R)
    (o : Obs) : TidyPay R (Ern.ControlFlow.result S d o).2 := by
  intro v hv
  cases d
  case mutex => exact hd.elim
  case launch => exact hd.elim
  case finish => cases hv
  all_goals cases o
  all_goals simp only [Ern.ControlFlow.result, Option.some.injEq, reduceCtorEq] at hv
  all_goals subst hv
  all_goals first
    | exact hd
    | exact hd.2 _ _ _
    | trivial
    | exact splitDesigs_tidy hd.1 hd.2
    | exact fun h => Nat.lt_irrefl _ (hlt _ h)

/-- The continuation of an operation keeps the hygiene of the control (B2.1.4). -/
theorem done_tidy {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (hq : q.Tidy R) (e : Edge)
    {res : Option LVal} (hres : TidyPay R res)
    (hnew : ∀ A p, q.cur = .opening A p → ∀ a r, res = some (.desig a r) → ∀ i, ¬ R.Has (r + i)) :
    (resumeDone P q e res).Tidy R := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  obtain ⟨he, hp, hc, hk⟩ := hq
  simp only at he hp hc hk hu hnew
  unfold resumeDone
  split
  · rename_i h; simp only at h; subst h; exact (show False from hu).elim
  · split
    · rename_i I k' h; simp only at h; subst h; exact (hk _ (.head _)).elim
    · exact ⟨he, hp, hc, hk⟩
  · rename_i h; simp only at h; subst h; exact (show False from hu).elim
  · split
    · rename_i I k' h; simp only at h; subst h; exact (hk _ (.head _)).elim
    · exact ⟨he, hp, hc, hk⟩
  · rename_i h _ _; simp only at h; subst h; exact hc.elim
  · rename_i h _ _; simp only at h; subst h; exact hc.elim
  · rename_i h _ _; simp only at h; subst h
    refine ⟨bind_tidy he _ hres, hp, ?_, hk⟩
    cases e
    · exact trivial
    · exact hc.2.1
  · rename_i A p h _ _; simp only at h; subst h
    split
    · rename_i env' u h
      refine ⟨?_, hp, hc.2, List.forall_mem_cons.2 ⟨hc.1, hk⟩⟩
      simp only [Activation.created, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨d, -, o, -, t, ⟨v, hv, ht⟩, h⟩ := h
      cases h
      cases v <;> cases ht
      refine install_tidy he fun p hp => ?_
      obtain ⟨p', -, rfl⟩ := List.mem_map.1 hp
      exact hnew A _ rfl _ _ hv _
    · exact ⟨he, hp, hc, hk⟩
  · rename_i h _ _; simp only at h; subst h
    exact ⟨he, hp, ⟨hc.1, (List.forall_mem_cons.1 hc.2).2⟩, hk⟩
  · rename_i h _ _; simp only at h; subst h
    exact ⟨he, hp, ⟨hc.1, hc.2⟩, hk⟩
  · exact ⟨he, hp, hc, hk⟩

end

/-! ## The reserved places in the state (B2.1.4) -/

/-- The isolation of a reserved place in a state (B2.1.4): a leaf without structural parent, owned by the frame
`f`, alive, and covered by no active derived authority. -/
structure Reserved (S : SC) (f x : Nat) : Prop where
  place : ∃ pl, S.P[x]? = some pl ∧ pl.parent = none ∧ pl.owner = .frame f
  leaf : isLeaf S.P x
  alive : S.dead x = false
  clear : ∀ (j : Nat) (y : Authority), S.A[j]? = some y → y.active = true → x ∈ y.footprint → y.origin = none

section
variable {S : SC} {f x : Nat}

theorem Reserved.lt (h : Reserved S f x) : x < S.P.length := by
  obtain ⟨pl, h, -⟩ := h.place
  exact lt_of_getElem? h

theorem Reserved.usable (h : Reserved S f x) (hf : f ∈ S.frames) : S.flat.Usable x := by
  obtain ⟨pl, h₁, -, h₂⟩ := h.place
  exact .frame h₁ h.alive h₂ hf

theorem Reserved.not_part (h : Reserved S f x) {p : Nat} (hp : x ≠ p) : ¬ partOf S.P x p := by
  obtain ⟨pl, h₁, h₂, -⟩ := h.place
  exact fun h' => hp (EndFree.eq_of_partOf_root ⟨lt_of_getElem? h₁, by simp [parentOf, h₁, h₂]⟩ h')

theorem Reserved.not_owned (h : Reserved S f x) (p : Nat) : ¬ OwnedIn S.P p x := by
  obtain ⟨pl, h₁, -, h₂⟩ := h.place
  exact frame_owned_apart h₁ h₂

/-- The current frame has exercisable `Modify` over a reserved place (S1 §43, §49.7): its root authority has no
active derivative. It is a consequence of the isolation, not a premise. -/
theorem Reserved.right (h : Reserved S f x) (hw : WF3 S.flat) (hf : f ∈ S.frames) {c : Nat}
    (ht : (S.view c).top = f) : HasRight (S.view c) .modify x := by
  obtain ⟨pl, h₁, h₂, h₃⟩ := h.place
  obtain ⟨i, z, pr, hz, ha, ho, hm, hpr, hh, hfp⟩ :=
    hw.rootHeld x ⟨h.lt, by simp [SC.flat, parentOf, h₁, h₂]⟩ (h.usable hf)
  rw [show S.flat.P[x]? = some pl from h₁] at hpr; cases hpr
  refine ⟨i, List.mem_range.2 (lt_of_getElem? hz), .base hz ha (by rw [hm]; decide) (by rw [hh, h₃, ht]),
    fun l hl => ?_⟩
  obtain rfl := (Arena.mem_footprint_leaf h.leaf h.lt).1 hl
  have hx : l ∈ z.footprint := (hfp l).2 hl
  have hd : descModes (S.view c) i l = [] := by
    refine List.filterMap_eq_nil_iff.2 fun j _ => ?_
    cases hy : (S.view c).A[j]? with
    | none => rfl
    | some y =>
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_and]
      intro hya hyl hi
      have := h.clear j y hy hya hyl
      rw [S3.ancs, chain_none (by simp [S3.org, hy, this])] at hi
      cases hi
  have : effective (S.view c) i l = some .modify := by
    unfold effective
    rw [show (S.view c).A[i]? = some z from hz]
    simp [ha, hx, hd, effOf, hm]
  rw [this]; decide

theorem Reserved.same {S' : SC} (h : Reserved S f x) (hP : S'.P = S.P) (hd : S'.dead x = false)
    (hA : ∀ (j : Nat) (y : Authority), S'.A[j]? = some y → y.active = true → x ∈ y.footprint →
      ∃ y' : Authority, S.A[j]? = some y' ∧ y'.active = true ∧ x ∈ y'.footprint ∧ y'.origin = y.origin) :
    Reserved S' f x := by
  refine ⟨hP ▸ h.place, hP ▸ h.leaf, hd, fun j y hy ha hx => ?_⟩
  obtain ⟨y', h₁, h₂, h₃, h₄⟩ := hA j y hy ha hx
  exact h₄ ▸ h.clear j y' h₁ h₂ h₃

/-- A map that only deactivates authorities keeps the active ones. -/
private theorem active_map {g : Authority → Authority} (hg : ∀ y, (g y).active = true → g y = y)
    {A : List Authority} {j : Nat} {y : Authority} (h : (A.map g)[j]? = some y) (ha : y.active = true) :
    A[j]? = some y := by
  rw [List.getElem?_map] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [hz, hg z ha]

private theorem cleanup_active {s : S3} {j : Nat} {y : Authority} (h : (cleanup s).A[j]? = some y)
    (ha : y.active = true) : s.A[j]? = some y :=
  active_map (g := fun y => if HolderLive s y.holder then y else { y with active := false })
    (fun y h => by by_cases hy : HolderLive s y.holder <;> simp_all) h ha

/-- An operation of the fragment keeps the isolation of each reserved place, by its direct and its indirect
effects (S1 §§60–75; B2.1.4): an O1 and an O2 cover no reserved leaf; an O4 moves the storage that its
source owns, and no reserved place is owned by a place; the storage that dies with an O12 or an O13 is
owned by a place, and a reserved place is owned by the frame. -/
theorem Reserved.step {R : Reserve} (h : Reserved S f x) (hx : R.Has x) {V : Content} {L : Admin}
    {c : Nat} {d : Demand Θ} {o : Obs} (hk : KPre c d ⟨S, V, L⟩) (hd : d.Within R)
    (hb : d ≠ .bootExit) (hz : d ≠ .finish) : Reserved (effS S c d o) f x := by
  have hne : ∀ {p}, ¬ R.Has p → x ≠ p := fun h e => h (e ▸ hx)
  have keep : ∀ {S' : SC}, S'.P = S.P → S'.dead = S.dead → S'.A = S.A → Reserved S' f x := fun h₁ h₂ h₃ =>
    h.same h₁ (h₂ ▸ h.alive) fun j y hy ha hx => ⟨y, h₃ ▸ hy, ha, hx, rfl⟩
  cases d with
  | bootExit => exact absurd rfl hb
  | finish => exact absurd rfl hz
  | bootDerive | bootEnter | enter | exit | launch | mutex => exact hd.elim
  | cas => cases o with
    | cas _ b => cases b <;> exact keep rfl rfl rfl
    | _ => exact keep rfl rfl rfl
  | derive a p m =>
    refine h.same rfl h.alive fun j y hy ha hl => ?_
    have hy : (S.A ++ [_])[j]? = some y := hy
    rcases addAuth_get (s := S.flat) hy with ⟨-, h'⟩ | ⟨-, rfl⟩
    · exact ⟨y, h', ha, hl, rfl⟩
    · obtain ⟨-, -, hp⟩ := mem_footprint.1 hl
      exact absurd hp (h.not_part (hne hd))
  | split a p rs =>
    refine h.same rfl h.alive fun j y hy ha hl => ?_
    have hy : (S.A ++ (splitRegions S rs).map fun r =>
      ⟨.modify, some a, r, .frame (S.view c).top, true⟩)[j]? = some y := hy
    rcases Nat.lt_or_ge j S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hy; exact ⟨y, hy, ha, hl, rfl⟩
    · rw [List.getElem?_append_right hj] at hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
      obtain ⟨qs, hqs, rfl⟩ := List.mem_map.1 hr
      obtain ⟨q, hq, hl⟩ := List.mem_flatMap.1 hl
      exact absurd (mem_footprint.1 hl).2.2 (h.not_part (hne (hd.2 qs hqs q hq)))
  | transfer a src a' dst =>
    obtain ⟨⟨pl, h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := h
    have hP : (transferEffC S c src dst).P[x]? = some pl := by
      show (transferEff (S.view c) src dst).P[x]? = _
      rw [transfer_P_get, show (S.view c).P[x]? = some pl from h₁]
      simp [h₃, heldIn]
    refine ⟨⟨pl, hP, h₂, h₃⟩, ?_, h₅, fun j y hy ha hl => ?_⟩
    · show isLeaf (transferEff (S.view c) src dst).P x
      simp only [isLeaf, transfer_len, transfer_parentOf]; exact h₄
    · have hy : (transferEff (S.view c) src dst).A[j]? = some y := hy
      rw [transfer_A_get] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      have := h₆ j z hz (by revert ha; split <;> exact id) (by revert hl; split <;> exact id)
      split <;> exact this
  | install b a p =>
    show Reserved (S.set (storeEff (S.view c) b p)) f x
    unfold storeEff
    split
    · rename_i z hz
      refine h.same rfl h.alive fun j y hy ha hl => ?_
      have hy : (S.A.set b { z with holder := .place p })[j]? = some y := hy
      rw [List.getElem?_set] at hy
      split at hy
      · rename_i e
        split at hy <;> cases hy
        exact ⟨z, e ▸ hz, ha, hl, rfl⟩
      · exact ⟨y, hy, ha, hl, rfl⟩
    · exact keep rfl rfl rfl
  | release a =>
    show Reserved (S.set (releaseEff (S.view c) a)) f x
    unfold releaseEff
    split
    · rename_i z hz
      refine h.same rfl h.alive fun j y hy ha hl => ?_
      have hy : (S.A.set a { z with active := false })[j]? = some y := hy
      rw [List.getElem?_set] at hy
      split at hy
      · split at hy <;> cases hy
        cases ha
      · exact ⟨y, hy, ha, hl, rfl⟩
    · exact keep rfl rfl rfl
  | endV p =>
    refine h.same rfl ?_ fun j y hy ha hl => ?_
    · show (S.dead x || decide (OwnedIn S.P p x)) = false
      simp [h.alive, h.not_owned p]
    · have := cleanup_active (s := endUseS (S.view c) p) hy ha
      refine ⟨y, active_map (g := fun y => if heldIn S.P p y.holder then { y with active := false } else y)
        (fun y h => ?_) this ha, ha, hl, rfl⟩
      by_cases hy : heldIn S.P p y.holder <;> simp only [hy] at h ⊢ <;> first | rfl | cases h
  | free p a =>
    have hpx : x ≠ p := by
      rintro rfl
      obtain ⟨pl, h₁, -, h₂⟩ := h.place
      have := hk.ownedRoot
      simp only [OwnedRoot, SC.view, SC.flat, h₁, OptP, h₂] at this
      cases this.2
    refine h.same rfl ?_ fun j y hy ha hl => ?_
    · show (S.dead x || decide (FreedPlace S.P p x)) = false
      simp [h.alive, FreedPlace, h.not_owned p, h.not_part hpx]
    · have := cleanup_active (s := freeS (S.view c) p) hy ha
      refine ⟨y, active_map (g := fun y => if (∃ l ∈ y.footprint, FreedPlace S.P p l) ∨
        heldIn S.P p y.holder then { y with active := false } else y) (fun y h => ?_) this ha, ha, hl, rfl⟩
      by_cases hy : (∃ l ∈ y.footprint, FreedPlace S.P p l) ∨ heldIn S.P p y.holder <;> simp only [hy] at h ⊢ <;>
        first | rfl | cases h
  | alloc pr ow s =>
    have hlt := h.lt
    have hP : ∀ {q}, q < S.P.length → (allocP (S.view c) ow (s.at S.P.length))[q]? = S.P[q]? := fun h =>
      Alloc.allocP_lt (s := S.view c) h
    refine ⟨by rw [show (effS S c (.alloc pr ow s : Demand Θ) o).P[x]? = _ from hP hlt]; exact h.place,
      (Alloc.isLeaf_old (s := S.view c) hk.shapeOK hlt).2 h.leaf, ?_, fun j y hy ha hl => ?_⟩
    · show (if S.P.length ≤ x then false else S.dead x) = false
      simp [h.alive]
    · rcases Alloc.allocA_get hk hy with ⟨-, h'⟩ | ⟨-, rfl⟩
      · exact h.clear j y h' ha hl
      · rfl
  | _ => exact keep rfl rfl rfl

end

/-! ## The load of a state (B2.1.4) -/

/-- The place `x` is supplied to a slot: it is usable and owned by this slot. The parts of a storage root share
its owner and its use (S1 §40, §49.2), so these are the structural places of the usable roots supplied to the
slots (`supplied_iff_root`). -/
def Supplied (R : Reserve) (s : S3) (x : Nat) : Prop :=
  s.Usable x ∧ OptP (s.P[x]?) (fun pl => ∃ o ∈ R.slots, pl.owner = .place o) False

instance (R : Reserve) (s : S3) (x : Nat) : Decidable (Supplied R s x) := by
  unfold Supplied; infer_instance

/-- The load of a state (B2.1.4): the number of structural places supplied to the slots, each counted once. -/
def load (R : Reserve) (s : S3) : Nat :=
  ((List.range s.P.length).filter fun x => decide (Supplied R s x)).length

theorem supplied_iff {R : Reserve} {s : S3} {x : Nat} : Supplied R s x ↔
    s.Usable x ∧ ∃ pl o, s.P[x]? = some pl ∧ o ∈ R.slots ∧ pl.owner = .place o := by
  unfold Supplied
  cases h : s.P[x]? with
  | none => simp [OptP]
  | some pl => simp only [OptP, Option.some.injEq, exists_and_left, exists_eq_left']

/-- The counted places are the parts of the usable storage roots that the slots own (S1 §40, §49.2). -/
theorem supplied_iff_root {R : Reserve} {s : S3} (hw : WF3 s) {x : Nat} :
    Supplied R s x ↔ ∃ r, RootPlace s.P r ∧ Supplied R s r ∧ partOf s.P x r := by
  have move : ∀ {a b : Nat}, s.dead a = s.dead b → (∃ pa pb, s.P[a]? = some pa ∧ s.P[b]? = some pb ∧
      pa.owner = pb.owner) → Supplied R s a → Supplied R s b := by
    rintro a b hd ⟨pa, pb, h₁, h₂, h₃⟩ h
    obtain ⟨hu, pl, o, h₄, h₅, h₆⟩ := supplied_iff.1 h
    rw [h₁] at h₄; cases h₄
    refine supplied_iff.2 ⟨?_, pb, o, h₂, h₅, h₃ ▸ h₆⟩
    cases hu with
    | frame h₇ _ h₈ => rw [h₁] at h₇; cases h₇; rw [h₆] at h₈; cases h₈
    | place h₇ h₈ h₉ hu => rw [h₁] at h₇; cases h₇; exact .place h₂ (hd ▸ h₈) (h₃ ▸ h₉) hu
  constructor
  · intro h
    obtain ⟨r, hr, hp⟩ := exists_rootPlace hw (x + 1) x (Nat.lt_succ_self x) h.1.lt
    exact ⟨r, hr, move (hw.deadOf hp) (hw.ownerOf hp) h, hp⟩
  · rintro ⟨r, -, h, hp⟩
    obtain ⟨pl, pr, h₁, h₂, h₃⟩ := hw.ownerOf hp
    exact move (hw.deadOf hp).symm ⟨pr, pl, h₂, h₁, h₃.symm⟩ h

/-- The due units `L` of a control are exactly what the slots hold (B2.1.4): each unit is an interval of places,
the parts of its root; two units are apart; a place is supplied if and only if it is in one of them. -/
structure Units (R : Reserve) (S : SC) (L : List (UnitRef × Nat)) : Prop where
  supplied : ∀ x, Supplied R S.flat x ↔ ∃ t ∈ L, t.1.root ≤ x ∧ x < t.1.root + t.2
  parts : ∀ t ∈ L, ∀ x, partOf S.P x t.1.root ↔ t.1.root ≤ x ∧ x < t.1.root + t.2
  apart : L.Pairwise fun t t' => t'.1.root + t'.2 ≤ t.1.root
  old : ∀ t ∈ L, t.1.root < S.P.length ∧ t.1.root + t.2 ≤ S.P.length

section
variable {R : Reserve} {S : SC} {f : Nat} {L : List (UnitRef × Nat)}

private theorem intervals_nodup : ∀ {L : List (UnitRef × Nat)},
    L.Pairwise (fun t t' => t'.1.root + t'.2 ≤ t.1.root) →
    (L.flatMap fun t => List.range' t.1.root t.2).Nodup ∧
      (L.flatMap fun t => List.range' t.1.root t.2).length = total L
  | [], _ => by simp [total]
  | t :: L, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    obtain ⟨h₃, h₄⟩ := intervals_nodup h₂
    refine ⟨?_, by simp [total, h₄]⟩
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range', h₃, fun a ha b hb e => ?_⟩
    subst e
    obtain ⟨t', ht', hb⟩ := List.mem_flatMap.1 hb
    have := h₁ t' ht'
    simp only [List.mem_range'_1] at ha hb
    omega

/-- The load is the size of the due units (B2.1.4). -/
theorem Units.load_eq (h : Units R S L) : load R S.flat = total L := by
  obtain ⟨h₁, h₂⟩ := intervals_nodup h.apart
  have hn : ((List.range S.flat.P.length).filter fun x => decide (Supplied R S.flat x)).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  have mem : ∀ x, x ∈ (List.range S.flat.P.length).filter (fun x => decide (Supplied R S.flat x)) ↔
      x ∈ L.flatMap fun t => List.range' t.1.root t.2 := by
    intro x
    rw [List.mem_filter, decide_eq_true_eq, List.mem_flatMap]
    simp only [List.mem_range'_1]
    exact ⟨fun hx => (h.supplied x).1 hx.2, fun hx => ⟨List.mem_range.2 ((h.supplied x).2 hx).1.lt,
      (h.supplied x).2 hx⟩⟩
  rw [← h₂]
  exact Nat.le_antisymm (hn.length_le_of_subset fun x hx => (mem x).1 hx)
    (h₁.length_le_of_subset fun x hx => (mem x).2 hx)

/-- The load does not depend on the context whose view is taken (S2 C2). -/
theorem load_view {c : Nat} (hl : S.Live c) : load R (S.view c) = load R S.flat := by
  unfold load
  congr 1
  refine List.filter_congr fun x _ => ?_
  have : (S.view c).Usable x ↔ S.flat.Usable x :=
    usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hl
  simp only [Supplied, this]; rfl

/-- With the slots isolated, a place is supplied when it is owned by a slot and not dead. -/
theorem Reserved.supplied (hf : f ∈ S.frames) (hs : ∀ o ∈ R.slots, Reserved S f o) {x : Nat} :
    Supplied R S.flat x ↔
      ∃ pl o, S.P[x]? = some pl ∧ o ∈ R.slots ∧ pl.owner = .place o ∧ S.dead x = false := by
  rw [supplied_iff]
  constructor
  · rintro ⟨hu, pl, o, h₁, h₂, h₃⟩
    exact ⟨pl, o, h₁, h₂, h₃, by cases hu <;> assumption⟩
  · rintro ⟨pl, o, h₁, h₂, h₃, h₄⟩
    exact ⟨.place h₁ h₄ h₃ ((hs o h₂).usable hf), pl, o, h₁, h₂, h₃⟩

/-- A step that moves no place and ends no supplied one keeps the units. -/
theorem Units.keep {S' : SC} (h : Units R S L) (hf : f ∈ S.frames) (hf' : f ∈ S'.frames)
    (hs : ∀ o ∈ R.slots, Reserved S f o) (hs' : ∀ o ∈ R.slots, Reserved S' f o) (hP : S'.P = S.P)
    (hd : ∀ x pl o, S.P[x]? = some pl → o ∈ R.slots → pl.owner = .place o → S'.dead x = S.dead x) :
    Units R S' L := by
  refine ⟨fun x => ?_, hP ▸ h.parts, h.apart, hP ▸ h.old⟩
  rw [← h.supplied x, Reserved.supplied hf' hs', Reserved.supplied hf hs, hP]
  exact ⟨fun ⟨pl, o, h₁, h₂, h₃, h₄⟩ => ⟨pl, o, h₁, h₂, h₃, hd x pl o h₁ h₂ h₃ ▸ h₄⟩,
    fun ⟨pl, o, h₁, h₂, h₃, h₄⟩ => ⟨pl, o, h₁, h₂, h₃, (hd x pl o h₁ h₂ h₃).trans h₄⟩⟩

/-- The part that corresponds to a part of the source is the destination or has a parent (S1 §63.2). -/
theorem corr_root {P : List Place} {src dst r r' : Nat} (h : corr P src dst r = some r') :
    r' = dst ∨ parentOf P r' ≠ none := by
  unfold corr at h
  cases r with
  | zero => simp only [corrF] at h; split at h <;> cases h; exact .inl rfl
  | succ n =>
    simp only [corrF] at h
    split at h
    · cases h; exact .inl rfl
    · split at h
      · split at h
        · obtain ⟨p', -, h⟩ := Option.bind_eq_some_iff.1 h
          exact .inr (by rw [(mem_kids.1 (List.mem_of_getElem? h)).2]; simp)
        · cases h
      · cases h

/-- An O4 between two places that are not slots keeps the units: the storage that it moves is owned within its
source before, and within its destination after (S1 §63). -/
theorem Units.transfer (h : Units R S L) {c src dst : Nat} (hf : f ∈ S.frames)
    (hs : ∀ o ∈ R.slots, Reserved S f o) (hs' : ∀ o ∈ R.slots, Reserved (transferEffC S c src dst) f o)
    (h₁ : ∀ o ∈ R.slots, o ≠ src) (h₂ : ∀ o ∈ R.slots, o ≠ dst) : Units R (transferEffC S c src dst) L := by
  have hlen : (transferEffC S c src dst).P.length = S.P.length := transfer_len (S.view c) src dst
  refine ⟨fun x => ?_, fun t ht x => ?_, h.apart, fun t ht => hlen ▸ h.old t ht⟩
  · rw [← h.supplied x, Reserved.supplied (S := transferEffC S c src dst) hf hs', Reserved.supplied hf hs]
    have hP : (transferEffC S c src dst).P[x]? = _ := transfer_P_get (S.view c) src dst x
    rw [hP]
    constructor
    · rintro ⟨pl, o, h₃, ho, h₄, h₅⟩
      obtain ⟨pl', h₆, rfl⟩ := Option.map_eq_some_iff.1 h₃
      split at h₄
      · rename_i hh
        cases hw : pl'.owner with
        | frame g => rw [hw] at hh; exact hh.elim
        | place r =>
          have h₄ : mvTo S.P src dst pl'.owner = .place o := h₄
          rw [hw] at h₄
          simp only [mvTo, Holder.place.injEq] at h₄
          cases hc : corr S.P src dst r with
          | none => rw [hc] at h₄; exact absurd h₄.symm (h₂ o ho)
          | some r' =>
            rw [hc] at h₄
            obtain rfl : r' = o := h₄
            obtain ⟨p, h₇, h₈, -⟩ := (hs _ ho).place
            rcases corr_root hc with h₉ | h₉
            · exact absurd h₉ (h₂ _ ho)
            · exact absurd (by unfold parentOf; rw [h₇]; exact h₈) h₉
      · exact ⟨pl', o, h₆, ho, h₄, h₅⟩
    · rintro ⟨pl, o, h₃, ho, h₄, h₅⟩
      refine ⟨pl, o, ?_, ho, h₄, h₅⟩
      rw [show (S.view c).P[x]? = some pl from h₃, Option.map_some,
        ite_eq_right (by rw [h₄]; exact (hs o ho).not_part (h₁ o ho))]
  · exact (transfer_partOf (S.view c) src dst x t.1.root).trans (h.parts t ht x)

/-- The O14 of a unit adds its shape to the load, and nothing else (S1 §71). -/
theorem Units.alloc (h : Units R S L) {k : K} {c pr ow : Nat} {s : UnitShape}
    (hst : AllocStatic k (S.view c) pr ow (s.at S.P.length)) (ho : ow ∈ R.slots) (hf : f ∈ S.frames)
    (hs : ∀ o ∈ R.slots, Reserved S f o)
    (hs' : ∀ o ∈ R.slots, Reserved (S.set (allocEff (S.view c) ow (s.at S.P.length))) f o) (a : Nat) :
    Units R (S.set (allocEff (S.view c) ow (s.at S.P.length))) ((⟨S.P.length, a, ow⟩, s.length) :: L) := by
  have hlen : (allocP (S.view c) ow (s.at S.P.length)).length = S.P.length + s.length := by
    rw [Alloc.allocP_len]; simp [UnitShape.at, SC.view, SC.flat]
  have hpos : 0 < s.length := by
    have := Alloc.len_pos hst; simpa [UnitShape.at] using this
  have hnew : ∀ {x}, x < (S.set (allocEff (S.view c) ow (s.at S.P.length))).P.length →
      x < S.P.length + s.length := fun h => hlen ▸ h
  refine ⟨fun x => ?_, fun t ht x => ?_, List.pairwise_cons.2 ⟨fun t ht => (h.old t ht).2, h.apart⟩,
    List.forall_mem_cons.2 ⟨⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩⟩
  · rw [Reserved.supplied (S := S.set _) hf hs']
    by_cases hx : x < S.P.length
    · have := h.supplied x
      rw [Reserved.supplied hf hs] at this
      constructor
      · rintro ⟨pl, o, h₁, h₂, h₃, h₄⟩
        have h₁ : (allocP (S.view c) ow (s.at S.P.length))[x]? = some pl := h₁
        rw [Alloc.allocP_lt (s := S.view c) hx] at h₁
        have h₄ : (if S.P.length ≤ x then false else S.dead x) = false := h₄
        rw [ite_eq_right (by omega)] at h₄
        obtain ⟨t, ht, h⟩ := this.1 ⟨pl, o, h₁, h₂, h₃, h₄⟩
        exact ⟨t, .tail _ ht, h⟩
      · rintro ⟨t, ht, h₁, h₂⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only at h₁; omega
        · obtain ⟨pl, o, h₁, h₂, h₃, h₄⟩ := this.2 ⟨t, ht, h₁, h₂⟩
          refine ⟨pl, o, (Alloc.allocP_lt (s := S.view c) hx).trans h₁, h₂, h₃, ?_⟩
          show (if S.P.length ≤ x then false else S.dead x) = false
          rw [ite_eq_right (by omega)]; exact h₄
    · constructor
      · rintro ⟨pl, o, h₁, -⟩
        have : x < (allocP (S.view c) ow (s.at S.P.length)).length := lt_of_getElem? h₁
        exact ⟨_, .head _, by simp only; omega, by simp only; omega⟩
      · rintro ⟨t, ht, h₁, h₂⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only at h₁ h₂
          obtain ⟨i, rfl⟩ : ∃ i, x = S.P.length + i := ⟨x - S.P.length, by omega⟩
          refine ⟨_, ow, Alloc.allocP_new (s := S.view c) (ls := s.at S.P.length)
            (by simp only [UnitShape.at, List.length_map]; omega), ho, rfl, ?_⟩
          show (if S.P.length ≤ S.P.length + i then false else _) = false
          simp
        · have := h.old t ht; omega
  · rcases List.mem_cons.1 ht with rfl | ht
    · constructor
      · intro hp
        exact ⟨Frames.partOf_le hp, hnew hp.1⟩
      · rintro ⟨h₁, h₂⟩
        exact alloc_unit hst x h₁ (by simp only at h₂; omega)
    · by_cases hx : x < S.P.length
      · rw [← h.parts t ht x]
        exact Alloc.partOf_old (s := S.view c) hx
      · constructor
        · rintro ⟨-, h₁ | h₁⟩
          · have := h.old t ht; omega
          · have := Alloc.chain_ge (s := S.view c) hst.shapeOK _ x (Nat.lt_succ_self x) (Nat.not_lt.1 hx) _ h₁
            have h₂ := (h.old t ht).1
            exact absurd this (Nat.not_le.2 h₂)
        · rintro ⟨h₁, h₂⟩; have := h.old t ht; omega
  all_goals show _ ≤ (allocP (S.view c) ow (s.at S.P.length)).length
  all_goals rw [hlen]
  · simp only; omega
  · simp only; omega
  · have := h.old t ht; omega
  · have := h.old t ht; omega

/-- The O13 of the innermost due unit removes its places from the load, and nothing else (S1 §70): the other
units are owned by slots, which the frame owns. An O13 that is rejected has no effect. -/
theorem Units.free {u : UnitRef} {n : Nat} (h : Units R S ((u, n) :: L)) {k : K} {c a : Nat}
    (hpre : FreePre k (S.view c) u.root a) (hf : f ∈ S.frames) (hs : ∀ o ∈ R.slots, Reserved S f o)
    (hs' : ∀ o ∈ R.slots, Reserved (S.set (freeEff (S.view c) u.root)) f o) :
    Units R (S.set (freeEff (S.view c) u.root)) L := by
  obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h.apart
  refine ⟨fun x => ?_, fun t ht => h.parts t (.tail _ ht), h₂, fun t ht => h.old t (.tail _ ht)⟩
  have hx := h.supplied x
  rw [Reserved.supplied hf hs] at hx
  rw [Reserved.supplied (S := S.set _) hf hs']
  have hdead : ∀ {pl : Place} {o : Nat}, S.P[x]? = some pl → o ∈ R.slots → pl.owner = .place o →
      ((S.set (freeEff (S.view c) u.root)).dead x = false ↔
        S.dead x = false ∧ ¬ (u.root ≤ x ∧ x < u.root + n)) := by
    intro pl o h₃ h₄ h₅
    have hnot : ¬ OwnedIn S.P u.root x := by
      intro h'
      have hne : o ≠ u.root := by
        rintro rfl
        obtain ⟨pl', h₆, -, h₇⟩ := (hs _ h₄).place
        have := hpre.ownedRoot
        simp only [OwnedRoot, SC.view, SC.flat, h₆, OptP, h₇] at this
        cases this.2
      cases h' with
      | direct h₆ h₇ h₈ => rw [h₃] at h₆; cases h₆; rw [h₅] at h₇; cases h₇; exact (hs _ h₄).not_part hne h₈
      | step h₆ h₇ h₈ => rw [h₃] at h₆; cases h₆; rw [h₅] at h₇; cases h₇; exact (hs _ h₄).not_owned _ h₈
    show (S.dead x || decide (FreedPlace S.P u.root x)) = false ↔ _
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, FreedPlace, h.parts _ (.head _) x]
    simp only [hnot, or_false]
  constructor
  · rintro ⟨pl, o, h₃, h₄, h₅, h₆⟩
    obtain ⟨h₇, h₈⟩ := (hdead h₃ h₄ h₅).1 h₆
    obtain ⟨t, ht, h₉⟩ := hx.1 ⟨pl, o, h₃, h₄, h₅, h₇⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact absurd h₉ h₈
    · exact ⟨t, ht, h₉⟩
  · rintro ⟨t, ht, h₉⟩
    obtain ⟨pl, o, h₃, h₄, h₅, h₇⟩ := hx.2 ⟨t, .tail _ ht, h₉⟩
    refine ⟨pl, o, h₃, h₄, h₅, (hdead h₃ h₄ h₅).2 ⟨h₇, fun h' => ?_⟩⟩
    have := h₁ t ht
    simp only at this
    omega

end

/-! ## The fragment, on every reached prefix (B2.1.4) -/

/-- What holds at each point of the fragment, for the control `q` of the context `c`, whose current frame is
`f`: the control needs its room within `M`, and names no reserved place; each reserved place is isolated; the
provider is `Init`; and the due units of the control are what the slots hold. -/
structure Held (R : Reserve) (M c f : Nat) (S : SC) (q : Ctl Θ X) : Prop where
  room : q.Room M
  tidy : q.Tidy R
  frame : ∃ fs, S.stk c = f :: fs
  reserved : ∀ x, R.Has x → Reserved S f x
  init : S.I R.prov = .init
  units : Units R S q.dues

section
variable {R : Reserve} {M c f : Nat}

theorem mem_frames_of_stk {S : SC} (h : ∃ fs, S.stk c = f :: fs) : f ∈ S.frames := by
  obtain ⟨fs, h⟩ := h
  exact SC.mem_frames.2 ⟨c, by rw [h]; exact .head _⟩

/-- An operation of the fragment keeps the initialization of the provider (S1 §§60–71): it writes, ends or
creates no leaf of it. -/
theorem effS_init {S : SC} (h : Reserved S f R.prov) (hi : S.I R.prov = .init) {d : Demand Θ} {o : Obs}
    (hd : d.Within R) (hb : d ≠ .bootExit) (hz : d ≠ .finish) : (effS S c d o).I R.prov = .init := by
  have wr : ∀ p, (if R.prov ∈ region S p then InitSt.init else S.I R.prov) = .init := by
    intro p; split <;> first | rfl | exact hi
  cases d with
  | bootExit => exact absurd rfl hb
  | finish => exact absurd rfl hz
  | bootDerive | bootEnter | enter | exit | launch | mutex => exact hd.elim
  | write a p | store a p | rmw a p => exact wr p
  | cas a p => cases o with
    | cas _ b =>
      cases b
      · exact hi
      · exact wr p
    | _ => exact hi
  | release a => unfold effS releaseEff; dsimp only; split <;> exact hi
  | transfer a src a' dst =>
    show (if R.prov ∈ footprint S.P dst then InitSt.init else
      if R.prov ∈ footprint S.P src then .moved else S.I R.prov) = .init
    rw [ite_eq_right fun hl => h.not_part (fun e => hd.1 (.inl e.symm)) (mem_footprint.1 hl).2.2]
    split <;> first | rfl | exact hi
  | install b a p =>
    unfold effS storeEffC storeEff; dsimp only; split
    · show (if R.prov = p then InitSt.init else S.I R.prov) = .init
      split <;> first | rfl | exact hi
    · exact hi
  | endV p =>
    show (if R.prov ∈ footprint S.P p then InitSt.uninit else S.I R.prov) = .init
    rw [ite_eq_right fun hl => h.not_part (fun e => hd (.inl e.symm)) (mem_footprint.1 hl).2.2]
    exact hi
  | alloc pr ow s =>
    show (if S.P.length ≤ R.prov then InitSt.uninit else S.I R.prov) = .init
    rw [ite_eq_right (Nat.not_le.2 h.lt)]
    exact hi
  | _ => exact hi

/-- An operation of the fragment keeps the correspondence between the due units and the storage of the slots
(B2.1.4), for the event `e` that it is for the control. -/
theorem units_step {P : Program Θ X} {st : Shared} {q q' : Ctl Θ X} {d : Demand Θ} {o : Obs}
    (hb : q.phase.Begun) (hr : request P q = some (.core d)) (h : Held R M c f st.S q) (hd : d.Within R)
    (hx : d ≠ .bootExit) (hz : d ≠ .finish) (hk : KPre c d st) (hf' : f ∈ (effS st.S c d o).frames)
    (hs' : ∀ x, R.Has x → Reserved (effS st.S c d o) f x)
    (hm : Move Θ X q (opEvent q st.S o (.core d)) q') : Units R (effS st.S c d o) q'.dues := by
  have hf := mem_frames_of_stk h.frame
  have hs : ∀ o ∈ R.slots, Reserved st.S f o := fun o ho => h.reserved o (.inr ho)
  have hs'' : ∀ o' ∈ R.slots, Reserved (effS st.S c d o) f o' := fun o ho => hs' o (.inr ho)
  have hn : ∀ A p, q.cur = .opening A p → A.unit = none := fun A p hc => by
    have := h.room
    unfold Ctl.Room at this
    rw [hc] at this
    exact this.1
  obtain ⟨h₁, h₂, h₃, h₄⟩ := unit_event (S := st.S) (o := o) hb hr
  obtain ⟨m₁, m₂, m₃⟩ := move_dues hm hn
  have same : (∀ pr ow s, d ≠ .alloc pr ow s) → (∀ p a, d ≠ .free p a) → q'.dues = q.dues := fun ha hf =>
    m₃ fun i u => ⟨fun he => by
        obtain ⟨_, _, _, _, -, -, -, h, -⟩ := (h₁ i u).1 he
        cases h; exact ha _ _ _ rfl,
      fun he => by
        obtain ⟨_, _, -, -, -, h⟩ := (h₂ i u).1 he
        cases h; exact hf _ _ rfl⟩
  have keep : (∀ pr ow s, d ≠ .alloc pr ow s) → (∀ p a, d ≠ .free p a) → (effS st.S c d o).P = st.S.P →
      (∀ x pl o', st.S.P[x]? = some pl → o' ∈ R.slots → pl.owner = .place o' →
        (effS st.S c d o).dead x = st.S.dead x) → Units R (effS st.S c d o) q'.dues := fun ha hf₁ hP hdd => by
    rw [same ha hf₁]
    exact h.units.keep hf hf' hs hs'' hP hdd
  cases d with
  | bootExit => exact absurd rfl hx
  | finish => exact absurd rfl hz
  | bootDerive | bootEnter | enter | exit | launch | mutex => exact hd.elim
  | alloc pr ow s =>
    obtain ⟨i, u, he⟩ := h₃ _ _ _ rfl
    obtain ⟨A, p, d', pr', hc, -, hu, h₅, h₆, -⟩ := (h₁ i u).1 he
    cases h₅
    obtain ⟨A', p', hc', h₇⟩ := m₁ i u he
    rw [hc] at hc'; cases hc'
    rw [h₇]
    obtain ⟨r, a, ow⟩ := u
    simp only at h₆; subst h₆
    rw [show A.decl.size = d'.shape.length by simp [ScopeDecl.size, hu]]
    exact h.units.alloc hk hd.2.1 hf hs hs'' a
  | free p a =>
    obtain ⟨i, u, he⟩ := h₄ _ _ rfl
    obtain ⟨w, A, -, -, -, h₅⟩ := (h₂ i u).1 he
    cases h₅
    obtain ⟨n, h₆⟩ := m₂ i u he
    have hU := h.units
    rw [h₆] at hU
    exact hU.free hk hf hs hs''
  | endV p =>
    refine keep (by simp) (by simp) rfl fun x pl o' h₅ h₆ h₇ => ?_
    have : ¬ OwnedIn st.S.P p x := by
      intro h'
      cases h' with
      | direct h₈ h₉ h' =>
        rw [h₅] at h₈; cases h₈; rw [h₇] at h₉; cases h₉
        exact (hs _ h₆).not_part (p := p) (fun e => hd (.inr (e ▸ h₆))) h'
      | step h₈ h₉ h' =>
        rw [h₅] at h₈; cases h₈; rw [h₇] at h₉; cases h₉
        exact (hs _ h₆).not_owned _ h'
    show (st.S.dead x || decide (OwnedIn st.S.P p x)) = st.S.dead x
    simp [this]
  | release a =>
    refine keep (by simp) (by simp) ?_ fun x _ _ _ _ _ => ?_ <;> unfold effS releaseEff <;> dsimp only <;>
      split <;> rfl
  | install b a p =>
    refine keep (by simp) (by simp) ?_ fun x _ _ _ _ _ => ?_ <;> unfold effS storeEffC storeEff <;>
      dsimp only <;> split <;> rfl
  | transfer a src a' dst =>
    rw [same (by simp) (by simp)]
    exact h.units.transfer hf hs hs'' (fun o ho e => hd.1 (.inr (e ▸ ho))) fun o ho e => hd.2 (.inr (e ▸ ho))
  | cas => cases o with
    | cas _ b => cases b <;> exact keep (by simp) (by simp) rfl fun _ _ _ _ _ _ => rfl
    | _ => exact keep (by simp) (by simp) rfl fun _ _ _ _ _ _ => rfl
  | _ => exact keep (by simp) (by simp) rfl fun _ _ _ _ _ _ => rfl

/-- One step of the context of the fragment keeps the correspondence of its control with the state (B2.1.4).
Nothing is assumed of its success: a rejected request has no step, and changes nothing. -/
theorem held_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ₁ : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} (hs : Step P E m σ a (.running σ₁))
    (hac : a.ctx = c) (hσ : ControlLive σ) (hk : KInvCA σ.st.S) (hq : σ.Q c = some q) (hb : q.phase.Begun)
    (hq' : σ₁.Q c = some q') (hu' : q'.phase.User) (h : q.phase.User → Held R M c f σ.st.S q) :
    Held R M c f σ₁.st.S q' := by
  subst hac
  have hmv := step_move hE hσ hs hq hb
  obtain ⟨q₂, hm, hq₂⟩ : ∃ q₂, Move Θ X q (eventOf q σ.st.S a) q₂ ∧ q' = q₂ := by
    rcases hmv with ⟨h, -⟩ | ⟨-, q₂, hm, h⟩
    · exact absurd rfl h
    · exact ⟨q₂, hm, h q' hq'⟩
  subst hq₂
  have huser : q.phase.User := by
    generalize eventOf q σ.st.S a = e at hm
    cases hm <;> first | assumption | exact hu'.elim
  have h := h huser
  have hn : ∀ A p, q.cur = .opening A p → A.unit = none := fun A p hc => by
    have := h.room
    unfold Ctl.Room at this
    rw [hc] at this
    exact this.1
  have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := fun hx => by
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    obtain ⟨h₁, h₂, h₃⟩ := hx
    simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
    generalize eventOf _ _ _ = e at hm
    cases hm <;> exact hu'.elim
  have hroom := move_room hm h.room fun c hc => by
    have := h.tidy.cur
    rw [hc] at this; exact this
  cases hs with
  | @tau c q₀ q₁ hq₀ ht =>
    rw [show σ.Q c = some q from hq] at hq₀; cases hq₀
    have : q' = q₁ := by simpa [Config.next, CtlChange.apply, Act.ctx] using hq'.symm
    subst this
    refine ⟨hroom, tau_tidy ht h.tidy, h.frame, h.reserved, h.init, ?_⟩
    rw [(move_dues hm hn).2.2 fun i u => ?_]
    · exact h.units
    · simp only [eventOf, tauEvent]
      constructor <;> split <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  | @complete q₀ hq₀ hph =>
    rw [show σ.Q 0 = some q from hq] at hq₀; cases hq₀
    rw [hph] at huser; exact huser.elim
  | @failed c q₀ x args lbls st' hq₀ hr hf =>
    rw [show σ.Q c = some q from hq] at hq₀; cases hq₀
    obtain ⟨d, h', -⟩ := h.tidy.request huser hr fun h => absurd h hx
    cases h'
  | @op c q₀ r o out hq₀ hr ho hout =>
    rw [show σ.Q c = some q from hq] at hq₀; cases hq₀
    obtain ⟨d, rfl, hd, hal⟩ := h.tidy.request huser hr fun h => absurd h hx
    have hw := outRel_core hout
    have hself := (next_self hE hσ (show σ.Q c = some q from hq) hr hout (st := out.st)).symm.trans hq'
    obtain ⟨res, hsucc, -, -, hfr, hret⟩ := hout
    have hst := succ_stk hk hsucc
    obtain ⟨hpre, -, -, hS⟩ := kout_ok hsucc.1 hsucc.2.2.1
    have hz : d ≠ .finish := by rintro rfl; rw [hret] at hself; cases hself
    have hq'' : q' = resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2 := by
      have hret : out.retire = false := by rw [hret]; cases d <;> first | rfl | exact absurd rfl hz
      simpa [hret, hw, resume] using hself.symm
    have hx : d ≠ .bootExit := by
      rintro rfl
      exact user_not_boot huser hr hx trivial
    have hstk : out.st.S.stk c = σ.st.S.stk c := by
      cases d <;> first | exact hd.elim | exact absurd rfl hx | exact absurd rfl hz | exact hst c
    have hfr' : ∃ fs, out.st.S.stk c = f :: fs := hstk ▸ h.frame
    have hres : ∀ x, R.Has x → Reserved (effS σ.st.S c d o) f x := fun x hx' =>
      (h.reserved x hx').step hx' (V := σ.st.V) (L := σ.st.L) hpre hd hx hz
    have hlt : ∀ p, R.Has p → p < σ.st.S.P.length := fun p hp => (h.reserved p hp).lt
    show Held R M c f out.st.S q'
    refine ⟨hroom, ?_, hfr', hS ▸ hres, ?_, ?_⟩
    · rw [hq'']
      refine done_tidy huser h.tidy _ (hd.result hlt o) fun A p hc a r hr' i => ?_
      rcases request_user huser hr with ⟨_, _, _, _, hc', -⟩ | ⟨-, hc', -⟩ | ⟨A', p', u, d', hc', hau, hreq, hd'⟩ |
        ⟨_, _, _, _, _, hc', -⟩ | ⟨_, _, _, hc', -⟩ | ⟨_, _, hc', -⟩ | ⟨_, _, hc', -⟩ | ⟨_, _, _, hc', -⟩ | ⟨-, hc', -⟩ <;> rw [hc] at hc' <;> cases hc'
      cases hd'
      obtain ⟨pr, ow, rfl, -⟩ := A.created_eq (S := σ.st.S) (o := o) hau hreq
      simp only [result, Option.some.injEq, LVal.desig.injEq] at hr'
      obtain ⟨-, rfl⟩ := hr'
      exact fun h' => by have := hlt _ h'; omega
    · rw [hS]; exact effS_init (h.reserved _ (.inl rfl)) h.init hd hx hz
    · rw [hS]
      exact units_step hb hr h hd hx hz hpre (hS ▸ mem_frames_of_stk hfr') hres hm

end

/-- The entry of the fragment (B2.1.4), for the plan `p` run by the control `q` of the context `c`, with the
current frame `f`. It asks for the inherited invariants, for the only live context, for the hygiene of the plan
and of the bindings received, for the isolation of the reserved places, and that no unit is supplied to a
slot. The exercisable `Modify` over the reserved places follows (`Reserved.right`). Nothing is asked of the
future: neither margin, nor success, nor legality. -/
structure FragmentEntry (R : Reserve) (c f : Nat) (σ : Config (Ctl Θ X)) (q : Ctl Θ X) (p : Plan Θ X) :
    Prop where
  live : ControlLive σ
  inv : KInvCA σ.st.S
  alone : ∀ d, d ≠ c → σ.Q d = none
  control : σ.Q c = some q
  user : q.phase.User
  plan : q.cur = .run p
  start : q.kont = []
  tidy : p.Tidy R
  env : TidyEnv R q.env
  pay : TidyPay R q.pay
  frame : ∃ fs, σ.st.S.stk c = f :: fs
  reserved : ∀ x, R.Has x → Reserved σ.st.S f x
  init : σ.st.S.I R.prov = .init
  empty : ∀ x, ¬ Supplied R σ.st.S.flat x

section
variable {R : Reserve} {c f : Nat}

/-- On every prefix of the fragment, on both machines, the control corresponds to the state (B2.1.4): it needs
its room within the bound of the plan, the reserved places are isolated, and the due units are what the
slots hold. The prefix is any run of the machine: no request of it is assumed legal, available or
successful beyond the steps that it has taken. -/
theorem fragment_held {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    {σ₀ σ : Config (Ctl Θ X)} {q₀ q : Ctl Θ X} {p : Plan Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (h₀ : FragmentEntry R c f σ₀ q₀ p) (hr : Run (Step P E m) (.running σ₀) h (.running σ))
    (hq : σ.Q c = some q) (hu : q.phase.User) : Held R p.peak c f σ.st.S q := by
  have key := Run.invariant (Step := Step P E m) (Inv := fun σ => ControlLive σ ∧ KInvCA σ.st.S ∧
      (∀ d, d ≠ c → σ.Q d = none) ∧
      ∀ q, σ.Q c = some q → q.phase.Begun ∧ (q.phase.User → Held R p.peak c f σ.st.S q)) ?_ hr ?_
  · exact ((key.2 σ (.inl rfl)).2.2.2 q hq).2 hu
  · rintro σ a σ₁ hI (hs | hs)
    · obtain ⟨hl, hk, ha, hc⟩ := hI
      have hac : a.ctx = c := Decidable.byContradiction fun hne => by
        have : σ.Q a.ctx ≠ none := by cases hs <;> simp_all [Act.ctx]
        exact this (ha _ hne)
      have hl' := controlLive_step hE hl hs
      obtain ⟨q₁, hq₁⟩ : ∃ q₁, σ.Q c = some q₁ := by
        rw [← hac]
        cases hs <;> exact ⟨_, ‹_›⟩
      obtain ⟨hb, hu₁⟩ := hc q₁ hq₁
      refine ⟨hl', run_kInvCA hE hdd (.cons hs (.nil _)) hk, fun d hd => ?_, fun q' hq' => ⟨?_, fun hu' => ?_⟩⟩
      · have hσ := ha d hd
        cases hs with
        | tau | failed | complete =>
          simp only [Act.ctx] at hac
          subst hac
          simpa [Config.next, CtlChange.apply, setAt, hd] using hσ
        | @op c' q₀ r o out hq₀ hr' ho hout =>
          have hac : c' = c := hac
          subst hac
          rw [hq₁] at hq₀; cases hq₀
          have hcore : ∃ d', r = .core d' ∧ ∀ ps s vs, d' ≠ .launch ps s vs := by
            by_cases huser : q₁.phase.User
            · by_cases hx : q₁.phase = .entry ∧ q₁.cur = .run .skip ∧ q₁.kont = []
              · obtain ⟨ph, env, pay, cur, k, n⟩ := q₁
                obtain ⟨h₁, h₂, h₃⟩ := hx
                simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
                cases hr'; exact ⟨_, rfl, fun ps s vs => by rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, -, h⟩ <;> rw [h] <;> nofun⟩
              · obtain ⟨d', h, hd', -⟩ := (hu₁ huser).tidy.request huser hr' fun h => absurd h hx
                exact ⟨d', h, fun ps s vs e => by subst e; exact hd'⟩
            · rcases request_position hr' with ⟨n, hph, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨hu, -⟩
              · exact absurd hph (hb n)
              · exact ⟨_, h, fun ps s vs => by rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, -, h⟩ <;> rw [h] <;> nofun⟩
              · exact ⟨_, h, nofun⟩
              · exact absurd hu huser
          obtain ⟨d', rfl, hnl⟩ := hcore
          obtain ⟨_, -, -, -, hfr, -⟩ := hout
          simpa [Config.next, CtlChange.apply, setAt, brings_quiet hr' hnl hfr, hd] using hσ
      · rcases step_move hE hl hs hq₁ hb with ⟨h, -⟩ | ⟨-, q₂, hm, h⟩
        · exact absurd hac h
        · rw [h q' hq']; exact hm.begun
      · exact held_step hE hs hac hl hk hq₁ hb hq' hu' hu₁
    · cases hs <;> exact hI
  · rintro σ (hs | hs) <;> cases hs
    refine ⟨h₀.live, h₀.inv, h₀.alone, fun q hq => ?_⟩
    rw [h₀.control] at hq; cases hq
    refine ⟨h₀.user.begun, fun _ => ⟨?_, ⟨h₀.env, h₀.pay, ?_, ?_⟩, h₀.frame, h₀.reserved, h₀.init, ?_⟩⟩
    · simp [Ctl.Room, h₀.plan, h₀.start, dueK, liveK, total, RoomK]
    · rw [h₀.plan]; exact h₀.tidy
    · rw [h₀.start]; simp
    · rw [show q₀.dues = [] by simp [Ctl.dues, Ctl.live, Cur.live, liveK, h₀.plan, h₀.start]]
      exact ⟨fun x => ⟨fun h => absurd h (h₀.empty x), by simp⟩, by simp, .nil, by simp⟩

/-- The correspondence between the load, the due units and the remaining control (B2.1.4), on every prefix of
the fragment: the load is the size of the due units of the control, within the bound. At the start of a turn
of a repetition, these are the units due at its entry. -/
theorem fragment_load {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    {σ₀ σ : Config (Ctl Θ X)} {q₀ q : Ctl Θ X} {p : Plan Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (h₀ : FragmentEntry R c f σ₀ q₀ p) (hr : Run (Step P E m) (.running σ₀) h (.running σ))
    (hq : σ.Q c = some q) (hu : q.phase.User) :
    load R σ.st.S.flat = total q.dues ∧ total q.dues ≤ p.peak ∧
    ∀ b, q.cur = .run (.loop b) → load R σ.st.S.flat = dueK q.kont := by
  have hh := fragment_held hE hdd h₀ hr hq hu
  refine ⟨hh.units.load_eq, hh.room.due_le, fun b hc => ?_⟩
  rw [hh.units.load_eq]
  simp [Ctl.dues, Ctl.live, Cur.live, hc, dueK]

/-- The variations of the load along one step of the fragment (B2.1.4): the O14 of a unit adds its places, its
O13 removes them, and no other step changes the load. A rejected O13 has no step. -/
theorem load_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    {σ₀ σ σ₁ : Config (Ctl Θ X)} {q₀ q q' : Ctl Θ X} {p : Plan Θ X} {a : Act Θ X}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (h₀ : FragmentEntry R c f σ₀ q₀ p)
    (hr : Run (Step P E m) (.running σ₀) h (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User)
    (hs : Step P E m σ a (.running σ₁)) (hac : a.ctx = c) (hq' : σ₁.Q c = some q') (hu' : q'.phase.User) :
    (∀ i u, eventOf q σ.st.S a = some (.create i u) → ∃ A b, q.cur = .opening A b ∧
      load R σ₁.st.S.flat = load R σ.st.S.flat + A.decl.size) ∧
    (∀ i u, eventOf q σ.st.S a = some (.free i u) → ∃ n, (u, n) ∈ q.dues ∧
      load R σ.st.S.flat = load R σ₁.st.S.flat + n) ∧
    ((∀ i u, eventOf q σ.st.S a ≠ some (.create i u) ∧ eventOf q σ.st.S a ≠ some (.free i u)) →
      load R σ₁.st.S.flat = load R σ.st.S.flat) := by
  have hh := fragment_held hE hdd h₀ hr hq hu
  have hh' := fragment_held hE hdd h₀ (hr.append (.cons hs (.nil _))) hq' hu'
  have hσ : ControlLive σ := controlLive_run hE h₀.live hr
  rw [hh.units.load_eq, hh'.units.load_eq]
  obtain ⟨q₂, hm, rfl⟩ : ∃ q₂, Move Θ X q (eventOf q σ.st.S a) q₂ ∧ q' = q₂ := by
    rcases step_move hE hσ hs hq hu.begun with ⟨h, -⟩ | ⟨-, q₂, hm, h⟩
    · exact absurd hac h
    · exact ⟨q₂, hm, h q' hq'⟩
  obtain ⟨m₁, m₂, m₃⟩ := move_dues hm fun A b hc => by
    have := hh.room
    unfold Ctl.Room at this
    rw [hc] at this
    exact this.1
  refine ⟨fun i u he => ?_, fun i u he => ?_, fun he => by rw [m₃ he]⟩
  · obtain ⟨A, b, hc, hd⟩ := m₁ i u he
    exact ⟨A, b, hc, by rw [hd]; simp [total, Nat.add_comm]⟩
  · obtain ⟨n, hd⟩ := m₂ i u he
    exact ⟨n, by rw [hd]; exact .head _, by rw [hd]; simp [total, Nat.add_comm]⟩

/-- A static shape with one root, placed after `n` places, satisfies the conditions of O14 on shapes, whatever
the state (S1 §71.1). -/
theorem UnitShape.OneRoot.at {s : UnitShape} (h : s.OneRoot) (n : Nat) :
    s.at n ≠ [] ∧ ShapeOK n (s.at n).toShape ∧ (rootIdx (s.at n).toShape).length = 1 := by
  obtain ⟨hne, hall⟩ := h
  have hlen : (s.at n).toShape.length = s.length := by simp [UnitShape.at, LocalShape.toShape]
  have hget : ∀ i : Nat, (((s.at n).toShape)[i]?).bind (·.1) = ((s[i]?).bind (·.1)).map (n + ·) := by
    intro i
    simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map]
    cases s[i]? <;> rfl
  have hown : ∀ i : Nat, (((s.at n).toShape)[i]?).bind (·.2.1) = none := by
    intro i
    simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map]
    cases s[i]? <;> rfl
  have hpos : 0 < s.length := List.length_pos_iff.2 hne
  refine ⟨by simp [UnitShape.at, hne], fun i hi => ⟨?_, by rw [hown]; trivial⟩, ?_⟩
  · rw [hlen] at hi
    have := hall i hi
    rw [hget]
    cases hp : (s[i]?).bind (·.1) with
    | none => trivial
    | some r =>
      rw [hp] at this
      exact ⟨Nat.le_add_right .., Nat.add_lt_add_left this n, by rw [hown, hown]⟩
  · have : rootIdx (s.at n).toShape = (List.range s.length).filter fun i => decide (i = 0) := by
      unfold rootIdx
      rw [hlen]
      refine List.filter_congr fun i hi => ?_
      have := hall i hi
      rw [hget]
      cases hp : (s[i]?).bind (·.1) with
      | none => rw [hp] at this; have : i = 0 := this; simp [this]
      | some r =>
        rw [hp] at this
        have : r < i := this
        have : i ≠ 0 := by omega
        simp [this]
    rw [this]
    obtain ⟨k, hk⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by omega⟩
    rw [hk, List.range_succ_eq_map]
    simp [List.filter_map, Function.comp_def]

/-- **The bound at each automatic O14** (B2.1.4). On every prefix of the fragment, on both machines, whose
control has entered a scope or region with the unit `u`, the request is the O14 of this shape from the
reserved provider for one of the slots, its static preconditions hold (S1 §71, items 1–3), and the load
of the state with the shape is within the bound of the plan. -/
theorem fragment_alloc {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    {σ₀ σ : Config (Ctl Θ X)} {q₀ q : Ctl Θ X} {p : Plan Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (h₀ : FragmentEntry R c f σ₀ q₀ p) (hr : Run (Step P E m) (.running σ₀) h (.running σ))
    (hq : σ.Q c = some q) {pr ow : Nat} {s : UnitShape} (hreq : request P q = some (.core (.alloc pr ow s))) :
    pr = R.prov ∧ ow ∈ R.slots ∧ KPre c (.alloc pr ow s : Demand Θ) σ.st ∧
      load R (σ.st.S.view c) + s.length ≤ p.peak := by
  have huser : q.phase.User := by
    rcases request_position hreq with ⟨n, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩
    · cases h
    · cases h
    · rw [h]; trivial
    · cases h
    · exact h
  have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := fun hx => by
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    obtain ⟨h₁, h₂, h₃⟩ := hx
    simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
    have h := Req.core.inj (Option.some.inj hreq)
    rcases epilogue_cases P with ⟨-, h'⟩ | ⟨t, -, h'⟩ <;> rw [h'] at h <;> cases h
  have hh := fragment_held hE hdd h₀ hr hq huser
  obtain ⟨d, hd, hw, hal⟩ := hh.tidy.request huser hreq fun h => absurd h hx
  cases hd
  obtain ⟨A, a, u, hc, hu, rfl⟩ := hal _ _ _ rfl
  obtain ⟨rfl, ho, hs⟩ := hw
  have hk : KInvCA σ.st.S := run_kInvCA hE hdd hr h₀.inv
  have hf := mem_frames_of_stk hh.frame
  have hl : σ.st.S.Live c := by
    obtain ⟨fs, h⟩ := hh.frame
    refine Decidable.byContradiction fun hn => ?_
    unfold SC.stk at h
    unfold SC.Live at hn
    cases hx : σ.st.S.C[c]? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h hn
      simp only [OptP] at hn
      simp [hn] at h
  have ht : (σ.st.S.view c).top = f := by
    obtain ⟨fs, h⟩ := hh.frame
    simp [S3.top, SC.view_F_live hl, h]
  have hview : ∀ {x}, σ.st.S.flat.Usable x → (σ.st.S.view c).Usable x := fun h =>
    (usable_mem_congr (t := σ.st.S.flat) (F' := (σ.st.S.view c).F) fun _ => SC.mem_view_F hl).2 h
  have hp := hh.reserved _ (.inl rfl)
  have hs' := hh.reserved _ (.inr ho)
  obtain ⟨h₁, h₂, h₃⟩ := hs.at σ.st.S.P.length
  refine ⟨rfl, ho, ⟨h₁, h₂, h₃, hview (hp.usable hf), fun l hl' => ?_, .inl (hp.right hk.1.1.2 hf ht),
    hs'.right hk.1.1.2 hf ht, hview (hs'.usable hf)⟩, ?_⟩
  · obtain rfl := (Arena.mem_footprint_leaf hp.leaf hp.lt).1 hl'
    exact hh.init
  · rw [load_view hl, hh.units.load_eq]
    have hroom := hh.room
    unfold Ctl.Room at hroom
    rw [hc] at hroom
    obtain ⟨hn, hroom, -⟩ := hroom
    have h₁ : total q.dues = dueK q.kont := by
      simp [Ctl.dues, Ctl.live, Cur.live, hc, Activation.due, hn, dueK]
    have h₂ : A.decl.size = u.shape.length := by simp [ScopeDecl.size, hu]
    omega

/-! ## The capacity contract and its guarantee (B2.1.4) -/

/-- The capacity contract of the local provider (B2.1.4, reference capacity contract): in every state, it
satisfies a shape exactly when the load of its slots and the shape fit in `cap` places. -/
def Capacity (k : K) (R : Reserve) (cap : Nat) : Prop :=
  ∀ (ls : LocalShape) (s : S3), k.Satisfiable R.prov ls s ↔ load R s + ls.length ≤ cap

/-- The kernel contract `ks` with the provider of `R` limited to `cap` places: only the availability of this
provider changes (S1 §48, §71). -/
def limited (ks : KShared) (R : Reserve) (cap : Nat) : KShared :=
  { ks with Satisfiable := fun p ls s =>
      if p = R.prov then load R s + ls.length ≤ cap else ks.toK.Satisfiable p ls s }

/-- The limited contract satisfies the capacity contract, keeps every other field, and keeps the soundness of
the deallocation contract (B2.1.4). -/
theorem limited_capacity (ks : KShared) (R : Reserve) (cap : Nat) :
    Capacity (limited ks R cap).toK R cap ∧
    { limited ks R cap with Satisfiable := ks.toK.Satisfiable } = ks ∧
    (DDSound ks.toK → DDSound (limited ks R cap).toK) :=
  ⟨fun _ _ => by simp [limited], rfl, id⟩

/-- **The capacity guarantee of the fragment** (B2.1.4, Failure boundary): with the bound of the plan within
the capacity of the provider, at every automatic O14 of every reached prefix, on both machines, the load and
the shape are within the bound, the provider satisfies the shape, and the class `fail` is excluded. The
capacity contract gives no margin: the inequality comes from the correspondence of the control with the
state on this prefix. -/
theorem capacity_suffices {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    (hdd : DDSound Θ.ks.toK) {cap : Nat} (hcap : Capacity Θ.ks.toK R cap)
    {σ₀ σ : Config (Ctl Θ X)} {q₀ q : Ctl Θ X} {p : Plan Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (h₀ : FragmentEntry R c f σ₀ q₀ p) (hpeak : p.peak ≤ cap)
    (hr : Run (Step P E m) (.running σ₀) h (.running σ)) (hq : σ.Q c = some q) {pr ow : Nat} {s : UnitShape}
    (hreq : request P q = some (.core (.alloc pr ow s))) :
    KPre c (.alloc pr ow s : Demand Θ) σ.st ∧
    load R (σ.st.S.view c) + s.length ≤ p.peak ∧ p.peak ≤ cap ∧
    Θ.ks.toK.Satisfiable pr (s.at σ.st.S.P.length) (σ.st.S.view c) ∧
    ¬ Fails c (.alloc pr ow s : Demand Θ) σ.st := by
  obtain ⟨rfl, -, hk, hle⟩ := fragment_alloc hE hdd h₀ hr hq hreq
  have hsat : Θ.ks.toK.Satisfiable R.prov (s.at σ.st.S.P.length) (σ.st.S.view c) := by
    rw [hcap]
    simp only [UnitShape.at, List.length_map]
    omega
  exact ⟨hk, hle, hpeak, hsat, fun hn => hn hsat⟩

/-- The conclusion of `IF-02` (B1.1.6) for every legal and enabled request, on a domain where the class `fail` is
excluded: at every reached prefix of the fragment, such a request of its control is in the class `ok`, so it has a
successor for every admissible observation, and the machine has the corresponding transition. Outside this domain the
O14 of an automatic unit may be in the class `fail`, which has its own contract (B1.2, B2.1.4). -/
theorem if02_on_fragment {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    (hdd : DDSound Θ.ks.toK) {cap : Nat} (hcap : Capacity Θ.ks.toK R cap)
    {σ₀ σ : Config (Ctl Θ X)} {q₀ q : Ctl Θ X} {p : Plan Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (h₀ : FragmentEntry R c f σ₀ q₀ p) (hpeak : p.peak ≤ cap)
    (hr : Run (Step P E m) (.running σ₀) h (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User)
    {r : Req Θ X} (hreq : request P q = some r) {o : Obs} (hl : (reqIface E).Legal c r σ.st)
    (he : (reqIface E).Enabled c r σ.st) (ho : (reqIface E).Adm m c r σ.st o) :
    (∃ w st', (reqIface E).Succ c r σ.st o w st') ∧
      ∃ a σ', a.ctx = c ∧ Step P E m σ a (.running σ') := by
  obtain ⟨d, rfl⟩ : ∃ d, r = .core d := by
    by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
    · obtain ⟨ph, env, pay, cur, k, n⟩ := q
      obtain ⟨h₁, h₂, h₃⟩ := hx
      simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
      cases hreq; exact ⟨_, rfl⟩
    · obtain ⟨d, h, -⟩ := (fragment_held hE hdd h₀ hr hq hu).tidy.request hu hreq fun h => absurd h hx
      exact ⟨d, h⟩
  have hf : ¬ Fails c d σ.st := by
    cases d with
    | alloc pr ow s => exact (capacity_suffices hE hdd hcap h₀ hpeak hr hq hreq).2.2.2.2
    | _ => exact id
  exact ⟨(reqIface_laws hE).2.2.1 c _ σ.st o hl he hf ho, _, _, rfl, step_native hq hreq hl he hf ho⟩

end

end Ern.ControlFlow
