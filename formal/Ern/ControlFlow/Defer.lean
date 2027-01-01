import Ern.ControlFlow.Exit

/-!
# Deferred actions (B2.7, B5.6.1–3)

`specs/ERN_Control_Flow_Specification_v0.1.md`:

* the registration of an occurrence is one step of the control, at the site and once the values of its
  immediate preparation are there (`enroll_step`; B2.7.1, B5.6.1);
* the occurrences of an activation, in order (`enrolled`), those that the reason of its closing selects,
  the last one first (`chosen`), those started and those completed (`Story.actions`, `run_actions`; B2.7.2,
  B5.6.2);
* at the landing of a transfer all the selected actions of the activations that it leaves are complete
  (`exit_actions`; B5.6.2);
* a registration site is reached at most once in an activation (`sites_once`; B2.7.3, B2-H13).

The lists hold occurrences and not bodies: two occurrences with one body are two elements. Waiting keeps
the cursor (`pending_trail`), a stop completes nothing (`stopped_trail`), and no statement assumes or
concludes that an action completes. The reason of an exit is an input of the transfer; its classification is
due (`Obligations`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The occurrences of an activation -/

/-- The action registered, started or completed, and the way of a closing, in an event. -/
def Ev.enrolled? : Ev Θ X → Option (Action Θ X)
  | .enroll _ a => some a
  | _ => none
def Ev.started? : Ev Θ X → Option (Action Θ X)
  | .start _ a => some a
  | _ => none
def Ev.finished? : Ev Θ X → Option (Action Θ X)
  | .finish _ a => some a
  | _ => none
def Ev.closed? : Ev Θ X → Option (Option Way)
  | .close _ w => some w
  | _ => none

/-- The occurrences registered in the activation `i`, in order; those whose body has started, and those that
are complete, in order; the ways by which its closing has started (B2.7.1–2). -/
def enrolled (i : Nat) (es : List (Ev Θ X)) : List (Action Θ X) := (eventsOf i es).filterMap Ev.enrolled?
def started (i : Nat) (es : List (Ev Θ X)) : List (Action Θ X) := (eventsOf i es).filterMap Ev.started?
def finished (i : Nat) (es : List (Ev Θ X)) : List (Action Θ X) := (eventsOf i es).filterMap Ev.finished?
def closings (i : Nat) (es : List (Ev Θ X)) : List (Option Way) := (eventsOf i es).filterMap Ev.closed?

/-- The occurrences that a closing by `w` selects among the registered ones `as`, in reverse order of
registration (B2.7.2; B5.6.1). -/
def chosen (w : Option Way) (as : List (Action Θ X)) : List (Action Θ X) :=
  as.reverse.filter fun a => a.decl.selected (reasonOf w)

/-- The actions in what remains to do. -/
def Todo.act? : Todo Θ X → Option (Action Θ X)
  | .act a => some a
  | .fin _ => none

theorem agenda_acts (A : Activation Θ X) (w : Option Way) :
    (A.agenda w).filterMap Todo.act? = A.acts.filter fun a => a.decl.selected (reasonOf w) := by
  have fins : ∀ l : List EndOp, (l.map (Todo.fin (Θ := Θ) (X := X))).filterMap Todo.act? = [] := by
    intro l; induction l <;> simp_all [Todo.act?, List.filterMap_cons]
  have acts : ∀ l : List (Action Θ X), (l.flatMap fun a =>
      (if a.decl.selected (reasonOf w) then [Todo.act a] else []) ++
        (A.decl.endsAt w (.after a.decl.site)).map .fin).filterMap Todo.act? =
      l.filter fun a => a.decl.selected (reasonOf w) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.filterMap_append, List.filterMap_append, fins, ih]
      by_cases h : a.decl.selected (reasonOf w) <;> simp [h, Todo.act?]
  simp only [Activation.agenda, ScopeDecl.toClose, List.filterMap_append, fins, acts, List.nil_append,
    List.append_nil]
  split
  · rw [fins, List.append_nil]
  · simp

/-- The occurrences of one activation at a point of its history `E` (B5.6.1–2). Before its closing nothing is
started. The closing fixes its way, so its reason, and what is selected; the completed occurrences are a
prefix of the selection; at most the next one is running; the rest is what remains to do. -/
def ActsAt (E : List (Ev Θ X)) : Option (Activation Θ X × Stage Θ X) → Prop
  | some (A, .opening) => A.acts = [] ∧ E.filterMap Ev.enrolled? = [] ∧ E.filterMap Ev.closed? = [] ∧
      E.filterMap Ev.started? = [] ∧ E.filterMap Ev.finished? = []
  | some (A, .body) => A.acts = (E.filterMap Ev.enrolled?).reverse ∧ E.filterMap Ev.closed? = [] ∧
      E.filterMap Ev.started? = [] ∧ E.filterMap Ev.finished? = []
  | some (_, .closing w t) => E.filterMap Ev.closed? = [w] ∧
      E.filterMap Ev.started? = E.filterMap Ev.finished? ∧
      chosen w (E.filterMap Ev.enrolled?) = E.filterMap Ev.finished? ++ t.filterMap Todo.act?
  | some (_, .acting w a t) => E.filterMap Ev.closed? = [w] ∧
      E.filterMap Ev.started? = E.filterMap Ev.finished? ++ [a] ∧
      chosen w (E.filterMap Ev.enrolled?) = E.filterMap Ev.finished? ++ a :: t.filterMap Todo.act?
  | none => ∃ w, E.filterMap Ev.closed? = [w] ∧ E.filterMap Ev.started? = E.filterMap Ev.finished? ∧
      chosen w (E.filterMap Ev.enrolled?) = E.filterMap Ev.finished?

theorem filterMap_snoc {α β : Type} (f : α → Option β) (l : List α) (x : α) :
    (l ++ [x]).filterMap f = l.filterMap f ++ (f x).toList := by
  cases h : f x <;> simp [h]

theorem Story.actions {i : Nat} {E : List (Ev Θ X)} {x : Option (Activation Θ X × Stage Θ X)}
    (h : Story Θ X i E x) : ActsAt E x := by
  induction h with
  | enter d => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | opened _ _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    exact ⟨by rw [h₁, h₂]; rfl, h₃⟩
  | create u _ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih
    simp only [ActsAt, filterMap_snoc, h₁, h₂, h₃, h₄, h₅]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | intro x _ ih => exact ih
  | enroll a _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only [ActsAt, filterMap_snoc, h₂, h₃, h₄, Activation.enroll, h₁]
    exact ⟨by simp [Ev.enrolled?], rfl, rfl, rfl⟩
  | close w _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only [ActsAt, filterMap_snoc, h₂, h₃, h₄, agenda_acts, chosen, h₁]
    exact ⟨rfl, rfl, by simp [Ev.enrolled?, Ev.finished?]⟩
  | fin _ ih => exact ih
  | start _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [ActsAt, filterMap_snoc, h₁, h₂]
    exact ⟨rfl, by simp [Ev.started?, Ev.finished?], by
      simpa [Ev.enrolled?, Ev.finished?, Todo.act?, List.filterMap_cons] using h₃⟩
  | finish _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [ActsAt, filterMap_snoc, h₁, h₂]
    exact ⟨rfl, by simp [Ev.started?, Ev.finished?], by simpa [Ev.enrolled?, Ev.finished?] using h₃⟩
  | free _ _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [ActsAt, filterMap_snoc, h₁, h₂]
    exact ⟨rfl, rfl, by simpa [Ev.enrolled?, Ev.finished?] using h₃⟩
  | @retire _ _ w _ _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨w, ?_⟩
    simp only [filterMap_snoc, h₁, h₂]
    exact ⟨rfl, rfl, by simpa [Ev.enrolled?, Ev.finished?] using h₃⟩

/-- No action is registered once the closing of the activation has started (B2.7.3: a registration in a
deferred body belongs to an activation of this body). -/
theorem Story.sealed {i : Nat} {E : List (Ev Θ X)} {x : Option (Activation Θ X × Stage Θ X)}
    (h : Story Θ X i E x) : ∀ {E₁ E₂ : List (Ev Θ X)} {w : Option Way}, E = E₁ ++ .close i w :: E₂ →
      E₂.filterMap Ev.enrolled? = [] := by
  have none_closed : ∀ {E E₁ E₂ : List (Ev Θ X)} {w : Option Way}, E = E₁ ++ .close i w :: E₂ →
      E.filterMap Ev.closed? ≠ [] := by
    rintro E E₁ E₂ w rfl h
    simp [Ev.closed?] at h
  -- a new last event which is not a registration
  have snoc : ∀ {E E₁ E₂ : List (Ev Θ X)} {w : Option Way} {e : Ev Θ X}, e.enrolled? = none →
      (∀ {E₁ E₂ : List (Ev Θ X)} {w : Option Way}, E = E₁ ++ .close i w :: E₂ →
        E₂.filterMap Ev.enrolled? = []) →
      E ++ [e] = E₁ ++ .close i w :: E₂ → E₂.filterMap Ev.enrolled? = [] := by
    intro E E₁ E₂ w e he ih h
    rcases List.eq_nil_or_concat E₂ with rfl | ⟨E₃, e', rfl⟩
    · rfl
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
      cases h₂
      rw [List.concat_eq_append, filterMap_snoc, ih h₁, he]; rfl
  induction h with
  | enter d =>
    intro E₁ E₂ w h
    exact absurd rfl (none_closed h)
  | opened _ _ ih | intro _ _ ih | fin _ ih => exact ih
  | enroll a h' _ =>
    intro E₁ E₂ w h
    refine absurd ?_ (none_closed h)
    rw [filterMap_snoc, h'.actions.2.1]; rfl
  | _ => rename_i ih; exact snoc rfl ih

/-! ## The actions of a history -/

/-- The history of each identity of a context that started without activation. -/
theorem run_story {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (i : Nat) :
    eventsOf i (trail c h) = [] ∨ ∃ x, Story Θ X i (eventsOf i (trail c h)) x := by
  obtain ⟨q₁, -, hL, -⟩ := run_ledger hE hr hσ hq h0.user.begun h0.live
  by_cases hr : q.next ≤ i ∧ i < q₁.next
  · by_cases hl : i ∈ q₁.live.map (·.1.id)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
      exact .inr ⟨_, hL.live p hp⟩
    · exact .inr ⟨_, hL.gone i hr.1 hr.2 hl⟩
  · exact .inl (hL.other i (by omega))

/-- B2.7.2, B5.6.1–2, on every prefix of every execution, for the activation `i` of a context that started
without any. It is closed by at most one way, which fixes the reason and the selection; before this closing
no action has started. Then the completed occurrences are a prefix of the selected ones, taken in reverse
order of registration; the started ones are the completed ones and at most one more, which is the next one
and is running; so none is run twice, and the body of an occurrence that is not selected never runs. If the
activation has been removed, every selected occurrence is complete. -/
theorem run_actions {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (i : Nat) :
    (closings i (trail c h) = [] ∧ started i (trail c h) = [] ∧ finished i (trail c h) = [] ∧
        .retire i ∉ trail c h) ∨
      ∃ w, closings i (trail c h) = [w] ∧
        finished i (trail c h) <+: chosen w (enrolled i (trail c h)) ∧
        started i (trail c h) <+: chosen w (enrolled i (trail c h)) ∧
        (started i (trail c h) = finished i (trail c h) ∨
          ∃ a, started i (trail c h) = finished i (trail c h) ++ [a]) ∧
        (.retire i ∈ trail c h → finished i (trail c h) = chosen w (enrolled i (trail c h))) := by
  have ret : .retire i ∈ trail c h → .retire i ∈ eventsOf i (trail c h) :=
    fun h => List.mem_filter.2 ⟨h, by simp [Ev.id]⟩
  rcases run_story hE hr hσ hq h0 i with h' | ⟨x, h'⟩
  · refine .inl ⟨by simp [closings, h'], by simp [started, h'], by simp [finished, h'], fun h => ?_⟩
    have := ret h; rw [h'] at this; cases this
  · have ha := h'.actions
    unfold closings started finished enrolled
    cases x with
    | none =>
      obtain ⟨w, h₁, h₂, h₃⟩ := ha
      exact .inr ⟨w, h₁, by rw [h₃]; exact List.prefix_rfl, by rw [h₂, h₃]; exact List.prefix_rfl, .inl h₂,
        fun _ => h₃.symm⟩
    | some p =>
      have hn : .retire i ∉ trail c h := fun h => h'.live (by simp) (ret h)
      obtain ⟨A, st⟩ := p
      cases st with
      | opening => exact .inl ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hn⟩
      | body => exact .inl ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hn⟩
      | closing w t =>
        obtain ⟨h₁, h₂, h₃⟩ := ha
        exact .inr ⟨w, h₁, ⟨_, h₃.symm⟩, by rw [h₂]; exact ⟨_, h₃.symm⟩, .inl h₂, fun h => absurd h hn⟩
      | acting w a t =>
        obtain ⟨h₁, h₂, h₃⟩ := ha
        exact .inr ⟨w, h₁, ⟨_, h₃.symm⟩, by rw [h₂, h₃]; exact ⟨t.filterMap Todo.act?, by simp⟩,
          .inr ⟨a, h₂⟩, fun h => absurd h hn⟩

/-- B5.6.1: once the closing of an activation has started, its registered occurrences and its reason no longer
change, in any longer prefix. -/
theorem closing_fixed {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₁ h₂ : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) (h₁ ++ h₂) s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) {i : Nat} (hc : closings i (trail c h₁) ≠ []) :
    enrolled i (trail c (h₁ ++ h₂)) = enrolled i (trail c h₁) ∧
      closings i (trail c (h₁ ++ h₂)) = closings i (trail c h₁) := by
  have hsplit : eventsOf i (trail c (h₁ ++ h₂)) = eventsOf i (trail c h₁) ++ eventsOf i (trail c h₂) := by
    rw [trail_append, eventsOf_append]
  obtain ⟨w, hw⟩ : ∃ w, .close i w ∈ eventsOf i (trail c h₁) := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hc
    obtain ⟨e, he, hw⟩ := List.mem_filterMap.1 hw
    have hid := (List.mem_filter.1 he).2
    cases e with
    | close j w' =>
      have : j = i := of_decide_eq_true hid
      subst this; exact ⟨_, he⟩
    | _ => cases hw
  obtain ⟨E₁, E₂, hE₁⟩ := List.append_of_mem hw
  rcases run_story hE hr hσ hq h0 i with h' | ⟨x, h'⟩
  · rw [hsplit, hE₁] at h'; simp at h'
  · have hs := h'.sealed (E₁ := E₁) (E₂ := E₂ ++ eventsOf i (trail c h₂)) (w := w) (by
      rw [hsplit, hE₁]; simp)
    rw [List.filterMap_append, List.append_eq_nil_iff] at hs
    refine ⟨by unfold enrolled; rw [hsplit, List.filterMap_append, hs.2, List.append_nil], ?_⟩
    have hlen : (closings i (trail c (h₁ ++ h₂))).length ≤ 1 := by
      rcases run_actions hE hr hσ hq h0 i with ⟨h, -⟩ | ⟨w, h, -⟩ <;> rw [h] <;> simp
    have hcat : closings i (trail c (h₁ ++ h₂)) =
        closings i (trail c h₁) ++ (eventsOf i (trail c h₂)).filterMap Ev.closed? := by
      unfold closings; rw [hsplit, List.filterMap_append]
    rw [hcat] at hlen ⊢
    have := List.length_pos_iff.2 hc
    rw [List.length_append] at hlen
    rw [List.length_eq_zero_iff.1 (by omega :
      ((eventsOf i (trail c h₂)).filterMap Ev.closed?).length = 0), List.append_nil]

/-- B5.6.2: after the first landing of a transfer by `w` (`exit_path`), every action that `w` selects among those
registered in an activation of the suffix is complete. The premises are the conclusions of `exit_path` on the
removals and the events from the departure on; `hopen` says that the closings of the suffix start after the
departure. -/
theorem exit_actions {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n₀ : Nat}
    {h₀ h₁ : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} {w : Way} {D : List Nat} (hr : Run (Step P E m) (.running σ) (h₀ ++ h₁) s)
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (h0 : q.Starts) (hD : ∀ i ∈ D, i < n₀)
    (hopen : ∀ i ∈ D, closings i (trail c h₀) = [])
    (hrem : (removals (trail c h₁)).filter (· ∈ D) = D)
    (hway : ∀ e ∈ trail c h₁, e.OnWay n₀ (some w) D) :
    ∀ i ∈ D, closings i (trail c (h₀ ++ h₁)) = [some w] ∧
      finished i (trail c (h₀ ++ h₁)) = chosen (some w) (enrolled i (trail c (h₀ ++ h₁))) := by
  intro i hi
  have hret : .retire i ∈ trail c h₁ := by
    have : i ∈ (removals (trail c h₁)).filter (· ∈ D) := by rw [hrem]; exact hi
    obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 (List.mem_filter.1 this).1
    cases e <;> simp [Ev.retired?] at he'
    subst he'; exact he
  have hret' : .retire i ∈ trail c (h₀ ++ h₁) := by rw [trail_append]; exact List.mem_append_right _ hret
  rcases run_actions hE hr hσ hq h0 i with ⟨-, -, -, hn⟩ | ⟨w', h₁', -, -, -, h₂⟩
  · exact absurd hret' hn
  · have hw : w' = some w := by
      have hm : w' ∈ closings i (trail c (h₀ ++ h₁)) := by rw [h₁']; simp
      have hcat : closings i (trail c (h₀ ++ h₁)) = closings i (trail c h₀) ++ closings i (trail c h₁) := by
        unfold closings; rw [trail_append, eventsOf_append, List.filterMap_append]
      rw [hcat, hopen i hi, List.nil_append] at hm
      obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 hm
      obtain ⟨hmem, hid⟩ := List.mem_filter.1 he
      cases e with
      | close j w'' =>
        have : j = i := of_decide_eq_true hid
        subst this; cases he'
        exact (hway _ hmem).2 _ _ rfl (hD _ hi)
      | _ => cases he'
    subst hw
    exact ⟨h₁', h₂ hret'⟩

/-- An activation of the suffix has not started its closing when the transfer departs: the suffix holds no
suspended closing (B2.8.1). -/
theorem suffix_open {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ σ' : Config (Ctl Θ X)} {q q' : Ctl Θ X}
    (hr : Run (Step P E m) (.running σ) h (.running σ')) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (hq' : σ'.Q c = some q') {w : Way} {J K : List (Kont Θ X)}
    (hk : q'.kont = J ++ K) (hs : Suffix (some w) J K) :
    ∀ i ∈ ids J, i < q'.next ∧ closings i (trail c h) = [] := by
  obtain ⟨-, -, hL⟩ := reached hE hr hσ hq h0 (show ctlAt c (.running σ') = some q' from hq')
  intro i hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  have hlive : p ∈ q'.live := by
    simp only [Ctl.live, hk, liveK_append]
    exact List.mem_append_right _ (List.mem_append_left _ hp)
  have hstage : p.2 = .body := by
    have : ∀ J : List (Kont Θ X), (∀ κ ∈ J, κ.Passed w) → ∀ p ∈ liveK J, p.2 = .body := by
      intro J hJ
      induction J with
      | nil => intro p hp; cases hp
      | cons κ J ih =>
        have ih := ih fun κ h => hJ κ (.tail _ h)
        cases κ with
        | scope A =>
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact ih p hp
        | closing => exact (hJ _ (.head _)).elim
        | _ => exact ih
    exact this J hs.1 p hp
  refine ⟨(hL.bound p hlive).2, ?_⟩
  have ha := (hL.live p hlive).actions
  obtain ⟨A, st⟩ := p
  simp only at hstage; subst hstage
  exact ha.2.1

/-! ## Registration (B2.7.1, B5.6.1) -/

/-- The registration, the start and the completion of an occurrence, read on the control that performs them.
An occurrence is registered at its site, by one local step that needs all the values of its immediate
preparation, in the enclosing lexical activation, with these values. Its body, with the ends placed on the
edge of the closing (B3.5.5), starts with these same values and the bindings of the closing, whatever the
state then holds. No operation has one of these events. -/
theorem enroll_step {q : Ctl Θ X} :
    (∀ i a, tauEvent q = some (.enroll i a) ↔ ∃ d p vs A, q.cur = .run (.register d p) ∧
      capture q.env d.prep = some vs ∧ lexical q.kont = some A ∧ A.id = i ∧ a = ⟨d, vs, p⟩) ∧
    (∀ i a, tauEvent q = some (.start i a) ↔ ∃ w A t, q.cur = .close w A (.act a :: t) ∧ A.id = i) ∧
    (∀ i a, tauEvent q = some (.finish i a) ↔ ∃ w v A t k, q.cur = .run .skip ∧
      q.kont = .closing w v A a t :: k ∧ A.id = i) ∧
    (∀ (S : SC) (o : Obs) (r : Req Θ X) i a, opEvent q S o r ≠ some (.enroll i a) ∧
      opEvent q S o r ≠ some (.start i a) ∧ opEvent q S o r ≠ some (.finish i a)) ∧
    ∀ q' w A a t, q.cur = .close w A (.act a :: t) → tauStep q = some q' →
      q'.env = install q.env a.vals ∧ q'.cur = .run (.scope a.decl.region (a.body.atEdge w)) := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  refine ⟨fun i a => ⟨fun h => ?_, ?_⟩, fun i a => ⟨fun h => ?_, ?_⟩, fun i a => ⟨fun h => ?_, ?_⟩,
    fun S o r i a => ?_, ?_⟩
  · simp only [tauEvent] at h
    split at h <;> first | (cases h; done) | skip
    obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨A, hA, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨_, _, vs, A, rfl, hv, hA, rfl, rfl⟩
  · rintro ⟨d, p, vs, A, rfl, hv, hA, rfl, rfl⟩
    simp only at hv hA
    simp [tauEvent, hv, hA]
  · simp only [tauEvent] at h
    split at h <;> first | (cases h; done) | (cases h; exact ⟨_, _, _, rfl, rfl⟩) |
      (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h)
  · rintro ⟨w, A, t, rfl, rfl⟩; rfl
  · simp only [tauEvent] at h
    split at h <;> first | (cases h; done) | (cases h; exact ⟨_, _, _, _, _, rfl, rfl, rfl⟩) |
      (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h)
  · rintro ⟨w, v, A, t, k', rfl, rfl, rfl⟩; rfl
  · cases r with
    | ext => simp [opEvent]
    | core d =>
      simp only [opEvent]
      split <;> simp [Option.map_eq_some_iff]
  · intro q' w A a t hc h
    simp only at hc; subst hc
    cases ph <;> cases h <;> exact ⟨rfl, rfl⟩

/-- The start of an action without placement by edge (B2.7.3; B5.6.2): the same body on every edge. -/
theorem start_uniform {q q' : Ctl Θ X} {w : Option Way} {A : Activation Θ X} {a : Action Θ X}
    {t : List (Todo Θ X)} (hu : a.body.Uniform) (hc : q.cur = .close w A (.act a :: t))
    (h : tauStep q = some q') :
    q'.env = install q.env a.vals ∧ q'.cur = .run (.scope a.decl.region a.body) := by
  have := (enroll_step (q := q)).2.2.2.2 q' w A a t hc h
  rwa [Plan.atEdge_uniform w hu] at this

/-! ## Each site at most once in an activation (B2-H13) -/

/-- The sites of the occurrences `as`. -/
abbrev sitesOf (as : List (Action Θ X)) : List Nat := as.map (·.decl.site)

/-- The sites `S` that the evaluation above can still reach, those of the continuations of the same
activation, and those already reached in it are pairwise distinct, for each enclosing activation. An open invocation
reaches none of the sites of its caller (B2.7.1, B4.6.1). -/
def SitesK : List Nat → List (Kont Θ X) → Prop
  | S, .seq q :: k => SitesK (S ++ q.sites) k
  | S, .loop _ :: k | S, .block _ _ :: k => SitesK S k
  | S, .scope A :: k => if A.decl.region then SitesK S k else (S ++ sitesOf A.acts).Nodup ∧ SitesK [] k
  | _, .closing _ _ _ _ _ :: k | _, .frame _ :: k => SitesK [] k
  | _, [] => True

def SitesC (k : List (Kont Θ X)) : Cur Θ X → Prop
  | .run p => SitesK p.sites k
  | .leave _ | .close _ _ _ => SitesK [] k
  | .opening A p => SitesK p.sites (.scope A :: k)

theorem sitesK_region {A : Activation Θ X} {k : List (Kont Θ X)} {S : List Nat}
    (h : A.decl.region = true) : SitesK S (.scope A :: k) = SitesK S k := by
  simp only [SitesK, h, ite_true]

theorem sitesK_scope {A : Activation Θ X} {k : List (Kont Θ X)} {S : List Nat}
    (h : A.decl.region = false) :
    SitesK S (.scope A :: k) = ((S ++ sitesOf A.acts).Nodup ∧ SitesK [] k) := by
  simp [SitesK, h]

theorem SitesK.mono : ∀ {k : List (Kont Θ X)} {S S' : List Nat}, SitesK S k → S'.Sublist S → SitesK S' k
  | [], _, _, _, _ => trivial
  | .seq q :: k, _, _, h, hs => SitesK.mono (k := k) h (hs.append (List.Sublist.refl _))
  | .loop _ :: k, _, _, h, hs | .block _ _ :: k, _, _, h, hs => SitesK.mono (k := k) h hs
  | .scope A :: k, _, _, h, hs => by
    cases hA : A.decl.region with
    | true => rw [sitesK_region hA] at h ⊢; exact SitesK.mono h hs
    | false =>
      rw [sitesK_scope hA] at h ⊢
      exact ⟨h.1.sublist (hs.append (List.Sublist.refl _)), h.2⟩
  | .closing _ _ _ _ _ :: _, _, _, h, _ | .frame _ :: _, _, _, h, _ => h

theorem onLexical_scope {f : Activation Θ X → Activation Θ X} {A : Activation Θ X}
    {k k' : List (Kont Θ X)} (h : onLexical f (.scope A :: k) = some k') :
    (A.decl.region = true ∧ ∃ k₁, onLexical f k = some k₁ ∧ k' = .scope A :: k₁) ∨
      (A.decl.region = false ∧ k' = .scope (f A) :: k) := by
  unfold onLexical at h
  split at h
  · rename_i hA
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨hA, k₁, h', rfl⟩
  · rename_i hA
    cases h; exact .inr ⟨by simpa using hA, rfl⟩

theorem SitesK.introduce {x : Nat} : ∀ {k k' : List (Kont Θ X)} {S : List Nat}, SitesK S k →
    onLexical (·.introduce x) k = some k' → SitesK S k'
  | .scope A :: k, k', S, h, hk => by
    rcases onLexical_scope hk with ⟨hA, k₁, h', rfl⟩ | ⟨hA, rfl⟩
    · rw [sitesK_region hA] at h ⊢; exact SitesK.introduce h h'
    · rw [sitesK_scope hA] at h; rw [sitesK_scope (A := A.introduce x) hA]; exact h
  | .seq q :: k, k', S, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 hk
    exact SitesK.introduce (k := k) (k' := k₁) (S := S ++ q.sites) h h'
  | .loop q :: k, k', S, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 hk
    exact SitesK.introduce (k := k) (k' := k₁) (S := S) h h'
  | .block ℓ y :: k, k', S, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 hk
    exact SitesK.introduce (k := k) (k' := k₁) (S := S) h h'
  | .closing _ _ _ _ _ :: _, _, _, _, hk | .frame _ :: _, _, _, _, hk => by cases hk
  | [], _, _, _, hk => by cases hk

/-- A registration moves its site from those that can be reached to those that have been. -/
theorem SitesK.enroll {a : Action Θ X} : ∀ {k k' : List (Kont Θ X)} {S : List Nat},
    SitesK (a.decl.site :: S) k → onLexical (·.enroll a) k = some k' → SitesK S k'
  | .scope A :: k, k', S, h, hk => by
    rcases onLexical_scope hk with ⟨hA, k₁, h', rfl⟩ | ⟨hA, rfl⟩
    · rw [sitesK_region hA] at h ⊢; exact SitesK.enroll h h'
    · rw [sitesK_scope hA] at h; rw [sitesK_scope (A := A.enroll a) hA]
      exact ⟨(List.perm_middle (a := a.decl.site) (l₁ := S) (l₂ := sitesOf A.acts)).nodup_iff.2 h.1, h.2⟩
  | .seq q :: k, k', S, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 hk
    exact SitesK.enroll (k := k) (k' := k₁) (S := S ++ q.sites) h h'
  | .loop q :: k, k', S, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 hk
    exact SitesK.enroll (k := k) (k' := k₁) (S := S) h h'
  | .block ℓ y :: k, k', S, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 hk
    exact SitesK.enroll (k := k) (k' := k₁) (S := S) h h'
  | .closing _ _ _ _ _ :: _, _, _, _, hk | .frame _ :: _, _, _, _, hk => by cases hk
  | [], _, _, _, hk => by cases hk

/-- The sites of the enclosing activation, and those that can still be reached, are distinct. -/
theorem SitesK.lexical : ∀ {k : List (Kont Θ X)} {S : List Nat} {A : Activation Θ X}, SitesK S k →
    lexical k = some A → (S ++ sitesOf A.acts).Nodup
  | .scope A :: k, S, B, h, hA => by
    unfold ControlFlow.lexical at hA
    split at hA
    · rename_i hr; rw [sitesK_region hr] at h; exact SitesK.lexical h hA
    · rename_i hr; rw [sitesK_scope (by simpa using hr)] at h; cases hA; exact h.1
  | .seq q :: k, S, B, h, hA =>
    (SitesK.lexical (k := k) h hA).sublist
      ((List.sublist_append_left S q.sites).append (List.Sublist.refl _))
  | .loop _ :: k, _, _, h, hA | .block _ _ :: k, _, _, h, hA => SitesK.lexical (k := k) h hA
  | .closing _ _ _ _ _ :: _, _, _, _, hA | .frame _ :: _, _, _, _, hA => by cases hA
  | [], _, _, _, hA => by cases hA

/-- A formed plan without carrier has no site of its own. -/
theorem formed_sites : ∀ {p : Plan Θ X} {T : List Nat}, p.Formed T false → p.sites = []
  | .op _ _ p q, T, h | .seq p q, T, h | .cond _ p q, T, h => by
    simp only [Plan.sites, formed_sites h.1, formed_sites h.2, List.append_nil]
  | .edge _ p _, T, h => formed_sites (p := p) h.1
  | .loop p, T, h => formed_sites (p := p) h
  | .block _ _ p, T, h => formed_sites (p := p) h
  | .scope d p, T, h => by
    unfold Plan.sites
    split
    · rename_i hr; exact formed_sites (T := T) (by simpa [hr] using h.1)
    · rfl
  | .register _ _, _, h => by cases h.1
  | .skip, _, _ | .exit _ _, _, _ | .trap, _, _ | .intro _ _, _, _ | .call _, _, _ | .launch _ _, _, _ => rfl

/-- Every step of a formed control keeps the sites distinct (B2-H13). -/
theorem move_sites {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') (hf : q.Formed)
    (hs : SitesC q.kont q.cur) : SitesC q'.kont q'.cur := by
  unfold Ctl.Formed at hf
  cases h with
  | next => exact hs
  | again => show SitesK _ _; rw [formed_sites hf.2.1]; exact hs
  | blockEnd => exact hs
  | seq => exact hs
  | @cond _ _ _ _ _ _ _ _ b =>
    cases b
    · exact SitesK.mono hs (List.sublist_append_right _ _)
    · exact SitesK.mono hs (List.sublist_append_left _ _)
  | edge => show SitesK _ _; rw [← hf.1.2.2]; exact hs
  | loop => exact hs
  | block => exact hs
  | exit => exact hs
  | passSeq => exact SitesK.mono hs (List.nil_sublist _)
  | passLoop => exact hs
  | passBlock => exact hs
  | land => exact hs
  | intro _ _ hk => exact SitesK.introduce hs hk
  | @register _ _ _ a p vs _ _ _ _ _ _ _ hk => exact SitesK.enroll (a := ⟨a, vs, p⟩) (S := []) hs hk
  | @enter _ _ _ d p k n =>
    show SitesK p.sites (.scope _ :: k)
    have hs' : SitesK (if d.region then p.sites else []) k := hs
    cases hr : d.region with
    | true => rw [sitesK_region hr]; simpa [hr] using hs'
    | false => rw [sitesK_scope hr]; exact ⟨by simpa using hf.1.2 hr, by simpa [hr] using hs'⟩
  | opened => exact hs
  | created => exact hs
  | @bodyEnd _ _ _ A | @bodyLeft _ _ _ _ A =>
    have hs' : SitesK [] (.scope A :: _) := hs
    cases hr : A.decl.region with
    | true => rw [sitesK_region hr] at hs'; exact hs'
    | false => rw [sitesK_scope hr] at hs'; exact hs'.2
  | fin => exact hs
  | start => exact hs
  | finish => exact hs
  | free => exact hs
  | @retire _ _ _ w => cases w <;> exact hs
  | op _ _ hp =>
    rcases hp with rfl | rfl | rfl | ⟨_, _, _, _, rfl, rfl⟩
    · exact SitesK.mono hs (List.nil_sublist _)
    · exact SitesK.mono hs (List.sublist_append_left _ _)
    · exact SitesK.mono hs (List.sublist_append_right _ _)
    · exact hs
  | call _ hg => show SitesK _ _; rw [formed_sites (Func.code_formed hg _ _ _)]; exact hs
  | launch => exact SitesK.mono hs (List.nil_sublist _)
  | ended => exact hs
  | deliver => exact hs
  | back => exact hs
  | epilogue | status | quit => exact hs
  | complete => exact hs

theorem sites_start {q : Ctl Θ X} (h : q.live = []) : SitesC q.kont q.cur := by
  have hk : ∀ {k : List (Kont Θ X)} {S : List Nat}, liveK k = [] → SitesK S k := by
    intro k
    induction k with
    | nil => intros; trivial
    | cons κ k ih =>
      intro S h
      cases κ with
      | scope | closing => cases h
      | _ => exact ih h
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 h
  cases cur with
  | run | leave => exact hk h₂
  | opening | close => cases h₁

/-- **Position determinacy** (B2.7.3, B2-H13), on every prefix of every execution of a formed plan: in one
activation each registration site is reached at most once. The occurrences of an activation are thus
distinguished by their sites, those of different activations by their identities, whatever their bodies. -/
theorem sites_once {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (i : Nat) : (sitesOf (enrolled i (trail c h))).Nodup := by
  obtain ⟨q', hm, -⟩ := run_moves hE hr hσ hq h0.user.begun
  suffices ∀ {q' es}, Moves Θ X q es q' → SitesC q'.kont q'.cur ∧ ∀ i, (sitesOf (enrolled i es)).Nodup from
    (this hm).2 i
  intro q' es hm
  induction hm with
  | refl => exact ⟨sites_start h0.live, fun i => .nil⟩
  | @step q₁ q₂ es e hm hmv ih =>
    refine ⟨move_sites hmv (moves_formed hm h0.formed) ih.1, fun i => ?_⟩
    have keep : ∀ e : Ev Θ X, e.enrolled? = none ∨ e.id ≠ i → enrolled i (es ++ [e]) = enrolled i es := by
      intro e he
      unfold enrolled
      rw [eventsOf_append, List.filterMap_append]
      by_cases hi : e.id = i
      · simp [eventsOf, hi, he.resolve_right (fun h => h hi)]
      · simp [eventsOf, hi]
    cases e with
    | none => simpa using ih.2 i
    | some e =>
      show (sitesOf (enrolled i (es ++ [e]))).Nodup
      by_cases he : e.enrolled? = none ∨ e.id ≠ i
      · rw [keep e he]; exact ih.2 i
      · cases hmv with
        | @register ph env pay a p vs A k k' n hu hv hA hk =>
          have hid : A.id = i := Classical.byContradiction fun h => he (.inr h)
          subst hid
          obtain ⟨R, B, L, hB, -, -, hl, -⟩ := onLexical_live hk
          rw [hA] at hB; cases hB
          have hL := moves_ledger hm h0.live
          have hlive := hL.live (A, .body) (by simp [Ctl.live, Cur.live, hl])
          have hacts : A.acts = (enrolled A.id es).reverse := hlive.actions.1
          have hnd := SitesK.lexical (k := k) ih.1 hA
          rw [hacts] at hnd
          have hval : enrolled A.id (es ++ [.enroll A.id ⟨a, vs, p⟩]) =
              enrolled A.id es ++ [⟨a, vs, p⟩] := by
            unfold enrolled
            rw [eventsOf_append, List.filterMap_append]
            simp [eventsOf, Ev.id, Ev.enrolled?]
          rw [hval]
          have hp : (sitesOf (enrolled A.id es ++ [⟨a, vs, p⟩])).Perm
              ([a.site] ++ sitesOf (enrolled A.id es).reverse) := by
            simp only [sitesOf, List.map_append, List.map_reverse]
            exact List.perm_append_comm.trans ((List.reverse_perm _).symm.append_left _)
          exact hp.nodup_iff.2 hnd
        | _ => exact absurd (.inl rfl) he

end Ern.ControlFlow
