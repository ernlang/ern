import Ern.ControlFlow.Sequential
import Ern.ControlFlow.Judgment

/-!
# The controls and the requests of one context (B1.6; B7.3; B7.11; B7.19–21)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.6, B7.3, B7.11 and B7.19–21. What the text of a program gives when it has no launch, nor operation of a mutex: each premise on one context, at each point of each execution.

* `barred_controls`: each control of an execution keeps the property of the text;
* `barred_requests`: only the initial context has a control; it is at no launch and in no body of a created context; its request neither creates nor ends a context, and it is no operation of a mutex.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {mx la : Bool}

/-- Each control of an execution keeps the property of the text (B1.1.3; B7.3; B7.19–21). -/
theorem barred_controls (hP : P.Bars mx la) {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') :
    (∀ σ, s = .running σ → ∀ c q, σ.Q c = some q → q.Bars mx la) → ∀ σ, s' = .running σ → ∀ c q, σ.Q c = some q → q.Bars mx la := by
  induction hr with
  | nil => exact id
  | @cons σ a s₁ s₂ h hst hr ih =>
    refine fun h₀ => ih fun σ' e => ?_
    subst e; exact step_bars hP hst (h₀ σ rfl)

/-- Without launch, no control is in the body of a created context (B1.6; B7.5). -/
theorem unlaunched_body {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') : Unlaunched h →
    (∀ σ, s = .running σ → ControlLive σ ∧ ∀ d q, σ.Q d = some q → d = 0 ∧ q.phase ≠ .body) → ∀ σ, s' = .running σ → ∀ d q, σ.Q d = some q → d = 0 ∧ q.phase ≠ .body := by
  induction hr with
  | nil => exact fun _ h σ e => (h σ e).2
  | @cons σ a s₁ s₂ h hst hr ih =>
    intro hn h₀
    obtain ⟨hl, h₀⟩ := h₀ σ rfl
    refine ih (fun x hx => hn x (.tail _ hx)) fun σ' e => ?_
    subst e
    refine ⟨controlLive_step (Ext.empty_lawful m) hl hst, fun d q hq => ?_⟩
    by_cases hd : d = a.ctx
    · subst hd
      obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
        cases hst with
        | tau h | op h | failed h | complete h => exact ⟨_, h⟩
      exact ⟨(h₀ _ _ hq₀).1, fun hb => by obtain ⟨q₁, hq₁, hb₁⟩ := step_body (Ext.empty_lawful m) hl hst hq hb; exact (h₀ _ _ hq₁).2 hb₁⟩
    · rw [others_same hst (hn _ (.head _)) d hd] at hq
      exact h₀ d q hq

/-- **The controls and the requests of a program without launch nor operation of a mutex** (B1.6; B7.3; B7.11; B7.19–21), in each configuration of each execution: the only control is that of the initial context. It is at no launch, and in no body of a created context; and its request neither creates nor ends a context, and is no operation of a mutex.
These are the premises on one context, read on the text. -/
theorem barred_requests (hP : P.Bars true true) (hI : InitContract P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) :
    c = 0 ∧ (∀ cl x, q.cur ≠ .run (.launch cl x)) ∧ q.phase ≠ .body ∧ ∀ r, request P q = some (.core r) → r.Stays ∧ (∀ ps s vs, r ≠ .launch ps s vs) ∧ r ≠ .finish ∧ ∀ o, r ≠ .mutex o := by
  have hu := hP.unlaunched hr
  have h₀ : c = 0 := Classical.byContradiction fun hc => by rw [run_alone hr hu σ (.inl rfl) c hc] at hq; cases hq
  have hb := barred_controls hP hr (fun _ e => by cases e; exact init_bars) σ rfl c q hq
  have hn : ∀ cl x, q.cur ≠ .run (.launch cl x) := fun cl x e => by
    have := hb.1; rw [e] at this; exact absurd this (by simp [Cur.Bars, Plan.Bars])
  have hp : q.phase ≠ .body := fun e => by
    refine (unlaunched_body hr hu (fun σ₀ e₀ => ?_) σ rfl c q hq).2 e
    cases e₀
    refine ⟨(init_contentInv hI).2, fun d q₀ hq₀ => ?_⟩
    simp only [Program.init] at hq₀
    split at hq₀ <;> cases hq₀
    exact ⟨by assumption, nofun⟩
  have key : ∀ r, request P q = some (.core r) → r.Stays := fun r hreq => by
    by_cases hus : q.phase.User
    · rcases request_user hus hreq with ⟨_, _, _, _, -, hr⟩ | ⟨-, -, -, h⟩ | ⟨_, _, _, _, -, -, hr, h⟩ | ⟨_, _, e, _, _, -, hr, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨I, k, -, -, h⟩ | ⟨cl, x, _, hc, -⟩ | ⟨hb, -⟩
      · exact head_stays hr
      · cases h; exact epilogue_stays P
      · cases h; exact unit_stays hr
      · cases h; cases e <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hr <;> trivial
      · cases h; trivial
      · cases h; trivial
      · cases h; rcases back_cases q I k with ⟨_, -, -, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> trivial
      · exact absurd hc (hn cl x)
      · exact absurd hb hp
    · rcases request_position hreq with ⟨_, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩
      · cases h; trivial
      · cases h; trivial
      · cases h; exact epilogue_stays P
      · cases h; trivial
      · exact absurd h hus
  refine ⟨h₀, hn, hp, fun r hreq => ⟨key r hreq, fun ps s vs e => ?_, fun e => ?_, fun o e => ?_⟩⟩
  · subst e; exact key _ hreq
  · subst e; exact key _ hreq
  · subst e
    obtain ⟨o', x, p, r', hc⟩ := mutex_head hreq
    have := hb.1; rw [hc] at this; exact absurd this (by simp [Cur.Bars, Plan.Bars, Head.isMutex])

end

end Ern.ControlFlow
