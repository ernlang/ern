import Ern.ControlFlow.Landing
import Ern.Corpus.ControlFlowPremises
import Ern.Corpus.ControlFlowUnordered

/-!
# Control flow corpus: a first landing beside another task (test module)

B8.1; B2.8.3; B5.6.1; B7.18. In an accepted program, the entry leaves a scope whose deferred action awaits a task. The task runs meanwhile: it is the one that makes the action possible.

* `scope_landed`: the premises of `Accepted.landed` hold on this execution, and give the six conclusions of the first landing, with the local obligations of all the contexts.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Landed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Premises

abbrev P := Cancelled.program 5

/-- The steps: the entry up to its deferred action, the task 2, the entry, the task 1, the entry. -/
def steps : List (Nat × Nat) := phrases [(0, 81, 0), (2, 16, 0), (0, 11, 0), (1, 9, 0), (0, 7, 0)]

/-- The configuration after the steps `l` from `σ`. -/
abbrev on (l : List (Nat × Nat)) (σ : Config (Ctl (Θo Cancelled.Φ) Empty)) : Config (Ctl (Θo Cancelled.Φ) Empty) := after P σ (tread P l σ)

/-- The start of the entry, the departure from the scope, and a point beyond its target. -/
abbrev started := on (steps.take 1) P.init
abbrev departed := on ((steps.drop 1).take 77) started
abbrev beyond := on ((steps.drop 78).take 25) departed

/-- What is read of the control of the entry: the scope that it ends by its normal end, and what remains to do after it. -/
def ending (σ : Config (Ctl (Θo Cancelled.Φ) Empty)) : Option (Nat × Nat) := (σ.Q 0).bind fun q => match q.cur with
  | .close none A _ => some (A.id, q.kont.length)
  | _ => none

theorem ran {l : List (Nat × Nat)} {σ : Config (Ctl (Θo Cancelled.Φ) Empty)} (h : (roam P .typed l σ []).isSome = true) : Run (Step P (Ext.empty _) .typed) (.running σ) (trace P σ (tread P l σ)) (.running (on l σ)) := by
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  exact runs_run (roam_spec h₁).1

theorem run_head {κ α : Type} {St : Config κ → α → RunState κ → Prop} {σ : Config κ} {h : List (Config κ × α)} {s : RunState κ} (hr : Run St (.running σ) h s) : (h = [] ∧ s = .running σ) ∨ ∃ a t, h = (σ, a) :: t := by
  cases hr with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons => exact .inr ⟨_, _, rfl⟩

/-- **A first landing in an accepted program with three contexts** (B8.1): the scope of the entry, which awaits a task in its deferred action, while this task acts. -/
theorem scope_landed : ∃ (h₀ h : Trail (Θo Cancelled.Φ)) (σ₁ : Config (Ctl (Θo Cancelled.Φ) Empty)) (q q₁ : Ctl (Θo Cancelled.Φ) Empty) (K : List (Kont (Θo Cancelled.Φ) Empty)),
    ClosedAt P (Ext.empty _) .typed 0 q q₁ none [0] K h₀ h σ₁ ∧ (∃ p ∈ h, p.2.ctx = 2) ∧ ∀ c, ¬ Pending P (Ext.empty _) σ₁ c .reject := by
  have r₁ : Run (Step P (Ext.empty _) .typed) (.running P.init) _ (.running started) := ran (by decide +kernel)
  have r₂ : Run (Step P (Ext.empty _) .typed) (.running started) _ (.running departed) := ran (by decide +kernel)
  have r₃ : Run (Step P (Ext.empty _) .typed) (.running departed) _ (.running beyond) := ran (by decide +kernel)
  have hA := (cancelled_fits (n := 5) (.inl rfl)).accepted
  -- the start of the code of the entry
  obtain ⟨q₀, hq₀, h0⟩ : ∃ q₀, started.Q 0 = some q₀ ∧ q₀.Starts := ⟨_, rfl, starts trivial rfl rfl (by decide +kernel)⟩
  -- the departure
  obtain ⟨q, hq, A, t, hc, hid, hlen⟩ : ∃ q, departed.Q 0 = some q ∧ ∃ A t, q.cur = .close none A t ∧ A.id = 0 ∧ q.kont.length = 2 := by
    have h : ending departed = some (0, 2) := by decide +kernel
    unfold ending at h
    cases hq : departed.Q 0 with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i A t e; exact ⟨q, rfl, A, t, e, (Prod.mk.inj (Option.some.inj h)).1, (Prod.mk.inj (Option.some.inj h)).2⟩
      · cases h
  have hd : Leaving q none [0] q.kont := by rw [← hid]; exact .fin hc
  have hlive : ControlLive started := by
    obtain ⟨hP, hi⟩ := run_proceeds hA.contract r₁
    have := hP.live
    rw [hi] at this; exact controlLive_run (Ext.empty_lawful .typed) this r₁
  have hlast : ∃ q', ctlAt 0 (.running beyond) = some q' ∧ q'.kont.length < q.kont.length := by
    have h : (beyond.Q 0).map (·.kont.length) = some 1 := by decide +kernel
    obtain ⟨q', h₁, h₂⟩ := Option.map_eq_some_iff.1 h
    exact ⟨q', h₁, by rw [h₂, hlen]; decide⟩
  obtain ⟨h₁, h₂, σ₁, q₁, hh, hl, hr⟩ := landing_before (Ext.empty_lawful .typed) r₂ hlive hq₀ h0 hq hd r₃ hlast
  obtain ⟨g₁, -, g₃⟩ := hA.landed r₁ r₂ hq₀ h0 hq hd hl
  refine ⟨_, h₁, σ₁, q, q₁, _, g₁, ?_, g₃⟩
  -- the task has acted before the landing: the entry could not land without its end
  have hseen : ((trace P departed (tread P ((steps.drop 78).take 25) departed))[3]?).map (·.2.ctx) = some 2 := by decide +kernel
  have hwait : ∀ k < 4, ((trace P departed (tread P ((steps.drop 78).take 25) departed))[k]?).map (fun p => (p.1.Q 0).map fun q => (match q.cur with | .run .skip => true | _ => false, q.kont.length)) ≠ some (some (true, 2)) := by decide +kernel
  by_cases hlong : 3 < h₁.length
  · obtain ⟨p, hp, hc⟩ := Option.map_eq_some_iff.1 hseen
    rw [hh, List.getElem?_append_left hlong] at hp
    exact ⟨p, List.mem_of_getElem? hp, hc⟩
  · exfalso
    obtain ⟨hcur, hkont⟩ := hl.resumed
    rcases run_head hr with ⟨-, e⟩ | ⟨a, t', rfl⟩
    · obtain ⟨q', h₃, h₄⟩ := hlast
      rw [e] at h₃
      cases hl.control.symm.trans h₃
      rw [hkont] at h₄; exact Nat.lt_irrefl _ h₄
    · refine hwait h₁.length (by omega) ?_
      rw [hh, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.map_some, hl.control, hcur, hkont, hlen]

end Ern.Corpus.ControlFlow.Landed
