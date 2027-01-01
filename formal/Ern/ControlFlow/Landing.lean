import Ern.ControlFlow.Closed
import Ern.ControlFlow.Local

/-!
# The first landing in an accepted program with several contexts (B8.1; B2.8.3; B5.6.3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.1. The six conclusions of the first landing are separate fields of `ClosedAt`: the ends of the storage; the absence of an invalid survivor; the obligations of the ends that have been made; the actions, with their selection; the names; and the continuation with its payload. `closed_at_landing` gives them for any context, from the start of its own code, whatever the other contexts do in the meantime: no premise of it isolates the context, nor supposes the legality of a request, a success, or a coherent end.

* `landing_before`: a run that goes beyond the target of a closing has landed on it first;
* `Accepted.landed`: in an accepted program, for a context that the entry or a launch has started: the six conclusions, together with the local obligations of all the contexts at the landing, and no pending rejection there.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **A run that goes beyond the target of a normal end has a first landing on it** (B2.8.1), whatever the other contexts do: beyond, less remains to do than at the target. -/
theorem landing_before {X : Type} {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat} {h₀ h : List (Config (Ctl Θ X) × Act Θ X)} {σ₀ σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)} {q₀ q : Ctl Θ X} {D : List Nat} {K : List (Kont Θ X)}
    (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀) (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q) (hd : Leaving q none D K) (hr : Run (Step P E m) (.running σ) h s) (hs : ∃ q', ctlAt c s = some q' ∧ q'.kont.length < K.length) :
    ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Landing P E m c σ none K h₁ σ₁ q₁ ∧ Run (Step P E m) (.running σ₁) h₂ s := by
  obtain ⟨hp, hlive⟩ := hd.onPath
  have hsub : D.Sublist (q.live.map (·.1.id)) := by rw [hlive]; exact List.sublist_append_left _ _
  rcases (path_of hE hr₀ hσ hq₀ h0 hq hr hp hsub).2 with ⟨q', D', hc, hp', -, -⟩ | ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, hq₁, hland, hpath, -, -⟩
  · obtain ⟨q₂, hq₂, hlt⟩ := hs
    rw [hc q₂ hq₂] at hlt
    exfalso
    cases hp' <;> simp only [List.length_append, List.length_cons] at hlt <;> omega
  · refine ⟨h₁, h₂, σ₁, q₁, rfl, ⟨hr₁, hq₁, ?_, fun p hp q' hq' => ?_⟩, hr₂⟩
    · obtain ⟨ph, env, n, rfl⟩ := hland; exact ⟨rfl, rfl⟩
    · obtain ⟨q₂, D', h₃, h₄⟩ := hpath p hp
      cases hq'.symm.trans h₃
      exact h₄.not_resumed

/-- **The six conclusions of the first landing, in an accepted program** (B8.1; B2.8.3), for each of its contexts, whatever the interleaving. -/
theorem Accepted.landed {Γ : Judging Θ} {P : Program Θ Empty} (hA : Accepted Γ P) {hp h₀ h : Trail Θ} {σ₀ σ σ₁ : Config (Ctl Θ Empty)} {c : Nat} {q₀ q q₁ : Ctl Θ Empty} {w : Option Way} {D : List Nat} {K : List (Kont Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) .typed) (.running P.init) hp (.running σ₀)) (hr₀ : Run (Step P (Ext.empty Θ) .typed) (.running σ₀) h₀ (.running σ)) (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q) (hd : Leaving q w D K) (hl : Landing P (Ext.empty Θ) .typed c σ w K h σ₁ q₁) :
    ClosedAt P (Ext.empty Θ) .typed c q q₁ w D K h₀ h σ₁ ∧ LocalObligations Γ P (hp ++ (h₀ ++ h)) σ₁ ∧ ∀ c', ¬ Pending P (Ext.empty Θ) σ₁ c' .reject := by
  obtain ⟨hP, hi⟩ := run_proceeds hA.contract hr
  have hU := run_unfolding hA.contract hr
  have hk : KInvCA σ₀.st.S := by
    have := hU.kernels hp.length
    unfold cfgOf at this
    rw [List.getElem?_eq_none (Nat.le_refl _)] at this
    exact this
  have hlive : ControlLive σ₀ := by
    refine controlLive_run (Ext.empty_lawful .typed) ?_ hr
    have := hP.live
    rw [hi] at this; exact this
  exact ⟨closed_at_landing (Ext.empty_lawful .typed) hP.disjoint hr₀ hlive hk hq₀ h0 hq hd hl, hA.obliged (hr.append (hr₀.append hl.run))⟩

end Ern.ControlFlow
