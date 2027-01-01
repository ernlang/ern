import Ern.ControlFlow.Local

/-!
# The plans that the acceptance judges (B1.7; B4.4.1–2; B5.4.1; B7.3; B8.4, point 1, `ElabOK`)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.4, point 1: the designation of the plan and its correctness, for each plan that an acceptance judges: the entry, each function that has a public contract, and each function that a creation can start. The earlier results are on one part each; they are related here in one statement.

* `Follower.confined`: in its base activation, a control that the judgment follows has no transfer without a target;
* `Accepted.headed`: at each configuration of `D(P)`, each user control has one next head: a local step, a request, or a `trap`;
* `Elaborated`, `Accepted.elaborated`: the sites, with the modes and the order of their operands, the signatures, the formation of each function with the scope of its targets, the identities that the controls name, and this head.

It says nothing of the elaboration of a source: the plans are given.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {P : Program Θ Empty} {m : Mach} {T : Table Θ Empty} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)} {os : List (OpenCall Θ)}

/-- **A transfer that reaches the end of the base activation is one of the outcomes of its derivation** (B2.6.1; B1.7): where the judgment has closed these outcomes, there is none. -/
theorem Follower.confined (hf : Follower T m c D₀ Out₀ rs σ os) (hclosed : ∀ w, Out₀ (some w) = none) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) {w : Way} (hc : q.cur = .leave w) : q.kont ≠ [] := fun hk => by
  rcases hf.holding.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
  · cases hg with
    | entry _ hg =>
      unfold HoldsAt at hg; rw [hc, hk] at hg
      obtain ⟨O₁, A, B, -, -, -, hB, hle⟩ := hg
      obtain ⟨C', hC', -⟩ := hle (some w) B hB
      rw [hclosed w] at hC'; cases hC'
    | body _ _ h => rw [hk] at h; cases h
    | sent _ _ _ h => rw [hk] at h; cases h
  all_goals rw [h] at hu; exact hu.elim

/-- The control of such a context has a next head. -/
theorem Follower.headed (hf : Follower T m c D₀ Out₀ rs σ os) (hv : TableOK T m P) (hclosed : ∀ w, Out₀ (some w) = none) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) (ht : tauStep q = none) : (∃ r, request P q = some r) ∨ q.cur = .run .trap := by
  rcases (holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu).local_ ht with h | h | ⟨hk, h | ⟨w, h⟩⟩
  · exact .inl h
  · exact .inr h
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hk h; subst hk; subst h
    cases ph <;> first | exact hu.elim | exact .inl ⟨_, rfl⟩
  · exact absurd hk (hf.confined hclosed hq hu h)

end

section
variable {Γ : Judging Θ} {P : Program Θ Empty}

/-- **Each user control of an accepted program has one next head** (B1.1.7; B1.7; B2.6.1; B8.4, point 1), in each configuration of each execution: one local step, and then no request; or one request; or a `trap`. No transfer is without a target, no operand is without the value that its head expects, and no call is without a function. -/
theorem Accepted.headed (hA : Accepted Γ P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) :
    (∃ q', tauStep q = some q' ∧ request P q = none) ∨ (tauStep q = none ∧ ((∃ d, request P q = some (.core d)) ∨ q.cur = .run .trap)) := by
  cases ht : tauStep q with
  | some q' => exact .inl ⟨q', rfl, request_of_tau ht⟩
  | none =>
    refine .inr ⟨rfl, ?_⟩
    suffices hs : (∃ r, request P q = some r) ∨ q.cur = .run .trap from hs.imp_left fun ⟨r, hr⟩ => by
      cases r with
      | core d => exact ⟨d, hr⟩
      | ext x => exact x.elim
    obtain ⟨ρ, hρ⟩ := enrolls hr
    obtain ⟨B, A, C, Out, O, hE, ⟨k, st, hp⟩ | hi⟩ := concurrent_state hA.safe hr hρ
    · rw [hp.control] at hq
      by_cases hc : c = 0
      · subst hc; cases hq; exact hu.elim
      · simp [lone, hc] at hq
    · have hv : TableOK (Γ.domain ρ).table .typed P := ⟨(hA.safe.accepted ρ).verified, (hA.safe.accepted ρ).undertaken⟩
      by_cases hc : c = 0
      · subst hc
        obtain ⟨rs₁, rs₂, os, -, -, he⟩ := hi.entry
        exact he.follower.headed hv hE.closed hq hu ht
      · obtain ⟨u, K, rs₁, r₀, rs₂, -, hb, ⟨F, Dₑ, A', Out', O', os, -, hU, hf, hp⟩, hbody⟩ := hi.tasks c hc (by rw [hq]; nofun)
        exact hf.headed hv hU.closed hq hu ht

/-- **`ElabOK`** (B1.7; B4.4.1–2; B5.4.1; B7.3; B8.4, point 1), for each plan that the acceptance judges.

* `sited`: each call, each creation and each literal of these plans comes from a formed site: the mode of each operand is the one that the public signature gives, and the stages are in the order of the operands (`Site.plan_stages`);
* `pacts`, `tasks`: each function with a public contract is one of the program, with its signature, and is formed: each transfer has its target in the same invocation, and each registration its carrier (B2.6.1; B2.7.1–3); its calls follow the public signatures;
* `headed`: the plan designates one next head at each configuration;
* `named`: the operands designate existing identities. -/
structure Elaborated (Γ : Judging Θ) (P : Program Θ Empty) : Prop where
  sited : P.Sited
  pacts : ∀ ρ f K, (Γ.domain ρ).pacts f = some K → ∃ F, P.resolve f = some F ∧ F.sig = K.sig ∧ F.Formed ∧ Sited (Γ.domain ρ).table.sigs F.body
  tasks : ∀ f K, Γ.terms.tasks f = some K → ∃ F, P.resolve f = some F ∧ F.sig = K.pact.sig ∧ F.Formed ∧ ∀ ρ, Sited (Γ.domain ρ).table.sigs F.body
  headed : ∀ h σ, Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ) → ∀ c q, σ.Q c = some q → q.phase.User →
    (∃ q', tauStep q = some q' ∧ request P q = none) ∨ (tauStep q = none ∧ ((∃ d, request P q = some (.core d)) ∨ q.cur = .run .trap))
  named : ∀ h σ, Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ) → ∀ c q, σ.Q c = some q → q.phase.Begun → NamesExisting σ

theorem Accepted.elaborated (hA : Accepted Γ P) : Elaborated Γ P where
  sited := (hA.safe.accepted fun _ => none).sited
  pacts ρ f K hK := let ⟨F, hF, hV⟩ := (hA.safe.accepted ρ).verified f K hK; ⟨F, hF, hV.sig, hV.formed, hV.sited⟩
  tasks f K hK := by
    have at_ : ∀ ρ, (Γ.domain ρ).tasks f = some K := fun ρ => by rw [(hA.safe.judged ρ).1]; exact hK
    obtain ⟨F, hF, hV⟩ := (hA.safe.accepted fun _ => none).undertaken f K (at_ _)
    refine ⟨F, hF, hV.sig, hV.formed, fun ρ => ?_⟩
    obtain ⟨F', hF', hV'⟩ := (hA.safe.accepted ρ).undertaken f K (at_ ρ)
    cases hF.symm.trans hF'; exact hV'.sited
  headed _ _ hr _ _ hq hu := hA.headed hr hq hu
  named _ _ hr _ _ hq hb := names_run_at hA.grounded hr hq hb

end

end Ern.ControlFlow
