import Ern.ControlFlow.Derive
import Ern.Corpus.ControlFlowAuthority

/-!
# Control flow corpus: the second judgment on scopes, actions and ends of rights (test module)

Witnesses for `Derives` (`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.7, B2.8.1, B3.6):

* `end_needed`: from one concrete start, a plan without a necessary end of rights has no derivation with discharged
  obligations, in any fact domain that represents this start; with the end, the plan runs to the end of the
  program;
* `underivable`: the general form of this refusal, for a plan that reaches an illegal head.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-- A scope that writes the place 1 and derives an authority `m` on it; the ends `ends` are those of its normal
closing. The place 1 is written again after the scope. -/
def lent (ends : List ((Option Way × Pos) × EndOp)) : Plan Θ₂ WX :=
  .seq (put 1 5) <| .seq (.scope { id := 0, names := [20], ends := ends } (obs 1 20 .modify)) (put 1 6)

/-- A plan whose head, after a prefix from a start of `frame`, is an illegal request has no derivation with discharged
obligations from this start, in any fact domain that represents it and on both machines. -/
theorem underivable {k : Nat} (hk : k ∈ [2, 3, 4, 5, 6]) {p : Plan Θ₂ WX} {os : List Obs} {d : Demand Θ₂}
    (hm : Meets k p os d) (hr : Pending (frame k p) wExt (halt k p os) 0 .reject) (hd : d ≠ .bootExit)
    (hown : ∀ x ∈ hist k p (path k p 200 os), x.2.ctx = 0) (hu : ∀ q ∈ (halt k p os).Q 0, q.phase.User) (m : Mach)
    (D : Dom Θ₂ WX) (A : D.Fact) (Out : Outs D) (O : List D.Ob)
    (hp : D.γ A 0 [] ⟨(frame k p).entryEnv, none, (start k p).st⟩) :
    ¬ (Derives D wExt m 0 A (.run p) Out O ∧ Settled D O) := by
  obtain ⟨q, hq, hh⟩ := Option.bind_eq_some_iff.1 hm.2.2
  refine not_derives (P := frame k p) (σ₀ := start k p) (σ := halt k p os)
    (fun _ => .inr rfl) (wExt_lawful _) (start_inv k hk _ m).1 (frame_start _ m k hk).2 trivial rfl rfl hp
    (runs_run (hm.2.1 m)) hown hq (hu q hq) (fun h => ?_) (fun h => ?_) (.inl hr)
  rotate_left
  · obtain ⟨q₀, h₁, h₂⟩ := run_body (wExt_lawful m) (runs_run (hm.2.1 m)) hown rfl rfl (start_inv k hk _ m).1 hq (finish_end h).1
    cases Option.some.inj ((frame_start _ m k hk).2.symm.trans h₁); cases h₂
  obtain ⟨ph, env, pay, cur, κ, nx⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
  cases hh; exact hd rfl

/-- B3.3.2, S1 §67: the authority derived in the scope is still active at the second write, which is illegal through
the root. No fact domain, interpretation nor derivation accepts the plan without its O3. -/
theorem end_needed :
    (Meets 3 (lent []) [.none, .none] (.write 1 1 [6]) ∧
      Pending (frame 3 (lent [])) wExt (halt 3 (lent []) [.none, .none]) 0 .reject ∧
      ∀ (m : Mach) (D : Dom Θ₂ WX) (A : D.Fact) (Out : Outs D) (O : List D.Ob),
        D.γ A 0 [] ⟨(frame 3 (lent [])).entryEnv, none, (start 3 (lent [])).st⟩ →
          ¬ (Derives D wExt m 0 A (.run (lent [])) Out O ∧ Settled D O)) ∧
    Ends 3 (lent [((none, .last), .release (.var 20))]) [.none, .none, .none, .none, .none]
      [write 1 [5], derive 1, release 3, write 1 [6]] := by
  have hm : Meets 3 (lent []) [.none, .none] (.write 1 1 [6]) := by
    refine ⟨by decide, fun m => ?_, rfl⟩
    cases m <;> decide +kernel
  have hr : Pending (frame 3 (lent [])) wExt (halt 3 (lent []) [.none, .none]) 0 .reject :=
    reject_of hm.2.2 (show ¬ Write3Pre ((halt 3 (lent []) [.none, .none]).st.S.view 0) 1
      (region (halt 3 (lent []) [.none, .none]).st.S 1) by decide +kernel)
  exact ⟨⟨hm, hr, underivable (by decide) hm hr (by simp) (by decide +kernel) (by decide +kernel)⟩, by decide +kernel⟩

end Ern.Corpus.ControlFlow
