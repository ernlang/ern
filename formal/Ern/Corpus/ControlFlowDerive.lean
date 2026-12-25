import Ern.ControlFlow.Derive
import Ern.Corpus.ControlFlowAuthority

/-!
# Control flow corpus: the second judgment on scopes, actions and ends of rights (test module)

Witnesses for `Derives` (`specs/ERN_Control_Flow_Specification_v0.md`, B1.7, B2.8.1, B3.6):

* `end_needed`: from one concrete start, a plan without a necessary end of rights has no derivation with discharged
  obligations, in any fact domain that represents this start; with the end, the plan runs to the end of the
  program.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-- A scope that writes the place 1 and derives an authority `m` on it; the ends `ends` are those of its normal
closing. The place 1 is written again after the scope. -/
def lent (ends : List ((Option Way × Pos) × EndOp)) : Plan Θ₂ WX :=
  .seq (put 1 5) <| .seq (.scope { id := 0, names := [20], ends := ends } (obs 1 20 .modify)) (put 1 6)

/-- B3.3.2, S1 §67: the authority derived in the scope is still active at the second write, which is illegal through
the root. No fact domain, interpretation nor derivation accepts the plan without its O3. -/
theorem end_needed :
    (Meets 3 (lent []) [.none, .none] (.write 1 1 [6]) ∧
      Pending (frame 3 (lent [])) wExt (halt 3 (lent []) [.none, .none]) 0 .reject ∧
      ∀ (D : Dom Θ₂ WX) (A : D.Fact) (Out : Outs D) (O : List D.Ob),
        D.γ A 0 [] ⟨(frame 3 (lent [])).entryEnv, none, (start 3 (lent [])).st⟩ →
          ¬ (Derives D wExt .typed 0 A (.run (lent [])) Out O ∧ Settled D O)) ∧
    Ends 3 (lent [((none, .last), .release (.var 20))]) [.none, .none, .none, .none, .none]
      [write 1 [5], derive 1, release 3, write 1 [6]] := by
  have hm : Meets 3 (lent []) [.none, .none] (.write 1 1 [6]) := by
    refine ⟨by decide, fun m => ?_, rfl⟩
    cases m <;> decide +kernel
  have hr : Pending (frame 3 (lent [])) wExt (halt 3 (lent []) [.none, .none]) 0 .reject :=
    reject_of hm.2.2 (show ¬ Write3Pre ((halt 3 (lent []) [.none, .none]).st.S.view 0) 1
      (region (halt 3 (lent []) [.none, .none]).st.S 1) by decide +kernel)
  refine ⟨⟨hm, hr, fun D A Out O hp => ?_⟩, by decide +kernel⟩
  obtain ⟨q, hq, hh⟩ := Option.bind_eq_some_iff.1 hm.2.2
  have hu : q.phase = .entry ∧ q.cur ≠ .run .skip := by
    have : ((halt 3 (lent []) [.none, .none]).Q 0).map (fun q => (q.phase, match q.cur with
        | .run .skip => true | _ => false)) = some (.entry, false) := rfl
    rw [hq] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, fun h => by rw [h] at this; cases this.2⟩
  refine not_derives (P := frame 3 (lent [])) (σ₀ := start 3 (lent [])) (σ := halt 3 (lent []) [.none, .none])
    (wExt_lawful _) (start_inv 3 (by decide) _ .typed).1 (frame_start _ .typed 3 (by decide)).2 trivial rfl rfl hp
    (runs_run (hm.2.1 .typed)) (by decide +kernel) hq (by rw [hu.1]; trivial) (fun h => hu.2 h.2.1) (.inl hr)

end Ern.Corpus.ControlFlow
