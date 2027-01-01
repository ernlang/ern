import Ern.ControlFlow.Lifespan
import Ern.ControlFlow.Growth

/-!
# The births and the ends of a step have their events (B8.3; Appendix A, P36, `ValidityCorr`; S2 C27, C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.3 and P36. `trait_validity` gives the producer of each event of validity. Here is the other direction: `validity_shown`, each leaf that a success makes has its event of birth in the step, and each leaf that it ends has its event of end.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {ρ : Realization Θ} {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- **Each leaf that a success makes has an event of birth, and each one that it ends has an event of end** (B8.3; P36, `ValidityCorr`; S2 C27, C51), for each operation and each realization. With `trait_validity` the events of validity are exactly those of the leaves that the step makes or ends. -/
theorem validity_shown (hk : KInvCA st.S) (hs : Succ c d st o w st') {l : Nat} : (l ∈ born st st' → Trait.begins l ∈ (ρ.beat c st st' d o).all) ∧ (l ∈ dying st st' → Trait.ends l ∈ (ρ.beat c st st' d o).all) := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  -- a step that makes no place
  have still : st'.S.P.length = st.S.P.length → l ∉ born st st' := fun e h => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 h
    have := List.mem_range.1 h₁
    have := (of_decide_eq_true h₂).1
    omega
  -- a step that ends nothing
  have kept : ¬ Dies st.S c d l → l ∉ dying st st' := fun hn h => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 h
    obtain ⟨-, h₃, h₄⟩ := of_decide_eq_true h₂
    exact h₄ ((succ_usable hk hs (List.mem_range.1 h₁)).2 ⟨h₃, hn⟩)
  have births : ∀ {tl : List Trait}, l ∈ born st st' → Trait.begins l ∈ opens st st' ++ tl := fun h => List.mem_append_left _ (List.mem_map_of_mem h)
  have deaths : ∀ {tl : List Trait}, l ∈ dying st st' → Trait.ends l ∈ shuts st st' ++ tl := fun h => List.mem_append_left _ (List.mem_map_of_mem h)
  cases d with
  | alloc | enter | bootEnter => exact ⟨fun h => births (tl := [.loss]) h, fun h => absurd h (kept id)⟩
  | launch ps s vs => exact ⟨fun h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))), fun h => absurd h (kept id)⟩
  | endV | free | exit => exact ⟨fun h => absurd h (still (succ_grows hs trivial).2.1), fun h => deaths (tl := [.loss]) h⟩
  | bootExit => exact ⟨fun h => absurd h (still (by rw [hS]; rfl)), fun h => deaths (tl := [.loss]) h⟩
  | finish => exact ⟨fun h => absurd h (still (succ_grows hs trivial).2.1), fun h => deaths (tl := [.loss, .role (.complete c)]) h⟩
  | bootDerive => exact ⟨fun h => absurd h (still (by rw [hS]; rfl)), fun h => absurd h (kept id)⟩
  | _ => exact ⟨fun h => absurd h (still (succ_grows hs trivial).2.1), fun h => absurd h (kept id)⟩

end Ern.ControlFlow
