import Ern.ControlFlow.Assured

/-!
# `GraphCover`: the events and their producers, without any value (B7.23–25; B8.3; B8.4, point 3; P37)

`specs/ERN_Control_Flow_Specification_v0.md`, B7.23–25, B8.3 and B8.4.

* `covered`: **`Aim.Covers`**, for each recorded pre-execution of the raw machine: each event has its producer and its position; each position of a producer has its event, and none has more; and the main event of an operation that changes a capability of its own context comes after the accesses of this operation, and before each role of the lifecycle that it makes.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {ρ : Realization Θ}

/-- **`Aim.Covers`** (B8.3; B8.4, point 3; P37), under the acceptance, of which the contract of the entry alone is used. -/
theorem covered (hA : Accepted Γ P) : Aim.Covers P ρ := fun t cfg acts more ht h => by
  have hP := hA.contract
  have hU := h.unfolding hP ht
  refine ⟨fun e => h.producer hP ht e, fun k σ c d o lbls new hk => ?_, fun i x hx j => ⟨fun hj => ⟨produced hx j hj, rfl, rfl⟩, ?_⟩, fun i c d o st st' l hx hne => ?_⟩
  · obtain ⟨i, h₁, h₂, -⟩ := h.produces (ρ := ρ) hk; exact ⟨i, h₁, h₂⟩
  · rintro ⟨e, rfl, rfl⟩
    obtain ⟨x', hx', hk, -⟩ := Realization.event e
    cases hx.symm.trans hx'; exact hk
  · obtain ⟨rfl, rfl, -, w, hs⟩ := hU.done _ _ _ _ _ _ hx
    obtain ⟨b, hb₁, hb₂, hbc, -⟩ := access_before_main (s := fun i => (cfg i).st) (rf := fun _ _ => False) (mo := fun _ _ => False) hx
    have hsp : ¬ d.Spreads := fun hd => hne (spreads_still (hU.kernels i) (hU.kernels (i + 1)) hs hd c l).symm
    refine ⟨b, hb₁, hb₂, hbc, fun a t' ha ht' => ?_⟩
    subst ha
    refine ⟨fun hl => ?_, fun hr => ?_⟩
    · obtain ⟨-, ⟨c', d', v, h', -⟩ | ⟨c', d', o', s', w', hop, -, hm⟩ | ⟨n, rfl⟩⟩ := trait_cases hU ht'
      · exact absurd (hx.symm.trans h') nofun
      · rcases hop with ⟨h', rfl⟩ | ⟨n, h', -⟩
        · cases hx.symm.trans h'; rw [hb₂]; exact access_first hsp hm hl
        · exact absurd (hx.symm.trans h') nofun
      · exact absurd rfl hl
    · -- what comes before the main event has no role
      rw [hb₂]
      refine Nat.le_of_not_lt fun hlt => hr ?_
      obtain ⟨x', hx', hk, -⟩ := Realization.event a
      cases hx.symm.trans hx'
      rw [traitAt_some hx hk] at ht'
      have hev : (ρ.events (.done c d o (cfg a.1).st (cfg (a.1 + 1)).st))[a.2.1]? = some (c, (ρ.beat c (cfg a.1).st (cfg (a.1 + 1)).st d o).before[a.2.1]) := by
        show ((_ ++ _ :: _ : List Trait).map (c, ·) ++ _)[a.2.1]? = _
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]; rfl
      rw [List.getElem?_eq_getElem hk] at hev
      have hev := Option.some.inj hev
      rw [← Option.some.inj ht', hev]
      exact Realization.before_role (List.getElem_mem hlt)

end Ern.ControlFlow
