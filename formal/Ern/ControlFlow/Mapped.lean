import Ern.ControlFlow.Assured

/-!
# `GraphCover`: the events and their producers, without any value (B7.23–25; B8.3; B8.4, point 3; P37)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.23–25, B8.3 and B8.4.

* `covered`: **`Aim.Covers`**, for each recorded pre-execution of the raw machine: each event has its producer and its position; each position of a producer has its event, and none has more; the contents of the start have theirs; the main event of an operation that changes a capability of its own context comes after the accesses of this operation, and before each role of the lifecycle that it makes; and each loss of a capability has its own event, at its place.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {ρ : Realization Θ}

/-- **`Aim.Covers`** (B8.3; B8.4, point 3; P37), under the acceptance, of which the contract of the entry alone is used. -/
theorem covered (hA : Accepted Γ P) : Aim.Covers P ρ := fun t cfg acts more ht h => by
  have hP := hA.contract
  have hU := h.unfolding hP ht
  refine ⟨fun e => h.producer hP ht e, fun k σ c d o lbls new hk => ?_, fun i x hx j => ⟨fun hj => ⟨produced hx j hj, rfl, rfl⟩, ?_⟩, fun i c d o st st' l hx hne => ?_, fun l v hv => ?_, fun i c d o st st' a l hx hlow => ?_⟩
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
    · obtain ⟨-, ⟨c', d', v, h', -⟩ | ⟨c', d', o', s', w', hop, -, hm⟩ | ⟨n, rfl⟩ | ⟨_, _, _, h', -⟩⟩ := trait_cases hU ht'
      · exact absurd (hx.symm.trans h') nofun
      · rcases hop with ⟨h', rfl⟩ | ⟨n, h', -⟩
        · cases hx.symm.trans h'; rw [hb₂]; exact access_first hsp hm hl
        · exact absurd (hx.symm.trans h') nofun
      · exact absurd rfl hl
      · exact absurd (hx.symm.trans h') nofun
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
  · -- the start
    have hlf := (hP.observed l).1 (by rw [hv]; nofun)
    have hl : l < P.statics.length := by have := hlf.2.1.lt; simpa [Program.initShared, SC.ofS3, SC.flat, S3.init, shapeP] using this
    have hmem : (l, v) ∈ P.founds := Program.mem_founds.2 ⟨hl, hv⟩
    have hop : P.opening = some (.initial P.founds P.initShared) := Program.opening_some.2 ⟨by (intro e; rw [e] at hmem; cases hmem), rfl⟩
    have h₀ : (cfg 0).st = P.initShared := congrArg (·.st) (h.proceeds hP ht).2
    have hx : annals cfg acts more 0 = some (.initial P.founds (cfg 0).st) := by show (more 0).or _ = _; rw [h.opens _ hop, h₀]; rfl
    refine ⟨P.founds, hx, hmem, fun hM => ?_, fun ⟨e, he, ht'⟩ => ?_⟩
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (show ((0 : Nat), Trait.write l v) ∈ ρ.events (.initial P.founds (cfg 0).st) from List.mem_map_of_mem (f := fun w : Nat × Nat => ((0 : Nat), Trait.write w.1 w.2)) (List.mem_filter.2 ⟨hmem, decide_eq_true hM⟩))
      exact ⟨produced hx k hk, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) e)⟩
    · obtain ⟨-, -, -, l', v', -, hM, ht''⟩ := hU.opens_at (rf := fun _ _ => False) (mo := fun _ _ => False) (a := e) (by rw [he]; exact hx)
      cases ht'.symm.trans ht''; exact hM
  · -- a loss
    obtain ⟨rfl, rfl, -, w, hs⟩ := hU.done _ _ _ _ _ _ hx
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (loss_shown (ρ := ρ) (hU.kernels i) hs hlow)
    obtain ⟨e, he, hek, hte, hce⟩ := event_at (rf := fun _ _ => False) (mo := fun _ _ => False) hx hk
    -- an event of the step is at its position in the operation, or is the first one of the created context
    have at_ : ∀ {b : (ρ.chronicle (annals cfg acts more)).Ev} {t' : Trait}, b.1 = i → traitAt ρ (annals cfg acts more) b = some t' → (ρ.beat c (cfg i).st (cfg (i + 1)).st d o).all[b.2.1]? = some t' ∨ (∃ n, t' = .role (.start n)) ∧ k < b.2.1 := fun {b t'} hb ht' => by
      obtain ⟨x, hx', hkb, -⟩ := Realization.event b
      rw [hb] at hx'; cases hx.symm.trans hx'
      rw [traitAt_some (e := b) (by rw [hb]; exact hx) hkb] at ht'
      have hg : (ρ.events (.done c d o (cfg i).st (cfg (i + 1)).st))[b.2.1]? = some (ρ.events (.done c d o (cfg i).st (cfg (i + 1)).st))[b.2.1] := List.getElem?_eq_getElem hkb
      generalize (ρ.events (.done c d o (cfg i).st (cfg (i + 1)).st))[b.2.1] = z at hg ht'
      replace hg : ((ρ.beat c (cfg i).st (cfg (i + 1)).st d o).all.map (c, ·) ++ (d.fresh (cfg i).st.S).toList.map fun n => (n, Trait.role (.start n)))[b.2.1]? = some z := hg
      rcases Nat.lt_or_ge b.2.1 (ρ.beat c (cfg i).st (cfg (i + 1)).st d o).all.length with hlt | hge
      · rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt), List.getElem?_map] at hg
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hg
        rw [← ht']; exact .inl hm
      · rw [List.getElem?_append_right (by rw [List.length_map]; exact hge)] at hg
        obtain ⟨n, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hg)
        exact .inr ⟨⟨n, (Option.some.inj ht').symm⟩, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hk).1 hge⟩
    refine ⟨e, he, hte, hce, fun e' he' ht' => ?_, fun b t' hb ht' => ?_⟩
    · rcases at_ he' ht' with h' | ⟨⟨n, h'⟩, -⟩
      · exact ev_ext (he'.trans he.symm) ((loss_once h' hk).trans hek.symm)
      · cases h'
    · rw [hek]
      rcases at_ hb ht' with h' | ⟨⟨n, rfl⟩, hlt⟩
      · exact loss_position hk h'
      · exact ⟨fun h => absurd rfl h, fun _ => hlt⟩

end Ern.ControlFlow
