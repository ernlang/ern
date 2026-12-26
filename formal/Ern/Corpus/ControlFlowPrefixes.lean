import Ern.ControlFlow.Prefixes
import Ern.Corpus.ControlFlowBranching
import Ern.Corpus.ControlFlowVerdict

/-!
# Control flow corpus: the results on the prefixes, at the points of two accepted programs (test module)

* `entire_transfer`: a prefix of `entire` is at its O4, whose roles are transported;
* `entire_end`: a prefix of `entire` is at the O3 that the designation inserted, which is legal;
* `branching_landing`: the scope of `Ern.Corpus.ControlFlowBranching` is left with a result, whose rights are supported at the landing.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

namespace Entire

/-- The start of the designated plan, and the configuration after `n` transitions of its execution. -/
abbrev entryStart : Config (Ctl Θd Empty) := framedStart (List.replicate 6 (none, 0)) entryEnv 0 inner.prov 1 designated
def reachedAt (n : Nat) : Config (Ctl Θd Empty) := after (prog designated) entryStart ((schedule.drop 3).take n)

theorem reachedAt_run {n : Nat} (hn : n ∈ [66, 81]) : Run (Step (prog designated) (.empty Θd) .typed) (.running entryStart)
    (trace (prog designated) entryStart ((schedule.drop 3).take n)) (.running (reachedAt n)) :=
  runs_run ((by decide +kernel : ∀ n ∈ [66, 81], Runs (prog designated) .typed entryStart ((schedule.drop 3).take n)) n hn)

/-- The premises of the results on the prefixes, from the verdict. -/
theorem entire_premises : Static (decls entire) (rules.on (decls entire) designated) designated ∧
    Backs (decls entire) (rules.on (decls entire) designated) designated (prog designated) inner 1 entryStart ∧
    Entered (decls entire) (rules.on (decls entire) designated) designated inner 1 entryStart ⟨.entry, entryEnv, none, .run designated, [], 0⟩ :=
  entire_contracted.premises entire_judged.1 entire_designated (by decide +kernel) entire_tidy.1 (Nat.le_of_eq entire_tidy.2)

set_option maxRecDepth 50000 in
/-- The O4 from the place 2 to the place 3: the results of `prefix_transfer` hold on this prefix. -/
theorem entire_transfer : ∃ q ρ p p', (reachedAt 66).Q 0 = some q ∧ request (prog designated) q = some (.core (.transfer 2 2 3 3)) ∧
    Legal 0 (.transfer 2 2 3 3 : Demand Θd) (reachedAt 66).st ∧ ρ.plc (decls entire) designated.skel p = some 2 ∧ ρ.plc (decls entire) designated.skel p' = some 3 ∧
    ∀ ob w st', Succ 0 (.transfer 2 2 3 3 : Demand Θd) (reachedAt 66).st ob w st' →
      Transported (decls entire) designated ρ (reachedAt 66).st.S st'.S p p' p 2 := by
  obtain ⟨hj, hb, h₀⟩ := entire_premises
  obtain ⟨q, hq, hu, ⟨x, alt, fail, hc⟩, hreq⟩ : ∃ q, (reachedAt 66).Q 0 = some q ∧ q.phase.User ∧
      (∃ x alt fail, q.cur = .run (.op (.transfer (.var 2) (.var 3)) x alt fail)) ∧
      request (prog designated) q = some (.core (.transfer 2 2 3 3)) := ⟨_, rfl, trivial, ⟨_, _, _, rfl⟩, rfl⟩
  obtain ⟨ρ, t, p, p', i₁, j, i₂, j', h₁, h₂, h₃, h₄, -, h₅⟩ := prefix_transfer hj hb h₀ (reachedAt_run (n := 66) (by decide)) hq hu hc
  rw [hreq] at h₁
  cases h₁
  exact ⟨q, ρ, p, p', hq, hreq, h₂, h₃, h₄, fun ob w st' hs => (h₅ ob w st' hs).2 p 2 h₃ (by unfold Decls.Part Decls.above Decls.above.go; exact .head _)⟩

set_option maxRecDepth 50000 in
/-- The inserted O3 of the stored observation: its authority is active, and the end is legal. -/
theorem entire_end : ∃ q a, (reachedAt 81).Q 0 = some q ∧ EndsAt q (.release (.var 20)) ∧ request (prog designated) q = some (.core (.release a)) ∧
    Legal 0 (.release a : Demand Θd) (reachedAt 81).st ∧ (reachedAt 81).st.S.flat.Active a := by
  obtain ⟨hj, hb, h₀⟩ := entire_premises
  obtain ⟨q, hq, hu, he⟩ : ∃ q, (reachedAt 81).Q 0 = some q ∧ q.phase.User ∧ EndsAt q (.release (.var 20)) :=
    ⟨_, rfl, trivial, .inl ⟨_, _, _, rfl⟩⟩
  obtain ⟨r, h₁, h₂, h₃, h₄, -⟩ := inserted_end hj hb h₀ (reachedAt_run (n := 81) (by decide)) hq hu he
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h₁
  exact ⟨q, x.1, hq, he, h₂, h₃, h₄.1⟩

end Entire

namespace Branching

abbrev entryStart : Config (Ctl Θb Empty) := framedStart frame' env 0 Entire.inner.prov 1 designated
/-- After the success of the CAS: the control leaves the scope at 29, and it has resumed after the block at 33. -/
def leftAt : Config (Ctl Θb Empty) := after prog entryStart ((succeeds.drop 4).take 29)
def landedAt : Config (Ctl Θb Empty) := after prog leftAt ((succeeds.drop 33).take 4)

theorem branching_premises : Static (decls source) (rules.on (decls source) designated) designated ∧
    Backs (decls source) (rules.on (decls source) designated) designated prog Entire.inner 1 entryStart ∧
    Entered (decls source) (rules.on (decls source) designated) designated Entire.inner 1 entryStart ⟨.entry, env, none, .run designated, [], 0⟩ :=
  branching_contracted.premises branching_judged branching_designated source_tidy.2.2 source_tidy.1 (Nat.le_of_eq source_tidy.2.1)

set_option maxRecDepth 50000 in
/-- **The result at a landing** (B2.8.3): the scope is left with the stored observation, the control lands after the O13 of the unit, and this result
has there its rights and its supports, under the name 40. -/
theorem branching_landing : ∃ K h σ₁ q₁, Landing prog (.empty Θb) .typed 0 leftAt (some ⟨9, .ordinary, 1⟩) K h σ₁ q₁ ∧
    q₁.env 40 = some (.desig 6 3) ∧ Supported σ₁.st.S.flat (.desig 6 3) ∧
    ∃ n t, (designated.flow (decls source) (rules.on (decls source) designated)).Reached n ∧
      Attributed (decls source) (rules.on (decls source) designated) designated n t (nVar 40) (.desig 6 3) σ₁.st.S.flat := by
  obtain ⟨hj, hb, h₀⟩ := branching_premises
  have hr₁ : Run (Step prog (.empty Θb) .typed) (.running entryStart) _ (.running leftAt) :=
    runs_run (by decide +kernel : Runs prog .typed entryStart ((succeeds.drop 4).take 29))
  have hr₂ : Run (Step prog (.empty Θb) .typed) (.running leftAt) _ (.running landedAt) :=
    runs_run (by decide +kernel : Runs prog .typed leftAt ((succeeds.drop 33).take 4))
  obtain ⟨q, hq, hq'⟩ : ∃ q, leftAt.Q 0 = some q ∧ ∃ A R, q.cur = .leave ⟨9, .ordinary, 1⟩ ∧ q.pay = some (.desig 6 3) ∧ q.phase = .entry ∧
      q.kont = .scope A :: .block 9 (some 40) :: R ∧
      ∃ q₁, landedAt.Q 0 = some q₁ ∧ q₁.cur = .run .skip ∧ q₁.kont = R := ⟨_, rfl, _, _, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
  obtain ⟨A, R, hc, hv, hph, hk, q₁, hq₁, hc₁, hk₁⟩ := hq'
  have hu : q.phase.User := by rw [hph]; trivial
  have hd : Leaving q (some ⟨9, .ordinary, 1⟩) (ids [.scope A]) (.block 9 (some 40) :: R) :=
    .way (J := [.scope A]) hc hk ⟨by simp [Kont.Passed], some 40, R, rfl⟩
  have hs : Ctl.Starts (Θ := Θb) (X := Empty) ⟨.entry, env, none, .run designated, [], 0⟩ := ⟨trivial, rfl, formed_start rfl rfl h₀.formed⟩
  rcases landing_or_path (Ext.empty_lawful _) hr₁ h₀.opens.live h₀.opens.control hs hq hd hr₂ with h | ⟨h, -, σ₁, q₂, -, hl, -⟩
  · exact absurd ⟨hc₁, some 40, by rw [hk₁]⟩ (h q₁ hq₁)
  · obtain ⟨n, t, hn, -, -, hsup, -, h₃⟩ := landing_result hj hb h₀ hr₁ hq hu hd hl hv
    obtain ⟨-, x, hK⟩ := hl.resumed
    have hx : x = some 40 := by cases hK; rfl
    subst hx
    obtain ⟨h₄, h₅⟩ := h₃ _ rfl 40 hK
    exact ⟨_, h, σ₁, q₂, hl, h₄, hsup, n, t, hn, h₅⟩

end Branching

end Ern.Corpus.ControlFlow
