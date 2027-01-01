import Ern.Corpus.ControlFlowDoubled
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowBarred

/-!
# Control flow corpus: the batch that doubles, cut short or refused (test module)

C-NNE (C.1; D.8.3, points 1, 4 and 5).

* `doubled_short`: the third admission fails after two launches. Its reservations end, two tasks are awaited, never three, the retained accesses end, and the incomplete result is not reduced;
* `doubled_none`: the first admission fails; there is no context to await;
* `doubled_last`, `doubled_idle`: one block, and no block;
* `doubled_whole`: the composition, for each accepted instance;
* `aliased_refused`, `accumulator_refused`, `overlapping_refused`: an aliased input, a shared accumulator and blocks with a common leaf, for all public terms.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Doubled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-- **C-NNE, a shortage at the third admission** (B7.4; B7.35): its four reservations end in the reverse order; the two tasks that exist, and only these, are observed, then the retained accesses end. Nothing is reduced: the total stays 0. The contents, before the O7 of the entry. -/
theorem doubled_short_contents (m : Mach) : Strolled (program₅ 2 [0, 1, 2]) m (opening₅ ++ reserve₅ 0 ++ engage₅ 0 0 ++ reserve₅ 1 ++ engage₅ 1 1 ++ reserve₅ 2 ++ [(0, .did (.read 8 20)), (0, .did (.release 32)), (0, .did (.release 31)), (0, .did (.release 30)), (0, .did (.release 29)), (2, .did (.write 28 23 [0])), (2, .did (.read 21 3)), (2, .did (.write 25 11 [6])), (2, .did (.read 21 4)), (2, .did (.write 25 12 [8])), (2, .did (.write 26 15 [14])), (2, .did (.write 27 18 [1])), (2, .finish), (1, .did (.write 20 22 [0])), (1, .did (.read 13 1)), (1, .did (.write 17 8 [2])), (1, .did (.read 13 2)), (1, .did (.write 17 9 [4])), (1, .did (.write 18 14 [6])), (1, .did (.write 19 17 [1])), (1, .finish), (0, .join 2), (0, .join 1), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21))]) fun σ => out₅ σ = [some 2, some 4, some 6, some 8, some 0, some 6, some 14, some 0, some 1, some 1, some 0, some 0] :=
  roamed [(0, 239, 0), (2, 45, 0), (1, 45, 0), (0, 25, 0)] (by decide +kernel)

/-- The events of this execution, computed. -/
theorem doubled_short_events : (gather (program₅ 2 [0, 1, 2]) 0 (phrases [(0, 239, 0), (2, 45, 0), (1, 45, 0), (0, 27, 0)]) (program₅ 2 [0, 1, 2]).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- The same execution up to its end, with its events: each condition of S2 on its history holds. -/
theorem doubled_short (m : Mach) : Realized (reference _) (program₅ 2 [0, 1, 2]) m (opening₅ ++ reserve₅ 0 ++ engage₅ 0 0 ++ reserve₅ 1 ++ engage₅ 1 1 ++ reserve₅ 2 ++ [(0, .did (.read 8 20)), (0, .did (.release 32)), (0, .did (.release 31)), (0, .did (.release 30)), (0, .did (.release 29)), (2, .did (.write 28 23 [0])), (2, .did (.read 21 3)), (2, .did (.write 25 11 [6])), (2, .did (.read 21 4)), (2, .did (.write 25 12 [8])), (2, .did (.write 26 15 [14])), (2, .did (.write 27 18 [1])), (2, .finish), (1, .did (.write 20 22 [0])), (1, .did (.read 13 1)), (1, .did (.write 17 8 [2])), (1, .did (.read 13 2)), (1, .did (.write 17 9 [4])), (1, .did (.write 18 14 [6])), (1, .did (.write 19 17 [1])), (1, .finish), (0, .join 2), (0, .join 1), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (program_formed₅ _ _) [(0, 239, 0), (2, 45, 0), (1, 45, 0), (0, 27, 0)] (by decide +kernel) (gathered doubled_short_events)

/-- **C-NNE, a shortage before the first launch**: the reservations end, no context has been created, nothing is observed, and nothing is reduced. The contents, before the O7 of the entry. -/
theorem doubled_none_contents (m : Mach) : Strolled (program₅ 0 [0, 1, 2]) m (opening₅ ++ reserve₅ 0 ++ [(0, .did (.read 8 20)), (0, .did (.release 16)), (0, .did (.release 15)), (0, .did (.release 14)), (0, .did (.release 13)), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21))]) fun σ => out₅ σ = [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0] :=
  roamed [(0, 120, 0)] (by decide +kernel)

/-- The events of this execution, computed. -/
theorem doubled_none_events : (gather (program₅ 0 [0, 1, 2]) 0 (phrases [(0, 122, 0)]) (program₅ 0 [0, 1, 2]).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- The same execution up to its end, with its events: each condition of S2 on its history holds. -/
theorem doubled_none (m : Mach) : Realized (reference _) (program₅ 0 [0, 1, 2]) m (opening₅ ++ reserve₅ 0 ++ [(0, .did (.read 8 20)), (0, .did (.release 16)), (0, .did (.release 15)), (0, .did (.release 14)), (0, .did (.release 13)), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (program_formed₅ _ _) [(0, 122, 0)] (by decide +kernel) (gathered doubled_none_events)

/-- **C-NNE, a single block**, the short one: one admission, one observation, and its sum is the total. The contents, before the O7 of the entry. -/
theorem doubled_last_contents (m : Mach) : Strolled (program₅ 3 [2]) m (opening₅ ++ reserve₅ 2 ++ engage₅ 2 0 ++ [(1, .did (.write 20 22 [0])), (1, .did (.read 13 5)), (1, .did (.write 17 13 [10])), (1, .did (.write 18 16 [10])), (1, .did (.write 19 19 [1])), (1, .finish), (0, .join 1), (0, .did (.read 7 19)), (0, .did (.read 4 16)), (0, .did (.write 9 21 [10])), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21))]) fun σ => out₅ σ = [some 0, some 0, some 0, some 0, some 10, some 0, some 0, some 10, some 0, some 0, some 1, some 10] :=
  roamed [(0, 132, 0), (1, 24, 0), (0, 34, 0)] (by decide +kernel)

/-- The events of this execution, computed. -/
theorem doubled_last_events : (gather (program₅ 3 [2]) 0 (phrases [(0, 132, 0), (1, 24, 0), (0, 36, 0)]) (program₅ 3 [2]).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- The same execution up to its end, with its events: each condition of S2 on its history holds. -/
theorem doubled_last (m : Mach) : Realized (reference _) (program₅ 3 [2]) m (opening₅ ++ reserve₅ 2 ++ engage₅ 2 0 ++ [(1, .did (.write 20 22 [0])), (1, .did (.read 13 5)), (1, .did (.write 17 13 [10])), (1, .did (.write 18 16 [10])), (1, .did (.write 19 19 [1])), (1, .finish), (0, .join 1), (0, .did (.read 7 19)), (0, .did (.read 4 16)), (0, .did (.write 9 21 [10])), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (program_formed₅ _ _) [(0, 132, 0), (1, 24, 0), (0, 36, 0)] (by decide +kernel) (gathered doubled_last_events)

/-- **C-NNE, no block**: no reservation, no admission and no observation; the total of nothing is written. The contents, before the O7 of the entry. -/
theorem doubled_idle_contents (m : Mach) : Strolled (program₅ 3 []) m (opening₅ ++ [(0, .did (.write 9 21 [0])), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21))]) fun σ => out₅ σ = [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0] :=
  roamed [(0, 86, 0)] (by decide +kernel)

/-- The events of this execution, computed. -/
theorem doubled_idle_events : (gather (program₅ 3 []) 0 (phrases [(0, 88, 0)]) (program₅ 3 []).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- The same execution up to its end, with its events: each condition of S2 on its history holds. -/
theorem doubled_idle (m : Mach) : Realized (reference _) (program₅ 3 []) m (opening₅ ++ [(0, .did (.write 9 21 [0])), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (program_formed₅ _ _) [(0, 88, 0)] (by decide +kernel) (gathered doubled_idle_events)

/-! ## The composition -/

/-- Each instance is in the domain of the simulation and of the composition (B8.4). -/
theorem doubled_fits : ∀ x ∈ tried₅, Suited ⟨concert (Φ := Φ₀) terms₅, fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) terms₅ .typed ρ)⟩ { tasks := [51, 53, 55] } (program₅ x.1 x.2) := fun x hx =>
  ⟨⟨doubled_typed x hx, doubled_grounded x hx, nofun⟩, caps_fragment (by revert x; decide +kernel) nofun nofun (.inl rfl), caps_sized, by revert x; decide +kernel⟩

/-- **C-NNE, the conclusions of the composition** (B8.4), for every execution of each instance. -/
theorem doubled_whole : ∀ x ∈ tried₅, Whole ⟨concert (Φ := Φ₀) terms₅, fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) terms₅ .typed ρ)⟩ (program₅ x.1 x.2) (reference _) := fun x hx => Suited.whole (doubled_fits x hx) caps_established

/-! ## The refusals -/

/-- The launch, with the operand `o` at the position `k`. -/
def rerouted (L : Launch (Θo Φ₀) Empty) (k : Nat) (o : Opd) : Launch (Θo Φ₀) Empty := { L with site := { L.site with args := L.site.args.modify k fun w => { w with opd := o } } }

/-- The program that ends with the plans `ps`, after the initial writes. -/
def ending₅ (ps : List (Plan (Θo Φ₀) Empty)) : Program (Θo Φ₀) Empty := { program₅ 3 [] with entry := series (initial₅ ++ ps) }

/-- The last task writes the last leaf of the input. -/
def aliased : Program (Θo Φ₀) Empty := ending₅ [.block 93 none ((rerouted (launching₅ 3 2) 1 (.var 65)).sealed (sigOf₅ 2))]

/-- The two first tasks have one sum. -/
def gathered₂ : Program (Θo Φ₀) Empty := ending₅ [dividing₅, .block 93 none (.seq ((launching₅ 3 0).sealed (sigOf₅ 0)) ((rerouted (launching₅ 3 1) 2 (.var 5)).sealed (sigOf₅ 1)))]

/-- The two first blocks have a leaf in common. -/
def overlapping : Program (Θo Φ₀) Empty := ending₅ [once (.split (.var 2) [[.var 40, .var 41], [.var 41, .var 42]]) (some 33)]

/-- **An aliased input** (B7.3; S1 §60): the two reservations of the leaf are observations, and they go together. After the admission the observation of the input stays, so the modification of its last leaf has no legal derivation. No public terms accept this program. -/
theorem aliased_refused (m : Mach) (N : Concert (Θo Φ₀) Empty) (D : Roster → Dom (Θo Φ₀) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ₀)) m aliased :=
  refused (c := 0) (l := opening₅.take 19 ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.derive 0 5 .observe)), (0, .did (.derive 4 16 .observe)), (0, .did (.derive 7 19 .observe)), (0, .did (.read 8 20)), (0, .did (.write 8 20 [1])), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.release 13))]) (roamed [(0, 103, 0)] (by decide +kernel)) N D

/-- **A shared accumulator** (B7.3; S1 §62; S2 C4): the first task has the modification of the sum. The second launch asks to reserve the same sum before its admission: the derivation is illegal while the first task is not observed. No public terms accept this program. -/
theorem accumulator_refused (m : Mach) (N : Concert (Θo Φ₀) Empty) (D : Roster → Dom (Θo Φ₀) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ₀)) m gathered₂ :=
  refused (c := 0) (l := opening₅ ++ reserve₅ 0 ++ engage₅ 0 0 ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.derive 11 10 .observe))]) (roamed [(0, 136, 0)] (by decide +kernel)) N D

/-- **Blocks with a common leaf** (S1 §61, O2.3): the O2 is illegal, before any launch. No public terms accept this program. -/
theorem overlapping_refused (m : Mach) (N : Concert (Θo Φ₀) Empty) (D : Roster → Dom (Θo Φ₀) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ₀)) m overlapping :=
  refused (c := 0) (l := opening₅.take 19) (roamed [(0, 55, 0)] (by decide +kernel)) N D

end Ern.Corpus.ControlFlow.Doubled
