import Ern.Corpus.ControlFlowDoubled
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged
import Ern.Corpus.ControlFlowStopped

/-!
# Control flow corpus: the batch that doubles, interrupted (test module)

C-NNE (D.8.3, point 4). The shortages are in `ControlFlowDoubledShort`; a request to stop, before and after an engagement and during the closing, is in `ControlFlowBatchRuns`.

* `faulty_accepted`, `faulty_whole`, `faulty_total`: a task that fails after its first write. The write stays in the output, its block has no sum and no success, the three tasks are observed, and nothing is reduced;
* `waiting_observed`: the closing asks for the end of a task that is alive: the observation is legal and disabled, its supports stay, and no step of the entry follows from it;
* `halted_batch`: a global stop by a task after a write: the write, the yielded accesses, the frames and the other tasks stay as they are, and nothing is observed, ended nor reduced.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Doubled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises Ern.Corpus.ControlFlow.Severed

/-! ## A failure after a write -/

/-- **The contract of a task that fails after its first write** (B5.6.4; B7.1): the first leaf of its block has its double; the second one, the sum and the status are as before, 0. -/
def halfway (i : Nat) : Errand := { doubling i with V := [none, some 1, some 2, some 3, some 4, some 5, none, some 0, some 0, some 0, some 0], V' := [none, none, none, none, none, none, none, some (2 * i), some 0, some 0, some 0] }

/-- The task: one double, then nothing. -/
def halfOf (i : Nat) : Func (Θo Φ₀) Empty where
  name := 50 + i
  sig := (halfway i).sig
  schema := { params := [10, 11, 12, 13] }
  body := series (double i 40 ++ [once (.pure (.field 1) [.var 11]) (some 32), once (.write (.var 32) (.var 40))])

/-- The batch where the second task fails. -/
def faulted : Program (Θo Φ₀) Empty := { program₅ 3 [0, 1, 2] with funs := [pairOf 1, halfOf 3, lastOf] }

def faultedRoll : Roll := [(51, doubling 1), (53, halfway 3), (55, finishing₁)]
def faultedHires : List (Hire Φ₀) := [{ F := pairOf 1, K := doubling 1 }, { F := halfOf 3, K := halfway 3 }, { F := lastOf, K := finishing₁ }]

theorem faulted_hold : ∀ x ∈ faultedHires, x.Holds := by decide +kernel

theorem faulted_weaves : (front₅ [0, 1, 2]).Weaves faulted faultedRoll acts₅ := by decide +kernel

theorem faulted_drawn : ((front₅ [0, 1, 2]).loom faultedRoll acts₅).Drawn faulted.entry := by
  have three : ∀ {q : ActDecl × Plan (Θo Φ₀) Empty → Prop}, q (awaiting₅ 0) → q (awaiting₅ 1) → q (awaiting₅ 2) → ∀ e ∈ acts₅, q e := fun h₀ h₁ h₂ e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h₀
    · rcases List.mem_cons.1 he with rfl | he
      · exact h₁
      · cases List.mem_singleton.1 he; exact h₂
  exact ⟨Loom.lists_of (show ∀ e ∈ deferred faulted.entry, _ from three rfl rfl rfl), three ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩⟩

theorem faulted_formed : InitContract faulted := init_of rfl fun _ => rfl

theorem faulted_sited : faulted.Sited := by
  have h := program_sited₅ (n := 3) (is := [0, 1, 2]) (by decide) (by decide)
  have e : faulted.sigs = (program₅ 3 [0, 1, 2]).sigs := funext fun f => by
    unfold Program.sigs Program.resolve
    by_cases h₁ : f = 51
    · subst h₁; decide +kernel
    · by_cases h₂ : f = 53
      · subst h₂; decide +kernel
      · by_cases h₃ : f = 55
        · subst h₃; decide +kernel
        · have key : ∀ F₁ F₂ F₃ : Func (Θo Φ₀) Empty, F₁.name = 51 → F₂.name = 53 → F₃.name = 55 → [F₁, F₂, F₃].filter (fun g => decide (g.name = f)) = [] := fun F₁ F₂ F₃ e₁ e₂ e₃ => by
            simp [e₁, e₂, e₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
          rw [show faulted.funs = [pairOf 1, halfOf 3, lastOf] from rfl, show (program₅ 3 [0, 1, 2]).funs = [pairOf 1, pairOf 3, lastOf] from rfl, key _ _ _ rfl rfl rfl, key _ _ _ rfl rfl rfl]
  refine ⟨e ▸ h.1, fun g hg => ?_⟩
  have : g.body.CallFree := by revert g; decide +kernel
  exact this.sited

/-- **C-NNE with a failure after a write is accepted** (B1.7; B5.6.4; B7.1), on both machines. -/
theorem faulty_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ₀) faultedRoll) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) faultedRoll m ρ)) (Ext.empty (Θo Φ₀)) m faulted :=
  Front.concurrent (E := front₅ [0, 1, 2]) faulted_hold faulted_formed faulted_sited ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ faulted_weaves faulted_drawn

/-- It is in the domain of the simulation and of the composition (B8.4). -/
theorem faulty_fits : Suited ⟨concert (Φ := Φ₀) faultedRoll, fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) faultedRoll .typed ρ)⟩ { tasks := [51, 53, 55] } faulted :=
  ⟨⟨faulty_accepted .typed, series_grounded (names := names₅) (fun _ => rfl) (by decide) (n := 10) (m := 22) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide), nofun⟩, caps_fragment (by decide +kernel) nofun nofun (.inl rfl), caps_sized, by decide +kernel⟩

/-- **The conclusions of the composition with a failure** (B8.4): the events of each execution, `faulty_total` among them, are safe. -/
theorem faulty_whole : Whole ⟨concert (Φ := Φ₀) faultedRoll, fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) faultedRoll .typed ρ)⟩ faulted (reference _) := Suited.whole faulty_fits caps_established

/-! ## The executions -/

/-- The end that the entry asks to observe. -/
def waiting₅ (P : Program (Θo Φ₀) Empty) (σ : Config (Ctl (Θo Φ₀) Empty)) : Option Nat := match (σ.Q 0).bind (request P) with
  | some (.core (.join d)) => some d
  | _ => none

/-- The task that stops the program after its first write (B1-D01). -/
def trappingOf (i : Nat) : Func (Θo Φ₀) Empty := { halfOf i with body := series (double i 40 ++ [once (.pure (.field 1) [.var 11]) (some 32), once (.write (.var 32) (.var 40)), .trap]) }

/-- The batch where the first task does so. -/
def trapped : Program (Θo Φ₀) Empty := { program₅ 3 [0, 1, 2] with funs := [trappingOf 1, pairOf 3, lastOf] }

/-- What precedes the tasks: the three launches. -/
def engaged₅ : List (Nat × Stride) := opening₅ ++ reserve₅ 0 ++ engage₅ 0 0 ++ reserve₅ 1 ++ engage₅ 1 1 ++ reserve₅ 2 ++ engage₅ 2 2

/-- **A failure after a write** (D.8.3, point 4): the write 6 of the second task stays in the output, its second leaf, its sum and its status are 0. The three tasks are observed, the statuses are read up to the one that is not a success, the accesses of the O2 end, and the total stays 0. -/
theorem faulty_total (m : Mach) : Strolled faulted m (engaged₅ ++ [(1, .did (.write 20 22 [0])), (1, .did (.read 13 1)), (1, .did (.write 17 8 [2])), (1, .did (.read 13 2)), (1, .did (.write 17 9 [4])), (1, .did (.write 18 14 [6])), (1, .did (.write 19 17 [1])), (1, .finish),
    (2, .did (.write 28 23 [0])), (2, .did (.read 21 3)), (2, .did (.write 25 11 [6])), (2, .finish), (3, .did (.write 36 24 [0])), (3, .did (.read 29 5)), (3, .did (.write 33 13 [10])), (3, .did (.write 34 16 [10])), (3, .did (.write 35 19 [1])), (3, .finish),
    (0, .join 3), (0, .join 2), (0, .join 1), (0, .did (.read 5 17)), (0, .did (.read 6 18)), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did (.read 9 21))]) fun σ => out₅ σ = [some 2, some 4, some 6, some 0, some 10, some 6, some 0, some 10, some 1, some 0, some 1, some 0] :=
  roamed [(0, 262, 0), (1, 45, 0), (2, 21, 0), (3, 24, 0), (0, 45, 0)] (by decide +kernel)

/-- **An observation that is not enabled yet** (S2 C8, C47; B1.3): the closing asks for the end of the last task, which is alive. The request is legal and waits; the accesses 33, 34 and 35 of this task and those of the O2 stay. -/
theorem waiting_observed (m : Mach) : Strolled (program₅ 3 [0, 1, 2]) m engaged₅ fun σ => waiting₅ (program₅ 3 [0, 1, 2]) σ = some 3 ∧ (JoinLegal σ.st.S 0 3 ∧ ¬ JoinEnabled σ.st.S 3) ∧ ∀ i ∈ [10, 11, 12, 33, 34, 35], σ.st.S.flat.Active i :=
  roamed [(0, 262, 0)] (by decide +kernel)

/-- **A global stop** (B1-D01; B5.9; B8.2.2): the third task has ended and is observed, the second one is in the middle of its block, and the first one stops the program after its first write. The writes 2, 6 and 10 stay; the entry still waits for the second task, whose accesses are active and whose life goes on in the configuration that is kept; nothing is observed, ended nor reduced after the stop. -/
theorem halted_batch (m : Mach) : Halted trapped m (engaged₅ ++ [(2, .did (.write 28 23 [0])), (2, .did (.read 21 3)), (2, .did (.write 25 11 [6])), (3, .did (.write 36 24 [0])), (3, .did (.read 29 5)), (3, .did (.write 33 13 [10])), (3, .did (.write 34 16 [10])), (3, .did (.write 35 19 [1])), (3, .finish), (0, .join 3),
    (1, .did (.write 20 22 [0])), (1, .did (.read 13 1)), (1, .did (.write 17 8 [2]))]) fun σ => out₅ σ = [some 2, some 0, some 6, some 0, some 10, some 0, some 0, some 10, some 0, some 0, some 1, some 0] ∧ waiting₅ trapped σ = some 2 ∧
      (lifeOf σ.st.S 1 = some .live ∧ lifeOf σ.st.S 2 = some .live) ∧ ∀ i ∈ [10, 11, 12, 17, 25], σ.st.S.flat.Active i :=
  halted (roamed [(0, 262, 0), (2, 20, 0), (3, 24, 0), (0, 7, 0), (1, 21, 0)] (by decide +kernel))

end Ern.Corpus.ControlFlow.Doubled
