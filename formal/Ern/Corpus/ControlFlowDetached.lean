import Ern.Corpus.ControlFlowPosted
import Ern.Corpus.ControlFlowCharted
import Ern.Corpus.ControlFlowUsages

/-!
# Control flow corpus: an independent task that can survive the entry (test module)

`let x = 7; launch keep(move x); return 5`: the task owns what it receives, and nobody awaits it.

* `setting`: the public contract of the task, fixed before its body: it receives a value whose content has the code 50, and no access of its creator;
* `detached_accepted`: the program is accepted with its concurrent terms, on both machines, for two contents of `x`, with its status in the base; `detached_safe`, `detached_grounded`;
* `detached_survives`: the boot completes while the task lives; the task then reads what the creation has built, writes, and ends by its C7: the program is over at this point only;
* `detached_waits`, `detached_quits`: with one of the two conditions of B7.13 only, the program is not over;
* `detached_ends`: the task has ended before; the program is over with the completion of the boot;
* `detached_uses`: two uses of the contract under the same precondition.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Detached

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## The public contract -/

/-- **The contract of the task** (B7.1; B7.12): it owns its value, of any initialized content, and has nothing of its creator; so it owes nothing to it. -/
def setting : Errand where
  sig := { params := [⟨.move, leaf⟩] }
  q := ⟨0, [], [], [], [], [], false, false⟩
  V := []
  t := ⟨[(0, .data [])], [], none⟩
  who := []
  sites := []
  gifts := [(0, 50)]

/-! ## The program -/

/-- `keep(x)`: `let z = x`. -/
def keep : Func Θf Empty where
  name := 13
  sig := { params := [⟨.move, leaf⟩] }
  schema := { params := [11], locals := [(12, leaf)] }
  body := .seq (once (.readV (.var 11)) (some 31)) (once (.write (.var 12) (.var 31)))

/-- The launch of `keep(move x)`, whose identity is bound to 22 (B7.3). -/
def launching : Launch Θf Empty where
  site := { fn := .code 13, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }] }
  task := 22
  kept := [0]

def names : Names := [(1, .desig 2 1), (2, .desig 3 2)]

/-- The program, for the content `n` of `x`: it prepares its status, 5, and awaits nothing. -/
def program (n : Nat) : Program Θf Empty where
  statics := onePost
  initV := fun _ => none
  prep := [(0, [0], .modify)]
  params := [1]
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look names
  entry := chained [once (.write (.var 1) (datum n)), launching.plan keep.sig, once (.write (.var 2) (datum 5))]
  funs := [keep]
  status := some { a := 3, p := 2, r := 1, d := 0 }

/-- The public contracts of the tasks. -/
def terms : Roll := [(13, setting)]

/-- The functions, with these contracts. -/
def hires : List (Hire []) := [{ F := keep, K := setting }]

def front (n : Nat) : Front where
  shape := [(none, 0), (none, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [], iq := [], codes := [(50, n)] }] }

/-! ## The acceptance -/

/-- The task keeps its contract, for every use that its precondition allows. -/
theorem keep_holds : ∀ x ∈ hires, x.Holds := by decide +kernel

/-- Two contents of `x`, for the same contract. -/
abbrev Tried (n : Nat) : Prop := n = 7 ∨ n = 9

theorem entry_posts {n : Nat} (hn : Tried n) : (front n).Posts (program n) terms 3 2 := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem program_formed (n : Nat) : InitContract (program n) := posted_formed rfl fun _ => rfl

theorem program_sited (n : Nat) : (program n).Sited := by
  have hb : (program n).sigs 13 = some keep.sig := congrArg (Option.map Func.sig) (resolves (P := program n) (F := keep) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited (program n).sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals first | exact ops | exact .launch hb (by decide) (by decide) (silent_sited rfl)
  · cases List.mem_singleton.1 hg; exact .seq ops ops

/-- **The program is accepted with its concurrent terms** (B1.7; B5.9.1; B7.1; B7.12; B7.13), on both machines: every interleaving of the entry and of the task is covered, those where the task survives the entry included. -/
theorem detached_accepted {n : Nat} (hn : Tried n) (m : Mach) : SafeConcurrent (concert terms) (fun ρ => Woven.weaving (entryWeave terms m ρ [1])) (Ext.empty Θf) m (program n) :=
  Front.reporting (E := front n) keep_holds (program_formed n) (program_sited n) ⟨rfl, rfl⟩ ⟨rfl, rfl, fun _ => rfl⟩ rfl rfl (entry_posts hn) (Loom.simple.drawn rfl (entry_posts hn).2.1.1)

theorem detached_safe {n : Nat} (hn : Tried n) (m : Mach) (ρ : Roster) : SafeAccepted (Woven.weaving (entryWeave terms m ρ [1])) (Ext.empty Θf) m (program n) := (detached_accepted hn m).accepted ρ

theorem detached_grounded {n : Nat} (hn : Tried n) : (program n).Grounded := by
  rcases hn with rfl | rfl <;> exact front_grounded (names := names) (fun _ => rfl) (by decide) (n := 4) (m := 3) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## The end of the program (B7.13) -/

/-- The completion of the boot, as a computation. -/
theorem completed_iff {σ : Config (Ctl Θf Empty)} : BootCompleted σ ↔ OptP (σ.Q 0) (·.phase = .completed) False := by
  refine ⟨fun ⟨q, h, hp⟩ => (by rw [h]; exact hp), fun h => ?_⟩
  obtain ⟨q, hq, hp⟩ : ∃ q, σ.Q 0 = some q ∧ q.phase = .completed := by
    revert h
    cases σ.Q 0 with
    | none => exact False.elim
    | some q => exact fun h => ⟨q, rfl, h⟩
  exact ⟨q, hq, hp⟩

instance (σ : Config (Ctl Θf Empty)) : Decidable (BootCompleted σ) := decidable_of_iff _ completed_iff.symm

/-- The two conditions of B7.13, as a computation: the boot has recorded its completion, and no other context lives. -/
theorem terminal_iff {σ : Config (Ctl Θf Empty)} : NormalTerminal σ ↔ BootCompleted σ ∧ ∀ c ∈ List.range σ.st.S.C.length, c ≠ 0 → ¬ σ.st.S.Live c :=
  and_congr .rfl ⟨fun h c _ => h c, fun h c hc hl => h c (List.mem_range.2 (lifeOf_ne_none.1 (by rw [live_iff_life.1 hl]; nofun))) hc hl⟩

instance (σ : Config (Ctl Θf Empty)) : Decidable (NormalTerminal σ) := decidable_of_iff _ terminal_iff.symm

/-- The boot has completed, with the status 5 in the base, and the task has done nothing yet: the first condition holds, the second does not, and the program is not over. -/
theorem detached_waits (m : Mach) : Strolled (program 7) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [7])), (0, .did (.derive 2 1 .observe)), (0, .did (.release 4)), (0, .did (.derive 2 1 .modify)), (0, .launch 1 [] [(5, 1)]), (0, .did (.release 5)), (0, .did (.write 3 2 [5])),
      (0, .did (.move 3 2 1 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.V 0 = some 5 ∧ σ.st.S.Live 1 ∧ ¬ NormalTerminal σ := by
  refine strolled [(0, 30)] ?_
  decide +kernel

/-- **The task survives the entry** (B7.12; B7.13): after the completion of the boot it reads what its creation has built, writes it, and ends by its C7; the program is over then. -/
theorem detached_survives (m : Mach) : Realized (reference _) (program 7) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [7])), (0, .did (.derive 2 1 .observe)), (0, .did (.release 4)), (0, .did (.derive 2 1 .modify)), (0, .launch 1 [] [(5, 1)]), (0, .did (.release 5)), (0, .did (.write 3 2 [5])),
      (0, .did (.move 3 2 1 0)), (0, .did .exit), (1, .did (.write 6 3 [0])), (1, .did (.read 7 4)), (1, .did (.write 8 5 [7])), (1, .finish)] fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.V 0 = some 5 ∧ NormalTerminal σ := by
  refine charted (program_formed _) [(0, 30, 0), (1, 12, 0)] ?_ ?_ <;> decide +kernel

/-- The task has ended and the entry has not: the second condition holds, the first does not, and the program is not over. -/
theorem detached_quits (m : Mach) : Strolled (program 7) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [7])), (0, .did (.derive 2 1 .observe)), (0, .did (.release 4)), (0, .did (.derive 2 1 .modify)), (0, .launch 1 [] [(5, 1)]), (0, .did (.release 5)), (1, .did (.write 6 3 [0])),
      (1, .did (.read 7 4)), (1, .did (.write 8 5 [7])), (1, .finish)] fun σ => lifeOf σ.st.S 1 = some .done ∧ ¬ BootCompleted σ ∧ ¬ NormalTerminal σ := by
  refine strolled [(0, 24), (1, 12)] ?_
  decide +kernel

/-- The task has ended before its creator: the program is over with the completion of the boot. -/
theorem detached_ends (m : Mach) : Realized (reference _) (program 7) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [7])), (0, .did (.derive 2 1 .observe)), (0, .did (.release 4)), (0, .did (.derive 2 1 .modify)), (0, .launch 1 [] [(5, 1)]), (0, .did (.release 5)), (1, .did (.write 6 3 [0])),
      (1, .did (.read 7 4)), (1, .did (.write 8 5 [7])), (1, .finish), (0, .did (.write 3 2 [5])), (0, .did (.move 3 2 1 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.V 0 = some 5 ∧ NormalTerminal σ := by
  refine charted (program_formed _) [(0, 24, 0), (1, 12, 0), (0, 6, 0)] ?_ ?_ <;> decide +kernel

/-- **The witness of `x` is that of the rule R2** (B7.3; B7.6): the created context reaches nothing of its creator. -/
theorem detached_ruled (m : Mach) : Strolled (program 7) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [7])), (0, .did (.derive 2 1 .observe))] fun σ => launching.Ruled keep.sig σ.st.S [1] [] [] fun i => if i = 0 then some 1 else none := by
  refine strolled [(0, 10)] ?_
  decide +kernel

/-! ### Two uses of the contract -/

/-- The state before the creation, where the content of `x` is 7. -/
theorem detached_ready (m : Mach) : Strolled (program 7) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [7])), (0, .did (.derive 2 1 .observe)), (0, .did (.release 4)), (0, .did (.derive 2 1 .modify))] fun σ => launchedBy (program 7) σ 0 = some (13, [(0, .desig 5 1)]) ∧ σ.st.V 1 = some 7 := by
  refine strolled [(0, 20)] ?_
  decide +kernel

/-- The state before the creation, where the content of `x` is 9. -/
theorem detached_ready_other (m : Mach) : Strolled (program 9) m [(0, .did (.boot 0 [0] .modify)), (0, .did (.enter [1] 2)), (0, .did (.write 2 1 [9])), (0, .did (.derive 2 1 .observe)), (0, .did (.release 4)), (0, .did (.derive 2 1 .modify))] fun σ => launchedBy (program 9) σ 0 = some (13, [(0, .desig 5 1)]) ∧ σ.st.V 1 = some 9 := by
  refine strolled [(0, 20)] ?_
  decide +kernel

/-- **The precondition of the contract has distinct uses** (B7.1; B7.3): the same operands, on states where the transferred value has distinct contents. -/
theorem detached_uses : ∃ t st t' st', setting.Enlisted [] (setting.sense t st) 0 t st ∧ setting.Enlisted [] (setting.sense t' st') 0 t' st' ∧ st.V 1 = some 7 ∧ st'.V 1 = some 9 := by
  obtain ⟨t, st, h₁, -, h₂⟩ := used (detached_accepted (.inl rfl) .typed) (ψ := fun st => st.V 1 = some 7) (c := 0) (f := 13) (detached_ready .typed) (K := setting) rfl
  obtain ⟨t', st', h₁', -, h₂'⟩ := used (detached_accepted (.inr rfl) .typed) (ψ := fun st => st.V 1 = some 9) (c := 0) (f := 13) (detached_ready_other .typed) (K := setting) rfl
  exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩

end Ern.Corpus.ControlFlow.Detached
