import Ern.Corpus.ControlFlowLaunched
import Ern.Corpus.ControlFlowUsages

/-!
# Control flow corpus: a launch that borrows a place and takes a value, and gives the place back (test module)

`let mut y = 5; let mut z = 7; let mut w; let d = &mut y; let k = launch work(&mut *d, move z); w = 3; join k; end d; y`.

* `setting`: the public contract of the task, fixed before its body: it receives `Modify` on one place, and a value whose content has the code 50; it leaves this content in the place;
* `loan_accepted`: the program is accepted with its concurrent terms, on both machines, for two contents of `z`; `loan_safe`, `loan_grounded`;
* `loan_runs`, `loan_overtaken`: two interleavings; `loan_other`: the other content; `loan_ruled`: the separate witness of `z` is that of the rule R2;
* `crossed_accepted`, `crossed_before`, `crossed_after`: the same launch beside a task that was there before it, and that acts before the C5 or after the read;
* `erased_excluded`, `loan_reads`: the control: the contract does not tolerate the loss of the content alone, which would refuse the read.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Loaned

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## The public contract -/

/-- One place of the creator, with a yielded `Modify` that derives from an access that the creator keeps. -/
def lent : Pat where
  ext := 1
  A := [foreign, ⟨.modify, some 0, [0], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩]
  I := [.init]
  D := [[]]
  dead := [false]
  solo := false

/-- **The contract of the task** (B7.1; B6.15.2): any initialized content before; after the C7, that of the value which it has received. -/
def setting : Errand where
  sig := { params := [⟨.modify, leaf⟩, ⟨.move, leaf⟩] }
  q := lent
  V := [none]
  t := ⟨[(0, .desig 1 0), (1, .data [])], [], none⟩
  who := [(0, true), (0, false)]
  sites := [(0, 0)]
  gifts := [(1, 50)]
  eff := [0]
  V' := [some 50]
  needs := [(0, .modify)]

/-! ## The program -/

def work : Func Θf Empty where
  name := 12
  sig := { params := [⟨.modify, leaf⟩, ⟨.move, leaf⟩] }
  schema := { params := [10, 11] }
  body := .seq (once (.readV (.var 11)) (some 31)) (once (.write (.var 10) (.var 31)))

/-- The launch of `work(&mut *d, move z)`, whose identity is bound to 22 (B7.3). The reborrow is a fresh one, and `d` stays with its creator. -/
def launching : Launch Θf Empty where
  site := { fn := .code 12, site := 1, args := [{ param := 0, opd := .var 30, held := 20, taken := 21 }, { param := 1, opd := .var 2, held := 23, taken := 24 }] }
  task := 22
  kept := [1]

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2)]

/-- The program, for the first content `n` of `z`. -/
def program (n : Nat) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0)]
  entryEnv := Roles.look names
  entry := chained [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum n)), once (.derive (.var 1) .modify) (some 30), launching.plan work.sig, once (.write (.var 3) (datum 3)), once (.join (.var 22)), once (.release (.var 30)), once (.readV (.var 1)) (some 41)]
  funs := [work]

/-- The public contracts of the tasks. -/
def terms : Roll := [(12, setting)]

/-- The functions, with these contracts. -/
def hires : List (Hire []) := [{ F := work, K := setting }]

/-- The roles of the contract at the launch: `y`, the access `d` that its creator keeps, and the fresh `Modify` that replaces the reservation; and the content of `z`. -/
def front (n : Nat) : Front where
  shape := [(none, 0), (none, 0), (none, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [3, 6], iq := [0], codes := [(50, n)] }] }

/-! ## The acceptance -/

/-- The task keeps its contract, for every use that its precondition allows. -/
theorem work_holds : ∀ x ∈ hires, x.Holds := by decide +kernel

/-- Two contents of `z`, for the same contract. -/
abbrev Tried (n : Nat) : Prop := n = 7 ∨ n = 9

theorem entry_weaves {n : Nat} (hn : Tried n) : (front n).Weaves (program n) terms := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem program_formed (n : Nat) : InitContract (program n) := init_of rfl fun _ => rfl

theorem program_sited (n : Nat) : (program n).Sited := by
  have hb : (program n).sigs 12 = some work.sig := congrArg (Option.map Func.sig) (resolves (P := program n) (F := work) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited (program n).sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .launch hb (by decide) (by decide) (silent_sited rfl)
  · cases List.mem_singleton.1 hg; exact .seq ops ops

/-- **The program is accepted with its concurrent terms** (B1.7; B7.1; B7.35), on both machines: every interleaving of the entry and of the task is covered. -/
theorem loan_accepted {n : Nat} (hn : Tried n) (m : Mach) : SafeConcurrent (concert terms) (fun ρ => Woven.weaving (entryWeave terms m ρ)) (Ext.empty Θf) m (program n) :=
  Front.concurrent (E := front n) work_holds (program_formed n) (program_sited n) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ (entry_weaves hn) (Loom.simple.drawn rfl (entry_weaves hn).2.1.1)

theorem loan_safe {n : Nat} (hn : Tried n) (m : Mach) (ρ : Roster) : SafeAccepted (Woven.weaving (entryWeave terms m ρ)) (Ext.empty Θf) m (program n) := (loan_accepted hn m).accepted ρ

theorem loan_grounded {n : Nat} (hn : Tried n) : (program n).Grounded := by
  rcases hn with rfl | rfl <;> exact front_grounded (names := names) (fun _ => rfl) (by decide) (n := 3) (m := 3) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## Executions -/

/-- The entry writes `w` while the task has done nothing yet; it waits for its end, ends `d`, and reads what the task has received. -/
theorem loan_runs (m : Mach) : Realized (reference _) (program 7) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)), (0, .did (.release 5)),
      (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 1 [6] [(7, 1)]), (0, .did (.release 7)), (0, .did (.write 2 2 [3])), (1, .did (.write 8 3 [0])), (1, .did (.read 9 4)), (1, .did (.write 6 0 [7])), (1, .finish), (0, .join 1),
      (0, .did (.release 3)), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted (program_formed _) [(0, 46, 0), (1, 12, 0), (0, 8, 0)] ?_ ?_ <;> decide +kernel

/-- The task has ended before its creator goes on. -/
theorem loan_overtaken (m : Mach) : Realized (reference _) (program 7) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)), (0, .did (.release 5)),
      (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 1 [6] [(7, 1)]), (0, .did (.release 7)), (1, .did (.write 8 3 [0])), (1, .did (.read 9 4)), (1, .did (.write 6 0 [7])), (1, .finish), (0, .did (.write 2 2 [3])), (0, .join 1),
      (0, .did (.release 3)), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted (program_formed _) [(0, 40, 0), (1, 12, 0), (0, 14, 0)] ?_ ?_ <;> decide +kernel

/-- With another content, the same contract gives another result. -/
theorem loan_other (m : Mach) : Realized (reference _) (program 9) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [9])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)), (0, .did (.release 5)),
      (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 1 [6] [(7, 1)]), (0, .did (.release 7)), (0, .did (.write 2 2 [3])), (1, .did (.write 8 3 [0])), (1, .did (.read 9 4)), (1, .did (.write 6 0 [9])), (1, .finish), (0, .join 1),
      (0, .did (.release 3)), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [9]) := by
  refine charted (program_formed _) [(0, 46, 0), (1, 12, 0), (0, 8, 0)] ?_ ?_ <;> decide +kernel

/-- **The witness of `z` is that of the rule R2** (B7.3; B7.6): where the operands are resolved, the created context will not reach `z`. -/
theorem loan_ruled (m : Mach) : Strolled (program 7) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe))] fun σ => launching.Ruled work.sig σ.st.S [1] [] [[0]] fun i => if i = 1 then some 1 else none := by
  refine strolled [(0, 20)] ?_
  decide +kernel

/-! ### Two uses of the contract -/

/-- The state before the creation, where the content of `z` is 7. -/
theorem loan_ready (m : Mach) : Strolled (program 7) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)), (0, .did (.release 5)),
      (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify))] fun σ => launchedBy (program 7) σ 0 = some (12, [(0, .desig 6 0), (1, .desig 7 1)]) ∧ σ.st.V 1 = some 7 := by
  refine strolled [(0, 36)] ?_
  decide +kernel

/-- The state before the creation, where the content of `z` is 9. -/
theorem loan_ready_other (m : Mach) : Strolled (program 9) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [9])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)), (0, .did (.release 5)),
      (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify))] fun σ => launchedBy (program 9) σ 0 = some (12, [(0, .desig 6 0), (1, .desig 7 1)]) ∧ σ.st.V 1 = some 9 := by
  refine strolled [(0, 36)] ?_
  decide +kernel

/-- **The precondition of the contract has distinct uses** (B7.1; B7.3): the same operands, on states where the transferred value has distinct contents. -/
theorem loan_uses : ∃ t st t' st', setting.Enlisted [] (setting.sense t st) 0 t st ∧ setting.Enlisted [] (setting.sense t' st') 0 t' st' ∧ st.V 1 = some 7 ∧ st'.V 1 = some 9 := by
  obtain ⟨t, st, h₁, -, h₂⟩ := used (loan_accepted (.inl rfl) .typed) (ψ := fun st => st.V 1 = some 7) (c := 0) (f := 12) (loan_ready .typed) (K := setting) rfl
  obtain ⟨t', st', h₁', -, h₂'⟩ := used (loan_accepted (.inr rfl) .typed) (ψ := fun st => st.V 1 = some 9) (c := 0) (f := 12) (loan_ready_other .typed) (K := setting) rfl
  exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩

/-! ## The same launch beside a context that was there before (B1-R09) -/

def beside : Launch Θf Empty where
  site := { fn := .code 10, site := 2, args := [{ param := 0, opd := .var 4, held := 25, taken := 26 }] }
  task := 27

def names₂ : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 3 3)]

/-- Another task lives before the C5, and can act before it as after it. -/
def crossed : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (none, 0)]
  entryEnv := Roles.look names₂
  entry := chained [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 7)), once (.write (.var 4) (datum 2)), once (.derive (.var 1) .modify) (some 30), beside.plan Launched.set.sig, launching.plan work.sig, once (.write (.var 3) (datum 3)), once (.join (.var 22)), once (.release (.var 30)),
    once (.readV (.var 1)) (some 41), once (.join (.var 27))]
  funs := [work, Launched.set]

/-- The public contracts of the tasks. -/
def terms₂ : Roll := [(12, setting), (10, Launched.setting)]

/-- The functions, with these contracts. -/
def hires₂ : List (Hire []) := [{ F := work, K := setting }, { F := Launched.set, K := Launched.setting }]

def front₂ : Front where
  shape := [(none, 0), (none, 0), (none, 0), (none, 0)]
  names := names₂
  sheet := { hints := [{ site := 1, case := 0, ia := [4, 9], iq := [0], codes := [(50, 7)] }, { site := 2, case := 0, ia := [3, 6], iq := [3], codes := [] }] }

theorem both_hold : ∀ x ∈ hires₂, x.Holds := by decide +kernel

theorem crossed_weaves : front₂.Weaves crossed terms₂ := by decide +kernel

theorem crossed_formed : InitContract crossed := init_of rfl fun _ => rfl

theorem crossed_sited : crossed.Sited := by
  have h₁ : crossed.sigs 12 = some work.sig := congrArg (Option.map Func.sig) (resolves (P := crossed) (F := work) rfl (by decide +kernel))
  have h₂ : crossed.sigs 10 = some Launched.set.sig := congrArg (Option.map Func.sig) (resolves (P := crossed) (F := Launched.set) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited crossed.sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .launch h₁ (by decide) (by decide) (silent_sited rfl) | exact .launch h₂ (by decide) (by decide) (silent_sited rfl)
  · simp only [crossed, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact .seq ops ops
    · exact ops

/-- **The variant is accepted too** (B1.7; B7.1), on both machines. -/
theorem crossed_accepted (m : Mach) : SafeConcurrent (concert terms₂) (fun ρ => Woven.weaving (entryWeave terms₂ m ρ)) (Ext.empty Θf) m crossed :=
  Front.concurrent (E := front₂) both_hold crossed_formed crossed_sited ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ crossed_weaves (Loom.simple.drawn rfl crossed_weaves.2.1.1)

theorem crossed_grounded : crossed.Grounded :=
  front_grounded (names := names₂) (fun _ => rfl) (by decide) (n := 4) (m := 4) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- The neighbour acts before the C5 that moves the content. -/
theorem crossed_before (m : Mach) : Realized (reference _) crossed m [(0, .did (.enter [] 4)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.write 3 3 [2])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 3 .observe)), (0, .did (.release 5)), (0, .did (.derive 3 3 .modify)), (0, .launch 1 [6] []),
      (1, .did (.write 7 4 [0])), (1, .did (.write 6 3 [7])), (1, .finish), (0, .did (.derive 4 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 4 0 .modify)), (0, .did (.derive 1 1 .modify)),
      (0, .launch 2 [10] [(11, 1)]), (0, .did (.release 11)), (0, .did (.write 2 2 [3])), (2, .did (.write 12 5 [0])), (2, .did (.read 13 6)), (2, .did (.write 10 0 [7])), (2, .finish), (0, .join 2), (0, .did (.release 4)), (0, .did (.read 0 0)), (0, .join 1),
      (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted crossed_formed [(0, 29, 0), (1, 9, 0), (0, 38, 0), (2, 12, 0), (0, 11, 0)] ?_ ?_ <;> decide +kernel

/-- It acts after the C5, and after the read of the content that has moved. -/
theorem crossed_after (m : Mach) : Realized (reference _) crossed m [(0, .did (.enter [] 4)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.write 3 3 [2])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 3 .observe)), (0, .did (.release 5)), (0, .did (.derive 3 3 .modify)), (0, .launch 1 [6] []),
      (0, .did (.derive 4 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 4 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 2 [10] [(11, 1)]), (0, .did (.release 11)),
      (0, .did (.write 2 2 [3])), (2, .did (.write 12 5 [0])), (2, .did (.read 13 6)), (2, .did (.write 10 0 [7])), (2, .finish), (1, .did (.write 7 4 [0])), (1, .did (.write 6 3 [7])), (1, .finish), (0, .join 2), (0, .did (.release 4)), (0, .did (.read 0 0)),
      (0, .join 1), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted crossed_formed [(0, 67, 0), (2, 12, 0), (1, 9, 0), (0, 11, 0)] ?_ ?_ <;> decide +kernel

/-! ### The control: a tolerance that admits the loss of a content alone -/

/-- The state where all the contents are lost, and nothing else. -/
def erased (s : Shared) : Shared := { s with V := fun _ => none }

/-- An ordinary read needs the content of its place (B1.4.6–8; B3.9.1). -/
theorem erased_refused {c a q l : Nat} {s : Shared} (hl : l ∈ region s.S q) : ¬ Legal c (.readV a q : Demand Θf) (erased s) := fun h => (h.2.2.2.2.2 l hl (ordinaryF l) : OptP (none : Option Nat) _ False)

/-- What is asked of the state where the task is about to read the content that it has received. -/
def Reading (S : SC) (a q : Nat) : Prop := q ∈ region S q ∧ isLeaf S.P q ∧ q < S.P.length ∧ ¬ Ours S 0 (.place q) ∧ ¬ HasRight (S.view 0) .modify q ∧ S.C.length = 2 ∧ (S.view 1).ExercisableAt a .modify

instance (S : SC) (a q : Nat) : Decidable (Reading S a q) := by unfold Reading Ours; infer_instance

/-- **The loss of the content alone is not one that the contract tolerates, and the read would not survive it** (B1-R09; B7.1; B7.2.2): at the state where the task is about to read what the C5 has brought, no step of another context that touches its own things only gives this state; and there the read is refused. So a tolerance that would allow it makes the facts of the task unstable. -/
theorem erased_excluded {s : Shared} {a q : Nat} (h : Reading s.S a q) (hv : s.V q ≠ none) : ¬ Legal 1 (.readV a q : Demand Θf) (erased s) ∧ ∀ b L Y, b ≠ 1 → ¬ Aside b L Y s (erased s) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := h
  refine ⟨erased_refused h₁, fun b L Y hb hA => ?_⟩
  -- the only other context is the creator
  have only : ∀ {b}, b < s.S.C.length → b ≠ 1 → b = 0 := fun h hb => by omega
  have hL : q ∉ L := fun hq => by
    have hr := hA.lents q hq
    have : b < s.S.C.length := Nat.lt_of_not_le fun hle => by
      have : OptP (s.S.C[b]?) _ False := SC.live_of_hasRight hr
      rw [List.getElem?_eq_none hle] at this; exact this
    cases only this hb
    exact h₅ hr
  have hO : ¬ Ours s.S b (.place q) := fun ⟨f, hf, e⟩ => by
    have : b < s.S.C.length := Nat.lt_of_not_le fun hle => by unfold SC.stk at hf; rw [List.getElem?_eq_none hle] at hf; cases hf
    cases only this hb
    exact h₄ ⟨f, hf, e⟩
  exact hv ((hA.cells q h₃ hO).2.2 h₂ |>.2.2 hL).2.symm

/-- The state of `erased_excluded` is reached: the task has initialized its provider, and reads next the content that has moved. -/
theorem loan_reads (m : Mach) : Strolled (program 7) m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)), (0, .did (.release 5)),
      (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 1 [6] [(7, 1)]), (0, .did (.release 7)), (0, .did (.write 2 2 [3])), (1, .did (.write 8 3 [0]))] fun σ => Reading σ.st.S 9 4 ∧ σ.st.V 4 = some 7 ∧ (stroll (program 7) .typed (rounds [(1, 6)]) σ []).map (·.1) = some [(1, .did (.read 9 4))] := by
  refine strolled [(0, 46), (1, 3)] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Loaned
