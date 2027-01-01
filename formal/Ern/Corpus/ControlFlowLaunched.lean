import Ern.Corpus.ControlFlowManned
import Ern.Corpus.ControlFlowScenes
import Ern.Corpus.ControlFlowCharted

/-!
# Control flow corpus: a task that writes through a `Modify` access (test module)

`let mut y = 5; let mut z; let k = launch set(&mut y); z = 3; join k; y`: the entry reserves `y`, replaces its reservation after the boundary, creates the context by C4, writes elsewhere while it lives, observes its end and reads what its contract leaves.

* `setting`: the public contract of the task, fixed before its body: it receives `Modify` on one place, tolerates each step of the others that touches their own things only, and leaves 7 there;
* `launch_accepted`: the program is accepted with its concurrent terms, on both machines; `launch_safe`: its entry and its task are, for each family of created contexts; `launch_grounded`;
* `launch_runs`, `launch_overtaken`: two executions, where the task runs after the write of its creator, or before it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Launched

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## The public contract -/

/-- One place of the creator, with a yielded `Modify` that derives from its owner. -/
def lent : Pat where
  ext := 1
  A := [foreign, ⟨.modify, some 0, [0], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩]
  I := [.init]
  D := [[]]
  dead := [false]
  solo := false

/-- **The contract of the task** (B7.1; B6.15.2): any initialized content before, 7 after the C7. -/
def setting : Errand where
  sig := { params := [⟨.modify, leaf⟩] }
  q := lent
  V := [none]
  t := ⟨[(0, .desig 1 0)], [], none⟩
  who := [(0, true), (0, false)]
  sites := [(0, 0)]
  eff := [0]
  V' := [some 7]
  needs := [(0, .modify)]

/-! ## The program -/

def set : Func Θf Empty where
  name := 10
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 7))

/-- The launch of `set(&mut y)`, whose identity is bound to 22 (B7.3). -/
def launching : Launch Θf Empty where
  site := { fn := .code 10, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }] }
  task := 22

def names : Names := [(1, .desig 0 0), (2, .desig 1 1)]

def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look names
  entry := chained [once (.write (.var 1) (datum 5)), launching.plan set.sig, once (.write (.var 2) (datum 3)), once (.join (.var 22)), once (.readV (.var 1)) (some 41)]
  funs := [set]

/-- The public contracts of the tasks. -/
def terms : Roll := [(10, setting)]

/-- The functions, with these contracts. -/
def hires : List (Hire []) := [{ F := set, K := setting }]

/-- The roles of the contract at the launch: `y`, its owner, and the fresh `Modify` that replaces the reservation. -/
def front : Front where
  shape := [(none, 0), (none, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [0, 3], iq := [0], codes := [] }] }

/-! ## The acceptance -/

/-- The task keeps its contract, for every use that its precondition allows. -/
theorem set_holds : ∀ x ∈ hires, x.Holds := by decide +kernel

theorem program_formed : InitContract program := init_of rfl fun _ => rfl

theorem program_sited : program.Sited := by
  have hb : program.sigs 10 = some set.sig := congrArg (Option.map Func.sig) (resolves (P := program) (F := set) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited program.sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ops
    · exact .launch hb (by decide) (by decide) (silent_sited rfl)
    · exact ops
    · exact ops
    · exact ops
  · cases List.mem_singleton.1 hg; exact ops

theorem entry_weaves : front.Weaves program terms := by decide +kernel

/-- **The program is accepted with its concurrent terms** (B1.7; B7.1), on both machines: every interleaving of the entry and of the task is covered. -/
theorem launch_accepted (m : Mach) : SafeConcurrent (concert terms) (fun ρ => Woven.weaving (entryWeave terms m ρ)) (Ext.empty Θf) m program :=
  Front.concurrent (E := front) set_holds program_formed program_sited ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_weaves (Loom.simple.drawn rfl entry_weaves.2.1.1)

theorem launch_safe (m : Mach) (ρ : Roster) : SafeAccepted (Woven.weaving (entryWeave terms m ρ)) (Ext.empty Θf) m program := (launch_accepted m).accepted ρ

theorem launch_grounded : program.Grounded :=
  front_grounded (names := names) (fun _ => rfl) (by decide) (n := 2) (m := 2) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## Two executions -/

/-- The entry writes `z` while the task has done nothing yet; it waits for its end, and reads 7. -/
theorem launch_runs (m : Mach) : Realized (reference _) program m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [3] []), (0, .did (.write 1 1 [3])),
      (1, .did (.write 4 2 [0])), (1, .did (.write 3 0 [7])), (1, .finish), (0, .join 1), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted program_formed [(0, 26, 0), (1, 9, 0), (0, 5, 0)] ?_ ?_ <;> decide +kernel

/-- The task has ended before its creator goes on. -/
theorem launch_overtaken (m : Mach) : Realized (reference _) program m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [3] []),
      (1, .did (.write 4 2 [0])), (1, .did (.write 3 0 [7])), (1, .finish), (0, .did (.write 1 1 [3])), (0, .join 1), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted program_formed [(0, 23, 0), (1, 9, 0), (0, 8, 0)] ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Launched
