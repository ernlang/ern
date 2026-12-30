import Ern.Corpus.ControlFlowDoubled
import Ern.Corpus.ControlFlowCharted

/-!
# Control flow corpus: two tasks that mark one word (test module)

C-ECS, the alternative of an `Atomic` word (D.8.3, point 3; S2 C35–C42). Two tasks have one word by observation, each with marks of its own.

* `joined_marks`: each task adds its marks by one RMW, which is legal, and whose contract is the union on masks without a common mark (`union_contract`); in the two orders the word is `1111`;
* `lost_marks`: each task reads the word, computes the union and stores it. Each request is legal and there is no race, but the two reads can come before the two stores: the second store is computed on a stale value, and the marks of one task are lost.

These are executions, with their events. No acceptance by terms is claimed here: the contracts of the tasks of `Ern.Corpus.ControlFlowErrand` say nothing of the value of an `Atomic` leaf. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Words

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-- The word is `Atomic` (S2 C35). -/
abbrev Φw : List Nat := [0]

/-- **The contract of the modification** (B1.4.8): on masks without a common mark, the sum that the RMW stores is the union. -/
theorem union_contract : (Θo Φw).modDom () [.data [3]] ∧ (Θo Φw).modDom () [.data [12]] ∧
    ((Θo Φw).modFn () [.data [3]] 0 = 0 ||| 3 ∧ (Θo Φw).modFn () [.data [12]] 3 = 3 ||| 12 ∧ (Θo Φw).modFn () [.data [12]] 0 = 0 ||| 12 ∧ (Θo Φw).modFn () [.data [3]] 12 = 12 ||| 3) ∧ 3 ||| 12 = 0b1111 :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by decide +kernel⟩

/-- The marks of a task: by one RMW, or by a load and a store. -/
def marking (once_ : Bool) (n bits : Nat) : Func (Θo Φw) Empty where
  name := n
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := if once_ then once (.rmw (.var 10) .acqRel () [datum bits]) (some 11) else series [once (.observe (.var 10) .acquire) (some 11), once (.pure .plus [.var 11, datum bits]) (some 12), once (.store (.var 10) (some .release) (.var 12))]

/-- The launch of the task number `i`. -/
def sending (i : Nat) : Launch (Θo Φw) Empty := { site := { fn := .code (71 + i), site := 1 + i, args := [{ param := 0, opd := .var 1, held := 20 + 10 * i, taken := 21 + 10 * i }] }, task := 40 + i }

/-- The word is 0; two tasks mark it; the entry observes the two ends, then reads the word. -/
def program (once_ : Bool) : Program (Θo Φw) Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0)]
  entry := series [once (.write (.var 1) (datum 0)), (sending 0).plan (marking once_ 71 3).sig, (sending 1).plan (marking once_ 72 12).sig, once (.join (.var 40)), once (.join (.var 41)), once (.observe (.var 1) .acquire) (some 50)]
  funs := [marking once_ 71 3, marking once_ 72 12]

/-- The two launches of the entry. -/
def opened : List (Nat × Stride) := [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [0])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [1] []), (0, .did (.derive 0 0 .observe)), (0, .launch 2 [3] [])]

/-- The end of the entry, which reads `v`. -/
def closed (v : Nat) : List (Nat × Stride) := [(0, .join 1), (0, .join 2), (0, .see 0 v), (0, .did .exit)]

/-- What a task does with one RMW, which is listed as `other`. -/
def updated (c a p : Nat) : List (Nat × Stride) := [(c, .did (.write a p [0])), (c, .did .other), (c, .finish)]

/-- **The union by an RMW** (S2 C35, C38–C40): in the order of the launches, and in the other one, the entry reads `1111`. Each RMW reads the last value, and the two operations are atomic, so they make no race. -/
theorem joined_marks (m : Mach) : Realized (reference _) (program true) m (opened ++ updated 1 2 1 ++ updated 2 4 2 ++ closed 15) (fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 50 = some (.data [15])) ∧
    Realized (reference _) (program true) m (opened ++ updated 2 4 2 ++ updated 1 2 1 ++ closed 15) (fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 50 = some (.data [15])) := by
  constructor
  · refine charted (init_of rfl fun _ => rfl) [(0, 29, 0), (1, 9, 0), (2, 9, 3), (0, 8, 15)] ?_ ?_ <;> decide +kernel
  · refine charted (init_of rfl fun _ => rfl) [(0, 29, 0), (2, 9, 0), (1, 9, 12), (0, 8, 15)] ?_ ?_ <;> decide +kernel

/-- **A lost update** (D.8.3, point 3): the two loads read 0 before the two stores. Each request is legal, each load reads the last value, and there is no race; the entry reads `0011`: the marks of the second task are lost. -/
theorem lost_marks (m : Mach) : Realized (reference _) (program false) m (opened ++ [(1, .did (.write 2 1 [0])), (1, .see 0 0), (2, .did (.write 4 2 [0])), (2, .see 0 0), (2, .store 0 [12]), (2, .finish), (1, .store 0 [3]), (1, .finish)] ++ closed 3) fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 50 = some (.data [3]) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 29, 0), (1, 10, 0), (2, 15, 0), (1, 5, 0), (0, 8, 3)] ?_ ?_ <;> decide +kernel

/-- The same program without this interleaving: the second task reads what the first one has stored, and the entry reads the union. -/
theorem kept_marks (m : Mach) : Realized (reference _) (program false) m (opened ++ [(1, .did (.write 2 1 [0])), (1, .see 0 0), (1, .store 0 [3]), (1, .finish), (2, .did (.write 4 2 [0])), (2, .see 0 3), (2, .store 0 [15]), (2, .finish)] ++ closed 15) fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 50 = some (.data [15]) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 29, 0), (1, 15, 0), (2, 15, 3), (0, 8, 15)] ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Words
