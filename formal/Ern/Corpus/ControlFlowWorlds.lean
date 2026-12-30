import Ern.Corpus.ControlFlowDoubled

/-!
# Control flow corpus: a batch on the rows of a world (test module)

The row C-ECS of C.1 and its composite control (D.8.3, points 3 and 4; S1 §61, O2.3; S2 C4, C7, C8, C35–C42, C46–C47, C50–C51; B7.26–29; B7.34–35). The column `P` of five rows is 0, `V` is `[1, 2, 3, 4, 5]`, and there are four flags in a word. The blocks are those of `Doubled`: `[0,2)`, `[2,4)` and `[4,5)`; the two first ones have the word 0 in common.

* Each task has the column `V` by observation, its block, and a private report, with a mask and a log of one record. It adds, it marks, and it records last: a log that is 0 is not complete. It changes no structure: a command is a record, and the entry applies it.
* The three completions are observed, then the retained accesses end: no access of a task is left. Each block whose log is not complete is marked entirely; the masks are added in the words; the commands are applied, in the order of the logs, only when the three logs are complete.
* Before each command the entity is resolved again: its generation, then its location. A migration changes the location, an end changes the generation.

This module has the program, its contracts and what is common to its instances: the acceptance is in `ControlFlowWorldsKept` and `ControlFlowWorldsBroken`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled

/-! ## The public contracts of the tasks -/

/-- The column `V` of five leaves, a block of two rows of `P`, and a report: a mask, and a log of one record. -/
def rowsTeam : Pat where
  ext := 3
  A := [foreign, foreign, foreign, ⟨.observe, some 0, [1, 2, 3, 4, 5], .frame 1, true⟩, ⟨.modify, some 1, [7, 8], .frame 1, true⟩, ⟨.modify, some 2, [10, 11], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 6, .frame 0, 0⟩, ⟨some 6, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 9, .frame 0, 0⟩, ⟨some 9, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init, .init, .init, .uninit, .init, .init, .uninit, .init, .init]
  D := [[], [], [], [], [], [], [], [], [], [], [], []]
  dead := [false, false, false, false, false, false, false, false, false, false, false, false]
  solo := false

/-- The same, with a block of one row. -/
def rowTeam : Pat where
  ext := 3
  A := [foreign, foreign, foreign, ⟨.observe, some 0, [1, 2, 3, 4, 5], .frame 1, true⟩, ⟨.modify, some 1, [6], .frame 1, true⟩, ⟨.modify, some 2, [8, 9], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 7, .frame 0, 0⟩, ⟨some 7, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init, .init, .init, .init, .uninit, .init, .init]
  D := [[], [], [], [], [], [], [], [], [], []]
  dead := [false, false, false, false, false, false, false, false, false, false]
  solo := false

/-- **The contract of a task on two rows, from the row `i`** (B7.1; B7.35): it adds `V` to `P` on these rows, marks them in its mask by `bits`, and records the command `kind` last: a log that is 0 is not complete. -/
def adding (i bits kind : Nat) : Errand where
  sig := { params := [⟨.observe, five⟩, ⟨.modify, twin⟩, ⟨.modify, twin⟩] }
  q := rowsTeam
  V := [none, some 1, some 2, some 3, some 4, some 5, none, some 0, some 0, none, some 0, some 0]
  t := ⟨[(0, .desig 3 0), (1, .desig 4 6), (2, .desig 5 9)], [], none⟩
  who := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]
  sites := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
  codes := []
  eff := [7, 8, 10, 11]
  V' := [none, none, none, none, none, none, none, some i, some (i + 1), none, some bits, some kind]
  needs := [(1, .observe), (2, .observe), (3, .observe), (4, .observe), (5, .observe), (7, .modify), (8, .modify), (10, .modify), (11, .modify)]
  flags := []
  near := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (6, 1), (6, 2), (9, 1), (9, 2)]

/-- **The contract of the task on the last row.** -/
def closing₁ (kind : Nat) : Errand where
  sig := { params := [⟨.observe, five⟩, ⟨.modify, leaf⟩, ⟨.modify, twin⟩] }
  q := rowTeam
  V := [none, some 1, some 2, some 3, some 4, some 5, some 0, none, some 0, some 0]
  t := ⟨[(0, .desig 3 0), (1, .desig 4 6), (2, .desig 5 7)], [], none⟩
  who := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]
  sites := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (2, 0), (2, 1), (2, 2)]
  codes := []
  eff := [6, 8, 9]
  V' := [none, none, none, none, none, none, some 5, none, some 1, some kind]
  needs := [(1, .observe), (2, .observe), (3, .observe), (4, .observe), (5, .observe), (6, .modify), (8, .modify), (9, .modify)]
  flags := []
  near := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (7, 1), (7, 2)]

/-- **The contract of a task that fails after a write and before it marks** (B5.6.4): the first row `i` is written; the second one, the mask and the log are as before. -/
def faulty (i : Nat) : Errand where
  sig := { params := [⟨.observe, five⟩, ⟨.modify, twin⟩, ⟨.modify, twin⟩] }
  q := rowsTeam
  V := [none, some 1, some 2, some 3, some 4, some 5, none, some 0, some 0, none, some 0, some 0]
  t := ⟨[(0, .desig 3 0), (1, .desig 4 6), (2, .desig 5 9)], [], none⟩
  who := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]
  sites := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
  codes := []
  eff := [7, 8, 10, 11]
  V' := [none, none, none, none, none, none, none, some i, some 0, none, some 0, some 0]
  needs := [(1, .observe), (2, .observe), (3, .observe), (4, .observe), (5, .observe), (7, .modify), (8, .modify), (10, .modify), (11, .modify)]
  flags := []
  near := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (6, 1), (6, 2), (9, 1), (9, 2)]

/-- **The contract of a task whose log is full**: its rows and its mask are those of a success, the second command is refused, and the task withdraws its record: the log is 0. -/
def spilling (i bits : Nat) : Errand where
  sig := { params := [⟨.observe, five⟩, ⟨.modify, twin⟩, ⟨.modify, twin⟩] }
  q := rowsTeam
  V := [none, some 1, some 2, some 3, some 4, some 5, none, some 0, some 0, none, some 0, some 0]
  t := ⟨[(0, .desig 3 0), (1, .desig 4 6), (2, .desig 5 9)], [], none⟩
  who := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]
  sites := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
  codes := []
  eff := [7, 8, 10, 11]
  V' := [none, none, none, none, none, none, none, some i, some (i + 1), none, some bits, some 0]
  needs := [(1, .observe), (2, .observe), (3, .observe), (4, .observe), (5, .observe), (7, .modify), (8, .modify), (10, .modify), (11, .modify)]
  flags := []
  near := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (6, 1), (6, 2), (9, 1), (9, 2)]

/-! ## The tasks -/

section
variable {Φ : List Nat}

abbrev WorkOn (Φ : List Nat) := List (Plan (Θo Φ) Empty)
abbrev Work := WorkOn Φ₀

/-- The row of the block in `b` receives its value and the leaf `i` of `V` (B1.4.6). -/
def addRow (b : Opd) (i : Nat) : WorkOn Φ := [once (.readV b) (some 30), once (.pure (.field i) [.var 10]) (some 31), once (.readV (.var 31)) (some 32), once (.pure .plus [.var 30, .var 32]) (some 33), once (.write b (.var 33))]

/-- The marks `bits` are added to the word `w`, where they are not yet. -/
def markRows (w : Opd) (bits : Nat) : WorkOn Φ := [once (.readV w) (some 34), once (.pure .plus [.var 34, datum bits]) (some 35), once (.write w (.var 35))]

/-- A command `kind` for the entity 0: it is recorded if the log, whose capacity is one record, is empty; else the task goes to `full`. -/
def record (kind : Nat) (full : Plan (Θo Φ) Empty) : WorkOn Φ := [once (.readV (.var 24)) (some 37), once (.pure .isZero [.var 37]) (some 38), .cond (.var 38) (once (.write (.var 24) (datum kind))) full]

/-- The leaves of a block of two rows. -/
def leaves₂ : WorkOn Φ := [once (.pure (.field 1) [.var 11]) (some 21), once (.pure (.field 2) [.var 11]) (some 22)]

/-- The mask and the log of the report. -/
def cells : WorkOn Φ := [once (.pure (.field 1) [.var 12]) (some 23), once (.pure (.field 2) [.var 12]) (some 24)]

/-- The task on the two rows from the row `i`, with its marks and its command. -/
def rowsOf (i bits kind : Nat) : Func (Θo Φ) Empty where
  name := 60 + i
  sig := (adding i bits kind).sig
  schema := { params := [10, 11, 12] }
  body := series (leaves₂ ++ cells ++ addRow (.var 21) i ++ addRow (.var 22) (i + 1) ++ markRows (.var 23) bits ++ record kind .skip)

/-- The task on the last row. -/
def rowOf (kind : Nat) : Func (Θo Φ) Empty where
  name := 65
  sig := (closing₁ kind).sig
  schema := { params := [10, 11, 12] }
  body := series (cells ++ addRow (.var 11) 5 ++ markRows (.var 23) 1 ++ record kind .skip)

/-- The task that fails after its first write: it marks nothing and records nothing. -/
def faultyOf (i : Nat) : Func (Θo Φ) Empty where
  name := 60 + i
  sig := (faulty i).sig
  schema := { params := [10, 11, 12] }
  body := series (leaves₂ ++ addRow (.var 21) i)

/-- The task that has two commands for one record: the second one finds the log full, and the task withdraws the first one, so that the log is not taken for a complete one. -/
def spillingOf (i bits kind : Nat) : Func (Θo Φ) Empty where
  name := 60 + i
  sig := (spilling i bits).sig
  schema := { params := [10, 11, 12] }
  body := series (leaves₂ ++ cells ++ addRow (.var 21) i ++ addRow (.var 22) (i + 1) ++ markRows (.var 23) bits ++ record kind .skip ++ record kind (once (.write (.var 24) (datum 0))))

/-! ## The world and its commands -/

/-- The places of the entry: the column `V`; the world `W`, with the column `P` in its three blocks, a second table `Q` of one row, and the two words of flags; the three reports, each with a mask and a log; the location in `W` of the entity 0, and its generation. -/
def shape₆ : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0), (none, 0), (some 6, 0), (some 7, 0), (some 8, 0), (some 8, 0), (some 7, 0), (some 11, 0), (some 11, 0), (some 7, 0), (some 6, 0), (some 6, 0), (some 16, 0), (some 16, 0), (none, 0), (some 19, 0), (some 19, 0), (none, 0), (some 22, 0), (some 22, 0), (none, 0), (some 25, 0), (some 25, 0), (none, 0), (none, 0)]

/-- The bindings: each storage, then its parts. -/
def names₆ : Names := [(1, .desig 0 0), (61, .desig 0 1), (62, .desig 0 2), (63, .desig 0 3), (64, .desig 0 4), (65, .desig 0 5), (2, .desig 1 6), (3, .desig 1 7), (30, .desig 1 8), (31, .desig 1 11), (32, .desig 1 14), (40, .desig 1 9), (41, .desig 1 10), (42, .desig 1 12), (43, .desig 1 13), (4, .desig 1 15), (53, .desig 1 17), (54, .desig 1 18), (45, .desig 2 19), (5, .desig 2 20), (15, .desig 2 21), (46, .desig 3 22), (6, .desig 3 23), (16, .desig 3 24), (47, .desig 4 25), (7, .desig 4 26), (17, .desig 4 27), (8, .desig 5 28), (9, .desig 6 29)]

/-- The launch of the task number `i`: the column `V` by observation; the block, by a reborrow of the access `d_i` that the O2 has given; and the report. -/
def launching₆ (i : Nat) : Launch (Θo Φ) Empty where
  site := { fn := .code (61 + 2 * i), site := 1 + i, args := [{ param := 0, opd := .var 1, held := 140 + 10 * i, taken := 141 + 10 * i }, { param := 1, opd := .nth 33 i, held := 142 + 10 * i, taken := 143 + 10 * i }, { param := 2, opd := .var (45 + i), held := 144 + 10 * i, taken := 145 + 10 * i }] }
  task := 25 + i

def sigOf₆ (i : Nat) : Sig := if i = 2 then (closing₁ 0).sig else (adding 1 0 0).sig

/-- The deferred action that awaits the task number `i`. -/
def awaiting₆ (i : Nat) : ActDecl × Plan (Θo Φ) Empty := ({ site := 1 + i, prep := [(200 + i, .var (25 + i))], region := { id := 10 + i, region := true } }, once (.join (.var (200 + i))))
def acts₆ : List (ActDecl × Plan (Θo Φ₀) Empty) := [awaiting₆ 0, awaiting₆ 1, awaiting₆ 2]

/-- The scope of the launches of the tasks `is`: each published task is registered at once, and the closing awaits exactly those that exist. -/
def launches₆ (is : List Nat) : Plan (Θo Φ) Empty := .scope { id := 1, names := [25, 26, 27] } (series (is.flatMap fun i => [(launching₆ (Φ := Φ) i).sealed (sigOf₆ i), .register (awaiting₆ (Φ := Φ) i).1 (awaiting₆ (Φ := Φ) i).2]))

/-- All the marks of the block number `i`. -/
def whole₆ (i : Nat) : Nat := if i = 0 then 3 else if i = 1 then 12 else 1

/-- A block whose log is not complete: each of its rows can have been written, so all of them are marked (B5.6.4). -/
def repair (i : Nat) : WorkOn Φ := [once (.readV (.var (15 + i))) (some (300 + i)), .cond (.var (300 + i)) .skip (once (.write (.var (5 + i)) (datum (whole₆ i))))]

/-- The union of the masks, which have no common mark in a word: the sum. -/
def union₆ : WorkOn Φ := [once (.readV (.var 5)) (some 310), once (.readV (.var 6)) (some 311), once (.pure .plus [.var 310, .var 311]) (some 312), once (.write (.var 53) (.var 312)), once (.readV (.var 7)) (some 313), once (.write (.var 54) (.var 313))]

/-- The migration of the entity to `Q`, if it is still in `P`: its value is read where it is now, then its location is changed. -/
def migrate : WorkOn Φ := [once (.pure (.below 8) [.var 325]) (some 330), .cond (.var 330) (series [once (.pure (.at 12) [.var 2, .var 325]) (some 331), once (.readV (.var 331)) (some 332), once (.write (.var 4) (.var 332)), once (.write (.var 8) (datum 8))]) .skip]

/-- The end of the entity: the row where it is now takes the value 0 and can be used again; its generation changes, so each older name is stale. -/
def despawn : WorkOn Φ := [once (.pure (.at 12) [.var 2, .var 325]) (some 340), once (.write (.var 340) (datum 0)), once (.pure .plus [.var 323, datum 1]) (some 341), once (.write (.var 9) (.var 341))]

/-- The command of the log number `i`, if there is one (1, a migration; 2, an end). The entity is resolved again before each command: its generation first, which must be the one that the tasks have seen, 0; then its location. -/
def apply (i : Nat) : Plan (Θo Φ) Empty := .seq (once (.readV (.var (15 + i))) (some 320)) (.cond (.var 320) (series [once (.readV (.var 9)) (some 323), once (.pure .isZero [.var 323]) (some 326),
  .cond (.var 326) (series [once (.readV (.var 8)) (some 325), once (.pure (.below 2) [.var 320]) (some 327), .cond (.var 327) (series migrate) (series despawn)]) .skip]) .skip)

/-- The commands are applied when all the logs are complete only: an incomplete set of commands is left out. -/
def commands : List Nat → List Nat → Plan (Θo Φ) Empty
  | all, [] => series (all.map apply)
  | all, i :: is => .cond (.var (300 + i)) (commands all is) .skip

/-- The ends of the accesses that the O2 has given. -/
def giveBack₆ : WorkOn Φ := [0, 1, 2].map fun i => once (.release (.nth 33 i))

/-- The initial world: `P` is 0, `V` is `[1, 2, 3, 4, 5]`, no flag is up, and the entity 0 is in the first row of `P`, with the generation 0. -/
def initial₆ : WorkOn Φ := ([1, 2, 3, 4, 5].map fun i => once (.write (.var (60 + i)) (datum i))) ++ [once (.write (.var 8) (datum 2))] ++ [40, 41, 42, 43, 32, 4, 53, 54, 5, 6, 7, 15, 16, 17, 9].map fun y => once (.write (.var y) (datum 0))

/-- The O2 of the column `P` between its three blocks (S1 §61). -/
def dividing₆ : Plan (Θo Φ) Empty := once (.split (.var 3) [[.var 30], [.var 31], [.var 32]]) (some 33)

end

/-- The entry with the functions `Fs`. -/
def world (Fs : List (Func (Θo Φ₀) Empty)) (ps : Work) : Program (Θo Φ₀) Empty where
  statics := []
  initV := fun _ => none
  locals := shape₆.at 0
  entryEnv := Roles.look names₆
  entry := series (initial₆ ++ ps)
  funs := Fs

/-- The batch, where the tasks `is` are launched, with private reports; then the repair, the union of the masks and the commands. -/
def rowsOn (is : List Nat) (Fs : List (Func (Θo Φ₀) Empty)) : Program (Θo Φ₀) Empty := world Fs ([dividing₆, launches₆ is] ++ giveBack₆ ++ repair 0 ++ repair 1 ++ repair 2 ++ union₆ ++ [commands [0, 1, 2] [0, 1, 2]])

/-- The batch with its three tasks. -/
def rows (Fs : List (Func (Θo Φ₀) Empty)) : Program (Θo Φ₀) Empty := rowsOn [0, 1, 2] Fs

/-- The roles of the contracts at the launches. -/
def front₆ : Front where
  shape := shape₆
  names := names₆
  sheet := { fuel := 100, hints := [0, 1, 2].map fun i => { site := 1 + i, case := 0, ia := [0, 7 + i, 2 + i, 10 + 5 * i, 13 + 5 * i, 14 + 5 * i], iq := [0, 1, 2, 3, 4, 5] ++ (if i = 2 then [14] else [8 + 3 * i, 9 + 3 * i, 10 + 3 * i]) ++ [19 + 3 * i, 20 + 3 * i, 21 + 3 * i], codes := [] } }

/-- The hires: the three successes; the failure of the second task after a write; and a full log. -/
def crew : List (Hire Φ₀) := [{ F := rowsOf 1 3 1, K := adding 1 3 1 }, { F := rowsOf 3 12 2, K := adding 3 12 2 }, { F := rowOf 1, K := closing₁ 1 }]
def crewFaulty : List (Hire Φ₀) := [{ F := rowsOf 1 3 1, K := adding 1 3 1 }, { F := faultyOf 3, K := faulty 3 }, { F := rowOf 1, K := closing₁ 1 }]
def crewSpilling : List (Hire Φ₀) := [{ F := rowsOf 1 3 1, K := adding 1 3 1 }, { F := spillingOf 3 12 2, K := spilling 3 12 }, { F := rowOf 1, K := closing₁ 1 }]

/-! ## The acceptance -/

/-- The public contracts of the tasks. -/
def roll₆ (l : List (Hire Φ₀)) : Roll := l.map fun h => (h.F.name, h.K)

/-- **The public contracts, without the functions** (B7.1; B8.4): a name and a contract for each task, in each of the three batches. -/
theorem roll_public : roll₆ crew = [(61, adding 1 3 1), (63, adding 3 12 2), (65, closing₁ 1)] ∧ roll₆ crewFaulty = [(61, adding 1 3 1), (63, faulty 3), (65, closing₁ 1)] ∧ roll₆ crewSpilling = [(61, adding 1 3 1), (63, spilling 3 12), (65, closing₁ 1)] := ⟨rfl, rfl, rfl⟩

/-- The three batches: the successes, a failure after a write, and a full log. -/
def tried₆ : List (List (Hire Φ₀)) := [crew, crewFaulty, crewSpilling]

/-- Each task keeps its contract. -/
theorem all_hold₆ : ∀ l ∈ tried₆, ∀ x ∈ l, x.Holds := by decide +kernel

theorem three_acts {q : ActDecl × Plan (Θo Φ₀) Empty → Prop} (h₀ : q (awaiting₆ 0)) (h₁ : q (awaiting₆ 1)) (h₂ : q (awaiting₆ 2)) : ∀ e ∈ acts₆, q e := fun e he => by
  rcases List.mem_cons.1 he with rfl | he
  · exact h₀
  · rcases List.mem_cons.1 he with rfl | he
    · exact h₁
    · cases List.mem_singleton.1 he; exact h₂

theorem entry_drawn₆ (l : List (Hire Φ₀)) : (front₆.loom (roll₆ l) acts₆).Drawn (rows (l.map (·.F))).entry :=
  ⟨Loom.lists_of (show ∀ e ∈ deferred (rows (l.map (·.F))).entry, _ from three_acts rfl rfl rfl), three_acts ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩⟩

theorem rows_formed (Fs : List (Func (Θo Φ₀) Empty)) (ps : Work) : InitContract (world Fs ps) := init_of rfl fun _ => rfl

theorem sites_formed₆ : ∀ i ∈ [0, 1, 2], (launching₆ (Φ := Φ₀) i).Formed (sigOf₆ i) ∧ Separate ((launching₆ (Φ := Φ₀) i).site.early (sigOf₆ i)) := by decide +kernel

/-- The scope of the launches comes from formed sites, for functions of these signatures (B4.4.1–2). -/
theorem launches_sited {σ : Nat → Option Sig} (hσ : ∀ i ∈ [0, 1, 2], σ (61 + 2 * i) = some (sigOf₆ i)) {is : List Nat} (his : ∀ i ∈ is, i ∈ [0, 1, 2]) : Sited σ (launches₆ (Φ := Φ₀) is) := .scope (series_sited fun p hp => by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨g₁, g₂⟩ := sites_formed₆ i (his i hi)
    refine .launched (hσ i (his i hi)) g₁ g₂ fun w hw => ?_
    have hw : w ∈ (launching₆ i).site.args := (List.mem_append.1 hw).resolve_right (by intro h; cases h)
    have : w.eval = .skip := by
      simp only [launching₆, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> rfl
    rw [this]; exact .skip
  · exact .register (.op .skip .skip))

theorem work_free {σ : Nat → Option Sig} {ps : Work} (h : ∀ p ∈ ps, p.CallFree) : ∀ p ∈ ps, Sited σ p := fun p hp => (h p hp).sited

theorem rows_sited {is : List Nat} (his : ∀ i ∈ is, i ∈ [0, 1, 2]) : ∀ l ∈ tried₆, (rowsOn is (l.map (·.F))).Sited := by
  have key : ∀ l ∈ tried₆, (∀ i ∈ [0, 1, 2], (world (l.map (·.F)) []).sigs (61 + 2 * i) = some (sigOf₆ i)) ∧ ∀ g ∈ l.map (·.F), g.body.CallFree := by decide +kernel
  intro l hl
  obtain ⟨h₁, h₂⟩ := key l hl
  refine ⟨series_sited fun p hp => ?_, fun g hg => (h₂ g hg).sited⟩
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · exact work_free (by decide) p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .op .skip .skip
    · exact launches_sited h₁ his
  all_goals exact work_free (by decide) p hp

/-! ## The parts of the executions -/

/-- What the entry does first: its frame, the initial world, and the O2 of the column `P`. -/
def opening₆ : List (Nat × Stride) := [(0, .did (.enter [] 30)), (0, .did (.write 0 1 [1])), (0, .did (.write 0 2 [2])), (0, .did (.write 0 3 [3])), (0, .did (.write 0 4 [4])), (0, .did (.write 0 5 [5])), (0, .did (.write 5 28 [2])), (0, .did (.write 1 9 [0])), (0, .did (.write 1 10 [0])), (0, .did (.write 1 12 [0])), (0, .did (.write 1 13 [0])), (0, .did (.write 1 14 [0])), (0, .did (.write 1 15 [0])), (0, .did (.write 1 17 [0])), (0, .did (.write 1 18 [0])), (0, .did (.write 2 20 [0])), (0, .did (.write 3 23 [0])), (0, .did (.write 4 26 [0])), (0, .did (.write 2 21 [0])), (0, .did (.write 3 24 [0])), (0, .did (.write 4 27 [0])), (0, .did (.write 6 29 [0])), (0, .split 1 [[8], [11], [14]])]

/-- The launch number `i`: the three reservations by observation; the two last ones are ended, then replaced by modifications in the same order; and the three accesses are yielded (B7.3; S2 C4). -/
def launch₆ (i : Nat) : List (Nat × Stride) := [(0, .did (.derive 0 0 .observe)), (0, .did (.derive (7 + i) (8 + 3 * i) .observe)), (0, .did (.derive (2 + i) (19 + 3 * i) .observe)), (0, .did (.release (11 + 6 * i))), (0, .did (.release (12 + 6 * i))),
  (0, .did (.derive (7 + i) (8 + 3 * i) .modify)), (0, .did (.derive (2 + i) (19 + 3 * i) .modify)), (0, .launch (i + 1) [10 + 6 * i, 13 + 6 * i, 14 + 6 * i] [])]

/-- The world: the column `P`; the row of `Q`; the two words of flags; and the location and the generation of the entity 0. -/
def seen₆ (σ : Config (Ctl (Θo Φ₀) Empty)) : List (Option Nat) × List (Option Nat) × List (Option Nat) × List (Option Nat) := ([9, 10, 12, 13, 14].map σ.st.V, [15].map σ.st.V, [17, 18].map σ.st.V, [28, 29].map σ.st.V)

/-- No access of a task and none of the O2 is left: the active ones are those of the storages of the entry. -/
def cleared (σ : Config (Ctl (Θo Φ₀) Empty)) : Prop := ∀ i < σ.st.S.A.length, i < 7 ∨ ¬ σ.st.S.flat.Active i

instance (σ : Config (Ctl (Θo Φ₀) Empty)) : Decidable (cleared σ) := by unfold cleared; infer_instance

end Ern.Corpus.ControlFlow.Worlds
