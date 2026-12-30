import Ern.Corpus.ControlFlowWorlds
import Ern.Corpus.ControlFlowDoubledSignalled
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowStaged

/-!
# Control flow corpus: the batch on the rows of a world, with a request to stop (test module)

C-ECS (D.8.3, point 4; B5.8; B7.14–18), with the flag and the observation points of `ControlFlowDoubledSignalled`: one in the admission of each launch, and one before the commands. The rows that may have been written are marked in each case, and the masks are added; a request that is seen leaves the commands out.

* `rows_asked_before`: the request is seen before the engagement of the third launch: its reservations end, two tasks are observed, and the last block, whose log is not complete, is marked;
* `rows_asked_after`, in `ControlFlowWorldsEngaged`: it comes after the observation point of the third launch, whose task is published and observed;
* `rows_asked_closing`, in `ControlFlowWorldsClosing`: it comes while the closing awaits its second task.

Each one is an execution with its events (`Realized`). No acceptance by terms is claimed for this program.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled Ern.Corpus.ControlFlow.Combined Ern.Corpus.ControlFlow.Premises

/-- The flag is `Atomic`: the place 30 of the entry. -/
abbrev Φ₂ : List Nat := [30]

/-- The launch of the task number `i`, whose admission is an observation point. -/
def launchingAsked (i : Nat) : Launch (Θo Φ₂) Empty := { launching₆ (Φ := Φ₂) i with site := { (launching₆ (Φ := Φ₂) i).site with admission := some (polling 10 (70 + i)) } }

/-- The launches: a request that is seen leaves them for what follows. -/
def launchesAsked : Plan (Θo Φ₂) Empty := .block 93 none (.scope { id := 1, names := [25, 26, 27] } (series ([0, 1, 2].flatMap fun i => [(launchingAsked i).sealed (sigOf₆ i), .register (awaiting₆ (Φ := Φ₂) i).1 (awaiting₆ (Φ := Φ₂) i).2])))

/-- The batch with a request to stop: the context 1 raises the flag, at any time. The rows are repaired and the marks are added in each case; the commands are applied only if no request is seen after the closing, and if each log is complete. -/
def askedRows : Program (Θo Φ₂) Empty where
  statics := []
  initV := fun _ => none
  locals := (shape₆ ++ [(none, 0)]).at 0
  entryEnv := Roles.look (names₆ ++ [(10, .desig 7 30)])
  entry := series (initial₆ ++ [once (.write (.var 10) (datum 0)), (emitting₅ 10).plan (signal₅ (Φ := Φ₂)).sig, dividing₆, launchesAsked] ++ giveBack₆ ++ repair 0 ++ repair 1 ++ repair 2 ++ union₆ ++
    [once (.observe (.var 10) .acquire) (some 79), .cond (.var 79) .skip (commands [0, 1, 2] [0, 1, 2]), once (.join (.var 22))])
  funs := [signal₅, rowsOf 1 3 1, rowsOf 3 12 2, rowOf 1]

theorem asked_rows_formed : InitContract askedRows := init_of rfl fun _ => rfl

/-- What the entry does up to the three reservations of the third launch. -/
def openingRows : List (Nat × Stride) := [(0, .did (.enter [] 31)), (0, .did (.write 0 1 [1])), (0, .did (.write 0 2 [2])), (0, .did (.write 0 3 [3])), (0, .did (.write 0 4 [4])), (0, .did (.write 0 5 [5])), (0, .did (.write 5 28 [2])), (0, .did (.write 1 9 [0])), (0, .did (.write 1 10 [0])), (0, .did (.write 1 12 [0])), (0, .did (.write 1
    13 [0])), (0, .did (.write 1 14 [0])), (0, .did (.write 1 15 [0])), (0, .did (.write 1 17 [0])), (0, .did (.write 1 18 [0])), (0, .did (.write 2 20 [0])), (0, .did (.write 3 23 [0])), (0, .did (.write 4 26 [0])), (0, .did (.write 2 21 [0])), (0, .did (.write 3 24 [0])), (0, .did (.write 4 27
    [0])), (0, .did (.write 6 29 [0])), (0, .did (.write 7 30 [0])), (0, .did (.derive 7 30 .observe)), (0, .launch 1 [8] []), (0, .split 1 [[8], [11], [14]]), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 10 8 .observe)), (0, .did (.derive 2 19 .observe)), (0, .see 30 0), (0, .did (.release
    14)), (0, .did (.release 15)), (0, .did (.derive 10 8 .modify)), (0, .did (.derive 2 19 .modify)), (0, .launch 2 [13, 16, 17] []), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 11 11 .observe)), (0, .did (.derive 3 22 .observe)), (0, .see 30 0), (0, .did (.release 20)), (0, .did (.release
    21)), (0, .did (.derive 11 11 .modify)), (0, .did (.derive 3 22 .modify)), (0, .launch 3 [19, 22, 23] []), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 12 14 .observe)), (0, .did (.derive 4 25 .observe))]

/-- The rows, the two words of flags, and the location and the generation of the entity. -/
def left (σ : Config (Ctl (Θo Φ₂) Empty)) : List (Option Nat) × List (Option Nat) × List (Option Nat) := ([9, 10, 12, 13, 14].map σ.st.V, [17, 18].map σ.st.V, [28, 29].map σ.st.V)

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem rows_asked_before_events_1 : (gather askedRows 0 (phrases [(0, 197, 0), (1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)]) askedRows.init [] some).any (okayPart (reference _) 0 14) = true := by decide +kernel

theorem rows_asked_before_events_2 : (gather askedRows 0 (phrases [(0, 197, 0), (1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)]) askedRows.init [] some).any (okayPart (reference _) 14 18) = true := by decide +kernel

theorem rows_asked_before_events_3 : (gather askedRows 0 (phrases [(0, 197, 0), (1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)]) askedRows.init [] some).any (okayPart (reference _) 32 20) = true := by decide +kernel

theorem rows_asked_before_events_4 : (gather askedRows 0 (phrases [(0, 197, 0), (1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)]) askedRows.init [] some).any (okayPart (reference _) 52 28) = true := by decide +kernel

theorem rows_asked_before_events_5 : (gather askedRows 0 (phrases [(0, 197, 0), (1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)]) askedRows.init [] some).any (okayFrom (reference _) 80) = true := by decide +kernel

theorem rows_asked_before_events : gather askedRows 0 (phrases [(0, 197, 0), (1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)]) askedRows.init [] (okay (reference _)) = true :=
  gathered_parts 14 18 rows_asked_before_events_1 rows_asked_before_events_2 (gathered_next 32 20 rows_asked_before_events_3 (gathered_next 52 28 rows_asked_before_events_4 rows_asked_before_events_5))

theorem rows_asked_before_first : (roam askedRows .typed (phrases [(0, 197, 0)]) askedRows.init []).isSome = true := by decide +kernel

/-- **A request that is seen before the engagement** (B7.4; B7.14–15): the reservations 27, 26 and 25 end, and only the two tasks that exist are observed. The last row is 0 and is marked; the entity is where it was, although two logs are complete. -/
theorem rows_asked_before (m : Mach) : Realized (reference _) askedRows m (openingRows ++ [(1, .did (.write 9 31 [0])), (1, .store 30 [1]), (1, .finish), (0, .see 30 1), (0, .did (.release 27)), (0, .did (.release 26)), (0, .did (.release 25)), (3, .did (.write 24 33 [0])), (3, .did (.read 22 12)), (3, .did (.read 19 3)), (3, .did (.write 22 12 [3])), (3, .did (.read 22 13)), (3, .did
    (.read 19 4)), (3, .did (.write 22 13 [4])), (3, .did (.read 23 23)), (3, .did (.write 23 23 [12])), (3, .did (.read 23 24)), (3, .did (.write 23 24 [2])), (3, .finish), (2, .did (.write 18 32 [0])), (2, .did (.read 16 9)), (2, .did (.read 13 1)), (2, .did (.write 16 9 [1])), (2, .did (.read 16
    10)), (2, .did (.read 13 2)), (2, .did (.write 16 10 [2])), (2, .did (.read 17 20)), (2, .did (.write 17 20 [3])), (2, .did (.read 17 21)), (2, .did (.write 17 21 [1])), (2, .finish), (0, .join 3), (0, .join 2), (0, .did (.release 10)), (0, .did (.release 11)), (0, .did (.release 12)), (0, .did
    (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.write 4 26 [1])), (0, .did (.read 2 20)), (0, .did (.read 3 23)), (0, .did (.write 1 17 [15])), (0, .did (.read 4 26)), (0, .did (.write 1 18 [1])), (0, .see 30 1), (0, .join 1)]) fun σ => left σ = ([some 1, some 2, some 3, some 4, some 0], [some 15, some 1], [some 2, some 0]) :=
  charted_two asked_rows_formed [(0, 197, 0)] [(1, 9, 0), (0, 18, 1), (3, 67, 0), (2, 67, 0), (0, 67, 1)] rows_asked_before_first (by decide +kernel) rows_asked_before_events

end Ern.Corpus.ControlFlow.Worlds
