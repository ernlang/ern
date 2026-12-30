import Ern.Corpus.ControlFlowDoubled

/-!
# Control flow corpus: the batch that doubles, with a request to stop (test module)

C-NNE (D.8.3, point 4; B5.8; B7.14–18). A context raises a flag, at any time. The admission of each launch starts with an observation point, and there is one more after the closing: a request that is seen there leaves the batch, whose incomplete or abandoned result is not reduced.

* `asked_before`: the request is seen after the four reservations of the third launch, and before its engagement: they end in the reverse order, no task is created for it, and the two tasks that exist are observed;
* `asked_after`: the request comes after the observation point of the third launch: this launch goes to its publication, its task is registered and observed, and the request is seen after the closing;
* `asked_closing`: the request comes while the closing awaits its second task: it changes neither the closing nor its order, and is seen after it.

Each one is an execution with its events (`Realized`). No acceptance by terms is claimed for this program: that of the batch without a request is in `ControlFlowDoubled`, and that of a batch with one in `ControlFlowBatched`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Doubled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events

section
variable {Φ : List Nat}

/-- `signal(t)`: `store t 1`. -/
def signal₅ : Func (Θo Φ) Empty where
  name := 14
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := once (.store (.var 10) (some .release) (datum 1))

/-- The launch of `signal(&f)`, whose identity is bound to 22. -/
def emitting₅ (f : Nat) : Launch (Θo Φ) Empty where
  site := { fn := .code 14, site := 4, args := [{ param := 0, opd := .var f, held := 20, taken := 21 }] }
  task := 22

/-- An observation point (B5.8.1): the flag `f` is read, and a request that is seen leaves for the block 93. -/
def polling (f v : Nat) : Plan (Θo Φ) Empty := .seq (once (.observe (.var f) .acquire) (some v)) (.cond (.var v) (.exit { reason := .error, target := 93 } none) .skip)

end

/-- The flag is `Atomic`: the place 22 of the entry. -/
abbrev Φ₁ : List Nat := [22]

/-- The launch of the task number `i`, whose admission starts with an observation point. -/
def launchingAsked (n i : Nat) : Launch (Θo Φ₁) Empty := { launching₅ (Φ := Φ₁) n i with site := { (launching₅ (Φ := Φ₁) n i).site with admission := some (.seq (polling 3 (70 + i)) (admitting₅ n i)) } }

/-- The batch of three blocks, with an observation point in each admission, and one after the closing. -/
def batchAsked (n : Nat) : Plan (Θo Φ₁) Empty := .block 90 none (.seq (.block 93 none (.seq (.scope { id := 1, names := [25, 26, 27] } (series ([0, 1, 2].flatMap fun i => [(launchingAsked n i).sealed (sigOf₅ i), .register (awaiting₅ (Φ := Φ₁) i).1 (awaiting₅ (Φ := Φ₁) i).2])))
  (series ([polling 3 79, judging₅ [0, 1, 2] [0, 1, 2]] ++ giveBack₅ ++ [.exit { reason := .ordinary, target := 90 } none])))) (series giveBack₅))

/-- The program: the context 1 raises the flag, at any time. -/
def asked₅ (n : Nat) : Program (Θo Φ₁) Empty where
  statics := []
  initV := fun _ => none
  locals := (shape₅ ++ [(none, 0)]).at 0
  entryEnv := Roles.look (names₅ ++ [(3, .desig 10 22)])
  entry := series (initial₅ ++ [once (.write (.var 3) (datum 0)), (emitting₅ 3).plan (signal₅ (Φ := Φ₁)).sig, dividing₅, batchAsked n, once (.join (.var 22)), once (.readV (.var 9)) (some 88)])
  funs := [signal₅, pairOf 1, pairOf 3, lastOf]

theorem asked_formed (n : Nat) : InitContract (asked₅ n) := init_of rfl fun _ => rfl

/-- What the entry does up to the four reservations of the third launch. -/
def openingAsked : List (Nat × Stride) := [(0, .did (.enter [] 23)), (0, .did (.write 0 1 [1])), (0, .did (.write 0 2 [2])), (0, .did (.write 0 3 [3])), (0, .did (.write 0 4 [4])), (0, .did (.write 0 5 [5])), (0, .did (.write 1 8 [0])), (0, .did (.write 1 9 [0])), (0, .did (.write 1 11 [0])), (0, .did (.write 1 12 [0])), (0, .did (.write 1
    13 [0])), (0, .did (.write 2 14 [0])), (0, .did (.write 3 15 [0])), (0, .did (.write 4 16 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 6 18 [0])), (0, .did (.write 7 19 [0])), (0, .did (.write 8 20 [0])), (0, .did (.write 9 21 [0])), (0, .did (.write 10 22 [0])), (0, .did (.derive 10 22
    .observe)), (0, .launch 1 [11] []), (0, .split 1 [[7], [10], [13]]), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 13 7 .observe)), (0, .did (.derive 2 14 .observe)), (0, .did (.derive 5 17 .observe)), (0, .see 22 0), (0, .did (.read 8 20)), (0, .did (.write 8 20 [1])), (0, .did (.release
    17)), (0, .did (.release 18)), (0, .did (.release 19)), (0, .did (.derive 13 7 .modify)), (0, .did (.derive 2 14 .modify)), (0, .did (.derive 5 17 .modify)), (0, .launch 2 [16, 20, 21, 22] []), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 14 10 .observe)), (0, .did (.derive 3 15
    .observe)), (0, .did (.derive 6 18 .observe)), (0, .see 22 0), (0, .did (.read 8 20)), (0, .did (.write 8 20 [2])), (0, .did (.release 25)), (0, .did (.release 26)), (0, .did (.release 27)), (0, .did (.derive 14 10 .modify)), (0, .did (.derive 3 15 .modify)), (0, .did (.derive 6 18 .modify)),
    (0, .launch 3 [24, 28, 29, 30] []), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 15 13 .observe)), (0, .did (.derive 4 16 .observe)), (0, .did (.derive 7 19 .observe))]

-- The computations are made one after the other, for the memory.
set_option Elab.async false

theorem asked_before_events : (gather (asked₅ 3) 0 (phrases [(0, 244, 0), (1, 9, 0), (0, 21, 1), (3, 45, 0), (2, 45, 0), (0, 30, 1)]) (asked₅ 3).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- **A request that is seen before the engagement** (B7.4; B7.14–15): the reservations 35, 34, 33 and 32 of the third launch end, there is no third task, the two others are observed, the accesses of the O2 end, and the total stays 0. -/
theorem asked_before (m : Mach) : Realized (reference _) (asked₅ 3) m (openingAsked ++ [(1, .did (.write 12 23 [0])), (1, .store 22 [1]), (1, .finish), (0, .see 22 1), (0, .did (.release 35)), (0, .did (.release 34)), (0, .did (.release 33)), (0, .did (.release 32)), (3, .did (.write 31 25 [0])), (3, .did (.read 24 3)), (3, .did (.write 28 11 [6])), (3, .did (.read 24 4)), (3, .did
    (.write 28 12 [8])), (3, .did (.write 29 15 [14])), (3, .did (.write 30 18 [1])), (3, .finish), (2, .did (.write 23 24 [0])), (2, .did (.read 16 1)), (2, .did (.write 20 8 [2])), (2, .did (.read 16 2)), (2, .did (.write 20 9 [4])), (2, .did (.write 21 14 [6])), (2, .did (.write 22 17 [1])), (2,
    .finish), (0, .join 3), (0, .join 2), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.release 15)), (0, .join 1), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (asked_formed _) [(0, 244, 0), (1, 9, 0), (0, 21, 1), (3, 45, 0), (2, 45, 0), (0, 30, 1)] (by decide +kernel) (gathered asked_before_events)

theorem asked_after_events : (gather (asked₅ 3) 0 (phrases [(0, 249, 0), (1, 9, 0), (0, 46, 0), (4, 24, 0), (3, 45, 0), (2, 45, 0), (0, 44, 1)]) (asked₅ 3).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- **A request after the observation point of the third launch** (B7.15; B7.18): the launch is engaged and publishes its task, which is observed with the two others. The request is seen after the closing, and nothing is reduced. -/
theorem asked_after (m : Mach) : Realized (reference _) (asked₅ 3) m (openingAsked ++ [(0, .see 22 0), (1, .did (.write 12 23 [0])), (1, .store 22 [1]), (1, .finish), (0, .did (.read 8 20)), (0, .did (.write 8 20 [3])), (0, .did (.release 33)), (0, .did (.release 34)), (0, .did (.release 35)), (0, .did (.derive 15 13 .modify)), (0, .did (.derive 4 16 .modify)), (0, .did (.derive 7 19
    .modify)), (0, .launch 4 [32, 36, 37, 38] []), (4, .did (.write 39 26 [0])), (4, .did (.read 32 5)), (4, .did (.write 36 13 [10])), (4, .did (.write 37 16 [10])), (4, .did (.write 38 19 [1])), (4, .finish), (3, .did (.write 31 25 [0])), (3, .did (.read 24 3)), (3, .did (.write 28 11 [6])), (3,
    .did (.read 24 4)), (3, .did (.write 28 12 [8])), (3, .did (.write 29 15 [14])), (3, .did (.write 30 18 [1])), (3, .finish), (2, .did (.write 23 24 [0])), (2, .did (.read 16 1)), (2, .did (.write 20 8 [2])), (2, .did (.read 16 2)), (2, .did (.write 20 9 [4])), (2, .did (.write 21 14 [6])), (2,
    .did (.write 22 17 [1])), (2, .finish), (0, .join 4), (0, .join 3), (0, .join 2), (0, .see 22 1), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.release 15)), (0, .join 1), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (asked_formed _) [(0, 249, 0), (1, 9, 0), (0, 46, 0), (4, 24, 0), (3, 45, 0), (2, 45, 0), (0, 44, 1)] (by decide +kernel) (gathered asked_after_events)

theorem asked_closing_events : (gather (asked₅ 3) 0 (phrases [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)]) (asked₅ 3).init [] some).any (okay (reference _)) = true := by decide +kernel

/-- **A request during the closing** (B5.6.1; B7.18): the entry has observed the third task and asks for the end of the second one. The closing goes on as it was, then the request is seen. -/
theorem asked_closing (m : Mach) : Realized (reference _) (asked₅ 3) m (openingAsked ++ [(0, .see 22 0), (0, .did (.read 8 20)), (0, .did (.write 8 20 [3])), (0, .did (.release 33)), (0, .did (.release 34)), (0, .did (.release 35)), (0, .did (.derive 15 13 .modify)), (0, .did (.derive 4 16 .modify)), (0, .did (.derive 7 19 .modify)), (0, .launch 4 [32, 36, 37, 38] []), (4, .did (.write
    39 26 [0])), (4, .did (.read 32 5)), (4, .did (.write 36 13 [10])), (4, .did (.write 37 16 [10])), (4, .did (.write 38 19 [1])), (4, .finish), (0, .join 4), (1, .did (.write 12 23 [0])), (1, .store 22 [1]), (1, .finish), (3, .did (.write 31 25 [0])), (3, .did (.read 24 3)), (3, .did (.write 28
    11 [6])), (3, .did (.read 24 4)), (3, .did (.write 28 12 [8])), (3, .did (.write 29 15 [14])), (3, .did (.write 30 18 [1])), (3, .finish), (2, .did (.write 23 24 [0])), (2, .did (.read 16 1)), (2, .did (.write 20 8 [2])), (2, .did (.read 16 2)), (2, .did (.write 20 9 [4])), (2, .did (.write 21
    14 [6])), (2, .did (.write 22 17 [1])), (2, .finish), (0, .join 3), (0, .join 2), (0, .see 22 1), (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.release 15)), (0, .join 1), (0, .did (.read 9 21)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) :=
  charted (asked_formed _) [(0, 295, 0), (4, 24, 0), (0, 1, 0), (1, 9, 0), (3, 45, 0), (2, 45, 0), (0, 43, 1)] (by decide +kernel) (gathered asked_closing_events)

end Ern.Corpus.ControlFlow.Doubled
