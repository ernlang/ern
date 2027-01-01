import Ern.Corpus.ControlFlowScenes
import Ern.ControlFlow.Callable
import Ern.ControlFlow.Interrupt

/-!
# Control flow corpus: the environment of a deferred action (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.11.1–4 and B6.8.4, on both machines. An action of `defer` or `errdefer` uses an environment, the local 41, that the activation has built before. The content 99 of a value owes its end, and `drop` discharges it (`end self`).

* `built_*`: the environment receives a file, then the occurrence is registered; the action discharges the duty on the error, and the body does it on the success;
* `consumed_refused`, `late_*`: the action reads the file after it has gone to the environment (B6.11.3); the same transfer after the last operation that can fail;
* `skipped_owed`: an action that the reason does not select leaves its environment as it is, and its duty is still due;
* `unregistered_owed`, `covered_runs`: a preparation that is interrupted before the registration, with a duty already in the environment; the same with an earlier registration;
* `ended_refused`, `ended_after`: the end of the environment before the selected use, and after it;
* `younger_refused`, `older_runs`: a more recent action that consumes the environment before the read of an older one, and the other order;
* `recovered_skips`: an error that the body handles does not select the `errdefer`;
* `stopped_owes`: a `trap` runs no action: the duty is still due in the state of the stop;
* `laws_together`: the hypotheses of the model on the termination contracts hold together, for contracts where a duty exists.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Deferred

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- `see(&e)`: reads the environment. -/
def see : FuncK where
  name := 46
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := once (.readV (.var 10)) (some 30)

def seeing (x n : Nat) : PlanK := ({ fn := 46, site := n, args := [{ param := 0, opd := .var x, held := n, taken := n + 1 }] } : SiteK).plan see.sig

/-- The file 40 has a duty. The environment 41 is not established. -/
def acting (l : List PlanK) : Program Θk Empty := calls [(40, leaf), (41, leaf)] (.scope { id := 1 } (steps (once (.write (.var 40) (datum 99)) :: l))) [ask, drop, see]

/-- `move file` into the environment (B6.3.2): the one field of its literal. -/
def capture : PlanK := once (.transfer (.var 40) (.var 41))

/-! ## The registration of an action whose environment is complete (B6.11.1–2) -/

def built : Program Θk Empty := acting [capture, onError 7 (dropping 41 70), tryAsk 50 60 0, dropping 41 80, ok 1 1]

/-- On the error, the registered occurrence discharges the duty of the environment, after the preparation of the result, which is not touched, and before its delivery. -/
theorem built_error (m : Mach) : Walked (built) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false, .write 15 19 [5],
      .write 15 18 [2], .move 15 17 13 13, .exit, .read 11 14, .move 11 15 8 10, .write 8 9 [2], .free 13, .derive 10 12 .observe, .release 16, .derive 10 12 .modify, .enter [17] 2, .write 18 20 [0], .move 17 12 19 21, .write 19 21 [0], .exit,
      .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 2 σ := by
  refine walked 150 [false] ?_
  decide +kernel

/-- On the success, the reason does not select the action, and the body has disposed of the environment. -/
theorem built_success (m : Mach) : Walked (built) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1],
      .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .derive 10 12 .observe, .release 16, .derive 10 12 .modify, .enter [17] 2, .write 18 20 [0], .move 17 12 19 21, .write 19 21 [0], .exit, .write 8 10 [1],
      .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 149 [true] ?_
  decide +kernel

/-- **A skipped action does not dispose of its environment** (B6.11.2): without a disposition in the body, the O7 is refused for the duty. -/
def skipped : Program Θk Empty := acting [capture, onError 7 (dropping 41 70), tryAsk 50 60 0, ok 1 1]

theorem skipped_owed (m : Mach) : Walked (skipped) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1],
      .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3]) (Owes (skipped) (.exit)) := by
  refine walked 116 [true] ?_
  decide +kernel

/-! ## The consumed source (B6.11.3) -/

/-- `errdefer drop(file)` is registered, then the file goes to the environment: before the call that can fail, or after it if `late`. -/
def consumed (late : Bool) : Program Θk Empty := acting (onError 7 (dropping 40 70) :: (if late then [tryAsk 50 60 0, capture] else [capture, tryAsk 50 60 0]) ++ [dropping 41 80, ok 1 1])

/-- The cleanup cannot use the source that the environment has consumed: its call is entered, and the O4 of its receiver is refused. -/
theorem consumed_refused (m : Mach) : Walked (consumed false) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false,
      .write 15 19 [5], .write 15 18 [2], .move 15 17 13 13, .exit, .read 11 14, .move 11 15 8 10, .write 8 9 [2], .free 13, .derive 9 11 .observe, .release 16, .derive 9 11 .modify, .enter [17] 2,
      .write 18 20 [0]]) (Refuses (consumed false) (.move 17 11 19 21) (63, 3, 1)) := by
  refine walked 130 [false] ?_
  decide +kernel

theorem late_error (m : Mach) : Walked (consumed true) m (Scenes.opening 7 ++ [.write 9 11 [99], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false, .write 15 19 [5], .write 15 18 [2],
      .move 15 17 13 13, .exit, .read 11 14, .move 11 15 8 10, .write 8 9 [2], .free 13, .derive 9 11 .observe, .release 16, .derive 9 11 .modify, .enter [17] 2, .write 18 20 [0], .move 17 11 19 21, .write 19 21 [0], .exit, .move 8 8 5 3,
      .exit, .read 3 4, .exit]) fun σ => Over 2 σ := by
  refine walked 147 [false] ?_
  decide +kernel

theorem late_success (m : Mach) : Walked (consumed true) m (Scenes.opening 7 ++ [.write 9 11 [99], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1], .write 15 18 [7],
      .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .move 9 11 10 12, .derive 10 12 .observe, .release 16, .derive 10 12 .modify, .enter [17] 2, .write 18 20 [0], .move 17 12 19 21, .write 19 21 [0], .exit, .write 8 10 [1],
      .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 149 [true] ?_
  decide +kernel

/-! ## An interrupted preparation (B6.11.1; B-10) -/

/-- The first field of the environment has received the file; the second one needs a call that can fail, and the registration comes after it. With `covered`, an earlier `errdefer` disposes of the established part. -/
def interrupted (covered : Bool) : Program Θk Empty := acting ((capture :: if covered then [onError 6 (dropping 41 90)] else []) ++ [tryAsk 50 60 0, always 7 (dropping 41 70), ok 1 1])

/-- **No occurrence is registered**, and the duty of the established part is abandoned: the O7 is refused. -/
theorem unregistered_owed (m : Mach) : Walked (interrupted false) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false,
      .write 15 19 [5], .write 15 18 [2], .move 15 17 13 13, .exit, .read 11 14, .move 11 15 8 10, .write 8 9 [2], .free 13, .move 8 8 5 3]) (Owes (interrupted false) (.exit)) := by
  refine walked 110 [false] ?_
  decide +kernel

theorem covered_runs (m : Mach) : Walked (interrupted true) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false, .write 15 19 [5],
      .write 15 18 [2], .move 15 17 13 13, .exit, .read 11 14, .move 11 15 8 10, .write 8 9 [2], .free 13, .derive 10 12 .observe, .release 16, .derive 10 12 .modify, .enter [17] 2, .write 18 20 [0], .move 17 12 19 21, .write 19 21 [0], .exit,
      .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 2 σ := by
  refine walked 150 [false] ?_
  decide +kernel

theorem registered_runs (m : Mach) : Walked (interrupted false) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true,
      .write 15 19 [1], .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .write 8 10 [1], .write 8 9 [7], .derive 10 12 .observe, .release 16, .derive 10 12 .modify, .enter [17] 2, .write 18 20 [0],
      .move 17 12 19 21, .write 19 21 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 153 [true] ?_
  decide +kernel

/-! ## The use, the end and the consumption of the environment (B6.11.2–3) -/

/-- An environment without duty, read by an action. The body ends it before the exit, or an older action does it after the read. -/
def ending (early : Bool) : Program Θk Empty := acting ([once (.write (.var 40) (datum 0)), once (.write (.var 41) (datum 5))] ++ (if early then [always 7 (seeing 41 70), once (.endV (.var 41))] else [always 6 (once (.endV (.var 41))), always 7 (seeing 41 70)]) ++ [ok 1 0])

theorem ended_refused (m : Mach) : Walked (ending true) m (Scenes.opening 7 ++ [.write 9 11 [99], .write 9 11 [0], .write 10 12 [5], .endV 12, .write 8 10 [1], .write 8 9 [7], .derive 10 12 .observe, .enter [11] 1,
      .write 12 13 [0]]) (Refuses (ending true) (.read 11 12) (66, 1, 2)) := by
  refine walked 79 [] ?_
  decide +kernel

theorem ended_after (m : Mach) : Walked (ending false) m (Scenes.opening 7 ++ [.write 9 11 [99], .write 9 11 [0], .write 10 12 [5], .write 8 10 [1], .write 8 9 [7], .derive 10 12 .observe, .enter [11] 1, .write 12 13 [0], .read 11 12, .exit,
      .endV 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 102 [] ?_
  decide +kernel

/-- Two actions on one environment with a duty: a read, and a consumption. The one that is registered last runs first (B2.7.2). -/
def ordered (readsLast : Bool) : Program Θk Empty := acting ([capture] ++ (if readsLast then [always 6 (dropping 41 80), always 7 (seeing 41 70)] else [always 7 (seeing 41 70), always 6 (dropping 41 80)]) ++ [ok 1 0])

theorem younger_refused (m : Mach) : Walked (ordered false) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .write 8 10 [1], .write 8 9 [7], .derive 10 12 .observe, .release 11, .derive 10 12 .modify, .enter [12] 2,
      .write 13 13 [0], .move 12 12 14 14, .write 14 14 [0], .exit, .derive 10 12 .observe, .enter [15] 1, .write 16 15 [0]]) (Refuses (ordered false) (.read 15 12) (66, 1, 2)) := by
  refine walked 108 [] ?_
  decide +kernel

/-- The environment is read, then consumed, once. -/
theorem older_runs (m : Mach) : Walked (ordered true) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .write 8 10 [1], .write 8 9 [7], .derive 10 12 .observe, .enter [11] 1, .write 12 13 [0], .read 11 12, .exit,
      .derive 10 12 .observe, .release 13, .derive 10 12 .modify, .enter [14] 2, .write 15 14 [0], .move 14 12 16 15, .write 16 15 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 124 [] ?_
  decide +kernel

/-! ## The reason, and a global stop (B6.11.2, B6.11.4) -/

/-- The error of the call is handled in the body, whose return is a success. -/
def recovered : Program Θk Empty := acting [capture, onError 7 (seeing 40 70), matching T (asking 50) .skip .skip, dropping 41 80, ok 1 0]

/-- **A local recovery, then an ordinary exit**: the `errdefer`, which would read the consumed file, is not selected. -/
theorem recovered_skips (m : Mach) : Walked (recovered) m (Scenes.opening 7 ++ [.write 9 11 [99], .move 9 11 10 12, .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false, .write 15 19 [5],
      .write 15 18 [2], .move 15 17 13 13, .exit, .read 11 14, .free 13, .derive 10 12 .observe, .release 16, .derive 10 12 .modify, .enter [17] 2, .write 18 20 [0], .move 17 12 19 21, .write 19 21 [0], .exit, .write 8 10 [1], .write 8 9 [7],
      .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 146 [false] ?_
  decide +kernel

/-- The body stops the program after the registration. -/
def stopping : Program Θk Empty := acting [capture, always 7 (dropping 41 70), .trap]

/-- **A `trap` establishes no cleanup** (B6.11.4): the next step is the stop, no action has run, and the duty of the environment is due in this state, which the stop keeps. -/
theorem stopped_owes (m : Mach) : Walked (stopping) m (Scenes.opening 7 ++ [.write 9 11 [99],
      .move 9 11 10 12]) fun σ => Paths.pending stopping σ = none ∧ (σ.Q 0).any (fun q => match q.cur with | .run .trap => true | _ => false) = true ∧ dueAt σ.st 12 = true := by
  refine walked 40 [] ?_
  decide +kernel

/-! ## The hypotheses on the termination contracts (B2.3.2) -/

/-- A value owes its end as long as one of its leaves contains 99, at each boundary that has no consumer. -/
def dueContents : EndPoint → EndPart → Boundary → Prop
  | _, .place _ ls, .endV _ | _, .place _ ls, .free _ | _, .place _ ls, .exit => ∀ l ∈ ls.map (·.2), l ≠ some 99
  | _, _, _ => True

/-- The contracts of the witnesses with these duties. -/
abbrev Θe : Contracts := capΘ [2] (fun _ _ _ => True) dueContents

/-- A place whose only leaf contains 99. -/
def owedAt : Shared := ⟨{ C := [⟨[0], .live, none⟩], nF := 1, P := [⟨none, .frame 0, 0⟩], I := fun _ => .init, A := [], D := fun _ => [], dead := fun _ => false, pins := [] }, fun _ => some 99, ⟨[], []⟩⟩

/-- **The hypotheses are true together** (`ByContents`, `EvenEnds`, `ReservationsEnd`), and a duty exists for them: the conclusions that use them are not empty. -/
theorem laws_together : ByContents Θe ∧ EvenEnds Θe ∧ ReservationsEnd Θe ∧ Owing Θe owedAt 0 := by
  refine ⟨fun e e' q q' ls ls' k hp => ?_, fun c c' st r k k' hk h => ?_, fun _ _ => trivial, ?_⟩
  · cases k <;> first | exact ⟨fun h l hl => h l (hp.mem_iff.2 hl), fun h l hl => h l (hp.mem_iff.1 hl)⟩ | exact .rfl
  · cases k <;> first | exact hk.elim | (cases k' <;> first | exact h | trivial)
  · refine ⟨by decide +kernel, 0, .exit, fun h => ?_⟩
    exact h (some 99) (by decide +kernel) rfl

end Ern.Corpus.ControlFlow.Deferred
