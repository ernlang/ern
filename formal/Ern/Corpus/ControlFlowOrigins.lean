import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: the origin of a view that a call delivers (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.10.1–3 (CF-T57) and B6.9.2, on both machines. A function receives an environment, the place 4, and delivers a view to the place 5. The source is the place 3.

* `retained_*`: the capture of a receiver in observation is the origin of the view, before the O7 and after it (i);
* `leaf_*`: a view of a leaf of the environment: its origin is the parameter, then the owner of the environment (ii);
* `spent_*`: a consumed environment: the origin of the view is its capture, then the owner of the source (iii); with an observation of the source that the place 6 holds, and from which the capture derives, it is this observation (iii′);
* `hasty_refused`, `occupying_refused`: the capture that ends before the O7, and a destination that is already `Init`;
* for each of them, what the view prevents, and what is possible with it and after it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Origins

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The functions -/

/-- `see(e) -> view`: a view of the referent of the environment (`far`), or of the leaf of the environment itself. The receiver is taken in the mode `md`. -/
def see (md : Passing) (far : Bool) : FuncK where
  name := 50
  sig := { params := [⟨md, leaf⟩], result := some leaf }
  schema := { params := [10], result := 11 }
  body := steps (if far then [once (.follow (.var 10) leaf) (some 30), once (.derive (.var 30) .observe) (some 31), once (.install (.var 31) (.var 11))] else [once (.derive (.var 10) .observe) (some 31), once (.install (.var 31) (.var 11))])

def seeing (md : Passing) (far : Bool) : PlanK := ({ fn := 50, args := [{ param := 0, opd := .var 4, held := 20, taken := 21 }], dest := some ⟨.var 5, 22⟩ } : SiteK).plan (see md far).sig

/-- The environment 4 holds an observation of the source, which derives from the owner of the source, or from the observation that the place 6 holds (`through`). -/
def captured (through : Bool) : List PlanK := if through then [once (.derive (.var 3) .observe) (some 50), once (.install (.var 50) (.var 6)), once (.follow (.var 6) leaf) (some 51), once (.derive (.var 51) .observe) (some 52), once (.install (.var 52) (.var 4))]
  else [once (.derive (.var 3) .observe) (some 52), once (.install (.var 52) (.var 4))]

/-- The view is read; it can end before `rest`. -/
def viewed (ended : Bool) (rest : List PlanK) : List PlanK := [once (.follow (.var 5) leaf) (some 45), once (.readV (.var 45)) (some 46)] ++ (if ended then [once (.release (.var 45))] else []) ++ rest

def begun (md : Passing) (far through : Bool) (rest : List PlanK) : Program Θk Empty :=
  scene [leaf, leaf, leaf, leaf] [see md far] (steps ([once (.write (.var 3) (datum 5))] ++ (if far then captured through else [once (.write (.var 4) (datum 7))]) ++ [seeing md far] ++ rest))

/-- The end of the capture through the place that holds it. -/
def uncapture : List PlanK := [once (.follow (.var 4) leaf) (some 47), once (.release (.var 47))]

/-- The active authorities that places hold, with their origin, their leaves and their holder. -/
def held (st : Shared) : List (Nat × Option Nat × List Nat × Nat) := (List.range st.S.A.length).filterMap fun a => (st.S.A[a]?).bind fun y => match y.holder with
  | .place q => if y.active then some (a, y.origin, y.footprint, q) else none
  | .frame _ => none

/-! ## The external source through a retained capture (i) -/

def retained (ended : Bool) : Program Θk Empty := begun .observe true false (viewed ended (uncapture ++ [once (.write (.var 3) (datum 6))]))

/-- **(i), before the O7 and after it**: the view derives from the capture 7, which the environment holds. -/
theorem retained_before (m : Mach) : Walked (retained false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .derive 5 5 .modify, .enter [8, 9] 2, .write 10 7 [0],
      .read 8 4, .derive 7 3 .observe, .install 12 8, .move 11 8 9 5] fun σ => held σ.st = [(7, some 3, [3], 4), (12, some 7, [3], 5)] := by
  refine walked 45 [] ?_
  decide +kernel
theorem retained_after (m : Mach) : Walked (retained false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .derive 5 5 .modify, .enter [8, 9] 2, .write 10 7 [0],
      .read 8 4, .derive 7 3 .observe, .install 12 8, .move 11 8 9 5, .exit] fun σ => held σ.st = [(7, some 3, [3], 4), (12, some 7, [3], 5)] := by
  refine walked 48 [] ?_
  decide +kernel

/-- The capture cannot end under the view. -/
theorem retained_refused (m : Mach) : Walked (retained false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .derive 5 5 .modify, .enter [8, 9] 2, .write 10 7 [0],
      .read 8 4, .derive 7 3 .observe, .install 12 8, .move 11 8 9 5, .exit, .read 5 5, .read 12 3, .read 4 4] (Refuses (retained false) (.release 7) (62, 3, 1)) := by
  refine walked 57 [] ?_
  decide +kernel

/-- After the view, the capture ends, and the owner of the source writes it. -/
theorem retained_ended (m : Mach) : Walked (retained true) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .derive 5 5 .modify, .enter [8, 9] 2, .write 10 7 [0],
      .read 8 4, .derive 7 3 .observe, .install 12 8, .move 11 8 9 5, .exit, .read 5 5, .read 12 3, .release 12, .read 4 4, .release 7, .write 3 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 65 [] ?_
  decide +kernel

/-! ## A leaf of the environment (ii) -/

def leafed (ended : Bool) (q : Nat) : Program Θk Empty := begun .observe false false (viewed ended [once (.write (.var q) (datum 6))])

/-- **(ii), before the O7**: the view derives from the parameter. -/
theorem leaf_before (m : Mach) : Walked (leafed false 4) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 4 4 .observe, .derive 5 5 .modify, .enter [7, 8] 2, .write 9 7 [0], .derive 7 4 .observe,
      .install 11 8, .move 10 8 8 5] fun σ => held σ.st = [(11, some 7, [4], 5)] := by
  refine walked 39 [] ?_
  decide +kernel
/-- **After it**: from the owner of the environment, since the parameter has ended. -/
theorem leaf_after (m : Mach) : Walked (leafed false 4) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 4 4 .observe, .derive 5 5 .modify, .enter [7, 8] 2, .write 9 7 [0], .derive 7 4 .observe,
      .install 11 8, .move 10 8 8 5, .exit] fun σ => held σ.st = [(11, some 4, [4], 5)] := by
  refine walked 42 [] ?_
  decide +kernel

/-- The leaf of the environment is constrained, and the external place is not. -/
theorem leaf_refused (m : Mach) : Walked (leafed false 4) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 4 4 .observe, .derive 5 5 .modify, .enter [7, 8] 2, .write 9 7 [0], .derive 7 4 .observe,
      .install 11 8, .move 10 8 8 5, .exit, .read 5 5, .read 11 4] (Refuses (leafed false 4) (.write 4 4 [6]) (67, 1, 3)) := by
  refine walked 47 [] ?_
  decide +kernel
theorem leaf_apart (m : Mach) : Walked (leafed false 3) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 4 4 .observe, .derive 5 5 .modify, .enter [7, 8] 2, .write 9 7 [0], .derive 7 4 .observe,
      .install 11 8, .move 10 8 8 5, .exit, .read 5 5, .read 11 4, .write 3 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 50 [] ?_
  decide +kernel
theorem leaf_ended (m : Mach) : Walked (leafed true 4) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 4 4 .observe, .derive 5 5 .modify, .enter [7, 8] 2, .write 9 7 [0], .derive 7 4 .observe,
      .install 11 8, .move 10 8 8 5, .exit, .read 5 5, .read 11 4, .release 11, .write 4 4 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 53 [] ?_
  decide +kernel

/-! ## A consumed capture (iii, iii′) -/

/-- The end of the observation that the place 6 holds, the intermediate one. -/
def spent (through ended : Bool) : Program Θk Empty := begun .move true through (viewed ended (if through then [once (.follow (.var 6) leaf) (some 47), once (.release (.var 47)), once (.write (.var 3) (datum 6))] else [once (.write (.var 3) (datum 6))]))

/-- **(iii), before the O7**: the view derives from the capture, in the local of the callee. -/
theorem spent_before (m : Mach) : Walked (spent false false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify, .derive 5 5 .modify,
      .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9, .move 13 9 10 5] fun σ => held σ.st = [(7, some 3, [3], 8), (14, some 7, [3], 5)] := by
  refine walked 52 [] ?_
  decide +kernel
/-- **After it**: from the owner of the source: the capture has ended with the frame. -/
theorem spent_after (m : Mach) : Walked (spent false false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify, .derive 5 5 .modify,
      .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9, .move 13 9 10 5, .exit] fun σ => held σ.st = [(14, some 3, [3], 5)] := by
  refine walked 55 [] ?_
  decide +kernel

/-- The view outlives the capture, and still constrains the source. -/
theorem spent_refused (m : Mach) : Walked (spent false false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify, .derive 5 5 .modify,
      .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9, .move 13 9 10 5, .exit, .read 5 5, .read 14 3] (Refuses (spent false false) (.write 3 3 [6]) (67, 1, 3)) := by
  refine walked 60 [] ?_
  decide +kernel
theorem spent_ended (m : Mach) : Walked (spent false true) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify, .derive 5 5 .modify,
      .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9, .move 13 9 10 5, .exit, .read 5 5, .read 14 3, .release 14, .write 3 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 66 [] ?_
  decide +kernel

/-- **(iii′), before the O7**: the capture derives from the observation that the place 6 holds. -/
theorem through_before (m : Mach) : Walked (spent true false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 6, .read 6 6, .derive 7 3 .observe, .install 8 4, .derive 4 4 .observe, .release 9,
      .derive 4 4 .modify, .derive 5 5 .modify, .enter [10, 11] 3, .write 12 7 [0], .move 10 4 13 8, .read 13 8, .derive 8 3 .observe, .install 15 9,
      .move 14 9 11 5] fun σ => held σ.st = [(7, some 3, [3], 6), (8, some 7, [3], 8), (15, some 8, [3], 5)] := by
  refine walked 61 [] ?_
  decide +kernel
/-- **After it**, the origin of the view is this observation, the first active one that survives, and not the owner of the source. -/
theorem through_after (m : Mach) : Walked (spent true false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 6, .read 6 6, .derive 7 3 .observe, .install 8 4, .derive 4 4 .observe, .release 9,
      .derive 4 4 .modify, .derive 5 5 .modify, .enter [10, 11] 3, .write 12 7 [0], .move 10 4 13 8, .read 13 8, .derive 8 3 .observe, .install 15 9, .move 14 9 11 5, .exit] fun σ => held σ.st = [(7, some 3, [3], 6), (15, some 7, [3], 5)] := by
  refine walked 64 [] ?_
  decide +kernel

/-- **The surviving intermediate one is not skipped**: it cannot end under the view, as it could if the view derived from the owner of the source. -/
theorem through_refused (m : Mach) : Walked (spent true false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 6, .read 6 6, .derive 7 3 .observe, .install 8 4, .derive 4 4 .observe, .release 9,
      .derive 4 4 .modify, .derive 5 5 .modify, .enter [10, 11] 3, .write 12 7 [0], .move 10 4 13 8, .read 13 8, .derive 8 3 .observe, .install 15 9, .move 14 9 11 5, .exit, .read 5 5, .read 15 3,
      .read 6 6] (Refuses (spent true false) (.release 7) (62, 3, 1)) := by
  refine walked 73 [] ?_
  decide +kernel
theorem through_ended (m : Mach) : Walked (spent true true) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 6, .read 6 6, .derive 7 3 .observe, .install 8 4, .derive 4 4 .observe, .release 9,
      .derive 4 4 .modify, .derive 5 5 .modify, .enter [10, 11] 3, .write 12 7 [0], .move 10 4 13 8, .read 13 8, .derive 8 3 .observe, .install 15 9, .move 14 9 11 5, .exit, .read 5 5, .read 15 3, .release 15, .read 6 6, .release 7,
      .write 3 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 81 [] ?_
  decide +kernel

/-! ## A premature withdrawal, and a destination that is not empty (B6.10.2) -/

/-- `see`, which ends its capture before the O7. -/
def hasty : FuncK := { see .move true with body := steps [once (.follow (.var 10) leaf) (some 30), once (.derive (.var 30) .observe) (some 31), once (.install (.var 31) (.var 11)), once (.release (.var 30))] }

def hastened : Program Θk Empty := scene [leaf, leaf, leaf, leaf] [hasty] (steps ([once (.write (.var 3) (datum 5))] ++ captured false ++ [seeing .move true]))

/-- The view derives from the capture as long as the O7 has not reanchored it: the capture cannot end first. -/
theorem hasty_refused (m : Mach) : Walked (hastened) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify, .derive 5 5 .modify,
      .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9] (Refuses (hastened) (.release 7) (62, 3, 1)) := by
  refine walked 51 [] ?_
  decide +kernel

def occupied : Program Θk Empty := begun .move true false []

/-- The destination 5 is already `Init`: the O4 of the delivery is refused, before the O7. -/
def occupying : Program Θk Empty := scene [leaf, leaf, leaf, leaf] [see .move true] (steps ([once (.write (.var 3) (datum 5)), once (.write (.var 5) (datum 1))] ++ captured false ++ [seeing .move true]))

theorem occupying_refused (m : Mach) : Walked (occupying) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 5 5 [1], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify,
      .derive 5 5 .modify, .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9] (Refuses (occupying) (.move 13 9 10 5) (63, 3, 2)) := by
  refine walked 53 [] ?_
  decide +kernel

theorem occupied_runs (m : Mach) : Walked (occupied) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .install 7 4, .derive 4 4 .observe, .release 8, .derive 4 4 .modify, .derive 5 5 .modify,
      .enter [9, 10] 3, .write 11 7 [0], .move 9 4 12 8, .read 12 8, .derive 7 3 .observe, .install 14 9, .move 13 9 10 5, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 54 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Origins
