import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: abandoned protocols (test module)

The sites and the literals that an error leaves (B4.4.3; B5.3.2; B5.4; B5.5), on both machines. Each refusal names the first condition of Spec 1 that fails, and has its accepted twin:

* a source that a nested call has consumed, or that is only reserved (CF-T15, B5-T04); an error handled in the operand;
* an interruption without a replacement, an observation to be yielded included (B4-T22, B5-T05);
* the preparation of the error under the reservations (B5.3.2);
* a duty in the storage of a preparation (B5.4.2; B-10, sequential part), and the preparation of an action that fails with a duty already due (B5-T09);
* the engagement of a literal (B5.4.1; B8.2.1);
* a reservation as a provider, and the order of the ends of a stored right and of its provider (B5.5.2; B5.5.5).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## An operand already consumed (CF-T15, B5-T04) -/

/-- `take(pass(move x), try ask(io))`, or `take(move x, try ask(io))`. -/
def consuming (first : Bool) : SiteK := { fn := 42, site := 3, args := [if first then { param := 0, eval := passing 40 41 60, opd := .var 41, held := 52, taken := 53 } else { param := 0, opd := .var 40, held := 52, taken := 53 },
  { param := 1, eval := tryAsk 70 80 1, opd := .var 80, held := 54, taken := 55 }] }

def consumed (first : Bool) : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [once (.write (.var 40) (datum 4)), onError 1 (once (.readV (.var 40))), (consuming first).sealed take.sig, ok 1 0]) [ask, take, pass]

/-- CF-T15, B5-T04: the nested call has consumed `x` when the second operand fails. The two reservations that the site has taken are withdrawn, and the `errdefer` reads `x`, which is not initialized any more: S1 §66.1 is the first condition that fails. -/
theorem consumed_first (m : Mach) : Walked (consumed true) m (opening 7 ++ [.write 9 11 [4], .derive 9 11 .observe, .release 11, .derive 9 11 .modify, .derive 10 12 .modify, .enter [12, 13] 3, .write 14 13 [0], .move 12 11 15 14,
      .move 15 14 16 15, .move 16 15 13 12, .exit, .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 18 16 .modify, .enter [19, 20] 4, .write 21 19 [0], .swap 2 false, .write 22 22 [5], .write 22 21 [2], .move 22 20 20 16, .exit,
      .read 18 17, .move 18 18 8 10, .write 8 9 [2], .free 16, .release 17]) (Refuses (consumed true) (.read 9 11) (66, 1, 2)) := by
  refine walked 148 [false] ?_
  decide +kernel

/-- CF-T15, B5-T04, the twin: the direct move has only reserved `x`; the reservation 11 is withdrawn, then the `errdefer` reads the value. No O6 of `take` occurs. -/
theorem reserved_first (m : Mach) : Walked (consumed false) m (opening 7 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 12 13 .modify, .enter [13, 14] 4, .write 15 16 [0], .swap 2 false, .write 16 19 [5],
      .write 16 18 [2], .move 16 17 14 13, .exit, .read 12 14, .move 12 15 8 10, .write 8 9 [2], .free 13, .release 11, .read 9 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 130 [false] ?_
  decide +kernel

/-- `take(move x, match ask(io) { ::Ok(v) => v, ::Err(_) => 0 })`. -/
def settling : SiteK := { fn := 42, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 },
  { param := 1, eval := matching T (asking 70) (once (.value (some 1) (.data [0])) (some 80)) (once (.readV (.var 72)) (some 80)), opd := .var 80, held := 54, taken := 55 }] }

def settled : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), onError 1 (once (.readV (.var 40))), settling.plan take.sig, ok 1 0]) [ask, take]

/-- B5-T04, B5.1.2: the error is handled in the operand. No closing follows its receipt: the reservation 10 is kept until its replacement, and the call is entered. -/
theorem settled_locally (m : Mach) : Walked (settled) m (opening 6 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 false, .write 15 18 [5],
      .write 15 17 [2], .move 15 16 13 12, .exit, .read 11 13, .free 12, .release 10, .derive 9 11 .modify, .enter [16] 3, .write 17 19 [0], .move 16 11 18 20, .write 19 21 [0], .read 18 20, .read 19 21, .exit, .write 8 10 [1], .write 8 9 [7],
      .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 146 [false] ?_
  decide +kernel

/-! ## Without a replacement (B4-T22, B5-T05) -/

/-- `look(&x, try ask(io))`: the observation is reserved, and would be yielded as it is. -/
def looking : SiteK := { fn := 43, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := tryAsk 70 80 1, opd := .var 80, held := 54, taken := 55 }] }

def looked : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), looking.sealed look.sig, ok 1 0]) [ask, look]

/-- B4-T22, B5-T05, without a replacement: the observation 10 was to be yielded as it is; the transfer of the error withdraws it, and no O6 of the abandoned call occurs. With replacements: `recovers_failure`. -/
theorem looked_abandoned (m : Mach) : Walked (looked) m (opening 6 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 false, .write 15 18 [5],
      .write 15 17 [2], .move 15 16 13 12, .exit, .read 11 13, .move 11 14 8 10, .write 8 9 [2], .free 12, .release 10, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 120 [false] ?_
  decide +kernel

/-- The twin: the admission succeeds, and the O6 yields the observation 10 itself. -/
theorem looked_entered (m : Mach) : Walked (looked) m (opening 6 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 true, .write 15 18 [1],
      .write 15 17 [7], .move 15 16 13 12, .exit, .read 11 13, .read 11 14, .free 12, .enter [10] 2, .write 16 19 [0], .write 17 20 [1], .read 10 11, .read 17 20, .exit, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4,
      .exit]) (Over 7) := by
  refine walked 142 [true] ?_
  decide +kernel

/-! ## The preparation of the error under a reservation (B5.3.2) -/

/-- `take(move x, match ask(io) { ::Ok(v) => v, ::Err(_) => { z = 6; return ::Err(9) } })`, where `z` is `x` or another place. -/
def preparing (z : Nat) : SiteK := { fn := 42, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 },
  { param := 1, eval := matching T (asking 70) (.seq (once (.write (.var z) (datum 6))) (err 9 1)) (once (.readV (.var 72)) (some 80)), opd := .var 80, held := 54, taken := 55 }] }

def prepared (z : Nat) : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [once (.write (.var 40) (datum 4)), (preparing z).sealed take.sig, ok 1 0]) [ask, take]

/-- B5.3.2, evidence: the arm of the error writes `x` before the end of its reservation 11, which is still there while the error is prepared. The O10 is refused at S1 §67.1: the owner has no longer the effective `Modify`. -/
theorem prepared_source (m : Mach) : Walked (prepared 40) m (opening 7 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 12 13 .modify, .enter [13, 14] 4, .write 15 16 [0], .swap 2 false, .write 16 19 [5],
      .write 16 18 [2], .move 16 17 14 13, .exit, .read 12 14]) (Refuses (prepared 40) (.write 9 11 [6]) (67, 1, 3)) := by
  refine walked 91 [false] ?_
  decide +kernel

/-- The twin: the preparation writes another place; then the storage ends, and the reservation is withdrawn. -/
theorem prepared_apart (m : Mach) : Walked (prepared 41) m (opening 7 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 12 13 .modify, .enter [13, 14] 4, .write 15 16 [0], .swap 2 false, .write 16 19 [5],
      .write 16 18 [2], .move 16 17 14 13, .exit, .read 12 14, .write 10 12 [6], .write 8 10 [9], .write 8 9 [2], .free 13, .release 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 123 [false] ?_
  decide +kernel

/-- The same operations, with the withdrawal of the reservation before the preparation. It is no elaboration of a site. -/
def hurried : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), once (.derive (.var 40) .observe) (some 52),
  matching T (asking 70) (steps [once (.release (.var 52)), once (.write (.var 40) (datum 6)), err 9 1]) (steps [once (.release (.var 52)), ok 1 0])]) [ask]

/-- B5.3.2, evidence: the withdrawal before the preparation passes the kernel, and the same write is legal. The order of the operations is not that of B5.5.3: `withdrawn_prepared` excludes it for a formed site. -/
theorem hurried_passes (m : Mach) : Walked (hurried) m (opening 6 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 false, .write 15 18 [5],
      .write 15 17 [2], .move 15 16 13 12, .exit, .read 11 13, .release 10, .write 9 11 [6], .write 8 10 [9], .write 8 9 [2], .free 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 115 [false] ?_
  decide +kernel

/-! ## A duty in the storage of a preparation (B5.4.2; B-10, sequential part) -/

/-- `open(io)`: a value with a due duty, or the error 5. -/
def opens : FuncK where
  name := 46
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 10 (datum 0) ((builds (slotAt 1 1) .failure 5 1).plan (slotAt 1 1) twoWay)) ((builds (slotAt 1 1) .success 99 0).plan (slotAt 1 1) twoWay)

/-- `stow(end self, b)`: discharges the duty of its first operand. -/
def stow : FuncK where
  name := 47
  sig := { params := [⟨.move, leaf⟩, ⟨.copy, leaf⟩], endSelf := true }
  schema := { params := [10, 12] }
  body := once (.write (.var 10) (datum 0))

/-- `try open(io)`, whose value goes to the place named `d`. -/
def tryOpen (d e : Nat) : PlanK := tries T (fallibleCall 100 100 (fun d => { fn := 46, site := 9, args := [{ param := 0, opd := .var 10, held := 106, taken := 107 }], dest := d }) opens.sig) [(.transfer (.var 102) (.var d), none)] e

/-- `stow(a, try ask(io))`, where the first operand is evaluated by `p` and is then in the place `d`. -/
def stowing (p : PlanK) (d : Nat) : SiteK := { fn := 47, site := 3, args := [{ param := 0, eval := p, opd := .var d, held := 52, taken := 53 }, { param := 1, eval := tryAsk 70 80 1, opd := .var 80, held := 54, taken := 55 }] }

/-- `stow(try open(io), try ask(io))`: the opened value is anonymous, in the storage 41 of the preparation. -/
def anonymous : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [(stowing (tryOpen 41 2) 41).sealed stow.sig, ok 1 0]) [ask, opens, stow]

/-- B5.4.2: the opened value is in the storage 41 of the preparation when the next operand fails, and nothing disposes of it. The O7 satisfies all the conditions of S1 §73, and the termination contract refuses it: the duty is still due. -/
theorem anonymous_owed (m : Mach) : Walked (anonymous) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 10 12, .free 13, .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 17 20 .modify, .enter [18, 19] 4, .write 20 23 [0], .swap 2 false, .write 21 26 [5], .write 21 25 [2], .move 21 24 19 20, .exit,
      .read 17 21, .move 17 22 8 10, .write 8 9 [2], .free 20, .release 16, .move 8 8 5 3]) (Owes (anonymous) .exit) := by
  refine walked 167 [true, false] ?_
  decide +kernel

/-- `let h = try open(io); errdefer drop(h); stow(move h, try ask(io))`. -/
def handled : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [tryOpen 40 2, onError 1 (dropping 40 64), (stowing .skip 40).sealed stow.sig, ok 1 0]) [ask, opens, stow, drop]

/-- B5.4.2, the positive contrast: a handle with a registered `errdefer`, and a direct move that has only reserved it. The withdrawal comes first, then `drop` takes the handle and discharges its duty. -/
theorem handled_dropped (m : Mach) : Walked (handled) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 9 11, .free 13, .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 17 20 .modify, .enter [18, 19] 4, .write 20 23 [0], .swap 2 false, .write 21 26 [5], .write 21 25 [2], .move 21 24 19 20, .exit,
      .read 17 21, .move 17 22 8 10, .write 8 9 [2], .free 20, .release 16, .derive 9 11 .observe, .release 22, .derive 9 11 .modify, .enter [23] 2, .write 24 27 [0], .move 23 11 25 28, .write 25 28 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 209 [true, false] ?_
  decide +kernel

/-- `let h = try open(io); errdefer drop(h); stow(pass(move h), try ask(io))`: the nested call has moved the duty to the storage 41 of the preparation. -/
def carriedAway : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [tryOpen 40 2, onError 1 (dropping 40 64), (stowing (passing 40 41 60) 41).sealed stow.sig, ok 1 0]) [ask, opens, stow, drop, pass]

/-- B-10: the nested production has moved the duty to the storage 41 before the failure. The `errdefer` on the handle is selected, and its O4 is refused at S1 §63.3: its source has been consumed. -/
theorem carried_away (m : Mach) : Walked (carriedAway) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 9 11, .free 13, .derive 9 11 .observe, .release 16, .derive 9 11 .modify, .derive 10 12 .modify, .enter [17, 18] 3, .write 19 20 [0], .move 17 11 20 21, .move 20 21 21 22, .move 21 22 18 12, .exit,
      .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 23 23 .modify, .enter [24, 25] 4, .write 26 26 [0], .swap 2 false, .write 27 29 [5], .write 27 28 [2], .move 27 27 25 23, .exit, .read 23 24, .move 23 25 8 10, .write 8 9 [2], .free 23, .release 22, .derive 9 11 .observe, .release 28, .derive 9 11 .modify, .enter [29] 2, .write 30 30 [0]]) (Refuses (carriedAway) (.move 29 11 31 31) (63, 3, 1)) := by
  refine walked 221 [true, false] ?_
  decide +kernel

/-- The same, where the operand registers the cleaning of its storage before the next one is evaluated: `errdefer` finds the value where it is. -/
def carriedSafe : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [tryOpen 40 2, (stowing (.seq (passing 40 41 60) (onError 1 (dropping 41 64))) 41).sealed stow.sig, ok 1 0]) [ask, opens, stow, drop, pass]

/-- B-10, the twin: the cleaning of the storage 41 is registered before the evaluation of the next operand. After the preparation of the error, the reservation 22 is withdrawn, and `drop` takes the value where it is. -/
theorem carried_safe (m : Mach) : Walked (carriedSafe) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 9 11, .free 13, .derive 9 11 .observe, .release 16, .derive 9 11 .modify, .derive 10 12 .modify, .enter [17, 18] 3, .write 19 20 [0], .move 17 11 20 21, .move 20 21 21 22, .move 21 22 18 12, .exit,
      .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 23 23 .modify, .enter [24, 25] 4, .write 26 26 [0], .swap 2 false, .write 27 29 [5], .write 27 28 [2], .move 27 27 25 23, .exit, .read 23 24, .move 23 25 8 10, .write 8 9 [2], .free 23, .release 22, .derive 10 12 .observe, .release 28, .derive 10 12 .modify, .enter [29] 2, .write 30 30 [0], .move 29 12 31 31, .write 31 31 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 239 [true, false] ?_
  decide +kernel

/-! ## A preparation that fails with a duty already due (B5-T09) -/

/-- `let h = try open(io); defer drop(h, try ask(io)); return ::Ok(1);`: the operand of the action is evaluated at once, then copied under the name 81. With `errOnly`, an `errdefer`, and the body drops `h` itself. -/
def readying (errOnly : Bool) : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [tryOpen 41 2, tryAsk 70 80 2,
  .register { site := 1, errOnly := errOnly, prep := [(81, .var 80)], region := { id := 1 } } (dropping 41 64), if errOnly then dropping 41 74 else .skip, ok 1 0]) [ask, opens, drop]

/-- B5-T09: the evaluation of the operand fails, and the registration is not reached: no action runs, and the duty of `h` is still due at the O7, which satisfies S1 §73 and which the termination contract refuses. -/
theorem unregistered (m : Mach) : Walked (readying false) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 10 12, .free 13, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 false, .write 20 26 [5], .write 20 25 [2], .move 20 24 18 20, .exit, .read 16 21,
      .move 16 22 8 10, .write 8 9 [2], .free 20, .move 8 8 5 3]) (Owes (readying false) .exit) := by
  refine walked 157 [true, false] ?_
  decide +kernel

/-- B5-T09, the twin: the registration completes, and its action discharges the duty, once. -/
theorem registered (m : Mach) : Walked (readying false) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 10 12, .free 13, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 true, .write 20 26 [1], .write 20 25 [7], .move 20 24 18 20, .exit, .read 16 21, .read 16 22,
      .free 20, .write 8 10 [1], .write 8 9 [7], .derive 10 12 .observe, .release 21, .derive 10 12 .modify, .enter [22] 2, .write 23 27 [0], .move 22 12 24 28, .write 24 28 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 202 [true, true] ?_
  decide +kernel

/-- B5-T09: a complete registration whose body is not selected discharges nothing: the body of the function has done it before the return. -/
theorem set_aside (m : Mach) : Walked (readying true) m (opening 7 ++ [.open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [99], .write 15 18 [7], .move 15 17 13 13, .exit,
      .read 11 14, .move 11 15 10 12, .free 13, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 true, .write 20 26 [1], .write 20 25 [7], .move 20 24 18 20, .exit, .read 16 21, .read 16 22,
      .free 20, .derive 10 12 .observe, .release 21, .derive 10 12 .modify, .enter [22] 2, .write 23 27 [0], .move 22 12 24 28, .write 24 28 [0], .exit, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 196 [true, true] ?_
  decide +kernel

/-! ## Literals (B5.4.1; B8.2.1) -/

/-- `{ a: move 6, b: … }` in the pair 3 of the entry. -/
def pairOf (b : Field Θk Empty) : PlanK := (⟨1, pair, [{ takes := .move (.var 6) 40 50, part := 1, into := .var 4 }, b]⟩ : Literal Θk Empty).plan

/-- The entry writes 7 and 8 in the places 6 and 7, then does `p`; the place 8 is free. -/
def aggregate (p : PlanK) : Program Θk Empty := scene [pair, leaf, leaf, leaf] [pass] (steps [once (.write (.var 6) (datum 7)), once (.write (.var 7) (datum 8)), p])

/-- `{ a: move x, b: move x }`. -/
abbrev again : Field Θk Empty := { takes := .move (.var 6) 41 51, part := 2, into := .var 5 }

/-- B5.4.1: both observations of `x` are reserved and ended; after the first O1 `Modify`, the source authority is still exercisable, and has lost its effective mode: the second one is refused at S1 §60.2. -/
theorem moved_twice (m : Mach) : Walked (aggregate (pairOf again)) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .write 5 7 [8], .derive 4 6 .observe, .derive 4 6 .observe, .release 7, .release 8,
      .derive 4 6 .modify] (Refuses (aggregate (pairOf again)) (.derive 4 6 .modify) (60, 2, 3)) := by
  refine walked 37 [] ?_
  decide +kernel

/-- `{ a: move x, b: pass(move y) }`: the nested production creates authorities between the two reservations. -/
abbrev produced : Field Θk Empty := { eval := passing 7 8 60, takes := .move (.var 8) 41 51, part := 2, into := .var 5 }

/-- B5.4.1, the twin: two sources, with a nested production between the reservations 7 and 14. Each reservation keeps its actual identity, and each end designates it. -/
theorem moved_apart (m : Mach) : Walked (aggregate (pairOf produced)) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .write 5 7 [8], .derive 4 6 .observe, .derive 5 7 .observe, .release 8, .derive 5 7 .modify,
      .derive 6 8 .modify, .enter [9, 10] 3, .write 11 9 [0], .move 9 7 12 10, .move 12 10 13 11, .move 13 11 10 8, .exit, .derive 6 8 .observe, .release 7, .release 14, .derive 4 6 .modify, .derive 6 8 .modify, .move 15 6 3 4, .release 15,
      .move 16 8 3 5, .release 16, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 85 [] ?_
  decide +kernel

/-- B5.4.1: the field `b` is initialized before the literal. The engagement moves `x`, then the second O4 is refused at S1 §63.3 for its destination. -/
theorem field_filled (m : Mach) : Walked (aggregate (.seq (once (.write (.var 5) (datum 1))) (pairOf { takes := .move (.var 7) 41 51, part := 2, into := .var 5 }))) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .write 5 7 [8],
      .write 3 5 [1], .derive 4 6 .observe, .derive 5 7 .observe, .release 7, .release 8, .derive 4 6 .modify, .derive 5 7 .modify, .move 9 6 3 4,
      .release 9] (Refuses (aggregate (.seq (once (.write (.var 5) (datum 1))) (pairOf { takes := .move (.var 7) 41 51, part := 2, into := .var 5 }))) (.move 10 7 3 5) (63, 3, 2)) := by
  refine walked 49 [] ?_
  decide +kernel

/-- `{ a: move x, b: &y }`, then `p`. -/
def stored (p : PlanK) : Program Θk Empty := aggregate (.seq (pairOf { takes := .share (.var 7) 41, part := 2, into := .var 5 }) p)

/-- B8.2.1: `x` has been moved by the literal, and its O9 is refused at S1 §66.1. The twin initializes it again: `built_requests`. -/
theorem source_moved (m : Mach) : Walked (stored (once (.readV (.var 6)))) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .write 5 7 [8], .derive 4 6 .observe, .derive 5 7 .observe, .release 7, .derive 4 6 .modify,
      .move 9 6 3 4, .release 9, .install 8 5] (Refuses (stored (once (.readV (.var 6)))) (.read 4 6) (66, 1, 2)) := by
  refine walked 46 [] ?_
  decide +kernel

/-- B8.2.1: the observation 8 of `y` is stored in its field by the O8. An O3 of this authority ends a stored right, through the right on its holder; it withdraws no reservation, since none is due after the engagement. -/
theorem stored_ended (m : Mach) : Walked (stored (once (.release (.var 41)))) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .write 5 7 [8], .derive 4 6 .observe, .derive 5 7 .observe, .release 7, .derive 4 6 .modify,
      .move 9 6 3 4, .release 9, .install 8 5, .release 8, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 49 [] ?_
  decide +kernel

/-- `{ a: move x, b: try ask(io) }`, in a function: the error abandons the literal, and an `errdefer` writes the source of the first field. -/
def interrupted : Program Θk Empty := calls [(40, pair), (41, leaf)] (steps [once (.write (.var 41) (datum 4)), onError 1 (once (.write (.var 41) (datum 6))),
  (⟨1, pair, [{ takes := .move (.var 41) 52 53, part := 1, into := .lit (.desig 3 6) }, { eval := tryAsk 70 80 1, takes := .copy (.var 40) 54, part := 2, into := .lit (.desig 3 7) }]⟩ : Literal Θk Empty).plan, ok 1 0]) [ask]

/-- B5.4.1, B5.4.2: the expression of the second field fails. The reservation 11 of the first source is withdrawn after the preparation of the error, and nothing has been moved: the selected `errdefer` then writes this source, which is available again. During the reservation such a write is refused (`prepared_source`). -/
theorem literal_interrupted (m : Mach) : Walked (interrupted) m (opening 9 ++ [.write 10 14 [4], .derive 10 14 .observe, .open 3, .derive 4 2 .observe, .derive 12 15 .modify, .enter [13, 14] 4, .write 15 18 [0], .swap 2 false, .write 16 21 [5],
      .write 16 20 [2], .move 16 19 14 15, .exit, .read 12 16, .move 12 17 8 10, .write 8 9 [2], .free 15, .release 11, .write 10 14 [6], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 130 [false] ?_
  decide +kernel

/-! ## A reservation as a provider (B5.5.2; B5.5.5) -/

/-- `tie(&a)`: a value that depends on what it receives. -/
def tie : FuncK where
  name := 48
  sig := { params := [⟨.observe, leaf⟩], result := some leaf }
  schema := { params := [10], result := 11 }
  body := .seq (once (.write (.var 11) (datum 3))) (once (.depend (.var 11) (.var 10)))

/-- `x` is reserved by the authority named 52; the value of `tie`, reached through the source `o`, goes to the place 7, then to the place 8; then `p`. -/
def leaning (o : Nat) (p : PlanK) : Program Θk Empty := scene [pair, leaf, leaf, leaf] [tie] (steps [once (.write (.var 6) (datum 7)), once (.derive (.var 6) .observe) (some 52),
  ({ fn := 48, args := [{ param := 0, opd := .var o, held := 60, taken := 61 }], dest := some ⟨.var 7, 62⟩ } : SiteK).plan tie.sig, once (.transfer (.var 7) (.var 8)), p])

/-- B5.5.5: `tie` is reached through the reservation 7. At its O7 the dependence of its value goes from 8 to 7, and the O4 of this value to the place 8 keeps it. The withdrawal of 7 is refused at S1 §62.4. -/
theorem leaning_reservation (m : Mach) : Walked (leaning 52 (once (.release (.var 52)))) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .derive 4 6 .observe, .derive 7 6 .observe, .derive 5 7 .modify, .enter [8, 9] 2,
      .write 10 9 [0], .write 11 10 [3], .depend 10 8, .move 11 10 9 7, .exit, .move 5 7 6 8] (Refuses (leaning 52 (once (.release (.var 52)))) (.release 7) (62, 4, 1)) := by
  refine walked 44 [] ?_
  decide +kernel

/-- B5.5.5, the contrast at the kernel: the dependent value ends first, then the O3 of 7 is legal. The designation is still the one that B5.5.2 forbids (`no_reservation_read`). -/
theorem leaning_ended (m : Mach) : Walked (leaning 52 (.seq (once (.endV (.var 8))) (once (.release (.var 52))))) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .derive 4 6 .observe, .derive 7 6 .observe, .derive 5 7 .modify,
      .enter [8, 9] 2, .write 10 9 [0], .write 11 10 [3], .depend 10 8, .move 11 10 9 7, .exit, .move 5 7 6 8, .endV 8, .release 7, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 50 [] ?_
  decide +kernel

/-- B5.5.5, the first route: `tie` is reached through the source itself; the dependence goes to its root authority, and the O3 of 7 is legal while the value lives. -/
theorem leaning_source (m : Mach) : Walked (leaning 6 (once (.release (.var 52)))) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .derive 4 6 .observe, .derive 4 6 .observe, .derive 5 7 .modify, .enter [8, 9] 2,
      .write 10 9 [0], .write 11 10 [3], .depend 10 8, .move 11 10 9 7, .exit, .move 5 7 6 8, .release 7, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 47 [] ?_
  decide +kernel

/-- No operand of a formed site reads the name of a reservation (B5.5.2). -/
theorem no_reservation_read : ¬ ({ fn := 42, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := once (.depend (.var 41) (.var 52)), opd := .var 41, held := 54, taken := 55 }] } : SiteK).Formed take.sig ∧
    ({ fn := 42, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := once (.depend (.var 41) (.var 10)), opd := .var 41, held := 54, taken := 55 }] } : SiteK).Formed take.sig := by decide

/-- `keep(&mut y, &x)`: stores in `y` an observation of `x`, by the authority named 53, then ends the authorities that `l` names. -/
def keep (l : List Nat) : FuncK where
  name := 49
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 12] }
  body := steps ([once (.derive (.var 12) .observe) (some 53), once (.install (.var 53) (.var 10))] ++ l.map fun x => once (.release (.var x)))

def keeping (l : List Nat) : Program Θk Empty := scene [pair, leaf, leaf] [keep l] (steps [once (.write (.var 6) (datum 7)),
  ({ fn := 49, args := [{ param := 0, opd := .var 7, held := 60, taken := 61 }, { param := 1, opd := .var 6, held := 62, taken := 63 }] } : SiteK).plan (keep l).sig])

/-- B5.5.5, `held`: the authority 10 is stored in a place whose `Modify` 8 is the only right on it. After the end of 8, the O3 of 10 is refused at S1 §62.2. -/
theorem provider_first (m : Mach) : Walked (keeping [10, 53]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .derive 5 7 .observe, .derive 4 6 .observe, .release 6, .derive 5 7 .modify, .enter [8, 7] 1, .write 9 8 [0],
      .derive 7 6 .observe, .install 10 7, .release 8] (Refuses (keeping [10, 53]) (.release 10) (62, 2, 1)) := by
  refine walked 48 [] ?_
  decide +kernel

/-- The twin, in the reverse order: both are legal. -/
theorem provider_last (m : Mach) : Walked (keeping [53, 10]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 4 6 [7], .derive 5 7 .observe, .derive 4 6 .observe, .release 6, .derive 5 7 .modify, .enter [8, 7] 1, .write 9 8 [0],
      .derive 7 6 .observe, .install 10 7, .release 10, .release 8, .exit, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 53 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
