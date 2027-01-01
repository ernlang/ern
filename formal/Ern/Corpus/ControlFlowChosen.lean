import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: the reason of a return, and its actions (test module)

The returns of a function with a channel (B5.1.2–3; B5.6), on both machines:

* one reason for a constructor and for a variable, a nested error, a block that has ended before the selection and one that is still active (B5-T01, T02);
* the order and the progress of the selected actions, one with a failure that it handles, and one that calls a function that propagates (CF-T17; B5-T10; B5.6.2–3);
* the corruption of the discriminant by an action, which the kernel accepts and the formation refuses (B5-T17).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## The reason of a return (B5-T01, B5-T02) -/

/-- The first place of the locals of `body`: the pair 40 starts at the place 5, through the authority 3. -/
abbrev inPair (k : Nat) : Opd := .lit (.desig 3 (5 + k))

/-- `var r = ::Err(9)` or `::Ok(9)` in the pair 40. -/
def assigned (x : Alternative) : PlanK := .seq (once (.write (inPair 2) (datum 9))) (once (.write (inPair 1) (datum (twoWay.code x))))

/-- `return r`: the whole pair is moved to the place of the result, whose discriminant selects the reason. -/
def returned : Returning Θk Empty := { payload := [(.transfer (.var 40) (T.out 0), none)], select := .tagged 85 86 1 0 }

/-- A `defer` writes 1 in the place 41, and an `errdefer` writes 2 there; then `p`. The last one that runs is the `defer`, registered first. -/
def watched (p : PlanK) : Program Θk Empty := calls [(40, pair), (41, leaf), (42, leaf)] (steps [always 1 (once (.write (.var 41) (datum 1))), onError 2 (once (.write (.var 42) (datum 2))), p]) [ask]

/-- B5-T01: the constructor of the error gives the reason: no read of the result. The `errdefer` runs, then the `defer`. -/
theorem error_built (m : Mach) : Walked (watched (err 9 1)) m (opening 10 ++ [.write 8 10 [9], .write 8 9 [2], .write 11 15 [2], .write 10 14 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 71 [] ?_
  decide +kernel

/-- B5-T01: a variable that contains the same error: after its O4 to the place of the result, one O9 of the discriminant 9 selects the same reason, and the same actions run. -/
theorem error_variable (m : Mach) : Walked (watched (.seq (assigned .failure) (returned.plan T twoWay))) m (opening 10 ++ [.write 9 13 [9], .write 9 12 [2], .move 9 11 8 8, .read 8 9, .write 11 15 [2], .write 10 14 [1], .move 8 8 5 3, .exit,
      .read 3 4, .exit]) (Over 2) := by
  refine walked 81 [] ?_
  decide +kernel

/-- B5-T01: the same return with a success: the `errdefer` does not run. -/
theorem success_variable (m : Mach) : Walked (watched (.seq (assigned .success) (returned.plan T twoWay))) m (opening 10 ++ [.write 9 13 [9], .write 9 12 [7], .move 9 11 8 8, .read 8 9, .write 10 14 [1], .move 8 8 5 3, .exit, .read 3 4,
      .exit]) (Over 7) := by
  refine walked 74 [] ?_
  decide +kernel

/-- B5-T01, `::Ok(::Err(e))`: the outer alternative is the success, whatever the payload contains: `Ordinary`. -/
theorem error_inside (m : Mach) : Walked (watched (ok 2 0)) m (opening 10 ++ [.write 8 10 [2], .write 8 9 [7], .write 10 14 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 64 [] ?_
  decide +kernel

/-- `{ errdefer …; r = ::Err(9) }; return r`: the block ends normally, then the return selects its reason. -/
def blockFirst : Program Θk Empty := calls [(40, pair), (41, leaf), (42, leaf)] (steps [onError 1 (once (.write (.var 41) (datum 1))), .scope { id := 3 } (.seq (onError 2 (once (.write (.var 42) (datum 2)))) (assigned .failure)), returned.plan T twoWay]) []

/-- `{ errdefer …; try ask(io) }`: the propagation leaves the active block. -/
def blockActive : Program Θk Empty := calls [(40, pair), (41, leaf), (42, leaf)] (steps [onError 1 (once (.write (.var 41) (datum 1))), .scope { id := 3 } (.seq (onError 2 (once (.write (.var 42) (datum 2)))) (tryAsk 70 80 1)), ok 1 0]) [ask]

/-- B5-T02: the block that has prepared the error in a variable has ended normally before the selection, and its `errdefer` is gone with it: only that of the outer scope runs. -/
theorem block_closed (m : Mach) : Walked (blockFirst) m (opening 10 ++ [.write 9 13 [9], .write 9 12 [2], .move 9 11 8 8, .read 8 9, .write 10 14 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 78 [] ?_
  decide +kernel

/-- B5-T02: the propagation leaves the block while it is active: its `errdefer` runs first, then that of the outer scope. -/
theorem block_active (m : Mach) : Walked (blockActive) m (opening 10 ++ [.open 3, .derive 4 2 .observe, .derive 12 16 .modify, .enter [13, 14] 4, .write 15 19 [0], .swap 2 false, .write 16 22 [5], .write 16 21 [2], .move 16 20 14 16, .exit,
      .read 12 17, .move 12 18 8 10, .write 8 9 [2], .free 16, .write 11 15 [2], .write 10 14 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 129 [false] ?_
  decide +kernel

/-! ## Failures inside actions (CF-T17; B5-T10; B5.6.2–3) -/

/-- `match ask(io) { ::Ok(_) => {}, ::Err(_) => { 43 = 7 } }`, as the body of an action. -/
def mending : PlanK := matching T (asking 70) (once (.write (.var 43) (datum 7))) .skip

/-- Three `errdefer` with one body but for their number: the second one has a failure that it handles, and opens a block with an action of its own. -/
def busy : Program Θk Empty := calls [(41, leaf), (42, leaf), (43, leaf)] (steps [onError 1 (once (.write (.var 41) (datum 1))), onError 2 (.scope { id := 4 } (.seq (always 9 (once (.write (.var 41) (datum 3)))) mending)), onError 3 (once (.write (.var 41) (datum 1))), err 9 1]) [ask]

/-- CF-T17, B5-T10: the three registrations run in the reverse order, each once, though two of them have the same body. The second one handles a failure of its own (B5.6.2): its block ends its unit 14, then its own action writes 3; then the first registration runs. The result, prepared before, is delivered. -/
theorem mended (m : Mach) : Walked (busy) m (opening 8 ++ [.write 8 10 [9], .write 8 9 [2], .write 9 11 [1], .open 3, .derive 4 2 .observe, .derive 12 14 .modify, .enter [13, 14] 4, .write 15 17 [0], .swap 2 false, .write 16 20 [5],
      .write 16 19 [2], .move 16 18 14 14, .exit, .read 12 15, .write 11 13 [7], .free 14, .write 9 11 [3], .write 9 11 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 147 [false] ?_
  decide +kernel

/-- `helper(io)`: propagates the error of `ask` to its own caller. -/
def helper : FuncK where
  name := 50
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { slots := 1, params := [10], result := 11, ret := 90 }
  decode := some decoding
  body := .scope { id := 1 } (.seq (tryAsk 70 80 1) (ok 1 0))

/-- The body of the action calls `helper`, and handles what it gives. -/
def delegated : Program Θk Empty := calls [(41, leaf), (43, leaf)] (steps [onError 1 (once (.write (.var 41) (datum 1))),
  onError 2 (matching T (fallibleCall 110 110 (fun d => { fn := 50, site := 8, args := [{ param := 0, opd := .var 10, held := 116, taken := 117 }], dest := d }) helper.sig) (once (.write (.var 43) (datum 7))) .skip), err 9 1]) [ask, helper]

/-- CF-T17: the body of the action calls `helper`, which propagates the error to its own boundary: its O4 and its O7 come first, then the body handles the error, and the last action runs. -/
theorem propagated_inside (m : Mach) : Walked (delegated) m (opening 7 ++ [.write 8 10 [9], .write 8 9 [2], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 5, .write 14 16 [0], .open 3, .derive 12 2 .observe,
      .derive 17 21 .modify, .enter [18, 19] 4, .write 20 24 [0], .swap 2 false, .write 21 27 [5], .write 21 26 [2], .move 21 25 19 21, .exit, .read 17 22, .move 17 23 16 20, .write 16 19 [2], .free 21, .move 16 18 13 13, .exit, .read 11 14,
      .write 10 12 [7], .free 13, .write 9 11 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 178 [false] ?_
  decide +kernel

/-- A `try` in the body of an action has no resolution (B5.6.3), whatever its operand: its return would leave the action. The same expression has one outside. -/
theorem no_try_in_action : (⟨asking 70, [], 1⟩ : Trying Θk Empty).elaborate (enclosed T true) = none ∧ ((⟨asking 70, [], 1⟩ : Trying Θk Empty).elaborate (enclosed T)).isSome = true := ⟨rfl, rfl⟩

/-! ## The discriminant during the closing (B5-T17) -/

/-- An error whose `errdefer` does `p`. -/
def touching (p : PlanK) : FuncK := body [(41, leaf)] (.seq (onError 1 p) (err 9 1))
def touched (p : PlanK) : Program Θk Empty := calls [(41, leaf)] (.seq (onError 1 p) (err 9 1)) []

/-- B5-T17, evidence: an action that writes the discriminant of the prepared result, by a literal of its place, passes the kernel. The filters have run for an error, and the caller reads a success. `isolation` refuses this function. -/
theorem corrupted (m : Mach) : Walked (touched (once (.write (.lit (.desig 2 3)) (datum 7)))) m (opening 6 ++ [.write 8 10 [9], .write 8 9 [2], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 61 [] ?_
  decide +kernel

/-- B5-T17, the twin: the action writes a place of its own; the filter and the delivered result agree. -/
theorem respected (m : Mach) : Walked (touched (once (.write (.var 41) (datum 7)))) m (opening 6 ++ [.write 8 10 [9], .write 8 9 [2], .write 9 11 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 61 [] ?_
  decide +kernel

/-- The elaboration refuses the first action, by the name of the result or by a literal of its place, and accepts the second one (B4.6.1; B5.1.3). -/
theorem isolation : ¬ (touching (once (.write (.lit (.desig 2 3)) (datum 7)))).Isolated pair ∧ ¬ (touching (once (.write (.var 11) (datum 7)))).Isolated pair ∧ (touching (once (.write (.var 41) (datum 7)))).Isolated pair := by decide

end Ern.Corpus.ControlFlow.Scenes
