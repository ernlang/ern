import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a value replaced by a call that can fail (test module)

* `x = try f(&x)` (CF-T43; B5-T13): the replacement on a success, its absence on an error, and a designation that is dead when it is used;
* a receiver that a failed call gives back incomplete, and its two repairs; a second consumption (B-04, sequential part).

Each refusal names the first condition of Spec 1 that fails. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## `x = try f(x)` (CF-T43; B5-T13) -/

/-- `renew(&a, io)`: a new value, or the error 5. -/
def renew : FuncK where
  name := 56
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10, 12], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (once (.readV (.var 10)) (some 30)) (.seq (exchange 12 (datum 0) ((builds (slotAt 1 1) .failure 5 1).plan (slotAt 1 1) twoWay)) ((builds (slotAt 1 1) .success 8 0).plan (slotAt 1 1) twoWay))

/-- `try renew(&x, io)`, then the requests `ex` on its value, which is named 72. -/
def renewing (ex : List (Head Θk Empty × Option Nat)) : PlanK := tries T (fallibleCall 70 70 (fun d => { fn := 56, site := 7, args := [{ param := 0, opd := .var 40, held := 76, taken := 77 }, { param := 1, opd := .var 10, held := 78, taken := 79 }], dest := d }) renew.sig) ex 1

/-- `x = try renew(&x, io)`: on the success, the old value ends, then the new one is moved to `x`; then `x` is read. An `errdefer` reads `x` too. -/
def assigning : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), onError 1 (once (.readV (.var 40)) (some 62)), renewing [(.endV (.var 40), none), (.transfer (.var 72) (.var 40), none)], once (.readV (.var 40)) (some 61), ok 1 0]) [renew]

/-- CF-T43, B5-T13: on the error, nothing is replaced: `x` still contains 4, which the `errdefer` reads. The effects of the callee, its read included, stay done. -/
theorem assign_failed (m : Mach) : Walked (assigning) m (opening 6 ++ [.write 9 11 [4], .open 3, .derive 9 11 .observe, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12, 13] 4, .write 14 15 [0], .read 11 11, .swap 2 false,
      .write 15 18 [5], .write 15 17 [2], .move 15 16 13 12, .exit, .read 10 13, .move 10 14 8 10, .write 8 9 [2], .free 12, .read 9 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 128 [false] ?_
  decide +kernel

/-- CF-T43, B5-T13, the twin: on the success, the old value ends, then the O4 puts the new one in the same place 11, which is valid again. -/
theorem assign_replaced (m : Mach) : Walked (assigning) m (opening 6 ++ [.write 9 11 [4], .open 3, .derive 9 11 .observe, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12, 13] 4, .write 14 15 [0], .read 11 11, .swap 2 true,
      .write 15 18 [8], .write 15 17 [7], .move 15 16 13 12, .exit, .read 10 13, .endV 11, .move 10 14 9 11, .free 12, .read 9 11, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 130 [true] ?_
  decide +kernel

/-- The destination of the replacement is the unit 60, which has ended when the value comes. -/
def lateTarget : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), .scope { id := 5, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), leaf, [(60, 0)]⟩ } .skip, renewing [(.transfer (.var 72) (.var 60), none)], ok 1 0]) [renew]

/-- B5-T13: the place that was designated before the call has ended when the value comes. The O4 is refused at S1 §63.1, for its destination. -/
theorem target_dead (m : Mach) : Walked (lateTarget) m (opening 6 ++ [.write 9 11 [4], .open 1, .free 12, .open 3, .derive 9 11 .observe, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13, 14] 4, .write 15 16 [0], .read 12 11,
      .swap 2 true, .write 16 19 [8], .write 16 18 [7], .move 16 17 14 13, .exit, .read 11 14]) (Refuses (lateTarget) (.move 11 15 10 12) (63, 1, 2)) := by
  refine walked 100 [true] ?_
  decide +kernel

/-- The route of the replacement is a derived authority on `x`, which has ended. -/
def lateRoute : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), once (.derive (.var 40) .modify) (some 53), once (.release (.var 53)), renewing [(.endV (.var 40), none), (.transfer (.var 72) (.var 53), none)], ok 1 0]) [renew]

/-- What the control of the function asks is disciplined for its result authority 5, with the routes that an acceptance declares for its plan (B3.2.2; B4.6.2). -/
def Obeyed (P : Program Θk Empty) (σ : Config (Ctl Θk Empty)) : Prop :=
  OptP (σ.Q 0) (fun q => OptP (q.cur.ask P q.env) (fun k => Disciplined 5 (σ.st.S.view 0) q.env k ((slotted fun _ => partsAt 70 : Declared Θk).routes 40 6 6 k)) False) False

instance (P : Program Θk Empty) (σ : Config (Ctl Θk Empty)) : Decidable (Obeyed P σ) := by unfold Obeyed; infer_instance

/-- B5-T13, B3.2.2: the next request is the O4 of the replacement, whose destination is designated by the authority 10, which has ended. The kernel accepts it, by another right on the place. The declared witness of this operand does not agree with the state: the request is not disciplined. A
replacement whose value depends on what it ends is `anchor_destroyed`. -/
theorem route_dead (m : Mach) : Walked (lateRoute) m (opening 6 ++ [.write 9 11 [4], .derive 9 11 .modify, .release 10, .open 3, .derive 9 11 .observe, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13, 14] 4, .write 15 15 [0],
      .read 12 11, .swap 2 true, .write 16 18 [8], .write 16 17 [7], .move 16 16 14 12, .exit, .read 11 13,
      .endV 11]) (fun σ => (Paths.pending lateRoute σ).map (eventOf · .none) = some (.move 11 14 10 11) ∧ Check 0 (.transfer 11 14 10 11 : Demand Θk) σ.st.S σ.st.V ∧ (σ.st.S.A[10]?).map (·.active) = some false ∧ ¬ Obeyed lateRoute σ) := by
  refine walked 102 [true] ?_
  decide +kernel

/-- The twin, in `assigning`: the same O4, which designates the place by its owner 9, is disciplined with the same routes. -/
theorem route_live (m : Mach) : Walked (assigning) m (opening 6 ++ [.write 9 11 [4], .open 3, .derive 9 11 .observe, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12, 13] 4, .write 14 15 [0], .read 11 11, .swap 2 true,
      .write 15 18 [8], .write 15 17 [7], .move 15 16 13 12, .exit, .read 10 13, .endV 11]) (fun σ => (Paths.pending assigning σ).map (eventOf · .none) = some (.move 10 14 9 11) ∧ Obeyed assigning σ) := by
  refine walked 99 [true] ?_
  decide +kernel

/-! ## A receiver left incomplete (B-04, sequential part) -/

/-- The parts of the pair that the parameter 10 designates (B1.4.6). -/
def part (k x : Nat) : PlanK := once (.pure (.field k) [.var 10]) (some x)

/-- `refresh(mut w, io)`: extracts the first part of `w` through an alias that ends just after, ends the extracted value, and replaces it by what `ask` gives; `first` asks before the extraction. -/
def refresh (first : Bool) : FuncK where
  name := 57
  sig := { params := [⟨.modify, pair⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { slots := 1, params := [10, 12], result := 11, locals := [(41, leaf), (42, leaf)], ret := 90 }
  decode := some decoding
  body := .scope { id := 1 } (.seq (part 1 20) (steps ((if first then [asks [(.transfer (.var 72) (.var 42), none)], extract, once (.transfer (.var 42) (.var 20))]
    else [extract, asks [(.transfer (.var 72) (.var 20), none)]]) ++ [ok 1 0])))
where
  extract : PlanK := steps [once (.derive (.var 20) .modify) (some 44), once (.transfer (.var 44) (.var 41)), once (.release (.var 44)), once (.endV (.var 41))]
  asks (ex : List (Head Θk Empty × Option Nat)) : PlanK := tries T (fallibleCall 70 70 (fun d => { fn := 41, site := 7, args := [{ param := 0, opd := .var 12, held := 76, taken := 77 }], dest := d }) ask.sig) ex 1

/-- The entry has the pair 3 with the values 7 and 8, calls `refresh` on it, and then reads its first part. -/
def refreshing (first : Bool) : Program Θk Empty := scene [pair, pair] [refresh first, ask] (steps [once (.write (.var 4) (datum 7)), once (.write (.var 5) (datum 8)),
  ({ fn := 57, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }, { param := 1, opd := .var 2, held := 52, taken := 53 }], dest := some ⟨.var 6, 54⟩ } : SiteK).plan (refresh first).sig, once (.readV (.var 4)) (some 21)])

/-- B-04: the field is extracted before the replacement is there, and the error of `ask` gives back an incomplete receiver. Its alias 14 has ended just after the extraction, and the extracted value has its own end: neither restores the field. The caller, which owns the whole, is refused at S1 §66.1. -/
theorem refresh_incomplete (m : Mach) : Walked (refreshing false) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [7], .write 3 5 [8], .derive 3 3 .observe, .derive 2 2 .observe, .release 5, .derive 3 3 .modify, .derive 4 6 .modify,
      .enter [7, 6, 8] 7, .write 9 9 [0], .derive 7 4 .modify, .move 14 4 12 14, .release 14, .endV 14, .open 3, .derive 6 2 .observe, .derive 15 16 .modify, .enter [16, 17] 4, .write 18 19 [0], .swap 2 false, .write 19 22 [5],
      .write 19 21 [2], .move 19 20 17 16, .exit, .read 15 17, .move 15 18 11 13, .write 11 12 [2], .free 16, .move 11 11 8 6, .exit] (Refuses (refreshing false) (.read 3 4) (66, 1, 2)) := by
  refine walked 136 [false] ?_
  decide +kernel

/-- B-04, the twin: the replacement is acquired before the extraction. The failure comes before the consumption, and the receiver is as it was. -/
theorem refresh_whole (m : Mach) : Walked (refreshing true) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [7], .write 3 5 [8], .derive 3 3 .observe, .derive 2 2 .observe, .release 5, .derive 3 3 .modify, .derive 4 6 .modify,
      .enter [7, 6, 8] 7, .write 9 9 [0], .open 3, .derive 6 2 .observe, .derive 14 16 .modify, .enter [15, 16] 4, .write 17 19 [0], .swap 2 false, .write 18 22 [5], .write 18 21 [2], .move 18 20 16 16, .exit, .read 14 17, .move 14 18 11 13,
      .write 11 12 [2], .free 16, .move 11 11 8 6, .exit, .read 3 4, .exit] (Over 7) := by
  refine walked 127 [false] ?_
  decide +kernel

/-- The same function on a success: the extraction, then the replacement at once. -/
theorem refresh_replaced (m : Mach) : Walked (refreshing true) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [7], .write 3 5 [8], .derive 3 3 .observe, .derive 2 2 .observe, .release 5, .derive 3 3 .modify, .derive 4 6 .modify,
      .enter [7, 6, 8] 7, .write 9 9 [0], .open 3, .derive 6 2 .observe, .derive 14 16 .modify, .enter [15, 16] 4, .write 17 19 [0], .swap 2 true, .write 18 22 [1], .write 18 21 [7], .move 18 20 16 16, .exit, .read 14 17, .move 14 18 13 15,
      .free 16, .derive 7 4 .modify, .move 19 4 12 14, .release 19, .endV 14, .move 13 15 7 4, .write 11 13 [1], .write 11 12 [7], .move 11 11 8 6, .exit, .read 3 4, .exit] (Over 1) := by
  refine walked 145 [true] ?_
  decide +kernel

/-- The consuming variant: `take(move x, 0)` twice on the same source, or on two values. -/
def twiceTaken (y : Nat) : Program Θk Empty := scene [leaf, leaf] [take] (steps [once (.write (.var 3) (datum 7)), once (.write (.var 4) (datum 8)), taking 3 50, taking y 60]) where
  taking (x n : Nat) : PlanK := ({ fn := 42, site := n, args := [{ param := 0, opd := .var x, held := n, taken := n + 1 }, { param := 1, opd := datum 0, held := n + 2, taken := n + 3 }] } : SiteK).plan take.sig

/-- B-04, the consuming variant: a second call on the source that the first one has consumed. Its O4 is refused at S1 §63.3. -/
theorem taken_again (m : Mach) : Walked (twiceTaken 3) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [7], .write 4 4 [8], .derive 3 3 .observe, .release 5, .derive 3 3 .modify, .enter [6] 3, .write 7 5 [0], .move 6 3 8 6,
      .write 9 7 [0], .read 8 6, .read 9 7, .exit, .derive 3 3 .observe, .release 10, .derive 3 3 .modify, .enter [11] 3, .write 12 8 [0]] (Refuses (twiceTaken 3) (.move 11 3 13 9) (63, 3, 1)) := by
  refine walked 70 [] ?_
  decide +kernel

/-- The twin: the second call has a value of its own. -/
theorem taken_fresh (m : Mach) : Walked (twiceTaken 4) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [7], .write 4 4 [8], .derive 3 3 .observe, .release 5, .derive 3 3 .modify, .enter [6] 3, .write 7 5 [0], .move 6 3 8 6,
      .write 9 7 [0], .read 8 6, .read 9 7, .exit, .derive 4 4 .observe, .release 10, .derive 4 4 .modify, .enter [11] 3, .write 12 8 [0], .move 11 4 13 9, .write 14 10 [0], .read 13 9, .read 14 10, .exit,
      .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 85 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
