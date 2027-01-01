import Ern.Corpus.ControlFlowPointers
import Ern.ControlFlow.Callable

/-!
# Control flow corpus: the second invocation of a callable (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.7.1–4, B6.8.1 and B6.5.4, on both machines:

* `argued_refused`, `argued_ended`: the view that a first call has given on another argument prevents the second call at the O1 of this argument. The environment has not changed. After the end of the view the second call is entered;
* `viewed_twice`: two calls with the same mode on the receiver, whose views go to distinct places, with the first view still active;
* `lost_silent`, `restored_runs`, `restored_blocked`: a capture whose authority was ended, although its leaf is `Init`; its reinstallation; and the same reinstallation with a view that still blocks an argument;
* `emptied_*`, `ahead_*`, `mended_*`: the order of an extraction and of a preparation that can fail (B-04), and the reuse of the environment after the error;
* `nested_refused`, `nested_released`, `nested_observed`, `nested_apart`: a recursive call on the same environment under a view, without it, in observation, and on another environment;
* `twice_refused`, `twice_renewed`, `kept_runs`: a second consumption, whose local receiver is a fresh place; the same after a legal initialization of the place; and an error before the consumption.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Reinvoked

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## Another argument, and a view that remains (B6.7.3) -/

/-- `watch(&e, &a) -> view`: reads through the capture of `e`, and gives a view of `a`. -/
def watch : FuncK where
  name := 64
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩], result := some leaf }
  schema := { params := [10, 12], result := 11 }
  body := steps [once (.follow (.var 10) leaf) (some 30), once (.readV (.var 30)) (some 31), once (.derive (.var 12) .observe) (some 32), once (.install (.var 32) (.var 11))]

/-- `change(&e, mut a)`: reads through the capture of `e`, and writes `a`. -/
def change : FuncK where
  name := 65
  sig := { params := [⟨.observe, leaf⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 12] }
  body := steps [once (.follow (.var 10) leaf) (some 30), once (.readV (.var 30)) (some 31), once (.write (.var 12) (datum 8))]

def watching (n d : Nat) : PlanK := ({ fn := 64, site := n, args := [{ param := 0, opd := .var 4, held := n, taken := n + 1 }, { param := 1, opd := .var 5, held := n + 2, taken := n + 3 }], dest := some ⟨.var d, n + 4⟩ } : SiteK).plan watch.sig

def changing (n : Nat) : PlanK := ({ fn := 65, site := n, args := [{ param := 0, opd := .var 4, held := n, taken := n + 1 }, { param := 1, opd := .var 5, held := n + 2, taken := n + 3 }] } : SiteK).plan change.sig

/-- The environment is the place 4, which holds an observation of the external place 3; the argument is the place 5; the views go to 6 and 7. -/
def seeing (p : List PlanK) : Program Θk Empty := scene [leaf, leaf, leaf, leaf, leaf] [watch, change] (steps ([once (.write (.var 3) (datum 1)), once (.write (.var 5) (datum 2)), once (.derive (.var 3) .observe) (some 50), once (.install (.var 50) (.var 4))] ++ p))

/-- The view of the place `d` is ended through this place. -/
def parting (d x : Nat) : PlanK := .seq (once (.follow (.var d) leaf) (some x)) (once (.release (.var x)))

def argued (ended : Bool) : Program Θk Empty := seeing [watching 80 6, if ended then parting 6 45 else .skip, changing 90]

/-- **The blocked argument** (B6.7.3): the first call has given a view of the place 5. The second one reserves both operands, ends the reservation of 5, and its O1 `Modify` is refused. The interface and the environment are those of the first call. -/
theorem argued_refused (m : Mach) : Walked (argued false) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 5 5 [2], .derive 3 3 .observe, .install 8 4, .derive 4 4 .observe, .derive 5 5 .observe, .derive 6 6 .modify,
      .enter [9, 10, 11] 2, .write 12 8 [0], .read 9 4, .read 8 3, .derive 10 5 .observe, .install 14 9, .move 13 9 11 6, .exit, .derive 4 4 .observe, .derive 5 5 .observe, .release 16] (Refuses (argued false) (.derive 5 5 .modify) (60, 2, 3)) := by
  refine walked 78 [] ?_
  decide +kernel

/-- The environment is as before the first call at this point: it holds its authority, which is active, on the same place, and its leaf is `Init`. -/
theorem argued_whole (m : Mach) : ∃ l, Walked (argued false) m l fun σ => Refuses (argued false) (.derive 5 5 .modify) (60, 2, 3) σ ∧ stored σ.st.S 4 = some 8 ∧ σ.st.S.I 4 = .init ∧ pointee σ.st.S leaf 8 = some 3 := by
  have h : ((walk (argued false) .typed 78 [] (argued false).init []).map fun t => decide (Refuses (argued false) (.derive 5 5 .modify) (60, 2, 3) t.2 ∧ stored t.2.st.S 4 = some 8 ∧ t.2.st.S.I 4 = .init ∧ pointee t.2.st.S leaf 8 = some 3)) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t.1.reverse, walked 78 [] (by rw [h₁, Option.map_some, h₂])⟩

/-- A refused request that is no O6 prevents the invocation from the configuration where it is asked for (`blocked`), whatever the callable and its contract are. -/
theorem refused_uninvocable {P : Program Θk Empty} {m : Mach} {l : List Event} {k : Event} {x : Calls.At} (h : Walked P m l (Refuses P k x)) (hk : k.listed = true) (hne : ∀ ps n, k ≠ .enter ps n) :
    ∃ h σ, Run (Step P (Ext.empty Θk) m) (.running P.init) h (.running σ) ∧ eventsOf h = l ∧ ∀ (T : Table Θk Empty) (C : Callable Θk Empty) (cl : Call) (K : List (Kont Θk Empty)), ¬ CanInvoke T m P 0 C cl K σ := by
  obtain ⟨h, σ, hr, hl, hx⟩ := h
  refine ⟨h, σ, hr, hl, fun T C cl K => blocked (hx.rejects fun d hd => ?_) fun q cl' hq hu hc => ?_⟩
  · have := hx.1; rw [hd] at this
    cases Option.some.inj this
    cases d <;> first | trivial | cases hk
  · have h₁ := hx.1
    unfold Paths.pending at h₁
    rw [hq, Option.bind_some] at h₁
    cases hr' : request P q with
    | none => rw [hr'] at h₁; cases h₁
    | some r =>
      rcases request_user hu hr' with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl'', t', h, he, rfl⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;> rw [hc] at h <;> cases h
      rw [hr'] at h₁
      exact hne _ _ (Option.some.inj h₁).symm

theorem argued_blocked (m : Mach) : ∃ h σ, Run (Step (argued false) (Ext.empty Θk) m) (.running (argued false).init) h (.running σ) ∧ ∀ (T : Table Θk Empty) (C : Callable Θk Empty) (cl : Call) (K : List (Kont Θk Empty)), ¬ CanInvoke T m (argued false) 0 C cl K σ :=
  have ⟨h, σ, hr, _, hn⟩ := refused_uninvocable (argued_refused m) rfl nofun
  ⟨h, σ, hr, hn⟩

/-- The view is ended, and the same second call is entered. -/
theorem argued_ended (m : Mach) : Walked (argued true) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 5 5 [2], .derive 3 3 .observe, .install 8 4, .derive 4 4 .observe, .derive 5 5 .observe, .derive 6 6 .modify,
      .enter [9, 10, 11] 2, .write 12 8 [0], .read 9 4, .read 8 3, .derive 10 5 .observe, .install 14 9, .move 13 9 11 6, .exit, .read 6 6, .release 14, .derive 4 4 .observe, .derive 5 5 .observe, .release 16, .derive 5 5 .modify,
      .enter [15, 17] 1, .write 18 10 [0], .read 15 4, .read 8 3, .write 17 5 [8], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 106 [] ?_
  decide +kernel

/-- **Two calls with an active view between them** (B6.7.3): the receiver and the argument have the same modes, and the destinations are distinct. Both views are read at the end. -/
def viewed : Program Θk Empty := seeing [watching 80 6, watching 90 7, once (.follow (.var 6) leaf) (some 45), once (.readV (.var 45)) (some 46), once (.follow (.var 7) leaf) (some 47), once (.readV (.var 47)) (some 48)]

theorem viewed_twice (m : Mach) : Walked (viewed) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 5 5 [2], .derive 3 3 .observe, .install 8 4, .derive 4 4 .observe, .derive 5 5 .observe, .derive 6 6 .modify,
      .enter [9, 10, 11] 2, .write 12 8 [0], .read 9 4, .read 8 3, .derive 10 5 .observe, .install 14 9, .move 13 9 11 6, .exit, .derive 4 4 .observe, .derive 5 5 .observe, .derive 7 7 .modify, .enter [15, 16, 17] 2, .write 18 10 [0],
      .read 15 4, .read 8 3, .derive 16 5 .observe, .install 20 11, .move 19 11 17 7, .exit, .read 6 6, .read 14 5, .read 7 7, .read 20 5, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ [46, 48].map (seenAt σ) = [some (.data [2]), some (.data [2])] := by
  refine walked 113 [] ?_
  decide +kernel

/-! ## The repair of a capture (B6.5.4; B6.7.1) -/

/-- The authority of the environment is ended through its field; `p` follows. -/
def losing (p : List PlanK) : Program Θk Empty := seeing ([parting 4 45] ++ p)

/-- The field is filled again with another observation of the place 3. -/
def refilling : PlanK := .seq (once (.derive (.var 3) .observe) (some 51)) (once (.install (.var 51) (.var 4)))

/-- **The invocation after the O3 of the capture**: the O6 is legal, since the leaf is `Init`, and the callee reads the residue, which designates nothing: its next access has no request. -/
theorem lost_silent (m : Mach) : Walked (losing [changing 90]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 5 5 [2], .derive 3 3 .observe, .install 8 4, .read 4 4, .release 8, .derive 4 4 .observe,
      .derive 5 5 .observe, .release 10, .derive 5 5 .modify, .enter [9, 11] 1, .write 12 8 [0], .read 9 4] fun σ => Paths.pending (losing [changing 90]) σ = none ∧ (standing σ).map (·.1) = some .entry := by
  refine walked 58 [] ?_
  decide +kernel

/-- The authority has another identity after the repair, and the call is entered. -/
theorem restored_runs (m : Mach) : Walked (losing [refilling, changing 90]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 5 5 [2], .derive 3 3 .observe, .install 8 4, .read 4 4, .release 8, .derive 3 3 .observe,
      .install 9 4, .derive 4 4 .observe, .derive 5 5 .observe, .release 11, .derive 5 5 .modify, .enter [10, 12] 1, .write 13 8 [0], .read 10 4, .read 9 3, .write 12 5 [8], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 71 [] ?_
  decide +kernel

/-- **The repair is not enough** (B6.7.3): with a view of the argument, the call that follows the same repair is refused at the O1 of this argument. -/
theorem restored_blocked (m : Mach) : Walked (seeing [watching 80 6, parting 4 45, refilling, changing 90]) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 5 5 [2], .derive 3 3 .observe, .install 8 4,
      .derive 4 4 .observe, .derive 5 5 .observe, .derive 6 6 .modify, .enter [9, 10, 11] 2, .write 12 8 [0], .read 9 4, .read 8 3, .derive 10 5 .observe, .install 14 9, .move 13 9 11 6, .exit, .read 4 4, .release 8, .derive 3 3 .observe,
      .install 15 4, .derive 4 4 .observe, .derive 5 5 .observe, .release 17] (Refuses (seeing [watching 80 6, parting 4 45, refilling, changing 90]) (.derive 5 5 .modify) (60, 2, 3)) := by
  refine walked 88 [] ?_
  decide +kernel

/-! ## The order of an extraction (B6.7.2; B-04) -/

/-- The order of `refill`: the extraction first; the preparation first; or the extraction first, with a restoration on the error. -/
inductive Order where
  | first
  | last
  | mended

/-- `refill(io, mut e) !`: gives to `e.buffer`, the element 1 of `e`, the value of a preparation that can fail, and ends the previous value. The local 70 receives the previous value. -/
def refill (o : Order) : FuncK where
  name := 66
  sig := { params := [⟨.observe, leaf⟩, ⟨.modify, pair⟩], result := some pair, channel := some twoWay }
  schema := { slots := 1, params := [10, 12], result := 11, locals := [(70, leaf)], ret := 90 }
  decode := some decoding
  body := .scope { id := 1 } (.seq (once (.pure (.field 1) [.var 12]) (some 71)) (match o with
    | .first => steps [once (.transfer (.var 71) (.var 70)), tryAsk 50 60 0, once (.write (.var 71) (.var 60)), once (.endV (.var 70)), ok 1 1]
    | .last => steps [tryAsk 50 60 0, once (.transfer (.var 71) (.var 70)), once (.write (.var 71) (.var 60)), once (.endV (.var 70)), ok 1 1]
    | .mended => steps [once (.transfer (.var 71) (.var 70)), onError 7 (once (.transfer (.var 70) (.var 71))), tryAsk 50 60 0, once (.write (.var 71) (.var 60)), once (.endV (.var 70)), ok 1 1]))

/-- The environment is the pair 6, whose second element is ordinary. The entry calls `refill`, then reads both elements of the environment through a call. -/
def gaze : FuncK where
  name := 67
  sig := { params := [⟨.observe, pair⟩] }
  schema := { params := [10] }
  body := .seq (once (.pure (.field 1) [.var 10]) (some 20)) (once (.readV (.var 20)) (some 30))

def refilled (o : Order) : Program Θk Empty := scene [pair, pair] [refill o, gaze, ask] (steps [once (.write (.var 7) (datum 4)), once (.write (.var 8) (datum 6)),
  ({ fn := 66, args := [{ param := 0, opd := .var 2, held := 22, taken := 23 }, { param := 1, opd := .var 6, held := 24, taken := 25 }], dest := some ⟨.var 3, 26⟩ } : SiteK).plan (refill o).sig,
  ({ fn := 67, site := 1, args := [{ param := 0, opd := .var 6, held := 27, taken := 28 }] } : SiteK).plan gaze.sig])

/-- **The extraction first** (B6.7.2): on the error the call returns, and the kernel accepts it. The first element is a hole, so the environment is not whole, and the next call is refused at its read. -/
theorem emptied_refused (m : Mach) : Walked (refilled .first) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 7 [4], .write 4 8 [6], .derive 2 2 .observe, .derive 4 6 .observe, .release 6, .derive 4 6 .modify, .derive 3 3 .modify,
      .enter [5, 7, 8] 6, .write 9 9 [0], .move 7 7 12 14, .open 3, .derive 5 2 .observe, .derive 13 15 .modify, .enter [14, 15] 4, .write 16 18 [0], .swap 2 false, .write 17 21 [5], .write 17 20 [2], .move 17 19 15 15, .exit, .read 13 16,
      .move 13 17 11 13, .write 11 12 [2], .free 15, .move 11 11 8 3, .exit, .derive 4 6 .observe, .enter [18] 1, .write 19 22 [0]] (Refuses (refilled .first) (.read 18 7) (66, 1, 2)) := by
  refine walked 146 [false] ?_
  decide +kernel

theorem emptied_success (m : Mach) : Walked (refilled .first) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 7 [4], .write 4 8 [6], .derive 2 2 .observe, .derive 4 6 .observe, .release 6, .derive 4 6 .modify, .derive 3 3 .modify,
      .enter [5, 7, 8] 6, .write 9 9 [0], .move 7 7 12 14, .open 3, .derive 5 2 .observe, .derive 13 15 .modify, .enter [14, 15] 4, .write 16 18 [0], .swap 2 true, .write 17 21 [1], .write 17 20 [7], .move 17 19 15 15, .exit, .read 13 16,
      .read 13 17, .free 15, .write 7 7 [1], .endV 14, .write 11 13 [1], .write 11 12 [7], .move 11 11 8 3, .exit, .derive 4 6 .observe, .enter [18] 1, .write 19 22 [0], .read 18 7, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 160 [true] ?_
  decide +kernel

/-- **The preparation first**: the error leaves the environment as it was. -/
theorem ahead_error (m : Mach) : Walked (refilled .last) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 7 [4], .write 4 8 [6], .derive 2 2 .observe, .derive 4 6 .observe, .release 6, .derive 4 6 .modify, .derive 3 3 .modify,
      .enter [5, 7, 8] 6, .write 9 9 [0], .open 3, .derive 5 2 .observe, .derive 13 15 .modify, .enter [14, 15] 4, .write 16 18 [0], .swap 2 false, .write 17 21 [5], .write 17 20 [2], .move 17 19 15 15, .exit, .read 13 16, .move 13 17 11 13,
      .write 11 12 [2], .free 15, .move 11 11 8 3, .exit, .derive 4 6 .observe, .enter [18] 1, .write 19 22 [0], .read 18 7, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 148 [false] ?_
  decide +kernel

theorem ahead_success (m : Mach) : Walked (refilled .last) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 7 [4], .write 4 8 [6], .derive 2 2 .observe, .derive 4 6 .observe, .release 6, .derive 4 6 .modify, .derive 3 3 .modify,
      .enter [5, 7, 8] 6, .write 9 9 [0], .open 3, .derive 5 2 .observe, .derive 13 15 .modify, .enter [14, 15] 4, .write 16 18 [0], .swap 2 true, .write 17 21 [1], .write 17 20 [7], .move 17 19 15 15, .exit, .read 13 16, .read 13 17, .free 15,
      .move 7 7 12 14, .write 7 7 [1], .endV 14, .write 11 13 [1], .write 11 12 [7], .move 11 11 8 3, .exit, .derive 4 6 .observe, .enter [18] 1, .write 19 22 [0], .read 18 7, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 160 [true] ?_
  decide +kernel

/-- **The restoration on the error**: the registered action gives the previous value back, before the O7. -/
theorem mended_error (m : Mach) : Walked (refilled .mended) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 7 [4], .write 4 8 [6], .derive 2 2 .observe, .derive 4 6 .observe, .release 6, .derive 4 6 .modify, .derive 3 3 .modify,
      .enter [5, 7, 8] 6, .write 9 9 [0], .move 7 7 12 14, .open 3, .derive 5 2 .observe, .derive 13 15 .modify, .enter [14, 15] 4, .write 16 18 [0], .swap 2 false, .write 17 21 [5], .write 17 20 [2], .move 17 19 15 15, .exit, .read 13 16,
      .move 13 17 11 13, .write 11 12 [2], .free 15, .move 12 14 7 7, .move 11 11 8 3, .exit, .derive 4 6 .observe, .enter [18] 1, .write 19 22 [0], .read 18 7, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 161 [false] ?_
  decide +kernel

/-! ## The reentrancy (B6.7.4) -/

/-- `again(m e, n)`: takes a view of `e`, ends it if `ended`, and calls itself once, on `e` or on its own local 14. -/
def again (md : Passing) (ended own : Bool) : FuncK where
  name := 68
  sig := { params := [⟨md, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12], locals := [(14, leaf)] }
  body := steps [once (.write (.var 14) (datum 3)), once (.derive (.var 10) .observe) (some 31), if ended then once (.release (.var 31)) else .skip, once (.readV (.var 12)) (some 32),
    .cond (.var 32) (({ fn := 68, args := [{ param := 0, opd := .var (if own then 14 else 10), held := 33, taken := 34 }, { param := 1, opd := datum 0, held := 35, taken := 36 }] } : SiteK).plan { params := [⟨md, leaf⟩, ⟨.copy, leaf⟩] }) .skip]

def nested (md : Passing) (ended own : Bool) : Program Θk Empty := scene [leaf] [again md ended own] (steps [once (.write (.var 3) (datum 1)),
  ({ fn := 68, args := [{ param := 0, opd := .var 3, held := 22, taken := 23 }, { param := 1, opd := datum 1, held := 24, taken := 25 }] } : SiteK).plan (again md ended own).sig])

theorem nested_refused (m : Mach) : Walked (nested .modify false false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 3, .write 6 4 [0], .write 7 5 [1],
      .write 8 6 [3], .derive 5 3 .observe, .read 7 5, .derive 5 3 .observe, .release 10] (Refuses (nested .modify false false) (.derive 5 3 .modify) (60, 2, 3)) := by
  refine walked 62 [] ?_
  decide +kernel

theorem nested_released (m : Mach) : Walked (nested .modify true false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 3, .write 6 4 [0], .write 7 5 [1],
      .write 8 6 [3], .derive 5 3 .observe, .release 9, .read 7 5, .derive 5 3 .observe, .release 10, .derive 5 3 .modify, .enter [11] 3, .write 12 7 [0], .write 13 8 [0], .write 14 9 [3], .derive 11 3 .observe, .release 15, .read 13 8, .exit,
      .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 96 [] ?_
  decide +kernel

theorem nested_observed (m : Mach) : Walked (nested .observe false false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .enter [4] 3, .write 5 4 [0], .write 6 5 [1], .write 7 6 [3], .derive 4 3 .observe,
      .read 6 5, .derive 4 3 .observe, .enter [9] 3, .write 10 7 [0], .write 11 8 [0], .write 12 9 [3], .derive 9 3 .observe, .read 11 8, .exit, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 82 [] ?_
  decide +kernel

theorem nested_apart (m : Mach) : Walked (nested .modify false true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 3, .write 6 4 [0], .write 7 5 [1],
      .write 8 6 [3], .derive 5 3 .observe, .read 7 5, .derive 8 6 .observe, .release 10, .derive 8 6 .modify, .enter [11] 3, .write 12 7 [0], .write 13 8 [0], .write 14 9 [3], .derive 11 6 .observe, .read 13 8, .exit, .exit,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 94 [] ?_
  decide +kernel

/-! ## The consumption (B6.8.1) -/

/-- `eat(move e)`: reads its local receiver. -/
def eat : FuncK where
  name := 69
  sig := { params := [⟨.move, leaf⟩] }
  schema := { params := [10] }
  body := once (.readV (.var 10)) (some 30)

def eating (x n : Nat) : PlanK := ({ fn := 69, site := n, args := [{ param := 0, opd := .var x, held := n, taken := n + 1 }] } : SiteK).plan eat.sig

/-- The place 3 is consumed twice, with a legal initialization between both if `renewed`. -/
def eaten (renewed : Bool) : Program Θk Empty := scene [leaf] [eat] (steps [once (.write (.var 3) (datum 5)), eating 3 80, if renewed then once (.write (.var 3) (datum 6)) else .skip, eating 3 90])

/-- **The second consumption** (B6.8.1): the entry is legal, and its O4 is refused because the source is `Moved`. The local receiver of this call is a fresh place, so the destination is not the obstacle. -/
theorem twice_refused (m : Mach) : Walked (eaten false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 2, .write 6 4 [0], .move 5 3 7 5, .read 7 5, .exit,
      .derive 3 3 .observe, .release 8, .derive 3 3 .modify, .enter [9] 2, .write 10 6 [0]] (Refuses (eaten false) (.move 9 3 11 7) (63, 3, 1)) := by
  refine walked 59 [] ?_
  decide +kernel

/-- After a legal initialization of the place, it has a new instance. -/
theorem twice_renewed (m : Mach) : Walked (eaten true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 2, .write 6 4 [0], .move 5 3 7 5, .read 7 5, .exit,
      .write 3 3 [6], .derive 3 3 .observe, .release 8, .derive 3 3 .modify, .enter [9] 2, .write 10 6 [0], .move 9 3 11 7, .read 11 7, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 69 [] ?_
  decide +kernel

/-- `eat2(move e, v)`, whose second operand can fail. On the error, the registered action consumes the instance, which was not transferred. -/
def pairing : FuncK where
  name := 70
  sig := { params := [⟨.move, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12] }
  body := once (.readV (.var 10)) (some 30)

def keeping : Program Θk Empty := calls [(40, leaf)] (.scope { id := 1 } (steps [once (.write (.var 40) (datum 5)), onError 7 (eating 40 92),
  ({ fn := 70, site := 3, args := [{ param := 0, opd := .var 40, held := 80, taken := 81 }, { param := 1, eval := tryAsk 50 60 0, opd := .var 60, held := 82, taken := 83 }] } : SiteK).sealed pairing.sig, ok 1 1])) [ask, eat, pairing]

/-- **An error before the consumption** (B6.8.1): the reservation is withdrawn, and the instance is still there for another consumption. -/
theorem kept_runs (m : Mach) : Walked (keeping) m (Scenes.opening 6 ++ [.write 9 11 [5], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 false, .write 15 18 [5],
      .write 15 17 [2], .move 15 16 13 12, .exit, .read 11 13, .move 11 14 8 10, .write 8 9 [2], .free 12, .release 10, .derive 9 11 .observe, .release 16, .derive 9 11 .modify, .enter [17] 2, .write 18 19 [0], .move 17 11 19 20, .read 19 20,
      .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 2 σ := by
  refine walked 159 [false] ?_
  decide +kernel

theorem consumed_runs (m : Mach) : Walked (keeping) m (Scenes.opening 6 ++ [.write 9 11 [5], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 true, .write 15 18 [1],
      .write 15 17 [7], .move 15 16 13 12, .exit, .read 11 13, .read 11 14, .free 12, .release 10, .derive 9 11 .modify, .enter [16] 3, .write 17 19 [0], .move 16 11 18 20, .write 19 21 [1], .read 18 20, .exit, .write 8 10 [1], .write 8 9 [7],
      .move 8 8 5 3, .exit, .read 3 4, .exit]) fun σ => Over 7 σ := by
  refine walked 153 [true] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Reinvoked
