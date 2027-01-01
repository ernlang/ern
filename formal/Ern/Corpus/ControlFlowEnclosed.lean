import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: the supports of an environment and its duties (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, on both machines:
* `signalled_runs`, `plain_refused` (B6.6.1–3): a receiver in observation, whose capture is an observation of the shared cell 2: an O11 through it, under its own contract, and an O10;
* `enclosed_refused`, `enclosed_ended` (B6.9.3): an environment of an outer scope that observes a unit of an inner one: the O13 of the unit, and the same after the end of the capture;
* `turning_runs` (B6.9.3): an environment that captures the activation of each turn of a loop: the two units are distinct;
* `outside_runs` (B6.8.2, B6.8.4): a resource that stays outside the environment, which has a compatible access to it: the environment ends without a terminator, and the owner of the resource closes it;
* `reported_owes`, `reported_runs` (B6.8.3): a terminator whose error only carries a diagnostic, while its receiver still has its duty; and the same function that discharges the duty before this error;
* `partial_owes`, `partial_runs`, `stored_owes`, `stored_runs` (B6.8.4): a duty in one part of an aggregate whose other part is `Uninit`; and a duty in a storage whose owner is `Uninit`;
* `named_runs`, `named_owes` (B6.8.2, B6.8.4): a named state with a separate terminator, after two uses that do not consume it; and the same state left without it.

The content 99 of a value owes its end, and `drop` discharges it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Enclosed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## An ordinary write and a shared one (B6.6.1–3; S2 C38) -/

/-- `signal(&e)`: writes 1 in the cell that the environment observes, by an O11 or by an O10. -/
def signal (shared : Bool) : FuncK where
  name := 50
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := steps [once (.follow (.var 10) leaf) (some 30), once (if shared then .store (.var 30) (some .seqCst) (datum 1) else .write (.var 30) (datum 1))]

def signalled (shared : Bool) : Program Θk Empty := scene [leaf] [signal shared] (steps [once (.derive (.var 2) .observe) (some 50), once (.install (.var 50) (.var 3)),
  ({ fn := 50, args := [{ param := 0, opd := .var 3, held := 20, taken := 21 }] } : SiteK).plan (signal shared).sig])

theorem signalled_runs (m : Mach) : Walked (signalled true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .install 4 3, .derive 3 3 .observe, .enter [5] 1, .write 6 4 [0], .read 5 3, .other, .exit,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 37 [] ?_
  decide +kernel

theorem plain_refused (m : Mach) : Walked (signalled false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .install 4 3, .derive 3 3 .observe, .enter [5] 1, .write 6 4 [0],
      .read 5 3] (Refuses (signalled false) (.write 4 2 [1]) (67, 1, 2)) := by
  refine walked 32 [] ?_
  decide +kernel

/-! ## The boundary of a scope (B6.9.3) -/

/-- The environment 3 observes the unit `70` of the inner scope; the capture can end before this scope. -/
def enclosed (ended : Bool) : Program Θk Empty := scene [leaf] [] (steps [.scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), leaf, [(70, 0)]⟩ }
  (steps ([once (.write (.var 70) (datum 5)), once (.derive (.var 70) .observe) (some 50), once (.install (.var 50) (.var 3)), once (.follow (.var 3) leaf) (some 45), once (.readV (.var 45)) (some 46)] ++ if ended then [once (.release (.var 45))] else []))])

theorem enclosed_refused (m : Mach) : Walked (enclosed false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 1, .write 4 4 [5], .derive 4 4 .observe, .install 5 3, .read 3 3, .read 5 4] (Refuses (enclosed false) (.free 4) (70, 3, 1)) := by
  refine walked 23 [] ?_
  decide +kernel

theorem enclosed_ended (m : Mach) : Walked (enclosed true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 1, .write 4 4 [5], .derive 4 4 .observe, .install 5 3, .read 3 3, .read 5 4, .release 5, .free 4,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 30 [] ?_
  decide +kernel

/-- Two turns of a loop. Each one has its own unit `70`, which contains the number of the turn plus 5, and which the environment 3 captures and gives back; the place 4 counts the turns. -/
def turning : Program Θk Empty := scene [leaf, leaf] [] (steps [once (.write (.var 4) (datum 0)), .block 9 none (.loop (.scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), leaf, [(70, 0)]⟩ }
  (steps [once (.readV (.var 4)) (some 47), once (.pure .plus [.var 47, datum 5]) (some 48), once (.write (.var 70) (.var 48)), once (.derive (.var 70) .observe) (some 50), once (.install (.var 50) (.var 3)), once (.follow (.var 3) leaf) (some 45), once (.readV (.var 45)) (some 46),
    once (.release (.var 45)), once (.write (.var 4) (datum 1)), .cond (.var 47) (.exit ⟨9, .ordinary, 0⟩ none) .skip])))])

/-- **Each turn has a new activation**: the captures 6 and 8 are on two places, 5 and 6, whose contents are 5 and 6. -/
theorem turning_runs (m : Mach) : Walked (turning) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 4 4 [0], .open 1, .read 4 4, .write 5 5 [5], .derive 5 5 .observe, .install 6 3, .read 3 3, .read 6 5, .release 6, .write 4 4 [1],
      .free 5, .open 1, .read 4 4, .write 7 6 [6], .derive 7 6 .observe, .install 8 3, .read 3 3, .read 8 6, .release 8, .write 4 4 [1], .free 6, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 84 [] ?_
  decide +kernel

/-! ## The duties (B6.8.2, B6.8.4) -/

/-- `use(&mut e)`: reads the file through the access that the environment holds, or in the environment itself. -/
def inspect (captured : Bool) : FuncK where
  name := 51
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := steps (if captured then [once (.follow (.var 10) leaf) (some 30), once (.readV (.var 30)) (some 31)] else [once (.readV (.var 10)) (some 31)])

/-- `drop(end self)`: closes the file. -/
def finish : FuncK where
  name := 52
  sig := { params := [⟨.move, leaf⟩], endSelf := true }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 0))

def inspecting (n q : Nat) (captured : Bool) : PlanK := ({ fn := 51, site := n, args := [{ param := 0, opd := .var q, held := 20 + 2 * n, taken := 21 + 2 * n }] } : SiteK).plan (inspect captured).sig
def finishing (q : Nat) : PlanK := ({ fn := 52, site := 9, args := [{ param := 0, opd := .var q, held := 38, taken := 39 }] } : SiteK).plan finish.sig

/-- The file is the place 3, and the environment 4 holds an access to it. -/
def outside : Program Θk Empty := scene [leaf, leaf] [inspect true, finish] (steps [once (.write (.var 3) (datum 99)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 4)), inspecting 1 4 true, inspecting 2 4 true,
  once (.follow (.var 4) leaf) (some 45), once (.release (.var 45)), finishing 3])

/-- **The duty stays with the owner of the resource** (B6.8.2): the access does not transfer it. -/
theorem outside_runs (m : Mach) : Walked (outside) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1, .write 8 5 [0],
      .read 7 4, .read 5 3, .exit, .derive 4 4 .observe, .release 9, .derive 4 4 .modify, .enter [10] 1, .write 11 6 [0], .read 10 4, .read 5 3, .exit, .read 4 4, .release 5, .derive 3 3 .observe, .release 12, .derive 3 3 .modify,
      .enter [13] 2, .write 14 7 [0], .move 13 3 15 8, .write 15 8 [0], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 110 [] ?_
  decide +kernel

/-- The named state is the place 3, which is the file itself; it can be left without its terminator. -/
def namedState (ended : Bool) : Program Θk Empty := scene [leaf] [inspect false, finish] (steps ([once (.write (.var 3) (datum 99)), inspecting 1 3 false, inspecting 2 3 false] ++ if ended then [finishing 3] else []))

theorem named_runs (m : Mach) : Walked (namedState true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 1, .write 6 4 [0], .read 5 3, .exit,
      .derive 3 3 .observe, .release 7, .derive 3 3 .modify, .enter [8] 1, .write 9 5 [0], .read 8 3, .exit, .derive 3 3 .observe, .release 10, .derive 3 3 .modify, .enter [11] 2, .write 12 6 [0], .move 11 3 13 7, .write 13 7 [0], .exit,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 92 [] ?_
  decide +kernel

/-- Two uses that do not consume the state give no end: the O7 of its frame would abandon the duty. -/
theorem named_owes (m : Mach) : Walked (namedState false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 1, .write 6 4 [0], .read 5 3, .exit,
      .derive 3 3 .observe, .release 7, .derive 3 3 .modify, .enter [8] 1, .write 9 5 [0], .read 8 3, .exit] (Owes (namedState false) (.exit)) := by
  refine walked 62 [] ?_
  decide +kernel

/-! ## A diagnostic alone (B6.8.3) -/

/-- `close(end self, &io)`: it asks the device, and discharges the duty of the file if it answers. The error 5 is a diagnostic; with `clean`, the duty is discharged before it is returned. -/
def close (clean : Bool) : FuncK where
  name := 53
  sig := { params := [⟨.move, leaf⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay, endSelf := true }
  schema := { params := [10, 12], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 12 (datum 0) (.seq (if clean then once (.write (.var 10) (datum 0)) else .skip) (err 5 1))) (.seq (once (.write (.var 10) (datum 0))) (ok 1 0))

/-- The file is the place 3; the result goes to the pair 4, whose discriminant is read. -/
def reported (clean : Bool) : Program Θk Empty := scene [leaf, pair] [close clean] (steps [once (.write (.var 3) (datum 99)),
  ({ fn := 53, args := [{ param := 0, opd := .var 3, held := 20, taken := 21 }, { param := 1, opd := .var 2, held := 22, taken := 23 }], dest := some ⟨.var 4, 24⟩ } : SiteK).plan (close clean).sig, once (.readV (.var 5)) (some 21)])

/-- **A diagnostic does not dispose of the resource**: the error is prepared and delivered, and the O7 is refused, since the consumed receiver still has the duty. -/
theorem reported_owes (m : Mach) : Walked (reported false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .derive 2 2 .observe, .release 5, .derive 3 3 .modify, .derive 4 4 .modify, .enter [7, 6, 8] 5,
      .write 9 7 [0], .move 7 3 10 8, .swap 2 false, .write 11 11 [5], .write 11 10 [2], .move 11 9 8 4] (Owes (reported false) (.exit)) := by
  refine walked 64 [false] ?_
  decide +kernel

theorem reported_runs (m : Mach) : Walked (reported true) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .derive 2 2 .observe, .release 5, .derive 3 3 .modify, .derive 4 4 .modify, .enter [7, 6, 8] 5,
      .write 9 7 [0], .move 7 3 10 8, .swap 2 false, .write 10 8 [0], .write 11 11 [5], .write 11 10 [2], .move 11 9 8 4, .exit, .read 4 5, .exit] fun σ => Over 2 σ := by
  refine walked 70 [false] ?_
  decide +kernel

/-! ## A part, and an `Uninit` owner (B6.8.4) -/

/-- The part 4 of the pair 3 has a duty; its part 5 is `Uninit`. -/
def halved (ended : Bool) : Program Θk Empty := scene [pair] [finish] (steps (once (.write (.var 4) (datum 99)) :: if ended then [finishing 4] else []))

theorem partial_owes (m : Mach) : Walked (halved false) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [99]] (Owes (halved false) (.exit)) := by
  refine walked 8 [] ?_
  decide +kernel

theorem partial_runs (m : Mach) : Walked (halved true) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [99], .derive 3 4 .observe, .release 4, .derive 3 4 .modify, .enter [5] 2, .write 6 6 [0], .move 5 4 7 7, .write 7 7 [0], .exit,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 38 [] ?_
  decide +kernel

/-- The place 3 is never written, and owns the storage `70`, which has a duty. -/
def stored (ended : Bool) : Program Θk Empty := scene [leaf] [] (.scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 3 3), leaf, [(70, 0)]⟩ }
  (steps (once (.write (.var 70) (datum 99)) :: if ended then [once (.write (.var 70) (datum 0))] else [])))

/-- The O13 of the storage is refused for this duty. -/
theorem stored_owes (m : Mach) : Walked (stored false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 1, .write 4 4 [99]] fun σ => Owes (stored false) (.free 4) σ ∧ σ.st.S.I 3 = .uninit ∧ (σ.st.S.P[4]?).map (·.owner) = some (.place 3) := by
  refine walked 11 [] ?_
  decide +kernel

theorem stored_runs (m : Mach) : Walked (stored true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .open 1, .write 4 4 [99], .write 4 4 [0], .free 4, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 18 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Enclosed
