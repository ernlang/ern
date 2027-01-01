import Ern.Corpus.ControlFlowScenes
import Ern.ControlFlow.Stops

/-!
# Control flow corpus: the exhaustion of the stack (test module)

B5.7.1–2, on both machines: the global stop at a legal O6, in a recursion and during a cleaning, each with the execution that has enough room; and an O6 that is refused. The physical budget, its guard and its diagnostic are outside the model.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## In a recursion (B5-T15, CF-T37) -/

/-- `deep(io)`: asks the device, and calls itself as long as it answers. -/
def deep : FuncK where
  name := 51
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10], ret := 90 }
  body := .seq (exchange 10 (datum 0) (.exit ⟨90, .ordinary, 0⟩ none)) (({ fn := 51, site := 1, args := [{ param := 0, opd := .var 10, held := 50, taken := 51 }] } : SiteK).plan { params := [⟨.observe, leaf⟩] })

def dive : Program Θk Empty := scene [] [deep] (({ fn := 51, args := [{ param := 0, opd := .var 2, held := 22, taken := 23 }] } : SiteK).plan deep.sig)

/-- B5-T15, CF-T37, in a recursion: the third call is at its O6, which is legal, and the stack is exhausted. The two open activations stay, and no O6, O7 nor cleaning follows. -/
theorem dive_exhausted (m : Mach) : Exhausted (dive) m [.enter [] 3, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .enter [3] 1, .write 4 3 [0], .swap 2 true, .derive 3 2 .observe, .enter [5] 1, .write 6 4 [0], .swap 2 true,
      .derive 5 2 .observe] (fun σ => standing σ = some (.entry, [3, 2, 1, 0], 2)) := by
  refine exhausted 52 [true, true] ?_
  decide +kernel

/-- The twin with enough room: the same prefix, the third activation, and all the returns. -/
theorem dive_returns (m : Mach) : Walked (dive) m [.enter [] 3, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .enter [3] 1, .write 4 3 [0], .swap 2 true, .derive 3 2 .observe, .enter [5] 1, .write 6 4 [0], .swap 2 true,
      .derive 5 2 .observe, .enter [7] 1, .write 8 5 [0], .swap 2 false, .exit, .exit, .exit, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 73 [true, true, false] ?_
  decide +kernel

/-! ## During a cleanup -/

/-- The `errdefer` calls `drop` on a value with a due duty. -/
def cleaning : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 99)), onError 1 (dropping 40 64), err 9 1]) [drop]

/-- B5-T15, CF-T37, during a cleaning: the `errdefer` is at the call of `drop`. The stop leaves the value 99 with its duty, the prepared error, and the destination without a value: nothing is discharged nor delivered. -/
theorem cleaning_exhausted (m : Mach) : Exhausted (cleaning) m (opening 6 ++ [.write 9 11 [99], .write 8 10 [9], .write 8 9 [2], .derive 9 11 .observe, .release 10,
      .derive 9 11 .modify]) (fun σ => standing σ = some (.entry, [2, 1, 0], 1) ∧ σ.st.V 11 = some 99 ∧ σ.st.S.I 4 = .uninit) := by
  refine exhausted 65 [] ?_
  decide +kernel

/-- The twin with enough room. -/
theorem cleaning_done (m : Mach) : Walked (cleaning) m (opening 6 ++ [.write 9 11 [99], .write 8 10 [9], .write 8 9 [2], .derive 9 11 .observe, .release 10, .derive 9 11 .modify, .enter [11] 2, .write 12 12 [0], .move 11 11 13 13,
      .write 13 13 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 89 [] ?_
  decide +kernel

/-! ## Without this stop -/

/-- The entry yields an authority that it has ended. -/
def stale : Program Θk Empty := scene [] [deep] (steps [once (.derive (.var 2) .observe) (some 50), once (.release (.var 50)), .call { fn := 51, args := [(0, .var 50)] }])

/-- B5.7.2: an O6 that yields an ended authority is refused at S1 §72.1. It is no stop: `exhaustion_legal` gives none at a rejection, and `creation_never_exhausts` none at an O14. -/
theorem stale_refused (m : Mach) : Walked (stale) m [.enter [] 3, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .release 3] (Refuses (stale) (.enter [3] 1) (72, 1, 2)) := by
  refine walked 13 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
