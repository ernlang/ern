import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: references inside an environment, and the state of a selected function (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.5.1–3, B6.14.1–2 and B6.6.2 (B-11), on both machines.

* `internal_refused`, `internal_ended`: an environment whose part 4 holds an authority on its part 5, in either mode: the O12 of the whole is refused, and it is legal after the O3 of this authority;
* `anchored_moves`: an O4 of the owner of a storage that is pinned: the storage does not move, and its pin remains;
* `observed_state`, `modified_state`: a table whose entry has a code and a pointer to a state. The code is the right one; the pointer that is an observation does not give the access that the function asks, and the refusal comes at the preparation of the operand.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Internal

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## An authority between two parts (B6.5.2–3) -/

/-- The environment is the place 3; its part 5 is written, and its part 4 holds an authority on it, of the mode `md`. -/
def internal (md : Mode) (ended : Bool) : Program Θk Empty := scene [pair] [] (steps ([once (.write (.var 5) (datum 6)), once (.derive (.var 5) md) (some 50), once (.install (.var 50) (.var 4))] ++
  (if ended then [once (.follow (.var 4) leaf) (some 45), once (.release (.var 45))] else []) ++ [once (.endV (.var 3))]))

theorem internal_observed (m : Mach) : Walked (internal .observe false) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 5 [6], .derive 3 5 .observe, .install 4 4] (Refuses (internal .observe false) (.endV 3) (69, 1, 2)) := by
  refine walked 16 [] ?_
  decide +kernel
theorem internal_modified (m : Mach) : Walked (internal .modify false) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 5 [6], .derive 3 5 .modify, .install 4 4] (Refuses (internal .modify false) (.endV 3) (69, 1, 2)) := by
  refine walked 16 [] ?_
  decide +kernel
theorem internal_observed_ended (m : Mach) : Walked (internal .observe true) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 5 [6], .derive 3 5 .observe, .install 4 4, .read 3 4, .release 4, .endV 3,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 25 [] ?_
  decide +kernel
theorem internal_modified_ended (m : Mach) : Walked (internal .modify true) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 5 [6], .derive 3 5 .modify, .install 4 4, .read 3 4, .release 4, .endV 3,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 25 [] ?_
  decide +kernel

/-! ## A storage that is only owned (B6.5.3; S1 §63.5, §74) -/

/-- The place 3 owns the storage `70`, which is pinned; the O4 takes the place 3 to 4. -/
def anchored : Program Θk Empty := scene [leaf, leaf] [] (steps [once (.write (.var 3) (datum 1)), .scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 3 3), leaf, [(70, 0)]⟩ }
  (steps [once (.write (.var 70) (datum 5)), once (.pin (.var 70)) (some 60), once (.transfer (.var 3) (.var 4)), once (.readV (.var 70)) (some 45), once (.unpin (.var 70) (.var 60))])])

theorem anchored_moves (m : Mach) : Walked (anchored) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .open 1, .write 5 5 [5], .pin 5, .move 3 3 4 4,
      .read 5 5] fun σ => seenAt σ 45 = some (.data [5]) ∧ σ.st.S.pins.map (·.active) = [true] ∧ σ.st.S.I 3 = .moved := by
  refine walked 24 [] ?_
  decide +kernel

/-! ## The state of a selected function (B6.14.1–2) -/

/-- `run(mut s)`: writes 7 in the state. -/
def run : FuncK where
  name := 61
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 7))

/-- The entry of the table is the place 4: its part 5 is the code 61, and its part 6 holds a pointer of the mode `md` to the state 3. -/
def entered (md : Mode) : Program Θk Empty := scene [leaf, pair] [run] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 5) (datum 61)), once (.derive (.var 3) md) (some 50), once (.install (.var 50) (.var 6)),
  once (.readV (.var 5)) (some 40), once (.follow (.var 6) leaf) (some 41), ({ fn := .held (.var 40) run.sig, args := [{ param := 0, opd := .var 41, held := 42, taken := 43 }] } : SiteK).plan run.sig])

/-- **An observation of the state is not enough**: the first O1 of the operand is legal, and the second one, which takes `Modify`, is refused. The code and the signature are the right ones. -/
theorem observed_state (m : Mach) : Walked (entered .observe) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 5 [61], .derive 3 3 .observe, .install 5 6, .read 4 5, .read 4 6, .derive 5 3 .observe,
      .release 6] (Refuses (entered .observe) (.derive 5 3 .modify) (60, 1, 2)) := by
  refine walked 36 [] ?_
  decide +kernel

theorem modified_state (m : Mach) : Walked (entered .modify) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 5 [61], .derive 3 3 .modify, .install 5 6, .read 4 5, .read 4 6, .derive 5 3 .observe, .release 6,
      .derive 5 3 .modify, .enter [7] 1, .write 8 7 [0], .write 7 3 [7], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 52 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Internal
