import Ern.Corpus.ControlFlowCutShort
import Ern.Corpus.ControlFlowLoaned

/-!
# Control flow corpus: a complete error, and a global stop before the return (test module)

The row HC-12 of C.1 (S1 §45, §63, §73; S2 C6, C26–C29; B1-D01; B4.6; B5.3.3; B5.9; B8.2.2). A function gives an error back: its code and its payload are complete in the destination of the caller by the final O4, and its O7 comes after. A task stops the program.

* `stopped_delivery`: a stop between this O4 and the O7: the destination has the error, and it stays there; the frame of the callee is still on the stack, no step follows, and nothing is withdrawn, freed nor cancelled;
* `resumed_delivery`: without the stop, the O7, and the caller resumes with the error;
* `stopped_before`: a stop before the O4: the destination has nothing.

A finite history that ends after the O4 is not such a stop: it has a continuation, which is that of `resumed_delivery`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Severed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-- A result with a code and a payload. -/
abbrev outcomeShape : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]

/-- `fails() -> …`: `::Err(5)`: the code 1, and the payload 5. -/
def fails : Func Θf Empty where
  name := 40
  sig := { result := some outcomeShape }
  schema := { result := 11 }
  body := series [once (.pure (.field 1) [.var 11]) (some 12), once (.write (.var 12) (datum 1)), once (.pure (.field 2) [.var 11]) (some 13), once (.write (.var 13) (datum 5))]

/-- `let d = fails(); let c = d.code; let e = d.payload`, beside a task that stops the program. -/
def failing : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (some 0, 0), (some 0, 0)]
  entryEnv := Roles.look [(1, .desig 0 0)]
  entry := series [({ site := { fn := .code 24, site := 2 }, task := 22 } : Launch Θf Empty).plan trip.sig, ({ site := 1, fn := .code 40, dest := some ⟨.var 1, 23⟩ } : Site Θf Empty).plan fails.sig,
    once (.pure (.field 1) [.var 1]) (some 31), once (.readV (.var 31)) (some 41), once (.pure (.field 2) [.var 1]) (some 32), once (.readV (.var 32)) (some 42)]
  funs := [trip, fails]

/-- The task is at its `trap`. -/
def AtTrap (σ : Config (Ctl Θf Empty)) : Prop := OptP (σ.Q 1) (fun q => q.phase = .body ∧ (match q.cur with | .run .trap => true | _ => false) = true) False

instance (σ : Config (Ctl Θf Empty)) : Decidable (AtTrap σ) := by unfold AtTrap; infer_instance

/-- An execution that the task stops at once: the configuration is kept, and nothing follows. -/
def Halted (P : Program Θf Empty) (m : Mach) (l : List (Nat × Stride)) (φ : Config (Ctl Θf Empty) → Prop) : Prop := ∃ h σ, Run (Step P (Ext.empty Θf) m) (.running P.init) h (.running σ) ∧ stridesOf h = l ∧ Step P (Ext.empty Θf) m σ (.trap 1) (.stopped σ) ∧ (∀ h' s, Run (Step P (Ext.empty Θf) m) (.stopped σ) h' s → h' = [] ∧ s = .stopped σ) ∧ φ σ

theorem halted {P : Program Θf Empty} {m : Mach} {l : List (Nat × Stride)} {φ : Config (Ctl Θf Empty) → Prop} (H : Strolled P m l fun σ => AtTrap σ ∧ φ σ) : Halted P m l φ := by
  obtain ⟨h, σ, hr, hl, hq, hφ⟩ := H
  refine ⟨h, σ, hr, hl, ?_, fun h' s hr' => by cases hr'; exact ⟨rfl, rfl⟩, hφ⟩
  unfold AtTrap at hq
  cases e : σ.Q 1 with
  | none => rw [e] at hq; exact hq.elim
  | some q =>
    rw [e] at hq
    refine .trap e (by rw [hq.1]; trivial) ?_
    have := hq.2
    split at this
    · assumption
    · cases this

/-- What precedes the final O4: the entry, the launch, the right `r` on the destination, the called frame, and the error in its local. -/
def prepared₄₀ : List (Nat × Stride) := [(0, .did (.enter [] 3)), (0, .launch 1 [] []), (0, .did (.derive 0 0 .modify)), (0, .did (.enter [2] 4)), (0, .did (.write 3 4 [0])), (0, .did (.write 4 6 [1])), (0, .did (.write 4 7 [5]))]

/-- **HC-12, a stop after the final O4** (B1-D01; B4.6; B8.2.2): the error is complete in the destination, by the O4, and the O7 has not been made. The configuration is kept: the frame 3 of the callee is current, the right `r` is active, and nothing follows; there is neither a withdrawal, nor an end, nor a return. -/
theorem stopped_delivery (m : Mach) : Halted failing m (prepared₄₀ ++ [(0, .did (.move 4 5 2 0)), (1, .did (.write 1 3 [0]))]) fun σ => ((σ.st.V 1, σ.st.V 2) = (some 1, some 5) ∧ (σ.st.S.I 1, σ.st.S.I 2) = (.init, .init)) ∧ standing σ = some (.entry, [3, 1, 0], 1) ∧ σ.st.S.flat.Active 2 ∧ lifeOf σ.st.S 1 = some .live :=
  halted (roamed [(0, 33, 0), (1, 6, 0)] (by decide +kernel))

/-- **HC-12, a stop before it**: the error is in the local of the callee, and the destination has nothing. -/
theorem stopped_before (m : Mach) : Halted failing m (prepared₄₀ ++ [(1, .did (.write 1 3 [0]))]) fun σ => ((σ.st.V 1, σ.st.V 2) = (none, none) ∧ (σ.st.V 6, σ.st.V 7) = (some 1, some 5)) ∧ standing σ = some (.entry, [3, 1, 0], 1) :=
  halted (roamed [(0, 31, 0), (1, 6, 0)] (by decide +kernel))

/-- **HC-12, without the stop**: the O7 follows the O4, and the caller reads the code and the payload. -/
theorem resumed_delivery (m : Mach) : Strolled failing m (prepared₄₀ ++ [(0, .did (.move 4 5 2 0)), (0, .did .exit), (0, .did (.read 0 1)), (0, .did (.read 0 2)), (0, .did .exit)]) fun σ => seenAt σ 41 = some (.data [1]) ∧ seenAt σ 42 = some (.data [5]) ∧ standing σ = some (.completed, [0], 0) :=
  roamed [(0, 47, 0)] (by decide +kernel)

end Ern.Corpus.ControlFlow.Severed
