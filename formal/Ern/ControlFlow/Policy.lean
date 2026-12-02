import Ern.ControlFlow.Machine

/-!
# Control flow: the scope of a trap, steps and runs

Exploratory formalization of the design text of the control flow specification, section B1.2.8.

A trap is a defined behavior, terminal for the context concerned, and triggers no cleanup; the
kernel step relation `KStep` already gives a trapped context no step. What B1.2.8 leaves open is
the scope of a trap: whether the other contexts still progress. The two readings are the two
values of `TrapPolicy`; `Step` is the kernel step relation under one of them. Nothing here retains
a reading: every statement that needs one names it as a hypothesis, and the statements that need
none are stated on `KStep` or for every value of the policy.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- The two readings of the scope of a trap that B1.2.8 leaves open: under `globalStop` no context
has a step once a context has trapped; under `localStop` only the trapped context has none. -/
inductive TrapPolicy where
  | globalStop
  | localStop
deriving DecidableEq, Repr

/-- Some context of the configuration has trapped (B1.2.8). -/
def Config.SomeTrapped (cfg : Config I) : Prop :=
  ∃ c th, cfg.thr c = some th ∧ th.trapped = true

/-- The policy stops every context of the configuration: the reading `globalStop` with a trapped
context (B1.2.8). -/
def TrapPolicy.Halts (pol : TrapPolicy) (cfg : Config I) : Prop :=
  pol = .globalStop ∧ cfg.SomeTrapped

/-- A step under a policy: a kernel step from a configuration that the policy does not stop
(B1.2.8). -/
def Step (P : RealParams I) (pol : TrapPolicy) (cfg : Config I) (l : StepLabel I)
    (cfg' : Config I) : Prop :=
  ¬ pol.Halts cfg ∧ KStep P cfg l cfg'

/-- A run under a policy: a sequence of steps with its labels and the configurations it
reaches. -/
inductive Run (P : RealParams I) (pol : TrapPolicy) :
    Config I → List (StepLabel I × Config I) → Config I → Prop where
  | nil {cfg : Config I} : Run P pol cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I} {tr : List (StepLabel I × Config I)} :
      Step P pol cfg l cfg₁ → Run P pol cfg₁ tr cfg₂ → Run P pol cfg ((l, cfg₁) :: tr) cfg₂

/-- Appending a step to a run. -/
theorem Run.snoc {P : RealParams I} {pol : TrapPolicy} {cfg cfg₁ cfg₂ : Config I}
    {l : StepLabel I} {tr : List (StepLabel I × Config I)} (h : Run P pol cfg tr cfg₁)
    (hs : Step P pol cfg₁ l cfg₂) : Run P pol cfg (tr ++ [(l, cfg₂)]) cfg₂ := by
  induction h with
  | nil => exact .cons hs .nil
  | cons hs' _ ih => exact .cons hs' (ih hs)

/-- A context that has a control state is listed in the table. -/
theorem mem_keys_of_getT {c : Nat} {th : Thread I} :
    ∀ {l : List (Nat × Thread I)}, getT c l = some th → c ∈ l.map (·.1)
  | [], h => by cases h
  | (d, u) :: l, h => by
    by_cases hd : d = c
    · subst hd
      exact List.mem_cons_self
    · simp only [getT, hd, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_keys_of_getT h)

/-- `SomeTrapped` read on the listed contexts. -/
theorem someTrapped_iff (cfg : Config I) : cfg.SomeTrapped ↔
    ∃ c ∈ cfg.threads.map (·.1), ∃ th, cfg.thr c = some th ∧ th.trapped = true :=
  ⟨fun ⟨c, th, h, ht⟩ => ⟨c, mem_keys_of_getT h, th, h, ht⟩,
   fun ⟨c, _, th, h, ht⟩ => ⟨c, th, h, ht⟩⟩

/-- Whether a context has trapped. -/
def Config.trappedB (cfg : Config I) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th => th.trapped
  | none => false

/-- `Config.trappedB` reads the trap of a context (B1.2.8). -/
theorem trappedB_iff (cfg : Config I) (c : Nat) :
    cfg.trappedB c = true ↔ ∃ th, cfg.thr c = some th ∧ th.trapped = true := by
  unfold Config.trappedB
  cases h : cfg.thr c with
  | none => simp
  | some th => simp

/-- Decidability of `SomeTrapped`: a configuration lists finitely many contexts. -/
instance (cfg : Config I) : Decidable cfg.SomeTrapped :=
  decidable_of_iff (∃ c ∈ cfg.threads.map (·.1), cfg.trappedB c = true)
    ⟨fun ⟨c, hc, h⟩ => (someTrapped_iff cfg).2 ⟨c, hc, (trappedB_iff cfg c).1 h⟩,
     fun h => by
      obtain ⟨c, hc, h⟩ := (someTrapped_iff cfg).1 h
      exact ⟨c, hc, (trappedB_iff cfg c).2 h⟩⟩

/-- Decidability of `TrapPolicy.Halts`. -/
instance (pol : TrapPolicy) (cfg : Config I) : Decidable (pol.Halts cfg) := by
  unfold TrapPolicy.Halts; infer_instance

/-- The reading `localStop` stops no configuration (B1.2.8). -/
theorem not_halts_localStop (cfg : Config I) : ¬ TrapPolicy.localStop.Halts cfg :=
  fun h => by cases h.1

end Ern.ControlFlow
