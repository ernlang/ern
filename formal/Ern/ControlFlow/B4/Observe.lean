import Ern.ControlFlow.UnitKernelWitnesses

/-!
# B4 — observation of the refusals of the kernel runner

Witness-side tool of block B4 of the control flow design text (invocations and interface contracts),
section B4.10: a verdict of the frozen kernel bears on a sequence of operations (S1 §58), and a
refusal is identified by the longest accepted prefix and the verdict of the next step, not by a
single Boolean.

* `Obs`: the four distinguished observations: every step `ok`; the first step that is not `ok`,
  with its verdict `reject` or `fail` (S1 §58); a step with no kernel rendering (a limit of the
  runner, not a kernel verdict).
* `observeR`, `observe`: the observation of a run of the corpus executor from a library state.
* `observe_accepted`, `observe_stopped`, `accepted_observe`: the observation is exact: an accepted
  observation is a run whose steps are all `ok`; a stopped observation gives the accepted prefix,
  its arrival state and the verdict of the next step, which is not `ok`.

This module reads the corpus executor (`Ern.Corpus.Runner`); no module of general statements of B4
imports it.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus

/-- The observation of a run (B4.10, S1 §58): `accepted n`, every one of the `n` steps is `ok`;
`stopped n v`, the first `n` steps are `ok` and the next one has the verdict `v` (`reject` or
`fail`); `limit n`, the first `n` steps are `ok` and the next one has no kernel rendering. -/
inductive Obs where
  | accepted (n : Nat)
  | stopped (n : Nat) (v : Verdict)
  | limit (n : Nat)
deriving DecidableEq, Repr

/-- One more accepted step in front of an observation. -/
def Obs.succ : Obs → Obs
  | .accepted n => .accepted (n + 1)
  | .stopped n v => .stopped (n + 1) v
  | .limit n => .limit (n + 1)

section
variable (k : K) [∀ r r', Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [∀ p a, Decidable (k.FreeCompat p a)] [∀ p ls s, Decidable (k.Satisfiable p ls s)]

/-- The observation of a run of items rendered to operations by `render` (B4.10): an item with no
rendering is a limit of the runner; otherwise the verdict of the corpus executor (S1 §58). -/
def observeR {α : Type} (render : α → Option Op) (L : LState) : List α → Obs
  | [] => .accepted 0
  | x :: xs =>
    match render x with
    | none => .limit 0
    | some o =>
      match lstep k L o with
      | .ok L' => (observeR render L' xs).succ
      | .reject => .stopped 0 .reject
      | .fail => .stopped 0 .fail

/-- The observation of a run of operations of the corpus executor (B4.10, S1 §58). -/
def observe (L : LState) (os : List Op) : Obs := observeR k some L os

/-- One step of the observation of a run of operations (B4.10). -/
theorem observe_cons (L : LState) (o : Op) (os : List Op) :
    observe k L (o :: os) = match lstep k L o with
      | .ok L' => (observe k L' os).succ
      | .reject => .stopped 0 .reject
      | .fail => .stopped 0 .fail := rfl

/-- An operation list never reaches a limit of the runner (B4.10). -/
theorem observe_ne_limit (L : LState) (os : List Op) (n : Nat) : observe k L os ≠ .limit n := by
  induction os generalizing L n with
  | nil => intro h; cases h
  | cons o os ih =>
    rw [observe_cons]
    split
    · rename_i L' _
      intro h
      cases n with
      | zero => cases e : observe k L' os <;> rw [e] at h <;> cases h
      | succ n =>
        cases e : observe k L' os <;> rw [e] at h <;> simp [Obs.succ] at h
        exact ih L' n (h ▸ e)
    · intro h; cases h
    · intro h; cases h

/-- **An accepted observation is a run whose steps are all `ok`** (S1 §58): `accepted n` means
`lrun` reaches a state and `n` is the length of the run. -/
theorem observe_accepted (L : LState) (os : List Op) (n : Nat) (h : observe k L os = .accepted n) :
    (lrun k L os).isSome = true ∧ n = os.length := by
  induction os generalizing L n with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons o os ih =>
    rw [observe_cons] at h
    simp only [lrun]
    split at h
    · rename_i L' e
      rw [e]
      cases n with
      | zero => cases e' : observe k L' os <;> rw [e'] at h <;> cases h
      | succ n =>
        cases e' : observe k L' os <;> rw [e'] at h <;> simp [Obs.succ] at h
        subst h
        obtain ⟨h1, h2⟩ := ih L' _ e'
        exact ⟨h1, by simp [h2]⟩
    · cases h
    · cases h

/-- **A run whose steps are all `ok` is observed as accepted** (S1 §58). -/
theorem accepted_observe (L : LState) (os : List Op) (h : (lrun k L os).isSome = true) :
    observe k L os = .accepted os.length := by
  induction os generalizing L with
  | nil => rfl
  | cons o os ih =>
    rw [observe_cons]
    simp only [lrun] at h
    split
    · rename_i L' e
      rw [e] at h
      rw [ih L' h]; rfl
    · rename_i e; rw [e] at h; cases h
    · rename_i e; rw [e] at h; cases h

/-- **A stopped observation identifies the first step that is not `ok`** (S1 §58, B4.10): the
first `n` steps are `ok` and reach `L'`, and the next operation has from `L'` the verdict `v`,
which is `reject` or `fail`. -/
theorem observe_stopped (L : LState) (os : List Op) (n : Nat) (v : Verdict)
    (h : observe k L os = .stopped n v) :
    ∃ (o : Op) (L' : LState), os[n]? = some o ∧ lrun k L (os.take n) = some L' ∧
      verdictOf (lstep k L' o) = v ∧ (v = .reject ∨ v = .fail) := by
  induction os generalizing L n with
  | nil => cases h
  | cons o os ih =>
    rw [observe_cons] at h
    split at h
    · rename_i L' e
      cases n with
      | zero => cases e' : observe k L' os <;> rw [e'] at h <;> cases h
      | succ n =>
        cases e' : observe k L' os <;> rw [e'] at h <;> simp [Obs.succ] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨o', L'', h1, h2, h3, h4⟩ := ih L' _ e'
        refine ⟨o', L'', by simpa using h1, ?_, h3, h4⟩
        simp only [List.take_succ_cons, lrun, e]; exact h2
    · rename_i e
      cases h
      exact ⟨o, L, rfl, rfl, by rw [e]; rfl, .inl rfl⟩
    · rename_i e
      cases h
      exact ⟨o, L, rfl, rfl, by rw [e]; rfl, .inr rfl⟩

end

/-- The observation of a run from `LState.init []` (S1 §47) on the contract `kB` of the B2
witnesses (S1 §48). -/
abbrev obs (os : List Op) : Obs := observe Ern.ControlFlow.B2.Lot14.kB (LState.init []) os

end Ern.ControlFlow.B4
