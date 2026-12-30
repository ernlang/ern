import Ern.Corpus.ControlFlowSchedules

/-!
# Control flow corpus: the executions where the atomic loads have chosen values (test module)

`stroll` gives to each load of an `Atomic` place the value 0. Here the schedule gives the value too, and the machine allows any valid one (S2 C37; B1.4.6–8): the one that another context has stored, or an older one.

* `hears`, `roam`: the transitions of such a schedule; `roamed`: they are an execution of the machine.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Paths

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- The observation of the next request of the context `x.1`, where a load gives `x.2`. -/
def hears (P : Program (capΘ at4 sat ends) Empty) (x : Nat × Nat) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Obs := match expects P x.1 σ with
  | .val _ => .val x.2
  | o => o

/-- The transitions of the schedule, one for each. -/
def tread (P : Program (capΘ at4 sat ends) Empty) : List (Nat × Nat) → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Obs)
  | [], _ => []
  | x :: xs, σ => (x.1, hears P x σ) :: tread P xs (advance P x.1 (hears P x σ) σ).2

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- These transitions in one pass, if each is ready, with their operations, the last one first, and the last configuration. -/
def roam (P : Program (capΘ at4 sat ends) Empty) (m : Mach) : List (Nat × Nat) → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Stride) → Option (List (Nat × Stride) × Config (Ctl (capΘ at4 sat ends) Empty))
  | [], σ, l => some (l, σ)
  | x :: xs, σ, l => if Ready P m x.1 (hears P x σ) σ then
      refresh (advance P x.1 (hears P x σ) σ).1 (advance P x.1 (hears P x σ) σ).2.st fun st => roam P m xs ⟨(advance P x.1 (hears P x σ) σ).2.Q, st⟩ (stridesOf [(σ, (advance P x.1 (hears P x σ) σ).1)] ++ l)
    else none

theorem roam_spec {P : Program (capΘ at4 sat ends) Empty} {m : Mach} : ∀ {xs : List (Nat × Nat)} {σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)} {l l' : List (Nat × Stride)}, roam P m xs σ l = some (l', σ') →
    Runs P m σ (tread P xs σ) ∧ l'.reverse = l.reverse ++ stridesOf (trace P σ (tread P xs σ)) ∧ after P σ (tread P xs σ) = σ'
  | [], σ, σ', l, l', h => by cases h; exact ⟨trivial, by simp [tread, trace, stridesOf], rfl⟩
  | x :: xs, σ, σ', l, l', h => by
    unfold roam at h
    split at h
    · rename_i hr
      rw [refresh_eq] at h
      obtain ⟨h₁, h₂, h₃⟩ := roam_spec h
      refine ⟨⟨hr, h₁⟩, ?_, h₃⟩
      rw [h₂, List.reverse_append, strides_one, List.append_assoc]
      congr 1
      show _ = stridesOf ((σ, _) :: trace P _ _)
      unfold stridesOf
      rw [← List.filterMap_append]; rfl
    · cases h

/-- The transitions of a schedule by groups: a context, their number, and the value of its loads. -/
def phrases (l : List (Nat × Nat × Nat)) : List (Nat × Nat) := l.flatMap fun x => List.replicate x.2.1 (x.1, x.2.2)

/-- One pass of the schedule on the machine with typed observations decides it for both machines. -/
theorem roamed {P : Program (capΘ at4 sat ends) Empty} {m : Mach} (cs : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (roam P .typed (phrases cs) P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Strolled P m l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := roam_spec h₁
  simp only [Prod.mk.injEq] at h₂
  refine ⟨_, _, runs_run (runs_any m h₃), ?_, by rw [h₅]; exact of_decide_eq_true h₂.2⟩
  rw [← h₂.1, h₄]; rfl

end

end Ern.Corpus.ControlFlow.Paths
