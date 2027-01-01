import Ern.ControlFlow.Request

/-!
# Classes of a request, executions and their ends (B1.2, B1-D01)

* the four classes of an operation request (`OpClass`, `Iface.HasClass`), read on the conditions of
  its interface. The class is a value, distinct from any proof that it applies, and the inherited
  outcome type `Outcome3` receives no constructor;
* the running and stopped states (`RunState`) and the finite prefixes of an execution (`Run`), generic
  in the step relation. A defined `trap` leads to a stopped state (B1-D01), from which `Run` has no
  transition by its form: this module states no transition of the machine;
* the ends that B1.2 keeps distinct, as predicates on a step relation and the class of the pending
  requests (`Sem`).

At the construct level, `normal(result)` is the local continuation of `Request.Plan` with the result
bound, and `transfer(target, payload)` is `Request.Plan.exit` with the unwinding `Request.Cur.leave`
(B1.2).

Undefined behavior has no predicate here: `reject` is not undefined behavior (S1 §58), and the
situations of S1 §§1–7 concern a realization, which is a parameter of `Domains`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The four classes (B1.2) -/

/-- The class of an operation request (B1.2, table): `ok`, `fail`, `reject`, or legal but not
enabled. -/
inductive OpClass where
  | ok
  | fail
  | reject
  | waiting
deriving DecidableEq, Repr

namespace Iface

variable {R : Type} (I : Iface R)

/-- The conditions of each class (B1.2): illegality is checked first, then enablement, then the
declared failure. No condition reads an observation (`IF-01`). -/
def HasClass (c : Nat) (r : R) (st : Shared) : OpClass → Prop
  | .reject => ¬ I.Legal c r st
  | .waiting => I.Legal c r st ∧ ¬ I.Enabled c r st
  | .fail => I.Legal c r st ∧ I.Enabled c r st ∧ I.Fails c r st
  | .ok => I.Legal c r st ∧ I.Enabled c r st ∧ ¬ I.Fails c r st

/-- The four classes are exhaustive and pairwise disjoint (B1.2). -/
theorem class_unique (c : Nat) (r : R) (st : Shared) :
    ∃ k, I.HasClass c r st k ∧ ∀ k', I.HasClass c r st k' → k' = k := by
  by_cases hl : I.Legal c r st
  · by_cases he : I.Enabled c r st
    · by_cases hf : I.Fails c r st
      · exact ⟨.fail, ⟨hl, he, hf⟩, fun k' h => by
          cases k' with
          | ok => exact absurd hf h.2.2
          | fail => rfl
          | reject => exact absurd hl h
          | waiting => exact absurd he h.2⟩
      · exact ⟨.ok, ⟨hl, he, hf⟩, fun k' h => by
          cases k' with
          | ok => rfl
          | fail => exact absurd h.2.2 hf
          | reject => exact absurd hl h
          | waiting => exact absurd he h.2⟩
    · exact ⟨.waiting, ⟨hl, he⟩, fun k' h => by
        cases k' with
        | ok => exact absurd h.2.1 he
        | fail => exact absurd h.2.1 he
        | reject => exact absurd hl h
        | waiting => rfl⟩
  · exact ⟨.reject, hl, fun k' h => by
      cases k' with
      | ok => exact absurd h.1 hl
      | fail => exact absurd h.1 hl
      | reject => rfl
      | waiting => exact absurd h.1 hl⟩

/-- The contract of the declared failure (B1.2, row `fail`): it is available exactly in its class. -/
def FailContract : Prop :=
  (∀ c r st st', I.FailTo c r st st' → I.HasClass c r st .fail) ∧
    ∀ c r st, I.HasClass c r st .fail → ∃ st', I.FailTo c r st st'

/-- Agreement of the classes with the declared relations (B1.2, table): an `ok` request has a
success for every admissible observation and no failure; a `fail` request has a failure and no
success; a rejected request and a waiting one have neither. -/
theorem class_agrees (hs : I.Sound) {m : Mach} (h2 : I.IF02 m) (hf : I.FailContract)
    (c : Nat) (r : R) (st : Shared) :
    (I.HasClass c r st .ok → (∀ o, I.Adm m c r st o → ∃ w st', I.Succ c r st o w st') ∧
      ∀ st', ¬ I.FailTo c r st st') ∧
    (I.HasClass c r st .fail → (∃ st', I.FailTo c r st st') ∧ ∀ o w st', ¬ I.Succ c r st o w st') ∧
    (I.HasClass c r st .reject ∨ I.HasClass c r st .waiting →
      (∀ o w st', ¬ I.Succ c r st o w st') ∧ ∀ st', ¬ I.FailTo c r st st') := by
  refine ⟨fun h => ⟨fun o ho => h2 c r st o h.1 h.2.1 h.2.2 ho, fun st' hf' =>
    h.2.2 (hf.1 c r st st' hf').2.2⟩, fun h => ⟨hf.2 c r st h, fun o w st' h' =>
    (hs c r st o w st' h').2.2 h.2.2⟩, fun h => ⟨fun o w st' h' => ?_, fun st' hf' => ?_⟩⟩
  · obtain ⟨hl, he, -⟩ := hs c r st o w st' h'
    exact h.elim (fun h => h hl) (fun h => h.2 he)
  · obtain ⟨hl, he, -⟩ := hf.1 c r st st' hf'
    exact h.elim (fun h => h hl) (fun h => h.2 he)

end Iface

/-! ## Executions and their ends (B1.2, B1-D01) -/

/-- The state of an execution (B1.2, B1-D01): running, or stopped by a defined `trap`. The stopped
state keeps the configuration of the stop: the preceding effects are preserved. -/
inductive RunState (κ : Type) where
  | running (σ : Config κ)
  | stopped (σ : Config κ)

section
variable {κ α : Type}

/-- The finite prefixes of an execution of the step relation `Step`, with the configuration before each
transition (B1.1.8–9, B1.2: a finite cut). Every prefix is retained; a prefix discharges no future
duty. -/
inductive Run (Step : Config κ → α → RunState κ → Prop) :
    RunState κ → List (Config κ × α) → RunState κ → Prop where
  | nil (s : RunState κ) : Run Step s [] s
  | cons {σ : Config κ} {a : α} {s₁ s₂ : RunState κ} {h : List (Config κ × α)} :
      Step σ a s₁ → Run Step s₁ h s₂ → Run Step (.running σ) ((σ, a) :: h) s₂

variable {Step : Config κ → α → RunState κ → Prop}

/-- Prefixes compose (B1.2). -/
theorem Run.append {s₁ s₂ s₃ : RunState κ} {h h' : List (Config κ × α)} (h₁ : Run Step s₁ h s₂)
    (h₂ : Run Step s₂ h' s₃) : Run Step s₁ (h ++ h') s₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- A prefix splits at every point of its history (B1.2). -/
theorem Run.split {s₁ s₃ : RunState κ} {h h' : List (Config κ × α)}
    (hr : Run Step s₁ (h ++ h') s₃) : ∃ s₂, Run Step s₁ h s₂ ∧ Run Step s₂ h' s₃ := by
  induction h generalizing s₁ with
  | nil => exact ⟨s₁, .nil _, hr⟩
  | cons a h ih =>
    cases hr with
    | cons hs hr =>
      obtain ⟨s₂, h₁, h₂⟩ := ih hr
      exact ⟨s₂, .cons hs h₁, h₂⟩

/-- **B1-D01**: no transition follows a stop. The only prefix from a stopped state is the empty
one. -/
theorem Run.stopped {σ : Config κ} {h : List (Config κ × α)} {s : RunState κ}
    (hr : Run Step (.stopped σ) h s) : h = [] ∧ s = .stopped σ := by
  cases hr; exact ⟨rfl, rfl⟩

/-- An invariant of the running configurations and of the stopped one along a prefix. -/
theorem Run.invariant {Inv : Config κ → Prop}
    (hstep : ∀ σ a σ', Inv σ → (Step σ a (.running σ') ∨ Step σ a (.stopped σ')) → Inv σ')
    {s s' : RunState κ} {h : List (Config κ × α)} (hr : Run Step s h s')
    (h0 : ∀ σ, s = .running σ ∨ s = .stopped σ → Inv σ) :
    (∀ p ∈ h, Inv p.1) ∧ ∀ σ, s' = .running σ ∨ s' = .stopped σ → Inv σ := by
  induction hr with
  | nil => exact ⟨(fun _ hp => by cases hp), h0⟩
  | @cons σ a s₁ s₂ h hs _ ih =>
    have hσ := h0 σ (.inl rfl)
    obtain ⟨ih₁, ih₂⟩ := ih fun σ' h' => hstep σ a σ' hσ (by
      rcases h' with rfl | rfl
      · exact .inl hs
      · exact .inr hs)
    exact ⟨fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hσ
      · exact ih₁ p hp, ih₂⟩

/-- The semantics on which the ends of B1.2 are read: a step relation, the class of the request at the
head of the control of each context, if any, and the normal end of the program (B1.6). -/
structure Sem (κ α : Type) where
  Step : Config κ → α → RunState κ → Prop
  Pending : Config κ → Nat → OpClass → Prop
  Final : Config κ → Prop

namespace Sem

variable (M : Sem κ α)

/-- `PendingReject` (B1.2, row `reject`): an illegal request is exposed at the head of a control. It is
a property of the configuration; no transition crosses it. -/
def PendingReject (σ : Config κ) : Prop := ∃ c, M.Pending σ c .reject

/-- A prefix exposes an illegal request (B1.2, B1-D01): some configuration it traverses, its last one
included, has a `PendingReject`. -/
def Exposes (h : List (Config κ × α)) (s : RunState κ) : Prop :=
  (∃ p ∈ h, M.PendingReject p.1) ∨ ∃ σ, (s = .running σ ∨ s = .stopped σ) ∧ M.PendingReject σ

/-- Normal program termination (B1.2, B1.6). -/
def NormalEnd (s : RunState κ) : Prop := ∃ σ, s = .running σ ∧ M.Final σ

/-- Defined global stop (B1.2, B1-D01). -/
def GlobalStop (s : RunState κ) : Prop := ∃ σ, s = .stopped σ

/-- Blocking (B1.2): the execution is running, not normally terminated, has no transition, and some
request waits. That another prefix would find it enabled is not excluded (B1.2). -/
def Blocked (s : RunState κ) : Prop :=
  ∃ σ, s = .running σ ∧ ¬ M.Final σ ∧ (∃ c, M.Pending σ c .waiting) ∧ ∀ a s', ¬ M.Step σ a s'

/-- Divergence (B1.2): an infinite execution, given by its configurations and transitions. -/
def Diverges (σ : Nat → Config κ) (a : Nat → α) : Prop :=
  ∀ n, M.Step (σ n) (a n) (.running (σ (n + 1)))

/-- The history of the first `n` transitions of an infinite execution. -/
def cutHistory (σ : Nat → Config κ) (a : Nat → α) (n : Nat) : List (Config κ × α) :=
  (List.range n).map fun i => (σ i, a i)

/-- Every cut of a divergent execution is a finite prefix, itself neither a normal end by its form nor a
stop (B1.2: a finite cut may be a prefix of a divergent execution). -/
theorem Diverges.cut {M : Sem κ α} {σ : Nat → Config κ} {a : Nat → α} (hd : M.Diverges σ a)
    (n : Nat) : Run M.Step (.running (σ 0)) (cutHistory σ a n) (.running (σ n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have : cutHistory σ a (n + 1) = cutHistory σ a n ++ [(σ n, a n)] := by
      simp [cutHistory, List.range_succ]
    rw [this]
    exact ih.append (.cons (hd n) (.nil _))

/-- The ends of B1.2 are pairwise distinct: a stop is neither a normal end nor a blocking, and a
blocked execution is not normally terminated. -/
theorem ends_distinct (s : RunState κ) :
    ¬ (GlobalStop s ∧ M.NormalEnd s) ∧ ¬ (GlobalStop s ∧ M.Blocked s) ∧
      ¬ (M.NormalEnd s ∧ M.Blocked s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨σ, rfl⟩, ⟨σ', h, -⟩⟩; cases h
  · rintro ⟨⟨σ, rfl⟩, ⟨σ', h, -⟩⟩; cases h
  · rintro ⟨⟨σ, rfl, hf⟩, ⟨σ', h, hn, -⟩⟩
    cases h; exact hn hf

/-- A configuration of a divergent execution is not blocked (B1.2). -/
theorem Diverges.not_blocked {M : Sem κ α} {σ : Nat → Config κ} {a : Nat → α}
    (hd : M.Diverges σ a) (n : Nat) : ¬ M.Blocked (.running (σ n)) := by
  rintro ⟨σ', h, -, -, hno⟩
  cases h; exact hno _ _ (hd n)

/-- **B1-D01**, last sentence: an illegal request exposed by a prefix stays exposed by every
extension of it, a stop included. No later transition licenses it. -/
theorem Exposes.extend {M : Sem κ α} {s s' : RunState κ} {h h' : List (Config κ × α)}
    (he : M.Exposes h s) (hr : Run M.Step s h' s') : M.Exposes (h ++ h') s' := by
  rcases he with ⟨p, hp, hrej⟩ | ⟨σ, hs, hrej⟩
  · exact .inl ⟨p, List.mem_append_left _ hp, hrej⟩
  · cases hr with
    | nil => exact .inr ⟨σ, by simpa using hs, hrej⟩
    | @cons σ' a s₁ s₂ h'' hst hr' =>
      rcases hs with h | h
      · cases h
        exact .inl ⟨(σ, a), by simp, hrej⟩
      · cases h

end Sem

end

end Ern.ControlFlow
