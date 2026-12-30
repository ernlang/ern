import Ern.Corpus.ControlFlowCounted
import Ern.Corpus.ControlFlowCharted
import Ern.Corpus.ControlFlowUsages

/-!
# Control flow corpus: the executions of the counter under a lock (test module)

* `counter_first`, `counter_second`, `counter_contended`, `counter_early`: complete executions of `program` for distinct interleavings, each with its graph: the two sections are ordered by the release of the first one and the acquisition that reads it (B7.28; S2 C48, C49);
* `counter_waits`, `waits_legal`: a request that waits is legal, and changes nothing (B7.14; S2 C16.2);
* `tally_uses`: distinct uses of each contract under its precondition, where the lock is available, and where another context holds it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Yard

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events

/-- The next request of the context `c` is an acquisition. -/
def asking (σ : Config (Ctl Θy Empty)) (c : Nat) : Bool := match (σ.Q c).bind (request program) with
  | some (.core (.mutex (.acquire _ _))) => true
  | _ => false

/-- The task whose mark is the number 0 makes its section first: each acquisition finds the lock available, and the read of the entry gives 2, 1, 1. -/
theorem counter_first (m : Mach) : Realized (reference _) program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (0, .did (.derive 2 0 .observe)), (0, .launch 2 [7] []), (1, .did (.write 6 7 [0])), (1, .acquire 0), (1, .did (.read 9 4)), (1, .did (.write 9 4 [1])), (1, .did (.write 9 5 [1])),
      (1, .unlock 0 9), (1, .finish), (2, .did (.write 8 8 [0])), (2, .acquire 0), (2, .did (.read 10 4)), (2, .did (.write 10 4 [2])), (2, .did (.write 10 6 [1])), (2, .unlock 0 10), (2, .finish), (0, .join 1), (0, .join 2), (0, .acquire 0),
      (0, .did (.read 11 3)), (0, .unlock 0 11), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 31 = some (.data [2, 1, 1]) := by
  refine charted_locked program_formed [(0, 45, 0), (1, 30, 0), (2, 30, 0), (0, 14, 0)] ?_ ?_ <;> decide +kernel

/-- **The other order of the two sections** (B7.28): the same operations of each context, and the same contents at the end. -/
theorem counter_second (m : Mach) : Realized (reference _) program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (0, .did (.derive 2 0 .observe)), (0, .launch 2 [7] []), (2, .did (.write 8 8 [0])), (2, .acquire 0), (2, .did (.read 9 4)), (2, .did (.write 9 4 [1])), (2, .did (.write 9 6 [1])),
      (2, .unlock 0 9), (2, .finish), (1, .did (.write 6 7 [0])), (1, .acquire 0), (1, .did (.read 10 4)), (1, .did (.write 10 4 [2])), (1, .did (.write 10 5 [1])), (1, .unlock 0 10), (1, .finish), (0, .join 1), (0, .join 2), (0, .acquire 0),
      (0, .did (.read 11 3)), (0, .unlock 0 11), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 31 = some (.data [2, 1, 1]) := by
  refine charted_locked program_formed [(0, 45, 0), (2, 30, 0), (1, 30, 0), (0, 14, 0)] ?_ ?_ <;> decide +kernel

/-- **A contended acquisition** (B7.14; B7.20): the second task asks for the lock during the section of the first one, waits, and gets it from its release. -/
theorem counter_contended (m : Mach) : Realized (reference _) program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (0, .did (.derive 2 0 .observe)), (0, .launch 2 [7] []), (1, .did (.write 6 7 [0])), (1, .acquire 0), (1, .did (.read 9 4)), (2, .did (.write 8 8 [0])), (1, .did (.write 9 4 [1])),
      (1, .did (.write 9 5 [1])), (1, .unlock 0 9), (1, .finish), (2, .acquire 0), (2, .did (.read 10 4)), (2, .did (.write 10 4 [2])), (2, .did (.write 10 6 [1])), (2, .unlock 0 10), (2, .finish), (0, .join 1), (0, .join 2), (0, .acquire 0),
      (0, .did (.read 11 3)), (0, .unlock 0 11), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 31 = some (.data [2, 1, 1]) := by
  refine charted_locked program_formed [(0, 45, 0), (1, 14, 0), (2, 7, 0), (1, 16, 0), (2, 23, 0), (0, 14, 0)] ?_ ?_ <;> decide +kernel

/-- The first task is in its section when the entry creates the second one. -/
theorem counter_early (m : Mach) : Realized (reference _) program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (1, .did (.write 6 7 [0])), (1, .acquire 0), (1, .did (.read 7 4)), (0, .did (.derive 2 0 .observe)), (0, .launch 2 [8] []), (2, .did (.write 9 8 [0])), (1, .did (.write 7 4 [1])),
      (1, .did (.write 7 5 [1])), (1, .unlock 0 7), (1, .finish), (2, .acquire 0), (2, .did (.read 10 4)), (2, .did (.write 10 4 [2])), (2, .did (.write 10 6 [1])), (2, .unlock 0 10), (2, .finish), (0, .join 1), (0, .join 2), (0, .acquire 0),
      (0, .did (.read 11 3)), (0, .unlock 0 11), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 31 = some (.data [2, 1, 1]) := by
  refine charted_locked program_formed [(0, 30, 0), (1, 14, 0), (0, 15, 0), (2, 7, 0), (1, 16, 0), (2, 23, 0), (0, 14, 0)] ?_ ?_ <;> decide +kernel

/-- A prefix where the second task asks for the lock that the first one holds: a diagnostic, without graph. -/
theorem counter_waits (m : Mach) : Strolled program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (0, .did (.derive 2 0 .observe)), (0, .launch 2 [7] []), (1, .did (.write 6 7 [0])), (1, .acquire 0), (1, .did (.read 9 4)), (2, .did (.write 8 8 [0]))] fun σ => asking σ 2 = true ∧ σ.st.L.reg = [⟨3, some 9⟩] := by
  refine wended [(0, 45, 0), (1, 14, 0), (2, 7, 0)] ?_
  decide +kernel

/-- The creation of the second task, where the lock is available. -/
theorem counter_ready (m : Mach) : Strolled program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (0, .did (.derive 2 0 .observe))] fun σ => launchedBy program σ 0 = some (21, [(0, .desig 7 0)]) ∧ σ.st.L.reg = [⟨3, none⟩] ∧ σ.st.V 5 = some 0 := by
  refine wended [(0, 41, 0)] ?_
  decide +kernel

/-- The same creation, while the first task holds the lock. -/
theorem counter_ready_held (m : Mach) : Strolled program m [(0, .did (.boot 0 [1, 2] .modify)), (0, .did (.enter [2] 0)), (0, .did (.write 1 3 [0, 0, 0])), (0, .did (.write 2 2 [0])), (0, .did (.derive 1 3 .modify)), (0, .did (.install 3 1)), (0, .create 0), (0, .did (.derive 2 0 .observe)),
      (0, .did (.derive 2 0 .observe)), (0, .launch 1 [5] []), (1, .did (.write 6 7 [0])), (1, .acquire 0), (1, .did (.read 7 4)), (0, .did (.derive 2 0 .observe))] fun σ => launchedBy program σ 0 = some (21, [(0, .desig 8 0)]) ∧ σ.st.L.reg = [⟨3, some 7⟩] ∧ σ.st.V 5 = some 0 := by
  refine wended [(0, 30, 0), (1, 14, 0), (0, 11, 0)] ?_
  decide +kernel

/-- **A request that waits for the lock is legal, and cannot be made** (B7.14; B7.20; S2 C16): on every execution, an acquisition that finds a recorded grant is no error. -/
theorem waits_legal {m : Mach} {h : List (Config (Ctl Θy Empty) × Act Θy Empty)} {σ : Config (Ctl Θy Empty)} (hr : Run (Step program (Ext.empty Θy) m) (.running program.init) h (.running σ)) {c g a : Nat} {sh : UnitShape} {q : Ctl Θy Empty} (hq : σ.Q c = some q) (hd : request program q = some (.core (.mutex (.acquire (a, 0) sh))))
    (hg : σ.st.L.reg = [⟨3, some g⟩]) : Legal c (.mutex (.acquire (a, 0) sh) : Demand Θy) σ.st ∧ ¬ Enabled (.mutex (.acquire (a, 0) sh) : Demand Θy) σ.st := by
  have hl := ((concurrent_safe (counter_accepted m) hr).2 q _ hq hd).1
  refine ⟨hl, fun he => ?_⟩
  have h₁ : OptP (lockAt Θy.L σ.st.S σ.st.L.reg 0) (fun i => AcquireLegal Θy.L σ.st.S σ.st.L.reg c i) False := hl.1
  cases hi : lockAt Θy.L σ.st.S σ.st.L.reg 0 with
  | none => rw [hi] at h₁; exact h₁
  | some i =>
    obtain ⟨e, hei, -⟩ := lockAt_some hi
    have := (acquire_waits (m := (a, 0)) hi hei).1 he
    rw [hg] at hei
    match i, hei with
    | 0, hei => cases hei; cases this
    | i + 1, hei => cases hei

/-- The precondition of the contract holds at the creation that such an execution reaches (B7.1; B7.3). -/
theorem tally_used {l : List (Nat × Stride)} {args : List (Nat × LVal)} {ψ : Shared → Prop} (h : Strolled program .typed l fun σ => launchedBy program σ 0 = some (21, args) ∧ ψ σ.st) : ∃ t st, Enrolled 1 0 t st ∧ ψ st := by
  obtain ⟨h, σ, hr, -, hl, hψ⟩ := h
  obtain ⟨q, hq, hl⟩ := Option.bind_eq_some_iff.1 hl
  have key : ∀ {cl : Call} {x : Option Nat}, q.phase.User → q.cur = .run (.launch cl x) → ((program.launching q.env cl).map fun t => (t.1.name, t.2.args)) = some (21, args) → ∃ t st, Enrolled 1 0 t st ∧ ψ st := fun {cl x} hu hc ht => by
    obtain ⟨K, F, t, h₁, -, h₂, -, h₃⟩ := concurrent_launch (counter_accepted .typed) hr hq hu hc
    rw [h₂] at ht
    have hF : F.name = 21 := congrArg Prod.fst (Option.some.inj ht)
    have h₁ : tallies F.name = some K := h₁
    rw [hF] at h₁
    cases h₁
    exact ⟨t, σ.st, h₃, hψ⟩
  split at hl
  · rename_i hp hc; exact key (by rw [hp]; trivial) hc hl
  · rename_i hp hc; exact key (by rw [hp]; trivial) hc hl
  · cases hl

/-- **Each contract has distinct uses under its precondition** (B7.1; B7.3): where the lock is available, and where another context holds it; with the same access, the same marks and the same counter. -/
theorem tally_uses {i : Nat} (hi : i < 2) : ∃ t st t' st', Enrolled i 0 t st ∧ Enrolled i 0 t' st' ∧ st.L.reg = [⟨3, none⟩] ∧ ∃ g, st'.L.reg = [⟨3, some g⟩] := by
  obtain ⟨t, st, h₁, e₁, m₁⟩ := tally_used (ψ := fun st => st.L.reg = [⟨3, none⟩] ∧ st.V 5 = some 0) (counter_ready .typed)
  obtain ⟨t', st', h₂, e₂, m₂⟩ := tally_used (ψ := fun st => st.L.reg = [⟨3, some 7⟩] ∧ st.V 5 = some 0) (counter_ready_held .typed)
  refine ⟨t, st, t', st', ?_, ?_, e₁, 7, e₂⟩
  · match i, hi with
    | 0, _ => exact ⟨h₁.args, h₁.yard, h₁.tallied, m₁⟩
    | 1, _ => exact h₁
  · match i, hi with
    | 0, _ => exact ⟨h₂.args, h₂.yard, h₂.tallied, m₂⟩
    | 1, _ => exact h₂

end Ern.Corpus.ControlFlow.Yard
