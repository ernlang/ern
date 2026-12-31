import Ern.ControlFlow.Disorder
import Ern.Corpus.ControlFlowBarred
import Ern.Corpus.ControlFlowReordered

/-!
# Control flow corpus: programs whose histories lack an order (test module)

* `unlinked`: what a list of happenings shows of the order of the history: a context that creates nothing in between, that nobody has awaited, and that puts no lock at disposal, precedes nothing of another context;
* `early_refused`, `flag_refused`: the two programs of `ControlFlowUnordered` whose text is in the fragment: two writes, or a write and a read, that nothing orders; so no terms accept them;
* `nested_refused`: the program where a task lends again what it has received and ends without an awaiting is outside the fragment. Its refusal is direct: the first task is awaited, and its creator reads the place that the delegate has not left.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Disordered

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Reordered Ern.Corpus.ControlFlow.Premises

/-! ## The absence of an order in the history -/

section
variable {Θ : Contracts}

/-- The operation puts a lock at disposal (S2 C17, C18). -/
def Frees : Happening Θ → Prop
  | .done _ (.mutex (.unlock _ _)) _ _ _ | .done _ (.mutex (.recover _)) _ _ _ => True
  | _ => False

instance (y : Happening Θ) : Decidable (Frees y) := by unfold Frees; split <;> infer_instance

/-- Between the entries `i` and `j` the context `c` creates no context; before `j` nobody has awaited it; and it puts no lock at disposal. -/
def Aloof (ys : List (Nat × Happening Θ)) (c i j : Nat) : Prop := (∀ e ∈ makes ys, ¬ (i ≤ e.1 ∧ e.1 ≤ j ∧ e.2.1 = c)) ∧ (∀ e ∈ awaits ys, ¬ (e.1 ≤ j ∧ e.2.1 = c)) ∧ ∀ y ∈ ys, y.2.source.1 = c → ¬ Frees y.2

instance (ys : List (Nat × Happening Θ)) (c i j : Nat) : Decidable (Aloof ys c i j) := by unfold Aloof; infer_instance

instance (st : Shared) (d : Demand Θ) (l : Nat) : Decidable (d.Touches st l) := by unfold Demand.Touches; split <;> infer_instance
instance (st : Shared) (d : Demand Θ) (l : Nat) : Decidable (d.Writes st l) := by unfold Demand.Writes; split <;> infer_instance
instance (d : Demand Θ) (l : Nat) : Decidable (d.Shares Θ l) := by unfold Demand.Shares; split <;> infer_instance

/-- Two happenings, one with its state after it, are accesses in conflict of two contexts, and one of them is not atomic (S2 C33). -/
def Clashing (l : Nat) : Happening Θ → Happening Θ → Prop
  | .done c d _ st st', .done c' d' _ st₁ _ => c ≠ c' ∧ d.Touches st l ∧ d'.Touches st₁ l ∧ l < st'.S.P.length ∧ (d.Writes st l ∨ d'.Writes st₁ l) ∧ (¬ d.Shares Θ l ∨ ¬ d'.Shares Θ l)
  | _, _ => False

instance (l : Nat) (x y : Happening Θ) : Decidable (Clashing l x y) := by unfold Clashing; split <;> infer_instance

/-- What is computed for it: such accesses to the leaf `l`, at the entries `i` and `j`, and nothing that orders them. -/
def Scattered (ys : List (Nat × Happening Θ)) (i j l : Nat) : Prop := i < j ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ Clashing l x.2 y.2 ∧ Aloof ys x.2.source.1 i j

instance (ys : List (Nat × Happening Θ)) (i j l : Nat) : Decidable (Scattered ys i j l) := by unfold Scattered; infer_instance

variable {h : Trail Θ} {σ : Config (Ctl Θ Empty)} {ys : List (Nat × Happening Θ)}

/-- **Such a context precedes nothing of another one** (B7.26–29; S2 C28, C32, C48, C49). -/
theorem unlinked (hl : Lists ys (historyOf (cfgOf h σ) (actOf h))) {c i j : Nat} (hu : Aloof ys c i j) (hc : doer (actOf h) (fun _ => none) i = some c) (he : Earlier (doer (actOf h) fun _ => none) (annals (cfgOf h σ) (actOf h) fun _ => none) i j) : doer (actOf h) (fun _ => none) j = some c := by
  obtain ⟨u₁, u₂, u₃⟩ := hu
  rw [annals_recorded] at he
  have link : ∀ {a b}, Tie (doer (actOf h) fun _ => none) (historyOf (cfgOf h σ) (actOf h)) a b → doer (actOf h) (fun _ => none) a = some c → i ≤ a → b ≤ j → doer (actOf h) (fun _ => none) b = some c := fun {a b} ht ha hia hbj => by
    have who : ∀ {c' d o st st'}, historyOf (cfgOf h σ) (actOf h) a = some (.done c' d o st st') → c' = c := fun e => Option.some.inj ((doer_recorded e).symm.trans ha)
    cases ht with
    | own _ hi hj => rw [hj, ← hi, ha]
    | created hab hi _ =>
      cases who hi
      exact absurd ⟨hia, Nat.le_trans (Nat.le_of_lt hab) hbj, rfl⟩ (u₁ _ (List.mem_filterMap.2 ⟨_, (hl.mem _ _).1 hi, rfl⟩))
    | completed hab hi hj =>
      cases who hi
      exact absurd ⟨hbj, rfl⟩ (u₂ _ (List.mem_filterMap.2 ⟨_, (hl.mem _ _).1 hj, rfl⟩))
    | released hab hi _ _ =>
      obtain ⟨c', op, o, st, st', e, h', -⟩ := hi
      cases who e
      refine absurd ?_ (u₃ _ ((hl.mem _ _).1 e) rfl)
      rcases h' with ⟨m, g, rfl⟩ | ⟨m, rfl⟩ <;> trivial
  have fwd : ∀ {a b}, Earlier (doer (actOf h) fun _ => none) (historyOf (cfgOf h σ) (actOf h)) a b → a < b := fun h => by
    induction h with
    | single h => cases h <;> assumption
    | tail _ h ih => exact Nat.lt_trans ih (by cases h <;> assumption)
  have key : ∀ {b}, Earlier (doer (actOf h) fun _ => none) (historyOf (cfgOf h σ) (actOf h)) i b → b ≤ j → doer (actOf h) (fun _ => none) b = some c := fun he => by
    induction he with
    | single ht => exact fun hb => link ht hc (Nat.le_refl _) hb
    | tail hp ht ih => exact fun hb => link ht (ih (Nat.le_trans (Nat.le_of_lt (fwd (.single ht))) hb)) (Nat.le_of_lt (fwd hp)) hb
  exact key he (Nat.le_refl _)

/-- Then the history is disordered (B7.28; S2 C51.2(c, d)). -/
theorem Scattered.disorder {i j l : Nat} (hl : Lists ys (historyOf (cfgOf h σ) (actOf h))) (hs : Scattered ys i j l) : Disorder (cfgOf h σ) (actOf h) fun _ => none := by
  obtain ⟨hij, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, hc, hu⟩ := hs
  have hx := (hl.mem _ _).2 hx
  have hy := (hl.mem _ _).2 hy
  have stated : ∀ {k z}, historyOf (cfgOf h σ) (actOf h) k = some z → ∃ c d o, z = .done c d o (cfgOf h σ k).st (cfgOf h σ (k + 1)).st := fun {k z} e => by
    obtain ⟨a, -, h₂⟩ := Option.bind_eq_some_iff.1 e; exact happens_done h₂
  obtain ⟨c, d, o, rfl⟩ := stated hx
  obtain ⟨c', d', o', rfl⟩ := stated hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc
  refine .contest (x := .done c d o _ _) (y := .done c' d' o' _ _) hij (by rw [annals_recorded]; exact hx) (by rw [annals_recorded]; exact hy) h₁ h₂ h₃ h₄ h₅ h₆ fun he => h₁ ?_
  exact Option.some.inj ((unlinked hl hu (doer_recorded hx) he).symm.trans (doer_recorded hy))

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- **No terms accept a program of the fragment with such an execution** (B7.28–31; B8.1; B8.4; S2 C33, C51.2(c, d)). -/
theorem scattered_refused {P : Program (capΘ at4 sat ends) Empty} {B : Bounds} (hg : P.Grounded) (hst : P.StatusIn) (hB : Fragment B P) (hf : P.founds = []) (cs : List (Nat × Nat × Nat)) (i j l : Nat) (h : (roam P .typed (phrases cs) P.init []).isSome = true)
    (hd : gather P 0 (phrases cs) P.init [] (fun ys => decide (Scattered ys i j l)) = true) (N : Concert (capΘ at4 sat ends) Empty) (D : Roster → Dom (capΘ at4 sat ends) Empty) : ¬ SafeConcurrent N D (Ext.empty _) .typed P := by
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₃, -, -⟩ := roam_spec h₁
  have hr := runs_run (runs_any .typed h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append] at hd
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  exact disorder_refused hg hst hB caps_blind caps_excludes (t := .fin _ (.running _)) hr (recorded hf) ((of_decide_eq_true hd : Scattered _ i j l).disorder hL) N D

end

/-! ## Three programs -/

open Ern.Corpus.ControlFlow.Unordered

theorem early_grounded : earlyProgram.Grounded :=
  front_grounded (names := [(1, .desig 0 0)]) (fun _ => rfl) (by decide) (n := 1) (m := 1) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)
theorem flag_grounded : flagProgram.Grounded :=
  series_grounded (names := [(1, .desig 0 0), (2, .desig 1 1)]) (fun _ => rfl) (by decide) (n := 2) (m := 2) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- **No terms accept the program where the end of a right stands for an awaiting** (B7.10; B7.28; B8.1; S2 C33, C45). -/
theorem early_refused (N : Concert Θf Empty) (D : Roster → Dom Θf Empty) : ¬ SafeConcurrent N D (Ext.empty Θf) .typed earlyProgram :=
  scattered_refused (B := { tasks := [10] }) early_grounded nofun (caps_fragment (by decide +kernel) nofun nofun (.inl rfl)) rfl [(0, 23, 0), (1, 10, 0), (0, 1, 0)] 30 33 0 (by decide +kernel) (by decide +kernel) N D

/-- **Nor the program where the value of a relaxed flag stands for a synchronization** (B7.22, B7.23; B7.28; B8.1; S2 C32.1, C33, C40). -/
theorem flag_refused (N : Concert (Θo Φ) Empty) (D : Roster → Dom (Θo Φ) Empty) : ¬ SafeConcurrent N D (Ext.empty (Θo Φ)) .typed flagProgram :=
  scattered_refused (B := { tasks := [13] }) flag_grounded nofun (caps_fragment (by decide +kernel) nofun (by decide +kernel) (.inl rfl)) rfl [(0, 28, 0), (1, 13, 0), (0, 9, 1)] 35 48 0 (by decide +kernel) (by decide +kernel) N D

/-- **Nor the program where a task lends again what it has received, and ends** (B7.10, B7.27; B7.31; B8.1; S2 C43): the first task has ended, its awaiting succeeds, and the creator asks to read the place on which the delegate, which has not begun, has the only right. This program is outside the fragment, since a task there launches another one; so its refusal does not come from the order of its history. -/
theorem nested_refused (m : Mach) (N : Concert Θf Empty) (D : Roster → Dom Θf Empty) : ¬ SafeConcurrent N D (Ext.empty Θf) m nestedProgram := by
  refine Paths.refused (c := 0) (l := [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 1)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [2] []),
    (1, .did (.write 3 1 [0])), (1, .did (.derive 2 0 .observe)), (1, .did (.release 4)), (1, .did (.derive 2 0 .modify)), (1, .launch 2 [5] []), (1, .finish), (0, .join 1)]) (roamed [(0, 23, 0), (1, 24, 0), (0, 2, 0)] ?_) N D
  decide +kernel

/-- With its two tasks as the created contexts, its text is not in the fragment (B8.3): one of them launches the other one. -/
theorem nested_outside : ¬ nestedProgram.Discreet { tasks := [11, 12] } := by decide +kernel

end Ern.Corpus.ControlFlow.Disordered
