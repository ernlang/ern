import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowSignalled

/-!
# Control flow corpus: executions that start from declared observed contents (test module)

B1.6; B1.8; P35; P36; S2 C31, C34. The history of a program that declares observed contents begins with their initial writes, before its first transition.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Seeded

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Premises

/-! ## An element of `Exec_val(P)` from a schedule (B1.8) -/

section
variable {Θ : Contracts}

/-- The configurations and the transitions of a finite history, one point later: the first point is that of the initial writes. -/
def cfgNext (h : Trail Θ) (σ : Config (Ctl Θ Empty)) (i : Nat) : Config (Ctl Θ Empty) := cfgOf h σ (i - 1)
def actNext (h : Trail Θ) (i : Nat) : Option (Act Θ Empty) := if i = 0 then none else actOf h (i - 1)

/-- The producing history of a finite execution of `P`: its initial writes, then its operations. -/
abbrev told (P : Program Θ Empty) (h : Trail Θ) (σ : Config (Ctl Θ Empty)) : Nat → Option (Happening Θ) := annals (cfgNext h σ) (actNext h) P.prelude

theorem told_first {P : Program Θ Empty} {h : Trail Θ} {σ : Config (Ctl Θ Empty)} : told P h σ 0 = P.opening := by
  show (P.prelude 0).or _ = _
  show (P.opening).or (none : Option (Happening Θ)) = _
  cases P.opening <;> rfl

theorem told_next {P : Program Θ Empty} {h : Trail Θ} {σ : Config (Ctl Θ Empty)} {i : Nat} : told P h σ (i + 1) = historyOf (cfgOf h σ) (actOf h) i := by
  show (none : Option (Happening Θ)).or ((going (actNext h) (i + 1)).bind _) = _
  rw [Option.none_or]
  unfold going actNext historyOf cfgNext
  rw [ite_eq_right (Nat.succ_ne_zero i)]
  simp only [Nat.add_sub_cancel]
  cases actOf h i with
  | none => rfl
  | some a => cases a <;> rfl

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {ρ : Realization (capΘ at4 sat ends)}

/-- The graph of a finite execution, with the choice `last` of its sources. -/
abbrev grown (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (h : Trail (capΘ at4 sat ends)) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Exec (side P ρ) :=
  Aim.triple P ρ (.fin h (.running σ)) (cfgNext h σ) (actNext h) P.prelude ((ρ.chronicle _).last ρ.bytes).rf ((ρ.chronicle _).last ρ.bytes).mo

/-- The operations of these transitions, after the initial writes. -/
abbrev listing (P : Program (capΘ at4 sat ends) Empty) (ts : List (Nat × Obs)) : List (Nat × Happening (capΘ at4 sat ends)) := P.opening.toList.map (fun x => ((0 : Nat), x)) ++ chart P 1 ts P.init

/-- They are the entries of the producing history. -/
theorem listed {ts : List (Nat × Obs)} : Lists (listing P ts) (told P (trace P P.init ts) (after P P.init ts)) := by
  obtain ⟨c₁, c₂, c₃⟩ := chart_lists (P := P) (ts := ts) (n := 1) (σ := P.init)
  refine ⟨fun i x => ?_, List.pairwise_append.2 ⟨?_, c₂, fun a ha b hb => ?_⟩⟩
  · rw [List.mem_append]
    cases i with
    | zero =>
      rw [told_first]
      refine ⟨fun h => .inl (List.mem_map.2 ⟨x, by rw [h]; exact .head _, rfl⟩), fun h => h.elim (fun h => ?_) fun h => absurd (c₃ _ h) (Nat.not_succ_le_zero _)⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      cases e; exact Option.mem_toList.1 hy
    | succ i =>
      rw [told_next, c₁ i x, Nat.add_comm 1 i]
      refine ⟨.inr, fun h => h.resolve_left fun h => ?_⟩
      obtain ⟨y, -, e⟩ := List.mem_map.1 h
      cases e
  · cases P.opening with
    | none => exact .nil
    | some => exact .cons nofun .nil
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; exact c₃ b hb

/-- They are recorded, and the history is on their states. -/
theorem recorded (hP : InitContract P) {m : Mach} {ts : List (Nat × Obs)} (hr : Run (Step P (Ext.empty _) m) (.running P.init) (trace P P.init ts) (.running (after P P.init ts))) : Records P (.fin (trace P P.init ts) (.running (after P P.init ts))) (cfgNext (trace P P.init ts) (after P P.init ts)) (actNext (trace P P.init ts)) P.prelude ∧
    Unfolding (told P (trace P P.init ts) (after P P.init ts)) fun i => (cfgNext (trace P P.init ts) (after P P.init ts) i).st := by
  have h := (Reordered.timed (h := trace P P.init ts) (σ := after P P.init ts)).opened (P := P) (run_proceeds hP hr).2
  exact ⟨h, h.unfolding hP hr⟩

/-- The history of an element of these domains is on the states of its execution. -/
theorem told_unfolding (hP : InitContract P) {h : Trail (capΘ at4 sat ends)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} {m : Mach} (hr : Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ)) : Unfolding (told P h σ) fun i => (cfgNext h σ i).st :=
  ((Reordered.timed (h := h) (σ := σ)).opened (P := P) (run_proceeds hP hr).2).unfolding hP hr

/-- **Transitions of the machine with a source for each atomic read, an initial write included, give an element of `Exec_val(P)`** (B1.6; B1.8). -/
theorem valued_trace (hP : InitContract P) {ts : List (Nat × Obs)} (hr : Run (Step P (Ext.empty _) .raw) (.running P.init) (trace P P.init ts) (.running (after P P.init ts))) (hf : FedIn ρ (fun _ => none) (listing P ts)) : ExecVal P (Ext.empty _) (side P ρ) (grown ρ P (trace P P.init ts) (after P P.init ts)) := by
  obtain ⟨hrec, hU⟩ := recorded hP hr
  have hc := (hf.sources listed).consistent hU
  refine ⟨⟨hr, .mk hrec _ _ ?_, hc.1, hc.2⟩, .mk fun r l v _ hs hn => absurd (caps_unit hs) hn⟩
  rintro a b u ⟨_, _, _, _, _, -, -, ha⟩ ⟨_, _, _, _, _, -, -, hb⟩ hab
  exact ⟨hab, u, ha, hb⟩

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- What a schedule gives: its transitions are those of the machine, and `φ` holds of the operations. -/
theorem scheduled (cs : List (Nat × Nat × Nat)) {φ : List (Nat × Happening (capΘ at4 sat ends)) → Prop} [DecidablePred φ] (h : (roam P .typed (phrases cs) P.init []).isSome = true)
    (hg : gather P 1 (phrases cs) P.init (P.opening.toList.map (0, ·)) (fun ys => decide (φ ys)) = true) : ∃ ts, (∀ m, Runs P m P.init ts) ∧ φ (listing P ts) := by
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₃, -, -⟩ := roam_spec h₁
  rw [gather_eq, show (P.opening.toList.map fun x => ((0 : Nat), x)).reverse = P.opening.toList.map fun x => ((0 : Nat), x) by cases P.opening <;> rfl] at hg
  exact ⟨_, fun m => runs_any m h₃, of_decide_eq_true hg⟩

/-- **A schedule of the machine with a source for each atomic read, an initial write included, gives an element of `Exec_val(P)`** (B1.6; B1.8), and the list of its operations, after these writes. -/
theorem valued_run (hP : InitContract P) (cs : List (Nat × Nat × Nat)) {φ : List (Nat × Happening (capΘ at4 sat ends)) → Prop} [DecidablePred φ] (h : (roam P .typed (phrases cs) P.init []).isSome = true)
    (hg : gather P 1 (phrases cs) P.init (P.opening.toList.map (0, ·)) (fun ys => decide (FedIn ρ (fun _ => none) ys ∧ φ ys)) = true) :
    ∃ h σ ys, ExecVal P (Ext.empty _) (side P ρ) (grown ρ P h σ) ∧ Lists ys (told P h σ) ∧ φ ys := by
  obtain ⟨ts, hr, hf, hy⟩ := scheduled cs h hg
  exact ⟨_, _, _, valued_trace hP (runs_run (hr .raw)) hf, listed, hy⟩

end

end Ern.Corpus.ControlFlow.Seeded
