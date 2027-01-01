import Ern.Corpus.ControlFlowSources
import Ern.Corpus.ControlFlowTwofold

/-!
# Control flow corpus: the composition on a step that reads two atomic units (test module)

B8.3; B8.4, points 2 and 4; S2 C26, C31, C34, C36, C38, C42, C51.2(b).

* `paired_premises`: the premises of `composes` hold together on `Units.paired`, which is outside of `Single`; `paired_composed`: what the composition says of it;
* `paired_reads_both`: an execution of `Exec_val(P)` up to the read of the aggregate: this step has one event for each unit, each one with its own source and its value, in a consistent graph whose events are safe;
* `paired_confused`: on the labels of this execution, no choice of one event for each step satisfies the condition of the inherited trace on the units. This is a limit of the projection, that keeps one representative of a step, and neither of the conditions on the events nor of B8.4;
* `shared_refused`: the shared write of the two units by one operation is refused (S2 C38): the ordinary read is another operation, under the exclusive right (S2 C42).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Units

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Premises Ern.Corpus.ControlFlow.Seeded Ern.Corpus.ControlFlow.Sources

/-! ## The premises, and what follows (B8.4; B8.7) -/

abbrev R := reference (Θo Φ)
abbrev judging : Judging (Θo Φ) := ⟨concert (Φ := Φ) [], fun ρ => Woven.weaving (weave .typed ρ)⟩

/-- **The part of the domain of `composes` outside of `Single` is not empty.** -/
theorem paired_premises : (Accepted judging paired ∧ Fragment { tasks := [] } paired ∧ Aim.Established R) ∧ ¬ Single paired :=
  ⟨⟨⟨paired_accepted .typed, paired_grounded, nofun⟩, caps_fragment paired_discreet nofun (by decide +kernel) (.inl rfl), caps_established⟩, paired_twofold⟩

/-- **The composition on it** (B8.4, points 1 to 5): the local obligations of each cut, without a pending rejection; and the safety of the events of each element of `Exec_type(P)`. -/
theorem paired_composed : (∀ t, TypedPre paired (Ext.empty _) t → ∀ h σ, t.Cut h (.running σ) → LocalObligations judging paired h σ ∧ ∀ c, ¬ Pending paired (Ext.empty _) σ c .reject) ∧ Aim.Safe paired R :=
  composes _ judging paired { tasks := [] } R paired_premises.1.1 paired_premises.1.2.1 paired_premises.1.2.2

/-! ## The execution -/

/-- The transitions of the entry, up to its read. -/
def steps₀ : List (Nat × Obs) := List.replicate 7 (0, .none)
def steps : List (Nat × Obs) := steps₀ ++ [(0, .content [5, 6])]

theorem trace_snoc {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {x : Nat × Obs} : ∀ {ts : List (Nat × Obs)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)},
    trace P σ (ts ++ [x]) = trace P σ ts ++ [(after P σ ts, (advance P x.1 x.2 (after P σ ts)).1)] ∧ after P σ (ts ++ [x]) = (advance P x.1 x.2 (after P σ ts)).2
  | [], _ => ⟨rfl, rfl⟩
  | t :: ts, σ => by
    obtain ⟨h₁, h₂⟩ := trace_snoc (P := P) (x := x) (ts := ts) (σ := (advance P t.1 t.2 σ).2)
    exact ⟨congrArg (_ :: ·) h₁, h₂⟩

/-- The configuration before the read. -/
def ahead : Config (Ctl (Θo Φ) Empty) := after paired paired.init steps₀

theorem ahead_asks : ahead.Q 0 = some ⟨.entry, paired.entryEnv, none, .run (once (.readV (.var 3)) (some 9)), [], 0⟩ := rfl

/-- The read is a transition of the machine, on the two values that the entry has written. -/
theorem steps_run (m : Mach) : Run (Step paired (Ext.empty _) m) (.running paired.init) (trace paired paired.init steps) (.running (after paired paired.init steps)) := by
  have h₁ : Runs paired m paired.init steps₀ := runs_any m (by decide +kernel)
  rw [steps, trace_snoc.1, trace_snoc.2]
  refine (runs_run h₁).append (.cons ?_ (.nil _))
  have hk : ahead.st.L.reg = [] ∧ ahead.st.L.ar = [] := by decide +kernel
  refine step_core (d := .readV 0 0) trivial ahead_asks rfl (legal_of_checks (by cases h : ahead.st.L; rw [h] at hk; cases hk.1; cases hk.2; rfl) (by decide +kernel) trivial) trivial id ⟨(by decide +kernel : 2 = (region ahead.st.S 0).length), fun l hl => ?_⟩
  have h : region ahead.st.S 0 = [1, 2] := by decide +kernel
  have hl : l ∈ region ahead.st.S 0 := hl
  have hnum : ∀ {w : Nat}, assoc (region ahead.st.S 0) [5, 6] l = some w → w < 100 := fun {w} hw => by
    rw [h] at hw
    have := assoc_mem hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  rw [h] at hl
  refine ⟨fun ho => absurd ho ?_, fun _ w hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  · cases m with
    | raw => trivial
    | typed => exact hnum hw

abbrev run₀ : Trail (Θo Φ) := trace paired paired.init steps
abbrev last₀ : Config (Ctl (Θo Φ) Empty) := after paired paired.init steps
/-- The producing history of the execution, and its graph where each atomic read takes the last modification. -/
abbrev hist₀ : Nat → Option (Happening (Θo Φ)) := told paired run₀ last₀
abbrev graph₀ : Graph (R.chronicle hist₀).Ev Nat Nat Nat Nat := (R.chronicle hist₀).last R.bytes

/-- **The step that reads the aggregate has one event for each unit** (B8.3; S2 C26, C31, C34, C42), in an execution of `Exec_val(P)`: both are ordinary reads under the exclusive right, on the units 1 and 2. Each one has one source, the write of its own part, whose value it observes. The graph is consistent, and the events of the execution are safe by the composition. -/
theorem paired_reads_both : ExecVal paired (Ext.empty _) (side paired R) (grown R paired run₀ last₀) ∧ (∃ w₁ w₂ r₁ r₂ : (R.chronicle hist₀).Ev, (r₁.1 = r₂.1 ∧ r₁ ≠ r₂ ∧ w₁.1 ≠ w₂.1) ∧ (traitAt R _ w₁ = some (.write 1 5) ∧ traitAt R _ w₂ = some (.write 2 6) ∧ traitAt R _ r₁ = some (.read 1 5) ∧ traitAt R _ r₂ = some (.read 2 6)) ∧
      (graph₀.unitOf r₁ = some 1 ∧ graph₀.unitOf r₂ = some 2) ∧ (graph₀.rf w₁ r₁ ∧ ∀ w, graph₀.rf w r₁ → w = w₁) ∧ graph₀.rf w₂ r₂ ∧ ∀ w, graph₀.rf w r₂ → w = w₂) ∧ graph₀.EventConsistent ∧ EventSafe R hist₀ (fun i => (cfgNext run₀ last₀ i).st) graph₀.rf graph₀.mo := by
  have hf : FedIn R (fun _ => none) (listing paired steps) ∧ (Bears R (listing paired steps) 3 0 0 (.write 1 5) ∧ Bears R (listing paired steps) 6 0 0 (.write 2 6) ∧ Bears R (listing paired steps) 8 0 0 (.read 1 5) ∧ Bears R (listing paired steps) 8 1 0 (.read 2 6)) ∧
      modifies R (listing paired steps) 1 = [((3, 0), 5)] ∧ modifies R (listing paired steps) 2 = [((6, 0), 6)] := by decide +kernel
  obtain ⟨hf, ⟨h₁, h₂, h₃, h₄⟩, m₁, m₂⟩ := hf
  have he := valued_trace (ρ := R) paired_formed (steps_run .raw) hf
  obtain ⟨w₁, e₁, t₁, -⟩ := h₁.event listed graph₀.rf graph₀.mo
  obtain ⟨w₂, e₂, t₂, -⟩ := h₂.event listed graph₀.rf graph₀.mo
  obtain ⟨r₁, e₃, t₃, -⟩ := h₃.event listed graph₀.rf graph₀.mo
  obtain ⟨r₂, e₄, t₄, -⟩ := h₄.event listed graph₀.rf graph₀.mo
  have hc : graph₀.EventConsistent := he.1.consistent
  have p₁ : (w₁.1, w₁.2.1) = (3, 0) := Prod.ext e₁.1 e₁.2
  have p₂ : (w₂.1, w₂.2.1) = (6, 0) := Prod.ext e₂.1 e₂.2
  refine ⟨he, ⟨w₁, w₂, r₁, r₂, ⟨e₃.1.trans e₄.1.symm, fun e => ?_, by rw [e₁.1, e₂.1]; decide⟩, ⟨t₁, t₂, t₃, t₄⟩, ⟨(readOn_of t₃ (u := 1) (v := 5) (by decide)).1.1, (readOn_of t₄ (u := 2) (v := 6) (by decide)).1.1⟩,
    sourced listed hc t₃ (u := 1) (v := 5) (by decide) (by rw [m₁, p₁]; decide), sourced listed hc t₄ (u := 2) (v := 6) (by decide) (by rw [m₂, p₂]; decide)⟩, hc, ?_⟩
  · have := e₃.2; rw [e, e₄.2] at this; cases this
  · obtain ⟨hA, hB, hE⟩ := paired_premises.1
    exact (Enacted.of hA hB hE (recorded paired_formed (steps_run .raw)).1 (Ern.ControlFlow.valued hA hB hE _ he)).safe

/-- A label, by what is computed of it. -/
theorem label_write {o : Option Label} {c a : Nat} {ls : List Nat} (h : (match o with | some (.kernel c' (.write a' ls')) => decide (c' = c ∧ a' = a ∧ ls' = ls) | _ => false) = true) : o = some (.kernel c (.write a ls)) := by
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h; rfl
  · cases h

theorem label_read {o : Option Label} {c a : Nat} {ls : List Nat} (h : (match o with | some (.kernel c' (.read a' ls')) => decide (c' = c ∧ a' = a ∧ ls' = ls) | _ => false) = true) : o = some (.kernel c (.read a ls)) := by
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h; rfl
  · cases h

/-- **The inherited trace cannot say it** (S2 C31, C38, C51.2(b)): on the public labels of this execution, whatever the choice of one event for each step is, on any graph. -/
theorem paired_confused {E U V S : Type} {G : Graph E Nat U V S} {K : StepEvents E} (hK : ∀ n < ((publics hist₀ 9).map (·.2)).length, K.ev n ≠ none) :
    ¬ UnitLeaf (Θo Φ).ks (Θo Φ).L R.orders (publicState hist₀ (fun i => (cfgNext run₀ last₀ i).st) 9) ((publics hist₀ 9).map (·.2)) G K :=
  units_confused (i := 1) (j := 2) (k := 3) (c := 0) (a := 0) (b := 0) (d := 0) (l := 1) (l' := 2) (by decide) (by decide) (by decide) (label_write (by decide +kernel)) (label_write (by decide +kernel)) (label_read (by decide +kernel)) hK

/-- **One shared write of the two units is refused** (S2 C38, C39), in each state and with each order: a shared write reaches one atomic unit at most. The entry reaches both by the read only, under its exclusive right (S2 C42). -/
theorem shared_refused {st : Shared} {c a p : Nat} {ord : Option MemOrder} {vs : List Nat} (h : region st.S p = [1, 2]) : ¬ Legal c (.store a p ord vs : Demand (Θo Φ)) st := fun hl => by
  have hd : WriteDisciplineOK (Θo Φ).ks (region st.S p) ord .store := hl.1.2
  rw [h] at hd
  exact absurd hd.2.2.1 (by decide)

end Ern.Corpus.ControlFlow.Units
