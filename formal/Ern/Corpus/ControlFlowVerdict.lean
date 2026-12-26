import Ern.ControlFlow.Verdict
import Ern.Corpus.ControlFlowEntirePlan

/-!
# Control flow corpus: the acceptance of `entire` from its verdict (test module)

The conventions are those of `Ern.Corpus.ControlFlowEntire` and `Ern.Corpus.ControlFlowEntirePlan`.

* `entire_entered`: the entry of the designated plan is represented by the declared facts, from the initial configuration;
* `entire_accepted`: the program of the designated plan is accepted. This comes from its verdict and from the contracts, not from its
  execution;
* `entire_safe`: no raw pre-execution of the program has a rejected demand: its leaves are ordinary.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

namespace Entire

/-- The names of the entry, with the authority and the place that each designates. -/
def entryNames : List (NKey × Nat × Nat) := names.map fun x => (x.1, x.2, x.2)

/-- Every place of these contracts is in the only declared class. -/
theorem kinded (k i : Nat) : Kinded Θd (rules.on (decls entire) designated) k i := by
  constructor <;> simp [rules, Rules.on, AtomicLeaf, testKS]
  intro h; exact h

/-- The provider has room for one place (B2.1.4). -/
theorem room_one : Capacity Θd.ks.toK inner 1 := (limited_capacity (wK []) inner 1).1

/-- The bindings of the entry. -/
abbrev entryEnv : Env := fun n => if 2 ≤ n ∧ n < 6 then some (.desig n n) else none

theorem entire_formation : InitContract (framed (List.replicate 6 (none, 0)) entryEnv 0 inner.prov 1 designated) := entire_init designated

/-- The declared entry of the program (`Declared`): the facts that the judgment reads are those of the frame after its prefix. -/
theorem entire_declared : Declared (decls entire) (rules.on (decls entire) designated) designated inner (List.replicate 6 (none, 0))
    entryEnv 0 1 entryNames where
  shape := rfl
  wf := by decide
  rights := by decide
  own := fun _ _ => rfl
  kinds := fun _ _ => kinded _ _
  facts := fun f => ⟨(by decide +kernel : ∀ f ∈ rules.entry, f ∈ frameFacts (decls entire) designated.skel inner.prov entryNames) f,
    (by decide +kernel : ∀ f ∈ frameFacts (decls entire) designated.skel inner.prov entryNames, f ∈ rules.entry) f⟩
  names := by decide
  scalars := fun x vs h => by unfold entryEnv at h; split at h <;> cases h
  env := fun x v h => by
    unfold entryEnv at h; split at h
    · cases h; simp only [LVal.Tidy, Reserve.Has, inner, List.mem_singleton]; omega
    · cases h
  reserved := fun x hx => by
    have : x ∈ [0, 1] := by simpa [Reserve.Has, inner] using hx
    exact (by decide +kernel : ∀ x ∈ [0, 1], x ∈ Decls.rootsOf (List.replicate 6 (none, 0)) ∧
      ((decls entire).kids designated.skel ⟨0, x, false⟩).isEmpty = true) x this
  provider := rfl
  valid := by show (1 : Nat) < 100; decide
  settled := rfl

/-- **The contracts of the program of the designated plan** (`Contracted`): each is established from the declarations. -/
theorem entire_contracted : Contracted (decls entire) rules designated inner (List.replicate 6 (none, 0))
    entryEnv 0 1 entryNames 1 where
  init := entire_formation
  declared := entire_declared
  declares := entire_declares
  capacity := room_one
  grants := entire_declared.grants entire_formation (fun _ _ _ _ _ => kinded _ _) (fun _ _ _ _ _ => trivial) fun _ _ _ => trivial

/-- The program reaches the start of its designated plan, whose state is represented by the declared facts (B1.6, B3.6.5). -/
theorem entire_entered :
    (∃ h, Run (Step (prog designated) (.empty Θd) .typed) (.running (prog designated).init) h (.running
      (framedStart (List.replicate 6 (none, 0)) entryEnv 0 inner.prov 1 designated))) ∧
    Entered (decls entire) (rules.on (decls entire) designated) designated inner 1
      (framedStart (List.replicate 6 (none, 0)) entryEnv 0 inner.prov 1 designated)
      ⟨.entry, entryEnv, none, .run designated, [], 0⟩ :=
  ⟨entire_declared.run (entire_declared.inv₁ entire_formation),
    entire_declared.entered entire_formation (by decide +kernel) designated_fits.1⟩

/-- **The program of the designated plan is accepted, from its verdict** (B1.7, B3.6.6): it has a derivation with its boot, its normal exit fact
and no unresolved transfer. -/
theorem entire_accepted : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (Ext.empty Θd) .typed
    (prog designated) :=
  verdict_accepted entire_judged.1 entire_designated (by decide +kernel) entire_tidy.1 (Nat.le_of_eq entire_tidy.2) entire_contracted _

/-- **No raw pre-execution of the program has a rejected demand** (B1.8): the program has no Atomic leaf. -/
theorem entire_safe {t : Trace Θd Empty} (ht : PreExec₀ (prog designated) (.empty Θd) t) (c : Nat) :
    ¬ t.Demand (prog designated) (.empty Θd) c .reject :=
  (verdict_raw (fun l => by constructor <;> simp [AtomicLeaf, testKS]) entire_judged.1 entire_designated (by decide +kernel) entire_tidy.1
    (Nat.le_of_eq entire_tidy.2) entire_contracted ht).1 c

end Entire

end Ern.Corpus.ControlFlow
