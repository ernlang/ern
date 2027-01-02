import Ern.Corpus.TypeSystemFidelity

/-!
# Type system corpus: `half` under the two flavors (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-031 and TS-056. `fn half(dt: f32) -> f32 { let h = dt * 0.5; return h; }`, with an admitted computation, `h` materialized in a unit of its own, a copy of `h` for the result, and `h` still present at its end, the O13 of the unit.

* `halving`: the frame has a file that the computation does not touch, with its phase. So the mixed contracts of this frame do not satisfy the inherited condition (`half_not_byContents`): a phase is due there, and a scalar cannot be;
* `computed known`: the computation from an unknown operand, or the constant 2;
* `precise_half`: **the mixed flavor accepts both**: the calculation passes the duty test as a known constant does (TS-031: "Adding an unrelated file protocol cannot make an otherwise ordinary computed `f32` require a resource discharge"). `half_raw`: no request of a raw execution is rejected either, since every leaf of the frame is ordinary;
* `coarse_half`: **under the inherited flavor the calculation leaves the duty of the unknown result**, first at the O13 of the unit, then at the exit, and none for the constant (TS-056).

The unmet obligation is a limit of the calculation under the bound of the inherited flavor, which holds every type for one that may owe. It is no refusal of the source `half`: the same source is accepted under the precise bound. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-- The frame of `half`: the provider 0, the slot 1, the operand 2 and the destination 3 of the result, all of the scalar type; and a file at 4, with its phase 5, which the computation does not touch. -/
def halving : Stage where
  frame := [(none, 0), (none, 0), (none, 0), (none, 0), (none, 0), (some 4, 3)]
  units := [40]

theorem halving_sane : halving.Sane := by decide +kernel

variable (m : Bool)

/-- The body: the operand 2 is read, `h` is the unit 40, and the result 3 is a copy of `h`. With `known`, the constant 2 replaces the computation. -/
def computed (known : Bool) : halving.Body m := steps [put 2 4, .scope (unitIn 1 1 40 oneCell) (steps [
  if known then one (.value (0 : Nat) (.data [2])) (some 31) else steps [get 2 (some 30), one (.pure TOp.half [.var 30]) (some 31)],
  one (.write (.var 40) (.var 31)), get 40 (some 32), one (.write (.var 3) (.var 32))])]

def quiet : Head (halving.Θ m) Empty → Bool := fun _ => false

set_option maxRecDepth 50000 in
theorem computed_designated : ∀ m known, designate (halving.decls m (computed m known)) 3000 (computed m known) = some (.ok ((computed m known).insert (endsIn []))) := by
  intro m known; cases m <;> cases known <;> exact designate_of (t := []) (by decide +kernel) rfl

/-- The unmet obligations of the source, with their nodes. -/
def unmet (known : Bool) : Option (Except Cause (List (SCur × Clause))) := (judge (halving.decls m (computed m known)) (halving.rules m (computed m known) (quiet m)) 3000 (computed m known)).map fun r => r.map fun l => l.map fun x => (x.1.cur, x.2)

set_option maxRecDepth 50000 in
/-- **The mixed flavor accepts the computation as it accepts the constant** (TS-031: "the ordinary calculation must pass the duty test just as a known ordinary constant does"): the verdict is an acceptance, with the same contracts that refuse the end of an open phase. -/
theorem precise_half : ∀ known, Verdict (computed true known) ((computed true known).insert (endsIn [])) (quiet true) := by
  intro known
  have hd := computed_designated true known
  cases known <;> exact
    { designated := hd, judged := judge_of hd (by decide +kernel), checked := by decide +kernel, formed := by decide +kernel, tidy := by decide +kernel, peak := by decide +kernel, values := by decide +kernel }

/-- **The mixed contracts of this frame do not satisfy the inherited condition** (TS-056): they refuse the end of the open phase 5, and the scalar type may not owe. So the verdicts of `precise_half` owe nothing to it. -/
theorem half_not_byContents : ¬ ByContents (halving.Θ true) :=
  not_byContents (precise_half false).declares (pt := ⟨0, ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩⟩) (q := 5) (ls := [(5, some 1)]) (k := .exit) (fun h => by have := h (5, some 1) (List.mem_singleton_self _); revert this; decide) (l := 2) (by decide)

/-- **On the raw machine too, no request of the accepted program is rejected** (S3 B1.8, B3.6.6): the leaves of the frame are all ordinary, so each raw execution is a typed one. -/
theorem half_raw (known : Bool) {t : Trace (halving.Θ true) Empty} (ht : PreExec₀ (prog ((computed true known).insert (endsIn []))) (.empty (halving.Θ true)) t) :
    (∀ c, ¬ t.Demand (prog ((computed true known).insert (endsIn []))) (.empty (halving.Θ true)) c .reject) ∧
      ∀ h σ c q r, t.Cut h (.running σ) → σ.Q c = some q → request (prog ((computed true known).insert (endsIn []))) q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st :=
  let hv := precise_half known
  verdict_raw (fun _ => ordinary_of (by simp [halving])) hv.judged hv.designated hv.formed (tidy_of hv.tidy) hv.peak (hv.contracted halving_sane) ht

/-- The program of each source is accepted, and runs to its normal end; before its exit the result is 2. -/
theorem half_completes : ∀ known, (∃ σ, Reached ((computed true known).insert (endsIn [])) σ ∧ (σ.Q 0).map (·.phase) = some .completed) ∧ ∃ σ, Reached ((computed true known).insert (endsIn [])) σ ∧ σ.st.V 3 = some 2 := by
  intro known; cases known
  · exact ⟨reaches halving_sane (precise_half false) 27 (by decide +kernel), reaches halving_sane (precise_half false) 24 (by decide +kernel)⟩
  · exact ⟨reaches halving_sane (precise_half true) 24 (by decide +kernel), reaches halving_sane (precise_half true) 21 (by decide +kernel)⟩

set_option maxRecDepth 50000 in
/-- **Under the inherited flavor the calculation leaves the duty of `h`** (TS-056: "materialization followed by a nonconsuming copy retains the possible duty at the first end of h"): on each path the first unmet obligation is the clause `duty` at the closing
of the unit (the position 4), whose O13 is the first end of `h`; the other one is that of the copy, at the exit of the plan. The list has the order of the calculation, and not that of the path. The constant leaves none. -/
theorem coarse_half : unmet false false = some (.ok [(.done, .duty), (.close none ⟨4, [], [], true⟩ [], .duty)]) ∧ unmet false true = some (.ok []) := by decide +kernel

end Ern.Corpus.TypeSystem
