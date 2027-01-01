import Ern.Corpus.ControlFlowSilent
import Ern.ControlFlow.Substitution

/-!
# Control flow corpus: an adapter that does not conform, and a declared eligibility (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.12.1–3 and B6.13.1–3 (CF-T20), on both machines.

* `relayed_runs`: an adapter with a silent interface forwards its operand to a function whose effect is declared; the kernel accepts the whole execution;
* `relayed_silent`: whatever the contract of this function is, no table that keeps the interface of the adapter silent accepts the program: the effect of a nested call is one of the adapter. The conforming adapter is `adapted` in `ControlFlowTables`;
* `body_ignored`: two functions, one of which uses its operand in a way that its type does not permit elsewhere; the decision reads the declaration and the signature, and is the same for both;
* `claim_checked`, `claim_refused`: a property that is declared is checked by the rule of the types; one that is not declared is not exported.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Silences

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The adapter (B6.13.1–2) -/

/-- `adapt(mut e)`: calls `mark` with a reborrow of `e`. -/
def adapt : FuncK where
  name := 58
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := ({ fn := 57, site := 1, args := [{ param := 0, opd := .var 10, held := 32, taken := 33 }] } : SiteK).plan (through .skip).sig

/-- As in `capturing`, with a call of the adapter. -/
def relayed : Program Θk Empty := scene [leaf, leaf] [adapt, through .skip] (steps [once (.write (.var 3) (datum 1)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 4)),
  ({ fn := 58, args := [{ param := 0, opd := .var 4, held := 52, taken := 53 }] } : SiteK).plan adapt.sig])

theorem relayed_runs (m : Mach) : Walked (relayed) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1, .write 8 5 [0],
      .derive 7 4 .observe, .release 9, .derive 7 4 .modify, .enter [10] 1, .write 11 6 [0], .read 10 4, .write 5 3 [9], .exit, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 72 [] ?_
  decide +kernel

/-- **The adapter answers for the effect of its target** (B6.13.2–3). -/
theorem relayed_silent (m : Mach) {D : Dom Θk Empty} (hK : ∀ K, D.pacts 58 = some K → Silent K) : ¬ SafeAccepted D (Ext.empty Θk) m relayed := prefix_refused (f := 58) (g := 2) (n := 68) (xs := [7]) (by decide +kernel) m hK

/-! ## The eligibility (B6.12.2; OB-C07) -/

/-- A rule of the types for the witnesses: a single leaf is transferable and shareable, a pair is neither. The rule itself is that of Specification 4. -/
def lenient (s : UnitShape) : Bool × Bool := (decide (s = leaf), decide (s = leaf))

/-- The declared property is given by the rule on the declared shape. -/
theorem claim_checked : ({ transferable := [true] } : Eligibility).Checked lenient { params := [⟨.move, leaf⟩] } := by
  intro i s hs
  match i with
  | 0 => cases hs; exact ⟨fun _ => by decide, fun h => by cases h⟩
  | i + 1 => cases hs

/-- **A claim that the types do not give is refused** (CF-T20), even if the body never transfers the operand: the check does not read the body. -/
theorem claim_refused : ¬ ({ transferable := [true] } : Eligibility).Checked lenient { params := [⟨.move, pair⟩] } := fun h => by
  have := (h 0 pair rfl).1 rfl
  exact absurd this (by decide)

/-- `idle` and `busy` have one signature; the second one reads its operand. -/
def idle : FuncK where
  name := 59
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := .skip

def busy : FuncK := { idle with body := once (.readV (.var 10)) (some 30) }

/-- **What only the bodies show is exported by none** (B6.12.2): the decision for a declaration `x` is the same for both functions, and it is the one of the signature. -/
theorem body_ignored (x : Eligibility) : (scene [] [idle] .skip).EligibleAt lenient 59 x ↔ (scene [] [busy] .skip).EligibleAt lenient 59 x := by
  have h₁ : (scene [] [idle] .skip).resolve 59 = some idle := by rfl
  have h₂ : (scene [] [busy] .skip).resolve 59 = some busy := by rfl
  unfold Program.EligibleAt
  rw [h₁, h₂]
  exact ⟨fun h F hF => by cases hF; exact h idle rfl, fun h F hF => by cases hF; exact h busy rfl⟩

end Ern.Corpus.ControlFlow.Silences
