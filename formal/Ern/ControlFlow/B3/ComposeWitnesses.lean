import Ern.ControlFlow.B3.Compose
import Ern.ControlFlow.B3.JudgeWitnesses

/-!
# B3 — instance families for the composition statement

Concrete executions for section B3.10.4 of the B3 design text: plans accepted by the judgment,
with branches, loops and a transfer, whose rendered paths run to their end through the corpus
executor; refused twins whose paths are rejected (module `JudgeWitnesses`); and the contrast
between the idempotence of an effect and the legality of its repetition. These are executions of
instances, not proofs of `ComposeB3`. The design text is not normative; the frozen specifications
prevail.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3.ComposeW

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
  Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex Ern.ControlFlow.B3.Graphs Ern.ControlFlow.B3.JudgeW

/-- **Judged plans with branches and loops run on every enumerated path** (B3.6.6, B3.10.4): the
branch plan on both arms; the loop plan with zero, one and three iterations; the reinitialized
source; the release on both arms; the initialization on both arms (S1 §57, §58). -/
theorem judged_paths_run :
    judge branch (al branch) = true ∧
    (pathOf branch (al branch) [0]).map ok = .ok true ∧
    (pathOf branch (al branch) [1]).map ok = .ok true ∧
    judge loop (al loop) = true ∧
    (pathOf loop (al loop) [1]).map ok = .ok true ∧
    (pathOf loop (al loop) [0, 1]).map ok = .ok true ∧
    (pathOf loop (al loop) [0, 0, 0, 1]).map ok = .ok true ∧
    judge reinit none0 = true ∧ (pathOf reinit none0 []).map ok = .ok true ∧
    judge relBoth none0 = true ∧
    (pathOf relBoth none0 [0]).map ok = .ok true ∧ (pathOf relBoth none0 [1]).map ok = .ok true ∧
    judge initBoth none0 = true ∧
    (pathOf initBoth none0 [0]).map ok = .ok true ∧ (pathOf initBoth none0 [1]).map ok = .ok true := by
  decide +kernel

/-- **A repetition is judged by its precondition, not by its effect** (S1 §62.1): releasing a
derived authority once is accepted, releasing it twice is rejected. -/
theorem release_twice_rejected :
    ok (k3 ++ [.derive 2 [5] .observe, .release 3]) = true ∧
    ok (k3 ++ [.derive 2 [5] .observe, .release 3, .release 3]) = false := by
  decide +kernel

/-- **The `C2` plan with a `Modify` alias of the holder** (B3.10.3, B3.2.2): designation gives the
corrected suffix of the annex, the kernel runs it through, and the judgment refuses it: the
`derive` from the stored pointer 3 is justified by the kernel through the alias 4, not through the
recorded root route of 3, whose provider has no effective mode over the holder while the alias is
active (S1 §43). -/
theorem c2_modify_designated_refused :
    designated (c2 .modify) =
      .ok (c2K .modify ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3,
        .free 2 7]) ∧
    ok (c2K .modify ++ [.derive 4 [4] .observe, .release 6, .release 4, .release 3,
        .free 2 7]) = true ∧
    judgeL (c2 .modify) = false := by
  decide +kernel

/-! ## Refutation of the composition statement for this judgment -/

/-- The relation of the corpus operation of a kernel operation is its kernel step relation, the
registry unchanged (S1 §58). -/
theorem opRel_toOp (L : LState) (o : KernelOp) (r : Outcome3 LState) :
    OpRel kB L (toOp o) r = KRel (o.Step kB L.kern) L.arenas r := by
  cases o <;> rfl

/-- An `ok` run of the corpus executor is a run through `ok` outcomes of the kernel step
relations (S1 §57, §58). -/
theorem krun_of_lrun : ∀ (os : List KernelOp) (L L' : LState),
    lrun kB L (os.map toOp) = some L' → KRun kB L.kern os L'.kern
  | [], L, L', h => by cases h; exact .nil _
  | o :: os, L, L', h => by
    rw [List.map_cons] at h
    unfold lrun at h
    cases hs : lstep kB L (toOp o) with
    | ok L₁ =>
      rw [hs] at h
      have hr := lstep_sound (k := kB) L (toOp o)
      rw [hs, opRel_toOp] at hr
      exact .cons hr.1 (krun_of_lrun os L₁ L' h)
    | reject => rw [hs] at h; cases h
    | fail => rw [hs] at h; cases h

/-- A computed `reject` is a `reject` outcome of the kernel step relation (S1 §58). -/
theorem reject_of_lstep (L : LState) (o : KernelOp) (h : lstep kB L (toOp o) = .reject) :
    o.Step kB L.kern .reject := by
  have hr := lstep_sound (k := kB) L (toOp o)
  rw [h, opRel_toOp] at hr
  exact hr

/-- A plan with a zero-footprint `Modify` alias of the unit root, then `free` of the unit. -/
def zG : Graph := Graph.ofLine (b2 ++ [.derive 3 2 [] .modify, .free 2 7])

/-- Its designated plan under the contract without individual end. -/
def zH : Graph := match designate zG none0 with
  | .ok H => H
  | .error _ => []

/-- The rendered path of `zH`. -/
def zR : List KernelOp := renderPath zH.canon (4 * zH.length) []

/-- The computed outcome of the fifth operation of `zR` after the first four is `reject`. -/
def zRejects : Bool :=
  match lrun kB (LState.init []) ((zR.take 4).map toOp) with
  | some L => match lstep kB L (toOp (zR.getD 4 .exit)) with
    | .reject => true
    | _ => false
  | none => false

/-- **`ComposeB3` is refuted for the judgment of module `Judge`** (B3.6.6, B3.10.4; S1 §70): the
plan `zG` designates under the contract without individual end, is accepted by the judgment with a
computed annotation that is a solution, and its rendered path reaches, through `ok` kernel steps,
a state where `free` of the unit is rejected because its zero-footprint `Modify` descendant is
still active. The judgment does not represent that clause of §70 (see `needOp`). -/
theorem compose_refuted : ¬ ComposeB3 kB := by
  intro h
  have hd : designate zG none0 = .ok zH := by decide +kernel
  have hj : judge zG none0 = true := by decide +kernel
  have hf : fixOK zG none0 = true := by decide +kernel
  have hlen : 4 < zR.length := by decide +kernel
  have hsplit : zR = zR.take 4 ++ zR.getD 4 .exit :: zR.drop 5 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      ← List.drop_eq_getElem_cons hlen, List.take_append_drop]
  have hz : zRejects = true := by decide +kernel
  unfold zRejects at hz
  cases e : lrun kB (LState.init []) ((zR.take 4).map toOp) with
  | none => rw [e] at hz; cases hz
  | some L =>
    rw [e] at hz
    dsimp only at hz
    have hrej : lstep kB L (toOp (zR.getD 4 .exit)) = .reject := by
      cases hl : lstep kB L (toOp (zR.getD 4 .exit)) with
      | reject => rfl
      | ok _ => rw [hl] at hz; cases hz
      | fail => rw [hl] at hz; cases hz
    exact h zG none0 zH hd hj hf (4 * zH.length) [] _ _ _ hsplit L.kern
      (krun_of_lrun _ _ _ e) (reject_of_lstep L _ hrej)

end Ern.ControlFlow.B3.ComposeW
