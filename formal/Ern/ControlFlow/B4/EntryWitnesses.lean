import Ern.ControlFlow.B4.RefWitnesses

/-!
# B4 — the two Q7 configurations and the readings of state around the exit

Witnesses of block B4 of the control flow design text, sections B4.5 (Q7, CF-T47) and B4.7 (lineage
after the exit). Every statement reads the state of the frozen kernel runner (S1 §47, §58) on the
runs of `Ern.ControlFlow.B4.W`; none is a statement about an elaborated plan.

* `q7o`: the candidate state of O6 (`enterEff`, S1 §72 `ok` effect), which is never reached, is
  distinguished from the state actually reached (the state before the rejected entry). The entry
  yielding `t` is rejected by O6.3 alone, through `q'` made exercisable by `t`; without `t` every
  conjunct of O6 holds.
* `q7c`: `q` covers both leaves of the holder of `o`, `q'` suspends `q` on leaf 2 and covers it
  alone; no authority exercisable by the callee has the effective mode required on both leaves, so
  `o` is exercisable in no mode at entry; after the release of `q'`, `o` is exercisable in both
  modes, with effective `Modify` on leaf 7 and none on leaf 6. O6.3 for each `Modify` parameter
  and O6.4 on the complete resulting state are checked conjunct by conjunct.
* Readings: origin, holder and activity of the surviving authorities and the anchors `D` of their
  holding places, before and after O7 (S1 §73).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
  Ern.ControlFlow.B4

/-! ## `q7o` (CF-T47, B4.5) -/

/-- The state reached by `q7o`, before the entry. -/
abbrev q7oS : S3 := st q7o

/-- **The candidate state of O6 is not the state reached** (S1 §58, §72): the entry yielding `p`,
`q`, `t` is rejected by the executor, the run stops after `q7o`, and the candidate `enterEff` has
one frame more than the state actually reached. -/
theorem q7o_candidate_not_reached :
    verdictOf (lstep kB (final kB [] q7o) (.enter [4, 5, 7] [])) = .reject ∧
    (enterEff q7oS [4, 5, 7] []).F.length = 3 ∧ q7oS.F.length = 2 := by
  decide +kernel

/-- **The rejection with `t` is O6.3 alone** (S1 §72.3): in the candidate state, `t` (7), held by
the new frame, makes `q'` (6) exercisable in `Modify` with effective `Modify` on leaf 3, the holder
of `o`, so `o` is exercisable in both modes and the origin of the `Modify` parameter `p` (4) is not
hidden; the other conjuncts of O6 hold, and the origins of `q` and `t` are hidden. -/
theorem q7o_rejected_by_origin_protection :
    q7oS.F ≠ [] ∧
    (∀ a ∈ [4, 5, 7], OptP (q7oS.A[a]?) (fun y => y.active = true ∧ y.holder = .frame q7oS.top ∧
      y.origin ≠ none) False) ∧
    ShapeOK q7oS.P.length (LocalShape.toShape []) ∧
    AnchorOrderHeld (enterEff q7oS [4, 5, 7] []) ∧
    (enterEff q7oS [4, 5, 7] []).ExercisableAt 7 .modify ∧
    (enterEff q7oS [4, 5, 7] []).ExercisableAt 6 .modify ∧
    effective (enterEff q7oS [4, 5, 7] []) 6 3 = some .modify ∧
    (enterEff q7oS [4, 5, 7] []).ExercisableAt 3 .observe ∧
    (enterEff q7oS [4, 5, 7] []).ExercisableAt 3 .modify ∧
    ¬ ParamOriginHidden (enterEff q7oS [4, 5, 7] []) 4 ∧
    ParamOriginHidden (enterEff q7oS [4, 5, 7] []) 5 ∧
    ParamOriginHidden (enterEff q7oS [4, 5, 7] []) 7 ∧
    ¬ EnterPre q7oS [4, 5, 7] [] := by
  decide +kernel

/-- **Without `t` the entry is accepted** (S1 §72): `t` stays with the caller frame, which is no
longer current, so `q'` is exercisable in no mode, `q` has no effective mode on leaf 3, and `o` is
exercisable in no mode; every conjunct of O6 holds. -/
theorem q7o_accepted_without_t :
    ¬ (enterEff q7oS [4, 5] []).ExercisableAt 6 .observe ∧
    effective (enterEff q7oS [4, 5] []) 5 3 = none ∧
    ¬ (enterEff q7oS [4, 5] []).ExercisableAt 3 .observe ∧
    ¬ (enterEff q7oS [4, 5] []).ExercisableAt 3 .modify ∧
    ParamOriginHidden (enterEff q7oS [4, 5] []) 4 ∧ ParamOriginHidden (enterEff q7oS [4, 5] []) 5 ∧
    EnterPre q7oS [4, 5] [] := by
  decide +kernel

/-! ## `q7c` (CF-T47, B4.5) -/

/-- The caller state of `q7c`, before the entry. -/
abbrev q7cPre : S3 := st (q7c.take 8)

/-- The state after the accepted entry of `q7c`. -/
abbrev q7cS : S3 := st q7c

/-- The state after the release of `q'` by the callee. -/
abbrev q7cR : S3 := st (q7c ++ [.release 6])

/-- **The entry of `q7c` is its O6 effect** (S1 §72): the state reached is the `ok` effect of the
entry from the caller state, whose preconditions hold. -/
theorem q7c_entry_effect : EnterPre q7cPre [4, 5, 7] [] ∧ q7cS.A = (enterEff q7cPre [4, 5, 7] []).A ∧
    q7cS.F = (enterEff q7cPre [4, 5, 7] []).F := by
  decide +kernel

/-- **No single exercisable authority covers the holder of `o` with the required mode at entry**
(S1 §43): `o` (3) is held by place 1, whose leaves are 2 and 3; `q` (5) covers both but `q'` (6)
suspends it on leaf 2 and covers leaf 2 only; for each mode, no authority is exercisable with an
effective mode permitting that mode on both leaves, and `o` is exercisable in no mode. -/
theorem q7c_no_single_provider :
    footprint q7cS.P 1 = [2, 3] ∧ q7cS.afp 5 = [2, 3] ∧ q7cS.afp 6 = [2] ∧
    effective q7cS 5 2 = none ∧ effective q7cS 5 3 = some .modify ∧
    effective q7cS 6 2 = some .modify ∧ effective q7cS 6 3 = none ∧
    (∀ m ∈ [Mode.observe, Mode.modify], ∀ b ∈ List.range q7cS.A.length,
      ¬ (q7cS.ExercisableAt b m ∧ ∀ l ∈ footprint q7cS.P 1, Allows (effective q7cS b l) m)) ∧
    ¬ q7cS.ExercisableAt 3 .observe ∧ ¬ q7cS.ExercisableAt 3 .modify := by
  decide +kernel

/-- **O6.3 for each `Modify` parameter and O6.4 on the complete resulting state** (S1 §72.3,
§72.4): the origins of `p` (4, origin 3), `q` (5, origin 1) and `t` (7, origin 2) are hidden, and
`AnchorOrderHeld` holds on the state after the entry. -/
theorem q7c_entry_checks :
    q7cS.org 4 = some 3 ∧ q7cS.org 5 = some 1 ∧ q7cS.org 7 = some 2 ∧
    ParamOriginHidden q7cS 4 ∧ ParamOriginHidden q7cS 5 ∧ ParamOriginHidden q7cS 7 ∧
    AnchorOrderHeld q7cS := by
  decide +kernel

/-- **After the release of `q'`, `o` is exercisable again, leaf by leaf** (S1 §43, §62): `q` has
effective `Modify` on both leaves of the holder of `o`, so `o` is exercisable in both modes; its
effective mode is `Modify` on leaf 7 and absent on leaf 6, covered by the live parameter `p`. -/
theorem q7c_after_release :
    effective q7cR 5 2 = some .modify ∧ effective q7cR 5 3 = some .modify ∧
    q7cR.ExercisableAt 3 .observe ∧ q7cR.ExercisableAt 3 .modify ∧
    effective q7cR 3 7 = some .modify ∧ effective q7cR 3 6 = none ∧
    effective q7cR 4 6 = some .modify := by
  decide +kernel

/-! ## Readings around the exit (B4.7, S1 §73) -/

/-- Origin, holder and activity of an authority in a state (S1 §42). -/
def rdA (s : S3) (a : Nat) : Option (Option Nat × Holder × Bool) :=
  (s.A[a]?).map fun y => (y.origin, y.holder, y.active)

/-- **The surviving authority of `anch` before and after O7** (S1 §73.4): `b` (7) has origin the
parameter 4 before the exit and the place-held `o` (3) after it, keeps its holder, place 2, and
stays the anchor of place 2; the parameter is released by the exit. -/
theorem anch_readings :
    rdA (st anchP) 7 = some (some 4, .place 2, true) ∧ rdA (st anch) 7 = some (some 3, .place 2, true) ∧
    (st anchP).D 1 = [3] ∧ (st anch).D 1 = [3] ∧ (st anchP).D 2 = [7] ∧ (st anch).D 2 = [7] ∧
    rdA (st anchP) 4 = some (some 3, .frame 2, true) ∧ rdA (st anch) 4 = some (some 3, .frame 2, false) ∧
    rdA (st anch) 3 = some (some 0, .place 1, true) := by
  decide +kernel

/-- **The surviving authority of `dep` before and after O7** (S1 §73.4): `b` (5) has origin the
parameter 2 before the exit and the root 0 after it, and stays the anchor of its holder, place
1. -/
theorem dep_readings :
    rdA (st (dep.take 8)) 5 = some (some 2, .place 1, true) ∧
    rdA (st dep) 5 = some (some 0, .place 1, true) ∧
    (st (dep.take 8)).D 1 = [5] ∧ (st dep).D 1 = [5] := by
  decide +kernel

/-- **The surviving authority of `held` before and after O7** (S1 §73.4): the authority 6 stored
in the receiver has origin the parameter 4 before the exit and the root 0 after it; the place-held
source 3 of the parameter 5 keeps its holder, place 2, and its anchor. -/
theorem held_readings :
    rdA (st (held.take 9)) 6 = some (some 4, .place 1, true) ∧
    rdA (st held) 6 = some (some 0, .place 1, true) ∧
    (st (held.take 9)).D 1 = [6] ∧ (st held).D 1 = [6] ∧
    (st (held.take 9)).D 2 = [3] ∧ (st held).D 2 = [3] ∧
    rdA (st (held.take 9)) 3 = some (some 1, .place 2, true) ∧
    rdA (st held) 3 = some (some 1, .place 2, true) := by
  decide +kernel

/-! ## The four observations (B4.10, S1 §58) -/

/-- An arena of one leaf issued twice without reset (S1 §46, §77). -/
def twoIssues : List Op := [.enter [] [lf, lf, lf, lf], .write 1 [1], .alloc 1 0 [lf, pt 4],
  .write 0 [0], .newArena 4 4, .issue 0 [5] 2, .issue 0 [5] 3]

/-- **A defined `fail`, distinguished from a `reject`** (S1 §58, §77): the second issue of the
same region, no longer available, is the first step that is not `ok` and its verdict is `fail`;
after the end of the first block and a reset, the same issue is accepted. -/
theorem observe_fail :
    obs twoIssues = .stopped 6 .fail ∧
    obs (twoIssues.take 6 ++ [.endUse 2, .reset 0, .issue 0 [5] 3]) = .accepted 9 := by
  decide +kernel

/-- **A limit of the runner, distinguished from a kernel verdict** (B4.10): an item with no kernel
rendering stops the observation after the accepted prefix, whatever follows. -/
theorem observe_limit :
    observeR kB (fun (o : Option Op) => o) (LState.init []) [some (.enter [] [lf]), none, some .exit] =
      .limit 1 := by
  decide +kernel

end Ern.ControlFlow.B4.W
