import Ern.MemoryModel.Stability
import Ern.Corpus.Runner

/-!
# Stability under observation: witnesses (test module)

Witnesses of the theorems of `Ern.MemoryModel.Stability` (§21 of
`specs/ERN_Memory_Model_Specification_v0.1.md`), on runs translated into the memory machine with
the test parameters of `Ern.MemoryModel.Refinement.Runs` (§82). This is a test module: no model
module imports it.

The run `pre` (§72, §67, §60): frame 1 with structure 0, whose parts 1 and 2 are leaves of one
allocation (§82.1); both leaves written through the root authority 0; authority 1 derived from 0,
`Observe` on leaf 1. Authority 1 is the observation of the witnesses, leaf 1 the observed leaf.

* V1 (instance of `observation_bytes_stable`): a write of leaf 2, of the same allocation, through
  0: `ok`, and the bytes of leaf 1 are unchanged; those of leaf 2 change.
* V2: a write of leaf 1 through 0: `reject`; twin, after `release` of the observation: `ok`.
* V3: under a contract where leaf 1 is `K.SharedMutable`, a `writeShared` of leaf 1 through 0:
  `ok`, every other hypothesis of `observation_bytes_stable` holds, and a byte of leaf 1 changes.
  The hypothesis that the leaf is ordinary cannot be dropped from `observation_bytes_stable`.
-/

namespace Ern.Corpus.Stability

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Refinement
  Ern.MemoryModel.Refinement.Runs Ern.MemoryModel.Stability

/-! ## Contracts, run and parameters (§48, §82) -/

/-- The test contract with no `SharedMutable` leaf (§48): every leaf is ordinary (§21). -/
abbrev Kord : K := KD.toK {}

/-- The test contract where leaf 1 is `SharedMutable` (§48, §68.1). -/
abbrev Ksh : K := KD.toK { shared := [1] }

/-- The run before the step under test (§72, §67, §60): frame 1 with structure 0 (leaf parts 1
and 2) and its root authority 0; leaves 1 and 2 written through 0; authority 1, `Observe` on
leaf 1, derived from 0. -/
def pre : List KOp :=
  [.enter [] [(none, 0), (some 0, 0), (some 0, 0)], .write 0 [1, 2] wv, .derive 0 [1] .observe]

/-- Written representation of the step under test: byte `i` of leaf `l` is `10 l + i + 100`, no
provenance (§10 ¶4); it differs from `wv` on every byte of leaves 1 and 2. -/
def w2 : Nat → Nat → UInt8 × Option Nat := fun l i => ((10 * l + i + 100).toUInt8, none)

/-- Parameters of the runs, fixed once from their final places (§82). -/
def πV : Params Unit := piOf (kernelRun (S3.init []) pre).P []

/-- Kernel and memory states reached by `pre` under the contract `d` (§82). -/
def stOf (d : KD) : S3 × Machine.State :=
  (srun d.toK (· = ·) obR obW πV (sinit [] πV) pre).getD (sinit [] πV)

/-- A successful translated run of `pre` from `S3.init []` under a test contract gives `Repr` and
reachability of its final states (§82 preamble, §57; `simulation`). -/
theorem sim_pre {d : KD} (h : (srun d.toK (· = ·) obR obW πV (sinit [] πV) pre).isSome = true) :
    Repr πV.L πV.rtok (stOf d).1 (stOf d).2 ∧ Reachable d.toK [] (stOf d).1 :=
  have h' := simulation (KD.ddSound d) (piOf_ok _ [])
    (srun_sound pre (sinit [] πV) _ (.init (by decide) (by decide) (by decide))
      (some_getD (sinit [] πV) h))
  ⟨h'.2.1, h'.2.2⟩

/-- Under `Kord`, every step of `pre` passes its checks (§60–§75, §82). -/
theorem pre_ord : (srun Kord (· = ·) obR obW πV (sinit [] πV) pre).isSome = true := by decide

/-- Under `Ksh`, every step of `pre` passes its checks (§60–§75, §82). -/
theorem pre_sh : (srun Ksh (· = ·) obR obW πV (sinit [] πV) pre).isSome = true := by decide

/-! ## V1: write of another leaf of the same allocation (§21, `observation_bytes_stable`) -/

/-- The step under test of V1 (§67): a write of leaf 2 through the root authority 0. -/
abbrev op1 : KOp := .write 0 [2] w2

/-- **V1** (§21; §43, §67, §82.1, §82.2; instance of `observation_bytes_stable`). In the state
reached by `pre` under `Kord`, authority 1 is an observation covering leaf 1, which is ordinary;
leaves 1 and 2 lie in one allocation. The write of leaf 2 through 0 is `ok`, 1 is still an
observation after it, and the allocation of leaf 1 stays live with every byte of its range
unchanged (S3). The write does change the first byte of leaf 2. -/
theorem V1 :
    OpStep Kord op1 (stOf {}).1 (write3Eff (stOf {}).1 [2]) ∧
      Observation (stOf {}).1 1 ∧ Observation (write3Eff (stOf {}).1 [2]) 1 ∧
      1 ∈ (stOf {}).1.afp 1 ∧ ¬ Kord.SharedMutable 1 ∧ (πV.L 2).alloc = (πV.L 1).alloc ∧
      (LiveAlloc (run (stOf {}).2 (opsOf πV op1 (stOf {}).1 (stOf {}).2)) (πV.L 1).alloc ∧
        ∀ n, n < (πV.L 1).len →
          ((run (stOf {}).2 (opsOf πV op1 (stOf {}).1 (stOf {}).2)).allocs
              (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n)) =
            ((stOf {}).2.allocs (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n))) ∧
      ((run (stOf {}).2 (opsOf πV op1 (stOf {}).1 (stOf {}).2)).allocs
          (πV.L 2).alloc).map (·.bytes (πV.L 2).off) ≠
        ((stOf {}).2.allocs (πV.L 2).alloc).map (·.bytes (πV.L 2).off) := by
  obtain ⟨hR, hr⟩ := sim_pre pre_ord
  have hk := reachable_kinv (KD.ddSound _) (by decide) hr
  have h : OpStep Kord op1 (stOf {}).1 (write3Eff (stOf {}).1 [2]) :=
    Guarded.ok_iff.2 ⟨by decide, rfl⟩
  have ho : Observation (stOf {}).1 1 := by decide
  have ho' : Observation (write3Eff (stOf {}).1 [2]) 1 := by decide
  have hl : 1 ∈ (stOf {}).1.afp 1 := by decide
  have hord : ¬ Kord.SharedMutable 1 := by decide
  exact ⟨h, ho, ho', hl, hord, by decide, observation_bytes_stable hR hk h ho ho' hl hord,
    by decide⟩

/-! ## V2: write of the observed leaf by another authority (§21, §43, §67, §62) -/

/-- The state of V2 after the `release` of the observation 1 (§62). -/
abbrev rel1 : S3 := releaseEff (stOf {}).1 1

/-- **V2** (§21; §43 case 4, §50, §67.1, §62). In the state reached by `pre` under `Kord`
(reachable), the write of the observed leaf 1 through the root authority 0 is `reject`: the
active `Observe` descendant 1 covers leaf 1, so the effective mode of 0 there is `Observe`.
Twin: after `release` of the observation 1 (`ok`), the same write is `ok`. -/
theorem V2 :
    Reachable Kord [] (stOf {}).1 ∧ Write3Step 0 [1] (stOf {}).1 .reject ∧
      ReleaseStep 1 (stOf {}).1 (.ok rel1) ∧ Write3Step 0 [1] rel1 (.ok (write3Eff rel1 [1])) :=
  ⟨(sim_pre pre_ord).2, .reject (by decide), Guarded.ok_iff.2 ⟨by decide, rfl⟩,
    Guarded.ok_iff.2 ⟨by decide, rfl⟩⟩

/-! ## V3: `writeShared` of an observed `SharedMutable` leaf (§21, §68) -/

/-- The step under test of V3 (§68): a shared write of leaf 1 through the root authority 0. -/
abbrev op3 : KOp := .writeShared 0 [1] w2

/-- **V3** (§21; §68.1, §68.2, §82.2). In the state reached by `pre` under `Ksh`, where leaf 1
is `SharedMutable`, every hypothesis of `observation_bytes_stable` holds but the ordinariness of
the leaf: `Repr`, `KInv`, an `ok` step (`writeShared` of leaf 1 through 0), authority 1 an
observation before and after, leaf 1 in its footprint. The first byte of the range of leaf 1
changes: the hypothesis that the leaf is ordinary is necessary. -/
theorem V3 :
    Repr πV.L πV.rtok (stOf { shared := [1] }).1 (stOf { shared := [1] }).2 ∧
      KInv (stOf { shared := [1] }).1 ∧
      OpStep Ksh op3 (stOf { shared := [1] }).1 (write3Eff (stOf { shared := [1] }).1 [1]) ∧
      Observation (stOf { shared := [1] }).1 1 ∧
      Observation (write3Eff (stOf { shared := [1] }).1 [1]) 1 ∧
      1 ∈ (stOf { shared := [1] }).1.afp 1 ∧ Ksh.SharedMutable 1 ∧
      ∃ n, n < (πV.L 1).len ∧
        ((run (stOf { shared := [1] }).2
            (opsOf πV op3 (stOf { shared := [1] }).1 (stOf { shared := [1] }).2)).allocs
              (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n)) ≠
          ((stOf { shared := [1] }).2.allocs (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n)) :=
  have hs := sim_pre pre_sh
  ⟨hs.1, reachable_kinv (KD.ddSound _) (by decide) hs.2, Guarded.ok_iff.2 ⟨by decide, rfl⟩,
    by decide, by decide, by decide, by decide, 0, by decide, by decide⟩

end Ern.Corpus.Stability
