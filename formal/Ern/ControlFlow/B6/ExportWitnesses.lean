import Ern.ControlFlow.B6.ComposeWitnesses
import Ern.ControlFlow.B6.IfaceWitnesses
import Ern.ControlFlow.B6.Export

/-!
# B6 — witnesses of the information for block B7 and of the compatibility tests (B6.15)

The eight informations of B6.15.2 computed on an elaborated plan and on the state of its prefix;
required against exercisable rights; the sequential contrasts of B6.15.1; the rows of B6.15.3 as
compatibility tests, without any semantics of suspension.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe PStep Ctx)
open Ern.ControlFlow.B5.W (uu)

/-- The information of the environment `env` at the prefix `pre`, for the elaborated plan `p`. -/
def infoAt (L : LState) (pre : List Op) (env : List Nat) (duties : List (Nat × Nat)) (inv : Bool)
    (p : Option (List (PStep Nat) × Ctx)) : Option Info := do
  let c ← cx L pre
  let q ← p
  let L' ← lrun kB L pre
  pure (info L'.kern env duties inv c q.1)

/-- An invocation of `envMut` under modification writing through its capture. -/
def invM : Option (List (PStep Nat) × Ctx) := call0 L0 envMut .modify envD [wr (.abs 3) [.abs 0]]

/-- The prefix where the leaf of the environment is observed. -/
def envMutO : List Op := envMut ++ [.derive 1 [2] .observe]

/-- **The eight informations of B6.15.2, computed** (B6.15.2): the capture `3` held by the leaf
`2`, its footprint, its own mode, its exercisability, the owners of the places of the environment,
the anchor `3` of the leaf, the duties given, the write through the capture as prefix effect, no
retention. Required and exercisable rights differ: with the leaf of the environment observed, the
plan still requires the write through the capture `3`, which is no longer exercisable, and the
invocation stops. -/
theorem information_for_b7 :
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.captures) = some [3] ∧
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.holders) = some [(3, .place 2)] ∧
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.owners) =
      some [(1, .frame 1), (2, .frame 1)] ∧
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.anchors) = some [(1, []), (2, [3])] ∧
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.duties) = some [(1, 2)] ∧
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.prefixEff) = some [(.capture 3, .write)] ∧
    (infoAt L0 envMut [1, 2] [(1, 2)] true invM).map (·.transmit) = some [] ∧
    (infoAt L0 envMut [1, 2] [] true invM).map (·.footprints) = some [(3, [0])] ∧
    (infoAt L0 envMut [1, 2] [] true invM).map (·.held) = some [(3, .modify)] ∧
    (infoAt L0 envMut [1, 2] [] true invM).map (·.exercisable) = some [3] ∧
    ((cx L0 envMut).bind fun c => invM.map fun q => required true c q.1) = some [(3, .write)] ∧
    obs envMutO = .accepted 7 ∧
    (infoAt L0 envMutO [1, 2] [] true invM).map (·.captures) = some [3] ∧
    (infoAt L0 envMutO [1, 2] [] true invM).map (·.exercisable) = some [] ∧
    vd L0 envMutO (call0 L0 envMutO .modify envD [wr (.abs 3) [.abs 0]]) = some (.stopped 9 .reject) := by
  and_intros <;> decide +kernel

/-- A source `0` of leaves `1`, `2` split by `O2` into the authorities `3` and `4`; two
environments `3` (leaf `4`) and `5` (leaf `6`). -/
def preDJ : List Op :=
  [.enter [] [lf, pt 0, pt 0, lf, pt 3, lf, pt 5], .write 0 [1, 2], .split 0 [[1], [2]]]

/-- The closure that captures the part `1` in modification. -/
def dj : List Op := lit preDJ (elabLit6 0 0 0 [.mut (.abs 3) [] [.abs 1] (.abs 4) (.abs 1)])

/-- The second closure, over the disjoint part `2`. -/
def dj2 : List Op := lit dj (elabLit6 1 0 0 [.mut (.abs 4) [] [.abs 2] (.abs 6) (.abs 2)])

/-- The first closure writes its part. -/
def invA : Option (List (PStep Nat) × Ctx) :=
  call0 L0 dj2 .modify ⟨.abs 3, [.abs 4], .abs 1, []⟩ [wr (.abs 6) [.abs 1]]

/-- **The sequential contrasts of B6.15.1** (B6.15.1; S1 O2, §48 `DDSound`). Two closures over
disjoint parts obtained by `O2` are built and invoked one after the other; a second closure over
the overlapping part stops at its first reservation, from the split part as from the split root.
A closure does not reach the part of the other. A closure invoked twice by its context stays
confined: no transmission is needed. The test contract satisfies `DDSound`. -/
theorem disjoint_and_overlapping_closures :
    DDSound kB ∧
    obs preDJ = .accepted 3 ∧ obs dj = .accepted 7 ∧ obs dj2 = .accepted 11 ∧
    obs (dj ++ [.derive 3 [1] .observe]) = .stopped 7 .reject ∧
    obs (dj ++ [.derive 0 [1] .observe]) = .stopped 7 .reject ∧
    vd L0 dj2 invA = some (.accepted 17) ∧
    vd L0 (cat dj2 invA) (call0 L0 (cat dj2 invA) .modify ⟨.abs 5, [.abs 6], .abs 2, []⟩
      [wr (.abs 8) [.abs 2]]) = some (.accepted 23) ∧
    vd L0 dj2 (call0 L0 dj2 .modify ⟨.abs 3, [.abs 4], .abs 1, []⟩ [wr (.abs 6) [.abs 2]]) =
      some (.stopped 15 .reject) ∧
    vd L0 (cat envMut invM) (call0 L0 (cat envMut invM) .modify envD [wr (.abs 3) [.abs 0]]) =
      some (.accepted 18) := by
  refine ⟨KD.ddSound KB, ?_⟩
  and_intros <;> decide +kernel

/-- The test contract of the witnesses, where no pinning obligation is externally done: a
cancellation has not made any obligation done. -/
def KX : KD := { KB with done := [] }

/-- Its kernel contract. -/
abbrev kX : K := KX.toK

/-- **The rows of B6.15.3 as compatibility tests** (B6.15.3; S1 §63.5, §74, §75), without any
semantics of suspension. CF-T28: a reservation kept during a wait (an active observation) refuses
an incompatible write; its twin keeps the restriction and reads. CF-T29: the loss of a pinned
storage (`free` of a pinned unit) is refused; its twin keeps it, then `O16` under `ExternalDone`,
then ends it; a cancellation is no `ExternalDone`: without it the `O16` is refused. CF-T30: an
eligible environment (by its interface) whose transfer is illegal (a pinned leaf); the protocol of
the twin does not exist. Eligibility, available rights and legality are three facts. -/
theorem suspended_computation_compatibility :
    obs [.enter [] [lf], .write 0 [0], .derive 0 [0] .observe, .write 0 [0]] = .stopped 3 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .derive 0 [0] .observe, .read 0 [0], .read 1 [0]] =
      .accepted 5 ∧
    obs (uu ++ [.pin 3, .free 3 7]) = .stopped 4 .reject ∧
    obs (uu ++ [.pin 3, .unpin 0, .free 3 7]) = .accepted 6 ∧
    observe kX (LState.init []) (uu ++ [.pin 3]) = .accepted 4 ∧
    observe kX (LState.init []) (uu ++ [.pin 3, .unpin 0]) = .stopped 4 .reject ∧
    eligAt ifT ⟨true, false⟩ = true ∧
    obs [.enter [] [lf, pt 0, lf, pt 2], .write 0 [1], .pin 1, .transfer 0 2] = .stopped 3 .reject := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
