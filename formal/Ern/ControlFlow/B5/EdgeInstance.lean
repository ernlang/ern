import Ern.ControlFlow.B5.Withdrawal
import Ern.ControlFlow.B5.DesigWitnesses

/-!
# B5 — the composed statement applied to a run of the executor (B5.5.1–B5.5.4)

* `lstep_kop`: an `ok` step of the executor on a rendered plan operation is the kernel step of
  `kop` (S1 §58, `lstep_sound`).
* `identsB`, `arun_of`: an executor run of an annotated plan in which every acquisition names the
  next authority is an `ARun`.
* `reach_pre`: the state after the caller's prefix `pre` is reachable, so it satisfies `KInv`,
  `HeldAnchored` and `AnchorsExist`.
* `root_edge_due_release`: on the raw edge designated through the root, annotated with its roles,
  `disciplined_due_release` applies to the prefix before the withdrawal: the outer reservation `4`
  is the only one due, it is `Due` for the caller's frame, and its withdrawal is a run of accepted
  releases.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs KOp PStep)

/-- **An `ok` executor step on a rendered plan operation is its kernel step** (S1 §58, §60–§75). -/
theorem lstep_kop {L L' : LState} {o : KOp Nat}
    (h : lstep kB L (Ern.ControlFlow.B4.PW.toOp o) = .ok L') : (kop o).Step kB L.kern (.ok L'.kern) := by
  have hs := lstep_sound (k := kB) L (Ern.ControlFlow.B4.PW.toOp o)
  rw [h] at hs
  cases o with
  | derive a r m => cases m <;> exact hs.1
  | _ => exact hs.1

/-- The executor run of an annotated plan succeeds and every acquisition names the next
authority of the kernel state (S1 §42). -/
def identsB (L : LState) : List AStep → Bool
  | [] => true
  | x :: l => match lstep kB L (Ern.ControlFlow.B4.PW.toOp x.st.op) with
    | .ok L' => (match x.role with
        | .acquire r => r.ident == L.kern.A.length
        | _ => true) && identsB L' l
    | _ => false

/-- **The bridge**: such a run is an `ARun` of the kernel. -/
theorem arun_of : ∀ (L : LState) (p : List AStep), identsB L p = true →
    ∃ L' : LState, ARun kB L.kern p L'.kern
  | L, [], _ => ⟨L, .nil _⟩
  | L, x :: l, h => by
    unfold identsB at h
    split at h
    · rename_i L' hL
      simp only [Bool.and_eq_true] at h
      obtain ⟨hr, hl⟩ := h
      obtain ⟨L'', h''⟩ := arun_of L' l hl
      refine ⟨L'', .cons (fun r hx => ?_) (lstep_kop hL) h''⟩
      rw [hx] at hr
      exact beq_iff_eq.1 hr
    · cases h

/-- The state after the caller's prefix is reachable (S1 §47, §57). -/
theorem reach_pre : Reachable kB [] (st pre) :=
  (runsTo (k := kB) (by decide +kernel : (lrun kB (LState.init []) pre).isSome = true)).reach

/-- The facts of the root edge read by `root_edge_due_release`, decided on its plan. -/
theorem root_edge_facts :
    (rawEdge 0).map (fun p =>
      let a := ann edgeRoles p
      (identsB (final kB [] pre) (a.take 8), desigDisc a, Depth 0 (kops (a.take 8)),
        dueKeys (a.take 8), (st pre).top)) =
      some (true, true, some 0, [rx], 1) := by
  decide +kernel

/-- **The composed statement on the root edge** (B5.5.1, B5.5.3, B5.5.4): on the raw edge
designated through the root, annotated with its roles, at the point before the withdrawal the
outer reservation `4` is the only reservation due, it is `Due` for the caller's frame `1`, which
is current, and its withdrawal is a run of accepted releases. Every premise of
`disciplined_due_release` is discharged: the invariants by reachability, the discipline and the
depth by computation on the plan, the run by the executor. -/
theorem root_edge_due_release : ∀ p, rawEdge 0 = some p →
    let a := ann edgeRoles p
    dueKeys (a.take 8) = [rx] ∧ ∃ t, ARun kB (st pre) (a.take 8) t ∧ Due t 4 1 ∧ t.top = 1 ∧
      ReleaseRun t [4] (releaseAll t [4]) := by
  intro p hp a
  have hf := root_edge_facts
  rw [hp] at hf
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨hi, hd, hD, hk, htop⟩ := hf
  obtain ⟨L', hrun⟩ := arun_of _ _ hi
  have hr := reach_pre
  obtain ⟨hinv, -, hh⟩ := reachable_inv (KD.ddSound KB) (by decide) hr
  have he := anchorsExist_reachable hr
  have hd' : desigDisc (a.take 8 ++ a.drop 8) = true := by rw [List.take_append_drop]; exact hd
  obtain ⟨hall, ht, hrel⟩ := disciplined_due_release (KD.ddSound KB) hinv hh he hd' hrun hD
  refine ⟨hk, L'.kern, hrun, ?_, ?_, ?_⟩
  · have := hall rx (by rw [hk]; exact List.mem_singleton_self _)
    rw [htop] at this; exact this
  · rw [ht, htop]
  · rw [hk] at hrel; exact hrel

end Ern.ControlFlow.B5.W
