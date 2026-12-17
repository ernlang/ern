import Ern.ControlFlow.B5.WitnessBase

/-!
# B5 — witnesses of the withdrawal by O3 (B5.5.3, B5.5.4, B5.5.5)

Kernel-level instances (level 3: verdict of the kernel on a sequence) of the general statements of
`Ern.ControlFlow.B5.Release`, and the contrasts outside their domain. Each verdict is read with
`Ern.ControlFlow.B4.obs`: `accepted n`, or `stopped n v` (`n` accepted steps, the next one has the
verdict `v`). Authorities are numbered by the executor: root authorities in the order of the root
places, derived authorities in creation order.

Not represented: S1 §62.5 (applicable abstraction contracts); an equality of states or of
projections is no equivalence of events nor under interference (B5.5.4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs Obs)

/-! ## Two releases (B5.5.4) -/

/-- Two reservations `4` and `5` over distinct places. -/
def two : List Op := pre ++ [.derive 0 [0] .observe, .derive 1 [1] .observe]

/-- Two reservations `4` and `5` over the same place. -/
def same : List Op := pre ++ [.derive 0 [0] .observe, .derive 0 [0] .observe]

/-- **Two sibling reservations** (B5.5.4, S1 §62): between reservations that are not derived from
one another, the two orders of `O3` are both accepted and leave the same activities and the same
initialisation; releasing one of two reservations over the same place does not restore the write,
releasing both does. -/
theorem release_order_is_not_observable_between_sibling_reservations :
    obs (two ++ [.release 4, .release 5]) = .accepted 7 ∧
    obs (two ++ [.release 5, .release 4]) = .accepted 7 ∧
    acts (two ++ [.release 4, .release 5]) = acts (two ++ [.release 5, .release 4]) ∧
    inis (two ++ [.release 4, .release 5]) = inis (two ++ [.release 5, .release 4]) ∧
    obs (same ++ [.release 4, .release 5, .write 0 [0]]) = .accepted 8 ∧
    obs (same ++ [.release 5, .release 4, .write 0 [0]]) = .accepted 8 ∧
    acts (same ++ [.release 4, .release 5]) = acts (same ++ [.release 5, .release 4]) ∧
    obs (same ++ [.release 4, .write 0 [0]]) = .stopped 6 .reject ∧
    obs (same ++ [.release 5, .write 0 [0]]) = .stopped 6 .reject := by
  decide +kernel

/-- `Modify` `4` over the local `2`, `Observe` `5` over the local `0` stored in `2`, then a frame
receiving `4`. -/
def held : List Op :=
  pre ++ [.derive 2 [2] .modify, .derive 0 [0] .observe, .store 5 2, .enter [4] []]

/-- **Outside the domain of `release_commute_frame_held`: a place-held authority** (B5.5.5,
S1 §62.2). The authority `4` is held by the new frame `2`, the authority `5` by the place `2`.
Each release is accepted alone; `4` then `5` is rejected, `5` then `4` is accepted: the release
of `4` removes the `Modify` through which the frame releases an authority held by the local `2`. -/
theorem release_of_a_place_held_authority_does_not_commute :
    hold held 4 = some (.frame 2) ∧ hold held 5 = some (.place 2) ∧
    obs (held ++ [.release 4]) = .accepted 8 ∧ obs (held ++ [.release 5]) = .accepted 8 ∧
    obs (held ++ [.release 4, .release 5]) = .stopped 8 .reject ∧
    obs (held ++ [.release 5, .release 4]) = .accepted 9 := by
  decide +kernel

/-- **The holder hypothesis cannot be lifted for one of the two authorities** (B5.5.4, S1 §62):
a reached state where `4` is frame-held, `5` is not, both are releasable, the release of `4`
leaves `5` not releasable and the release of `5` leaves `4` releasable. -/
theorem holder_hypothesis_cannot_be_lifted_for_one_authority :
    ∃ s, kst held = some s ∧ FrameHeld s 4 ∧ ¬ FrameHeld s 5 ∧ ReleasePre s 4 ∧ ReleasePre s 5 ∧
      ¬ ReleasePre (releaseEff s 4) 5 ∧ ReleasePre (releaseEff s 5) 4 := by
  obtain ⟨s, hs, h⟩ := of_kst (os := held) (p := fun s => frameHeldB s 4 && !frameHeldB s 5 &&
    decide (ReleasePre s 4) && decide (ReleasePre s 5) && !decide (ReleasePre (releaseEff s 4) 5) &&
    decide (ReleasePre (releaseEff s 5) 4)) (by decide +kernel)
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h4, h5⟩, p4⟩, p5⟩, n45⟩, p54⟩ := h
  exact ⟨s, hs, frameHeld_of_B h4, not_frameHeld_of_B h5, p4, p5, n45, p54⟩

/-! ## Lists of due reservations (B5.5.3, B5.5.4) -/

/-- Three reservations `4`, `5`, `6` over the same leaf `0`. -/
def common3 : List Op := pre ++ [.derive 0 [0] .observe, .derive 0 [0] .observe, .derive 0 [0] .observe]

/-- Three reservations: `4` and `5` over the leaf `0`, `6` over the leaf `1`. -/
def mixed3 : List Op := pre ++ [.derive 0 [0] .observe, .derive 1 [1] .observe, .derive 0 [0] .observe]

/-- Caller with four locals, `0`, `1` and `2` `Init`; three reservations over the three leaves. -/
def disjoint3 : List Op :=
  [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 1 [1], .write 2 [2],
    .derive 0 [0] .observe, .derive 1 [1] .observe, .derive 2 [2] .observe]

/-- The six orders of release of `4`, `5`, `6`. -/
def orders3 : List (List Nat) := [[4, 5, 6], [4, 6, 5], [5, 4, 6], [5, 6, 4], [6, 4, 5], [6, 5, 4]]

/-- The releases of a list. -/
def rels (l : List Nat) : List Op := l.map .release

/-- **Three reservations over a common leaf** (B5.5.3, B5.5.4): the reached state satisfies the
domain of `release_list_perm`; every order of the three `O3` is accepted by the kernel with the
same activities and the same initialisation; the write of the leaf stays rejected until the third
release. -/
theorem three_reservations_over_a_common_leaf :
    (∃ s, kst common3 = some s ∧ ReleasableList s [4, 5, 6]) ∧
    orders3.all (fun l => obs (common3 ++ rels l) == .accepted 9) = true ∧
    orders3.all (fun l => acts (common3 ++ rels l) == acts (common3 ++ rels [6, 5, 4])) = true ∧
    orders3.all (fun l => inis (common3 ++ rels l) == inis (common3 ++ rels [6, 5, 4])) = true ∧
    acts (common3 ++ rels [6, 5, 4]) =
      [some true, some true, some true, some true, some false, some false, some false, none] ∧
    obs (common3 ++ rels [6, 5] ++ [.write 0 [0]]) = .stopped 8 .reject ∧
    obs (common3 ++ rels [6, 5, 4] ++ [.write 0 [0]]) = .accepted 10 := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨s, hs, h⟩ := of_kst (os := common3) (p := fun s => releasableB s [4, 5, 6]) (by decide +kernel)
  exact ⟨s, hs, releasable_of_B h⟩

/-- **Three reservations over common and disjoint leaves** (B5.5.3, B5.5.4): same reading. -/
theorem three_reservations_over_common_and_disjoint_leaves :
    (∃ s, kst mixed3 = some s ∧ ReleasableList s [4, 5, 6]) ∧
    orders3.all (fun l => obs (mixed3 ++ rels l) == .accepted 9) = true ∧
    orders3.all (fun l => acts (mixed3 ++ rels l) == acts (mixed3 ++ rels [6, 5, 4])) = true ∧
    orders3.all (fun l => inis (mixed3 ++ rels l) == inis (mixed3 ++ rels [6, 5, 4])) = true ∧
    obs (mixed3 ++ rels [6, 5] ++ [.write 0 [0]]) = .stopped 8 .reject ∧
    obs (mixed3 ++ rels [6, 5] ++ [.write 1 [1]]) = .accepted 9 ∧
    obs (mixed3 ++ rels [6, 5, 4] ++ [.write 0 [0]]) = .accepted 10 := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨s, hs, h⟩ := of_kst (os := mixed3) (p := fun s => releasableB s [4, 5, 6]) (by decide +kernel)
  exact ⟨s, hs, releasable_of_B h⟩

/-- **Three reservations over disjoint leaves** (B5.5.3, B5.5.4): same reading; each leaf is
writable again after its own reservation alone is released. -/
theorem three_reservations_over_disjoint_leaves :
    (∃ s, kst disjoint3 = some s ∧ ReleasableList s [4, 5, 6]) ∧
    orders3.all (fun l => obs (disjoint3 ++ rels l) == .accepted 10) = true ∧
    orders3.all (fun l => acts (disjoint3 ++ rels l) == acts (disjoint3 ++ rels [6, 5, 4])) = true ∧
    orders3.all (fun l => inis (disjoint3 ++ rels l) == inis (disjoint3 ++ rels [6, 5, 4])) = true ∧
    obs (disjoint3 ++ rels [6] ++ [.write 2 [2]]) = .accepted 9 ∧
    obs (disjoint3 ++ rels [6] ++ [.write 1 [1]]) = .stopped 8 .reject := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨s, hs, h⟩ := of_kst (os := disjoint3) (p := fun s => releasableB s [4, 5, 6]) (by decide +kernel)
  exact ⟨s, hs, releasable_of_B h⟩

/-- The general list theorem applied to the reached state: the reverse order of acquisition is a
run of accepted releases, and the six orders reach one state (B5.5.3, B5.5.4). -/
theorem three_reservations_reverse_and_permutations :
    ∃ s, kst common3 = some s ∧ ReleaseRun s [6, 5, 4] (releaseAll s [4, 5, 6]) ∧
      ∀ l ∈ orders3, ReleaseRun s l (releaseAll s [4, 5, 6]) := by
  obtain ⟨s, hs, h⟩ := three_reservations_over_a_common_leaf.1
  have hr : ReleaseRun s [6, 5, 4] (releaseAll s [6, 5, 4]) := release_list_reverse h
  have hp : releaseAll s [6, 5, 4] = releaseAll s [4, 5, 6] :=
    (release_list_perm h (l' := [6, 5, 4]) (List.reverse_perm [4, 5, 6])).2
  refine ⟨s, hs, hp ▸ hr, ?_⟩
  intro l hl
  have hl' : l.Perm [4, 5, 6] := by
    simp only [orders3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.Perm.refl _
    · exact .cons 4 (.swap 5 6 [])
    · exact .swap 4 5 [6]
    · exact (List.Perm.cons 5 (.swap 4 6 [])).trans (.swap 4 5 [6])
    · exact (List.Perm.swap 4 6 [5]).trans (.cons 4 (.swap 5 6 []))
    · exact List.reverse_perm [4, 5, 6]
  have hq := release_list_perm h hl'
  exact hq.2 ▸ hq.1

/-- **A reservation derived from another** (B5.5.3, S1 §62.3): the reservation `5` is derived from
the reservation `4`; the reached state is outside the domain of the list theorem (`4` has an active
descendant); the `O3` of the parent is rejected while the derivative lives, the reverse order of
acquisition is accepted. -/
theorem release_of_a_reservation_with_a_live_derivative_is_rejected :
    obs (pre ++ [.derive 0 [0] .observe, .derive 4 [0] .observe, .release 4]) = .stopped 5 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .derive 4 [0] .observe, .release 5, .release 4]) =
      .accepted 7 ∧
    ∃ s, kst (pre ++ [.derive 0 [0] .observe, .derive 4 [0] .observe]) = some s ∧
      ¬ ReleasePre s 4 ∧ ReleasePre s 5 ∧ ReleasePre (releaseEff s 5) 4 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨s, hs, h⟩ := of_kst (os := pre ++ [.derive 0 [0] .observe, .derive 4 [0] .observe])
    (p := fun s => !decide (ReleasePre s 4) && decide (ReleasePre s 5) &&
      decide (ReleasePre (releaseEff s 5) 4)) (by decide +kernel)
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  exact ⟨s, hs, h.1.1, h.1.2, h.2⟩

end Ern.ControlFlow.B5.W
