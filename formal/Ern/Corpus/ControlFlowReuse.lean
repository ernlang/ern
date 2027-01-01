import Ern.ControlFlow.Reuse
import Ern.Corpus.ControlFlowAuthority

/-!
# Control flow corpus: reuse of a place (test module)

Witnesses for `specs/ERN_Control_Flow_Specification_v0.1.md` B2.8.3 and B3.3.3, on the requests of the machine:

* `reused`: an O12 repeated and a new write are legal; `dependency_between`, `pin_between`: the same second O12
  after a dependency or a pin attached to the place between the two;
* `descendant_survives`: an O12 does not restore `QuiescentStrong`;
* `common_root`: a dependency on the common root of a unit blocks the O12 of a part, while the O13 of the
  whole unit succeeds; `part_only`: a dependency on one part leaves the O12 of the other one legal;
* `not_required`: O10, O8 and O4 succeed on places that are not `Quiescent`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-- The kernel view of context 0 at the end of `p`. -/
abbrev viewOf (k : Nat) (p : Plan Θ₂ WX) (n : Nat) : S3 := (halt k p (quiet n)).st.S.view 0

/-- The end of a value, its repetition, and a new value in the same place (B3.3.3; S1 §69). -/
theorem reused :
    Ends 3 (line [put 1 5, endAt 1, endAt 1, put 1 6]) (quiet 5)
      [.write 1 [5], .endV 1, .endV 1, .write 1 [6]] := by
  decide

/-- The same second O12 with a dependency on the root of the place, attached between the two to a place that stays
usable: the right on the place holds and the anchors fail (S1 §69.3). Once the dependent value has ended, it
is legal. -/
theorem dependency_between :
    Meets 4 (line [put 1 5, endAt 1, dep 2 1, endAt 1]) (quiet 3) (.endV 1) ∧
    HasRight (viewOf 4 (line [put 1 5, endAt 1, dep 2 1, endAt 1]) 3) .modify 1 ∧
    Pending (frame 4 (line [put 1 5, endAt 1, dep 2 1, endAt 1])) wExt
      (halt 4 (line [put 1 5, endAt 1, dep 2 1, endAt 1]) (quiet 3)) 0 .reject ∧
    Ends 4 (line [put 1 5, endAt 1, dep 2 1, endAt 2, endAt 1, put 1 6]) (quiet 7)
      [.write 1 [5], .endV 1, .depend 2 1, .endV 2, .endV 1, .write 1 [6]] := by
  have hh : Meets 4 (line [put 1 5, endAt 1, dep 2 1, endAt 1]) (quiet 3) (.endV 1) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  refine ⟨hh, by decide, reject_of hh.2.2 fun h => ?_, by decide⟩
  exact absurd (h.anchors 2 (by decide) (by decide) 1 (by decide)) (by decide)

/-- The same second O12 with a pin installed between the two: it is rejected while the obligation is active
(S1 §69.4), and legal once a legal O16 has ended it, its external use being done. -/
theorem pin_between :
    Meets 3 (line [put 1 5, endAt 1, pinAt 1 30, endAt 1]) (quiet 3) (.endV 1) ∧
    HasRight (viewOf 3 (line [put 1 5, endAt 1, pinAt 1 30, endAt 1]) 3) .modify 1 ∧
    Pending (frame 3 (line [put 1 5, endAt 1, pinAt 1 30, endAt 1])) wExt
      (halt 3 (line [put 1 5, endAt 1, pinAt 1 30, endAt 1]) (quiet 3)) 0 .reject ∧
    Θ₂.ks.toK.ExternalDone 0 ∧
    Ends 3 (line [put 1 5, endAt 1, pinAt 1 30, unpinAt 1 30, endAt 1, put 1 6]) (quiet 7)
      [.write 1 [5], .endV 1, .pin 1, .unpin 0, .endV 1, .write 1 [6]] := by
  have hh : Meets 3 (line [put 1 5, endAt 1, pinAt 1 30, endAt 1]) (quiet 3) (.endV 1) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  refine ⟨hh, by decide, reject_of hh.2.2 fun h => ?_, by trivial, by decide⟩
  have := (h.notPinned 1 (by decide) (.inl (by decide))).1
  rw [show (viewOf 3 (line [put 1 5, endAt 1, pinAt 1 30, endAt 1]) 3).pin 1 = true by decide] at this
  cases this

/-- The kernel invariants hold on the view of context 0 at every configuration that the machine reaches
(S1 §49, §50). -/
theorem view_inv {k : Nat} (hk : k ∈ [2, 3, 4, 5, 6]) {p : Plan Θ₂ WX} {n : Nat}
    (hr : Runs (frame k p) .typed (start k p) (path k p 200 (quiet n))) (hl : (halt k p (quiet n)).st.S.Live 0) :
    WF3 (viewOf k p n) ∧ I1 (viewOf k p n) := by
  have h := run_bootInv (frame_init k p) (wExt_lawful .typed) wExt_keepsBoot
    ((runs_run (frame_start p .typed k hk).1).append (runs_run hr)) _ (.inl rfl)
  have := PreservationAux.view_facts h.kernel hl
  exact ⟨this.1, this.2.1.1⟩

/-- An authority without storage, derived from the root of the place, survives the O12 of the place (S1 §69.2 reads
the footprint). The place is then `Quiescent`, and its root keeps an active descendant: it is not
`QuiescentStrong` (B2.8.3). -/
theorem descendant_survives :
    let p := line [put 1 5, cut [[]], endAt 1]
    let s := viewOf 3 p 2
    Ends 3 p (quiet 4) [.write 1 [5], .split 1 [[]], .endV 1] ∧
    EndUseStep Θ₂.ks.toK 1 s (.ok (endUseEff s 1)) ∧
    Quiescent Θ₂.ks.toK (endUseEff s 1) 1 ∧ ¬ QuiescentStrong Θ₂.ks.toK (endUseEff s 1) 1 := by
  intro p s
  have hi := view_inv (k := 3) (p := p) (n := 2) (by decide) (by decide) (by decide)
  have hg : ∃ g, Grounds s .modify 1 g ∧ s.org g = none := ⟨1, by decide, by decide⟩
  have hst : EndUseStep Θ₂.ks.toK 1 s (.ok (endUseEff s 1)) := endUse_ok_iff.2 ⟨by decide, rfl⟩
  refine ⟨by decide, hst, endUse_quiescent hi.1 hi.2 hst hg, fun h => ?_⟩
  exact h.noDescendant 1 ⟨.modify, none, [1], .frame 1, true⟩ (by decide) (by decide) 3 (by decide) (by decide)

/-! ## Dependencies on a unit and on its parts (B3.4, third paragraph; S1 §69, §70) -/

/-- A scope whose unit has the leaves 21 and 22 under the root 20, and the body `p`. -/
def pair (p : Plan Θ₂ WX) : Plan Θ₂ WX :=
  .scope { id := 0, unit := some ⟨.var 0, .var 1, [(none, 0), (some 0, 0), (some 0, 0)], [(20, 0), (21, 1), (22, 2)]⟩,
           names := [20, 21, 22] } p

/-- The leaf 21 depends on the root of the whole unit: the O12 of the leaf 22 is rejected, the anchor being a root
of the leaf that ends (S1 §69.3), although the right on this leaf holds. The O13 of the unit succeeds: every
dependent place dies with it. -/
theorem common_root :
    Meets 3 (pair (line [dep 21 20, endAt 22])) (quiet 2) (.endV 5) ∧
    HasRight (viewOf 3 (pair (line [dep 21 20, endAt 22])) 2) .modify 5 ∧
    Pending (frame 3 (pair (line [dep 21 20, endAt 22]))) wExt
      (halt 3 (pair (line [dep 21 20, endAt 22])) (quiet 2)) 0 .reject ∧
    Ends 3 (pair (dep 21 20)) (quiet 4) [.alloc 3, .depend 4 3, .free 3] := by
  have hh : Meets 3 (pair (line [dep 21 20, endAt 22])) (quiet 2) (.endV 5) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  refine ⟨hh, by decide, reject_of hh.2.2 fun h => ?_, by decide⟩
  exact absurd (h.anchors 4 (by decide) (by decide) 3 (by decide)) (by decide)

/-- The place 2 depends on a right on the leaf 21 only: the O12 of the leaf 22 is legal, with the dependency in place
(B3.4). The same place with a dependency on the root of the unit blocks it. -/
theorem part_only :
    Ends 3 (pair (line [obs 21 30, dep 2 30, put 22 4, endAt 22, endAt 2, rel 30])) (quiet 9)
      [.alloc 3, .derive 4, .depend 2 4, .write 5 [4], .endV 5, .endV 2, .release 4, .free 3] ∧
    (let p := pair (line [dep 2 20, put 22 4, endAt 22])
     Meets 3 p (quiet 3) (.endV 5) ∧ Pending (frame 3 p) wExt (halt 3 p (quiet 3)) 0 .reject) := by
  have hh : Meets 3 (pair (line [dep 2 20, put 22 4, endAt 22])) (quiet 3) (.endV 5) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  refine ⟨by decide, hh, reject_of hh.2.2 fun h => ?_⟩
  exact absurd (h.anchors 2 (by decide) (by decide) 3 (by decide)) (by decide)

/-! ## No operation requires a quiescent place (B3.3.3) -/

/-- O10, O8 and O4 succeed on a place with a value, on a place that carries a dependency, and on such a place: none
of them is `Quiescent` before the operation. -/
theorem not_required :
    (Ends 3 (line [put 1 5, put 1 6]) (quiet 3) [.write 1 [5], .write 1 [6]] ∧
      ¬ Quiescent Θ₂.ks.toK (viewOf 3 (line [put 1 5, put 1 6]) 1) 1) ∧
    (let p := line [put 1 7, obs 1 20, dep 3 2, keep 20 2]
     Ends 5 p (quiet 5) [.write 1 [7], .derive 1, .depend 3 2, .install 5 2] ∧
      ¬ Quiescent Θ₂.ks.toK (viewOf 5 p 3) 2) ∧
    (let p := line [put 1 7, dep 3 2, mv 1 2]
     Ends 5 p (quiet 4) [.write 1 [7], .depend 3 2, .transfer 1 2] ∧
      ¬ Quiescent Θ₂.ks.toK (viewOf 5 p 2) 2) := by
  refine ⟨⟨by decide, fun h => ?_⟩, ⟨by decide, fun h => ?_⟩, ⟨by decide, fun h => ?_⟩⟩
  · exact absurd (h.uninit 1 (by decide)) (by decide)
  · exact (h.noAnchor 3 (by decide) 2 (by decide) ⟨.modify, none, [2], .frame 1, true⟩ (by decide)).1 (by decide)
  · exact (h.noAnchor 3 (by decide) 2 (by decide) ⟨.modify, none, [2], .frame 1, true⟩ (by decide)).1 (by decide)

end Ern.Corpus.ControlFlow
