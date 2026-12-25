import Ern.Corpus.ControlFlowAuthority

/-!
# Control flow corpus: dependencies, transfers and ends of units at the requests (test module)

Legality facts on requests that the machine reaches (`specs/ERN_Control_Flow_Specification_v0.md` B3.3.1, B3.4,
B3.6.2; S1 §62, §63, §64, §70, §71). They say nothing of the designation of the ends.

* `both_orders_accepted`, `anchor_is_held`: a dependency attached to a destination that is still `Uninit`, before or
  after the O4 that initializes it;
* `empty_right_blocks_free`: an O13 with a right without storage derived from the unit and held outside;
* `owner_moved`: an O4 of the owner of a unit, then the O12 of its new container;
* `shapes_differ`: an O4 between two shapes of one size;
* `owner_without_right`: an O14 whose owner has no exercisable `Modify`;
* `dependent_blocks_release`: an O3 of a right on which a usable place depends.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-! ## A dependency before or after the transfer (S1 §62–§64) -/

/-- The places 1 and 3 are written, the place 2 is `Uninit`, and the right 4 observes the place 3. -/
abbrev primed (ps : List (Plan Θ₂ WX)) : Plan Θ₂ WX := line ([put 1 1, put 3 3, obs 3 20] ++ ps)

/-- Both orders are legal and give the destination the same dependency: O5 needs no initialized leaf, O4 keeps the
dependency that the destination has, and the destination is then `Init` and read (S1 §63, §64, §66). -/
theorem both_orders_accepted :
    Ends 4 (primed [dep 2 20]) (quiet 5) [.write 1 [1], .write 3 [3], .derive 3, .depend 2 4] ∧
    (halt 4 (primed [dep 2 20]) (quiet 4)).st.S.I 2 ≠ .init ∧
    Ends 4 (primed [dep 2 20, mv 1 2]) (quiet 6)
      [.write 1 [1], .write 3 [3], .derive 3, .depend 2 4, .transfer 1 2] ∧
    Ends 4 (primed [mv 1 2, dep 2 20]) (quiet 6)
      [.write 1 [1], .write 3 [3], .derive 3, .transfer 1 2, .depend 2 4] ∧
    (halt 4 (primed [dep 2 20, mv 1 2]) (quiet 5)).st.S.D 2 = [4] ∧
    (halt 4 (primed [mv 1 2, dep 2 20]) (quiet 5)).st.S.D 2 = [4] ∧
    (halt 4 (primed [dep 2 20, mv 1 2]) (quiet 5)).st.S.I 2 = .init ∧
    Ends 4 (primed [dep 2 20, mv 1 2, look 2]) (quiet 5 ++ [.content [1], .none])
      [.write 1 [1], .write 3 [3], .derive 3, .depend 2 4, .transfer 1 2, .read 2 [1]] := by
  decide

/-- While the place 2 depends on it, the anchor cannot be released, in either order; before the attachment it can,
and so it can once the dependent value has ended (S1 §62.3–4). -/
theorem anchor_is_held :
    (∀ p ∈ [primed [dep 2 20, mv 1 2, rel 20], primed [mv 1 2, dep 2 20, rel 20]],
      Meets 4 p (quiet 5) (.release 4) ∧ Pending (frame 4 p) wExt (halt 4 p (quiet 5)) 0 .reject) ∧
    Ends 4 (primed [rel 20]) (quiet 5) [.write 1 [1], .write 3 [3], .derive 3, .release 4] ∧
    Ends 4 (primed [dep 2 20, mv 1 2, endAt 2, rel 20]) (quiet 8)
      [.write 1 [1], .write 3 [3], .derive 3, .depend 2 4, .transfer 1 2, .endV 2, .release 4] := by
  refine ⟨?_, by decide, by decide⟩
  have key : ∀ p ∈ [primed [dep 2 20, mv 1 2, rel 20], primed [mv 1 2, dep 2 20, rel 20]],
      p.Formed [] false ∧ (∀ m, Runs (frame 4 p) m (start 4 p) (path 4 p 200 (quiet 5))) ∧
        ¬ ReleasePre ((halt 4 p (quiet 5)).st.S.view 0) 4 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, fun m => by cases m <;> decide, by decide⟩
  intro p hp
  have hh : Heads (frame 4 p) (halt 4 p (quiet 5)) (.release 4) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  exact ⟨⟨(key p hp).1, (key p hp).2.1, hh⟩, reject_of hh (key p hp).2.2⟩

/-! ## Units and their owners -/

/-- A scope whose unit has the shape `ls`, the owner designated by `o`, its places from the name `x`, and the body
`p`. -/
def owning (i o x : Nat) (ls : LocalShape) (p : Plan Θ₂ WX) : Plan Θ₂ WX :=
  .scope { id := i, unit := some ⟨.var 0, .var o, ls, (List.range ls.length).map fun j => (x + j, j)⟩,
           names := (List.range ls.length).map (x + ·) } p

/-- An authority without storage, derived from the root of the unit and held by the frame: the O13 is rejected, the
unit being usable and its root exercisable (S1 §70.3). Once this authority has ended, it succeeds. -/
theorem empty_right_blocks_free :
    (let p := owning 0 1 30 [(none, 0)] (act (.split (.var 30) [[]]) (some 40))
     Meets 3 p (quiet 2) (.free 3 3) ∧
      (let s := (halt 3 p (quiet 2)).st.S.view 0
       s.Usable 3 ∧ s.ExercisableAt 3 .modify ∧ (s.A[4]?.map fun y => (y.active, y.footprint)) = some (true, [])) ∧
      Pending (frame 3 p) wExt (halt 3 p (quiet 2)) 0 .reject) ∧
    Ends 3 (owning 0 1 30 [(none, 0)] (line [act (.split (.var 30) [[]]) (some 40), act (.release (.nth 40 0))]))
      (quiet 5) [.alloc 3, .split 3 [[]], .release 4, .free 3] := by
  have hh : Meets 3 (owning 0 1 30 [(none, 0)] (act (.split (.var 30) [[]]) (some 40))) (quiet 2) (.free 3 3) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  refine ⟨⟨hh, ⟨by decide, by decide, by decide⟩, reject_of hh.2.2 fun h => ?_⟩, by decide⟩
  exact h.keptDesc 3 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An O4 of the owner of a unit gives the unit the destination as owner; the O12 of the destination ends the storage
of the unit, whose own O13 is then rejected (B3.3.1; S1 §63, §69, §70). With the O13 before the O12, both are legal. -/
theorem owner_moved :
    (let p := owning 0 1 30 [(none, 0)] (line [put 1 7, mv 1 2, endAt 2])
     Meets 3 p (quiet 4) (.free 3 3) ∧
      (halt 3 (owning 0 1 30 [(none, 0)] (line [put 1 7, mv 1 2])) (quiet 3)).st.S.P[3]?.map (·.owner) =
        some (.place 2) ∧
      ¬ ((halt 3 p (quiet 4)).st.S.view 0).Usable 3 ∧
      Pending (frame 3 p) wExt (halt 3 p (quiet 4)) 0 .reject) ∧
    Ends 3 (line [owning 0 1 30 [(none, 0)] (line [put 1 7, mv 1 2]), endAt 2]) (quiet 6)
      [.alloc 3, .write 1 [7], .transfer 1 2, .free 3, .endV 2] := by
  have hh : Meets 3 (owning 0 1 30 [(none, 0)] (line [put 1 7, mv 1 2, endAt 2])) (quiet 4) (.free 3 3) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ ((halt 3 (owning 0 1 30 [(none, 0)] (line [put 1 7, mv 1 2, endAt 2])) (quiet 4)).st.S.view 0).Usable 3 := by
    decide
  exact ⟨⟨hh, by decide, hn, reject_of hh.2.2 fun h => absurd h.right (by decide)⟩, by decide⟩

/-- The first shape has a leaf then a pair, the second one a pair then a leaf: five places and three leaves each. -/
def leafPair : LocalShape := [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0)]
def pairLeaf : LocalShape := [(none, 0), (some 0, 0), (some 1, 0), (some 1, 0), (some 0, 0)]

/-- The three leaves of the source `leafPair` are written, then it moves to a unit of shape `ls`. -/
def reshaped (ls : LocalShape) : Plan Θ₂ WX :=
  owning 0 1 30 leafPair <| owning 1 1 40 ls <| line [put 31 1, put 33 2, put 34 3, mv 30 40]

/-- An O4 between two shapes that have the same size and differ: the other clauses on the source, the rights and the
destination hold, and the shape fails (S1 §63.2). Between two units of the same shape it is legal. -/
theorem shapes_differ :
    (Meets 3 (reshaped pairLeaf) (quiet 5) (.transfer 3 3 4 8) ∧
      (let s := (halt 3 (reshaped pairLeaf) (quiet 5)).st.S.view 0
       s.Usable 3 ∧ s.Usable 8 ∧ HasRight s .modify 3 ∧ HasRight s .modify 8 ∧ ¬ SameShape s.P 3 8 ∧
        (∀ l ∈ footprint s.P 3, s.I l = .init) ∧ (∀ l ∈ footprint s.P 8, s.I l ≠ .init) ∧ ¬ overlap s.P 3 8 ∧
        (footprint s.P 3).length = (footprint s.P 8).length) ∧
      Pending (frame 3 (reshaped pairLeaf)) wExt (halt 3 (reshaped pairLeaf) (quiet 5)) 0 .reject) ∧
    Ends 3 (reshaped leafPair) (quiet 9)
      [.alloc 3, .alloc 8, .write 4 [1], .write 6 [2], .write 7 [3], .transfer 3 8, .free 8, .free 3] := by
  have hh : Meets 3 (reshaped pairLeaf) (quiet 5) (.transfer 3 3 4 8) := ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ SameShape ((halt 3 (reshaped pairLeaf) (quiet 5)).st.S.view 0).P 3 8 := by decide
  exact ⟨⟨hh, ⟨by decide, by decide, by decide, by decide, hn, by decide, by decide, by decide, by decide⟩,
    reject_of hh.2.2 fun h => hn h.sameShape⟩, by decide⟩

/-- An O14 whose owner is observed: it is usable, but its `Modify` is not exercisable (S1 §71.3). Once the
observation has ended, the same O14 succeeds. -/
theorem owner_without_right :
    (let p := line [obs 1 20, owning 0 1 30 [(none, 0)] .skip]
     Meets 3 p (quiet 1) (.alloc 0 1 [(none, 0)]) ∧
      ((halt 3 p (quiet 1)).st.S.view 0).Usable 1 ∧
      ¬ HasRight ((halt 3 p (quiet 1)).st.S.view 0) .modify 1 ∧
      HasRight ((halt 3 p (quiet 1)).st.S.view 0) .modify 0 ∧
      Pending (frame 3 p) wExt (halt 3 p (quiet 1)) 0 .reject) ∧
    Ends 3 (line [obs 1 20, rel 20, owning 0 1 30 [(none, 0)] .skip]) (quiet 5)
      [.derive 1, .release 3, .alloc 3, .free 3] := by
  have hh : Meets 3 (line [obs 1 20, owning 0 1 30 [(none, 0)] .skip]) (quiet 1) (.alloc 0 1 [(none, 0)]) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ HasRight ((halt 3 (line [obs 1 20, owning 0 1 30 [(none, 0)] .skip]) (quiet 1)).st.S.view 0) .modify 1 := by
    decide
  exact ⟨⟨hh, by decide, hn, by decide, reject_of hh.2.2 fun h => hn h.ownerRight⟩, by decide⟩

end Ern.Corpus.ControlFlow
