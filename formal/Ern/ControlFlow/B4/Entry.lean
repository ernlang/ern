import Ern.ControlFlow.B4.Isolation

/-!
# B4 — entry, yield of the result authority, independence of the private locals

Level 3 of block B4 (control flow design text, B4.3, B4.5, B4.6), by general statements over
`KernelOp.Step` on `S3`.

* `entry_params` (B4.5, B4-O02, B4-O03; S1 §72): after an accepted entry, each yielded authority
  keeps its identity, own mode, footprint, origin and activity, is held by the new frame (the
  current frame after the entry, and its only holder), and the direct origin of each `Modify`
  parameter is exercisable in no mode.
* `rinv_enter` (B4.6, D3 step 1): the initial `O6` yielding `r` moves its holder from the caller
  frame to the new frame and establishes the invariant of `r` for the new frame.
* `EntryLocalSchemaIndependence` (B4.3): the statement, for two fresh well-formed private local
  schemas; `entry_old_agree` proves its second half (the resulting states agree on the existing
  identities, the parameters included); the first half (the equivalence of the verdicts) is not
  proved here.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

open Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames

/-- **Complete entry** (S1 §72.1–§72.4; B4.5, B4-O02, B4-O03): after an accepted entry, each
yielded authority keeps its identity, own mode, footprint, origin and activity; it was held by the
caller frame and is now held by the new frame, which is the current frame; and if it is a `Modify`
authority, its direct origin is exercisable in no mode in the resulting state. -/
theorem entry_params {k : K} {s s' : S3} {ps : List Nat} {ls : LocalShape}
    (hop : (KernelOp.enter ps ls).Step k s (.ok s')) {p : Nat} (hp : p ∈ ps) :
    ∃ y y', s.A[p]? = some y ∧ s'.A[p]? = some y' ∧ y'.mode = y.mode ∧
      y'.footprint = y.footprint ∧ y'.origin = y.origin ∧ y'.active = true ∧
      y.holder = .frame s.top ∧ y'.holder = .frame s.nF ∧ s'.top = s.nF ∧
      (y'.mode = .modify → ∀ o, y'.origin = some o →
        ¬ s'.ExercisableAt o .observe ∧ ¬ s'.ExercisableAt o .modify) := by
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
  have hpar := hpre.params p hp
  have hhid := hpre.originHidden p hp
  unfold OptP at hpar
  split at hpar
  · rename_i y hy
    obtain ⟨ya, yh, -⟩ := hpar
    have hlt : p < s.A.length := lt_of_getElem? hy
    have hy' : (enterEff s ps ls).A[p]? = some { y with holder := .frame s.nF } := by
      rw [enter_lt hlt, hy]; simp [hp]
    refine ⟨y, _, hy, hy', rfl, rfl, rfl, ya, yh, rfl, rfl, fun hm o ho => ?_⟩
    unfold ParamOriginHidden OptP at hhid
    rw [hy'] at hhid
    have := hhid hm
    simp only at ho
    rw [ho] at this
    exact this
  · exact hpar.elim

/-- **The initial `O6` yields `r` to the new frame and establishes its invariant there** (S1 §72;
B4.6, D3 step 1): if `r` satisfies the invariant for the caller frame, the current one, and is
yielded by an accepted entry, it satisfies the invariant for the new frame. -/
theorem rinv_enter {k : K} {s s' : S3} {ps : List Nat} {ls : LocalShape} {r l : Nat}
    (h : RInv s r l s.top) (hop : (KernelOp.enter ps ls).Step k s (.ok s')) (hr : r ∈ ps) :
    RInv s' r l s.nF := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
  obtain ⟨y, hy, ha, hm, ho, hl, -⟩ := h.auth
  have hlt : r < s.A.length := lt_of_getElem? hy
  refine ⟨⟨{ y with holder := .frame s.nF }, ?_, ha, hm, ho, hl, rfl⟩, ?_, List.mem_cons_self⟩
  · rw [enter_lt hlt, hy]; simp [hr]
  · intro j z hz za zl zr
    rcases enter_get hz with ⟨hj, z0, hz0, rfl⟩ | ⟨-, i, -, rfl⟩
    · rw [enter_ancs_lt hj] at zr
      by_cases hjp : j ∈ ps
      · simp only [hjp, ↓reduceIte] at za zl; exact h.noDesc j z0 hz0 za zl zr
      · simp only [hjp, ↓reduceIte] at za zl; exact h.noDesc j z0 hz0 za zl zr
    · have : (enterEff s ps ls).org j = none := by simp [S3.org, hz]
      unfold S3.ancs at zr; rw [chain_none this] at zr; cases zr

/-- **`EntryLocalSchemaIndependence`** (B4.3), the statement: for two private local schemas that
are well formed at the current place counter, the same entry is accepted with one if and only if
it is accepted with the other, and the resulting states agree on the existing authorities (the
parameters included), places, initialization states, anchors and death markers.

Not represented: the comparison of public roles up to admissible renaming (the existing
identities are compared as they are), the absence of a public route or effect (B4.3), private
capacity. -/
def EntryLocalSchemaIndependence : Prop :=
  ∀ (s : S3) (ps : List Nat) (ls ls' : LocalShape), KInv s → ShapeOK s.P.length ls.toShape →
    ShapeOK s.P.length ls'.toShape →
    (EnterPre s ps ls ↔ EnterPre s ps ls') ∧
      (∀ j, j < s.A.length → (enterEff s ps ls).A[j]? = (enterEff s ps ls').A[j]?) ∧
      (∀ q, q < s.P.length → (enterEff s ps ls).P[q]? = (enterEff s ps ls').P[q]? ∧
        (enterEff s ps ls).I q = (enterEff s ps ls').I q ∧
        (enterEff s ps ls).D q = (enterEff s ps ls').D q ∧
        (enterEff s ps ls).dead q = (enterEff s ps ls').dead q) ∧
      (enterEff s ps ls).F = (enterEff s ps ls').F

/-- **The second half of `EntryLocalSchemaIndependence`** (S1 §72 `ok` effect; B4.3): whatever the
private local schemas, the resulting states agree on the existing authorities, places,
initialization states, anchors, death markers and on the frame stack. -/
theorem entry_old_agree (s : S3) (ps : List Nat) (ls ls' : LocalShape) :
    (∀ j, j < s.A.length → (enterEff s ps ls).A[j]? = (enterEff s ps ls').A[j]?) ∧
      (∀ q, q < s.P.length → (enterEff s ps ls).P[q]? = (enterEff s ps ls').P[q]? ∧
        (enterEff s ps ls).I q = (enterEff s ps ls').I q ∧
        (enterEff s ps ls).D q = (enterEff s ps ls').D q ∧
        (enterEff s ps ls).dead q = (enterEff s ps ls').dead q) ∧
      (enterEff s ps ls).F = (enterEff s ps ls').F := by
  refine ⟨fun j hj => by rw [enter_lt hj, enter_lt hj], fun q hq => ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · show (enterP s ls)[q]? = (enterP s ls')[q]?
    rw [enterP_lt hq, enterP_lt hq]
  · simp [enterEff, Nat.not_le.2 hq]
  · simp [enterEff, Nat.not_le.2 hq]
  · simp [enterEff, Nat.not_le.2 hq]

/-- The first three conjuncts of `EnterPre` do not depend on the private locals beyond their
well-formedness (S1 §72.1, §72.2; B4.3). -/
theorem enterPre_head_indep (s : S3) (ps : List Nat) (ls ls' : LocalShape)
    (h' : ShapeOK s.P.length ls'.toShape) (h : EnterPre s ps ls) :
    s.F ≠ [] ∧ (∀ a ∈ ps, OptP (s.A[a]?) (fun y => y.active = true ∧ y.holder = .frame s.top ∧
      y.origin ≠ none) False) ∧ ShapeOK s.P.length ls'.toShape :=
  ⟨h.callerLive, h.params, h'⟩

end Ern.ControlFlow.B4
