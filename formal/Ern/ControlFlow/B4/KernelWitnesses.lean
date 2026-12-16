import Ern.ControlFlow.B4.Observe
import Ern.ControlFlow.B4.Contract
import Ern.ControlFlow.B4.Entry
import Ern.ControlFlow.B4.Route

/-!
# B4 — kernel witnesses of the general statements

Computed instances, on runs of the corpus executor from `S3.init []` under the test contract `kB`,
of the general statements of the reservation (B4.4), the entry and the result authority (B4.5,
B4.6), the frame property (B4.8) and the designated route (B4.7), each with a rejected twin; and
the refutation of the one-step reservation statement without its premise on the state after the
step.

The premises `KInv` and `HeldAnchored` are obtained from the reachability of the state
(`reachable_inv`, S1 §57), never decided; `DDSound kB` is `KD.ddSound KB`. The invariant of the
result authority and the reservation cover are obtained from sound Boolean checks.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4.KW

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4

/-! ## Sound decisions of the premises -/

/-- The inherited invariants on the state after an accepted run (S1 §57, §80). -/
theorem inv_of {os : List Op} {n : Nat} (h : obs os = .accepted n) :
    KInv (st os) ∧ HeldAnchored (st os) := by
  have hr : Runs kB [] os := runsTo (k := kB) (observe_accepted kB _ _ _ h).1
  exact ⟨kinv hr, (reachable_inv (KD.ddSound KB) (by decide) hr.reach).2.2⟩

/-- A Boolean check of `ObsCover` (B4.4). -/
def obsCoverB (s : S3) (o l : Nat) : Bool :=
  match s.A[o]? with
  | some y => y.active && decide (y.mode = .observe) && y.footprint.contains l
  | none => false

theorem obsCoverB_sound {s : S3} {o l : Nat} (h : obsCoverB s o l = true) : ObsCover s o l := by
  unfold obsCoverB at h
  split at h
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    exact ⟨y, hy, h.1.1, h.1.2, h.2⟩
  · cases h

/-- A Boolean check of `RInv` (B4.6), the absence of descendants bounded by `List.range`. -/
def rinvB (s : S3) (r l f : Nat) : Bool :=
  (match s.A[r]? with
    | some y => y.active && decide (y.mode = .modify) && y.origin.isSome &&
        y.footprint.contains l && decide (y.holder = .frame f)
    | none => false) &&
  (List.range s.A.length).all (fun j => match s.A[j]? with
    | some z => !(z.active && z.footprint.contains l && (s.ancs j).contains r)
    | none => true) &&
  s.F.contains f

theorem rinvB_sound {s : S3} {r l f : Nat} (h : rinvB s r l f = true) : RInv s r l f := by
  unfold rinvB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨ha, hd⟩, hf⟩ := h
  refine ⟨?_, fun j z hz za zl zr => ?_, hf⟩
  · split at ha
    · rename_i y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        Option.isSome_iff_ne_none] at ha
      exact ⟨y, hy, ha.1.1.1.1, ha.1.1.1.2, ha.1.1.2, ha.1.2, ha.2⟩
    · cases ha
  · have := hd j (List.mem_range.2 (lt_of_getElem? hz))
    rw [hz] at this
    simp [za, zl, zr] at this

/-- A Boolean check of `NoLent` (B4.8). -/
def nolentB (s : S3) (g f : Nat) : Bool := (s.afp g).all fun l => rinvB s g l f

theorem nolentB_sound {s : S3} {g f : Nat} (h : nolentB s g f = true) : NoLent s g f :=
  fun l hl => rinvB_sound (List.all_eq_true.1 h l hl)

/-! ## Reservation (B4.4, B4-O05) -/

/-- A local `0` of a new frame and an `Observe` derivative `1` over its leaf. -/
def rv0 : List Op := [.enter [] [lf], .derive 0 [0] .observe]

/-- **The one-step reservation statement without the premise on the state after the step**
(B4.4): every accepted step from a state with an active `Observe` cover of `l`, other than a
shared write of `l`, leaves `l` usable. -/
def ResvOneStep : Prop :=
  ∀ (k : K) (s s' : S3) (op : KernelOp) (o l : Nat), KInv s → ObsCover s o l →
    op.Step k s (.ok s') → (∀ a ls, op = .writeShared a ls → l ∉ ls) → s'.Usable l

/-- **Refuted** (S1 §73, §40; B4.4): the `O7` of the frame holding the reservation and the local
is accepted, and ends both. -/
theorem resvOneStep_refuted : ¬ ResvOneStep := fun h =>
  (by decide +kernel : ¬ (exitEff (st rv0)).Usable 0)
    (h kB (st rv0) _ .exit 1 0 (inv_of (n := 2) (by decide +kernel)).1
      (obsCoverB_sound (by decide +kernel)) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (fun _ _ h => by cases h))

/-- After that `O7` the reservation is no longer active: `resv_after` does not apply. -/
theorem rv0_exit_ends : obsCoverB (exitEff (st rv0)) 1 0 = false := by decide +kernel

/-- Locals `0` and `1`, an `Observe` reservation `2` over the leaf `0`. -/
def rv : List Op := [.enter [] [lf, lf], .derive 0 [0] .observe]

/-- **The reservation property on an interval with a nested frame** (B4.4, B4-O05): a nested
`O6` with a private local, a write of that local and the nested `O7`; the reservation stays an
active cover of the leaf `0` held by a frame that is live but not current. -/
theorem resv_interval :
    let s := st rv
    let t1 := enterEff s [] [lf]
    let t2 := write3Eff t1 [2]
    let t3 := exitEff t2
    KInv t3 ∧ t3.Usable 0 ∧ t3.I 0 = s.I 0 ∧ (∀ b, effective t3 b 0 ≠ some .modify) ∧
      ∀ (b : Nat) (z' : Authority), t3.A[b]? = some z' → z'.active = true → z'.mode = .modify →
        0 ∈ z'.footprint → ∃ z : Authority, s.A[b]? = some z ∧ z.active = true ∧ z.mode = .modify ∧ 0 ∈ z.footprint := by
  intro s t1 t2 t3
  have hi := inv_of (os := rv) (n := 2) (by decide +kernel)
  exact ResvRun.preserve (o := 2) (l := 0) (KD.ddSound KB)
    (.cons (op := .enter [] [lf]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (fun _ _ h => by cases h) (obsCoverB_sound (by decide +kernel))
    (.cons (op := .write 3 [2]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (fun _ _ h => by cases h) (obsCoverB_sound (by decide +kernel))
    (.cons (op := .exit) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (fun _ _ h => by cases h) (obsCoverB_sound (by decide +kernel)) (.nil _))))
    hi.1 hi.2 (obsCoverB_sound (by decide +kernel))

/-- Twin: a write of the reserved leaf through its root authority is rejected (S1 §67). -/
theorem resv_twin : ¬ Write3Pre (st rv) 0 [0] := by decide +kernel

/-! ## Entry and the result authority (B4.5, B4.6) -/

/-- Locals `0` (the destination `D`) and `1`; the result authority `r = 2`, `Modify` over the
leaf `0`, derived from the root authority `0`. -/
def rr0 : List Op := [.enter [] [lf, lf], .derive 0 [0] .modify]

/-- The prologue and the initial `O6` yielding `r` with a private local `2` of root authority
`3`. -/
def rr : List Op := rr0 ++ [.enter [2] [lf]]

/-- **The initial `O6` establishes the invariant of `r` for the new frame** (S1 §72; B4.6). -/
theorem rr_enter : RInv (enterEff (st rr0) [2] [lf]) 2 0 (st rr0).nF :=
  rinv_enter (k := kB) (rinvB_sound (by decide +kernel) : RInv (st rr0) 2 0 (st rr0).top)
    (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩) (by decide)

/-- Twin: the root authority `0` (no origin) cannot be yielded (S1 §72.1). -/
theorem rr_enter_twin : ¬ EnterPre (st rr0) [0] [lf] := by decide +kernel

/-- **The yield keeps identity, mode, footprint and origin, moves the holder, and hides the origin
of a `Modify` parameter** (S1 §72; B4.5), on the same entry. -/
theorem rr_entry_params :
    ∃ y y', (st rr0).A[2]? = some y ∧ (enterEff (st rr0) [2] [lf]).A[2]? = some y' ∧
      y'.mode = y.mode ∧ y'.footprint = y.footprint ∧ y'.origin = y.origin ∧ y'.active = true ∧
      y.holder = .frame (st rr0).top ∧ y'.holder = .frame (st rr0).nF ∧
      (enterEff (st rr0) [2] [lf]).top = (st rr0).nF ∧
      (y'.mode = .modify → ∀ o, y'.origin = some o →
        ¬ (enterEff (st rr0) [2] [lf]).ExercisableAt o .observe ∧
        ¬ (enterEff (st rr0) [2] [lf]).ExercisableAt o .modify) :=
  entry_params (k := kB) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩) (by decide)

/-- **Isolation of the destination on a body that does not use `r`** (B4.6, B4-O10): a write
and a read of the private local. -/
theorem rr_isolation :
    let s := st rr
    let s' := write3Eff s [2]
    KInv s' ∧ HeldAnchored s' ∧ RInv s' 2 0 2 ∧ s'.I 0 = s.I 0 ∧ s'.Usable 0 := by
  intro s s'
  have hi := inv_of (os := rr) (n := 3) (by decide +kernel)
  exact NoUseRun.preserve (KD.ddSound KB)
    (.cons (op := .write 3 [2]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (by simp [KUse, KUseR, KUseL])
    (.cons (op := .read 3 [2]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩)
      (by simp [KUse, KUseR, KUseL]) (.nil _)))
    hi.1 hi.2 (rinvB_sound (by decide +kernel))

/-- Twin: a write of the destination through the caller's root authority is rejected (S1 §67).
-/
theorem rr_twin : ¬ Write3Pre (st rr) 0 [0] := by decide +kernel

/-! ## Frame property (B4.8, B4-O19) -/

/-- Locals `0` and `1` of the caller, an unlent derivative `2` over the leaf `1` kept by the
caller, then a callee frame with a private local `2` of root authority `3`. -/
def rf : List Op := [.enter [] [lf, lf], .derive 1 [1] .modify, .enter [] [lf]]

/-- **Frame property on a run of the callee** (B4.8, B4-O19). -/
theorem rf_frame :
    let s := st rf
    let s' := write3Eff s [2]
    KInv s' ∧ HeldAnchored s' ∧ NoLent s' 2 1 ∧ s'.afp 2 = s.afp 2 ∧
      ∀ l ∈ s.afp 2, s'.I l = s.I l ∧ s'.Usable l := by
  intro s s'
  have hi := inv_of (os := rf) (n := 3) (by decide +kernel)
  exact FrameRun.preserve (KD.ddSound KB)
    (.cons (op := .write 3 [2]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩) (by decide +kernel)
    (.cons (op := .read 3 [2]) (Guarded.ok_iff.2 ⟨by decide +kernel, rfl⟩) (by decide +kernel)
      (.nil _)))
    hi.1 hi.2 (nolentB_sound (by decide +kernel)) (by decide +kernel)

/-- Twin: the callee cannot write through the caller's unlent authority (S1 §67, §43). -/
theorem rf_twin : ¬ Write3Pre (st rf) 2 [1] := by decide +kernel

/-! ## Designated route (B4.7) -/

/-- Locals `0` and `1`; a `Modify` derivative `2` over the leaf `0` stored in the place `1`. -/
def rt : List Op := [.enter [] [lf, lf], .derive 0 [0] .modify, .store 2 1]

/-- **Exercise along a designated route** (S1 §43; B4.7): `2` through the place `1` and its
authority `1` held by the current frame. -/
theorem rt_route : (st rt).ExercisableAt 2 .modify :=
  routeEx_exercisable (rest := [1]) (by decide +kernel)

/-- Twins: the route `[2]` alone and the route through the authority `0`, which does not cover
the holder place, are blocked, while `2` is exercisable. -/
theorem rt_blocked : ¬ RouteEx (st rt) .modify [2] ∧ ¬ RouteEx (st rt) .modify [2, 0] := by
  decide +kernel

end Ern.ControlFlow.B4.KW
