import Ern.ControlFlow.B7.FrameHistory

/-!
# B7 — The frame counter along a run (B7.33)

The counter `nF` of fresh frame identities never decreases along a labelled step (C3; S1 §49.1:
an entered frame gets the identity `nF`, which then grows), so along a run of labelled steps.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.PreservationAux

/-- The storage of an authority keeps the frame counter (S1 §65 effect). -/
theorem storeEff_nF (t : S3) (a p : Nat) : (storeEff t a p).nF = t.nF := by
  delta storeEff; rcases t.A[a]? with _ | y <;> rfl

/-- The release of an authority keeps the frame counter (S1 §62 effect). -/
theorem releaseEff_nF (t : S3) (a : Nat) : (releaseEff t a).nF = t.nF := by
  delta releaseEff; rcases t.A[a]? with _ | y <;> rfl

/-- A kernel step viewed from a context does not decrease the frame counter (C2, C3). -/
theorem opStepC_nF_le {k : K} {op : KernelOp} {c : Nat} {s s' : SC}
    (h : opStepC k op c s (.ok s')) : s.nF ≤ s'.nF := by
  cases op
  case transfer src dst => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_of_eq rfl
  case depend q x => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_of_eq rfl
  case store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact Nat.le_of_eq (storeEff_nF (s.view c) a p).symm
  case enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_succ _
  case exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_of_eq rfl
  all_goals
    obtain ⟨o₃, hst, ho⟩ := h
    cases o₃ with
    | ok t =>
      cases ho
      have := (viewOp_FnF hst (fun e => by cases e) (fun _ _ e => by cases e)).2
      simp only [SC.set]; rw [this]; exact Nat.le_refl _
    | reject => cases ho
    | fail => cases ho

/-- The by-value transfers of C5 keep the frame counter (C5.2; S1 §63). -/
theorem transfersEff_nF (c : Nat) : ∀ (t : SC) (vs : List (Nat × Nat)), (transfersEff c t vs).nF = t.nF
  | _, [] => rfl
  | t, v :: vs => (transfersEff_nF c (transferEffC t c v.1 v.2) vs).trans rfl

/-- **A labelled step does not decrease the frame counter** (C3, C4–C8, C9–C12, C29–C33; S1 §49.1:
the counter only grows, by the entry of a frame). -/
theorem lstep_nF_le {ks : KShared} {L : MutexLayout} {lbl : Label}
    {st st' : SC × SyncReg × ArenaReg} (h : LStep ks L lbl st st') : st.1.nF ≤ st'.1.nF := by
  cases h with
  | kernel h => exact opStepC_nF_le h
  | spawn h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_succ _
  | terminate h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_of_eq rfl
  | join h => cases h; exact Nat.le_refl _
  | deriveSync h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact Nat.le_refl _
  | newMutex h => obtain ⟨-, -, rfl⟩ := h; exact Nat.le_refl _
  | acquire h => obtain ⟨-, _, -, -, -, rfl⟩ := h; exact Nat.le_refl _
  | @unlock s reg ar c i w h =>
    obtain ⟨-, _, _, -, -, -, -, -, -, rfl⟩ := h
    show s.nF ≤ (releaseEff (s.view c) _).nF
    rw [releaseEff_nF]; exact Nat.le_refl _
  | resetLock h => obtain ⟨-, _, -, -, -, -, -, rfl⟩ := h; exact Nat.le_refl _
  | @spawnVal s s' reg ar c ps ls vs h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    show s.nF ≤ (transfersEff c (spawnCreate s c ls) vs).nF
    rw [transfersEff_nF]; exact Nat.le_succ _
  | newArena h => obtain ⟨-, -, rfl⟩ := newArenaStepC_ok h; exact Nat.le_refl _
  | issue h =>
    obtain ⟨E, s₁, -, -, -, hsp, hsto, -⟩ := issueStepC_ok h
    exact Nat.le_trans (opStepC_nF_le hsp) (opStepC_nF_le hsto)
  | reset h =>
    obtain ⟨E, s₁, -, hd, hrl, -, -⟩ := resetStepC_ok (k := ks.toK) h
    exact Nat.le_trans (opStepC_nF_le hd) (opStepC_nF_le hrl)
  | readShared h => exact Nat.le_refl _
  | writeShared h => exact opStepC_nF_le (writeSharedC_ok_kernel h)
  | cas h =>
    rcases cas_ok_cases h with hk | e
    · exact opStepC_nF_le hk
    · rw [e]; exact Nat.le_refl _

/-- **Along a run of labelled steps the frame counter does not decrease** (C3; S1 §49.1). -/
theorem run_nF_mono {ks : KShared} {L : MutexLayout} {σ : Nat → SC × SyncReg × ArenaReg}
    {lbls : List Label} (h : ∀ i (hi : i < lbls.length), LStep ks L lbls[i] (σ i) (σ (i + 1)))
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ lbls.length) : (σ i).1.nF ≤ (σ j).1.nF := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega) (by omega)) (lstep_nF_le (h (i + d) (by omega)))

end Ern.ControlFlow.B7
