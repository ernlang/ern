import Ern.ControlFlow.B5.Release
import Ern.ControlFlow.B4.Observe

/-!
# B5 — witness base: projections of the kernel runner

Witness-side tools of block B5 of the control flow design text (errors, cleanup and abnormal
termination). They read the corpus executor (`Ern.Corpus.Runner`) from the initial library state
with the test contract `Ern.ControlFlow.B2.Lot14.kB`, and project the reached kernel state (S1 §46,
§47, §57). A projection is `none` when the run stops; a verdict is read with `Ern.ControlFlow.B4.obs`
(longest accepted prefix, then the verdict of the next step, S1 §58).

No module of general statements of B5 imports this module.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14

/-- The kernel state reached by a run from the initial library state, `none` if a step is not
`ok` (S1 §47, §58). -/
def kst (os : List Op) : Option S3 := (lrun kB (LState.init []) os).map (·.kern)

/-- Activity of the authority `a` after the run (S1 §57). -/
def act (os : List Op) (a : Nat) : Option Bool := ((kst os).bind (fun s => s.A[a]?)).map (·.active)

/-- Activity of the first eight authorities. -/
def acts (os : List Op) : List (Option Bool) := (List.range 8).map (act os)

/-- Initialisation state of the leaf `l` after the run (S1 §57). -/
def ini (os : List Op) (l : Nat) : Option InitSt := (kst os).map (fun s => s.I l)

/-- Initialisation of the first five leaves. -/
def inis (os : List Op) : List (Option InitSt) := (List.range 5).map (ini os)

/-- Anchors of the place `q` after the run (S1 §57). -/
def dep (os : List Op) (q : Nat) : Option (List Nat) := (kst os).map (fun s => s.D q)

/-- Holder of the authority `a` after the run (S1 §57). -/
def hold (os : List Op) (a : Nat) : Option Holder := ((kst os).bind (fun s => s.A[a]?)).map (·.holder)

/-- Caller with four locals; `0` and `1` are `Init`, `2` and `3` are free. -/
def pre : List Op := [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 1 [1]]

/-- Boolean reading of `FrameHeld` (S1 §57: the holder of an existing entry is a frame). -/
def frameHeldB (s : S3) (a : Nat) : Bool :=
  match s.A[a]? with
  | some x => match x.holder with
    | .frame _ => true
    | _ => false
  | none => false

theorem frameHeld_of_B {s : S3} {a : Nat} (h : frameHeldB s a = true) : FrameHeld s a := by
  unfold frameHeldB at h
  split at h
  · rename_i x hx
    split at h
    · rename_i f hf
      exact ⟨x, f, hx, hf⟩
    · cases h
  · cases h

theorem not_frameHeld_of_B {s : S3} {a : Nat} (h : frameHeldB s a = false) : ¬ FrameHeld s a := by
  rintro ⟨x, f, hx, hf⟩
  unfold frameHeldB at h
  rw [hx] at h
  simp only [hf] at h
  cases h

/-- Boolean reading of `ReleasableList` (B5.5.3, S1 §62.1–§62.4). -/
def releasableB (s : S3) (l : List Nat) : Bool :=
  decide l.Nodup && l.all (frameHeldB s) && l.all (fun a => decide (ReleasePre s a))

theorem releasable_of_B {s : S3} {l : List Nat} (h : releasableB s l = true) : ReleasableList s l := by
  unfold releasableB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hh⟩, hp⟩ := h
  exact ⟨hn, fun a ha => frameHeld_of_B (hh a ha), fun a ha => hp a ha⟩

/-- A computed check on the state reached by a run yields that state. -/
theorem of_kst {os : List Op} {p : S3 → Bool} (h : (kst os).map p = some true) :
    ∃ s, kst os = some s ∧ p s = true := by
  cases hk : kst os with
  | none => rw [hk] at h; cases h
  | some s => rw [hk] at h; exact ⟨s, rfl, Option.some.inj h⟩

end Ern.ControlFlow.B5.W
