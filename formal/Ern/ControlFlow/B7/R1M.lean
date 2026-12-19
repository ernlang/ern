import Ern.ConcurrencyModel.SpawnValue
import Ern.ConcurrencyModel.Capability

/-!
# B7 — R1-M, the move of an owner under a foreign derivative (B7.33, B7.2.4)

The discipline check R1-M, read on the real state at each transfer (B7.33): the closure of the
storage owned by the transferred part, and the refusal, when the destination frame is neither the
frame of the source nor one of its ancestors, of an active derived authority held by a frame of
another context covering a leaf of that storage; for C5, also after the cessions, of such an
authority kept by a frame of the creator over the carried storage. It is a check of the discipline
level, not a precondition of the base: the base accepts the moves it refuses.

* `ownsF`, `owned`: the owned closure of a part, following the owner links (S1 §40).
* `ownedLeaves`: the leaves of the owned storage that are not parts of the value itself.
* `ForeignOver`, `r1mAt`: the transfer-time check; `KeptOver`: the post-cession clause of C5.
* `r1mSpawnVal`: the check of a C5 request, transfer by transfer on the states of the phase
  Transfer, then on its final state.
* `r1m_reads_activity`: R1-M reads activity, not effective modes.

Not established here: that the closure is the set of places whose frame changes under the
transfer (checked per instance).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The place `q` is owned by a part of `src` within `k` owner links (S1 §40; B7.33): `q` is a
part of `src`, or its owner is a place owned by a part of `src`. -/
def ownsF (P : List Place) (src : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, q =>
    decide (partOf P q src) ||
      match P[q]? with
      | some pl => match pl.owner with
        | .place o => ownsF P src k o
        | .frame _ => false
      | none => false

/-- The owned closure of `src` (B7.33): within `|P| + 1` owner links. -/
def owned (P : List Place) (src q : Nat) : Bool := ownsF P src (P.length + 1) q

/-- The leaves of the storage owned by `src` that are not parts of `src` (B7.33: the exception
of Spec 1 §63.4 holds on the footprint of the source only). -/
def ownedLeaves (s : S3) (src : Nat) : List Nat :=
  (List.range s.P.length).filter fun l =>
    decide (isLeaf s.P l) && owned s.P src l && !decide (partOf s.P l src)

/-- The frame holding an authority, if a frame holds it (S1 §42). -/
def frameHolder (y : Authority) : Option Nat :=
  match y.holder with
  | .frame f => some f
  | .place _ => none

/-- An active derived authority held by a live frame outside the stack of `c` covers a leaf of `ls`
(B7.33: frames of another context, suspended frames included). -/
def ForeignOver (s : SC) (c : Nat) (ls : List Nat) : Prop :=
  ∃ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun y => y.active = true ∧ y.origin ≠ none ∧
    OptP (frameHolder y) (fun f => f ∈ s.frames ∧ f ∉ s.stk c) False ∧ ∃ l ∈ y.footprint, l ∈ ls)
    False

instance (s : SC) (c : Nat) (ls : List Nat) : Decidable (ForeignOver s c ls) := by
  unfold ForeignOver; infer_instance

/-- An active derived authority held by a frame of the stack of `c` covers a leaf of `ls` (B7.33:
the creator keeps a derivative over the carried storage). -/
def KeptOver (s : SC) (c : Nat) (ls : List Nat) : Prop :=
  ∃ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun y => y.active = true ∧ y.origin ≠ none ∧
    OptP (frameHolder y) (fun f => f ∈ s.stk c) False ∧ ∃ l ∈ y.footprint, l ∈ ls) False

instance (s : SC) (c : Nat) (ls : List Nat) : Decidable (KeptOver s c ls) := by
  unfold KeptOver; infer_instance

/-- **R1-M at one transfer** (B7.33): the transfer of `src` executed by `c` towards the frame `fd`
passes when `fd` is the frame of `src` or one of its ancestors, or when no active derived authority
held by a frame of another context covers a leaf of the storage owned by `src`. -/
def r1mAt (s : SC) (c src fd : Nat) : Prop :=
  OptP (s.flat.pframe src) (fun fs => s.ancestorC fd fs) False ∨
    ¬ ForeignOver s c (ownedLeaves s.flat src)

instance (s : SC) (c src fd : Nat) : Decidable (r1mAt s c src fd) := by
  unfold r1mAt; infer_instance

/-- The transfer-time checks of a C5 request, on the states of its phase Transfer (C5.2). -/
def r1mTransfers (c fd : Nat) : SC → List (Nat × Nat) → Prop
  | _, [] => True
  | t, v :: vs => r1mAt t c v.1 fd ∧ r1mTransfers c fd (transferEffC t c v.1 v.2) vs

instance (c fd : Nat) : ∀ (t : SC) (vs : List (Nat × Nat)), Decidable (r1mTransfers c fd t vs)
  | _, [] => isTrue trivial
  | t, v :: vs =>
    have : Decidable (r1mTransfers c fd (transferEffC t c v.1 v.2) vs) :=
      instDecidableR1mTransfers c fd _ vs
    inferInstanceAs (Decidable (_ ∧ _))

/-- **R1-M of a C5 request** (B7.33, B7.2.4): every transfer passes `r1mAt` towards the new frame
on the state at its start; after the cessions, in the state that C5 produces, no frame of the
creator keeps an active derived authority over the storage owned by a destination. -/
def r1mSpawnVal (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Prop :=
  r1mTransfers c s.nF (spawnCreate s c ls) vs ∧
    ∀ v ∈ vs, ¬ KeptOver (spawnValEff s c ps ls vs) c (ownedLeaves (spawnValEff s c ps ls vs).flat v.2)

instance (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Decidable (r1mSpawnVal s c ps ls vs) := by
  unfold r1mSpawnVal; infer_instance

/-- **The entry test of R1-A.1 on a concrete state** (B7.2.2): every pair `(l, m)` of the entry
summary is allowed by the capability (C43) of the new context `c` in the state `s`, with the
registry `reg`. A decidable test on a finite state; it is not the static analysis of the plan. -/
def R1A1At (s : SC) (reg : SyncReg) (c : Nat) (needs : List (Nat × Mode)) : Prop :=
  ∀ x ∈ needs, Allows (cap s reg c x.1) x.2

instance (s : SC) (reg : SyncReg) (c : Nat) (needs : List (Nat × Mode)) :
    Decidable (R1A1At s reg c needs) := by
  unfold R1A1At; infer_instance

/-- **R1-M reads activity, not effective modes** (B7.33 (iii)): two states that differ only by the
modes of their authorities, same activity, origins, holders and footprints, get the same verdict
of `ForeignOver`. -/
theorem r1m_reads_activity (s t : SC) (c : Nat) (ls : List Nat) (hl : s.A.length = t.A.length)
    (hf : s.frames = t.frames) (hk : s.stk c = t.stk c)
    (hA : ∀ (j : Nat) (y : Authority), s.A[j]? = some y → ∃ z : Authority, t.A[j]? = some z ∧ z.active = y.active ∧
      z.origin = y.origin ∧ z.holder = y.holder ∧ z.footprint = y.footprint)
    (h : ForeignOver s c ls) : ForeignOver t c ls := by
  obtain ⟨j, hj, hy⟩ := h
  refine ⟨j, hl ▸ hj, ?_⟩
  cases hs : s.A[j]? with
  | none => rw [hs] at hy; exact hy.elim
  | some y =>
    rw [hs] at hy
    obtain ⟨z, hz, ha, ho, hh, hfp⟩ := hA j y hs
    rw [hz]
    obtain ⟨h1, h2, h3, l, hl', hl''⟩ := hy
    refine ⟨ha ▸ h1, ho ▸ h2, ?_, l, hfp ▸ hl', hl''⟩
    unfold frameHolder at h3 ⊢
    rw [hh]
    split at h3
    · exact ⟨hf ▸ h3.1, hk ▸ h3.2⟩
    · exact h3.elim

end Ern.ControlFlow.B7
