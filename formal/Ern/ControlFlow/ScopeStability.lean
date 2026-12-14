import Ern.ControlFlow.ScopeConc

/-!
# Scopes and concurrency: stability of the closing of a unit under other contexts

The stability question of B2.8.4 of the control flow design text: whether the preconditions of
`free` (Spec 1 §70) of a unit, in the view of its context, survive a successful kernel step of
another context that has no available authority touching the unit or its slot, and whose
`depend` steps take available anchors. The statement is `FreeStableOp`, operation by operation;
this module closes the operations that change no component read by those preconditions (`read`,
`write`, `writeShared`, `unpin`), and the library steps of the same kind (`join`, `newMutex`,
`resetLock`, `newArena`, `readShared`, the concurrent `writeShared`, `cas`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The holder is one of the places released with `p` (Spec 1 §70). -/
def HolderIn (s : SC) (p : Nat) : Holder → Prop
  | .place q => FreedPlace s.P p q
  | .frame _ => False

/-- Decidability of `HolderIn`. -/
instance (s : SC) (p : Nat) (h : Holder) : Decidable (HolderIn s p h) := by
  cases h <;> unfold HolderIn <;> infer_instance

/-- The authority `z` touches the places released with `p` (Spec 1 §70; B2.8.4): it covers one of
their leaves or is held by one of them. -/
def Touches (s : SC) (p z : Nat) : Prop :=
  OptP (s.A[z]?) (fun y => (∃ l ∈ y.footprint, FreedPlace s.P p l) ∨ HolderIn s p y.holder) False

/-- Decidability of `Touches`. -/
instance (s : SC) (p z : Nat) : Decidable (Touches s p z) := by
  unfold Touches; infer_instance

/-- No authority available to `c'` touches the places released with `p`, nor has an authority
that does in its origin chain (B2.8.4). -/
def UnitUntouched (s : SC) (c' p : Nat) : Prop :=
  ∀ x, Avail s c' x → ¬ Touches s p x ∧ ∀ z ∈ s.flat.ancs x, ¬ Touches s p z

/-- **Stability of the closing of a unit under a kernel step of another context** (B2.8.4; Spec 1
§60–§75). Let `FreePre k (s.view c) u auth` hold, `c' ≠ c`, and let `c'` take a successful step of
the kernel operation `op` from `s` to `s'`. Suppose (G1) no authority available to `c'` touches the
unit `u` or has an authority that does in its origin chain; (G2) the same for the slot `sl` of
`u`; (G3) if `op` is `depend q x`, then `x` is available to `c'`. Then
`FreePre k (s'.view c) u auth`. -/
def FreeStableOp (k : K) (op : KernelOp) : Prop :=
  ∀ (s s' : SC) (c c' u auth sl : Nat), c' ≠ c → FreePre k (s.view c) u auth →
    OptP (s.P[u]?) (fun pl => pl.owner = .place sl) False →
    UnitUntouched s c' u → UnitUntouched s c' sl → (∀ q x, op = .depend q x → Avail s c' x) →
    opStepC k op c' s (.ok s') → FreePre k (s'.view c) u auth

/-- A `read` of a context leaves the state unchanged (Spec 1 §66; C2): the closing of a unit stays
enabled, for any context. -/
theorem freePre_read {k : K} {a : Nat} {ls : List Nat} {s s' : SC} {c c' u auth : Nat}
    (hst : opStepC k (.read a ls) c' s (.ok s')) (hpre : FreePre k (s.view c) u auth) :
    FreePre k (s'.view c) u auth := by
  obtain ⟨o₃, ho, he⟩ := hst
  cases ho with
  | ok _ => cases he; exact hpre
  | reject _ => cases he

/-- Stability of the closing of a unit under a `read` of another context (B2.8.4; Spec 1 §66). -/
theorem freeStable_read (k : K) (a : Nat) (ls : List Nat) : FreeStableOp k (.read a ls) :=
  fun _ _ _ _ _ _ _ _ hpre _ _ _ _ hst => freePre_read hst hpre

section
variable {t : S3} {I' : Nat → InitSt} {ps : List PinOb}

/-- `ExercisableAt` (Spec 1 §43) does not read the initialization states nor the pin obligations. -/
theorem exAt_IP {a : Nat} {m : Mode} (h : t.ExercisableAt a m) :
    ({ t with I := I', pins := ps } : S3).ExercisableAt a m := by
  induction h with
  | base h1 h2 h3 h4 => exact .base h1 h2 h3 h4
  | held h1 h2 h3 h4 _ h6 ih => exact .held h1 h2 h3 h4 ih h6

/-- `Usable` (Spec 1 §40) does not read the initialization states nor the pin obligations. -/
theorem usable_IP {q : Nat} : ({ t with I := I', pins := ps } : S3).Usable q ↔ t.Usable q := by
  constructor
  · intro h
    induction h with
    | frame h1 h2 h3 h4 => exact .frame h1 h2 h3 h4
    | place h1 h2 h3 _ ih => exact .place h1 h2 h3 ih
  · intro h
    induction h with
    | frame h1 h2 h3 h4 => exact .frame h1 h2 h3 h4
    | place h1 h2 h3 _ ih => exact .place h1 h2 h3 ih

/-- `HolderLive` (Spec 1 §49.8) does not read the initialization states nor the pin obligations. -/
theorem holderLive_IP {h : Holder} :
    HolderLive ({ t with I := I', pins := ps } : S3) h ↔ HolderLive t h := by
  cases h with
  | frame f => exact Iff.rfl
  | place p => exact usable_IP

/-- The effect of `free` before cleanup (Spec 1 §70) commutes with a change of the initialization
states and of the pin obligations. -/
theorem freeS_IP (p : Nat) :
    freeS ({ t with I := I', pins := ps } : S3) p = { freeS t p with I := I', pins := ps } := rfl

/-- The release of authorities whose holder died (Spec 1 §69, §70) does not read the initialization
states nor the pin obligations. -/
theorem cleanup_A_IP (x : S3) :
    (cleanup ({ x with I := I', pins := ps } : S3)).A = (cleanup x).A := by
  unfold cleanup
  exact List.map_congr_left fun y _ => by simp only [holderLive_IP]

/-- `Usable` after the effect of `free` (Spec 1 §40, §70), under a change of the initialization states
and of the pin obligations. -/
theorem usableFree_IP {p q : Nat} :
    (freeS ({ t with I := I', pins := ps } : S3) p).Usable q ↔ (freeS t p).Usable q :=
  usable_IP (t := freeS t p)

/-- `HolderLive` after the effect of `free` (Spec 1 §49.8, §70), under a change of the initialization
states and of the pin obligations. -/
theorem holderLiveFree_IP {p : Nat} {h : Holder} :
    HolderLive (freeS ({ t with I := I', pins := ps } : S3) p) h ↔ HolderLive (freeS t p) h :=
  holderLive_IP (t := freeS t p)

/-- Activity after the effect of `free` (Spec 1 §42, §70) does not read the initialization states nor
the pin obligations. -/
theorem freeEffActive_IP (p a : Nat) :
    (freeEff ({ t with I := I', pins := ps } : S3) p).Active a ↔ (freeEff t p).Active a := by
  unfold freeEff
  rw [freeS_IP]
  show (∃ y, (cleanup ({ freeS t p with I := I', pins := ps } : S3)).A[a]? = some y ∧ _) ↔ _
  rw [cleanup_A_IP]
  exact Iff.rfl

/-- The leaves released by `free` (Spec 1 §70.3, §70.4) do not depend on the initialization states nor
on the pin obligations. -/
theorem freedLeaf_IP (p l : Nat) :
    FreedLeaf ({ t with I := I', pins := ps } : S3) p l ↔ FreedLeaf t p l := by
  unfold FreedLeaf
  rw [usable_IP, usableFree_IP]

/-- The access condition of `free` (Spec 1 §70.3) does not read the initialization states nor the pin
obligations. -/
theorem freeAccessOK_IP {p j : Nat} (h : FreeAccessOK t p j) :
    FreeAccessOK ({ t with I := I', pins := ps } : S3) p j := by
  unfold FreeAccessOK at h ⊢
  show OptP (t.A[j]?) _ True
  cases hz : t.A[j]? with
  | none => trivial
  | some y =>
    simp only [OptP, hz] at h ⊢
    intro ha ho ⟨l, hl, hf⟩
    rw [holderLiveFree_IP]
    exact h ha ho ⟨l, hl, (freedLeaf_IP p l).1 hf⟩

/-- The anchor condition of `free` (Spec 1 §70.3) does not read the initialization states nor the pin
obligations. -/
theorem freeAnchorOK_IP {p x : Nat} (h : FreeAnchorOK t p x) :
    FreeAnchorOK ({ t with I := I', pins := ps } : S3) p x := by
  unfold FreeAnchorOK at h ⊢
  show OptP (t.A[x]?) _ True
  cases hz : t.A[x]? with
  | none => trivial
  | some y =>
    simp only [OptP, hz] at h ⊢
    rw [holderLiveFree_IP]
    exact h

/-- The preconditions of `free` (Spec 1 §70) hold on a state that differs only in its initialization
states and its pin obligations, provided no released leaf is pinned there (§70.4). -/
theorem freePre_IP {k : K} {u auth : Nat} (h : FreePre k t u auth)
    (hp : ∀ l ∈ List.range t.P.length, FreedLeaf t u l →
      ({ t with I := I', pins := ps } : S3).pin l = false) :
    FreePre k ({ t with I := I', pins := ps } : S3) u auth := by
  obtain ⟨g, hg, ⟨hg1, hg2, hg3⟩, hj⟩ := h.access
  obtain ⟨a, ha, he, hf⟩ := h.right
  refine ⟨h.ownedRoot, h.deallocable, h.freeCompat, ⟨a, ha, exAt_IP he, hf⟩,
    ⟨g, hg, ⟨hg1, exAt_IP hg2, hg3⟩, fun j hj' => (hj j hj').imp id freeAccessOK_IP⟩, ?_, ?_, ?_⟩
  · intro a ha j hj ha' hn hanc hj''
    exact h.keptDesc a ha j hj ha' (fun h' => hn ((freeEffActive_IP u a).2 h')) hanc
      ((freeEffActive_IP u j).1 hj'')
  · intro q hq hu x hx
    rw [usableFree_IP] at hu
    exact freeAnchorOK_IP (h.anchors q hq hu x hx)
  · intro l hl hf
    have hf' := (freedLeaf_IP u l).1 hf
    exact ⟨hp l hl hf', (h.notPinned l hl hf').2⟩

end


/-- `unpin` (Spec 1 §75) pins no leaf that was not pinned. -/
theorem pin_unpin (ps : List PinOb) (o l : Nat)
    (h : ps.any (fun ob => ob.active && ob.leaves.contains l) = false) :
    (ps.modify o fun ob => { ob with active := false }).any
      (fun ob => ob.active && ob.leaves.contains l) = false := by
  induction ps generalizing o with
  | nil => cases o <;> rfl
  | cons a ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    cases o with
    | zero => show ((false && _) || ps.any _) = false; rw [h.2]; rfl
    | succ n =>
      show ((a.active && a.leaves.contains l) ||
        (ps.modify n fun ob => { ob with active := false }).any
          (fun ob => ob.active && ob.leaves.contains l)) = false
      rw [h.1, ih n h.2]; rfl

/-- A `write` of a context changes only the initialization states (Spec 1 §67; C2), which the
preconditions of `free` do not read: the closing of a unit stays enabled, for any context. -/
theorem freePre_write {k : K} {a : Nat} {ls : List Nat} {s s' : SC} {c c' u auth : Nat}
    (hst : opStepC k (.write a ls) c' s (.ok s')) (hpre : FreePre k (s.view c) u auth) :
    FreePre k (s'.view c) u auth := by
  obtain ⟨o₃, ho, he⟩ := hst
  cases ho with
  | ok _ => cases he; exact freePre_IP hpre fun l hl hf => (hpre.notPinned l hl hf).1
  | reject _ => cases he

/-- Stability of the closing of a unit under a `write` of another context (B2.8.4; Spec 1 §67). -/
theorem freeStable_write (k : K) (a : Nat) (ls : List Nat) : FreeStableOp k (.write a ls) :=
  fun _ _ _ _ _ _ _ _ hpre _ _ _ _ hst => freePre_write hst hpre

/-- A `writeShared` of a context changes only the initialization states (Spec 1 §68; C2): the
closing of a unit stays enabled, for any context. -/
theorem freePre_writeShared {k : K} {a : Nat} {ls : List Nat} {s s' : SC} {c c' u auth : Nat}
    (hst : opStepC k (.writeShared a ls) c' s (.ok s')) (hpre : FreePre k (s.view c) u auth) :
    FreePre k (s'.view c) u auth := by
  obtain ⟨o₃, ho, he⟩ := hst
  cases ho with
  | ok _ => cases he; exact freePre_IP hpre fun l hl hf => (hpre.notPinned l hl hf).1
  | reject _ => cases he

/-- Stability of the closing of a unit under a `writeShared` of another context (B2.8.4; Spec 1
§68). -/
theorem freeStable_writeShared (k : K) (a : Nat) (ls : List Nat) :
    FreeStableOp k (.writeShared a ls) :=
  fun _ _ _ _ _ _ _ _ hpre _ _ _ _ hst => freePre_writeShared hst hpre

/-- An `unpin` of a context ends a pin obligation (Spec 1 §75; C2), and pins no leaf: the closing of
a unit stays enabled, for any context. -/
theorem freePre_unpin {k : K} {o : Nat} {s s' : SC} {c c' u auth : Nat}
    (hst : opStepC k (.unpin o) c' s (.ok s')) (hpre : FreePre k (s.view c) u auth) :
    FreePre k (s'.view c) u auth := by
  obtain ⟨o₃, ho, he⟩ := hst
  cases ho with
  | ok _ =>
    cases he
    exact freePre_IP hpre fun l hl hf => pin_unpin _ o l (hpre.notPinned l hl hf).1
  | reject _ => cases he

/-- Stability of the closing of a unit under an `unpin` of another context (B2.8.4; Spec 1 §75). -/
theorem freeStable_unpin (k : K) (o : Nat) : FreeStableOp k (.unpin o) :=
  fun _ _ _ _ _ _ _ _ hpre _ _ _ _ hst => freePre_unpin hst hpre

section
variable {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth : Nat}

/-- A `join` (C8) leaves the state unchanged: the closing of a unit stays enabled, for any context. -/
theorem freeStable_join {c' d : Nat} (h : LStep ks L (.join c' d) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | join hj => cases hj; exact hpre

/-- A `newMutex` (C13) changes only the synchronization registry: the closing of a unit stays
enabled, for any context. -/
theorem freeStable_newMutex {c' g : Nat} (h : LStep ks L (.newMutex c' g) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | newMutex hn => obtain ⟨_, rfl⟩ := hn; exact hpre

/-- A `resetLock` (C18) changes only the synchronization registry: the closing of a unit stays
enabled, for any context. -/
theorem freeStable_resetLock {c' i : Nat} (h : LStep ks L (.resetLock c' i) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | resetLock hr => obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; exact hpre

/-- A `newArena` (Spec 1 §76) changes only the arena registry: the closing of a unit stays enabled,
for any context. -/
theorem freeStable_newArena {c' sto i : Nat} (h : LStep ks L (.newArena c' sto i) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | newArena hn => cases hn with | ok _ => exact hpre

/-- A `readShared` (C37) leaves the state unchanged: the closing of a unit stays enabled, for any
context. -/
theorem freeStable_readShared {c' a l v : Nat} {order : MemOrder}
    (h : LStep ks L (.readShared c' a l order v) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | readShared _ => exact hpre

/-- A concurrent `writeShared` (C35, C38, C39) changes only the initialization states: the closing
of a unit stays enabled, for any context. -/
theorem freeStable_writeSharedC {c' a : Nat} {region : List Nat} {order : Option MemOrder}
    {kind : WriteKind} (h : LStep ks L (.writeShared c' a region order kind) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | writeShared hw =>
    cases hw with
    | ok _ => exact freePre_IP hpre fun l hl hf => (hpre.notPinned l hl hf).1

/-- A compare-and-exchange (C39, C40) is a concurrent `writeShared` or a `readShared`: the closing of
a unit stays enabled, for any context. -/
theorem freeStable_cas {c' a l : Nat} {succ fail : MemOrder} {br : CasBranch}
    (h : LStep ks L (.cas c' a l succ fail br) st st')
    (hpre : FreePre ks.toK (st.1.view c) u auth) : FreePre ks.toK (st'.1.view c) u auth := by
  cases h with
  | cas hc =>
    rcases hc with ⟨_, he⟩ | ⟨_, hb⟩
    · cases he
    · cases br with
      | success v =>
        cases hb with
        | ok _ => exact freePre_IP hpre fun l hl hf => (hpre.notPinned l hl hf).1
      | failure v => cases hb with | ok _ => exact hpre

end

end Ern.ControlFlow
