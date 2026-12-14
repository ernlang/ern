import Ern.ControlFlow.UnitDefs

/-!
# Scopes with automatic storage: the kernel facts of the storage operations

General statements on the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`, on
which the automatic storage of scopes of block B2 of the control flow design text rests
(B2.1.3, B2.1.4, B2.1.5, B2.2.2, B2.8.3). The kernel is used as it is: the statements read the
relations `AllocStep` (§71), `EndUseStep` (§69), `FreePre` (§70), `StoreStep` (§65) and `KStep`
(§57).

* `alloc_ok_facts` (§71): an `ok` allocation leaves the former leaves unchanged, appends fresh
  usable places with `Uninit` leaves, a single new `OwnedRoot` owned by the owner, and one root
  `Modify` authority without origin held by the owner, whose footprint is the new leaves.
* `endUse_ok_effects` (§69): an `ok` end of use leaves the place usable with `Uninit` leaves,
  kills the storage it owns and makes inactive the authorities held within it, whatever the
  initialization state of its leaves. Usability of the place needs `WF3` (§49), a named premise.
* `freePre_right` (§70.3): the preconditions of `free` include exercisable `Modify` over the
  whole unit.
* `store_anchor` (§65): an `ok` `store` adds the stored authority, and only it, to the anchors of
  its target; it has an origin, so it is a root of no place (`IsRootOf`, §69.3).
* `kstep_ids` (§38, §40, §57): a kernel step keeps the identities of places and their death.
* `alloc_root_fresh` (§71): the root created by an `ok` allocation is a fresh identity.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree

/-! ## O14 `alloc` (§71) -/

/-- Every new place of an allocation is a part of its single root (§71.1: the parent of an element
is an earlier element and exactly one element has no parent). -/
theorem alloc_new_partOf_root {k : K} {s : S3} {pr ow : Nat} {ls : LocalShape}
    (hst : AllocStatic k s pr ow ls) :
    ∀ n q, q < n → s.P.length ≤ q → q < s.P.length + ls.length →
      partOf (allocP s ow ls) q s.P.length
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, q, hqn, hge, hlt => by
    have hql : q < (allocP s ow ls).length := by rw [Alloc.allocP_len]; exact hlt
    cases hpo : parentOf (allocP s ow ls) q with
    | none => exact ⟨hql, .inl (Alloc.root_unique_new hst hge ⟨hql, hpo⟩)⟩
    | some r =>
      obtain ⟨hr, hrq⟩ := Alloc.parentOf_ge hst.shapeOK hge hpo
      obtain ⟨-, ih⟩ := alloc_new_partOf_root hst n r (by omega) hr (by omega)
      refine ⟨hql, .inr ?_⟩
      rw [chain_cons hpo hrq]
      rcases ih with h | h
      · exact List.mem_cons.2 (.inl h.symm)
      · exact List.mem_cons_of_mem _ h

/-- **Allocation and owner** (§71, `ok` outcome). After `AllocStep k pr ow ls s (.ok s')`:
* the leaves of the former places keep their initialization state, those of `ow` included;
* the new places are the indices from `s.P.length` on, usable, with `Uninit` leaves;
* the place `s.P.length` is an `OwnedRoot` owned by `.place ow`, and it is the only new place
  without structural parent;
* the authorities are those of `s` followed by one root `Modify` authority, active, without
  origin, held by `.place ow`, whose footprint is the footprint of the new root;
* that footprint is exactly the new leaves. -/
theorem alloc_ok_facts {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3}
    (h : AllocStep k pr ow ls s (.ok s')) :
    (∀ l < s.P.length, s'.I l = s.I l) ∧
    s'.P.length = s.P.length + ls.length ∧
    (∀ q, s.P.length ≤ q → q < s'.P.length →
      s'.Usable q ∧ ∀ l ∈ footprint s'.P q, s'.I l = .uninit) ∧
    OwnedRoot s' s.P.length ∧ OptP (s'.P[s.P.length]?) (fun pl => pl.owner = .place ow) False ∧
    (∀ r, s.P.length ≤ r → r < s'.P.length → parentOf s'.P r = none → r = s.P.length) ∧
    s'.A = s.A ++ [⟨.modify, none, footprint s'.P s.P.length, .place ow, true⟩] ∧
    (∀ l, l ∈ footprint s'.P s.P.length ↔
      s.P.length ≤ l ∧ l < s'.P.length ∧ isLeaf s'.P l) := by
  cases h with
  | ok hst _ =>
    have hP : (allocEff s ow ls).P = allocP s ow ls := rfl
    have hlen : (allocEff s ow ls).P.length = s.P.length + ls.length := Alloc.allocP_len s ow ls
    have hI : ∀ l, (allocEff s ow ls).I l = if s.P.length ≤ l then .uninit else s.I l :=
      fun _ => rfl
    refine ⟨fun l hl => by rw [hI]; simp only [Nat.not_le.2 hl, ↓reduceIte], hlen,
      fun q hq hq' => ⟨Alloc.usable_new hst.ownerUsable hq (by rw [← hlen]; exact hq'),
        fun l hl => ?_⟩, ?_, ?_, fun r hr hr' hpo => ?_, Alloc.allocEff_A hst, fun l => ?_⟩
    · obtain ⟨-, -, -, hlq | hlq⟩ := mem_footprint.1 hl
      · rw [hI]; simp only [show s.P.length ≤ l by omega, ↓reduceIte]
      · have := chain_lt hlq
        rw [hI]; simp only [show s.P.length ≤ l by omega, ↓reduceIte]
    · unfold OwnedRoot; rw [hP, Alloc.allocP_root hst]; exact ⟨rfl, rfl⟩
    · rw [hP, Alloc.allocP_root hst]; rfl
    · exact Alloc.root_unique_new hst hr ⟨by rw [hP] at hr'; exact hr', hpo⟩
    · rw [hP]
      constructor
      · intro hl
        obtain ⟨hl₁, hl₂, -⟩ := mem_footprint.1 hl
        exact ⟨Alloc.fp_new_ge hl, by rw [← hP]; exact hl₁, hl₂⟩
      · rintro ⟨hl₁, hl₂, hl₃⟩
        rw [← hP] at hl₂
        rw [hlen] at hl₂
        exact mem_footprint.2 ⟨by rw [Alloc.allocP_len]; exact hl₂, hl₃,
          alloc_new_partOf_root hst (l + 1) l (Nat.lt_succ_self l) hl₁ hl₂⟩

/-- The root created by an `ok` allocation (§71) is a fresh identity: it is `s.P.length`, an
index no place of `s` has. -/
theorem alloc_root_fresh {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3}
    (h : AllocStep k pr ow ls s (.ok s')) :
    OwnedRoot s' s.P.length ∧ ¬ s.P.length < s.P.length ∧
      ∀ r, s.P.length ≤ r → r < s'.P.length → parentOf s'.P r = none → r = s.P.length :=
  have h' := alloc_ok_facts h
  ⟨h'.2.2.2.1, Nat.lt_irrefl _, h'.2.2.2.2.2.1⟩

/-! ## O12 `endUse` (§69) -/

/-- **End of use: effects, without an initialization condition** (§69, `ok` effect). After
`EndUseStep k p s (.ok s')`, under `WF3` (§49): `p` is usable, its leaves are `Uninit`; every
place owned by `p`, transitively, is dead and not usable; every authority held within `p` is
inactive. The preconditions read no initialization state. -/
theorem endUse_ok_effects {k : K} {p : Nat} {s s' : S3} (hw : WF3 s)
    (h : EndUseStep k p s (.ok s')) :
    s'.Usable p ∧ (∀ l ∈ footprint s.P p, s'.I l = .uninit) ∧
    (∀ q, OwnedIn s.P p q → s'.dead q = true ∧ ¬ s'.Usable q) ∧
    (∀ (j : Nat) (y : Authority), s'.A[j]? = some y → heldIn s.P p y.holder → y.active = false) := by
  refine ⟨?_, endUse_uninit h, fun q hq => endUse_owned_dead h hq, ?_⟩
  · obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have hp := hpre.usable
    refine (cleanup_usable _ p).2 ?_
    suffices ∀ q, s.Usable q → (q = p ∨ Above s.P p q) → (endUseS s p).Usable q from
      this p hp (.inl rfl)
    intro q hq
    induction hq with
    | frame hpl hd ho hf =>
      intro hc
      have hn := not_ownedIn_chain hw hp hc
      exact .frame hpl (by simp [endUseS, hd, hn]) ho hf
    | place hpl hd ho _ ih =>
      intro hc
      have hn := not_ownedIn_chain hw hp hc
      refine .place hpl (by simp [endUseS, hd, hn]) ho (ih ?_)
      rcases hc with rfl | hc
      · exact .inr (.owner hpl ho)
      · exact .inr (hc.trans (.owner hpl ho))
  · obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    intro j y hy hh
    cases ha : y.active with
    | false => rfl
    | true => exact absurd hh (EndFree.endUse_active hy ha).2.1

/-! ## O13 `free` (§70.3) -/

/-- **O13 needs the right over the whole unit** (§70.3): the preconditions of `free u auth`
include exercisable `Modify` over `u`, hence an effective `Modify` on every leaf of the unit. -/
theorem freePre_right {k : K} {s : S3} {u auth : Nat} (h : FreePre k s u auth) :
    HasRight s .modify u :=
  h.right

/-! ## O8 `store` (§65) -/

/-- **A stored authority is an anchor of its target, and only it** (§65, `ok` effect). After
`StoreStep a p s (.ok s')`: `D p` is `D p` followed by `a`, every other `D q` is unchanged, and
the authority `a` has an origin, before and after the step, so it is the root of no place
(`IsRootOf`, §69.3). -/
theorem store_anchor {a p : Nat} {s s' : S3} (h : StoreStep a p s (.ok s')) :
    s'.D p = s.D p ++ [a] ∧ (∀ q, q ≠ p → s'.D q = s.D q) ∧
    ∃ y, s.A[a]? = some y ∧ y.origin ≠ none ∧
      ∀ y', s'.A[a]? = some y' → y'.origin ≠ none ∧ ∀ q, ¬ IsRootOf s' q y' := by
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  have hd := hpre.derivedHeld
  cases hy : s.A[a]? with
  | none => rw [hy] at hd; exact absurd hd id
  | some y =>
    rw [hy] at hd
    simp only [OptP] at hd
    have hlt : a < s.A.length := lt_of_getElem? hy
    have hA : (storeEff s a p).A[a]? = some { y with holder := .place p } := by
      simp only [storeEff, hy]; exact List.getElem?_set_self hlt
    refine ⟨by simp [storeEff, hy], fun q hq => by simp [storeEff, hy, hq], y, rfl, hd.2.1,
      fun y' hy' => ?_⟩
    rw [hA] at hy'
    cases hy'
    exact ⟨hd.2.1, fun q hr => hd.2.1 hr.1⟩

/-! ## Identities (§38, §40, §57) -/

/-- **Identities** (§38, §40, §57). A kernel step keeps the identities of places: the list of
places does not shrink, and a dead place stays dead. -/
theorem kstep_ids {k : K} {s s' : S3} (h : KStep k s s') :
    s.P.length ≤ s'.P.length ∧ ∀ q < s.P.length, s.dead q = true → s'.dead q = true := by
  cases h with
  | derive h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | split h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | @release a h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold releaseEff
    split
    · exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
    · exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | @transfer src dst h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨by rw [transfer_len]; exact Nat.le_refl _, fun _ _ hd => hd⟩
  | depend h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | @enter ps ls h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    refine ⟨?_, fun q hq hd => ?_⟩
    · show s.P.length ≤ (enterP s ls).length
      simp [enterP, shapeP]
    · show (if s.P.length ≤ q then false else s.dead q) = true
      simp only [Nat.not_le.2 hq, ↓reduceIte]; exact hd
  | exit h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | read h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | write h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | writeShared h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | pin h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | unpin h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
  | endUse h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨Nat.le_refl _, fun q _ hd => by simp [endUseEff, cleanup, endUseS, hd]⟩
  | free h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨Nat.le_refl _, fun q _ hd => by simp [freeEff, cleanup, freeS, hd]⟩
  | alloc h =>
    cases h with
    | ok hst _ =>
      refine ⟨by rw [show (allocEff _ _ _).P = allocP _ _ _ from rfl, Alloc.allocP_len]; omega,
        fun q hq hd => ?_⟩
      show (if s.P.length ≤ q then false else s.dead q) = true
      simp only [Nat.not_le.2 hq, ↓reduceIte]; exact hd
  | @store a p h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold storeEff
    split
    · exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩
    · exact ⟨Nat.le_refl _, fun _ _ hd => hd⟩

end Ern.ControlFlow.B2
