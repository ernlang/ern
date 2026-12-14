import Ern.ControlFlow.UnitQuiescent

/-!
# Scopes with automatic storage: closing a unit

Definitions for the closing of a unit by `free` (§70 of
`specs/ERN_Memory_Model_Specification_v0.1.md`) in block B2 of the control flow design text
(B2.8.1, steps 3 to 5).

* `FreeConj`, `freeFailing` (§70.1–§70.4): the conjuncts of the preconditions of `free` that fail
  on a state; `freePre_iff_failing` relates them to `FreePre`.
* `HoldsCover`, `NoHoldingCycle` (§43, §65.5): the relation between usable places "`p` holds an
  active authority that covers a leaf of `q`", and the statement that it has no cycle.
* `SlotOK`, `CloseHyp`, `ClosureOrderExists` (§62, §69, §70; B2.8.1): the hypotheses under which
  the design text expects a closing order of a unit to exist, and that statement.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel.Access

/-! ## The conjuncts of `FreePre` (§70) -/

/-- A conjunct of the preconditions of `free` (§70.1–§70.4), one per field of `FreePre`. -/
inductive FreeConj where
  | ownedRoot | deallocable | freeCompat | right | access | keptDesc | anchors | notPinned
  deriving DecidableEq, Repr

section Failing
variable (k : K) [DecidablePred k.Pinned] [DecidablePred k.Deallocable]
  [∀ p a, Decidable (k.FreeCompat p a)]

/-- The conjuncts of `FreePre k s p auth` that fail on `s`, in the order of the fields (§70.1 to
§70.4); each condition is the type of the field it names. -/
def freeFailing (s : S3) (p auth : Nat) : List FreeConj :=
  (if OwnedRoot s p then [] else [.ownedRoot]) ++
  (if k.Deallocable p then [] else [.deallocable]) ++
  (if k.FreeCompat p auth then [] else [.freeCompat]) ++
  (if HasRight s .modify p then [] else [.right]) ++
  (if ∃ g ∈ List.range s.A.length, Grounds s .modify p g ∧
      ∀ j ∈ List.range s.A.length, RightChain s g j ∨ FreeAccessOK s p j then [] else [.access]) ++
  (if ∀ a ∈ List.range s.A.length, ∀ j ∈ List.range s.A.length, s.Active a →
      ¬ (freeEff s p).Active a → a ∈ s.ancs j → ¬ (freeEff s p).Active j then [] else
    [.keptDesc]) ++
  (if ∀ q ∈ List.range s.P.length, (freeS s p).Usable q → ∀ x ∈ s.D q, FreeAnchorOK s p x
    then [] else [.anchors]) ++
  (if ∀ l ∈ List.range s.P.length, FreedLeaf s p l → s.pin l = false ∧ ¬ k.Pinned l then [] else
    [.notPinned])

/-- The preconditions of `free` hold exactly when no conjunct fails (§70). -/
theorem freePre_iff_failing (s : S3) (p auth : Nat) :
    FreePre k s p auth ↔ freeFailing k s p auth = [] := by
  unfold freeFailing
  constructor
  · intro h
    simp only [eq_true h.ownedRoot, eq_true h.deallocable, eq_true h.freeCompat, eq_true h.right,
      eq_true h.access, eq_true h.keptDesc, eq_true h.anchors, eq_true h.notPinned, ↓reduceIte,
      List.append_nil]
  · intro h
    simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
      Decidable.not_not] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end Failing

/-! ## Holding (§43, §65.5) -/

/-- `HoldsCover s p q` (§43, §65.5): the usable place `p` holds an active authority that covers a
leaf of the usable place `q`. -/
def HoldsCover (s : S3) (p q : Nat) : Prop :=
  s.Usable p ∧ s.Usable q ∧ ∃ j ∈ List.range s.A.length, OptP (s.A[j]?)
    (fun y => y.active = true ∧ y.holder = .place p ∧ ∃ l ∈ footprint s.P q, l ∈ y.footprint) False

/-- Decidability of `HoldsCover`. -/
instance (s : S3) (p q : Nat) : Decidable (HoldsCover s p q) := by
  unfold HoldsCover; infer_instance

/-- No cycle of holding (§43, §65.5): on every state reachable under `k` and `statics` (§57), the
relation `HoldsCover` has no cycle. -/
def NoHoldingCycle (k : K) (statics : Statics) : Prop :=
  ∀ s, Reachable k statics s → ∀ p, ¬ Relation.TransGen (HoldsCover s) p p

/-! ## A closing order (B2.8.1) -/

/-- An authority covers a leaf of the unit `u` or is held by one of its places (B2.8.1, step 3). -/
def TouchesUnit (s : S3) (u : Nat) (y : Authority) : Prop :=
  (∃ l ∈ y.footprint, l ∈ unitLeaves s u) ∨ ∃ q ∈ unitPlaces s u, y.holder = .place q

/-- Decidability of `TouchesUnit`. -/
instance (s : S3) (u : Nat) (y : Authority) : Decidable (TouchesUnit s u y) := by
  unfold TouchesUnit; infer_instance

/-- The slot `sl` of a unit (B2.1.5, B2.8.1): a leaf owned by the current frame, under
exercisable `Modify` (§43). -/
def SlotOK (s : S3) (sl : Nat) : Prop :=
  OptP (s.P[sl]?) (fun ps => ps.owner = .frame s.top) False ∧ isLeaf s.P sl ∧
    HasRight s .modify sl

/-- Decidability of `SlotOK`. -/
instance (s : S3) (sl : Nat) : Decidable (SlotOK s sl) := by
  unfold SlotOK; infer_instance

/-- A holder that is a slot (B2.1.5). -/
def SlotHolder (s : S3) : Holder → Prop
  | .place sl => SlotOK s sl
  | .frame _ => False

/-- Decidability of `SlotHolder`. -/
instance (s : S3) (h : Holder) : Decidable (SlotHolder s h) := by
  cases h <;> unfold SlotHolder <;> infer_instance

/-- The owner of `u` is a place that is a slot (B2.1.5). -/
def OwnerSlot (s : S3) (u : Nat) : Prop :=
  OptP (s.P[u]?) (fun pl => SlotHolder s pl.owner) False

/-- Decidability of `OwnerSlot`. -/
instance (s : S3) (u : Nat) : Decidable (OwnerSlot s u) := by
  unfold OwnerSlot; infer_instance

/-- An authority held by the current frame or by a place of the unit `u` (B2.8.1, step 3). -/
def HeldFrameOrUnit (s : S3) (u : Nat) (y : Authority) : Prop :=
  y.holder = .frame s.top ∨ ∃ q ∈ unitPlaces s u, y.holder = .place q

instance (s : S3) (u : Nat) (y : Authority) : Decidable (HeldFrameOrUnit s u y) := by
  unfold HeldFrameOrUnit; infer_instance

/-- The condition of `CloseH1` on one authority. -/
def CloseH1At (s : S3) (u : Nat) (y : Authority) : Prop :=
  y.active = true → y.origin ≠ none → (∃ l ∈ y.footprint, l ∈ unitLeaves s u) →
    HeldFrameOrUnit s u y

instance (s : S3) (u : Nat) (y : Authority) : Decidable (CloseH1At s u y) := by
  unfold CloseH1At; infer_instance

/-- The condition of `CloseH2` on the authority `y` of index `j`. -/
def CloseH2At (s : S3) (u j : Nat) (y : Authority) : Prop :=
  y.active = true → (∃ b ∈ s.ancs j, OptP (s.A[b]?) (TouchesUnit s u) False) →
    HeldFrameOrUnit s u y

instance (s : S3) (u j : Nat) (y : Authority) : Decidable (CloseH2At s u j y) := by
  unfold CloseH2At; infer_instance

/-- `h1` of `CloseHyp` (B2.8.1, step 3; §70.3): every active derived authority covering a leaf of
the unit is held by the current frame or by a place of the unit. -/
def CloseH1 (s : S3) (u : Nat) : Prop :=
  ∀ j ∈ List.range s.A.length, OptP (s.A[j]?) (CloseH1At s u) True

/-- `h2` of `CloseHyp` (B2.8.1, step 3; §62.3, §70.3): every active authority whose origin chain
contains an authority covering a leaf of the unit or held by a place of the unit is held by the
current frame or by a place of the unit. -/
def CloseH2 (s : S3) (u : Nat) : Prop :=
  ∀ j ∈ List.range s.A.length, OptP (s.A[j]?) (CloseH2At s u j) True

/-- `h3` of `CloseHyp` (B2.8.1, step 3; §70.3): no usable place outside the unit has in `D` an
authority covering a leaf of the unit or held by a place of the unit. -/
def CloseH3 (s : S3) (u : Nat) : Prop :=
  ∀ q ∈ List.range s.P.length, s.Usable q → q ∉ unitPlaces s u →
    ∀ x ∈ s.D q, OptP (s.A[x]?) (fun y => ¬ TouchesUnit s u y) True

/-- `h4` of `CloseHyp` (§70.4, §75): no leaf of the unit is pinned, statically or dynamically. -/
def CloseH4 (k : K) (s : S3) (u : Nat) : Prop :=
  ∀ l ∈ unitLeaves s u, s.pin l = false ∧ ¬ k.Pinned l

instance (s : S3) (u : Nat) : Decidable (CloseH1 s u) := by unfold CloseH1; infer_instance
instance (s : S3) (u : Nat) : Decidable (CloseH2 s u) := by unfold CloseH2; infer_instance
instance (s : S3) (u : Nat) : Decidable (CloseH3 s u) := by unfold CloseH3; infer_instance
instance (k : K) [DecidablePred k.Pinned] (s : S3) (u : Nat) : Decidable (CloseH4 k s u) := by
  unfold CloseH4; infer_instance

/-- The hypotheses under which the design text expects a closing order of the unit `u` to exist
(B2.8.1, steps 3 to 5; §62, §69, §70): `u` is a usable `OwnedRoot` whose owner is a slot of the
current frame, deallocable through `auth`, under `CloseH1` to `CloseH4`. -/
structure CloseHyp (k : K) (s : S3) (u auth : Nat) : Prop where
  ownedRoot : OwnedRoot s u
  usable : s.Usable u
  slot : OwnerSlot s u
  deallocable : k.Deallocable u
  freeCompat : k.FreeCompat u auth
  h1 : CloseH1 s u
  h2 : CloseH2 s u
  h3 : CloseH3 s u
  h4 : CloseH4 k s u

/-- Decidability of `CloseHyp`. -/
instance (k : K) [DecidablePred k.Pinned] [DecidablePred k.Deallocable]
    [∀ p a, Decidable (k.FreeCompat p a)] (s : S3) (u auth : Nat) :
    Decidable (CloseHyp k s u auth) :=
  decidable_of_iff (OwnedRoot s u ∧ s.Usable u ∧ OwnerSlot s u ∧ k.Deallocable u ∧
    k.FreeCompat u auth ∧ CloseH1 s u ∧ CloseH2 s u ∧ CloseH3 s u ∧ CloseH4 k s u)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
     fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- **Existence of a closing order** (B2.8.1, steps 3 to 5; §62, §69, §70): on every state
reachable under `k` and `statics` (§57), a unit meeting `CloseHyp` is `Closable`. -/
def ClosureOrderExists (k : K) (statics : Statics) : Prop :=
  ∀ s u auth, Reachable k statics s → CloseHyp k s u auth → Closable k u auth s

end Ern.ControlFlow.B2
