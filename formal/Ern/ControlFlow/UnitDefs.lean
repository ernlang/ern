import Ern.MemoryModel.Access.Main

/-!
# Scopes with automatic storage: units, slots, provider, quiescence, closing, capacity

Exploratory formalization of the design text of the control flow specification, block B2
(scopes and structured control), sections B2.1.4, B2.8.1 and B2.8.3, over the frozen kernel of
`specs/ERN_Memory_Model_Specification_v0.1.md` (§38–§75). The design text is not normative; the
frozen clauses prevail. Nothing here extends the kernel: `K`, the operations and their relations
are used as they are, and the capacity contract is a value of `K`.

* `IsUnit`, `unitPlaces`, `unitLeaves`, `size`, `load`: the automatic storage units of a scope
  (B2.1.4), read on the kernel state: an `OwnedRoot` (§70.1) owned by a slot, and what `free`
  releases with it (§70).
* `ProviderOK`: the provider and the slots of the fragment (B2.1.4): leaves without structural
  parent (§40), owned by the current frame, usable, under exercisable `Modify` (§43), covered by
  no active derived authority, pairwise distinct; the provider is `Init` (§71.2).
* `HygOp`: an ordinary request of the fragment names neither the provider nor a slot, and is not
  an allocation, a deallocation, a frame entry or a frame exit (B2.1.4).
* `Quiescent`, `QuiescentStrong` (B2.8.3): candidate readiness predicates on a usable place.
* `ClosingOp`, `Closable` (B2.8.1, steps 3 and 4; §62, §69, §70): an inductive closing plan of a
  unit, ending with the preconditions of `free`.
* `capK` (B2.1.4, "Reference capacity contract"): the contract whose `Satisfiable` bounds the
  places of the live units.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel.Access

/-! ## Units, slots and provider (B2.1.4; §40, §70.1, §71) -/

/-- A live automatic storage unit (B2.1.4): `u` is an `OwnedRoot` (§70.1), its owner is one of
the `slots`, and it is usable (§40). -/
def IsUnit (s : S3) (slots : List Nat) (u : Nat) : Prop :=
  OwnedRoot s u ∧ (∃ sl ∈ slots, OptP (s.P[u]?) (fun pl => pl.owner = .place sl) False) ∧
    s.Usable u

/-- Decidability of `IsUnit` (§40, §70.1). -/
instance (s : S3) (slots : List Nat) (u : Nat) : Decidable (IsUnit s slots u) := by
  unfold IsUnit; infer_instance

/-- The places released with the unit `u` (§70): its parts and the storage it owns,
transitively (`FreedPlace`). -/
def unitPlaces (s : S3) (u : Nat) : List Nat :=
  (List.range s.P.length).filter fun q => decide (FreedPlace s.P u q)

/-- The leaves of the places released with `u` (§40, §70). -/
def unitLeaves (s : S3) (u : Nat) : List Nat :=
  (unitPlaces s u).filter fun q => decide (isLeaf s.P q)

/-- The size of the unit `u` (B2.1.4, counted in places): the number of places `q` with
`partOf s.P q u` (§40). -/
def size (s : S3) (u : Nat) : Nat :=
  ((List.range s.P.length).filter fun q => decide (partOf s.P q u)).length

/-- The live units of `slots` (B2.1.4). -/
def liveUnits (s : S3) (slots : List Nat) : List Nat :=
  (List.range s.P.length).filter fun u => decide (IsUnit s slots u)

/-- The load of the slots (B2.1.4): the sum of the sizes of the live units. -/
def load (s : S3) (slots : List Nat) : Nat :=
  ((liveUnits s slots).map (size s)).sum

/-- The provider `pr` and the slots of the fragment (B2.1.4; §40, §43, §71.2):
* each is a leaf with no structural parent (§40: a leaf owned by a frame may be a part of an
  aggregate; the condition on the parent excludes it), owned by the current frame, usable, under
  exercisable `Modify` (§43);
* no active authority with an origin covers one of them;
* the leaves of the provider are `Init` (§71.2);
* the slots are pairwise distinct and distinct from the provider. -/
structure ProviderOK (s : S3) (pr : Nat) (slots : List Nat) : Prop where
  /-- §40: a leaf. -/
  leaf : ∀ q ∈ pr :: slots, isLeaf s.P q
  /-- §40: no structural parent. -/
  noParent : ∀ q ∈ pr :: slots, parentOf s.P q = none
  /-- Owned directly by the current frame. -/
  frameOwned : ∀ q ∈ pr :: slots, OptP (s.P[q]?) (fun pl => pl.owner = .frame s.top) False
  /-- §40: usable. -/
  usable : ∀ q ∈ pr :: slots, s.Usable q
  /-- §43: exercisable `Modify`. -/
  right : ∀ q ∈ pr :: slots, HasRight s .modify q
  /-- No active authority with an origin covers it. -/
  noDerived : ∀ q ∈ pr :: slots, ∀ j ∈ List.range s.A.length,
    OptP (s.A[j]?) (fun y => y.active = true → y.origin ≠ none → q ∉ y.footprint) True
  /-- §71.2: the leaves of the provider are `Init`. -/
  init : ∀ l ∈ footprint s.P pr, s.I l = .init
  /-- Pairwise distinct. -/
  nodup : (pr :: slots).Nodup

/-- Decidability of `ProviderOK`. -/
instance (s : S3) (pr : Nat) (slots : List Nat) : Decidable (ProviderOK s pr slots) :=
  decidable_of_iff ((∀ q ∈ pr :: slots, isLeaf s.P q) ∧ (∀ q ∈ pr :: slots, parentOf s.P q = none) ∧
    (∀ q ∈ pr :: slots, OptP (s.P[q]?) (fun pl => pl.owner = .frame s.top) False) ∧
    (∀ q ∈ pr :: slots, s.Usable q) ∧ (∀ q ∈ pr :: slots, HasRight s .modify q) ∧
    (∀ q ∈ pr :: slots, ∀ j ∈ List.range s.A.length,
      OptP (s.A[j]?) (fun y => y.active = true → y.origin ≠ none → q ∉ y.footprint) True) ∧
    (∀ l ∈ footprint s.P pr, s.I l = .init) ∧ (pr :: slots).Nodup)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
     fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The names a kernel operation gives to places, leaves or regions avoid `bad` (B2.1.4). -/
def Avoids (bad : List Nat) (l : List Nat) : Prop := ∀ q ∈ l, q ∉ bad

/-- Decidability of `Avoids`. -/
instance (bad l : List Nat) : Decidable (Avoids bad l) := by
  unfold Avoids; infer_instance

/-- Hygiene of an ordinary request of the fragment (B2.1.4: the internal names are not source
bindings): no place, leaf or region argument of `op` names the provider `pr` or a slot, and
`op` is neither `alloc` (§71), nor `free` (§70), nor `enterFrame` (§72), nor `exitFrame` (§73).
The condition bears on names: the provider and the slots are leaves under `ProviderOK`, so their
leaves are themselves. Authority and obligation arguments are not place names. -/
def HygOp (slots : List Nat) (pr : Nat) : KernelOp → Prop
  | .derive _ region _ => Avoids (pr :: slots) region
  | .split _ rs => ∀ r ∈ rs, Avoids (pr :: slots) r
  | .release _ => True
  | .transfer src dst => Avoids (pr :: slots) [src, dst]
  | .depend q _ => Avoids (pr :: slots) [q]
  | .enter _ _ => False
  | .exit => False
  | .read _ ls => Avoids (pr :: slots) ls
  | .write _ ls => Avoids (pr :: slots) ls
  | .writeShared _ ls => Avoids (pr :: slots) ls
  | .pin p => Avoids (pr :: slots) [p]
  | .unpin _ => True
  | .endUse p => Avoids (pr :: slots) [p]
  | .free _ _ => False
  | .alloc _ _ _ => False
  | .store _ p => Avoids (pr :: slots) [p]

/-- Decidability of `HygOp`. -/
instance (slots : List Nat) (pr : Nat) (op : KernelOp) : Decidable (HygOp slots pr op) := by
  cases op <;> unfold HygOp <;> infer_instance

/-! ## Quiescence (B2.8.3) -/

/-- `Quiescent k s p` (B2.8.3), on a usable place `p`:
* (a) the leaves of `p` are `Uninit` (§41);
* (b) no active authority with an origin covers a leaf of `p`;
* (c) no usable place has in `D` an authority that is a root of `p` (`IsRootOf`, §69.3) or is
  held within `p`;
* (d) no leaf of `p` is pinned, by an active obligation or by `K.Pinned` (§74);
* (e) no storage owned by `p`, transitively (`OwnedIn`, §40), is usable;
* (f) no active authority is held within `p`.
It is not the logical freshness of Design Note 001 §2.2. -/
structure Quiescent (k : K) (s : S3) (p : Nat) : Prop where
  /-- The place is usable (§40). -/
  usable : s.Usable p
  /-- (a) -/
  uninit : ∀ l ∈ footprint s.P p, s.I l = .uninit
  /-- (b) -/
  noDerived : ∀ j ∈ List.range s.A.length, OptP (s.A[j]?)
    (fun y => y.active = true → y.origin ≠ none → ∀ l ∈ footprint s.P p, l ∉ y.footprint) True
  /-- (c) -/
  noAnchor : ∀ q ∈ List.range s.P.length, s.Usable q → ∀ x ∈ s.D q,
    OptP (s.A[x]?) (fun y => ¬ IsRootOf s p y ∧ ¬ heldIn s.P p y.holder) True
  /-- (d) -/
  notPinned : ∀ l ∈ footprint s.P p, s.pin l = false ∧ ¬ k.Pinned l
  /-- (e) -/
  noOwned : ∀ q ∈ List.range s.P.length, OwnedIn s.P p q → ¬ s.Usable q
  /-- (f) -/
  noHeld : ∀ j ∈ List.range s.A.length,
    OptP (s.A[j]?) (fun y => y.active = true → ¬ heldIn s.P p y.holder) True

/-- The clauses (b) and (c) of `Quiescent` (B2.8.3), grouped for their decision. -/
def QuiescentBC (s : S3) (p : Nat) : Prop :=
  (∀ j ∈ List.range s.A.length, OptP (s.A[j]?)
    (fun y => y.active = true → y.origin ≠ none → ∀ l ∈ footprint s.P p, l ∉ y.footprint) True) ∧
  (∀ q ∈ List.range s.P.length, s.Usable q → ∀ x ∈ s.D q,
    OptP (s.A[x]?) (fun y => ¬ IsRootOf s p y ∧ ¬ heldIn s.P p y.holder) True)

/-- Decidability of `QuiescentBC` (B2.8.3). -/
instance (s : S3) (p : Nat) : Decidable (QuiescentBC s p) := by
  unfold QuiescentBC; exact @instDecidableAnd _ _ (by infer_instance) (by infer_instance)

/-- The clauses (d), (e) and (f) of `Quiescent` (B2.8.3), grouped for their decision. -/
def QuiescentDEF (k : K) (s : S3) (p : Nat) : Prop :=
  (∀ l ∈ footprint s.P p, s.pin l = false ∧ ¬ k.Pinned l) ∧
  (∀ q ∈ List.range s.P.length, OwnedIn s.P p q → ¬ s.Usable q) ∧
  (∀ j ∈ List.range s.A.length,
    OptP (s.A[j]?) (fun y => y.active = true → ¬ heldIn s.P p y.holder) True)

/-- Decidability of `QuiescentDEF` (B2.8.3). -/
instance (k : K) [DecidablePred k.Pinned] (s : S3) (p : Nat) : Decidable (QuiescentDEF k s p) := by
  unfold QuiescentDEF
  exact @instDecidableAnd _ _ (by infer_instance) (@instDecidableAnd _ _ (by infer_instance)
    (by infer_instance))

/-- Decidability of `Quiescent` (B2.8.3). -/
instance (k : K) [DecidablePred k.Pinned] (s : S3) (p : Nat) : Decidable (Quiescent k s p) :=
  decidable_of_iff (s.Usable p ∧ (∀ l ∈ footprint s.P p, s.I l = .uninit) ∧ QuiescentBC s p ∧
    QuiescentDEF k s p)
    ⟨fun ⟨a, b, ⟨c, d⟩, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
     fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, ⟨c, d⟩, e, f, g⟩⟩

/-- `QuiescentStrong k s p` (B2.8.3): `Quiescent`, and no active authority has a root of `p`
(`IsRootOf`, §69.3) in its origin chain, whatever its footprint. -/
structure QuiescentStrong (k : K) (s : S3) (p : Nat) : Prop where
  /-- `Quiescent`. -/
  quiescent : Quiescent k s p
  /-- No active authority descends from a root of `p`. -/
  noRootDesc : ∀ j ∈ List.range s.A.length, s.Active j → ∀ a ∈ s.ancs j,
    OptP (s.A[a]?) (fun y => ¬ IsRootOf s p y) True

/-- Decidability of `QuiescentStrong` (B2.8.3). -/
instance (k : K) [DecidablePred k.Pinned] (s : S3) (p : Nat) :
    Decidable (QuiescentStrong k s p) :=
  decidable_of_iff (Quiescent k s p ∧ ∀ j ∈ List.range s.A.length, s.Active j → ∀ a ∈ s.ancs j,
    OptP (s.A[a]?) (fun y => ¬ IsRootOf s p y) True)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-! ## Closing a unit (B2.8.1, steps 3 and 4; §62, §69, §70) -/

/-- A closing operation of the unit `u` in `s` (B2.8.1, step 3):
* `release a` (§62), `a` active and derived, such that `a` or an authority of its origin chain
  covers a leaf of `unitLeaves s u` or is held by a place of `unitPlaces s u`; the footprint of
  `a` itself may be empty;
* `endUse q` (§69), `q` a place of `unitPlaces s u` other than `u`.
The preconditions of §62 and §69 apply as they are, through the step relation. -/
inductive ClosingOp (s : S3) (u : Nat) : KernelOp → Prop where
  | release {a : Nat} {y : Authority} : s.A[a]? = some y → y.active = true → y.origin ≠ none →
      (∃ b ∈ a :: s.ancs a, OptP (s.A[b]?) (fun z => (∃ l ∈ z.footprint, l ∈ unitLeaves s u) ∨
        ∃ q ∈ unitPlaces s u, z.holder = .place q) False) →
      ClosingOp s u (.release a)
  | endUse {q : Nat} : q ∈ unitPlaces s u → q ≠ u → ClosingOp s u (.endUse q)

/-- `Closable k s u auth` (B2.8.1, steps 3 and 4): the preconditions of `free u auth` (§70) hold,
or a closing operation of `u` succeeds (§62, §69) and leads to a state where `u` is closable. -/
inductive Closable (k : K) (u auth : Nat) : S3 → Prop where
  | free {s : S3} : FreePre k s u auth → Closable k u auth s
  | step {s s' : S3} {op : KernelOp} : ClosingOp s u op → op.Step k s (.ok s') →
      Closable k u auth s' → Closable k u auth s

/-! ## Capacity contract (B2.1.4) -/

/-- The capacity contract `capK base slots cap` (B2.1.4, "Reference capacity contract"): the
contract `base` whose `Satisfiable` (§48, §71) holds when the load of the slots plus the places of
the requested shape does not exceed `cap`. It counts places, not bytes; the provider does not
enter the relation. -/
def capK (base : K) (slots : List Nat) (cap : Nat) : K :=
  { base with Satisfiable := fun _ ls s => load s slots + ls.length ≤ cap }

/-- Decidability of the capacity relation of `capK` (B2.1.4). -/
instance (base : K) (slots : List Nat) (cap : Nat) :
    ∀ p ls s, Decidable ((capK base slots cap).Satisfiable p ls s) :=
  fun _ ls s => inferInstanceAs (Decidable (load s slots + ls.length ≤ cap))

end Ern.ControlFlow.B2
