import Ern.ControlFlow.EvalWitnesses

/-!
# Evaluation model: leaf classes, the candidate domain of the logical store, the completed result

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.3, B1.4.1.4
and B1.4.3. The design text is not normative; the frozen specifications prevail.

* `StoredBy`, `StoredAccess`, `storedName` (B1.4.1.4; Spec 1 §42, §65): a leaf that an active,
  derived authority has for holder, and the identity of that authority, read from `S_C`.
* `VDom` (B1.4.1.4): the candidate domain of the logical store.
* `VInv`, `VValid` (B1.4.1.4): the domain invariant and the validity of the contents, two distinct
  conditions.
* `readValsB`, `resultOfB`, `evalResultB` (B1.4.1.3; Spec 1 §74): the result function of the
  enriched instance, completed on `pin` and on the ordinary read of a leaf that holds a stored
  authority.
* `pin_result` (Spec 1 §74): the identity a `pin` returns is that of the obligation it creates.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## Leaf classes (B1.4.1.4) -/

/-- Authority `a` is active, derived, and has the place `l` for holder (B1.4.1.4; Spec 1 §42,
§65). -/
def StoredBy (s : SC) (l a : Nat) : Prop :=
  OptP (s.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .place l) False

instance (s : SC) (l a : Nat) : Decidable (StoredBy s l a) := by
  unfold StoredBy; infer_instance

/-- `StoredAccess` (B1.4.1.4): an active, derived authority of the state has the leaf `l` for
holder (Spec 1 §42, §65). A root authority held by a place does not make it so. -/
def StoredAccess (s : SC) (l : Nat) : Prop := ∃ a ∈ List.range s.A.length, StoredBy s l a

instance (s : SC) (l : Nat) : Decidable (StoredAccess s l) := by
  unfold StoredAccess; infer_instance

/-- The identity of the stored authority that leaf `l` holds, read from `S_C` (B1.4.1.4, B1.4.3):
the first active, derived authority whose holder is `l`. It is a designation, not a right. -/
def storedName (s : SC) (l : Nat) : Option Nat :=
  (List.range s.A.length).find? fun a => decide (StoredBy s l a)

/-- A leaf of class `StoredAccess` has a name, and the name designates a stored authority of the
leaf. -/
theorem storedName_isSome {s : SC} {l : Nat} :
    (storedName s l).isSome = true ↔ StoredAccess s l := by
  unfold storedName StoredAccess
  rw [List.find?_isSome]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, of_decide_eq_true h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, decide_eq_true h⟩

/-- The name of a leaf designates an authority stored in the leaf. -/
theorem storedName_spec {s : SC} {l a : Nat} (h : storedName s l = some a) : StoredBy s l a := by
  unfold storedName at h
  have := List.find?_some (p := fun a => decide (StoredBy s l a)) h
  exact of_decide_eq_true this

/-- `VDom` (B1.4.1.4), the candidate domain of the logical store: `l` is a leaf, usable, `Init`,
neither `Atomic` (C35) nor `StoredAccess`. Usability is that of the leaf itself, on the state of
all contexts (`SC.flat`): it reads the membership of frames in the stacks, not the requesting
context. -/
def VDom (ks : KShared) (s : SC) (l : Nat) : Prop :=
  isLeaf s.P l ∧ s.flat.Usable l ∧ s.I l = .init ∧ ¬ AtomicLeaf ks l ∧ ¬ StoredAccess s l

instance (ks : KShared) (s : SC) (l : Nat) : Decidable (VDom ks s l) := by
  unfold VDom; infer_instance

/-- `VInv` (B1.4.1.4): the domain of the logical store is exactly `VDom`, in both directions. -/
def VInv (ks : KShared) (s : SC) (V : VStore) : Prop := ∀ l, (V l).isSome = true ↔ VDom ks s l

/-- `VValid` (B1.4.1.4; Spec 1 §15.4, §84): every entry of the logical store is a valid value of
the declared type of its leaf. It says nothing of the domain: it is distinct from `VInv`. -/
def VValid (K : TyContract) (V : VStore) : Prop := ∀ l v, V l = some v → K.Valid (K.tyOf l) v

/-- The three classes on the state (B1.4.1.4): a leaf that is usable and `Init` is `Atomic`,
`StoredAccess` or in `VDom`; it is in `VDom` exactly when it is in neither of the two others. -/
theorem vdom_iff_neither {s : SC} {l : Nat} (hl : isLeaf s.P l) (hu : s.flat.Usable l)
    (hi : s.I l = .init) : VDom ks s l ↔ ¬ AtomicLeaf ks l ∧ ¬ StoredAccess s l :=
  ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨hl, hu, hi, h.1, h.2⟩⟩

/-- B1.4.1.4: a leaf that is usable and `Init` is in exactly one of the three classes `Atomic`,
`StoredAccess`, `VDom`, when no leaf is both `Atomic` and `StoredAccess`. The hypothesis is not an
invariant of the reference machine (`witness_atomic_stored`). -/
theorem three_classes {s : SC} {l : Nat} (hl : isLeaf s.P l) (hu : s.flat.Usable l)
    (hi : s.I l = .init) (hx : ¬ (AtomicLeaf ks l ∧ StoredAccess s l)) :
    (AtomicLeaf ks l ∧ ¬ StoredAccess s l ∧ ¬ VDom ks s l) ∨
    (¬ AtomicLeaf ks l ∧ StoredAccess s l ∧ ¬ VDom ks s l) ∨
    (¬ AtomicLeaf ks l ∧ ¬ StoredAccess s l ∧ VDom ks s l) := by
  by_cases ha : AtomicLeaf ks l
  · exact .inl ⟨ha, fun hs => hx ⟨ha, hs⟩, fun h => h.2.2.2.1 ha⟩
  · by_cases hs : StoredAccess s l
    · exact .inr (.inl ⟨ha, hs, fun h => h.2.2.2.2 hs⟩)
    · exact .inr (.inr ⟨ha, hs, hl, hu, hi, ha, hs⟩)

/-! ## The completed result function (B1.4.1.3) -/

/-- The components of the result of an ordinary read of the region `ls` (B1.4.1.3, B1.4.1.4;
Spec 1 §66), in the order of the region, by the class of the leaf: for an `Atomic` unit, the value
the step observes for it; for a leaf that holds a stored authority, the name of that authority,
read from `S_C`; for another leaf, the content of the logical store. A leaf that is both `Atomic`
and `StoredAccess` gives the observation. -/
def readValsB (ks : KShared) (K : TyContract) (s : SC) (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    List (Option Nat) :=
  ls.attach.map fun x =>
    if h : AtomicLeaf ks x.1 then some (o x.1 x.2 h).1
    else if StoredAccess s x.1 then storedName s x.1 else V x.1

/-- The completed result of a successful step (B1.4.1.3): the result `resultOf` of the enriched
instance, except that `pin` returns the identity of the pinning obligation its step creates (Spec
1 §74), and that an ordinary read returns `readValsB`. -/
def resultOfB (ks : KShared) (K : TyContract) : (r : EReq) → EObs ks K r → RefState → VStore → Res
  | .kernel (.pin _) _, _, s, _ => .ids [s.1.pins.length]
  | .kernel (.read _ ls) _, o, s, V => .vals (readValsB ks K s.1 V ls o)
  | r, o, s, V => resultOf ks K r o s V

/-- **The completed result function of the enriched instance** (B1.4.1.3): `resultOfB` on the
request, the observation of the step, the inherited state and the logical store before the step.
A name it returns is a designation: the function reads `S_C` and changes nothing. -/
def evalResultB (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : ResultFn (evalInterface ks L K T D) :=
  fun r _ o st _ => resultOfB ks K r o st.1 st.2

/-- The completed result function is the result function `evalResult` on every request other than
a `pin` and an ordinary read (B1.4.1.3). -/
theorem evalResultB_eq {r : EReq} (hp : ∀ p w, r ≠ .kernel (.pin p) w)
    (hr : ∀ a ls w, r ≠ .kernel (.read a ls) w) (c : Nat) (o : EObs ks K r) (st st' : EState) :
    evalResultB ks L K T D r c o st st' = evalResult ks L K T D r c o st st' := by
  cases r with
  | kernel op w =>
    cases op with
    | pin p => exact absurd rfl (hp p w)
    | read a ls => exact absurd rfl (hr a ls w)
    | _ => rfl
  | _ => rfl

/-- On a region none of whose leaves is `StoredAccess`, the components of the completed read are
those of `readVals` (B1.4.1.4). -/
theorem readValsB_eq_of_not_stored {s : SC} (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (h : ∀ l ∈ ls, ¬ StoredAccess s l) : readValsB ks K s V ls o = readVals ks K V ls o := by
  unfold readValsB readVals
  refine List.map_congr_left fun x _ => ?_
  by_cases ha : AtomicLeaf ks x.1
  · simp only [ha, ↓reduceDIte]
  · simp only [ha, ↓reduceDIte, h x.1 x.2, ↓reduceIte]

/-- The component of index `i` of a completed read (B1.4.1.3, B1.4.1.4). -/
theorem readValsB_get (s : SC) (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls.length) :
    (readValsB ks K s V ls o)[i]? =
      some (if h : AtomicLeaf ks ls[i] then some (o ls[i] (List.getElem_mem hi) h).1
        else if StoredAccess s ls[i] then storedName s ls[i] else V ls[i]) := by
  have key : ∀ (x : { x // x ∈ ls }) (l : Nat) (hl : l ∈ ls), x.1 = l →
      (if h : AtomicLeaf ks x.1 then some (o x.1 x.2 h).1
        else if StoredAccess s x.1 then storedName s x.1 else V x.1) =
        if h : AtomicLeaf ks l then some (o l hl h).1
        else if StoredAccess s l then storedName s l else V l := by
    rintro ⟨x, hx⟩ l hl rfl
    rfl
  have hi' : i < ls.attach.length := by simpa using hi
  unfold readValsB
  rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some]
  exact congrArg some (key _ _ _ (by simp))

/-! ## `pin` (Spec 1 §74) -/

/-- **Spec 1 §74; B1.4.1.3**: the completed result function returns, for a successful `pin`, the
identity of the pinning obligation its effect creates: absent before the step, and after it the
obligation on the place, with the leaves of its footprint, active. Fragment: every successful
`pin` of the reference machine. -/
theorem pin_result {c p : Nat} {w : Unit} {st st' : RefState} (V : VStore)
    (h : LStep ks L (.kernel c (.pin p)) st st') :
    resultOfB ks K (.kernel (.pin p) w) () st V = .ids [st.1.pins.length] ∧
    st.1.pins[st.1.pins.length]? = none ∧
    st'.1.pins[st.1.pins.length]? = some ⟨p, footprint st.1.P p, true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | kernel hk =>
    obtain ⟨o₃, hR, ho⟩ := hk
    have hR' : Guarded _ _ o₃ := hR
    cases hR' with
    | reject => cases ho
    | ok hp =>
      cases ho
      have := fresh_append (l := s.pins) (pre := s.pins)
        (news := [⟨p, footprint s.P p, true⟩]) rfl 0 (by simp)
      exact ⟨rfl, this.1, this.2⟩

end Ern.ControlFlow
