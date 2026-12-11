import Ern.ControlFlow.RawImage

/-!
# Evaluation model with two content regimes: observed leaves, store domain, observation domain

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7. The design text is not normative; the frozen specifications prevail.

* `Observed` (B1.4.1.4; C35): a leaf whose discipline is `Atomic` or `Synchronized`. Its content
  is observed by the steps; it is never an entry of the logical store.
* `VDomO`, `VInvO` (B1.4.1.4): the domain of the logical store, the leaves of usable places that
  are `Init` and not observed, and the invariant that the store has exactly this domain. The
  presence of a stored authority does not enter the domain.
* `StoredRepr` (B1.4.3, P09): a leaf of the domain that holds an active derived authority has the
  passive representation of its name as content. The representation `rep` is a parameter that
  nothing interprets.
* `SyncObs`, `OObs` (B1.4.1.4, B1.4.7, P19): the observation domain. An ordinary read has one
  component for each observed leaf of its region: the `Atomic` components, which are those of
  `EObs`, and the `Synchronized` components. The other requests keep their domain.
* `EReq.WFO` (B1.4.7): the formation condition, equivalent to an inhabited domain.

A leaf has at most one discipline: the two families of components of a read are disjoint, and
`OObs.comp`, `OObs.ofComp` relate the pair to a function on the observed leaves.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Observed leaves and the domain of the store (B1.4.1.4) -/

/-- A leaf is observed (B1.4.1.4; C35): its discipline, read in `K_C.SharedDiscipline`, is `Atomic`
or `Synchronized`. A `SharedMutable` leaf with no selected discipline is not observed. -/
def Observed (ks : KShared) (l : Nat) : Prop := AtomicLeaf ks l ∨ SyncLeaf ks l

instance (ks : KShared) (l : Nat) : Decidable (SyncLeaf ks l) := by
  unfold SyncLeaf; infer_instance

instance (ks : KShared) (l : Nat) : Decidable (Observed ks l) := by
  unfold Observed; infer_instance

/-- C35: a leaf has at most one discipline: it is not both `Atomic` and `Synchronized`. -/
theorem not_atomic_sync {ks : KShared} {l : Nat} (ha : AtomicLeaf ks l) (hs : SyncLeaf ks l) :
    False := by
  unfold AtomicLeaf at ha
  unfold SyncLeaf at hs
  rw [hs] at ha
  cases ha

/-- The domain of the logical store (B1.4.1.4): the leaves of usable places that are `Init` and
not observed. It depends on the state through usability and initialization only: the presence of
a stored authority does not enter it. -/
def VDomO (ks : KShared) (s : SC) (l : Nat) : Prop :=
  isLeaf s.P l ∧ s.flat.Usable l ∧ s.I l = .init ∧ ¬ Observed ks l

instance (ks : KShared) (s : SC) (l : Nat) : Decidable (VDomO ks s l) := by
  unfold VDomO; infer_instance

/-- The invariant of the domain (B1.4.1.4): the logical store has an entry exactly for the leaves
of `VDomO`, in both directions. -/
def VInvO (ks : KShared) (s : SC) (V : VStore) : Prop :=
  ∀ l, (V l).isSome = true ↔ VDomO ks s l

/-- The passive representation of stored authorities (B1.4.3, P09): for every active derived
authority `a` whose holder is a leaf `l` of the domain, the content of `l` is `rep a`. The function
`rep`, from the identity of an authority to a content, is a parameter: it is neither an encoding
nor a mark of authority in the memory model. A content confers no right: the holders, rights and
anchors are those of `S_C`. -/
def StoredRepr (rep : Nat → Nat) (ks : KShared) (s : SC) (V : VStore) : Prop :=
  ∀ l a, StoredBy s l a → VDomO ks s l → V l = some (rep a)

/-- B1.4.1.4: a leaf of the domain of milestone 2 that is not `Synchronized` is in the domain; a
leaf of the domain is in the domain of milestone 2 unless it holds a stored authority. -/
theorem vdomO_iff_vdom {ks : KShared} {s : SC} {l : Nat} :
    (VDom ks s l ∧ ¬ SyncLeaf ks l) ↔ (VDomO ks s l ∧ ¬ StoredAccess s l) := by
  unfold VDom VDomO Observed
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨⟨h1, h2, h3, fun h => h.elim h4 h6⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h3, fun h => h4 (.inl h), h5⟩, fun h => h4 (.inr h)⟩

/-! ## The observation domain (B1.4.1.4, B1.4.7) -/

/-- The `Synchronized` components of the observation of a request (B1.4.1.4; B1.4.7, P19): an
ordinary read of a region has one valid value for each `Synchronized` leaf of the region the
request names, whatever the use of the result; the other requests have none. The components are
independent, and no component is filtered by an event graph. -/
def SyncObs (ks : KShared) (K : TyContract) : EReq → Type
  | .kernel (.read _ ls) _ =>
    (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }
  | _ => Unit

/-- The observation domain of a request (B1.4.1.4; B1.4.7, P19): the components of `EObs`, which
for an ordinary read are those of the `Atomic` leaves of its region, and the `Synchronized`
components. An ordinary read thus has one component for each observed leaf of its region; the
other requests keep the domain `EObs`. -/
abbrev OObs (ks : KShared) (K : TyContract) (r : EReq) : Type := EObs ks K r × SyncObs ks K r

variable {ks : KShared} {K : TyContract}

/-- The component of the observation of an ordinary read at an observed leaf of its region
(B1.4.7, P19). -/
def OObs.comp {a : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    (o : OObs ks K (.kernel (.read a ls) w)) (l : Nat) (hl : l ∈ ls) (h : Observed ks l) :
    { v : Nat // K.Valid (K.tyOf l) v } :=
  if ha : AtomicLeaf ks l then o.1 l hl ha else o.2 l hl (h.resolve_left ha)

/-- The observation of an ordinary read made of one component for each observed leaf of its
region (B1.4.7, P19). -/
def OObs.ofComp {a : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    (f : (l : Nat) → l ∈ ls → Observed ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    OObs ks K (.kernel (.read a ls) w) :=
  (fun l hl ha => f l hl (.inl ha), fun l hl hs => f l hl (.inr hs))

/-- B1.4.7, P19: the observation of an ordinary read is one component for each observed leaf of its
region: the pair of the `Atomic` and `Synchronized` components and the function on the observed
leaves determine each other. -/
theorem OObs.comp_ofComp {a : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    (f : (l : Nat) → l ∈ ls → Observed ks l → { v : Nat // K.Valid (K.tyOf l) v }) (l : Nat)
    (hl : l ∈ ls) (h : Observed ks l) :
    (OObs.ofComp (w := w) f).comp l hl h = f l hl h := by
  unfold OObs.comp OObs.ofComp
  by_cases ha : AtomicLeaf ks l
  · simp only [ha, ↓reduceDIte]
  · simp only [ha, ↓reduceDIte]

/-- B1.4.7, P19: see `OObs.comp_ofComp`. -/
theorem OObs.ofComp_comp {a : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    (o : OObs ks K (.kernel (.read a ls) w)) : OObs.ofComp (w := w) o.comp = o := by
  refine Prod.ext ?_ ?_
  · funext l hl ha
    simp only [OObs.ofComp, OObs.comp, ha, ↓reduceDIte]
  · funext l hl hs
    have hna : ¬ AtomicLeaf ks l := fun ha => not_atomic_sync ha hs
    simp only [OObs.ofComp, OObs.comp, hna, ↓reduceDIte]

/-- The value that the step of a request observes for the `Synchronized` leaf `l`, if it observes
one (B1.4.1.4): the component of an ordinary read whose region contains `l`. -/
def EReq.syncAt : (r : EReq) → SyncObs ks K r → Nat → Option Nat
  | .kernel (.read _ ls) _, o, l =>
    if h : l ∈ ls ∧ SyncLeaf ks l then some (o l h.1 h.2).1 else none
  | _, _, _ => none

/-- The value that the step of a request observes for the leaf `l`, `Atomic` or `Synchronized`, if
it observes one (B1.4.1.4, B1.4.7). -/
def EReq.obsAtO (r : EReq) (o : OObs ks K r) (l : Nat) : Option Nat :=
  match r.obsAt o.1 l with
  | some v => some v
  | none => r.syncAt o.2 l

/-- A `Synchronized` component is observed by an ordinary read whose region contains the leaf. -/
theorem syncAt_some {r : EReq} {o : SyncObs ks K r} {l v : Nat} (h : r.syncAt o l = some v) :
    SyncLeaf ks l ∧ ∃ a ls w, r = .kernel (.read a ls) w ∧ l ∈ ls := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      simp only [EReq.syncAt] at h
      split at h
      · next hc => exact ⟨hc.2, a, ls, w, rfl, hc.1⟩
      · cases h
    | _ => cases h
  | _ => cases h

/-! ## Formation and inhabited domains (B1.4.7) -/

/-- The formation condition of a request (B1.4.7): every observed leaf that the request reads has a
valid value: the condition `EReq.WF` on the `Atomic` units, and the same on the `Synchronized`
leaves of the region of an ordinary read. It is a condition on the request and the contracts. -/
def EReq.WFO (ks : KShared) (K : TyContract) (r : EReq) : Prop :=
  r.WF ks K ∧
    match r with
    | .kernel (.read _ ls) _ => ∀ l ∈ ls, SyncLeaf ks l → ∃ v, K.Valid (K.tyOf l) v
    | _ => True

/-- A choice of one valid value for each leaf of a finite region that satisfies a decidable
condition. -/
theorem regionChoice (p : Nat → Prop) [DecidablePred p] : ∀ ls : List Nat,
    (∀ l ∈ ls, p l → ∃ v, K.Valid (K.tyOf l) v) →
    Nonempty ((l : Nat) → l ∈ ls → p l → { v : Nat // K.Valid (K.tyOf l) v })
  | [], _ => ⟨fun _ h _ => absurd h List.not_mem_nil⟩
  | x :: xs, h => by
    obtain ⟨f⟩ := regionChoice p xs fun l hl => h l (List.mem_cons_of_mem _ hl)
    by_cases hx : p x
    · obtain ⟨v, hv⟩ := h x List.mem_cons_self hx
      exact ⟨fun l hl ha =>
        if e : l = x then ⟨v, e ▸ hv⟩ else f l ((List.mem_cons.1 hl).resolve_left e) ha⟩
    · exact ⟨fun l hl ha =>
        if e : l = x then absurd (e ▸ ha) hx else f l ((List.mem_cons.1 hl).resolve_left e) ha⟩

/-- **B1.4.7**: a request is well formed exactly when its observation domain is inhabited. A
request whose domain is empty is not well formed. Fragment: every request, every contract. -/
theorem wfO_iff_obs (r : EReq) : r.WFO ks K ↔ Nonempty (OObs ks K r) := by
  unfold EReq.WFO
  rw [wf_iff_obs]
  constructor
  · rintro ⟨⟨o⟩, h⟩
    cases r with
    | kernel op w =>
      cases op with
      | read a ls =>
        obtain ⟨f⟩ := regionChoice (K := K) (fun l => SyncLeaf ks l) ls h
        exact ⟨(o, f)⟩
      | _ => exact ⟨(o, ())⟩
    | _ => exact ⟨(o, ())⟩
  · rintro ⟨o⟩
    refine ⟨⟨o.1⟩, ?_⟩
    cases r with
    | kernel op w =>
      cases op with
      | read a ls => exact fun l hl hs => ⟨(o.2 l hl hs).1, (o.2 l hl hs).2⟩
      | _ => trivial
    | _ => trivial

/-- Under a contract whose types are inhabited, every request is well formed (B1.4.7). -/
theorem wfO_of_inhabited (hK : K.Inhabited) (r : EReq) : r.WFO ks K := by
  refine ⟨wf_of_inhabited hK r, ?_⟩
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact fun l _ _ => hK (K.tyOf l)
    | _ => trivial
  | _ => trivial

end Ern.ControlFlow
