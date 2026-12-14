import Ern.ControlFlow.ScopeRuns
import Ern.ControlFlow.UnitCapacity
import Ern.ControlFlow.UnitHygiene
import Ern.ControlFlow.Reference

/-!
# Structured control on the reference instance: requests, hygiene, invariants

Exploratory formalization of block B2 of the control flow design text, sections B2.1.4, B2.1.5
and B2.8.3, on the reference instance of the operation interface (Spec 2, C2; Spec 1 §58, §70,
§71):

* `refOps`: the terminal request of a unit is `free r auth` (Spec 1 §70); the identity of the root
  created by an allocation is the number of places of the state (Spec 1 §71);
* `ScopeAlloc`, `refUsize`: the allocation request of a scope and its size;
* `Hyg`: the hygiene of a program for a provider and its slots (B2.1.4);
* `kunits`, `UnitsLive`, `UnitsExact`: the units of a context and their coherence with the
  storage (B2.1.1, B2.1.4, B2.2.2);
* `free_noFail`, `alloc_fail_iff`, `alloc_newRoot`: the classes of the instance.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel B2

/-! ## The instance (Spec 1 §70, §71; C2) -/

/-- **The reference instance of the structured machine** (Spec 1 §70, §71; C2): the terminal
request of the unit of root `r` is `free r auth`, for the deallocation authority `auth`; the root
created by the successful step of an allocation request from a state is the place of index the
number of places of that state. -/
def refOps (ks : KShared) (L : MutexLayout) (auth : Nat) : ScopeOps (refInterface ks L) where
  freeReq r := ⟨.kernel (.free r auth), rfl⟩
  newRoot _ st := st.1.P.length

/-- A shape with a single root, placed first (Spec 1 §71.1): its first element has no parent and
every other element has one. -/
def RootFirst (shape : LocalShape) : Prop :=
  ∃ n rest, shape = (none, n) :: rest ∧ ∀ e ∈ rest, e.1 ≠ none

/-- The allocation request of a scope (Spec 1 §71; B2.1.4): `alloc pr sl shape` from the provider
`pr` for one of the `slots`, with a shape of single root placed first. -/
def ScopeAlloc (pr : Nat) (slots : List Nat) (r : RefReq) : Prop :=
  ∃ sl shape, r = .kernel (.alloc pr sl shape) ∧ sl ∈ slots ∧ RootFirst shape

/-- The size of an allocation request (B2.1.4, counted in places): the length of its shape; `0`
for any other request. -/
def refUsize : RefReq → Nat
  | .kernel (.alloc _ _ shape) => shape.length
  | _ => 0

/-! ## Hygiene (B2.1.4) -/

section Hyg

variable {ks : KShared} {L : MutexLayout}

mutual

/-- **Hygiene of a program** (B2.1.4: the internal names are not source bindings): for every
environment, the request of an operation is a kernel operation hygienic for the provider `pr` and
the `slots` (`HygOp`); the allocation request of a scope is of the form of `ScopeAlloc`;
recursively, bodies of actions and failure continuations included. -/
def Hyg (slots : List Nat) (pr : Nat) : SProg (refInterface ks L) → Prop
  | .skip => True
  | .seq p q => Hyg slots pr p ∧ Hyg slots pr q
  | .op req _ _ h => (∀ e, ∃ op, (req e).1 = .kernel op ∧ HygOp slots pr op) ∧ HygH slots pr h
  | .ite _ p q => Hyg slots pr p ∧ Hyg slots pr q
  | .loop b => Hyg slots pr b
  | .xfer _ _ => True
  | .block _ b => Hyg slots pr b
  | .scope a _ h b => ScopeAlloc pr slots a.1 ∧ HygH slots pr h ∧ Hyg slots pr b
  | .defer _ a => Hyg slots pr a

/-- Hygiene of a failure handling (B2.1.4): that of its continuation. -/
def HygH (slots : List Nat) (pr : Nat) : SHandler (refInterface ks L) → Prop
  | .cont p => Hyg slots pr p
  | .trap => True

end

/-- Hygiene as a program predicate (B2.1.4). -/
def HygP (slots : List Nat) (pr : Nat) (p : SProg (refInterface ks L)) (_ : List Target) : Prop :=
  Hyg slots pr p

theorem hygP_pred (slots : List Nat) (pr : Nat) : ProgPred (HygP (ks := ks) (L := L) slots pr) where
  seq h := h
  ite h := h
  op h := h.2
  scopeH h := h.2.1
  scopeB h := h.2.2
  block h := h
  loop h := h
  defer h := h
  named h := h
  miss _ h := h

end Hyg

/-! ## Units of a context (B2.1.1, B2.2.2, B2.8.1) -/

/-- The roots of the units of a continuation, from the top down: those of its items `act (unit r)`
and `closing (unit r)`. -/
def kunits {I : OpInterface} (k : List (SKont I)) : List Nat := unitsOf (itemsOf k)

section Units

variable {ks : KShared} {L : MutexLayout}

/-- **Live units** (B2.1.1, B2.1.4, B2.2.2): the roots of the units of the context `c` are pairwise
distinct, and each is a unit in the view of `c`. -/
def UnitsLive (slots : List Nat) (cfg : SConfig (refInterface ks L)) (c : Nat) : Prop :=
  ∀ th, cfg.thr c = some th →
    (kunits th.kont).Nodup ∧ ∀ r ∈ kunits th.kont, IsUnit (cfg.st.1.view c) slots r

/-- **Exact units** (B2.1.1, B2.1.4): every unit in the view of the context `c` is the root of one
of its unit items. -/
def UnitsExact (slots : List Nat) (cfg : SConfig (refInterface ks L)) (c : Nat) : Prop :=
  ∀ th, cfg.thr c = some th → ∀ u, IsUnit (cfg.st.1.view c) slots u → u ∈ kunits th.kont

end Units

/-! ## Classes of the instance (Spec 1 §58, §70, §71; C2) -/

section Classes

variable {ks : KShared} {L : MutexLayout}

/-- **The terminal request has no class `fail`** (Spec 1 §70: `ok` and `reject` only; C2): the
instance is regular. -/
theorem free_noFail (auth : Nat) : (refOps ks L auth).Regular := by
  intro r c o st h
  obtain ⟨o₃, hR, ho⟩ := (h : ViewStep (FreeStep ks.toK r auth) c st.1 .fail)
  cases o₃ with
  | ok _ => cases ho
  | reject => cases ho
  | fail => exact free_never_fails hR

/-- **The class `fail` of an allocation request** (Spec 1 §71 outcomes, §58; C2): exactly when the
static preconditions hold in the view of the context and `K.Satisfiable` is false there. -/
theorem alloc_fail_iff {pr ow c : Nat} {ls : LocalShape} {o : RefObs (.kernel (.alloc pr ow ls))}
    {st : RefState} :
    (refInterface ks L).fail (.kernel (.alloc pr ow ls)) c o st ↔
      AllocStatic ks.toK (st.1.view c) pr ow ls ∧ ¬ ks.toK.Satisfiable pr ls (st.1.view c) := by
  constructor
  · intro h
    obtain ⟨o₃, hR, ho⟩ := (h : ViewStep (AllocStep ks.toK pr ow ls) c st.1 .fail)
    cases hR with
    | ok _ _ => cases ho
    | reject _ => cases ho
    | fail hst hns => exact ⟨hst, hns⟩
  · rintro ⟨hst, hns⟩
    exact (⟨.fail, .fail hst hns, rfl⟩ : ViewStep (AllocStep ks.toK pr ow ls) c st.1 .fail)

/-- An `ok` step of an allocation request by `c` is the effect of `alloc` on the view of `c`,
written back (Spec 1 §71; C2). -/
theorem alloc_step_view {pr ow c : Nat} {ls : LocalShape} {o : RefObs (.kernel (.alloc pr ow ls))}
    {st st' : RefState} (h : (refInterface ks L).step (.kernel (.alloc pr ow ls)) c o st st') :
    AllocStep ks.toK pr ow ls (st.1.view c) (.ok (allocEff (st.1.view c) ow ls)) ∧
      st' = (st.1.set (allocEff (st.1.view c) ow ls), st.2.1, st.2.2) := by
  generalize hl : refLabel (.kernel (.alloc pr ow ls)) c o = l at h
  cases h with
  | kernel h' =>
    cases hl
    obtain ⟨o₃, hR, ho⟩ := (h' : ViewStep (AllocStep ks.toK pr ow ls) c _ _)
    cases hR with
    | ok hst hs => cases ho; exact ⟨.ok hst hs, rfl⟩
    | fail => cases ho
    | reject => cases ho
  all_goals cases hl

/-- **The root created by an allocation** (Spec 1 §71, `ok` effect; C2): after the successful step
of `alloc pr sl shape` by `c` from `st`, the place of index `newRoot` is an `OwnedRoot` of owner
`sl` in the view of `c`, and it was no place of `st`. -/
theorem alloc_newRoot (auth : Nat) {pr sl c : Nat} {shape : LocalShape}
    {o : RefObs (.kernel (.alloc pr sl shape))} {st st' : RefState}
    (h : (refInterface ks L).step (.kernel (.alloc pr sl shape)) c o st st') :
    OwnedRoot (st'.1.view c) ((refOps ks L auth).newRoot (.kernel (.alloc pr sl shape)) st) ∧
      OptP ((st'.1.view c).P[(refOps ks L auth).newRoot (.kernel (.alloc pr sl shape)) st]?)
        (fun pl => pl.owner = .place sl) False ∧
      ¬ (refOps ks L auth).newRoot (.kernel (.alloc pr sl shape)) st < st.1.P.length := by
  obtain ⟨hA, rfl⟩ := alloc_step_view h
  have hf := alloc_ok_facts hA
  exact ⟨hf.2.2.2.1, hf.2.2.2.2.1, Nat.lt_irrefl _⟩

end Classes

end Ern.ControlFlow
