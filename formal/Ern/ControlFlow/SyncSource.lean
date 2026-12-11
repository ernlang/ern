import Ern.ControlFlow.ObsExec

/-!
# Evaluation model with two content regimes: the source of a `Synchronized` observation

Exploratory formalization of the design text, section B1.4.1.4 and B1.6 (P29); C33, C44, C51 item
2(d). The design text is not normative; the frozen specifications prevail.

The value that a step observes for a `Synchronized` leaf is justified by a fixing step that is
maximal for `hb`, or by the declared initial content. It is a relation of the control-flow model:
no `rf` edge is added on a leaf that is not `Atomic` and no object of the reference is extended.

* `EReq.plainW`, `fixS` : a step fixes a `Synchronized` leaf when it writes it by an ordinary write
  or by a non-atomic `writeShared`; its content is the written content.
* `SrcStep`, `InitEligible`, `SrcInit`, `Justified` : the source of an observation.
* `SyncCorr`, `ContentJustified` : every observed component is justified; with the correspondence
  of values of the `Atomic` units, the justified executions.

None of these conditions supposes the validity of a value, `SafeConcurrentTrace` or the
uniqueness of a source.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {K : TyContract}

/-! ## Fixing steps (B1.4.1.4) -/

/-- The content that a request writes in the leaf `l` by an ordinary write (Spec 1 §67) or by a
`writeShared` of kind `store`, inherited or concurrent (Spec 1 §68; C39), if it writes it. It is an
operand of the request: it depends on no observation. The memory order of a concurrent `store`
applies to the `Atomic` leaf of its region only (C39): the write of every other leaf of the
region, in particular of a `Synchronized` leaf of a composite region (C38; `witness_d1`), is not
atomic (C36), whatever the annotation. -/
def EReq.plainW : EReq → Nat → Option Nat
  | .kernel (.write _ ls) w, l => if l ∈ ls then some (w l) else none
  | .kernel (.writeShared _ ls) w, l => if l ∈ ls then some (w l) else none
  | .store _ region _ w, l => if l ∈ region then some (w l) else none
  | _, _ => none

/-- The content of `EReq.plainW` is the content `EReq.written` of the step, for every
observation. -/
theorem plainW_written {r : EReq} {l v : Nat} (o : EObs ks K r) (h : r.plainW l = some v) :
    r.written o l = some v := by
  cases r with
  | kernel op w =>
    cases op with
    | write a ls => exact h
    | writeShared a ls => exact h
    | _ => cases h
  | store a region ord w => exact h
  | _ => cases h

/-- The content that the step of rank `k` fixes in the `Synchronized` leaf `l` (B1.4.1.4; C36), if
it fixes it: the step writes `l` by an ordinary write or by a `writeShared` of kind `store`,
whose write of a `Synchronized` leaf is not atomic. -/
def fixS (ks : KShared) (steps : List (ObsRec ks K)) (l k : Nat) : Option Nat :=
  if SyncLeaf ks l then steps[k]?.bind fun y => y.req.plainW l else none

/-- A fixing step is a step of the list. -/
theorem fixS_lt {steps : List (ObsRec ks K)} {l k : Nat} (h : (fixS ks steps l k).isSome = true) :
    k < steps.length := by
  unfold fixS at h
  split at h
  · cases hk : steps[k]? with
    | none => rw [hk] at h; cases h
    | some y => exact (List.getElem?_eq_some_iff.1 hk).1
  · cases h

/-- A fixed leaf is `Synchronized`. -/
theorem fixS_sync {steps : List (ObsRec ks K)} {l k : Nat}
    (h : (fixS ks steps l k).isSome = true) : SyncLeaf ks l := by
  unfold fixS at h
  split at h
  · assumption
  · cases h

/-! ## Sources (B1.4.1.4; B1.6, P29) -/

section Source

variable {E U V S : Type}

instance (G : Events.Graph E Nat U V S) (ρ : StepEvents E) [DecidableRel G.HB] (i j : Nat) :
    Decidable (StepPrec G ρ i j) :=
  match hi : ρ.ev i, hj : ρ.ev j with
  | some a, some b =>
    if h : G.HB a b then isTrue ⟨a, b, hi, hj, h⟩
    else isFalse fun ⟨a', b', ha, hb, h'⟩ => by
      rw [hi] at ha; rw [hj] at hb; cases ha; cases hb; exact h h'
  | none, _ => isFalse fun ⟨a', _, ha, _, _⟩ => by rw [hi] at ha; cases ha
  | some _, none => isFalse fun ⟨_, b', _, hb, _⟩ => by rw [hj] at hb; cases hb

/-- The step `k` is a source of the step `j` for the `Synchronized` leaf `l` (B1.4.1.4; C33): `k`
fixes `l`; `k` and `j` have an event and `hb` relates the event of `k` to the event of `j`; no step
that fixes `l` has its event after the event of `k` and before the event of `j` for `hb`. -/
def SrcStep (ks : KShared) (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S)
    (ρ : StepEvents E) (j l k : Nat) : Prop :=
  (fixS ks steps l k).isSome = true ∧ StepPrec G ρ k j ∧
    ∀ k', (fixS ks steps l k').isSome = true → ¬ (StepPrec G ρ k k' ∧ StepPrec G ρ k' j)

/-- The initial content of the leaf `l` is still eligible for the step `j` (B1.6, P29): `l` is a
leaf of a usable place and `Init` in the state `st₀` at the entry, and in the state before each
step up to `j`: it is the storage identity initialized at the entry, with no end of validity,
movement or loss of initialization since. In the fragment the identity of a place is never
reused. -/
def InitEligible (st₀ : EState) (steps : List (ObsRec ks K)) (j l : Nat) : Prop :=
  (isLeaf st₀.1.1.P l ∧ st₀.1.1.flat.Usable l ∧ st₀.1.1.I l = .init) ∧
    ∀ m, m ≤ j → OptP steps[m]? (fun y =>
      isLeaf y.pre.1.1.P l ∧ y.pre.1.1.flat.Usable l ∧ y.pre.1.1.I l = .init) True

/-- `InitEligible` with its quantifier over a list. -/
theorem initEligible_iff {st₀ : EState} {steps : List (ObsRec ks K)} {j l : Nat} :
    InitEligible st₀ steps j l ↔
      ((isLeaf st₀.1.1.P l ∧ st₀.1.1.flat.Usable l ∧ st₀.1.1.I l = .init) ∧
        ∀ m ∈ List.range (j + 1), OptP steps[m]? (fun y =>
          isLeaf y.pre.1.1.P l ∧ y.pre.1.1.flat.Usable l ∧ y.pre.1.1.I l = .init) True) :=
  and_congr Iff.rfl
    ⟨fun h m hm => h m (Nat.le_of_lt_succ (List.mem_range.1 hm)),
     fun h m hm => h m (List.mem_range.2 (Nat.lt_succ_of_le hm))⟩

instance (st₀ : EState) (steps : List (ObsRec ks K)) (j l : Nat) :
    Decidable (InitEligible st₀ steps j l) :=
  decidable_of_iff _ initEligible_iff.symm

/-- The step `j` has the initial source for the `Synchronized` leaf `l` (B1.4.1.4; B1.6, P29): no
step that fixes `l` has its event before the event of `j` for `hb`, and the initial content of `l`
is still eligible for `j`. The absence of a fixing step alone justifies no value. -/
def SrcInit (ks : KShared) (st₀ : EState) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (j l : Nat) : Prop :=
  (∀ k, (fixS ks steps l k).isSome = true → ¬ StepPrec G ρ k j) ∧ InitEligible st₀ steps j l

/-- The value `v` is justified for the observation of the `Synchronized` leaf `l` by the step `j`
(B1.4.1.4; C33, C44, C51 item 2(d)): a source step fixes the content `v` in `l`, or `j` has the
initial source and the declared initial content `init0 l` is `v`. It is a relation: no uniqueness
is required. -/
def Justified (ks : KShared) (st₀ : EState) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (init0 : Nat → Nat) (j l v : Nat) : Prop :=
  (∃ k, SrcStep ks steps G ρ j l k ∧ fixS ks steps l k = some v) ∨
    (SrcInit ks st₀ steps G ρ j l ∧ init0 l = v)

/-- **The correspondence of the `Synchronized` observations** (B1.4.1.4; B1.8, P35): every
component that a step observes for a `Synchronized` leaf is justified. -/
def SyncCorr (ks : KShared) (st₀ : EState) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (init0 : Nat → Nat) : Prop :=
  ∀ j x l v, steps[j]? = some x → x.req.syncAt x.obs.2 l = some v →
    Justified ks st₀ steps G ρ init0 j l v

/-- **The justified executions** (B1.8, P35): the correspondence of values `ValueCorr` on the
steps of the instance, for the `Atomic` units, and the correspondence of the `Synchronized`
observations. Neither supposes the validity of a value, `SafeConcurrentTrace` or the uniqueness
of a source. -/
def ContentJustified {U' S' : Type} (ks : KShared) (st₀ : EState) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U' Nat S') (ρ : StepEvents E) (init0 : Nat → Nat) : Prop :=
  ValueCorr ks (steps.map ObsRec.toE) G ρ ∧ SyncCorr ks st₀ steps G ρ init0

/-! ## Bounded forms, for decision -/

variable {steps : List (ObsRec ks K)} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}

/-- `SrcStep` with its quantifier bounded by the length of the list. -/
theorem srcStep_iff {j l k : Nat} :
    SrcStep ks steps G ρ j l k ↔
      ((fixS ks steps l k).isSome = true ∧ StepPrec G ρ k j ∧
        ∀ k' ∈ List.range steps.length, (fixS ks steps l k').isSome = true →
          ¬ (StepPrec G ρ k k' ∧ StepPrec G ρ k' j)) :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun k' _ => h3 k'⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun k' hk => h3 k' (List.mem_range.2 (fixS_lt hk)) hk⟩⟩

instance [DecidableRel G.HB] (j l k : Nat) : Decidable (SrcStep ks steps G ρ j l k) :=
  decidable_of_iff _ srcStep_iff.symm

/-- `SrcInit` with its quantifier bounded by the length of the list. -/
theorem srcInit_iff {st₀ : EState} {j l : Nat} :
    SrcInit ks st₀ steps G ρ j l ↔
      ((∀ k ∈ List.range steps.length, (fixS ks steps l k).isSome = true → ¬ StepPrec G ρ k j) ∧
        InitEligible st₀ steps j l) :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun k _ => h1 k, h2⟩,
   fun ⟨h1, h2⟩ => ⟨fun k hk => h1 k (List.mem_range.2 (fixS_lt hk)) hk, h2⟩⟩

instance [DecidableRel G.HB] (st₀ : EState) (j l : Nat) :
    Decidable (SrcInit ks st₀ steps G ρ j l) :=
  decidable_of_iff _ srcInit_iff.symm

/-- `Justified` with its quantifier bounded by the length of the list. -/
theorem justified_iff {st₀ : EState} {init0 : Nat → Nat} {j l v : Nat} :
    Justified ks st₀ steps G ρ init0 j l v ↔
      ((∃ k ∈ List.range steps.length, SrcStep ks steps G ρ j l k ∧ fixS ks steps l k = some v) ∨
        (SrcInit ks st₀ steps G ρ j l ∧ init0 l = v)) := by
  unfold Justified
  refine or_congr ⟨fun ⟨k, h1, h2⟩ => ⟨k, List.mem_range.2 (fixS_lt h1.1), h1, h2⟩,
    fun ⟨k, _, h1, h2⟩ => ⟨k, h1, h2⟩⟩ Iff.rfl

instance [DecidableRel G.HB] (st₀ : EState) (init0 : Nat → Nat) (j l v : Nat) :
    Decidable (Justified ks st₀ steps G ρ init0 j l v) :=
  decidable_of_iff _ justified_iff.symm

end Source

end Ern.ControlFlow
