import Ern.ControlFlow.StoreEffect

/-!
# Evaluation model: shared material of the witnesses on the logical store

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.5. The design text is not normative; the frozen specifications prevail.

A typed contract with a non-`Atomic` leaf of a restricted type, the enriched instance on the
statics of `kAtomic` for chosen type contracts, deferred effect and initial store, and the
executor of the enriched instance with the completed result function.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The types of the leaves of the witnesses: the `Atomic` leaves 1 and 2 of `kAtomic` and the
leaf 5, which has no discipline, hold the values below 2; the type of every other leaf admits
every value. -/
def bTy (l : Nat) : Nat := if l = 1 ∨ l = 2 ∨ l = 5 then 2 else 0

/-- The typed contract of the witnesses on `kAtomic`, with a strong compare-and-exchange. -/
abbrev bK : TyContract := natContract bTy true

/-- The type contracts of the fragment on the witnesses (`domContracts`). -/
abbrev bT : TypeContracts := domContracts kAtomic bK

/-- The deferred effect of the fragment on the witnesses, for the residual content `n`, the same
for every authority and every leaf. -/
abbrev bD (n : Nat) : DeferredV := storeD kAtomic fun _ _ => n

/-- The enriched instance of the witnesses, for type contracts `T` and a deferred effect `D`. -/
abbrev bI (T : TypeContracts) (D : DeferredV) : OpInterface :=
  evalInterface kAtomic mutexLayout bK T D

/-- The initial logical store of the witnesses: the content 0 for the leaves 3, 4 and 5 of the
statics of `kAtomic`, which are usable, `Init`, not `Atomic` and hold no stored authority. -/
def bV0 : VStore := fun l => if l = 3 ∨ l = 4 ∨ l = 5 then some 0 else none

variable (T : TypeContracts) (D : DeferredV)

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def brq (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) : Prog (bI T D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `g l` for the unit `l`. -/
def bmv (c : Nat) (g : Nat → Nat := fun _ => 0) : Move (bI T D) :=
  ⟨c, natPick kAtomic bTy true g false⟩

/-- The initial configuration of a program on the statics of `kAtomic`, with the logical store
`V₀`. -/
def bInit (V₀ : VStore) (p : Prog (bI T D)) : Config (bI T D) :=
  evalInit kAtomic mutexLayout bK T D atomicStatics V₀ p

/-- The executor follows the schedule, with the completed results and no realization failure. -/
def bOk (V₀ : VStore) (p : Prog (bI T D)) (ms : List (Move (bI T D))) (pol : TrapPolicy) : Bool :=
  (evalIExec kAtomic mutexLayout bK T D).eok (noRealFail (bI T D))
    (evalResultB kAtomic mutexLayout bK T D) pol (bInit T D V₀ p) ms

/-- The trace of that run. -/
def bTrace (V₀ : VStore) (p : Prog (bI T D)) (ms : List (Move (bI T D))) (pol : TrapPolicy) :
    List (StepLabel (bI T D) × Config (bI T D)) :=
  (evalIExec kAtomic mutexLayout bK T D).etrace (noRealFail (bI T D))
    (evalResultB kAtomic mutexLayout bK T D) pol (bInit T D V₀ p) ms

/-- The last configuration of that run. -/
def bFinal (V₀ : VStore) (p : Prog (bI T D)) (ms : List (Move (bI T D))) (pol : TrapPolicy) :
    Config (bI T D) :=
  (evalIExec kAtomic mutexLayout bK T D).efinal (noRealFail (bI T D))
    (evalResultB kAtomic mutexLayout bK T D) pol (bInit T D V₀ p) ms

variable {T D}

/-- A schedule the executable check follows gives an enriched pre-execution with the completed
results (B1.1.8, B1.4.1.1). -/
theorem bPreExec {V₀ : VStore} {p : Prog (bI T D)} {ms : List (Move (bI T D))} {pol : TrapPolicy}
    (h : bOk T D V₀ p ms pol = true) :
    EPreExec (noRealFail (bI T D)) (evalResultB kAtomic mutexLayout bK T D) pol atomicStatics
      V₀ p (bTrace T D V₀ p ms pol) (bFinal T D V₀ p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-- The domain of a store given on the places of the statics of `kAtomic` is `VDom` when it is on
the seven places: no other identity is a usable place. -/
theorem vinv_of_seven {s : SC} {V : VStore} (hP : s.P.length = 7)
    (h : ∀ l, l < 7 → ((V l).isSome = true ↔ VDom kAtomic s l))
    (hV : ∀ l, 7 ≤ l → V l = none) : VInv kAtomic s V := by
  intro l
  by_cases hl : l < 7
  · exact h l hl
  · have hn : V l = none := hV l (Nat.le_of_not_lt hl)
    rw [hn]
    refine ⟨fun h' => Bool.noConfusion h', fun hd => ?_⟩
    have := hd.2.1.lt
    exact absurd (hP ▸ this) hl

end Ern.ControlFlow
