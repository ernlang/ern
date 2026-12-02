import Ern.ControlFlow.RefExecutor
import Ern.ConcurrencyModel.WitnessBase

/-!
# Control flow witnesses: shared material

Shared material of the witness modules of the control layer: decidable equality of requests, the
realization parameters of the witnesses, short forms for the programs, and the reading of the
last configuration of a schedule. Witness traces are built from the initial state of Spec 1 §47
by steps, with the executable check of `Ern.ControlFlow.RefExecutor`; the expected verdict of a
witness comes from the clause it cites, never from the model.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

deriving instance DecidableEq for KernelOp
deriving instance DecidableEq for RefReq

variable {ks : KShared} {L : MutexLayout}

/-! ## Realization parameters (B1.3.5) -/

/-- The realization-fallible requests of the witnesses: `enterFrame`, `spawn` and by-value
`spawn` (B1.3.5; Spec 1 §72; C4, C5). -/
def refFallible (r : RefReq) : Prop := refKind r = .enter ∨ refKind r = .create

/-- Decidability of `refFallible` (B1.3.5). -/
instance : DecidablePred refFallible := fun r => by unfold refFallible; infer_instance

/-- Realization parameters where the realization of the fallible requests is available exactly for
the contexts satisfying `ok` (B1.3.5): availability is a parameter of the execution context. -/
def availFor (ks : KShared) (L : MutexLayout) (ok : Nat → Bool) :
    RealParams (refInterface ks L) where
  fallible := refFallible
  avail _ c _ := ok c = true
  fallible_kind _ h := h

/-- Decidability of the fallible requests of `availFor` (B1.3.5). -/
instance (ok : Nat → Bool) : DecidablePred (availFor ks L ok).fallible :=
  fun r => inferInstanceAs (Decidable (refFallible r))

/-- Decidability of the availability of `availFor` (B1.3.5). -/
instance (ok : Nat → Bool) : ∀ r c st, Decidable ((availFor ks L ok).avail r c st) :=
  fun _ c _ => inferInstanceAs (Decidable (ok c = true))

/-- Realization always available. -/
abbrev availAll (ks : KShared) (L : MutexLayout) : RealParams (refInterface ks L) :=
  availFor ks L fun _ => true

/-- Realization never available. -/
abbrev availNone (ks : KShared) (L : MutexLayout) : RealParams (refInterface ks L) :=
  availFor ks L fun _ => false

/-! ## Short forms for programs -/

/-- An operation with a fixed ordinary request, no written value, an optional binding of its
observation, and a failure handling (`trap` by default). -/
def rq (ks : KShared) (L : MutexLayout) (r : RefReq) (hr : refKind r = .plain := by rfl)
    (x : Option Nat := none) (h : Handler (refInterface ks L) := .trap) :
    Prog (refInterface ks L) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x h

/-- A `frame` with a fixed entry request `enterFrame(ps, ls)` (Spec 1 §72). -/
def fr (ks : KShared) (L : MutexLayout) (ps : List Nat) (ls : LocalShape)
    (h : Handler (refInterface ks L)) (body : Prog (refInterface ks L)) :
    Prog (refInterface ks L) :=
  .frame (fun _ => ⟨.kernel (.enter ps ls), rfl⟩) h body

/-- A `spawn` with a fixed creation request `spawn(ps, ls)` (C4). -/
def sp (ks : KShared) (L : MutexLayout) (ps : List Nat) (ls : LocalShape)
    (h : Handler (refInterface ks L)) (body : Prog (refInterface ks L)) (x : Option Nat := none) :
    Prog (refInterface ks L) :=
  .spawn (fun _ => ⟨.spawn ps ls, rfl⟩) h body x

/-- A sequence of programs. -/
def seqs (ks : KShared) (L : MutexLayout) : List (Prog (refInterface ks L)) →
    Prog (refInterface ks L)
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqs ks L ps)

/-- `n` moves of context `c`, with the trivial observation. -/
def mvs (ks : KShared) (L : MutexLayout) (c n : Nat) : List (Move (refInterface ks L)) :=
  List.replicate n (mv ks L c)

/-! ## Reading the last configuration of a schedule -/

/-- A context in front of a request of class `reject` has a pending request of class `reject`
(B1.2.5). -/
theorem pendingReject_of {cfg : Config (refInterface ks L)} {c : Nat} {r : RefReq}
    (hf : cfg.front? c = some r) (hr : ∀ o, refReject ks L r c o cfg.st) : cfg.PendingReject c :=
  ⟨r, fronts_of_front? hf, hr⟩

/-- A context in front of a legal request that is not enabled waits legally (B1.3.1). -/
theorem legalWait_of {cfg : Config (refInterface ks L)} {c : Nat} {r : RefReq}
    (hf : cfg.front? c = some r) (hn : refNotEnabled L r c cfg.st) : cfg.LegalWait c :=
  ⟨r, fronts_of_front? hf, fun _ => hn⟩

/-- A schedule the executable check follows gives a pre-execution (B1.1.8). -/
theorem preExec_of_ok [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
    [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] {P : RealParams (refInterface ks L)}
    [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)] {pol : TrapPolicy}
    {statics : Statics} {p : Prog (refInterface ks L)} {ms : List (Move (refInterface ks L))}
    (h : (refIExec ks L).ok P pol (refInit ks L statics p) ms = true) :
    PreExec P pol statics p ((refIExec ks L).trace P pol (refInit ks L statics p) ms)
      ((refIExec ks L).final P pol (refInit ks L statics p) ms) :=
  IExec.run_of_ok _ _ h

end Ern.ControlFlow
