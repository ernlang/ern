import Ern.ControlFlow.Exec
import Ern.ControlFlow.RefExec

/-!
# Control flow: the executable check of the reference instance

A tool for witnesses (`formal/DESIGN.md`, "Representation"): an executable sufficient check of the
successful step and of the `fail` class of the reference instance, for contracts whose predicates
are decidable. It covers the labels the witnesses use: the inherited operations `derive`,
`release`, `read`, `write`, `pin`, `alloc`, `transfer`, `store`, `enterFrame`, `exitFrame` (Spec 1
§60–§75), `spawn` (C4), `terminate` (C7), `join` (C8), `newMutex` (C13), `acquire` (C16),
`readShared` (C37), the concurrent `writeShared` and the compare-and-exchange (C39). On any other
label it returns nothing. Each result it returns is a step of `LStep` (`refStep?_sound`); it says
nothing of the labels it does not cover, and nothing of the absence of a step.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Decidability of the atomic preconditions (C37, C39) -/

/-- The discipline is `Atomic(size, align)` (C35). -/
def isAtomicB : Option Discipline → Bool
  | some (.atomic _ _) => true
  | _ => false

/-- `isAtomicB` reads the discipline `Atomic(size, align)` of a leaf (C35). -/
theorem isAtomicB_iff (ks : KShared) (l : Nat) :
    isAtomicB (ks.SharedDiscipline l) = true ↔
      ∃ sz al, ks.SharedDiscipline l = some (.atomic sz al) := by
  cases ks.SharedDiscipline l with
  | none => simp [isAtomicB]
  | some d => cases d <;> simp [isAtomicB]

/-- Decidability of the preconditions of `readShared` (C37). -/
instance (ks : KShared) [DecidablePred ks.toK.SharedMutable] (s : SC) (c a l : Nat)
    (order : MemOrder) : Decidable (ReadSharedPre ks s c a l order) :=
  decidable_of_iff (Read3Pre (s.view c) a [l] ∧ ks.toK.SharedMutable l ∧
    isAtomicB (ks.SharedDiscipline l) = true ∧ ¬ ZeroAtomic ks l ∧ LoadOrderOK order)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, (isAtomicB_iff ks l).1 c, d, e⟩,
     fun ⟨a, b, c, d, e⟩ => ⟨a, b, (isAtomicB_iff ks l).2 c, d, e⟩⟩

/-- The discipline acceptance of an RMW (C39), as a Boolean. -/
def rmwOKB (ks : KShared) (region : List Nat) (ord : Option MemOrder) (v : Nat) : Bool :=
  match region with
  | [l] =>
    (match ks.SharedDiscipline l with
      | some (.atomic sz _) => decide (sz ≠ 0)
      | _ => false) && decide (AnnotatedOK (.rmw v) ord)
  | _ => false

/-- `rmwOKB` reads the discipline acceptance of an RMW (C39). -/
theorem rmwOKB_iff (ks : KShared) (region : List Nat) (ord : Option MemOrder) (v : Nat) :
    WriteDisciplineOK ks region ord (.rmw v) ↔ rmwOKB ks region ord v = true := by
  constructor
  · rintro ⟨l, sz, al, rfl, hd, hsz, ha⟩
    simp [rmwOKB, hd, hsz, ha]
  · intro h
    unfold rmwOKB at h
    split at h
    · rename_i l
      split at h
      · rename_i sz al hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨l, sz, al, rfl, hd, h.1, h.2⟩
      · simp at h
    · cases h

/-- Decidability of the discipline acceptance of a concurrent `writeShared` (C35, C38–C40). -/
instance (ks : KShared) (region : List Nat) (ord : Option MemOrder) (kind : WriteKind) :
    Decidable (WriteDisciplineOK ks region ord kind) :=
  match kind with
  | .store => inferInstance
  | .rmw v => decidable_of_iff _ (rmwOKB_iff ks region ord v).symm

/-- Decidability of the preconditions of the concurrent `writeShared` (C35, C38–C40). -/
instance (ks : KShared) [DecidablePred ks.toK.SharedMutable] (s : SC) (c a : Nat)
    (region : List Nat) (ord : Option MemOrder) (kind : WriteKind) :
    Decidable (WriteSharedCPre ks s c a region ord kind) :=
  decidable_of_iff (WriteSharedPre ks.toK (s.view c) a region ∧
    WriteDisciplineOK ks region ord kind ∧
    (kind ≠ .store → ∀ l ∈ region, (s.view c).I l = .init))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-! ## The executable check -/

section Check

variable (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]

/-- The resulting state of an inherited operation executed by `c`, when the check finds its
preconditions (Spec 1 §60–§75; C2). -/
def kernelStep? : KernelOp → Nat → SC → Option SC
  | .derive src region m, c, s =>
    if DerivePre (s.view c) src region m then some (s.set (deriveEff (s.view c) src region m))
    else none
  | .release a, c, s =>
    if ReleasePre (s.view c) a then some (s.set (releaseEff (s.view c) a)) else none
  | .read a ls, c, s => if Read3Pre (s.view c) a ls then some (s.set (s.view c)) else none
  | .write a ls, c, s =>
    if Write3Pre (s.view c) a ls then some (s.set (write3Eff (s.view c) ls)) else none
  | .pin p, c, s => if PinPre (s.view c) p then some (s.set (pinEff (s.view c) p)) else none
  | .alloc pr ow ls, c, s =>
    if AllocStatic ks.toK (s.view c) pr ow ls ∧ ks.toK.Satisfiable pr ls (s.view c) then
      some (s.set (allocEff (s.view c) ow ls))
    else none
  | .transfer src dst, c, s =>
    if TransferPreC ks.toK s c src dst then some (transferEffC s c src dst) else none
  | .store a p, c, s => if StorePreC s c a p then some (storeEffC s c a p) else none
  | .enter ps ls, c, s => if EnterPreC s c ps ls then some (enterEffC s c ps ls) else none
  | .exit, c, s => if ExitPreC ks.toK s c then some (exitEffC s c) else none
  | _, _, _ => none

/-- Every result of `kernelStep?` is an `ok` outcome of the inherited operation. -/
theorem kernelStep?_sound {op : KernelOp} {c : Nat} {s s' : SC}
    (h : kernelStep? ks op c s = some s') : opStepC ks.toK op c s (.ok s') := by
  cases op with
  | derive src region m =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact ⟨_, .ok ‹_›, rfl⟩
    · cases h
  | release a =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact ⟨_, .ok ‹_›, rfl⟩
    · cases h
  | read a ls =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact ⟨_, .ok ‹_›, rfl⟩
    · cases h
  | write a ls =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact ⟨_, .ok ‹_›, rfl⟩
    · cases h
  | pin p =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact ⟨_, .ok ‹_›, rfl⟩
    · cases h
  | alloc pr ow ls =>
    simp only [kernelStep?] at h
    split at h
    · rename_i hp
      cases h
      exact ⟨_, AllocStep.ok hp.1 hp.2, rfl⟩
    · cases h
  | transfer src dst =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact .ok ‹_›
    · cases h
  | store a p =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact .ok ‹_›
    · cases h
  | enter ps ls =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact .ok ‹_›
    · cases h
  | exit =>
    simp only [kernelStep?] at h
    split at h
    · cases h; exact .ok ‹_›
    · cases h
  | split => simp [kernelStep?] at h
  | depend => simp [kernelStep?] at h
  | writeShared => simp [kernelStep?] at h
  | unpin => simp [kernelStep?] at h
  | endUse => simp [kernelStep?] at h
  | free => simp [kernelStep?] at h

/-- The resulting state of a request of context `c` with its observation, when the check finds
its preconditions. -/
def refStep? : (r : RefReq) → Nat → RefObs r → RefState → Option RefState
  | .kernel op, c, _, st => (kernelStep? ks op c st.1).map fun s' => (s', st.2.1, st.2.2)
  | .spawn ps ls, c, _, st =>
    if SpawnPre st.1 c ps ls then some (spawnEff st.1 c ps ls, st.2.1, st.2.2) else none
  | .terminate, c, _, st =>
    if TermPre ks.toK st.1 c then some (termEffC st.1 c, st.2.1, st.2.2) else none
  | .join d, c, _, st =>
    if st.1.Live c ∧ OptP (st.1.C[d]?) (fun x => x.life = .done) False then some st else none
  | .newMutex g, c, _, st =>
    if NewMutexPre ks.toK L st.2.2 st.1 st.2.1 c g then
      some (st.1, st.2.1 ++ [⟨g, none⟩], st.2.2)
    else none
  | .acquire i, c, _, st =>
    match st.2.1[i]? with
    | some e =>
      if EntryAuth L st.1 e (st.1.view c).top ∧
          DeriveSyncPre (libKC ks L) st.2.1 st.1 c e.guarded then
        some (deriveSyncEff st.1 c e.guarded,
          st.2.1.set i { e with grant := some st.1.A.length }, st.2.2)
      else none
    | none => none
  | .readShared a l ord, c, _, st => if ReadSharedPre ks st.1 c a l ord then some st else none
  | .writeShared a region ord kind, c, _, st =>
    if WriteSharedCPre ks st.1 c a region ord kind then
      some (writeSharedCEff st.1 c region, st.2.1, st.2.2)
    else none
  | .cas a l succ fail, c, br, st =>
    if CasOrdersOK succ fail then
      match br with
      | .success v =>
        if WriteSharedCPre ks st.1 c a [l] (some succ) (.rmw v) then
          some (writeSharedCEff st.1 c [l], st.2.1, st.2.2)
        else none
      | .failure _ => if ReadSharedPre ks st.1 c a l fail then some st else none
    else none
  | .deriveSync _, _, _, _ => none
  | .unlock _, _, _, _ => none
  | .resetLock _, _, _, _ => none
  | .spawnVal _ _ _, _, _, _ => none
  | .newArena _ _, _, _, _ => none
  | .issue _ _ _, _, _, _ => none
  | .reset _, _, _, _ => none

/-- Every result of `refStep?` is a labelled step of the reference machine. -/
theorem refStep?_sound {r : RefReq} {c : Nat} {o : RefObs r} {st st' : RefState}
    (h : refStep? ks L r c o st = some st') : LStep ks L (refLabel r c o) st st' := by
  obtain ⟨s, reg, ar⟩ := st
  cases r with
  | kernel op =>
    simp only [refStep?, Option.map_eq_some_iff] at h
    obtain ⟨s', hs, rfl⟩ := h
    exact .kernel (kernelStep?_sound ks hs)
  | spawn ps ls =>
    simp only [refStep?] at h
    split at h
    · cases h; exact .spawn (.ok ‹_›)
    · cases h
  | terminate =>
    simp only [refStep?] at h
    split at h
    · cases h; exact .terminate (.ok ‹_›)
    · cases h
  | join d =>
    simp only [refStep?] at h
    split at h
    · rename_i hp
      cases h; exact .join (.ok hp.1 hp.2)
    · cases h
  | newMutex g =>
    simp only [refStep?] at h
    split at h
    · rename_i hp
      cases h
      exact .newMutex (st' := (s, reg ++ [⟨g, none⟩])) ⟨hp, rfl⟩
    · cases h
  | acquire i =>
    simp only [refStep?] at h
    split at h
    · rename_i e he
      split at h
      · rename_i hp
        cases h
        exact .acquire (st' := (deriveSyncEff s c e.guarded,
          reg.set i { e with grant := some s.A.length })) ⟨e, he, hp.1, hp.2, rfl⟩
      · cases h
    · cases h
  | readShared a l ord =>
    simp only [refStep?] at h
    split at h
    · cases h; exact .readShared (.ok ‹_›)
    · cases h
  | writeShared a region ord kind =>
    simp only [refStep?] at h
    split at h
    · cases h; exact .writeShared (.ok ‹_›)
    · cases h
  | cas a l succ fail =>
    simp only [refStep?] at h
    split at h
    · rename_i ho
      cases o with
      | success v =>
        simp only at h
        split at h
        · cases h; exact .cas (.inr ⟨ho, .ok ‹_›⟩)
        · cases h
      | failure v =>
        simp only at h
        split at h
        · cases h; exact .cas (.inr ⟨ho, .ok ‹_›⟩)
        · cases h
    · cases h
  | deriveSync g => simp [refStep?] at h
  | unlock i => simp [refStep?] at h
  | resetLock i => simp [refStep?] at h
  | spawnVal ps ls vs => simp [refStep?] at h
  | newArena sto i => simp [refStep?] at h
  | issue i region dst => simp [refStep?] at h
  | reset i => simp [refStep?] at h

/-- The `fail` of `alloc` (Spec 1 §71), as a Boolean; the check does not cover the `fail` of
`issue`. -/
def refFail? : (r : RefReq) → Nat → RefObs r → RefState → Bool
  | .kernel (.alloc pr ow ls), c, _, st =>
    decide (AllocStatic ks.toK (st.1.view c) pr ow ls ∧ ¬ ks.toK.Satisfiable pr ls (st.1.view c))
  | _, _, _, _ => false

omit [DecidablePred ks.toK.Pinned] in
/-- Every `true` of `refFail?` is a request of class `fail` (Spec 1 §58, §71). -/
theorem refFail?_sound {r : RefReq} {c : Nat} {o : RefObs r} {st : RefState}
    (h : refFail? ks r c o st = true) : refFail ks r c st := by
  cases r with
  | kernel op =>
    cases op with
    | alloc pr ow ls =>
      simp only [refFail?, decide_eq_true_eq] at h
      exact ⟨.fail, AllocStep.fail h.1 h.2, rfl⟩
    | _ => simp [refFail?] at h
  | _ => simp [refFail?] at h

/-- The executable check of the reference instance. -/
def refIExec : IExec (refInterface ks L) where
  step? := refStep? ks L
  fail? := refFail? ks
  step?_sound := refStep?_sound ks L
  fail?_sound := refFail?_sound ks

end Check

/-! ## Observations of a schedule (C37, C39) -/

/-- The observation a move supplies: the value `v` for a `readShared`; for a compare-and-exchange,
the success branch when `succ` holds, the failure branch otherwise, with the value `v`. -/
def refPick (v : Nat) (succ : Bool) : (r : RefReq) → RefObs r
  | .readShared .. => v
  | .cas .. => if succ then CasBranch.success v else CasBranch.failure v
  | .kernel _ => ()
  | .spawn .. => ()
  | .terminate => ()
  | .join _ => ()
  | .deriveSync _ => ()
  | .newMutex _ => ()
  | .acquire _ => ()
  | .unlock _ => ()
  | .resetLock _ => ()
  | .spawnVal .. => ()
  | .newArena .. => ()
  | .issue .. => ()
  | .reset _ => ()
  | .writeShared .. => ()

/-- A move of context `c` supplying the value `v` (and the failure branch) where an observation is
needed. -/
def mv (ks : KShared) (L : MutexLayout) (c : Nat) (v : Nat := 0) (succ : Bool := false) :
    Move (refInterface ks L) :=
  ⟨c, refPick v succ⟩

end Ern.ControlFlow
