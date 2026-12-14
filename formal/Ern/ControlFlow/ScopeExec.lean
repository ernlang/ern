import Ern.ControlFlow.ScopeRefCap
import Ern.ControlFlow.RefExecutor

/-!
# Structured control: a scheduled executor for witnesses

A tool for witnesses, not a semantics (`formal/DESIGN.md`, "Representation"), for the structured
machine of B2.8.1 of the control flow design text.

* `sstepX`, `srunX`: given an executable check of the successful step and of the `fail` class of
  an interface (`IExec`), the step of the structured machine that a move takes, and the run along
  a schedule; every computed step is a step (`sstepX_sound`), every computed run is a run
  (`srunX_sound`). The executor decides nothing about the absence of a step.
* `refStepB?`, `refIExecB`: the executable check of the reference instance extended with `free`
  (Spec 1 §70) and `endUse` (Spec 1 §69), which the structured machine emits.
* `refRej?`: an executable sufficient check of the class `reject` of the operations `read`,
  `write`, `free`, `endUse`, `transfer` and `store` (Spec 1 §58, §63, §66, §67, §69, §70; C2).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The executor of the structured machine -/

section Machine

variable {I : OpInterface} (X : IExec I) (S : ScopeOps I)

/-- No control state of the table has trapped. -/
def noTrapB (l : List (Nat × SThread I)) : Bool := l.all fun e => !e.2.trapped

/-- A control state of the table belongs to it. -/
theorem sget_mem_of {c : Nat} {th : SThread I} :
    ∀ {l : List (Nat × SThread I)}, sget c l = some th → (c, th) ∈ l
  | [], h => by cases h
  | (d, u) :: l, h => by
    simp only [sget] at h
    by_cases hd : d = c
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst hd; subst h; exact .head _
    · simp only [hd, ↓reduceIte] at h
      exact .tail _ (sget_mem_of h)

/-- A table with no trapped control state has no trapped context. -/
theorem noTrapB_sound {cfg : SConfig I} (h : noTrapB cfg.threads = true) :
    ¬ cfg.SomeTrapped := by
  rintro ⟨c, th, hth, ht⟩
  have := List.all_eq_true.1 h _ (sget_mem_of hth)
  simp only [ht, Bool.not_true, Bool.false_eq_true] at this

/-- The step that a move takes from a configuration of the structured machine, if the executor
finds one (B2.8.1). -/
def sstepX (cfg : SConfig I) (m : Move I) : Option (StepLabel I × SConfig I) :=
  if noTrapB cfg.threads then
    match cfg.thr m.ctx with
    | none => none
    | some th =>
      match th.head S with
      | .ctl => th.ctlStep.map fun th' => (.ctl m.ctx, ⟨cfg.st, sset m.ctx th' cfg.threads⟩)
      | .req r h =>
        match X.step? r m.ctx (m.pick r) cfg.st with
        | some st' => some (.op m.ctx r (m.pick r) th.wval,
            ⟨st', sset m.ctx (th.okStep S (I.obsVal r (m.pick r)) cfg.st) cfg.threads⟩)
        | none =>
          match h with
          | some hd =>
            if X.fail? r m.ctx (m.pick r) cfg.st then
              some (.fail m.ctx r (m.pick r), ⟨cfg.st, sset m.ctx (th.failStep hd) cfg.threads⟩)
            else none
          | none => none
      | _ => none
  else none

/-- **A computed step is a step** of the structured machine (B2.8.1). -/
theorem sstepX_sound {cfg cfg' : SConfig I} {m : Move I} {l : StepLabel I}
    (h : sstepX X S cfg m = some (l, cfg')) : SStep S cfg l cfg' := by
  unfold sstepX at h
  split at h
  · rename_i hnt
    have hn := noTrapB_sound hnt
    split at h
    · cases h
    · rename_i th hth
      split at h
      · rename_i hhd
        cases hc : th.ctlStep with
        | none => rw [hc] at h; cases h
        | some th' =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .ctl hn hth hhd hc rfl
      · rename_i r hh hhd
        split at h
        · rename_i st' hs
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .op hn hth hhd (X.step?_sound hs) rfl rfl
        · split at h
          · rename_i hd
            split at h
            · rename_i hf
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .fail hn hth hhd (X.fail?_sound hf) rfl
            · cases h
          · cases h
      · cases h
  · cases h

/-- The run along a schedule; `none` as soon as a move cannot be followed. -/
def srunX : SConfig I → List (Move I) → Option (List (StepLabel I × SConfig I) × SConfig I)
  | cfg, [] => some ([], cfg)
  | cfg, m :: ms =>
    match sstepX X S cfg m with
    | none => none
    | some (l, cfg₁) => (srunX cfg₁ ms).map fun (tr, cfg₂) => ((l, cfg₁) :: tr, cfg₂)

/-- **A computed run is a run** of the structured machine (B2.8.1). -/
theorem srunX_sound : ∀ {cfg : SConfig I} {ms : List (Move I)}
    {tr : List (StepLabel I × SConfig I)} {cfg' : SConfig I},
    srunX X S cfg ms = some (tr, cfg') → SRun S cfg tr cfg'
  | cfg, [], tr, cfg', h => by
    simp only [srunX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .nil
  | cfg, m :: ms, tr, cfg', h => by
    simp only [srunX] at h
    split at h
    · cases h
    · rename_i l cfg₁ hs
      cases hr : srunX X S cfg₁ ms with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        obtain ⟨tr', cfg₂⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons (sstepX_sound X S hs) (srunX_sound hr)

end Machine

/-! ## The reference instance with `free` and `endUse` -/

section Ref

variable (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  [DecidablePred ks.toK.Deallocable] [∀ p a, Decidable (ks.toK.FreeCompat p a)]

/-- The resulting state of a request of context `c`, when the check finds its preconditions:
`free` (Spec 1 §70) and `endUse` (Spec 1 §69) on the view of `c` (C2), the other requests as
`refStep?`. -/
def refStepB? : (r : RefReq) → Nat → RefObs r → RefState → Option RefState
  | .kernel (.free p a), c, _, st =>
    if FreePre ks.toK (st.1.view c) p a then
      some (st.1.set (freeEff (st.1.view c) p), st.2.1, st.2.2)
    else none
  | .kernel (.endUse p), c, _, st =>
    if EndUsePre ks.toK (st.1.view c) p then
      some (st.1.set (endUseEff (st.1.view c) p), st.2.1, st.2.2)
    else none
  | r, c, o, st => refStep? ks L r c o st

/-- Every result of `refStepB?` is a labelled step of the reference machine. -/
theorem refStepB?_sound {r : RefReq} {c : Nat} {o : RefObs r} {st st' : RefState}
    (h : refStepB? ks L r c o st = some st') : LStep ks L (refLabel r c o) st st' := by
  unfold refStepB? at h
  split at h
  · split at h
    · rename_i hp
      cases h
      exact .kernel ⟨_, .ok hp, rfl⟩
    · cases h
  · split at h
    · rename_i hp
      cases h
      exact .kernel ⟨_, .ok hp, rfl⟩
    · cases h
  · exact refStep?_sound ks L h

/-- The executable check of the reference instance, with `free` and `endUse`. -/
def refIExecB : IExec (refInterface ks L) where
  step? := refStepB? ks L
  fail? := refFail? ks
  step?_sound := refStepB?_sound ks L
  fail?_sound := refFail?_sound ks

omit [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] in
/-- The class `reject` of `read`, `write`, `free`, `endUse`, `transfer` and `store` (Spec 1 §58,
§63, §66, §67, §69, §70; C2), as a Boolean; `false` on the other requests. -/
def refRej? : RefReq → Nat → RefState → Bool
  | .kernel (.read a ls), c, st => !decide (Read3Pre (st.1.view c) a ls)
  | .kernel (.write a ls), c, st => !decide (Write3Pre (st.1.view c) a ls)
  | .kernel (.free p a), c, st => !decide (FreePre ks.toK (st.1.view c) p a)
  | .kernel (.endUse p), c, st => !decide (EndUsePre ks.toK (st.1.view c) p)
  | .kernel (.transfer src dst), c, st => !decide (TransferPreC ks.toK st.1 c src dst)
  | .kernel (.store a p), c, st => !decide (StorePreC st.1 c a p)
  | _, _, _ => false

omit [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] in
/-- Every `true` of `refRej?` is a request of class `reject`, for every observation (Spec 1 §58). -/
theorem refRej?_sound {r : RefReq} {c : Nat} {st : RefState} (h : refRej? ks r c st = true)
    (o : RefObs r) : (refInterface ks L).reject r c o st := by
  cases r with
  | kernel op =>
    cases op with
    | read a ls =>
      simp only [refRej?, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact ⟨.reject, .reject h, rfl⟩
    | write a ls =>
      simp only [refRej?, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact ⟨.reject, .reject h, rfl⟩
    | free p a =>
      simp only [refRej?, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact ⟨.reject, .reject h, rfl⟩
    | endUse p =>
      simp only [refRej?, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact ⟨.reject, .reject h, rfl⟩
    | transfer src dst =>
      simp only [refRej?, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact .reject h
    | store a p =>
      simp only [refRej?, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact .reject h
    | _ => simp [refRej?] at h
  | _ => simp [refRej?] at h

end Ref

end Ern.ControlFlow
