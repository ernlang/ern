import Ern.ControlFlow.EvalResults
import Ern.ControlFlow.RefExecutor

/-!
# Evaluation model: a scheduled executor for witnesses

A tool for witnesses, not a semantics (`formal/DESIGN.md`, "Representation"). It follows a finite
schedule on the step relation with results (`EStep`), from the executor of the control
infrastructure (`IExec.next`): the result of an operation step is bound in place of the value of
its observation. Every run it returns is a run with results (`IExec.erun_sound`). It decides
nothing about the absence of a step.

* `IExec.enext`, `IExec.erun`, `IExec.eok`, `IExec.etrace`, `IExec.efinal`: the executor.
* `evalStep?`, `evalFail?`, `evalIExec`: the executable check of the enriched instance, from the
  check of the reference instance (`refStep?`, `refFail?`).
* `natContract`, `natPick`: a typed contract and the observations of a schedule, for witnesses.
  The contract is not a contract of the language.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The executor on the step relation with results -/

/-- The configuration that a step reaches when the result of an operation step is bound
(B1.4.1.3), from the configuration `cfg₁` that the same step reaches on the control
infrastructure: the state is that of `cfg₁`; a control step and a failure step are unchanged. -/
def Config.withRes {I : OpInterface} (R : ResultFn I) (cfg : Config I) :
    StepLabel I → Config I → Config I
  | .op c r o _, cfg₁ =>
    match cfg.thr c with
    | some th => cfg.afterRes c th cfg₁.st (R r c o cfg.st cfg₁.st)
    | none => cfg₁
  | .ctl _, cfg₁ => cfg₁
  | .fail _ _ _, cfg₁ => cfg₁

/-- A kernel step of the control infrastructure gives the step with results to `Config.withRes`
(B1.3.8, B1.4.1.3). -/
theorem kstep_withRes {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg₁ : Config I}
    {l : StepLabel I} (h : KStep P cfg l cfg₁) : EStep P R cfg l (cfg.withRes R l cfg₁) := by
  cases h with
  | ctl hth hh e => exact .ctl hth hh e
  | fail hth hh hf e => exact .fail hth hh hf e
  | op hth hh hs hp hw e =>
    refine .op hth hh hs hp hw ?_
    simp only [Config.withRes, hth, e]
    rfl

section Run

variable {I : OpInterface} (X : IExec I) (P : RealParams I) [DecidablePred P.fallible]
  [∀ r c st, Decidable (P.avail r c st)] (R : ResultFn I)

/-- The step with results that a move takes from a configuration, if the executor finds one. -/
def IExec.enext (pol : TrapPolicy) (cfg : Config I) (m : Move I) :
    Option (StepLabel I × Config I) :=
  (X.next P pol cfg m).map fun x => (x.1, cfg.withRes R x.1 x.2)

/-- The step the executor takes is a step with results under the policy. -/
theorem IExec.enext_sound {pol : TrapPolicy} {cfg cfg' : Config I} {m : Move I}
    {l : StepLabel I} (h : X.enext P R pol cfg m = some (l, cfg')) : EStepP P R pol cfg l cfg' := by
  unfold IExec.enext at h
  cases hn : X.next P pol cfg m with
  | none => rw [hn] at h; cases h
  | some x =>
    obtain ⟨l₁, cfg₁⟩ := x
    rw [hn] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hs := X.next_sound P hn
    exact ⟨hs.1, kstep_withRes hs.2⟩

/-- The run with results that a schedule follows from a configuration, if the executor can follow
it. -/
def IExec.erun (pol : TrapPolicy) :
    Config I → List (Move I) → Option (List (StepLabel I × Config I) × Config I)
  | cfg, [] => some ([], cfg)
  | cfg, m :: ms =>
    match X.enext P R pol cfg m with
    | none => none
    | some (l, cfg₁) =>
      match IExec.erun pol cfg₁ ms with
      | none => none
      | some (tr, cfg₂) => some ((l, cfg₁) :: tr, cfg₂)

/-- Every run the executor returns is a run with results. -/
theorem IExec.erun_sound {pol : TrapPolicy} :
    ∀ {ms : List (Move I)} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
      X.erun P R pol cfg ms = some (tr, cfg') → ERun P R pol cfg tr cfg'
  | [], cfg, cfg', tr, h => by
    simp only [IExec.erun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | m :: ms, cfg, cfg', tr, h => by
    simp only [IExec.erun] at h
    split at h
    · cases h
    · rename_i l cfg₁ hn
      split at h
      · cases h
      · rename_i tr' cfg₂ hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons (X.enext_sound P R hn) (IExec.erun_sound hr)

/-- The executor follows the whole schedule. -/
def IExec.eok (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Bool :=
  (X.erun P R pol cfg ms).isSome

/-- The trace of the run with results of a schedule; empty if the executor cannot follow it. -/
def IExec.etrace (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) :
    List (StepLabel I × Config I) :=
  match X.erun P R pol cfg ms with
  | some (tr, _) => tr
  | none => []

/-- The last configuration of the run with results of a schedule; the first one if the executor
cannot follow it. A witness always states `IExec.eok` beside it. -/
def IExec.efinal (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Config I :=
  match X.erun P R pol cfg ms with
  | some (_, cfg') => cfg'
  | none => cfg

/-- A schedule the executor follows gives a run with results from the configuration to its last
one. -/
theorem IExec.erun_of_ok {pol : TrapPolicy} {cfg : Config I} {ms : List (Move I)}
    (h : X.eok P R pol cfg ms = true) :
    ERun P R pol cfg (X.etrace P R pol cfg ms) (X.efinal P R pol cfg ms) := by
  unfold IExec.eok at h
  unfold IExec.etrace IExec.efinal
  cases hr : X.erun P R pol cfg ms with
  | none => rw [hr] at h; cases h
  | some x => obtain ⟨tr, cfg'⟩ := x; exact X.erun_sound P R hr

/-- The value of variable `x` in the environment of context `c`, if it has a control state. -/
def Config.envAt (cfg : Config I) (c x : Nat) : Option Nat := (cfg.thr c).map fun th => th.env x

end Run

/-! ## The executable check of the enriched instance -/

section Check

variable (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  (K : TyContract) (T : TypeContracts) (D : DeferredV)

/-- The resulting state of an enriched request of context `c` with its observation, when its type
contract holds (Spec 1 §66.3, §67.3) and the check of the reference instance finds the
preconditions of the projected request. -/
def evalStep? (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) : Option EState :=
  if T.Permits r c st.1 st.2 then
    (refStep? ks L (r.toRef o) c (r.toRefObs o) st.1).map fun s' =>
      (s', updateV ks D r c o st.1 s' st.2)
  else none

/-- Every result of `evalStep?` is a successful step of the enriched instance. -/
theorem evalStep?_sound {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : evalStep? ks L K T D r c o st = some st') : EvalStep ks L K T D r c o st st' := by
  unfold evalStep? at h
  split at h
  · rename_i hp
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨s', hs, rfl⟩ := h
    exact ⟨hp, refStep?_sound ks L hs, rfl⟩
  · cases h

/-- A request for which `evalStep?` finds a state has a successful step. -/
theorem step_of_evalStep? {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState}
    (h : (evalStep? ks L K T D r c o st).isSome = true) :
    ∃ st', EvalStep ks L K T D r c o st st' := by
  cases hs : evalStep? ks L K T D r c o st with
  | none => rw [hs] at h; cases h
  | some st' => exact ⟨st', evalStep?_sound ks L K T D hs⟩

/-- The `fail` of the enriched instance, as a Boolean: the type contract holds and the check of
the reference instance finds the `fail` (Spec 1 §71). -/
def evalFail? (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) : Bool :=
  decide (T.Permits r c st.1 st.2) && refFail? ks (r.toRef o) c (r.toRefObs o) st.1

/-- The executable check of the enriched instance. -/
def evalIExec : IExec (evalInterface ks L K T D) where
  step? := evalStep? ks L K T D
  fail? := evalFail? ks K T
  step?_sound := evalStep?_sound ks L K T D
  fail?_sound h := by
    simp only [evalFail?, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, refFail?_sound ks h.2⟩

end Check

/-! ## A typed contract and observations for witnesses (B1.4.7) -/

/-- A typed contract for witnesses (B1.4.7): a type is a bound; the valid values of the type `0`
are all the values, those of a type `n + 1` are the values up to `n`; the comparison of a
compare-and-exchange is the equality; `strong` is the strength of its contract. It is not a
contract of the language. -/
def natContract (ty : Nat → Nat) (strong : Bool) : TyContract where
  Ty := Nat
  tyOf := ty
  Valid τ v := τ = 0 ∨ v < τ
  Match _ v e := v = e
  Strong := strong
  validDec _ _ := inferInstance
  matchDec _ v e := Nat.decEq v e

/-- Every type of the witness contract has a valid value: `TyContract.Inhabited` is
satisfiable. -/
theorem natContract_inhabited (ty : Nat → Nat) (strong : Bool) :
    (natContract ty strong).Inhabited :=
  fun τ => ⟨0, Nat.eq_zero_or_pos τ⟩

/-- A valid value of a type of the witness contract: `v` when it is valid, `0` otherwise. -/
def natVal (τ v : Nat) : { v : Nat // τ = 0 ∨ v < τ } :=
  if h : τ = 0 ∨ v < τ then ⟨v, h⟩ else ⟨0, Nat.eq_zero_or_pos τ⟩

/-- `natVal` of a valid value is the value. -/
theorem natVal_of_valid {τ v : Nat} (h : τ = 0 ∨ v < τ) : (natVal τ v).1 = v := by
  simp [natVal, h]

/-- The observation a move supplies under the witness contract (B1.4.7): the value `g l` for each
`Atomic` unit `l` of an ordinary read, for a `readShared` and for an RMW; for a
compare-and-exchange the value `g l` and the success branch when the comparison holds and either
the contract is strong or `succ` holds, the failure branch otherwise. A value that is not valid
is replaced by `0`. -/
def natPick (ks : KShared) (ty : Nat → Nat) (strong : Bool) (g : Nat → Nat) (succ : Bool) :
    (r : EReq) → EObs ks (natContract ty strong) r
  | .kernel (.read _ _) _ => fun l _ _ => natVal (ty l) (g l)
  | .readShared _ l _ => natVal (ty l) (g l)
  | .rmw _ l _ _ => natVal (ty l) (g l)
  | .cas _ l _ _ e _ =>
    if hm : (natVal (ty l) (g l)).1 = e then
      if hs : succ = true ∨ strong = true then
        ⟨((natVal (ty l) (g l)).1, true), (natVal (ty l) (g l)).2, fun _ => hm, fun _ _ => rfl⟩
      else
        ⟨((natVal (ty l) (g l)).1, false), (natVal (ty l) (g l)).2,
          fun h => Bool.noConfusion h, fun h _ => absurd (Or.inr h) hs⟩
    else
      ⟨((natVal (ty l) (g l)).1, false), (natVal (ty l) (g l)).2, fun h => Bool.noConfusion h,
        fun _ h => absurd h hm⟩
  | .kernel (.derive ..) _ => ()
  | .kernel (.split ..) _ => ()
  | .kernel (.release _) _ => ()
  | .kernel (.transfer ..) _ => ()
  | .kernel (.depend ..) _ => ()
  | .kernel (.enter ..) _ => ()
  | .kernel .exit _ => ()
  | .kernel (.write ..) _ => ()
  | .kernel (.writeShared ..) _ => ()
  | .kernel (.pin _) _ => ()
  | .kernel (.unpin _) _ => ()
  | .kernel (.endUse _) _ => ()
  | .kernel (.free ..) _ => ()
  | .kernel (.alloc ..) _ => ()
  | .kernel (.store ..) _ => ()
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
  | .store .. => ()

end Ern.ControlFlow
