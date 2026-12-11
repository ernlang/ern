import Ern.ControlFlow.AcceptRules
import Ern.ControlFlow.ObsValidity

/-!
# Local well-formedness from the acceptance judgment

Exploratory formalization of the design text of the evaluation model, section B1.7 (P34) and
section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

The premise `LocalWFO` of the validity of the observations reads the operation steps of a trace
context by context. This module obtains its part for one context from a derivation of the body
of that context, on the instance for every value contract, hence on the raw instance:

* `resDom`: the domain of the admissible observations of the derivation: the results that the
  step returns to the context are valid, observation components and contents read in the store;
* `LocalWFOCtx`: `LocalWFO` for the steps of one context; `localWFO_iff`;
* `derives_localWFO`: an accepted body gives `LocalWFOCtx` on every run in which the operation
  steps of the other contexts are transitions of the rely. Nothing is supposed of the
  observations of the other contexts, nor of the trace as a whole.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- The domain of the results valid for `Φ` (B1.4.7; B1.7, P34): the observation components of
the step satisfy `Φ`, and so do the contents that the step returns from the logical store. It is
what `ObsRec.ObsOK` and `ObsRec.ReadOKO` say of the recorded step. -/
def resDom (ks : KShared) {K : TyContract} (Φ : Nat → Nat → Prop) (r : EReq) (o : OObs ks K r)
    (s : EState) : Prop :=
  (∀ l v, r.obsAtO o l = some v → Φ l v) ∧
    ∀ a ls w, r = .kernel (.read a ls) w → ∀ l ∈ ls, VDomO ks s.1.1 l →
      ∀ v, s.2 l = some v → Φ l v

/-- `resDom` on a recorded step. -/
theorem resDom_iff {Φ : Nat → Nat → Prop} (x : ObsRec ks K) :
    resDom ks Φ x.req x.obs x.pre ↔ x.ObsOK Φ ∧ x.ReadOKO ks Φ :=
  Iff.rfl

/-- **Local well-formedness for the steps of the context `c`** (B1.4.7): `LocalWFO`, read on the
steps of `c` only. -/
def LocalWFOCtx (ks : KShared) (Φ : Nat → Nat → Prop) (c : Nat) (steps : List (ObsRec ks K)) :
    Prop :=
  ∀ (j : Nat) (x : ObsRec ks K), steps[j]? = some x → x.ctx = c →
    (∀ (i : Nat) (y : ObsRec ks K), i < j → steps[i]? = some y → y.ctx = c →
      y.ObsOK Φ ∧ y.ReadOKO ks Φ) →
    x.req.WritesOK Φ

/-- `LocalWFO` is `LocalWFOCtx` for every context. -/
theorem localWFO_iff {Φ : Nat → Nat → Prop} {steps : List (ObsRec ks K)} :
    LocalWFO ks Φ steps ↔ ∀ c, LocalWFOCtx ks Φ c steps :=
  ⟨fun h _ j x hj hc hp => h j x hj fun i y hi hy hyc => hp i y hi hy (hyc.trans hc),
    fun h j x hj hp => h x.ctx j x hj rfl fun i y hi hy hyc => hp i y hi hy hyc⟩

section Bridge

variable {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {c : Nat}

/-- A trace that satisfies `LocalTr` for the judgment of the instance with the domain `resDom`
gives `LocalWFOCtx` on its operation steps. -/
theorem localTr_obsRecs :
    ∀ (s : EState)
      (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))),
      LocalTr (obsJudg ks L K T D Φ rely guar (resDom ks Φ)) c s tr →
      LocalWFOCtx ks Φ c (obsRecs s tr)
  | _, [], _ => fun j x hj => by simp [obsRecs] at hj
  | s, (.ctl d, cfg) :: tr, h =>
    localTr_obsRecs cfg.st tr (h.2 fun r o w e => by cases e)
  | s, (.fail d r o, cfg) :: tr, h =>
    localTr_obsRecs cfg.st tr (h.2 fun r' o' w e => by cases e)
  | s, (.op d r o w, cfg) :: tr, h => by
    intro j x hj hc hp
    cases j with
    | zero =>
      obtain rfl : (⟨d, r, o, s, cfg.st⟩ : ObsRec ks K) = x := by simpa [obsRecs] using hj
      have hd : d = c := hc
      subst hd
      rcases h.1 r o w rfl with hw | hw
      · exact hw
      · have hr : r = .terminate := hw
        subst hr
        exact trivial
    | succ j =>
      have hrest := localTr_obsRecs cfg.st tr (h.2 fun r' o' w' e => by
        cases e
        exact hp 0 _ (Nat.succ_pos _) rfl rfl)
      exact hrest j x (by simpa [obsRecs] using hj) hc fun i y hi hy hyc =>
        hp (i + 1) y (Nat.succ_lt_succ hi) (by simpa [obsRecs] using hy) hyc

/-- **Local well-formedness of an accepted body** (B1.7, P34; B1.8, P36), on the instance for
every value contract, hence on the raw instance. If the context `c` runs, as its whole program
or as the body of a created context, a program derived in the judgment whose formation contract
is the validity `Φ` of the written contents and whose admissible observations are the results
valid for `Φ`, then on every run from this configuration in which the operation steps of the
other contexts are transitions of the rely, the steps of `c` satisfy `LocalWFOCtx`: if the
results returned so far to `c` satisfy `Φ`, the contents that its request writes satisfy `Φ`.
`Ready` is not needed. The observations of the other contexts are arbitrary, and the trace is
not supposed typed. -/
theorem derives_localWFO {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {rdy : Prop} {k₀ : List (Kont (obsInterface ks L K T D))}
    {A Post : APred (obsInterface ks L K T D)} {p : Prog (obsInterface ks L K T D)}
    {O : List Nat} {env : Env} (hk : k₀ = [] ∨ k₀ = [.finish])
    (hd : Derives (obsJudg ks L K T D Φ rely guar (resDom ks Φ)) (obsResult ks L K T D) c rdy A
      p Post O)
    (hth : cfg.thr c = some ⟨.run p, k₀, env, false⟩) (hA : A env cfg.st)
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hoth : OtherHyp (obsJudg ks L K T D Φ rely guar (resDom ks Φ)) c cfg.st tr) :
    LocalWFOCtx ks Φ c (obsRecs cfg.st tr) :=
  localTr_obsRecs cfg.st tr (derives_localTr hk hd hth hA hrun hoth)

end Bridge

end Ern.ControlFlow
