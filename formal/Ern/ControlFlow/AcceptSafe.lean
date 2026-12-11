import Ern.ControlFlow.AcceptRules
import Ern.ControlFlow.SafeInstance
import Ern.ControlFlow.ObsExecutor

/-!
# The acceptance judgment on the safe instance

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P34)
and section B1.4.1.2. The design text is not normative; the frozen specifications prevail.

* `safeJudg`, `safeResult`: the judgment and the result function of the safe instance, those of
  the instance with observed leaves.
* `OpPrem.safe`: the premises of the rule of an operation on the instance with observed leaves
  are its premises on the safe instance, once `Ready` is given there: a step of the safe
  instance is a step of the instance.
* `safe_ready`: a request that has a successful step for one observation is `Ready`: it is of
  class `reject` for no observation.
* `safeIExec`: an executable check of the safe instance, for witnesses.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Safe

variable (pm : ProviderMeta) (ks : KShared) [DecidablePred ks.toK.SharedMutable]
  (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV)

/-- The result function of the safe instance (B1.4.1.3): that of the instance with observed
leaves. -/
def safeResult : ResultFn (safeInterface pm ks L K T D) :=
  fun r _ o st _ => resultOfO ks K r o st.1 st.2

/-- The judgment of the safe instance (B1.7, P31, P34): that of `obsJudg`. -/
def safeJudg (Φ : Nat → Nat → Prop) (rely guar : EState → EState → Prop)
    (dom : (r : EReq) → OObs ks K r → EState → Prop) :
    Judgment (safeInterface pm ks L K T D) Nat :=
  ⟨rely, guar, dom, fun r => EReq.WritesOK Φ r, fun r => EReq.syncLeaves ks r⟩

variable {pm ks L K T D}

/-- **B1.7, P31**: the premises of the rule of an operation on the instance with observed
leaves, without `Ready`, are its premises on the safe instance once `Ready` is given there. -/
theorem OpPrem.safe {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
    {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {rdy : Prop}
    {A Post : Env → EState → Prop} {req : Env → { r : EReq // eKind r = .plain }}
    {x : Option Nat} {O : List Nat}
    (h : OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c False A req x
      Post O)
    (hrdy : rdy → Ready (safeJudg pm ks L K T D Φ rely guar dom) c A req) :
    OpPrem (safeJudg pm ks L K T D Φ rely guar dom) (safeResult pm ks L K T D) c rdy A req x
      Post O where
  stable := h.stable
  wf := h.wf
  ready := hrdy
  transfer := fun e s hA o ho s' hs => h.transfer e s hA o ho s' hs.1
  guar := fun e s hA o ho s' hs => h.guar e s hA o ho s' hs.1
  proto := h.proto

/-- **B1.4.1.2**: on the safe instance, a request that has a successful step for one observation
is of class `reject` for no observation. -/
theorem safe_not_reject {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : SafeObsStep pm ks L K T D r c o st st') (o' : OObs ks K r) :
    ¬ SafeReject pm ks L K T D r c o' st := by
  obtain ⟨st'', hs⟩ := (safeClass_obs (pm := pm) (L := L) (T := T) (D := D) r c o o' st).1
    ⟨st', h⟩
  rcases safeClasses pm ks L K T D r c o' st with ⟨-, -, nc, -⟩ | ⟨na, -⟩ | ⟨na, -⟩ | ⟨na, -⟩
  · exact nc
  · exact absurd ⟨st'', hs⟩ na
  · exact absurd ⟨st'', hs⟩ na
  · exact absurd ⟨st'', hs⟩ na

omit [DecidablePred ks.toK.SharedMutable] in
/-- The successor of a step of the instance with observed leaves, from the labelled step of the
inherited machine (B1.1.7): the inherited successor is that of the step, and the store is
updated. -/
theorem obs_succ_eq {r : EReq} {c : Nat} {o : OObs ks K r} {st st₁ : EState} {s' : RefState}
    (h : ObsStep ks L K T D r c o st st₁) (hl : LStep ks L (eLabel r c o.1) st.1 s') :
    (s', updateVO ks D r c o st.1 s' st.2) = st₁ :=
  obsStep_det (st₁ := (s', updateVO ks D r c o st.1 s' st.2)) ⟨h.1, hl, rfl⟩ h

end Safe

/-! ## An executable check of the safe instance -/

section Check

variable (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  (K : TyContract) (T : TypeContracts) (D : DeferredV)

/-- The resulting state of a request on the safe instance, when the check of the instance finds
a step and the step satisfies `SafeRestr`. -/
def safeStep? (r : EReq) (c : Nat) (o : OObs ks K r) (st : EState) : Option EState :=
  (obsStep? ks L K T D r c o st).bind fun st' =>
    if SafeRestr pm ks L st.1 (eLabel r c o.1) st'.1 then some st' else none

/-- Every result of `safeStep?` is a successful step of the safe instance. -/
theorem safeStep?_sound {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : safeStep? pm ks L K T D r c o st = some st') : SafeObsStep pm ks L K T D r c o st st' := by
  unfold safeStep? at h
  cases hs : obsStep? ks L K T D r c o st with
  | none => rw [hs] at h; cases h
  | some st₁ =>
    rw [hs] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hr
      cases h
      exact ⟨obsStep?_sound ks L K T D hs, hr⟩
    · cases h

/-- The state that `safeStep?` finds, the source state if it finds none. A witness always states
beside it that `safeStep?` finds a state. -/
def safeNext (r : EReq) (c : Nat) (o : OObs ks K r) (st : EState) : EState :=
  (safeStep? pm ks L K T D r c o st).getD st

/-- A request for which `safeStep?` finds a state steps to `safeNext`. -/
theorem safeNext_step {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState}
    (h : (safeStep? pm ks L K T D r c o st).isSome = true) :
    SafeObsStep pm ks L K T D r c o st (safeNext pm ks L K T D r c o st) := by
  unfold safeNext
  cases hs : safeStep? pm ks L K T D r c o st with
  | none => rw [hs] at h; cases h
  | some st' => exact safeStep?_sound pm ks L K T D hs

/-- The executable check of the safe instance. -/
def safeIExec : IExec (safeInterface pm ks L K T D) where
  step? := safeStep? pm ks L K T D
  fail? := obsFail? ks K T
  step?_sound := safeStep?_sound pm ks L K T D
  fail?_sound := (obsIExec ks L K T D).fail?_sound

end Check

end Ern.ControlFlow
