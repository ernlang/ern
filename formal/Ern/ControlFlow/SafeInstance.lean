import Ern.ControlFlow.ObsInterface
import Ern.ControlFlow.EvalSafe

/-!
# The safe instance with two content regimes

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.2 and
B1.4.1.4. The design text is not normative; the frozen specifications prevail.

The safe instance is the instance `obsInterface` whose successful step satisfies in addition the
restrictions `SafeRestr` of the safe abstract interface (C22, C42, C35–C40) on the projected
label and its successor, and whose class `reject` contains in addition the requests that the
kernel accepts and that `SafeRestr` refuses.

* `SafeRestr` is decidable as soon as the predicate `SharedMutable` of the contract is: the only
  condition of C22.6 that reads it is that of `alloc`. The datum of the provider metadata is
  Boolean and asks for no hypothesis.
* `safeClasses`: exactly one class holds for each request, context, observation and state.
* `safeClass_obs`: the class does not depend on the observation.
* `safeInterface`: the instance of `OpInterface`; `safeInterface_regular`,
  `safeInterface_stepFunctional`: the conditions of the interface.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## Decidability of the restrictions (C22, C42, C35–C40) -/

/-- Decidability of `RestrictedStep` (C22.1–C22.3, C22.5). -/
instance instDecidableRestrictedStep (L : MutexLayout) (st : SC × SyncReg × ArenaReg)
    (lbl : Label) : Decidable (RestrictedStep L st lbl) := by
  unfold RestrictedStep; split <;> infer_instance

/-- Decidability of `RightsReadFree` (C22.6), when the predicate `SharedMutable` of the contract
is decidable: the condition of `alloc` reads the preconditions of `writeShared` (Spec 1 §68.1). -/
instance instDecidableRightsReadFree (ks : KShared) [DecidablePred ks.toK.SharedMutable]
    (L : MutexLayout) (st : SC × SyncReg × ArenaReg) (lbl : Label) :
    Decidable (RightsReadFree ks L st lbl) := by
  unfold RightsReadFree; split <;> infer_instance

/-- Decidability of the restrictions of the safe abstract interface on one step (B1.4.1.2). -/
instance instDecidableSafeRestr (pm : ProviderMeta) (ks : KShared)
    [DecidablePred ks.toK.SharedMutable] (L : MutexLayout) (st : RefState) (lbl : Label)
    (st' : RefState) : Decidable (SafeRestr pm ks L st lbl st') := by
  unfold SafeRestr EncapStep; infer_instance

/-! ## The classes of the safe instance (B1.4.1.2; C22, C42) -/

/-- A successful step of the safe instance (B1.4.1.2): a successful step of the instance
`obsInterface`, the kernel level, whose inherited transition satisfies `SafeRestr`. -/
def SafeObsStep (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) (r : EReq) (c : Nat) (o : OObs ks K r)
    (st st' : EState) : Prop :=
  ObsStep ks L K T D r c o st st' ∧ SafeRestr pm ks L st.1 (eLabel r c o.1) st'.1

/-- The class `reject` of the safe instance (B1.4.1.2): the class `reject` of the instance
`obsInterface`, or the kernel accepts the request and `SafeRestr` refuses its step. -/
def SafeReject (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) (r : EReq) (c : Nat) (o : OObs ks K r)
    (st : EState) : Prop :=
  (¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o.1) c (r.toRefObs o.1) st.1) ∨
    ∃ st', ObsStep ks L K T D r c o st st' ∧ ¬ SafeRestr pm ks L st.1 (eLabel r c o.1) st'.1

/-- The successful step of the instance `obsInterface` is functional (B1.1.7). -/
theorem obsStep_det {r : EReq} {c : Nat} {o : OObs ks K r} {st st₁ st₂ : EState}
    (h₁ : ObsStep ks L K T D r c o st st₁) (h₂ : ObsStep ks L K T D r c o st st₂) : st₁ = st₂ :=
  obsInterface_stepFunctional ks L K T D r c o st st₁ st₂ h₁ h₂

/-- **B1.4.1.2; B1.2.4**: the four classes of the safe instance form a partition: exactly one
holds for each request, context, observation and state. Fragment: every contract whose predicate
`SharedMutable` is decidable, every datum of the provider metadata, every state and store. -/
theorem safeClasses (pm : ProviderMeta) (ks : KShared) [DecidablePred ks.toK.SharedMutable]
    (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV) (r : EReq) (c : Nat)
    (o : OObs ks K r) (st : EState) :
    ExactlyOne4 (∃ st', SafeObsStep pm ks L K T D r c o st st')
      (T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o.1) c st.1)
      (SafeReject pm ks L K T D r c o st)
      (T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o.1) c st.1) := by
  rcases obsClasses ks L K T D r c o st with ⟨⟨st', hs⟩, nb, nc, nd⟩ | ⟨na, b, nc, nd⟩ |
    ⟨na, nb, hc, nd⟩ | ⟨na, nb, nc, d⟩
  · by_cases hr : SafeRestr pm ks L st.1 (eLabel r c o.1) st'.1
    · refine .inl ⟨⟨st', hs, hr⟩, nb, ?_, nd⟩
      rintro (h | ⟨st'', hs', hn⟩)
      · exact nc h
      · exact hn (obsStep_det hs hs' ▸ hr)
    · refine .inr (.inr (.inl ⟨?_, nb, .inr ⟨st', hs, hr⟩, nd⟩))
      rintro ⟨st'', hs', hr'⟩
      exact hr (obsStep_det hs' hs ▸ hr')
  · refine .inr (.inl ⟨fun ⟨st', hs, _⟩ => na ⟨st', hs⟩, b, ?_, nd⟩)
    rintro (h | ⟨st', hs, _⟩)
    · exact nc h
    · exact na ⟨st', hs⟩
  · exact .inr (.inr (.inl ⟨fun ⟨st', hs, _⟩ => na ⟨st', hs⟩, nb, .inl hc, nd⟩))
  · refine .inr (.inr (.inr ⟨fun ⟨st', hs, _⟩ => na ⟨st', hs⟩, nb, ?_, d⟩))
    rintro (h | ⟨st', hs, _⟩)
    · exact nc h
    · exact na ⟨st', hs⟩

/-- **The safe instance** of the operation interface (B1.4.1.2, B1.4.1.4): the states, requests
and observation domain of `obsInterface`; a successful step satisfies `SafeRestr`; the class
`reject` contains the requests that the kernel accepts and that `SafeRestr` refuses; the classes
`fail` and "legal and not enabled" are those of `obsInterface`. -/
abbrev safeInterface (pm : ProviderMeta) (ks : KShared) [DecidablePred ks.toK.SharedMutable]
    (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV) : OpInterface where
  State := EState
  Req := EReq
  Obs := OObs ks K
  step := SafeObsStep pm ks L K T D
  fail r c o st := T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o.1) c st.1
  reject := SafeReject pm ks L K T D
  notEnabled r c o st := T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o.1) c st.1
  kind := eKind
  exitReq := .kernel .exit ()
  finishReq := .terminate
  newCtx st := st.1.1.C.length
  obsVal r o := refObsVal (r.toRef o.1) (r.toRefObs o.1)
  exit_kind := rfl
  finish_kind := rfl
  classes := safeClasses pm ks L K T D

section Classes

variable {pm : ProviderMeta} [DecidablePred ks.toK.SharedMutable]

/-- **B1.4.1.2**: on the safe instance, the class of a request does not depend on the
observation: each of the four classes holds for one observation of the domain exactly when it
holds for every other. Fragment: every request, context and state. -/
theorem safeClass_obs (r : EReq) (c : Nat) (o o' : OObs ks K r) (st : EState) :
    ((∃ st', (safeInterface pm ks L K T D).step r c o st st') →
      ∃ st', (safeInterface pm ks L K T D).step r c o' st st') ∧
    ((safeInterface pm ks L K T D).fail r c o st → (safeInterface pm ks L K T D).fail r c o' st) ∧
    ((safeInterface pm ks L K T D).reject r c o st →
      (safeInterface pm ks L K T D).reject r c o' st) ∧
    ((safeInterface pm ks L K T D).notEnabled r c o st →
      (safeInterface pm ks L K T D).notEnabled r c o' st) := by
  have hk := fun o₁ o₂ : OObs ks K r => oclass_obs (L := L) (T := T) (D := D) r c o₁ o₂ st
  refine ⟨?_, (hk o o').2.1, ?_, (hk o o').2.2.2⟩
  · rintro ⟨st₁, hs, hr⟩
    obtain ⟨st₂, hs'⟩ := (hk o o').1 ⟨st₁, hs⟩
    exact ⟨st₂, hs', safeRestr_obs pm r c o.1 o'.1 hs.2.1 hs'.2.1 hr⟩
  · rintro (h | ⟨st₁, hs, hn⟩)
    · exact .inl ((hk o o').2.2.1 h)
    · obtain ⟨st₂, hs'⟩ := (hk o o').1 ⟨st₁, hs⟩
      exact .inr ⟨st₂, hs', fun hr => hn (safeRestr_obs pm r c o'.1 o.1 hs'.2.1 hs.2.1 hr)⟩

/-- B1.4.1.2: a successful step of the safe instance is a successful step of the instance
`obsInterface`, with the same successor. -/
theorem safeStep_typed {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : (safeInterface pm ks L K T D).step r c o st st') :
    (obsInterface ks L K T D).step r c o st st' := h.1

/-- B1.4.1.2: a request of class `reject` in the instance `obsInterface` is of class `reject` in
the safe instance. -/
theorem safeReject_of_typed {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState}
    (h : (obsInterface ks L K T D).reject r c o st) :
    (safeInterface pm ks L K T D).reject r c o st := .inl h

/-- B1.1.7: the successful step of the safe instance is functional. -/
theorem safeInterface_stepFunctional (pm : ProviderMeta) (ks : KShared)
    [DecidablePred ks.toK.SharedMutable] (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : (safeInterface pm ks L K T D).StepFunctional :=
  fun _ _ _ _ _ _ h₁ h₂ => obsStep_det h₁.1 h₂.1

/-- B1.1.7, B1.2.3: the safe instance satisfies the conditions of the interface when every type
of the contract has a valid value: its observation domain and its classes `fail` and "legal and
not enabled" are those of `obsInterface`. -/
theorem safeInterface_regular (pm : ProviderMeta) (ks : KShared)
    [DecidablePred ks.toK.SharedMutable] (L : MutexLayout) {K : TyContract} (hK : K.Inhabited)
    (T : TypeContracts) (D : DeferredV) : (safeInterface pm ks L K T D).Regular :=
  have h := obsInterface_regular ks L hK T D
  ⟨h.obsInhabited, h.notEnabled_obs, h.exit_noFail, h.finish_noFail⟩

end Classes

end Ern.ControlFlow
