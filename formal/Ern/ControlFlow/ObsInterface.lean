import Ern.ControlFlow.ObsDomain

/-!
# Evaluation model with two content regimes: the instance of the operation interface

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.1 to
B1.4.1.4, B1.4.5 and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `updateVO` (B1.4.1.3, B1.4.5): the update of the logical store. A request that is not deferred
  gives the written content to the leaves it writes that are not observed; an observed leaf never
  enters the store. The effect of the deferred requests is the parameter `DeferredV`.
* `obsInterface` (B1.4.1.1, B1.4.1.2): the operation interface on the states `(S_C, L)` with the
  logical store, the enriched requests and the observation domain `OObs`. A successful step is a
  step of the reference machine on the label projected from the request and the `Atomic`
  components of the observation, under the type contract of the request, with the updated store.
  The reference machine does not see the `Synchronized` components.
* `obsClasses` (B1.2.4): exactly one class applies; a failed type contract is a `reject`.
* `oclass_obs` (B1.4.1.2): the class does not depend on the observation.
* `obsInterface_stepFunctional`, `obsInterface_regular` (B1.1.7, B1.4.7).

The typed instance and the raw instance are this interface on a contract `K` and on `rawK K`; the
type contracts are a parameter and stay those of `K` on the raw instance.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {K : TyContract}

/-! ## The update of the logical store (B1.4.1.3, B1.4.5) -/

/-- The logical store after the successful step of a request (B1.4.1.3, B1.4.1.4, B1.4.5), a
function of the request, the context, the observation, the inherited state, its successor and the
store:

* a request of `EReq.Deferred`: the parameter `D`;
* any other request: the leaves that the step writes and that are not observed receive the
  written content (Spec 1 §67, §68); an observed leaf is not an entry of the store (B1.4.1.4;
  C35), and every other entry is kept. -/
def updateVO (ks : KShared) (D : DeferredV) (r : EReq) (c : Nat) (o : OObs ks K r)
    (s s' : RefState) (V : VStore) : VStore :=
  if r.Deferred = true then D r c s s' V
  else fun l =>
    match r.written o.1 l with
    | some w => if Observed ks l then V l else some w
    | none => V l

/-- The store after a step that is not deferred and writes no content keeps every entry
(B1.4.5). -/
theorem updateVO_of_not_written {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {s s' : RefState} {V : VStore} (hd : r.Deferred = false) (hw : ∀ l, r.written o.1 l = none) :
    updateVO ks D r c o s s' V = V := by
  unfold updateVO
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  funext l
  rw [hw l]

/-! ## The instance (B1.4.1.1, B1.4.1.2) -/

/-- The successful step of the instance (B1.4.1.1, B1.4.1.3): the type contract of the request
holds (Spec 1 §66.3, §67.3), the reference machine takes the step of the label projected from the
request and the `Atomic` components of the observation, and the store is updated. -/
def ObsStep (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (r : EReq) (c : Nat) (o : OObs ks K r) (st st' : EState) : Prop :=
  T.Permits r c st.1 st.2 ∧ LStep ks L (eLabel r c o.1) st.1 st'.1 ∧
    st'.2 = updateVO ks D r c o st.1 st'.1 st.2

/-- **B1.2.4 on the instance**: for every request, context, observation and state, exactly one of
the four classes applies. A request whose type contract fails is of class `reject` and of no
other class (Spec 1 §58, §66.3, §67.3). Fragment: every state, every store, every contract, hence
the typed instance and the raw instance. -/
theorem obsClasses (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (r : EReq) (c : Nat) (o : OObs ks K r) (st : EState) :
    ExactlyOne4 (∃ st', ObsStep ks L K T D r c o st st')
      (T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o.1) c st.1)
      (¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o.1) c (r.toRefObs o.1) st.1)
      (T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o.1) c st.1) :=
  exactlyOne_guard (a := ∃ s', LStep ks L (eLabel r c o.1) st.1 s')
    ⟨fun ⟨st', hp, hs, _⟩ => ⟨hp, st'.1, hs⟩,
     fun ⟨hp, s', hs⟩ => ⟨(s', updateVO ks D r c o st.1 s' st.2), hp, hs, rfl⟩⟩
    (refClasses ks L (r.toRef o.1) c (r.toRefObs o.1) st.1)

/-- **The instance with two content regimes** of the operation interface (B1.4.1.1, B1.4.1.2,
B1.4.1.4): states `(S_C, L)` with the logical store, enriched requests, the observation domain
`OObs`; the classes of the reference instance on the request and the observation projected from
the `Atomic` components, under the type contracts of the ordinary read and write (Spec 1 §66.3,
§67.3), a failed contract being a `reject`. The identity of a created context is the one the
machine gives it (C4). -/
abbrev obsInterface (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : OpInterface where
  State := EState
  Req := EReq
  Obs := OObs ks K
  step := ObsStep ks L K T D
  fail r c o st := T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o.1) c st.1
  reject r c o st :=
    ¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o.1) c (r.toRefObs o.1) st.1
  notEnabled r c o st := T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o.1) c st.1
  kind := eKind
  exitReq := .kernel .exit ()
  finishReq := .terminate
  newCtx st := st.1.1.C.length
  obsVal r o := refObsVal (r.toRef o.1) (r.toRefObs o.1)
  classes := obsClasses ks L K T D
  exit_kind := rfl
  finish_kind := rfl

variable {L : MutexLayout} {T : TypeContracts} {D : DeferredV}

/-- B1.4.1.3: a successful step of the instance projects onto a successful step of the reference
instance, for the request and the observation projected from the `Atomic` components. -/
theorem obsStep_ref {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K T D r c o st st') :
    (refInterface ks L).step (r.toRef o.1) c (r.toRefObs o.1) st.1 st'.1 := h.2.1

/-- A successful step exists exactly when the type contract holds and the reference machine has
a step of the projected label. -/
theorem obsStep_exists_iff {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState} :
    (∃ st', ObsStep ks L K T D r c o st st') ↔
      T.Permits r c st.1 st.2 ∧ ∃ s', LStep ks L (eLabel r c o.1) st.1 s' :=
  ⟨fun ⟨st', hp, hs, _⟩ => ⟨hp, st'.1, hs⟩,
   fun ⟨hp, s', hs⟩ => ⟨(s', updateVO ks D r c o st.1 s' st.2), hp, hs, rfl⟩⟩

/-- **B1.1.7 on the instance**: at a fixed request, context and observation, a successful step has
one resulting state: the inherited successor is unique (`lstep_det`) and the store is a function
of it. Fragment: every state, every store, every contract. -/
theorem obsInterface_stepFunctional (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) : (obsInterface ks L K T D).StepFunctional := by
  intro r c o st st₁ st₂ h₁ h₂
  have e : st₁.1 = st₂.1 := lstep_det h₁.2.1 h₂.2.1
  have e' : st₁.2 = st₂.2 := by rw [h₁.2.2, h₂.2.2, e]
  exact Prod.ext e e'

/-- **B1.4.1.3**: at a fixed request, context, observation, state and successor, the store after
a successful step is determined: it is the function `updateVO` of these. -/
theorem obsStep_store {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K T D r c o st st') : st'.2 = updateVO ks D r c o st.1 st'.1 st.2 := h.2.2

/-- **B1.4.1.2**: on the instance, the class of a request does not depend on the observation: each
of the four classes holds for one observation of the domain exactly when it holds for every
other. Fragment: every request, context and state, every contracts. -/
theorem oclass_obs (r : EReq) (c : Nat) (o o' : OObs ks K r) (st : EState) :
    ((∃ st', (obsInterface ks L K T D).step r c o st st') →
      ∃ st', (obsInterface ks L K T D).step r c o' st st') ∧
    ((obsInterface ks L K T D).fail r c o st → (obsInterface ks L K T D).fail r c o' st) ∧
    ((obsInterface ks L K T D).reject r c o st → (obsInterface ks L K T D).reject r c o' st) ∧
    ((obsInterface ks L K T D).notEnabled r c o st →
      (obsInterface ks L K T D).notEnabled r c o' st) := by
  have hstep : ∀ o₁ o₂ : OObs ks K r, (∃ st', ObsStep ks L K T D r c o₁ st st') →
      ∃ st', ObsStep ks L K T D r c o₂ st st' := fun o₁ o₂ h =>
    obsStep_exists_iff.2
      ⟨(obsStep_exists_iff.1 h).1, lstep_obs r c o₁.1 o₂.1 (obsStep_exists_iff.1 h).2⟩
  have hfail : ∀ o₁ o₂ : OObs ks K r, (obsInterface ks L K T D).fail r c o₁ st →
      (obsInterface ks L K T D).fail r c o₂ st :=
    fun o₁ o₂ h => ⟨h.1, refFail_toRef o₁.1 o₂.1 h.2⟩
  have hne : ∀ o₁ o₂ : OObs ks K r, (obsInterface ks L K T D).notEnabled r c o₁ st →
      (obsInterface ks L K T D).notEnabled r c o₂ st :=
    fun o₁ o₂ h => ⟨h.1, refNotEnabled_toRef o₁.1 o₂.1 h.2⟩
  refine ⟨hstep o o', hfail o o', fun h => ?_, hne o o'⟩
  rcases obsClasses ks L K T D r c o st with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨h1, h2, -, h4⟩ |
    ⟨-, -, h3, -⟩
  · exact absurd h h3
  · exact absurd h h3
  · rcases obsClasses ks L K T D r c o' st with ⟨x, -⟩ | ⟨-, x, -⟩ | ⟨-, -, x, -⟩ |
      ⟨-, -, -, x⟩
    · exact absurd (hstep o' o x) h1
    · exact absurd (hfail o' o x) h2
    · exact x
    · exact absurd (hne o' o x) h4
  · exact absurd h h3

/-- B1.4.1.2: every observation of the domain of a request with a successful step has the same
inherited successor. -/
theorem ostep_obs_state {r : EReq} {c : Nat} {o o' : OObs ks K r} {st st₁ st₂ : EState}
    (h₁ : ObsStep ks L K T D r c o st st₁) (h₂ : ObsStep ks L K T D r c o' st st₂) :
    st₁.1 = st₂.1 :=
  lstep_obs_state r c o.1 o'.1 h₁.2.1 h₂.2.1

/-- **B1.4.7 on the instance**: the instance satisfies the further conditions
`OpInterface.Regular` when every type of the contract is inhabited: every request then has an
observation; enabledness does not read the observation (C8, C16); `exitFrame` and `terminate`
have no `fail` (Spec 1 §58, §73; C7). -/
theorem obsInterface_regular (ks : KShared) (L : MutexLayout) {K : TyContract}
    (hK : K.Inhabited) (T : TypeContracts) (D : DeferredV) :
    (obsInterface ks L K T D).Regular where
  obsInhabited r := (wfO_iff_obs r).1 (wfO_of_inhabited hK r)
  notEnabled_obs _ _ o o' _ h := ⟨h.1, refNotEnabled_toRef o.1 o'.1 h.2⟩
  exit_noFail c _ st h := by
    obtain ⟨_, _, _, e⟩ :=
      opStepC_fail_alloc (k := ks.toK) (op := .exit) (c := c) (s := st.1.1) h.2
    cases e
  finish_noFail _ _ _ h := h.2

/-- Every type of the raw contract is inhabited: the raw instance is `Regular` for every
contract. -/
theorem rawK_inhabited (K : TyContract) : (rawK K).Inhabited := fun _ => ⟨0, trivial⟩

/-- Spec 1 §58, §66.3, §67.3: a request whose type contract fails is of class `reject`: it has no
successful step, no `fail` and is not a legal wait. Fragment: every request, every state. -/
theorem obs_contract_reject {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState}
    (h : ¬ T.Permits r c st.1 st.2) :
    (obsInterface ks L K T D).reject r c o st ∧
    (¬ ∃ st', (obsInterface ks L K T D).step r c o st st') ∧
    ¬ (obsInterface ks L K T D).fail r c o st ∧
    ¬ (obsInterface ks L K T D).notEnabled r c o st :=
  ⟨.inl h, fun ⟨_, hs⟩ => h hs.1, fun hf => h hf.1, fun hn => h hn.1⟩

/-- B1.4.1.2, B1.4.7: a request with a successful step is well formed: its observation domain is
inhabited. The class is stated with an observation: a request with an empty domain is of class
`ok` by no vacuity. -/
theorem ostep_wf {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (_ : ObsStep ks L K T D r c o st st') : r.WFO ks K :=
  (wfO_iff_obs r).2 ⟨o⟩

end Ern.ControlFlow
