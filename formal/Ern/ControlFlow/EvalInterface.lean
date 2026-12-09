import Ern.ControlFlow.EvalRequest
import Ern.ControlFlow.RefExec

/-!
# Evaluation model: the enriched reference instance of the operation interface

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.1 to
B1.4.1.4, B1.4.5 and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `EReq.written` (B1.4.7): the content a step writes in a leaf, a function of the request and of
  the observation of the same step.
* `EReq.Deferred`, `updateV` (B1.4.1.3, B1.4.5): the update of the logical store. It is stated for
  the operations whose effect on contents the design text gives; for the others it is a parameter
  of the instance, `DeferredV`, which nothing interprets.
* `evalInterface` (B1.4.1.1, B1.4.1.2): the operation interface on the states `(S_C, L)` with the
  logical store, the enriched requests and their observation domains. A successful step is a step
  of the reference machine on the projected label, under the type contract of the request, with
  the updated store. An ordinary read or write whose type contract fails is of class `reject`
  (Spec 1 §66.3, §67.3).
* `evalClasses` (B1.2.4): exactly one class applies.

The interface is an `OpInterface`: the statements of the control infrastructure on every interface
apply to it as they are.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {K : TyContract}

/-! ## Written values (B1.4.7) -/

/-- The content that the step of a request writes in leaf `l`, if it writes it (B1.4.7): an operand
of the request for an ordinary write (Spec 1 §67) and for a `writeShared` of kind `store` (Spec 1
§68; C39); the image of the observation of the same step by the modification function for an RMW
(C39); the replacement for the success branch of a compare-and-exchange, nothing for its failure
branch (C39). The current content of no place is consulted. -/
def EReq.written : (r : EReq) → EObs ks K r → Nat → Option Nat
  | .kernel (.write _ ls) w, _, l => if l ∈ ls then some (w l) else none
  | .kernel (.writeShared _ ls) w, _, l => if l ∈ ls then some (w l) else none
  | .store _ region _ w, _, l => if l ∈ region then some (w l) else none
  | .rmw _ l' _ f, v, l => if l = l' then some (f v.1) else none
  | .cas _ l' _ _ _ rep, p, l => if l = l' ∧ p.1.2 = true then some rep else none
  | _, _, _ => none

/-! ## The update of the logical store (B1.4.1.3, B1.4.5) -/

/-- The requests whose effect on the logical store is not stated here (B1.4.5): the transfer (Spec
1 §45, §64), the controlled storage of an authority and the release (Spec 1 §62, §65), whose effect
depends on the contents that a stored authority represents (B1.4.1.4); the frame exit, the end of
use, the deallocation and the context end (Spec 1 §69, §70, §73; C6, C7), which take leaves out of
the store; the by-value `spawn` (C5); the operations of the synchronization and arena libraries
(C13–C19; Spec 1 §76–§78), whose content contract the design text leaves to be inventoried. -/
def EReq.Deferred : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | .kernel (.store _ _) _ => true
  | .kernel (.release _) _ => true
  | .kernel .exit _ => true
  | .kernel (.endUse _) _ => true
  | .kernel (.free _ _) _ => true
  | .spawnVal .. => true
  | .terminate => true
  | .issue .. => true
  | .reset _ => true
  | .deriveSync _ => true
  | .newMutex _ => true
  | .acquire _ => true
  | .unlock _ => true
  | .resetLock _ => true
  | .newArena .. => true
  | _ => false

/-- The effect on the logical store of the requests of `EReq.Deferred` (B1.4.5): a parameter of the
instance, a function of the request, the context, the inherited state, its successor and the
store. Nothing interprets it. -/
abbrev DeferredV := EReq → Nat → RefState → RefState → VStore → VStore

/-- The logical store after the successful step of a request (B1.4.1.3, B1.4.5), a function of the
request, the context, the observation, the inherited state, its successor and the store:

* a request of `EReq.Deferred`: the parameter `D`;
* any other request: the leaves that the step writes and that are not `Atomic` receive the written
  content (Spec 1 §67, §68); the `Atomic` leaves are not entries of the store (B1.4.1.4; C35), and
  every other entry is kept. In particular a read, a `readShared`, an RMW, a compare-and-exchange,
  an effect on authorities, anchors or pins only (Spec 1 §60, §61, §63, §74, §75) and the creation
  of places or frames, whose leaves are not initialized (Spec 1 §71, §72; C4), keep the store. -/
def updateV (ks : KShared) (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r)
    (s s' : RefState) (V : VStore) : VStore :=
  if r.Deferred = true then D r c s s' V
  else fun l =>
    match r.written o l with
    | some w => if AtomicLeaf ks l then V l else some w
    | none => V l

/-- The store after a step that is not deferred and writes no content keeps every entry
(B1.4.5). -/
theorem updateV_of_not_written {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r}
    {s s' : RefState} {V : VStore} (hd : r.Deferred = false) (hw : ∀ l, r.written o l = none) :
    updateV ks D r c o s s' V = V := by
  unfold updateV
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  funext l
  rw [hw l]

/-! ## The classes with a guard -/

/-- Exactly one of four classes, when a decidable guard is added to each: the classes with a
successor, `fail` and "not enabled" require the guard; `reject` also holds when the guard fails
(Spec 1 §58, §66.3, §67.3). -/
theorem exactlyOne_guard {p a b c d a' : Prop} [Decidable p] (ha : a' ↔ p ∧ a)
    (h : ExactlyOne4 a b c d) : ExactlyOne4 a' (p ∧ b) (¬ p ∨ c) (p ∧ d) := by
  by_cases hp : p
  · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact .inl ⟨ha.2 ⟨hp, h1⟩, fun h => h2 h.2, fun h => h.elim (fun hn => hn hp) h3,
        fun h => h4 h.2⟩
    · exact .inr (.inl ⟨fun h => h1 (ha.1 h).2, ⟨hp, h2⟩, fun h => h.elim (fun hn => hn hp) h3,
        fun h => h4 h.2⟩)
    · exact .inr (.inr (.inl ⟨fun h => h1 (ha.1 h).2, fun h => h2 h.2, .inr h3,
        fun h => h4 h.2⟩))
    · exact .inr (.inr (.inr ⟨fun h => h1 (ha.1 h).2, fun h => h2 h.2,
        fun h => h.elim (fun hn => hn hp) h3, ⟨hp, h4⟩⟩))
  · exact .inr (.inr (.inl ⟨fun h => hp (ha.1 h).1, fun h => hp h.1, .inl hp, fun h => hp h.1⟩))

/-! ## The enriched instance (B1.4.1.1, B1.4.1.2) -/

/-- The state of the enriched instance (B1.4.1.1): the inherited state `(S_C, L)` and the logical
store `V`. With the control states of the contexts it forms the configuration
`(Q, S_C, V, L)`. -/
abbrev EState := RefState × VStore

/-- The successful step of the enriched instance (B1.4.1.1, B1.4.1.3): the type contract of the
request holds (Spec 1 §66.3, §67.3), the reference machine takes the step of the projected label,
and the store is updated. -/
def EvalStep (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r) (st st' : EState) : Prop :=
  T.Permits r c st.1 st.2 ∧ LStep ks L (eLabel r c o) st.1 st'.1 ∧
    st'.2 = updateV ks D r c o st.1 st'.1 st.2

/-- **B1.2.4 on the enriched instance**: for every request, context, observation and state, exactly
one of the four classes applies. A request whose type contract fails is of class `reject` and of
no other class (Spec 1 §58, §66.3, §67.3). Fragment: every state, every store, every contract. -/
theorem evalClasses (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) :
    ExactlyOne4 (∃ st', EvalStep ks L K T D r c o st st')
      (T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o) c st.1)
      (¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o) c (r.toRefObs o) st.1)
      (T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o) c st.1) :=
  exactlyOne_guard (a := ∃ s', LStep ks L (eLabel r c o) st.1 s')
    ⟨fun ⟨st', hp, hs, _⟩ => ⟨hp, st'.1, hs⟩,
     fun ⟨hp, s', hs⟩ => ⟨(s', updateV ks D r c o st.1 s' st.2), hp, hs, rfl⟩⟩
    (refClasses ks L (r.toRef o) c (r.toRefObs o) st.1)

/-- **The enriched reference instance** of the operation interface (B1.4.1.1, B1.4.1.2): states
`(S_C, L)` with the logical store, enriched requests, their observation domains; the classes of
the reference instance under the type contracts of the ordinary read and write (Spec 1 §66.3,
§67.3), a failed contract being a `reject`. The identity of a created context is the one the
machine gives it (C4). -/
abbrev evalInterface (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : OpInterface where
  State := EState
  Req := EReq
  Obs := EObs ks K
  step := EvalStep ks L K T D
  fail r c o st := T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o) c st.1
  reject r c o st :=
    ¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o) c (r.toRefObs o) st.1
  notEnabled r c o st := T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o) c st.1
  kind := eKind
  exitReq := .kernel .exit ()
  finishReq := .terminate
  newCtx st := st.1.1.C.length
  obsVal r o := refObsVal (r.toRef o) (r.toRefObs o)
  classes := evalClasses ks L K T D
  exit_kind := rfl
  finish_kind := rfl

variable {L : MutexLayout} {T : TypeContracts} {D : DeferredV}

/-- B1.4.1.3: a successful step of the enriched instance projects onto a successful step of the
reference instance, for the projected request and observation. -/
theorem evalStep_ref {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') :
    (refInterface ks L).step (r.toRef o) c (r.toRefObs o) st.1 st'.1 := h.2.1

/-- B1.1.7 on the enriched instance: at a fixed request, context and observation, a successful step
has one resulting state: the inherited successor is unique (`lstep_det`) and the store is a
function of it. Fragment: every state, every store, every contract. -/
theorem evalInterface_stepFunctional (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) : (evalInterface ks L K T D).StepFunctional := by
  intro r c o st st₁ st₂ h₁ h₂
  have e : st₁.1 = st₂.1 := lstep_det h₁.2.1 h₂.2.1
  have e' : st₁.2 = st₂.2 := by rw [h₁.2.2, h₂.2.2, e]
  exact Prod.ext e e'

/-- The class "not enabled" of the reference machine does not read the observation of the step
(C8, C16). -/
theorem refNotEnabled_toRef {r : EReq} {c : Nat} (o o' : EObs ks K r) {s : RefState}
    (h : refNotEnabled L (r.toRef o) c s) : refNotEnabled L (r.toRef o') c s := by
  cases r with
  | kernel op w => exact h.elim
  | join d => exact h
  | acquire i => exact h
  | _ => exact h.elim

/-- The enriched instance satisfies the further conditions `OpInterface.Regular` when every type
of the contract is inhabited (B1.4.7): every request then has an observation; enabledness does not
read the observation (C8, C16); `exitFrame` and `terminate` have no `fail` (Spec 1 §58, §73;
C7). -/
theorem evalInterface_regular (ks : KShared) (L : MutexLayout) {K : TyContract}
    (hK : K.Inhabited) (T : TypeContracts) (D : DeferredV) :
    (evalInterface ks L K T D).Regular where
  obsInhabited r := (wf_iff_obs r).1 (wf_of_inhabited hK r)
  notEnabled_obs _ _ o o' _ h := ⟨h.1, refNotEnabled_toRef o o' h.2⟩
  exit_noFail c _ st h := by
    obtain ⟨_, _, _, e⟩ :=
      opStepC_fail_alloc (k := ks.toK) (op := .exit) (c := c) (s := st.1.1) h.2
    cases e
  finish_noFail _ _ _ h := h.2

/-- Spec 1 §58, §66.3, §67.3: a request whose type contract fails is of class `reject`: it has no
successful step, no `fail` and is not a legal wait. Fragment: every request, every state. -/
theorem contract_reject {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState}
    (h : ¬ T.Permits r c st.1 st.2) :
    (evalInterface ks L K T D).reject r c o st ∧
    (¬ ∃ st', (evalInterface ks L K T D).step r c o st st') ∧
    ¬ (evalInterface ks L K T D).fail r c o st ∧
    ¬ (evalInterface ks L K T D).notEnabled r c o st :=
  ⟨.inl h, fun ⟨_, hs⟩ => h hs.1, fun hf => h hf.1, fun hn => h hn.1⟩

/-- Spec 1 §73; C7 (B1.3.4): on the enriched instance, `exitFrame` and `terminate` are never of
class `fail` in the control layer, whatever the realization parameters: they have no `fail` of the
interface and are not realization-fallible. Fragment: every state, every realization
parameters. -/
theorem exit_finish_noFail (P : RealParams (evalInterface ks L K T D)) (c : Nat) (st : EState) :
    (∀ o, ¬ P.Fail (.kernel .exit ()) c o st) ∧ ∀ o, ¬ P.Fail .terminate c o st := by
  refine ⟨fun o h => ?_, fun o h => ?_⟩
  · rcases h with h | ⟨-, hf, -⟩
    · obtain ⟨_, _, _, e⟩ :=
        opStepC_fail_alloc (k := ks.toK) (op := .exit) (c := c) (s := st.1.1) h.2
      cases e
    · rcases P.fallible_kind _ hf with h | h <;> cases h
  · rcases h with h | ⟨-, hf, -⟩
    · exact h.2
    · rcases P.fallible_kind _ hf with h | h <;> cases h

end Ern.ControlFlow
