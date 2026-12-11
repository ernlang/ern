import Ern.ControlFlow.ObsInterface

/-!
# Evaluation model with two content regimes: results, deferred effect, type contracts

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.3, B1.4.3,
B1.4.5 and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `readValsO`, `resultOfO`, `obsResult` (B1.4.1.3, B1.4.1.4): the result of a successful step. An
  ordinary read gives one component for each leaf of its region: the observation of the step for
  an observed leaf, the content of the logical store otherwise. No name is rebuilt from `S_C`.
* `storedIn`, `obsD` (B1.4.3, P09; B1.4.5, P15): the effect of the deferred requests on the store,
  by one principle: the store is restricted to the domain of the successor; a leaf that stays
  keeps its content unless the step stores an authority in it, a leaf that enters receives the
  content of its source leaf or the passive representation of the authority stored in it.
* `obsContracts` (Spec 1 §66.3, §67.3; B1.4.3): the type contracts of the ordinary read and write.
* `ostep_result_store` (B1.4.1.3, B1.4.1.5): the result and the store are determined; binding a
  result changes neither `S_C` nor the store.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}

/-! ## Results (B1.4.1.3, B1.4.1.4) -/

/-- The components of the result of an ordinary read of the region `ls` (B1.4.1.4; B1.4.7, P19),
in the order of the region: the observation of the step for an `Atomic` or `Synchronized` leaf,
the content of the logical store for any other leaf, absent when the store has no entry. The
store is not consulted for an observed leaf, and no name of authority is rebuilt from `S_C`. -/
def readValsO (ks : KShared) (K : TyContract) (V : VStore) (ls : List Nat)
    (oa : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (os : (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    List (Option Nat) :=
  ls.attach.map fun x =>
    if h : AtomicLeaf ks x.1 then some (oa x.1 x.2 h).1
    else if h' : SyncLeaf ks x.1 then some (os x.1 x.2 h').1 else V x.1

/-- The result of a successful step (B1.4.1.3, B1.4.1.4; B1.4.7, P19, P20), a function of the
request, the observation, the inherited state and the store:

* `pin`: the identity of the pinning obligation that its step creates (Spec 1 §74);
* an ordinary read: `readValsO`;
* `readShared`: the observed value; an RMW: the observed value and the written value, the image
  of the observation of the same step; a compare-and-exchange: the observed value and the branch;
* any other request: the fresh identities `resultId` that its step creates, if any. -/
def resultOfO (ks : KShared) (K : TyContract) :
    (r : EReq) → OObs ks K r → RefState → VStore → Res
  | .kernel (.pin _) _, _, s, _ => .ids [s.1.pins.length]
  | .kernel (.read _ ls) _, o, _, V => .vals (readValsO ks K V ls o.1 o.2)
  | .readShared _ _ _, o, _, _ => .vals [some o.1.1]
  | .rmw _ _ _ f, o, _, _ => .vals [some o.1.1, some (f o.1.1)]
  | .cas _ _ _ _ _ _, o, _, _ => .valStatus o.1.1.1 o.1.1.2
  | r, _, s, _ =>
    match resultId r s with
    | [] => .none
    | ns => .ids ns

/-- The result function of the instance (B1.4.1.3): the result of a successful step is a function
of the request, the observation and the state before the step. -/
def obsResult (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : ResultFn (obsInterface ks L K T D) :=
  fun r _ o st _ => resultOfO ks K r o st.1 st.2

/-- The component of rank `i` of the result of an ordinary read (B1.4.1.4). -/
theorem readValsO_get (V : VStore) (ls : List Nat)
    (oa : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (os : (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls.length) :
    (readValsO ks K V ls oa os)[i]? =
      some (if h : AtomicLeaf ks ls[i] then some (oa ls[i] (List.getElem_mem hi) h).1
        else if h' : SyncLeaf ks ls[i] then some (os ls[i] (List.getElem_mem hi) h').1
        else V ls[i]) := by
  unfold readValsO
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [List.getElem_attach, Option.map_some]

/-- The result of an ordinary read has one component for each leaf of its region (B1.4.1.4). -/
theorem readValsO_length (V : VStore) (ls : List Nat)
    (oa : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (os : (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    (readValsO ks K V ls oa os).length = ls.length := by
  unfold readValsO
  rw [List.length_map, List.length_attach]

/-- **B1.4.1.3**: the result of an ordinary read on the instance. -/
theorem oread_result (a c : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (o : OObs ks K (.kernel (.read a ls) w)) (st st' : EState) :
    obsResult ks L K T D (.kernel (.read a ls) w) c o st st' =
      .vals (readValsO ks K st.2 ls o.1 o.2) := rfl

/-- **B1.4.1.3, B1.4.1.5**: at a fixed request, context, observation, state and successor, the
result and the store of arrival of a successful step are determined: two enriched steps of the
same label from the same configuration reach the same configuration. Binding a result changes
neither `S_C` nor the store: the state after the step is the state the interface gives, whatever
the result function. Fragment: every realization parameters. -/
theorem ostep_result_store {P : RealParams (obsInterface ks L K T D)}
    {R R' : ResultFn (obsInterface ks L K T D)} {cfg cfg₁ cfg₂ : Config (obsInterface ks L K T D)}
    {l : StepLabel (obsInterface ks L K T D)} (h₁ : EStep P R cfg l cfg₁)
    (h₂ : EStep P R' cfg l cfg₂) :
    cfg₁.st = cfg₂.st ∧
    (∀ c r o w, l = .op c r o w →
      cfg₁.st.2 = updateVO ks D r c o cfg.st.1 cfg₁.st.1 cfg.st.2) :=
  ⟨estep_state_result (obsInterface_stepFunctional ks L K T D) h₁ h₂,
   fun c r o w e => by subst e; exact h₁.op_state.2.2⟩

/-! ## The effect of the deferred requests (B1.4.3, B1.4.5) -/

/-- The authority that the step of a request stores in the leaf `l`, if it stores one: the
authority of a controlled storage in its target (Spec 1 §65); the fresh block authority of an
`issue` in its destination (Spec 1 §77). -/
def storedIn : EReq → RefState → Nat → Option Nat
  | .kernel (.store a p) _, _, l => if l = p then some a else none
  | .issue _ _ dst, s, l => if l = dst then some s.1.A.length else none
  | _, _, _ => none

/-- The effect of the deferred requests on the logical store (B1.4.3, P09; B1.4.5, P15), by one
principle. After the step the store is restricted to the domain of the successor. A leaf of this
domain in which the step stores an authority `a` receives the passive representation `rep a`
(Spec 1 §65, §77). Any other leaf that stays in the domain keeps its content; any other leaf that
enters receives the content of its source leaf for a transfer or a by-value `spawn` (Spec 1 §63;
C5), and no other entering leaf receives a content. The release of an authority (Spec 1 §62)
changes no content. -/
def obsD (ks : KShared) (rep : Nat → Nat) : DeferredV := fun r _ s s' V l =>
  if VDomO ks s'.1 l then
    match storedIn r s l with
    | some a => some (rep a)
    | none => if VDomO ks s.1 l then V l else (xferSource r s s' l).bind V
  else none

/-- The deferred effect gives a content to leaves of the domain of the successor only. -/
theorem obsD_dom {rep : Nat → Nat} {r : EReq} {c : Nat} {s s' : RefState} {V : VStore} {l : Nat}
    (h : (obsD ks rep r c s s' V l).isSome = true) : VDomO ks s'.1 l := by
  unfold obsD at h
  split at h
  · assumption
  · cases h

/-- The deferred effect keeps the content of a leaf that stays in the domain and in which the
step stores no authority. -/
theorem obsD_keep {rep : Nat → Nat} (r : EReq) (c : Nat) {s s' : RefState} (V : VStore) {l : Nat}
    (h : VDomO ks s.1 l) (h' : VDomO ks s'.1 l) (hs : storedIn r s l = none) :
    obsD ks rep r c s s' V l = V l := by
  unfold obsD
  simp only [h', ↓reduceIte, hs, h]

/-- The deferred effect gives the passive representation to a leaf of the domain of the successor
in which the step stores an authority. -/
theorem obsD_stored {rep : Nat → Nat} (r : EReq) (c : Nat) {s s' : RefState} (V : VStore)
    {l a : Nat} (h' : VDomO ks s'.1 l) (hs : storedIn r s l = some a) :
    obsD ks rep r c s s' V l = some (rep a) := by
  unfold obsD
  simp only [h', ↓reduceIte, hs]

/-! ## Type contracts (Spec 1 §66.3, §67.3) -/

/-- The type contracts of the instance (Spec 1 §15.4, §16.4, §66.3, §67.3, §82.3; B1.4.3):

* read: every leaf of the region that is in the domain of the store has in the store a content
  valid for its declared type;
* write: every written content is valid for the declared type of its leaf, observed or not, and
  no written leaf holds an active derived authority.

They read the request, the inherited state and the store, never the observation of the step. -/
def obsContracts (ks : KShared) (K : TyContract) : TypeContracts where
  readOK st V _ _ ls :=
    ∀ l ∈ ls, VDomO ks st.1 l → OptP (V l) (fun v => K.Valid (K.tyOf l) v) False
  writeOK st _ _ _ ls w :=
    (∀ l ∈ ls, K.Valid (K.tyOf l) (w l)) ∧ ∀ l ∈ ls, ¬ StoredAccess st.1 l
  readDec _ _ _ _ _ := inferInstance
  writeDec _ _ _ _ _ _ := inferInstance

/-- The type contracts without the second clause of the write contract (Spec 1 §67.3): the written
contents are valid, and a written leaf may hold an authority. It is the contract of the witness
that the second clause is necessary. -/
def obsContractsNoHold (ks : KShared) (K : TyContract) : TypeContracts where
  readOK := (obsContracts ks K).readOK
  writeOK _ _ _ _ ls w := ∀ l ∈ ls, K.Valid (K.tyOf l) (w l)
  readDec := (obsContracts ks K).readDec
  writeDec _ _ _ _ _ _ := inferInstance

/-- The read contract (Spec 1 §66.3): every leaf of the region that is in the domain has a valid
content in the store. -/
theorem obsContracts_read_iff {st : RefState} {V : VStore} {c a : Nat} {ls : List Nat} :
    (obsContracts ks K).readOK st V c a ls ↔
      ∀ l ∈ ls, VDomO ks st.1 l → ∃ v, V l = some v ∧ K.Valid (K.tyOf l) v := by
  refine forall_congr' fun l => forall_congr' fun _ => forall_congr' fun _ => ?_
  cases h : V l with
  | none => exact ⟨fun h' => h'.elim, fun ⟨v, hv, _⟩ => by cases hv⟩
  | some v => exact ⟨fun h' => ⟨v, rfl, h'⟩, fun ⟨v', hv, hval⟩ => by cases hv; exact hval⟩

end Ern.ControlFlow
