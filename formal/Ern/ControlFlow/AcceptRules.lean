import Ern.ControlFlow.Accept
import Ern.ControlFlow.ObsResults

/-!
# The acceptance judgment on the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P34)
and section B1.4.7 (P19, P20). The design text is not normative; the frozen specifications
prevail.

* `obsJudg`: the judgment of the instance: the formation contract of a request is the validity
  of the contents it writes (`EReq.WritesOK`), and the protocol premises it asks for are the
  `Synchronized` leaves of its region.
* `Fact`, `AState`: finite analysis states, lists of facts of a closed vocabulary, with their
  denotation; the facts that read the environment only are stable under every rely.
* `rule_readV`, `rule_observe`, `rule_observe_shared`, `rule_write`, `rule_sharedStore`,
  `rule_store`, `rule_rmw`, `rule_cas`: one rule for each form of request. Each gives the
  premises of the rule of an operation (`OpPrem`). Its premises read the request, the
  environment, the store and the labelled step of the inherited machine; `Ready` stays a premise
  of the rule, and the protocol premises are recorded, not proved.

The rules are stated on the instance for every value contract, hence on the typed instance and
on the raw one, and for every domain of admissible observations.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The judgment of the instance (B1.7, P31, P34) -/

/-- The leaves of the region whose content a request reads or writes (Spec 1 §66–§68; C37,
C39). -/
def EReq.region : EReq → List Nat
  | .kernel (.read _ ls) _ => ls
  | .kernel (.write _ ls) _ => ls
  | .kernel (.writeShared _ ls) _ => ls
  | .readShared _ l _ => [l]
  | .store _ region _ _ => region
  | .rmw _ l _ _ => [l]
  | .cas _ l _ _ _ _ => [l]
  | _ => []

/-- The `Synchronized` leaves of the region of a request (B1.4.1.4): the leaves for which the
request asks for a protocol premise (B1.7, P31). -/
def EReq.syncLeaves (ks : KShared) (r : EReq) : List Nat :=
  r.region.filter fun l => decide (SyncLeaf ks l)

/-- The judgment of the instance (B1.7, P31, P34), for a validity `Φ` of the contents, a rely, a
guarantee and a domain of admissible observations: the formation contract of a request is the
validity of the contents it writes; the protocol premises it asks for are the `Synchronized`
leaves of its region. -/
def obsJudg (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (Φ : Nat → Nat → Prop) (rely guar : EState → EState → Prop)
    (dom : (r : EReq) → OObs ks K r → EState → Prop) : Judgment (obsInterface ks L K T D) Nat :=
  ⟨rely, guar, dom, fun r => EReq.WritesOK Φ r, fun r => EReq.syncLeaves ks r⟩

/-! ## Finite analysis states (B1.7, P31) -/

/-- A fact of an analysis state (B1.7, P31), in a closed vocabulary:

* `valid x τ`: the variable `x` is bound to a valid value of the type `τ`;
* `eq x n`, `ne x n`: the refinement of a branch on the value of `x`;
* `content l x`, `stored l v`: the logical store holds at the leaf `l` the value of `x`, the
  value `v`;
* `state S`: the state is `S`; a fact of a context that runs alone. -/
inductive Fact (K : TyContract) where
  | valid (x : Nat) (τ : K.Ty)
  | eq (x n : Nat)
  | ne (x n : Nat)
  | content (l x : Nat)
  | stored (l v : Nat)
  | state (S : EState)

/-- What a fact denotes: a predicate on the environment and the state. -/
def Fact.den : Fact K → Env → EState → Prop
  | .valid x τ, e, _ => K.Valid τ (e x)
  | .eq x n, e, _ => e x = n
  | .ne x n, e, _ => e x ≠ n
  | .content l x, e, s => s.2 l = some (e x)
  | .stored l v, _, s => s.2 l = some v
  | .state S, _, s => s = S

/-- The facts that read the environment only. -/
def Fact.isLocal : Fact K → Bool
  | .valid _ _ => true
  | .eq _ _ => true
  | .ne _ _ => true
  | _ => false

/-- A finite analysis state: a list of facts. -/
abbrev AState (K : TyContract) : Type := List (Fact K)

/-- What a finite analysis state denotes: every fact holds. -/
def AState.den (A : AState K) : Env → EState → Prop := fun e s => ∀ f ∈ A, f.den e s

/-- A fact that reads the environment only does not read the state. -/
theorem Fact.den_local {f : Fact K} (h : f.isLocal = true) (e : Env) (s s' : EState) :
    f.den e s → f.den e s' := by
  cases f <;> first | exact id | cases h

/-- **Invalidation of the facts that are not stable** (B1.7, P31, P33): the facts of an analysis
state that read the environment only form an analysis state that it implies. -/
theorem AState.den_local {A : AState K} {e : Env} {s : EState} (h : A.den e s) :
    AState.den (A.filter Fact.isLocal) e s :=
  fun f hf => h f (List.mem_filter.1 hf).1

/-- An analysis state whose facts read the environment only is stable under every rely (B1.7,
P33). -/
theorem AState.stable_local {Ob : Type} (J : Judgment (obsInterface ks L K T D) Ob)
    {A : AState K} (h : ∀ f ∈ A, f.isLocal = true) : Stable J A.den :=
  fun e s s' hA _ f hf => (Fact.den_local (h f hf) e s s') (hA f hf)

/-- The denotation of an analysis state with one more fact. -/
theorem AState.den_cons {f : Fact K} {A : AState K} {e : Env} {s : EState} :
    AState.den (f :: A) e s ↔ f.den e s ∧ A.den e s := by
  simp [AState.den]

/-! ## The store and the result of each form of request (B1.4.1.3, B1.4.1.4) -/

/-- The logical store after a write of the contents `w` in the region `ls` (Spec 1 §67, §68;
B1.4.1.4): a leaf of the region that is not observed receives its content; an observed leaf is
not an entry of the store. -/
def storeSet (ks : KShared) (ls : List Nat) (w : Nat → Nat) (V : VStore) : VStore :=
  fun l => if l ∈ ls then (if Observed ks l then V l else some (w l)) else V l

/-- The result of an ordinary read of a region with no observed leaf is determined by the
logical store (B1.4.1.4). -/
theorem readValsO_noObs (V : VStore) (ls : List Nat)
    (oa : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (os : (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (h : ∀ l ∈ ls, ¬ Observed ks l) : readValsO ks K V ls oa os = ls.map V := by
  unfold readValsO
  have hx : ∀ x : { l // l ∈ ls },
      (if h : AtomicLeaf ks x.1 then some (oa x.1 x.2 h).1
        else if h' : SyncLeaf ks x.1 then some (os x.1 x.2 h').1 else V x.1) = V x.1 := by
    intro x
    have hn := h x.1 x.2
    simp only [Observed, not_or] at hn
    simp [hn.1, hn.2]
  rw [List.map_congr_left fun x _ => hx x]
  exact List.attach_map_val

/-- A read does not change the logical store (B1.4.5). -/
theorem updateVO_read {a : Nat} {ls : List Nat} {c : Nat}
    {o : OObs ks K (.kernel (.read a ls) ())} {s s' : RefState} {V : VStore} :
    updateVO ks D (.kernel (.read a ls) ()) c o s s' V = V :=
  updateVO_of_not_written rfl fun _ => rfl

/-- A `readShared` does not change the logical store (B1.4.5; C37). -/
theorem updateVO_readShared {a l : Nat} {ord : MemOrder} {c : Nat}
    {o : OObs ks K (.readShared a l ord)} {s s' : RefState} {V : VStore} :
    updateVO ks D (.readShared a l ord) c o s s' V = V :=
  updateVO_of_not_written rfl fun _ => rfl

/-- The logical store after an ordinary write (Spec 1 §67; B1.4.1.4). -/
theorem updateVO_write {a : Nat} {ls : List Nat} {w : Nat → Nat} {c : Nat}
    {o : OObs ks K (.kernel (.write a ls) w)} {s s' : RefState} {V : VStore} :
    updateVO ks D (.kernel (.write a ls) w) c o s s' V = storeSet ks ls w V := by
  funext l
  by_cases h : l ∈ ls <;> simp [updateVO, EReq.Deferred, EReq.written, storeSet, h]

/-- The logical store after a shared write (Spec 1 §68; B1.4.1.4). -/
theorem updateVO_writeShared {a : Nat} {ls : List Nat} {w : Nat → Nat} {c : Nat}
    {o : OObs ks K (.kernel (.writeShared a ls) w)} {s s' : RefState} {V : VStore} :
    updateVO ks D (.kernel (.writeShared a ls) w) c o s s' V = storeSet ks ls w V := by
  funext l
  by_cases h : l ∈ ls <;> simp [updateVO, EReq.Deferred, EReq.written, storeSet, h]

/-- The logical store after a `store` (C39; B1.4.1.4). -/
theorem updateVO_store {a : Nat} {ls : List Nat} {ord : Option MemOrder} {w : Nat → Nat}
    {c : Nat} {o : OObs ks K (.store a ls ord w)} {s s' : RefState} {V : VStore} :
    updateVO ks D (.store a ls ord w) c o s s' V = storeSet ks ls w V := by
  funext l
  by_cases h : l ∈ ls <;> simp [updateVO, EReq.Deferred, EReq.written, storeSet, h]

/-- The logical store after an RMW (C39; B1.4.1.4): the written content is the image of the
observation of the step. -/
theorem updateVO_rmw {a l₀ : Nat} {ord : MemOrder} {f : Nat → Nat} {c : Nat}
    {o : OObs ks K (.rmw a l₀ ord f)} {s s' : RefState} {V : VStore} :
    updateVO ks D (.rmw a l₀ ord f) c o s s' V = storeSet ks [l₀] (fun _ => f o.1.1) V := by
  funext l
  by_cases h : l = l₀ <;> simp [updateVO, EReq.Deferred, EReq.written, storeSet, h]

/-- The logical store after a compare-and-exchange (C39; B1.4.1.4): the success branch writes
the replacement; the failure branch writes nothing. -/
theorem updateVO_cas {a l₀ : Nat} {su fa : MemOrder} {ex rep : Nat} {c : Nat}
    {o : OObs ks K (.cas a l₀ su fa ex rep)} {s s' : RefState} {V : VStore} :
    updateVO ks D (.cas a l₀ su fa ex rep) c o s s' V =
      if o.1.1.2 = true then storeSet ks [l₀] (fun _ => rep) V else V := by
  funext l
  by_cases h : l = l₀ <;> cases hb : o.1.1.2 <;>
    simp [updateVO, EReq.Deferred, EReq.written, storeSet, h, hb]

/-- A result with no component binds nothing. -/
theorem bindRes_none (e : Env) (x : Option Nat) : e.bindRes x .none = e := by
  cases x <;> rfl

/-! ## The rules, one for each form of request (B1.7, P31; B1.4.7, P19, P20) -/

section Rules

variable {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {rdy : Prop}
  {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat}

/-- The premises of the rule of an operation on the instance (B1.7, P31), from premises on the
labelled step of the inherited machine: for every state of `A`, every admissible observation and
every successor of the inherited state, the environment in which the result is bound and the
state with the updated store satisfy `Post`. The `Synchronized` leaves of the region are
recorded in `O`. -/
theorem opPrem_obs {req : Env → ReqOf (obsInterface ks L K T D) .plain}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A req)
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A req)
    (hwf : ∀ e s, A e s → EReq.WritesOK Φ (req e).1)
    (hO : ∀ e s, A e s → ∀ l ∈ EReq.region (req e).1, SyncLeaf ks l → l ∈ O)
    (hpost : ∀ e s, A e s → ∀ o : OObs ks K (req e).1, dom (req e).1 o s → ∀ s' : RefState,
      LStep ks L (eLabel (req e).1 c o.1) s.1 s' →
      Post (e.bindRes x (resultOfO ks K (req e).1 o s.1 s.2))
        (s', updateVO ks D (req e).1 c o s.1 s' s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A req x Post O where
  stable := hst
  wf := hwf
  ready := hrdy
  transfer := fun e s hA o ho s' hs => by
    obtain ⟨s₁, V'⟩ := s'
    obtain ⟨-, hl, hv⟩ := hs
    have hp := hpost e s hA o ho s₁ hl
    dsimp only at hv
    rw [← hv] at hp
    exact hp
  guar := hg
  proto := fun e s hA l hl => by
    simp only [obsJudg, EReq.syncLeaves, List.mem_filter, decide_eq_true_eq] at hl
    exact hO e s hA l hl.1 hl.2

/-- The request function of an ordinary read (Spec 1 §66). -/
abbrev readReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a : Env → Nat) (ls : Env → List Nat) :
    Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.kernel (.read (a e) (ls e)) (), rfl⟩

/-- The request function of a `readShared` (C37). -/
abbrev sharedReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a l : Env → Nat) (ord : Env → MemOrder) :
    Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.readShared (a e) (l e) (ord e), rfl⟩

/-- The request function of an ordinary write (Spec 1 §67). -/
abbrev writeReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a : Env → Nat) (ls : Env → List Nat) (w : Env → Nat → Nat) :
    Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.kernel (.write (a e) (ls e)) (w e), rfl⟩

/-- The request function of a shared write (Spec 1 §68). -/
abbrev wsReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a : Env → Nat) (ls : Env → List Nat) (w : Env → Nat → Nat) :
    Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.kernel (.writeShared (a e) (ls e)) (w e), rfl⟩

/-- The request function of a `store` (C39). -/
abbrev storeReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a : Env → Nat) (ls : Env → List Nat) (ord : Env → Option MemOrder)
    (w : Env → Nat → Nat) : Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.store (a e) (ls e) (ord e) (w e), rfl⟩

/-- The request function of an RMW (C39). -/
abbrev rmwReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a l : Env → Nat) (ord : Env → MemOrder) (f : Env → Nat → Nat) :
    Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.rmw (a e) (l e) (ord e) (f e), rfl⟩

/-- The request function of a compare-and-exchange (C39). -/
abbrev casReq (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (a l : Env → Nat) (su fa : Env → MemOrder) (ex rep : Env → Nat) :
    Env → ReqOf (obsInterface ks L K T D) .plain :=
  fun e => ⟨.cas (a e) (l e) (su e) (fa e) (ex e) (rep e), rfl⟩

/-- **Rule `readV`** (B1.7, P31; B1.4.1.4): an ordinary read of a region with no observed leaf.
The result is determined by the logical store, and the store is kept: `Post` may carry a fact on
the content read. No protocol premise is recorded. -/
theorem rule_readV {a : Env → Nat} {ls : Env → List Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls))
    (hno : ∀ e s, A e s → ∀ l ∈ ls e, ¬ Observed ks l)
    (hpost : ∀ e s, A e s → ∀ s' : RefState,
      LStep ks L (.kernel c (.read (a e) (ls e))) s.1 s' →
      Post (e.bindRes x (.vals ((ls e).map s.2))) (s', s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (readReq ks L K T D a ls) x Post O :=
  opPrem_obs hst hrdy hg (fun _ _ _ => trivial)
    (fun e s hA l hl hs => absurd (.inr hs) (hno e s hA l hl))
    fun e s hA o _ s' hl => by
      have hp := hpost e s hA s' hl
      rw [← readValsO_noObs s.2 (ls e) o.1 o.2 (hno e s hA)] at hp
      show Post (e.bindRes x (.vals (readValsO ks K s.2 (ls e) o.1 o.2)))
        (s', updateVO ks D (.kernel (.read (a e) (ls e)) ()) c o s.1 s' s.2)
      rw [updateVO_read]
      exact hp

/-- **Rule `observe`, ordinary read** (B1.7, P31; B1.4.7, P19): an ordinary read of a region
that contains an observed leaf. `Post` holds for every admissible observation: with the domain of
all the observations, for every value of the typed domain of each observed leaf; no fact on the
provenance of an observed value is available. A protocol premise is recorded for each
`Synchronized` leaf of the region. -/
theorem rule_observe {a : Env → Nat} {ls : Env → List Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls))
    (hO : ∀ e s, A e s → ∀ l ∈ ls e, SyncLeaf ks l → l ∈ O)
    (hpost : ∀ e s, A e s → ∀ o : OObs ks K (.kernel (.read (a e) (ls e)) ()),
      dom (.kernel (.read (a e) (ls e)) ()) o s → ∀ s' : RefState,
      LStep ks L (.kernel c (.read (a e) (ls e))) s.1 s' →
      Post (e.bindRes x (.vals (readValsO ks K s.2 (ls e) o.1 o.2))) (s', s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (readReq ks L K T D a ls) x Post O :=
  opPrem_obs hst hrdy hg (fun _ _ _ => trivial) hO fun e s hA o ho s' hl => by
    show Post (e.bindRes x (.vals (readValsO ks K s.2 (ls e) o.1 o.2)))
      (s', updateVO ks D (.kernel (.read (a e) (ls e)) ()) c o s.1 s' s.2)
    rw [updateVO_read]
    exact hpost e s hA o ho s' hl

/-- **Rule `observe`, `readShared`** (B1.7, P31; B1.4.7, P19; C37). `Post` holds for every
admissible value of the unit: with the domain of all the observations, for every value of its
typed domain. -/
theorem rule_observe_shared {a l : Env → Nat} {ord : Env → MemOrder}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord))
    (hO : ∀ e s, A e s → SyncLeaf ks (l e) → l e ∈ O)
    (hpost : ∀ e s, A e s → ∀ v : { v : Nat // K.Valid (K.tyOf (l e)) v },
      dom (.readShared (a e) (l e) (ord e)) (v, ()) s → ∀ s' : RefState,
      LStep ks L (.readShared c (a e) (l e) (ord e) v.1) s.1 s' →
      Post (e.bindRes x (.vals [some v.1])) (s', s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (sharedReq ks L K T D a l ord) x Post O :=
  opPrem_obs hst hrdy hg (fun _ _ _ => trivial)
    (fun e s hA l' hl hs => by
      obtain rfl : l' = l e := List.mem_singleton.1 hl
      exact hO e s hA hs)
    fun e s hA o ho s' hl => by
      show Post (e.bindRes x (.vals [some o.1.1]))
        (s', updateVO ks D (.readShared (a e) (l e) (ord e)) c o s.1 s' s.2)
      rw [updateVO_readShared]
      exact hpost e s hA o.1 ho s' hl

/-- **Rule `write`** (B1.7, P31, P34; Spec 1 §67): the write contract, the validity of the
written contents, is a premise; the store receives them. A protocol premise is recorded for
each `Synchronized` leaf of the region. -/
theorem rule_write {a : Env → Nat} {ls : Env → List Nat} {w : Env → Nat → Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (writeReq ks L K T D a ls w))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (writeReq ks L K T D a ls w))
    (hw : ∀ e s, A e s → ∀ l ∈ ls e, Φ l (w e l))
    (hO : ∀ e s, A e s → ∀ l ∈ ls e, SyncLeaf ks l → l ∈ O)
    (hpost : ∀ e s, A e s → ∀ s' : RefState,
      LStep ks L (.kernel c (.write (a e) (ls e))) s.1 s' →
      Post e (s', storeSet ks (ls e) (w e) s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (writeReq ks L K T D a ls w) x Post O :=
  opPrem_obs hst hrdy hg hw hO fun e s hA o _ s' hl => by
    show Post (e.bindRes x .none)
      (s', updateVO ks D (.kernel (.write (a e) (ls e)) (w e)) c o s.1 s' s.2)
    rw [updateVO_write, bindRes_none]
    exact hpost e s hA s' hl

/-- **Rule `sharedStore`, shared write** (B1.7, P31, P34; Spec 1 §68): the validity of the
written contents is a premise. A protocol premise is recorded for each `Synchronized` leaf of the
region. -/
theorem rule_sharedStore {a : Env → Nat} {ls : Env → List Nat} {w : Env → Nat → Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (wsReq ks L K T D a ls w))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (wsReq ks L K T D a ls w))
    (hw : ∀ e s, A e s → ∀ l ∈ ls e, Φ l (w e l))
    (hO : ∀ e s, A e s → ∀ l ∈ ls e, SyncLeaf ks l → l ∈ O)
    (hpost : ∀ e s, A e s → ∀ s' : RefState,
      LStep ks L (.kernel c (.writeShared (a e) (ls e))) s.1 s' →
      Post e (s', storeSet ks (ls e) (w e) s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (wsReq ks L K T D a ls w) x Post O :=
  opPrem_obs hst hrdy hg hw hO fun e s hA o _ s' hl => by
    show Post (e.bindRes x .none)
      (s', updateVO ks D (.kernel (.writeShared (a e) (ls e)) (w e)) c o s.1 s' s.2)
    rw [updateVO_writeShared, bindRes_none]
    exact hpost e s hA s' hl

/-- **Rule `sharedStore`, `store`** (B1.7, P31, P34; C39): the validity of the written contents
is a premise. A protocol premise is recorded for each `Synchronized` leaf of the region. -/
theorem rule_store {a : Env → Nat} {ls : Env → List Nat} {ord : Env → Option MemOrder}
    {w : Env → Nat → Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy →
      Ready (obsJudg ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w))
    (hw : ∀ e s, A e s → ∀ l ∈ ls e, Φ l (w e l))
    (hO : ∀ e s, A e s → ∀ l ∈ ls e, SyncLeaf ks l → l ∈ O)
    (hpost : ∀ e s, A e s → ∀ s' : RefState,
      LStep ks L (.writeShared c (a e) (ls e) (ord e) .store) s.1 s' →
      Post e (s', storeSet ks (ls e) (w e) s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (storeReq ks L K T D a ls ord w) x Post O :=
  opPrem_obs hst hrdy hg hw hO fun e s hA o _ s' hl => by
    show Post (e.bindRes x .none)
      (s', updateVO ks D (.store (a e) (ls e) (ord e) (w e)) c o s.1 s' s.2)
    rw [updateVO_store, bindRes_none]
    exact hpost e s hA s' hl

/-- **Rule `rmw`** (B1.7, P31, P34; C39): the function preserves the validity on every value;
`Post` holds for every admissible observation, with the observed value and its image as result.
The written content is the image of the observation of the step. -/
theorem rule_rmw {a l : Env → Nat} {ord : Env → MemOrder} {f : Env → Nat → Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (rmwReq ks L K T D a l ord f))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (rmwReq ks L K T D a l ord f))
    (hf : ∀ e s, A e s → ∀ v, Φ (l e) v → Φ (l e) (f e v))
    (hO : ∀ e s, A e s → SyncLeaf ks (l e) → l e ∈ O)
    (hpost : ∀ e s, A e s → ∀ v : { v : Nat // K.Valid (K.tyOf (l e)) v },
      dom (.rmw (a e) (l e) (ord e) (f e)) (v, ()) s → ∀ s' : RefState,
      LStep ks L (.writeShared c (a e) [l e] (some (ord e)) (.rmw v.1)) s.1 s' →
      Post (e.bindRes x (.vals [some v.1, some (f e v.1)]))
        (s', storeSet ks [l e] (fun _ => f e v.1) s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (rmwReq ks L K T D a l ord f) x Post O :=
  opPrem_obs hst hrdy hg hf
    (fun e s hA l' hl hs => by
      obtain rfl : l' = l e := List.mem_singleton.1 hl
      exact hO e s hA hs)
    fun e s hA o ho s' hl => by
      show Post (e.bindRes x (.vals [some o.1.1, some (f e o.1.1)]))
        (s', updateVO ks D (.rmw (a e) (l e) (ord e) (f e)) c o s.1 s' s.2)
      rw [updateVO_rmw]
      exact hpost e s hA o.1 ho s' hl

/-- **Rule `cas`** (B1.7, P31, P34; C39): the replacement is valid; two exits, each a
successful step: the success branch writes the replacement, the failure branch writes nothing
and is not a `fail`. `Post` holds for every admissible observation of each branch. -/
theorem rule_cas {a l : Env → Nat} {su fa : Env → MemOrder} {ex rep : Env → Nat}
    (hst : Stable (obsJudg ks L K T D Φ rely guar dom) A)
    (hrdy : rdy →
      Ready (obsJudg ks L K T D Φ rely guar dom) c A (casReq ks L K T D a l su fa ex rep))
    (hg : Guar (obsJudg ks L K T D Φ rely guar dom) c A (casReq ks L K T D a l su fa ex rep))
    (hrep : ∀ e s, A e s → Φ (l e) (rep e))
    (hO : ∀ e s, A e s → SyncLeaf ks (l e) → l e ∈ O)
    (hsucc : ∀ e s, A e s →
      ∀ p : EObs ks K (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)), p.1.2 = true →
      dom (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) (p, ()) s → ∀ s' : RefState,
      LStep ks L (eLabel (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) c p) s.1 s' →
      Post (e.bindRes x (.valStatus p.1.1 true)) (s', storeSet ks [l e] (fun _ => rep e) s.2))
    (hfail : ∀ e s, A e s →
      ∀ p : EObs ks K (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)), p.1.2 = false →
      dom (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) (p, ()) s → ∀ s' : RefState,
      LStep ks L (eLabel (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) c p) s.1 s' →
      Post (e.bindRes x (.valStatus p.1.1 false)) (s', s.2)) :
    OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
      (casReq ks L K T D a l su fa ex rep) x Post O :=
  opPrem_obs hst hrdy hg hrep
    (fun e s hA l' hl hs => by
      obtain rfl : l' = l e := List.mem_singleton.1 hl
      exact hO e s hA hs)
    fun e s hA o ho s' hl => by
      show Post (e.bindRes x (.valStatus o.1.1.1 o.1.1.2))
        (s', updateVO ks D (.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) c o s.1 s' s.2)
      rw [updateVO_cas]
      cases hb : o.1.1.2 with
      | true =>
        simp only [↓reduceIte]
        exact hsucc e s hA o.1 hb ho s' hl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hfail e s hA o.1 hb ho s' hl

/-- **The exit of `observe` holds for every value of the typed domain** (B1.7, P31; B1.4.7,
P19): with the domain of all the observations, the premises of the rule of a `readShared` give
`Post` for every valid value of the unit with which the step succeeds, whatever wrote it. -/
theorem observe_every_value {a l : Env → Nat} {ord : Env → MemOrder} {y : Nat}
    (h : OpPrem (obsJudg ks L K T D Φ rely guar fun _ _ _ => True) (obsResult ks L K T D) c rdy
      A (sharedReq ks L K T D a l ord) (some y) Post O)
    {e : Env} {s s' : EState} (hA : A e s) (v : Nat) (hv : K.Valid (K.tyOf (l e)) v)
    (hs : ObsStep ks L K T D (.readShared (a e) (l e) (ord e)) c (⟨v, hv⟩, ()) s s') :
    Post (e.set y v) s' :=
  h.transfer e s hA (⟨v, hv⟩, ()) trivial s' hs

end Rules

end Ern.ControlFlow
