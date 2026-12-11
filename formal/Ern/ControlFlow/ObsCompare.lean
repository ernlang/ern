import Ern.ControlFlow.ObsExec

/-!
# Evaluation model with two content regimes: comparison with the instance of milestone 2

Exploratory formalization of the design text, section B1.4.1.4. The design text is not normative;
the frozen specifications prevail.

The instance `obsInterface`, with the contracts `obsContracts` and the deferred effect `obsD`, and
the instance `evalInterface` of milestone 2, with `domContracts` and `storeD`, are compared on an
explicit fragment: no leaf is `Synchronized`, no leaf holds a stored authority in the state before
or after the step, and the request stores no authority. On this fragment a successful step of
one is a successful step of the other between the same states, with the same result
(`obsStep_iff_evalStep`, `resultOfO_eq_resultOfB`, `ochain_chain`, `chain_ochain`).

Outside the fragment the stores of the two instances differ: a `Synchronized` leaf is in the
domain of milestone 2 and not in the domain of the instance (`stores_differ_sync`); a leaf that
holds a stored authority is in the domain of the instance and not in the domain of milestone 2
(`stores_differ_stored`). No unconditional equivalence is stated.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {K K' : TyContract} {L : MutexLayout}

/-! ## The fragment -/

/-- Without a `Synchronized` leaf, the observed leaves are the `Atomic` leaves. -/
theorem observed_iff_atomic (hS : ∀ l, ¬ SyncLeaf ks l) (l : Nat) :
    Observed ks l ↔ AtomicLeaf ks l :=
  ⟨fun h => h.elim id fun h' => absurd h' (hS l), .inl⟩

/-- Without a `Synchronized` leaf and without a stored authority, the domain of the instance is
the domain of milestone 2. -/
theorem vdomO_iff_plain {s : SC} (hS : ∀ l, ¬ SyncLeaf ks l) (hst : ∀ l, ¬ StoredAccess s l)
    (l : Nat) : VDomO ks s l ↔ VDom ks s l :=
  ⟨fun h => ((vdomO_iff_vdom (ks := ks)).2 ⟨h, hst l⟩).1,
   fun h => ((vdomO_iff_vdom (ks := ks)).1 ⟨h, hS l⟩).1⟩

/-- The observation of the instance that has the `Atomic` components `o`, when no leaf is
`Synchronized`: there is no other component. -/
def OObs.ofE (hS : ∀ l, ¬ SyncLeaf ks l) : (r : EReq) → EObs ks K r → OObs ks K r
  | .kernel (.read _ _) _, o => (o, fun l _ h => absurd h (hS l))
  | .kernel (.derive ..) _, o => (o, ())
  | .kernel (.split ..) _, o => (o, ())
  | .kernel (.release _) _, o => (o, ())
  | .kernel (.transfer ..) _, o => (o, ())
  | .kernel (.depend ..) _, o => (o, ())
  | .kernel (.enter ..) _, o => (o, ())
  | .kernel .exit _, o => (o, ())
  | .kernel (.write ..) _, o => (o, ())
  | .kernel (.writeShared ..) _, o => (o, ())
  | .kernel (.pin _) _, o => (o, ())
  | .kernel (.unpin _) _, o => (o, ())
  | .kernel (.endUse _) _, o => (o, ())
  | .kernel (.free ..) _, o => (o, ())
  | .kernel (.alloc ..) _, o => (o, ())
  | .kernel (.store ..) _, o => (o, ())
  | .spawn .., o => (o, ())
  | .terminate, o => (o, ())
  | .join _, o => (o, ())
  | .deriveSync _, o => (o, ())
  | .newMutex _, o => (o, ())
  | .acquire _, o => (o, ())
  | .unlock _, o => (o, ())
  | .resetLock _, o => (o, ())
  | .spawnVal .., o => (o, ())
  | .newArena .., o => (o, ())
  | .issue .., o => (o, ())
  | .reset _, o => (o, ())
  | .readShared .., o => (o, ())
  | .store .., o => (o, ())
  | .rmw .., o => (o, ())
  | .cas .., o => (o, ())

/-- The `Atomic` components of `OObs.ofE` are the given ones. -/
theorem OObs.ofE_fst (hS : ∀ l, ¬ SyncLeaf ks l) (r : EReq) (o : EObs ks K r) :
    (OObs.ofE hS r o).1 = o := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-! ## Contracts, store and result on the fragment -/

/-- On the fragment the type contracts of the instance and those of milestone 2 permit the same
requests. -/
theorem permits_iff {r : EReq} {c : Nat} {s : RefState} {V : VStore}
    (hS : ∀ l, ¬ SyncLeaf ks l) (hst : ∀ l, ¬ StoredAccess s.1 l) :
    (obsContracts ks K').Permits r c s V ↔ (domContracts ks K').Permits r c s V := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      exact forall_congr' fun l => forall_congr' fun _ =>
        imp_congr (vdomO_iff_plain hS hst l) Iff.rfl
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- On the fragment the deferred effect of the instance is the deferred effect of milestone 2,
for every passive representation and every residual content. -/
theorem obsD_eq_storeD {rep : Nat → Nat} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
    {s s' : RefState} {V : VStore} (hS : ∀ l, ¬ SyncLeaf ks l)
    (hpre : ∀ l, ¬ StoredAccess s.1 l) (hpost : ∀ l, ¬ StoredAccess s'.1 l)
    (hsto : ∀ l, storedIn r s l = none) :
    obsD ks rep r c s s' V = storeD ks resid r c s s' V := by
  funext l
  unfold obsD storeD
  have e' : VDomO ks s'.1 l ↔ VDom ks s'.1 l := vdomO_iff_plain hS hpost l
  have e : VDomO ks s.1 l ↔ VDom ks s.1 l := vdomO_iff_plain hS hpre l
  rw [hsto l]
  by_cases h' : VDom ks s'.1 l
  · have g' : VDomO ks s'.1 l := e'.2 h'
    by_cases h : VDom ks s.1 l
    · have g : VDomO ks s.1 l := e.2 h
      simp only [g', h', g, h, ↓reduceIte]
    · have g : ¬ VDomO ks s.1 l := fun x => h (e.1 x)
      have g₂ : ¬ (StoredAccess s.1 l ∧ isLeaf s.1.P l ∧ s.1.flat.Usable l ∧ s.1.I l = .init) :=
        fun x => hpre l x.1
      simp only [g', h', g, h, g₂, ↓reduceIte]
  · have g' : ¬ VDomO ks s'.1 l := fun x => h' (e'.1 x)
    simp only [g', h', ↓reduceIte]

/-- On the fragment the update of the store of the instance is the update of milestone 2. -/
theorem updateVO_eq_updateV {rep : Nat → Nat} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {s s' : RefState} {V : VStore} (hS : ∀ l, ¬ SyncLeaf ks l)
    (hpre : ∀ l, ¬ StoredAccess s.1 l) (hpost : ∀ l, ¬ StoredAccess s'.1 l)
    (hsto : ∀ l, storedIn r s l = none) :
    updateVO ks (obsD ks rep) r c o s s' V = updateV ks (storeD ks resid) r c o.1 s s' V := by
  unfold updateVO updateV
  by_cases hd : r.Deferred = true
  · simp only [hd, ↓reduceIte]; exact obsD_eq_storeD hS hpre hpost hsto
  · have hd' : r.Deferred = false := Bool.eq_false_iff.2 hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    funext l
    cases r.written o.1 l with
    | none => rfl
    | some w =>
      by_cases ha : AtomicLeaf ks l
      · have g : Observed ks l := (observed_iff_atomic hS l).2 ha
        simp only [g, ha, ↓reduceIte]
      · have g : ¬ Observed ks l := fun x => ha ((observed_iff_atomic hS l).1 x)
        simp only [g, ha, ↓reduceIte]

/-- The components of an ordinary read on the fragment are those of milestone 2. -/
theorem readValsO_eq_readValsB {s : SC} {V : VStore} {ls : List Nat}
    (oa : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (os : (l : Nat) → l ∈ ls → SyncLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (hS : ∀ l, ¬ SyncLeaf ks l) (hst : ∀ l, ¬ StoredAccess s l) :
    readValsO ks K V ls oa os = readValsB ks K s V ls oa := by
  unfold readValsO readValsB
  refine List.map_congr_left fun x _ => ?_
  by_cases ha : AtomicLeaf ks x.1
  · simp only [ha, ↓reduceDIte]
  · simp only [ha, hS x.1, hst x.1, ↓reduceDIte, ↓reduceIte]

/-- **B1.4.1.3 on the fragment**: the result of a step of the instance is the completed result of
milestone 2 for the `Atomic` components of its observation. -/
theorem resultOfO_eq_resultOfB {r : EReq} {o : OObs ks K r} {s : RefState} {V : VStore}
    (hS : ∀ l, ¬ SyncLeaf ks l) (hst : ∀ l, ¬ StoredAccess s.1 l) :
    resultOfO ks K r o s V = resultOfB ks K r o.1 s V := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact congrArg Res.vals (readValsO_eq_readValsB o.1 o.2 hS hst)
    | _ => rfl
  | _ => rfl

/-! ## Steps and chains on the fragment (B1.4.1.4) -/

/-- **B1.4.1.4, on an explicit fragment**: when no leaf is `Synchronized`, no leaf holds a stored
authority before or after, and the request stores no authority, a successful step of the instance
is a successful step of the instance of milestone 2 on the `Atomic` components of its
observation, between the same states, and conversely. Every passive representation, every
residual content. -/
theorem obsStep_iff_evalStep {rep : Nat → Nat} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState} (hS : ∀ l, ¬ SyncLeaf ks l)
    (hpre : ∀ l, ¬ StoredAccess st.1.1 l) (hpost : ∀ l, ¬ StoredAccess st'.1.1 l)
    (hsto : ∀ l, storedIn r st.1 l = none) :
    ObsStep ks L K (obsContracts ks K') (obsD ks rep) r c o st st' ↔
      EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o.1 st st' := by
  unfold ObsStep EvalStep
  rw [permits_iff hS hpre, updateVO_eq_updateV (rep := rep) (resid := resid) hS hpre hpost hsto]

/-- The fragment on a list of steps: in the state before and in the state after each step no
leaf holds a stored authority, and no request stores one. -/
def PlainSteps (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, (∀ l, ¬ StoredAccess x.pre.1.1 l) ∧ (∀ l, ¬ StoredAccess x.post.1.1 l) ∧
    ∀ l, storedIn x.req x.pre.1 l = none

/-- **B1.4.1.4, on an explicit fragment**: a chain of the instance on the fragment is a chain of
the instance of milestone 2, with the same contexts, requests, states and `Atomic`
observations. -/
theorem ochain_chain {rep : Nat → Nat} {resid : Nat → Nat → Nat} {st : EState}
    {steps : List (ObsRec ks K)} (hS : ∀ l, ¬ SyncLeaf ks l)
    (h : OChain L (obsContracts ks K') (obsD ks rep) st steps)
    (hf : PlainSteps (steps.map ObsRec.toE)) :
    Chain L (domContracts ks K') (storeD ks resid) st (steps.map ObsRec.toE) := by
  induction h with
  | nil => exact .nil
  | @cons x xs hs _ ih =>
    obtain ⟨hpre, hpost, hsto⟩ := hf x.toE (List.mem_cons_self ..)
    exact .cons (x := x.toE) ((obsStep_iff_evalStep hS hpre hpost hsto).1 hs)
      (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- The step of the instance that has the `Atomic` observation of a step of milestone 2, when no
leaf is `Synchronized`. -/
def OpStep.toO (hS : ∀ l, ¬ SyncLeaf ks l) (x : OpStep ks K) : ObsRec ks K :=
  ⟨x.ctx, x.req, OObs.ofE hS x.req x.obs, x.pre, x.post⟩

/-- **B1.4.1.4, on an explicit fragment**: a chain of the instance of milestone 2 on the fragment
is a chain of the instance. -/
theorem chain_ochain {rep : Nat → Nat} {resid : Nat → Nat → Nat} {st : EState}
    {steps : List (OpStep ks K)} (hS : ∀ l, ¬ SyncLeaf ks l)
    (h : Chain L (domContracts ks K') (storeD ks resid) st steps) (hf : PlainSteps steps) :
    OChain L (obsContracts ks K') (obsD ks rep) st (steps.map (OpStep.toO hS)) := by
  induction h with
  | nil => exact .nil
  | @cons x xs hs _ ih =>
    obtain ⟨hpre, hpost, hsto⟩ := hf x (List.mem_cons_self ..)
    refine .cons (x := x.toO hS) ((obsStep_iff_evalStep (rep := rep) (resid := resid)
      (o := OObs.ofE hS x.req x.obs) hS hpre hpost hsto).2 ?_)
      (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [OObs.ofE_fst]; exact hs

/-! ## Outside the fragment (B1.4.1.4) -/

/-- A `Synchronized` leaf that is usable and `Init` and holds no stored authority has a content in
a store of milestone 2 and none in a store of the instance: the two stores differ. -/
theorem stores_differ_sync {s : SC} {V V' : VStore} {l : Nat} (hv : VInv ks s V)
    (hv' : VInvO ks s V') (hd : VDom ks s l) (hs : SyncLeaf ks l) : V l ≠ V' l := by
  intro e
  have h1 : (V l).isSome = true := (hv l).2 hd
  have h2 : VDomO ks s l := (hv' l).1 (e ▸ h1)
  exact h2.2.2.2 (.inr hs)

/-- A leaf of the domain of the instance that holds a stored authority has a content in a store
of the instance and none in a store of milestone 2: the two stores differ. -/
theorem stores_differ_stored {s : SC} {V V' : VStore} {l : Nat} (hv : VInv ks s V)
    (hv' : VInvO ks s V') (hd : VDomO ks s l) (hs : StoredAccess s l) : V l ≠ V' l := by
  intro e
  have h1 : (V' l).isSome = true := (hv' l).2 hd
  have h2 : VDom ks s l := (hv l).1 (e ▸ h1)
  exact h2.2.2.2.2 hs

end Ern.ControlFlow
