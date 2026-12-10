import Ern.ControlFlow.ValueCorr

/-!
# Evaluation model: the raw machine, executions, local well-formedness, propagation

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7, with B1.1.8 and B1.1.9. The design text is not normative; the frozen specifications
prevail.

* `rawK` (B1.4.7): the contract of values whose observation domain is total; the raw machine is
  the enriched instance on it, the type contracts staying those of the typed contract.
* `eNamed`, `EExecution` (B1.1.8): the named states of an enriched trace and an execution: a
  pre-execution, an `EventConsistent` graph of finite causal past, and the correspondence of the
  reference on the projection. No other condition enters it.
* `EReq.WritesOK`, `OpStep.ObsOK`, `OpStep.ReadOK`, `OpStep.WrOK`, `LocalWF`, `LocallyWF`
  (B1.4.7): the local well-formedness of a program for a predicate on the pairs of a leaf and a
  value.
* `propagate_core`, `propagation`, `validity_coverage` (B1.4.7; C34.1, C34.6): the propagation of
  such a predicate along the causal past.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The raw machine (B1.4.7) -/

/-- The contract of values with a total observation domain (B1.4.7): every value is valid for
every type; the types, the comparison and the strength are those of `K`. The raw machine is the
enriched instance `evalInterface ks L (rawK K) (domContracts ks K) D`: its type contracts and the
formation of its written contents stay those of `K`. -/
def rawK (K : TyContract) : TyContract where
  Ty := K.Ty
  tyOf := K.tyOf
  Valid _ _ := True
  Match := K.Match
  Strong := K.Strong
  validDec _ _ := instDecidableTrue
  matchDec := K.matchDec

/-! ## Contents written and local well-formedness (B1.4.7) -/

/-- The contents that a request writes satisfy `Φ`, as a condition on the request (B1.4.7): the
operands of a write, ordinary or shared; the image by the function of an RMW of a value that
satisfies `Φ`; the replacement of a compare-and-exchange. -/
def EReq.WritesOK (Φ : Nat → Nat → Prop) : EReq → Prop
  | .kernel (.write _ ls) w => ∀ l ∈ ls, Φ l (w l)
  | .kernel (.writeShared _ ls) w => ∀ l ∈ ls, Φ l (w l)
  | .store _ region _ w => ∀ l ∈ region, Φ l (w l)
  | .rmw _ l _ f => ∀ v, Φ l v → Φ l (f v)
  | .cas _ l _ _ _ rep => Φ l rep
  | _ => True

/-- Every content that the step of a request writes satisfies `Φ`, when the request satisfies
`EReq.WritesOK` and the observations of the step satisfy `Φ` (C39; B1.4.7). -/
theorem written_phi {Φ : Nat → Nat → Prop} {r : EReq} {o : EObs ks K r} (hw : r.WritesOK Φ)
    (ho : ∀ l v, r.obsAt o l = some v → Φ l v) (l w : Nat) (h : r.written o l = some w) :
    Φ l w := by
  cases r with
  | kernel op wv =>
    cases op with
    | write a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ hw l hl
      · simp [EReq.written, hl] at h
    | writeShared a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ hw l hl
      · simp [EReq.written, hl] at h
    | _ => simp [EReq.written] at h
  | store a region ord wv =>
    by_cases hl : l ∈ region
    · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hw l hl
    · simp [EReq.written, hl] at h
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · subst hl
      simp only [EReq.written, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hw o.1 (ho l o.1 (by simp [EReq.obsAt]))
    · simp [EReq.written, hl] at h
  | cas a l' su fa e rep =>
    by_cases hl : l = l' ∧ o.1.2 = true
    · simp only [EReq.written, hl, and_self, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hl.1 ▸ hw
    · simp [EReq.written, hl] at h
  | _ => simp [EReq.written] at h

/-- A deferred request writes no content by itself (B1.4.5). -/
theorem deferred_written {r : EReq} (o : EObs ks K r) (hr : r.Deferred = true) (l : Nat) :
    r.written o l = none := by
  cases r with
  | kernel op w => cases op <;> first | rfl | cases hr
  | store a region ord w => cases hr
  | rmw a l' ord f => cases hr
  | cas a l' su fa e rep => cases hr
  | _ => rfl

/-- The observations of the step satisfy `Φ` (B1.4.7). -/
def OpStep.ObsOK (Φ : Nat → Nat → Prop) (x : OpStep ks K) : Prop :=
  ∀ l v, x.req.obsAt x.obs l = some v → Φ l v

/-- The contents of the logical store that the step returns, as an ordinary read, satisfy `Φ`
(B1.4.7). -/
def OpStep.ReadOK (ks : KShared) (Φ : Nat → Nat → Prop) (x : OpStep ks K) : Prop :=
  ∀ a ls w, x.req = .kernel (.read a ls) w → ∀ l ∈ ls, VDom ks x.pre.1.1 l →
    ∀ v, x.pre.2 l = some v → Φ l v

/-- The contents that the step writes satisfy `Φ` (B1.4.7). -/
def OpStep.WrOK (Φ : Nat → Nat → Prop) (x : OpStep ks K) : Prop :=
  ∀ l v, x.req.written x.obs l = some v → Φ l v

/-- Local well-formedness along a list of operation steps (B1.4.7): if every result that the
earlier steps of the context of a step returned satisfies `Φ`, observations of units and contents
read in the logical store, then the contents that the request of the step writes satisfy `Φ`. -/
def LocalWF (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K)) : Prop :=
  ∀ (j : Nat) (x : OpStep ks K), steps[j]? = some x →
    (∀ (i : Nat) (y : OpStep ks K), i < j → steps[i]? = some y → y.ctx = x.ctx →
      y.ObsOK Φ ∧ y.ReadOK ks Φ) →
    x.req.WritesOK Φ

/-- **Named premise: the program is locally well-formed for `Φ`** (B1.4.7; B1.1.9): for every
pre-execution of the program and every context, if every result that the steps of the context
returned so far satisfies `Φ`, then the contents written by the request the context presents
satisfy `Φ`. It is stated on the instance the pre-executions are taken on; for the raw machine,
on the contract `rawK`. -/
def LocallyWF (Φ : Nat → Nat → Prop) (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) : Prop :=
  ∀ tr cfg, EPreExec P R pol statics V₀ p tr cfg → ∀ c r, cfg.Fronts c r →
    (∀ y ∈ opSteps (evalInit ks L K T D statics V₀ p).st tr, y.ctx = c →
      y.ObsOK Φ ∧ y.ReadOK ks Φ) →
    r.WritesOK Φ

/-- A run splits before each of its operation steps: the prefix is a run, its operation steps are
the earlier ones, and at its last configuration the context of the step presents its request
(B1.2.5). -/
theorem erun_prefix {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') :
    ∀ j x, (opSteps cfg.st tr)[j]? = some x →
      ∃ tr₁ cfg₁, ERun P R pol cfg tr₁ cfg₁ ∧
        opSteps cfg.st tr₁ = (opSteps cfg.st tr).take j ∧ cfg₁.Fronts x.ctx x.req := by
  induction h with
  | nil => intro j x hx; cases hx
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    intro j x hx
    cases l with
    | op c r o w =>
      cases j with
      | zero =>
        cases hx
        refine ⟨[], cfg, .nil, rfl, ?_⟩
        have hk := hs.2
        cases hk with
        | op hth hh _ _ _ _ => exact ⟨_, _, hth, hh⟩
      | succ j =>
        obtain ⟨tr₁, cfg₃, hr, he, hf⟩ := ih j x hx
        exact ⟨_, cfg₃, .cons hs hr, congrArg (OpStep.mk c r o cfg.st cfg₁.st :: ·) he, hf⟩
    | ctl c =>
      obtain ⟨tr₁, cfg₃, hr, he, hf⟩ := ih j x hx
      exact ⟨_, cfg₃, .cons hs hr, he, hf⟩
    | fail c r o =>
      obtain ⟨tr₁, cfg₃, hr, he, hf⟩ := ih j x hx
      exact ⟨_, cfg₃, .cons hs hr, he, hf⟩

/-- A program that is locally well-formed for `Φ` is so along the operation steps of each of its
pre-executions (B1.4.7). -/
theorem localWF_of_locally {Φ : Nat → Nat → Prop} {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    {cfg : Config (evalInterface ks L K T D)} (hl : LocallyWF Φ P R pol statics V₀ p)
    (h : EPreExec P R pol statics V₀ p tr cfg) :
    LocalWF ks Φ (opSteps (evalInit ks L K T D statics V₀ p).st tr) := by
  intro j x hx hprev
  obtain ⟨tr₁, cfg₁, hr, he, hf⟩ := erun_prefix h j x hx
  refine hl tr₁ cfg₁ hr x.ctx x.req hf fun y hy hc => ?_
  rw [he] at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
  have hi' : i < j := Nat.lt_of_lt_of_le hi (by rw [List.length_take]; exact Nat.min_le_left _ _)
  refine hprev i _ hi' ?_ hc
  rw [List.getElem_take]
  exact List.getElem?_eq_getElem _

/-! ## The units of the accesses of a step (C36–C39) -/

/-- Named premise of fragment (C13–C18, C48): the request is not an operation of the reference
mutex. The controller accesses of these operations have an event that designates a unit, and the
enriched instance gives them neither an observation nor a written content. -/
def NoCtl : EReq → Prop
  | .newMutex _ => False
  | .acquire _ => False
  | .unlock _ => False
  | .resetLock _ => False
  | _ => True

/-- A leaf of a region that is `Atomic` of nonzero size is one of its unit leaves. -/
theorem mem_unitLeaves {ls : List Nat} {l : Nat} (hl : l ∈ ls) (hat : AtomicLeaf ks l)
    (hnz : ¬ ZeroAtomic ks l) : l ∈ unitLeaves ks ls :=
  List.mem_filter.2 ⟨hl, decide_eq_true ⟨hat, hnz⟩⟩

/-- The classified accesses of the label of a request, on an `Atomic` leaf of nonzero size, are
on the unit leaves of the request, for a request that is not an operation of the reference mutex
(C36–C39). -/
theorem classify_units {R₀ : CtlOrders} {st : RefState} {r : EReq} {c : Nat} {o : EObs ks K r}
    {acc : List LeafAccess} {a : LeafAccess}
    (hc : classify ks L R₀ st (eLabel r c o) = some acc) (ha : a ∈ acc) (hnc : NoCtl r)
    (hat : AtomicLeaf ks a.leaf) (hnz : ¬ ZeroAtomic ks a.leaf) : a.leaf ∈ r.units ks := by
  cases r with
  | kernel op w =>
    cases op with
    | read a' ls =>
      have hc' : some (ls.map fun l => (⟨l, .read, none, .observe⟩ : LeafAccess)) = some acc := hc
      cases hc'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      exact mem_unitLeaves hl hat hnz
    | write a' ls =>
      have hc' : some (ls.map fun l => (⟨l, .write, none, .modify⟩ : LeafAccess)) = some acc := hc
      cases hc'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      exact mem_unitLeaves hl hat hnz
    | writeShared a' ls =>
      have hc' : (if WriteDisciplineOK ks ls none .store then
          some (sharedWrites ks ls none .store) else none) = some acc := hc
      split at hc'
      · cases hc'
        exact mem_unitLeaves (mem_sharedWrites ha).1 hat hnz
      · cases hc'
    | _ =>
      have hc' : some ([] : List LeafAccess) = some acc := hc
      cases hc'
      cases ha
  | readShared a' l ord =>
    have hc' : some [(⟨l, .read, some ord, .observe⟩ : LeafAccess)] = some acc := hc
    cases hc'
    cases List.mem_singleton.1 ha
    exact mem_unitLeaves (List.mem_singleton_self l) hat hnz
  | store a' region ord w =>
    have hc' : some (sharedWrites ks region ord .store) = some acc := hc
    cases hc'
    exact mem_unitLeaves (mem_sharedWrites ha).1 hat hnz
  | rmw a' l ord f =>
    have hc' : some (sharedWrites ks [l] (some ord) (.rmw o.1)) = some acc := hc
    cases hc'
    exact mem_unitLeaves (mem_sharedWrites ha).1 hat hnz
  | cas a' l su fa e rep =>
    have hc' : classify ks L R₀ st (.cas c a' l su fa
        (if o.1.2 = true then CasBranch.success o.1.1 else CasBranch.failure o.1.1)) =
        some acc := hc
    cases hb : o.1.2 with
    | true =>
      simp only [hb, ↓reduceIte, classify, Option.some.injEq] at hc'
      subst hc'
      cases List.mem_singleton.1 ha
      exact mem_unitLeaves (List.mem_singleton_self l) hat hnz
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, classify, Option.some.injEq] at hc'
      subst hc'
      cases List.mem_singleton.1 ha
      exact mem_unitLeaves (List.mem_singleton_self l) hat hnz
  | newMutex g => exact False.elim hnc
  | acquire i => exact False.elim hnc
  | unlock i => exact False.elim hnc
  | resetLock i => exact False.elim hnc
  | _ =>
    have hc' : some ([] : List LeafAccess) = some acc := hc
    cases hc'
    cases ha

/-- A request with at most one unit leaf, one of which is `l`, has exactly `l`. -/
theorem units_eq_of_mem {r : EReq} {l : Nat} (h1 : OneUnit ks r) (hm : l ∈ r.units ks) :
    r.units ks = [l] := by
  unfold OneUnit at h1
  cases hu : r.units ks with
  | nil => rw [hu] at hm; cases hm
  | cons a t =>
    rw [hu] at hm h1
    cases t with
    | nil => cases List.mem_singleton.1 hm; rfl
    | cons b t => exact absurd (Nat.le_of_succ_le_succ h1) (Nat.not_succ_le_zero _)

/-- The label of index `i` of the labels of a list of operation steps. -/
theorem labels_getElem {steps : List (OpStep ks K)} {i : Nat} {y : OpStep ks K}
    (hy : steps[i]? = some y) :
    ∃ h : i < (steps.map fun x => eLabel x.req x.ctx x.obs).length,
      (steps.map fun x => eLabel x.req x.ctx x.obs)[i] = eLabel y.req y.ctx y.obs := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact ⟨by rw [List.length_map]; exact hi, List.getElem_map ..⟩

/-- The classified accesses of a step, on an `Atomic` leaf of nonzero size, are on the unit
leaves of its request (C36–C39). -/
theorem stepAccess_units {R₀ : CtlOrders} {σ : Nat → RefState} {steps : List (OpStep ks K)}
    {i : Nat} {y : OpStep ks K} {a : LeafAccess} (hy : steps[i]? = some y)
    (ha : StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) i a)
    (hnc : NoCtl y.req) (hat : AtomicLeaf ks a.leaf) (hnz : ¬ ZeroAtomic ks a.leaf) :
    a.leaf ∈ y.req.units ks := by
  obtain ⟨h, acc, hc, hm⟩ := ha
  obtain ⟨_, e⟩ := labels_getElem hy
  rw [e] at hc
  exact classify_units hc hm hnc hat hnz

/-- K2 of the correspondence on a list of operation steps (C28): `po` relates the events of two
steps of one context, in the order of the trace. -/
theorem steps_po {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {σ : Nat → RefState} {steps : List (OpStep ks K)}
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ) {i j : Nat}
    {y x : OpStep ks K} {a d : E} (hy : steps[i]? = some y) (hx : steps[j]? = some x)
    (hij : i < j) (hc : y.ctx = x.ctx) (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) :
    G.po a d := by
  obtain ⟨hi, ei⟩ := labels_getElem hy
  obtain ⟨hj, ej⟩ := labels_getElem hx
  refine hcor.po i j hi hj a d hij ?_ ha hd
  rw [ei, ej]
  show (refLabel _ y.ctx _).requester = (refLabel _ x.ctx _).requester
  rw [refLabel_requester, refLabel_requester, hc]

/-! ## Executions (B1.1.8) -/

/-- The named states of a list of operation steps from the state `st₀` (B1.1.8): state `i` is the
inherited state before step `i`, and the last one the state the steps reach. -/
def eNamed (st₀ : EState) (steps : List (OpStep ks K)) (i : Nat) : RefState :=
  match steps[i]? with
  | some x => x.pre.1
  | none => (chainEnd st₀ steps).1

/-- **An execution of the enriched instance** (B1.1.8): a pre-execution, an event graph that is
`EventConsistent` (C34) and has a finite causal past, and the correspondence of the reference
(C26–C28) between the projection of the pre-execution and the graph. Nothing else enters it:
neither `SafeConcurrentTrace`, nor the correspondence of values, nor a link between the order of
the trace and `hb`; these are premises of the statements that need them. -/
structure EExecution {E U S : Type} (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D))
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)))
    (cfg : Config (evalInterface ks L K T D)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop where
  pre : EPreExec P R pol statics V₀ p tr cfg
  consistent : G.EventConsistent
  finitePast : G.FiniteCausalPast
  corresponds : Corresponds G
    (eNamed (evalInit ks L K T D statics V₀ p).st
      (opSteps (evalInit ks L K T D statics V₀ p).st tr))
    (eprojLabels tr) ρ

/-! ## Propagation along the causal past (B1.4.7; C34.1, C34.6) -/

section Core

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
  {Φ : Nat → Nat → Prop}

/-- The skeleton of the propagation (B1.4.7; C34.1, C34.6), by well-founded induction on the
causal past (`wf_causal`). `Rd` is the property of the contents of the logical store a step
reads; it is established by `hread` from the steps of the strict causal past. The observation of
a unit comes from its source `rf`, which is in the causal past (C34.1); the contents written come
from the local well-formedness and from the results of the earlier steps of the context, which
`po` puts in the causal past (C28). -/
theorem propagate_core {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {steps : List (OpStep ks K)} {Rd : OpStep ks K → Prop}
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hrd : ∀ i x l v, steps[i]? = some x → x.req.units ks = [l] →
      x.req.obsAt x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valR e = some v')
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : ∀ x ∈ steps, ∀ l v, l ∉ x.req.units ks → x.req.obsAt x.obs l = some v → Φ l v)
    (hiw : ∀ w d j x l v, init w = true → G.rf w d → ρ.ev j = some d → steps[j]? = some x →
      x.req.units ks = [l] → G.valW w = some v → Φ l v)
    (hlwf : LocalWF ks Φ steps) {Sset : E → Prop}
    (hS : ∀ d a, Sset d → G.PoSwRf a d → Sset a)
    (hread : ∀ j x d, steps[j]? = some x → ρ.ev j = some d → Sset d →
      (∀ i y a, steps[i]? = some y → ρ.ev i = some a → Relation.TransGen G.PoSwRf a d →
        y.ObsOK Φ ∧ Rd y ∧ y.WrOK Φ) → Rd x)
    (hRd : ∀ x, Rd x → x.ReadOK ks Φ)
    (hRd0 : ∀ i x, steps[i]? = some x → ρ.ev i = none → Rd x) :
    ∀ d, Sset d → ∀ j x, steps[j]? = some x → ρ.ev j = some d →
      x.ObsOK Φ ∧ Rd x ∧ x.WrOK Φ := by
  have hSt : ∀ {a d}, Relation.TransGen G.PoSwRf a d → Sset d → Sset a := by
    intro a d h
    induction h with
    | single h => exact fun hd => hS _ _ hd h
    | tail _ h ih => exact fun hd => ih (hS _ _ hd h)
  have hmem : ∀ {i : Nat} {x : OpStep ks K}, steps[i]? = some x → x ∈ steps :=
    fun h => List.mem_of_getElem? h
  intro d
  refine (G.wf_causal hcons.2.2.2.2.2.1 hfin).induction
    (C := fun d => Sset d → ∀ j x, steps[j]? = some x → ρ.ev j = some d →
      x.ObsOK Φ ∧ Rd x ∧ x.WrOK Φ) d ?_
  intro d ih hSd j x hj hd
  have hpast : ∀ i y a, steps[i]? = some y → ρ.ev i = some a →
      Relation.TransGen G.PoSwRf a d → y.ObsOK Φ ∧ Rd y ∧ y.WrOK Φ :=
    fun i y a hi ha hlt => ih a hlt (hSt hlt hSd) i y hi ha
  have hRdx : Rd x := hread j x d hj hd hSd hpast
  have hobs : x.ObsOK Φ := by
    intro l v hv
    by_cases hm : l ∈ x.req.units ks
    · have hu := units_eq_of_mem (hone x (hmem hj)) hm
      obtain ⟨e', v', he', hv'⟩ := hrd j x l v hj hu hv
      rw [hd] at he'
      cases he'
      have hvv := (hvc j x d l hj hd hu).1 v' hv'
      rw [hv] at hvv
      cases hvv
      obtain ⟨-, w, hrf, hvw, hsrc⟩ := rf_transport hcons hvc hcov hj hd hu hv'
      rcases hsrc with hi | ⟨i, y, hy, hw, hwr⟩
      · exact hiw w d j x l v hi hrf hd hj hu hvw
      · obtain ⟨u, hmo, hro⟩ := hcons.1.1 w d hrf
        obtain ⟨xa, ya, hxa, hya, hleaf, hat, hnz⟩ := hul.leaf i j w d u hw hd hmo.1 hro.1
        have h1 : xa.leaf ∈ y.req.units ks :=
          stepAccess_units hy hxa (hnc y (hmem hy)) hat hnz
        have h2 : ya.leaf ∈ x.req.units ks :=
          stepAccess_units hj hya (hnc x (hmem hj)) (hleaf ▸ hat) (hleaf ▸ hnz)
        rw [hu] at h2
        have e2 : ya.leaf = l := List.mem_singleton.1 h2
        have hyu : y.req.units ks = [l] :=
          units_eq_of_mem (hone y (hmem hy)) (by rw [← e2, ← hleaf]; exact h1)
        exact (hpast i y w hy hw (.single (.inr (.inr hrf)))).2.2 l v (hwr l hyu)
    · exact hnon x (hmem hj) l v hm hv
  refine ⟨hobs, hRdx, ?_⟩
  have hwok : x.req.WritesOK Φ := hlwf j x hj fun i y hij hy hc => by
    cases he : ρ.ev i with
    | some a =>
      have hpo : G.po a d := steps_po hcor hy hj hij hc he hd
      have := hpast i y a hy he (.single (.inl hpo))
      exact ⟨this.1, hRd y this.2.1⟩
    | none =>
      refine ⟨fun l v hv => ?_, hRd y (hRd0 i y hy he)⟩
      by_cases hm : l ∈ y.req.units ks
      · obtain ⟨e', v', he', -⟩ :=
          hrd i y l v hy (units_eq_of_mem (hone y (hmem hy)) hm) hv
        rw [he] at he'
        cases he'
      · exact hnon y (hmem hy) l v hm hv
  exact fun l v hv => written_phi hwok hobs l v hv

end Core

/-! ## The propagation (B1.4.7; C34.1, C34.6) -/

section Propagation

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
  {Φ : Nat → Nat → Prop}

/-- Named premise (C27, C31; B1.4.7): the observation of a unit by a step has an event with a
read component. The conditions of the reference go from the event to the step
(`StepOrders`), not from the observation of the step to the event. -/
def ObsCovered (ks : KShared) (steps : List (OpStep ks K)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop :=
  ∀ (i : Nat) (x : OpStep ks K) (l v : Nat), steps[i]? = some x → x.req.units ks = [l] →
    x.req.obsAt x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valR e = some v'

/-- Named premise (C38; B1.4.5, B1.4.7): the observations on the leaves that have no unit satisfy
`Φ`. An `Atomic` leaf of zero size has no unit, hence no source `rf`. -/
def NonUnitObsOK (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l v, l ∉ x.req.units ks → x.req.obsAt x.obs l = some v → Φ l v

/-- Named premise (C31, C34.1; B1.4.7): the initial writes satisfy `Φ`. The reference gives no
map from units to leaves: the value of an initial write is related to the leaf of the step whose
event reads it. -/
def InitWritesOK (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U Nat S) (ρ : StepEvents E) (init : E → Bool) : Prop :=
  ∀ (w d : E) (j : Nat) (x : OpStep ks K) (l v : Nat), init w = true → G.rf w d →
    ρ.ev j = some d → steps[j]? = some x → x.req.units ks = [l] → G.valW w = some v → Φ l v

/-- Named premise of the transfers (Spec 1 §63; C5; B1.4.5): `Φ` passes from a leaf to the leaf
that a `transfer` or a `spawn` by value puts in correspondence with it. -/
def XferPhi (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l l', xferSource x.req x.pre.1 x.post.1 l' = some l → ∀ v, Φ l v → Φ l' v

/-- Named premise (Spec 1 §62, §65; B1.4.5): the residual content of a leaf that holds a stored
authority satisfies `Φ`. -/
def ResidOK (Φ : Nat → Nat → Prop) (resid : Nat → Nat → Nat) (steps : List (OpStep ks K)) :
    Prop :=
  ∀ x ∈ steps, ∀ l a, StoredAccess x.pre.1.1 l → storedName x.pre.1.1 l = some a →
    Φ l (resid a l)

/-- Named premise (B1.4.1.4, B1.4.5): before each step, the logical store has no content outside
its domain. It is one half of the domain invariant. -/
def StoreInDom (ks : KShared) (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l, (x.pre.2 l).isSome = true → VDom ks x.pre.1.1 l

/-- For the validity of a contract, `Φ` passes along the transfers of typed leaves (Spec 1 §63;
B1.4.5). -/
theorem xferPhi_of_typed {K₀ : TyContract} {steps : List (OpStep ks K)}
    (h : ∀ x ∈ steps, XferTyped ks K₀ x.req x.pre.1 x.post.1) :
    XferPhi (fun l v => K₀.Valid (K₀.tyOf l) v) steps := fun x hx l l' hs v hv => by
  have e : K₀.tyOf l = K₀.tyOf l' := (xferSource_typed (h x hx) hs).2
  show K₀.Valid (K₀.tyOf l') v
  rw [← e]
  exact hv

/-- **B1.4.7; C34.1, C34.6**: the propagation along the causal past, on a chain of steps of the
enriched instance with the deferred effect of the fragment. Let `e` be an event. If `OrdAt` holds
for the steps whose event is in the causal past of `e`, `e` included, then every value observed,
read in the logical store, moved, or written by one of these steps satisfies `Φ`. Fragment:
every contract of values and every type contracts, hence the raw machine; requests with at most
one unit, none an operation of the reference mutex. -/
theorem propagation {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOK ks Φ steps) (hiw : InitWritesOK ks Φ steps G ρ init)
    (hinit : ∀ l v, st₀.2 l = some v → Φ l v)
    (hxf : XferPhi Φ steps) (hres : ResidOK Φ resid steps) (hdom : StoreInDom ks steps)
    (hlwf : LocalWF ks Φ steps) (e : E)
    (hord : ∀ j d, ρ.ev j = some d → (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      OrdAt ks steps G ρ j) :
    ∀ j x d, steps[j]? = some x → ρ.ev j = some d →
      (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      x.ObsOK Φ ∧ (∀ l v, x.ReadsV ks l → x.pre.2 l = some v → Φ l v) ∧ x.WrOK Φ := by
  intro j x d hj hd hSd
  refine propagate_core (Rd := fun x => ∀ l v, x.ReadsV ks l → x.pre.2 l = some v → Φ l v)
    (Sset := fun d => d = e ∨ Relation.TransGen G.PoSwRf d e)
    hcons hfin hcor hul hvc hcov hoc hone hnc hnon hiw hlwf ?_ ?_ ?_ ?_ d hSd j x hj hd
  · rintro d a (rfl | h) hp
    · exact .inr (.single hp)
    · exact .inr (.trans (.single hp) h)
  · intro j x d hj hd hSd hpast l v hr hv
    rcases ordinary_source hch (hord j d hd hSd) hj hr with
      ⟨k, y, hlast, hy, hdy, heq, a, b, ha, hb, hhb⟩ | ⟨-, heq⟩
    · rw [hd] at hb
      cases hb
      have hlt : Relation.TransGen G.PoSwRf a d :=
        G.tg_poSwRf (fun _ _ h => h.elim .inl (fun h => .inr (.inl h))) hhb
      obtain ⟨-, hyr, hyw⟩ := hpast k y a hy ha hlt
      obtain ⟨y', hy', hfix⟩ := hlast.2.1
      rw [hy] at hy'
      cases hy'
      have hym : y ∈ steps := List.mem_of_getElem? hy
      rw [heq] at hv
      have hstep := hch.step_at hy
      rw [hstep.2.2] at hv
      unfold updateV at hv
      cases hdef : y.req.Deferred with
      | true =>
        simp only [hdef, ↓reduceIte, storeD, hdy] at hv
        by_cases hpre : VDom ks y.pre.1.1 l
        · rcases hfix with ⟨hw, -⟩ | ⟨-, hn⟩
          · exact absurd (deferred_written y.obs hdef l) hw
          · exact absurd hpre hn
        · simp only [hpre, ↓reduceIte] at hv
          split at hv
          · rename_i hsa
            cases hn : storedName y.pre.1.1 l with
            | none => rw [hn] at hv; cases hv
            | some a' =>
              rw [hn] at hv
              cases hv
              exact hres y hym l a' hsa.1 hn
          · cases hsrc : xferSource y.req y.pre.1 y.post.1 l with
            | none => rw [hsrc] at hv; cases hv
            | some src =>
              rw [hsrc] at hv
              have hv' : y.pre.2 src = some v := hv
              have hds : VDom ks y.pre.1.1 src := hdom y hym src (by rw [hv']; rfl)
              exact hxf y hym src l hsrc v (hyr src v ⟨hds, .inr ⟨l, hsrc⟩⟩ hv')
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hv
        cases hw : y.req.written y.obs l with
        | none =>
          rw [hw] at hv
          have hv' : y.pre.2 l = some v := hv
          have hpre : VDom ks y.pre.1.1 l := hdom y hym l (by rw [hv']; rfl)
          rcases hfix with ⟨hw', -⟩ | ⟨-, hn⟩
          · exact absurd hw hw'
          · exact absurd hpre hn
        | some w =>
          rw [hw] at hv
          by_cases hat : AtomicLeaf ks l
          · exact absurd hat hdy.2.2.2.1
          · simp only [hat, ↓reduceIte, Option.some.injEq] at hv
            exact hv ▸ hyw l w hw
    · rw [heq] at hv
      exact hinit l v hv
  · exact fun x h a ls w hr l hl hd v hv => h l v ⟨hd, .inl ⟨a, ls, w, hr, hl⟩⟩ hv
  · intro i x hx hn l v hr _
    obtain ⟨e', he'⟩ := hcov.step i x hx (.inr (.inr ⟨l, hr⟩))
    rw [hn] at he'
    cases he'

/-- **B1.4.7; C34.1, C34.6**: the propagation on an execution of the enriched instance with the
deferred effect of the fragment, for a program that is locally well-formed for `Φ`. The raw
machine is the instance on the contract `rawK`. -/
theorem propagation_exec {R₀ : CtlOrders} {init : E → Bool} {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy}
    {statics : Statics} {V₀ : VStore} {p : Prog (evalInterface ks L K T (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) ×
      Config (evalInterface ks L K T (storeD ks resid)))}
    {cfg : Config (evalInterface ks L K T (storeD ks resid))}
    (hex : EExecution P R pol statics V₀ p tr cfg G ρ)
    (hul : UnitLeaf ks L R₀
      (eNamed (evalInit ks L K T (storeD ks resid) statics V₀ p).st
        (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
      (eprojLabels tr) G ρ)
    (hvc : ValueCorr ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ)
    (hcov : StepCovered ks
      (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ init)
    (hoc : ObsCovered ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ)
    (hone : ∀ x ∈ opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr,
      OneUnit ks x.req)
    (hnc : ∀ x ∈ opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr, NoCtl x.req)
    (hnon : NonUnitObsOK ks Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hiw : InitWritesOK ks Φ
      (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ init)
    (hinit : ∀ l v, V₀ l = some v → Φ l v)
    (hxf : XferPhi Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hres : ResidOK Φ resid (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hdom : StoreInDom ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hlwf : LocallyWF Φ P R pol statics V₀ p) (e : E)
    (hord : ∀ j d, ρ.ev j = some d → (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      OrdAt ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ j) :
    ∀ j x d, (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr)[j]? = some x →
      ρ.ev j = some d → (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      x.ObsOK Φ ∧ (∀ l v, x.ReadsV ks l → x.pre.2 l = some v → Φ l v) ∧ x.WrOK Φ := by
  have hcor := hex.corresponds
  rw [← opSteps_labels] at hcor hul
  exact propagation (opSteps_chain hex.pre) hex.consistent hex.finitePast hcor hul hvc hcov hoc
    hone hnc hnon hiw hinit hxf hres hdom (localWF_of_locally hlwf hex.pre) e hord

/-! ## Coverage of the typed domain (B1.4.1.4, B1.1.9; Spec 1 §66.3) -/

/-- Spec 1 §66.3: under the read contract of the fragment, every content that a successful read
returns from the logical store is a valid value of the declared type of its leaf. Fragment: every
contract of observations, hence the raw machine. -/
theorem read_contract_ok {K₀ : TyContract} {x : OpStep ks K}
    (h : EvalStep ks L K (domContracts ks K₀) D x.req x.ctx x.obs x.pre x.post) :
    x.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) := by
  intro a ls w hr l hl hd v hv
  have hp := h.1
  rw [hr] at hp
  obtain ⟨v', hv', hval⟩ := (domContracts_read_iff (ks := ks) (K := K₀)).1 hp l hl hd
  rw [hv] at hv'
  cases hv'
  exact hval

/-- **B1.4.1.4, B1.4.7; Spec 1 §66.3**: coverage without a link between the order of the trace and
`hb`. Under the read contract of the fragment, every value observed, returned by an ordinary read
or written by a step that has an event is valid for its declared type. The contents that an
ordinary read returns are guarded by the contract; the observation of a unit comes from its
source `rf` (C34.1). Fragment: every contract of observations, hence the raw machine; every
deferred effect. -/
theorem validity_coverage {K₀ : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState}
    {init : E → Bool} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L (domContracts ks K₀) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps G ρ init)
    (hlwf : LocalWF ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps) :
    ∀ j x d, steps[j]? = some x → ρ.ev j = some d →
      x.ObsOK (fun l v => K₀.Valid (K₀.tyOf l) v) ∧
      x.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) ∧
      x.WrOK (fun l v => K₀.Valid (K₀.tyOf l) v) := by
  intro j x d hj hd
  exact propagate_core (Rd := fun x => x.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v))
    (Sset := fun _ => True) hcons hfin hcor hul hvc hcov hoc hone hnc hnon hiw hlwf
    (fun _ _ _ _ => trivial) (fun j x _ hj _ _ _ => read_contract_ok (hch.step_at hj))
    (fun _ h => h) (fun i x hx _ => read_contract_ok (hch.step_at hx)) d trivial j x hj hd

end Propagation

end Ern.ControlFlow
