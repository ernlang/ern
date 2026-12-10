import Ern.ControlFlow.StoreValid
import Ern.ConcurrencyModel.SafeTrace

/-!
# Evaluation model: the correspondence of values, the order of steps, the ordinary source

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.5
and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `OpStep`, `opSteps`, `Chain` (B1.4.1.3): the operation steps of an enriched run with their
  states, indexed as the projection `eprojLabels`.
* `EReq.obsAt`, `EReq.units`, `OneUnit`, `ValueCorr`, `StepCovered` (C31, C34.1, C37, C39;
  B1.4.7): the correspondence of the values of the events of steps with the observations and the
  written contents, distinct from the conditions of the reference, and two named premises.
* `StepPrec`, `OpStep.Fixes`, `OpStep.ReadsV`, `OrdAt`, `TraceOrdered` (B1.4.1.4, B1.4.7): the
  order of steps given by `hb`, the step that fixes a content, and the named premise that links
  the order of the trace to `hb`.
* `rf_transport`, `rmw_values`, `cas_values` (C34.1, C34.2, C34.3, C39): the transport of
  values.
* `read_source`, `source_prec`, `source_maximal`, `source_unique` (B1.4.7): the ordinary source.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The operation steps of a run (B1.4.1.3) -/

/-- An operation step of an enriched run (B1.4.1.3): its context, its request, its observation,
the enriched states before and after it. -/
structure OpStep (ks : KShared) (K : TyContract) where
  ctx : Nat
  req : EReq
  obs : EObs ks K req
  pre : EState
  post : EState

/-- The operation steps of a trace that starts in the state `st`, in order (B1.4.1.3). The index
of a step in this list is its index in the projection `eprojLabels`. -/
def opSteps : EState →
    List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)) →
    List (OpStep ks K)
  | _, [] => []
  | st, (.op c r o _, cfg) :: tr => ⟨c, r, o, st, cfg.st⟩ :: opSteps cfg.st tr
  | _, (.ctl _, cfg) :: tr => opSteps cfg.st tr
  | _, (.fail _ _ _, cfg) :: tr => opSteps cfg.st tr

/-- The labels of the operation steps are the projection of the trace (B1.4.1.3). -/
theorem opSteps_labels (st : EState)
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))) :
    (opSteps st tr).map (fun x => eLabel x.req x.ctx x.obs) = eprojLabels tr := by
  induction tr generalizing st with
  | nil => rfl
  | cons y tr ih =>
    obtain ⟨l, cfg⟩ := y
    cases l with
    | op c r o w => exact congrArg (eLabel r c o :: ·) (ih cfg.st)
    | ctl c => exact ih cfg.st
    | fail c r o => exact ih cfg.st

/-- A list of operation steps is a chain from the state `st`: each is a successful step of the
enriched instance, from the state the previous one reaches (B1.4.1.3). -/
inductive Chain (L : MutexLayout) (T : TypeContracts) (D : DeferredV) :
    EState → List (OpStep ks K) → Prop where
  | nil {st : EState} : Chain L T D st []
  | cons {x : OpStep ks K} {xs : List (OpStep ks K)} :
      EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post → Chain L T D x.post xs →
      Chain L T D x.pre (x :: xs)

/-- **B1.4.1.3**: the operation steps of a run with results form a chain from the state of its
first configuration. Fragment: every run, every result function, both readings of the scope of a
trap. -/
theorem opSteps_chain {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : Chain L T D cfg.st (opSteps cfg.st tr) := by
  induction h with
  | nil => exact .nil
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | op c r o w => exact .cons (x := ⟨c, r, o, cfg.st, cfg₁.st⟩) hs.2.op_state ih
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      show Chain L T D cfg.st (opSteps cfg₁.st tr)
      rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      show Chain L T D cfg.st (opSteps cfg₁.st tr)
      rw [← e]; exact ih

/-- The state a chain reaches. -/
def chainEnd (st : EState) : List (OpStep ks K) → EState
  | [] => st
  | x :: xs => chainEnd x.post xs

/-- A chain splits at each of its steps: the step starts in the state its prefix reaches. -/
theorem Chain.split {st : EState} {xs ys : List (OpStep ks K)} {x : OpStep ks K}
    (h : Chain L T D st (xs ++ x :: ys)) :
    x.pre = chainEnd st xs ∧ Chain L T D st xs ∧
      EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post ∧ Chain L T D x.post ys := by
  induction xs generalizing st with
  | nil =>
    cases h with
    | cons hs ht => exact ⟨rfl, .nil, hs, ht⟩
  | cons y xs ih =>
    cases h with
    | cons hs ht =>
      obtain ⟨e, hc, hx, hy⟩ := ih ht
      exact ⟨e, .cons hs hc, hx, hy⟩

/-! ## Observed values and units (C31, C37, C39; B1.4.7) -/

/-- The value that the step of a request observes for the `Atomic` leaf `l` (C36, C37, C39;
B1.4.7): the component of an ordinary read for an `Atomic` leaf of its region; the value of a
`readShared`, of an RMW, of a compare-and-exchange for their leaf. -/
def EReq.obsAt : (r : EReq) → EObs ks K r → Nat → Option Nat
  | .kernel (.read _ ls) _, o, l =>
    if h : l ∈ ls ∧ AtomicLeaf ks l then some (o l h.1 h.2).1 else none
  | .readShared _ l' _, v, l => if l = l' then some v.1 else none
  | .rmw _ l' _ _, v, l => if l = l' then some v.1 else none
  | .cas _ l' _ _ _ _, p, l => if l = l' then some p.1.1 else none
  | _, _, _ => none

/-- The `Atomic` leaves of nonzero size among those of a region (C35, C38): those that have an
atomic unit. -/
def unitLeaves (ks : KShared) (ls : List Nat) : List Nat :=
  ls.filter fun l => decide (AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l)

/-- The `Atomic` leaves of nonzero size that a request reads or writes (C36–C39). -/
def EReq.units (ks : KShared) : EReq → List Nat
  | .kernel (.read _ ls) _ => unitLeaves ks ls
  | .kernel (.write _ ls) _ => unitLeaves ks ls
  | .kernel (.writeShared _ ls) _ => unitLeaves ks ls
  | .readShared _ l _ => unitLeaves ks [l]
  | .store _ region _ _ => unitLeaves ks region
  | .rmw _ l _ _ => unitLeaves ks [l]
  | .cas _ l _ _ _ _ => unitLeaves ks [l]
  | _ => []

/-- Named premise (C26, C27; B1.4.7): the request reads or writes at most one `Atomic` leaf of
nonzero size. The correspondence of the reference gives at most one event to a step. -/
def OneUnit (ks : KShared) (r : EReq) : Prop := (r.units ks).length ≤ 1

/-- **The correspondence of values** (C31, C34.1, C37, C39; B1.4.7), a predicate distinct from the
conditions of the reference: for a step that reads or writes exactly one `Atomic` leaf of nonzero
size and has an event, the value read by the read component of the event is the observation of
the step for that leaf, and the value written by its write component is the content the step
writes in it. No validity of a value is assumed. It constrains no step that has several such
leaves. -/
def ValueCorr {E U S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U Nat S) (ρ : StepEvents E) : Prop :=
  ∀ i x e l, steps[i]? = some x → ρ.ev i = some e → x.req.units ks = [l] →
    (∀ v, G.valR e = some v → x.req.obsAt x.obs l = some v) ∧
    (∀ v, G.valW e = some v → x.req.written x.obs l = some v)

/-! ## The step that fixes a content, the step that reads it (B1.4.1.4, B1.4.7) -/

/-- The step fixes the content of leaf `l` in the logical store (B1.4.5, B1.4.7): it writes `l`,
which is not `Atomic`, or `l` enters the domain by it, by a transfer or by a residual content. -/
def OpStep.Fixes (ks : KShared) (x : OpStep ks K) (l : Nat) : Prop :=
  (x.req.written x.obs l ≠ none ∧ ¬ AtomicLeaf ks l) ∨
    (VDom ks x.post.1.1 l ∧ ¬ VDom ks x.pre.1.1 l)

instance (x : OpStep ks K) (l : Nat) : Decidable (x.Fixes ks l) := by
  unfold OpStep.Fixes; infer_instance

/-- The step reads the content of leaf `l` of the domain in the logical store (B1.4.5, B1.4.7):
it returns it, as an ordinary read whose region holds `l`, or it moves it, as the source of a
`transfer` or of a `spawn` by value. -/
def OpStep.ReadsV (ks : KShared) (x : OpStep ks K) (l : Nat) : Prop :=
  VDom ks x.pre.1.1 l ∧
    ((∃ a ls w, x.req = .kernel (.read a ls) w ∧ l ∈ ls) ∨
      ∃ l', xferSource x.req x.pre.1 x.post.1 l' = some l)

/-- The order of steps (B1.4.7; C33): steps `i` and `j` have an event, and `hb` relates the event
of `i` to that of `j`. -/
def StepPrec {E U V S : Type} (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (i j : Nat) :
    Prop :=
  ∃ a b, ρ.ev i = some a ∧ ρ.ev j = some b ∧ G.HB a b

/-- Step `k` is the last step before `j` that fixes the content of `l` (B1.4.7). -/
def LastFix (ks : KShared) (steps : List (OpStep ks K)) (l k j : Nat) : Prop :=
  k < j ∧ (∃ y, steps[k]? = some y ∧ y.Fixes ks l) ∧
    ∀ m z, k < m → m < j → steps[m]? = some z → ¬ z.Fixes ks l

/-- Named premise at step `j` (B1.4.1.4, B1.4.7): for every content of the logical store that
step `j` reads, the step that fixes it before `j` precedes `j` in the order of steps. A content of
the initial state has no step of origin. -/
def OrdAt {E U V S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (j : Nat) : Prop :=
  ∀ x l k, steps[j]? = some x → x.ReadsV ks l → LastFix ks steps l k j → StepPrec G ρ k j

/-- Named premise (B1.4.1.4, B1.4.7): `OrdAt` at every step. It links the order of the trace to
`hb`, which the correspondence of the reference does not give. -/
def TraceOrdered {E U V S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) : Prop :=
  ∀ j, OrdAt ks steps G ρ j

/-- Named premise of coverage (C27–C29, C50; B1.4.7), an obligation that the reference exports
and does not prove: every step that reads or fixes a content, or that has an `Atomic` unit, has
an event; every event that designates a unit is an initial write or the event of a step. -/
structure StepCovered {E U S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U Nat S) (ρ : StepEvents E) (init : E → Bool) : Prop where
  step : ∀ i x, steps[i]? = some x →
    (x.req.units ks ≠ [] ∨ (∃ l, x.Fixes ks l) ∨ ∃ l, x.ReadsV ks l) → ∃ e, ρ.ev i = some e
  unit : ∀ e u, G.unitOf e = some u →
    init e = true ∨ ∃ i, i < steps.length ∧ ρ.ev i = some e

/-! ## Transport of values (C34.1, C34.2, C34.3, C39) -/

section Transport

variable {E U S : Type} {G : Events.Graph E Nat U Nat S}

/-- An event with a value read reads a unit (C31, C34.1). -/
theorem readOn_of_valR {e : E} {v : Nat} (h : G.valR e = some v) : ∃ u, G.ReadOn e u := by
  unfold Graph.valR at h
  cases ha : G.acc? e with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    rcases a with ⟨u, o, k⟩ | ⟨u, k⟩ | ⟨r, k⟩
    · cases k with
      | read vr =>
        exact ⟨u, by simp [Graph.unitOf, ha], .read, by simp [Graph.kind?, ha, UKind.kind], trivial⟩
      | write vw => cases h
      | rmw vr vw =>
        exact ⟨u, by simp [Graph.unitOf, ha], .rmw, by simp [Graph.kind?, ha, UKind.kind], trivial⟩
    · cases k with
      | read vr =>
        exact ⟨u, by simp [Graph.unitOf, ha], .read, by simp [Graph.kind?, ha, UKind.kind], trivial⟩
      | write vw => cases h
      | rmw vr vw =>
        exact ⟨u, by simp [Graph.unitOf, ha], .rmw, by simp [Graph.kind?, ha, UKind.kind], trivial⟩
    · cases h

/-- An event that designates a unit and has no value written has no write component (C31). -/
theorem not_writes_of_valW {e : E} {u : U} (hu : G.unitOf e = some u) (h : G.valW e = none) :
    ¬ G.Writes e := by
  unfold Graph.valW at h
  unfold Graph.unitOf at hu
  rintro ⟨k, hk, hw⟩
  unfold Graph.kind? at hk
  cases ha : G.acc? e with
  | none => rw [ha] at hu; cases hu
  | some a =>
    rw [ha] at h hu hk
    rcases a with ⟨u', o, k'⟩ | ⟨u', k'⟩ | ⟨r, k'⟩
    · cases k' with
      | read vr => cases hk; exact hw
      | write vw => cases h
      | rmw vr vw => cases h
    · cases k' with
      | read vr => cases hk; exact hw
      | write vw => cases h
      | rmw vr vw => cases h
    · cases hu

/-- **C34.1; B1.4.7**: transport by `rf`. Under conjunct 1 of `EventConsistent`, the
correspondence of values and the coverage of units, the value that a step observes on its unit is
the value written by the source `rf` of its event, which is an initial write or the event of a
step; that step, when it has exactly one unit, writes that value in it. Fragment: steps with
exactly one unit; every graph. -/
theorem rf_transport {steps : List (OpStep ks K)} {ρ : StepEvents E} {init : E → Bool}
    (hc : G.EventConsistent) (hvc : ValueCorr ks steps G ρ)
    (hcov : StepCovered ks steps G ρ init) {j : Nat} {x : OpStep ks K} {d : E} {l v : Nat}
    (hj : steps[j]? = some x) (hd : ρ.ev j = some d) (hu : x.req.units ks = [l])
    (hv : G.valR d = some v) :
    x.req.obsAt x.obs l = some v ∧
    ∃ w, G.rf w d ∧ G.valW w = some v ∧
      (init w = true ∨ ∃ i y, steps[i]? = some y ∧ ρ.ev i = some w ∧
        ∀ l', y.req.units ks = [l'] → y.req.written y.obs l' = some v) := by
  refine ⟨(hvc j x d l hj hd hu).1 v hv, ?_⟩
  obtain ⟨u, hr⟩ := readOn_of_valR hv
  obtain ⟨⟨w, hw⟩, -⟩ := hc.1.2.1 d u hr
  obtain ⟨v', hw', hr'⟩ := hc.1.2.2 w d hw
  rw [hv] at hr'
  cases hr'
  obtain ⟨u', hm, -⟩ := hc.1.1 w d hw
  refine ⟨w, hw, hw', ?_⟩
  rcases hcov.unit w u' hm.1 with hi | ⟨i, hi, he⟩
  · exact .inl hi
  · obtain ⟨y, hy⟩ : ∃ y, steps[i]? = some y := ⟨steps[i], List.getElem?_eq_getElem hi⟩
    exact .inr ⟨i, y, hy, he, fun l' hl' => (hvc i y w l' hy he hl').2 v hw'⟩

/-- **C34.3, C39; B1.4.7**: one event carries the observation of an RMW and the content it
writes: under the correspondence of values, the value read by the event of an RMW step is its
observation, and the value written is the image of the observation by the modification function.
Fragment: an RMW on an `Atomic` leaf of nonzero size. -/
theorem rmw_values {steps : List (OpStep ks K)} {ρ : StepEvents E}
    (hvc : ValueCorr ks steps G ρ) {i c a l : Nat} {ord : MemOrder} {f : Nat → Nat}
    {o : EObs ks K (.rmw a l ord f)} {pre post : EState} {e : E}
    (hi : steps[i]? = some ⟨c, .rmw a l ord f, o, pre, post⟩) (he : ρ.ev i = some e)
    (hu : AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l) :
    (∀ v, G.valR e = some v → v = o.1) ∧ ∀ v, G.valW e = some v → v = f o.1 := by
  have hl : (EReq.rmw a l ord f).units ks = [l] := by
    simp [EReq.units, unitLeaves, hu.1, hu.2]
  obtain ⟨h1, h2⟩ := hvc i _ e l hi he hl
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have := h1 v hv
    simp only [EReq.obsAt, ↓reduceIte, Option.some.injEq] at this
    exact this.symm
  · have := h2 v hv
    simp only [EReq.written, ↓reduceIte, Option.some.injEq] at this
    exact this.symm

/-- **C34.2, C39; B1.4.7**: the two branches of a compare-and-exchange. Under the correspondence
of values, the event of a failure branch that designates a unit has no write component, hence,
under conjunct 2 of `EventConsistent`, is related by `mo` to no event; the value written by the
event of a success branch is the replacement. In both, the value read is the observation.
Fragment: a compare-and-exchange on an `Atomic` leaf of nonzero size. -/
theorem cas_values {steps : List (OpStep ks K)} {ρ : StepEvents E}
    (hvc : ValueCorr ks steps G ρ) {i c a l : Nat} {su fa : MemOrder} {ex rep : Nat}
    {o : EObs ks K (.cas a l su fa ex rep)} {pre post : EState} {e : E}
    (hi : steps[i]? = some ⟨c, .cas a l su fa ex rep, o, pre, post⟩) (he : ρ.ev i = some e)
    (hu : AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l) :
    (∀ v, G.valR e = some v → v = o.1.1) ∧
    (o.1.2 = true → ∀ v, G.valW e = some v → v = rep) ∧
    (o.1.2 = false → G.valW e = none ∧
      ∀ u, G.unitOf e = some u → ¬ G.Writes e ∧ (G.MoTotal → ∀ x, ¬ G.mo e x ∧ ¬ G.mo x e)) := by
  have hl : (EReq.cas a l su fa ex rep).units ks = [l] := by
    simp [EReq.units, unitLeaves, hu.1, hu.2]
  obtain ⟨h1, h2⟩ := hvc i _ e l hi he hl
  have hnone : o.1.2 = false → G.valW e = none := by
    intro hb
    cases hw : G.valW e with
    | none => rfl
    | some v =>
      have := h2 v hw
      simp [EReq.written, hb] at this
  refine ⟨fun v hv => ?_, fun hb v hv => ?_, fun hb => ⟨hnone hb, fun u hun => ?_⟩⟩
  · have := h1 v hv
    simp only [EReq.obsAt, ↓reduceIte, Option.some.injEq] at this
    exact this.symm
  · have := h2 v hv
    simp only [EReq.written, hb, and_self, ↓reduceIte, Option.some.injEq] at this
    exact this.symm
  · have hnw := not_writes_of_valW hun (hnone hb)
    exact ⟨hnw, fun hmo x => ⟨fun hm => by
      obtain ⟨_, ha, -⟩ := hmo.1 e x hm
      exact hnw ha.2, fun hm => by
      obtain ⟨_, -, hb'⟩ := hmo.1 x e hm
      exact hnw hb'.2⟩⟩

end Transport

/-! ## The ordinary source (B1.4.7) -/

/-- An element of a list splits it at its index. -/
theorem getElem?_split {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    ∃ a b, l = a ++ x :: b ∧ a.length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨l.take i, l.drop (i + 1), ?_, List.length_take_of_le (Nat.le_of_lt hi)⟩
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- The element of index `a.length + n + 1` of `a ++ y :: r` is the element of index `n` of
`r`. -/
theorem getElem?_append_cons {α : Type} (a : List α) (y : α) (r : List α) (n : Nat) :
    (a ++ y :: r)[a.length + n + 1]? = r[n]? := by
  induction a with
  | nil => simp
  | cons b a ih =>
    have e : (b :: a).length + n + 1 = (a.length + n + 1) + 1 := by
      simp only [List.length_cons]
      rw [Nat.add_right_comm a.length 1 n]
    rw [e]
    exact ih

/-- Two elements of a list split it in three. -/
theorem getElem?_split_two {α : Type} {l : List α} {k j : Nat} {y x : α} (hk : l[k]? = some y)
    (hj : l[j]? = some x) (hkj : k < j) :
    ∃ a mid b, l = a ++ y :: (mid ++ x :: b) ∧ a.length = k ∧
      ∀ z ∈ mid, ∃ m, k < m ∧ m < j ∧ l[m]? = some z := by
  obtain ⟨a, r, rfl, rfl⟩ := getElem?_split hk
  obtain ⟨n, rfl⟩ : ∃ n, j = a.length + n + 1 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hkj
    exact ⟨n, hn⟩
  rw [getElem?_append_cons] at hj
  obtain ⟨mid, b, rfl, rfl⟩ := getElem?_split hj
  refine ⟨a, mid, b, rfl, rfl, fun z hz => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
  refine ⟨a.length + i + 1, Nat.lt_succ_of_le (Nat.le_add_right _ _),
    Nat.succ_lt_succ (Nat.add_lt_add_left hi _), ?_⟩
  rw [getElem?_append_cons, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

/-- A step that does not fix the content of a leaf that is in the domain after it found the leaf
in the domain and keeps its content (B1.4.5). -/
theorem step_not_fixes {resid : Nat → Nat → Nat} {x : OpStep ks K}
    (h : EvalStep ks L K T (storeD ks resid) x.req x.ctx x.obs x.pre x.post) {l : Nat}
    (hn : ¬ x.Fixes ks l) (hd' : VDom ks x.post.1.1 l) :
    VDom ks x.pre.1.1 l ∧ x.post.2 l = x.pre.2 l := by
  have hd : VDom ks x.pre.1.1 l := Decidable.byContradiction fun hc => hn (.inr ⟨hd', hc⟩)
  refine ⟨hd, store_kept h hd hd' ?_⟩
  cases hw : x.req.written x.obs l with
  | none => rfl
  | some w => exact absurd (.inl ⟨(by rw [hw]; exact fun e => (by cases e)), hd.2.2.2.1⟩) hn

/-- Along a chain none of whose steps fixes the content of a leaf that is in the domain at its
end, the leaf is in the domain at its start and its content is unchanged (B1.4.5). -/
theorem chain_kept {resid : Nat → Nat → Nat} {st : EState} {xs : List (OpStep ks K)}
    (h : Chain L T (storeD ks resid) st xs) {l : Nat} (hn : ∀ z ∈ xs, ¬ z.Fixes ks l)
    (hd : VDom ks (chainEnd st xs).1.1 l) :
    VDom ks st.1.1 l ∧ (chainEnd st xs).2 l = st.2 l := by
  induction h with
  | nil => exact ⟨hd, rfl⟩
  | @cons x xs hs _ ih =>
    obtain ⟨h1, h2⟩ := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz)) hd
    obtain ⟨h3, h4⟩ := step_not_fixes hs (hn x List.mem_cons_self) h1
    exact ⟨h3, h2.trans h4⟩

/-- The step of index `i` of a chain is a step of the instance. -/
theorem Chain.step_at {st : EState} {xs : List (OpStep ks K)} (h : Chain L T D st xs) {i : Nat}
    {x : OpStep ks K} (hx : xs[i]? = some x) :
    EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post := by
  obtain ⟨a, b, rfl, -⟩ := getElem?_split hx
  exact h.split.2.2.1

/-- **B1.4.7**: the content of a leaf of the domain before step `j` is the content it had after
the last step before `j` that fixes it, and the leaf is in the domain after that step. Fragment: every chain of the enriched instance with the
deferred effect of the fragment, every type contracts. -/
theorem read_source {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps) {j k l : Nat} {x y : OpStep ks K}
    (hj : steps[j]? = some x) (hd : VDom ks x.pre.1.1 l) (hlast : LastFix ks steps l k j)
    (hk : steps[k]? = some y) : VDom ks y.post.1.1 l ∧ x.pre.2 l = y.post.2 l := by
  obtain ⟨a, mid, b, rfl, rfl, hmid⟩ := getElem?_split_two hk hj hlast.1
  obtain ⟨-, -, -, hrest⟩ := hch.split
  obtain ⟨e, hc, -, -⟩ := hrest.split
  rw [e] at hd ⊢
  exact chain_kept hc (fun z hz => by
    obtain ⟨m, h1, h2, h3⟩ := hmid z hz
    exact hlast.2.2 m z h1 h2 h3) hd

/-- **B1.4.7**: the content of a leaf of the domain before step `j`, when no step before `j`
fixes it, is its content in the initial state of the chain. -/
theorem read_initial {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps) {j l : Nat} {x : OpStep ks K}
    (hj : steps[j]? = some x) (hd : VDom ks x.pre.1.1 l)
    (hno : ∀ m z, m < j → steps[m]? = some z → ¬ z.Fixes ks l) :
    VDom ks st₀.1.1 l ∧ x.pre.2 l = st₀.2 l := by
  obtain ⟨a, b, rfl, rfl⟩ := getElem?_split hj
  obtain ⟨e, hc, -, -⟩ := hch.split
  rw [e] at hd ⊢
  exact chain_kept hc (fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    exact hno i _ hi (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi])) hd

/-- Before step `j`, either a last step fixes the content of leaf `l`, or none does. -/
theorem lastFix_cases (steps : List (OpStep ks K)) (l : Nat) :
    ∀ j, (∃ k, LastFix ks steps l k j) ∨
      ∀ m z, m < j → steps[m]? = some z → ¬ z.Fixes ks l
  | 0 => .inr fun _ _ h => absurd h (Nat.not_lt_zero _)
  | j + 1 => by
    have step : (∃ y, steps[j]? = some y ∧ y.Fixes ks l) ∨
        ∀ z, steps[j]? = some z → ¬ z.Fixes ks l := by
      cases hs : steps[j]? with
      | none => exact .inr fun z hz => by cases hz
      | some y =>
        by_cases hf : y.Fixes ks l
        · exact .inl ⟨y, rfl, hf⟩
        · exact .inr fun z hz => by cases hz; exact hf
    rcases step with ⟨y, hy, hf⟩ | hno
    · exact .inl ⟨j, Nat.lt_succ_self j, ⟨y, hy, hf⟩,
        fun m z h1 h2 => absurd (Nat.le_of_lt_succ h2) (Nat.not_le_of_gt h1)⟩
    · rcases lastFix_cases steps l j with ⟨k, hk, hy, hbetween⟩ | hnone
      · refine .inl ⟨k, Nat.lt_succ_of_lt hk, hy, fun m z h1 h2 hz => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h | rfl
        · exact hbetween m z h1 h hz
        · exact hno z hz
      · refine .inr fun m z h hz => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
        · exact hnone m z h hz
        · exact hno z hz

/-- **B1.4.7**: the ordinary source. Under the premise `OrdAt` at step `j`, the content of the
logical store that step `j` reads for leaf `l` is the content fixed by the last step before `j`
that fixes it, which precedes `j` in the order of steps; or no step before `j` fixes it, and it
is the content of the initial state. Fragment: every chain of the enriched instance with the
deferred effect of the fragment, every graph. -/
theorem ordinary_source {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps) {j l : Nat} {x : OpStep ks K}
    (hord : OrdAt ks steps G ρ j) (hj : steps[j]? = some x) (hr : x.ReadsV ks l) :
    (∃ k y, LastFix ks steps l k j ∧ steps[k]? = some y ∧ VDom ks y.post.1.1 l ∧
      x.pre.2 l = y.post.2 l ∧ StepPrec G ρ k j) ∨
    ((∀ m z, m < j → steps[m]? = some z → ¬ z.Fixes ks l) ∧ x.pre.2 l = st₀.2 l) := by
  rcases lastFix_cases steps l j with ⟨k, hk⟩ | hno
  · obtain ⟨y, hy, -⟩ := hk.2.1
    obtain ⟨h1, h2⟩ := read_source hch hj hr.1 hk hy
    exact .inl ⟨k, y, hk, hy, h1, h2, hord x l k hj hr hk⟩
  · exact .inr ⟨hno, (read_initial hch hj hr.1 hno).2⟩

/-- **B1.4.7**: maximality of the ordinary source. When the order of steps refines the order of
the trace between the steps that fix the content of `l` and towards step `j`, no step that fixes
it lies between the last such step before `j` and `j` in the order of steps. The premise does not
follow from the correspondence of the reference. -/
theorem source_maximal {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {steps : List (OpStep ks K)} {l k j : Nat} (hlast : LastFix ks steps l k j)
    (href : ∀ m z, steps[m]? = some z → z.Fixes ks l →
      (StepPrec G ρ k m → k < m) ∧ (StepPrec G ρ m j → m < j))
    {m : Nat} {z : OpStep ks K} (hm : steps[m]? = some z) (hz : z.Fixes ks l)
    (h1 : StepPrec G ρ k m) : ¬ StepPrec G ρ m j :=
  fun h2 => hlast.2.2 m z ((href m z hm hz).1 h1) ((href m z hm hz).2 h2) hm hz

/-- **B1.4.7**: uniqueness of the ordinary source. When, moreover, the last step `k` that fixes
the content of `l` before `j` precedes `j` and every other step that fixes it is ordered with
`k`, `k` is the only step that fixes it, precedes `j` and is maximal for that. Without an order
between two such steps, two maximal ones may exist. -/
theorem source_unique {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {steps : List (OpStep ks K)} {l k j : Nat} (hlast : LastFix ks steps l k j)
    (hkj : StepPrec G ρ k j)
    (href : ∀ m z, steps[m]? = some z → z.Fixes ks l →
      (StepPrec G ρ k m → k < m) ∧ (StepPrec G ρ m j → m < j))
    (hcmp : ∀ m z, steps[m]? = some z → z.Fixes ks l → m ≠ k →
      StepPrec G ρ m k ∨ StepPrec G ρ k m)
    {m : Nat} {z : OpStep ks K} (hm : steps[m]? = some z) (hz : z.Fixes ks l)
    (hmj : StepPrec G ρ m j)
    (hmax : ∀ m' z', steps[m']? = some z' → z'.Fixes ks l → StepPrec G ρ m m' →
      ¬ StepPrec G ρ m' j) : m = k := by
  refine Decidable.byContradiction fun hne => ?_
  obtain ⟨y, hy, hyf⟩ := hlast.2.1
  rcases hcmp m z hm hz hne with h | h
  · exact hmax k y hy hyf h hkj
  · exact hlast.2.2 m z ((href m z hm hz).1 h) ((href m z hm hz).2 hmj) hm hz

end Ern.ControlFlow
