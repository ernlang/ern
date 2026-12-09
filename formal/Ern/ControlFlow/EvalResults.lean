import Ern.ControlFlow.EvalAtomic

/-!
# Evaluation model: the results of the enriched instance

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.3 and
B1.4.1.4. The design text is not normative; the frozen specifications prevail.

* `resultId` (B1.4.1.3): the identities that the effect of a request creates, a function of the
  request and of the source state.
* `readVals`, `resultOf`, `evalResult` (B1.4.1.3, B1.4.1.4): the result of a successful step: the
  identities of `resultId`; for an ordinary read, one component for each leaf of the region, from
  the observation of the step for an `Atomic` unit, from the logical store otherwise; the observed
  value of a `readShared`; the observed and the written value of an RMW; the observed value and
  the branch of a compare-and-exchange.
* `estep_det_ref`, `estep_state_result` (B1.4.1.3): at most one successor; the state a step
  reaches does not depend on the result function.
* `derive_result` … `issue_result` (B1.4.1.3): for each operation that creates an identity, the
  identities of `resultId` are those of the effect.
* `Untouched`, `erun_store_untouched`, `write_store`, `write_then_read` (B1.4.1.4): the content an
  ordinary read returns for a leaf that is not `Atomic`.
* `shared_result`, `readVals_get` (B1.4.1.3, B1.4.1.4): the results that bind an observation.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- **B1.4.1.3**: the state a step with results reaches does not depend on the result function:
binding a result changes the control state of the context only, when the successful step of the
interface is functional. Fragment: every interface with a functional step. -/
theorem estep_state_result {I : OpInterface} {P : RealParams I} {R R' : ResultFn I}
    (hf : I.StepFunctional) {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I}
    (h₁ : EStep P R cfg l cfg₁) (h₂ : EStep P R' cfg l cfg₂) : cfg₁.st = cfg₂.st := by
  obtain ⟨k₁, hk₁, e₁⟩ := h₁.toKStep
  obtain ⟨k₂, hk₂, e₂⟩ := h₂.toKStep
  rw [← e₁, ← e₂, (kstep_det hf hk₁ hk₂ rfl rfl).2]

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The result functions (B1.4.1.3) -/

/-- The identities of the places and of the root authorities that a shape creates from the state
`s` (Spec 1 §71, §72): the places `|P| + i`, then the root authorities `|A| + j`. -/
def shapeIds (s : RefState) (ls : LocalShape) : List Nat :=
  (List.range ls.length).map (s.1.P.length + ·) ++
    (List.range (rootIdx ls.toShape).length).map (s.1.A.length + ·)

/-- The identities that the effect of a request creates from the state `s` (B1.4.1.3): the
authority of a `derive` (Spec 1 §60), of a `deriveSync` (C15), of an `acquire` (C16) and of an
`issue` (Spec 1 §77); the authorities of a `split` (Spec 1 §61); the places and the root
authorities of an `alloc` (Spec 1 §71) and of an `enterFrame` (Spec 1 §72); the context of a
`spawn` (C4, C5); the entry of a `newMutex` (C13) and of a `newArena` (Spec 1 §76). The machine
gives a new identity the next index of its component: the identities are a function of the request
and of the source state, without a choice. -/
def resultId : EReq → RefState → List Nat
  | .kernel (.derive _ _ _) _, s => [s.1.A.length]
  | .kernel (.split _ rs) _, s => (List.range rs.length).map (s.1.A.length + ·)
  | .kernel (.alloc _ _ ls) _, s => shapeIds s ls
  | .kernel (.enter _ ls) _, s => shapeIds s ls
  | .spawn _ _, s => [s.1.C.length]
  | .spawnVal _ _ _, s => [s.1.C.length]
  | .deriveSync _, s => [s.1.A.length]
  | .newMutex _, s => [s.2.1.length]
  | .acquire _, s => [s.1.A.length]
  | .newArena _ _, s => [s.2.2.length]
  | .issue _ _ _, s => [s.1.A.length]
  | _, _ => []

/-- The components of the result of an ordinary read of the region `ls` (B1.4.1.4; Spec 1 §66;
C36, C42), in the order of the region: for an `Atomic` unit, the value the step observes for it;
for another leaf, the content of the logical store, absent when the store has none. -/
def readVals (ks : KShared) (K : TyContract) (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    List (Option Nat) :=
  ls.attach.map fun x => if h : AtomicLeaf ks x.1 then some (o x.1 x.2 h).1 else V x.1

/-- The result of a successful step of a request (B1.4.1.3), from its observation, the source
state and the logical store: the values of an ordinary read (`readVals`); the value a
`readShared` observes (C37); the value an RMW observes and the value it writes (C39); the value a
compare-and-exchange observes and its branch (C39); the identities the effect creates
(`resultId`); nothing otherwise. -/
def resultOf (ks : KShared) (K : TyContract) : (r : EReq) → EObs ks K r → RefState → VStore → Res
  | .kernel (.read _ ls) _, o, _, V => .vals (readVals ks K V ls o)
  | .readShared _ _ _, v, _, _ => .vals [some v.1]
  | .rmw _ _ _ f, v, _, _ => .vals [some v.1, some (f v.1)]
  | .cas _ _ _ _ _ _, p, _, _ => .valStatus p.1.1 p.1.2
  | r, _, s, _ =>
    match resultId r s with
    | [] => .none
    | ns => .ids ns

/-- **The result function of the enriched instance** (B1.4.1.3): `resultOf` on the request, the
observation of the step, the inherited state and the logical store before the step. It reads
neither the successor nor the context: the identities of an effect are determined by the source
state. -/
def evalResult (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : ResultFn (evalInterface ks L K T D) :=
  fun r _ o st _ => resultOf ks K r o st.1 st.2

/-- **B1.4.1.3**: on the enriched instance, at a fixed configuration, context and observation, a
context has at most one successor, with one label: the transition of the reference machine is
functional (`lstep_det`), the update of the logical store and the result are functions. No fresh
identity is a choice. Fragment: the enriched instance, every result function. -/
theorem estep_det_ref {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {cfg cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
    {l₁ l₂ : StepLabel (evalInterface ks L K T D)} (h₁ : EStep P R cfg l₁ cfg₁)
    (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx) (ho : l₁.reqObs = l₂.reqObs) :
    l₁ = l₂ ∧ cfg₁ = cfg₂ :=
  estep_det (evalInterface_stepFunctional ks L K T D) h₁ h₂ hc ho

/-! ## The identities of an effect (B1.4.1.3) -/

/-- The elements appended to a list have fresh indices: index `|l| + j` is not an index of `l` and
holds element `j` of the appended elements. -/
theorem fresh_append {α : Type} {l pre news : List α} (hp : pre.length = l.length) (j : Nat)
    (hj : j < news.length) :
    l[l.length + j]? = none ∧ (pre ++ news)[l.length + j]? = some news[j] := by
  refine ⟨List.getElem?_eq_none (by omega), ?_⟩
  rw [← hp, List.getElem?_append_right (by omega)]
  simp [hj]

/-- **Spec 1 §60; B1.4.1.3**: the identity of a successful `derive` is that of the authority its
effect creates: absent before, and after it the authority of the requested mode, origin and
region, held by the current frame of the executing context, active. -/
theorem derive_result {c src : Nat} {region : List Nat} {m : Mode} {w : Unit}
    {st st' : RefState} (h : LStep ks L (.kernel c (.derive src region m)) st st') :
    resultId (.kernel (.derive src region m) w) st = [st.1.A.length] ∧
    st.1.A[st.1.A.length]? = none ∧
    st'.1.A[st.1.A.length]? = some ⟨m, some src, region, .frame (st.1.view c).top, true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | kernel hk =>
    obtain ⟨o₃, hR, ho⟩ := hk
    have hR' : Guarded _ _ o₃ := hR
    cases hR' with
    | reject => cases ho
    | ok hp =>
      cases ho
      have := fresh_append (l := s.A) (pre := s.A)
        (news := [⟨m, some src, region, .frame (s.view c).top, true⟩]) rfl 0 (by simp)
      exact ⟨rfl, this.1, this.2⟩

/-- **Spec 1 §61; B1.4.1.3**: the identities of a successful `split` are those of the authorities
its effect creates, one for each region, in order: absent before, and after it the `Modify`
authority of origin the source on its region, held by the current frame, active. -/
theorem split_result {c src : Nat} {rs : List (List Nat)} {w : Unit} {st st' : RefState}
    (h : LStep ks L (.kernel c (.split src rs)) st st') :
    resultId (.kernel (.split src rs) w) st = (List.range rs.length).map (st.1.A.length + ·) ∧
    ∀ j (hj : j < rs.length), st.1.A[st.1.A.length + j]? = none ∧
      st'.1.A[st.1.A.length + j]? =
        some ⟨.modify, some src, rs[j], .frame (st.1.view c).top, true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | kernel hk =>
    obtain ⟨o₃, hR, ho⟩ := hk
    have hR' : Guarded _ _ o₃ := hR
    cases hR' with
    | reject => cases ho
    | ok hp =>
      cases ho
      refine ⟨rfl, fun j hj => ?_⟩
      have := fresh_append (l := s.A) (pre := s.A)
        (news := rs.map fun r => ⟨.modify, some src, r, .frame (s.view c).top, true⟩) rfl j
        (by simpa using hj)
      refine ⟨this.1, this.2.trans ?_⟩
      simp

/-- **Spec 1 §71; B1.4.1.3**: the identities of a successful `alloc` are those of the places and
of the root authorities its effect creates: the places `|P| + i` are absent before and are after
it the elements of the shape, owned by their owning element or by the owner; the authorities
`|A| + j` are absent before and are after it the root `Modify` authorities, without origin,
active. -/
theorem alloc_result {c pr ow : Nat} {ls : LocalShape} {w : Unit} {st st' : RefState}
    (h : LStep ks L (.kernel c (.alloc pr ow ls)) st st') :
    resultId (.kernel (.alloc pr ow ls) w) st = shapeIds st ls ∧
    st'.1.P = shapeP st.1.P (.place ow) ls.toShape ∧
    (∀ i, i < ls.length → st.1.P[st.1.P.length + i]? = none ∧
      (st'.1.P[st.1.P.length + i]?).isSome = true) ∧
    ∀ j (hj : j < (rootIdx ls.toShape).length), st.1.A[st.1.A.length + j]? = none ∧
      st'.1.A[st.1.A.length + j]? = some ⟨.modify, none,
        footprint st'.1.P (st.1.P.length + (rootIdx ls.toShape)[j]),
        shapeOwner ls.toShape (.place ow) (rootIdx ls.toShape)[j], true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | kernel hk =>
    obtain ⟨o₃, hR, ho⟩ := hk
    have hR' : AllocStep ks.toK pr ow ls (s.view c) o₃ := hR
    cases hR' with
    | reject _ => cases ho
    | fail _ _ => cases ho
    | ok _ _ =>
      cases ho
      refine ⟨rfl, rfl, fun i hi => ?_, fun j hj => ?_⟩
      · have := fresh_append (l := s.P) (pre := s.P)
          (news := (List.range ls.toShape.length).map fun i =>
            (⟨(ls.toShape[i]?).bind (·.1), shapeOwner ls.toShape (.place ow) i,
              ((ls.toShape[i]?).map (·.2.2)).getD 0⟩ : Place)) rfl i
          (by simpa [LocalShape.toShape] using hi)
        exact ⟨this.1, by
          show ((shapeP s.P (.place ow) ls.toShape)[s.P.length + i]?).isSome = true
          unfold shapeP; rw [this.2]; rfl⟩
      · have := fresh_append (l := s.A) (pre := s.A)
          (news := (rootIdx ls.toShape).map fun i =>
            (⟨.modify, none, footprint (allocP (s.view c) ow ls) ((s.view c).P.length + i),
              shapeOwner ls.toShape (.place ow) i, true⟩ : Authority)) rfl j (by simpa using hj)
        refine ⟨this.1, this.2.trans ?_⟩
        simp
        rfl

/-- **Spec 1 §72; B1.4.1.3**: the identities of a successful `enterFrame` are those of the places
and of the root authorities its effect creates for the locals: the places `|P| + i` are absent
before and present after; the authorities `|A| + j` are absent before and are after it the root
`Modify` authorities, without origin, active. The new frame has the identity `nF` of the source
state. -/
theorem enter_result {c : Nat} {ps : List Nat} {ls : LocalShape} {w : Unit} {st st' : RefState}
    (h : LStep ks L (.kernel c (.enter ps ls)) st st') :
    resultId (.kernel (.enter ps ls) w) st = shapeIds st ls ∧
    st'.1.P = shapeP st.1.P (.frame st.1.nF) ls.toShape ∧ st'.1.nF = st.1.nF + 1 ∧
    (∀ i, i < ls.length → st.1.P[st.1.P.length + i]? = none ∧
      (st'.1.P[st.1.P.length + i]?).isSome = true) ∧
    ∀ j (hj : j < (rootIdx ls.toShape).length), st.1.A[st.1.A.length + j]? = none ∧
      st'.1.A[st.1.A.length + j]? = some ⟨.modify, none,
        footprint st'.1.P (st.1.P.length + (rootIdx ls.toShape)[j]),
        shapeOwner ls.toShape (.frame st.1.nF) (rootIdx ls.toShape)[j], true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | kernel hk =>
    have hk' : Guarded _ _ (.ok s') := hk
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hk'
    refine ⟨rfl, rfl, rfl, fun i hi => ?_, fun j hj => ?_⟩
    · have := fresh_append (l := s.P) (pre := s.P)
        (news := (List.range ls.toShape.length).map fun i =>
          (⟨(ls.toShape[i]?).bind (·.1), shapeOwner ls.toShape (.frame s.nF) i,
            ((ls.toShape[i]?).map (·.2.2)).getD 0⟩ : Place)) rfl i
        (by simpa [LocalShape.toShape] using hi)
      exact ⟨this.1, by
        show ((shapeP s.P (.frame s.nF) ls.toShape)[s.P.length + i]?).isSome = true
        unfold shapeP; rw [this.2]; rfl⟩
    · have := fresh_append (l := s.A)
        (pre := mapI (fun j y => if j ∈ ps then { y with holder := .frame s.nF } else y) 0 s.A)
        (news := (rootIdx ls.toShape).map fun i =>
          (⟨.modify, none, footprint (enterP (s.view c) ls) ((s.view c).P.length + i),
            shapeOwner ls.toShape (.frame (s.view c).nF) i, true⟩ : Authority))
        (length_mapI _ _ _) j (by simpa using hj)
      refine ⟨this.1, this.2.trans ?_⟩
      simp
      exact ⟨rfl, rfl⟩

/-- **C4; B1.4.1.3**: the identity of a successful `spawn` is that of the context its effect
creates: absent before, and after it the live context whose stack is the new frame `nF`, parented
to the current frame of the creating context. -/
theorem spawn_result {c : Nat} {ps : List Nat} {ls : LocalShape} {st st' : RefState}
    (h : LStep ks L (.spawn c ps ls) st st') :
    resultId (.spawn ps ls) st = [st.1.C.length] ∧ st.1.C[st.1.C.length]? = none ∧
    st'.1.C[st.1.C.length]? = some ⟨[st.1.nF], .live, (st.1.stk c).head?⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | spawn hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    have := fresh_append (l := s.C) (pre := s.C)
      (news := [⟨[s.nF], .live, (s.stk c).head?⟩]) rfl 0 (by simp)
    exact ⟨rfl, this.1, this.2⟩

/-- **C5; B1.4.1.3**: the identity of a successful by-value `spawn` is that of the context its
effect creates: absent before, and after it the live context whose stack is the new frame `nF`,
parented to the current frame of the creating context. -/
theorem spawnVal_result {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)}
    {st st' : RefState} (h : LStep ks L (.spawnVal c ps ls vs) st st') :
    resultId (.spawnVal ps ls vs) st = [st.1.C.length] ∧ st.1.C[st.1.C.length]? = none ∧
    st'.1.C[st.1.C.length]? = some ⟨[st.1.nF], .live, (st.1.stk c).head?⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | spawnVal hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    have hC : (spawnValEff s c ps ls vs).C = s.C ++ [⟨[s.nF], .live, (s.stk c).head?⟩] := by
      simp only [spawnValEff, yieldEff]
      rw [transfersEff_C]
      rfl
    have := fresh_append (l := s.C) (pre := s.C)
      (news := [⟨[s.nF], .live, (s.stk c).head?⟩]) rfl 0 (by simp)
    exact ⟨rfl, this.1, by rw [hC]; exact this.2⟩

/-- **C15; B1.4.1.3**: the identity of a successful `deriveSync` is that of the authority its
effect creates: absent before, and after it the `Modify` authority of origin `guarded` on the
footprint of `guarded`, held by the current frame of the executing context, active. -/
theorem deriveSync_result {c g : Nat} {st st' : RefState}
    (h : LStep ks L (.deriveSync c g) st st') :
    resultId (.deriveSync g) st = [st.1.A.length] ∧ st.1.A[st.1.A.length]? = none ∧
    st'.1.A[st.1.A.length]? =
      some ⟨.modify, some g, (st.1.view c).afp g, .frame (st.1.view c).top, true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨s', reg', ar'⟩ := st'
  cases h with
  | deriveSync hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    have := fresh_append (l := s.A) (pre := s.A)
      (news := [⟨.modify, some g, (s.view c).afp g, .frame (s.view c).top, true⟩]) rfl 0
      (by simp)
    exact ⟨rfl, this.1, this.2⟩

/-- **C16; B1.4.1.3**: the identity of a successful `acquire` is that of the grant its effect
creates: absent before; after it the `Modify` authority of origin the `guarded` of the entry, held
by the current frame of the executing context, active, and the identity the entry records. -/
theorem acquire_result {c i : Nat} {st st' : RefState} (h : LStep ks L (.acquire c i) st st') :
    resultId (.acquire i) st = [st.1.A.length] ∧ st.1.A[st.1.A.length]? = none ∧
    ∃ e, st.2.1[i]? = some e ∧
      st'.1.A[st.1.A.length]? = some ⟨.modify, some e.guarded, (st.1.view c).afp e.guarded,
        .frame (st.1.view c).top, true⟩ ∧
      st'.2.1[i]? = some { e with grant := some st.1.A.length } := by
  obtain ⟨s, reg, ar⟩ := st
  cases h with
  | acquire ha =>
    obtain ⟨e, he, -, -, rfl⟩ := ha
    have := fresh_append (l := s.A) (pre := s.A)
      (news := [⟨.modify, some e.guarded, (s.view c).afp e.guarded, .frame (s.view c).top,
        true⟩]) rfl 0 (by simp)
    refine ⟨rfl, this.1, e, he, this.2, ?_⟩
    show (reg.set i { e with grant := some s.A.length })[i]? = _
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1]

/-- **C13; B1.4.1.3**: the identity of a successful `newMutex` is that of the entry its effect
creates in the synchronization registry: absent before, and after it the entry of `guarded`
without a grant; `S_C` is unchanged. -/
theorem newMutex_result {c g : Nat} {st st' : RefState} (h : LStep ks L (.newMutex c g) st st') :
    resultId (.newMutex g) st = [st.2.1.length] ∧ st.2.1[st.2.1.length]? = none ∧
    st'.2.1[st.2.1.length]? = some ⟨g, none⟩ ∧ st'.1 = st.1 := by
  obtain ⟨s, reg, ar⟩ := st
  cases h with
  | newMutex hn =>
    obtain ⟨-, rfl⟩ := hn
    have := fresh_append (l := reg) (pre := reg) (news := [(⟨g, none⟩ : SyncEntry)]) rfl 0
      (by simp)
    exact ⟨rfl, this.1, this.2, rfl⟩

/-- **Spec 1 §76; B1.4.1.3**: the identity of a successful `newArena` is that of the entry its
effect creates in the arena registry: absent before, and after it the entry of the storage and of
the internal authority, the whole storage available, nothing issued. -/
theorem newArena_result {c storage internal : Nat} {st st' : RefState}
    (h : LStep ks L (.newArena c storage internal) st st') :
    resultId (.newArena storage internal) st = [st.2.2.length] ∧
    st.2.2[st.2.2.length]? = none ∧
    st'.2.2[st.2.2.length]? = some ⟨storage, internal, footprint st.1.P storage, []⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  cases h with
  | newArena hn =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hn
    have := fresh_append (l := ar) (pre := ar)
      (news := [(⟨storage, internal, footprint s.P storage, []⟩ : Arena.ArenaEntry)]) rfl 0
      (by simp)
    exact ⟨rfl, this.1, this.2⟩

/-- The authority a `store` stores is held by the target place after it (Spec 1 §65 effect). -/
theorem storeEff_get {t : S3} {a p : Nat} {y : Authority} (h : t.A[a]? = some y) :
    (storeEff t a p).A[a]? = some { y with holder := .place p } := by
  unfold storeEff
  rw [h]
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1

/-- **Spec 1 §77; B1.4.1.3**: the identity of a successful `issue` is that of the block its effect
creates: absent before, and after it the `Modify` authority of origin the internal authority of
the arena on the region, held by the destination place, active. -/
theorem issue_result {c i dst : Nat} {region : List Nat} {st st' : RefState}
    (h : LStep ks L (.issue c i region dst) st st') :
    resultId (.issue i region dst) st = [st.1.A.length] ∧ st.1.A[st.1.A.length]? = none ∧
    ∃ E, st.2.2[i]? = some E ∧
      st'.1.A[st.1.A.length]? = some ⟨.modify, some E.internal, region, .place dst, true⟩ := by
  obtain ⟨s, reg, ar⟩ := st
  cases h with
  | issue hi =>
    obtain ⟨E, s₁, hE, -, -, hsp, hsto, -⟩ := issueStepC_ok hi
    refine ⟨rfl, List.getElem?_eq_none (Nat.le_refl _), E, hE, ?_⟩
    obtain ⟨o₃, hR, ho⟩ := hsp
    have hR' : Guarded _ _ o₃ := hR
    cases hR' with
    | reject => cases ho
    | ok hp =>
      cases ho
      have hsto' : Guarded _ _ (.ok _) := hsto
      rw [(Guarded.ok_iff.1 hsto').2]
      have hy : ((s.set (splitEff (s.view c) E.internal [region])).view c).A[s.A.length]? =
          some ⟨.modify, some E.internal, region, .frame (s.view c).top, true⟩ :=
        (fresh_append (l := s.A) (pre := s.A)
          (news := [⟨.modify, some E.internal, region, .frame (s.view c).top, true⟩]) rfl 0
          (by simp)).2
      exact storeEff_get hy

/-! ## The content an ordinary read returns (B1.4.1.4) -/

/-- B1.4.1.4: component `i` of the result of an ordinary read: the value observed for the unit
when leaf `i` of the region is `Atomic`, the content of the logical store otherwise. -/
theorem readVals_get (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls.length) :
    (readVals ks K V ls o)[i]? =
      some (if h : AtomicLeaf ks ls[i] then some (o ls[i] (List.getElem_mem hi) h).1
        else V ls[i]) := by
  have key : ∀ (x : { x // x ∈ ls }) (l : Nat) (hl : l ∈ ls), x.1 = l →
      (if h : AtomicLeaf ks x.1 then some (o x.1 x.2 h).1 else V x.1) =
        if h : AtomicLeaf ks l then some (o l hl h).1 else V l := by
    rintro ⟨x, hx⟩ l hl rfl
    rfl
  have hi' : i < ls.attach.length := by simpa using hi
  unfold readVals
  rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some]
  exact congrArg some (key _ _ _ (by simp))

/-- **B1.4.1.3, B1.4.1.4**: the result of a successful ordinary read is the list `readVals` of its
region: each component for an `Atomic` unit is the value the same step observes for it; each
component for another leaf is the content of the logical store before the step. The components of
a mixed region come from these two sources, leaf by leaf. Fragment: every ordinary read. -/
theorem read_result (a c : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (o : EObs ks K (.kernel (.read a ls) w)) (st st' : EState) :
    evalResult ks L K T D (.kernel (.read a ls) w) c o st st' =
      .vals (readVals ks K st.2 ls o) :=
  rfl

/-- **B1.4.1.3**: the result of a `readShared`, of an RMW and of a compare-and-exchange is a
function of the observation of the same step: the observed value; the observed value and the
value written, the image of the observed value by the modification function; the observed value
and the branch. It reads neither the state nor the logical store: there is no second read.
Fragment: the three requests. -/
theorem shared_result (c : Nat) (st st' : EState) :
    (∀ a l ord (v : EObs ks K (.readShared a l ord)),
      evalResult ks L K T D (.readShared a l ord) c v st st' = .vals [some v.1]) ∧
    (∀ a l ord f (v : EObs ks K (.rmw a l ord f)),
      evalResult ks L K T D (.rmw a l ord f) c v st st' =
        .vals [some v.1, (EReq.rmw a l ord f).written v l]) ∧
    (∀ a l su fa e rep (p : EObs ks K (.cas a l su fa e rep)),
      evalResult ks L K T D (.cas a l su fa e rep) c p st st' = .valStatus p.1.1 p.1.2) :=
  ⟨fun _ _ _ _ => rfl, fun a l ord f v => by rw [(rmw_written a l ord f v).1]; rfl,
    fun _ _ _ _ _ _ _ => rfl⟩

/-- The step with the label `lbl` leaves the content of leaf `l` in the logical store as it is
(B1.4.1.4): a step that is not an operation step; an operation step of a request whose effect on
the store is stated, when it does not write the leaf; an operation step of a request whose effect
on the store is the parameter `D`, when the parameter keeps the content of the leaf. The last
condition is a hypothesis on the uninterpreted parameter. -/
def Untouched (D : DeferredV) (l : Nat) : StepLabel (evalInterface ks L K T D) → Prop
  | .op c r o _ => (r.Deferred = false → r.written o l = none) ∧
      (r.Deferred = true → ∀ s s' V, D r c s s' V l = V l)
  | _ => True

/-- B1.4.1.4: a step that leaves leaf `l` untouched keeps its content in the logical store. -/
theorem estep_store_untouched {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {cfg cfg' : Config (evalInterface ks L K T D)}
    {lbl : StepLabel (evalInterface ks L K T D)} (h : EStep P R cfg lbl cfg') {l : Nat}
    (hu : Untouched D l lbl) : cfg'.st.2 l = cfg.st.2 l := by
  cases lbl with
  | ctl c => rw [estep_ctl_state h id]
  | fail c r o => rw [estep_ctl_state h id]
  | op c r o w =>
    have e : cfg'.st.2 = updateV ks D r c o cfg.st.1 cfg'.st.1 cfg.st.2 := h.op_state.2.2
    rw [e]
    cases hd : r.Deferred with
    | true => simp only [updateV, hd, ↓reduceIte]; exact hu.2 hd _ _ _
    | false => simp [updateV, hd, hu.1 hd]

/-- **B1.4.1.4**: along a run with results every step of which leaves leaf `l` untouched, the
content of `l` in the logical store is unchanged. Fragment: the enriched instance, every result
function, both readings of the scope of a trap. -/
theorem erun_store_untouched {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') {l : Nat} (hu : ∀ x ∈ tr, Untouched D l x.1) :
    cfg'.st.2 l = cfg.st.2 l := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    exact (ih fun x hx => hu x (List.mem_cons_of_mem _ hx)).trans
      (estep_store_untouched hs.2 (hu _ List.mem_cons_self))

/-- **Spec 1 §67 effect; B1.4.1.4**: after a successful ordinary write, the logical store holds,
for each written leaf that is not `Atomic`, the value the request writes in it; the content of an
`Atomic` unit is not an entry of the store, and the other leaves are unchanged. -/
theorem write_store {a c : Nat} {ls : List Nat} {w : Nat → Nat}
    {o : EObs ks K (.kernel (.write a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.write a ls) w) c o st st') (l : Nat) :
    st'.2 l = if l ∈ ls ∧ ¬ AtomicLeaf ks l then some (w l) else st.2 l := by
  rw [h.2.2]
  by_cases hl : l ∈ ls
  · by_cases ha : AtomicLeaf ks l <;> simp [updateV, EReq.Deferred, EReq.written, hl, ha]
  · simp [updateV, EReq.Deferred, EReq.written, hl]

/-- **B1.4.1.4**: an ordinary read of a leaf that is not `Atomic` returns the content of the
logical store (`read_result`, `readVals_get`); after a successful ordinary write of `w` in the
leaf, and a run every step of which leaves the leaf untouched (no other write of it, and no
request with an uninterpreted effect on the store that changes it), the component of the leaf in
the result of an ordinary read is `w`. Fragment: the enriched instance, every result function,
both readings of the scope of a trap. -/
theorem write_then_read {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg₀ cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    {c a wv : Nat} {ls : List Nat} {w : Nat → Nat} {o : EObs ks K (.kernel (.write a ls) w)}
    (hw : EStep P R cfg₀ (.op c (.kernel (.write a ls) w) o wv) cfg₁)
    (hrun : ERun P R pol cfg₁ tr cfg₂) {l : Nat} (hl : l ∈ ls) (hna : ¬ AtomicLeaf ks l)
    (hu : ∀ x ∈ tr, Untouched D l x.1) (ls' : List Nat)
    (o' : (l : Nat) → l ∈ ls' → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls'.length) (hli : ls'[i] = l) :
    (readVals ks K cfg₂.st.2 ls' o')[i]? = some (some (w l)) := by
  have hv : cfg₂.st.2 l = some (w l) := by
    rw [erun_store_untouched hrun hu, write_store hw.op_state l]
    simp [hl, hna]
  rw [readVals_get _ _ _ i hi]
  simp only [hli, hna, ↓reduceDIte, hv]

end Ern.ControlFlow
