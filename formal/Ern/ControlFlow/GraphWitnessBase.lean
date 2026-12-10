import Ern.ControlFlow.EvalSoundness
import Ern.ControlFlow.StoreWitnesses
import Ern.ControlFlow.WitnessGraphs
import Ern.ConcurrencyModel.WitnessSafeCycle

/-!
# Evaluation model: material of the witnesses with an event graph

Material shared by the witnesses that pair a pre-execution of the enriched instance with a
hand-written event graph (B1.1.8, B1.4.1.4, B1.4.7; C26–C34): the executor on the statics of the
atomic witnesses, parametrized by the bounds of the contract of values, and Boolean checks, with
their soundness, of the correspondence of values and of the premises of coverage.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## The executor, parametrized by the contract of values -/

/-- The witness contract of the bounds `ty`. -/
abbrev gK (ty : Nat → Nat) : TyContract := natContract ty true

/-- The enriched instance on the statics of `kAtomic` with the contract of the bounds `ty`. -/
abbrev gI (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV) : OpInterface :=
  evalInterface kAtomic mutexLayout (gK ty) T D

variable (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV)

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def gop (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) :
    Prog (gI ty T D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `g l` for the unit `l`. -/
def gmv (c : Nat) (g : Nat → Nat := fun _ => 0) : Move (gI ty T D) :=
  ⟨c, natPick kAtomic ty true g false⟩

/-- The initial configuration of a program, with the logical store `V₀`. -/
def gInit (V₀ : VStore) (p : Prog (gI ty T D)) : Config (gI ty T D) :=
  evalInit kAtomic mutexLayout (gK ty) T D atomicStatics V₀ p

/-- The executor follows the schedule, with the completed results and no realization failure. -/
def gOk (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D))) (pol : TrapPolicy) :
    Bool :=
  (evalIExec kAtomic mutexLayout (gK ty) T D).eok (noRealFail (gI ty T D))
    (evalResultB kAtomic mutexLayout (gK ty) T D) pol (gInit ty T D V₀ p) ms

/-- The trace of that run. -/
def gTrace (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : List (StepLabel (gI ty T D) × Config (gI ty T D)) :=
  (evalIExec kAtomic mutexLayout (gK ty) T D).etrace (noRealFail (gI ty T D))
    (evalResultB kAtomic mutexLayout (gK ty) T D) pol (gInit ty T D V₀ p) ms

/-- The last configuration of that run. -/
def gFinal (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : Config (gI ty T D) :=
  (evalIExec kAtomic mutexLayout (gK ty) T D).efinal (noRealFail (gI ty T D))
    (evalResultB kAtomic mutexLayout (gK ty) T D) pol (gInit ty T D V₀ p) ms

/-- The operation steps of that run. -/
def gSteps (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : List (OpStep kAtomic (gK ty)) :=
  opSteps (gInit ty T D V₀ p).st (gTrace ty T D V₀ p ms pol)

/-- The named states of that run. -/
def gNamed (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : Nat → RefState :=
  eNamed (gInit ty T D V₀ p).st (gSteps ty T D V₀ p ms pol)

variable {ty T D}

/-- A schedule the executable check follows gives an enriched pre-execution with the completed
results (B1.1.8, B1.4.1.1). -/
theorem gPreExec {V₀ : VStore} {p : Prog (gI ty T D)} {ms : List (Move (gI ty T D))}
    {pol : TrapPolicy} (h : gOk ty T D V₀ p ms pol = true) :
    EPreExec (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D) pol
      atomicStatics V₀ p (gTrace ty T D V₀ p ms pol) (gFinal ty T D V₀ p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-! ## Boolean checks (B1.4.7; C27, C31) -/

section Checks

variable {ks : KShared} {K : TyContract} {n : Nat} {U S : Type}

/-- The check of the correspondence of values on a step and the values of its event. -/
def vcStep (ks : KShared) (x : OpStep ks K) (vr vw : Option Nat) : Bool :=
  match x.req.units ks with
  | [l] =>
    (match vr with
      | some v => decide (x.req.obsAt x.obs l = some v)
      | none => true) &&
    (match vw with
      | some v => decide (x.req.written x.obs l = some v)
      | none => true)
  | _ => true

/-- Soundness of `vcStep`. -/
theorem vcStep_sound {x : OpStep ks K} {vr vw : Option Nat} (h : vcStep ks x vr vw = true)
    {l : Nat} (hu : x.req.units ks = [l]) :
    (∀ v, vr = some v → x.req.obsAt x.obs l = some v) ∧
    (∀ v, vw = some v → x.req.written x.obs l = some v) := by
  unfold vcStep at h
  rw [hu] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · subst hv
    exact of_decide_eq_true h1
  · subst hv
    exact of_decide_eq_true h2

/-- The check of `ValueCorr` on the steps of a trace. -/
def valueCorrB (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph (Fin n) Nat U Nat S) (ρ : StepEvents (Fin n)) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]?, ρ.ev i with
    | some x, some e => vcStep ks x (G.valR e) (G.valW e)
    | _, _ => true

/-- Soundness of `valueCorrB`. -/
theorem valueCorr_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} (h : valueCorrB ks steps G ρ = true) : ValueCorr ks steps G ρ := by
  intro i x e l hx he hu
  have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [hx, he] at this
  exact vcStep_sound this hu

/-- The check of the premise of coverage: every step has an event, and every event that
designates a unit is an initial write or the event of a step. -/
def coveredB (steps : List (OpStep ks K)) (G : Events.Graph (Fin n) Nat U Nat S)
    (ρ : StepEvents (Fin n)) (init : Fin n → Bool) : Bool :=
  ((List.range steps.length).all fun i => (ρ.ev i).isSome) &&
  (List.finRange n).all fun e =>
    (G.unitOf e).isNone || init e ||
      (List.range steps.length).any fun i => decide (ρ.ev i = some e)

/-- Soundness of `coveredB`. -/
theorem covered_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} {init : Fin n → Bool} (h : coveredB steps G ρ init = true) :
    StepCovered ks steps G ρ init := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun i x hx _ => ?_, fun e u hu => ?_⟩
  · have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
    exact Option.isSome_iff_exists.1 (List.all_eq_true.1 h1 i (List.mem_range.2 hi))
  · have := List.all_eq_true.1 h2 e (List.mem_finRange e)
    rw [hu] at this
    simp only [Option.isNone_some, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq] at this
    rcases this with h | ⟨i, hi, he⟩
    · exact .inl h
    · exact .inr ⟨i, hi, he⟩

/-- The check that the observation of a unit has an event with a read component, and the write of
a unit an event with a write component. -/
def obsWriteB (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph (Fin n) Nat U Nat S) (ρ : StepEvents (Fin n)) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]? with
    | some x =>
      (match x.req.units ks with
        | [l] =>
          ((x.req.obsAt x.obs l).isNone ||
            ((ρ.ev i).bind fun e => G.valR e).isSome) &&
          ((x.req.written x.obs l).isNone ||
            ((ρ.ev i).bind fun e => G.valW e).isSome)
        | _ => true)
    | none => true

/-- Soundness of `obsWriteB`. -/
theorem obsWrite_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} (h : obsWriteB ks steps G ρ = true) :
    ObsCovered ks steps G ρ ∧ WriteCovered ks steps G ρ := by
  have key : ∀ (i : Nat) (x : OpStep ks K) (l : Nat), steps[i]? = some x →
      x.req.units ks = [l] →
      ((x.req.obsAt x.obs l).isNone || ((ρ.ev i).bind fun e => G.valR e).isSome) = true ∧
      ((x.req.written x.obs l).isNone || ((ρ.ev i).bind fun e => G.valW e).isSome) = true := by
    intro i x l hx hu
    have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
    have := List.all_eq_true.1 h i (List.mem_range.2 hi)
    rw [hx] at this
    simp only [hu] at this
    exact Bool.and_eq_true_iff.1 this
  have ex : ∀ {i : Nat} {f : Fin n → Option Nat}, ((ρ.ev i).bind f).isSome = true →
      ∃ e v, ρ.ev i = some e ∧ f e = some v := by
    intro i f hs
    cases he : ρ.ev i with
    | none => rw [he] at hs; cases hs
    | some e =>
      rw [he] at hs
      cases hf : f e with
      | none =>
        have hs' : (f e).isSome = true := hs
        rw [hf] at hs'
        cases hs'
      | some v => exact ⟨e, v, rfl, hf⟩
  refine ⟨fun i x l v hx hu ho => ?_, fun i x l v hx hu hw => ?_⟩
  · have := (key i x l hx hu).1
    rw [ho] at this
    exact ex this
  · have := (key i x l hx hu).2
    rw [hw] at this
    exact ex this

/-- The check that the observation of a unit has an event with a read component. -/
def obsCoveredB (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph (Fin n) Nat U Nat S) (ρ : StepEvents (Fin n)) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]? with
    | some x =>
      (match x.req.units ks with
        | [l] => (x.req.obsAt x.obs l).isNone || ((ρ.ev i).bind fun e => G.valR e).isSome
        | _ => true)
    | none => true

/-- Soundness of `obsCoveredB`. -/
theorem obsCovered_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} (h : obsCoveredB ks steps G ρ = true) : ObsCovered ks steps G ρ := by
  intro i x l v hx hu ho
  have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [hx] at h1
  simp only [hu] at h1
  rw [ho] at h1
  cases he : ρ.ev i with
  | none => rw [he] at h1; cases h1
  | some e =>
    rw [he] at h1
    cases hf : G.valR e with
    | none =>
      have h2 : (G.valR e).isSome = true := h1
      rw [hf] at h2
      cases h2
    | some v' => exact ⟨e, v', rfl, hf⟩

end Checks

/-! ## Further checks (B1.4.1.4, B1.4.7, B1.1.9) -/

section More

variable {ks : KShared} {K : TyContract} {n : Nat} {U S : Type}

/-- Completeness of `vcStep`. -/
theorem vcStep_complete {x : OpStep ks K} {vr vw : Option Nat}
    (h : ∀ l, x.req.units ks = [l] →
      (∀ v, vr = some v → x.req.obsAt x.obs l = some v) ∧
      (∀ v, vw = some v → x.req.written x.obs l = some v)) : vcStep ks x vr vw = true := by
  unfold vcStep
  split
  · rename_i l hu
    obtain ⟨h1, h2⟩ := h l hu
    refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
    · cases vr with
      | none => rfl
      | some v => exact decide_eq_true (h1 v rfl)
    · cases vw with
      | none => rfl
      | some v => exact decide_eq_true (h2 v rfl)
  · rfl

/-- Completeness of `valueCorrB`. -/
theorem valueCorr_check_complete {steps : List (OpStep ks K)}
    {G : Events.Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)}
    (h : ValueCorr ks steps G ρ) : valueCorrB ks steps G ρ = true := by
  refine List.all_eq_true.2 fun i _ => ?_
  cases hx : steps[i]? with
  | none => rfl
  | some x =>
    cases he : ρ.ev i with
    | none => rfl
    | some e => exact vcStep_complete fun l hu => h i x e l hx he hu

/-- **C31, C34.1; B1.4.7**: an enriched trace carries its observations. Under the correspondence
of values, two graphs give the same value to the read component of the event of a step. -/
theorem valueCorr_read_unique {E E' U' S' : Type} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U Nat S} {G' : Events.Graph E' Nat U' Nat S'} {ρ : StepEvents E}
    {ρ' : StepEvents E'} (h : ValueCorr ks steps G ρ) (h' : ValueCorr ks steps G' ρ') {i l : Nat}
    {x : OpStep ks K} {e : E} {e' : E'} {v v' : Nat} (hx : steps[i]? = some x)
    (he : ρ.ev i = some e) (he' : ρ'.ev i = some e') (hu : x.req.units ks = [l])
    (hv : G.valR e = some v) (hv' : G'.valR e' = some v') : v = v' :=
  Option.some.inj (((h i x e l hx he hu).1 v hv).symm.trans ((h' i x e' l hx he' hu).1 v' hv'))

/-- The region of an ordinary read. -/
def EReq.readRegion : EReq → Option (List Nat)
  | .kernel (.read _ ls) _ => some ls
  | _ => none

/-- The request moves contents: a `transfer` or a `spawn` by value. -/
def EReq.isXfer : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | .spawnVal _ _ _ => true
  | _ => false

/-- A step that reads a content of the logical store is an ordinary read of the leaf, or moves
contents. -/
theorem readsV_cases {x : OpStep ks K} {l : Nat} (h : x.ReadsV ks l) :
    (∃ ls, x.req.readRegion = some ls ∧ l ∈ ls) ∨ x.req.isXfer = true := by
  obtain ⟨-, ⟨a, ls, w, hr, hl⟩ | ⟨l', hs⟩⟩ := h
  · exact .inl ⟨ls, by rw [hr]; rfl, hl⟩
  · refine .inr ?_
    cases hq : x.req with
    | kernel op w =>
      cases op <;> first | rfl | (rw [hq] at hs; cases hs)
    | spawnVal ps ls vs => rfl
    | _ => rw [hq] at hs; cases hs

/-- An ordinary read of a leaf of the domain reads its content in the logical store. -/
theorem readsV_of_region {x : OpStep ks K} {l : Nat} {ls : List Nat}
    (hr : x.req.readRegion = some ls) (hl : l ∈ ls) (hd : VDom ks x.pre.1.1 l) :
    x.ReadsV ks l := by
  refine ⟨hd, .inl ?_⟩
  cases hq : x.req with
  | kernel op w =>
    cases op with
    | read a ls' =>
      rw [hq] at hr
      cases hr
      exact ⟨a, ls, w, rfl, hl⟩
    | _ => rw [hq] at hr; cases hr
  | _ => rw [hq] at hr; cases hr

/-- Step `m` of the list fixes the content of leaf `l`. -/
def fixesAt (ks : KShared) (steps : List (OpStep ks K)) (l m : Nat) : Bool :=
  match steps[m]? with
  | some z => decide (z.Fixes ks l)
  | none => false

/-- `LastFix` from its check. -/
theorem lastFix_of_check {steps : List (OpStep ks K)} {l k j : Nat} (hk : k < j)
    (h1 : fixesAt ks steps l k = true)
    (h2 : ∀ m, m < j → k < m → fixesAt ks steps l m = false) : LastFix ks steps l k j := by
  refine ⟨hk, ?_, fun m z hkm hmj hz hf => ?_⟩
  · unfold fixesAt at h1
    cases hy : steps[k]? with
    | none => rw [hy] at h1; cases h1
    | some y =>
      rw [hy] at h1
      exact ⟨y, rfl, of_decide_eq_true h1⟩
  · have := h2 m hmj hkm
    unfold fixesAt at this
    rw [hz] at this
    exact absurd hf (of_decide_eq_false this)

/-- The last step that fixes the content of a leaf before a step is unique. -/
theorem lastFix_unique {steps : List (OpStep ks K)} {l k k' j : Nat}
    (h : LastFix ks steps l k j) (h' : LastFix ks steps l k' j) : k = k' := by
  obtain ⟨y, hy, hf⟩ := h.2.1
  obtain ⟨y', hy', hf'⟩ := h'.2.1
  rcases Nat.lt_trichotomy k k' with hlt | he | hgt
  · exact absurd hf' (h.2.2 k' y' hlt h'.1 hy')
  · exact he
  · exact absurd hf (h'.2.2 k y hgt h.1 hy)

/-- The leaves on which a request may have an observation. -/
def EReq.obsLeaves : EReq → List Nat
  | .kernel (.read _ ls) _ => ls
  | .readShared _ l _ => [l]
  | .rmw _ l _ _ => [l]
  | .cas _ l _ _ _ _ => [l]
  | _ => []

/-- An observation is on a leaf of `EReq.obsLeaves`. -/
theorem obsAt_mem {r : EReq} {o : EObs ks K r} {l v : Nat} (h : r.obsAt o l = some v) :
    l ∈ r.obsLeaves := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      by_cases hl : l ∈ ls ∧ AtomicLeaf ks l
      · exact hl.1
      · simp [EReq.obsAt, hl] at h
    | _ => cases h
  | readShared a l' ord =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.obsAt, hl] at h
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.obsAt, hl] at h
  | cas a l' su fa e rep =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.obsAt, hl] at h
  | _ => cases h

/-- The check of `EPriorWrite` on the steps of a trace. -/
def priorWriteB (steps : List (OpStep ks K)) : Bool :=
  (List.range steps.length).all fun j =>
    match steps[j]? with
    | some x =>
      x.req.obsLeaves.all fun l =>
        match x.req.obsAt x.obs l with
        | some v =>
          (List.range j).any fun i =>
            match steps[i]? with
            | some y => decide (y.req.written y.obs l = some v)
            | none => false
        | none => true
    | none => true

/-- `priorWriteB` decides `EPriorWrite`. -/
theorem priorWrite_iff {steps : List (OpStep ks K)} :
    priorWriteB steps = true ↔ EPriorWrite steps := by
  constructor
  · intro h j x l v hx ho
    have hj : j < steps.length := (List.getElem?_eq_some_iff.1 hx).1
    have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
    rw [hx] at h1
    have h2 := List.all_eq_true.1 h1 l (obsAt_mem ho)
    rw [ho] at h2
    obtain ⟨i, hi, h3⟩ := List.any_eq_true.1 h2
    cases hy : steps[i]? with
    | none => rw [hy] at h3; cases h3
    | some y =>
      rw [hy] at h3
      exact ⟨i, y, List.mem_range.1 hi, hy, of_decide_eq_true h3⟩
  · intro h
    refine List.all_eq_true.2 fun j _ => ?_
    cases hx : steps[j]? with
    | none => rfl
    | some x =>
      refine List.all_eq_true.2 fun l _ => ?_
      cases ho : x.req.obsAt x.obs l with
      | none => rfl
      | some v =>
        obtain ⟨i, y, hij, hy, hw⟩ := h j x l v hx ho
        refine List.any_eq_true.2 ⟨i, List.mem_range.2 hij, ?_⟩
        rw [hy]
        exact decide_eq_true hw

instance : DecidablePred NoCtl := fun r => by
  cases r <;> first | exact isTrue trivial | exact isFalse id

end More

/-- The check of `EReq.WritesOK` for the requests whose written contents do not depend on an
observation. -/
def EReq.writesOKB (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)] : EReq → Bool
  | .kernel (.write _ ls) w => ls.all fun l => decide (Φ l (w l))
  | .kernel (.writeShared _ ls) w => ls.all fun l => decide (Φ l (w l))
  | .store _ region _ w => region.all fun l => decide (Φ l (w l))
  | .rmw _ _ _ _ => false
  | .cas _ l _ _ _ rep => decide (Φ l rep)
  | _ => true

/-- `EReq.WritesOK` from its check. -/
theorem writesOK_of_check {Φ : Nat → Nat → Prop} [∀ l v, Decidable (Φ l v)] {r : EReq}
    (h : r.writesOKB Φ = true) : r.WritesOK Φ := by
  cases r with
  | kernel op w =>
    cases op with
    | write a ls => exact fun l hl => of_decide_eq_true (List.all_eq_true.1 h l hl)
    | writeShared a ls => exact fun l hl => of_decide_eq_true (List.all_eq_true.1 h l hl)
    | _ => exact True.intro
  | store a region ord w => exact fun l hl => of_decide_eq_true (List.all_eq_true.1 h l hl)
  | rmw a l ord f => cases h
  | cas a l su fa e rep => exact (of_decide_eq_true h : Φ l rep)
  | _ => exact True.intro

/-- A request with a read region is an ordinary read of that region. -/
theorem readRegion_eq {r : EReq} {ls : List Nat} (h : r.readRegion = some ls) :
    ∃ a w, r = .kernel (.read a ls) w := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls' => cases h; exact ⟨a, w, rfl⟩
    | _ => cases h
  | _ => cases h

/-! ## Checks of the premises of the propagation (B1.4.7) -/

section Premises

variable {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts}

/-- The leaves that a request may write. -/
def EReq.wrLeaves : EReq → List Nat
  | .kernel (.write _ ls) _ => ls
  | .kernel (.writeShared _ ls) _ => ls
  | .store _ region _ _ => region
  | .rmw _ l _ _ => [l]
  | .cas _ l _ _ _ _ => [l]
  | _ => []

/-- A written leaf is a leaf of `EReq.wrLeaves`. -/
theorem written_mem {r : EReq} {o : EObs ks K r} {l w : Nat} (h : r.written o l = some w) :
    l ∈ r.wrLeaves := by
  cases r with
  | kernel op w' =>
    cases op with
    | write a ls =>
      by_cases hl : l ∈ ls
      · exact hl
      · simp [EReq.written, hl] at h
    | writeShared a ls =>
      by_cases hl : l ∈ ls
      · exact hl
      · simp [EReq.written, hl] at h
    | _ => cases h
  | store a region ord w' =>
    by_cases hl : l ∈ region
    · exact hl
    · simp [EReq.written, hl] at h
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.written, hl] at h
  | cas a l' su fa e rep =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.written, hl] at h
  | _ => cases h

/-- The check of `StoreInDom` on a store that has no content from the identity `N` on: the
contents below `N` are in the domain, no state has more than `N` places, the written leaves are
below `N`. -/
def storeDomB (ks : KShared) (N : Nat) (steps : List (OpStep ks K)) : Bool :=
  steps.all fun x =>
    ((List.range N).all fun l => !(x.pre.2 l).isSome || decide (VDom ks x.pre.1.1 l)) &&
      decide (x.post.1.1.P.length ≤ N) && x.req.wrLeaves.all fun l => decide (l < N)

/-- `StoreInDom` from its check, along a chain of the instance with the deferred effect of the
fragment (B1.4.1.4, B1.4.5). -/
theorem storeInDom_of_check {N : Nat} {resid : Nat → Nat → Nat} :
    ∀ {st₀ : EState} {steps : List (OpStep ks K)}, Chain L T (storeD ks resid) st₀ steps →
      (∀ l, N ≤ l → st₀.2 l = none) → storeDomB ks N steps = true → StoreInDom ks steps := by
  intro st₀ steps hch
  induction hch with
  | nil => intro _ _ x hx; cases hx
  | @cons x xs hs _ ih =>
    intro h0 hb
    rw [storeDomB, List.all_cons] at hb
    obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.1 hb
    obtain ⟨hx12, hx3⟩ := Bool.and_eq_true_iff.1 hx
    obtain ⟨hx1, hx2⟩ := Bool.and_eq_true_iff.1 hx12
    have hpost : ∀ l, N ≤ l → x.post.2 l = none := by
      intro l hl
      rw [hs.2.2]
      unfold updateV
      cases hdef : x.req.Deferred with
      | true =>
        simp only [↓reduceIte]
        cases hv : storeD ks resid x.req x.ctx x.pre.1 x.post.1 x.pre.2 l with
        | none => rfl
        | some v =>
          have hd : VDom ks x.post.1.1 l := storeD_dom (by rw [hv]; rfl)
          exact absurd (Nat.lt_of_lt_of_le hd.2.1.lt (of_decide_eq_true hx2)) (Nat.not_lt.2 hl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hw : x.req.written x.obs l with
        | none => exact h0 l hl
        | some w =>
          exact absurd (of_decide_eq_true (List.all_eq_true.1 hx3 l (written_mem hw)))
            (Nat.not_lt.2 hl)
    intro y hy l hsome
    rcases List.mem_cons.1 hy with rfl | hy'
    · by_cases hl : l < N
      · have h1 := List.all_eq_true.1 hx1 l (List.mem_range.2 hl)
        rw [hsome] at h1
        exact of_decide_eq_true h1
      · rw [h0 l (Nat.le_of_not_lt hl)] at hsome
        cases hsome
    · exact ih hpost hxs y hy' l hsome

/-- A request that moves no content has no source leaf. -/
theorem xferSource_none {r : EReq} (h : r.isXfer = false) (s s' : RefState) (l : Nat) :
    xferSource r s s' l = none := by
  cases r with
  | kernel op w => cases op <;> first | rfl | cases h
  | spawnVal ps ls vs => cases h
  | _ => rfl

/-- `XferPhi` for steps that move no content. -/
theorem xferPhi_of_none {Φ : Nat → Nat → Prop} {steps : List (OpStep ks K)}
    (h : ∀ x ∈ steps, x.req.isXfer = false) : XferPhi Φ steps := fun x hx l l' hs => by
  rw [xferSource_none (h x hx)] at hs
  cases hs

/-- `InitWritesOK` when every initial write has one value, which satisfies `Φ` on every leaf. -/
theorem initWrites_of_value {E U S : Type} {Φ : Nat → Nat → Prop} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {init : E → Bool} {v₀ : Nat}
    (h : ∀ w, init w = true → G.valW w = some v₀) (hΦ : ∀ l, Φ l v₀) :
    InitWritesOK ks Φ steps G ρ init := fun w _ _ _ l v hw _ _ _ _ hv => by
  cases (h w hw).symm.trans hv
  exact hΦ l

variable {Φ : Nat → Nat → Prop} [∀ l v, Decidable (Φ l v)]

/-- The check of `NonUnitObsOK`. -/
def nonUnitObsB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)]
    (steps : List (OpStep ks K)) : Bool :=
  steps.all fun x => x.req.obsLeaves.all fun l =>
    decide (l ∈ x.req.units ks) ||
      match x.req.obsAt x.obs l with
      | some v => decide (Φ l v)
      | none => true

/-- `NonUnitObsOK` from its check. -/
theorem nonUnitObs_of_check {steps : List (OpStep ks K)} (h : nonUnitObsB ks Φ steps = true) :
    NonUnitObsOK ks Φ steps := by
  intro x hx l v hl ho
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h x hx) l (obsAt_mem ho)
  rw [ho] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact absurd (of_decide_eq_true h2) hl
  · exact of_decide_eq_true h2

/-- The check of `OpStep.ObsOK`. -/
def obsOKB (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)] (x : OpStep ks K) : Bool :=
  x.req.obsLeaves.all fun l =>
    match x.req.obsAt x.obs l with
    | some v => decide (Φ l v)
    | none => true

/-- Completeness of `obsOKB`. -/
theorem obsOKB_of {x : OpStep ks K} (h : x.ObsOK Φ) : obsOKB Φ x = true := by
  refine List.all_eq_true.2 fun l _ => ?_
  cases ho : x.req.obsAt x.obs l with
  | none => rfl
  | some v => exact decide_eq_true (h l v ho)

/-- The check of `OpStep.ReadOK`. -/
def readOKB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)]
    (x : OpStep ks K) : Bool :=
  match x.req.readRegion with
  | some ls => ls.all fun l =>
      !decide (VDom ks x.pre.1.1 l) ||
        match x.pre.2 l with
        | some v => decide (Φ l v)
        | none => true
  | none => true

/-- Completeness of `readOKB`. -/
theorem readOKB_of {x : OpStep ks K} (h : x.ReadOK ks Φ) : readOKB ks Φ x = true := by
  unfold readOKB
  cases hr : x.req.readRegion with
  | none => rfl
  | some ls =>
    obtain ⟨a, w, hq⟩ := readRegion_eq hr
    refine List.all_eq_true.2 fun l hl => ?_
    by_cases hd : VDom ks x.pre.1.1 l
    · cases hv : x.pre.2 l with
      | none => simp [hd]
      | some v => simp [hd, h a ls w hq l hl hd v hv]
    · simp [hd]

/-- The check of `LocalWF`: the request of a step satisfies `EReq.writesOKB`, or an earlier step
of its context returned a result that does not satisfy `Φ`. -/
def localWFB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)]
    (steps : List (OpStep ks K)) : Bool :=
  (List.range steps.length).all fun j =>
    match steps[j]? with
    | some x =>
      x.req.writesOKB Φ ||
        (List.range j).any fun i =>
          match steps[i]? with
          | some y => decide (y.ctx = x.ctx) && !(obsOKB Φ y && readOKB ks Φ y)
          | none => false
    | none => true

/-- `LocalWF` from its check. -/
theorem localWF_of_check {steps : List (OpStep ks K)} (h : localWFB ks Φ steps = true) :
    LocalWF ks Φ steps := by
  intro j x hx hprev
  have hj : j < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [hx] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact writesOK_of_check h2
  · obtain ⟨i, hi, h3⟩ := List.any_eq_true.1 h2
    cases hy : steps[i]? with
    | none => rw [hy] at h3; cases h3
    | some y =>
      rw [hy] at h3
      obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
      obtain ⟨h6, h7⟩ := hprev i y (List.mem_range.1 hi) hy (of_decide_eq_true h4)
      rw [obsOKB_of h6, readOKB_of h7] at h5
      cases h5

/-- A step that is an ordinary read of a leaf of the domain, from a check on the trace. -/
theorem readsV_of_check {steps : List (OpStep ks K)} {j l : Nat}
    (h : (steps[j]?.map fun x =>
      (x.req.readRegion.map fun ls => decide (l ∈ ls), decide (VDom ks x.pre.1.1 l))) =
        some (some true, true)) :
    ∃ x, steps[j]? = some x ∧ x.ReadsV ks l := by
  cases hx : steps[j]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    have h' := Option.some.inj h
    have h1 : (x.req.readRegion.map fun ls => decide (l ∈ ls)) = some true :=
      congrArg Prod.fst h'
    have h2 : decide (VDom ks x.pre.1.1 l) = true := congrArg Prod.snd h'
    cases hr : x.req.readRegion with
    | none => rw [hr] at h1; cases h1
    | some ls =>
      rw [hr] at h1
      exact ⟨x, rfl, readsV_of_region hr (of_decide_eq_true (Option.some.inj h1))
        (of_decide_eq_true h2)⟩

/-- `OrdAt` fails at a step that reads a content whose last fixing step it precedes in the order
of steps (B1.4.1.4, B1.4.7; C33). -/
theorem not_ordAt_of_rev {E U V S : Type} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {j k l : Nat} {x : OpStep ks K}
    (hx : steps[j]? = some x) (hr : x.ReadsV ks l) (hlast : LastFix ks steps l k j)
    (hrev : StepPrec G ρ j k) (hirr : G.HbIrrefl) : ¬ OrdAt ks steps G ρ j := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := h x l k hx hr hlast
  obtain ⟨b', a', hb', ha', hba⟩ := hrev
  cases hb.symm.trans hb'
  cases ha.symm.trans ha'
  exact hirr a (Relation.TransGen.trans hab hba)

instance (ks : KShared) (r : EReq) : Decidable (OneUnit ks r) := by
  unfold OneUnit; infer_instance

/-- The premises of `propagation` that bear on the steps alone, gathered for the check of a
concrete trace (B1.4.7). -/
structure StepPremises (ks : KShared) (Φ : Nat → Nat → Prop) (resid : Nat → Nat → Nat)
    (steps : List (OpStep ks K)) : Prop where
  one : ∀ x ∈ steps, OneUnit ks x.req
  noCtl : ∀ x ∈ steps, NoCtl x.req
  nonUnit : NonUnitObsOK ks Φ steps
  xfer : XferPhi Φ steps
  resid : ResidOK Φ resid steps
  dom : StoreInDom ks steps
  lwf : LocalWF ks Φ steps

/-- The check of `StepPremises` for steps that move no content. -/
def stepPremisesB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)] (N : Nat)
    (steps : List (OpStep ks K)) : Bool :=
  (steps.all fun x => decide (OneUnit ks x.req) && decide (NoCtl x.req) && !x.req.isXfer) &&
    nonUnitObsB ks Φ steps && storeDomB ks N steps && localWFB ks Φ steps

/-- `StepPremises` from its check, along a chain of the instance with the deferred effect of the
fragment, when the residual content satisfies `Φ` on every leaf. -/
theorem stepPremises_of_check {N : Nat} {resid : Nat → Nat → Nat} {st₀ : EState}
    {steps : List (OpStep ks K)} (hch : Chain L T (storeD ks resid) st₀ steps)
    (h0 : ∀ l, N ≤ l → st₀.2 l = none) (hres : ∀ l a, Φ l (resid a l))
    (h : stepPremisesB ks Φ N steps = true) : StepPremises ks Φ resid steps := by
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  have hx : ∀ x ∈ steps, (OneUnit ks x.req ∧ NoCtl x.req) ∧ x.req.isXfer = false := by
    intro x hx
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h1 x hx)
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.1 ha
    refine ⟨⟨of_decide_eq_true hc, of_decide_eq_true hd⟩, ?_⟩
    cases hq : x.req.isXfer with
    | false => rfl
    | true => rw [hq] at hb; cases hb
  exact ⟨fun x h => (hx x h).1.1, fun x h => (hx x h).1.2, nonUnitObs_of_check h2,
    xferPhi_of_none fun x h => (hx x h).2, fun x _ l a _ _ => hres l a,
    storeInDom_of_check hch h0 h3, localWF_of_check h4⟩

/-- The initial store of the witnesses has no content beyond the places of the statics. -/
theorem bV0_none {l : Nat} (h : 7 ≤ l) : bV0 l = none := by
  unfold bV0
  split
  · omega
  · rfl

end Premises

end Ern.ControlFlow
