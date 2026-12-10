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

end Checks

end Ern.ControlFlow
