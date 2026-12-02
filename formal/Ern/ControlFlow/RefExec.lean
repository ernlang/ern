import Ern.ControlFlow.Behavior
import Ern.ControlFlow.ReferenceFrames
import Ern.ConcurrencyModel.EventFinitePast

/-!
# Control flow: pre-executions and executions on the reference machine

Exploratory formalization of the design text of the control flow specification, sections B1.1.3,
B1.1.8, B1.2.8, B1.3.4, B1.3.5 and B1.3.8, on the reference instance of the operation interface.

* A pre-execution (B1.1.8) is a run from the initial configuration of a program on the initial
  state of Spec 1 §47. Its projection is the sequence of its operation steps, with named states
  (`projLabels`, `namedStates`); it is a run of the reference machine (`proj_lrun`, B1.3.8).
* An execution (B1.1.8) is a pre-execution with an event graph and a correspondence: the graph is
  `EventConsistent` (C34) and has a finite causal past (C34), and `Corresponds` relates the
  projection to the graph (C26–C28). The labels carry no event; one pre-execution may have several
  graphs.
* The contexts that have a control state are those of `S_C`, and the entered `frame`s of a live
  context are the frames of its local stack other than its initial frame (`preExec_ctxInv`,
  B1.1.3). No scope model is assumed.
* After a trap, under both readings of its scope, the context never steps again, its lifecycle
  state in `S_C` does not change, and no `join` that targets it is of class `ok` (`trap_terminal`,
  B1.2.8; C7, C8).
* A failure step concerns `alloc`, `issue`, `enterFrame`, `spawn` or by-value `spawn`, and no other
  request (`fail_step_ref`, B1.3.4, B1.3.5).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)}

/-! ## Pre-executions and their projection (B1.1.8, B1.3.8) -/

/-- The initial configuration of a program on the reference machine: the initial state of Spec 1
§47 as a single-context state, with empty registries (C3, C12; Spec 1 §46), and the program run by
the initial context. -/
def refInit (ks : KShared) (L : MutexLayout) (statics : Statics) (p : Prog (refInterface ks L)) :
    Config (refInterface ks L) :=
  Config.init (I := refInterface ks L) (SC.ofS3 (S3.init statics), [], []) 0 p

/-- A pre-execution (B1.1.8): a run from the initial configuration of a program. -/
def PreExec (P : RealParams (refInterface ks L)) (pol : TrapPolicy) (statics : Statics)
    (p : Prog (refInterface ks L))
    (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L)))
    (cfg : Config (refInterface ks L)) : Prop :=
  Run P pol (refInit ks L statics p) tr cfg

/-- The label of the reference machine of an operation step (B1.3.8); a control step has none. -/
def refLabelOf : StepLabel (refInterface ks L) → Option Label
  | .op c r o _ => some (refLabel r c o)
  | .ctl _ => none
  | .fail _ _ _ => none

/-- The projection of a run (B1.1.8, B1.3.8): the labels of its operation steps. -/
def projLabels (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) :
    List Label :=
  tr.filterMap fun x => refLabelOf x.1

/-- The named states of the projection of a run from the state `st₀` (B1.1.8): state `i` is the
state before the `i`-th operation step, and the last state after the last one. -/
def namedStates (st₀ : RefState) :
    List (StepLabel (refInterface ks L) × Config (refInterface ks L)) → Nat → RefState
  | [], _ => st₀
  | (l, cfg₁) :: tr, i =>
    match refLabelOf l, i with
    | none, i => namedStates st₀ tr i
    | some _, 0 => st₀
    | some _, i + 1 => namedStates cfg₁.st tr i

/-- The first named state is the state the run starts from. -/
theorem namedStates_zero (st₀ : RefState) :
    ∀ tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L)),
      namedStates st₀ tr 0 = st₀
  | [] => rfl
  | (l, cfg₁) :: tr => by
    cases l with
    | ctl c => exact namedStates_zero st₀ tr
    | fail c r o => exact namedStates_zero st₀ tr
    | op c r o w => rfl

/-- **B1.3.8**: the projection of a run on the reference instance is a run of the reference
machine, `LRun ks L`. It does not depend on the realization parameters nor on the policy.
Fragment: every run, from every configuration, hence every pre-execution. -/
theorem proj_lrun {pol : TrapPolicy} {cfg cfg' : Config (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    (h : Run P pol cfg tr cfg') : LRun ks L cfg.st (projLabels tr) cfg'.st := by
  induction h with
  | nil => exact .nil
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | ctl c =>
      have e : cfg₁.st = cfg.st := kstep_ctl_state hs.2 id
      rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := kstep_ctl_state hs.2 id
      rw [← e]; exact ih
    | op c r o w =>
      have hk := hs.2
      cases hk with
      | op _ _ hstep _ _ e => subst e; exact .cons hstep ih

/-- B1.1.8, B1.3.8: the named states of the projection of a run are those of its operation steps:
step `i` of the projection goes from named state `i` to named state `i + 1`. Fragment: every
run. -/
theorem proj_named {pol : TrapPolicy} {cfg cfg' : Config (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    (h : Run P pol cfg tr cfg') :
    ∀ i lbl, (projLabels tr)[i]? = some lbl →
      LStep ks L lbl (namedStates cfg.st tr i) (namedStates cfg.st tr (i + 1)) := by
  induction h with
  | nil => intro i lbl hl; cases hl
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    intro i lbl hl
    cases l with
    | ctl c =>
      have e : cfg₁.st = cfg.st := kstep_ctl_state hs.2 id
      have := ih i lbl hl
      rw [e] at this; exact this
    | fail c r o =>
      have e : cfg₁.st = cfg.st := kstep_ctl_state hs.2 id
      have := ih i lbl hl
      rw [e] at this; exact this
    | op c r o w =>
      have hk := hs.2
      cases hk with
      | op _ _ hstep _ _ e =>
        subst e
        cases i with
        | zero =>
          cases hl
          show LStep ks L _ cfg.st (namedStates _ tr 0)
          rw [namedStates_zero]; exact hstep
        | succ j => exact ih j lbl hl

/-- An execution (B1.1.8): the event graph `G` and the correspondence `K` of the projection of a
run from the state `st₀`. The graph is `EventConsistent` (C34) and has a finite causal past (C34),
and `Corresponds` relates the projection to it (C26–C28). The labels of the run carry no event,
and the graph is not a function of the run. -/
structure IsExecution {E U V S : Type} (st₀ : RefState)
    (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L)))
    (G : Events.Graph E Nat U V S) (K : StepEvents E) : Prop where
  consistent : G.EventConsistent
  finitePast : G.FiniteCausalPast
  corresponds : Corresponds G (namedStates st₀ tr) (projLabels tr) K

/-- B1.1.7 on the reference instance: the successful step is functional (`lstep_det`), so a
context has at most one successor at a fixed configuration, context and observation
(`kstep_det`), with equality and no renaming: the identities the machine creates are determined by
its state. -/
theorem refInterface_stepFunctional (ks : KShared) (L : MutexLayout) :
    (refInterface ks L).StepFunctional :=
  fun _ _ _ _ _ _ h₁ h₂ => lstep_det h₁ h₂

/-! ## Contexts and frames (B1.1.3) -/

/-- The correspondence between control states and `S_C` (B1.1.3): the contexts that have a control
state are those of the context list; the entered `frame`s of a live context are the frames of its
local stack other than its initial frame. -/
structure CtxInv (cfg : Config (refInterface ks L)) : Prop where
  ctxs : ∀ c, (cfg.thr c).isSome = true ↔ c < cfg.st.1.C.length
  frames : ∀ c th, cfg.thr c = some th → cfg.st.1.Live c →
    openFrames th.kont + 1 = (cfg.st.1.stk c).length

/-- The initial configuration satisfies `CtxInv` (Spec 1 §47; C3). -/
theorem ctxInv_init (statics : Statics) (p : Prog (refInterface ks L)) :
    CtxInv (refInit ks L statics p) where
  ctxs c := by
    show (getT c [(0, _)]).isSome = true ↔ c < 1
    by_cases hc : c = 0
    · subst hc; simp [getT]
    · have : ¬ 0 = c := fun e => hc e.symm
      simp only [getT, this, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
  frames c th hth _ := by
    have hth' : getT c [((0 : Nat), (⟨.run p, [], Env.empty, false⟩ : Thread (refInterface ks L)))]
        = some th := hth
    by_cases hc : c = 0
    · subst hc
      simp only [getT, ↓reduceIte, Option.some.injEq] at hth'
      subst hth'
      rfl
    · have : ¬ 0 = c := fun e => hc e.symm
      simp [getT, this] at hth'

/-- `CtxInv` after the successful step of a request that creates no context. -/
theorem ctxInv_afterOk {cfg : Config (refInterface ks L)} {c : Nat}
    {th : Thread (refInterface ks L)} {r : RefReq} {o : RefObs r} {st' : RefState}
    (hi : CtxInv cfg) (hth : cfg.thr c = some th) (hch : th.child = none)
    (hlen : st'.1.C.length = cfg.st.1.C.length)
    (hothers : ∀ d, d ≠ c → d < cfg.st.1.C.length → st'.1.stk d = cfg.st.1.stk d)
    (hback : ∀ d, d < cfg.st.1.C.length → st'.1.Live d → cfg.st.1.Live d)
    (hself : st'.1.Live c →
      openFrames (th.okStep ((refInterface ks L).obsVal r o)
        ((refInterface ks L).newCtx cfg.st)).kont + 1 = (st'.1.stk c).length) :
    CtxInv (cfg.afterOk c th r o st') := by
  have hthr : ∀ d, (cfg.afterOk c th r o st').thr d =
      getT d (setT c (th.okStep ((refInterface ks L).obsVal r o)
        ((refInterface ks L).newCtx cfg.st)) cfg.threads) := by
    intro d; unfold Config.thr Config.afterOk; rw [hch]; rfl
  refine ⟨fun d => ?_, fun d u hu hl => ?_⟩
  · rw [hthr, getT_setT_isSome]
    show _ ↔ d < st'.1.C.length
    rw [hlen]; exact hi.ctxs d
  · rw [hthr] at hu
    have hl' : st'.1.Live d := hl
    show _ = (st'.1.stk d).length
    by_cases hd : d = c
    · subst hd
      have e := Option.some.inj (hu.symm.trans (getT_setT_self hth))
      subst e
      exact hself hl'
    · have hu' : cfg.thr d = some u := (getT_setT_ne hd _).symm.trans hu
      have hlt : d < cfg.st.1.C.length := (hi.ctxs d).1 (by rw [hu']; rfl)
      rw [hothers d hd hlt]
      exact hi.frames d u hu' (hback d hlt hl')

/-- B1.1.3: every kernel step on the reference instance keeps `CtxInv`. -/
theorem kstep_ctxInv {cfg cfg' : Config (refInterface ks L)}
    {l : StepLabel (refInterface ks L)} (h : KStep P cfg l cfg') (hi : CtxInv cfg) :
    CtxInv cfg' := by
  have same : ∀ {c : Nat} {th t : Thread (refInterface ks L)}, cfg.thr c = some th →
      openFrames t.kont = openFrames th.kont → CtxInv (cfg.setThr c t) := by
    intro c th t hth hk
    refine ⟨fun d => ?_, fun d u hu hl => ?_⟩
    · show (getT d (setT c t cfg.threads)).isSome = true ↔ _
      rw [getT_setT_isSome]; exact hi.ctxs d
    · have hu' : getT d (setT c t cfg.threads) = some u := hu
      by_cases hd : d = c
      · subst hd
        have e := Option.some.inj (hu'.symm.trans (getT_setT_self hth))
        subst e
        rw [hk]; exact hi.frames d th hth hl
      · exact hi.frames d u ((getT_setT_ne hd _).symm.trans hu') hl
  cases h with
  | ctl hth _ e => subst e; exact same hth (ctlStep_openFrames _)
  | fail hth _ _ e => subst e; exact same hth (by rw [failStep_kont])
  | @op _ c th r hh o st' w hth hhead hstep hp hw e =>
    subst e
    have hstep' : LStep ks L (refLabel r c o) cfg.st st' := hstep
    have hkind := labelKind_refLabel r c o
    obtain ⟨hothers, hlen, hplain, henter, hexit, hcreate⟩ := lstep_stk hstep'
    rw [refLabel_requester] at hothers hplain henter hexit hcreate
    have hc_lt : c < cfg.st.1.C.length := (hi.ctxs c).1 (by rw [hth]; rfl)
    have hback : ∀ d, d < cfg.st.1.C.length → st'.1.Live d → cfg.st.1.Live d :=
      fun d hd hl => live_before hstep' hd hl
    rcases okStep_shape hhead ((refInterface ks L).obsVal r o)
        ((refInterface ks L).newCtx cfg.st) with
      ⟨hk, hch, hof⟩ | ⟨hk, hch, hof⟩ | ⟨hk, ⟨u, hch, hu0⟩, hof⟩ | ⟨rfl, hch, hof⟩ |
      ⟨rfl, hch, hof⟩
    · have hk' : labelKind (refLabel r c o) = .plain := hkind.trans hk
      refine ctxInv_afterOk hi hth hch (hlen (by rw [hk']; simp)) hothers hback fun hl => ?_
      rw [hof, hplain hk']
      exact hi.frames c th hth (hback c hc_lt hl)
    · have hk' : labelKind (refLabel r c o) = .enter := hkind.trans hk
      refine ctxInv_afterOk hi hth hch (hlen (by rw [hk']; simp)) hothers hback fun hl => ?_
      rw [hof, henter hk', ← hi.frames c th hth (hback c hc_lt hl)]
    · have hk' : labelKind (refLabel r c o) = .create := hkind.trans hk
      obtain ⟨hlen', hself, hnew⟩ := hcreate hk'
      have hthr : ∀ d, (cfg.afterOk c th r o st').thr d =
          getT d ((cfg.st.1.C.length, u) :: setT c (th.okStep ((refInterface ks L).obsVal r o)
            ((refInterface ks L).newCtx cfg.st)) cfg.threads) := by
        intro d; unfold Config.thr Config.afterOk; rw [hch]; rfl
      refine ⟨fun d => ?_, fun d v hv hl => ?_⟩
      · rw [hthr]
        show _ ↔ d < st'.1.C.length
        rw [hlen']
        by_cases hd : cfg.st.1.C.length = d
        · simp only [getT, hd, ↓reduceIte, Option.isSome_some, true_iff]; omega
        · simp only [getT, hd, ↓reduceIte, getT_setT_isSome]
          rw [show (getT d cfg.threads).isSome = (cfg.thr d).isSome from rfl, hi.ctxs d]
          exact ⟨fun h => Nat.lt_succ_of_lt h, fun h => by omega⟩
      · rw [hthr] at hv
        have hl' : st'.1.Live d := hl
        show _ = (st'.1.stk d).length
        by_cases hd : cfg.st.1.C.length = d
        · simp only [getT, hd, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          rw [hu0, ← hd, hnew]
        · simp only [getT, hd, ↓reduceIte] at hv
          by_cases hdc : d = c
          · subst hdc
            have e := Option.some.inj (hv.symm.trans (getT_setT_self hth))
            subst e
            rw [hof, hself]
            exact hi.frames d th hth (hback d hc_lt hl')
          · have hv' : cfg.thr d = some v := (getT_setT_ne hdc _).symm.trans hv
            have hlt : d < cfg.st.1.C.length := (hi.ctxs d).1 (by rw [hv']; rfl)
            rw [hothers d hdc hlt]
            exact hi.frames d v hv' (hback d hlt hl')
    · refine ctxInv_afterOk hi hth hch (hlen (by rw [hkind]; exact fun e => by cases e)) hothers
        hback fun hl => ?_
      have h1 := hi.frames c th hth (hback c hc_lt hl)
      have h2 := hexit hkind
      omega
    · refine ctxInv_afterOk hi hth hch (hlen (by rw [hkind]; exact fun e => by cases e)) hothers
        hback fun hl => ?_
      exact absurd hl (terminate_not_live hstep')

/-- **B1.1.3**: in every configuration of a pre-execution, the contexts that have a control state
are exactly those of `S_C`, and the number of entered `frame`s of a live context is the height of
its local stack minus one. No scope model is assumed: `frame` is neither a block nor an
invocation. Fragment: pre-executions of the reference instance, every realization parameters,
both readings of the scope of a trap. -/
theorem preExec_ctxInv {pol : TrapPolicy} {statics : Statics} {p : Prog (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    {cfg : Config (refInterface ks L)} (h : PreExec P pol statics p tr cfg) : CtxInv cfg := by
  have key : ∀ {cfg₀ cfg : Config (refInterface ks L)}
      {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))},
      Run P pol cfg₀ tr cfg → CtxInv cfg₀ → CtxInv cfg := by
    intro cfg₀ cfg tr h
    induction h with
    | nil => exact id
    | cons hs _ ih => exact fun hi => ih (kstep_ctxInv hs.2 hi)
  exact key h (ctxInv_init statics p)

/-- **B1.3.3 on the reference instance**: in a configuration satisfying `CtxInv`, hence in every
configuration of a pre-execution, a step of another context changes neither the control state nor
the environment of a context: the identity of a created context is not that of an existing one
(C4). Fragment: the reference instance, every realization parameters; the statement does not read
the policy. -/
theorem kstep_other_ref {cfg cfg' : Config (refInterface ks L)}
    {l : StepLabel (refInterface ks L)} (h : KStep P cfg l cfg') (hi : CtxInv cfg) {d : Nat}
    {th : Thread (refInterface ks L)} (hth : cfg.thr d = some th) (hd : d ≠ l.ctx) :
    cfg'.thr d = some th :=
  (kstep_other h hd fun _ _ _ _ _ _ =>
    Nat.ne_of_gt ((hi.ctxs d).1 (by rw [hth]; rfl))).trans hth

/-- B1.2.4, B1.2.5 on the reference instance: a context has a pending request of class `reject`,
whatever observation is supplied, exactly when it is in front of a request that some observation
makes `reject`: the class `reject` does not read the observation (`refReject_obs`). The two
readings of "a pending request of class `reject`" coincide on this instance. -/
theorem pendingReject_iff_exists {cfg : Config (refInterface ks L)} {c : Nat} :
    cfg.PendingReject c ↔ ∃ r, cfg.Fronts c r ∧ ∃ o, refReject ks L r c o cfg.st :=
  ⟨fun ⟨r, hf, hr⟩ => ⟨r, hf, refObs0 r, hr (refObs0 r)⟩,
   fun ⟨r, hf, o, hr⟩ => ⟨r, hf, fun o' => refReject_obs o o' hr⟩⟩

/-! ## After a trap (B1.2.8; C7, C8) -/

/-- B1.3.4, B1.3.5; C2: the context of a failure step is live in `S_C`: a context that is not live
has no request of class `fail` (`dead_only_reject`), and a successful step has a live requester
(`lstep_live`). -/
theorem fail_step_live {cfg cfg' : Config (refInterface ks L)} {c : Nat} {r : RefReq}
    {o : RefObs r} (h : KStep P cfg (.fail c r o) cfg') : cfg.st.1.Live c := by
  rcases h.fail_fail with hf | ⟨⟨st', hs⟩, -⟩
  · refine Decidable.byContradiction fun hc => ?_
    obtain ⟨h1, h2, -⟩ := dead_only_reject (ks := ks) (ar := cfg.st.2.2) hc
    rcases (refFail_iff (ks := ks)).1 hf with ⟨pr, ow, ls, -, hfa⟩ | ⟨i, region, dst, -, hfi⟩
    · cases h1 _ _ hfa
    · cases h2 _ _ _ _ hfi
  · have hl := lstep_live (show LStep ks L (refLabel r c o) cfg.st st' from hs)
    rw [refLabel_requester] at hl
    exact hl

/-- B1.2.8; C7: along a run from a configuration satisfying `CtxInv` in which context `d` has
trapped, `d` takes no step, keeps its control state, and keeps its lifecycle state in `S_C`
(`lstep_life`): only `terminate` requested by `d` would change it. Fragment: the reference
instance, both readings of the scope of a trap. -/
theorem trapped_stays {pol : TrapPolicy} {cfg cfg' : Config (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    (h : Run P pol cfg tr cfg') (hi : CtxInv cfg) {d : Nat} {th : Thread (refInterface ks L)}
    (hth : cfg.thr d = some th) (ht : th.trapped = true) :
    (∀ x ∈ tr, x.1.ctx ≠ d) ∧ cfg'.thr d = some th ∧
      lifeOf cfg'.st.1 d = lifeOf cfg.st.1 d := by
  induction h with
  | nil => exact ⟨fun _ hx => (by cases hx), hth, rfl⟩
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    have hne : l.ctx ≠ d := fun e =>
      trapped_no_step hs.2 ⟨th, e ▸ hth, head_trapped_iff.2 ht⟩
    have hlt : d < cfg.st.1.C.length := (hi.ctxs d).1 (by rw [hth]; rfl)
    have hth₁ : cfg₁.thr d = some th :=
      (kstep_other hs.2 (fun e => hne e.symm) fun _ _ _ _ _ _ => Nat.ne_of_gt hlt).trans hth
    have hlife : lifeOf cfg₁.st.1 d = lifeOf cfg.st.1 d := by
      cases l with
      | ctl c => rw [kstep_ctl_state hs.2 id]
      | fail c r o => rw [kstep_ctl_state hs.2 id]
      | op c r o w =>
        have hk := hs.2
        cases hk with
        | op _ _ hstep _ _ e =>
          subst e
          have hstep' : LStep ks L (refLabel r c o) cfg.st _ := hstep
          rcases (lstep_life hstep' d).2.1 hlt with e | ⟨e, -⟩
          · exact e
          · have := congrArg Label.requester e
            rw [refLabel_requester] at this
            exact absurd this hne
    obtain ⟨h1, h2, h3⟩ := ih (kstep_ctxInv hs.2 hi) hth₁
    refine ⟨fun x hx => ?_, h2, h3.trans hlife⟩
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact hne
    · exact h1 x hx

/-- **B1.2.8; C7, C8**: in a pre-execution, under both readings of the scope of a trap, when a
step makes context `c` trap: the step leaves the state unchanged; along every continuation, `c`
never steps again and stays trapped; its lifecycle state in `S_C` stays `live`, since a trap is not
a `terminate` (C7); and no `join` that targets `c`, by any context, is of class `ok` in the
configuration reached (C8: a completed target is required). Fragment: pre-executions of the
reference instance, every realization parameters, every policy. -/
theorem trap_terminal {pol : TrapPolicy} {statics : Statics} {p : Prog (refInterface ks L)}
    {tr₁ tr₂ : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    {cfg₁ cfg₂ cfg₃ : Config (refInterface ks L)} {l : StepLabel (refInterface ks L)}
    (h₁ : PreExec P pol statics p tr₁ cfg₁) (hs : Step P pol cfg₁ l cfg₂)
    (ht : cfg₂.Trapped l.ctx) (h₂ : Run P pol cfg₂ tr₂ cfg₃) :
    cfg₂.st = cfg₁.st ∧ (∀ x ∈ tr₂, x.1.ctx ≠ l.ctx) ∧ cfg₃.Trapped l.ctx ∧
      lifeOf cfg₃.st.1 l.ctx = some .live ∧
      ∀ c' : Nat, ¬ P.Ok (.join l.ctx) c' () cfg₃.st := by
  have hi₁ := preExec_ctxInv h₁
  have hi₂ := kstep_ctxInv hs.2 hi₁
  have hst : cfg₂.st = cfg₁.st := (trap_passage hs).2 ht
  obtain ⟨th, hth, hh⟩ := ht
  obtain ⟨h1, h2, h3⟩ := trapped_stays h₂ hi₂ hth (head_trapped_iff.1 hh)
  have hlive : cfg₁.st.1.Live l.ctx := by
    cases l with
    | fail c r o => exact fail_step_live hs.2
    | ctl c =>
      exfalso
      have hk := hs.2
      cases hk with
      | @ctl _ _ th' hth' hhd e =>
        subst e
        have e' := Option.some.inj (hth.symm.trans (getT_setT_self hth'))
        subst e'
        have hnt : th'.trapped = false := by
          cases htr : th'.trapped with
          | false => rfl
          | true => rw [head_trapped_iff.2 htr] at hhd; cases hhd
        have : th'.ctlStep.trapped = false := by
          obtain ⟨f, k, env, tr⟩ := th'
          cases f with
          | run q => cases q <;> exact hnt
          | ret =>
            cases k with
            | nil => exact hnt
            | cons x k => cases x <;> exact hnt
          | xfer t =>
            cases k with
            | nil => exact hnt
            | cons x k =>
              cases x with
              | seq q => exact hnt
              | loop b => cases t <;> exact hnt
              | block n =>
                simp only [Thread.ctlStep]
                split <;> exact hnt
              | frame => exact hnt
              | finish => exact hnt
        rw [head_trapped_iff, this] at hh; cases hh
    | op c r o w =>
      have hk := hs.2
      cases hk with
      | op _ _ hstep _ _ e =>
        have hl := lstep_live (show LStep ks L (refLabel r c o) cfg₁.st _ from hstep)
        rw [refLabel_requester] at hl
        exact hl
  have hlife : lifeOf cfg₃.st.1 l.ctx = some .live := by
    rw [h3, hst]; exact live_iff_lifeOf.1 hlive
  refine ⟨hst, h1, ⟨th, h2, hh⟩, hlife, fun c' hok => ?_⟩
  obtain ⟨⟨st', hstep⟩, -⟩ := hok
  have hj := lstep_join (show LStep ks L (.join c' l.ctx) cfg₃.st st' from hstep)
  generalize st'.1 = s' at hj
  cases hj with
  | ok _ hd =>
    unfold lifeOf at hlife
    revert hd hlife
    cases cfg₃.st.1.C[l.ctx]? with
    | none => intro hlife; cases hlife
    | some x =>
      intro hlife hd
      simp only [OptP] at hd
      simp only [Option.map_some, Option.some.injEq] at hlife
      rw [hd] at hlife; cases hlife

/-! ## The requests that have a failure step (B1.3.4, B1.3.5) -/

/-- The frame-entry requests of the reference machine (Spec 1 §72). -/
theorem refKind_enter {r : RefReq} (h : refKind r = .enter) :
    ∃ ps ls, r = .kernel (.enter ps ls) := by
  cases r with
  | kernel op =>
    cases op with
    | enter ps ls => exact ⟨ps, ls, rfl⟩
    | _ => cases h
  | _ => cases h

/-- The context-creation requests of the reference machine (C4, C5). -/
theorem refKind_create {r : RefReq} (h : refKind r = .create) :
    (∃ ps ls, r = .spawn ps ls) ∨ ∃ ps ls vs, r = .spawnVal ps ls vs := by
  cases r with
  | kernel op => cases op <;> cases h
  | spawn ps ls => exact .inl ⟨ps, ls, rfl⟩
  | spawnVal ps ls vs => exact .inr ⟨ps, ls, vs, rfl⟩
  | _ => cases h

/-- **B1.3.4, B1.3.5 on the reference machine**: a failure step concerns `alloc` or `issue` (Spec
1 §58, §71, §77.4), or, by a realization failure, `enterFrame`, `spawn` or by-value `spawn`
(Spec 1 §72; C4, C5), and no other request. Fragment: the reference instance, every realization
parameters. -/
theorem fail_step_ref {cfg cfg' : Config (refInterface ks L)} {c : Nat} {r : RefReq}
    {o : RefObs r} (h : KStep P cfg (.fail c r o) cfg') :
    (∃ pr ow ls, r = .kernel (.alloc pr ow ls)) ∨ (∃ i region dst, r = .issue i region dst) ∨
    (∃ ps ls, r = .kernel (.enter ps ls)) ∨ (∃ ps ls, r = .spawn ps ls) ∨
    (∃ ps ls vs, r = .spawnVal ps ls vs) := by
  rcases fail_step_origin h with hf | ⟨-, hk | hk⟩
  · rcases (refFail_iff (ks := ks)).1 hf with ⟨pr, ow, ls, e, -⟩ | ⟨i, region, dst, e, -⟩
    · exact .inl ⟨pr, ow, ls, e⟩
    · exact .inr (.inl ⟨i, region, dst, e⟩)
  · exact .inr (.inr (.inl (refKind_enter hk)))
  · rcases refKind_create hk with h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))

end Ern.ControlFlow
