import Ern.ControlFlow.EvalInterface
import Ern.ControlFlow.EvalMachine

/-!
# Evaluation model: enriched executions and their projection

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.1 and
B1.4.1.3. The design text is not normative; the frozen specifications prevail.

* `evalInit`, `EPreExec` (B1.4.1.1): the initial configuration `(Q, S_C, V, L)` of a program and
  the runs with results from it, for every result function.
* `eprojLabels`, `eproj_lrun` (B1.4.1.3): the projection of an enriched run forgets the logical
  store, the operands and the results; it is a run `LRun` of the reference machine with the labels
  of the operation steps.
* `evalStep_classes_ref`: each class of the enriched instance projects onto the class of the
  reference instance, the type contracts aside.
* `rmw_no_common_request` (B1.4.7): the request of the reference instance that an RMW step
  projects onto depends on the value the step observes; no configuration of the control
  infrastructure presents it before the step.
* `ECtxInv`, `estep_ectxInv` (B1.1.3; C4): the contexts that have a control state are those of
  `S_C`; the identity of a created context is fresh.
* `estep_other_ref`, `erun_other_ref`, `etrapped_stays` (B1.4.1.1, B1.2.8).

The statements hold for every result function.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}

/-! ## Enriched pre-executions (B1.4.1.1) -/

/-- The initial configuration `(Q, S_C, V, L)` of a program on the enriched instance (B1.4.1.1):
the initial state of Spec 1 §47 as a single-context state, with empty registries (C3, C12; Spec 1
§46), an initial logical store, and the program run by the initial context. -/
def evalInit (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) :
    Config (evalInterface ks L K T D) :=
  Config.init (I := evalInterface ks L K T D) ((SC.ofS3 (S3.init statics), [], []), V₀) 0 p

/-- An enriched pre-execution (B1.1.8, B1.4.1.1): a run with results from the initial configuration
of a program. -/
def EPreExec (P : RealParams (evalInterface ks L K T D)) (R : ResultFn (evalInterface ks L K T D))
    (pol : TrapPolicy) (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D))
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)))
    (cfg : Config (evalInterface ks L K T D)) : Prop :=
  ERun P R pol (evalInit ks L K T D statics V₀ p) tr cfg

/-! ## Projection onto the reference machine (B1.4.1.3) -/

/-- The label of the reference machine of an operation step of the enriched instance (B1.4.1.3);
a control step has none. -/
def eLabelOf : StepLabel (evalInterface ks L K T D) → Option Label
  | .op c r o _ => some (eLabel r c o)
  | .ctl _ => none
  | .fail _ _ _ => none

/-- The projection of an enriched run (B1.4.1.3): the labels of its operation steps. -/
def eprojLabels
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))) :
    List Label :=
  tr.filterMap fun x => eLabelOf x.1

/-- **B1.4.1.3**: the projection of an enriched run is a run of the reference machine,
`LRun ks L`, between the inherited states, with the labels of its operation steps. The projection
sees only the inherited transitions: it forgets the logical store, the operands and the results.
It does not depend on the realization parameters, on the result function nor on the policy.
Fragment: every run, from every configuration, hence every enriched pre-execution. -/
theorem eproj_lrun {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : LRun ks L cfg.st.1 (eprojLabels tr) cfg'.st.1 := by
  induction h with
  | nil => exact .nil
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      rw [← e]; exact ih
    | op c r o w => exact .cons hs.2.op_state.2.1 ih

/-- B1.4.1.3: every operation step of an enriched run is, on the inherited states, a successful
step of the reference instance of the control infrastructure for the projected request and
observation. -/
theorem estep_ref_step {cfg cfg' : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq}
    {o : EObs ks K r} (h : EStep P R cfg (.op c r o w) cfg') :
    (refInterface ks L).step (r.toRef o) c (r.toRefObs o) cfg.st.1 cfg'.st.1 :=
  evalStep_ref h.op_state

/-- B1.4.1.2, B1.4.1.3: the classes of the enriched instance project onto those of the reference
instance: a successful step, a `fail` and a legal wait are a successful step, a `fail` and a legal
wait of the projected request; a `reject` is a `reject` of the projected request or a failed type
contract (Spec 1 §66.3, §67.3). -/
theorem evalStep_classes_ref (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) :
    ((∃ st', (evalInterface ks L K T D).step r c o st st') →
      ∃ s', (refInterface ks L).step (r.toRef o) c (r.toRefObs o) st.1 s') ∧
    ((evalInterface ks L K T D).fail r c o st →
      (refInterface ks L).fail (r.toRef o) c (r.toRefObs o) st.1) ∧
    ((evalInterface ks L K T D).reject r c o st →
      (refInterface ks L).reject (r.toRef o) c (r.toRefObs o) st.1 ∨
        ¬ T.Permits r c st.1 st.2) ∧
    ((evalInterface ks L K T D).notEnabled r c o st →
      (refInterface ks L).notEnabled (r.toRef o) c (r.toRefObs o) st.1) :=
  ⟨fun ⟨st', h⟩ => ⟨st'.1, evalStep_ref h⟩, fun h => h.2, fun h => h.elim .inr .inl, fun h => h.2⟩

/-- **B1.4.7**: the request of the reference instance that the step of an RMW projects onto
carries the value the step observes (C39). Two steps of one RMW request that observe different
values project onto different requests, and no configuration of the control infrastructure on the
reference instance has, for one context, a step for each: a context presents one request
(`kstep_same_req`). An enriched execution with an RMW therefore has no projection, configuration
by configuration, onto an execution of the control infrastructure on the reference instance.
Fragment: every RMW request, every pair of observations with different values. -/
theorem rmw_no_common_request {PM : RealParams (refInterface ks L)}
    {cfgM cfg₁ cfg₂ : Config (refInterface ks L)} {c w₁ w₂ a l : Nat} {ord : MemOrder}
    {f : Nat → Nat} (v v' : EObs ks K (.rmw a l ord f)) (hne : v.1 ≠ v'.1)
    (h₁ : KStep PM cfgM
      (.op c ((EReq.rmw a l ord f).toRef v) ((EReq.rmw a l ord f).toRefObs v) w₁) cfg₁)
    (h₂ : KStep PM cfgM
      (.op c ((EReq.rmw a l ord f).toRef v') ((EReq.rmw a l ord f).toRefObs v') w₂) cfg₂) :
    False := by
  have h := kstep_same_req h₁ h₂ rfl
  simp only [StepLabel.reqObs, Option.map_some, Option.some.injEq] at h
  have e : RefReq.writeShared a [l] (some ord) (.rmw v.1) =
      RefReq.writeShared a [l] (some ord) (.rmw v'.1) := h
  injection e with _ _ _ e
  injection e with e
  exact hne e

/-! ## Contexts and frames (B1.1.3; C4) -/

/-- The correspondence between control states and `S_C` (B1.1.3) on the enriched instance: the
contexts that have a control state are those of the context list; the entered `frame`s of a live
context are the frames of its local stack other than its initial frame. -/
structure ECtxInv (cfg : Config (evalInterface ks L K T D)) : Prop where
  ctxs : ∀ c, (cfg.thr c).isSome = true ↔ c < cfg.st.1.1.C.length
  frames : ∀ c th, cfg.thr c = some th → cfg.st.1.1.Live c →
    openFrames th.kont + 1 = (cfg.st.1.1.stk c).length

/-- The initial configuration satisfies `ECtxInv` (Spec 1 §47; C3). -/
theorem ectxInv_init (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) :
    ECtxInv (evalInit ks L K T D statics V₀ p) where
  ctxs c := by
    show (getT c [(0, _)]).isSome = true ↔ c < 1
    by_cases hc : c = 0
    · subst hc; simp [getT]
    · have : ¬ 0 = c := fun e => hc e.symm
      simp only [getT, this, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
  frames c th hth _ := by
    have hth' : getT c [((0 : Nat),
        (⟨.run p, [], Env.empty, false⟩ : Thread (evalInterface ks L K T D)))] = some th := hth
    by_cases hc : c = 0
    · subst hc
      simp only [getT, ↓reduceIte, Option.some.injEq] at hth'
      subst hth'
      rfl
    · have : ¬ 0 = c := fun e => hc e.symm
      simp [getT, this] at hth'

/-- `ECtxInv` after the successful step of a request that creates no context. -/
theorem ectxInv_afterRes {cfg : Config (evalInterface ks L K T D)} {c : Nat}
    {th : Thread (evalInterface ks L K T D)} {st' : EState} {res : Res}
    (hi : ECtxInv cfg) (hth : cfg.thr c = some th) (hch : th.child = none)
    (hlen : st'.1.1.C.length = cfg.st.1.1.C.length)
    (hothers : ∀ d, d ≠ c → d < cfg.st.1.1.C.length → st'.1.1.stk d = cfg.st.1.1.stk d)
    (hback : ∀ d, d < cfg.st.1.1.C.length → st'.1.1.Live d → cfg.st.1.1.Live d)
    (hself : st'.1.1.Live c → openFrames (th.resStep res).kont + 1 = (st'.1.1.stk c).length) :
    ECtxInv (cfg.afterRes c th st' res) := by
  have hthr : ∀ d, (cfg.afterRes c th st' res).thr d =
      getT d (setT c (th.resStep res) cfg.threads) := by
    intro d; unfold Config.thr Config.afterRes; rw [hch]; rfl
  refine ⟨fun d => ?_, fun d u hu hl => ?_⟩
  · rw [hthr, getT_setT_isSome]
    show _ ↔ d < st'.1.1.C.length
    rw [hlen]; exact hi.ctxs d
  · rw [hthr] at hu
    have hl' : st'.1.1.Live d := hl
    show _ = (st'.1.1.stk d).length
    by_cases hd : d = c
    · subst hd
      have e := Option.some.inj (hu.symm.trans (getT_setT_self hth))
      subst e
      exact hself hl'
    · have hu' : cfg.thr d = some u := (getT_setT_ne hd _).symm.trans hu
      have hlt : d < cfg.st.1.1.C.length := (hi.ctxs d).1 (by rw [hu']; rfl)
      rw [hothers d hd hlt]
      exact hi.frames d u hu' (hback d hlt hl')

/-- B1.1.3; C4: every step with results on the enriched instance keeps `ECtxInv`. In particular a
context creation gives the created context an identity that no control state has: the length of
the context list. -/
theorem estep_ectxInv {cfg cfg' : Config (evalInterface ks L K T D)}
    {l : StepLabel (evalInterface ks L K T D)} (h : EStep P R cfg l cfg') (hi : ECtxInv cfg) :
    ECtxInv cfg' := by
  have same : ∀ {c : Nat} {th t : Thread (evalInterface ks L K T D)}, cfg.thr c = some th →
      openFrames t.kont = openFrames th.kont → ECtxInv (cfg.setThr c t) := by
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
    have hstep' : LStep ks L (eLabel r c o) cfg.st.1 st'.1 := hstep.2.1
    have hkind : labelKind (eLabel r c o) = eKind r :=
      (labelKind_refLabel _ c _).trans (refKind_toRef r o)
    have hreq : (eLabel r c o).requester = c := refLabel_requester _ c _
    obtain ⟨hothers, hlen, hplain, henter, hexit, hcreate⟩ := lstep_stk hstep'
    rw [hreq] at hothers hplain henter hexit hcreate
    have hc_lt : c < cfg.st.1.1.C.length := (hi.ctxs c).1 (by rw [hth]; rfl)
    have hback : ∀ d, d < cfg.st.1.1.C.length → st'.1.1.Live d → cfg.st.1.1.Live d :=
      fun d hd hl => live_before hstep' hd hl
    have hres := resStep_openFrames th (R r c o cfg.st st') 0 0
    rcases okStep_shape hhead 0 0 with
      ⟨hk, hch, hof⟩ | ⟨hk, hch, hof⟩ | ⟨hk, ⟨u, hch, hu0⟩, hof⟩ | ⟨rfl, hch, hof⟩ |
      ⟨rfl, hch, hof⟩
    · have hk' : labelKind (eLabel r c o) = .plain := hkind.trans hk
      refine ectxInv_afterRes hi hth hch (hlen (by rw [hk']; simp)) hothers hback fun hl => ?_
      rw [hres, hof, hplain hk']
      exact hi.frames c th hth (hback c hc_lt hl)
    · have hk' : labelKind (eLabel r c o) = .enter := hkind.trans hk
      refine ectxInv_afterRes hi hth hch (hlen (by rw [hk']; simp)) hothers hback fun hl => ?_
      rw [hres, hof, henter hk', ← hi.frames c th hth (hback c hc_lt hl)]
    · have hk' : labelKind (eLabel r c o) = .create := hkind.trans hk
      obtain ⟨hlen', hself, hnew⟩ := hcreate hk'
      have hthr : ∀ d, (cfg.afterRes c th st' (R r c o cfg.st st')).thr d =
          getT d ((cfg.st.1.1.C.length, u) ::
            setT c (th.resStep (R r c o cfg.st st')) cfg.threads) := by
        intro d; unfold Config.thr Config.afterRes; rw [hch]; rfl
      refine ⟨fun d => ?_, fun d v hv hl => ?_⟩
      · rw [hthr]
        show _ ↔ d < st'.1.1.C.length
        rw [hlen']
        by_cases hd : cfg.st.1.1.C.length = d
        · simp only [getT, hd, ↓reduceIte, Option.isSome_some, true_iff]; omega
        · simp only [getT, hd, ↓reduceIte, getT_setT_isSome]
          rw [show (getT d cfg.threads).isSome = (cfg.thr d).isSome from rfl, hi.ctxs d]
          exact ⟨fun h => Nat.lt_succ_of_lt h, fun h => by omega⟩
      · rw [hthr] at hv
        have hl' : st'.1.1.Live d := hl
        show _ = (st'.1.1.stk d).length
        by_cases hd : cfg.st.1.1.C.length = d
        · simp only [getT, hd, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          rw [hu0, ← hd, hnew]
        · simp only [getT, hd, ↓reduceIte] at hv
          by_cases hdc : d = c
          · subst hdc
            have e := Option.some.inj (hv.symm.trans (getT_setT_self hth))
            subst e
            rw [hres, hof, hself]
            exact hi.frames d th hth (hback d hc_lt hl')
          · have hv' : cfg.thr d = some v := (getT_setT_ne hdc _).symm.trans hv
            have hlt : d < cfg.st.1.1.C.length := (hi.ctxs d).1 (by rw [hv']; rfl)
            rw [hothers d hdc hlt]
            exact hi.frames d v hv' (hback d hlt hl')
    · refine ectxInv_afterRes hi hth hch (hlen (by rw [hkind]; exact fun e => by cases e))
        hothers hback fun hl => ?_
      have h1 := hi.frames c th hth (hback c hc_lt hl)
      have h2 := hexit hkind
      omega
    · refine ectxInv_afterRes hi hth hch (hlen (by rw [hkind]; exact fun e => by cases e))
        hothers hback fun hl => ?_
      exact absurd hl (terminate_not_live hstep')

/-- A run with results on the enriched instance keeps `ECtxInv`. -/
theorem erun_ectxInv {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) : ECtxInv cfg' := by
  induction h with
  | nil => exact hi
  | cons hs _ ih => exact ih (estep_ectxInv hs.2 hi)

/-- **B1.1.3**: in every configuration of an enriched pre-execution, the contexts that have a
control state are exactly those of `S_C`, and the number of entered `frame`s of a live context is
the height of its local stack minus one. No scope model is assumed. Fragment: enriched
pre-executions, every realization parameters, every result function, both readings of the scope
of a trap. -/
theorem epreExec_ectxInv {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
    {p : Prog (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    {cfg : Config (evalInterface ks L K T D)} (h : EPreExec P R pol statics V₀ p tr cfg) :
    ECtxInv cfg :=
  erun_ectxInv h (ectxInv_init statics V₀ p)

/-! ## Steps of other contexts (B1.4.1.1; C4) -/

/-- **B1.4.1.1 on the enriched instance**: in a configuration satisfying `ECtxInv`, hence in every
configuration of an enriched pre-execution, a step of another context changes neither the control
state nor the environment of a context: the identity of a created context is not that of an
existing one (C4). Fragment: the enriched instance, every realization parameters, every result
function; the statement does not read the policy. -/
theorem estep_other_ref {cfg cfg' : Config (evalInterface ks L K T D)}
    {l : StepLabel (evalInterface ks L K T D)} (h : EStep P R cfg l cfg') (hi : ECtxInv cfg)
    {d : Nat} {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (hd : d ≠ l.ctx) : cfg'.thr d = some th :=
  (estep_other h hd fun _ _ _ _ _ _ =>
    Nat.ne_of_gt ((hi.ctxs d).1 (by rw [hth]; rfl))).trans hth

/-- **C4 on the enriched instance**: the successful step of a context creation gives the created
context the identity `|C|` of the source state: no context has a control state under it before
the step, and it has one after. Fragment: configurations satisfying `ECtxInv`. -/
theorem create_fresh {cfg cfg' : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq}
    {o : EObs ks K r} (h : EStep P R cfg (.op c r o w) cfg') (hi : ECtxInv cfg)
    (hk : eKind r = .create) :
    cfg.thr cfg.st.1.1.C.length = none ∧ (cfg'.thr cfg.st.1.1.C.length).isSome = true := by
  have hi' := estep_ectxInv h hi
  have hstep : LStep ks L (eLabel r c o) cfg.st.1 cfg'.st.1 := h.op_state.2.1
  have hkind : labelKind (eLabel r c o) = .create :=
    ((labelKind_refLabel _ c _).trans (refKind_toRef r o)).trans hk
  obtain ⟨hlen, -, -⟩ := (lstep_stk hstep).2.2.2.2.2 hkind
  refine ⟨?_, (hi'.ctxs _).2 (by rw [hlen]; omega)⟩
  cases hn : cfg.thr cfg.st.1.1.C.length with
  | none => rfl
  | some u =>
    have := (hi.ctxs cfg.st.1.1.C.length).1 (by rw [hn]; rfl)
    omega

/-- **B1.4.1.1**: along a run with results from a configuration satisfying `ECtxInv`, a context
that takes no step keeps its control state, whatever the other contexts do; hence it stays in front
of the same request, while the class of this request may change. Fragment: the enriched instance,
both readings of the scope of a trap. -/
theorem erun_other_ref {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) {d : Nat}
    {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (hno : ∀ x ∈ tr, x.1.ctx ≠ d) : cfg'.thr d = some th := by
  induction h with
  | nil => exact hth
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    have hne : d ≠ l.ctx := fun e => hno (l, cfg₁) List.mem_cons_self e.symm
    exact ih (estep_ectxInv hs.2 hi) (estep_other_ref hs.2 hi hth hne)
      fun x hx => hno x (List.mem_cons_of_mem _ hx)

/-! ## After a trap (B1.2.8; C7) -/

/-- B1.2.8; C7: along a run with results from a configuration satisfying `ECtxInv` in which
context `d` has trapped, `d` takes no step, keeps its control state, and keeps its lifecycle state
in `S_C` (`lstep_life`): only `terminate` requested by `d` would change it. Fragment: the enriched
instance, every result function, both readings of the scope of a trap. -/
theorem etrapped_stays {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) {d : Nat}
    {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (ht : th.trapped = true) :
    (∀ x ∈ tr, x.1.ctx ≠ d) ∧ cfg'.thr d = some th ∧
      lifeOf cfg'.st.1.1 d = lifeOf cfg.st.1.1 d := by
  induction h with
  | nil => exact ⟨fun _ hx => (by cases hx), hth, rfl⟩
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    have hne : l.ctx ≠ d := fun e =>
      etrapped_no_step hs.2 ⟨th, e ▸ hth, head_trapped_iff.2 ht⟩
    have hlt : d < cfg.st.1.1.C.length := (hi.ctxs d).1 (by rw [hth]; rfl)
    have hth₁ : cfg₁.thr d = some th := estep_other_ref hs.2 hi hth fun e => hne e.symm
    have hlife : lifeOf cfg₁.st.1.1 d = lifeOf cfg.st.1.1 d := by
      cases l with
      | ctl c => rw [estep_ctl_state hs.2 id]
      | fail c r o => rw [estep_ctl_state hs.2 id]
      | op c r o w =>
        have hstep : LStep ks L (eLabel r c o) cfg.st.1 cfg₁.st.1 := hs.2.op_state.2.1
        rcases (lstep_life hstep d).2.1 hlt with e | ⟨e, -⟩
        · exact e
        · have := congrArg Label.requester e
          rw [show (eLabel r c o).requester = c from refLabel_requester _ c _] at this
          exact absurd this hne
    obtain ⟨h1, h2, h3⟩ := ih (estep_ectxInv hs.2 hi) hth₁
    refine ⟨fun x hx => ?_, h2, h3.trans hlife⟩
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact hne
    · exact h1 x hx

end Ern.ControlFlow
