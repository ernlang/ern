import Ern.ControlFlow.ScopeExit

/-!
# Structured control: the shape of a step, the steps of one context, classes and units

Exploratory formalization of block B2 of the control flow design text, sections B2.4.1 and B2.5
to B2.8.1, on any operation interface.

* `CtlShape`, `ResumeShape`, `OkShape`: the control steps, the resumptions and the successful steps
  of requests, rule by rule (B2.5 to B2.8.1).
* `TStep`: a step of the control state of one context; `sstep_thr`: a step of a configuration is a
  step of the context it names and leaves the other contexts unchanged.
* The steps leave the interface state or the other contexts unchanged (B2.8.1; B1.3.8); the trap
  is global, a request that is `reject` or not enabled blocks its context, a failure step leaves the
  continuation unchanged and a terminal request has no failure step (B2.4.1, B2.7.2); an item of a
  unit leaves a continuation only through the terminal request of the unit (B2.8.1 step 4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Shapes -/

/-- The focus after the closing of an activation, from what follows (B2.8.1): a completion after
`done`, the transfer after `going t cls`. -/
def ARes.after : ARes → SFocus I
  | .done => .ret
  | .going t cls => .xfer t cls

/-- The resumptions after the removal of an item of kind `kd` with what follows `res`, on the
continuation `k` under the item (B2.8.1, B2.5.1), rule by rule. -/
inductive ResumeShape (th : SThread I) : AKind → ARes → List (SKont I) → SThread I → Prop where
  | doneIter {b : SProg I} {k : List (SKont I)} :
      ResumeShape th .iter .done (.loop b :: k) { th with
        focus := .run b, kont := .act .iter [] th.fresh b :: .loop b :: k, fresh := th.fresh + 1 }
  | doneOther {kd : AKind} {k : List (SKont I)} : kd ≠ .iter →
      ResumeShape th kd .done k { th with focus := .ret, kont := k }
  | brk {cls : ExitClass} {b : SProg I} {k : List (SKont I)} :
      ResumeShape th .iter (.going .brk cls) (.loop b :: k) { th with focus := .ret, kont := k }
  | next {cls : ExitClass} {b : SProg I} {k : List (SKont I)} :
      ResumeShape th .iter (.going .next cls) (.loop b :: k) { th with
        focus := .run b, kont := .act .iter [] th.fresh b :: .loop b :: k, fresh := th.fresh + 1 }
  | named {n : Nat} {cls : ExitClass} {b : SProg I} {k : List (SKont I)} :
      ResumeShape th .iter (.going (.named n) cls) (.loop b :: k)
        { th with focus := .xfer (.named n) cls, kont := k }
  | blockHit {n : Nat} {cls : ExitClass} {k : List (SKont I)} :
      ResumeShape th (.block n) (.going (.named n) cls) k { th with focus := .ret, kont := k }
  | blockMiss {n : Nat} {t : Target} {cls : ExitClass} {k : List (SKont I)} : t ≠ .named n →
      ResumeShape th (.block n) (.going t cls) k { th with focus := .xfer t cls, kont := k }
  | unit {r : Nat} {t : Target} {cls : ExitClass} {k : List (SKont I)} :
      ResumeShape th (.unit r) (.going t cls) k { th with focus := .xfer t cls, kont := k }

/-- The control steps, rule by rule (B2.4 to B2.8.1). -/
inductive CtlShape (th : SThread I) : SThread I → Prop where
  | skip : th.focus = .run .skip → CtlShape th { th with focus := .ret }
  | seq {p q : SProg I} : th.focus = .run (.seq p q) →
      CtlShape th { th with focus := .run p, kont := .seq q :: th.kont }
  | ite {b : Env → Bool} {p q : SProg I} : th.focus = .run (.ite b p q) →
      CtlShape th { th with focus := .run (if b th.env then p else q) }
  | xfer {t : Target} {cls : ExitClass} : th.focus = .run (.xfer t cls) →
      CtlShape th { th with focus := .xfer t cls }
  | block {n : Nat} {b : SProg I} : th.focus = .run (.block n b) →
      CtlShape th { th with
          focus := .run b, kont := .act (.block n) [] th.fresh b :: th.kont,
          fresh := th.fresh + 1 }
  | loop {b : SProg I} : th.focus = .run (.loop b) →
      CtlShape th { th with
          focus := .run b, kont := .act .iter [] th.fresh b :: .loop b :: th.kont,
          fresh := th.fresh + 1 }
  | defer {f : DeferFilter} {a : SProg I} {k : List (SKont I)} : th.focus = .run (.defer f a) →
      register (f, a) th.kont = some k → CtlShape th { th with focus := .ret, kont := k }
  | retSeq {q : SProg I} {k : List (SKont I)} : th.focus = .ret → th.kont = .seq q :: k →
      CtlShape th { th with focus := .run q, kont := k }
  | retAct {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
      {k : List (SKont I)} : th.focus = .ret → th.kont = .act kd acts id bd :: k →
      CtlShape th { th with kont := .closing kd (selectActs .normal acts) .done id :: k }
  | retStart {kd : AKind} {a : SProg I} {rest : List (SProg I)} {res : ARes} {id : Nat}
      {k : List (SKont I)} : th.focus = .ret → th.kont = .closing kd (a :: rest) res id :: k →
      CtlShape th { th with
          focus := .run a,
          kont := .act .root [] th.fresh a :: .closing kd rest res id :: k, fresh := th.fresh + 1 }
  | retEnd {kd : AKind} {res : ARes} {id : Nat} {k : List (SKont I)} {th' : SThread I} :
      th.focus = .ret → th.kont = .closing kd [] res id :: k → (∀ r, kd ≠ .unit r) →
      ResumeShape th kd res k th' → CtlShape th th'
  | xferSeq {t : Target} {cls : ExitClass} {q : SProg I} {k : List (SKont I)} :
      th.focus = .xfer t cls → th.kont = .seq q :: k → CtlShape th { th with kont := k }
  | xferAct {t : Target} {cls : ExitClass} {kd : AKind} {acts : List (DeferFilter × SProg I)}
      {id : Nat} {bd : SProg I} {k : List (SKont I)} :
      th.focus = .xfer t cls → th.kont = .act kd acts id bd :: k → kd ≠ .root →
      CtlShape th { th with
          focus := .ret,
          kont := .closing kd (selectActs cls acts) (.going t cls) id :: k }

/-- A resumption that exists has one of the shapes of B2.8.1. -/
theorem resume_shape {th th' : SThread I} {kd : AKind} {res : ARes} {k : List (SKont I)}
    (h : resume th kd res k = some th') : ResumeShape th kd res k th' := by
  cases res with
  | done =>
    cases kd with
    | iter =>
      cases k with
      | nil => cases h
      | cons x k =>
        cases x with
        | loop b => cases h; exact .doneIter
        | seq _ => cases h
        | act _ _ _ _ => cases h
        | closing _ _ _ _ => cases h
    | block n => cases h; exact .doneOther (by intro h; cases h)
    | unit r => cases h; exact .doneOther (by intro h; cases h)
    | root => cases h; exact .doneOther (by intro h; cases h)
  | going t cls =>
    cases kd with
    | iter =>
      cases k with
      | nil => cases h
      | cons x k =>
        cases x with
        | loop b =>
          cases t with
          | brk => cases h; exact .brk
          | next => cases h; exact .next
          | named n => cases h; exact .named
        | seq _ => cases h
        | act _ _ _ _ => cases h
        | closing _ _ _ _ => cases h
    | block n =>
      by_cases ht : t = .named n
      · subst ht; simp only [resume, ↓reduceIte, Option.some.injEq] at h; subst h; exact .blockHit
      · simp only [resume, ht, ↓reduceIte, Option.some.injEq] at h; subst h; exact .blockMiss ht
    | unit r => cases h; exact .unit
    | root => cases h

/-- A control step that exists has one of the shapes of B2.4 to B2.8.1. -/
theorem ctlStep_shape {th th' : SThread I} (h : th.ctlStep = some th') : CtlShape th th' := by
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases focus with
  | run p =>
    cases p with
    | skip => cases h; exact .skip rfl
    | seq p q => cases h; exact .seq rfl
    | op _ _ _ _ => cases h
    | ite b p q => cases h; exact .ite rfl
    | loop b => cases h; exact .loop rfl
    | xfer t cls => cases h; exact .xfer rfl
    | block n b => cases h; exact .block rfl
    | scope _ _ _ _ => cases h
    | defer f a =>
      simp only [SThread.ctlStep] at h
      cases hr : register (f, a) kont with
      | none => rw [hr] at h; cases h
      | some k => rw [hr] at h; cases h; exact .defer rfl hr
  | ret =>
    cases kont with
    | nil => cases h
    | cons x k =>
      cases x with
      | seq q => cases h; exact .retSeq rfl rfl
      | loop _ => cases h
      | act kd acts id bd => cases h; exact .retAct rfl rfl
      | closing kd rest res id =>
        cases rest with
        | cons a rest => cases h; exact .retStart rfl rfl
        | nil =>
          cases kd with
          | unit r => cases h
          | root => exact .retEnd rfl rfl (by intro r h; cases h) (resume_shape h)
          | iter => exact .retEnd rfl rfl (by intro r h; cases h) (resume_shape h)
          | block n => exact .retEnd rfl rfl (by intro r h; cases h) (resume_shape h)
  | xfer t cls =>
    cases kont with
    | nil => cases h
    | cons x k =>
      cases x with
      | seq q => cases h; exact .xferSeq rfl rfl
      | loop _ => cases h
      | closing _ _ _ _ => cases h
      | act kd acts id bd =>
        cases kd with
        | root => cases h
        | iter => cases h; exact .xferAct rfl rfl (by intro h; cases h)
        | block n => cases h; exact .xferAct rfl rfl (by intro h; cases h)
        | unit r => cases h; exact .xferAct rfl rfl (by intro h; cases h)

/-- The successful steps of the request a control state is in front of, rule by rule
(B2.8.1). -/
inductive OkShape (S : ScopeOps I) (th : SThread I) (r : I.Req) (v : Nat) (st : I.State) :
    SThread I → Prop where
  | op {req : Env → ReqOf I .plain} {w : Env → Nat} {x : Option Nat} {h : SHandler I} :
      th.focus = .run (.op req w x h) → r = (req th.env).1 →
      OkShape S th r v st { th with focus := .ret, env := th.env.bind x v }
  | scope {a : ReqOf I .plain} {x : Nat} {h : SHandler I} {b : SProg I} :
      th.focus = .run (.scope a x h b) → r = a.1 →
      OkShape S th r v st { th with
          focus := .run b, env := th.env.set x (S.newRoot a.1 st),
          kont := .act (.unit (S.newRoot a.1 st)) [] th.fresh b :: th.kont, fresh := th.fresh + 1 }
  | free {u : Nat} {res : ARes} {id : Nat} {k : List (SKont I)} :
      th.focus = .ret → th.kont = .closing (.unit u) [] res id :: k → r = (S.freeReq u).1 →
      OkShape S th r v st { th with focus := res.after, kont := k }

/-- The successful step of the request in front of a control state has one of the shapes of
B2.8.1. -/
theorem sokStep_shape {S : ScopeOps I} {th : SThread I} {r : I.Req} {h : Option (SHandler I)}
    (hh : th.head S = .req r h) (v : Nat) (st : I.State) :
    OkShape S th r v st (th.okStep S v st) := by
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases trapped with
  | true => cases hh
  | false =>
  cases focus with
  | run p =>
    cases p with
    | op req w x h' => cases hh; exact .op rfl rfl
    | scope a x h' b => cases hh; exact .scope rfl rfl
    | skip => cases hh
    | seq _ _ => cases hh
    | ite _ _ _ => cases hh
    | loop _ => cases hh
    | xfer _ _ => cases hh
    | block _ _ => cases hh
    | defer _ _ => cases hh
  | ret =>
    cases kont with
    | nil => cases hh
    | cons x k =>
      cases x with
      | seq _ => cases hh
      | loop _ => cases hh
      | act _ _ _ _ => cases hh
      | closing kd rest res id =>
        cases kd with
        | unit u =>
          cases rest with
          | cons _ _ => cases hh
          | nil =>
            cases hh
            cases res with
            | done =>
              exact OkShape.free (th := ⟨.ret, .closing (.unit u) [] .done id :: k, env, false, fresh⟩)
                (res := .done) rfl rfl rfl
            | going t cls =>
              exact OkShape.free
                (th := ⟨.ret, .closing (.unit u) [] (.going t cls) id :: k, env, false, fresh⟩)
                (res := .going t cls) rfl rfl rfl
        | root => cases rest <;> cases hh
        | iter => cases rest <;> cases hh
        | block _ => cases rest <;> cases hh
  | xfer t cls =>
    cases kont with
    | nil => cases hh
    | cons x k =>
      cases x with
      | seq _ => cases hh
      | loop _ => cases hh
      | closing _ _ _ _ => cases hh
      | act kd _ _ _ => cases kd <;> cases hh

/-- A control state in front of a request with a failure handling runs an operation or opens a
scope with that handling (B2.8.1). -/
theorem head_handler {S : ScopeOps I} {th : SThread I} {r : I.Req} {h : SHandler I}
    (hh : th.head S = .req r (some h)) :
    th.trapped = false ∧
      ((∃ req w x, th.focus = .run (.op req w x h) ∧ r = (req th.env).1) ∨
        ∃ a x b, th.focus = .run (.scope a x h b) ∧ r = a.1) := by
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases trapped with
  | true => cases hh
  | false =>
  refine ⟨rfl, ?_⟩
  cases focus with
  | run p =>
    cases p with
    | op req w x h' => cases hh; exact .inl ⟨req, w, x, rfl, rfl⟩
    | scope a x h' b => cases hh; exact .inr ⟨a, x, b, rfl, rfl⟩
    | skip => cases hh
    | seq _ _ => cases hh
    | ite _ _ _ => cases hh
    | loop _ => cases hh
    | xfer _ _ => cases hh
    | block _ _ => cases hh
    | defer _ _ => cases hh
  | ret =>
    cases kont with
    | nil => cases hh
    | cons x k =>
      cases x with
      | seq _ => cases hh
      | loop _ => cases hh
      | act _ _ _ _ => cases hh
      | closing kd rest _ _ => cases kd <;> cases rest <;> cases hh
  | xfer t cls =>
    cases kont with
    | nil => cases hh
    | cons x k =>
      cases x with
      | seq _ => cases hh
      | loop _ => cases hh
      | closing _ _ _ _ => cases hh
      | act kd _ _ _ => cases kd <;> cases hh

/-! ## The steps of one context -/

/-- A step of the control state of context `c` (B1.3.8; B2.4 to B2.8.1): a control step; the
successful step of the request in front, for any observation, written value, observed value and
interface state; the failure handling of the request in front. -/
inductive TStep (S : ScopeOps I) (c : Nat) : SThread I → StepLabel I → SThread I → Prop where
  | ctl {th th' : SThread I} : th.head S = .ctl → th.ctlStep = some th' →
      TStep S c th (.ctl c) th'
  | op {th : SThread I} {r : I.Req} {h : Option (SHandler I)} (o : I.Obs r) (w v : Nat)
      (st : I.State) : th.head S = .req r h → TStep S c th (.op c r o w) (th.okStep S v st)
  | fail {th : SThread I} {r : I.Req} {h : SHandler I} (o : I.Obs r) :
      th.head S = .req r (some h) → TStep S c th (.fail c r o) (th.failStep h)

/-- The steps of the control state of one context along a run, with their labels. -/
inductive TRun (S : ScopeOps I) (c : Nat) : SThread I → List (StepLabel I × SThread I) →
    SThread I → Prop where
  | nil {th : SThread I} : TRun S c th [] th
  | cons {th th₁ th₂ : SThread I} {l : StepLabel I} {tr : List (StepLabel I × SThread I)} :
      TStep S c th l th₁ → TRun S c th₁ tr th₂ → TRun S c th ((l, th₁) :: tr) th₂

/-- **A step of a configuration is a step of the context it names** (B1.3.8): the control state
of that context takes a step of `TStep`; every other context keeps its control state. -/
theorem sstep_thr {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I} {c : Nat}
    {th : SThread I} (hs : SStep S cfg l cfg') (hth : cfg.thr c = some th) :
    ∃ th', cfg'.thr c = some th' ∧ (l.ctx = c → TStep S c th l th') ∧ (l.ctx ≠ c → th' = th) := by
  cases hs with
  | @ctl _ d th₀ th' _ hd hh hc hcfg =>
    subst hcfg
    by_cases hdc : d = c
    · subst hdc
      simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
      exact ⟨th', sget_sset_self (l := cfg.threads) hth, fun _ => .ctl hh hc, fun h => absurd rfl h⟩
    · refine ⟨th, ?_, fun h => absurd h hdc, fun _ => rfl⟩
      show sget c (sset d th' cfg.threads) = some th
      rw [sget_sset_ne (Ne.symm hdc)]; exact hth
  | @op _ d th₀ r h o st' w _ hd hh _ hw hcfg =>
    subst hcfg; subst hw
    by_cases hdc : d = c
    · subst hdc
      simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
      exact ⟨_, sget_sset_self (l := cfg.threads) hth, fun _ => .op o _ _ _ hh, fun h => absurd rfl h⟩
    · refine ⟨th, ?_, fun h => absurd h hdc, fun _ => rfl⟩
      show sget c (sset d _ cfg.threads) = some th
      rw [sget_sset_ne (Ne.symm hdc)]; exact hth
  | @fail _ d th₀ r h o _ hd hh _ hcfg =>
    subst hcfg
    by_cases hdc : d = c
    · subst hdc
      simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
      exact ⟨_, sget_sset_self (l := cfg.threads) hth, fun _ => .fail o hh, fun h => absurd rfl h⟩
    · refine ⟨th, ?_, fun h => absurd h hdc, fun _ => rfl⟩
      show sget c (sset d _ cfg.threads) = some th
      rw [sget_sset_ne (Ne.symm hdc)]; exact hth

/-- A context that has no control state before a step has none after it. -/
theorem sstep_thr_none {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I} {c : Nat}
    (hs : SStep S cfg l cfg') (hth : cfg.thr c = none) : cfg'.thr c = none := by
  have key : ∀ (d : Nat) (t : SThread I) (u : SThread I), cfg.thr d = some u →
      sget c (sset d t cfg.threads) = none := by
    intro d t u hd
    by_cases hdc : d = c
    · subst hdc; simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
    · rw [sget_sset_ne (Ne.symm hdc)]; exact hth
  cases hs with
  | ctl _ hd _ _ hcfg => subst hcfg; exact key _ _ _ hd
  | op _ hd _ _ _ hcfg => subst hcfg; exact key _ _ _ hd
  | fail _ hd _ _ hcfg => subst hcfg; exact key _ _ _ hd

/-- **The control of a context along a run of configurations** (B1.3.8): the steps of the run
named by `c` form a run of its control state, whatever the steps of the other contexts in
between. -/
theorem srun_thr {S : ScopeOps I} {c : Nat} :
    ∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)} {th : SThread I},
    SRun S cfg tr cfg' → cfg.thr c = some th →
    ∃ trc th', cfg'.thr c = some th' ∧ TRun S c th trc th' ∧
      trc.map (·.1) = (tr.map (·.1)).filter (fun l => l.ctx == c)
  | _, _, _, th, .nil, hth => ⟨[], th, hth, .nil, rfl⟩
  | _, _, _, th, .cons (l := l) (tr := tr) hs hr, hth => by
    obtain ⟨th₁, h₁, hc, hn⟩ := sstep_thr hs hth
    obtain ⟨trc, th', h', hrun, hmap⟩ := srun_thr hr h₁
    by_cases hl : l.ctx = c
    · refine ⟨(l, th₁) :: trc, th', h', .cons (hc hl) hrun, ?_⟩
      have hb : (l.ctx == c) = true := beq_iff_eq.2 hl
      show l :: trc.map (·.1) = (l :: tr.map (·.1)).filter (fun l : StepLabel I => l.ctx == c)
      rw [List.filter_cons_of_pos (p := fun l : StepLabel I => l.ctx == c) (a := l) hb, hmap]
    · rw [hn hl] at hrun
      refine ⟨trc, th', h', hrun, ?_⟩
      have hb : ¬ (l.ctx == c) = true := fun h => hl (beq_iff_eq.1 h)
      show trc.map (·.1) = (l :: tr.map (·.1)).filter (fun l : StepLabel I => l.ctx == c)
      rw [List.filter_cons_of_neg (p := fun l : StepLabel I => l.ctx == c) (a := l) hb, hmap]

end Ern.ControlFlow
