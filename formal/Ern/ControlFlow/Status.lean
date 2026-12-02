import Ern.ControlFlow.Scope

/-!
# Control flow: the status of a context and configurations without a step

Exploratory formalization of the design text of the control flow specification, sections B1.2.1,
B1.2.5, B1.2.8, B1.3.1, B1.3.3 and B1.3.9.

* The status of a context (B1.2.5): in front of a control construct, in front of a request,
  finished, trapped. The absence of a successful step does not make a context terminal or waiting:
  a pending request of class `reject` (`PendingReject`) and a legal wait (`LegalWait`) are told
  apart.
* The scope of a trap (B1.2.8): what holds under both readings, and what each reading gives.
* Three predicates on a configuration, not to be confused (B1.3.9): no step under the policy
  (`NoStep`); stopped by the policy (`TrapPolicy.Halts`); deadlock (`Deadlock`). They are defined
  on a closed model: no context comes from outside (C10). A deadlock is neither a termination nor
  a further behavior.

A class is fixed only at a fixed observation (B1.2.4). The two statuses of a blocked context
quantify over every observation: its pending request is `reject`, or is not enabled, whatever
observation is supplied.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface} {P : RealParams I}

/-! ## The status of a context (B1.2.5) -/

/-- Context `c` is in front of the request `r` (B1.2.5). -/
def Config.Fronts (cfg : Config I) (c : Nat) (r : I.Req) : Prop :=
  ∃ th h, cfg.thr c = some th ∧ th.head = .req r h

/-- Context `c` has finished (B1.2.1). -/
def Config.Finished (cfg : Config I) (c : Nat) : Prop :=
  ∃ th, cfg.thr c = some th ∧ th.head = .finished

/-- Context `c` has trapped (B1.2.8). -/
def Config.Trapped (cfg : Config I) (c : Nat) : Prop :=
  ∃ th, cfg.thr c = some th ∧ th.head = .trapped

/-- The pending request of context `c` is of class `reject` (B1.2.5), whatever observation is
supplied: the context is neither waiting nor finished. -/
def Config.PendingReject (cfg : Config I) (c : Nat) : Prop :=
  ∃ r, cfg.Fronts c r ∧ ∀ o, I.reject r c o cfg.st

/-- Context `c` waits legally (B1.3.1): its pending request is legal and not enabled, whatever
observation is supplied. -/
def Config.LegalWait (cfg : Config I) (c : Nat) : Prop :=
  ∃ r, cfg.Fronts c r ∧ ∀ o, I.notEnabled r c o cfg.st

/-- The head of a control state is `trapped` exactly when the context has trapped. -/
theorem head_trapped_iff {th : Thread I} : th.head = .trapped ↔ th.trapped = true := by
  obtain ⟨f, k, env, tr⟩ := th
  cases tr with
  | true => simp [Thread.head]
  | false =>
    cases f with
    | run p => cases p <;> simp [Thread.head]
    | ret =>
      cases k with
      | nil => simp [Thread.head]
      | cons x k => cases x <;> simp [Thread.head]
    | xfer t =>
      cases k with
      | nil => simp [Thread.head]
      | cons x k => cases x <;> simp [Thread.head]

/-- A request without a failure handling is the frame-exit request or the context-end request
(B1.2.3; C7). -/
theorem head_no_handler {th : Thread I} {r : I.Req} (h : th.head = .req r none) :
    r = I.exitReq ∨ r = I.finishReq := by
  obtain ⟨f, k, env, tr⟩ := th
  cases tr with
  | true => simp [Thread.head] at h
  | false =>
    cases f with
    | run p => cases p <;> simp [Thread.head] at h
    | ret =>
      cases k with
      | nil => simp [Thread.head] at h
      | cons x k => cases x <;> simp [Thread.head] at h <;> simp [h]
    | xfer t =>
      cases k with
      | nil => simp [Thread.head] at h
      | cons x k => cases x <;> simp [Thread.head] at h <;> simp [h]

/-- **B1.2.5**: a control state that satisfies the second form rule has exactly one status: in
front of a control construct, in front of a request, finished, trapped. In front of a request, the
request has exactly one of the four classes at a fixed observation (`RealParams.classes`).
Fragment: every interface. -/
theorem head_status {th : Thread I} (hs : th.scoped = true) :
    ExactlyOne4 (th.head = .ctl) (∃ r h, th.head = .req r h) (th.head = .finished)
      (th.head = .trapped) := by
  have hu := scoped_head hs
  cases hh : th.head with
  | ctl =>
    refine .inl ⟨rfl, ?_, ?_, ?_⟩
    · rintro ⟨_, _, h⟩; cases h
    · intro h; cases h
    · intro h; cases h
  | req r h =>
    refine .inr (.inl ⟨?_, ⟨r, h, rfl⟩, ?_, ?_⟩)
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | finished =>
    refine .inr (.inr (.inl ⟨?_, ?_, rfl, ?_⟩))
    · intro h; cases h
    · rintro ⟨_, _, h⟩; cases h
    · intro h; cases h
  | trapped =>
    refine .inr (.inr (.inr ⟨?_, ?_, ?_, rfl⟩))
    · intro h; cases h
    · rintro ⟨_, _, h⟩; cases h
    · intro h; cases h
  | unresolved => exact absurd hh hu

/-- What a kernel step says of the control state of its context: the context is in front of a
control construct, or in front of the request of the step, of class `ok` or `fail`. -/
theorem KStep.head {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    {th : Thread I} (hth : cfg.thr l.ctx = some th) :
    (th.head = .ctl ∧ l = .ctl l.ctx) ∨
    (∃ r hh, ∃ o : I.Obs r, ∃ w, th.head = .req r hh ∧ l = .op l.ctx r o w ∧
      P.Ok r l.ctx o cfg.st) ∨
    (∃ r hh, ∃ o : I.Obs r, th.head = .req r (some hh) ∧ l = .fail l.ctx r o ∧
      P.Fail r l.ctx o cfg.st) := by
  cases h with
  | ctl hth' hh _ => cases hth'.symm.trans hth; exact .inl ⟨hh, rfl⟩
  | op hth' hh hs hp _ _ =>
    cases hth'.symm.trans hth
    exact .inr (.inl ⟨_, _, _, _, hh, rfl, ⟨_, hs⟩, hp⟩)
  | fail hth' hh hf _ =>
    cases hth'.symm.trans hth
    exact .inr (.inr ⟨_, _, _, hh, rfl, hf⟩)

/-- **B1.2.8**: a trapped context has no kernel step, hence no step under either reading of the
scope of a trap. Fragment: every interface. -/
theorem trapped_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (ht : cfg.Trapped l.ctx) : False := by
  obtain ⟨th, hth, hh⟩ := ht
  rcases h.head hth with ⟨e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;>
    (rw [hh] at e; cases e)

/-- A finished context has no kernel step. -/
theorem finished_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hf : cfg.Finished l.ctx) : False := by
  obtain ⟨th, hth, hh⟩ := hf
  rcases h.head hth with ⟨e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;>
    (rw [hh] at e; cases e)

/-- **B1.3.1; C8, C16**: a context that waits legally has no kernel step, hence no step under
either reading of the scope of a trap. Fragment: every interface. -/
theorem legalWait_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hw : cfg.LegalWait l.ctx) : False := by
  obtain ⟨r, ⟨th, hh', hth, hh⟩, hn⟩ := hw
  rcases h.head hth with ⟨e, -⟩ | ⟨r', _, o, _, e, -, hok⟩ | ⟨r', _, o, e, -, hfail⟩
  · rw [hh] at e; cases e
  · rw [hh] at e; cases e
    exact (P.notEnabled_not_ok_fail (hn o)).1 hok
  · rw [hh] at e; cases e
    exact (P.notEnabled_not_ok_fail (hn o)).2 hfail

/-- B1.2.5: a context whose pending request is of class `reject` has no kernel step. Fragment:
every interface. -/
theorem pendingReject_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hw : cfg.PendingReject l.ctx) : False := by
  obtain ⟨r, ⟨th, hh', hth, hh⟩, hn⟩ := hw
  rcases h.head hth with ⟨e, -⟩ | ⟨r', _, o, _, e, -, hok⟩ | ⟨r', _, o, e, -, hfail⟩
  · rw [hh] at e; cases e
  · rw [hh] at e; cases e
    exact (P.reject_not_ok_fail (hn o)).1 hok
  · rw [hh] at e; cases e
    exact (P.reject_not_ok_fail (hn o)).2 hfail

section Regular

variable [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)]

/-- A context in front of a request and without a kernel step is blocked at every observation:
its request is `reject` or not enabled. This needs the frame-exit and context-end requests to have
no `fail` class (`OpInterface.Regular`). -/
theorem blocked_of_no_kstep (hreg : I.Regular) {cfg : Config I} {c : Nat} {th : Thread I}
    {r : I.Req} {h : Option (Handler I)} (hth : cfg.thr c = some th) (hh : th.head = .req r h)
    (hno : ∀ l cfg', StepLabel.ctx l = c → ¬ KStep P cfg l cfg') (o : I.Obs r) :
    I.reject r c o cfg.st ∨ I.notEnabled r c o cfg.st := by
  rcases P.classes r c o cfg.st with ⟨hok, -⟩ | ⟨-, hf, -⟩ | ⟨-, -, hr, -⟩ | ⟨-, -, -, hn⟩
  · obtain ⟨⟨st', hs⟩, hp⟩ := hok
    exact absurd (KStep.op (P := P) hth hh hs hp rfl rfl) (hno _ _ rfl)
  · cases h with
    | some hd => exact absurd (KStep.fail (P := P) hth hh hf rfl) (hno _ _ rfl)
    | none =>
      rcases P.fail_origin hf with hfi | ⟨-, hk⟩
      · rcases head_no_handler hh with e | e
        · subst e; exact absurd hfi (hreg.exit_noFail c o cfg.st)
        · subst e; exact absurd hfi (hreg.finish_noFail c o cfg.st)
      · rcases head_no_handler hh with e | e
        · subst e; rw [I.exit_kind] at hk; rcases hk with hk | hk <;> cases hk
        · subst e; rw [I.finish_kind] at hk; rcases hk with hk | hk <;> cases hk
  · exact .inl hr
  · exact .inr hn

/-- **B1.2.5**: for a context that has a control state satisfying the second form rule, "no step"
is equivalent to: finished, trapped, pending request of class `reject`, legal wait, or stopped by
the policy. Fragment: interfaces satisfying `OpInterface.Regular`, decidable realization
parameters; both readings of the scope of a trap. -/
theorem noStepOf_iff (hreg : I.Regular) {pol : TrapPolicy} {cfg : Config I} {c : Nat}
    {th : Thread I} (hth : cfg.thr c = some th) (hs : th.scoped = true) :
    (∀ l cfg', StepLabel.ctx l = c → ¬ Step P pol cfg l cfg') ↔
      cfg.Finished c ∨ cfg.Trapped c ∨ cfg.PendingReject c ∨ cfg.LegalWait c ∨ pol.Halts cfg := by
  constructor
  · intro hno
    by_cases hhalt : pol.Halts cfg
    · exact .inr (.inr (.inr (.inr hhalt)))
    · have hno' : ∀ l cfg', StepLabel.ctx l = c → ¬ KStep P cfg l cfg' :=
        fun l cfg' hl hk => hno l cfg' hl ⟨hhalt, hk⟩
      rcases head_status hs with ⟨hc, -⟩ | ⟨-, ⟨r, h, hh⟩, -⟩ | ⟨-, -, hf, -⟩ | ⟨-, -, -, ht⟩
      · exact absurd (KStep.ctl (P := P) hth hc rfl) (hno' _ _ rfl)
      · have hb := blocked_of_no_kstep hreg hth hh hno'
        obtain ⟨o₀⟩ := hreg.obsInhabited r
        rcases hb o₀ with hr | hn
        · refine .inr (.inr (.inl ⟨r, ⟨th, h, hth, hh⟩, fun o => ?_⟩))
          rcases hb o with hr' | hn'
          · exact hr'
          · have hn₀ := hreg.notEnabled_obs r c o o₀ cfg.st hn'
            rcases I.classes r c o₀ cfg.st with ⟨-, -, x, -⟩ | ⟨-, -, x, -⟩ | ⟨-, -, -, x⟩ |
              ⟨-, -, x, -⟩
            · exact absurd hr x
            · exact absurd hr x
            · exact absurd hn₀ x
            · exact absurd hr x
        · exact .inr (.inr (.inr (.inl ⟨r, ⟨th, h, hth, hh⟩,
            fun o => hreg.notEnabled_obs r c o₀ o cfg.st hn⟩)))
      · exact .inl ⟨th, hth, hf⟩
      · exact .inr (.inl ⟨th, hth, ht⟩)
  · rintro (hf | ht | hr | hw | hh) l cfg' hl ⟨hnh, hk⟩
    · subst hl; exact finished_no_step hk hf
    · subst hl; exact trapped_no_step hk ht
    · subst hl; exact pendingReject_no_step hk hr
    · subst hl; exact legalWait_no_step hk hw
    · exact hnh hh

end Regular

/-! ## The scope of a trap (B1.2.8) -/

/-- **B1.2.8, reading `globalStop`**: a configuration where a context has trapped has no step.
This statement needs that reading. -/
theorem globalStop_no_step {cfg cfg' : Config I} {l : StepLabel I} (ht : cfg.SomeTrapped) :
    ¬ Step P .globalStop cfg l cfg' :=
  fun h => h.1 ⟨rfl, ht⟩

/-- **B1.2.8, reading `localStop`**: the steps are those of the kernel step relation; in
particular the steps of the contexts that have not trapped are unchanged. This statement needs
that reading. -/
theorem localStop_step_iff {cfg cfg' : Config I} {l : StepLabel I} :
    Step P .localStop cfg l cfg' ↔ KStep P cfg l cfg' :=
  ⟨fun h => h.2, fun h => ⟨not_halts_localStop cfg, h⟩⟩

/-- B1.2.8: under both readings, a step is a kernel step. -/
theorem Step.kstep {pol : TrapPolicy} {cfg cfg' : Config I} {l : StepLabel I}
    (h : Step P pol cfg l cfg') : KStep P cfg l cfg' := h.2

/-- B1.2.8: under both readings, the context of a step has not trapped, and the passage of a
context to a trap leaves the state of the interface unchanged. Fragment: every interface, every
policy. -/
theorem trap_passage {pol : TrapPolicy} {cfg cfg' : Config I} {l : StepLabel I}
    (h : Step P pol cfg l cfg') :
    ¬ cfg.Trapped l.ctx ∧ (cfg'.Trapped l.ctx → cfg'.st = cfg.st) := by
  refine ⟨fun ht => trapped_no_step h.2 ht, fun ht => ?_⟩
  cases l with
  | ctl c => exact kstep_ctl_state h.2 id
  | fail c r o => exact kstep_ctl_state h.2 id
  | op c r o w =>
    exfalso
    obtain ⟨th', hth', hh'⟩ := ht
    have hk := h.2
    cases hk with
    | @op _ _ th _ hh _ st' _ hth hhead _ _ _ e =>
      subst e
      have htr : th.trapped = false := by
        cases htr : th.trapped with
        | false => rfl
        | true => rw [head_trapped_iff.2 htr] at hhead; cases hhead
      have hok : (th.okStep (I.obsVal r o) (I.newCtx cfg.st)).trapped = false := by
        obtain ⟨f, k, env, tr⟩ := th
        cases f with
        | run p => cases p <;> exact htr
        | ret =>
          cases k with
          | nil => exact htr
          | cons x k => cases x <;> exact htr
        | xfer t =>
          cases k with
          | nil => exact htr
          | cons x k => cases x <;> exact htr
      have hget : getT c (setT c (th.okStep (I.obsVal r o) (I.newCtx cfg.st)) cfg.threads) =
          some (th.okStep (I.obsVal r o) (I.newCtx cfg.st)) := getT_setT_self hth
      unfold Config.thr Config.afterOk at hth'
      cases hc : th.child with
      | none =>
        rw [hc] at hth'
        simp only [Option.map_none, Option.toList_none, List.nil_append] at hth'
        rw [show StepLabel.ctx (StepLabel.op c r o w) = c from rfl, hget] at hth'
        cases hth'
        rw [head_trapped_iff, hok] at hh'; cases hh'
      | some u =>
        rw [hc] at hth'
        simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
          getT] at hth'
        by_cases hd : I.newCtx cfg.st = c
        · simp only [hd, show StepLabel.ctx (StepLabel.op c r o w) = c from rfl, ↓reduceIte,
            Option.some.injEq] at hth'
          subst hth'
          have hut := head_trapped_iff.1 hh'
          obtain ⟨f, k, env, tr⟩ := th
          cases f with
          | run p =>
            cases p with
            | spawn req hd' body x =>
              simp only [Thread.child, Option.some.injEq] at hc
              subst hc
              cases hut
            | _ => simp [Thread.child] at hc
          | ret => simp [Thread.child] at hc
          | xfer t => simp [Thread.child] at hc
        · simp only [show StepLabel.ctx (StepLabel.op c r o w) = c from rfl, hd, ↓reduceIte,
            hget, Option.some.injEq] at hth'
          subst hth'
          rw [head_trapped_iff, hok] at hh'; cases hh'

/-! ## Runs without context creation (B1.2.8) -/

/-- The step creates a context: an operation step of a context-creation request (C4, C5). -/
def StepLabel.IsCreate : StepLabel I → Prop
  | .op _ r _ _ => I.kind r = .create
  | _ => False

/-- No step of the run creates a context. -/
def NoCreate : List (StepLabel I × Config I) → Prop
  | [] => True
  | (l, _) :: tr => ¬ l.IsCreate ∧ NoCreate tr

/-- Replacing a control state keeps the listed contexts. -/
theorem setT_keys {c : Nat} {t : Thread I} :
    ∀ l : List (Nat × Thread I), (setT c t l).map (·.1) = l.map (·.1)
  | [] => rfl
  | (e, v) :: l => by
    by_cases he : e = c
    · simp [setT, he]
    · simp only [setT, he, ↓reduceIte, List.map_cons]
      rw [setT_keys l]

/-- A kernel step that creates no context keeps the listed contexts. -/
theorem kstep_keys {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hn : ¬ l.IsCreate) : cfg'.threads.map (·.1) = cfg.threads.map (·.1) := by
  cases h with
  | ctl _ _ e => subst e; exact setT_keys _
  | fail _ _ _ e => subst e; exact setT_keys _
  | @op _ c th r hh o st' w hth hhead _ _ _ e =>
    subst e
    unfold Config.afterOk
    cases hc : th.child with
    | none => simp [setT_keys]
    | some u => exact absurd (child_kind hhead (by rw [hc]; exact Option.some_ne_none _)) hn

/-- With one listed context, a step under one reading of the scope of a trap is a step under the
other (B1.2.8). -/
theorem step_single {cfg cfg' : Config I} {l : StepLabel I} {c₀ : Nat}
    (hk : cfg.threads.map (·.1) = [c₀]) {pol₁ : TrapPolicy} (pol₂ : TrapPolicy)
    (h : Step P pol₁ cfg l cfg') : Step P pol₂ cfg l cfg' := by
  refine ⟨fun ⟨_, c, th, hth, htr⟩ => ?_, h.2⟩
  obtain ⟨th', hth'⟩ := h.2.thr
  have hc : c = c₀ := by
    have := mem_keys_of_getT hth; rw [hk] at this; exact List.mem_singleton.1 this
  have hc' : l.ctx = c₀ := by
    have := mem_keys_of_getT hth'; rw [hk] at this; exact List.mem_singleton.1 this
  subst hc
  rw [← hc'] at hth
  exact trapped_no_step h.2 ⟨th, hth, head_trapped_iff.2 htr⟩

/-- **B1.2.8**: on the runs that create no context, from a configuration with one context, the
two readings of the scope of a trap have the same steps: a run under one is a run under the other,
and from its last configuration a step under one is a step under the other. Fragment: every
interface. -/
theorem run_no_create {pol₁ : TrapPolicy} (pol₂ : TrapPolicy) {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} {c₀ : Nat} (hk : cfg.threads.map (·.1) = [c₀])
    (h : Run P pol₁ cfg tr cfg') (hn : NoCreate tr) :
    Run P pol₂ cfg tr cfg' ∧ cfg'.threads.map (·.1) = [c₀] := by
  induction h with
  | nil => exact ⟨.nil, hk⟩
  | cons hs _ ih =>
    obtain ⟨hr, hk'⟩ := ih ((kstep_keys hs.2 hn.1).trans hk) hn.2
    exact ⟨.cons (step_single hk pol₂ hs) hr, hk'⟩

/-- B1.2.8: after a run that creates no context, from the initial configuration of a program, the
steps under the two readings of the scope of a trap coincide. Fragment: every interface. -/
theorem policies_agree_no_create {pol : TrapPolicy} {st : I.State} {c₀ : Nat} {p : Prog I}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} {l : StepLabel I}
    (h : Run P pol (Config.init st c₀ p) tr cfg) (hn : NoCreate tr) :
    Step P .globalStop cfg l cfg' ↔ Step P .localStop cfg l cfg' := by
  have hk := (run_no_create (P := P) pol (cfg := Config.init st c₀ p) rfl h hn).2
  exact ⟨step_single hk _, step_single hk _⟩

/-! ## Configurations without a step (B1.3.9) -/

/-- No step is possible under the policy (B1.3.9). -/
def Config.NoStep (P : RealParams I) (pol : TrapPolicy) (cfg : Config I) : Prop :=
  ∀ l cfg', ¬ Step P pol cfg l cfg'

/-- Deadlock (B1.3.9): no step, not stopped by the policy, no pending request of class `reject`,
and a context that waits legally. Under the reading `localStop` a trapped context does not exclude
it. It is neither a termination nor a further behavior. -/
def Config.Deadlock (P : RealParams I) (pol : TrapPolicy) (cfg : Config I) : Prop :=
  cfg.NoStep P pol ∧ ¬ pol.Halts cfg ∧ (∀ c, ¬ cfg.PendingReject c) ∧ ∃ c, cfg.LegalWait c

/-- Every context is finished or trapped: none waits (B1.3.9). -/
def Config.AllEnded (cfg : Config I) : Prop :=
  ∀ c th, cfg.thr c = some th → th.head = .finished ∨ th.head = .trapped

/-- B1.2.5: a context that waits legally has no pending request of class `reject`: the two
statuses of a blocked context exclude each other. Fragment: interfaces whose requests have an
observation (`OpInterface.Regular`). -/
theorem legalWait_not_pendingReject (hreg : I.Regular) {cfg : Config I} {c : Nat}
    (hw : cfg.LegalWait c) : ¬ cfg.PendingReject c := by
  obtain ⟨r, ⟨th, hd, hth, hhd⟩, hn⟩ := hw
  rintro ⟨r', ⟨th', hd', hth', hhd'⟩, hr⟩
  rw [hth] at hth'; cases hth'
  rw [hhd] at hhd'; cases hhd'
  obtain ⟨o⟩ := hreg.obsInhabited r
  rcases I.classes r c o cfg.st with ⟨-, -, -, x⟩ | ⟨-, -, -, x⟩ | ⟨-, -, -, x⟩ | ⟨-, -, x, -⟩
  · exact x (hn o)
  · exact x (hn o)
  · exact x (hn o)
  · exact x (hr o)

/-- A listed context has a control state. -/
theorem getT_of_mem_keys {c : Nat} :
    ∀ {l : List (Nat × Thread I)}, c ∈ l.map (·.1) → ∃ th, getT c l = some th
  | [], h => by cases h
  | (d, u) :: l, h => by
    by_cases hd : d = c
    · exact ⟨u, by simp [getT, hd]⟩
    · have : c ∈ l.map (·.1) := by
        rcases List.mem_cons.1 h with e | h
        · exact absurd e.symm hd
        · exact h
      obtain ⟨th, hth⟩ := getT_of_mem_keys this
      exact ⟨th, by simp only [getT, hd, ↓reduceIte]; exact hth⟩

/-- A choice among three cases over a list, the first excluding the two others. -/
theorem list_three {α : Type} {A B C : α → Prop} (hBA : ∀ x, B x → ¬ A x)
    (hCA : ∀ x, C x → ¬ A x) :
    ∀ L : List α, (∀ x ∈ L, A x ∨ B x ∨ C x) →
      (∃ x ∈ L, A x) ∨ ((∀ x ∈ L, ¬ A x) ∧ ∃ x ∈ L, B x) ∨ (∀ x ∈ L, C x)
  | [], _ => .inr (.inr fun _ h => by cases h)
  | a :: L, h => by
    have ih := list_three hBA hCA L fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases h a List.mem_cons_self with ha | ha | ha
    · exact .inl ⟨a, List.mem_cons_self, ha⟩
    · rcases ih with ⟨x, hx, hA⟩ | ⟨hnA, x, hx, hB⟩ | hC
      · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hA⟩
      · refine .inr (.inl ⟨fun y hy => ?_, a, List.mem_cons_self, ha⟩)
        rcases List.mem_cons.1 hy with e | hy
        · exact e ▸ hBA a ha
        · exact hnA y hy
      · refine .inr (.inl ⟨fun y hy => ?_, a, List.mem_cons_self, ha⟩)
        rcases List.mem_cons.1 hy with e | hy
        · exact e ▸ hBA a ha
        · exact hCA y (hC y hy)
    · rcases ih with ⟨x, hx, hA⟩ | ⟨hnA, x, hx, hB⟩ | hC
      · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hA⟩
      · refine .inr (.inl ⟨fun y hy => ?_, x, List.mem_cons_of_mem _ hx, hB⟩)
        rcases List.mem_cons.1 hy with e | hy
        · exact e ▸ hCA a ha
        · exact hnA y hy
      · refine .inr (.inr fun y hy => ?_)
        rcases List.mem_cons.1 hy with e | hy
        · exact e ▸ ha
        · exact hC y hy

/-- **B1.2.5, B1.3.9**: a configuration without a step, whose control states satisfy the second
form rule, is in exactly one of four situations: stopped by the policy; not stopped, with a pending
request of class `reject`; deadlock; not stopped, with every context finished or trapped. The
fourth situation is stated with "not stopped by the policy": without it, it would also hold of a
configuration stopped by the policy whose only context has trapped. Fragment: interfaces
satisfying `OpInterface.Regular`, decidable realization parameters; both readings of the scope of
a trap; closed model (C10). -/
theorem noStep_cases [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)]
    (hreg : I.Regular) {pol : TrapPolicy} {cfg : Config I} (hsc : cfg.Scoped)
    (hno : cfg.NoStep P pol) :
    ExactlyOne4 (pol.Halts cfg) (¬ pol.Halts cfg ∧ ∃ c, cfg.PendingReject c)
      (cfg.Deadlock P pol) (¬ pol.Halts cfg ∧ cfg.AllEnded) := by
  by_cases hh : pol.Halts cfg
  · exact .inl ⟨hh, fun h => h.1 hh, fun h => h.2.1 hh, fun h => h.1 hh⟩
  · have hreq : ∀ {c : Nat}, cfg.PendingReject c ∨ cfg.LegalWait c →
        ¬ ∀ th, cfg.thr c = some th → th.head = .finished ∨ th.head = .trapped := by
      intro c h hall
      have : ∃ r th hd, cfg.thr c = some th ∧ th.head = .req r hd := by
        rcases h with ⟨r, ⟨th, hd, hth, hhd⟩, -⟩ | ⟨r, ⟨th, hd, hth, hhd⟩, -⟩ <;>
          exact ⟨r, th, hd, hth, hhd⟩
      obtain ⟨r, th, hd, hth, hhd⟩ := this
      rcases hall th hth with e | e <;> (rw [hhd] at e; cases e)
    have hwr : ∀ c, cfg.LegalWait c → ¬ cfg.PendingReject c :=
      fun _ => legalWait_not_pendingReject hreg
    have key := list_three (A := fun c => cfg.PendingReject c) (B := fun c => cfg.LegalWait c)
      (C := fun c => ∀ th, cfg.thr c = some th → th.head = .finished ∨ th.head = .trapped)
      hwr (fun c hC hA => hreq (.inl hA) hC) (cfg.threads.map (·.1)) (by
        intro c hc
        obtain ⟨th, hth⟩ := getT_of_mem_keys hc
        have h1 := (noStepOf_iff (P := P) (pol := pol) hreg hth (hsc c th hth)).1
          fun l cfg' _ => hno l cfg'
        rcases h1 with ⟨th', hth', hf⟩ | ⟨th', hth', ht⟩ | hr | hw | hhalt
        · exact .inr (.inr fun th'' h'' => .inl (by rw [hth'] at h''; cases h''; exact hf))
        · exact .inr (.inr fun th'' h'' => .inr (by rw [hth'] at h''; cases h''; exact ht))
        · exact .inl hr
        · exact .inr (.inl hw)
        · exact absurd hhalt hh)
    rcases key with ⟨c, -, hr⟩ | ⟨hnr, c, -, hw⟩ | hall
    · refine .inr (.inl ⟨hh, ⟨hh, c, hr⟩, fun hd => hd.2.2.1 c hr, fun ha => ?_⟩)
      exact hreq (.inl hr) (ha.2 c)
    · have hnr' : ∀ c, ¬ cfg.PendingReject c := by
        rintro c' ⟨r, ⟨th, hd, hth, hhd⟩, hr⟩
        exact hnr c' (mem_keys_of_getT hth) ⟨r, ⟨th, hd, hth, hhd⟩, hr⟩
      refine .inr (.inr (.inl ⟨hh, fun ⟨_, c', hr⟩ => hnr' c' hr, ⟨hno, hh, hnr', c, hw⟩,
        fun ha => ?_⟩))
      exact hreq (.inr hw) (ha.2 c)
    · have hall' : cfg.AllEnded := fun c th hth => hall c (mem_keys_of_getT hth) th hth
      refine .inr (.inr (.inr ⟨hh, fun ⟨_, c, hr⟩ => hreq (.inl hr) (hall' c),
        fun hd => ?_, hh, hall'⟩))
      obtain ⟨c, hw⟩ := hd.2.2.2
      exact hreq (.inr hw) (hall' c)

end Ern.ControlFlow
