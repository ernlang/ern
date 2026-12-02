import Ern.ControlFlow.Behavior

/-!
# Control flow: a scheduled executor for witnesses

A tool for witnesses, not a semantics (`formal/DESIGN.md`, "Representation"). Given an executable
check of the successful step and of the `fail` class of an interface (`IExec`), `IExec.run` follows
a finite schedule: each move names the context that steps and the observation supplied to its
request (C37, C39). The schedule is the fuel: when a move cannot be followed, the executor returns
nothing, which is not an outcome. Every run it returns is a run of the step relation
(`IExec.run_sound`). It decides nothing about the absence of a step: such facts are proved from
the statements of `Ern.ControlFlow.Status`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- An executable sufficient check of the successful step and of the `fail` class of an
interface. -/
structure IExec (I : OpInterface) where
  step? : (r : I.Req) → Nat → I.Obs r → I.State → Option I.State
  fail? : (r : I.Req) → Nat → I.Obs r → I.State → Bool
  step?_sound : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {st st' : I.State},
    step? r c o st = some st' → I.step r c o st st'
  fail?_sound : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State},
    fail? r c o st = true → I.fail r c o st

/-- A move of a schedule: the context that steps, and the observation supplied to the request it
is in front of, if any (C37, C39). -/
structure Move (I : OpInterface) where
  ctx : Nat
  pick : (r : I.Req) → I.Obs r

section Run

variable (X : IExec I) (P : RealParams I) [DecidablePred P.fallible]
  [∀ r c st, Decidable (P.avail r c st)]

/-- The step that a move takes from a configuration, if the executor finds one. -/
def IExec.next (pol : TrapPolicy) (cfg : Config I) (m : Move I) :
    Option (StepLabel I × Config I) :=
  if pol.Halts cfg then none else
  match cfg.thr m.ctx with
  | none => none
  | some th =>
    match th.head with
    | .ctl => some (.ctl m.ctx, cfg.setThr m.ctx th.ctlStep)
    | .req r h =>
      match X.step? r m.ctx (m.pick r) cfg.st with
      | some st' =>
        if ¬ P.fallible r ∨ P.avail r m.ctx cfg.st then
          some (.op m.ctx r (m.pick r) th.wval, cfg.afterOk m.ctx th r (m.pick r) st')
        else
          match h with
          | some hd => some (.fail m.ctx r (m.pick r), cfg.setThr m.ctx (th.failStep hd))
          | none => none
      | none =>
        match h with
        | some hd =>
          if X.fail? r m.ctx (m.pick r) cfg.st then
            some (.fail m.ctx r (m.pick r), cfg.setThr m.ctx (th.failStep hd))
          else none
        | none => none
    | .finished => none
    | .trapped => none
    | .unresolved => none

/-- The step the executor takes is a step under the policy. -/
theorem IExec.next_sound {pol : TrapPolicy} {cfg cfg' : Config I} {m : Move I}
    {l : StepLabel I} (h : X.next P pol cfg m = some (l, cfg')) : Step P pol cfg l cfg' := by
  unfold IExec.next at h
  split at h
  · cases h
  · rename_i hnh
    split at h
    · cases h
    · rename_i th hth
      split at h
      · cases h
        exact ⟨hnh, .ctl hth ‹_› rfl⟩
      · rename_i r hd hhead
        split at h
        · rename_i st' hst
          split at h
          · rename_i hp
            cases h
            exact ⟨hnh, .op hth hhead (X.step?_sound hst) hp rfl rfl⟩
          · rename_i hp
            split at h
            · rename_i hd'
              cases h
              have hf : P.fallible r := Decidable.byContradiction fun hn => hp (.inl hn)
              exact ⟨hnh, .fail hth hhead (.inr ⟨⟨st', X.step?_sound hst⟩, hf,
                fun ha => hp (.inr ha)⟩) rfl⟩
            · cases h
        · split at h
          · rename_i hd'
            split at h
            · rename_i hfl
              cases h
              exact ⟨hnh, .fail hth hhead (.inl (X.fail?_sound hfl)) rfl⟩
            · cases h
          · cases h
      · cases h
      · cases h
      · cases h

/-- The run that a schedule follows from a configuration, if the executor can follow it. -/
def IExec.run (pol : TrapPolicy) :
    Config I → List (Move I) → Option (List (StepLabel I × Config I) × Config I)
  | cfg, [] => some ([], cfg)
  | cfg, m :: ms =>
    match X.next P pol cfg m with
    | none => none
    | some (l, cfg₁) =>
      match IExec.run pol cfg₁ ms with
      | none => none
      | some (tr, cfg₂) => some ((l, cfg₁) :: tr, cfg₂)

/-- Every run the executor returns is a run of the step relation. -/
theorem IExec.run_sound {pol : TrapPolicy} :
    ∀ {ms : List (Move I)} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
      X.run P pol cfg ms = some (tr, cfg') → Run P pol cfg tr cfg'
  | [], cfg, cfg', tr, h => by
    simp only [IExec.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | m :: ms, cfg, cfg', tr, h => by
    simp only [IExec.run] at h
    split at h
    · cases h
    · rename_i l cfg₁ hn
      split at h
      · cases h
      · rename_i tr' cfg₂ hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons (X.next_sound P hn) (IExec.run_sound hr)

/-- The executor follows the whole schedule. -/
def IExec.ok (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Bool :=
  (X.run P pol cfg ms).isSome

/-- The trace of the run of a schedule; empty if the executor cannot follow it. -/
def IExec.trace (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) :
    List (StepLabel I × Config I) :=
  match X.run P pol cfg ms with
  | some (tr, _) => tr
  | none => []

/-- The last configuration of the run of a schedule; the first one if the executor cannot follow
it. A witness always states `IExec.ok` beside it. -/
def IExec.final (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Config I :=
  match X.run P pol cfg ms with
  | some (_, cfg') => cfg'
  | none => cfg

/-- A schedule the executor follows gives a run from the configuration to its last one. -/
theorem IExec.run_of_ok {pol : TrapPolicy} {cfg : Config I} {ms : List (Move I)}
    (h : X.ok P pol cfg ms = true) :
    Run P pol cfg (X.trace P pol cfg ms) (X.final P pol cfg ms) := by
  unfold IExec.ok at h
  unfold IExec.trace IExec.final
  cases hr : X.run P pol cfg ms with
  | none => rw [hr] at h; cases h
  | some x => obtain ⟨tr, cfg'⟩ := x; exact X.run_sound P hr

end Run

/-! ## Reading a configuration -/

/-- The request a control state is in front of, if any. -/
def Thread.front? (th : Thread I) : Option I.Req :=
  match th.head with
  | .req r _ => some r
  | _ => none

/-- The request context `c` is in front of, if any. -/
def Config.front? (cfg : Config I) (c : Nat) : Option I.Req := (cfg.thr c).bind Thread.front?

/-- A context whose `front?` is the request `r` is in front of `r` (B1.2.5). -/
theorem fronts_of_front? {cfg : Config I} {c : Nat} {r : I.Req} (h : cfg.front? c = some r) :
    cfg.Fronts c r := by
  unfold Config.front? at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [Option.bind_some, Thread.front?] at h
    split at h
    · rename_i r' hd hh
      cases h
      exact ⟨th, hd, hth, hh⟩
    · cases h

/-- The status of a control state, without its request (B1.2.5). -/
inductive HeadKind where
  | ctl
  | req
  | finished
  | trapped
  | unresolved
deriving DecidableEq, Repr

/-- The status of a head. -/
def Head.kind : Head I → HeadKind
  | .ctl => .ctl
  | .req _ _ => .req
  | .finished => .finished
  | .trapped => .trapped
  | .unresolved => .unresolved

/-- The status of context `c`, if it has a control state. -/
def Config.status? (cfg : Config I) (c : Nat) : Option HeadKind :=
  (cfg.thr c).map fun th => th.head.kind

/-- A context whose status is `finished` has finished (B1.2.1). -/
theorem finished_of_status {cfg : Config I} {c : Nat} (h : cfg.status? c = some .finished) :
    cfg.Finished c := by
  unfold Config.status? at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    refine ⟨th, hth, ?_⟩
    cases hh : th.head <;> simp [hh, Head.kind] at h
    rfl

/-- A context whose status is `trapped` has trapped (B1.2.8). -/
theorem trapped_of_status {cfg : Config I} {c : Nat} (h : cfg.status? c = some .trapped) :
    cfg.Trapped c := by
  unfold Config.status? at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    refine ⟨th, hth, ?_⟩
    cases hh : th.head <;> simp [hh, Head.kind] at h
    rfl

/-- A context in front of a request has not finished and has not trapped. -/
theorem not_ended_of_front? {cfg : Config I} {c : Nat} {r : I.Req} (h : cfg.front? c = some r) :
    ¬ cfg.Finished c ∧ ¬ cfg.Trapped c := by
  obtain ⟨th, hd, hth, hh⟩ := fronts_of_front? h
  refine ⟨?_, ?_⟩
  · rintro ⟨th', hth', hh'⟩
    rw [hth] at hth'; cases hth'
    rw [hh] at hh'; cases hh'
  · rintro ⟨th', hth', hh'⟩
    rw [hth] at hth'; cases hth'
    rw [hh] at hh'; cases hh'

/-- A context that has finished or trapped has no pending request of class `reject` and does not
wait (B1.2.5). -/
theorem ended_not_blocked {cfg : Config I} {c : Nat} (h : cfg.Finished c ∨ cfg.Trapped c) :
    ¬ cfg.PendingReject c ∧ ¬ cfg.LegalWait c := by
  have key : ∀ r, ¬ cfg.Fronts c r := by
    rintro r ⟨th, hd, hth, hh⟩
    rcases h with ⟨th', hth', hh'⟩ | ⟨th', hth', hh'⟩ <;>
      (rw [hth] at hth'; cases hth'; rw [hh] at hh'; cases hh')
  exact ⟨fun ⟨r, hf, _⟩ => key r hf, fun ⟨r, hf, _⟩ => key r hf⟩

/-- The transfer in progress in the control state of context `c`, if any (B1.2.3). -/
def Config.xfer? (cfg : Config I) (c : Nat) : Option Target :=
  (cfg.thr c).bind fun th =>
    match th.focus with
    | .xfer t => some t
    | _ => none

/-- The category of a step (B1.3.8): control step, operation step, failure step. -/
inductive StepTag where
  | ctl
  | op
  | fail
deriving DecidableEq, Repr

/-- The category of a label. -/
def StepLabel.tag : StepLabel I → StepTag
  | .ctl _ => .ctl
  | .op _ _ _ _ => .op
  | .fail _ _ _ => .fail

/-- The contexts and categories of the steps of a trace. -/
def tags (tr : List (StepLabel I × Config I)) : List (Nat × StepTag) :=
  tr.map fun x => (x.1.ctx, x.1.tag)

/-- Decidability of `StepLabel.IsCreate` (C4, C5). -/
instance (l : StepLabel I) : Decidable l.IsCreate := by
  cases l <;> unfold StepLabel.IsCreate <;> infer_instance

/-- Decidability of `NoCreate` on a trace. -/
instance instDecidableNoCreate : (tr : List (StepLabel I × Config I)) → Decidable (NoCreate tr)
  | [] => isTrue trivial
  | (l, _) :: tr =>
    haveI := instDecidableNoCreate tr
    inferInstanceAs (Decidable (¬ l.IsCreate ∧ NoCreate tr))

/-- A property of every listed context holds of every context that has a control state. -/
theorem forall_thr_of_keys {cfg : Config I} {Q : Nat → Prop}
    (h : ∀ c ∈ cfg.threads.map (·.1), Q c) : ∀ c th, cfg.thr c = some th → Q c :=
  fun c _ hth => h c (mem_keys_of_getT hth)

/-- A configuration all of whose contexts are finished, trapped, in front of a request of class
`reject`, or waiting legally, has no step under either reading of the scope of a trap (B1.2.5,
B1.3.1, B1.2.8). -/
theorem noStep_of_all {P : RealParams I} {pol : TrapPolicy} {cfg : Config I}
    (h : ∀ c ∈ cfg.threads.map (·.1),
      cfg.Finished c ∨ cfg.Trapped c ∨ cfg.PendingReject c ∨ cfg.LegalWait c) :
    cfg.NoStep P pol := by
  intro l cfg' hs
  obtain ⟨th, hth⟩ := hs.2.thr
  rcases h _ (mem_keys_of_getT hth) with hf | ht | hr | hw
  · exact finished_no_step hs.2 hf
  · exact trapped_no_step hs.2 ht
  · exact pendingReject_no_step hs.2 hr
  · exact legalWait_no_step hs.2 hw

end Ern.ControlFlow
