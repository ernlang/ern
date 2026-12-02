import Ern.ControlFlow.Steps

/-!
# Control flow: the second form rule along steps

Exploratory formalization of the design text of the control flow specification, section B1.2.2: a
transfer targets a boundary that encloses it in the same context. The rule is the predicate
`Prog.wf` on programs and `Thread.scoped` on control states (a device of this formalization, not a
decision on the syntax of ERN). It is kept by every kernel step, and a control state that
satisfies it is never in front of an unresolved transfer.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface} {P : RealParams I}

/-- A control state that satisfies the second form rule has no unresolved transfer. -/
theorem scoped_head {th : Thread I} (hs : th.scoped = true) : th.head ≠ .unresolved := by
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
      | nil => simp [Thread.scoped, kontScope] at hs
      | cons x k => cases x <;> simp_all [Thread.head, Thread.scoped, kontScope]

/-- A control step keeps the second form rule. -/
theorem ctlStep_scoped {th : Thread I} (hs : th.scoped = true) : th.ctlStep.scoped = true := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p =>
    cases p with
    | ite b p q =>
      simp only [Thread.scoped, Prog.wf, Bool.and_eq_true] at hs
      simp only [Thread.scoped, Thread.ctlStep, Bool.and_eq_true]
      refine ⟨?_, hs.2⟩
      cases b env <;> simp [hs.1.1, hs.1.2]
    | _ => simp_all [Thread.scoped, Thread.ctlStep, Prog.wf, kontScope, kontWf]
  | ret =>
    cases k with
    | nil => exact hs
    | cons x k => cases x <;> simp_all [Thread.scoped, Thread.ctlStep, kontScope, kontWf]
  | xfer t =>
    cases k with
    | nil => exact hs
    | cons x k =>
      cases x with
      | seq q => simp_all [Thread.scoped, Thread.ctlStep, kontScope, kontWf]
      | loop b => cases t <;> simp_all [Thread.scoped, Thread.ctlStep, kontScope, kontWf]
      | block n =>
        by_cases ht : t = .named n
        · simp_all [Thread.scoped, Thread.ctlStep, kontScope, kontWf]
        · simp_all [Thread.scoped, Thread.ctlStep, kontScope, kontWf]
      | frame => exact hs
      | finish => exact hs

/-- The successful step of a request keeps the second form rule. -/
theorem okStep_scoped {th : Thread I} (hs : th.scoped = true) (v id : Nat) :
    (th.okStep v id).scoped = true := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> simp_all [Thread.scoped, Thread.okStep, Prog.wf, kontScope, kontWf]
  | ret =>
    cases k with
    | nil => exact hs
    | cons x k => cases x <;> simp_all [Thread.scoped, Thread.okStep, kontWf]
  | xfer t =>
    cases k with
    | nil => exact hs
    | cons x k => cases x <;> simp_all [Thread.scoped, Thread.okStep, kontScope, kontWf]

/-- The control state of a created context satisfies the second form rule. -/
theorem child_scoped {th u : Thread I} (hs : th.scoped = true) (hc : th.child = some u) :
    u.scoped = true := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p =>
    cases p with
    | spawn req h body x =>
      simp only [Thread.child, Option.some.injEq] at hc
      subst hc
      simp only [Thread.scoped, Prog.wf, Bool.and_eq_true] at hs
      simp [Thread.scoped, kontScope, kontWf, hs.1.2]
    | _ => simp [Thread.child] at hc
  | ret => simp [Thread.child] at hc
  | xfer t => simp [Thread.child] at hc

/-- The failure handling of a construct keeps the second form rule. -/
theorem failStep_scoped {th : Thread I} {r : I.Req} {h : Handler I} (hs : th.scoped = true)
    (hh : th.head = .req r (some h)) : (th.failStep h).scoped = true := by
  obtain ⟨f, k, env, tr⟩ := th
  cases h with
  | trap => exact hs
  | cont p =>
    cases tr with
    | true => simp [Thread.head] at hh
    | false =>
      cases f with
      | run q =>
        cases q <;>
          simp_all [Thread.head, Thread.scoped, Thread.failStep, Prog.wf, Handler.wf]
      | ret =>
        cases k with
        | nil => simp [Thread.head] at hh
        | cons x k => cases x <;> simp [Thread.head] at hh
      | xfer t =>
        cases k with
        | nil => simp [Thread.head] at hh
        | cons x k => cases x <;> simp [Thread.head] at hh

/-- Replacing a control state by one that satisfies the second form rule keeps it on the
configuration. -/
theorem scoped_setThr {cfg : Config I} {c : Nat} {t : Thread I} (hs : cfg.Scoped)
    (ht : t.scoped = true) : (cfg.setThr c t).Scoped := by
  intro d th h
  by_cases hd : d = c
  · subst hd
    unfold Config.thr Config.setThr at h
    rw [getT_setT_same] at h
    cases hg : getT d cfg.threads with
    | none => rw [hg] at h; cases h
    | some u => rw [hg] at h; cases h; exact ht
  · exact hs d th ((getT_setT_ne hd _).symm.trans h)

/-- B1.2.2: every kernel step keeps the second form rule on the configuration. Fragment: every
interface; the statement does not read the policy. -/
theorem kstep_scoped {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hs : cfg.Scoped) : cfg'.Scoped := by
  cases h with
  | ctl hth _ e => subst e; exact scoped_setThr hs (ctlStep_scoped (hs _ _ hth))
  | fail hth hh _ e => subst e; exact scoped_setThr hs (failStep_scoped (hs _ _ hth) hh)
  | @op _ c th r hh o st' w hth hhead _ _ _ e =>
    subst e
    have hset := scoped_setThr (c := c) hs (okStep_scoped (hs _ _ hth) (I.obsVal r o)
      (I.newCtx cfg.st))
    intro d u hu
    unfold Config.thr Config.afterOk at hu
    cases hc : th.child with
    | none =>
      rw [hc] at hu
      exact hset d u hu
    | some v =>
      rw [hc] at hu
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
        getT] at hu
      by_cases hd : I.newCtx cfg.st = d
      · simp only [hd, ↓reduceIte, Option.some.injEq] at hu
        exact hu ▸ child_scoped (hs _ _ hth) hc
      · simp only [hd, ↓reduceIte] at hu
        exact hset d u hu

/-- The initial configuration of a program that satisfies the second form rule satisfies it. -/
theorem init_scoped {st : I.State} {c₀ : Nat} {p : Prog I} (hp : p.wf [] = true) :
    (Config.init st c₀ p).Scoped := by
  intro d th h
  unfold Config.thr Config.init at h
  by_cases hd : c₀ = d
  · simp only [getT, hd, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp [Thread.scoped, kontScope, kontWf, hp]
  · simp [getT, hd] at h

/-- Every step under a policy keeps the second form rule, and so does a run. -/
theorem run_scoped {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (h : Run P pol cfg tr cfg') (hs : cfg.Scoped) :
    cfg'.Scoped := by
  induction h with
  | nil => exact hs
  | cons hstep _ ih => exact ih (kstep_scoped hstep.2 hs)

end Ern.ControlFlow
