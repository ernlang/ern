import Ern.ControlFlow.ScopeFrame

/-!
# Structured control: registration of the deferred actions

Exploratory formalization of block B2 of the control flow design text, sections B2.7.1 and
B2.7.3, on any operation interface.

* `RegM`: the registrations still possible at each activation of a continuation: below a running
  program, the actions it and the pending sequences will register; below a transfer, none.
* `RegTh`: that invariant on a control state; `regTh_step`: kept by every step under the
  `deferTop` forms; `registration`: from the start of a `wf` and `deferTop` program, at every
  reached state, the actions of every activation, in registration order, are a prefix of
  `topDefers` of its body.
* `register_shape`: a registration changes only the first activation under pending sequences,
  never an activation being closed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- What remains to register under a control state (B2.7.1): `pend p`, the actions `p` the running
program and the pending sequences will still register at the nearest activation; `exit t`, none,
the continuation being left by a transfer to `t`; `iterOut t`, none, the iteration above the loop
being left by a transfer to `t`. -/
inductive RegMode (I : OpInterface) where
  | pend (p : List (DeferFilter × SProg I))
  | exit (t : Target)
  | iterOut (t : Target)

/-- The mode under an activation of kind `kd` left by a transfer to `t` (B2.6.1). -/
def AKind.exitMode (t : Target) : AKind → RegMode I
  | .unit _ => .exit t
  | .block n => if t = .named n then .pend [] else .exit t
  | .iter => .iterOut t
  | .root => .pend []

/-- **Registration invariant** (B2.7.1, B2.7.3). In the mode `pend p`, an activation reached
through pending sequences has registered actions that, in registration order and followed by `p`
and the actions of those sequences, are a prefix of `topDefers` of its body. In every mode, the
actions of each open activation, in registration order, are a prefix of `topDefers` of its body;
under an activation, a loop or an activation being closed, the mode is the one its completion or
its resumption gives. -/
def RegM : RegMode I → List (SKont I) → Prop
  | _, [] => True
  | .pend p, .seq q :: k => RegM (.pend (p ++ q.topDefers)) k
  | .exit t, .seq _ :: k => RegM (.exit t) k
  | .iterOut _, .seq q :: k => RegM (.pend q.topDefers) k
  | .pend _, .loop _ :: k => RegM (.pend []) k
  | .exit _, .loop _ :: k => RegM (.pend []) k
  | .iterOut .brk, .loop _ :: k => RegM (.pend []) k
  | .iterOut .next, .loop _ :: k => RegM (.pend []) k
  | .iterOut (.named n), .loop _ :: k => RegM (.exit (.named n)) k
  | .pend p, .act _ acts _ bd :: k => (acts.reverse ++ p) <+: bd.topDefers ∧ RegM (.pend []) k
  | .exit t, .act kd acts _ bd :: k => acts.reverse <+: bd.topDefers ∧ RegM (kd.exitMode t) k
  | .iterOut _, .act _ acts _ bd :: k => acts.reverse <+: bd.topDefers ∧ RegM (.pend []) k
  | _, .closing _ _ .done _ :: k => RegM (.pend []) k
  | _, .closing kd _ (.going t _) _ :: k => RegM (kd.exitMode t) k

/-- The registration invariant on a control state (B2.7.1). -/
def RegTh (th : SThread I) : Prop :=
  match th.focus with
  | .run p => RegM (.pend p.topDefers) th.kont
  | .ret => RegM (.pend []) th.kont
  | .xfer t _ => RegM (.exit t) th.kont

/-- Below a program, the registrations still possible are possible below a transfer. -/
theorem regM_exit (t : Target) :
    ∀ (k : List (SKont I)) {p : List (DeferFilter × SProg I)}, RegM (.pend p) k → RegM (.exit t) k
  | [], _, _ => trivial
  | .seq _ :: k, _, h => regM_exit t k h
  | .loop _ :: _, _, h => h
  | .closing _ _ .done _ :: _, _, h => h
  | .closing _ _ (.going _ _) _ :: _, _, h => h
  | .act kd acts _ bd :: k, p, h => by
    refine ⟨(List.prefix_append _ _).trans h.1, ?_⟩
    have hk : RegM (.pend []) k := h.2
    cases kd with
    | unit _ => exact regM_exit t k hk
    | root => exact hk
    | block n =>
      show RegM (if t = .named n then .pend [] else .exit t) k
      by_cases ht : t = .named n
      · simp only [ht, ↓reduceIte]; exact hk
      · simp only [ht, ↓reduceIte]; exact regM_exit t k hk
    | iter =>
      show RegM (.iterOut t) k
      cases k with
      | nil => trivial
      | cons y k' =>
        cases y with
        | seq _ => exact hk
        | act _ _ _ _ =>
          exact ⟨by have := hk.1; rwa [List.append_nil] at this, hk.2⟩
        | closing _ _ res _ => cases res <;> exact hk
        | loop _ =>
          have hk' : RegM (.pend []) k' := hk
          cases t with
          | brk => exact hk'
          | next => exact hk'
          | named n => exact regM_exit _ k' hk'

/-- A registration consumes the first pending action (B2.7.1). -/
theorem register_regM {fa : DeferFilter × SProg I} :
    ∀ (k : List (SKont I)) {k' : List (SKont I)} {p : List (DeferFilter × SProg I)},
      RegM (.pend (fa :: p)) k → register fa k = some k' → RegM (.pend p) k'
  | [], _, _, _, h => by cases h
  | .seq q :: k, k', p, hr, h => by
    simp only [register, Option.map_eq_some_iff] at h
    obtain ⟨k₁, h₁, rfl⟩ := h
    exact register_regM k (p := p ++ q.topDefers) hr h₁
  | .act kd acts id bd :: k, k', p, hr, h => by
    simp only [register, Option.some.injEq] at h
    subst h
    refine ⟨?_, hr.2⟩
    have := hr.1
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using this
  | .loop _ :: _, _, _, _, h => by cases h
  | .closing _ _ _ _ :: _, _, _, _, h => by cases h

/-- A program predicate for the second form rule, read at the focus. -/
theorem dt_focus {th : SThread I} {p : SProg I} (hF : Forms DtP th) (hf : th.focus = .run p) :
    p.deferTop = true := by
  have := hF.focus; rw [hf] at this; exact this.1

/-- **The registration invariant is kept by every step** (B2.7.1, B2.7.3), under the `deferTop`
forms: the branches of a conditional and the continuation of a failure handling register nothing
at their own level. -/
theorem regTh_step {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    (hF : Forms DtP th) (hR : RegTh th) (h : TStep S c th l th') : RegTh th' := by
  unfold RegTh at hR
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | skip hf => rw [hf] at hR; exact hR
    | seq hf => rw [hf] at hR; exact hR
    | @ite b p q hf =>
      have hd := dt_focus hF hf
      rw [hf] at hR
      simp only [SProg.deferTop, Bool.and_eq_true, List.isEmpty_iff] at hd
      show RegM (.pend (if b th.env then p else q).topDefers) th.kont
      cases b th.env
      · simp only [Bool.false_eq_true, ↓reduceIte, hd.1.1.2]; exact hR
      · simp only [↓reduceIte, hd.1.1.1]; exact hR
    | xfer hf => rw [hf] at hR; exact regM_exit _ _ hR
    | block hf => rw [hf] at hR; exact ⟨List.prefix_refl _, hR⟩
    | loop hf => rw [hf] at hR; exact ⟨List.prefix_refl _, hR⟩
    | defer hf hr => rw [hf] at hR; exact register_regM _ hR hr
    | retSeq hf hk => rw [hf, hk] at hR; exact hR
    | retAct hf hk =>
      rw [hf, hk] at hR
      show match th.focus with
        | .run p => RegM (.pend p.topDefers) _
        | .ret => RegM (.pend []) _
        | .xfer t _ => RegM (.exit t) _
      rw [hf]; exact hR.2
    | retStart hf hk =>
      rw [hf, hk] at hR
      refine ⟨List.prefix_refl _, ?_⟩
      revert hR
      cases ‹ARes› <;> exact id
    | retEnd hf hk hnu hres =>
      rw [hf, hk] at hR
      cases hres with
      | doneIter => exact ⟨List.prefix_refl _, hR⟩
      | doneOther _ => exact hR
      | brk => exact hR
      | next => exact ⟨List.prefix_refl _, hR⟩
      | named => exact hR
      | blockHit => simp only [RegM, AKind.exitMode, ↓reduceIte] at hR; exact hR
      | blockMiss hne => simp only [RegM, AKind.exitMode, hne, ↓reduceIte] at hR; exact hR
      | unit => exact absurd rfl (hnu _)
    | xferSeq hf hk =>
      rw [hf, hk] at hR
      show match th.focus with
        | .run p => RegM (.pend p.topDefers) _
        | .ret => RegM (.pend []) _
        | .xfer t _ => RegM (.exit t) _
      rw [hf]; exact hR
    | xferAct hf hk hne =>
      rw [hf, hk] at hR
      exact hR.2
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op hf _ => rw [hf] at hR; exact hR
    | scope hf _ => rw [hf] at hR; exact ⟨List.prefix_refl _, hR⟩
    | @free u res _ _ hf hk _ =>
      rw [hf, hk] at hR
      cases res with
      | done => exact hR
      | going t cls => exact hR
  | @fail r hd o hh =>
    obtain ⟨-, hfo⟩ := head_handler hh
    cases hd with
    | trap => exact hR
    | cont p =>
      show RegM (.pend p.topDefers) th.kont
      rcases hfo with ⟨req, w, x, hf, -⟩ | ⟨a, x, b, hf, -⟩
      · have hd := dt_focus hF hf
        simp only [SProg.deferTop, SHandler.deferTop, Bool.and_eq_true, List.isEmpty_iff] at hd
        rw [hf] at hR; rw [hd.1]; exact hR
      · have hd := dt_focus hF hf
        simp only [SProg.deferTop, SHandler.deferTop, Bool.and_eq_true, List.isEmpty_iff] at hd
        rw [hf] at hR; rw [hd.1.1]; exact hR

/-- The head of a continuation under the registration invariant. -/
theorem regM_cons {m : RegMode I} {x : SKont I} {k : List (SKont I)} (h : RegM m (x :: k)) :
    (∀ kd acts id bd, x = .act kd acts id bd → acts.reverse <+: bd.topDefers) ∧
      ∃ m' : RegMode I, RegM m' k := by
  cases x with
  | act kd acts id bd =>
    refine ⟨fun _ _ _ _ he => ?_, ?_⟩
    · cases he
      cases m with
      | pend p => exact (List.prefix_append _ _).trans h.1
      | exit _ => exact h.1
      | iterOut _ => exact h.1
    · cases m with
      | pend _ => exact ⟨_, h.2⟩
      | exit _ => exact ⟨_, h.2⟩
      | iterOut _ => exact ⟨_, h.2⟩
  | seq _ =>
    refine ⟨fun _ _ _ _ he => (by cases he), ?_⟩
    cases m with
    | pend _ => exact ⟨_, h⟩
    | exit _ => exact ⟨_, h⟩
    | iterOut _ => exact ⟨_, h⟩
  | loop _ =>
    refine ⟨fun _ _ _ _ he => (by cases he), ?_⟩
    cases m with
    | pend _ => exact ⟨_, h⟩
    | exit _ => exact ⟨_, h⟩
    | iterOut t =>
      cases t with
      | brk => exact ⟨_, h⟩
      | next => exact ⟨_, h⟩
      | named _ => exact ⟨_, h⟩
  | closing _ _ res _ =>
    refine ⟨fun _ _ _ _ he => (by cases he), ?_⟩
    cases res with
    | done => cases m <;> exact ⟨_, h⟩
    | going _ _ => cases m <;> exact ⟨_, h⟩

/-- The actions of every open activation of a continuation, in registration order, are a prefix
of `topDefers` of its body. -/
theorem regM_acts {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I} :
    ∀ (k : List (SKont I)) {m : RegMode I}, RegM m k → SKont.act kd acts id bd ∈ k →
      acts.reverse <+: bd.topDefers
  | [], _, _, hm => by cases hm
  | x :: k, _, h, hm => by
    obtain ⟨hx, m', hk⟩ := regM_cons h
    rcases List.mem_cons.1 hm with he | hm'
    · exact hx _ _ _ _ he.symm
    · exact regM_acts k hk hm'

/-- The registration invariant gives the prefix property on every open activation. -/
theorem regTh_acts {th : SThread I} (h : RegTh th) {kd : AKind}
    {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
    (hm : SKont.act kd acts id bd ∈ th.kont) : acts.reverse <+: bd.topDefers := by
  unfold RegTh at h
  revert h
  cases th.focus with
  | run _ => exact fun h => regM_acts _ h hm
  | ret => exact fun h => regM_acts _ h hm
  | xfer _ _ => exact fun h => regM_acts _ h hm

/-- The registration invariant at the start of a program. -/
theorem regTh_start (p : SProg I) : RegTh (SThread.start p) := by
  show RegM (.pend p.topDefers) (SThread.start p).kont
  exact ⟨by simp only [List.reverse_nil, List.nil_append]; exact List.prefix_refl _, trivial⟩

/-- The `deferTop` forms and the registration invariant on every context. -/
def SConfig.AllReg (cfg : SConfig I) : Prop :=
  ∀ c th, cfg.thr c = some th → Forms DtP th ∧ RegTh th

theorem allReg_step {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I}
    (hs : SStep S cfg l cfg') (hf : cfg.AllReg) : cfg'.AllReg := by
  intro c th' hth'
  cases hth : cfg.thr c with
  | none => rw [sstep_thr_none hs hth] at hth'; cases hth'
  | some th =>
    obtain ⟨th₁, h₁, hc, hn⟩ := sstep_thr hs hth
    rw [hth'] at h₁; cases h₁
    obtain ⟨hF, hR⟩ := hf c th hth
    by_cases hl : l.ctx = c
    · exact ⟨forms_step dtP_pred hF (hc hl), regTh_step hF hR (hc hl)⟩
    · rw [hn hl]; exact ⟨hF, hR⟩

theorem allReg_run {S : ScopeOps I} :
    ∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)}, SRun S cfg tr cfg' →
      cfg.AllReg → cfg'.AllReg
  | _, _, _, .nil, hf => hf
  | _, _, _, .cons hs hr, hf => allReg_run hr (allReg_step hs hf)

/-- The shape of a registration (B2.7.1, B2.7.3): it adds the action in front of the actions of the
first activation under pending sequences, and changes nothing else. -/
theorem register_shape {fa : DeferFilter × SProg I} :
    ∀ (k : List (SKont I)) {k' : List (SKont I)}, register fa k = some k' →
      ∃ pre kd acts id bd post, (∀ x ∈ pre, SKont.IsSeq x) ∧
        k = pre ++ .act kd acts id bd :: post ∧ k' = pre ++ .act kd (fa :: acts) id bd :: post
  | [], _, h => by cases h
  | .seq q :: k, k', h => by
    simp only [register, Option.map_eq_some_iff] at h
    obtain ⟨k₁, h₁, rfl⟩ := h
    obtain ⟨pre, kd, acts, id, bd, post, hpre, rfl, rfl⟩ := register_shape k h₁
    refine ⟨.seq q :: pre, kd, acts, id, bd, post, fun x hx => ?_, rfl, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · trivial
    · exact hpre x hx
  | .act kd acts id bd :: k, k', h => by
    simp only [register, Option.some.injEq] at h
    exact ⟨[], kd, acts, id, bd, k, fun _ h => (by cases h), rfl, h.symm⟩
  | .loop _ :: _, _, h => by cases h
  | .closing _ _ _ _ :: _, _, h => by cases h

/-- **Registration** (B2.7.1, B2.7.3). From the start of programs whose deferred actions are all at
the level of the statements of an activation (`deferTop`), along any run:

* (a) for every open activation `act kd acts id bd` of a reached control state, `acts` reversed,
  that is the actions in registration order, is a prefix of `topDefers` of its body `bd`;
* (b) every registration step adds its action to the first activation under pending sequences, an
  open one, and changes no other item: no activation being closed (`register_shape`). -/
theorem registration {S : ScopeOps I} {cfg cfg' : SConfig I}
    {tr : List (StepLabel I × SConfig I)} (hr : SRun S cfg tr cfg')
    (hst : ∀ c th, cfg.thr c = some th → ∃ p : SProg I, p.deferTop = true ∧ th = SThread.start p) :
    (∀ c th, cfg'.thr c = some th → ∀ kd acts id bd, SKont.act kd acts id bd ∈ th.kont →
      acts.reverse <+: bd.topDefers) ∧
    (∀ {fa : DeferFilter × SProg I} {k k' : List (SKont I)}, register fa k = some k' →
      ∃ pre kd acts id bd post, (∀ x ∈ pre, SKont.IsSeq x) ∧
        k = pre ++ .act kd acts id bd :: post ∧ k' = pre ++ .act kd (fa :: acts) id bd :: post) := by
  have h₀ : cfg.AllReg := by
    intro c th hth
    obtain ⟨p, hp, rfl⟩ := hst c th hth
    exact ⟨forms_start (P := DtP) hp, regTh_start p⟩
  exact ⟨fun c th hth _ _ _ _ hm => regTh_acts ((allReg_run hr h₀) c th hth).2 hm,
    fun h => register_shape _ h⟩

end Ern.ControlFlow
