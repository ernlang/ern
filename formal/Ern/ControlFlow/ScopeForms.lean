import Ern.ControlFlow.ScopeStep

/-!
# Structured control: preserved forms, steps of one context, classes and units

Exploratory formalization of block B2 of the control flow design text, sections B2.4.1, B2.6.1,
B2.7 and B2.8.1, on any operation interface.

* `sstep_frame`: a step leaves the other contexts unchanged, and the interface state when it is not
  an operation step (B2.8.1; B1.3.8).
* `trap_global`, `blocked_no_step`, `fail_keeps_kont`, `free_no_fail`: the trap is global, a request
  that is `reject` or not enabled blocks its context, a failure step leaves the continuation
  unchanged, a terminal request has no failure step (B2.4.1, B2.7.2).
* `unit_item_removed`, `free_removes`: an item of a unit leaves a continuation only through the
  terminal request of the unit, which removes it and it alone (B2.8.1 step 4).
* `Forms P`: a program predicate `P` (well-formedness or the place of the deferred actions)
  extended to control states; `forms_step`: it is preserved by every step (B2.6.1, B2.7.3);
  `head_ne_unresolved`, `ctl_progress`: under well-formedness no head is `unresolved` and every
  control head has a control step.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Steps of a configuration -/

/-- **Control and failure steps** (B2.8.1; B1.3.8): a step leaves the control state of every
context other than the one it names unchanged, and leaves the interface state unchanged when it is
not an operation step. -/
theorem sstep_frame {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I}
    (hs : SStep S cfg l cfg') :
    (∀ d, d ≠ l.ctx → cfg'.thr d = cfg.thr d) ∧ (¬ l.IsOp → cfg'.st = cfg.st) := by
  cases hs with
  | ctl _ _ _ _ hcfg =>
    subst hcfg
    exact ⟨fun d hd => sget_sset_ne hd _, fun _ => rfl⟩
  | op _ _ _ _ _ hcfg =>
    subst hcfg
    exact ⟨fun d hd => sget_sset_ne hd _, fun h => absurd trivial h⟩
  | fail _ _ _ _ hcfg =>
    subst hcfg
    exact ⟨fun d hd => sget_sset_ne hd _, fun _ => rfl⟩

/-- **The trap is global** (B2.4.1; B1.2.8): once a context of the configuration has trapped, the
configuration has no step, for that context or any other. -/
theorem trap_global {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I}
    (ht : cfg.SomeTrapped) : ¬ SStep S cfg l cfg' := by
  intro hs
  cases hs with
  | ctl hn _ _ _ _ => exact hn ht
  | op hn _ _ _ _ _ => exact hn ht
  | fail hn _ _ _ _ => exact hn ht

/-- A request with a successful step is neither `reject` nor not enabled (B1.2.4). -/
theorem step_not_blocked {r : I.Req} {c : Nat} {o : I.Obs r} {st st' : I.State}
    (h : I.step r c o st st') : ¬ I.reject r c o st ∧ ¬ I.notEnabled r c o st := by
  rcases I.classes r c o st with ⟨_, _, hr, hn⟩ | ⟨hs, _, _, _⟩ | ⟨hs, _, _, _⟩ | ⟨hs, _, _, _⟩
  · exact ⟨hr, hn⟩
  · exact absurd ⟨st', h⟩ hs
  · exact absurd ⟨st', h⟩ hs
  · exact absurd ⟨st', h⟩ hs

/-- A request of class `fail` is neither `reject` nor not enabled (B1.2.4). -/
theorem fail_not_blocked {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State}
    (h : I.fail r c o st) : ¬ I.reject r c o st ∧ ¬ I.notEnabled r c o st := by
  rcases I.classes r c o st with ⟨_, hf, _, _⟩ | ⟨_, _, hr, hn⟩ | ⟨_, hf, _, _⟩ | ⟨_, hf, _, _⟩
  · exact absurd h hf
  · exact ⟨hr, hn⟩
  · exact absurd h hf
  · exact absurd h hf

/-- **A blocked request blocks its context** (B2.4.1, B2.7.2; B1.3.8): if the request in front of
`c` is `reject` or not enabled for every observation, `c` has no step: neither a closing nor a
completion. -/
theorem blocked_no_step {S : ScopeOps I} {cfg : SConfig I} {c : Nat} {th : SThread I}
    {r : I.Req} {h : Option (SHandler I)} (hth : cfg.thr c = some th) (hh : th.head S = .req r h)
    (hb : ∀ o, I.reject r c o cfg.st ∨ I.notEnabled r c o cfg.st) {l : StepLabel I}
    {cfg' : SConfig I} (hl : l.ctx = c) : ¬ SStep S cfg l cfg' := by
  intro hs
  cases hs with
  | @ctl _ d th₀ _ _ hd hh₀ _ _ =>
    simp only [StepLabel.ctx] at hl; subst hl
    simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
    rw [hh] at hh₀; cases hh₀
  | @op _ d th₀ r₀ h₀ o _ _ _ hd hh₀ hst _ _ =>
    simp only [StepLabel.ctx] at hl; subst hl
    simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
    rw [hh] at hh₀; cases hh₀
    have := step_not_blocked hst
    exact (hb o).elim this.1 this.2
  | @fail _ d th₀ r₀ h₀ o _ hd hh₀ hf _ =>
    simp only [StepLabel.ctx] at hl; subst hl
    simp only [SConfig.thr] at hd hth; rw [hth] at hd; cases hd
    rw [hh] at hh₀; cases hh₀
    have := fail_not_blocked hf
    exact (hb o).elim this.1 this.2

/-- A failure step of one context leaves its continuation unchanged (B1.3.4). -/
theorem tstep_fail_kont {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    (h : TStep S c th l th') (hl : ∃ r o, l = .fail c r o) : th'.kont = th.kont := by
  cases h with
  | ctl _ _ => obtain ⟨_, _, h⟩ := hl; cases h
  | op _ _ _ _ _ => obtain ⟨_, _, h⟩ := hl; cases h
  | fail _ _ =>
    rename_i hh
    rename_i hd
    cases ‹SHandler I› <;> rfl

/-- **A failure step leaves the continuation unchanged** (B2.4.1; B1.3.4): after the failure step
of a request of `c`, in particular of the allocation of a `scope`, the continuation of `c` and the
interface state are unchanged: no activation is opened. -/
theorem fail_keeps_kont {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {r : I.Req}
    {o : I.Obs r} {th : SThread I} (hs : SStep S cfg (.fail c r o) cfg')
    (hth : cfg.thr c = some th) :
    ∃ th', cfg'.thr c = some th' ∧ th'.kont = th.kont ∧ cfg'.st = cfg.st := by
  obtain ⟨th', h', hc, -⟩ := sstep_thr hs hth
  exact ⟨th', h', tstep_fail_kont (hc rfl) ⟨r, o, rfl⟩, (sstep_frame hs).2 id⟩

/-- **A terminal request has no failure step** (B2.8.1 step 4; B2.7.2): a context whose focus is a
completion, in particular one in front of the closing of a unit with no action left, has no
failure step, whatever the class of its request: the terminal request has no failure handling.
In particular, under `ScopeOps.Regular`, the terminal request is `ok`, `reject` or not enabled,
and has no failure step. -/
theorem free_no_fail {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th : SThread I}
    (hth : cfg.thr c = some th) (hf : th.focus = .ret) {r : I.Req} {o : I.Obs r} :
    ¬ SStep S cfg (.fail c r o) cfg' := by
  intro hs
  obtain ⟨th', -, hc, -⟩ := sstep_thr hs hth
  have hc := hc rfl
  cases hc with
  | fail _ hh =>
    rcases (head_handler hh).2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> rw [hf] at h <;> cases h

/-! ## Items of units -/

theorem itemsOf_seq {q : SProg I} {k : List (SKont I)} : itemsOf (.seq q :: k) = itemsOf k := rfl
theorem itemsOf_loop {b : SProg I} {k : List (SKont I)} : itemsOf (.loop b :: k) = itemsOf k := rfl
theorem itemsOf_act {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
    {k : List (SKont I)} : itemsOf (.act kd acts id bd :: k) = (kd, id) :: itemsOf k := rfl
theorem itemsOf_closing {kd : AKind} {rest : List (SProg I)} {res : ARes} {id : Nat}
    {k : List (SKont I)} : itemsOf (.closing kd rest res id :: k) = (kd, id) :: itemsOf k := rfl

/-- Registering an action keeps the activations of a continuation (B2.7.1). -/
theorem register_items {fa : DeferFilter × SProg I} :
    ∀ (k : List (SKont I)) {k' : List (SKont I)}, register fa k = some k' → itemsOf k' = itemsOf k
  | [], _, h => by cases h
  | .seq q :: k, _, h => by
    simp only [register] at h
    cases hr : register fa k with
    | none => rw [hr] at h; cases h
    | some k₁ =>
      rw [hr] at h; cases h
      rw [itemsOf_seq, itemsOf_seq, register_items _ hr]
  | .loop _ :: _, _, h => by cases h
  | .act _ _ _ _ :: _, _, h => by cases h; rfl
  | .closing _ _ _ _ :: _, _, h => by cases h

/-- The activations a step of one context removes from its continuation (B2.8.1): only the item
in front of a completion, when it is being closed with no action left; an item of a unit only
through the successful step of its terminal request, which leaves the continuation under it. -/
theorem tstep_items {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    (h : TStep S c th l th') {x : AKind × Nat} (hx : x ∈ itemsOf th.kont)
    (hx' : x ∉ itemsOf th'.kont) :
    th.focus = .ret ∧ ∃ res k, th.kont = .closing x.1 [] res x.2 :: k ∧
      (((∀ r, x.1 ≠ .unit r) ∧ l = .ctl c) ∨
        ∃ u o w, x.1 = .unit u ∧ l = .op c (S.freeReq u).1 o w ∧ th'.kont = k) := by
  cases h with
  | ctl hh hc =>
    cases ctlStep_shape hc with
    | skip _ => exact absurd hx hx'
    | seq _ => exact absurd hx hx'
    | ite _ => exact absurd hx hx'
    | xfer _ => exact absurd hx hx'
    | block _ => exact absurd (List.mem_cons_of_mem _ hx) hx'
    | loop _ => exact absurd (List.mem_cons_of_mem _ hx) hx'
    | defer _ hr =>
      exact absurd (by show x ∈ itemsOf _; rw [register_items _ hr]; exact hx) hx'
    | retSeq _ hk =>
      rw [hk, itemsOf_seq] at hx; exact absurd hx hx'
    | retAct _ hk =>
      rw [hk, itemsOf_act] at hx
      exact absurd (by show x ∈ itemsOf (SKont.closing _ _ _ _ :: _); rw [itemsOf_closing]; exact hx) hx'
    | retStart _ hk =>
      rw [hk, itemsOf_closing] at hx
      exact absurd (by
        show x ∈ itemsOf (SKont.act _ _ _ _ :: SKont.closing _ _ _ _ :: _)
        rw [itemsOf_act, itemsOf_closing]; exact List.mem_cons_of_mem _ hx) hx'
    | @retEnd kd res id k _ hf hk hnu hres =>
      rw [hk, itemsOf_closing] at hx
      rcases List.mem_cons.1 hx with rfl | hx₂
      · exact ⟨hf, res, k, hk, .inl ⟨hnu, rfl⟩⟩
      · exfalso; apply hx'; clear hx
        cases hres with
        | doneIter => rw [itemsOf_loop] at hx₂; exact List.mem_cons_of_mem _ hx₂
        | doneOther _ => exact hx₂
        | brk => exact hx₂
        | next => rw [itemsOf_loop] at hx₂; exact List.mem_cons_of_mem _ hx₂
        | named => exact hx₂
        | blockHit => exact hx₂
        | blockMiss _ => exact hx₂
        | unit => exact hx₂
    | xferSeq _ hk =>
      rw [hk, itemsOf_seq] at hx; exact absurd hx hx'
    | xferAct _ hk _ =>
      rw [hk, itemsOf_act] at hx
      exact absurd (by show x ∈ itemsOf (SKont.closing _ _ _ _ :: _); rw [itemsOf_closing]; exact hx) hx'
  | @op r h o w v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs hx' ⊢
    cases hs with
    | op _ _ => exact absurd hx hx'
    | scope _ _ => exact absurd (List.mem_cons_of_mem _ hx) hx'
    | @free u res id k hf hk hr =>
      rw [hk, itemsOf_closing] at hx
      rcases List.mem_cons.1 hx with rfl | hx₂
      · subst hr; exact ⟨hf, res, k, hk, .inr ⟨u, o, w, rfl, rfl, rfl⟩⟩
      · exact absurd hx₂ hx'
  | fail _ _ =>
    rename_i hh
    cases ‹SHandler I› <;> exact absurd hx hx'

/-- **A unit, a terminal request** (B2.8.1 step 4): if an item of kind `unit r` and identity `ι` is
in the continuation of `c` before a step and no longer after it, that step is the operation step
of `c` on `freeReq r`, taken in front of the closing of that item with no action left; the
continuation after it is the one under the item. -/
theorem unit_item_removed {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I} {c : Nat}
    {th th' : SThread I} {r ι : Nat} (hs : SStep S cfg l cfg') (hth : cfg.thr c = some th)
    (hth' : cfg'.thr c = some th') (hx : (.unit r, ι) ∈ itemsOf th.kont)
    (hx' : (.unit r, ι) ∉ itemsOf th'.kont) :
    (∃ o w, l = .op c (S.freeReq r).1 o w) ∧ th.focus = .ret ∧
      ∃ res k, th.kont = .closing (.unit r) [] res ι :: k ∧ th'.kont = k := by
  obtain ⟨th₁, h₁, hc, hn⟩ := sstep_thr hs hth
  rw [hth'] at h₁; cases h₁
  by_cases hl : l.ctx = c
  · obtain ⟨hf, res, k, hk, hcase⟩ := tstep_items (hc hl) hx hx'
    rcases hcase with ⟨hnu, -⟩ | ⟨u, o, w, hu, hl', hk'⟩
    · exact absurd rfl (hnu r)
    · cases hu
      exact ⟨⟨o, w, hl'⟩, hf, res, k, hk, hk'⟩
  · rw [hn hl] at hx'; exact absurd hx hx'

/-- **The terminal request removes its item and it alone** (B2.8.1 step 4): an operation step of
`c` taken in front of `closing (unit r) [] res ι` is a step of `freeReq r`; the continuation of `c`
after it is the one under the item, and its focus is what follows the closing. -/
theorem free_removes {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th : SThread I}
    {u : Nat} {res : ARes} {ι : Nat} {k : List (SKont I)} {r : I.Req} {o : I.Obs r} {w : Nat}
    (hs : SStep S cfg (.op c r o w) cfg') (hth : cfg.thr c = some th) (hf : th.focus = .ret)
    (hk : th.kont = .closing (.unit u) [] res ι :: k) :
    r = (S.freeReq u).1 ∧ ∃ th', cfg'.thr c = some th' ∧ th'.kont = k ∧ th'.focus = res.after := by
  obtain ⟨th', h', hc, -⟩ := sstep_thr hs hth
  have hc := hc rfl
  generalize hl : (StepLabel.op c r o w : StepLabel I) = l at hc
  cases hc with
  | ctl _ _ => cases hl
  | fail _ _ => cases hl
  | @op r₀ h₀ o₀ w₀ v st hh =>
    cases hl
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs h' ⊢
    cases hs with
    | op h₁ _ => rw [hf] at h₁; cases h₁
    | scope h₁ _ => rw [hf] at h₁; cases h₁
    | free _ hk' hr =>
      rw [hk] at hk'; cases hk'
      exact ⟨hr, _, h', rfl, rfl⟩

/-! ## Forms of control states -/

/-- The targets an activation of kind `kd` offers to its body, above the targets `sc` offered to
the activation (B2.2.2, B2.6.1): none for a root activation, `brk` and `next` for an iteration,
`named n` for the block `n`, none for a unit (`scope` offers no boundary). -/
def AKind.offers : AKind → List Target → List Target
  | .root, _ => []
  | .iter, sc => .brk :: .next :: sc
  | .block n, sc => .named n :: sc
  | .unit _, sc => sc

/-- The targets a continuation offers to the program running above it (B2.6.1, B2.7.3): the body
of an action runs in a root activation, which offers none. -/
def kscope : List (SKont I) → List Target
  | [] => []
  | .seq _ :: k => kscope k
  | .loop _ :: k => kscope k
  | .act kd _ _ _ :: k => kd.offers (kscope k)
  | .closing _ _ _ _ :: _ => []

/-- The first item of the continuation other than a sequence is an open activation. -/
def ActBelow : List (SKont I) → Prop
  | .seq _ :: k => ActBelow k
  | .act _ _ _ _ :: _ => True
  | _ => False

/-- The first item of the continuation is a loop. -/
def LoopHead : List (SKont I) → Prop
  | .loop _ :: _ => True
  | _ => False

/-- What follows the closing of an activation of kind `kd` on `k` is resolvable: a transfer is
not in progress through a root activation and targets a boundary the activation offered. -/
def ResOk (P : SProg I → List Target → Prop) (kd : AKind) (k : List (SKont I)) : ARes → Prop
  | .done => True
  | .going t cls => kd ≠ .root ∧ P (.xfer t cls) (kd.offers (kscope k))

/-- The items of a continuation satisfy `P` (B2.6.1, B2.7.3): every pending sequence, loop body
and action, with the targets offered to it; every iteration is right above its loop, and every
loop right under an iteration; every pending sequence runs above an open activation. -/
def KOk (P : SProg I → List Target → Prop) : List (SKont I) → Prop
  | [] => True
  | .seq q :: k => P q (kscope k) ∧ ActBelow k ∧ ¬ LoopHead k ∧ KOk P k
  | .loop b :: k => P b (.brk :: .next :: kscope k) ∧ ¬ LoopHead k ∧ KOk P k
  | .act kd acts _ _ :: k => (∀ fa ∈ acts, P fa.2 []) ∧ (kd = .iter ↔ LoopHead k) ∧ KOk P k
  | .closing kd rest res _ :: k =>
    (∀ a ∈ rest, P a []) ∧ (kd = .iter ↔ LoopHead k) ∧ ResOk P kd k res ∧ KOk P k

/-- The focus satisfies `P` with the targets the continuation offers; a running program runs above
an open activation. -/
def FocusOk (P : SProg I → List Target → Prop) (k : List (SKont I)) : SFocus I → Prop
  | .run p => P p (kscope k) ∧ ActBelow k
  | .ret => True
  | .xfer t cls => P (.xfer t cls) (kscope k)

/-- A program predicate extended to a control state (B2.6.1, B2.7.3). -/
structure Forms (P : SProg I → List Target → Prop) (th : SThread I) : Prop where
  kont : KOk P th.kont
  noLoop : ¬ LoopHead th.kont
  focus : FocusOk P th.kont th.focus

/-- The closure properties of a program predicate that the steps use. -/
structure ProgPred (P : SProg I → List Target → Prop) : Prop where
  seq : ∀ {p q : SProg I} {sc : List Target}, P (.seq p q) sc → P p sc ∧ P q sc
  ite : ∀ {b : Env → Bool} {p q : SProg I} {sc : List Target}, P (.ite b p q) sc → P p sc ∧ P q sc
  op : ∀ {req : Env → ReqOf I .plain} {w : Env → Nat} {x : Option Nat} {p : SProg I}
    {sc : List Target}, P (.op req w x (.cont p)) sc → P p sc
  scopeH : ∀ {a : ReqOf I .plain} {x : Nat} {p b : SProg I} {sc : List Target},
    P (.scope a x (.cont p) b) sc → P p sc
  scopeB : ∀ {a : ReqOf I .plain} {x : Nat} {h : SHandler I} {b : SProg I} {sc : List Target},
    P (.scope a x h b) sc → P b sc
  block : ∀ {n : Nat} {b : SProg I} {sc : List Target}, P (.block n b) sc → P b (.named n :: sc)
  loop : ∀ {b : SProg I} {sc : List Target}, P (.loop b) sc → P b (.brk :: .next :: sc)
  defer : ∀ {f : DeferFilter} {a : SProg I} {sc : List Target}, P (.defer f a) sc → P a []
  named : ∀ {n : Nat} {cls : ExitClass} {sc : List Target},
    P (.xfer (.named n) cls) (.brk :: .next :: sc) → P (.xfer (.named n) cls) sc
  miss : ∀ {t : Target} {n : Nat} {cls : ExitClass} {sc : List Target}, t ≠ .named n →
    P (.xfer t cls) (.named n :: sc) → P (.xfer t cls) sc

/-- Well-formedness as a program predicate (B2.6.1, B2.7.3). -/
def WfP (p : SProg I) (sc : List Target) : Prop := p.wf sc = true

/-- The place of the deferred actions as a program predicate (B2.7.1). -/
def DtP (p : SProg I) (_ : List Target) : Prop := p.deferTop = true

theorem wfP_pred : ProgPred (I := I) WfP where
  seq h := by simp only [WfP, SProg.wf, Bool.and_eq_true] at h; exact h
  ite h := by simp only [WfP, SProg.wf, Bool.and_eq_true] at h; exact h
  op h := by simp only [WfP, SProg.wf, SHandler.wf] at h; exact h
  scopeH h := by simp only [WfP, SProg.wf, SHandler.wf, Bool.and_eq_true] at h; exact h.1
  scopeB h := by simp only [WfP, SProg.wf, Bool.and_eq_true] at h; exact h.2
  block h := h
  loop h := h
  defer h := h
  named h := by
    simp only [WfP, SProg.wf, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with h | h | h
    · cases h
    · cases h
    · exact h
  miss hne h := by
    simp only [WfP, SProg.wf, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with h | h
    · exact absurd h hne
    · exact h

theorem dtP_pred : ProgPred (I := I) DtP where
  seq h := by simp only [DtP, SProg.deferTop, Bool.and_eq_true] at h; exact h
  ite h := by simp only [DtP, SProg.deferTop, Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩
  op h := by simp only [DtP, SProg.deferTop, SHandler.deferTop, Bool.and_eq_true] at h; exact h.2
  scopeH h := by
    simp only [DtP, SProg.deferTop, SHandler.deferTop, Bool.and_eq_true] at h; exact h.1.2
  scopeB h := by simp only [DtP, SProg.deferTop, Bool.and_eq_true] at h; exact h.2
  block h := h
  loop h := h
  defer h := h
  named _ := rfl
  miss _ _ := rfl

theorem selectActs_mem {cls : ExitClass} {acts : List (DeferFilter × SProg I)} {a : SProg I}
    (h : a ∈ selectActs cls acts) : ∃ fa ∈ acts, fa.2 = a := by
  unfold selectActs at h
  obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 h
  exact ⟨fa, (List.mem_filter.1 hfa).1, rfl⟩

/-- Registering an action keeps the forms of a continuation (B2.7.1). -/
theorem register_forms {P : SProg I → List Target → Prop} {fa : DeferFilter × SProg I}
    (hfa : P fa.2 []) : ∀ (k : List (SKont I)) {k' : List (SKont I)}, register fa k = some k' →
      KOk P k → KOk P k' ∧ kscope k' = kscope k ∧ (LoopHead k' ↔ LoopHead k) ∧
        (ActBelow k' ↔ ActBelow k)
  | [], _, h, _ => by cases h
  | .seq q :: k, _, h, hk => by
    simp only [register] at h
    cases hr : register fa k with
    | none => rw [hr] at h; cases h
    | some k₁ =>
      rw [hr] at h; cases h
      obtain ⟨h1, h2, h3, h4⟩ := register_forms hfa _ hr hk.2.2.2
      refine ⟨⟨?_, h4.2 hk.2.1, ?_, h1⟩, h2, Iff.rfl, h4⟩
      · show P q (kscope k₁); rw [h2]; exact hk.1
      · intro hl; exact hk.2.2.1 (h3.1 hl)
  | .loop _ :: _, _, h, _ => by cases h
  | .act kd acts id bd :: k, _, h, hk => by
    cases h
    refine ⟨⟨?_, hk.2.1, hk.2.2⟩, rfl, Iff.rfl, Iff.rfl⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hfa
    · exact hk.1 x hx
  | .closing _ _ _ _ :: _, _, h, _ => by cases h

/-- **Forms are preserved by every step** (B2.6.1, B2.7.3): for well-formedness and for the place
of the deferred actions, and for any program predicate with the same closure properties. -/
theorem forms_step {P : SProg I → List Target → Prop} (hP : ProgPred P) {S : ScopeOps I}
    {c : Nat} {th th' : SThread I} {l : StepLabel I} (hf : Forms P th) (h : TStep S c th l th') :
    Forms P th' := by
  obtain ⟨hk, hnl, hfo⟩ := hf
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | skip _ => exact ⟨hk, hnl, trivial⟩
    | seq hfc =>
      rw [hfc] at hfo
      exact ⟨⟨(hP.seq hfo.1).2, hfo.2, hnl, hk⟩, id, (hP.seq hfo.1).1, hfo.2⟩
    | @ite b p q hfc =>
      rw [hfc] at hfo
      refine ⟨hk, hnl, ?_, hfo.2⟩
      cases b th.env
      · exact (hP.ite hfo.1).2
      · exact (hP.ite hfo.1).1
    | xfer hfc => rw [hfc] at hfo; exact ⟨hk, hnl, hfo.1⟩
    | block hfc =>
      rw [hfc] at hfo
      exact ⟨⟨fun _ h => (by cases h), ⟨fun h => (by cases h), fun h => absurd h hnl⟩, hk⟩, id,
        hP.block hfo.1, trivial⟩
    | loop hfc =>
      rw [hfc] at hfo
      exact ⟨⟨fun _ h => (by cases h), ⟨fun _ => trivial, fun _ => rfl⟩, hP.loop hfo.1, hnl, hk⟩,
        id, hP.loop hfo.1, trivial⟩
    | defer hfc hr =>
      rw [hfc] at hfo
      obtain ⟨h1, -, h3, -⟩ := register_forms (hP.defer hfo.1) _ hr hk
      exact ⟨h1, fun h => hnl (h3.1 h), trivial⟩
    | retSeq _ hkk =>
      rw [hkk] at hk
      exact ⟨hk.2.2.2, hk.2.2.1, hk.1, hk.2.1⟩
    | retAct hfc hkk =>
      rw [hkk] at hk
      refine ⟨⟨fun a ha => ?_, hk.2.1, trivial, hk.2.2⟩, id, by show FocusOk P _ th.focus; rw [hfc]; trivial⟩
      obtain ⟨fa, hfa, rfl⟩ := selectActs_mem ha
      exact hk.1 fa hfa
    | retStart _ hkk =>
      rw [hkk] at hk
      exact ⟨⟨fun _ h => (by cases h), ⟨fun h => (by cases h), fun h => (by cases h)⟩,
        fun a ha => hk.1 a (List.mem_cons_of_mem _ ha), hk.2.1, hk.2.2.1, hk.2.2.2⟩, id,
        hk.1 _ (List.mem_cons_self ..), trivial⟩
    | retEnd _ hkk hnu hres =>
      rw [hkk] at hk
      obtain ⟨-, hit, hro, hk⟩ := hk
      cases hres with
      | doneIter =>
        exact ⟨⟨fun _ h => (by cases h), ⟨fun _ => trivial, fun _ => rfl⟩, hk⟩, id, hk.1, trivial⟩
      | doneOther hne => exact ⟨hk, fun h => hne (hit.2 h), trivial⟩
      | brk => exact ⟨hk.2.2, hk.2.1, trivial⟩
      | next =>
        exact ⟨⟨fun _ h => (by cases h), ⟨fun _ => trivial, fun _ => rfl⟩, hk⟩, id, hk.1, trivial⟩
      | named => exact ⟨hk.2.2, hk.2.1, hP.named hro.2⟩
      | blockHit => exact ⟨hk, fun h => (by cases hit.2 h), trivial⟩
      | blockMiss hne => exact ⟨hk, fun h => (by cases hit.2 h), hP.miss hne hro.2⟩
      | unit => exact absurd rfl (hnu _)
    | xferSeq hfc hkk =>
      rw [hkk] at hk hfo; rw [hfc] at hfo
      exact ⟨hk.2.2.2, hk.2.2.1, by show FocusOk P _ th.focus; rw [hfc]; exact hfo⟩
    | xferAct hfc hkk hne =>
      rw [hkk] at hk hfo; rw [hfc] at hfo
      exact ⟨⟨fun a ha => by
        obtain ⟨fa, hfa, rfl⟩ := selectActs_mem ha
        exact hk.1 fa hfa, hk.2.1, ⟨hne, hfo⟩, hk.2.2⟩, id, trivial⟩
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op _ _ => exact ⟨hk, hnl, trivial⟩
    | scope hfc _ =>
      rw [hfc] at hfo
      exact ⟨⟨fun _ h => (by cases h), ⟨fun h => (by cases h), fun h => absurd h hnl⟩, hk⟩, id,
        hP.scopeB hfo.1, trivial⟩
    | @free u res _ _ _ hkk _ =>
      rw [hkk] at hk
      obtain ⟨-, hit, hro, hk⟩ := hk
      refine ⟨hk, fun h => (by cases hit.2 h), ?_⟩
      cases res with
      | done => trivial
      | going t cls => exact hro.2
  | @fail r h o hh =>
    rcases (head_handler hh).2 with ⟨_, _, _, hfc, _⟩ | ⟨_, _, _, hfc, _⟩
    · rw [hfc] at hfo
      cases h with
      | cont p => exact ⟨hk, hnl, hP.op hfo.1, hfo.2⟩
      | trap => exact ⟨hk, hnl, by show FocusOk P _ th.focus; rw [hfc]; exact hfo⟩
    · rw [hfc] at hfo
      cases h with
      | cont p => exact ⟨hk, hnl, hP.scopeH hfo.1, hfo.2⟩
      | trap => exact ⟨hk, hnl, by show FocusOk P _ th.focus; rw [hfc]; exact hfo⟩

/-- The start of a program satisfying `P` with no target satisfies the forms (B2.8.1). -/
theorem forms_start {P : SProg I → List Target → Prop} {p : SProg I} (hp : P p []) :
    Forms P (SThread.start p) :=
  ⟨⟨fun _ h => (by cases h), ⟨fun h => (by cases h), fun h => (by cases h)⟩, trivial⟩, id, hp, trivial⟩

/-- **No `unresolved` head** (B2.6.1, B2.7.3): under well-formedness, a control state is never in
front of a transfer it cannot resolve, nor of a loop. -/
theorem head_ne_unresolved {S : ScopeOps I} {th : SThread I} (hf : Forms WfP th) :
    th.head S ≠ .unresolved := by
  obtain ⟨hk, hnl, hfo⟩ := hf
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases trapped with
  | true => intro h; cases h
  | false =>
  cases focus with
  | run p => cases p <;> intro h <;> cases h
  | ret =>
    cases kont with
    | nil => intro h; cases h
    | cons x k =>
      cases x with
      | seq _ => intro h; cases h
      | loop _ => exact absurd trivial hnl
      | act _ _ _ _ => intro h; cases h
      | closing kd rest _ _ => cases kd <;> cases rest <;> intro h <;> cases h
  | xfer t cls =>
    cases kont with
    | nil => simp only [FocusOk, WfP, SProg.wf, kscope] at hfo; cases hfo
    | cons x k =>
      cases x with
      | seq _ => intro h; cases h
      | loop _ => exact absurd trivial hnl
      | closing _ _ _ _ => simp only [FocusOk, WfP, SProg.wf, kscope] at hfo; cases hfo
      | act kd _ _ _ =>
        cases kd with
        | root => simp only [FocusOk, WfP, SProg.wf, kscope, AKind.offers] at hfo; cases hfo
        | iter => intro h; cases h
        | block _ => intro h; cases h
        | unit _ => intro h; cases h

/-- Registering an action in a continuation whose first item other than a sequence is an open
activation succeeds (B2.7.1). -/
theorem register_some {fa : DeferFilter × SProg I} :
    ∀ (k : List (SKont I)), ActBelow k → ∃ k', register fa k = some k'
  | [], h => absurd h id
  | .seq q :: k, h => by
    obtain ⟨k', hk'⟩ := register_some (fa := fa) k h
    exact ⟨.seq q :: k', by simp only [register, hk', Option.map_some]⟩
  | .act _ _ _ _ :: _, _ => ⟨_, rfl⟩
  | .loop _ :: _, h => absurd h id
  | .closing _ _ _ _ :: _, h => absurd h id

/-- **Every control head has a control step** (B2.4 to B2.8.1): under the forms of any program
predicate, a control state whose head is `ctl` has a control step; the `Option` of `ctlStep` is
never `none` there. -/
theorem ctl_progress {P : SProg I → List Target → Prop} {S : ScopeOps I} {th : SThread I}
    (hf : Forms P th) (hh : th.head S = .ctl) : ∃ th', th.ctlStep = some th' := by
  obtain ⟨hk, hnl, hfo⟩ := hf
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases trapped with
  | true => cases hh
  | false =>
  cases focus with
  | run p =>
    cases p with
    | defer f a =>
      obtain ⟨k', hk'⟩ := register_some (fa := (f, a)) _ hfo.2
      exact ⟨_, by show (register (f, a) kont).map _ = _; rw [hk']; rfl⟩
    | op _ _ _ _ => cases hh
    | scope _ _ _ _ => cases hh
    | skip => exact ⟨_, rfl⟩
    | seq _ _ => exact ⟨_, rfl⟩
    | ite _ _ _ => exact ⟨_, rfl⟩
    | loop _ => exact ⟨_, rfl⟩
    | xfer _ _ => exact ⟨_, rfl⟩
    | block _ _ => exact ⟨_, rfl⟩
  | ret =>
    cases kont with
    | nil => cases hh
    | cons x k =>
      cases x with
      | seq _ => exact ⟨_, rfl⟩
      | loop _ => cases hh
      | act _ _ _ _ => exact ⟨_, rfl⟩
      | closing kd rest res _ =>
        cases rest with
        | cons _ _ => exact ⟨_, rfl⟩
        | nil =>
          obtain ⟨-, hit, hro, -⟩ := hk
          cases kd with
          | unit _ => cases hh
          | root =>
            cases res with
            | done => exact ⟨_, rfl⟩
            | going _ _ => exact absurd rfl hro.1
          | block n =>
            cases res with
            | done => exact ⟨_, rfl⟩
            | going t _ =>
              by_cases ht : t = .named n
              · exact ⟨_, by simp only [SThread.ctlStep, resume, ht, ↓reduceIte]; rfl⟩
              · exact ⟨_, by simp only [SThread.ctlStep, resume, ht, ↓reduceIte]; rfl⟩
          | iter =>
            have hl := hit.1 rfl
            cases k with
            | nil => exact absurd hl id
            | cons y k =>
              cases y with
              | loop b =>
                cases res with
                | done => exact ⟨_, rfl⟩
                | going t _ => cases t <;> exact ⟨_, rfl⟩
              | seq _ => exact absurd hl id
              | act _ _ _ _ => exact absurd hl id
              | closing _ _ _ _ => exact absurd hl id
  | xfer t cls =>
    cases kont with
    | nil => cases hh
    | cons x k =>
      cases x with
      | seq _ => exact ⟨_, rfl⟩
      | loop _ => cases hh
      | closing _ _ _ _ => cases hh
      | act kd _ _ _ => cases kd <;> first | exact ⟨_, rfl⟩ | cases hh

/-- Every control state of the configuration satisfies the forms of `P`. -/
def SConfig.AllForms (P : SProg I → List Target → Prop) (cfg : SConfig I) : Prop :=
  ∀ c th, cfg.thr c = some th → Forms P th

/-- The forms of every context are preserved by a step of the configuration. -/
theorem allForms_step {P : SProg I → List Target → Prop} (hP : ProgPred P) {S : ScopeOps I}
    {cfg cfg' : SConfig I} {l : StepLabel I} (hs : SStep S cfg l cfg') (hf : cfg.AllForms P) :
    cfg'.AllForms P := by
  intro c th' hth'
  cases hth : cfg.thr c with
  | none => rw [sstep_thr_none hs hth] at hth'; cases hth'
  | some th =>
    obtain ⟨th₁, h₁, hc, hn⟩ := sstep_thr hs hth
    rw [hth'] at h₁; cases h₁
    by_cases hl : l.ctx = c
    · exact forms_step hP (hf c th hth) (hc hl)
    · rw [hn hl]; exact hf c th hth

/-- The forms of every context are preserved along a run. -/
theorem allForms_run {P : SProg I → List Target → Prop} (hP : ProgPred P) {S : ScopeOps I} :
    ∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)}, SRun S cfg tr cfg' →
      cfg.AllForms P → cfg'.AllForms P
  | _, _, _, .nil, hf => hf
  | _, _, _, .cons hs hr, hf => allForms_run hP hr (allForms_step hP hs hf)

/-- Every context of the configuration starts a well-formed program in which every deferred
action is at the level of the statements of an activation (B2.8.1). -/
def SConfig.StartsWf (cfg : SConfig I) : Prop :=
  ∀ c th, cfg.thr c = some th → ∃ p : SProg I, p.wf [] = true ∧ th = SThread.start p

/-- **Preserved forms** (B2.6.1, B2.7.3): well-formedness and the place of the deferred actions,
extended to control states, are preserved by every step of a configuration. From the start of
well-formed programs, along any run, no context has the head `unresolved`. -/
theorem forms_preserved {S : ScopeOps I} :
    (∀ {cfg cfg' : SConfig I} {l : StepLabel I}, SStep S cfg l cfg' →
      cfg.AllForms WfP → cfg'.AllForms WfP) ∧
    (∀ {cfg cfg' : SConfig I} {l : StepLabel I}, SStep S cfg l cfg' →
      cfg.AllForms DtP → cfg'.AllForms DtP) ∧
    (∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)}, SRun S cfg tr cfg' →
      cfg.StartsWf → ∀ c th, cfg'.thr c = some th → th.head S ≠ .unresolved) := by
  refine ⟨fun hs hf => allForms_step wfP_pred hs hf, fun hs hf => allForms_step dtP_pred hs hf,
    fun hr hst c th hth => head_ne_unresolved (allForms_run wfP_pred hr ?_ c th hth)⟩
  intro c th hth
  obtain ⟨p, hp, rfl⟩ := hst c th hth
  exact forms_start hp

end Ern.ControlFlow
