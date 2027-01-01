import Ern.ControlFlow.Withdrawal

/-!
# Programs without launch nor mutex

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.2, B7.3, B7.19–21. A plan bars the operations of a mutex, the launches, or both. The property is on the text of the declarations; every control that an execution of such
a program reaches has it, so no transition is one of the barred ones (`barred_run`). A program that bars the launches has the executions of one context (`Program.Bars.unlaunched`), and one that bars the operations of a mutex keeps the
administration as it is (`Program.Bars.unlocked`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {X : Type} {mx la : Bool}

/-- The head is an operation of a mutex (B7.19–21). -/
def Head.isMutex : Head Θ X → Bool
  | .mutex _ => true
  | _ => false

/-- The plan has no operation of a mutex if `mx`, and no launch if `la`, in its alternatives and in the bodies of its actions too (B7.3, B7.19–21). -/
def Plan.Bars (mx la : Bool) : Plan Θ X → Prop
  | .op h _ p q => (mx && h.isMutex) = false ∧ p.Bars mx la ∧ q.Bars mx la
  | .seq p q | .cond _ p q | .edge _ p q => p.Bars mx la ∧ q.Bars mx la
  | .loop p | .block _ _ p | .scope _ p | .register _ p => p.Bars mx la
  | .launch _ _ => la = false
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ => True

instance Plan.instDecidableBars : (p : Plan Θ X) → Decidable (p.Bars mx la)
  | .op h _ p q =>
    haveI := Plan.instDecidableBars p
    haveI := Plan.instDecidableBars q
    inferInstanceAs (Decidable ((mx && h.isMutex) = false ∧ p.Bars mx la ∧ q.Bars mx la))
  | .seq p q | .cond _ p q | .edge _ p q =>
    haveI := Plan.instDecidableBars p
    haveI := Plan.instDecidableBars q
    inferInstanceAs (Decidable (p.Bars mx la ∧ q.Bars mx la))
  | .loop p | .block _ _ p | .scope _ p | .register _ p => Plan.instDecidableBars p
  | .launch _ _ => inferInstanceAs (Decidable (la = false))
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ => isTrue trivial

/-- The declared code of a program has the property (B1.6; B4.3). -/
def Program.Bars (mx la : Bool) (P : Program Θ X) : Prop := P.entry.Bars mx la ∧ ∀ g ∈ P.funs, g.body.Bars mx la

instance (P : Program Θ X) : Decidable (P.Bars mx la) := by unfold Program.Bars; infer_instance

theorem Plan.Bars.rebase {a p : Nat} : ∀ {q : Plan Θ X}, q.Bars mx la → (q.rebase a p).Bars mx la
  | .op h _ _ _, hq => ⟨by have := hq.1; cases h <;> exact this, hq.2.1.rebase, hq.2.2.rebase⟩
  | .seq _ _, hq | .cond _ _ _, hq | .edge _ _ _, hq => ⟨hq.1.rebase, hq.2.rebase⟩
  | .loop q, hq | .block _ _ q, hq | .scope _ q, hq | .register _ q, hq => Plan.Bars.rebase (q := q) hq
  | .launch _ _, hq => hq
  | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ | .call _, _ => trivial

theorem Plan.Bars.atEdge {v : Option Way} : ∀ {q : Plan Θ X}, q.Bars mx la → (q.atEdge v).Bars mx la
  | .op _ _ _ _, hq => ⟨hq.1, hq.2.1.atEdge, hq.2.2.atEdge⟩
  | .seq _ _, hq | .cond _ _ _, hq => ⟨hq.1.atEdge, hq.2.atEdge⟩
  | .edge w p q, hq => by
    show (if v = w then p.atEdge v else q.atEdge v).Bars mx la
    split
    · exact hq.1.atEdge
    · exact hq.2.atEdge
  | .loop q, hq | .block _ _ q, hq | .scope _ q, hq => Plan.Bars.atEdge (q := q) hq
  | .register _ _, hq | .launch _ _, hq => hq
  | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ | .call _, _ => trivial

/-- What an activation evaluates has it if the body has it: the prologue has transfers and writes only (B4.5.1–3). -/
theorem Func.bars_code {g : Func Θ X} (h : g.body.Bars mx la) (a p : Nat) (t : Entering) : (g.code a p t).Bars mx la := by
  refine ⟨⟨⟨Bool.and_false _, trivial, trivial⟩, ?_⟩, h.rebase⟩
  induction t.args with
  | nil => exact trivial
  | cons v l ih =>
    refine ⟨?_, ih⟩
    unfold Func.installs
    split
    · exact ⟨Bool.and_false _, trivial, trivial⟩
    · exact ⟨Bool.and_false _, trivial, trivial⟩
    · exact trivial

/-- The property on the actions of an activation, on a continuation, on an active evaluation, and on a control (B1.1.1–3). -/
def Activation.Bars (mx la : Bool) (A : Activation Θ X) : Prop := ∀ a ∈ A.acts, a.body.Bars mx la

def Todo.Bars (mx la : Bool) : Todo Θ X → Prop
  | .fin _ => True
  | .act a => a.body.Bars mx la

def Kont.Bars (mx la : Bool) : Kont Θ X → Prop
  | .seq p | .loop p => p.Bars mx la
  | .block _ _ | .frame _ => True
  | .scope A => A.Bars mx la
  | .closing _ _ A _ t => A.Bars mx la ∧ ∀ x ∈ t, x.Bars mx la

def Cur.Bars (mx la : Bool) : Cur Θ X → Prop
  | .run p => p.Bars mx la
  | .leave _ => True
  | .opening A p => A.Bars mx la ∧ p.Bars mx la
  | .close _ A t => A.Bars mx la ∧ ∀ x ∈ t, x.Bars mx la

def Ctl.Bars (mx la : Bool) (q : Ctl Θ X) : Prop := q.cur.Bars mx la ∧ ∀ κ ∈ q.kont, κ.Bars mx la

theorem Activation.Bars.agenda {A : Activation Θ X} (h : A.Bars mx la) (w : Option Way) : ∀ x ∈ A.agenda w, x.Bars mx la := by
  intro x hx
  cases x with
  | fin e => exact trivial
  | act a => exact h a (mem_agenda hx)

theorem onLexical_bars {f : Activation Θ X → Activation Θ X} (hf : ∀ A, A.Bars mx la → (f A).Bars mx la) :
    ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → (∀ κ ∈ k, κ.Bars mx la) → ∀ κ ∈ k', κ.Bars mx la
  | .scope A :: k, k', h, hk => by
    have h₁ : A.Bars mx la := hk _ (.head _)
    have h₂ : ∀ κ ∈ k, κ.Bars mx la := fun κ h => hk κ (.tail _ h)
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact List.forall_mem_cons.2 ⟨h₁, onLexical_bars hf h' h₂⟩
    · cases h; exact List.forall_mem_cons.2 ⟨hf A h₁, h₂⟩
  | .seq _ :: _, _, h, hk | .loop _ :: _, _, h, hk | .block _ _ :: _, _, h, hk => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨hk _ (.head _), onLexical_bars hf h' fun κ h => hk κ (.tail _ h)⟩
  | .closing _ _ _ _ _ :: _, _, h, _ | .frame _ :: _, _, h, _ | [], _, h, _ => by cases h

/-- A local step keeps the property (B1.1.3). -/
theorem Ctl.Bars.tau {q q' : Ctl Θ X} (hq : q.Bars mx la) (h : tauStep q = some q') : q'.Bars mx la := by
  obtain ⟨hc, hk⟩ := hq
  obtain ⟨-, ⟨d, p, hcur, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
  · rw [hcur] at hc; exact ⟨⟨nofun, hc⟩, hk⟩
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    replace h' : tauCur env pay cur k = some (env', pay', cur', k') := h'
    dsimp only at hc hk ⊢
    clear h
    unfold tauCur at h'
    split at h'
    all_goals (try dsimp only [Ctl.Bars, Cur.Bars] at hc ⊢)
    all_goals first
      | (cases h'; exact ⟨hk _ (.head _), fun κ h => hk κ (.tail _ h)⟩)
      | (cases h'; exact ⟨hk _ (.head _), hk⟩)
      | (cases h'; exact ⟨trivial, fun κ h => hk κ (.tail _ h)⟩)
      | (cases h'; exact ⟨hc.1, List.forall_mem_cons.2 ⟨hc.2, hk⟩⟩)
      | (cases h'; exact ⟨hc.2, hk⟩)
      | (cases h'; exact ⟨hc, List.forall_mem_cons.2 ⟨hc, hk⟩⟩)
      | (cases h'; exact ⟨hc, List.forall_mem_cons.2 ⟨trivial, hk⟩⟩)
      | (cases h'; exact ⟨trivial, hk⟩)
      | (cases h'; exact ⟨⟨hk _ (.head _), Activation.Bars.agenda (hk _ (.head _)) _⟩, fun κ h => hk κ (.tail _ h)⟩)
      | (cases h'; exact ⟨(hc.2 _ (.head _)).atEdge, List.forall_mem_cons.2 ⟨⟨hc.1, fun x h => hc.2 x (.tail _ h)⟩, hk⟩⟩)
      | skip
    case h_5 => obtain ⟨b, -, h'⟩ := Option.map_eq_some_iff.1 h'; cases h'; cases b <;> first | exact ⟨hc.2, hk⟩ | exact ⟨hc.1, hk⟩
    case h_10 => obtain ⟨b, -, h'⟩ := Option.map_eq_some_iff.1 h'; cases h'; exact ⟨trivial, hk⟩
    case h_13 => split at h' <;> cases h' <;> exact ⟨trivial, fun κ h => hk κ (.tail _ h)⟩
    case h_14 =>
      obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h'
      obtain ⟨k₁, h₁, h'⟩ := Option.map_eq_some_iff.1 h'
      cases h'; exact ⟨trivial, onLexical_bars (f := (·.introduce _)) (fun A (h : A.Bars mx la) => (h : ∀ a ∈ A.acts, _)) h₁ hk⟩
    case h_15 =>
      obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h'
      obtain ⟨k₁, h₁, h'⟩ := Option.map_eq_some_iff.1 h'
      cases h'; exact ⟨trivial, onLexical_bars (f := (·.enroll _)) (fun A (h : A.Bars mx la) => List.forall_mem_cons.2 ⟨hc, (h : ∀ a ∈ A.acts, a.body.Bars mx la)⟩) h₁ hk⟩
    case h_16 => split at h' <;> cases h'; exact ⟨hc.2, List.forall_mem_cons.2 ⟨hc.1, hk⟩⟩
    case h_21 A k _ _ =>
      split at h' <;> cases h'
      refine ⟨?_, hk⟩
      cases (by assumption : Option Way) <;> exact trivial
    case h_22 => cases h'

/-- The resumption after an operation keeps it (B1.2; B1.6; B4.4.2), if the declared code has it. -/
theorem Ctl.Bars.resumed {P : Program Θ X} (hP : P.Bars mx la) {q : Ctl Θ X} (hq : q.Bars mx la) (e : Edge) (res : Option LVal) : (resumeDone P q e res).Bars mx la := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  obtain ⟨hc, hk⟩ := hq
  replace hc : cur.Bars mx la := hc
  replace hk : ∀ κ ∈ k, κ.Bars mx la := hk
  have back : ∀ (ph : Phase) (I : Invocation) (k₀ k : List (Kont Θ X)), (∀ κ ∈ k, κ.Bars mx la) → (Ctl.back (⟨ph, env, pay, .run .skip, k₀, n⟩ : Ctl Θ X) I k).Bars mx la := by
    intro ph I k₀ k hk
    unfold Ctl.back
    split
    · exact ⟨trivial, List.forall_mem_cons.2 ⟨trivial, hk⟩⟩
    · exact ⟨trivial, hk⟩
  -- each alternative, stated on the control that it gives
  have mk : ∀ {ph env pay} {cur : Cur Θ X} {k : List (Kont Θ X)} {q : Ctl Θ X}, q = ⟨ph, env, pay, cur, k, n⟩ → cur.Bars mx la → (∀ κ ∈ k, κ.Bars mx la) → q.Bars mx la := by
    rintro _ _ _ _ _ _ rfl h₁ h₂; exact ⟨h₁, h₂⟩
  unfold resumeDone
  dsimp only
  split
  · split
    · exact mk rfl hc hk
    · exact ⟨hP.1, fun _ h => by cases h⟩
  · split
    · exact back _ _ _ _ fun κ h => hk κ (.tail _ h)
    · exact mk rfl hc hk
  · exact mk rfl hc hk
  · split
    · exact back _ _ _ _ fun κ h => hk κ (.tail _ h)
    · exact mk rfl hc hk
  · split
    · rename_i ht
      exact mk (cur := .run _) rfl (Func.bars_code (hP.2 _ (resolve_some (select_some.1 (entering_some.1 ht).1).2.1).1) _ _ _) (List.forall_mem_cons.2 ⟨trivial, hk⟩)
    · exact mk rfl hc hk
  · exact mk rfl trivial hk
  · split
    · exact mk (cur := .run .skip) rfl trivial hk
    · exact mk (cur := .run _) rfl hc.2.1 hk
  · split
    · exact mk (cur := .run _) rfl hc.2 (List.forall_mem_cons.2 ⟨hc.1, hk⟩)
    · exact mk rfl hc hk
  · exact mk (cur := .close _ _ _) rfl ⟨hc.1, fun x h => hc.2 x (.tail _ h)⟩ hk
  · exact mk (cur := .close _ _ _) rfl ⟨hc.1, fun _ h => by cases h⟩ hk
  · exact mk rfl hc hk

end

section
variable {Θ : Contracts} {mx la : Bool} {P : Program Θ Empty} {m : Mach}

theorem EndOp.not_mutex {env : Env} {o : MutexOp (Nat × Nat)} (e : EndOp) : e.request env ≠ some (.mutex o : Demand Θ) := by
  intro h
  cases e <;> (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h)

/-- An operation of a mutex is asked by a head of the plan only (B1.1.7; B7.19–21): neither the boot control, nor the closings, nor the calls ask one. -/
theorem mutex_head {q : Ctl Θ Empty} {o : MutexOp (Nat × Nat)} (h : request P q = some (.core (.mutex o))) : ∃ o' x p r, q.cur = .run (.op (.mutex o') x p r) := by
  by_cases hu : q.phase.User
  · rcases request_user hu h with ⟨hd, x, p, r, hc, hr⟩ | ⟨-, -, -, h⟩ | ⟨_, _, u, d, -, -, hr, h⟩ | ⟨_, _, e, _, _, -, hr, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨I, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨-, -, -, h⟩
    · cases hd with
      | mutex o' => exact ⟨o', x, p, r, hc⟩
      | value => cases hr
      | ext x => exact x.elim
      | fin e => obtain ⟨_, he, h⟩ := Option.map_eq_some_iff.1 hr; cases h; exact absurd he (EndOp.not_mutex _)
      | _ =>
        simp only [Head.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
        grind
    · unfold Program.epilogue at h; split at h <;> cases h
    · cases h
      simp only [UnitDecl.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨_, -, _, -, h⟩ := hr; cases h
    · cases h; exact absurd hr (EndOp.not_mutex _)
    · cases h
    · cases h
    · unfold Invocation.request at h; split at h <;> cases h
    · cases h
    · cases h
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | entry | body => exact absurd trivial hu
    | prep i =>
      unfold request at h; dsimp only at h
      split at h <;> cases h
    | returned | completed => cases (h : none = some _)
    | delivered => unfold request at h; dsimp only at h; split at h <;> simp_all

/-- A transition that is an operation of a mutex comes from such a head (B7.19–21). -/
theorem locks_at {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) (hl : a.Locks) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) :
    ∃ o x p r, q.cur = .run (.op (.mutex o) x p r) := by
  cases h with
  | tau | complete | trap | exhausted => exact hl.elim
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core dm =>
      cases dm with
      | mutex o' => exact mutex_head hr
      | _ => exact hl.elim

/-- The control of a created context has it (B7.3, B7.5). -/
theorem Func.bars_launched {g : Func Θ Empty} (h : g.body.Bars mx la) (a p : Nat) (t : Entering) : (g.launched a p t).Bars mx la := ⟨Func.bars_code h _ _ _, fun _ h => by cases h⟩

/-- A transition keeps the property on every control (B1.1.3). -/
theorem step_bars (hP : P.Bars mx la) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hb : ∀ c q, σ.Q c = some q → q.Bars mx la) :
    ∀ c q, σ'.Q c = some q → q.Bars mx la := by
  intro c q hq
  cases h with
  | @tau d q₀ q₁ hq₀ ht =>
    by_cases hc : c = d
    · subst hc
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq
      subst hq; exact (hb _ _ hq₀).tau ht
    · simp only [Config.next, CtlChange.apply, setAt, hc, ite_false] at hq
      exact hb _ _ hq
  | @complete q₀ hq₀ _ =>
    by_cases hc : c = 0
    · subst hc
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq
      subst hq; exact ⟨(hb _ _ hq₀).1, (hb _ _ hq₀).2⟩
    · simp only [Config.next, CtlChange.apply, setAt, hc, ite_false] at hq
      exact hb _ _ hq
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      by_cases hc : c = d
      · subst hc
        rw [next_core hr hout] at hq
        split at hq
        · cases hq
        · cases hq; exact (hb _ _ hq₀).resumed hP _ _
      · rcases next_others hr hout (st := out.st) (self := if out.retire then none else some (resume P q₀ out.w)) hc with e | ⟨cl, x, t, -, -, ht, -, -, e⟩
        · rw [e] at hq; exact hb _ _ hq
        · rw [e] at hq; cases hq
          exact Func.bars_launched (hP.2 _ (resolve_some (select_some.1 (launching_some.1 ht).1).2.1).1) _ _ _

/-- **No transition of a program that bars them is an operation of a mutex or a launch** (B1.2; B7.3; B7.19–21): the property is read on the declared code. -/
theorem barred_run (hP : P.Bars mx la) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s s' : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') :
    (∀ σ, s = .running σ → ∀ c q, σ.Q c = some q → q.Bars mx la) → ∀ x ∈ h, (mx = true → ¬ x.2.Locks) ∧ (la = true → ¬ x.2.Launches) := by
  induction hr with
  | nil => exact fun _ => nofun
  | @cons σ a s₁ s₂ h hst hr ih =>
    intro hb
    have hb := hb σ rfl
    refine List.forall_mem_cons.2 ⟨?_, ih fun σ' he => by subst he; exact step_bars hP hst hb⟩
    obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases hst with
      | tau h | op h | failed h | trap h | exhausted h | complete h => exact ⟨_, h⟩
    refine ⟨fun hm hl => ?_, fun hm hl => ?_⟩
    · obtain ⟨o, x, p, r, hc⟩ := locks_at hst hl hq
      have := (hb _ _ hq).1
      rw [hc, hm] at this
      cases this.1
    · obtain ⟨-, cl, x, hc⟩ := launches_at hst hl hq
      have := (hb _ _ hq).1
      rw [hc, hm] at this
      cases this

theorem init_bars : ∀ c q, P.init.Q c = some q → q.Bars mx la := by
  intro c q hq
  simp only [Program.init] at hq
  split at hq <;> cases hq
  exact ⟨trivial, fun _ h => by cases h⟩

/-- A program that bars the launches has the executions of one context (B7.3). -/
theorem Program.Bars.unlaunched (hP : P.Bars mx true) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) : Unlaunched h :=
  fun x hx => (barred_run hP hr (fun _ h => by cases h; exact init_bars) x hx).2 rfl

/-- A program that bars the operations of a mutex has none in its executions (B7.19–21). -/
theorem Program.Bars.unlocked (hP : P.Bars true la) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) : ∀ x ∈ h, ¬ x.2.Locks :=
  fun x hx => (barred_run hP hr (fun _ h => by cases h; exact init_bars) x hx).1 rfl

end

end Ern.ControlFlow
