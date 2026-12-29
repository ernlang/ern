import Ern.ControlFlow.Awaited
import Ern.ControlFlow.Verdict

/-!
# Safety of an accepted program with functions (B1.7, B1.8, B4.3, B4.8, B8.4)

* `accepted_split`: an execution of an accepted program is a preparation by its boot control, then the user code of its entry, which is judged from its start;
* `accepted_run`: on every prefix from the initial configuration, each request of the program is legal and no O14 fails: the preparation, the O6 and the O7 of the start, the
  operations of every plan, the calls at every depth, their deliveries and their exits;
* `accepted_calls`: each open invocation satisfies its contract on its actual history, and its destination is intact until its delivery;
* `accepted_stop`: a stop is one that the entry and each open contract permit;
* `accepted_typed`: so on every element of `D(P)`, with the ends that a request announces. No computed verdict is asked for: the acceptance is the third judgment.

The statements are for one context and without extension head.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {D : Dom Θ Empty}

/-- A history in which `c` acts alone respects every interference. -/
theorem respects_alone {F : FactDom Θ Empty} {c : Nat} : ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)}, (∀ x ∈ h, x.2.ctx = c) → Respects F c h s
  | [], _, _ => trivial
  | [_], _, hh => fun hne => absurd (hh _ (.head _)) hne
  | _ :: _ :: _, _, hh => ⟨fun hne => absurd (hh _ (.head _)) hne, respects_alone fun z hz => hh z (.tail _ hz)⟩

/-- Without launch no context is created: if only `0` has a control, it acts alone (B1.1.3). -/
theorem alone_run {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') (hone : Unlaunched h)
    (h₀ : ∀ σ, s = .running σ ∨ s = .stopped σ → ∀ d, d ≠ 0 → σ.Q d = none) :
    (∀ x ∈ h, x.2.ctx = 0) ∧ ∀ σ, s' = .running σ ∨ s' = .stopped σ → ∀ d, d ≠ 0 → σ.Q d = none := by
  have ctx : ∀ {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)}, (∀ d, d ≠ 0 → σ.Q d = none) → Step P (Ext.empty Θ) m σ a s → a.ctx = 0 := by
    intro σ a s hσ h
    refine Decidable.byContradiction fun hn => ?_
    have := hσ _ hn
    cases h with
    | tau h | op h | failed h | trap h | exhausted h => cases h.symm.trans this
    | complete => exact hn rfl
  induction hr with
  | nil => exact ⟨nofun, h₀⟩
  | @cons σ a s₁ s₂ h hst _ ih =>
    have hσ := h₀ σ (.inl rfl)
    have ha := ctx hσ hst
    obtain ⟨i₁, i₂⟩ := ih (fun x hx => hone x (.tail _ hx)) fun σ₁ h₁ d hd => by
      rcases h₁ with rfl | rfl
      · rw [others_same hst (hone _ (.head _)) d (by rw [ha]; exact hd)]; exact hσ d hd
      · cases hst <;> exact hσ d hd
    exact ⟨List.forall_mem_cons.2 ⟨ha, i₁⟩, i₂⟩

/-- The boot control before its preparation of rank `n` (B1.6). -/
def booting (n : Nat) : Ctl Θ Empty := { bootCtl with phase := .prep n }

theorem lone_own {q q' : Ctl Θ Empty} {st : Shared} {c : Nat} (h : (lone q st).Q c = some q') : c = 0 ∧ q' = q := by
  simp only [lone] at h; split at h
  · rename_i hc; cases h; exact ⟨hc, rfl⟩
  · cases h

/-- **An execution of an accepted program** (B1.6, B1.7): it is still in its preparation, at a point of the facts of the boot, or its entry has started, from the state after its O6,
under the premises of the modular judgment. -/
theorem accepted_split {B : Nat → D.Fact} {A C : D.Fact} {Out : Outs D} {O : List D.Ob} (hP : InitContract P) (hv : TableOK D.table m P) (hB : BootOK (D.at []) P B A C)
    (hj : Derives D (Ext.empty Θ) m 0 A (.run P.entry) Out O) (hO : Settled D O) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) :
    (∃ n st, σ = lone (booting n) st ∧ D.γ (B n) 0 [] ⟨fun _ => none, none, st⟩ ∧ n ≤ P.prep.length) ∨
      ∃ σ₁ h₀ h₁, h = h₀ ++ h₁ ∧ Launched P m 0 D Out A P.entry σ₁ ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₁ (.running σ) := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have key : ∀ {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h s' → ∀ {n : Nat} {st : Shared},
      s = .running (lone (booting n) st) → s' = .running σ → D.γ (B n) 0 [] ⟨fun _ => none, none, st⟩ → n ≤ P.prep.length → ControlLive (lone (booting n : Ctl Θ Empty) st) →
      KInvCA st.S → (∃ n st, σ = lone (booting n) st ∧ D.γ (B n) 0 [] ⟨fun _ => none, none, st⟩ ∧ n ≤ P.prep.length) ∨
        ∃ σ₁ h₀ h₁, h = h₀ ++ h₁ ∧ Launched P m 0 D Out A P.entry σ₁ ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₁ (.running σ) := by
    intro s s' h hr
    induction hr with
    | nil => intro n st e e' hp hn _ _; rw [e'] at e; cases e; exact .inl ⟨n, st, rfl, hp, hn⟩
    | @cons σ₀ a s₁ s₂ h hst hr ih =>
      intro n st e e' hp hn hl hk
      cases e
      cases s₁ with
      | stopped σ₂ => obtain ⟨-, rfl⟩ := hr.stopped; cases e'
      | running σ₂ =>
        have hl₂ := controlLive_step hE hl hst
        have hk₂ : KInvCA σ₂.st.S := run_kInvCA hE hP.disjoint (.cons hst (.nil _)) hk
        rcases lone_step (q := booting n) (by nofun) (fun _ h => by simp only [request, booting] at h; split at h <;> cases h <;> trivial) hst with ⟨_, ht, -⟩ | ⟨r, o, w, st', hreq, hs, rfl⟩
        · simp [tauStep, booting, Phase.User] at ht
        · by_cases hlt : n < P.prep.length
          · obtain ⟨⟨src, rg, md⟩, hget⟩ : ∃ x, P.prep[n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
            have : r = .bootDerive src rg md := by simp [request, booting, hget] at hreq; exact hreq.symm
            subst this
            have hres : resumeDone P (booting n) w.1 w.2 = booting (n + 1) := by simp [resumeDone, booting, hlt]
            rw [hres] at hl₂ hr ih
            have hp' := (hB.prep n src rg md hget _ hp).2 o w st' hs
            rcases ih rfl e' hp' hlt hl₂ hk₂ with h' | ⟨σ₁, h₀, h₁, rfl, h₂, h₃⟩
            · exact .inl h'
            · exact .inr ⟨σ₁, _ :: h₀, h₁, rfl, h₂, h₃⟩
          · obtain rfl : n = P.prep.length := by omega
            have : r = .bootEnter P.params P.locals := by simp [request, booting] at hreq; exact hreq.symm
            subst this
            have hres : resumeDone P (booting P.prep.length) w.1 w.2 = ⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ := by simp [resumeDone, booting]
            rw [hres] at hl₂ hr
            have hp' := (hB.enter _ hp).2 o w st' hs
            subst e'
            exact .inr ⟨_, [_], h, rfl, ⟨hv, ⟨⟨O, hj, hO⟩, hl₂, _, rfl, trivial, rfl, rfl, hp'⟩, hk₂⟩, hr⟩
  have hi := init_contentInv hP
  exact key hr (n := 0) (st := P.initShared) rfl rfl hB.start (Nat.zero_le _) hi.2 hi.1.kernel

/-- **The end of the entry of an accepted program** (B1.6; B4.6.1, steps 3 to 5; B5.9.1), from the state where its code starts: at the end of its plan, its next request is legal, and at the O7 that follows
the delivery of its status, this O7 is legal too, and leaves an autonomous status in the base, which carries an alternative of its channel. -/
theorem accepted_epilogue {A C : D.Fact} {B : Nat → D.Fact} {Out : Outs D} (hdd : DDSound Θ.ks.toK) (hB : BootOK (D.at []) P B A C)
    (hC : ∀ C', Out none = some C' → C' = C) {σ₁ σ : Config (Ctl Θ Empty)} (hL : Launched P m 0 D Out A P.entry σ₁) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ₁) h (.running σ)) (hone : Unlaunched h) (halone : ∀ x ∈ h, x.2.ctx = 0) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) :
    (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] → Legal 0 (P.epilogue : Demand Θ) σ.st) ∧
      (q.phase = .delivered → ∃ t, P.status = some t ∧ Legal 0 (.bootExit : Demand Θ) σ.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θ) σ.st o w st' →
        Autonomous (Θ := Θ) st' t.d ∧ ∃ x, t.Carries st' x) := by
  -- the fact of the normal end of the plan
  have fact : ∀ {σ : Config (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {q : Ctl Θ Empty}, Run (Step P (Ext.empty Θ) m) (.running σ₁) h (.running σ) → Unlaunched h →
      (∀ x ∈ h, x.2.ctx = 0) → σ.Q 0 = some q → q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] → D.γ C 0 [] ⟨q.env, q.pay, σ.st⟩ := by
    intro σ h q hr hone ha hq hx
    obtain ⟨os, hi, ht⟩ := modular_run hdd hL.backed hL.holding hr (respects_alone ha) hone.enrolled
    obtain ⟨h₁, h₂, h₃⟩ := hx
    rcases hi.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
    · cases hg with
      | entry _ hg =>
        unfold HoldsAt at hg; rw [h₂, h₃] at hg
        obtain ⟨A₀, O₀, o₀, hj, -, hp, hle₀⟩ := hg
        obtain ⟨A₁, O₁, o, e, -, hle, -, -, hl⟩ := hj.inv
        obtain ⟨C', hC', e'⟩ := (hle.trans hle₀) none A₁ hl
        cases hC C' hC'
        exact e' _ _ (e _ _ hp)
      | body _ _ h => rw [h₃] at h; cases h
      | sent _ _ _ h => rw [h₃] at h; cases h
    all_goals rw [h₁] at h; cases h
  have hexit := hB.exit
  constructor
  · intro hx
    have hp := fact hr hone halone hq hx
    unfold Program.epilogue
    cases hs : P.status with
    | none => rw [hs] at hexit; exact hexit _ hp
    | some t => rw [hs] at hexit; obtain ⟨M, -, h₁, -⟩ := hexit; exact (h₁ _ hp).1
  · -- the last transition is the delivery of the status
    intro hd
    rcases List.eq_nil_or_concat h with rfl | ⟨h', ⟨σ₂, a⟩, rfl⟩
    · cases hr
      obtain ⟨-, -, q₀, hq₀, hu₀, -⟩ := hL.starts
      cases Option.some.inj (hq.symm.trans hq₀)
      rw [hd] at hu₀; exact hu₀.elim
    · rw [List.concat_eq_append] at hr halone hone
      obtain ⟨s₂, hr₁, hr₂⟩ := hr.split
      cases hr₂ with
      | cons hst hr₃ =>
        have hs₃ : ∀ {s₁ : RunState (Ctl Θ Empty)}, Run (Step P (Ext.empty Θ) m) s₁ [] (.running σ) → s₁ = .running σ := fun h => by cases h; rfl
        cases hs₃ hr₃
        have hac : a.ctx = 0 := halone (σ₂, a) (by simp)
        have halone' : ∀ x ∈ h', x.2.ctx = 0 := fun x hx => halone x (List.mem_append_left _ hx)
        obtain ⟨q₂, hq₂⟩ : ∃ q, σ₂.Q 0 = some q := by
          rw [← hac]
          cases hst with
          | tau h | op h | failed h | complete h => exact ⟨_, h⟩
        have hph : ∀ q', σ.Q a.ctx = some q' → q' = q := fun q' h => by rw [hac, hq] at h; exact (Option.some.inj h).symm
        obtain ⟨os, hi, -⟩ := modular_run hdd hL.backed hL.holding hr₁ (respects_alone halone') hone.left.enrolled
        cases hst with
        | @tau d q₀ q₁ h₀ ht =>
          have hac : d = 0 := hac
          subst hac
          cases Option.some.inj (h₀.symm.trans hq₂)
          have := hph q₁ (by simp [Act.ctx, Config.next, CtlChange.apply, setAt])
          subst this
          rw [tauStep_phase ht] at hd
          have := (tauStep_iff.1 ht).1; rw [hd] at this; exact this.elim
        | @complete q₀ h₀ hp =>
          have := hph { q₀ with phase := .completed } (by simp [Act.ctx, Config.next, CtlChange.apply, setAt])
          subst this; cases hd
        | failed => exact (by assumption : Empty).elim
        | @op d q₀ r o out h₀ hreq ho hout =>
          have hac : d = 0 := hac
          subst hac
          cases Option.some.inj (h₀.symm.trans hq₂)
          cases r with
          | ext x => exact x.elim
          | core dm =>
            have hself := next_core (E := Ext.empty Θ) hreq hout (st := out.st)
            obtain ⟨w, hs, hw, -, hf, hrt⟩ := hout
            have hself := hself.symm.trans hq
            split at hself
            · cases hself
            rw [← hs.2.2.2.2.2] at hself
            cases Option.some.inj hself
            have hx : q₂.phase = .entry ∧ q₂.cur = .run .skip ∧ q₂.kont = [] := Classical.byContradiction fun hx => by
              rcases hi.stands q₂ hq₂ with ⟨hu, -⟩ | ⟨h | h | h, -⟩
              · have := (resume_phase (P := P) hu (user_ending hu hreq hx) (.done w.1 w.2)).1
                rw [show resumeDone P q₂ w.1 w.2 = resume P q₂ (.done w.1 w.2) from rfl, this] at hd
                rw [hd] at hu; exact hu
              · simp [request, h] at hreq
              · simp [request, h] at hreq
              · rw [resume_delivered h] at hd; cases hd
            have hp := fact hr₁ hone.left halone' hq₂ hx
            have hdm : dm = P.epilogue := by
              obtain ⟨h₁, h₂, h₃⟩ := hx
              obtain ⟨ph, env, pay, cur, k, nx⟩ := q₂
              simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hreq; rfl
            subst hdm
            rw [resume_epilogue hx] at hd
            cases hst : P.status with
            | none => rw [hst] at hd; cases hd
            | some t =>
              rw [hst] at hexit
              obtain ⟨M, -, h₁, h₂⟩ := hexit
              unfold Program.epilogue at hs; rw [hst] at hs
              obtain ⟨h₃, h₄⟩ := h₂ _ ((h₁ _ hp).2 o w _ hs)
              exact ⟨t, rfl, h₃, h₄⟩

/-- **No rejected request and no failed O14 on the executions of an accepted program** (B1.2, B1.7, B2.1.4, B4.8), recursion included: on every prefix from the initial
configuration, those of a divergence included, each request of the program is legal, the ones of its start and of its end too. Neither the success of a request nor
progress is supposed. -/
theorem accepted_run (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {c : Nat} : ¬ Pending P (Ext.empty Θ) σ c .reject ∧
      ∀ q r, σ.Q c = some q → request P q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st := by
  obtain ⟨B, A, C, Out, O, hB, hj, hC, hw, hO⟩ := hS.checked
  suffices h : ∀ q r, σ.Q c = some q → request P q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st by
    refine ⟨?_, h⟩
    rintro ⟨q, r, hq, hreq, hrej⟩
    cases r with
    | ext x => exact x.elim
    | core r => exact hrej (h q r hq hreq).1
  intro q r hq hreq
  have halone := alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd
  obtain rfl : c = 0 := Decidable.byContradiction fun hc => by rw [halone.2 σ (.inl rfl) c hc] at hq; cases hq
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, hp, hn⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq
    by_cases hlt : n < P.prep.length
    · obtain ⟨⟨src, rg, md⟩, hget⟩ : ∃ x, P.prep[n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
      have : r = .bootDerive src rg md := by simp [request, booting, hget] at hreq; exact hreq.symm
      subst this
      exact ⟨(hB.prep n src rg md hget _ hp).1, id⟩
    · obtain rfl : n = P.prep.length := by omega
      have : r = .bootEnter P.params P.locals := by simp [request, booting] at hreq; exact hreq.symm
      subst this
      exact ⟨(hB.enter _ hp).1, id⟩
  · have hR : Respects (D.at []) 0 h₁ (.running σ) := respects_alone fun x hx => halone.1 x (List.mem_append_right _ hx)
    obtain ⟨os, hi, ht⟩ := modular_run hS.formed.disjoint hL.backed hL.holding hr₁ hR hone.right.enrolled
    have hend := accepted_epilogue hS.formed.disjoint hB hC hL hr₁ hone.right (fun x hx => halone.1 x (List.mem_append_right _ hx)) hq
    rcases hi.stands q hq with ⟨hu, hg⟩ | ⟨h | h | h, -⟩
    · have hm := holding_modular hL.backed (.inl rfl) hi ht hq hu
      refine ⟨?_, hm.noFail r hreq⟩
      by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
      · -- the epilogue
        have : r = P.epilogue := by
          obtain ⟨h₁, h₂, h₃⟩ := id hx
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hreq; rfl
        subst this
        exact hend.1 hx
      · refine hm.legal r hreq hx fun hf => ?_
        subst hf
        have := (finish_end hreq).1
        rw [(entry_stack hS.formed (Ext.empty_lawful m) Ext.empty_keepsBoot hr hq hu).1] at this; cases this
    · simp [request, h] at hreq
    · simp [request, h] at hreq
    · cases (delivered_ask h hreq).2.2
      obtain ⟨t, -, hl, -⟩ := hend.2 h
      exact ⟨hl, id⟩

private theorem unlaunched_upto (hS : SafeAccepted D (Ext.empty Θ) m P) (hN : ∀ f, D.tasks f = none) : ∀ (n : Nat) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)}, h.length = n →
    Run (Step P (Ext.empty Θ) m) (.running P.init) h s → Unlaunched h := by
  intro n
  induction n with
  | zero => intro h s hn _; cases List.eq_nil_of_length_eq_zero hn; exact nofun
  | succ n ih =>
    intro h s hn hr
    rcases List.eq_nil_or_concat h with rfl | ⟨h', ⟨σ, a⟩, rfl⟩
    · cases hn
    rw [List.concat_eq_append] at hr hn ⊢
    obtain ⟨s₁, hr₁, hr₂⟩ := hr.split
    have hs₁ : s₁ = .running σ := by cases hr₂; rfl
    subst hs₁
    have hone : Unlaunched h' := ih (by simpa using hn) hr₁
    have hst : ∃ s₂, Step P (Ext.empty Θ) m σ a s₂ := by cases hr₂ with | cons h _ => exact ⟨_, h⟩
    obtain ⟨s₂, hst⟩ := hst
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hone x hx
    cases List.mem_singleton.1 hx
    intro hl
    obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases hst with
      | tau h | op h | failed h | trap h | exhausted h | complete h => exact ⟨_, h⟩
    obtain ⟨hu, cl, y, hc⟩ := launches_at hst hl hq
    have halone := alone_run hr₁ hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd
    have h0 : a.ctx = 0 := Decidable.byContradiction fun hc => by rw [halone.2 σ (.inl rfl) _ hc] at hq; cases hq
    rw [h0] at hq
    obtain ⟨B, A, C, Out, O, hB, hj, -, -, hO⟩ := hS.checked
    rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr₁ with ⟨n, st, rfl, hp, -⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₃⟩
    · obtain ⟨-, rfl⟩ := lone_own hq; exact hu
    · obtain ⟨os, hi, -⟩ := modular_run hS.formed.disjoint hL.backed hL.holding hr₃ (respects_alone fun x hx => halone.1 x (List.mem_append_right _ hx)) hone.right.enrolled
      rcases hi.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
      · exact stands_unlaunched D.follows hN hg cl y hc
      all_goals rw [h] at hu; exact hu

/-- **An accepted program without contract of task creates no context** (B7.1; B7.3): the domain of the statements on one context is that of these programs. The proof follows the prefixes: a launch is the first one, and the judgment has no rule for it. -/
theorem accepted_unlaunched (hS : SafeAccepted D (Ext.empty Θ) m P) (hN : ∀ f, D.tasks f = none) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) : Unlaunched h := unlaunched_upto hS hN _ rfl hr

/-- **The open calls of an accepted program** (B4.3, B4.6.2–3; B4-O10, O13): on every prefix, each open invocation of the entry, at any depth, satisfies the relation of its contract on
its actual history, and its destination is intact as long as its result is not delivered. -/
theorem accepted_calls (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) :
    ∃ h₀ h₁ os, h = h₀ ++ h₁ ∧ Modular D.table P 0 (records h₁ σ.st) σ q os ∧ Awaited os q σ.st := by
  obtain ⟨B, A, C, Out, O, hB, hj, hC, hw, hO⟩ := hS.checked
  have halone := alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, hp, hn⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
  · obtain ⟨os, hi, ht, hw⟩ := modular_awaited hS.formed.disjoint hL hr₁ (respects_alone fun x hx => halone.1 x (List.mem_append_right _ hx)) hone.right.enrolled
    exact ⟨h₀, h₁, os, rfl, holding_modular hL.backed (.inl rfl) hi ht hq hu, (hw q hq hu).2⟩

/-- **A stop of an accepted program is permitted** (B1-D01, B4.3): by the entry, and by the contract of each open invocation on its actual history. -/
theorem accepted_stop (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) (hs : Step P (Ext.empty Θ) m σ (.trap 0) (.stopped σ')) :
    ∃ h₀ h₁ q os, h = h₀ ++ h₁ ∧ σ.Q 0 = some q ∧ Modular D.table P 0 (records h₁ σ.st) σ q os ∧ (∀ x ∈ os, x.1.Halts x.2 .trap) ∧ ∃ L, D.stops L .trap := by
  obtain ⟨B, A, C, Out, O, hB, hj, hC, hw, hO⟩ := hS.checked
  have halone := alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, hp, hn⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · cases hs with
    | trap hq hu => obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
  · obtain ⟨q, os, hq, -, hm, h₂, h₃⟩ := modular_stop hS.formed.disjoint hL hr₁ (respects_alone fun x hx => halone.1 x (List.mem_append_right _ hx)) hone.right.enrolled hs
    exact ⟨h₀, h₁, q, os, rfl, hq, hm, h₂, h₃⟩

/-- **The exhaustion of the stack in an accepted program** (B4.3; B5.7.1): the configuration is kept, the call that was to be entered is legal, no open invocation is that of this call, and the entry
and each open contract permit the stop. -/
theorem accepted_exhausted (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) (hs : Step P (Ext.empty Θ) m σ (.exhausted 0) (.stopped σ')) :
    σ' = σ ∧ ∃ h₀ h₁ q os cl F t, h = h₀ ++ h₁ ∧ σ.Q 0 = some q ∧ q.cur = .run (.call cl) ∧ P.entering q.env cl = some (F, t) ∧
      Legal 0 (.enter (t.ceded F.sig) F.frame : Demand Θ) σ.st ∧ Modular D.table P 0 (records h₁ σ.st) σ q os ∧ (∀ x ∈ os, x.1.Halts x.2 .exhausted) ∧
      os.map (·.1.frame) = q.calls ∧ σ.st.S.nF ∉ q.calls := by
  obtain ⟨B, A, C, Out, O, hB, hj, hC, hw, hO⟩ := hS.checked
  have halone := alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, hp, hn⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · cases hs with
    | exhausted hq hreq =>
      obtain ⟨-, rfl⟩ := lone_own hq
      exact (enter_call hreq).1.elim
  · obtain ⟨h₂, q, os, cl, F, t, h₃⟩ := modular_exhausted hS.formed.disjoint hL hr₁ (respects_alone fun x hx => halone.1 x (List.mem_append_right _ hx)) hone.right.enrolled hs
    exact ⟨h₂, h₀, h₁, q, os, cl, F, t, rfl, h₃⟩

/-- **On `D(P)`** (B1.8, B4.8): the pre-executions of the typed machine of an accepted program, with their prefixes, their cuts and their infinite elements. No cut has a
rejected request; each request at a cut is legal, and no O14 of it fails; each end that a request announces is admissible (B2.3.2, B3.7.3), those of the O7 of a call included.
The conclusions are those of `verdict_typed`, and the acceptance does not come from a computed verdict. -/
theorem accepted_typed (hS : SafeAccepted D (Ext.empty Θ) .typed P) {t : Trace Θ Empty} (hT : TypedPre P (Ext.empty Θ) t) (hone : ∀ h s, t.Cut h s → Unlaunched h) :
    (∀ c, ¬ t.Demand P (Ext.empty Θ) c .reject) ∧
      ∀ h σ c q r, t.Cut h (.running σ) → σ.Q c = some q → request P q = some (.core r) →
        Legal c r σ.st ∧ ¬ Fails c r σ.st ∧
          match r with
          | .endV p => EndsOK c r σ.st (.endV p)
          | .free p _ => EndsOK c r σ.st (.free p)
          | .bootExit | .exit | .finish => EndsOK c r σ.st .exit
          | .release x => Θ.EndAdmissible ⟨c, σ.st⟩ (carrier σ.st x) (.release x)
          | _ => True := by
  refine ⟨fun c hdm => ?_, fun h σ c q r hcut hq hr => ?_⟩
  · obtain ⟨h, σ, hcut, hrej⟩ := hdm
    exact (accepted_run hS (hT.cut hcut).2 (hone _ _ hcut)).1 hrej
  · obtain ⟨h₁, h₂⟩ := (accepted_run hS (hT.cut hcut).2 (hone _ _ hcut)).2 q r hq hr
    refine ⟨h₁, h₂, ?_⟩
    have := h₁.2.2
    cases r <;> first | exact this | trivial

end Ern.ControlFlow
