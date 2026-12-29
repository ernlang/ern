import Ern.ControlFlow.Assign
import Ern.ControlFlow.Closed
import Ern.ControlFlow.Identity

/-!
# The invocations of an execution (B2.9.1, B4.5.1, B4.6.1)

`specs/ERN_Control_Flow_Specification_v0.md`, B2.8.2, B2.9.1, B3.9.2, B4.5.1 and B4.6.1, on the executions of the machine:

* a caller is suspended as it was at the call, on every prefix, until the O7 of its callee resumes it (`call_suspended`), from
  any point of an invocation;
* the stack of context 0 is that of its open invocations above the frame of the entry and the base (`entry_stack`), and only
  the O7 of the entry leaves it, without open call (`entry_left`);
* each entry creates its own frame, places and root authorities, distinct from those of every other entry of the history,
  whatever the context and the depth of the recursion (`entry_effect`, `entries_apart`); a yielded authority is not
  created there: it keeps its identity, its mode and its footprint;
* an authority or a place that has ended is never active or usable again (`never_again`), and the O7 of a call ends the
  storage of its frame and what this storage owns, transitively (`call_exit_ends`); an O4 ends no storage identity
  (`moved_keeps`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The suspended callers (B4.6.1) -/

/-- The control serves the invocation `I`, or a call that it has opened: the continuations `k` of the caller are below it as
they were, whether its delivery is done or not. -/
def Serves (I : Invocation) (k : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  q.phase.User ∧ ∃ N b, q.kont = N ++ .frame { I with sent := b } :: k

/-- The caller of the invocation `I` has resumed (B4.6.1, step 5): its bindings, its payload and its continuations, so the
activations that these hold, are those that the call set aside. -/
def BackTo (I : Invocation) (k : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  q.phase.User ∧ q.env = I.env ∧ q.pay = I.pay ∧ q.cur = .run .skip ∧ q.kont = k

/-- One step of a context that serves an invocation (B4.6.1): it still does, or the step is the O7 of this invocation and its
caller resumes. No local step and no other operation resumes it. -/
theorem serves_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {I : Invocation}
    {k : List (Kont Θ X)} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hi : Serves I k q) (hq' : σ'.Q a.ctx = some q') :
    Serves I k q' ∨ BackTo I k q' ∧ (I.due.isSome → ∃ N, q.kont = N ++ .frame { I with sent := true } :: k) ∧
      ∃ o ls, a = .op a.ctx (.core .exit) o ls none := by
  obtain ⟨hu, N, b, hk⟩ := hi
  have hne : q.kont ≠ [] := by rw [hk]; simp
  have hu' : q'.phase.User := step_user hE hσ h hq hu hne hq'
  rcases step_move hE hσ h hq hu.begun with ⟨hn, -⟩ | ⟨-, q₁, hm, h₁⟩
  · exact absurd rfl hn
  obtain rfl := h₁ _ hq'
  rcases move_invocation hm hk with ⟨rfl, hc, -, ⟨h₂, h₃, rfl⟩ | ⟨h₂, rfl⟩⟩ | ⟨N', hk', -⟩
  · exact .inl ⟨hu, [], true, rfl⟩
  · refine .inr ⟨⟨hu, rfl, rfl, hc, rfl⟩, fun hd => ⟨[], ?_⟩, ?_⟩
    · rw [hk]
      rcases h₂ with h₂ | h₂
      · simp only at h₂; rw [h₂] at hd; cases hd
      · simp only at h₂; rw [h₂]
    · have ht : tauStep q = none := by
        obtain ⟨ph, env, pay, cur, k', n⟩ := q
        simp only at hc hk; subst hc; subst hk
        cases ph <;> first | rfl | exact hu.elim
      have hr : request P q = some (.core .exit) := by
        have he : ({ I with sent := b } : Invocation).request = (.exit : Demand Θ) := by
          unfold Invocation.request
          rcases h₂ with h₂ | h₂ <;> simp only at h₂ ⊢ <;> rw [h₂] <;> first | rfl | (split <;> first | rfl | simp_all)
        obtain ⟨ph, env, pay, cur, k', n⟩ := q
        simp only at hc hk; subst hc; subst hk
        cases ph <;> first | exact congrArg (fun d => some (Req.core d)) he | exact hu.elim
      cases h with
      | tau hq₀ ht' => cases Option.some.inj (hq₀.symm.trans hq); rw [ht] at ht'; cases ht'
      | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hu; exact hu.elim
      | failed hq₀ hr' => cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr'; cases hr'
      | op hq₀ hr' _ hout =>
        cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr'; cases hr'
        obtain ⟨-, -, -, -, hf, -⟩ := hout
        exact ⟨_, _, by rw [hf]; rfl⟩
  · exact .inl ⟨hu', N', b, hk'⟩

/-- **A caller is suspended as it was at the call** (B4.6.1), on every prefix of every execution, from any point where a context
serves the invocation `I` above the continuations `k`, however deep and whatever the calls that its callee opens: either the
context still serves it at each configuration, or there is a first one where it does not, and there the caller has resumed
with its bindings, its payload and its continuations. A segment that starts inside a call and pops a frame that was already
there is included. -/
theorem call_suspended {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat} {I : Invocation}
    {k : List (Kont Θ X)} {σ : Config (Ctl Θ X)} {q : Ctl Θ X} {s : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hi : Serves I k q) :
    ((∀ x ∈ h, ∀ q', x.1.Q c = some q' → Serves I k q') ∧ ∀ q', ctlAt c s = some q' → Serves I k q') ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ BackTo I k q₁ ∧
        ∀ x ∈ h₁, ∀ q', x.1.Q c = some q' → Serves I k q' := by
  refine run_segment hE (I := Serves I k) (O := BackTo I k) (fun q h => h.1.begun)
    (fun hσ hs hd hq hi hq' => ?_) hr σ q rfl hσ hq hi
  subst hd
  exact (serves_step hE hσ hs hq hi hq').imp id fun h => h.1

/-! ## The entry of the program (B1.6, B2.8.2, B2.9.1) -/

/-- While the entry of a program runs, the stack of context 0 is made of the frames of its open calls, the current one first,
then of the frame of the entry, then of the base, which is not current (B1.6, B2.9.1). -/
theorem entry_stack {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hP : InitContract P) (hE : E.Lawful m) (hB : E.KeepsBoot)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {q : Ctl Θ X}
    (hr : Run (Step P E m) (.running P.init) h (.running σ)) (hq : σ.Q 0 = some q) (hu : q.phase.User) :
    q.phase = .entry ∧ ∃ e, σ.st.S.stk 0 = q.calls ++ [e, 0] := by
  obtain ⟨q₀, hq₀, hp⟩ := (run_bootInv hP hE hB hr σ (.inl rfl)).boot
  rw [hq] at hq₀; cases hq₀
  cases hph : q.phase with
  | entry => rw [hph] at hp; exact ⟨rfl, hp.1⟩
  | body => rw [hph] at hp; exact hp.elim
  | _ => rw [hph] at hu; exact hu.elim

/-- **The user code of the entry ends with its epilogue only** (B1.6, B2.8.2, B2.9.1; B5.9.1): at the end of the entry plan, with no
open call, it is the O4 of the status, after which the O7 of the entry alone remains, or this O7, which gives back the base. The O7 of a
call leaves the frame of its callee, and context 0 stays in its entry. -/
theorem entry_ends {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hP : InitContract P) (hE : E.Lawful m) (hB : E.KeepsBoot)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ σ' : Config (Ctl Θ X)} {q q' : Ctl Θ X} {a : Act Θ X}
    (hr : Run (Step P E m) (.running P.init) h (.running σ)) (hs : Step P E m σ a (.running σ')) (hq : σ.Q 0 = some q)
    (hu : q.phase.User) (hq' : σ'.Q 0 = some q') (hu' : ¬ q'.phase.User) :
    (∃ o ls, a = .op 0 (.core P.epilogue) o ls none) ∧ q.cur = .run .skip ∧ q.kont = [] ∧
      ∃ e, σ.st.S.stk 0 = [e, 0] ∧ ((P.status = none ∧ q'.phase = .returned ∧ σ'.st.S.stk 0 = [0]) ∨
        (P.status ≠ none ∧ q'.phase = .delivered ∧ σ'.st.S.stk 0 = [e, 0])) := by
  have hi := run_bootInv hP hE hB hr σ (.inl rfl)
  obtain ⟨hph, e, he⟩ := entry_stack hP hE hB hr hq hu
  have hctx : a.ctx = 0 := Decidable.byContradiction fun hn => by
    rw [step_keeps hE hs hn (by rw [live_iff_life.1 ((hi.live 0).1 (by simp [hq]))]; simp), hq] at hq'
    cases hq'; exact hu' hu
  have hk : q.kont = [] := Classical.byContradiction fun hk => hu' (step_user hE hi.live hs (hctx ▸ hq) hu hk (hctx ▸ hq'))
  have ha : (∃ o ls, a = .op 0 (.core P.epilogue) o ls none) ∧ q.cur = .run .skip := by
    cases hs with
    | tau hq₀ ht =>
      simp only [Act.ctx] at hctx; subst hctx
      rw [hq] at hq₀; cases hq₀
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      rw [← hq', tauStep_phase ht] at hu'; exact absurd hu hu'
    | complete hq₀ hp => rw [hq] at hq₀; cases hq₀; rw [hp] at hu; exact hu.elim
    | failed hq₀ hr' _ =>
      simp only [Act.ctx] at hctx; subst hctx
      rw [hq] at hq₀; cases hq₀
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      exact absurd (hq' ▸ (by unfold resumeFail; split <;> exact hu)) hu'
    | @op d q₀ r o out hq₀ hr' _ hout =>
      simp only [Act.ctx] at hctx; subst hctx
      rw [hq] at hq₀; cases hq₀
      rcases request_position hr' with ⟨n, hn, -⟩ | ⟨-, hcur, -, rfl⟩ | ⟨hn, -⟩ | ⟨-, hc, -⟩
      · rw [hph] at hn; cases hn
      · obtain ⟨-, -, -, -, hf, -⟩ := hout; exact ⟨⟨o, _, by rw [hf]; rfl⟩, hcur⟩
      · rw [hph] at hn; cases hn
      · exfalso
        have hret : out.retire = false := by
          cases hrt : out.retire with
          | false => rfl
          | true =>
            exfalso
            have hne : ∀ e q₂, out.fresh = some (e, q₂) → e ≠ 0 := by
              rintro e q₂ hf rfl
              cases r with
              | core _ => obtain ⟨-, -, -, -, hn, -⟩ := hout; rw [hn] at hf; cases hf
              | ext x args =>
                exact lifeOf_ne_none.2 (Nat.lt_of_not_le fun hge => not_live_of_ge hge
                  ((hi.live 0).1 (by rw [hq]; simp))) (hE.fresh _ _ _ _ _ _ _ _ hout hf)
            unfold Config.next CtlChange.apply at hq'
            cases hf : out.fresh with
            | none => rw [hf] at hq'; simp [hrt] at hq'
            | some eq => obtain ⟨d, q₂⟩ := eq; rw [hf] at hq'; simp [hrt, Ne.symm (hne d q₂ hf)] at hq'
        have hq'' : q' = resume P q out.w := by
          have hne : ∀ e q₂, out.fresh = some (e, q₂) → e ≠ 0 := by
            rintro e q₂ hf rfl
            cases r with
            | core _ => obtain ⟨-, -, -, -, hn, -⟩ := hout; rw [hn] at hf; cases hf
            | ext x args =>
              exact lifeOf_ne_none.2 (Nat.lt_of_not_le fun hge => not_live_of_ge hge
                ((hi.live 0).1 (by rw [hq]; simp))) (hE.fresh _ _ _ _ _ _ _ _ hout hf)
          unfold Config.next CtlChange.apply at hq'
          cases hf : out.fresh with
          | none => rw [hf] at hq'; simpa [hret] using hq'.symm
          | some eq => obtain ⟨d, q₂⟩ := eq; rw [hf] at hq'; simpa [hret, Ne.symm (hne d q₂ hf)] using hq'.symm
        rw [hq'', (resume_phase hu hc out.w).1] at hu'; exact hu' hu
  obtain ⟨⟨o, ls, ha⟩, hcur⟩ := ha
  have hc : q.calls = [] := by simp [Ctl.calls, hk, framesOf]
  rw [hc] at he
  cases hs with
  | tau | complete | failed => cases ha
  | @op d q₀ r o' out hq₀ hr' _ hout =>
    simp only [Act.op.injEq] at ha
    obtain ⟨rfl, rfl, -⟩ := ha
    rw [hq] at hq₀; cases hq₀
    have hf : out.fresh = none := by obtain ⟨-, -, -, -, hf, -⟩ := hout; exact hf
    refine ⟨⟨o', out.lbls, by rw [hf]; rfl⟩, hcur, hk, e, he, ?_⟩
    have hw := outRel_core hout
    obtain ⟨res, hsucc, -, -, hf', hrt⟩ := hout
    have hph' : q'.phase = if P.status.isSome then .delivered else .returned := by
      simp only [Config.next, CtlChange.apply, hf', hrt, hw, setAt_same, Option.some.injEq, Bool.false_eq_true, ite_false] at hq'
      rw [← hq']
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hph hcur hk; subst hph; subst hcur; subst hk
      rfl
    cases hst : P.status with
    | none =>
      rw [epilogue_none hst] at hsucc
      refine .inl ⟨rfl, by rw [hph', hst]; rfl, ?_⟩
      show out.st.S.stk 0 = _
      rw [(succ_stk hi.kernel hsucc).2 0, ite_eq_left rfl, he]; rfl
    | some t =>
      unfold Program.epilogue at hsucc; rw [hst] at hsucc
      refine .inr ⟨nofun, by rw [hph', hst]; rfl, ?_⟩
      show out.st.S.stk 0 = _
      rw [succ_stk hi.kernel hsucc 0]; exact he

/-- **Only the O7 of the entry leaves it** (B1.6, B2.8.2, B2.9.1), if it declares no status: it is issued at the end of the entry plan, with no open call,
and it gives back the base. The O7 of a call leaves the frame of its callee, and context 0 stays in its entry. -/
theorem entry_left {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hst : P.status = none) (hP : InitContract P) (hE : E.Lawful m) (hB : E.KeepsBoot)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ σ' : Config (Ctl Θ X)} {q q' : Ctl Θ X} {a : Act Θ X}
    (hr : Run (Step P E m) (.running P.init) h (.running σ)) (hs : Step P E m σ a (.running σ')) (hq : σ.Q 0 = some q)
    (hu : q.phase.User) (hq' : σ'.Q 0 = some q') (hu' : ¬ q'.phase.User) :
    (∃ o ls, a = .op 0 (.core .bootExit) o ls none) ∧ q.cur = .run .skip ∧ q.kont = [] ∧
      ∃ e, σ.st.S.stk 0 = [e, 0] ∧ σ'.st.S.stk 0 = [0] := by
  obtain ⟨h₁, h₂, h₃, e, h₄, h₅⟩ := entry_ends hP hE hB hr hs hq hu hq' hu'
  rw [epilogue_none hst] at h₁
  exact ⟨h₁, h₂, h₃, e, h₄, h₅.elim (·.2.2) fun h => absurd hst h.1⟩

/-! ## The counters of the identities (S1 §39–§42) -/

/-- No counter of identities decreases: those of the frames, of the places, of the authorities and of the pinning obligations.
So an identity taken from a counter was never used before (S1 §39–§42, §74). -/
structure Counted (S S' : SC) : Prop where
  frames : S.nF ≤ S'.nF
  places : S.P.length ≤ S'.P.length
  auths : S.A.length ≤ S'.A.length
  pins : S.pins.length ≤ S'.pins.length

theorem Counted.trans {S S' S'' : SC} (h : Counted S S') (h' : Counted S' S'') : Counted S S'' :=
  ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2 h'.2, Nat.le_trans h.3 h'.3, Nat.le_trans h.4 h'.4⟩

/-- An inherited kernel operation decreases neither the counter of the frames nor that of the pinning obligations. -/
theorem opStepC_counted {k : K} {op : KernelOp} {c : Nat} {s s' : SC} (h : opStepC k op c s (.ok s')) :
    s.nF ≤ s'.nF ∧ s.pins.length ≤ s'.pins.length := by
  cases op with
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold storeEffC storeEff; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | enter => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ =>
    obtain ⟨o, hR, ho⟩ := h
    cases o with
    | reject => cases ho
    | fail => cases ho
    | ok t =>
      cases ho
      have pins : ∀ {l : List PinOb} {b : PinOb}, l.length ≤ (l ++ [b]).length := by simp
      have unpins : ∀ {l : List PinOb} {o : Nat} {f : PinOb → PinOb}, l.length ≤ (l.modify o f).length := by simp
      first
        | (cases hR; first
            | exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            | exact ⟨Nat.le_refl _, pins⟩
            | exact ⟨Nat.le_refl _, unpins⟩)
        | (obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
           first
            | exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            | exact ⟨Nat.le_refl _, pins⟩
            | exact ⟨Nat.le_refl _, unpins⟩
            | (unfold releaseEff; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩))

/-- Every inherited transition keeps the authorities that exist, with their modes and their footprints, reactivates none, and
decreases no counter (S1 §42, §58; S2 C2, C4–C8, C13–C19, C23, C39). -/
theorem lstep_counted {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : SC × SyncReg × ArenaReg}
    (h : LStep ks L lbl st st') : Counted st.1 st'.1 ∧ Arena.AKeep st.1.flat st'.1.flat := by
  have hk := (ArenaAux.lstep_keep h).1
  have ha : st.1.A.length ≤ st'.1.A.length := Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ (hk.lt hlt)
  have hp := (lstep_grow h).len
  suffices st.1.nF ≤ st'.1.nF ∧ st.1.pins.length ≤ st'.1.pins.length from ⟨⟨this.1, hp, ha, this.2⟩, hk⟩
  have transfers : ∀ (c : Nat) (vs : List (Nat × Nat)) (t : SC), t.nF ≤ (transfersEff c t vs).nF ∧
      t.pins.length ≤ (transfersEff c t vs).pins.length := by
    intro c vs
    induction vs with
    | nil => exact fun t => ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons v vs ih => exact fun t => ih (transferEffC t c v.1 v.2)
  clear hk ha hp
  cases h with
  | kernel hop => exact opStepC_counted hop
  | spawn hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  | terminate ht => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | join hj => cases hj; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | deriveSync hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | newMutex hn => obtain ⟨-, rfl⟩ := hn; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | acquire ha => obtain ⟨_, _, _, _, rfl⟩ := ha; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | unlock hu =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu
    show _ ≤ (prospectiveUnlock _ _ _).nF ∧ _ ≤ (prospectiveUnlock _ _ _).pins.length
    unfold prospectiveUnlock releaseEff
    dsimp only
    split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | resetLock hr => obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @spawnVal s s' reg ar c ps ls vs hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    have := transfers c vs (spawnCreate s c ls)
    exact ⟨Nat.le_trans (Nat.le_succ _) this.1, this.2⟩
  | newArena hn => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hn; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | issue hi => cases hi with
    | ok _ _ _ h₁ h₂ =>
      have a := opStepC_counted h₁; have b := opStepC_counted h₂
      exact ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2 b.2⟩
  | reset hr =>
    obtain ⟨_, _, -, h₁, h₂, -⟩ := resetStepC_ok (k := ks.toK) hr
    have a := opStepC_counted h₁; have b := opStepC_counted h₂
    exact ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2 b.2⟩
  | readShared => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | writeShared hw => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hw; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cas hc =>
    rcases cas_ok_cases hc with hk | rfl
    · exact opStepC_counted hk
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem lrun_counted {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {ls : List Label}
    (h : LRun ks L st ls st') : Counted st.1 st'.1 ∧ Arena.AKeep st.1.flat st'.1.flat := by
  induction h with
  | nil => exact ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, Arena.akeep_of_eq rfl⟩
  | cons hs _ ih => exact ⟨(lstep_counted hs).1.trans ih.1, (lstep_counted hs).2.trans ih.2⟩

section
variable {P : Program Θ X} {E : Ext Θ X} {m : Mach}

/-- Along every execution (S1 §39–§42, §58), whatever the contexts, no counter of identities decreases, and each authority keeps
its identity, its mode and its footprint, and is not reactivated. -/
theorem run_counted (hE : E.Lawful m) {s s' : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (hr : Run (Step P E m) s h s') : Counted (stateAt s) (stateAt s') ∧ Arena.AKeep (stateAt s).flat (stateAt s').flat := by
  induction hr with
  | nil => exact ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, Arena.akeep_of_eq rfl⟩
  | @cons σ a s₁ s₂ h hs _ ih =>
    have : Counted σ.st.S (stateAt s₁) ∧ Arena.AKeep σ.st.S.flat (stateAt s₁).flat := by
      cases s₁ with
      | running σ' => exact lrun_counted (step_trace hE hs).restricted.run
      | stopped σ' => cases hs <;> exact ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, Arena.akeep_of_eq rfl⟩
    exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩

/-- **Nothing that has ended comes back** (S1 §42, §58; B3.9.2), along every execution without extension form or with one that
keeps the identities: an authority that exists and is not active is active in no later state, and a place that exists and is
not usable is usable in none. -/
theorem never_again (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds) {s s' : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) s h s') (hk : KInvCA (stateAt s)) :
    (∀ a < (stateAt s).A.length, ¬ (stateAt s).flat.Active a → ¬ (stateAt s').flat.Active a) ∧
      ∀ q < (stateAt s).P.length, ¬ (stateAt s).flat.Usable q → ¬ (stateAt s').flat.Usable q := by
  have e : ∀ s : RunState (Ctl Θ X), (sharedAt s).S = stateAt s := fun s => by cases s <;> rfl
  exact ⟨fun a ha hn h => hn ((run_counted hE hr).2.active_back h ha), fun q hq hn => by
    have := (dead_stays hdd hE hI hr (by rw [e]; exact hk) (q := q) (by rw [e]; exact hq) (by rw [e]; exact hn)).2
    rwa [e] at this⟩

/-! ## What an entry creates (S1 §72; B4.5.1) -/

/-- What the O6 of an entry or of a call creates and what it does not (S1 §72; B4.5.1), from the state `S` to `S'`: its frame
is the next one; its places and its root authorities are the next ones, in the shape `ls` of its locals, all of this frame;
the yielded authorities `ps` existed, and keep their identity, their mode, their footprint and their origin: only their
holder changes; and nothing else is created. -/
structure EntryEffect (S S' : SC) (ps : List Nat) (ls : LocalShape) : Prop where
  frame : S'.nF = S.nF + 1
  places : S'.P.length = S.P.length + ls.length
  auths : S'.A.length = S.A.length + (rootIdx ls.toShape).length
  pins : S'.pins = S.pins
  owned : ∀ q, S.P.length ≤ q → q < S'.P.length → FrameOf S'.flat q S.nF
  roots : ∀ (j : Nat) (y : Authority), S.A.length ≤ j → S'.A[j]? = some y →
    y.mode = .modify ∧ y.origin = none ∧ y.holder = .frame S.nF ∧ y.active = true ∧ ∀ l ∈ y.footprint, S.P.length ≤ l
  yielded : ∀ a ∈ ps, ∃ y, S.A[a]? = some y ∧ S'.A[a]? = some { y with holder := .frame S.nF }
  others : ∀ a < S.A.length, a ∉ ps → S'.A[a]? = S.A[a]?

theorem enterEffC_effect {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} (h : EnterPreC S c ps ls) :
    EntryEffect S (enterEffC S c ps ls) ps ls := by
  have hlen : (enterP (S.view c) ls).length = S.P.length + ls.length := enterP_len _ _
  refine ⟨rfl, hlen, ?_, rfl, fun q h₁ h₂ => ?_, fun j y hj hy => ?_, fun a ha => ?_, fun a ha hn => ?_⟩
  · show (enterEff (S.view c) ps ls).A.length = _
    simp [enterEff, length_mapI, SC.view, SC.flat]
  · obtain ⟨pl, hpl⟩ : ∃ pl, (enterP (S.view c) ls)[q]? = some pl := ⟨_, List.getElem?_eq_getElem h₂⟩
    rcases enterP_get hpl with ⟨hlt, -⟩ | ⟨-, i, -, -, rfl⟩
    · exact absurd hlt (Nat.not_lt.2 h₁)
    · exact .frame hpl rfl
  · rcases enter_get (s := S.view c) hy with ⟨hlt, -⟩ | ⟨-, i, -, rfl⟩
    · exact absurd hlt (Nat.not_lt.2 hj)
    · refine ⟨rfl, rfl, rfl, rfl, fun l hl => ?_⟩
      exact Nat.le_trans (Nat.le_add_right _ _) (Frames.partOf_le (mem_footprint.1 hl).2.2)
  · have hp := h.params a ha
    cases hy : S.A[a]? with
    | none => rw [show (S.view c).A[a]? = none from hy] at hp; exact hp.elim
    | some y =>
      refine ⟨y, rfl, ?_⟩
      have := enter_lt (s := S.view c) (ps := ps) (ls := ls) (j := a) (lt_of_getElem? hy)
      rw [show (S.view c).A[a]? = some y from hy] at this
      show (enterEff (S.view c) ps ls).A[a]? = _
      rw [this]; simp [ha, SC.view, SC.flat]
  · have := enter_lt (s := S.view c) (ps := ps) (ls := ls) (j := a) ha
    show (enterEff (S.view c) ps ls).A[a]? = _
    rw [this]
    show Option.map _ S.A[a]? = _
    cases S.A[a]? <;> simp [hn]

/-- The step `a` from the state `st` is the O6 of a new activation, that of the entry or that of a call: it yields the
authorities `ps` and creates the locals `ls` (B1.6, B4.5.1). -/
def Enters? (st : Shared) (a : Act Θ X) (ps : List Nat) (ls : LocalShape) : Prop :=
  ∃ o lbls, a = .op a.ctx (.core (.bootEnter ps ls)) o lbls none ∨
    ∃ s : UnitShape, a = .op a.ctx (.core (.enter ps s)) o lbls none ∧ ls = s.at st.S.P.length

/-- Each entry of an execution creates its own identities (S1 §72; B4.5.1). -/
theorem entry_effect {σ : Config (Ctl Θ X)} {a : Act Θ X} {s : RunState (Ctl Θ X)} {ps : List Nat} {ls : LocalShape}
    (hs : Step P E m σ a s) (he : Enters? σ.st a ps ls) : EntryEffect σ.st.S (stateAt s) ps ls := by
  obtain ⟨o, lbls, he⟩ := he
  cases hs with
  | tau | complete | failed | trap | exhausted => rcases he with h | ⟨_, h, -⟩ <;> cases h
  | @op c q r o' out _ _ _ hout =>
    rcases he with h | ⟨s, h, rfl⟩ <;> simp only [Act.op.injEq] at h <;> obtain ⟨-, rfl, -⟩ := h <;>
      obtain ⟨res, hsucc, -⟩ := hout <;> obtain ⟨hpre, -, -, hS⟩ := kout_ok hsucc.1 hsucc.2.2.1 <;>
      (show EntryEffect σ.st.S out.st.S _ _) <;> rw [hS] <;> exact enterEffC_effect hpre

/-- **Two entries share no identity** (S1 §72; B4.5.1, B4-T10), whatever their contexts, their functions, the depth of the
recursion and what happens between them: the later one has another frame, and all that the first one creates comes before all
that it creates. No name of a function is used twice for an identity. -/
theorem entries_apart (hE : E.Lawful m) {σ₁ σ₂ : Config (Ctl Θ X)} {a₁ a₂ : Act Θ X} {s₁ s₂ : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {ps₁ ps₂ : List Nat} {ls₁ ls₂ : LocalShape} (hs₁ : Step P E m σ₁ a₁ s₁)
    (he₁ : Enters? σ₁.st a₁ ps₁ ls₁) (hr : Run (Step P E m) s₁ h (.running σ₂)) (hs₂ : Step P E m σ₂ a₂ s₂)
    (he₂ : Enters? σ₂.st a₂ ps₂ ls₂) :
    EntryEffect σ₁.st.S (stateAt s₁) ps₁ ls₁ ∧ EntryEffect σ₂.st.S (stateAt s₂) ps₂ ls₂ ∧ σ₁.st.S.nF < σ₂.st.S.nF ∧
      (stateAt s₁).P.length ≤ σ₂.st.S.P.length ∧ (stateAt s₁).A.length ≤ σ₂.st.S.A.length := by
  have c₁ := entry_effect hs₁ he₁
  have hc : Counted (stateAt s₁) σ₂.st.S := (run_counted hE hr).1
  exact ⟨c₁, entry_effect hs₂ he₂, by have := hc.frames; have := c₁.frame; omega, hc.places, hc.auths⟩

/-! ## What an exit ends (S1 §73; B4.6.1) -/

/-- **The O7 of a call ends the storage of its frame** (S1 §73; B3.9.2, B4.6.1): each usable place of the frame that it leaves,
those that the frame owns transitively included, is usable in no later state; and an authority held by this frame or in this
storage is active in none. -/
theorem call_exit_ends (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds) {σ : Config (Ctl Θ X)} {c : Nat} {o : Obs}
    {lbls : List Label} {n : Option Nat} {s s' : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (hk : KInvCA σ.st.S) (hs : Step P E m σ (.op c (.core .exit) o lbls n) s) (hr : Run (Step P E m) s h s') :
    (∀ q, FrameOf σ.st.S.flat q ((σ.st.S.stk c).headD 0) → q < σ.st.S.P.length → ¬ (stateAt s').flat.Usable q) ∧
      ∀ (a : Nat) (y : Authority), σ.st.S.A[a]? = some y → (y.holder = .frame ((σ.st.S.stk c).headD 0) ∨
        ∃ q, y.holder = .place q ∧ FrameOf σ.st.S.flat q ((σ.st.S.stk c).headD 0)) → ¬ (stateAt s').flat.Active a := by
  have hk' : KInvCA (stateAt s) := by
    have := run_kInvCA hE hdd (.cons hs (.nil _)) hk; exact this
  have hc := (run_counted hE (.cons hs (.nil _))).1
  obtain ⟨h₁, h₂⟩ := never_again hdd hE hI hr hk'
  cases hs with
  | @op _ q₀ r o' out _ _ _ hout =>
    obtain ⟨res, hsucc, -⟩ := hout
    obtain ⟨hpre, -, -, hS⟩ := kout_ok hsucc.1 hsucc.2.2.1
    have hdead : ∀ q, FrameOf σ.st.S.flat q ((σ.st.S.stk c).headD 0) → q < σ.st.S.P.length → ¬ out.st.S.flat.Usable q :=
      fun q hf hq hu => ((succ_usable hk hsucc hq).1 hu).2 hf
    refine ⟨fun q hf hq => h₂ q (Nat.lt_of_lt_of_le hq hc.places) (hdead q hf hq), fun a y hy hh =>
      h₁ a (Nat.lt_of_lt_of_le (lt_of_getElem? hy) hc.auths) fun ⟨z, hz, ha⟩ => ?_⟩
    have hz' : (exitEff (σ.st.S.view c)).A[a]? = some z := by
      have : out.st.S.A[a]? = some z := hz
      rw [hS] at this; exact this
    obtain ⟨z₀, hz₀, rfl⟩ := exit_get hz'
    obtain rfl : y = z₀ := Option.some.inj (hy.symm.trans hz₀)
    have hsame := (exitG_same (σ.st.S.view c) (σ.st.S.view c).F.tail a y).2.2
    have hw := (hk'.1.1.2).holders a _ (show (stateAt (.running (σ.next c _ out.st))).flat.A[a]? = _ from hz) ha
    rw [hsame] at hw
    rcases hh with hh | ⟨q, hh, hf⟩ <;> rw [hh] at hw
    · have hstk := (succ_stk hk hsucc).2
      obtain ⟨d, hd⟩ := SC.mem_frames.1 (show (σ.st.S.stk c).headD 0 ∈ out.st.S.frames from hw)
      rw [hstk d] at hd
      obtain ⟨f, l, hfl⟩ := List.exists_cons_of_ne_nil (fun h => hpre.hasCaller (by rw [h]; rfl) : σ.st.S.stk c ≠ [])
      have hnd := SC.stk_nodup hk.1.1.1.nodup c
      rw [hfl] at hnd
      split at hd
      · rw [hfl] at hd; exact (List.nodup_cons.1 hnd).1 hd
      · rename_i hdc
        rw [hfl] at hd
        exact hdc (ReparentAux.stk_unique hk.1.1.1.nodup hd (by rw [hfl]; exact List.mem_cons_self ..))
    · refine hdead q hf ?_ hw
      cases hf <;> exact lt_of_getElem? ‹_›

/-- An O4 ends no storage identity (B3.9.2, B4.5.1; B4-T10): the leaves of its source are `Moved`, and the validity of none
of them is closed. A later initialization of such a leaf is on the same identity. -/
theorem moved_keeps {σ : Config (Ctl Θ X)} {c a src a' dst : Nat} {o : Obs} {lbls : List Label} {n : Option Nat}
    {s : RunState (Ctl Θ X)} (hk : KInvCA σ.st.S) (hs : Step P E m σ (.op c (.core (.transfer a src a' dst)) o lbls n) s)
    (l : Nat) : ¬ EndsValidityV Θ (⟨.op c (.core (.transfer a src a' dst)) o lbls n, σ.st, sharedAt s⟩ : Rec Θ X) l := by
  rintro ⟨h₁, h₂⟩
  cases hs with
  | op _ _ _ hout =>
    obtain ⟨res, hsucc, -⟩ := hout
    exact h₂ ((succ_usable hk hsucc h₁.2.1.lt).2 ⟨h₁.2.1, id⟩)

end

end Ern.ControlFlow
