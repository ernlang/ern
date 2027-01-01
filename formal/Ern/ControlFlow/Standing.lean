import Ern.ControlFlow.Moored
import Ern.ControlFlow.Interrupt

/-!
# A control only knows identities that exist, and a renaming that fixes them changes nothing (B1.5; B1.1.1–3; S1 §49)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5 and B1.1.1–3. A control retains, besides the identities that it can designate, the owner of the unit of each activation, the frame of each invocation and what its call has yielded.

* `Ctl.Stands`: these identities exist; `Ctl.Stands.tau`, `Ctl.Stands.resumed`: each step of the control keeps it; `stands_run`: on every execution;
* `Ctl.over_fixed`: a renaming that fixes the identities of a control changes nothing to it; `Demand.over_fixed`: nor to a request.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The identities that a control retains (B1.1.1–3) -/

/-- The identities of a state. -/
def idsOf (S : SC) : IdSet := ⟨fun a => a < S.A.length, fun p => p < S.P.length⟩

/-- The literals of the preparation of a registered action name identities that exist (B2.7.1–2). -/
def Action.Stands (S : SC) (a : Action Θ X) : Prop := ∀ e ∈ a.decl.prep, e.2.Literal (idsOf S)

/-- The owner of the unit of the activation, if it has one, exists (B2.1.4). -/
structure Activation.Stands (S : SC) (A : Activation Θ X) : Prop where
  owner : ∀ u ∈ A.unit, u.owner < S.P.length
  acts : ∀ a ∈ A.acts, a.Stands S

def Todo.Stands (S : SC) : Todo Θ X → Prop
  | .fin _ => True
  | .act a => a.Stands S

def Kont.Stands (S : SC) : Kont Θ X → Prop
  | .scope A => A.Stands S
  | .closing _ _ A a t => A.Stands S ∧ a.Stands S ∧ ∀ d ∈ t, d.Stands S
  | .frame I => I.frame < S.nF ∧ ∀ a ∈ I.ceded, a < S.A.length
  | _ => True

def Cur.Stands (S : SC) : Cur Θ X → Prop
  | .opening A _ => A.Stands S
  | .close _ A t => A.Stands S ∧ ∀ d ∈ t, d.Stands S
  | _ => True

/-- **What the control retains exists** (B1.1.1–3; B2.1.4; B4.4.2): the owners of its units, the frames of its invocations and what the calls have yielded. -/
def Ctl.Stands (S : SC) (q : Ctl Θ X) : Prop := q.cur.Stands S ∧ ∀ κ ∈ q.kont, κ.Stands S

section
variable {S S' : SC}

theorem idsOf_le (h : Counted S S') : (idsOf S).Le (idsOf S') := ⟨fun _ ha => Nat.lt_of_lt_of_le ha h.auths, fun _ hp => Nat.lt_of_lt_of_le hp h.places⟩

theorem Opd.Literal.mono {R R' : IdSet} (h : R.Le R') : ∀ {o : Opd}, o.Literal R → o.Literal R'
  | .lit _, ho => LVal.Inside.mono h ho
  | .var _, _ | .nth _ _, _ => trivial

theorem Opd.Inside.literal {R : IdSet} {O : Own} : ∀ {o : Opd}, o.Inside R O → o.Literal R
  | .lit _, h => h
  | .var _, _ | .nth _ _, _ => trivial

theorem Action.Stands.mono (h : Counted S S') {a : Action Θ X} (ha : a.Stands S) : a.Stands S' := fun e he => (ha e he).mono (idsOf_le h)

theorem Activation.Stands.mono (h : Counted S S') {A : Activation Θ X} (hA : A.Stands S) : A.Stands S' := ⟨fun u hu => Nat.lt_of_lt_of_le (hA.owner u hu) h.places, fun a ha => (hA.acts a ha).mono h⟩

theorem Todo.Stands.mono (h : Counted S S') : ∀ {t : Todo Θ X}, t.Stands S → t.Stands S'
  | .fin _, _ => trivial
  | .act _, ht => Action.Stands.mono h ht

theorem Kont.Stands.mono (h : Counted S S') : ∀ {κ : Kont Θ X}, κ.Stands S → κ.Stands S'
  | .scope _, hκ => Activation.Stands.mono h hκ
  | .closing _ _ _ _ _, hκ => ⟨hκ.1.mono h, hκ.2.1.mono h, fun d hd => (hκ.2.2 d hd).mono h⟩
  | .frame _, hκ => ⟨Nat.lt_of_lt_of_le hκ.1 h.frames, fun a ha => Nat.lt_of_lt_of_le (hκ.2 a ha) h.auths⟩
  | .seq _, _ | .loop _, _ | .block _ _, _ => trivial

theorem Ctl.Stands.mono (h : Counted S S') {q : Ctl Θ X} (hq : q.Stands S) : q.Stands S' := by
  refine ⟨?_, fun κ hκ => (hq.2 κ hκ).mono h⟩
  have := hq.1
  cases hc : q.cur with
  | run | leave => trivial
  | opening => rw [hc] at this; exact Activation.Stands.mono h this
  | close => rw [hc] at this; exact ⟨this.1.mono h, fun d hd => (this.2 d hd).mono h⟩

/-- What a closing has to do is standing with its activation (B2.8.1). -/
theorem Activation.Stands.agenda {A : Activation Θ X} (h : A.Stands S) (w : Option Way) : ∀ x ∈ A.agenda w, x.Stands S := by
  intro x hx
  cases x with
  | fin e => exact trivial
  | act a => exact h.acts a (mem_agenda hx)

private theorem onLexical_stands {f : Activation Θ X → Activation Θ X} (hf : ∀ A, A.Stands S → (f A).Stands S) : ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → (∀ κ ∈ k, κ.Stands S) → ∀ κ ∈ k', κ.Stands S
  | .scope A :: k, k', h, hk => by
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
      exact List.forall_mem_cons.2 ⟨hk _ (.head _), onLexical_stands hf h₁ fun κ hκ => hk κ (.tail _ hκ)⟩
    · cases h
      exact List.forall_mem_cons.2 ⟨hf A (hk _ (.head _)), fun κ hκ => hk κ (.tail _ hκ)⟩
  | .seq q :: k, k', h, hk | .loop q :: k, k', h, hk | .block _ _ :: k, k', h, hk => by
    obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨trivial, onLexical_stands hf h₁ fun κ hκ => hk κ (.tail _ hκ)⟩
  | .closing _ _ _ _ _ :: _, _, h, _ | .frame _ :: _, _, h, _ | [], _, h, _ => by cases h

/-- **A local step keeps it** (B1.1.3). -/
theorem Ctl.Stands.tau {q q' : Ctl Θ X} (hq : q.Stands S) (h : tauStep q = some q') (hreg : ∀ a p, q.cur = .run (.register a p) → ∀ e ∈ a.prep, e.2.Literal (idsOf S)) : q'.Stands S := by
  obtain ⟨-, ⟨d, p, hcur, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
  · exact ⟨⟨nofun, fun _ h => absurd h List.not_mem_nil⟩, hq.2⟩
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  obtain ⟨hc, hk⟩ := hq
  clear h
  replace h' : tauCur env pay cur k = some (env', pay', cur', k') := h'
  replace hc : cur.Stands S := hc
  replace hk : ∀ κ ∈ k, κ.Stands S := hk
  replace hreg : ∀ a p, cur = .run (.register a p) → ∀ e ∈ a.prep, e.2.Literal (idsOf S) := hreg
  show cur'.Stands S ∧ ∀ κ ∈ k', κ.Stands S
  have rest : ∀ {κ₀ : Kont Θ X} {k₀}, k = κ₀ :: k₀ → ∀ κ ∈ k₀, κ.Stands S := fun e κ hκ => hk κ (e ▸ .tail _ hκ)
  unfold tauCur at h'
  split at h'
  case h_1 | h_3 | h_11 | h_12 => cases h'; exact ⟨trivial, rest rfl⟩
  case h_2 => cases h'; exact ⟨trivial, hk⟩
  case h_4 | h_7 | h_8 => cases h'; exact ⟨trivial, List.forall_mem_cons.2 ⟨trivial, hk⟩⟩
  case h_5 | h_10 => obtain ⟨b, -, h'⟩ := Option.map_eq_some_iff.1 h'; cases h'; exact ⟨trivial, hk⟩
  case h_6 | h_9 => cases h'; exact ⟨trivial, hk⟩
  case h_13 => split at h' <;> cases h' <;> exact ⟨trivial, rest rfl⟩
  case h_14 =>
    obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨k₁, h₁, h'⟩ := Option.map_eq_some_iff.1 h'
    cases h'; exact ⟨trivial, onLexical_stands (f := (·.introduce _)) (fun _ h => ⟨h.owner, h.acts⟩) h₁ hk⟩
  case h_15 =>
    obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨k₁, h₁, h'⟩ := Option.map_eq_some_iff.1 h'
    cases h'
    have ha := hreg _ _ rfl
    exact ⟨trivial, onLexical_stands (f := (·.enroll ⟨_, v, _⟩)) (fun _ h => ⟨h.owner, List.forall_mem_cons.2 ⟨ha, h.acts⟩⟩) h₁ hk⟩
  case h_16 => split at h' <;> cases h'; exact ⟨trivial, List.forall_mem_cons.2 ⟨hc, hk⟩⟩
  case h_17 | h_18 => cases h'; exact ⟨⟨hk _ (.head _), Activation.Stands.agenda (hk _ (.head _)) _⟩, rest rfl⟩
  case h_19 => cases h'; exact ⟨trivial, List.forall_mem_cons.2 ⟨⟨hc.1, hc.2 _ (.head _), fun d hd => hc.2 d (.tail _ hd)⟩, hk⟩⟩
  case h_20 => cases h'; have := hk _ (.head _); exact ⟨⟨this.1, this.2.2⟩, rest rfl⟩
  case h_21 =>
    split at h' <;> cases h'
    refine ⟨?_, hk⟩
    cases (by assumption : Option Way) <;> exact trivial
  case h_22 => cases h'

end

section
variable {P : Program Θ Empty} {m : Mach}

/-- **An operation keeps it** (B1.2; B2.1.4; B4.4.2): the owner of a new unit is an operand of its O14, the frame of an invocation is new, and what the call yields is among the operands of its O6. -/
theorem Ctl.Stands.resumed {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') (hcn : Counted st.S st'.S) {q : Ctl Θ Empty} (hr : request P q = some (.core d)) (hq : q.Stands st.S) : (resumeDone P q w.1 w.2).Stands st'.S := by
  have hq' := hq.mono hcn
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hw := hs.2.2.2.2.2
  clear hq
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  obtain ⟨hc, hk⟩ := hq'
  replace hc : cur.Stands st'.S := hc
  replace hk : ∀ κ ∈ k, κ.Stands st'.S := hk
  have keep : ∀ {ph env pay n} {cur' : Cur Θ Empty}, cur'.Stands st'.S → (⟨ph, env, pay, cur', k, n⟩ : Ctl Θ Empty).Stands st'.S := fun h => ⟨h, hk⟩
  have back : ∀ (ph : Phase) (I : Invocation) (k₀ : List (Kont Θ Empty)), k = .frame I :: k₀ → (Ctl.back (⟨ph, env, pay, cur, k, n⟩ : Ctl Θ Empty) I k₀).Stands st'.S := by
    rintro ph I k₀ rfl
    unfold Ctl.back
    split
    · exact ⟨hc, List.forall_mem_cons.2 ⟨hk (.frame I) (.head _), fun κ hκ => hk κ (.tail _ hκ)⟩⟩
    · exact ⟨hc, fun κ hκ => hk κ (.tail _ hκ)⟩
  by_cases hph : ∃ i, ph = .prep i
  · obtain ⟨i, rfl⟩ := hph
    unfold resumeDone
    dsimp only
    split
    · exact keep hc
    · exact ⟨trivial, fun _ h => absurd h List.not_mem_nil⟩
  unfold resumeDone
  dsimp only
  split
  · exact absurd ⟨_, rfl⟩ hph
  · split
    · exact back _ _ _ rfl
    · exact keep hc
  · exact keep hc
  · split
    · exact back _ _ _ rfl
    · exact keep hc
  · rename_i cl
    split
    · rename_i t f a p ht hres
      refine ⟨trivial, List.forall_mem_cons.2 ⟨?_, hk⟩⟩
      have hd : d = .enter (t.2.ceded t.1.sig) t.1.frame := by
        cases ph <;> first
          | exact absurd ⟨_, rfl⟩ hph
          | (cases hr; done)
          | (obtain ⟨t', ht', h⟩ := Option.map_eq_some_iff.1 hr; cases h; cases Option.some.inj (ht.symm.trans ht'); rfl)
      subst hd
      rw [hw] at hres
      cases hres
      have hen : EnterPreC st.S c (t.2.ceded t.1.sig) (t.1.frame.at st.S.P.length) := hpre
      refine ⟨by rw [hS]; exact Nat.lt_succ_self _, fun a ha => Nat.lt_of_lt_of_le ?_ hcn.auths⟩
      have := hen.params a ha
      cases hy : (st.S.view c).A[a]? with
      | none => rw [hy] at this; exact this.elim
      | some y => exact lt_of_getElem? hy
    · exact keep trivial
  · exact keep trivial
  · exact keep trivial
  · split
    · rename_i A p _ _ _ env' u₀ he
      refine ⟨trivial, List.forall_mem_cons.2 ⟨?_, hk⟩⟩
      obtain ⟨u, hA, hd⟩ : ∃ u, A.decl.unit = some u ∧ u.request env = some d := by
        cases ph <;> first
          | exact absurd ⟨_, rfl⟩ hph
          | (cases hr; done)
          | (obtain ⟨d', hd', h⟩ := Option.map_eq_some_iff.1 hr; cases h; obtain ⟨u, hu', hd'⟩ := Option.bind_eq_some_iff.1 hd'; exact ⟨u, hu', hd'⟩)
      obtain ⟨pr, ow, rfl, h⟩ := Activation.created_eq (S := st.S) (o := o) hA hd
      rw [hw, h] at he
      cases he
      have hal : AllocStatic Θ.ks.toK (st.S.view c) pr ow (u.shape.at st.S.P.length) := hpre
      refine ⟨fun u' hu' => ?_, hc.acts⟩
      cases hu'
      exact Nat.lt_of_lt_of_le hal.ownerUsable.lt hcn.places
    · exact keep hc
  · exact keep ⟨hc.1, fun d hd => hc.2 d (.tail _ hd)⟩
  · exact keep ⟨⟨nofun, hc.1.acts⟩, fun _ h => absurd h List.not_mem_nil⟩
  · exact keep hc

/-! ## The names of a control along a transition (B1.1.3; B4.5.1; B7.3) -/

section
variable {HA HP : Nat → Prop} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty}

/-- **The control of the acting context names shown identities after its transition** (B1.1.3; B1.6), in every phase after the boot. -/
theorem inside_next (hP : P.Local) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) (hS' : a.Follows → Open σ.st.S (shown σ.st.S HA HP)) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) (hb : q.phase.Begun)
    (hi : q.Inside (shown σ.st.S HA HP) .none []) : ∀ q', σ'.Q a.ctx = some q' → q'.Inside (shown σ'.st.S HA HP) .none [] := by
  intro q' hq'
  by_cases hu : q.phase.User
  · exact ((ctl_step hP h hA hPl hq hq' hb hu hS' hi).resolve_right fun hx => hx.1 rfl).2
  · have hle := shown_le (HA := HA) (HP := HP) (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
    have same : ∀ {ph : Phase}, Ctl.Inside (shown σ'.st.S HA HP) .none [] { q with phase := ph } := (hi.mono hle)
    cases h with
    | tau hq₀ ht => cases Option.some.inj (hq₀.symm.trans hq); exact absurd (tauStep_iff.1 ht).1 hu
    | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq, Act.ctx] at hq'; subst hq'; exact same
    | failed => exact (by assumption : Empty).elim
    | @op c q₀ r o out hq₀ hr _ hout =>
      cases Option.some.inj (hq₀.symm.trans hq)
      cases r with
      | ext x => exact x.elim
      | core d =>
        have hn := next_core hr hout (st := out.st)
        rw [show Act.ctx (.op c (.core d) o out.lbls _ : Act Θ Empty) = c from rfl, hn] at hq'
        split at hq'
        · cases hq'
        · cases hq'
          obtain ⟨ph, env, pay, cur, k, n⟩ := q
          cases ph with
          | prep n => exact absurd rfl (hb n)
          | entry | body => exact absurd trivial hu
          | returned | completed => cases cur <;> cases hr
          | delivered => exact same

/-- The control of another context after this transition: its own, or that of a context that the transition creates, which names what its creator has given. -/
theorem inside_other (hP : P.Local) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) {e : Nat} (he : e ≠ a.ctx) {q' : Ctl Θ Empty} (hq' : σ'.Q e = some q')
    (hi : ∀ q, σ.Q e = some q → q.Inside (shown σ.st.S HA HP) .none []) (hl : a.Launches → e = σ.st.S.C.length → ∀ q, σ.Q a.ctx = some q → q.Inside (shown σ.st.S HA HP) .none []) : q'.Inside (shown σ'.st.S HA HP) .none [] := by
  have hc := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  rcases others_cases h he with e' | ⟨h₁, h₂, q, cl, x, t, hq, hu, hcur, ht, hA', hP', e'⟩
  · rw [e'] at hq'; exact (hi q' hq').mono (shown_le hc)
  · rw [e'] at hq'; cases hq'
    exact born_in hP hA hPl hc (hl h₁ h₂ q hq) hcur ht hA' hP'

end

theorem free_ids (S : SC) : (shown S (fun _ => False) fun _ => False).Le (idsOf S) := ⟨fun _ h => And.left h, fun _ h => And.left h⟩

theorem but_free (S : SC) : (shownBut S []).Le (shown S (fun _ => False) fun _ => False) := ⟨fun _ h => And.intro (And.left h) id, fun _ h => And.intro (And.left h) id⟩

/-- What the control names, and what it retains, exists. -/
structure Ctl.Seated (S : SC) (q : Ctl Θ Empty) : Prop where
  stands : q.Stands S
  inside : q.Inside (shown S (fun _ => False) fun _ => False) .none []

/-- **Each transition keeps it** (B1.1.3; B1.6; B7.3), for the control of every context, those that it creates included. The controls of the state that it reaches name existing identities only, once the code has started. -/
theorem seated_step (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hn : ∀ c q, σ'.Q c = some q → q.phase.Begun → NamesExisting σ') (hσ : ∀ c q, σ.Q c = some q → q.Seated σ.st.S) : ∀ c q, σ'.Q c = some q → q.Seated σ'.st.S := by
  have hcn : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have hfree : Open σ.st.S (shown σ.st.S (fun _ => False) fun _ => False) := open_free fun _ _ _ => id
  intro e q' hq'
  by_cases hea : e = a.ctx
  · subst hea
    obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases h with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    have hs := hσ _ q hq
    -- what it retains
    have hst : q'.Stands σ'.st.S := by
      cases h with
      | tau hq₀ ht =>
        cases Option.some.inj (hq₀.symm.trans hq)
        simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq, Act.ctx] at hq'; subst hq'
        refine hs.stands.tau ht fun d p hc e he => ?_
        obtain ⟨M, K', -, -, -, -, hin, -⟩ := hs.inside
        rw [hc] at hin
        exact (hin.1 e he).2.literal.mono (free_ids σ.st.S)
      | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq, Act.ctx] at hq'; subst hq'; exact ⟨hs.stands.1, hs.stands.2⟩
      | failed => exact (by assumption : Empty).elim
      | @op c q₀ r o out hq₀ hr _ hout =>
        cases Option.some.inj (hq₀.symm.trans hq)
        cases r with
        | ext x => exact x.elim
        | core d =>
          have hn := next_core hr hout (st := out.st)
          obtain ⟨res, hs', -⟩ := hout
          rw [show Act.ctx (.op c (.core d) o out.lbls _ : Act Θ Empty) = c from rfl, hn] at hq'
          split at hq'
          · cases hq'
          · cases hq'
            have := hs'.2.2.2.2.2
            have hr' := hs.stands.resumed hs' hcn hr
            rw [this] at hr'; exact hr'
    refine ⟨hst, ?_⟩
    by_cases hb : q.phase.Begun
    · exact inside_next hP h (fun _ => False.elim) (fun _ => False.elim) (fun _ => hfree) hq hb hs.inside q' hq'
    · by_cases hb' : q'.phase.User
      · have := ((hn _ q' hq' fun n e => by rw [e] at hb'; exact hb') _ q' hq').2 hb'
        exact this.mono (but_free σ'.st.S)
      · -- a preparation of the entry, followed by another one
        have hle := shown_le (HA := fun _ => False) (HP := fun _ => False) hcn
        obtain ⟨i, hi⟩ : ∃ i, q.phase = .prep i := Classical.byContradiction fun hx => hb fun i e => hx ⟨i, e⟩
        cases h with
        | tau hq₀ ht => cases Option.some.inj (hq₀.symm.trans hq); have := (tauStep_iff.1 ht).1; rw [hi] at this; exact this.elim
        | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hi] at hp; cases hp
        | failed => exact (by assumption : Empty).elim
        | @op c q₀ r o out hq₀ hr _ hout =>
          cases Option.some.inj (hq₀.symm.trans hq)
          cases r with
          | ext x => exact x.elim
          | core d =>
            have hn := next_core hr hout (st := out.st)
            rw [show Act.ctx (.op c (.core d) o out.lbls _ : Act Θ Empty) = c from rfl, hn] at hq'
            split at hq'
            · cases hq'
            · cases hq'
              obtain ⟨ph, env, pay, cur, k, n⟩ := q
              cases hi
              obtain ⟨M, K', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hs.inside.mono hle
              by_cases hlt : i < P.prep.length
              · simp only [resumeDone, hlt, ite_true]; exact ⟨M, K', h₁, h₂, h₃, h₄, h₅, h₆⟩
              · simp only [resumeDone, hlt, ite_false] at hb'; exact absurd trivial hb'
  · refine ⟨?_, inside_other hP h (fun _ => False.elim) (fun _ => False.elim) hea hq' (fun q hq => (hσ _ q hq).inside) fun _ _ q hq => (hσ _ q hq).inside⟩
    rcases others_cases h hea with e' | ⟨-, -, q, cl, x, t, -, -, -, -, -, -, e'⟩
    · rw [e'] at hq'; exact (hσ e q' hq').stands.mono hcn
    · rw [e'] at hq'; cases hq'; exact ⟨trivial, fun _ h => absurd h List.not_mem_nil⟩

/-- **On every execution, in every phase** (B1.6; B1.8; B4.5.1): the control of each context names and retains identities that exist. -/
theorem seated_run (hg : P.Grounded) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : ∀ c q, σ.Q c = some q → q.Seated σ.st.S := by
  have key := hr.invariant (Inv := fun σ => (∃ h, Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) ∧ ∀ c q, σ.Q c = some q → q.Seated σ.st.S) (fun σ a σ' hσ h => ?_) fun σ₁ h => ?_
  · exact (key.2 σ (.inl rfl)).2
  · obtain ⟨⟨h₀, hr₀⟩, hσ⟩ := hσ
    rcases h with h | h
    · have hr₁ := hr₀.append (.cons h (.nil _))
      exact ⟨⟨_, hr₁⟩, seated_step hg.funs h (fun c q hq hb => names_run_at hg hr₁ hq hb) hσ⟩
    · cases h <;> exact ⟨⟨_, hr₀⟩, hσ⟩
  · rcases h with h | h <;> cases h
    refine ⟨⟨[], .nil _⟩, fun c q hq => ?_⟩
    unfold Program.init at hq
    dsimp only at hq
    split at hq
    · cases hq
      exact ⟨⟨trivial, fun _ h => absurd h List.not_mem_nil⟩, ⟨[], [], rfl, rfl, ⟨fun _ _ _ h => (nomatch h), fun _ h => absurd h List.not_mem_nil⟩, fun _ h => (nomatch h), trivial, trivial⟩⟩
    · cases hq

end

/-! ## A renaming that changes nothing (B1.5) -/

/-- The renaming fixes the identities of the set, and the frames below `n`. -/
structure Relabel.Fixes (φ : Relabel) (R : IdSet) (n : Nat) : Prop where
  auth : ∀ a, R.auth a → φ.auth a = a
  place : ∀ p, R.place p → φ.place p = p
  frame : ∀ f < n, φ.frame f = f

/-- The activation owns neither a unit nor an operand (B4.6.1). -/
def Own.Free (O : Own) : Prop := O.names = [] ∧ (∀ u, ¬ O.unit u) ∧ ∀ o, ¬ O.op o

theorem Own.Free.none : Own.none.Free := ⟨rfl, fun _ => id, fun _ => id⟩

theorem Own.Free.strict {O : Own} (h : O.Free) : O.strict.Free := ⟨h.1, h.2.1, fun _ => id⟩

theorem Own.Free.over {O : Own} (h : O.Free) : ∀ k : List (Kont Θ X), (O.over k).Free
  | [] => h
  | .frame _ :: _ => Own.Free.none
  | .closing _ _ _ _ _ :: k => (Own.Free.over h k).strict
  | .seq _ :: k | .loop _ :: k | .block _ _ :: k | .scope _ :: k => Own.Free.over h k

section
variable {φ : Relabel} {R : IdSet} {O : Own} {n : Nat}

theorem map_fixes {α : Type} {f : α → α} : ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by rw [List.map_cons, h a (.head _), map_fixes fun b hb => h b (.tail _ hb)]

theorem LVal.over_fixed (hf : φ.Fixes R n) : ∀ {v : LVal}, v.Inside R → φ.val v = v
  | .data _, _ => rfl
  | .desig a p, h => by show LVal.desig _ _ = _; rw [hf.auth a h.1, hf.place p h.2]
  | .desigs l, h => congrArg LVal.desigs (map_fixes fun t ht => Prod.ext (hf.auth _ (h t ht).1) (hf.place _ (h t ht).2))

theorem Opd.over_fixed (hf : φ.Fixes R n) : ∀ {o : Opd}, o.Inside R O → o.over φ = o
  | .lit _, h => congrArg Opd.lit (LVal.over_fixed hf h)
  | .var _, _ | .nth _ _, _ => rfl

theorem Opd.Literal.over_fixed (hf : φ.Fixes R n) : ∀ {o : Opd}, o.Literal R → o.over φ = o
  | .lit _, h => congrArg Opd.lit (LVal.over_fixed hf h)
  | .var _, _ | .nth _ _, _ => rfl

theorem EndOp.over_fixed (hf : φ.Fixes R n) : ∀ {e : EndOp}, e.Inside R O → e.over φ = e
  | .release _, h => congrArg EndOp.release (Opd.over_fixed hf h)
  | .endV _, h => congrArg EndOp.endV (Opd.over_fixed hf h)

theorem Head.over_fixed (hf : φ.Fixes R n) {h : Head Θ X} (ho : ∀ o ∈ h.opds, o.Inside R O) (hl : ∀ v ∈ h.lits, v.Inside R) : h.over φ = h := by
  have one : ∀ {o}, o ∈ h.opds → o.over φ = o := fun ho' => Opd.over_fixed hf (ho _ ho')
  cases h with
  | value τ v => exact congrArg (Head.value τ) (LVal.over_fixed hf (hl v (.head _)))
  | pure f args => exact congrArg (Head.pure f) (map_fixes fun o h => one h)
  | rmw d o f args => simp only [Head.over]; rw [one (.head _), map_fixes fun o h => one (.tail _ h)]
  | split d rs =>
    simp only [Head.over]
    rw [one (.head _), map_fixes fun r hr => map_fixes fun o h => one (.tail _ (List.mem_flatten.2 ⟨r, hr, h⟩))]
  | cas d s f q e n => simp only [Head.over]; rw [one (.head _), one (.tail _ (.head _)), one (.tail _ (.tail _ (.head _)))]
  | fin e => cases e <;> (simp only [Head.over, EndOp.over]; rw [one (.head _)])
  | mutex o => cases o <;> simp only [Head.over, MutexOp.map] <;> first | rw [one (.head _), one (.tail _ (.head _))] | rw [one (.head _)]
  | ext x args => exact congrArg (Head.ext x) (map_fixes fun o h => one h)
  | write | store | transfer | unpin => simp only [Head.over]; rw [one (.head _), one (.tail _ (.head _))]
  | depend | install => simp only [Head.over]; rw [one (.head _), one (.tail _ (.head _))]
  | _ => simp only [Head.over]; rw [one (.head _)]

theorem ScopeDecl.over_fixed (hf : φ.Fixes R n) (hO : O.Free) {d : ScopeDecl} (h : d.Inside R O) : d.over φ = d := by
  have h₁ : d.unit.map (·.over φ) = d.unit := by
    cases hu : d.unit with
    | none => rfl
    | some u =>
      obtain ⟨h₁, h₂⟩ := (h.unit u hu).resolve_left (hO.2.1 u)
      exact congrArg some (show ({ u with prov := u.prov.over φ, owner := u.owner.over φ } : UnitDecl) = u by rw [Opd.over_fixed hf h₁, Opd.over_fixed hf h₂])
  have h₂ : (d.ends.map fun e => (e.1, e.2.over φ)) = d.ends := map_fixes fun e he => Prod.ext rfl (EndOp.over_fixed hf (h.ends e he))
  unfold ScopeDecl.over
  rw [h₁, h₂]

theorem Call.over_fixed (hf : φ.Fixes R n) {c : Call} (h : ∀ o ∈ c.opds, o.Inside R O) : c.over φ = c := by
  have one : ∀ {o}, o ∈ c.opds → o.over φ = o := fun ho' => Opd.over_fixed hf (h _ ho')
  have h₁ : c.fn.over φ = c.fn := by
    cases hc : c.fn with
    | code => rfl
    | held d s => exact congrArg (Callee.held · s) (one (by unfold Call.opds; rw [hc]; exact .head _))
  have h₂ : (c.args.map fun e => (e.1, e.2.over φ)) = c.args := map_fixes fun e he => Prod.ext rfl (one (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem he))))
  have h₃ : c.implicit.map (·.over φ) = c.implicit := map_fixes fun e he => one (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have h₄ : c.dest.map (·.over φ) = c.dest := by
    cases hd : c.dest with
    | none => rfl
    | some d => exact congrArg some (one (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by rw [hd]; exact .head _)))))
  unfold Call.over
  rw [h₁, h₂, h₃, h₄]

theorem Plan.over_fixed (hf : φ.Fixes R n) : ∀ {O : Own}, O.Free → ∀ {p : Plan Θ X}, p.Inside R O → p.over φ = p
  | _, _, .skip, _ | _, _, .trap, _ => rfl
  | _, hO, .op h x p q, ⟨h₁, _, h₂, h₃⟩ => by
    have hh : h.over φ = h := by
      rcases h₁ with h₁ | h₁
      · exact Head.over_fixed hf h₁.opds h₁.lits
      · exact Head.over_fixed (O := _) hf (fun o ho => (h₁.2 o ho).resolve_right (hO.2.2 o)) (h₁.1.inside fun o ho => (h₁.2 o ho).resolve_right (hO.2.2 o)).lits
    simp only [Plan.over]; rw [hh, Plan.over_fixed hf hO h₂, Plan.over_fixed hf hO h₃]
  | _, hO, .seq p q, h | _, hO, .edge _ p q, h => by simp only [Plan.over]; rw [Plan.over_fixed hf hO h.1, Plan.over_fixed hf hO h.2]
  | _, hO, .cond t p q, h => by simp only [Plan.over]; rw [Opd.Literal.over_fixed hf h.1, Plan.over_fixed hf hO h.2.1, Plan.over_fixed hf hO h.2.2]
  | _, hO, .loop p, h => congrArg Plan.loop (Plan.over_fixed hf hO h)
  | _, hO, .block ℓ x p, h => congrArg (Plan.block ℓ x) (Plan.over_fixed hf hO h.2)
  | _, hO, .exit w none, _ => rfl
  | _, hO, .exit w (some o), h => congrArg (fun o => Plan.exit w (some o)) (Opd.over_fixed hf (h o rfl))
  | _, hO, .scope d p, h => by simp only [Plan.over]; rw [ScopeDecl.over_fixed hf hO h.1, Plan.over_fixed hf hO h.2]
  | _, hO, .intro x o, h => congrArg (Plan.intro x) (Opd.over_fixed hf h.2)
  | _, hO, .register d p, h => by
    have h₁ : d.over φ = d := by
      unfold ActDecl.over
      rw [ScopeDecl.over_fixed hf hO h.2.1, show (d.prep.map fun e => (e.1, e.2.over φ)) = d.prep from map_fixes fun e he => Prod.ext rfl (Opd.over_fixed hf (h.1 e he).2)]
    simp only [Plan.over]; rw [h₁, Plan.over_fixed hf hO.strict h.2.2]
  | _, hO, .call c, h => congrArg Plan.call (Call.over_fixed hf h)
  | _, hO, .launch c x, h => congrArg (Plan.launch · x) (Call.over_fixed hf h.2)

theorem Relabel.vals_fixed (hf : φ.Fixes R n) {vs : List (Nat × LVal)} (h : ∀ p ∈ vs, p.2.Inside R) : φ.vals vs = vs := map_fixes fun p hp => Prod.ext rfl (LVal.over_fixed hf (h p hp))

theorem Relabel.env_fixed (hf : φ.Fixes R n) (hO : O.Free) {env : Env} (h : EnvIn R O env) : φ.env env = env := funext fun x => by
  unfold Relabel.env
  cases hx : env x with
  | none => rfl
  | some v => exact congrArg some (LVal.over_fixed hf (h.1 x (by rw [hO.1]; exact List.not_mem_nil) v hx))

theorem pay_fixed (hf : φ.Fixes R n) {pay : Option LVal} (h : PayIn R pay) : pay.map φ.val = pay := by
  cases pay with
  | none => rfl
  | some v => exact congrArg some (LVal.over_fixed hf (h v rfl))

theorem Action.over_fixed (hf : φ.Fixes R n) (hO : O.Free) {a : Action Θ X} (h : a.Inside R O) (hp : ∀ e ∈ a.decl.prep, e.2.over φ = e.2) : a.over φ = a := by
  unfold Action.over ActDecl.over
  rw [ScopeDecl.over_fixed hf hO h.region, show (a.decl.prep.map fun e => (e.1, e.2.over φ)) = a.decl.prep from map_fixes fun e he => Prod.ext rfl (hp e he), Relabel.vals_fixed hf fun p hp => (h.vals p hp).2, Plan.over_fixed hf hO.strict h.body]

theorem Kont.over_fixed {S : SC} (hf : φ.Fixes (idsOf S) S.nF) (hO : O.Free) : ∀ {κ : Kont Θ X}, κ.Inside (idsOf S) O → κ.Stands S → κ.over φ = κ := by
  have lits : ∀ {a : Action Θ X}, a.Stands S → ∀ e ∈ a.decl.prep, e.2.over φ = e.2 := fun h e he => Opd.Literal.over_fixed hf (h e he)
  have act : ∀ {A : Activation Θ X}, A.Inside (idsOf S) O → A.Stands S → A.over φ = A := fun {A} h h' => by
    have h₁ : A.unit.map (·.over φ) = A.unit := by
      cases hu : A.unit with
      | none => rfl
      | some u => exact congrArg some (show (⟨φ.place u.root, φ.auth u.auth, φ.place u.owner⟩ : UnitRef) = u by rw [hf.place _ (h.unit u hu).2, hf.auth _ (h.unit u hu).1, hf.place _ (h'.owner u hu)])
    have h₂ : A.acts.map (·.over φ) = A.acts := map_fixes fun a ha => Action.over_fixed hf hO (h.acts a ha) (lits (h'.acts a ha))
    unfold Activation.over
    rw [ScopeDecl.over_fixed hf hO h.decl, h₁, h₂]
  have todo : ∀ {t : Todo Θ X}, t.Inside (idsOf S) O → t.Stands S → t.over φ = t := fun {t} h h' => by
    cases t with
    | fin e => exact congrArg Todo.fin (EndOp.over_fixed hf h)
    | act a => exact congrArg Todo.act (Action.over_fixed hf hO h (lits h'))
  intro κ h h'
  cases κ with
  | seq p => exact congrArg Kont.seq (Plan.over_fixed hf hO h)
  | loop p => exact congrArg Kont.loop (Plan.over_fixed hf hO h)
  | block ℓ x => rfl
  | scope A => exact congrArg Kont.scope (act h h')
  | closing w v A a t =>
    simp only [Kont.over]
    rw [pay_fixed hf h.1, act h.2.1 h'.1, Action.over_fixed hf hO h.2.2.1 (lits h'.2.1), map_fixes fun d hd => todo (h.2.2.2 d hd) (h'.2.2 d hd)]
  | frame I =>
    have h₁ : I.due.map (·.over φ) = I.due := by
      cases hd : I.due with
      | none => rfl
      | some t =>
        obtain ⟨g₁, g₂, g₃, g₄⟩ := h.2.2 t hd
        exact congrArg some (show (⟨φ.auth t.a, φ.place t.p, φ.auth t.r, φ.place t.d⟩ : Delivery) = t by rw [hf.auth _ g₁, hf.place _ g₂, hf.auth _ g₃, hf.place _ g₄])
    simp only [Kont.over, Invocation.over]
    rw [hf.frame _ h'.1, map_fixes fun a ha => hf.auth a (h'.2 a ha), Relabel.env_fixed hf hO h.1, pay_fixed hf h.2.1, h₁]

theorem Cur.over_fixed {S : SC} (hf : φ.Fixes (idsOf S) S.nF) (hO : O.Free) {cur : Cur Θ X} (h : cur.Inside (idsOf S) O) (h' : cur.Stands S) : cur.over φ = cur := by
  cases cur with
  | run p => exact congrArg Cur.run (Plan.over_fixed hf hO h)
  | leave w => rfl
  | opening A p =>
    have := Kont.over_fixed hf hO (κ := .scope A) h.1 h'
    simp only [Cur.over]; rw [Plan.over_fixed hf hO h.2.2, show A.over φ = A from Kont.scope.inj this]
  | close w A t =>
    have h₁ : A.over φ = A := Kont.scope.inj (Kont.over_fixed hf hO (κ := .scope A) h.1 h'.1)
    simp only [Cur.over]; rw [h₁]
    refine congrArg _ (map_fixes fun d hd => ?_)
    cases d with
    | fin e => exact congrArg Todo.fin (EndOp.over_fixed hf (h.2 _ hd))
    | act a => exact congrArg Todo.act (Action.over_fixed hf hO (h.2 _ hd) fun e he => Opd.Literal.over_fixed hf (h'.2 _ hd e he))

/-- **A renaming that fixes the identities of the state changes nothing to a control** (B1.5). -/
theorem Ctl.over_fixed {S : SC} (hf : φ.Fixes (idsOf S) S.nF) {q : Ctl Θ Empty} (hq : q.Seated S) : q.over φ = q := by
  obtain ⟨M, K', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hq.inside.mono (free_ids S)
  have hK : K' = [] := by cases K' with
    | nil => rfl
    | cons => cases h₂
  subst hK
  rw [List.append_nil] at h₁
  have hF := Own.Free.none.over (X := Empty) (Θ := Θ)
  have konts : ∀ k : List (Kont Θ Empty), KontsIn (idsOf S) .none k → (∀ κ ∈ k, κ.Stands S) → k.map (·.over φ) = k := fun k => by
    induction k with
    | nil => exact fun _ _ => rfl
    | cons κ k ih => exact fun h h' => by rw [List.map_cons, Kont.over_fixed hf (hF k) h.1 (h' _ (.head _)), ih h.2 fun κ hκ => h' κ (.tail _ hκ)]
  unfold Ctl.over
  rw [Relabel.env_fixed hf (hF M) h₃, pay_fixed hf h₄, Cur.over_fixed hf (hF M) h₅ hq.stands.1, konts q.kont (h₁ ▸ h₆) hq.stands.2]

/-- **Nor to its request** (B1.5). -/
theorem Demand.over_fixed {P : Program Θ Empty} (hP : (P.epilogue : Demand Θ).over φ = P.epilogue) {S : SC} (hf : φ.Fixes (idsOf S) S.nF) {q : Ctl Θ Empty} (hq : q.Seated S) {d : Demand Θ} (hr : request P q = some (.core d)) : d.over φ = d := by
  have h := request_over (q := q) hP
  rw [Ctl.over_fixed hf hq, hr] at h
  exact (Req.core.inj (Option.some.inj h)).symm

end

end Ern.ControlFlow
