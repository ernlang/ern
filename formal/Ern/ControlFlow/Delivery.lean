import Ern.ControlFlow.Destination
import Ern.ControlFlow.Supply
import Ern.ControlFlow.Epilogue

/-!
# The end of an invocation: its delivery and its O7 (B4.6.1, B4.6.3; S1 §63, §73)

* `delivers_once`: from the user code of an activation that owes a result, the caller resumes after one final delivery only, and the O7 is the next local request
  after it, on every execution; `ends_alone` for an activation without result;
* `body_closed`: at the end of the body, the slots of the frame hold nothing: every unit of the activation is closed;
* `delivery_legal`: the legality of the final O4, from the preparation of the result and from the invariant of its destination;
* `delivered`: the state after it: the leaves of the destination are `Init`, with the contents of the prepared place, position by position;
* `exit_legal`: the legality of the O7, from the state;
* `exit_keeps`, `exit_reanchors`: the state after it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The order of the end (B4.6.1, steps 3 to 5) -/

section
variable {P : Program Θ Empty} {m : Mach} {c : Nat} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)}

/-- When the body of an invocation is complete, the next local step is the request of its protocol: the delivery if it is due and not done, the O7 otherwise. -/
theorem ending_step (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hac : a.ctx = c) (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run .skip)
    (hk : q.kont = .frame I :: k) : ∃ o, a = .op c (.core I.request) o (labels σ.st c (I.request : Demand Θ) o) none ∧
      Succ c (I.request : Demand Θ) σ.st o (result σ.st.S (I.request : Demand Θ) o) σ'.st ∧ σ'.Q c = some (q.back I k) := by
  subst hac
  have ht : tauStep q = none := by
    obtain ⟨ph, env, pay, cur, kt, n⟩ := q
    simp only at hcur hk; subst hcur; subst hk; cases ph <;> rfl
  have hr : request P q = some (.core I.request) := by
    obtain ⟨ph, env, pay, cur, kt, n⟩ := q
    simp only at hcur hk; subst hcur; subst hk; cases ph <;> first | exact hu.elim | rfl
  cases h with
  | tau hq₀ ht₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [ht] at ht₀; cases ht₀
  | failed => exact (by assumption : Empty).elim
  | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hu; exact hu.elim
  | @op d q₀ r o out hq₀ hr₀ _ hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases Option.some.inj (hr.symm.trans hr₀)
    have hself := next_core (E := Ext.empty Θ) hr₀ hout (st := out.st)
    obtain ⟨res, hs, hw, hl, hf, hrt⟩ := hout
    have hown : (I.request : Demand Θ) = .exit ∨ ∃ t : Delivery, (I.request : Demand Θ) = .transfer t.a t.p t.r t.d := by
      unfold Invocation.request; split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    refine ⟨o, ?_, ?_, ?_⟩
    · show Act.op d _ o out.lbls ((P.brings q σ.st.S out).map Prod.fst) = _
      rw [hl, brings_recorded hr₀ hf]
      rcases hown with h | ⟨t, h⟩ <;> rw [h] <;> rfl
    · have := hs.2.2.2.2.2; rw [this] at hs; exact hs
    · refine hself.trans ((ite_eq_right (by rcases hown with h | ⟨t, h⟩ <;> rw [h] <;> nofun)).trans (congrArg some ?_))
      obtain ⟨ph, env, pay, cur, kt, n⟩ := q
      simp only at hcur hk; subst hcur; subst hk; cases ph <;> first | exact hu.elim | rfl

/-- The control serves the invocation `I` above `k`, before its delivery. -/
def Unsent (I : Invocation) (k : List (Kont Θ Empty)) (q : Ctl Θ Empty) : Prop := q.phase.User ∧ ∃ N, q.kont = N ++ .frame { I with sent := false } :: k

/-- The delivery of the invocation `I` is done, and nothing else is to be done in it but its O7. -/
def Sent (I : Invocation) (k : List (Kont Θ Empty)) (q : Ctl Θ Empty) : Prop := q.phase.User ∧ q.cur = .run .skip ∧ q.kont = .frame { I with sent := true } :: k

theorem unsent_step (hl : ControlLive σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hac : a.ctx = c) (hq : σ.Q c = some q) (hi : Unsent I k q) :
    (∃ q', σ'.Q c = some q' ∧ Unsent I k q') ∨ (q.cur = .run .skip ∧ q.kont = .frame { I with sent := false } :: k) := by
  obtain ⟨hu, N, hk⟩ := hi
  subst hac
  by_cases he : q.cur = .run .skip ∧ q.kont = []
  · rw [he.2] at hk; exact absurd (congrArg List.length hk) (by simp)
  obtain ⟨q', hq'⟩ := (step_effect h hq).1 fun h₁ h₂ => he ⟨h₁, h₂⟩
  rcases step_move (Ext.empty_lawful m) hl h hq hu.begun with ⟨h', -⟩ | ⟨-, q₂, hm, h'⟩
  · exact absurd rfl h'
  · cases h' q' hq'
    rcases move_invocation hm hk with ⟨rfl, hc, -⟩ | ⟨N', hN', -⟩
    · exact .inr ⟨hc, hk⟩
    · rcases Move.user hm hu with h | ⟨-, h⟩
      · exact .inl ⟨q', hq', h, N', hN'⟩
      · rw [h] at hk; exact absurd (congrArg List.length hk) (by simp)

/-- **One delivery, then the O7** (B4.6.1, steps 3 and 4; B4.6.2). On every execution from the user code of an activation that owes the result `t`: as long as the final O4 is not done, the
caller is suspended; the first request that the protocol issues, when the body is complete, is this O4; and the next step of the context, if any, is the O7 of this
invocation, after which the caller resumes. A prefix can stop between the two, and the other contexts can act there. -/
theorem delivers_once {t : Delivery} (hdue : I.due = some t) {s₀ s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) s₀ h s) : ∀ {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}, s₀ = .running σ → ControlLive σ → σ.Q c = some q → Unsent I k q →
    ((∀ x ∈ h, ∃ q', x.1.Q c = some q' ∧ Unsent I k q') ∧ ∀ σ', s = .running σ' ∨ s = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Unsent I k q') ∨
    ∃ h₁ σ₁ a₁ h₂ q₁ o₁, h = h₁ ++ (σ₁, a₁) :: h₂ ∧ (∀ x ∈ h₁, ∃ q', x.1.Q c = some q' ∧ Unsent I k q') ∧
      σ₁.Q c = some q₁ ∧ Unsent I k q₁ ∧ q₁.cur = .run .skip ∧ q₁.kont = .frame { I with sent := false } :: k ∧
      a₁ = .op c (.core (.transfer t.a t.p t.r t.d)) o₁ (labels σ₁.st c (.transfer t.a t.p t.r t.d : Demand Θ) o₁) none ∧
      ((∀ x ∈ h₂, x.2.ctx ≠ c ∧ ∃ q', x.1.Q c = some q' ∧ Sent I k q') ∧ (∀ σ', s = .running σ' ∨ s = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Sent I k q') ∨
        ∃ h₃ σ₂ a₂ h₄ o₂ σ₃ q₃, h₂ = h₃ ++ (σ₂, a₂) :: h₄ ∧ (∀ x ∈ h₃, x.2.ctx ≠ c ∧ ∃ q', x.1.Q c = some q' ∧ Sent I k q') ∧
          a₂ = .op c (.core .exit) o₂ (labels σ₂.st c (.exit : Demand Θ) o₂) none ∧ Step P (Ext.empty Θ) m σ₂ a₂ (.running σ₃) ∧ σ₃.Q c = some q₃ ∧ BackTo I k q₃) := by
  -- from the delivery on
  have after : ∀ {s₀ s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s₀ h s →
      ∀ {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}, s₀ = .running σ → ControlLive σ → σ.Q c = some q → Sent I k q →
      ((∀ x ∈ h, x.2.ctx ≠ c ∧ ∃ q', x.1.Q c = some q' ∧ Sent I k q') ∧ (∀ σ', s = .running σ' ∨ s = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Sent I k q') ∨
        ∃ h₃ σ₂ a₂ h₄ o₂ σ₃ q₃, h = h₃ ++ (σ₂, a₂) :: h₄ ∧ (∀ x ∈ h₃, x.2.ctx ≠ c ∧ ∃ q', x.1.Q c = some q' ∧ Sent I k q') ∧
          a₂ = .op c (.core .exit) o₂ (labels σ₂.st c (.exit : Demand Θ) o₂) none ∧ Step P (Ext.empty Θ) m σ₂ a₂ (.running σ₃) ∧ σ₃.Q c = some q₃ ∧ BackTo I k q₃) := by
    intro s₀ s h hr
    induction hr with
    | nil =>
      intro σ q e _ hq hi; subst e
      exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q, hq, hi⟩⟩
    | @cons σ₀ a s₁ s₂ h hst hr ih =>
      intro σ q e hl hq hi
      cases e
      obtain ⟨hu, hcur, hk⟩ := id hi
      cases s₁ with
      | stopped σ₁ =>
        have hne : a.ctx ≠ c := fun e => by
          cases hst with
          | exhausted hq₀ hr₀ =>
            cases e; cases Option.some.inj (hq₀.symm.trans hq)
            obtain ⟨-, cl, -, -, h, -⟩ := enter_call hr₀
            rw [hcur] at h; cases h
          | trap hq₀ _ hc₀ => cases e; cases Option.some.inj (hq₀.symm.trans hq); rw [hcur] at hc₀; cases hc₀
        cases hst <;> cases hr
        all_goals exact .inl ⟨by simpa using ⟨hne, q, hq, hi⟩, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q, hq, hi⟩⟩
      | running σ₁ =>
        by_cases hac : a.ctx = c
        · obtain ⟨o, ha, -, hq₁⟩ := ending_step hst hac hq hu hcur hk
          have hreq : (({ I with sent := true } : Invocation).request : Demand Θ) = .exit := by unfold Invocation.request; cases I.due <;> rfl
          rw [hreq] at ha
          refine .inr ⟨[], σ₀, a, h, o, σ₁, _, rfl, nofun, ha, hst, hq₁, ?_⟩
          unfold Ctl.back
          rw [ite_eq_right (by simp)]
          exact ⟨hu, rfl, rfl, hcur, rfl⟩
        · have hq₁ : σ₁.Q c = some q := others_kept hl hst (Ne.symm hac) hq
          rcases ih rfl (controlLive_step (Ext.empty_lawful m) hl hst) hq₁ hi with ⟨h₁, h₂⟩ | ⟨h₃, σ₂, a₂, h₄, o₂, σ₃, q₃, rfl, h₅, h₆⟩
          · exact .inl ⟨List.forall_mem_cons.2 ⟨⟨hac, q, hq, hi⟩, h₁⟩, h₂⟩
          · exact .inr ⟨(σ₀, a) :: h₃, σ₂, a₂, h₄, o₂, σ₃, q₃, rfl, List.forall_mem_cons.2 ⟨⟨hac, q, hq, hi⟩, h₅⟩, h₆⟩
  induction hr with
  | nil =>
    intro σ q e hl hq hi; subst e
    exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q, hq, hi⟩⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ q e hl hq hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      cases hst <;> cases hr
      all_goals exact .inl ⟨by simpa using ⟨q, hq, hi⟩, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q, hq, hi⟩⟩
    | running σ₁ =>
      have hl₁ := controlLive_step (Ext.empty_lawful m) hl hst
      by_cases hac : a.ctx = c
      · rcases unsent_step hl hst hac hq hi with ⟨q₁, hq₁, hi₁⟩ | ⟨hcur, hk⟩
        · rcases ih rfl hl₁ hq₁ hi₁ with ⟨h₁, h₂⟩ | ⟨h₁, σ₂, a₂, h₂, q₂, o₂, rfl, h₃, h₄⟩
          · exact .inl ⟨List.forall_mem_cons.2 ⟨⟨q, hq, hi⟩, h₁⟩, h₂⟩
          · exact .inr ⟨(σ₀, a) :: h₁, σ₂, a₂, h₂, q₂, o₂, rfl, List.forall_mem_cons.2 ⟨⟨q, hq, hi⟩, h₃⟩, h₄⟩
        · obtain ⟨o, ha, -, hq₁⟩ := ending_step hst hac hq hi.1 hcur hk
          have hreq : (({ I with sent := false } : Invocation).request : Demand Θ) = .transfer t.a t.p t.r t.d := by unfold Invocation.request; simp only [hdue]
          rw [hreq] at ha
          have hsent : Sent I k (q.back { I with sent := false } k) := by
            unfold Ctl.back
            rw [ite_eq_left (by simp [hdue])]
            exact ⟨hi.1, hcur, rfl⟩
          exact .inr ⟨[], σ₀, a, h, q, o, rfl, nofun, hq, hi, hcur, hk, ha, after hr rfl hl₁ hq₁ hsent⟩
      · rcases ih rfl hl₁ (others_kept hl hst (Ne.symm hac) hq) hi with ⟨h₁, h₂⟩ | ⟨h₁, σ₂, a₂, h₂, q₂, o₂, rfl, h₃, h₄⟩
        · exact .inl ⟨List.forall_mem_cons.2 ⟨⟨q, hq, hi⟩, h₁⟩, h₂⟩
        · exact .inr ⟨(σ₀, a) :: h₁, σ₂, a₂, h₂, q₂, o₂, rfl, List.forall_mem_cons.2 ⟨⟨q, hq, hi⟩, h₃⟩, h₄⟩

end

/-! ## The closing of the body (B2.1.5, B2.8.1; B4.6.1, step 2) -/

/-- **At the end of the body every unit of the activation is closed** (B2.1.5, B2.8.1; B4.6.1, step 2), those of the slots of its frame included, whatever the path that led there: the
slots own no usable storage. The places of the frame are not units: the place of the result is still there (`lodged_step`), and nothing here frees it. -/
theorem body_closed {R : Reserve} {au : Nat → Nat} {M c f : Nat} {K : List (Kont Θ Empty)} {σ : Config (Ctl Θ Empty)} (hi : Supplier R au M c f K σ) {q : Ctl Θ Empty}
    (hq : σ.Q c = some q) (hk : q.kont = K) (hcur : q.cur = .run .skip) : (∀ x, ¬ Supplied R σ.st.S.flat x) ∧ load R σ.st.S.flat = 0 := by
  obtain ⟨q', N, v, hq', -, hN, hv, -, hU, -⟩ := hi.part
  cases Option.some.inj (hq.symm.trans hq')
  have hN0 : N = [] := by
    have := congrArg List.length (hk.symm.trans hN)
    rw [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hd : v.dues = [] := by
    cases hv with
    | here => subst hN0; unfold Ctl.dues Ctl.live; simp only [hcur]; rfl
    | under => exact absurd hN0 (by simp)
  rw [hd] at hU
  exact ⟨fun x hx => (let ⟨_, h, _⟩ := (hU.supplied x).1 hx; nomatch h), hU.load_eq⟩

/-! ## The final O4 (B4.6.1, step 3; S1 §63) -/

section
variable {st st' : Shared} {c f a p r D : Nat} {o : Obs} {w : Edge × Option LVal}

/-- **The delivery is legal** (S1 §63.1–9; B4.6.1, step 3; B4-O10), contract included, for a plain result in the place `p` of the frame. From the preparation of `p`: `Init` leaves, no pin, no
active derivative of its root authority on them. From the invariant of the destination (`destined_run`): `r` is exercisable and effective on `D`. From the interface: one ordered shape, a
destination without `Init` leaf, and the representation contract. Both sides are exercised through their designated witnesses, `a` and `r`, held by the frame. -/
theorem delivery_legal (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (htop : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hp : Lodged st.S f a p)
    (hfree : ∀ (j : Nat) (z : Authority), st.S.A[j]? = some z → z.active = true → (∃ l ∈ region st.S p, l ∈ z.footprint) → j = a)
    (hinit : ∀ l ∈ region st.S p, st.S.I l = .init) (hpin : ∀ l ∈ region st.S p, ¬ Θ.ks.toK.Pinned l ∧ st.S.flat.pin l = false) (hpl : Plain st.S p)
    (hd : Destined st.S r f D) (hblank : ∀ l ∈ region st.S D, st.S.I l ≠ .init) (hshape : SameShape st.S.P p D)
    (hx : HXfer Θ st.S.P p D) (hs₁ : Unsynced Θ st.S p) (hs₂ : Unsynced Θ st.S D) :
    Legal c (.transfer a p r D : Demand Θ) st ∧ (st.S.view c).ExercisableAt a .modify ∧ (st.S.view c).ExercisableAt r .modify := by
  have hlive : st.S.Live c := Decidable.byContradiction fun hn => by
    rw [SC.view_top_dead hn] at htop; exact SC.noFrame_not_mem (htop ▸ hf)
  obtain ⟨y, hy, ya, yo, ym, yh, yl⟩ := hp.root
  have he : (st.S.view c).ExercisableAt a .modify := .base hy ya (by rw [ym]; decide) (by rw [yh, htop])
  have hm : ∀ l ∈ region st.S p, effective st.S.flat a l = some .modify := fun l hl => by
    have : descModes st.S.flat a l = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by
      obtain ⟨j, z, hz, za, zl, hj, -⟩ := Access.mem_descModes.1 hm
      have := hfree j z hz za ⟨l, hl, zl⟩
      subst this
      exact absurd (chain_lt hj) (Nat.lt_irrefl _)
    unfold effective; rw [show st.S.flat.A[a]? = some y from hy]; simp [ya, (yl l).2 hl, this, effOf, ym]
  have hpre : KPre c (.transfer a p r D : Demand Θ) st :=
    plain_transfer hk hlive ⟨List.mem_range.2 (lt_of_getElem? hy), he, fun l hl => by rw [show effective (st.S.view c) a l = _ from hm l hl]; decide⟩ (hp.usable hf)
      (hd.right hk htop).2 (hd.usable hk).1 hshape hinit hblank hpin hpl
  exact ⟨⟨hpre, encap_of_no_entry hL hpre, hx, fun l hl h => absurd h (hs₁ l hl), fun l hl h => absurd h (hs₂ l hl)⟩, he, (hd.right hk htop).1⟩

/-- **The state after the delivery** (S1 §63, effect; B4.6.1, step 3; B3.9.1): each leaf of the destination is `Init`; the content of each leaf of the prepared place, if it is ordinary, is on its
corresponding leaf, whatever the shape; the source is `Moved`. What the content owes goes with it, since the value is the same. The authority `r` is not
extinguished by this transfer: it lives until the O7. -/
theorem delivered (hk : KInvCA st.S) (hs : Succ c (.transfer a p r D : Demand Θ) st o w st') (hf : f ∈ st'.S.frames) (hd : Destined st.S r f D) :
    (∀ l ∈ region st'.S D, st'.S.I l = .init) ∧ (∀ l ∈ region st.S p, st'.S.I l = .moved ∧ ∀ l', corr st.S.P p D l = some l' → Ordinary Θ l' → st'.V l' = st.V l) ∧
      Destined st'.S r f D := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = transferEffC st.S c p D := hS
  have hreg := succ_region hk hs hd.place
  obtain ⟨ls, hh, hls⟩ := hd.auth
  obtain ⟨h₁, h₂⟩ := keeps_auth hk hs hh hd.childless id nofun hf
  refine ⟨fun l hl => ?_, fun l hl => ⟨?_, fun l' hc ho => ?_⟩, ⟨ls, h₁, fun l => (hls l).trans (hreg l).symm⟩, h₂, Nat.lt_of_lt_of_le hd.place (succ_extends hs).len⟩
  · rw [hS]; exact ite_eq_left ((hreg l).1 hl)
  · rw [hS]
    show (if l ∈ footprint st.S.P D then InitSt.init else if l ∈ footprint st.S.P p then .moved else st.S.I l) = .moved
    exact (ite_eq_right fun h => hpre.disjoint ⟨l, hl, h⟩).trans (ite_eq_left hl)
  · exact (succ_transfer hk hs).1.1 l hl l' hc

/-! ## The O7 (B4.6.1, step 4; S1 §73) -/

/-- An authority that a usable place holds respects the order of the anchors, once those of the dependencies do (S1 §44, §54): a derived one is a dependency of its holder, and a
root one is its own anchor. -/
theorem held_of_order {S : SC} (hao : AnchorOrderC S) (hh : HeldAnchored S.flat) : AnchorOrderHeldC S := by
  intro q hq x y hy ya hyq
  cases ho : y.origin with
  | some b => exact hao q hq x (hh x y q hy ya (by rw [ho]; nofun) hyq hq)
  | none =>
    have he : S.flat.effAnchor x = x := effAnchor_eq (x + 1) x (Nat.lt_succ_self x) x (.inl rfl) (by simp [S3.org, SC.flat, hy, ho])
    obtain ⟨g, hg, hF⟩ := hq.frameOf
    unfold EffAnchorOKC
    rw [he, hy]
    simp only [OptP, hyq]
    rw [show S.flat.hframe (.place q) = S.flat.pframe q from rfl, pframe_iff.2 hg]
    exact ⟨hF, .inl rfl⟩

/-- **The O7 is legal** (S1 §73.1–5; B4.6.1, step 4), contract included, for a frame `f` with a caller, in a state that satisfies the inherited invariants. What remains to
establish is what the invariants do not decide:

* no live frame descends from `f`: that of a context that it has created would;
* each derived authority that another frame holds has an origin that survives: moving into `f` the owner of its storage would extinguish them all;
* no leaf that dies with the frame is pinned, and each content that dies may end.

The dependencies of the surviving places and the authorities that these hold are reanchored: a surviving origin follows from the order of the anchors. -/
theorem exit_legal {st : Shared} {c f g : Nat} {rest : List Nat} (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hstk : st.S.stk c = f :: g :: rest)
    (hlast : ∀ h ∈ st.S.frames, f ∉ Access.chain st.S.parC h)
    (hheld : ∀ (j : Nat) (z : Authority) (h : Nat), st.S.A[j]? = some z → z.active = true → z.origin ≠ none → z.holder = .frame h → h ≠ f →
      ∃ b ∈ st.S.flat.ancs j, Survives (st.S.view c) (st.S.view c).F.tail b)
    (hpin : ∀ q, st.S.flat.Usable q → st.S.flat.pframe q = some f → ∀ l ∈ footprint st.S.P q, st.S.flat.pin l = false ∧ ¬ Θ.ks.toK.Pinned l)
    (hends : EndsOK c (.exit : Demand Θ) st .exit) : Legal c (.exit : Demand Θ) st := by
  have hcall : (st.S.stk c).tail ≠ [] := by rw [hstk]; nofun
  have hlive : st.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hw : WF3 st.S.flat := hk.1.1.2
  have hpop := exitEffC_pop hk.1.1.1.nodup hcall
  rw [hstk] at hpop
  have hnd := hk.1.1.1.nodup
  have htail : ∀ {h}, h ∈ (st.S.view c).F.tail ↔ h ∈ st.S.frames ∧ h ≠ f := fun {h} => (ReparentAux.Pop.view_tail hnd hpop).trans (ReparentAux.Pop.mem_frames hnd hpop)
  have hflat : ∀ {q}, ({ st.S.view c with F := (st.S.view c).F.tail } : S3).Usable q → st.S.flat.Usable q ∧ st.S.flat.pframe q ≠ some f := fun {q} h => by
    obtain ⟨h', h₁, h₂⟩ := h.frameOf
    have hq : (st.S.view c).Usable q := usable_of_tail h
    refine ⟨(usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive).1 hq, fun e => (htail.1 h₂).2 ?_⟩
    have h₁ : FrameOf st.S.flat q h' := (FrameOf.congr (s := st.S.flat) (s' := { st.S.view c with F := (st.S.view c).F.tail }) rfl).1 h₁
    rw [pframe_iff.2 h₁] at e; exact Option.some.inj e
  -- the root of an ordered anchor survives
  have root : ∀ {x : Nat} {h : Nat}, (∃ y, st.S.flat.A[x]? = some y ∧ y.active = true) → EffAnchorOKC st.S x (some h) → h ≠ f →
      Survives (st.S.view c) (st.S.view c).F.tail (st.S.flat.effAnchor x) := fun {x h} hx hok hne => by
    obtain ⟨z, hz, za⟩ : ∃ z, st.S.flat.A[st.S.flat.effAnchor x]? = some z ∧ z.active = true := by
      rcases effAnchor_mem st.S.flat x with e | hm
      · rw [e]; exact hx
      · exact I2.ancs_active hk.1.2.1.1.2.1 hx _ hm
    unfold EffAnchorOKC at hok
    rw [show st.S.A[st.S.flat.effAnchor x]? = some z from hz] at hok
    simp only [OptP] at hok
    cases hg : st.S.flat.hframe z.holder with
    | none => rw [hg] at hok; exact hok.elim
    | some g₀ =>
      rw [hg] at hok
      obtain ⟨hhf, hanc⟩ : st.S.ancestorC g₀ h := hok
      have hg₀ : g₀ ≠ f := fun e => by
        rcases hanc with e' | hm
        · exact hne (e'.symm.trans e)
        · exact hlast h hhf (e ▸ hm)
      unfold Survives
      rw [show (st.S.view c).A[st.S.flat.effAnchor x]? = some z from hz]
      refine ⟨za, ?_⟩
      have hl := hw.holders _ z hz za
      cases hh : z.holder with
      | frame g₁ =>
        rw [hh] at hg hl
        cases hg
        exact htail.2 ⟨hl, hg₀⟩
      | place q =>
        rw [hh] at hg hl
        have hq : (st.S.view c).Usable q := (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive).2 hl
        obtain ⟨h', k₁, k₂⟩ := hq.frameOf
        have : h' = g₀ := by
          have k₁ : FrameOf st.S.flat q h' := (FrameOf.congr (s := st.S.flat) (s' := st.S.view c) rfl).1 k₁
          have hg : st.S.flat.pframe q = some g₀ := hg
          rw [pframe_iff.2 k₁] at hg; exact Option.some.inj hg
        subst this
        exact usable_in hq k₁ (htail.2 ⟨(SC.mem_view_F hlive).1 k₂, hg₀⟩)
  have frameIn : ∀ {q}, ({ st.S.view c with F := (st.S.view c).F.tail } : S3).Usable q → ∃ h, st.S.flat.pframe q = some h ∧ h ≠ f := fun {q} h => by
    obtain ⟨h₁, h₂⟩ := hflat h
    obtain ⟨h', k₁, -⟩ := h₁.frameOf
    exact ⟨h', pframe_iff.2 k₁, fun e => h₂ (e ▸ pframe_iff.2 k₁)⟩
  have found : ∀ {l : List Nat} {z}, z ∈ l → Survives (st.S.view c) (st.S.view c).F.tail z → firstSurv (st.S.view c) (st.S.view c).F.tail l ≠ none :=
    fun hz hs e => firstSurv_none e _ hz hs
  have anchors : ∀ q ∈ List.range st.S.P.length, ({ st.S.view c with F := (st.S.view c).F.tail } : S3).Usable q →
      ∀ x ∈ st.S.D q, firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x) ≠ none := fun q _ hq x hx => by
    obtain ⟨hu, -⟩ := hflat hq
    obtain ⟨h, hh, hne⟩ := frameIn hq
    have hok := hk.1.2.1.2.1 q hu x hx
    rw [hh] at hok
    exact found (List.mem_cons.2 (effAnchor_mem st.S.flat x)) (root (hk.1.2.1.1.2.2.1 q hu x hx) hok hne)
  have origins : ∀ j ∈ List.range st.S.A.length, Survives (st.S.view c) (st.S.view c).F.tail j → (st.S.view c).org j ≠ none →
      firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs j) ≠ none := fun j _ hs ho => by
    cases hz : st.S.A[j]? with
    | none => unfold Survives at hs; rw [show (st.S.view c).A[j]? = none from hz] at hs; exact hs.elim
    | some z =>
      unfold Survives at hs
      rw [show (st.S.view c).A[j]? = some z from hz] at hs
      obtain ⟨za, hl⟩ := hs
      have hzo : z.origin ≠ none := fun e => ho (by simp [S3.org, show (st.S.view c).A[j]? = some z from hz, e])
      cases hh : z.holder with
      | frame h =>
        rw [hh] at hl
        obtain ⟨b, hb, hs⟩ := hheld j z h hz za hzo hh (htail.1 hl).2
        exact found hb hs
      | place q =>
        rw [hh] at hl
        obtain ⟨hu, -⟩ := hflat hl
        obtain ⟨h, hh', hne⟩ := frameIn hl
        have hok := hk.1.2.1.2.1 q hu j (hk.2.2 j z q hz za hzo hh hu)
        rw [hh'] at hok
        refine found ((effAnchor_mem st.S.flat j).resolve_left fun e => ?_) (root ⟨z, hz, za⟩ hok hne)
        have := effAnchor_root hw j
        rw [e] at this
        exact hzo (by simpa [S3.org, show st.S.flat.A[j]? = some z from hz] using this)
  have held : AnchorOrderHeldC (exitEffC st.S c) := by
    have hf' : (exitEffC st.S c).flat = { exitEff (st.S.view c) with F := (exitEffC st.S c).frames } := rfl
    exact held_of_order (ReparentAux.Pop.anchorOrderC hk.1.1.1 hw hk.1.2.1.2.1 hpop hf' anchors fun j hj hs ho => origins j hj hs ho)
      (ReparentAux.Pop.aux hk.1.1.1 hk.2.1 hk.2.2 hpop hf' fun j hj hs ho => origins j hj hs ho).2
  have hpre : KPre c (.exit : Demand Θ) st := by
    refine ⟨hcall, anchors, origins, fun q _ hq hnq l hl => ?_, held⟩
    have hu : st.S.flat.Usable q := (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive).1 hq
    refine hpin q hu (Classical.byContradiction fun hne => hnq ?_) l hl
    obtain ⟨h, k₁, k₂⟩ := hq.frameOf
    have k₁' : FrameOf st.S.flat q h := (FrameOf.congr (s := st.S.flat) (s' := st.S.view c) rfl).1 k₁
    exact usable_in hq k₁ (htail.2 ⟨(SC.mem_view_F hlive).1 k₂, fun e => hne (e ▸ pframe_iff.2 k₁')⟩)
  exact ⟨hpre, encap_of_no_entry hL hpre, hends⟩

/-- No live frame descends from the greatest one (S2 C3): the first condition of `exit_legal` for the current frame of the only live context. -/
theorem last_of_greatest {S : SC} {f : Nat} (h : ∀ g ∈ S.frames, g ≤ f) : ∀ g ∈ S.frames, f ∉ Access.chain S.parC g := fun g hg hm =>
  Nat.lt_irrefl f (Nat.lt_of_lt_of_le (chain_lt hm) (h g hg))

/-- In the only live context, the current frame is the greatest one (S2 C3): the stack decreases. -/
theorem greatest_alone {S : SC} (hk : KInvCA S) {c f : Nat} {rest : List Nat} (hstk : S.stk c = f :: rest) (ha : ∀ d, d ≠ c → S.stk d = []) : ∀ g ∈ S.frames, g ≤ f := by
  intro g hg
  obtain ⟨d, hd⟩ := SC.mem_frames.1 hg
  have hdc : d = c := Decidable.byContradiction fun hne => by rw [ha d hne] at hd; cases hd
  subst hdc
  have hdec := ReparentAux.stk_decreasing hk.1.1.1 d
  rw [hstk] at hd hdec
  rcases List.mem_cons.1 hd with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.1 hdec).1 g h)

/-- **What the O7 leaves** (S1 §73; B4.6.1, steps 4 and 5): a usable leaf which is not stored in the frame stays usable, with its initialization and its content. This is the promised result, on the
leaves of a destination that the caller still owns, whatever the authority that wrote it. -/
theorem exit_keeps {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c (.exit : Demand Θ) st o w st') {l : Nat}
    (hu : st.S.flat.Usable l) (hlf : isLeaf st.S.P l) (hn : st.S.flat.pframe l ≠ some ((st.S.stk c).headD 0)) :
    st'.S.flat.Usable l ∧ st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) := by
  have hu' : st'.S.flat.Usable l := (succ_usable hk hs hu.lt).2 ⟨hu, fun h => hn (pframe_iff.2 h)⟩
  obtain ⟨h₁, h₂, -⟩ := untouched_step hk hs hu.lt hlf hu' id
  exact ⟨hu', h₁, h₂⟩

/-- **The reanchoring of the O7** (S1 §73.4–5, effect; B4.6.1, step 5; CF-T57): an active authority goes on exactly if its holder survives, a place included. It keeps its identity, its mode, its
footprint and its holder; if it is derived, its new origin is the first of its chain that survives, whether a frame or a place holds it. The other ones are
extinguished, that of the result included. -/
theorem exit_reanchors {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.exit : Demand Θ) st o w st') {j : Nat} {y : Authority}
    (hy : st.S.A[j]? = some y) (ya : y.active = true) : ∃ y', st'.S.A[j]? = some y' ∧ y'.mode = y.mode ∧ y'.footprint = y.footprint ∧ y'.holder = y.holder ∧
      (y'.active = true ↔ Survives (st.S.view c) (st.S.view c).F.tail j) ∧
      (y'.active = true → (y.origin = none → y'.origin = none) ∧ (y.origin ≠ none → ∃ z, y'.origin = some z ∧ z ∈ st.S.flat.ancs j ∧
        Survives (st.S.view c) (st.S.view c).F.tail z ∧ ∀ b ∈ st.S.flat.ancs j, Survives (st.S.view c) (st.S.view c).F.tail b → b = z ∨ b ∈ st.S.flat.ancs z)) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = exitEffC st.S c := hS
  have hget : st'.S.A[j]? = some (exitG (st.S.view c) (st.S.view c).F.tail j y) := by
    rw [hS]; show (exitEff (st.S.view c)).A[j]? = _
    rw [exit_A_get, show (st.S.view c).A[j]? = some y from hy]; rfl
  obtain ⟨g₁, g₂, g₃⟩ := exitG_same (st.S.view c) (st.S.view c).F.tail j y
  refine ⟨_, hget, g₁, g₂, g₃, ⟨exitG_active, fun h => ?_⟩, fun ha => ⟨fun ho => ?_, fun ho => ?_⟩⟩
  · unfold exitG; rw [ite_eq_left h]; split <;> exact ya
  · have hsv := exitG_active ha
    unfold exitG; rw [ite_eq_left hsv, ho]; exact ho
  · have hsv := exitG_active ha
    have hne := hpre.origins j (List.mem_range.2 (lt_of_getElem? hy)) hsv (by simpa [S3.org, show (st.S.view c).A[j]? = some y from hy] using ho)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨h₁, h₂, h₃⟩ := firstSurv_ancs (j + 1) j (Nat.lt_succ_self j) z hz
    refine ⟨z, ?_, h₁, h₂, h₃⟩
    unfold exitG; rw [ite_eq_left hsv]
    cases ho' : y.origin with
    | none => exact absurd ho' ho
    | some b => exact hz

/-- The O7 extinguishes the authority of the result (B4.6.2): it is structural, and no O3 of it is needed. -/
theorem exit_ends_result {st st' : Shared} {c f r D : Nat} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c (.exit : Demand Θ) st o w st')
    (htop : (st.S.view c).top = f) (hd : Destined st.S r f D) : ¬ st'.S.flat.Active r := by
  obtain ⟨ls, ⟨y, hy, ya, -, yh, -⟩, -⟩ := hd.auth
  obtain ⟨y', hy', -, -, -, h, -⟩ := exit_reanchors hs hy ya
  rintro ⟨z, hz, za⟩
  cases Option.some.inj (hy'.symm.trans hz)
  have := h.1 za
  unfold Survives at this
  rw [show (st.S.view c).A[r]? = some y from hy] at this
  have hl := this.2
  rw [yh] at hl
  obtain ⟨hpre, -⟩ := kout_ok hs.1 hs.2.2.1
  have hcall := hpre.hasCaller
  have hpop := exitEffC_pop hk.1.1.1.nodup hcall
  have h₁ := (ReparentAux.Pop.view_tail hk.1.1.1.nodup hpop).1 hl
  have h₂ := ((ReparentAux.Pop.mem_frames hk.1.1.1.nodup hpop).1 h₁).2
  apply h₂
  rw [← htop]
  obtain ⟨g, rest, hg⟩ := List.exists_cons_of_ne_nil (l := st.S.stk c) (fun e => by rw [e] at hcall; exact hcall rfl)
  rw [SC.view_top hg, hg]; rfl

end

end Ern.ControlFlow
