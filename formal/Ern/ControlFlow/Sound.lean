import Ern.ControlFlow.Accept
import Ern.ControlFlow.Capacity
import Ern.ControlFlow.Epilogue
import Ern.ControlFlow.Identity

/-!
# From the static judgment to the executions of a plan (B1.7, B3.6.5, B3.6.6)

* `Grants`: the contracts of identity and shape of an execution, that the judgment does not read by type;
* `Grants.of`: these contracts from guarantees that mention no execution;
* `Carried`: a control and a state are at a node of the plan whose least solution represents the state;
* `carried_run`: every execution of a judged plan stays so, from an entry that is represented;
* `safeRel_of_static`: these controls and states form a safe relation, so the plan has a derivation (B1.7).

No theorem of this module assumes that a request of an execution is legal, that it succeeds, or that the execution ends.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {P : Program Θ Empty} {σ₀ : Config (Ctl Θ Empty)}

/-- A control with a local step has no request (B1.1.3, B1.2). -/
theorem request_of_tau {X : Type} {P : Program Θ X} {q q' : Ctl Θ X} (ht : tauStep q = some q') : request P q = none := by
  obtain ⟨hu, ht⟩ := tauStep_iff.1 ht
  cases hr : request P q with
  | none => rfl
  | some r =>
    rcases request_user hu hr with ⟨_, _, _, _, hc, -⟩ | ⟨-, hc, hk, -⟩ | ⟨_, _, _, _, hc, hau, -⟩ | ⟨_, _, _, _, _, hc, -⟩ | ⟨_, _, _, hc, hau, -⟩ |
      ⟨_, _, hc, -⟩ | ⟨_, _, hc, hk, -⟩ | ⟨_, _, _, hc, -⟩ | ⟨-, hc, hk, -⟩
    all_goals rcases ht with ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩
    all_goals rw [hc] at h
    all_goals first | cases h | skip
    all_goals simp_all [tauCur]

/-- The contracts of identity on the executions from `σ₀`: the declared class of the places that an O14 creates (S1 §71, §48), a
dependency declared real, for the demand of its position in the state where this position emits it (S1 §64.2), and the end of the
external obligation that a pinning site declared so creates (S1 §75). -/
structure Grants (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (P : Program Θ Empty) (σ₀ : Config (Ctl Θ Empty)) : Prop where
  kinds : ∀ {h σ q n}, Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ) → σ.Q 0 = some q → q.phase.User → At D n q →
    ∀ i, n.cur = .opening i → ∀ j < (Γ.shape D.skel (i + 1)).length,
      Kinded Θ G (kindOf Γ D.skel ⟨i + 1, j, false⟩) (σ.st.S.P.length + j)
  real : ∀ {h σ q n}, Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ) → σ.Q 0 = some q → q.phase.User → At D n q →
    ∀ i d y a p x, n.cur = .run i → D.headAt i = some (.depend d y) →
      (Head.depend d y : Head Θ Empty).request q.env = some (.core (.depend a p x)) → G.real i = true → Θ.Depends 0 σ.st p x
  ended : ∀ {h σ q n}, Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ) → σ.Q 0 = some q → q.phase.User → At D n q →
    ∀ i d, n.cur = .run i → D.headAt i = some (.pin d) → G.ended i = true → Θ.ks.toK.ExternalDone σ.st.S.pins.length

/-- The identities of the places are never fewer (S1 §39). -/
theorem run_places (hdd : DDSound Θ.ks.toK) {m : Mach} (hk : KInvCA σ₀.st.S) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (.empty Θ) m) (.running σ₀) h (.running σ)) : σ₀.st.S.P.length ≤ σ.st.S.P.length := by
  refine ((hr.invariant (Inv := fun σ => KInvCA σ.st.S ∧ σ₀.st.S.P.length ≤ σ.st.S.P.length) ?_ ?_).2 σ (.inl rfl)).2
  · rintro σ a σ' ⟨hk, hl⟩ (hs | hs)
    · obtain ⟨h₁, h₂, -⟩ := step_ids hdd (Ext.empty_lawful _) Ext.empty_keepsIds hs hk
      exact ⟨h₁, Nat.le_trans hl h₂.len⟩
    · cases hs <;> exact ⟨hk, hl⟩
  · rintro σ (h | h) <;> cases h
    exact ⟨hk, Nat.le_refl _⟩

/-- The contracts of identity from three guarantees that mention no execution: the class of every place whose identity is not one of the
start, the dependencies, and the ends of the external obligations. -/
theorem Grants.of (hdd : DDSound Θ.ks.toK) (hk : KInvCA σ₀.st.S)
    (h₁ : ∀ i j p, j < (Γ.shape D.skel (i + 1)).length → σ₀.st.S.P.length ≤ p → Kinded Θ G (kindOf Γ D.skel ⟨i + 1, j, false⟩) p)
    (h₂ : ∀ i st q x, G.real i = true → Θ.Depends 0 st q x) (h₃ : ∀ i o, G.ended i = true → Θ.ks.toK.ExternalDone o) : Grants Γ G D P σ₀ where
  kinds hr _ _ _ i _ j hj := h₁ i j _ hj (Nat.le_trans (run_places hdd hk hr) (Nat.le_add_right _ _))
  real _ _ _ _ i _ _ _ p x _ _ _ hr := h₂ i _ p x hr
  ended _ _ _ _ i _ _ _ he := h₃ i _ he

/-- The control `q` in the state `st` is at a node of the plan whose least solution represents them (B3.6.1, B3.6.5). -/
structure Carried (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (q : Ctl Θ Empty) (st : Shared) : Prop where
  user : q.phase.User
  entry : q.phase = .entry
  formed : q.Formed
  sites : SitesC q.kont q.cur
  here : ∃ n ρ val t, (D.flow Γ G).Reached n ∧ ((D.flow Γ G).Flows n).Has t ∧ Track Γ G D ρ val n q st t

/-- The state of a node represents the truths after the announced effect of an edge into it (B3.6.5). -/
theorem flows_tick {n : Node} {t : Atom → Bool} (hn : (D.flow Γ G).Reached n) (ht : ((D.flow Γ G).Flows n).Has t) {e : Issue × Node}
    (he : e ∈ D.skel.succ n) : ((D.flow Γ G).Flows e.2).Has ((edgeEff Γ D.skel G D.headAt n e.1).tick t) := fun f =>
  (D.flow Γ G).flows_closed.edge n hn e he f _ (ht.step true _ f)

variable (hj : Static Γ G D)
include hj

theorem static_true {n : Node} {t : Atom → Bool} (hn : (D.flow Γ G).Reached n) (ht : ((D.flow Γ G).Flows n).Has t) :
    ∀ c ∈ D.obls Γ G n, c.2.True t := fun c hc => Query.must_holds ht true (hj n hn c hc)

theorem static_single {n : Node} (hn : (D.flow Γ G).Reached n) : n.Single :=
  let ⟨_, ht⟩ := (D.flow Γ G).flows_total hn
  single_of (static_true hj hn ht)

theorem Carried.tau {q q' : Ctl Θ Empty} {st : Shared} (h : Carried Γ G D q st) (ht : tauStep q = some q') : Carried Γ G D q' st := by
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := h.here
  have hsucc : ∀ {e}, e ∈ D.skel.succ n → (D.flow Γ G).Reached e.2 := fun he => hn.step (List.mem_map.2 ⟨_, he, rfl⟩)
  obtain ⟨e, he, ρ', val', hT'⟩ := hT.tau (static_true hj hn hf) h.sites (fun e he => static_single hj (hsucc he)) ht
  have hu : q'.phase.User := by
    obtain ⟨hu, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := tauStep_iff.1 ht <;> exact hu
  exact ⟨hu, (tauStep_phase ht).trans h.entry, move_formed (tau_move ht) h.formed, move_sites (tau_move ht) h.formed h.sites,
    e.2, ρ', val', _, hsucc he, flows_tick hn hf he, hT'⟩

theorem Carried.op {q : Ctl Θ Empty} {st st' : Shared} (h : Carried Γ G D q st) (hG : G.Sound Θ) (hnd : ¬ q.Done)
    (hS : ∀ n, At D n q → (D.flow Γ G).Reached n → Served Γ G D P n q st) {d : Demand Θ} (hr : request P q = some (.core d))
    {o : Obs} {w : Edge × Option LVal} (ho : Adm .typed d st o) (hs : Succ 0 d st o w st') :
    Carried Γ G D (resumeDone P q w.1 w.2) st' := by
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := h.here
  have hns : tauStep q = none ∧ q.cur ≠ .run .trap := by
    have hu := h.user
    refine ⟨?_, ?_⟩
    · cases ht : tauStep q with
      | none => rfl
      | some q' => rw [request_of_tau ht] at hr; cases hr
    · intro e
      rcases request_user hu hr with ⟨_, _, _, _, hc, -⟩ | ⟨-, hc, -⟩ | ⟨_, _, _, _, hc, -⟩ | ⟨_, _, _, _, _, hc, -⟩ | ⟨_, _, _, hc, -⟩ |
          ⟨_, _, hc, -⟩ | ⟨_, _, hc, -⟩ | ⟨_, _, _, hc, -⟩ | ⟨-, hc, -⟩ <;> rw [e] at hc <;> cases hc
  obtain ⟨d', hd', -, -, hall⟩ := hT.request (P := P) hG (hS n hT.at_ hn) (static_true hj hn hf) h.user hns.1 hns.2 hnd
  rw [hr] at hd'; cases hd'
  obtain ⟨e, he, ρ', val', hT'⟩ := hall o w st' ho hs
  have hw : w = result st.S d o := hs.2.2.2.2.2
  have hmv : Move Θ Empty q (opEvent q st.S o (.core d)) (resumeDone P q w.1 w.2) :=
    op_move (E := .empty Θ) (m := .typed) (c := 0) (Ext.empty_lawful _) h.user.begun hr
      (out := ⟨.done w.1 w.2, labels st 0 d o, none, d.retires, st'⟩) ⟨w, hs, rfl, rfl, rfl, rfl⟩
  suffices hph : (resumeDone P q w.1 w.2).phase = q.phase from ⟨hph ▸ h.user, hph.trans h.entry, move_formed hmv h.formed, move_sites hmv h.formed h.sites, e.2, ρ', val', _, hn.step (List.mem_map.2 ⟨e, he, rfl⟩),
    flows_tick hn hf he, hT'⟩
  rcases hT.at_.done (P := P) (S := st.S) (o := o) (obls_no_call (static_true hj hn hf)) h.user hr with ⟨-, -, h₃, -⟩ | ⟨h₃, -⟩ | ⟨_, _, _, hph, -⟩
  · -- the plan is not complete
    subst h₃
    obtain ⟨hc, hk⟩ := hT.at_
    refine absurd ⟨?_, ?_⟩ hnd
    · generalize q.cur = cur at hc
      cases hc with
      | run hc => rcases hc with ⟨-, h⟩ | ⟨_, _, h, -⟩
                  · rw [h]
                  · cases h
    · generalize q.kont = K at hk; cases hk; rfl
  · rw [h.entry] at h₃; cases h₃
  · rw [hw, hph]

end

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {P : Program Θ Empty} {σ₀ σ : Config (Ctl Θ Empty)}
  {q₀ : Ctl Θ Empty} {R : Reserve} {f cap : Nat} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}

theorem Rules.Declares.sound (h : G.Declares Θ D) (hdd : DDSound Θ.ks.toK) : G.Sound Θ :=
  ⟨h.valid, h.ends, h.releases, h.mayOwe, h.stores, h.quiet, h.freeable, hdd⟩

/-- The declared entry of a plan (B1.6, B2.1.4, B3.6.5): that of the fragment, for a formed plan, with names whose facts at its first
node are the declared ones. -/
structure Entered (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (R : Reserve) (f : Nat) (σ₀ : Config (Ctl Θ Empty)) (q₀ : Ctl Θ Empty) :
    Prop where
  opens : FragmentEntry R 0 f σ₀ q₀ D
  phase : q₀.phase = .entry
  formed : D.Formed [] false
  facts : ∃ ρ val, Track Γ G D ρ val D.skel.first q₀ σ₀.st fun a => decide (a ∈ G.entry)

/-- The contracts of a judged plan on its executions from `σ₀` (B1.1.6, B2.1.4, B3.6.1): what the judgment reads by type, the
soundness of the deallocation contract, a provider with room for the bound of the plan, and the contracts of identity. The entry declares no
status (B5.9.1): its delivery is not one of the demands of the designated plan. -/
structure Backs (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (P : Program Θ Empty) (R : Reserve) (cap : Nat) (σ₀ : Config (Ctl Θ Empty)) :
    Prop where
  declares : G.Declares Θ D
  disjoint : DDSound Θ.ks.toK
  capacity : Capacity Θ.ks.toK R cap
  peak : D.peak ≤ cap
  grants : Grants Γ G D P σ₀
  plain : P.status = none

theorem Backs.served (hb : Backs Γ G D P R cap σ₀) (h₀ : FragmentEntry R 0 f σ₀ q₀ D)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) {n : Node}
    (hn : At D n q) : Served Γ G D P n q σ.st where
  backed i _ hc hh := {
    value := fun τ v e hd => hb.declares.value i τ v (e ▸ hh) hd
    pure := fun f args vs e hd ha => hb.declares.pure i f args vs (e ▸ hh) hd ha
    rmw := fun a o f args vs e hd ha => hb.declares.rmw i a o f args vs (e ▸ hh) hd ha
    cas := fun a s f c e' n v e hd ha => hb.declares.cas i a s f c e' n v (e ▸ hh) hd ha
    real := fun d y a p x e hreq hreal => hb.grants.real hr hq hu hn i d y a p x hc (e ▸ hh) (e ▸ hreq) hreal }
  kinds := hb.grants.kinds hr hq hu hn
  ended := hb.grants.ended hr hq hu hn
  room _ _ _ hreq :=
    have h := capacity_suffices (Ext.empty_lawful _) hb.disjoint hb.capacity h₀ hb.peak hr hq hreq
    ⟨h.1, h.2.2.2.2⟩

/-- **Every execution of a judged plan stays represented** (B3.6.5, B3.6.6), from a represented entry: on every prefix of the typed
machine, the control is at a node whose least solution represents the state, or the entry has returned. No other context runs. -/
theorem carried_run (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) :
    (∀ c, c ≠ 0 → σ.Q c = none) ∧ ∃ q, σ.Q 0 = some q ∧ (Carried Γ G D q σ.st ∨ q.phase = .returned ∨ q.phase = .completed) := by
  have key := Run.invariant (Step := Step P (.empty Θ) .typed) (Inv := fun σ => ControlLive σ ∧
      (∃ h, Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) ∧ (∀ c, c ≠ 0 → σ.Q c = none) ∧
      ∃ q, σ.Q 0 = some q ∧ (Carried Γ G D q σ.st ∨ q.phase = .returned ∨ q.phase = .completed)) ?_ hr ?_
  · exact (key.2 σ (.inl rfl)).2.2
  · rintro σ a σ₁ hI (hs | hs)
    · obtain ⟨hl, ⟨h, hr⟩, ha, q, hq, hi⟩ := hI
      have hac : a.ctx = 0 := Decidable.byContradiction fun hne => by
        have : σ.Q a.ctx ≠ none := by cases hs <;> simp_all [Act.ctx]
        exact this (ha _ hne)
      refine ⟨controlLive_step (Ext.empty_lawful _) hl hs, ⟨_, hr.append (.cons hs (.nil _))⟩, ?_⟩
      cases hs with
      | @tau c q₀ q₁ hc ht =>
        cases (show c = 0 from hac)
        rw [hq] at hc; cases hc
        refine ⟨fun d hd => (setAt_ne _ _ hd).trans (ha d hd), q₁, by simp [Config.next, CtlChange.apply], ?_⟩
        rcases hi with hi | h | h
        · exact .inl (hi.tau hj ht)
        all_goals have := (tauStep_iff.1 ht).1; rw [h] at this; exact this.elim
      | @op c q₀ r o out hc hreq ho hsu =>
        cases (show c = 0 from hac)
        rw [hq] at hc; cases hc
        cases r with
        | ext x => exact x.elim
        | core d =>
          have hnf : d ≠ .finish := by
            rintro rfl
            have hph := (finish_end hreq).1
            rcases hi with hi | h | h
            · rw [hi.entry] at hph; cases hph
            · rw [h] at hph; cases hph
            · rw [h] at hph; cases hph
          have hrt : d.retires = false := by cases d <;> first | rfl | exact absurd rfl hnf
          have hself := (next_core (E := Ext.empty Θ) hreq hsu (st := out.st)).trans (ite_eq_right (by rw [hrt]; nofun))
          have hoth : ∀ d', d' ≠ 0 → (σ.next 0 ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q d' = none := fun d' hd' => by
            rcases next_others (E := Ext.empty Θ) hreq hsu (st := out.st) hd' with e | ⟨cl, x, t, hu, hcur, -⟩
            · exact e.trans (ha d' hd')
            · exfalso
              rcases hi with hi | h | h
              · obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hi.here
                have hcl := obls_no_call (static_true hj hn hf)
                have hat := hT.at_.1
                rw [hcur] at hat
                generalize hs : n.cur = s at hat
                cases hat
                rename_i hrun
                obtain ⟨i, p₀, e₁, -, hi', hr', hp⟩ := hrun.run nofun
                cases Plan.placed_inv hr' hp
                exact hcl i (hs.trans e₁) hi'
              · rw [h] at hu; exact hu
              · rw [h] at hu; exact hu
          obtain ⟨res, hs', hw, -, hfr, -⟩ := hsu
          have hres := hs'.2.2.2.2.2
          rw [← hres] at hself
          refine ⟨hoth, resumeDone P q res.1 res.2, hself, ?_⟩
          rcases hi with hi | h | h
          · by_cases hd : q.Done
            · refine .inr (.inl ?_)
              rcases request_user hi.user hreq with ⟨_, _, _, _, h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
                ⟨_, _, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, -, h⟩
              · rw [hd.1] at h; cases h
              · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
                cases h; cases hd.1; cases hd.2
                rw [resume_epilogue ⟨rfl, rfl, rfl⟩, hb.plain]; rfl
              iterate 4 rw [hd.1] at h; cases h
              · rw [hd.2] at h; cases h
              · rw [hd.1] at h; cases h
              · exact absurd (Req.core.inj h) hnf
            · exact .inl (hi.op hj (hb.declares.sound hb.disjoint) hd (fun n hn _ => hb.served h₀.opens hr hq hi.user hn) hreq ho hs')
          all_goals
            obtain ⟨ph, env, pay, cur, K, nx⟩ := q
            cases h; cases hreq
      | @failed _ _ x => exact x.elim
      | @complete q₀ hc hph =>
        rw [hq] at hc; cases hc
        exact ⟨fun d hd => by simpa [Config.next, CtlChange.apply, setAt, hd, Act.ctx] using ha d hd, _,
          by simp [Config.next, CtlChange.apply]; rfl, .inr (.inr rfl)⟩
    · cases hs <;> exact hI
  · rintro σ (hs | hs) <;> cases hs
    obtain ⟨ρ, val, hT⟩ := h₀.facts
    have hc := h₀.opens.plan; have hk := h₀.opens.start
    refine ⟨h₀.opens.live, ⟨[], .nil _⟩, h₀.opens.alone, q₀, h₀.opens.control, .inl ⟨h₀.opens.user, h₀.phase, formed_start hc hk h₀.formed,
      sites_start (by simp [Ctl.live, hc, hk, Cur.live, liveK]), _, ρ, val, _, .start, fun f => ?_, hT⟩⟩
    exact (D.flow Γ G).flows_closed.entry f _ rfl

/-- The controls of context 0 and the states that the executions from `σ₀` reach in the user code. -/
def Attains (P : Program Θ Empty) (σ₀ : Config (Ctl Θ Empty)) (q : Ctl Θ Empty) (st : Shared) : Prop :=
  ∃ h σ, Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ) ∧ σ.Q 0 = some q ∧ σ.st = st ∧ q.phase.User

/-- **The head demand of a judged plan** (B3.6.6): on every prefix, a control in the user code is completed, stops by `trap`, has a local
step, or has a demand that is formed, legal and without the failure of an O14. -/
theorem attains_moves (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀) {q : Ctl Θ Empty} {st : Shared}
    (h : Attains P σ₀ q st) : q.Done ∨ q.cur = .run .trap ∨ (∃ q', tauStep q = some q') ∨
      ∃ r, request P q = some (.core r) ∧ Legal 0 r st ∧ ¬ Fails 0 r st := by
  obtain ⟨l, σ, hr, hq, rfl, hu⟩ := h
  obtain ⟨-, q', hq', hc⟩ := carried_run hj hb h₀ hr
  rw [hq] at hq'; cases hq'
  have hc : Carried Γ G D q σ.st := hc.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hc.here
  by_cases hd : q.Done
  · exact .inl hd
  by_cases ht : q.cur = .run .trap
  · exact .inr (.inl ht)
  cases hs : tauStep q with
  | some q' => exact .inr (.inr (.inl ⟨q', rfl⟩))
  | none =>
    obtain ⟨d, h₁, h₂, h₃, -⟩ := hT.request (hb.declares.sound hb.disjoint) (hb.served h₀.opens hr hq hu hT.at_) (static_true hj hn hf) hu hs ht hd
    exact .inr (.inr (.inr ⟨d, h₁, h₂, h₃⟩))

/-- **The exit of a judged plan** (S1 §73; B3.7.3): at the completed plan of the entry invocation, the O7 of the program is legal. -/
theorem attains_exit (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀) {q : Ctl Θ Empty} {st : Shared}
    (h : Attains P σ₀ q st) (hd : q.Done) : Legal 0 (.bootExit : Demand Θ) st := by
  obtain ⟨l, σ, hr, hq, rfl, hu⟩ := h
  obtain ⟨-, q', hq', hc⟩ := carried_run hj hb h₀ hr
  rw [hq] at hq'; cases hq'
  have hc : Carried Γ G D q σ.st := hc.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hc.here
  have hn₀ : n = ⟨.done, []⟩ := by
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    cases hd.1; cases hd.2
    rcases At.done (P := P) (q := ⟨.entry, env, pay, .run .skip, [], nx⟩) (S := σ.st.S) (o := .none) ⟨hT.at_.1, hT.at_.2⟩
      (obls_no_call (static_true hj hn hf)) trivial (d := P.epilogue) rfl with
      ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, h, -⟩
    · exact h
    · cases h
    · rw [resume_epilogue ⟨rfl, rfl, rfl⟩, hb.plain] at h; cases h
  subst hn₀
  exact ready_exit hT.rep hT.caller (hb.declares.sound hb.disjoint).ends fun c hc => static_true hj hn hf c (by
    unfold Plan.obls oblsAt; simp only [ite_true]; exact List.mem_append.2 (.inr hc))

/-- **The coverage of a judged plan** (B3.9.1): each head demand is covered, those of O3, O4 and O8 included. -/
theorem attains_covered (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀) {q : Ctl Θ Empty} {st : Shared}
    (h : Attains P σ₀ q st) {hd : Head Θ Empty} {x : Option Nat} {alt fail : Plan Θ Empty} (hc : q.cur = .run (.op hd x alt fail)) :
    NoUncoveredAt .typed 0 (fun env s => env = q.env ∧ s = st) hd := by
  obtain ⟨l, σ, hr, hq, rfl, hu⟩ := h
  obtain ⟨-, q', hq', hc'⟩ := carried_run hj hb h₀ hr
  rw [hq] at hq'; cases hq'
  have hc' : Carried Γ G D q σ.st := hc'.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hc'.here
  have ho := static_true hj hn hf
  have hs : tauStep q = none := by
    cases hs : tauStep q with
    | none => rfl
    | some q' => obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 hs <;> rw [hc] at h <;> cases h
  rcases hT.still ho hu hs with h | h | ⟨h, x', a, f', i, hc₁, hn₁, a₀, f₀, hi⟩ | ⟨i, A, p, u, h, -⟩ | ⟨wy, F, A, e, t₀, t', h, -⟩ | ⟨wy, F, A, u, h, -⟩
  · rw [h.1] at hc; cases hc
  · rw [h] at hc; cases hc
  · rw [hc] at hc₁; cases hc₁
    obtain ⟨hs, -, -, -, hhd⟩ := op_site (Γ := Γ) hi
    obtain ⟨d, -, -, -, h, -⟩ := hT.rep.head (hb.declares.sound hb.disjoint) hT.env hi (fun c hc' => ho c (mem_obls (by rw [hn₁]; simp only; rw [hhd]; exact hc')))
      ((hb.served h₀.opens hr hq hu hT.at_).backed i hd hn₁ hhd) hT.ended
    exact h
  all_goals rw [hc] at h; cases h

/-- **The judgment gives a safe relation** (B1.7, B3.6.6): without permitted interference, the controls and the states that a judged plan
reaches are kept by the steps, and each of their demands is formed, legal, covered and without the failure of an O14. -/
theorem safeRel_of_static (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀) :
    SafeRel P .typed 0 (fun _ s s' => s' = s) (Attains P σ₀) where
  user h := let ⟨_, _, _, _, _, hu⟩ := h; hu
  env h e := e ▸ h
  tau := by
    rintro q q' st ⟨l, σ, hr, hq, rfl, hu⟩ ht
    refine ⟨_, _, hr.append (.cons (.tau hq ht) (.nil _)), by simp [Config.next, CtlChange.apply], rfl, ?_⟩
    obtain ⟨hu, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := tauStep_iff.1 ht <;> exact hu
  op := by
    rintro q st r o w st' ⟨l, σ, hr, hq, rfl, hu⟩ hd hreq ho hs
    have hout : OutRel (Ext.empty Θ) 0 (.core r : Req Θ Empty) σ.st o ⟨.done w.1 w.2, labels σ.st 0 r o, none, r.retires, st'⟩ := ⟨w, hs, rfl, rfl, rfl, rfl⟩
    have hs' := Step.op (P := P) (E := Ext.empty Θ) (m := .typed) hq hreq ho hout
    obtain ⟨-, q', hq', hc⟩ := carried_run hj hb h₀ hr
    rw [hq] at hq'; cases hq'
    have hc : Carried Γ G D q σ.st := hc.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
    have hrt : r.retires = false := by
      cases r <;> first | rfl | skip
      have := (finish_end hreq).1; rw [hc.entry] at this; cases this
    have hres := hs.2.2.2.2.2
    exact ⟨_, _, hr.append (.cons hs' (.nil _)), by rw [hres] at hout ⊢; exact (next_core (E := Ext.empty Θ) hreq hout (st := st')).trans (ite_eq_right (by rw [hrt]; nofun)), rfl,
      (hc.op hj (hb.declares.sound hb.disjoint) hd (fun n hn _ => hb.served h₀.opens hr hq hu hn) hreq ho hs).user⟩
  moves h hd := (attains_moves hj hb h₀ h).resolve_left hd
  covered h hc := attains_covered hj hb h₀ h hc
  single := by
    rintro q st ⟨l, σ, hr, hq, rfl, hu⟩
    have := (fragment_held (Ext.empty_lawful _) hb.disjoint h₀.opens hr hq hu).tidy.cur
    exact ⟨fun cl hc => by rw [hc] at this; exact this, fun cl x hc => by rw [hc] at this; exact this⟩

/-- **No rejected demand, no failed O14** (B1.2, B2.1.4, B3.6.6), on every prefix of the typed machine from a represented entry: a judged
plan has no illegal head demand, its exit included, and none of its O14 is refused by the provider. The boundary clause of a demand is
part of its legality: each end is admissible (B3.7.3). -/
theorem judged_run (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {c : Nat} :
    ¬ Pending P (.empty Θ) σ c .reject ∧ ∀ q d, σ.Q c = some q → request P q = some (.core d) → Legal c d σ.st ∧ ¬ Fails c d σ.st := by
  have key : ∀ q d, σ.Q c = some q → request P q = some (.core d) → Legal c d σ.st ∧ ¬ Fails c d σ.st := by
    intro q d hq hreq
    obtain ⟨ha, q', hq', hc⟩ := carried_run hj hb h₀ hr
    obtain rfl : c = 0 := Classical.byContradiction fun hn => by rw [ha c hn] at hq; cases hq
    rw [hq] at hq'; cases hq'
    rcases hc with hc | h | h
    · have hat : Attains P σ₀ q σ.st := ⟨h, σ, hr, hq, rfl, hc.user⟩
      rcases attains_moves hj hb h₀ hat with hd | ht | ⟨q', ht⟩ | ⟨r, h₁, h₂, h₃⟩
      · have hl := attains_exit hj hb h₀ hat hd
        rcases request_user hc.user hreq with ⟨_, _, _, _, h, -⟩ | ⟨-, -, -, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
          ⟨_, _, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨h, -⟩
        · rw [hd.1] at h; cases h
        · rw [epilogue_none hb.plain] at h; cases h; exact ⟨hl, id⟩
        iterate 4 rw [hd.1] at h; cases h
        · rw [hd.2] at h; cases h
        · rw [hd.1] at h; cases h
        · rw [hc.entry] at h; cases h
      · rcases request_user hc.user hreq with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
          ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;> rw [ht] at h <;> cases h
      · exact absurd hreq (by rw [request_of_tau ht]; nofun)
      · rw [hreq] at h₁; cases h₁; exact ⟨h₂, h₃⟩
    all_goals
      obtain ⟨ph, env, pay, cur, K, nx⟩ := q
      cases h; cases hreq
  refine ⟨?_, key⟩
  rintro ⟨q, r, hq, hreq, hrej⟩
  cases r with
  | ext x => exact x.elim
  | core d => exact hrej (key q d hq hreq).1

end

end Ern.ControlFlow
