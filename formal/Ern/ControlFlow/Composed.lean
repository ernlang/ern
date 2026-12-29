import Ern.ControlFlow.Concerted

/-!
# Safety of a program with several contexts (B7.1, B1.7, B1.8, B4.3, B7.12, B7.14)

The conclusions of `SafeConcurrent` on the executions of the program, for the machine for which it is accepted, on every prefix and every interleaving:

* `concurrent_safe`: each pending request of each live context, one that waits included, is legal, no O14 fails, and no rejected request is pending, whatever the next step is;
* `concurrent_orderly`: each one is disciplined, after the operations that its context has done;
* `concurrent_calls`: each open invocation of each context satisfies its contract on its actual operations;
* `concurrent_ended`: the completion of a context is its one C7, and the relation of the end of its contract holds in the state that this C7 has left;
* `concurrent_typed`: the same on `D(P)`, on the cut and the infinite elements too, without any graph of events.

No premise is on the behavior of another context, on progress or on success.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {N : Concert Θ Empty} {ρ : Roster} {D : Roster → Dom Θ Empty}

/-! ## The requests of a configuration -/

theorem Preparing.legal {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)} {n : Nat} {st : Shared} (hp : Preparing (D ρ) P B rs σ n st)
    {c : Nat} {q : Ctl Θ Empty} {r : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core r)) : Legal c r σ.st ∧ ¬ Fails c r σ.st := by
  obtain ⟨rfl, hf, hn, -, -⟩ := hp
  obtain ⟨rfl, rfl⟩ := lone_own hq
  by_cases hlt : n < P.prep.length
  · obtain ⟨⟨src, rg, md⟩, hget⟩ : ∃ x, P.prep[n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
    have : r = .bootDerive src rg md := by simp [request, booting, hget] at hr; exact hr.symm
    subst this
    exact ⟨(hE.prep n src rg md hget _ hf).1, id⟩
  · obtain rfl : n = P.prep.length := by omega
    have : r = .bootEnter P.params P.locals := by simp [request, booting] at hr; exact hr.symm
    subst this
    exact ⟨(hE.starts _ hf).1, id⟩

/-- **Each request of a configuration that satisfies the joint invariant is legal, and no O14 fails** (B1.2; B2.1.4; B7.1; B7.14): those of the plans, the creations, the O6, the deliveries and the O7 of the calls, those of the end of the entry, and the C7 of the created contexts. It is examined whether the request can be followed by a step or not. -/
theorem Concerted.legal (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hi : Concerted N (D ρ) m P ρ Out rs σ) {c : Nat} {q : Ctl Θ Empty} {r : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core r)) : Legal c r σ.st ∧ ¬ Fails c r σ.st := by
  have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
  by_cases hc : c = 0
  · subst hc
    obtain ⟨rs₁, rs₂, os, -, -, he⟩ := hi.entry
    rcases he.follower.holding.stands q hq with ⟨hu, -⟩ | ⟨h | h | h, -⟩
    · have hm := holding_modular he.follower.follows hv (.inr ⟨_, rfl⟩) he.follower.holding he.follower.tracked hq hu
      refine ⟨?_, hm.noFail r hr⟩
      by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
      · obtain ⟨C', hC', hp⟩ := he.follower.ends hq hu hx.2.1 hx.2.2
        cases hE.leaves C' hC'
        have : r = P.epilogue := by
          obtain ⟨h₁, h₂, h₃⟩ := id hx
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; rfl
        subst this
        have hcl := hE.closes
        unfold Concert.Closes at hcl
        unfold Program.epilogue
        cases hst : P.status with
        | none => rw [hst] at hcl; exact (hcl _ _ hp).1
        | some t => rw [hst] at hcl; obtain ⟨M, -, h₁, -⟩ := hcl; exact (h₁ _ _ hp).1
      · exact hm.legal r hr hx fun hf => by subst hf; exact hi.boot q hq (finish_end hr).1
    · simp [request, h] at hr
    · simp [request, h] at hr
    · cases (delivered_ask h hr).2.2
      obtain ⟨t, -, M, -, hp, hx⟩ := he.delivered q hq h
      exact ⟨(hx _ _ hp).1, id⟩
  · obtain ⟨u, K, rs₁, r₀, rs₂, -, hb, ⟨F, Dₑ, A', Out', O', os, -, hU, hf, hp⟩, hbody⟩ := hi.tasks c hc (by rw [hq]; nofun)
    have hu : q.phase.User := by rw [hbody q hq]; trivial
    have hm := holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu
    refine ⟨?_, hm.noFail r hr⟩
    by_cases hfin : r = .finish
    · subst hfin
      obtain ⟨-, h₂, h₃⟩ := finish_end hr
      obtain ⟨B', hB', hpt⟩ := hf.ends hq hu h₂ h₃
      have := (hU.ends B' hB' _ _ (by rw [hb.ctx]; exact hpt) (by exact hp)).1
      rw [hb.ctx] at this; exact this
    · exact hm.legal r hr (fun hx => by have := hbody q hq; rw [hx.1] at this; cases this) hfin

/-- An execution gives the uses of its created contexts, and those of one more step (B7.1). -/
theorem enrolls {s s' : RunState (Ctl Θ Empty)} {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) s h s') : ∃ ρ : Roster, ∀ c, Enrolled ρ P c h := ⟨rosterOf P h, run_enrolled hr⟩

/-- **On every execution of an accepted program, each configuration is in its preparation or satisfies the joint invariant** (B7.1), for every family of uses that contains those of the history. -/
theorem concurrent_state (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hρ : ∀ c, Enrolled ρ P c h) :
    ∃ B A C Out O, N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O ∧ ((∃ k st, Preparing (D ρ) P B (records h σ.st) σ k st) ∨ Concerted N (D ρ) m P ρ Out (records h σ.st) σ) :=
  let ⟨B, A, C, Out, O, hE⟩ := hS.entered ρ
  ⟨B, A, C, Out, O, hE, concerted_run hS hE _ rfl hr hρ⟩

/-- **No rejected request and no failed O14 in an accepted program with several contexts** (B1.2, B1.7, B2.1.4; B7.1, B7.14): on every prefix of every execution, whatever the interleaving, each pending request of each live context is legal, that of a context that waits or resumes included, and no O14 fails. The conclusion precedes the choice of any
next step, and supposes nothing of the behavior of another context, of progress nor of success. -/
theorem concurrent_safe (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} : ¬ Pending P (Ext.empty Θ) σ c .reject ∧
    ∀ q r, σ.Q c = some q → request P q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  have key : ∀ q r, σ.Q c = some q → request P q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st := fun q r hq hreq => by
    rcases hi with ⟨k, st, hp⟩ | hi
    · exact hp.legal hE hq hreq
    · exact hi.legal hS hE hq hreq
  refine ⟨?_, key⟩
  rintro ⟨q, r, hq, hreq, hrej⟩
  cases r with
  | ext x => exact x.elim
  | core r => exact hrej (key q r hq hreq).1

/-! ## The discipline of the requests (B7.2, B7.21, B7.33) -/

/-- The operations of a created context are those that it has done since its creation (B7.5). -/
theorem Born.own {d : Nat} {u : TaskUse} {K : Task Θ Empty} {rs₁ rs₂ : List (Rec Θ Empty)} {r₀ : Rec Θ Empty} (hb : Born N ρ d u K rs₁ r₀) : (rs₁ ++ r₀ :: rs₂).filter (·.ownOp d) = rs₂.filter (·.ownOp d) := by
  have : rs₁ ++ r₀ :: rs₂ = (rs₁ ++ [r₀]) ++ rs₂ := by simp
  rw [this, List.filter_append, List.filter_eq_nil_iff.2 fun r hr => by rw [hb.early r hr]; exact Bool.false_ne_true]; rfl

/-- A request of a launch head is a creation (B7.3). -/
theorem launch_request {q : Ctl Θ Empty} {cl : Call} {x : Option Nat} {r : Demand Θ} (hu : q.phase.User) (hc : q.cur = .run (.launch cl x)) (hr : request P q = some (.core r)) : ∃ t, P.launching q.env cl = some t ∧ r = t.1.departs t.2 := by
  rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨cl', x', t', h, he, hd⟩ | ⟨-, h, -⟩ <;>
    rw [hc] at h <;> cases h
  exact ⟨t', he, Req.core.inj hd⟩

/-- A request that has a discipline of its own does not wait, has no declared failure, and observes nothing (B1.2; B7.14). -/
theorem disciplined_ready {r : Demand Θ} (hf : ¬ r.Free) {c : Nat} {st : Shared} : Enabled r st ∧ ¬ Fails c r st ∧ Adm m r st .none ∧ r ≠ .finish := by
  cases r with
  | mutex o => cases o <;> first | exact absurd trivial hf | exact ⟨trivial, id, ⟨rfl, trivial⟩, nofun⟩
  | _ => first | exact absurd trivial hf | exact ⟨trivial, id, ⟨rfl, trivial⟩, nofun⟩

/-- What a step of the context `c` says of its request (B7.2): it was disciplined, after the operations of `c` in the history. -/
theorem Concerted.orders (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hi : Concerted N (D ρ) m P ρ Out rs σ) {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hρ : ∀ c, Enrolled ρ P c [(σ, a)]) {d : Demand Θ} {o : Obs} (hd : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty) = Rec.of a.ctx d o σ.st σ'.st) :
    (N.crew ρ).Orderly a.ctx (rs.filter (·.ownOp a.ctx)) d σ.st := by
  have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
  have hdd := (hS.accepted ρ).formed.disjoint
  obtain ⟨hjt, hjc, hjr⟩ := hS.judged ρ
  have hW : (D ρ).table.crew = N.crew ρ := by show (D ρ).crew = _; unfold Dom.crew Concert.crew; rw [hjt, hjc]
  have hρ' : ∀ c, Enrolled (D ρ).cast P c [(σ, a)] := by rw [hjc]; exact hρ
  have hown : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp a.ctx = true := by rw [hd]; exact Rec.of_own
  by_cases hc : a.ctx = 0
  · obtain ⟨rs₁, rs₂, os, rfl, -, he⟩ := hi.entry
    obtain ⟨_, he', -⟩ := he.own hE hdd hv h hc (hρ' 0) hi.boot
    have := he'.governs
    rw [own_snoc] at this
    rw [hc] at hown hd ⊢
    rw [hown] at this
    rw [List.filter_append]
    exact ((Crew.governed_last this).1 d o hd).after _
  · obtain ⟨q, hq⟩ := step_acts h
    obtain ⟨u, K, rs₁, r₀, rs₂, rfl, hb, hsv⟩ := hi.tasks a.ctx hc (by rw [hq]; nofun)
    rcases hsv.own hb.ctx hdd hv h rfl (hρ' _) with ⟨-, -, -, hno⟩ | ⟨hdur, -, -⟩
    · rw [hown] at hno; cases hno
    · have := hdur.governs
      rw [hW, own_snoc, hown, hb.ctx] at this
      rw [hb.own]
      exact (Crew.governed_last this).1 d o hd

/-- **Each pending request of an accepted program is disciplined** (B7.1; B7.2.1–3; B7.21; B7.33), beside its legality: in the state where it is pending, after the operations that its context has done, and for the uses of the contexts that the execution has created, with that which this very request would create. A request that waits has no discipline of
its own (`Demand.Free`): the state after its success has one (`concurrent_confined`). -/
theorem concurrent_orderly (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} {r : Demand Θ} (hq : σ.Q c = some q) (hreq : request P q = some (.core r)) :
    ∃ ρ : Roster, (∀ c', Enrolled ρ P c' h) ∧ (∀ cl x F t, q.phase.User → q.cur = .run (.launch cl x) → P.launching q.env cl = some (F, t) → ρ σ.st.S.C.length = some ⟨F.name, c, t, σ.st⟩) ∧ (N.crew ρ).Orderly c ((records h σ.st).filter (·.ownOp c)) r σ.st := by
  by_cases hf : r.Free
  · obtain ⟨ρ, hρ⟩ := enrolls hr
    refine ⟨ρ, hρ, fun cl x F t hu hc ht => ?_, Crew.orderly_free hf⟩
    obtain ⟨t', -, rfl⟩ := launch_request hu hc hreq; exact hf.elim
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := disciplined_ready (m := m) (c := c) (st := σ.st) hf
    have hst := step_native (E := Ext.empty Θ) (m := m) hq hreq ((concurrent_safe hS hr).2 q r hq hreq).1 h₁ h₂ h₃
    have hr' := hr.append (.cons hst (.nil _))
    obtain ⟨ρ, hρ⟩ := enrolls hr'
    have hl := fun c => (hρ c).left
    refine ⟨ρ, hl, fun cl x F t hu hc ht => ?_, ?_⟩
    · obtain ⟨t', -, rfl⟩ := launch_request hu hc hreq
      exact hρ c _ (List.mem_append_right _ (.head _)) rfl trivial q cl x F t hq hc ht
    · obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hl
      rcases hi with ⟨k, st, hp⟩ | hi
      · exfalso
        obtain ⟨rfl, -, -, -, -⟩ := hp
        obtain ⟨rfl, rfl⟩ := lone_own hq
        simp only [request, booting] at hreq
        split at hreq <;> cases hreq <;> exact hf trivial
      · refine hi.orders hS hE hst (fun c => (hρ c).right) (o := .none) ?_
        show (⟨_, _, _⟩ : Rec Θ Empty) = ⟨_, _, _⟩
        have : (P.born q σ.st.S).map Prod.fst = r.fresh σ.st.S := by
          rcases born_cases hreq σ.st.S with ⟨h, hn⟩ | ⟨_, _, t, -, -, -, h, h'⟩
          · rw [h]; cases r <;> first | rfl | exact absurd rfl (hn _ _ _)
          · rw [h']; cases h; rfl
        rw [this]; rfl

/-- **At most one context has a present capability on each `Confined` leaf** (B7.22; S2 C43, C51.2), in each configuration of each execution, `Observe` included. -/
theorem concurrent_confined (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : ConfinedOnce Θ.ks σ.st := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  rcases hi with ⟨k, st, hp⟩ | hi
  · intro l _ c c' hc hc'
    have zero : ∀ {c}, cap σ.st.S σ.st.L.reg c l ≠ none → c = 0 := fun {c} h => Classical.byContradiction fun hn => h (cap_nil (by
      have : σ.st.S.C.length = 1 := by rw [hp.control]; exact hp.alone
      unfold SC.stk; rw [List.getElem?_eq_none (by omega)]))
    rw [zero hc, zero hc']
  · exact hi.confined

/-! ## The calls, the ends and `D(P)` -/

/-- **The open invocations of each context** (B4.3; B7.1): in each configuration of each execution, after the start of the entry, each open invocation of each context, at any depth, satisfies the relation of its contract on its actual operations, and what separates them is the interference of the terms. `rs` are the transitions since the start of the code of the context. -/
theorem concurrent_calls (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) :
    ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (os : List (OpenCall Θ)), (∀ c, Enrolled ρ P c h) ∧ records h σ.st = rs₁ ++ rs ∧ Modular (D ρ).table P c rs σ q os := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
  rcases hi with ⟨k, st, hp⟩ | hi
  · obtain ⟨rfl, -, -, -, -⟩ := hp
    obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
  · by_cases hc : c = 0
    · subst hc
      obtain ⟨rs₁, rs₂, os, he, -, hf⟩ := hi.entry
      exact ⟨ρ, rs₁, rs₂, os, hρ, he, holding_modular hf.follower.follows hv (.inr ⟨_, rfl⟩) hf.follower.holding hf.follower.tracked hq hu⟩
    · obtain ⟨u, K, rs₁, r₀, rs₂, he, -, ⟨F, Dₑ, A', Out', O', os, -, -, hf, -⟩, -⟩ := hi.tasks c hc (by rw [hq]; nofun)
      exact ⟨ρ, rs₁ ++ [r₀], rs₂, os, hρ, by rw [he]; simp, holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu⟩

/-- **The completion that an observation reads** (B7.11–12; S2 C7, C8): in a configuration where the completion of the context `d` is recorded, thus after each successful `join d`, `d` has done one C7 in the history, and nothing after it; its operations satisfy its contract of task, and the relation of the end holds between the state before its creation and
the state that this C7 has left. What is still true of this state at the observation is in the common invariant of the terms. -/
theorem concurrent_ended (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {d : Nat} (hd : lifeOf σ.st.S d = some .done) :
    ∃ (ρ : Roster) (u : TaskUse) (K : Task Θ Empty) (rs₂ : List (Rec Θ Empty)) (r₁ : Rec Θ Empty) (rs₃ : List (Rec Θ Empty)), (∀ c, Enrolled ρ P c h) ∧ N.inv ρ σ.st ∧ Finished N ρ d u K (records h σ.st) rs₂ r₁ rs₃ := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  rcases hi with ⟨k, st, hp⟩ | hi
  · exfalso
    have hci := init_contentInv (hS.accepted ρ).formed
    have hk : KInvCA σ.st.S := run_kInvCA (Ext.empty_lawful m) (hS.accepted ρ).formed.disjoint hr hci.1.kernel
    have h1 : σ.st.S.C.length = 1 := by rw [hp.control]; exact hp.alone
    have := lifeOf_ne_none.1 (by rw [hd]; nofun : lifeOf σ.st.S d ≠ none)
    obtain rfl : d = 0 := by omega
    exact not_live_of_done hd (live_zero hk)
  · obtain ⟨u, K, rs₂, r₁, rs₃, hf⟩ := hi.ended d hd
    exact ⟨ρ, u, K, rs₂, r₁, rs₃, hρ, hi.inv, hf⟩

/-- **On `D(P)`** (B1.8, B7.1): the pre-executions of the typed machine of an accepted program with several contexts, with their prefixes, their cuts and their infinite elements, those that no graph of events admits included. No cut has a rejected request; each request at a cut is legal, and no O14 of it fails; each end that a request announces is
admissible (B2.3.2, B3.7.3). -/
theorem concurrent_typed (hS : SafeConcurrent N D (Ext.empty Θ) .typed P) {t : Trace Θ Empty} (hT : TypedPre P (Ext.empty Θ) t) :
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
    exact (concurrent_safe hS (hT.cut hcut).2).1 hrej
  · obtain ⟨h₁, h₂⟩ := (concurrent_safe hS (hT.cut hcut).2).2 q r hq hr
    refine ⟨h₁, h₂, ?_⟩
    have := h₁.2.2
    cases r <;> first | exact this | trivial

end Ern.ControlFlow
