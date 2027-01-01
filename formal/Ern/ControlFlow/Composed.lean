import Ern.ControlFlow.Concerted
import Ern.ControlFlow.Foreign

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

/-- A request of a launch head is a creation (B7.3). -/
theorem launch_request {q : Ctl Θ Empty} {cl : Call} {x : Option Nat} {r : Demand Θ} (hu : q.phase.User) (hc : q.cur = .run (.launch cl x)) (hr : request P q = some (.core r)) : ∃ t, P.launching q.env cl = some t ∧ r = t.1.departs t.2 := by
  rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨cl', x', t', h, he, hd⟩ | ⟨-, h, -⟩ <;>
    rw [hc] at h <;> cases h
  exact ⟨t', he, Req.core.inj hd⟩

/-- A request that has a discipline of its own does not wait, has no declared failure, and has an admissible observation (B1.2; B7.14; B8.3). -/
theorem disciplined_ready {r : Demand Θ} (hf : ¬ r.Free) {c : Nat} {st : Shared} : Enabled r st ∧ ¬ Fails c r st ∧ (∃ o, Adm m r st o) ∧ r ≠ .finish := by
  cases r with
  | mutex o => cases o <;> first | exact absurd trivial hf | exact ⟨trivial, id, ⟨.none, rfl, trivial⟩, nofun⟩
  | transfer | launch => obtain ⟨o, ho⟩ := relays_inhabited _; exact ⟨trivial, id, ⟨o, ho, trivial⟩, nofun⟩
  | _ => first | exact absurd trivial hf | exact ⟨trivial, id, ⟨.none, rfl, trivial⟩, nofun⟩

/-- **Each pending request of an accepted program is disciplined** (B7.1; B7.2.1–3; B7.21; B7.33), beside its legality: in the state where it is pending, after the operations that its context has done, and for the uses of the contexts that the execution has created, with that which this very request would create. A request that waits has no discipline of
its own (`Demand.Free`): the state after its success has one (`concurrent_confined`). -/
theorem concurrent_orderly (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} {r : Demand Θ} (hq : σ.Q c = some q) (hreq : request P q = some (.core r)) :
    ∃ ρ : Roster, (∀ c', Enrolled ρ P c' h) ∧ (∀ cl x F t, q.phase.User → q.cur = .run (.launch cl x) → P.launching q.env cl = some (F, t) → ρ σ.st.S.C.length = some ⟨F.name, c, t, σ.st⟩) ∧ (N.crew ρ).Orderly c ((records h σ.st).filter (·.ownOp c)) r σ.st := by
  by_cases hf : r.Free
  · obtain ⟨ρ, hρ⟩ := enrolls hr
    refine ⟨ρ, hρ, fun cl x F t hu hc ht => ?_, Crew.orderly_free hf⟩
    obtain ⟨t', -, rfl⟩ := launch_request hu hc hreq; exact hf.elim
  · obtain ⟨h₁, h₂, ⟨o, h₃⟩, h₄⟩ := disciplined_ready (m := m) (c := c) (st := σ.st) hf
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
      · refine hi.orders hS hE hst (fun c => (hρ c).right) (o := o) ?_
        show (⟨_, _, _⟩ : Rec Θ Empty) = ⟨_, _, _⟩
        have : (P.born q σ.st.S).map Prod.fst = r.fresh σ.st.S := by
          rcases born_cases hreq σ.st.S with ⟨h, hn⟩ | ⟨_, _, t, -, -, -, h, h'⟩
          · rw [h]; cases r <;> first | rfl | exact absurd rfl (hn _ _ _)
          · rw [h']; cases h; rfl
        rw [this]; rfl

/-- **Each launch of an accepted program finds its public contract ready** (B7.1; B7.3), where it is pending: the function that the machine starts has a contract, whose signature the operands follow and whose precondition holds on the state before the creation. -/
theorem concurrent_launch (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) {cl : Call} {x : Option Nat} (hc : q.cur = .run (.launch cl x)) :
    ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering), N.tasks F.name = some K ∧ P.resolve F.name = some F ∧ P.launching q.env cl = some (F, t) ∧ t.Boards K.pact.sig ∧ K.pact.pre (K.param c t σ.st) c t σ.st := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
  have ht : (D ρ).table.tasks = N.tasks := (hS.judged ρ).1
  rcases hi with ⟨k, st, hp⟩ | hi
  · -- the preparation launches nothing
    exfalso
    obtain ⟨rfl, -, -, -, -⟩ := hp
    obtain ⟨rfl, rfl⟩ := lone_own hq
    cases hc
  · by_cases h0 : c = 0
    · subst h0
      obtain ⟨rs₁, rs₂, os, -, -, he⟩ := hi.entry
      obtain ⟨K, F, t, h₁, -, h₂, -, h₃, h₄, h₅, -⟩ := he.follower.launch hv hq hu hc
      exact ⟨K, F, t, by rw [← ht]; exact h₁, h₂, h₃, h₄, h₅⟩
    · obtain ⟨u, K, rs₁, r₀, rs₂, -, -, hsv⟩ := hi.tasks c h0 (by rw [hq]; nofun)
      obtain ⟨⟨F, Dₑ, A', Out', O', os, -, -, hf, -⟩, -⟩ := hsv
      obtain ⟨K, F, t, h₁, -, h₂, -, h₃, h₄, h₅, -⟩ := hf.launch hv hq hu hc
      exact ⟨K, F, t, by rw [← ht]; exact h₁, h₂, h₃, h₄, h₅⟩

/-- One more step at the end of an execution. -/
theorem run_then {s s' : RunState (Ctl Θ Empty)} {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) s h s') : ∀ {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s'' : RunState (Ctl Θ Empty)}, s' = .running σ → Step P (Ext.empty Θ) m σ a s'' → Run (Step P (Ext.empty Θ) m) s (h ++ [(σ, a)]) s'' := by
  induction hr with
  | nil => intro σ a s'' e hs; subst e; exact .cons hs (.nil _)
  | cons h₁ _ ih => intro σ a s'' e hs; exact .cons h₁ (ih e hs)

/-- **Each step of a context is tolerated by every other one that lives** (B7.1), in each execution of an accepted program: nothing changes, or both states satisfy the common invariant, and the contract of the other context accepts the step. Each context has its use then, for one family `ρ` of the created contexts. -/
theorem concurrent_tolerated (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hs : Step P (Ext.empty Θ) m σ a (.running σ')) :
    ∃ ρ : Roster, (∀ c, Enrolled ρ P c (h ++ [(σ, a)])) ∧ N.Staffed ρ σ.st ∧ ∀ c, c ≠ a.ctx → σ.st.S.Live c → N.rely m ρ c σ.st σ'.st := by
  obtain ⟨ρ, hρ⟩ := enrolls (run_then hr rfl hs)
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr fun c => (hρ c).left
  rcases hi with ⟨k, st, hp⟩ | hi
  · have one : ∀ {c}, σ.st.S.Live c → c = 0 := fun {c} hl => by
      have : σ.st.S.C.length = 1 := by rw [hp.control]; exact hp.alone
      have := lifeOf_ne_none.1 (show lifeOf σ.st.S c ≠ none by rw [live_iff_life.1 hl]; nofun)
      omega
    obtain ⟨q, hq⟩ := step_acts hs
    have h₀ : a.ctx = 0 := by rw [hp.control] at hq; exact (lone_own hq).1
    refine ⟨ρ, hρ, fun d hd hl => ?_, fun c hc hl => absurd ((one hl).trans h₀.symm) hc⟩
    have : σ.st.S.C.length = 1 := by rw [hp.control]; exact hp.alone
    have := lifeOf_ne_none.1 hl
    omega
  · exact ⟨ρ, hρ, hi.staffed, (concerted_tolerated hS hE hi hs fun c => (hρ c).right).1⟩

/-- **The common invariant holds in each configuration of each execution** (B7.1), once the code of the entry has started. -/
theorem concurrent_common (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) : ∃ ρ : Roster, N.inv ρ σ.st := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  rcases hi with ⟨k, st, hp⟩ | hi
  · rw [hp.control] at hq
    obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
  · exact ⟨ρ, hi.inv⟩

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

/-! ## The steps of the others (B7.2.2) -/

/-- Each public label of a request is one of its context (B1.1.8). -/
theorem labels_requester {st : Shared} {c : Nat} {d : Demand Θ} {o : Obs} : ∀ x ∈ labels st c d o, x.requester = c := by
  intro x hx
  have one : ∀ {y : Label}, y.requester = c → x ∈ [y] → x.requester = c := fun h hx => by rw [List.mem_singleton.1 hx]; exact h
  have many : ∀ {l : List Nat} {f : Nat → Label}, (∀ i, (f i).requester = c) → x ∈ l.map f → x.requester = c := fun h hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact h i
  cases d with
  | value | pure => cases hx
  | observe a p ord => cases o <;> first | exact many (fun _ => rfl) hx | cases hx
  | rmw a p ord f args => cases o <;> first | exact one rfl hx | cases hx
  | cas a p sc fl q e n => cases o <;> first | exact many (fun _ => rfl) hx | cases hx
  | launch ps s vs =>
    refine one ?_ hx
    cases boards st.S vs <;> rfl
  | mutex op => cases op <;> exact many (fun _ => rfl) hx
  | _ => exact one rfl hx

theorem step_requests {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) : ∀ x ∈ a.labels, x.requester = a.ctx := by
  cases h with
  | tau | complete => exact nofun
  | failed => exact (by assumption : Empty).elim
  | @op c q r o out hq hr ho hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      obtain ⟨w, -, -, hlb, -⟩ := hout
      show ∀ x ∈ out.lbls, x.requester = c
      rw [hlb]
      exact labels_requester

/-- **What a step of another context leaves to a context of an accepted program** (B7.2.2), in any reachable configuration: its frames; each active authority that they hold, but by an O13 through a descendant; its capability on each leaf; and each ordinary leaf on which it has one, with its initialization, its content and the anchors of the places that have it. The premises of
the inherited results are those of the execution: nothing is supposed of the step. -/
theorem concurrent_foreign (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hs : Step P (Ext.empty Θ) m σ a (.running σ')) {c : Nat} (hc : c ≠ a.ctx) (hl : σ.st.S.Live c) :
    σ'.st.S.stk c = σ.st.S.stk c ∧
      (∀ x f y, σ.st.S.A[x]? = some y → y.active = true → y.holder = .frame f → f ∈ σ.st.S.stk c →
        (∃ z, σ'.st.S.A[x]? = some z ∧ z.active = true ∧ z.mode = y.mode ∧ z.footprint = y.footprint ∧ z.holder = y.holder ∧ z.origin = (σ.st.S.flat.ancs x).find? fun x => decide (σ'.st.S.flat.Active x)) ∨
          ¬ σ'.st.S.flat.Active x ∧ ∃ p g, (∃ l ∈ y.footprint, FreedPlace σ.st.S.P p l) ∧ Grounds (σ.st.S.view a.ctx) .modify p g ∧ x ∈ σ.st.S.flat.ancs g) ∧
      ∀ l, capRank (cap σ.st.S σ.st.L.reg c l) ≤ capRank (cap σ'.st.S σ'.st.L.reg c l) ∧
        (cap σ.st.S σ.st.L.reg c l ≠ none → σ'.st.S.flat.Usable l ∧ (Ordinary Θ l → σ'.st.S.I l = σ.st.S.I l ∧ σ'.st.V l = σ.st.V l) ∧ ∃ d : Demand Θ, ∀ q < σ.st.S.P.length, l ∈ region σ.st.S q → Reanchored d σ.st.S σ'.st.S q) := by
  have hEx := Ext.empty_lawful (Θ := Θ) m
  have hP := (hS.accepted fun _ => none).formed
  have hk : KInvCA σ.st.S := run_kInvCA hEx hP.disjoint hr (init_contentInv hP).1.kernel
  have hk' : KInvCA σ'.st.S := run_kInvCA hEx hP.disjoint (hr.append (.cons hs (.nil _))) (init_contentInv hP).1.kernel
  have htr := run_public hEx hr rfl _ (.inl rfl)
  have hrank : ∀ l, capRank (cap σ.st.S σ.st.L.reg c l) ≤ capRank (cap σ'.st.S σ'.st.L.reg c l) := fun l =>
    foreign_rank_trace hP.disjoint hP.statics (step_trace hEx hs) htr fun x hx => by rw [step_requests hs x hx]; exact Ne.symm hc
  have hcap : ∀ l, cap σ.st.S σ.st.L.reg c l ≠ none → cap σ'.st.S σ'.st.L.reg c l ≠ none := fun l h e => h (by
    have := hrank l
    rw [e] at this
    cases h' : cap σ.st.S σ.st.L.reg c l with
    | none => rfl
    | some m => rw [h'] at this; cases m <;> exact absurd this (by decide))
  rcases step_operation hs with ⟨hst, -⟩ | ⟨q, dm, o, w, -, -, -, hsu, -, -⟩
  · rw [hst]
    refine ⟨rfl, fun x f y hy ya yh hf => .inl ⟨y, hy, ya, rfl, rfl, rfl, ?_⟩, fun l => ⟨Nat.le_refl _, fun hcl => ⟨cap_usable hk hcl, fun _ => ⟨rfl, rfl⟩, .join 0, fun q _ _ => rfl⟩⟩⟩
    cases ho : y.origin with
    | none => rw [show σ.st.S.flat.ancs x = [] from chain_none (by simp [S3.org, show σ.st.S.flat.A[x]? = some y from hy, ho])]; rfl
    | some o =>
      have h₁ : σ.st.S.flat.org x = some o := by simp [S3.org, show σ.st.S.flat.A[x]? = some y from hy, ho]
      have h₂ : σ.st.S.flat.ancs x = o :: σ.st.S.flat.ancs o := chain_cons h₁ (hk.1.1.2.origins x y o hy ho)
      rw [h₂, List.find?_cons_of_pos (by simpa using I2.ancs_active hk.1.2.1.1.2.1 ⟨y, hy, ya⟩ o (by rw [h₂]; exact .head _))]
  · refine ⟨foreign_stack hk hsu hc (hk.1.1.1.nonempty c hl), fun x f y hy ya yh hf => (foreign_auth hk hk' hsu hc hy ya yh hf).imp_right fun ⟨h₁, p, _, g, _, h₂⟩ => ⟨h₁, p, g, h₂⟩, fun l => ⟨hrank l, fun hcl => ⟨cap_usable hk' (hcap l hcl), fun ho => ?_, dm, fun q hq hlq => foreign_anchors hk hsu hc hq hlq hcl⟩⟩⟩
    exact (foreign_leaf hk hk' hsu (concurrent_confined hS hr) hc hcl (hcap l hcl) ho).2

end Ern.ControlFlow
