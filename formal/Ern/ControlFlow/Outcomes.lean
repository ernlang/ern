import Ern.ControlFlow.Bounds
import Ern.ControlFlow.Safe
import Ern.ControlFlow.Engagement
import Ern.ControlFlow.Departure

/-!
# The outcomes of an accepted program (B4.3, B5.5.1–4, B5.6.4, B5.7.1, B5.9.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.5.1–4, B5.6.4, B5.7.1, B5.9.1 and B6.8.3. For a program that the third judgment accepts, on every prefix from its initial configuration:

* `accepted_relinquished`: at each resumption after a call of an `end self` function, on each outcome, the three requirements on the consumed receiver hold on the actual operations of this activation (`Residue.Relinquished`), and its bound covers what the
  call leaves;
* `accepted_ends`: each end that a request announces, at any depth, is admissible on the parts that it ends. It is what a `move` owes, and it establishes none of the requirements above;
* `accepted_stops`: a global stop is an executed `trap`, that the entry and each open contract permit, or the exhaustion of the stack before a legal O6. Neither a rejection, nor a failed automatic O14, nor a wait is one;
* `accepted_status`: an ordinary end of the entry is the delivery of its status, then its O7, then the record of completion, and the status in the base is autonomous from this O7 on;
* `accepted_withdrawal`: the withdrawal that a protocol owes is legal, once by the judgment of the actual request, and once by the protocol itself, without the contracts.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {D : Dom Θ Empty}

/-! ## The receiver of a terminator (B5.6.4; B6.8.3) -/

/-- **T1 at each resumption** (B5.6.4; B6.8.3; B4.7.2), in a judged program: when the O7 of a call of an `end self` function succeeds, the state gives an outcome; the bound that its contract declares for this outcome covers what the operations of the call leave; no step of another context has touched the duties of the receiver; and the receiver is
relinquished, between the state `st` before the O6 of this invocation and the actual state, on the actual operations of its activation, those of its nested calls included. -/
theorem modular_relinquished (hdd : DDSound Θ.ks.toK) {c : Nat} {Out₀ : Outs D} {A : D.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D.at []) c h (.running σ)) (hρ : Enrolled D.cast P c h) {o : Obs} {ls : List Label} {n : Option Nat}
    (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D.pacts I.fn = some K) (hself : K.sig.endSelf = true) :
    ∃ (lam : K.Param) (t : Entering) (st : Shared) (past : Past Θ Empty) (r : Nat) (i : Reply), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o₀ : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs' ∧
        past = (Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs').filter (·.ownOp c)) ∧
      t.receiver = some r ∧ K.sig.Gives t σ'.st i ∧ CoversOwn Θ (K.bound i lam c t st) st (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧
      Relinquished (K.bound i lam c t st) K.sig t r st i (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧ Stationary Θ st r (past ++ [Rec.of c .exit o σ.st σ'.st]) := by
  obtain ⟨e, h', os, q₁, q', I₁, k₁, hq₁, -, hm, hk₁, hf, hp, -, ⟨i, hgives, hpost⟩, -⟩ := modular_resumes hdd h₀ hr hR hρ hs
  cases Option.some.inj (hq.symm.trans hq₁)
  rw [hk] at hk₁; cases hk₁
  have hn := hm.contracts
  rw [hk] at hn
  obtain ⟨-, -, hced⟩ := hn.1
  obtain ⟨rs, r₀, rs', hrs, ⟨F, o₀, hr₀⟩, hctx, hadm, hpast⟩ := hm.actual _ (.head _)
  obtain ⟨pact, lam, ctx, args, st⟩ := e
  simp only at hp hctx hced hf hr₀ hpast
  subst hctx
  cases hK.symm.trans hp
  have h₁ := hpost.2.covers
  obtain ⟨r, hr', h₂⟩ := hpost.2.ends hself
  exact ⟨lam, args, st, h', r, i, hf.symm, hced.symm, hadm, ⟨F, o₀, r₀.post, rs, rs', by rw [hrs]; exact congrArg (rs ++ · :: rs') hr₀, by rw [hpast]; exact congrArg (fun x => (x :: rs').filter (·.ownOp ctx)) hr₀⟩,
    hr', hgives, h₁, h₂⟩

/-- The records of the end of a history are the last ones. -/
theorem records_tail (h₁ : List (Config (Ctl Θ Empty) × Act Θ Empty)) (e : Shared) : ∀ h₀ : List (Config (Ctl Θ Empty) × Act Θ Empty), ∃ rs, records (h₀ ++ h₁) e = rs ++ records h₁ e
  | [] => ⟨[], rfl⟩
  | (σ, a) :: h₀ => by
    obtain ⟨rs, h⟩ := records_tail h₁ e h₀
    exact ⟨_ :: rs, by show _ :: records (h₀ ++ h₁) e = _; rw [h]; rfl⟩

/-- **T1 in an accepted program** (B5.6.4; B6.8.3): `modular_relinquished`, from its initial configuration, on the actual history of this invocation, whose record of the O6 is in the history of the program. A prefix without this O7 says nothing: it is no discharge. -/
theorem accepted_relinquished (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty}
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty} (hK : D.pacts I.fn = some K) (hself : K.sig.endSelf = true) :
    ∃ (lam : K.Param) (t : Entering) (st : Shared) (past : Past Θ Empty) (r : Nat) (i : Reply), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig 0 t st ∧
      (∃ (F : Func Θ Empty) (o₀ : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of 0 (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs' ∧
        past = (Rec.of 0 (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs').filter (·.ownOp 0)) ∧
      t.receiver = some r ∧ K.sig.Gives t σ'.st i ∧ Covers Θ (K.bound i lam 0 t st) st σ'.st ∧ Relinquished (K.bound i lam 0 t st) K.sig t r st i (past ++ [Rec.of 0 .exit o σ.st σ'.st]) σ'.st := by
  obtain ⟨B, A, C, Out, O, hB, hj, -, -, hO⟩ := hS.checked
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, -, -⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq
    cases hk
  · have ha := (alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd).1
    obtain ⟨lam, t, st, past, r, i, g₁, g₂, ga, ⟨F, o₀, st₁, rs, rs', g₃, g₄⟩, g₅, g₆, g₇, g₈, -⟩ := modular_relinquished hS.formed.disjoint hL hr₁ (respects_alone fun x hx => ha x (List.mem_append_right _ hx)) hone.right.enrolled hs hq hk hK hself
    obtain ⟨rs₀, h₀⟩ := records_tail h₁ σ.st h₀
    refine ⟨lam, t, st, past, r, i, g₁, g₂, ga, ⟨F, o₀, st₁, rs₀ ++ rs, rs', by rw [h₀, g₃, List.append_assoc], g₄⟩, g₅, g₆, ?_, g₈⟩
    subst g₄
    exact covers_ends hS.formed.disjoint hL.kernel hL.ids hr₁ (fun x hx => ha x (List.mem_append_right _ hx)) hone.right hs g₃ g₇

/-- **The coverage in an accepted program** (B4.7.2; B6.9.4): `modular_covered`, from its initial configuration, for every contract, on the state before the actual O6 of this invocation. -/
theorem accepted_covered (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty}
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty} (hK : D.pacts I.fn = some K) :
    ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig 0 t st ∧
      (∃ (F : Func Θ Empty) (o₀ : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of 0 (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs') ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ Covers Θ (K.bound i lam 0 t st) st σ'.st := by
  obtain ⟨B, A, C, Out, O, hB, hj, -, -, hO⟩ := hS.checked
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, -, -⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq
    cases hk
  · have ha := (alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd).1
    obtain ⟨lam, t, st, g₁, g₂, ga, ⟨F, o₀, st₁, rs, rs', g₃⟩, g₅⟩ := modular_covered_alone hS.formed.disjoint hL hr₁ (fun x hx => ha x (List.mem_append_right _ hx)) hone.right hs hq hk hK
    obtain ⟨rs₀, h₀⟩ := records_tail h₁ σ.st h₀
    exact ⟨lam, t, st, g₁, g₂, ga, ⟨F, o₀, st₁, rs₀ ++ rs, rs', by rw [h₀, g₃, List.append_assoc]⟩, g₅⟩

/-- **Every end of an accepted program is admissible on what it ends** (B2.3.2; B5.6.4, second paragraph): the O12, the O13, the O7 of a call and of the entry, and the O3, at any depth, on the affected parts and on the storages that they own. It is the property of the general
`move` parameters: it says neither where a duty goes, nor that a declared bound returns it. -/
theorem accepted_ends (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {c : Nat}
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) {d : Demand Θ} (hd : request P q = some (.core d)) :
    match d with
      | .endV p => EndsOK c d σ.st (.endV p)
      | .free p _ => EndsOK c d σ.st (.free p)
      | .bootExit | .exit | .finish => EndsOK c d σ.st .exit
      | .release x => Θ.EndAdmissible ⟨c, σ.st⟩ (carrier σ.st x) (.release x)
      | _ => True := by
  have hl := ((accepted_run hS hr hone).2 q d hq hd).1.2.2
  cases d <;> first | trivial | exact hl

/-! ## The stops (B4.3; B5.7.1; B1-D01) -/

/-- **The global stops of an accepted program** (B4.3; B5.7.1; B1-D01). A stop is an executed `trap`, or the exhaustion of the stack at a call, and the configuration is kept. The `trap` is permitted by the entry and by the contract of each open invocation, on its actual
history; the exhaustion comes before an O6 that is legal, and every contract permits it. An automatic O14 is no cause of it: none fails, and none is rejected. -/
theorem accepted_stops (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h)
    {a : Act Θ Empty} (hs : Step P (Ext.empty Θ) m σ a (.stopped σ')) :
    σ' = σ ∧ ∃ h₀ h₁ q os, h = h₀ ++ h₁ ∧ σ.Q 0 = some q ∧ Modular D.table P 0 (records h₁ σ.st) σ q os ∧
      ((a = .trap 0 ∧ q.cur = .run .trap ∧ (∀ x ∈ os, x.1.Halts x.2 .trap) ∧ ∃ L, D.stops L .trap) ∨
        a = .exhausted 0 ∧ (∀ x ∈ os, x.1.Halts x.2 .exhausted) ∧ ∃ cl F t, q.cur = .run (.call cl) ∧ P.entering q.env cl = some (F, t) ∧ Legal 0 (.enter (t.ceded F.sig) F.frame : Demand Θ) σ.st) := by
  obtain ⟨⟨c, hc⟩, he, -⟩ := trap_ends hs
  have h0 : c = 0 := Classical.byContradiction fun hne => by
    have hal := run_alone hr hone σ (.inl rfl) c hne
    rcases hc with rfl | rfl
    · cases hs with
      | trap h => rw [hal] at h; cases h
    · cases hs with
      | exhausted h => rw [hal] at h; cases h
  subst h0
  refine ⟨he, ?_⟩
  rcases hc with rfl | rfl
  · obtain ⟨h₀, h₁, q, os, g₁, g₂, g₃, g₄, g₅⟩ := accepted_stop hS hr hone hs
    have hcur : q.cur = .run .trap := by
      cases hs with
      | trap h _ hcur => cases Option.some.inj (h.symm.trans g₂); exact hcur
    exact ⟨h₀, h₁, q, os, g₁, g₂, g₃, .inl ⟨rfl, hcur, g₄, g₅⟩⟩
  · obtain ⟨-, h₀, h₁, q, os, cl, F, t, g₁, g₂, g₃, g₄, g₅, g₆, g₇, -⟩ := accepted_exhausted hS hr hone hs
    exact ⟨h₀, h₁, q, os, g₁, g₂, g₆, .inr ⟨rfl, g₇, cl, F, t, g₃, g₄, g₅⟩⟩

/-! ## The withdrawals (B5.5.1–4) -/

/-- **The O3 that an interrupted protocol owes, in an accepted program** (B5.5.3–4; B4.4.3), for a site or for a literal. The judgment has checked the actual request: it is legal. The protocol gives the same legality from the formation of the program and from the acquisition
of the reservation, without any contract of the table, and the frame that has taken it is the current one: a contract that would suppose the withdrawal is not needed. -/
theorem accepted_withdrawal (hS : SafeAccepted D (Ext.empty Θ) m P) (hE : ReservationsEnd Θ) {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat} {y : Way} {e : Nat × Nat} {rest au : List (Nat × Nat)} {v : Env}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) (hlk : ∀ x ∈ h, ¬ x.2.Locks) (hi : LeavingInv G c i K f B y (e :: rest) au v σ) :
    (∀ q, σ.Q c = some q → ∀ d, request P q = some (.core d) → d = .release e.2 ∧ Legal c d σ.st) ∧ Legal c (.release e.2 : Demand Θ) σ.st ∧ (σ.st.S.view c).top = f := by
  obtain ⟨q, hq, ht, hl, hreq⟩ := withdrawal_legal hE hr hlk hi
  refine ⟨fun q' hq' d hd => ?_, hl, ht⟩
  cases Option.some.inj (hq.symm.trans hq')
  rcases hreq with ⟨-, hn⟩ | hn
  · rw [hn] at hd; cases hd
  · rw [hn] at hd; cases hd
    exact ⟨rfl, ((accepted_run hS hr hone).2 q _ hq hn).1⟩

/-! ## The end of the entry (B1.6; B5.9.1) -/

/-- A represented request other than a launch creates no context (S2 C4, C5; B1.6; B7.5). -/
theorem succ_contexts {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') (hn : ∀ ps s vs, d ≠ .launch ps s vs) : st'.S.C.length = st.S.C.length := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  rw [hS]
  cases d
  case launch => exact absurd rfl (hn _ _ _)
  case mutex op =>
    cases op with
    | acquire m s => show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).C.length = _; split <;> rfl
    | _ => rfl
  all_goals first
    | rfl
    | (cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
    | (show (List.modify _ _ _).length = _; rw [List.length_modify])
    | (show (reparent _ _ _).length = _; unfold reparent; rw [List.length_map, List.length_modify])

/-- An execution without launch registers no context (B1.6; B7.5). -/
theorem run_contexts {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s s' : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') (hone : Unlaunched h) : (stateAt s').C.length = (stateAt s).C.length := by
  induction hr with
  | nil => rfl
  | @cons σ a s₁ s₂ h hst hr ih =>
    rw [ih fun x hx => hone x (.tail _ hx)]
    cases s₁ with
    | stopped σ₁ => cases hst <;> rfl
    | running σ₁ =>
      obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
        cases hst with
        | tau h | op h | failed h | complete h => exact ⟨_, h⟩
      rcases (step_effect hst hq).2 with e | ⟨d, o, hreq, hs⟩
      · show σ₁.st.S.C.length = _; rw [e]; rfl
      · refine succ_contexts hs fun ps s vs e => hone _ (.head _) ?_
        subst e
        cases hst with
        | tau hq₀ ht => cases Option.some.inj (hq₀.symm.trans hq); rw [request_of_tau ht] at hreq; cases hreq
        | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); unfold request at hreq; rw [hp] at hreq; cases hreq
        | failed => exact (by assumption : Empty).elim
        | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); cases hr₀.symm.trans hreq; trivial

/-- The transitions of the epilogue of an entry with the status `t` (B1.6; B4.6.1, steps 3 to 5; B5.9.1), read on the phase that they reach. -/
private theorem boot_last {t : Status} (hst : P.status = some t) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hal : ∀ d, d ≠ 0 → σ.Q d = none) {q' : Ctl Θ Empty}
    (hq' : σ'.Q 0 = some q') : ∃ q, σ.Q 0 = some q ∧
      (q'.phase = .delivered → q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ ∃ o ls n, a = .op 0 (.core (t.demand : Demand Θ)) o ls n ∧ Succ 0 (t.demand : Demand Θ) σ.st o (result σ.st.S (t.demand : Demand Θ) o) σ'.st) ∧
      (q'.phase = .returned → q.phase = .delivered ∧ ∃ o ls n, a = .op 0 (.core .bootExit) o ls n ∧ Succ 0 (.bootExit : Demand Θ) σ.st o (result σ.st.S (.bootExit : Demand Θ) o) σ'.st) ∧
      (q'.phase = .completed → q.phase = .returned ∧ a = .complete ∧ σ'.st = σ.st) := by
  have hep : (P.epilogue : Demand Θ) = t.demand := by unfold Program.epilogue; rw [hst]; rfl
  have hac : a.ctx = 0 := Classical.byContradiction fun hne => by
    have := hal _ hne
    cases h with
    | tau h | op h | failed h => exact absurd (this.symm.trans h) nofun
    | complete => exact hne rfl
  cases h with
  | @tau c q q₁ hq ht =>
    cases hac
    refine ⟨q, hq, ?_⟩
    have hq₁ : q₁ = q' := Option.some.inj ((setAt_same σ.Q 0 _).symm.trans hq')
    subst hq₁
    have hph := tauStep_phase ht
    have hu : q.phase.User := by
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      cases ph <;> first | trivial | cases ht
    rw [hph]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at hu <;> exact hu.elim
  | failed => exact (by assumption : Empty).elim
  | @complete q hq hp =>
    refine ⟨q, hq, ?_⟩
    have hq₁ : ({ q with phase := .completed } : Ctl Θ Empty) = q' := Option.some.inj ((setAt_same σ.Q 0 _).symm.trans hq')
    subst hq₁
    exact ⟨nofun, nofun, fun _ => ⟨hp, rfl, rfl⟩⟩
  | @op c q r o out hq hreq _ hout =>
    cases hac
    refine ⟨q, hq, ?_⟩
    cases r with
    | ext x => exact x.elim
    | core d =>
      have hself := next_core (E := Ext.empty Θ) hreq hout (st := out.st)
      obtain ⟨res, hs, hw, -, hf, hrt⟩ := hout
      have hres := hs.2.2.2.2.2
      subst hres
      have hq₁ : resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2 = q' := by
        have h := hself.symm.trans hq'
        split at h
        · cases h
        · exact Option.some.inj h
      subst hq₁
      show ((_ : Phase) = _ → _) ∧ _
      rcases request_position hreq with ⟨n, hn, -⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨hu, hn, -⟩
      · have : (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2).phase = .entry ∨ ∃ n, (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2).phase = .prep n := by
          unfold resumeDone; rw [hn]; dsimp only; split
          · exact .inr ⟨_, rfl⟩
          · exact .inl rfl
        rcases this with e | ⟨_, e⟩ <;> rw [e] <;> exact ⟨nofun, nofun, nofun⟩
      · cases h₄
        have : (resumeDone P q (result σ.st.S (P.epilogue : Demand Θ) o).1 (result σ.st.S (P.epilogue : Demand Θ) o).2).phase = .delivered := by unfold resumeDone; rw [h₁, h₂, h₃]; simp [hst]
        rw [this]
        refine ⟨fun _ => ⟨h₁, h₂, h₃, o, _, _, by rw [hep], ?_⟩, nofun, nofun⟩
        rw [hep] at hs; exact hs
      · cases h₄
        have : (resumeDone P q (result σ.st.S (.bootExit : Demand Θ) o).1 (result σ.st.S (.bootExit : Demand Θ) o).2).phase = .returned := by unfold resumeDone; rw [h₁]
        rw [this]
        exact ⟨nofun, fun _ => ⟨h₁, o, _, _, rfl, hs⟩, nofun⟩
      · have := (resume_phase (P := P) hu hn (.done (result σ.st.S d o).1 (result σ.st.S d o).2)).1
        have this : (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2).phase = q.phase := this
        rw [this]
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at hu <;> exact hu.elim

/-- An execution with one more transition. -/
private theorem run_last {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h (.running σ)) (hne : h ≠ []) :
    ∃ h' σ' a, h = h' ++ [(σ', a)] ∧ Run (Step P (Ext.empty Θ) m) s h' (.running σ') ∧ Step P (Ext.empty Θ) m σ' a (.running σ) := by
  rcases List.eq_nil_or_concat h with rfl | ⟨h', ⟨σ', a⟩, rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append] at hr
    obtain ⟨s', h₁, h₂⟩ := hr.split
    cases h₂ with
    | cons hst hr' => cases hr'; exact ⟨h', σ', a, List.concat_eq_append .., h₁, hst⟩

/-- **The ordinary end of an entry with a status** (B1.6; B4.6.1, steps 3 to 5; B5.9.1), on every execution of the program: the last transitions are the final O4 of the status, then the O7 of the entry, then the record of completion, and nothing comes between them. -/
theorem status_order {t : Status} (hst : P.status = some t) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {q : Ctl Θ Empty}
    (hq : σ.Q 0 = some q) :
    (q.phase = .delivered → ∃ h₁ σ₁ o₁ ls₁ n₁, h = h₁ ++ [(σ₁, .op 0 (.core (t.demand : Demand Θ)) o₁ ls₁ n₁)]) ∧
      (q.phase = .returned → ∃ h₁ σ₁ o₁ ls₁ n₁ σ₂ o₂ ls₂ n₂, h = h₁ ++ [(σ₁, .op 0 (.core (t.demand : Demand Θ)) o₁ ls₁ n₁), (σ₂, .op 0 (.core .bootExit) o₂ ls₂ n₂)]) ∧
      (q.phase = .completed → ∃ h₁ σ₁ o₁ ls₁ n₁ σ₂ o₂ ls₂ n₂ σ₃, h = h₁ ++ [(σ₁, .op 0 (.core (t.demand : Demand Θ)) o₁ ls₁ n₁), (σ₂, .op 0 (.core .bootExit) o₂ ls₂ n₂), (σ₃, .complete)]) := by
  have start : ∀ {ph : Phase}, ph = .delivered ∨ ph = .returned ∨ ph = .completed → ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty},
      Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ) → σ.Q 0 = some q → q.phase = ph → h ≠ [] := by
    rintro ph hph h σ q hr hq rfl rfl
    cases hr
    cases hq
    rcases hph with h | h | h <;> cases h
  have dlv : ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}, Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ) → Unlaunched h → σ.Q 0 = some q → q.phase = .delivered →
      ∃ h₁ σ₁ o₁ ls₁ n₁, h = h₁ ++ [(σ₁, .op 0 (.core (t.demand : Demand Θ)) o₁ ls₁ n₁)] := fun hr hone hq hp => by
    obtain ⟨h', σ', a, rfl, hr', hs⟩ := run_last hr (start (.inl rfl) hr hq hp)
    obtain ⟨q', _, h₁, -⟩ := boot_last hst hs (run_alone hr' hone.left σ' (.inl rfl)) hq
    obtain ⟨-, -, -, o, ls, n, rfl, -⟩ := h₁ hp
    exact ⟨h', σ', o, ls, n, rfl⟩
  have ret : ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}, Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ) → Unlaunched h → σ.Q 0 = some q → q.phase = .returned →
      ∃ h₁ σ₁ o₁ ls₁ n₁ σ₂ o₂ ls₂ n₂, h = h₁ ++ [(σ₁, .op 0 (.core (t.demand : Demand Θ)) o₁ ls₁ n₁), (σ₂, .op 0 (.core .bootExit) o₂ ls₂ n₂)] := fun hr hone hq hp => by
    obtain ⟨h', σ', a, rfl, hr', hs⟩ := run_last hr (start (.inr (.inl rfl)) hr hq hp)
    obtain ⟨q', hq', -, h₁, -⟩ := boot_last hst hs (run_alone hr' hone.left σ' (.inl rfl)) hq
    obtain ⟨hp', o, ls, n, rfl, -⟩ := h₁ hp
    obtain ⟨h₁, σ₁, o₁, ls₁, n₁, rfl⟩ := dlv hr' hone.left hq' hp'
    exact ⟨h₁, σ₁, o₁, ls₁, n₁, σ', o, ls, n, by simp⟩
  refine ⟨dlv hr hone hq, ret hr hone hq, fun hp => ?_⟩
  obtain ⟨h', σ', a, rfl, hr', hs⟩ := run_last hr (start (.inr (.inr rfl)) hr hq hp)
  obtain ⟨q', hq', -, -, h₁⟩ := boot_last hst hs (run_alone hr' hone.left σ' (.inl rfl)) hq
  obtain ⟨hp', rfl, -⟩ := h₁ hp
  obtain ⟨h₁, σ₁, o₁, ls₁, n₁, σ₂, o₂, ls₂, n₂, rfl⟩ := ret hr' hone.left hq' hp'
  exact ⟨h₁, σ₁, o₁, ls₁, n₁, σ₂, o₂, ls₂, n₂, σ', by simp⟩

/-- **The end of an accepted program with a status** (B5.9.1; B1.6), at each configuration after the O7 of its entry: the status in the base is autonomous, without a termination duty, a dependency nor a stored authority, in it and in what it owns, and it carries an alternative of
its channel, an error or not. The base is still there. If the completion is recorded, the configuration is a normal terminal one: no other context was created. This says nothing of a pin of the base, nor of a hosting contract (B5.9.2). -/
theorem accepted_status (hS : SafeAccepted D (Ext.empty Θ) m P) {t : Status} (hst : P.status = some t) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hp : q.phase = .returned ∨ q.phase = .completed) :
    Autonomous (Θ := Θ) σ.st t.d ∧ (∃ x, t.Carries σ.st x) ∧ (σ.st.S.Live 0 ∧ (σ.st.S.stk 0).getLast? = some 0) ∧ (q.phase = .completed → NormalTerminal σ) := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have ret : ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}, Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ) → Unlaunched h → σ.Q 0 = some q → q.phase = .returned →
      Autonomous (Θ := Θ) σ.st t.d ∧ ∃ x, t.Carries σ.st x := fun {h σ q} hr hone hq hp => by
    have hne : h ≠ [] := by rintro rfl; cases hr; cases hq; cases hp
    obtain ⟨h', σ', a, rfl, hr', hs⟩ := run_last hr hne
    obtain ⟨q', hq', -, h₁, -⟩ := boot_last hst hs (run_alone hr' hone.left σ' (.inl rfl)) hq
    obtain ⟨hp', o, ls, n, rfl, hsu⟩ := h₁ hp
    obtain ⟨B, A, C, Out, O, hB, hj, hC, -, hO⟩ := hS.checked
    rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr' with ⟨n, st, rfl, -, -⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
    · obtain ⟨-, rfl⟩ := lone_own hq'
      cases hp'
    · have ha := (alone_run hr' hone.left fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd).1
      obtain ⟨t', ht', -, h₂⟩ := (accepted_epilogue hS.formed.disjoint hB hC hL hr₁ hone.left.right (fun x hx => ha x (List.mem_append_right _ hx)) hq').2 hp'
      cases hst.symm.trans ht'
      exact h₂ _ _ _ hsu
  have hbase := base_never_exits hS.formed hE hr
  have hterm : q.phase = .completed → NormalTerminal σ := fun hp => ⟨⟨q, hq, hp⟩, fun c hc hl => by
    have h₁ := run_contexts hr hone
    have h₂ := lifeOf_ne_none.1 (by rw [live_iff_life.1 hl]; nofun)
    have h₃ : (stateAt (.running P.init : RunState (Ctl Θ Empty))).C.length = 1 := rfl
    have h₄ : (stateAt (.running σ : RunState (Ctl Θ Empty))).C.length = σ.st.S.C.length := rfl
    omega⟩
  rcases hp with hp | hp
  · obtain ⟨h₁, h₂⟩ := ret hr hone hq hp
    exact ⟨h₁, h₂, hbase, hterm⟩
  · have hne : h ≠ [] := by rintro rfl; cases hr; cases hq; cases hp
    obtain ⟨h', σ', a, rfl, hr', hs⟩ := run_last hr hne
    obtain ⟨q', hq', -, -, h₁⟩ := boot_last hst hs (run_alone hr' hone.left σ' (.inl rfl)) hq
    obtain ⟨hp', -, e⟩ := h₁ hp
    obtain ⟨h₂, h₃⟩ := ret hr' hone.left hq' hp'
    rw [e] at hbase ⊢
    exact ⟨h₂, h₃, hbase, hterm⟩

end Ern.ControlFlow
