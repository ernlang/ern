import Ern.ControlFlow.Concert
import Ern.ControlFlow.Outcomes
import Ern.ControlFlow.Remitted

/-!
# Correctness of the composition on the executions (B7.1, B1.7, B1.8)

* `rosterOf`, `run_enrolled`: the uses of the contexts that an execution creates, read on its actual creations;
* `Follower`: a context whose control stands on its open invocations, with its actual operations;
* `Concerted`: the joint invariant: the inherited one, the common invariant of the terms, every live control on its open invocations, and the end of each completed context;
* `concerted_step`, `concerted_run`: it is kept by each transition of each context, and holds on every prefix of every execution. The guarantee of the acting context comes from its own facts; the tolerance of the others from the compatibility of the terms: no premise is on the behavior of another context.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {N : Concert Θ Empty} {ρ : Roster}

/-! ## The uses of an execution (B7.1) -/

/-- The history of an execution. -/
abbrev Trail (Θ : Contracts) := List (Config (Ctl Θ Empty) × Act Θ Empty)

/-- The uses of the contexts that the history creates (B7.1; B7.3): the function that the creator has designated, its operands and the state before the creation. Nothing is predicted. -/
def rosterOf (P : Program Θ Empty) : Trail Θ → Roster
  | [], _ => none
  | (σ, .op c (.core (.launch _ _ _)) _ _ _) :: h, n => if σ.st.S.C.length = n then
      (σ.Q c).bind fun q => match q.cur with
        | .run (.launch cl _) => (P.launching q.env cl).map fun t => ⟨t.1.name, c, t.2, σ.st⟩
        | _ => none
    else rosterOf P h n
  | _ :: h, n => rosterOf P h n

theorem step_contexts {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    σ.st.S.C.length ≤ σ'.st.S.C.length ∧ (a.Launches → σ'.st.S.C.length = σ.st.S.C.length + 1) :=
  ⟨lrun_contexts_mono (step_trace (Ext.empty_lawful m) h).restricted.run, fun hl => by
    obtain ⟨_, _, _, _, _, hs⟩ := launches_succ h hl
    rw [launch_contexts hs]; simp⟩

theorem run_contexts_mono {s s' : RunState (Ctl Θ Empty)} {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) s h s') : ∀ σ, s = .running σ → ∀ x ∈ h, σ.st.S.C.length ≤ x.1.st.S.C.length := by
  induction hr with
  | nil => exact fun _ _ => nofun
  | @cons σ₁ a s₁ s₂ h hst hr ih =>
    intro σ e
    cases e
    refine List.forall_mem_cons.2 ⟨Nat.le_refl _, fun x hx => ?_⟩
    cases s₁ with
    | stopped σ₂ => obtain ⟨rfl, -⟩ := hr.stopped; cases hx
    | running σ₂ => exact Nat.le_trans (step_contexts hst).1 (ih σ₂ rfl x hx)

/-- **The uses that a history gives are those of its creations** (B7.1): two creations of an execution have distinct identities (S2 C4). -/
theorem run_enrolled {s s' : RunState (Ctl Θ Empty)} {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) s h s') : ∀ c, Enrolled (rosterOf P h) P c h := by
  induction hr with
  | nil => exact fun _ => nofun
  | @cons σ a s₁ s₂ h hst hr ih =>
    intro c x hx hc hl q cl y F t hq hcur ht
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨c', r, o, ls, n, rfl⟩ : ∃ c r o ls n, a = .op c r o ls n := by cases a <;> first | exact ⟨_, _, _, _, _, rfl⟩ | exact hl.elim
      cases r with
      | ext x => exact x.elim
      | core d =>
        cases d <;> first | exact hl.elim | skip
        have hc : c' = c := hc
        subst hc
        have hq : σ.Q c' = some q := hq
        simp only [rosterOf, ite_true, hq, Option.bind_some, hcur, ht, Option.map_some]
    · have hlt : a.Launches → σ.st.S.C.length ≠ x.1.st.S.C.length := fun ha => by
        cases s₁ with
        | stopped σ₂ => obtain ⟨rfl, -⟩ := hr.stopped; cases hx
        | running σ₂ => have := (step_contexts hst).2 ha; have := run_contexts_mono hr σ₂ rfl x hx; omega
      have := ih c x hx hc hl q cl y F t hq hcur ht
      rw [← this]
      cases a with
      | op c' r o ls n =>
        cases r with
        | ext x => exact x.elim
        | core d => cases d <;> first | rfl | exact ite_eq_right (hlt trivial)
      | _ => rfl

/-! ## A context on its open invocations -/

/-- **The control of `c` stands on its open invocations** (B1.7, B4.3), above the layer of its own operations `rs` since the start of its judgment; the domain of its judgment has the contracts and the created contexts of the table, and its facts are kept by the interference of the table. The results of its open invocations are where their contracts expect them (B4.6.2–3). -/
structure Follower (T : Table Θ Empty) (m : Mach) (c : Nat) (D₀ : Dom Θ Empty) (Out₀ : Outs D₀) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) (os : List (OpenCall Θ)) : Prop where
  follows : D₀.Follows T
  rely : ∀ s s', T.rely c s s' → D₀.rely c s s'
  holding : Holding T m c D₀ Out₀ [.entered (rs.filter (·.ownOp c))] σ os
  tracked : Tracked T.crew c rs os
  results : ∃ base, Resulting c os σ base

section
variable {T : Table Θ Empty} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {rs : List (Rec Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os : List (OpenCall Θ)}

theorem Follower.step (hf : Follower T m c D₀ Out₀ rs σ os) (hdd : DDSound Θ.ks.toK) (hv : TableOK T m P) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hR : a.ctx ≠ c → T.rely c σ.st σ'.st)
    (hρ : Enrolled T.cast P c [(σ, a)]) : ∃ os', Follower T m c D₀ Out₀ (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' os' := by
  obtain ⟨os', h₁, h₂⟩ := modular_step_at hdd hf.follows hf.rely hv (.inr ⟨_, rfl⟩) hf.holding h hR hρ
  refine ⟨os', hf.follows, hf.rely, ?_, .snoc hf.tracked h₂, hf.results.imp fun _ hb => resulting_at hdd hv hf.holding h₁ h h₂ hb⟩
  rw [List.filter_append]
  unfold based at h₁
  split at h₁
  · rename_i ho; rw [List.filter_cons_of_pos ho]; exact h₁
  · rename_i ho; rw [List.filter_cons_of_neg ho, List.filter_nil, List.append_nil]; exact h₁

/-- What the base activation of a context owes, on its actual operations, while its code is open (B4.3; B7.1). -/
theorem Follower.due (hf : Follower T m c D₀ Out₀ rs σ os) (howes : ∀ B L pt, D₀.γ B c L pt → D₀.due L) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) :
    ∃ L, .entered (rs.filter (·.ownOp c)) ∈ L ∧ D₀.due L := by
  rcases hf.holding.stands q hq with ⟨-, h⟩ | ⟨h | h | h, -⟩
  · obtain ⟨L, h₁, h₂⟩ := stands_due howes h; exact ⟨L, h₁ _ (.head _), h₂⟩
  all_goals rw [h] at hu; exact hu.elim

/-- What a derived control gives at a launch, whichever activation it serves (B7.1; B7.3): the contract of the function that the machine starts, its verification, its precondition and the legality of the creation. -/
theorem Follower.launch (hf : Follower T m c D₀ Out₀ rs σ os) (hv : TableOK T m P) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) {cl : Call} {x : Option Nat} (hc : q.cur = .run (.launch cl x)) :
    ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering), T.tasks F.name = some K ∧ T.assoc F.name c t σ.st ∧ P.resolve F.name = some F ∧ Undertaken T (Ext.empty Θ) m K F ∧ P.launching q.env cl = some (F, t) ∧ t.Boards K.pact.sig ∧
      K.pact.pre (K.param c t σ.st) c t σ.st ∧ Legal c (F.departs t) σ.st := by
  have key : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q σ.st →
      ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering), T.tasks F.name = some K ∧ T.assoc F.name c t σ.st ∧ P.resolve F.name = some F ∧ Undertaken T (Ext.empty Θ) m K F ∧ P.launching q.env cl = some (F, t) ∧ t.Boards K.pact.sig ∧
        K.pact.pre (K.param c t σ.st) c t σ.st ∧ Legal c (F.departs t) σ.st := fun hT h => by
    obtain ⟨K, F, t, B, O₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := launch_point hT hv h hc
    exact ⟨K, F, t, h₁, h₂, (select_some.1 (launching_some.1 h₄).1).2.1, h₃, h₄, h₅, h₆, h₇⟩
  rcases hf.holding.stands q hq with ⟨-, h⟩ | ⟨h | h | h, -⟩
  · cases h with
    | entry _ h => exact key hf.follows h
    | body h₁ h₂ _ _ _ h₆ _ _ => subst h₂; exact key h₁.pacts h₆
    | sent _ _ h => rw [h] at hc; cases hc
  all_goals rw [h] at hu; exact hu.elim

/-- At the end of its base activation, the control of a context has no open invocation, and the fact of the normal end of its code holds on its actual operations (B1.6; B7.11). -/
theorem Follower.ends (hf : Follower T m c D₀ Out₀ rs σ os) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run .skip) (hk : q.kont = []) :
    ∃ B, Out₀ none = some B ∧ D₀.γ B c [.entered (rs.filter (·.ownOp c))] ⟨q.env, q.pay, σ.st⟩ := by
  rcases hf.holding.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
  · cases hg with
    | entry _ hg =>
      unfold HoldsAt at hg; rw [hc, hk] at hg
      obtain ⟨A₀, O₀, o₀, hj, -, hp, hle₀⟩ := hg
      obtain ⟨A₁, O₁, o, e, -, hle, -, -, hl⟩ := hj.inv
      obtain ⟨C', hC', e'⟩ := (hle.trans hle₀) none A₁ hl
      exact ⟨C', hC', e' _ _ (e _ _ hp)⟩
    | body _ _ h => rw [hk] at h; cases h
    | sent _ _ _ h => rw [hk] at h; cases h
  all_goals rw [h] at hu; exact hu.elim

end

/-! ## The operation of a step -/

/-- What a transition of the machine does to the shared state (B1.2; B7.1): nothing, or one operation of its context, whose request the control has issued. -/
theorem step_operation {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (σ'.st = σ.st ∧ (∀ c, (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp c = false) ∧ ∀ d, σ'.Q d = none ↔ σ.Q d = none) ∨
      ∃ q dm o w, σ.Q a.ctx = some q ∧ request P q = some (.core dm) ∧ Adm m dm σ.st o ∧ Succ a.ctx dm σ.st o w σ'.st ∧ (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty) = Rec.of a.ctx dm o σ.st σ'.st ∧
        σ'.Q a.ctx = (if dm.retires then none else some (resumeDone P q w.1 w.2)) := by
  have same : ∀ {c : Nat} {q q' : Ctl Θ Empty}, σ.Q c = some q → ∀ d, (σ.next c ⟨some q', none⟩ σ.st).Q d = none ↔ σ.Q d = none := fun {c q q'} hq d => by
    show setAt σ.Q c (some q') d = none ↔ _
    by_cases hd : d = c
    · subst hd; simp [setAt, hq]
    · rw [setAt_ne _ _ hd]
  cases h with
  | tau hq => exact .inl ⟨rfl, fun _ => rfl, same hq⟩
  | complete hq => exact .inl ⟨rfl, fun _ => rfl, same hq⟩
  | failed => exact (by assumption : Empty).elim
  | @op c q r o out hq hr ho hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      have hself := next_core hr hout (st := out.st)
      obtain ⟨w, hs, hw, hlb, hf, hrt⟩ := id hout
      refine .inr ⟨q, dm, o, w, hq, hr, ho, hs, ?_, ?_⟩
      · show (⟨_, _, _⟩ : Rec Θ Empty) = ⟨_, _, _⟩
        rw [hlb, brings_recorded hr hf]; rfl
      · rw [hs.2.2.2.2.2]; exact hself

/-- A successful request is legal (B1.2). -/
theorem Succ.legal {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') : Legal c d st := ⟨(kout_ok hs.1 hs.2.2.1).1, hs.2.1⟩

/-- The operations of the list that are those of `c`, with one more transition. -/
theorem own_snoc {c : Nat} {rs : List (Rec Θ Empty)} {r : Rec Θ Empty} : (rs ++ [r]).filter (·.ownOp c) = if r.ownOp c then rs.filter (·.ownOp c) ++ [r] else rs.filter (·.ownOp c) := by
  rw [List.filter_append]
  split
  · rename_i h; rw [List.filter_cons_of_pos h]; rfl
  · rename_i h; rw [List.filter_cons_of_neg h, List.filter_nil, List.append_nil]

/-! ## The entry -/

/-- **The entry on a configuration** (B7.1; B7.13), after the transitions `rs` since the start of its code: its control stands on its open invocations; between the delivery of its status and its O7, the stable fact of the delivery holds; each of its operations has satisfied its guarantee and the discipline. -/
structure Entrant (N : Concert Θ Empty) (ρ : Roster) (D : Dom Θ Empty) (m : Mach) (P : Program Θ Empty) (Out : Outs D) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) (os : List (OpenCall Θ)) : Prop where
  follower : Follower D.table m 0 D Out rs σ os
  delivered : ∀ q, σ.Q 0 = some q → q.phase = .delivered → ∃ t, P.status = some t ∧ ∃ M : D.Fact, Kept D 0 M ∧ D.γ M 0 [.entered (rs.filter (·.ownOp 0))] ⟨q.env, q.pay, σ.st⟩ ∧
    ∀ h pt, D.γ M 0 [.entered h] pt → Legal 0 (.bootExit : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θ) pt.st o w st' →
      (N.gives ρ pt.st st' ∧ ConfinedOnce Θ.ks st') ∧ Autonomous (Θ := Θ) st' t.d ∧ ∃ x, t.Carries st' x
  gives : ∀ r ∈ rs.filter (·.ownOp 0), N.gives ρ r.pre r.post
  governs : (N.crew ρ).Governed 0 (rs.filter (·.ownOp 0))

section
variable {D : Dom Θ Empty} {B : Nat → D.Fact} {A C : D.Fact} {Out : Outs D} {O : List D.Ob} {rs : List (Rec Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os : List (OpenCall Θ)}

/-- **The interference of the terms keeps the entry** (B7.1), between the delivery of its status and its O7 too. -/
theorem Entrant.other (he : Entrant N ρ D m P Out rs σ os) (hdd : DDSound Θ.ks.toK) (hv : TableOK D.table m P) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hc : a.ctx ≠ 0) (hR : D.rely 0 σ.st σ'.st) (hρ : Enrolled D.cast P 0 [(σ, a)]) :
    ∃ os', Entrant N ρ D m P Out (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' os' := by
  obtain ⟨os', hf⟩ := he.follower.step hdd hv h (fun _ => hR) hρ
  have hno : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp 0 = false := by
    unfold Rec.ownOp; cases a with
    | op d r => cases r with
      | core => exact decide_eq_false hc
      | ext => rfl
    | _ => rfl
  have hfl : (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0) = rs.filter (·.ownOp 0) := by rw [own_snoc, hno]; rfl
  refine ⟨os', hf, fun q hq hd => ?_, by rw [hfl]; exact he.gives, by rw [hfl]; exact he.governs⟩
  rw [step_keeps (Ext.empty_lawful m) h hc he.follower.holding.registered] at hq
  obtain ⟨t, ht, M, hM, hp, hx⟩ := he.delivered q hq hd
  exact ⟨t, ht, M, hM, by rw [hfl]; exact hM _ _ _ hp hR, hx⟩

/-- **A transition of the entry** (B7.1; B7.13): it keeps its relation, and, if it changes the shared state, satisfies the guarantee of the entry and leaves at most one context with a capability on each `Confined` leaf. -/
theorem Entrant.own (he : Entrant N ρ D m P Out rs σ os) (hE : N.Enters D ρ (Ext.empty Θ) m P B A C Out O) (hdd : DDSound Θ.ks.toK) (hv : TableOK D.table m P) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hc : a.ctx = 0)
    (hρ : Enrolled D.cast P 0 [(σ, a)]) (hret : ∀ q, σ.Q 0 = some q → q.phase ≠ .body) : ∃ os', Entrant N ρ D m P Out (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' os' ∧ (σ'.st = σ.st ∨ N.gives ρ σ.st σ'.st ∧ ConfinedOnce Θ.ks σ'.st) := by
  obtain ⟨os', hf⟩ := he.follower.step hdd hv h (fun h => absurd hc h) hρ
  rcases step_operation h with ⟨hst, hno, -⟩ | ⟨q, dm, o, w, hq, hr, ho, hs, hrec, hself⟩
  · -- no operation
    have hfl : (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0) = rs.filter (·.ownOp 0) := by rw [own_snoc, hno]; rfl
    refine ⟨os', ⟨hf, fun q' hq' hd => ?_, by rw [hfl]; exact he.gives, by rw [hfl]; exact he.governs⟩, .inl hst⟩
    exfalso
    cases h with
    | @tau d q q₁ hq ht =>
      have hd0 : d = 0 := hc
      subst hd0
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this
      rw [tauStep_phase ht] at hd
      have := (tauStep_iff.1 ht).1; rw [hd] at this; exact this.elim
    | @complete q hq hph =>
      have : q' = { q with phase := .completed } := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this; cases hd
    | failed => exact (by assumption : Empty).elim
    | @op d q r o out hq hr ho hout =>
      cases r with
      | ext x => exact x.elim
      | core dm => have := hno d; simp [Rec.ownOp] at this
  · rw [hc] at hq hrec hself hs
    have hown : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp 0 = true := by rw [hrec]; exact Rec.of_own
    have hfl : (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0) = rs.filter (·.ownOp 0) ++ [Rec.of 0 dm o σ.st σ'.st] := by rw [own_snoc, hown, hrec]; rfl
    -- from the obligations at a point after the operation
    have after : ∀ L, .entered (rs.filter (·.ownOp 0) ++ [Rec.of 0 dm o σ.st σ'.st]) ∈ L → D.due L →
        (∀ r ∈ (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0), N.gives ρ r.pre r.post) ∧ (N.crew ρ).Governed 0 ((rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0)) ∧ N.gives ρ σ.st σ'.st ∧ ConfinedOnce Θ.ks σ'.st := by
      intro L hL hd
      rw [hfl]
      have h₁ := hE.gives L _ hL hd
      have h₂ := hE.governs L _ hL hd
      exact ⟨h₁, h₂, h₁ (Rec.of 0 dm o σ.st σ'.st) (List.mem_append_right _ (.head _)), (Crew.governed_last h₂).2⟩
    -- the O7 of the entry, which nothing of its code follows
    have exits : dm = .bootExit → N.gives ρ σ.st σ'.st → ConfinedOnce Θ.ks σ'.st →
        (∀ r ∈ (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0), N.gives ρ r.pre r.post) ∧ (N.crew ρ).Governed 0 ((rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp 0)) := by
      intro hd h₁ h₂
      rw [hfl]
      refine ⟨fun r hr => ?_, Crew.governed_snoc he.governs (fun d o' e => ?_) h₂⟩
      · rcases List.mem_append.1 hr with hr | hr
        · exact he.gives r hr
        · cases List.mem_singleton.1 hr; exact h₁
      · have := congrArg Rec.act e
        injection this with _ e₁
        injection e₁ with e₁
        rw [← e₁, hd]; trivial
    have user : ∀ {q' : Ctl Θ Empty}, σ'.Q 0 = some q' → q'.phase.User → ∃ os', Entrant N ρ D m P Out (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' os' ∧ (σ'.st = σ.st ∨ N.gives ρ σ.st σ'.st ∧ ConfinedOnce Θ.ks σ'.st) := by
      intro q' hq' hu'
      obtain ⟨L, hL, hd⟩ := hf.due hE.owes hq' hu'
      rw [hfl] at hL
      obtain ⟨h₁, h₂, h₃, h₄⟩ := after L hL hd
      refine ⟨os', ⟨hf, fun q'' hq'' hd' => ?_, h₁, h₂⟩, .inr ⟨h₃, h₄⟩⟩
      cases Option.some.inj (hq'.symm.trans hq''); rw [hd'] at hu'; exact hu'.elim
    rcases he.follower.holding.stands q hq with ⟨hu, -⟩ | ⟨h | h | h, -⟩
    · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
      · -- the end of the code
        obtain ⟨C', hC', hp⟩ := he.follower.ends hq hu hx.2.1 hx.2.2
        cases hE.leaves C' hC'
        have hdm : dm = P.epilogue := by
          obtain ⟨h₁, h₂, h₃⟩ := id hx
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; rfl
        subst hdm
        rw [(epilogue_stays P).retires, resume_epilogue hx] at hself
        have hcl := hE.closes
        unfold Concert.Closes at hcl
        cases hst : P.status with
        | none =>
          rw [hst] at hcl hself
          have hdm := epilogue_none hst
          rw [hdm] at hs
          obtain ⟨h₁, h₂⟩ := (hcl _ _ hp).2 o w _ hs
          obtain ⟨g₁, g₂⟩ := exits hdm h₁ h₂
          refine ⟨os', ⟨hf, fun q' hq' hd => ?_, g₁, g₂⟩, .inr ⟨h₁, h₂⟩⟩
          rw [hself] at hq'; cases hq'; cases hd
        | some t =>
          rw [hst] at hcl hself
          obtain ⟨M, hM, h₁, h₂⟩ := hcl
          have hdm : (P.epilogue : Demand Θ) = t.demand := by unfold Program.epilogue; rw [hst]; rfl
          rw [hdm] at hs hfl after
          have hp' := (h₁ _ _ hp).2 o w _ hs
          obtain ⟨g₁, g₂, g₃, g₄⟩ := after _ (.head _) (hE.owes M _ _ hp')
          refine ⟨os', ⟨hf, fun q' hq' hd => ?_, g₁, g₂⟩, .inr ⟨g₃, g₄⟩⟩
          rw [hself] at hq'; cases hq'
          exact ⟨t, hst, M, hM, by rw [hfl]; exact hp', h₂⟩
      · by_cases hfin : dm = .finish
        · subst hfin; exact absurd (finish_end hr).1 (hret q hq)
        · have hnr : dm.retires = false := by cases dm <;> first | rfl | exact absurd rfl hfin
          rw [hnr] at hself
          refine user hself ?_
          have hph := (resume_phase (P := P) hu (user_ending hu hr hx) (.done w.1 w.2)).1
          rw [show resumeDone P q w.1 w.2 = resume P q (.done w.1 w.2) from rfl, hph]; exact hu
    · simp [request, h] at hr
    · simp [request, h] at hr
    · -- the O7 after the delivery of the status
      have hdm := Req.core.inj (delivered_ask h hr).2.2
      subst hdm
      obtain ⟨t, ht, M, hM, hp, hx⟩ := he.delivered q hq h
      obtain ⟨⟨h₁, h₂⟩, -⟩ := (hx _ _ hp).2 o w _ hs
      obtain ⟨g₁, g₂⟩ := exits rfl h₁ h₂
      refine ⟨os', ⟨hf, fun q' hq' hd => ?_, g₁, g₂⟩, .inr ⟨h₁, h₂⟩⟩
      rw [show (Demand.bootExit : Demand Θ).retires = false from rfl, resume_delivered h] at hself
      rw [hself] at hq'; cases hq'; cases hd

end

/-! ## The created contexts -/

/-- **A created context on a configuration** (B7.1; B7.5; B7.11), after the transitions `rs` since its creation: the function of its use implements its contract, its control stands on its open invocations, and only the interference of the table, and the creation itself before its first operation, has separated its operations. -/
structure Servant (T : Table Θ Empty) (m : Mach) (P : Program Θ Empty) (d : Nat) (u : TaskUse) (K : Task Θ Empty) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) : Prop where
  serves : ∃ (F : Func Θ Empty) (Dₑ : Dom Θ Empty) (A : Dₑ.Fact) (Out : Outs Dₑ) (O : List Dₑ.Ob) (os : List (OpenCall Θ)), P.resolve u.fn = some F ∧ Undertakes T (Ext.empty Θ) m F K u Dₑ A Out O ∧ Follower T m d Dₑ Out rs σ os ∧
    Paced (u.Gap T (u.depart F)) u.before (rs.filter (·.ownOp d)) σ.st
  body : ∀ q, σ.Q d = some q → q.phase = .body

section
variable {T : Table Θ Empty} {d : Nat} {u : TaskUse} {K : Task Θ Empty} {rs : List (Rec Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty}

/-- The interference of the table keeps a created context (B7.1). -/
theorem Servant.other (hs : Servant T m P d u K rs σ) (hd : u.ctx = d) (hdd : DDSound Θ.ks.toK) (hv : TableOK T m P) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hc : a.ctx ≠ d) (hR : T.rely d σ.st σ'.st) (hρ : Enrolled T.cast P d [(σ, a)]) :
    Servant T m P d u K (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' := by
  obtain ⟨⟨F, Dₑ, A, Out, O, os, hF, hU, hf, hp⟩, hb⟩ := hs
  obtain ⟨os', hf'⟩ := hf.step hdd hv h (fun _ => hR) hρ
  have hno : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp d = false := by
    unfold Rec.ownOp; cases a with
    | op d r => cases r with
      | core => exact decide_eq_false hc
      | ext => rfl
    | _ => rfl
  have hfl : (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp d) = rs.filter (·.ownOp d) := by rw [own_snoc, hno]; rfl
  refine ⟨⟨F, Dₑ, A, Out, O, os', hF, hU, hf', by rw [hfl]; exact hp.wait (.inl (hd ▸ hR))⟩, fun q hq => hb q ?_⟩
  rwa [step_keeps (Ext.empty_lawful m) h hc hf.holding.registered] at hq

/-- **A transition of a created context** (B7.1; B7.11): as long as it goes on, it keeps its relation, and what it has done satisfies its contract of task; its C7 gives the relation of the end. -/
theorem Servant.own (hs : Servant T m P d u K rs σ) (hd : u.ctx = d) (hdd : DDSound Θ.ks.toK) (hv : TableOK T m P) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hc : a.ctx = d) (hρ : Enrolled T.cast P d [(σ, a)]) :
    (σ'.st = σ.st ∧ Servant T m P d u K (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' ∧ σ'.Q d ≠ none ∧ (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp d = false) ∨
      K.During u T.crew ((rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp d)) ∧ (∃ dm o, (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty) = Rec.of d dm o σ.st σ'.st) ∧
        ((σ'.Q d ≠ none ∧ Servant T m P d u K (rs ++ [⟨a, σ.st, σ'.st⟩]) σ') ∨
          σ'.Q d = none ∧ ∃ o, (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty) = Rec.of d .finish o σ.st σ'.st ∧ K.Post u T.crew ((rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp d)) σ'.st) := by
  obtain ⟨⟨F, Dₑ, A, Out, O, os, hF, hU, hf, hp⟩, hb⟩ := hs
  obtain ⟨os', hf'⟩ := hf.step hdd hv h (fun h => absurd hc h) hρ
  rcases step_operation h with ⟨hst, hno, hnn⟩ | ⟨q, dm, o, w, hq, hr, ho, hs, hrec, hself⟩
  · have hfl : (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp d) = rs.filter (·.ownOp d) := by rw [own_snoc, hno]; rfl
    have hq₀ : ∃ q, σ.Q d = some q := by
      rw [← hc]
      cases h with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    obtain ⟨q₀, hq₀⟩ := hq₀
    have hne : σ'.Q d ≠ none := fun e => by rw [(hnn d).1 e] at hq₀; cases hq₀
    refine .inl ⟨hst, ⟨⟨F, Dₑ, A, Out, O, os', hF, hU, hf', by rw [hfl, hst]; exact hp⟩, fun q' hq' => ?_⟩, hne, hno d⟩
    cases h with
    | @tau d' q q₁ hq ht =>
      have hd0 : d' = d := hc
      subst hd0
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this
      rw [tauStep_phase ht]; exact hb q hq
    | @complete q hq hph =>
      have hd0 : 0 = d := hc
      subst hd0
      have := hb q hq; rw [hph] at this; cases this
    | failed => exact (by assumption : Empty).elim
    | @op d' q r o out hq hr ho hout =>
      cases r with
      | ext x => exact x.elim
      | core dm => have := hno d'; simp [Rec.ownOp] at this
  · rw [hc] at hq hrec hself hs
    have hown : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp d = true := by rw [hrec]; exact Rec.of_own
    have hfl : (rs ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp d) = rs.filter (·.ownOp d) ++ [Rec.of d dm o σ.st σ'.st] := by rw [own_snoc, hown, hrec]; rfl
    have hu : q.phase.User := by rw [hb q hq]; trivial
    by_cases hfin : dm = .finish
    · -- the C7
      subst hfin
      obtain ⟨-, h₂, h₃⟩ := finish_end hr
      obtain ⟨B, hB, hpt⟩ := hf.ends hq hu h₂ h₃
      subst hd
      obtain ⟨g₁, g₂⟩ := (hU.ends B hB _ _ hpt hp).2 o w _ hs
      rw [hfl]
      exact .inr ⟨g₁, ⟨_, _, hrec⟩, .inr ⟨hself, o, hrec, g₂⟩⟩
    · have hnr : dm.retires = false := by cases dm <;> first | rfl | exact absurd rfl hfin
      rw [hnr] at hself
      have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := fun hx => by have := hb q hq; rw [hx.1] at this; cases this
      have hph : (resumeDone P q w.1 w.2).phase = .body := ((resume_phase (P := P) hu (user_ending hu hr hx) (.done w.1 w.2)).1).trans (hb q hq)
      have hself : σ'.Q d = some (resumeDone P q w.1 w.2) := hself
      subst hd
      obtain ⟨L, hL, hdue⟩ := hf'.due hU.owes hself (by rw [hph]; trivial)
      refine .inr ⟨hU.during L _ hL hdue, ⟨_, _, hrec⟩, .inl ⟨by rw [hself]; nofun, ⟨⟨F, Dₑ, A, Out, O, os', hF, hU, hf', ?_⟩, fun q' hq' => ?_⟩⟩⟩
      · rw [hfl]; exact hp.op hs
      · cases Option.some.inj (hself.symm.trans hq'); exact hph

/-- **The start of a created context** (B7.5): the creation has given the state from which its judgment starts. -/
theorem Undertaken.starts {F : Func Θ Empty} (hV : Undertaken T (Ext.empty Θ) m K F) (hF : P.resolve F.name = some F) {c : Nat} {t : Entering} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hcast : T.cast st.S.C.length = some ⟨F.name, c, t, st⟩)
    (hb : t.Boards K.pact.sig) (hpre : K.pact.pre (K.param c t st) c t st) (has : T.assoc F.name c t st) (hk : KInvCA st.S) (ho : Adm m (F.departs t) st o) (hs : Succ c (F.departs t) st o w st') {σ : Config (Ctl Θ Empty)} (hσ : σ.st = st') (hl : ControlLive σ) (hk' : KInvCA st'.S)
    (hq : σ.Q st.S.C.length = some (F.launched st.S.A.length st.S.P.length t)) : Servant T m P st.S.C.length ⟨F.name, c, t, st⟩ K [] σ := by
  obtain ⟨Dₑ, A, Out, O, hU⟩ := hV.undertakes ⟨F.name, c, t, st⟩ rfl hcast hb hpre has hk
  subst hσ
  refine ⟨⟨F, Dₑ, A, Out, O, [], hF, hU, ⟨hU.pacts, hU.rely, ⟨hl, hk', ?_, fun q hq' => .inl ?_⟩, .nil, ⟨_, resulting_start fun q hq' => by cases hq.symm.trans hq'; rfl⟩⟩, .wait .start (.inr ⟨rfl, o, w, hs⟩)⟩, fun q hq' => ?_⟩
  · exact hl.known hq
  · cases Option.some.inj (hq.symm.trans hq')
    refine ⟨trivial, .entry rfl ?_⟩
    unfold HoldsAt
    exact ⟨A, Out, O, hU.derived, hU.settled, hU.arrives o w _ ho hs, .refl _⟩
  · cases Option.some.inj (hq.symm.trans hq'); rfl

end

/-! ## The joint invariant (B7.1) -/

/-- What an execution records of the created context `d` (B7.1; B7.5): its use, its creation in the history, and the transitions that have followed. -/
structure Born (N : Concert Θ Empty) (ρ : Roster) (d : Nat) (u : TaskUse) (K : Task Θ Empty) (rs₁ : List (Rec Θ Empty)) (r₀ : Rec Θ Empty) : Prop where
  creates : r₀.Creates d
  creator : r₀.ownOp u.creator = true
  before : r₀.pre = u.before
  cast : ρ d = some u
  ctx : u.ctx = d
  hires : N.Hires u K
  /-- The context has done nothing before its creation. -/
  early : ∀ r ∈ rs₁ ++ [r₀], r.ownOp d = false

/-- **The completion of the created context `d` in a history** (B7.11; B7.12): its creation, its own transitions, its one C7, whose state satisfies the relation of the end of its contract, and what has followed. -/
structure Finished (N : Concert Θ Empty) (ρ : Roster) (d : Nat) (u : TaskUse) (K : Task Θ Empty) (rs : List (Rec Θ Empty)) (rs₂ : List (Rec Θ Empty)) (r₁ : Rec Θ Empty) (rs₃ : List (Rec Θ Empty)) : Prop where
  split : ∃ rs₁ r₀, rs = rs₁ ++ r₀ :: (rs₂ ++ r₁ :: rs₃) ∧ Born N ρ d u K rs₁ r₀
  finish : ∃ o, r₁ = Rec.of d .finish o r₁.pre r₁.post
  during : K.During u (N.crew ρ) ((rs₂ ++ [r₁]).filter (·.ownOp d))
  post : K.Post u (N.crew ρ) ((rs₂ ++ [r₁]).filter (·.ownOp d)) r₁.post
  none : ∀ r ∈ rs₃, r.ownOp d = false

/-- **The joint invariant of all the contexts** (B7.1), after the transitions `rs` since the start: the inherited invariants; the common invariant of the terms; the register of the created contexts; at most one context with a capability on each `Confined` leaf; the entry; each live created context on its open invocations; and the end of each completed one. -/
structure Concerted (N : Concert Θ Empty) (D : Dom Θ Empty) (m : Mach) (P : Program Θ Empty) (ρ : Roster) (Out : Outs D) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  ids : IdsBound σ.st.S
  library : LibInv Θ.L σ.st.kern
  inv : N.inv ρ σ.st
  staffed : N.Staffed ρ σ.st
  confined : ConfinedOnce Θ.ks σ.st
  /-- Each operation of the history is one of a context of the state. -/
  actors : ∀ r ∈ rs, ∀ c, r.ownOp c = true → lifeOf σ.st.S c ≠ none
  boot : ∀ q, σ.Q 0 = some q → q.phase ≠ .body
  entry : ∃ rs₁ rs₂ os, rs = rs₁ ++ rs₂ ∧ (∀ r ∈ rs₁, ∀ d, ¬ r.Creates d) ∧ Entrant N ρ D m P Out rs₂ σ os
  tasks : ∀ d, d ≠ 0 → σ.Q d ≠ none → ∃ u K rs₁ r₀ rs₂, rs = rs₁ ++ r₀ :: rs₂ ∧ Born N ρ d u K rs₁ r₀ ∧ Servant D.table m P d u K rs₂ σ
  ended : ∀ d, lifeOf σ.st.S d = some .done → ∃ u K rs₂ r₁ rs₃, Finished N ρ d u K rs rs₂ r₁ rs₃

/-- Another transition after the completion of a context. -/
theorem Finished.snoc {d : Nat} {u : TaskUse} {K : Task Θ Empty} {rs rs₂ rs₃ : List (Rec Θ Empty)} {r₁ r : Rec Θ Empty} (h : Finished N ρ d u K rs rs₂ r₁ rs₃) (hr : r.ownOp d = false) : Finished N ρ d u K (rs ++ [r]) rs₂ r₁ (rs₃ ++ [r]) := by
  obtain ⟨⟨rs₁, r₀, rfl, h₀⟩, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨⟨rs₁, r₀, by simp, h₀⟩, h₁, h₂, h₃, fun x hx => (List.mem_append.1 hx).elim (h₄ x) fun hx => by cases List.mem_singleton.1 hx; exact hr⟩

theorem live_or_done {S : SC} {d : Nat} (h : lifeOf S d ≠ none) : S.Live d ∨ lifeOf S d = some .done := by
  cases hl : lifeOf S d with
  | none => exact absurd hl h
  | some l => cases l with
    | live => exact .inl (live_iff_life.2 hl)
    | done => exact .inr rfl

theorem step_acts {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) : ∃ q, σ.Q a.ctx = some q := by
  cases h with
  | tau h | op h | failed h | complete h => exact ⟨_, h⟩

/-- The operations of a created context are those that it has done since its creation (B7.5). -/
theorem Born.own {d : Nat} {u : TaskUse} {K : Task Θ Empty} {rs₁ rs₂ : List (Rec Θ Empty)} {r₀ : Rec Θ Empty} (hb : Born N ρ d u K rs₁ r₀) : (rs₁ ++ r₀ :: rs₂).filter (·.ownOp d) = rs₂.filter (·.ownOp d) := by
  have : rs₁ ++ r₀ :: rs₂ = (rs₁ ++ [r₀]) ++ rs₂ := by simp
  rw [this, List.filter_append, List.filter_eq_nil_iff.2 fun r hr => by rw [hb.early r hr]; exact Bool.false_ne_true]; rfl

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

/-- **Each transition of each context is tolerated by every other one, and keeps the joint invariant** (B7.1): the acting context satisfies its guarantee by its own facts; this and the common invariant give the common invariant after the step, then the tolerance of every other context; a new context starts from the state of its creation. -/
theorem concerted_tolerated {D : Roster → Dom Θ Empty} (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)}
    {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : Concerted N (D ρ) m P ρ Out rs σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hρ : ∀ c, Enrolled ρ P c [(σ, a)]) : (∀ c, c ≠ a.ctx → σ.st.S.Live c → N.rely m ρ c σ.st σ'.st) ∧ Concerted N (D ρ) m P ρ Out (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' := by
  have hEx := Ext.empty_lawful (Θ := Θ) m
  have hdd := (hS.accepted ρ).formed.disjoint
  have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
  obtain ⟨hjt, hjc, hjr⟩ := hS.judged ρ
  have hW : (D ρ).crew = N.crew ρ := by unfold Dom.crew Concert.crew; rw [hjt, hjc]
  have hρ' : ∀ c, Enrolled (D ρ).cast P c [(σ, a)] := by rw [hjc]; exact hρ
  have hl' := controlLive_step hEx hi.live h
  have hk' : KInvCA σ'.st.S := run_kInvCA hEx hdd (.cons h (.nil _)) hi.kernel
  have hids' : IdsBound σ'.st.S := (step_ids hdd hEx Ext.empty_keepsIds h hi.kernel).2.2.2 hi.ids
  have hlib' : LibInv Θ.L σ'.st.kern := (trace_inv hdd (step_trace hEx h).restricted hi.kernel hi.library).2
  obtain ⟨qₐ, hqₐ⟩ := step_acts h
  have hlive : σ.st.S.Live a.ctx := (hi.live _).1 (by rw [hqₐ]; nofun)
  -- the creation, if the step is one
  have hnew : ∀ d, lifeOf σ.st.S d = none → lifeOf σ'.st.S d ≠ none → d = σ.st.S.C.length ∧ a.Launches := by
    intro d h₁ h₂
    have h₁ : σ.st.S.C.length ≤ d := Nat.le_of_not_lt fun hn => lifeOf_ne_none.2 hn h₁
    have h₂ := lifeOf_ne_none.1 h₂
    by_cases hla : a.Launches
    · have := (step_contexts h).2 hla; exact ⟨by omega, hla⟩
    · exfalso
      rcases step_operation h with ⟨hst, -⟩ | ⟨q, dm, o, w, -, -, -, hs, hrec, -⟩
      · rw [hst] at h₂; omega
      · have : σ'.st.S.C.length = σ.st.S.C.length := succ_contexts hs fun ps s vs e => by
          subst e
          have := congrArg Rec.act hrec
          have : a = .op a.ctx (.core (.launch ps s vs)) o _ _ := this
          rw [this] at hla; exact hla trivial
        omega
  have hborn : a.Launches → ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering) (o : Obs) (w : Edge × Option LVal), ρ σ.st.S.C.length = some ⟨F.name, a.ctx, t, σ.st⟩ ∧ N.Hires ⟨F.name, a.ctx, t, σ.st⟩ K ∧ P.resolve F.name = some F ∧
      Undertaken (D ρ).table (Ext.empty Θ) m K F ∧ (D ρ).assoc F.name a.ctx t σ.st ∧ Adm m (F.departs t) σ.st o ∧ Succ a.ctx (F.departs t) σ.st o w σ'.st ∧ (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty) = Rec.of a.ctx (F.departs t) o σ.st σ'.st ∧
      σ'.Q σ.st.S.C.length = some (F.launched σ.st.S.A.length σ.st.S.P.length t) := by
    intro hla
    obtain ⟨hu, cl, x, hcur⟩ := launches_at h hla hqₐ
    have key : ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering), (D ρ).tasks F.name = some K ∧ (D ρ).assoc F.name a.ctx t σ.st ∧ P.resolve F.name = some F ∧ Undertaken (D ρ).table (Ext.empty Θ) m K F ∧ P.launching qₐ.env cl = some (F, t) ∧ t.Boards K.pact.sig ∧
        K.pact.pre (K.param a.ctx t σ.st) a.ctx t σ.st ∧ Legal a.ctx (F.departs t) σ.st := by
      by_cases hc : a.ctx = 0
      · obtain ⟨rs₁, rs₂, os, -, -, he⟩ := hi.entry
        rw [hc] at hqₐ ⊢
        exact he.follower.launch hv hqₐ hu hcur
      · obtain ⟨u, K, rs₁, r₀, rs₂, -, -, hsv⟩ := hi.tasks a.ctx hc (by rw [hqₐ]; nofun)
        obtain ⟨⟨F, Dₑ, A', Out', O', os, -, -, hf, -⟩, -⟩ := hsv
        exact hf.launch hv hqₐ hu hcur
    obtain ⟨K, F, t, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := key
    have hcast := hρ a.ctx _ (.head _) rfl hla qₐ cl x F t hqₐ hcur h₅
    rcases step_operation h with ⟨-, hno, -⟩ | ⟨q, dm, o, w, hq, hr, ho, hs, hrec, -⟩
    · exfalso
      have := hno a.ctx
      cases a with
      | op c r => cases r with
        | core => simp [Rec.ownOp, Act.ctx] at this
        | ext x => exact x.elim
      | _ => exact hla
    · cases Option.some.inj (hqₐ.symm.trans hq)
      have hdm : dm = F.departs t := by
        rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨cl', x', t', h, he, hd⟩ | ⟨-, h, -⟩ <;>
          rw [hcur] at h <;> cases h
        rw [h₅] at he; cases he; cases hd; rfl
      subst hdm
      refine ⟨K, F, t, o, w, hcast, ⟨by rw [← hjt]; exact h₁, h₆, h₇, hi.kernel⟩, h₃, h₄, h₂, ho, hs, hrec, ?_⟩
      have hne : σ.st.S.C.length ≠ a.ctx := fun e => by
        have := lifeOf_ne_none.1 (hi.live.known hqₐ); omega
      rcases others_cases h hne with e | ⟨-, -, q', cl', x', t', hq', -, hcur', ht', -, -, e⟩
      · exfalso
        have h₁ : σ'.st.S.Live σ.st.S.C.length := by
          unfold SC.Live; rw [launch_contexts hs]; simp [OptP]
        have := (hl' _).2 h₁
        rw [e] at this
        exact not_live_of_ge (Nat.le_refl _) ((hi.live _).1 this)
      · cases Option.some.inj (hqₐ.symm.trans hq')
        rw [hcur] at hcur'; cases hcur'
        rw [h₅] at ht'; cases ht'
        exact e
  have hstaff' : N.Staffed ρ σ'.st := by
    intro d hd hl
    by_cases hn : lifeOf σ.st.S d = none
    · obtain ⟨rfl, hla⟩ := hnew d hn hl
      obtain ⟨K, F, t, o, w, h₁, h₂, -⟩ := hborn hla
      exact ⟨_, K, h₁, rfl, h₂, lifeOf_ne_none.1 (hi.live.known hqₐ)⟩
    · exact hi.staffed d hd hn
  -- the operation, with its uses
  have hop : σ'.st ≠ σ.st → N.Operates m ρ a.ctx σ.st σ'.st := by
    intro hne
    refine ⟨hi.kernel, hi.ids, hi.library, hlive, hi.staffed, ?_⟩
    rcases step_operation h with ⟨hst, -⟩ | ⟨q, dm, o, w, hq, hr, ho, hs, hrec, -⟩
    · exact absurd hst hne
    · refine ⟨dm, o, w, ho, hs.legal, hs, ⟨_, hi.orders hS hE h hρ hrec⟩, fun n hn => ?_⟩
      obtain ⟨ps, s, vs, rfl⟩ : ∃ ps s vs, dm = .launch ps s vs := by cases dm <;> first | exact ⟨_, _, _, rfl⟩ | cases hn
      cases hn
      have ha : a = .op a.ctx (.core (.launch ps s vs)) o _ _ := congrArg Rec.act hrec
      have hla : a.Launches := by rw [ha]; trivial
      obtain ⟨K, F, t, o', w', h₁, h₂, -, h₃, -, -, -, hrec', -⟩ := hborn hla
      refine ⟨_, K, h₁, rfl, rfl, h₂, F.frame, F.moves t, ?_⟩
      have := congrArg Rec.act (hrec.symm.trans hrec')
      injection this with _ e
      injection e with e
      rw [e, ← h₃.sig]; rfl
  -- the acting context
  obtain ⟨hinv', hconf', hentry, htask, hend⟩ : N.inv ρ σ'.st ∧ ConfinedOnce Θ.ks σ'.st ∧
      (a.ctx = 0 → ∃ rs₁ rs₂ os, rs ++ [⟨a, σ.st, σ'.st⟩] = rs₁ ++ rs₂ ∧ (∀ r ∈ rs₁, ∀ d, ¬ r.Creates d) ∧ Entrant N ρ (D ρ) m P Out rs₂ σ' os) ∧
      (a.ctx ≠ 0 → σ'.Q a.ctx ≠ none → ∃ u K rs₁ r₀ rs₂, rs ++ [⟨a, σ.st, σ'.st⟩] = rs₁ ++ r₀ :: rs₂ ∧ Born N ρ a.ctx u K rs₁ r₀ ∧ Servant (D ρ).table m P a.ctx u K rs₂ σ') ∧
      (a.ctx ≠ 0 → σ'.Q a.ctx = none → ∃ u K rs₂ r₁ rs₃, Finished N ρ a.ctx u K (rs ++ [⟨a, σ.st, σ'.st⟩]) rs₂ r₁ rs₃) := by
    have keeps : σ'.st = σ.st ∨ (N.Gives ρ a.ctx σ.st σ'.st ∧ (∀ u K, a.ctx ≠ 0 → ρ a.ctx = some u → N.tasks u.fn = some K → lifeOf σ'.st.S a.ctx = some .done → ∃ h, K.Post u (N.crew ρ) h σ'.st)) → N.inv ρ σ'.st := by
      rintro (e | ⟨h₁, h₂⟩)
      · rw [e]; exact hi.inv
      · by_cases e : σ'.st = σ.st
        · rw [e]; exact hi.inv
        · exact hS.keeps ρ _ _ _ hi.inv (hop e) h₁ h₂
    by_cases hc : a.ctx = 0
    · obtain ⟨rs₁, rs₂, os, rfl, hbt, he⟩ := hi.entry
      obtain ⟨os', he', hg⟩ := he.own hE hdd hv h hc (hρ' 0) hi.boot
      refine ⟨keeps (hg.imp_right fun hg => ⟨by unfold Concert.Gives; rw [ite_eq_left hc]; exact hg.1, fun _ _ hn => absurd hc hn⟩), ?_, fun _ => ⟨rs₁, _, os', by rw [List.append_assoc], hbt, he'⟩, fun hn => absurd hc hn, fun hn => absurd hc hn⟩
      rcases hg with e | hg
      · rw [e]; exact hi.confined
      · exact hg.2
    · obtain ⟨u, K, rs₁, r₀, rs₂, rfl, hb, hsv⟩ := hi.tasks a.ctx hc (by rw [hqₐ]; nofun)
      have hcT : (D ρ).table.crew = N.crew ρ := hW
      rcases hsv.own hb.ctx hdd hv h rfl (hρ' _) with ⟨hst, hsv', hne, -⟩ | ⟨hdur, ⟨dm, o, hrec⟩, hrest⟩
      · refine ⟨keeps (.inl hst), by rw [hst]; exact hi.confined, fun e => absurd e hc, fun _ _ => ⟨u, K, rs₁, r₀, _, by simp, hb, hsv'⟩, fun _ e => absurd e hne⟩
      · rw [hcT] at hdur hrest
        have hown : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp a.ctx = true := by rw [hrec]; exact Rec.of_own
        have hlast := hdur.governs
        have hgv := hdur.gives ⟨a, σ.st, σ'.st⟩ (by rw [own_snoc, hown]; exact List.mem_append_right _ (.head _))
        rw [own_snoc, hown, hb.ctx] at hlast
        have hcf := (Crew.governed_last hlast).2
        have hG : N.Gives ρ a.ctx σ.st σ'.st := by
          unfold Concert.Gives; rw [ite_eq_right hc]
          intro u' K' h₁ h₂
          cases hb.cast.symm.trans h₁
          cases hb.hires.task.symm.trans h₂
          exact hgv
        rcases hrest with ⟨hne, hsv'⟩ | ⟨hnn, o', hrec', hpost⟩
        · refine ⟨keeps (.inr ⟨hG, fun _ _ _ _ _ hd => ?_⟩), hcf, fun e => absurd e hc, fun _ _ => ⟨u, K, rs₁, r₀, _, by simp, hb, hsv'⟩, fun _ e => absurd e hne⟩
          exact absurd ((hl' _).1 hne) (not_live_of_done hd)
        · refine ⟨keeps (.inr ⟨hG, fun u' K' _ h₁ h₂ _ => ?_⟩), hcf, fun e => absurd e hc, fun _ e => absurd hnn e, fun _ _ => ⟨u, K, rs₂, ⟨a, σ.st, σ'.st⟩, [], ⟨rs₁, r₀, by simp, hb⟩, ⟨o', hrec'⟩, hdur, hpost, nofun⟩⟩
          cases hb.cast.symm.trans h₁
          cases hb.hires.task.symm.trans h₂
          exact ⟨_, hpost⟩
  -- the interference of the step for another context
  have hR : ∀ c, c ≠ a.ctx → σ.st.S.Live c → (D ρ).rely c σ.st σ'.st := by
    intro c hc hlc
    rw [hjr]
    by_cases e : σ'.st = σ.st
    · exact .inl e
    · refine .inr ⟨hlc, hi.inv, hinv', hstaff', ?_, a.ctx, Ne.symm hc, hop e⟩
      refine hS.accords ρ a.ctx c _ _ (Ne.symm hc) hlc hi.inv hinv' (hop e) ?_
      by_cases h0 : a.ctx = 0
      · obtain ⟨rs₁, rs₂, os, rfl, hbt, he⟩ := hi.entry
        obtain ⟨-, -, hg⟩ := he.own hE hdd hv h h0 (hρ' 0) hi.boot
        unfold Concert.Gives; rw [ite_eq_left h0]
        exact (hg.resolve_left e).1
      · obtain ⟨u, K, rs₁, r₀, rs₂, rfl, hb, hsv⟩ := hi.tasks a.ctx h0 (by rw [hqₐ]; nofun)
        rcases hsv.own hb.ctx hdd hv h rfl (hρ' _) with ⟨hst, -⟩ | ⟨hdur, ⟨dm, o, hrec⟩, -⟩
        · exact absurd hst e
        · have hown : (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty).ownOp a.ctx = true := by rw [hrec]; exact Rec.of_own
          have hgv := hdur.gives ⟨a, σ.st, σ'.st⟩ (by rw [own_snoc, hown]; exact List.mem_append_right _ (.head _))
          unfold Concert.Gives; rw [ite_eq_right h0]
          intro u' K' h₁ h₂
          cases hb.cast.symm.trans h₁
          cases hb.hires.task.symm.trans h₂
          exact hgv
  have h0 : σ.st.S.Live 0 := live_zero hi.kernel
  have hactors : ∀ r ∈ rs ++ [⟨a, σ.st, σ'.st⟩], ∀ c, r.ownOp c = true → lifeOf σ'.st.S c ≠ none := by
    intro r hr c hc
    refine step_registered hEx h ?_
    rcases List.mem_append.1 hr with hr | hr
    · exact hi.actors r hr c hc
    · cases List.mem_singleton.1 hr
      have : c = a.ctx := by
        unfold Rec.ownOp at hc
        cases a with
        | op c' r => cases r with
          | core => exact (of_decide_eq_true hc).symm
          | ext x => exact x.elim
        | _ => cases hc
      rw [this]; exact hi.live.known hqₐ
  refine ⟨fun c hc hl => by have := hR c hc hl; rwa [hjr] at this, hl', hk', hids', hlib', hinv', hstaff', hconf', hactors, fun q hq hb => ?_, ?_, fun d hd hqd => ?_, fun d hdone => ?_⟩
  · -- the phase of the entry
    by_cases hc : a.ctx = 0
    · rw [hc] at hqₐ
      have hph := hi.boot _ hqₐ
      cases h with
      | @tau c q₀ q₁ hq₀ ht =>
        have hc : c = 0 := hc
        subst hc
        cases Option.some.inj (hqₐ.symm.trans hq₀)
        have : q = q₁ := by simpa [Config.next, CtlChange.apply, setAt] using hq.symm
        subst this
        rw [tauStep_phase ht] at hb; exact hph hb
      | @complete q₀ hq₀ hp =>
        have : q = { q₀ with phase := .completed } := by simpa [Config.next, CtlChange.apply, setAt] using hq.symm
        subst this; cases hb
      | failed => exact (by assumption : Empty).elim
      | @op c q₀ r o out hq₀ hr ho hout =>
        have hc : c = 0 := hc
        subst hc
        cases Option.some.inj (hqₐ.symm.trans hq₀)
        cases r with
        | ext x => exact x.elim
        | core dm =>
          have hself := (next_core hr hout (st := out.st)).symm.trans hq
          split at hself
          · cases hself
          · cases Option.some.inj hself
            exact hph (resume_body (.done _ _) hb)
    · rw [step_keeps hEx h hc (hi.live.known (Option.ne_none_iff_exists'.1 ((hi.live 0).2 h0)).choose_spec)] at hq
      exact hi.boot q hq hb
  · by_cases hc : a.ctx = 0
    · exact hentry hc
    · obtain ⟨rs₁, rs₂, os, rfl, hbt, he⟩ := hi.entry
      obtain ⟨os', he'⟩ := he.other hdd hv h hc (hR 0 (Ne.symm hc) h0) (hρ' 0)
      exact ⟨rs₁, _, os', by rw [List.append_assoc], hbt, he'⟩
  · by_cases hc : d = a.ctx
    · subst hc; exact htask hd hqd
    · rcases others_cases h hc with e | ⟨hla, hdc, -⟩
      · rw [e] at hqd
        obtain ⟨u, K, rs₁, r₀, rs₂, rfl, hb, hsv⟩ := hi.tasks d hd hqd
        exact ⟨u, K, rs₁, r₀, _, by simp, hb, hsv.other hb.ctx hdd hv h (Ne.symm hc) (hR d hc ((hi.live d).1 hqd)) (hρ' d)⟩
      · subst hdc
        obtain ⟨K, F, t, o, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hborn hla
        refine ⟨_, K, rs, ⟨a, σ.st, σ'.st⟩, [], rfl, ⟨?_, ?_, rfl, h₁, rfl, h₂, ?_⟩, h₄.starts h₃ (by show (D ρ).cast _ = _; rw [hjc]; exact h₁) h₂.boards h₂.pre h₅ hi.kernel h₆ h₇ rfl hl' hk' h₉⟩
        · rw [h₈]; rfl
        · rw [h₈]; exact Rec.of_own
        · intro r hr
          refine Bool.eq_false_iff.2 fun e => ?_
          rcases List.mem_append.1 hr with hr | hr
          · have := lifeOf_ne_none.1 (hi.actors r hr _ e); omega
          · cases List.mem_singleton.1 hr
            rw [h₈] at e
            have := lifeOf_ne_none.1 (hi.live.known hqₐ)
            have e : a.ctx = σ.st.S.C.length := of_decide_eq_true e
            omega
  · by_cases hdn : lifeOf σ.st.S d = some .done
    · obtain ⟨u, K, rs₂, r₁, rs₃, he⟩ := hi.ended d hdn
      refine ⟨u, K, rs₂, r₁, _, he.snoc ?_⟩
      have hc : a.ctx ≠ d := fun e => by rw [e] at hlive; exact not_live_of_done hdn hlive
      unfold Rec.ownOp; cases a with
      | op c r => cases r with
        | core => exact decide_eq_false hc
        | ext => rfl
      | _ => rfl
    · have hnl : ¬ σ'.st.S.Live d := not_live_of_done hdone
      have hqn : σ'.Q d = none := Classical.byContradiction fun hn => hnl ((hl' d).1 hn)
      have hl₀ : lifeOf σ.st.S d ≠ none := fun hn => by
        obtain ⟨rfl, hla⟩ := hnew d hn (by rw [hdone]; nofun)
        obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, h₉⟩ := hborn hla
        rw [h₉] at hqn; cases hqn
      have hlv := (live_or_done hl₀).resolve_right hdn
      by_cases hc : d = a.ctx
      · subst hc
        refine hend (fun e => ?_) hqn
        have := live_zero hk'
        rw [e] at hnl; exact hnl this
      · exfalso
        have := step_keeps hEx h (Ne.symm hc) hl₀
        rw [this] at hqn
        exact (hi.live d).2 hlv hqn

/-! ## From the start of the program (B1.6) -/

/-- **Each transition of each context keeps the joint invariant** (B7.1). -/
theorem concerted_step {D : Roster → Dom Θ Empty} (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)}
    {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : Concerted N (D ρ) m P ρ Out rs σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hρ : ∀ c, Enrolled ρ P c [(σ, a)]) : Concerted N (D ρ) m P ρ Out (rs ++ [⟨a, σ.st, σ'.st⟩]) σ' := (concerted_tolerated hS hE hi h hρ).2

/-- The preparation of the entry (B1.6), before its preparation of rank `n`: the initial context is the only one. -/
structure Preparing (D : Dom Θ Empty) (P : Program Θ Empty) (B : Nat → D.Fact) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) (n : Nat) (st : Shared) : Prop where
  control : σ = lone (booting n) st
  fact : D.γ (B n) 0 [.entered []] ⟨fun _ => none, none, st⟩
  rank : n ≤ P.prep.length
  alone : st.S.C.length = 1
  own : ∀ r ∈ rs, (∀ c, r.ownOp c = true → c = 0) ∧ ∀ d, ¬ r.Creates d

/-- The invariants of the initial state of a program (B1.6; S1 §47; S2 C20–C23). -/
theorem init_library (hP : InitContract P) : LibInv Θ.L P.initShared.kern := (init_inv hP.disjoint hP.statics Θ.L).2

/-- **Every prefix of every execution satisfies the joint invariant** (B7.1), once the code of the entry has started; before, the initial context prepares it alone. The history is that of the machine, from the initial configuration; no premise is on an interleaving, a progress or a success. -/
theorem concerted_run {D : Roster → Dom Θ Empty} (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) :
    ∀ (n : Nat) {h : Trail Θ} {σ : Config (Ctl Θ Empty)}, h.length = n → Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ) → (∀ c, Enrolled ρ P c h) →
      (∃ k st, Preparing (D ρ) P B (records h σ.st) σ k st) ∨ Concerted N (D ρ) m P ρ Out (records h σ.st) σ := by
  have hEx := Ext.empty_lawful (Θ := Θ) m
  have hP := (hS.accepted ρ).formed
  intro n
  induction n with
  | zero =>
    intro h σ hn hr _
    cases List.eq_nil_of_length_eq_zero hn
    cases hr
    exact .inl ⟨0, P.initShared, rfl, hE.boot, Nat.zero_le _, rfl, nofun⟩
  | succ n ih =>
    intro h σ hn hr hρ
    rcases List.eq_nil_or_concat h with rfl | ⟨h', ⟨σ₂, a⟩, rfl⟩
    · cases hn
    rw [List.concat_eq_append] at hr hn hρ ⊢
    obtain ⟨s₁, hr₁, hr₂⟩ := hr.split
    obtain ⟨rfl, hst⟩ : s₁ = .running σ₂ ∧ Step P (Ext.empty Θ) m σ₂ a (.running σ) := by
      cases hr₂ with
      | cons h h' => cases h'; exact ⟨rfl, h⟩
    rw [records_snoc]
    rcases ih (by simpa using hn) hr₁ (fun c => (hρ c).left) with ⟨k, st, rfl, hp, hk, hC, how⟩ | hi
    · -- the preparation
      have hci := init_contentInv hP
      have hk₁ : KInvCA (lone (booting k : Ctl Θ Empty) st).st.S := run_kInvCA hEx hP.disjoint hr₁ hci.1.kernel
      have hids₁ : IdsBound (lone (booting k : Ctl Θ Empty) st).st.S := (run_idsBound hP hr₁).2
      have hk' : KInvCA σ.st.S := run_kInvCA hEx hP.disjoint hr hci.1.kernel
      have hids' : IdsBound σ.st.S := (run_idsBound hP hr).2
      have hlib' : LibInv Θ.L σ.st.kern := (trace_inv hP.disjoint (run_public hEx hr rfl _ (.inl rfl)).restricted hci.1.kernel (init_library hP)).2
      have hlv : ControlLive σ := controlLive_run hEx hci.2 hr
      rcases lone_step (q := booting k) (by nofun) (fun _ h => by simp only [request, booting] at h; split at h <;> cases h <;> trivial) hst with ⟨_, ht, -⟩ | ⟨r, o, w, st', hreq, hs, rfl⟩
      · simp [tauStep, booting, Phase.User] at ht
      · have how' : ∀ r' ∈ records h' (lone (booting k : Ctl Θ Empty) st).st ++ [⟨a, (lone (booting k : Ctl Θ Empty) st).st, st'⟩], (∀ c, r'.ownOp c = true → c = 0) ∧ ∀ d, ¬ r'.Creates d := by
          intro r' hr'
          rcases List.mem_append.1 hr' with hr' | hr'
          · exact how r' hr'
          · cases List.mem_singleton.1 hr'
            rcases step_operation hst with ⟨-, hno, -⟩ | ⟨q, dm, o', w', hq, hr, -, -, hrec, -⟩
            · refine ⟨fun c hc => (Bool.false_ne_true ((hno c).symm.trans hc)).elim, fun d hd => ?_⟩
              cases a with
              | op c r => cases r with
                | core => have := hno c; simp [Rec.ownOp] at this
                | ext x => exact x.elim
              | _ => exact hd
            · obtain ⟨hc0, rfl⟩ := lone_own hq
              have hrec : (⟨a, (lone (booting k : Ctl Θ Empty) st).st, st'⟩ : Rec Θ Empty) = Rec.of a.ctx dm o' (lone (booting k : Ctl Θ Empty) st).st st' := hrec
              rw [hrec]
              refine ⟨fun c hc => by rw [← hc0]; exact (of_decide_eq_true hc).symm, fun d hd => ?_⟩
              simp only [request, booting] at hr
              split at hr <;> cases hr <;> cases hd
        by_cases hlt : k < P.prep.length
        · obtain ⟨⟨src, rg, md⟩, hget⟩ : ∃ x, P.prep[k]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
          have : r = .bootDerive src rg md := by simp [request, booting, hget] at hreq; exact hreq.symm
          subst this
          have hres : resumeDone P (booting k) w.1 w.2 = booting (k + 1) := by simp [resumeDone, booting, hlt]
          exact .inl ⟨k + 1, st', by rw [hres], (hE.prep k src rg md hget _ hp).2 o w st' hs, hlt, (succ_contexts hs nofun).trans hC, how'⟩
        · obtain rfl : k = P.prep.length := by omega
          have : r = .bootEnter P.params P.locals := by simp [request, booting] at hreq; exact hreq.symm
          subst this
          have hres : resumeDone P (booting P.prep.length) w.1 w.2 = ⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ := by simp [resumeDone, booting]
          rw [hres] at hlv ⊢
          obtain ⟨hA, hinv, hcf⟩ := (hE.starts _ hp).2 o w st' hs
          have hC' : st'.S.C.length = 1 := (succ_contexts hs nofun).trans hC
          have none₀ : ∀ d, d ≠ 0 → lifeOf st'.S d = none := fun d hd => Classical.byContradiction fun hn => by have := lifeOf_ne_none.1 hn; omega
          have own₀ : ∀ {d q}, (lone (⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ : Ctl Θ Empty) st').Q d = some q → d = 0 ∧ q = ⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ := lone_own
          refine .inr ⟨hlv, hk', hids', hlib', hinv, fun d hd hl => absurd (none₀ d hd) hl, hcf, fun r hr c hc => ?_, fun q hq => by rw [(own₀ hq).2]; nofun, ⟨_, [], [], (List.append_nil _).symm, fun r hr => (how' r hr).2, ?_⟩, fun d hd hq => ?_, fun d hd => ?_⟩
          · cases (how' r hr).1 c hc
            exact lifeOf_ne_none.2 (by show 0 < st'.S.C.length; omega)
          · refine ⟨⟨(D ρ).follows, fun _ _ h => h, ⟨hlv, hk', ?_, fun q hq => .inl ?_⟩, .nil, ⟨_, resulting_start fun q hq => by rw [(own₀ hq).2]⟩⟩, fun q hq hd => ?_, nofun, Crew.governed_nil⟩
            · exact lifeOf_ne_none.2 (by show 0 < st'.S.C.length; omega)
            · obtain ⟨-, rfl⟩ := own₀ hq
              refine ⟨trivial, .entry rfl ?_⟩
              unfold HoldsAt
              exact ⟨A, Out, O, hE.derived, hE.settled, hA, .refl _⟩
            · obtain ⟨-, rfl⟩ := own₀ hq; cases hd
          · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hq
            exact absurd (own₀ hq).1 hd
          · by_cases h0 : d = 0
            · subst h0; exact absurd (live_zero hk') (not_live_of_done hd)
            · rw [show lifeOf (lone (⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ : Ctl Θ Empty) st').st.S d = none from none₀ d h0] at hd; cases hd
    · exact .inr (concerted_step hS hE hi hst fun c => (hρ c).right)

end Ern.ControlFlow
