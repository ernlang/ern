import Ern.ControlFlow.Composed
import Ern.ControlFlow.Outcomes
import Ern.ControlFlow.Callable

/-!
# The calls and the ends of an accepted program with several contexts (B4.3, B4.7, B5.6–7, B6.7, B7.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.3, B4.6.1, B4.7.2, B5.6.4, B5.7.1, B5.9.1, B6.7.1–3, B6.8, B6.12.4, B7.1. What a program with one context gives at each resumption holds in each context, on the actual operations of the invocation and under the interference that the terms allow, whatever the interleaving. No theorem has a premise
on the behavior of another context.

* `Follower.resumes`: the end of a call, for the entry and for the code of a created context; `concurrent_follower`: each live context has such a follower;
* `concurrent_resumes`: the relation of the outcome; `concurrent_covered`: the bound; `concurrent_relinquished`: T1; `concurrent_restores`: the use contract of a callable; `concurrent_selects`, `concurrent_invokes`: the calls;
* `concurrent_ends`, `concurrent_ends_nothing_due`: each end is admissible; `concurrent_exhausted`: the exhaustion of a stack.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {m : Mach} {P : Program Θ Empty}

section
variable {T : Table Θ Empty} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {rs : List (Rec Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {os : List (OpenCall Θ)}

/-- **The end of a call in a context of a program** (B4.3; B4.6.1, step 5; B5.1.1), nested calls included: its contract gives the relation of the actual outcome, on the actual operations of the invocation, and the caller goes on with what it had suspended. -/
theorem Follower.resumes (hf : Follower T m c D₀ Out₀ rs σ os) (hdd : DDSound Θ.ks.toK) (hv : TableOK T m P) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) :
    ∃ (e : Engaged Θ Empty) (h' : Past Θ Empty) (os' : List (OpenCall Θ)) (q q' : Ctl Θ Empty) (I : Invocation) (k : List (Kont Θ Empty)), σ.Q c = some q ∧ σ'.Q c = some q' ∧ os = (e, h') :: os' ∧
      Modular T P c rs σ q ((e, h') :: os') ∧ q.kont = .frame I :: k ∧ I.frame = e.frame ∧ T.pacts I.fn = some e.pact ∧
      q' = { q with env := I.env, pay := I.pay, kont := k } ∧ ∃ i, e.Gives σ'.st i ∧ e.Post T.crew i (h' ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st := by
  obtain ⟨os', hi', ht'⟩ := modular_step_at hdd hf.follows hf.rely hv (.inr ⟨_, rfl⟩) hf.holding hs (fun h => absurd rfl h) (List.forall_mem_cons.2 ⟨fun _ hl => hl.elim, nofun⟩)
  cases hs with
  | @op _ q _ _ out hq hreq ho hout =>
    obtain ⟨w, hsu, hw, hlb, hfr, hrt⟩ := id hout
    rcases hf.holding.stands q hq with ⟨hu, hg⟩ | ⟨h | h | h, -⟩
    · have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := by
        rintro ⟨h₁, h₂, h₃⟩
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
        exact (epilogue_not_call P).2 (Req.core.inj (Option.some.inj hreq))
      obtain ⟨I, k, hcur, hk, -, hb⟩ := (resume_frames hu hreq hx).1 _ rfl σ.st.S o
      have hres : (σ.next c ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q c = some { q with env := I.env, pay := I.pay, kont := k } := by
        rw [← hb]; exact next_core hreq hout
      cases ht' with
      | other h => simp [Rec.ownOp] at h
      | @own d' o' _ hrec hturn =>
        have hac := congrArg Rec.act hrec
        injection hac with h₁ h₂ h₃
        injection h₂ with h₂
        subst h₂; subst h₃
        have hrec' : (⟨.op c (.core .exit) o out.lbls ((P.brings q σ.st.S out).map Prod.fst), σ.st, out.st⟩ : Rec Θ Empty) = Rec.of c .exit o σ.st out.st := hrec
        cases hturn with
        | stays _ h => exact absurd rfl h
        | opens _ _ h => cases h
        | @closes e h' os₁ i hos _ hgives hpost =>
          subst hos
          have hfr := stands_frames hg
          unfold Ctl.calls at hfr
          rw [hk] at hfr
          refine ⟨e, h', os₁, q, _, I, k, hq, hres, rfl, holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu, hk, (List.cons.inj hfr).1.symm, (by have := stands_named hg; rw [hk] at this; exact this.1.2.1), rfl, ?_⟩
          have := hrec' ▸ hpost; exact ⟨i, hgives, this⟩
    · simp [request, h] at hreq
    · simp [request, h] at hreq
    · cases (delivered_ask h hreq).2.2

end

section
variable {N : Concert Θ Empty} {D : Roster → Dom Θ Empty} {σ σ' : Config (Ctl Θ Empty)} {h : Trail Θ} {c : Nat} {q : Ctl Θ Empty}

/-- **Each context whose code is open has a derivation of its rest** (B7.1), on its actual operations since the start of its code: the entry by the terms, a created context by the verification of its function. -/
theorem concurrent_follower (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) :
    ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (D₀ : Dom Θ Empty) (Out₀ : Outs D₀) (os : List (OpenCall Θ)), (∀ c, Enrolled ρ P c h) ∧ records h σ.st = rs₁ ++ rs ∧ TableOK (D ρ).table m P ∧ Follower (D ρ).table m c D₀ Out₀ rs σ os := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
  have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
  rcases hi with ⟨k, st, hp⟩ | hi
  · obtain ⟨rfl, -, -, -, -⟩ := hp
    obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
  · by_cases hc : c = 0
    · subst hc
      obtain ⟨rs₁, rs₂, os, he, -, hf⟩ := hi.entry
      exact ⟨ρ, rs₁, rs₂, _, _, os, hρ, he, hv, hf.follower⟩
    · obtain ⟨u, K, rs₁, r₀, rs₂, he, -, ⟨F, Dₑ, A', Out', O', os, -, -, hf, -⟩, -⟩ := hi.tasks c hc (by rw [hq]; nofun)
      exact ⟨ρ, rs₁ ++ [r₀], rs₂, _, _, os, hρ, by rw [he]; simp, hv, hf⟩

/-- The control that asks for the O7 of a call is in its code. -/
theorem exit_user {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) (hq : σ.Q c = some q) : q.phase.User := by
  cases hs with
  | @op _ q' _ _ out hq' hreq ho hout =>
    cases hq.symm.trans hq'
    cases hp : q.phase with
    | entry | body => trivial
    | delivered => cases (delivered_ask hp hreq).2.2
    | prep n =>
      simp only [request, hp] at hreq
      split at hreq <;> cases hreq
    | _ => simp [request, hp] at hreq

/-- **Each resumption has the relation of its outcome** (B4.3; B4.6.1, step 5; B4.7.2; B5.1.1; B7.1), in each context of an accepted program and at each depth: when the O7 of a call succeeds, the state after it gives an outcome of its contract, whose relation holds between the state before its O6 and this one, on its actual operations; between two of
them there is nothing but the interference that the terms allow; and the caller goes on with what it had suspended. -/
theorem concurrent_resumes (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) :
    ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (e : Engaged Θ Empty) (h' : Past Θ Empty) (os : List (OpenCall Θ)) (q : Ctl Θ Empty) (I : Invocation) (k : List (Kont Θ Empty)) (i : Reply), (∀ c, Enrolled ρ P c h) ∧ records h σ.st = rs₁ ++ rs ∧ σ.Q c = some q ∧
      Modular (D ρ).table P c rs σ q ((e, h') :: os) ∧ q.kont = .frame I :: k ∧ I.frame = e.frame ∧ (D ρ).pacts I.fn = some e.pact ∧ σ'.Q c = some { q with env := I.env, pay := I.pay, kont := k } ∧
      e.Gives σ'.st i ∧ e.Post (D ρ).crew i (h' ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧ Paced ((D ρ).rely c) e.st (h' ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st := by
  obtain ⟨q, hq⟩ : ∃ q, σ.Q c = some q := step_acts hs
  obtain ⟨ρ, rs₁, rs, D₀, Out₀, os, hρ, he, hv, hf⟩ := concurrent_follower hS hr hq (exit_user hs hq)
  obtain ⟨e, h', os', q₁, q', I, k, g₁, g₂, rfl, g₃, g₄, g₅, g₆, rfl, i, g₇, g₈⟩ := hf.resumes (hS.accepted ρ).formed.disjoint hv hs
  exact ⟨ρ, rs₁, rs, e, h', os', q₁, I, k, i, hρ, he, g₁, g₃, g₄, g₅, g₆, g₂, g₇, g₈, have ⟨_, hsu⟩ := step_succ hs; (g₃.paced _ (.head _)).op hsu⟩

/-- **The bound at each resumption** (B4.7.2; B6.9.4; B7.1; B7.9–12), in each context of an accepted program: the bound that the contract declares for the actual outcome covers what the operations of the call have left to every survivor, and contains what the tasks that it has launched can leave. What another context has made between two of them is not
imputed to the call: the terms tolerate it. -/
theorem concurrent_covered (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ'))
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) :
    ∃ (ρ : Roster) (K : Pact Θ Empty) (lam : K.Param) (t : Entering) (st : Shared) (past : Past Θ Empty) (i : Reply), (∀ c, Enrolled ρ P c h) ∧ (D ρ).pacts I.fn = some K ∧ st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o₀ : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs' ∧
        past = (Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs').filter (·.ownOp c)) ∧
      K.sig.Gives t σ'.st i ∧ K.post lam c t st i (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧ K.Settles (D ρ).crew lam c t st i (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧
      Paced ((D ρ).rely c) st (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st := by
  obtain ⟨ρ, rs₁, rs₀, e, h', os, q₁, I₁, k₁, i, hρ, hrec, hq₁, hm, hk₁, hf, hp, -, hgives, hpost, hpc⟩ := concurrent_resumes hS hr hs
  cases Option.some.inj (hq.symm.trans hq₁)
  rw [hk] at hk₁; cases hk₁
  have hn := hm.contracts
  rw [hk] at hn
  obtain ⟨-, -, hced⟩ := hn.1
  obtain ⟨rs, r₀, rs', hrs, ⟨F, o₀, hr₀⟩, hctx, hadm, hh⟩ := hm.actual _ (.head _)
  obtain ⟨pact, lam, ctx, args, st⟩ := e
  simp only at hp hctx hced hf hr₀ hh hpc
  subst hctx
  rw [hr₀] at hrs hh
  exact ⟨ρ, pact, lam, args, st, h', i, hρ, hp, hf.symm, hced.symm, hadm, ⟨F, o₀, r₀.post, rs₁ ++ rs, rs', by rw [hrec, hrs, List.append_assoc]; rfl, hh⟩, hgives, hpost.1, hpost.2, hpc⟩

/-- **T1 at each resumption** (B5.6.4; B6.8.3; B4.7.2; B7.1), in each context of an accepted program: the receiver of a consuming call is relinquished, each of its initial duties has its actual course, discharged by its resource, delivered in the charge, or handed to a launched context that declares it; and no step of another context has touched them. -/
theorem concurrent_relinquished (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ'))
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) (hself : ∀ ρ K, (D ρ).pacts I.fn = some K → K.sig.endSelf = true) :
    ∃ (ρ : Roster) (K : Pact Θ Empty) (lam : K.Param) (t : Entering) (st : Shared) (past : Past Θ Empty) (r : Nat) (i : Reply), (∀ c, Enrolled ρ P c h) ∧ (D ρ).pacts I.fn = some K ∧ st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o₀ : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs' ∧
        past = (Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs').filter (·.ownOp c)) ∧
      t.receiver = some r ∧ K.sig.Gives t σ'.st i ∧ CoversOwn Θ (K.bound i lam c t st) st (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧
      Relinquished (K.bound i lam c t st) K.sig t r st i (past ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧ Stationary Θ st r (past ++ [Rec.of c .exit o σ.st σ'.st]) := by
  obtain ⟨ρ, K, lam, t, st, past, i, hρ, hK, g₁, g₂, g₃, g₄, g₅, -, g₇, -⟩ := concurrent_covered hS hr hs hq hk
  obtain ⟨r, h₁, h₂, h₃⟩ := g₇.ends (hself ρ K hK)
  exact ⟨ρ, K, lam, t, st, past, r, i, hρ, hK, g₁, g₂, g₃, g₄, h₁, g₅, g₇.covers, h₂, h₃⟩

/-- **Without a permission a call retains nothing by its own effects** (B6.9.4; B4.7.2; B7.1), in each context: each dependence that a surviving place bears was borne there before the call, or no operation of the call has made it. -/
theorem concurrent_retains_nothing (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ'))
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) (hB : ∀ ρ K, (D ρ).pacts I.fn = some K → ∀ i lam t st s x, K.sig.Gives t σ'.st i → ¬ K.bound i lam c t st s x) :
    ∃ (st : Shared) (past : Past Θ Empty), st.S.nF = I.frame ∧ ∀ q r x, Outlives st σ'.st (.place q) → Belongs σ'.st.S q r → OwnDep Θ σ'.st r x →
      (Seat Θ st q r x ∧ ∀ a, x = .anchor a → σ'.st.S.flat.Active a) ∨ Untouched Θ st q r (past ++ [Rec.of c .exit o σ.st σ'.st]) x := by
  obtain ⟨ρ, K, lam, t, st, past, i, -, hK, g₁, -, -, -, g₅, -, g₇, -⟩ := concurrent_covered hS hr hs hq hk
  refine ⟨st, past, g₁, fun q r x h₁ h₂ h₃ => ?_⟩
  rcases g₇.covers.place q r x h₁ h₂ h₃ with h | h | ⟨u, -, -, x', -, h⟩
  · exact .inl h
  · exact .inr h
  · exact absurd h (hB ρ K hK i lam t st _ _ g₅)

/-- **Each return of a callable leaves its environment whole, with what a next use asks** (B6.7.1; B7.1), in each context of an accepted program. -/
theorem concurrent_restores (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ'))
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {C : Callable Θ Empty} (hK : ∀ ρ, (D ρ).pacts I.fn = some C.contract) (hcs : C.sig.consumes = false) :
    ∃ (t : Entering) (st : Shared) (e : Nat) (i : Reply), st.S.nF = I.frame ∧ t.ceded C.sig = I.ceded ∧ Admits (Θ := Θ) C.sig c t st ∧ t.receiver = some e ∧ C.sig.Gives t σ'.st i ∧ C.env.Whole Θ σ'.st e ∧ C.ContractUse σ'.st e := by
  obtain ⟨ρ, K, lam, t, st, past, i, -, hK', g₁, g₂, g₃, -, g₅, g₆, -⟩ := concurrent_covered hS hr hs hq hk
  cases (hK ρ).symm.trans hK'
  obtain ⟨p, h₁, h₂, h₃⟩ := g₆.2 hcs
  exact ⟨t, st, p, i, g₁, g₂, g₃, h₁, g₅, h₂, h₃⟩

/-- **Each call that a context reaches has found its function** (B6.12.4; B6.14.1; B7.1), with its contract, its precondition and an association that hold in the state of use, whatever the others have done. -/
theorem concurrent_selects (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) {cl : Call} (hc : q.cur = .run (.call cl)) :
    ∃ ρ : Roster, (∀ c, Enrolled ρ P c h) ∧ Selected (D ρ).table m P c q σ.st cl := by
  obtain ⟨ρ, rs₁, rs, D₀, Out₀, os, hρ, -, hv, hf⟩ := concurrent_follower hS hr hq hu
  exact ⟨ρ, hρ, stands_selects hf.follows hv (((hf.holding.stands q hq).resolve_right fun h => by rcases h.1 with h | h | h <;> rw [h] at hu <;> exact hu).2) hc⟩

/-- **Every end that a context asks for is admissible on what it ends** (B2.3.2; B5.6.4; B7.1; B7.11), in the state where it is pending, the C7 of a created context included. -/
theorem concurrent_ends (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hq : σ.Q c = some q) {d : Demand Θ} (hd : request P q = some (.core d)) :
    match d with
      | .endV p => EndsOK c d σ.st (.endV p)
      | .free p _ => EndsOK c d σ.st (.free p)
      | .bootExit | .exit | .finish => EndsOK c d σ.st .exit
      | .release x => Θ.EndAdmissible ⟨c, σ.st⟩ (carrier σ.st x) (.release x)
      | _ => True := by
  have hl := ((concurrent_safe hS hr).2 q d hq hd).1.2.2
  cases d <;> first | trivial | exact hl

/-- **No passive end abandons a duty** (B6.8.4; B2.3.2; B7.11), at each O12, O13, O7 and C7 of each context. -/
theorem concurrent_ends_nothing_due (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hq : σ.Q c = some q) {d : Demand Θ} (hd : request P q = some (.core d)) {k : Boundary} (hk : d.boundary = some k)
    {r : Nat} (hl : r < σ.st.S.P.length) (he : Ended σ.st.S c d r) : Θ.EndAdmissible ⟨c, σ.st⟩ (partAt σ.st r) k ∧ (EvenEnds Θ → ¬ Owing Θ σ.st r) := by
  have h := concurrent_ends hS hr hq hd
  have key : Θ.EndAdmissible ⟨c, σ.st⟩ (partAt σ.st r) k := by
    cases d <;> cases hk <;> exact h r (List.mem_range.2 hl) he
  exact ⟨key, fun hev ⟨_, c', k', hn⟩ => hn (hev _ _ _ _ _ _ (by cases d <;> cases hk <;> trivial) key)⟩

/-- **The exhaustion of a stack in an accepted program** (B4.3; B5.7.1; B7.1), in any context: it happens at a call, before its O6, which is legal; the configuration is kept, with the open invocations of each context as they are; each of them permits it, and no contract is asked for it. -/
theorem concurrent_exhausted (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hs : Step P (Ext.empty Θ) m σ (.exhausted c) (.stopped σ')) :
    σ' = σ ∧ ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (q : Ctl Θ Empty) (os : List (OpenCall Θ)) (cl : Call) (F : Func Θ Empty) (t : Entering), (∀ c, Enrolled ρ P c h) ∧ records h σ.st = rs₁ ++ rs ∧ σ.Q c = some q ∧ q.cur = .run (.call cl) ∧ P.entering q.env cl = some (F, t) ∧
      Legal c (.enter (t.ceded F.sig) F.frame : Demand Θ) σ.st ∧ Modular (D ρ).table P c rs σ q os ∧ (∀ x ∈ os, x.1.Halts x.2 .exhausted) ∧ os.map (·.1.frame) = q.calls := by
  cases hs with
  | @exhausted _ q ps s hq hreq hl =>
    obtain ⟨hu, cl, F, t, hc, hen, rfl, rfl⟩ := enter_call hreq
    obtain ⟨ρ, rs₁, rs, D₀, Out₀, os, hρ, he, hv, hf⟩ := concurrent_follower hS hr hq hu
    have hm := holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu
    exact ⟨rfl, ρ, rs₁, rs, q, os, cl, F, t, hρ, he, hq, hc, hen, hl, hm, exhaustion_permitted os, hm.frames⟩

end

end Ern.ControlFlow
