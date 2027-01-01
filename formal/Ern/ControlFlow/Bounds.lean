import Ern.ControlFlow.Accepted

/-!
# The bound of the dependencies of an outcome (B4.7.2; B6.9.4; S1 §64, §79)

* `Dependence` (`Contract`): what a survivor of a call can depend on: an authority that it holds, one of its origins, a leaf that such an authority covers, directly or through a storage that it
  owns, a storage that it owns, an explicit anchor, a duty, a pin, and the frame that a context has as its parent. They are kept apart. A duty is what the termination contract
  refuses to abandon (B2.3.2; B3.12.1, rank 8, `B2-R08 / EX-22`, applied to B4 by B4.12), and not a pin (S1 §74), which is an obligation of the kernel;
* `Outlives`, `OwnDep` (`Residue`): the survivors of a call, and the actual dependences of a place. They read the states, not a declaration;
* `Pact.bound`, `Covers` (`Contract`, `Residue`): what a contract declares for an outcome, none if it declares nothing, and that it covers each actual dependence that is new;
* `Pact.bounded`: a contract with another bound for each outcome. `modular_covered`: with a verified implementation, every resumption is covered; `modular_exposed`: what it says of the destination and of the places that the operands designate;
* `verified_larger`: a larger bound, with alternatives for instance, asks the function for nothing more, and changes neither its plan nor a state.

The general inference of a bound is not here: a bound is given with the contract.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The contract `K` with the bound `B` for each outcome (B4.3, "Outcome relations"; B4.7.2). The relation on the prefixes and the stops are those of `K`: an omission in the bound of a return is
another defect than an undeclared effect on a prefix. -/
def Pact.bounded (K : Pact Θ X) (B : Reply → K.Param → Nat → Entering → Shared → Allowance) : Pact Θ X := { K with bound := B }

theorem Covers.larger {B B' : Allowance} {st st' : Shared} (h : Covers Θ B st st') (hB : ∀ s x, B s x → B' s x) : Covers Θ B' st st' :=
  ⟨fun q r x h₁ h₂ h₃ => (h.place q r x h₁ h₂ h₃).imp_right fun ⟨u, g₁, g₂, x', g₃, g₄⟩ => ⟨u, g₁, g₂, x', g₃, hB _ _ g₄⟩, fun d x h₁ h₂ => (h.context d x h₁ h₂).imp_right (hB _ _)⟩

theorem Relinquished.larger {B B' : Allowance} {g : Sig} {t : Entering} {p : Nat} {st st' : Shared} {i : Reply} {h : Past Θ X} (hr : Relinquished B g t p st i h st') (hB : ∀ s x, B s x → B' s x) : Relinquished B' g t p st i h st' :=
  ⟨hr.consumed, fun r h₁ h₂ => (hr.settled r h₁ h₂).imp (fun ⟨o, g₁, g₂⟩ => ⟨o, g₁, fun q hq => let ⟨s, k₁, k₂, k₃, k₄⟩ := g₂ q hq; ⟨s, k₁, k₂, k₃, hB _ _ k₄⟩⟩) fun ⟨d, q, g₁, g₂⟩ => ⟨d, q, g₁, hB _ _ g₂⟩, hr.returned⟩

theorem CoversOwn.larger {B B' : Allowance} {st st' : Shared} {h : Past Θ X} (hc : CoversOwn Θ B st h st') (hB : ∀ s x, B s x → B' s x) : CoversOwn Θ B' st h st' :=
  ⟨fun q r x h₁ h₂ h₃ => (hc.place q r x h₁ h₂ h₃).imp_right fun h => h.imp_right fun ⟨u, g₁, g₂, x', g₃, g₄⟩ => ⟨u, g₁, g₂, x', g₃, hB _ _ g₄⟩, fun d x h₁ h₂ h₃ => hB _ _ (hc.context d x h₁ h₂ h₃)⟩

/-- A larger bound asks for nothing more of an outcome (B4.7.2; B5.6.4). -/
theorem Pact.Settles.larger {W : Crew Θ X} {K : Pact Θ X} {B : Reply → K.Param → Nat → Entering → Shared → Allowance} {lam : K.Param} {c : Nat} {t : Entering} {st st' : Shared} {i : Reply} {h : Past Θ X} (hs : K.Settles W lam c t st i h st')
    (hB : ∀ s x, K.bound i lam c t st s x → B i lam c t st s x) : (K.bounded B).Settles W lam c t st i h st' :=
  ⟨hs.covers.larger hB, fun he => let ⟨p, hp, hr, hs⟩ := hs.ends he; ⟨p, hp, hr.larger hB, hs⟩, fun d u K hd s x h₁ h₂ => hB _ _ (hs.declares d u K hd s x h₁ h₂)⟩

/-- A function verified against a contract is verified against another one with the same signature, precondition, prefixes and stops, whose outcomes ask for less (B4.3): its derivation is the same. -/
theorem Verified.outcomes {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {Q : K.Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop}
    {B : Reply → K.Param → Nat → Entering → Shared → Allowance} (h : Verified T E m K F)
    (hQ : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → K.Settles T.crew lam c t st i h st' → Q lam c t st i h st' ∧ (K.bounded B).Settles T.crew lam c t st i h st') : Verified T E m { K with post := Q, bound := B } F := by
  refine ⟨h.sig, h.formed, h.sited, h.channeled, fun c lam t st h₁ h₂ h₀ h₃ => ?_⟩
  obtain ⟨D, A, Out, O, hi⟩ := h.implements c lam t st h₁ h₂ h₀ h₃
  have leaves : ∀ {hist : Past Θ X} {st₁ : Shared}, (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves T.crew hist st₁ → (⟨{ K with post := Q, bound := B }, lam, c, t, st⟩ : Engaged Θ X).Leaves T.crew hist st₁ :=
    fun h => ⟨h.1, fun o w st' hs => let ⟨i, hg, hp⟩ := h.2 o w st' hs; ⟨i, hg, hQ _ _ _ _ h₂ _ _ _ hp.1 hp.2⟩⟩
  have ends : ∀ (dl : Option Delivery) (hist : Past Θ X) (pt : Point),
      (match dl with
        | none => (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves T.crew hist pt.st
        | some v => Legal c (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D c M ∧
            (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ c (v.demand : Demand Θ) pt.st o w st' → D.γ M c [.entered (hist ++ [Rec.of c v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
            ∀ h' pt', D.γ M c [.entered h'] pt' → Paced (T.rely c) st h' pt'.st → (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves T.crew h' pt'.st) →
      match dl with
        | none => (⟨{ K with post := Q, bound := B }, lam, c, t, st⟩ : Engaged Θ X).Leaves T.crew hist pt.st
        | some v => Legal c (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D c M ∧
            (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ c (v.demand : Demand Θ) pt.st o w st' → D.γ M c [.entered (hist ++ [Rec.of c v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
            ∀ h' pt', D.γ M c [.entered h'] pt' → Paced (T.rely c) st h' pt'.st → (⟨{ K with post := Q, bound := B }, lam, c, t, st⟩ : Engaged Θ X).Leaves T.crew h' pt'.st := by
    intro dl hist pt
    cases dl with
    | none => exact leaves
    | some v => exact fun ⟨g₁, M, g₂, g₃, g₄⟩ => ⟨g₁, M, g₂, g₃, fun h' pt' hp' hpc => leaves (g₄ h' pt' hp' hpc)⟩
  exact ⟨D, A, Out, O, hi.pacts, hi.rely, hi.derived, hi.settled, hi.closed, hi.arrives, hi.owes, hi.during, hi.halts, hi.answers, hi.guard, fun B₁ hB₁ hist pt hp hpc => ends _ hist pt (hi.ends B₁ hB₁ hist pt hp hpc)⟩

/-- A function verified against a contract is verified against a weaker relation of the outcomes (B4.3), with the same bound. -/
theorem Verified.weaker {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {Q : K.Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop}
    (h : Verified T E m K F) (hQ : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → Q lam c t st i h st') : Verified T E m { K with post := Q } F :=
  h.outcomes (B := K.bound) fun lam c t st hp i h st' h₁ h₂ => ⟨hQ lam c t st hp i h st' h₁, h₂⟩

/-- A function whose outcomes are covered by the bound is verified against the contract with this bound (B4.7.2). For an `end self` receiver, whose duties are declared by the bound of the contract (B5.6.4), the new bound contains this one; and so it does if the table has tasks, whose effects it declares (B7.1). -/
theorem Verified.bounded {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {B : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (h : Verified T E m K F) (hB : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → CoversOwn Θ (B i lam c t st) st h st')
    (hs : (K.sig.endSelf = true ∨ ∃ f, T.tasks f ≠ none) → ∀ i lam c t st s x, K.bound i lam c t st s x → B i lam c t st s x) : Verified T E m (K.bounded B) F :=
  h.outcomes (Q := K.post) fun lam c t st hp i h st' h₁ h₂ => ⟨h₁, hB lam c t st hp i h st' h₁, fun he => let ⟨p, hp, hr, hk⟩ := h₂.ends he; ⟨p, hp, hr.larger (hs (.inl he) _ _ _ _ _), hk⟩,
    fun d u K' hd s x h₃ h₄ => hs (.inr ⟨u.fn, by rw [show T.tasks u.fn = some K' from hd.2.2]; nofun⟩) _ _ _ _ _ _ _ (h₂.declares d u K' hd s x h₃ h₄)⟩

/-- **A larger bound asks for nothing more** (B4.7.2, "Alternative sources in a bound create neither simultaneous authorities nor fictitious O5 requests"): the same function, with the same plan and the same
derivation, is verified against it. -/
theorem verified_larger {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {B B' : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (hB : ∀ i lam c t st s x, B i lam c t st s x → B' i lam c t st s x) (h : Verified T E m (K.bounded B) F) : Verified T E m (K.bounded B') F :=
  h.outcomes (K := K.bounded B) (Q := K.post) fun lam c t st _ i _ _ h₁ h₂ => ⟨h₁, h₂.larger (K := K.bounded B) (hB i lam c t st)⟩

section
variable {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty}

/-- The transition of an operation is the success of its request. -/
theorem step_succ {σ σ' : Config (Ctl Θ Empty)} {d : Demand Θ} {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core d) o ls n) (.running σ')) : ∃ w, Succ c d σ.st o w σ'.st := by
  cases hs with
  | op _ _ _ hout => obtain ⟨w, h, -⟩ := hout; exact ⟨w, h⟩

/-- **The coverage at every resumption** (B4.7.2; B5.1.1; B6.9.4; B7.1; B7.9–12; B4-O12): when the O7 of a call succeeds in a judged program, the bound that the contract of its function declares for the actual outcome covers what the operations of the call have left to every survivor, in the state
where the caller resumes, and it contains what the tasks that the call has launched can leave. The operations are the actual ones, those of the nested calls included, and the interference of the table separates them. No bound is a premise: a contract without one permits no retention. The state `st`
before the call is the actual one: the history has the record of the O6 of this invocation, from `st`, which creates its frame and yields the authorities of `t`. The operands `t` are related to those of the site by these authorities, whose places satisfied the public condition of the O6. -/
theorem modular_covered (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      ∃ (F : Func Θ Empty) (o₀ : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs' ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ K.Settles D₀.crew lam c t st i ((Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs').filter (·.ownOp c) ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧
        Paced (D₀.rely c) st ((Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁ :: rs').filter (·.ownOp c) ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st := by
  obtain ⟨e, h', os, q₁, q', I₁, k₁, hq₁, -, hm, hk₁, hf, hp, -, ⟨i, hgives, hpost⟩, -⟩ := modular_resumes hdd h₀ hr hR hρ hs
  cases Option.some.inj (hq.symm.trans hq₁)
  rw [hk] at hk₁; cases hk₁
  have hn := hm.contracts
  rw [hk] at hn
  obtain ⟨-, -, hced⟩ := hn.1
  obtain ⟨rs, r₀, rs', hrs, ⟨F, o₀, hr₀⟩, hctx, hadm, hh⟩ := hm.actual _ (.head _)
  have hpc := hm.paced _ (.head _)
  obtain ⟨pact, lam, ctx, args, st⟩ := e
  simp only at hp hctx hced hf hr₀ hh hpc
  subst hctx
  cases hK.symm.trans hp
  rw [hr₀] at hrs hh
  subst hh
  exact ⟨lam, args, st, hf.symm, hced.symm, hadm, F, o₀, r₀.post, rs, rs', hrs, i, hgives, hpost.2, have ⟨_, h⟩ := step_succ hs; hpc.op h⟩

/-- The state before each record of an execution satisfies the invariants of the kernel, and its places are places of the last state (S1 §40; S2 C44). -/
theorem records_before (hdd : DDSound Θ.ks.toK) : ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₀ σ : Config (Ctl Θ Empty)}, Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ) → KInvCA σ₀.st.S →
    Extends σ₀.st.S.P σ.st.S.P ∧ ∀ r ∈ records h σ.st, KInvCA r.pre.S ∧ Extends r.pre.S.P σ.st.S.P
  | [], _, _, hr, _ => by cases hr; exact ⟨.refl _, fun _ h => nomatch h⟩
  | (_, a) :: h, σ₀, σ, hr, hk => by
    cases hr with
    | @cons _ _ s₁ _ _ hst hr' =>
      cases s₁ with
      | stopped => cases hr'
      | running σ₁ =>
        have hk₁ : KInvCA σ₁.st.S := run_kInvCA (E := Ext.empty Θ) (Ext.empty_lawful m) hdd (.cons hst (.nil _)) hk
        obtain ⟨g₁, g₂⟩ := records_before hdd hr' hk₁
        have g := (step_extends hst).trans g₁
        refine ⟨g, fun r hr => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hk, g⟩
        · exact g₂ r hr

/-- The operations of an invocation on a history of one context, without launch, up to a last one: nothing separates them, none of them creates a context, and the state before the O6 satisfies the invariants (B1.4.1; B4.3). -/
theorem operations_alone (hdd : DDSound Θ.ks.toK) {σ₀ σ σ' : Config (Ctl Θ Empty)} (hk : KInvCA σ₀.st.S) (hb : IdsBound σ₀.st.S) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hown : ∀ x ∈ h, x.2.ctx = c) (hone : Unlaunched h) {a : Act Θ Empty} (hs : Step P (Ext.empty Θ) m σ a (.running σ')) (ha : a.ctx = c) (hl : ¬ a.Launches)
    {rs rs' : List (Rec Θ Empty)} {r₀ : Rec Θ Empty} (hrs : records h σ.st = rs ++ r₀ :: rs') :
    Paced (fun s s' => s' = s) r₀.pre ((r₀ :: rs' ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp c)) σ'.st ∧ (∀ y ∈ (r₀ :: rs' ++ [(⟨a, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp c), ∀ e, ¬ y.Creates e) ∧ KInvCA r₀.pre.S ∧ IdsBound r₀.pre.S := by
  have hr' := hr.append (.cons hs (.nil _))
  have hrs' : records (h ++ [(σ, a)]) σ'.st = rs ++ (r₀ :: rs' ++ [⟨a, σ.st, σ'.st⟩]) := by rw [records_snoc, hrs]; simp
  have hone' : Unlaunched (h ++ [(σ, a)]) := fun x hx => (List.mem_append.1 hx).elim (hone x) fun hx => by cases List.mem_singleton.1 hx; exact hl
  have hown' : ∀ x ∈ h ++ [(σ, a)], x.2.ctx = c := fun x hx => (List.mem_append.1 hx).elim (hown x) fun hx => by cases List.mem_singleton.1 hx; exact ha
  have hpl := records_genuine hr' (c := c)
  have hch := records_chained hr'
  simp only [sharedAt] at hpl hch
  rw [hrs'] at hpl hch
  obtain ⟨mid, -, hch⟩ := hch.split
  have hmid : r₀.pre = mid := hch.1
  subst hmid
  have hmem : r₀ ∈ records h σ.st := by rw [hrs]; simp
  refine ⟨hch.paced fun r hr => ⟨(hpl r (List.mem_append_right _ hr)).1, fun h₁ => (hpl r (List.mem_append_right _ hr)).2.1 h₁ hown'⟩, fun y hy => ?_, ((records_before hdd hr hk).2 r₀ hmem).1, ((idsBound_of hdd (Ext.empty_lawful m) Ext.empty_keepsIds hr hk hb).1 r₀ hmem).1⟩
  obtain ⟨h₁, -⟩ := List.mem_filter.1 hy
  exact (hpl y (List.mem_append_right _ h₁)).2.2 hone'

/-- What the operations of a call have left, on a history of one context, is what the two ends show (B4.7.2). -/
theorem covers_ends (hdd : DDSound Θ.ks.toK) {σ₀ σ σ' : Config (Ctl Θ Empty)} (hk : KInvCA σ₀.st.S) (hb : IdsBound σ₀.st.S) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hown : ∀ x ∈ h, x.2.ctx = c) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat}
    (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {rs rs' : List (Rec Θ Empty)} {r₀ : Rec Θ Empty} (hrs : records h σ.st = rs ++ r₀ :: rs') {B : Allowance}
    (hc : CoversOwn Θ B r₀.pre ((r₀ :: rs').filter (·.ownOp c) ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st) : Covers Θ B r₀.pre σ'.st := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := operations_alone hdd hk hb hr hown hone hs rfl (fun h => h) hrs
  have hrec : (⟨.op c (.core .exit) o ls n, σ.st, σ'.st⟩ : Rec Θ Empty) = Rec.of c .exit o σ.st σ'.st := by
    cases hs with
    | @op _ q r _ out _ hreq _ hout =>
      obtain ⟨_, -, -, hlb, hf, -⟩ := hout
      show (⟨_, _, _⟩ : Rec Θ Empty) = ⟨_, _, _⟩
      rw [hlb, brings_recorded hreq hf]
  have hfil : ((r₀ :: rs') ++ [(⟨.op c (.core .exit) o ls n, σ.st, σ'.st⟩ : Rec Θ Empty)]).filter (·.ownOp c) = (r₀ :: rs').filter (·.ownOp c) ++ [Rec.of c .exit o σ.st σ'.st] := by
    rw [List.filter_append, hrec, List.filter_cons_of_pos (l := []) Rec.of_own]; rfl
  rw [hfil] at k₁ k₂
  exact hc.alone hdd k₃ k₄ k₁ fun d hd => k₁.live k₂ hd

/-- **The coverage of the two ends** (B4.7.2), on a history of one context, without launch (B7.3): the bound covers each new dependence of every survivor in the state where the caller resumes. No step of another context separates the operations. -/
theorem modular_covered_alone (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hown : ∀ x ∈ h, x.2.ctx = c) (hone : Unlaunched h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ Covers Θ (K.bound i lam c t st) st σ'.st := by
  obtain ⟨lam, t, st, g₁, g₂, g₃, F, o₀, st₁, rs, rs', hrs, i, hi, hset, -⟩ := modular_covered hdd h₀ hr (respects_alone hown) hone.enrolled hs hq hk hK
  exact ⟨lam, t, st, g₁, g₂, g₃, ⟨F, o₀, st₁, rs, rs', hrs⟩, i, hi, covers_ends hdd h₀.kernel h₀.ids hr hown hone hs hrs hset.covers⟩

/-- **The coverage of the destination and of the places that the operands designate** (B4.7.2), on a history of one context, which `modular_covered_alone` contains: each dependence of such a survivor was there before the call, or is declared, or is an anchor that an O7 has put in the place of one that did not survive it (`covers_exposed`). -/
theorem modular_exposed (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hown : ∀ x ∈ h, x.2.ctx = c) (hone : Unlaunched h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ ∀ s, Exposed K.sig t st σ'.st s → (∀ q, s = .place q → σ'.st.S.flat.Usable q) → ∀ x, Actual Θ σ'.st s x →
        Actual Θ st s x ∨ K.bound i lam c t st s x ∨ (∃ q, s = .place q ∧ (K.bound i lam c t st).Within σ'.st.S q x) ∨
          ∃ q r x₀ x₁, s = .place q ∧ x = .anchor x₁ ∧ Belongs st.S q r ∧ x₀ ∈ st.S.D r ∧ x₀ ≠ x₁ ∧ Renewed st σ'.st x₀ x₁ := by
  obtain ⟨lam, t, st, g₁, g₂, ga, g₃, i, hi, hc⟩ := modular_covered_alone hdd h₀ hr hown hone hs hq hk hK
  refine ⟨lam, t, st, g₁, g₂, g₃, i, hi, fun s hsv hu x hx => ?_⟩
  obtain ⟨F, o₀, st₁, rs, rs', hrs⟩ := g₃
  obtain ⟨hk₀, he⟩ := (records_before hdd hr h₀.kernel).2 (Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁) (by rw [hrs]; simp)
  have hk' : KInvCA σ'.st.S := run_kInvCA (E := Ext.empty Θ) (Ext.empty_lawful m) hdd (hr.append (.cons hs (.nil _))) h₀.kernel
  refine covers_exposed hc hk₀.1.1.2 hk'.1.1.2 (fun r q hr => (he.trans (step_extends hs)).partOf hr) hsv (fun q hq => ⟨?_, hu q hq⟩) hx
  subst hq
  obtain ⟨b, hb, -, rfl⟩ := hsv
  exact (ga.bindings b hb).2.1

/-- The coverage of the two ends for a callee without channel (B4.3), on a history of one context: its only outcome is the return. -/
theorem modular_covered_plain (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hown : ∀ x ∈ h, x.2.ctx = c) (hone : Unlaunched h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) (hch : K.sig.channel = none) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      Covers Θ (K.bound .returned lam c t st) st σ'.st := by
  obtain ⟨lam, t, st, g₁, g₂, ga, g₃, i, hi, hc⟩ := modular_covered_alone hdd h₀ hr hown hone hs hq hk hK
  cases (Sig.gives_plain hch).1 hi
  exact ⟨lam, t, st, g₁, g₂, ga, g₃, hc⟩

end

end Ern.ControlFlow
