import Ern.ControlFlow.Accepted

/-!
# The bound of the dependencies of an outcome (B4.7.2; B6.9.4; S1 §64, §79)

* `Dependence` (`Contract`): what a survivor of a call can depend on: an authority that it holds, one of its origins, a leaf that such an authority covers, directly or through a storage that it
  owns, a storage that it owns, an explicit anchor, a duty, a pin, and the frame that a context has as its parent. They are kept apart. A duty is what the termination contract
  refuses to abandon (B2.3.2, B4.12 line `B2-R08`), and not a pin (S1 §74), which is an obligation of the kernel;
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
  ⟨hr.consumed, fun r h₁ h₂ => let ⟨o, g₁, g₂⟩ := hr.settled r h₁ h₂; ⟨o, g₁, fun q hq => let ⟨s, k₁, k₂, k₃, k₄⟩ := g₂ q hq; ⟨s, k₁, k₂, k₃, hB _ _ k₄⟩⟩, hr.returned⟩

/-- A larger bound asks for nothing more of an outcome (B4.7.2; B5.6.4). -/
theorem Pact.Settles.larger {K : Pact Θ X} {B : Reply → K.Param → Nat → Entering → Shared → Allowance} {lam : K.Param} {c : Nat} {t : Entering} {st st' : Shared} {i : Reply} {h : Past Θ X} (hs : K.Settles lam c t st i h st')
    (hB : ∀ s x, K.bound i lam c t st s x → B i lam c t st s x) : (K.bounded B).Settles lam c t st i h st' :=
  ⟨hs.1.larger hB, fun he => let ⟨p, hp, hr⟩ := hs.2 he; ⟨p, hp, hr.larger hB⟩⟩

/-- A function verified against a contract is verified against another one with the same signature, precondition, prefixes and stops, whose outcomes ask for less (B4.3): its derivation is the same. -/
theorem Verified.outcomes {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {Q : K.Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop}
    {B : Reply → K.Param → Nat → Entering → Shared → Allowance} (h : Verified T E m K F)
    (hQ : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → K.Settles lam c t st i h st' → Q lam c t st i h st' ∧ (K.bounded B).Settles lam c t st i h st') : Verified T E m { K with post := Q, bound := B } F := by
  refine ⟨h.sig, h.formed, h.sited, h.channeled, fun c lam t st h₁ h₂ h₀ h₃ => ?_⟩
  obtain ⟨D, A, Out, O, hi⟩ := h.implements c lam t st h₁ h₂ h₀ h₃
  have leaves : ∀ {hist : Past Θ X} {st₁ : Shared}, (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves hist st₁ → (⟨{ K with post := Q, bound := B }, lam, c, t, st⟩ : Engaged Θ X).Leaves hist st₁ :=
    fun h => ⟨h.1, fun o w st' hs => let ⟨i, hg, hp⟩ := h.2 o w st' hs; ⟨i, hg, hQ _ _ _ _ h₂ _ _ _ hp.1 hp.2⟩⟩
  have ends : ∀ (dl : Option Delivery) (hist : Past Θ X) (pt : Point),
      (match dl with
        | none => (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves hist pt.st
        | some v => Legal c (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D c M ∧
            (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ c (v.demand : Demand Θ) pt.st o w st' → D.γ M c [.entered (hist ++ [Rec.of c v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
            ∀ h' pt', D.γ M c [.entered h'] pt' → (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves h' pt'.st) →
      match dl with
        | none => (⟨{ K with post := Q, bound := B }, lam, c, t, st⟩ : Engaged Θ X).Leaves hist pt.st
        | some v => Legal c (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D c M ∧
            (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ c (v.demand : Demand Θ) pt.st o w st' → D.γ M c [.entered (hist ++ [Rec.of c v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
            ∀ h' pt', D.γ M c [.entered h'] pt' → (⟨{ K with post := Q, bound := B }, lam, c, t, st⟩ : Engaged Θ X).Leaves h' pt'.st := by
    intro dl hist pt
    cases dl with
    | none => exact leaves
    | some v => exact fun ⟨g₁, M, g₂, g₃, g₄⟩ => ⟨g₁, M, g₂, g₃, fun h' pt' hp' => leaves (g₄ h' pt' hp')⟩
  exact ⟨D, A, Out, O, hi.pacts, hi.rely, hi.derived, hi.settled, hi.closed, hi.arrives, hi.owes, hi.during, hi.halts, hi.guard, fun B₁ hB₁ hist pt hp => ends _ hist pt (hi.ends B₁ hB₁ hist pt hp)⟩

/-- A function verified against a contract is verified against a weaker relation of the outcomes (B4.3), with the same bound. -/
theorem Verified.weaker {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {Q : K.Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop}
    (h : Verified T E m K F) (hQ : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → Q lam c t st i h st') : Verified T E m { K with post := Q } F :=
  h.outcomes (B := K.bound) fun lam c t st hp i h st' h₁ h₂ => ⟨hQ lam c t st hp i h st' h₁, h₂⟩

/-- A function whose outcomes are covered by the bound is verified against the contract with this bound (B4.7.2). For an `end self` receiver, whose duties are declared by the bound of the contract (B5.6.4), the new bound contains this one. -/
theorem Verified.bounded {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {B : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (h : Verified T E m K F) (hB : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → Covers Θ (B i lam c t st) st st')
    (hs : K.sig.endSelf = true → ∀ i lam c t st s x, K.bound i lam c t st s x → B i lam c t st s x) : Verified T E m (K.bounded B) F :=
  h.outcomes (Q := K.post) fun lam c t st hp i h st' h₁ h₂ => ⟨h₁, hB lam c t st hp i h st' h₁, fun he => let ⟨p, hp, hr⟩ := h₂.2 he; ⟨p, hp, hr.larger (hs he _ _ _ _ _)⟩⟩

/-- **A larger bound asks for nothing more** (B4.7.2, "Alternative sources in a bound create neither simultaneous authorities nor fictitious O5 requests"): the same function, with the same plan and the same
derivation, is verified against it. -/
theorem verified_larger {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {B B' : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (hB : ∀ i lam c t st s x, B i lam c t st s x → B' i lam c t st s x) (h : Verified T E m (K.bounded B) F) : Verified T E m (K.bounded B') F :=
  h.outcomes (K := K.bounded B) (Q := K.post) fun lam c t st _ i _ _ h₁ h₂ => ⟨h₁, h₂.larger (K := K.bounded B) (hB i lam c t st)⟩

section
variable {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty}

/-- **The coverage at every resumption** (B4.7.2; B5.1.1; B6.9.4; B4-O12): when the O7 of a call succeeds in a judged program, the bound that the contract of its function declares for the actual outcome covers the
new dependences of every survivor in the state where the caller resumes. No bound is a premise: a contract without one permits no retention. The state `st` before the call is the actual one: the history has the record of the O6 of this invocation, from `st`, which creates its frame and yields the
authorities of `t`. The operands `t` are related to those of the site by these authorities, whose places satisfied the public condition of the O6. -/
theorem modular_covered (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ Covers Θ (K.bound i lam c t st) st σ'.st := by
  obtain ⟨e, h', os, q₁, q', I₁, k₁, hq₁, -, hm, hk₁, hf, hp, -, ⟨i, hgives, hpost⟩, -⟩ := modular_resumes hdd h₀ hr hR hρ hs
  cases Option.some.inj (hq.symm.trans hq₁)
  rw [hk] at hk₁; cases hk₁
  have hn := hm.contracts
  rw [hk] at hn
  obtain ⟨-, -, hced⟩ := hn.1
  obtain ⟨rs, r₀, rs', hrs, ⟨F, o₀, hr₀⟩, hctx, hadm, -⟩ := hm.actual _ (.head _)
  obtain ⟨pact, lam, ctx, args, st⟩ := e
  simp only at hp hctx hced hf hr₀
  subst hctx
  cases hK.symm.trans hp
  exact ⟨lam, args, st, hf.symm, hced.symm, hadm, ⟨F, o₀, r₀.post, rs, rs', by rw [hrs]; exact congrArg (rs ++ · :: rs') hr₀⟩, i, hgives, hpost.2.1⟩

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

/-- **The coverage of the destination and of the places that the operands designate** (B4.7.2), which `modular_covered` contains: each dependence of such a survivor was there before the call, or is declared, or is an anchor that an O7 has put in the place of one that did not survive it (`covers_exposed`). -/
theorem modular_exposed (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ ∀ s, Exposed K.sig t st σ'.st s → (∀ q, s = .place q → σ'.st.S.flat.Usable q) → ∀ x, Actual Θ σ'.st s x →
        Actual Θ st s x ∨ K.bound i lam c t st s x ∨ (∃ q, s = .place q ∧ (K.bound i lam c t st).Within σ'.st.S q x) ∨
          ∃ q r x₀ x₁, s = .place q ∧ x = .anchor x₁ ∧ Belongs st.S q r ∧ x₀ ∈ st.S.D r ∧ x₀ ≠ x₁ ∧ Renewed st σ'.st x₀ x₁ := by
  obtain ⟨lam, t, st, g₁, g₂, ga, g₃, i, hi, hc⟩ := modular_covered hdd h₀ hr hR hρ hs hq hk hK
  refine ⟨lam, t, st, g₁, g₂, g₃, i, hi, fun s hsv hu x hx => ?_⟩
  obtain ⟨F, o₀, st₁, rs, rs', hrs⟩ := g₃
  obtain ⟨hk₀, he⟩ := (records_before hdd hr h₀.kernel).2 (Rec.of c (.enter (t.ceded F.sig) F.frame) o₀ st st₁) (by rw [hrs]; simp)
  have hk' : KInvCA σ'.st.S := run_kInvCA (E := Ext.empty Θ) (Ext.empty_lawful m) hdd (hr.append (.cons hs (.nil _))) h₀.kernel
  refine covers_exposed hc hk₀.1.1.2 hk'.1.1.2 (fun r q hr => (he.trans (step_extends hs)).partOf hr) hsv (fun q hq => ⟨?_, hu q hq⟩) hx
  subst hq
  obtain ⟨b, hb, -, rfl⟩ := hsv
  exact (ga.bindings b hb).2.1

/-- The same coverage for a callee without channel (B4.3): its only outcome is the return. -/
theorem modular_covered_plain (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty}
    (hK : D₀.pacts I.fn = some K) (hch : K.sig.channel = none) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ Admits (Θ := Θ) K.sig c t st ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      Covers Θ (K.bound .returned lam c t st) st σ'.st := by
  obtain ⟨lam, t, st, g₁, g₂, ga, g₃, i, hi, hc⟩ := modular_covered hdd h₀ hr hR hρ hs hq hk hK
  cases (Sig.gives_plain hch).1 hi
  exact ⟨lam, t, st, g₁, g₂, ga, g₃, hc⟩

end

end Ern.ControlFlow
