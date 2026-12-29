import Ern.ControlFlow.Accepted

/-!
# The bound of the dependencies of an outcome (B4.7.2; S1 §79)

* `Dependence`: what a survivor of a call can depend on: an authority that it holds, one of its origins, a leaf that such an authority covers, directly or through a storage that it
  owns, a storage that it owns, an explicit anchor, a duty, a pin, and the frame that a context has as its parent. They are kept apart. A duty is what the termination contract
  refuses to abandon (B2.3.2, B4.12 line `B2-R08`), and not a pin (S1 §74), which is an obligation of the kernel;
* `Survivor`, `Exposed`: the places that the caller can reach after the call, the result, the receivers and the other places that a yielded `Modify` designates, with what they own, and the contexts that
  the callee has created;
* `Actual`: the actual dependences of a survivor in a state. It reads the state, not a declaration;
* `Allowance`, `Covers`: what a contract declares for an outcome, and that it covers each actual dependence that was not there before the call;
* `Pact.bounded`: a contract with a bound for each outcome. `modular_covered`: with a verified implementation, every resumption is covered;
* `verified_larger`: a larger bound, with alternatives for instance, asks the function for nothing more, and changes neither its plan nor a state.

The general inference of a bound is not here: a bound is given with the contract.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- A dependence (B4.7.2: "Distinguish origins, direct and indirect leaves, holding, ownership, explicit anchors and duties"). -/
inductive Dependence where
  | holds (a : Nat)
  | origin (x : Nat)
  | direct (l : Nat)
  | indirect (l : Nat)
  | owns (q : Nat)
  | anchor (x : Nat)
  | duty (r : Nat)
  | pin (o : Nat)
  | parent (f : Nat)
deriving DecidableEq, Repr

/-- What survives a call and can depend on the resources of the caller: a place, or a context. -/
inductive Survivor where
  | place (q : Nat)
  | context (d : Nat)
deriving DecidableEq, Repr

/-- `r` is a part of the place `q`, or a storage that such a part owns, transitively (S1 §40, §41). -/
def Belongs (S : SC) (q r : Nat) : Prop := partOf S.P r q ∨ OwnedIn S.P q r

/-- **The actual dependences** of a survivor in the state `st` (B4.7.2). For a place: the active authorities that it or its storages hold, their origins, the leaves that they cover, with those that only a
storage gives apart; the storages; the anchors of its dependences (S1 §44); the values with a due duty, those that some boundary could not end (`EndAdmissible`); and the active pins on its leaves. For a
context: the frame that is its parent (S2 C3), and the authorities that its frames hold, with their origins and their leaves. -/
def Actual (Θ : Contracts) (st : Shared) : Survivor → Dependence → Prop :=
  let S := st.S
  fun
  | .place q, .holds a => ∃ y r, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ Belongs S q r
  | .place q, .origin x => ∃ a y r, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ Belongs S q r ∧ x ∈ S.flat.ancs a
  | .place q, .direct l => ∃ (a : Nat) (y : Authority) (r : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ partOf S.P r q ∧ l ∈ y.footprint
  | .place q, .indirect l => ∃ (a : Nat) (y : Authority) (r : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ OwnedIn S.P q r ∧ l ∈ y.footprint
  | .place q, .owns r => OwnedIn S.P q r ∧ S.flat.Usable r
  | .place q, .anchor x => ∃ r, Belongs S q r ∧ x ∈ S.D r
  | .place q, .duty r => Belongs S q r ∧ S.flat.Usable r ∧ ∃ c k, ¬ Θ.EndAdmissible ⟨c, st⟩ (partAt st r) k
  | .place q, .pin o => ∃ ob, S.pins[o]? = some ob ∧ ob.active = true ∧ ∃ l ∈ ob.leaves, ∃ r, Belongs S q r ∧ l ∈ region S r
  | .place _, .parent _ => False
  | .context d, .parent f => S.ctxParent d = some f
  | .context d, .holds a => ∃ y f, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d
  | .context d, .origin x => ∃ a y f, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d ∧ x ∈ S.flat.ancs a
  | .context d, .direct l => ∃ (a : Nat) (y : Authority) (f : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d ∧ l ∈ y.footprint
  | .context _, _ => False

/-- The survivors that a call exposes to its caller (B4.7.2): the destination, each place that a yielded `Modify` designates, and each live context that was not live before. -/
def Exposed (g : Sig) (t : Entering) (st st' : Shared) : Survivor → Prop
  | .place q => ∃ b ∈ t.bindings g, b.mode = .modify ∧ b.place = q
  | .context d => st'.S.Live d ∧ ¬ st.S.Live d

/-- What a contract declares: for each survivor, the dependences that it can have after the outcome (S1 §79). Several sources are alternatives. -/
abbrev Allowance := Survivor → Dependence → Prop

/-- **The bound covers the actual dependences** (B4.7.2): each dependence of an exposed survivor after the call was there before it, or is declared. -/
def Covers (Θ : Contracts) (B : Allowance) (g : Sig) (t : Entering) (st st' : Shared) : Prop :=
  ∀ s, Exposed g t st st' s → ∀ x, Actual Θ st' s x → Actual Θ st s x ∨ B s x

/-- The contract `K` with the bound `B` for each outcome (B4.3, "Outcome relations"; B4.7.2). The relation on the prefixes and the stops are those of `K`: an omission in the bound of a return is
another defect than an undeclared effect on a prefix. -/
def Pact.bounded (K : Pact Θ X) (B : Reply → K.Param → Nat → Entering → Shared → Allowance) : Pact Θ X :=
  { K with post := fun lam c t st i h st' => K.post lam c t st i h st' ∧ Covers Θ (B i lam c t st) K.sig t st st' }

theorem Covers.larger {B B' : Allowance} {g : Sig} {t : Entering} {st st' : Shared} (h : Covers Θ B g t st st') (hB : ∀ s x, B s x → B' s x) : Covers Θ B' g t st st' :=
  fun s hs x hx => (h s hs x hx).imp_right (hB s x)

/-- A function verified against a contract is verified against a weaker relation of the outcomes (B4.3): its derivation is the same. -/
theorem Verified.weaker {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {Q : K.Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop}
    (h : Verified T E m K F) (hQ : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → Q lam c t st i h st') : Verified T E m { K with post := Q } F := by
  refine ⟨h.sig, h.formed, h.sited, fun c lam t st h₁ h₂ h₃ => ?_⟩
  obtain ⟨D, A, Out, O, hi⟩ := h.implements c lam t st h₁ h₂ h₃
  have leaves : ∀ {hist : Past Θ X} {st₁ : Shared}, (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves hist st₁ → (⟨{ K with post := Q }, lam, c, t, st⟩ : Engaged Θ X).Leaves hist st₁ :=
    fun h => ⟨h.1, fun o w st' hs => let ⟨i, hg, hp⟩ := h.2 o w st' hs; ⟨i, hg, hQ _ _ _ _ h₂ _ _ _ hp⟩⟩
  have ends : ∀ (dl : Option Delivery) (hist : Past Θ X) (pt : Point),
      (match dl with
        | none => (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves hist pt.st
        | some v => Legal c (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D c M ∧
            (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ c (v.demand : Demand Θ) pt.st o w st' → D.γ M c [.entered (hist ++ [Rec.of c v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
            ∀ h' pt', D.γ M c [.entered h'] pt' → (⟨K, lam, c, t, st⟩ : Engaged Θ X).Leaves h' pt'.st) →
      match dl with
        | none => (⟨{ K with post := Q }, lam, c, t, st⟩ : Engaged Θ X).Leaves hist pt.st
        | some v => Legal c (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D c M ∧
            (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ c (v.demand : Demand Θ) pt.st o w st' → D.γ M c [.entered (hist ++ [Rec.of c v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
            ∀ h' pt', D.γ M c [.entered h'] pt' → (⟨{ K with post := Q }, lam, c, t, st⟩ : Engaged Θ X).Leaves h' pt'.st := by
    intro dl hist pt
    cases dl with
    | none => exact leaves
    | some v => exact fun ⟨g₁, M, g₂, g₃, g₄⟩ => ⟨g₁, M, g₂, g₃, fun h' pt' hp' => leaves (g₄ h' pt' hp')⟩
  exact ⟨D, A, Out, O, hi.pacts, hi.rely, hi.derived, hi.settled, hi.closed, hi.arrives, hi.owes, hi.during, hi.halts, hi.guard, fun B₁ hB₁ hist pt hp => ends _ hist pt (hi.ends B₁ hB₁ hist pt hp)⟩

/-- A function whose outcomes are covered by the bound is verified against the contract with this bound (B4.7.2). -/
theorem Verified.bounded {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {B : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (h : Verified T E m K F) (hB : ∀ lam c t st, K.pre lam c t st → ∀ i h st', K.post lam c t st i h st' → Covers Θ (B i lam c t st) K.sig t st st') : Verified T E m (K.bounded B) F :=
  h.weaker fun lam c t st hp i h st' hq => ⟨hq, hB lam c t st hp i h st' hq⟩

/-- **A larger bound asks for nothing more** (B4.7.2, "Alternative sources in a bound create neither simultaneous authorities nor fictitious O5 requests"): the same function, with the same plan and the same
derivation, is verified against it. -/
theorem verified_larger {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} {B B' : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (hB : ∀ i lam c t st s x, B i lam c t st s x → B' i lam c t st s x) (h : Verified T E m (K.bounded B) F) : Verified T E m (K.bounded B') F :=
  h.weaker fun _ _ _ _ _ _ _ _ hq => ⟨hq.1, hq.2.larger (hB _ _ _ _ _)⟩

section
variable {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty}

/-- **The coverage at every resumption** (B4.7.2; B5.1.1; B4-O12): when the O7 of a call succeeds in a judged program and its function has a contract with a bound, the bound of the actual outcome covers the
actual dependences of the survivors in the state where the caller resumes. The state `st` before the call is the actual one: the history has the record of the O6 of this invocation, from `st`, which creates its frame and yields the
authorities of `t`. The operands `t` are related to those of the site by these authorities. -/
theorem modular_covered (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty} {B : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (hK : D₀.pacts I.fn = some (K.bounded B)) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ Covers Θ (B i lam c t st) K.sig t st σ'.st := by
  obtain ⟨e, h', os, q₁, q', I₁, k₁, hq₁, -, hm, hk₁, hf, hp, -, ⟨i, hgives, hpost⟩, -⟩ := modular_resumes hdd h₀ hr hR hs
  cases Option.some.inj (hq.symm.trans hq₁)
  rw [hk] at hk₁; cases hk₁
  have hn := hm.contracts
  rw [hk] at hn
  obtain ⟨-, -, hced⟩ := hn.1
  obtain ⟨rs, r₀, rs', hrs, ⟨F, o₀, hr₀⟩, hctx, -⟩ := hm.actual _ (.head _)
  obtain ⟨pact, lam, ctx, args, st⟩ := e
  simp only at hp hctx hced hf hr₀
  subst hctx
  cases hK.symm.trans hp
  exact ⟨lam, args, st, hf.symm, hced.symm, ⟨F, o₀, r₀.post, rs, rs', by rw [hrs]; exact congrArg (rs ++ · :: rs') hr₀⟩, i, hgives, hpost.2⟩

/-- The same coverage for a callee without channel (B4.3): its only outcome is the return. -/
theorem modular_covered_plain (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty} {B : Reply → K.Param → Nat → Entering → Shared → Allowance}
    (hK : D₀.pacts I.fn = some (K.bounded B)) (hch : K.sig.channel = none) : ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧
      (∃ (F : Func Θ Empty) (o : Obs) (st₁ : Shared) (rs rs' : List (Rec Θ Empty)), records h σ.st = rs ++ Rec.of c (.enter (t.ceded F.sig) F.frame) o st st₁ :: rs') ∧
      Covers Θ (B .returned lam c t st) K.sig t st σ'.st := by
  obtain ⟨lam, t, st, g₁, g₂, g₃, i, hi, hc⟩ := modular_covered hdd h₀ hr hR hs hq hk hK
  cases (Sig.gives_plain hch).1 hi
  exact ⟨lam, t, st, g₁, g₂, g₃, hc⟩

end

end Ern.ControlFlow
