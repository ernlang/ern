import Ern.ControlFlow.Selection
import Ern.ControlFlow.Movement
import Ern.ControlFlow.Outcomes

/-!
# The environment of a callable, its integrity and its uses (B6.1; B6.6–B6.8)

* `Environment`, `Environment.Whole`: the schema of an environment, and the integrity of an instance: its shape, its required parts with their typed contents, the authorities that its pointer fields hold, its actual dependences and its resource invariants (B6.7.1);
* `Callable`, `Callable.contract`: the public contract of a callable with an environment. The integrity is apart from what the contract asks for the use (`Callable.ContractUse`), and a non-consuming invocation owes both at each outcome (B6.7.1);
* `accepted_restores`: each actual return of such an invocation gives both, an error included;
* `CanInvoke`: the invocability of a callable at a site, on the successive states of its preparation (B6.7.3); `blocked`, `accepted_invokes`: a refused request prevents it, and each invocation of an accepted program has it in its own states;
* `released_breaks`, `reinstalled`, `unfilled_breaks`: the O3 of a required capture, its reinstallation, and a part that is extracted (B6.7.2);
* `consumed`: the installation of a consumed instance (B6.8.1); `discharged_by_field`: T1 at each field (B6.8.2–3); `accepted_ends_nothing_due`: no passive end abandons a duty (B6.8.4);
* `Terminable`, `terminated`: the terminator of an environment with a duty, and its availability (B6.8.2); `Exported`: what a later part on the transmission reads (B6.15.2).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The schema of an environment (B6.7.1) -/

/-- A pointer field: the part that holds the authority, its mode, and the shape of what it designates (B6.7.1, "held rights"). -/
structure Grant where
  part : Nat
  mode : Mode
  target : UnitShape
deriving DecidableEq, Repr

/-- An alternative of a schema: the parts that it requires, the contents that it admits at a part, and its pointer fields. -/
structure Variation where
  filled : List Nat
  typed : Nat → Nat → Prop := fun _ _ => True
  grants : List Grant := []

/-- **The schema of an environment** (B6.7.1): its ordered shape; its alternatives; the place that the authority of each pointer field has to designate; the dependences that an instance can have; and its resource invariants. The last three read the state: an identity can change, and the relation remains. -/
structure Environment where
  shape : UnitShape
  variations : List Variation
  refers : Nat → SC → Nat → Prop := fun _ _ _ => True
  rests : Shared → Nat → Dependence → Prop
  invariant : Shared → Nat → Prop := fun _ _ => True

namespace Environment
variable (E : Environment)

variable (Θ) in
/-- The part `k` of the instance at `q` is established, with contents of its type. An observed leaf has no content outside its observations (B3.9.1). -/
def Filled (v : Variation) (st : Shared) (q k : Nat) : Prop :=
  ∃ r, E.shape.locate st.S.P q k = some r ∧ ∀ l ∈ region st.S r, st.S.I l = .init ∧ (Ordinary Θ l → ∃ n, st.V l = some n ∧ v.typed k n)

/-- The pointer field `g` of the instance at `q` holds an active authority of its mode, on the place that the schema asks (S1 §65; B3.9.1). -/
def Holds (g : Grant) (st : Shared) (q : Nat) : Prop :=
  ∃ l x p y, E.shape.locate st.S.P q g.part = some l ∧ HeldBy st.S x l ∧ st.S.A[x]? = some y ∧ y.mode = g.mode ∧ pointee st.S g.target x = some p ∧ E.refers g.part st.S p

variable (Θ) in
/-- **The instance at `q` is whole** (B6.7.1): it is usable with the shape of the schema, one alternative of the schema is met, each of its actual dependences is one that the schema declares, and the resource invariants hold. Neither the presence of the storage, nor a tag, nor `Init` alone gives it, and it says
nothing of the exercise by a frame. -/
structure Whole (st : Shared) (q : Nat) : Prop where
  usable : st.S.flat.Usable q
  shape : HasShape st.S.P q E.shape
  met : ∃ v ∈ E.variations, (∀ k ∈ v.filled, E.Filled Θ v st q k) ∧ ∀ g ∈ v.grants, E.Holds g st q
  rests : ∀ x, Actual Θ st (.place q) x → E.rests st q x
  invariant : E.invariant st q

end Environment

/-! ## The contract of a callable (B6.1.1; B6.7.1) -/

/-- The function consumes its receiver (B6.6.1): the mode of its first parameter is `MoveValue`. -/
def Sig.consumes (g : Sig) : Bool := g.params[0]?.any fun p => decide (p.mode = .move)

variable (Θ X) in
/-- **The public contract of a callable with an environment** (B6.1.1; B6.7.1), in its parts: the schema of the environment; what a use asks of a whole environment, apart from its integrity; what it asks of the other operands and of the resources; and the relations of B4.3. -/
structure Callable where
  sig : Sig
  env : Environment
  Param : Type
  use : Param → Shared → Nat → Prop
  args : Param → Nat → Entering → Shared → Prop
  during : Param → Nat → Entering → Shared → Past Θ X → Prop
  halts : Param → Nat → Entering → Shared → Past Θ X → Halt → Prop
  post : Param → Nat → Entering → Shared → Reply → Past Θ X → Shared → Prop
  eligible : Eligibility := {}
  bound : Reply → Param → Nat → Entering → Shared → Allowance := fun _ _ _ _ _ _ _ => False

namespace Callable

variable (C : Callable Θ X)

/-- The instance at `q` satisfies what a use of the contract asks of it (B6.7.1). It is apart from its integrity. -/
def ContractUse (st : Shared) (q : Nat) : Prop := ∃ lam, C.use lam st q

/-- **The contract** (B4.3; B6.7.1). The receiver is the whole environment. An invocation that does not consume it owes at each outcome, an error included, a whole environment that satisfies the use contract, for parameters that a next use can choose. -/
def contract : Pact Θ X where
  sig := C.sig
  Param := C.Param
  pre lam c t st := (∃ q, t.receiver = some q ∧ C.env.Whole Θ st q ∧ C.use lam st q) ∧ C.args lam c t st
  during := C.during
  halts := C.halts
  post lam c t st i h st' := C.post lam c t st i h st' ∧ (C.sig.consumes = false → ∃ q, t.receiver = some q ∧ C.env.Whole Θ st' q ∧ C.ContractUse st' q)
  eligible := C.eligible
  bound := C.bound

/-- **`CallableValid`** (B6.7.3; B6.12.4): the function has this contract in the table, its private association holds for these operands, and the instance at `q` is whole and satisfies the use contract. -/
structure Valid (T : Table Θ X) (f c : Nat) (t : Entering) (st : Shared) (q : Nat) : Prop where
  pact : T.pacts f = some C.contract
  assoc : T.assoc f c t st
  whole : C.env.Whole Θ st q
  use : C.ContractUse st q

end Callable

section
variable {D : Dom Θ Empty} {m : Mach} {P : Program Θ Empty}

/-- **Each actual return of a non-consuming invocation gives a whole environment that satisfies the use contract** (B6.7.1), on every outcome. Nothing is supposed of the body: its verification establishes it, and the entry conditions are those of the actual O6. -/
theorem modular_restores (hdd : DDSound Θ.ks.toK) {c : Nat} {Out₀ : Outs D} {A : D.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D.at []) c h (.running σ)) (hρ : Enrolled D.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty} {I : Invocation}
    {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) {C : Callable Θ Empty} (hK : D.pacts I.fn = some C.contract) (hcs : C.sig.consumes = false) :
    ∃ (t : Entering) (st : Shared) (e : Nat) (i : Reply), st.S.nF = I.frame ∧ t.ceded C.sig = I.ceded ∧ Admits (Θ := Θ) C.sig c t st ∧ t.receiver = some e ∧ C.sig.Gives t σ'.st i ∧
      C.env.Whole Θ σ'.st e ∧ C.ContractUse σ'.st e := by
  obtain ⟨e, h', os, q₁, q', I₁, k₁, hq₁, -, hm, hk₁, hf, hp, -, ⟨i, hgives, hpost⟩, -⟩ := modular_resumes hdd h₀ hr hR hρ hs
  cases Option.some.inj (hq.symm.trans hq₁)
  rw [hk] at hk₁; cases hk₁
  have hn := hm.contracts
  rw [hk] at hn
  obtain ⟨-, -, hced⟩ := hn.1
  obtain ⟨-, -, -, -, -, hctx, hadm, -⟩ := hm.actual _ (.head _)
  obtain ⟨pact, lam, ctx, args, st⟩ := e
  simp only at hp hctx hced hf
  subst hctx
  cases hK.symm.trans hp
  obtain ⟨p, h₁, h₂, h₃⟩ := hpost.1.2 hcs
  exact ⟨args, st, p, i, hf.symm, hced.symm, hadm, h₁, hgives, h₂, h₃⟩

/-- **The repetition in an accepted program** (B6.7.1): `modular_restores`, from its initial configuration, at each O7 of a non-consuming invocation. -/
theorem accepted_restores (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty}
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) {C : Callable Θ Empty} (hK : D.pacts I.fn = some C.contract) (hcs : C.sig.consumes = false) :
    ∃ (t : Entering) (st : Shared) (e : Nat) (i : Reply), st.S.nF = I.frame ∧ t.ceded C.sig = I.ceded ∧ Admits (Θ := Θ) C.sig 0 t st ∧ t.receiver = some e ∧ C.sig.Gives t σ'.st i ∧
      C.env.Whole Θ σ'.st e ∧ C.ContractUse σ'.st e := by
  obtain ⟨B, A, C', Out, O, hB, hj, -, -, hO⟩ := hS.checked
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, -, -⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq
    cases hk
  · have ha := (alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd).1
    exact modular_restores hS.formed.disjoint hL hr₁ (respects_alone fun x hx => ha x (List.mem_append_right _ hx)) hone.right.enrolled hs hq hk hK hcs

end

/-! ## The invocability (B6.7.3) -/

section
variable (T : Table Θ Empty) (m : Mach) (P : Program Θ Empty) (c : Nat)

/-- **`CanInvoke`** (B6.7.3), for the callable `C` at the call `cl`, above the continuations `K`: from the configuration `σ`, the successive requests of the preparation are legal, each in its own state, and lead to the call, where the entry is admissible: the
receiver, the other operands and the requirements satisfy the public condition of the O6 and the precondition, and the callable is valid there. It is no property of the integrity alone, nor of the signature alone. -/
def CanInvoke (C : Callable Θ Empty) (cl : Call) (K : List (Kont Θ Empty)) (σ : Config (Ctl Θ Empty)) : Prop :=
  ∃ (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) (σ' : Config (Ctl Θ Empty)) (q : Ctl Θ Empty) (F : Func Θ Empty) (t : Entering) (e : Nat) (lam : C.Param),
    Run (Step P (Ext.empty Θ) m) (.running σ) h (.running σ') ∧ (∀ x ∈ h, x.2.ctx = c) ∧ σ'.Q c = some q ∧ q.phase.User ∧ q.cur = .run (.call cl) ∧ Level K q ∧
      P.entering q.env cl = some (F, t) ∧ t.receiver = some e ∧ C.Valid T F.name c t σ'.st e ∧ Admits (Θ := Θ) C.sig c t σ'.st ∧ C.contract.pre lam c t σ'.st

variable {T m P c}

/-- The O6 of an invocable callable is legal in the state that its preparation has reached (B6.6.2, step 8; S1 §72). -/
theorem CanInvoke.enters {C : Callable Θ Empty} {cl : Call} {K : List (Kont Θ Empty)} {σ : Config (Ctl Θ Empty)} (h : CanInvoke T m P c C cl K σ) (hv : TableOK T m P) (hdd : DDSound Θ.ks.toK) (hk : KInvCA σ.st.S) :
    ∃ (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) (σ' : Config (Ctl Θ Empty)) (F : Func Θ Empty) (t : Entering), Run (Step P (Ext.empty Θ) m) (.running σ) h (.running σ') ∧
      Verified T (Ext.empty Θ) m C.contract F ∧ Legal c (.enter (t.ceded F.sig) F.frame : Demand Θ) σ'.st := by
  obtain ⟨h, σ', q, F, t, e, lam, hr, -, -, -, -, -, hen, -, hV, had, -⟩ := h
  obtain ⟨G, hG, hVG⟩ := hv.1 _ _ hV.pact
  obtain rfl := Option.some.inj ((select_some.1 (entering_some.1 hen).1).2.1.symm.trans hG)
  exact ⟨h, σ', F, t, hr, hVG, admits_legal (K := C.contract) (run_kInvCA (E := Ext.empty Θ) (Ext.empty_lawful m) hdd hr hk) hVG.sig hVG.formed had⟩

/-- **A refused request of the preparation prevents the invocation** (B6.7.3): from the configuration where it is asked for, no legal continuation of this context reaches the call. The integrity of the environment and the interface are not in the premise. -/
theorem blocked {C : Callable Θ Empty} {cl : Call} {K : List (Kont Θ Empty)} {σ : Config (Ctl Θ Empty)} (hb : Pending P (Ext.empty Θ) σ c .reject) (hn : ∀ q cl, σ.Q c = some q → q.phase.User → q.cur ≠ .run (.call cl)) : ¬ CanInvoke T m P c C cl K σ := by
  rintro ⟨h, σ', q, F, t, e, lam, hr, hc, hq, hu, hcur, -⟩
  cases hr with
  | nil => exact hn q cl hq hu hcur
  | cons hs hr => exact pending_no_step (Ext.empty_lawful m) (.inl hb) hs (hc _ (.head _))

/-- **Each invocation of an accepted program is checked again in its own states** (B6.7.3): from any configuration that it reaches, if the context goes to a call of this callable, the successive requests are legal and the entry is admissible there, for this receiver and these operands. It is so for a second invocation as for the first one: nothing is taken from
an earlier one. -/
theorem accepted_invokes {D : Dom Θ Empty} (hS : SafeAccepted D (Ext.empty Θ) m P) {h₀ h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} (hr₀ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ))
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h (.running σ')) (hone : Unlaunched (h₀ ++ h)) {q : Ctl Θ Empty} (hq : σ'.Q 0 = some q) (hu : q.phase.User) {cl : Call} (hc : q.cur = .run (.call cl)) {K : List (Kont Θ Empty)} (hl : Level K q) {C : Callable Θ Empty}
    (hK : ∀ f, cl.fn.target q.env = some f → D.pacts f = some C.contract) : CanInvoke D.table m P 0 C cl K σ := by
  have hrun := hr₀.append hr
  obtain ⟨K', F, t, lam, hf, hen, -, hp, -, ha, had, hpre⟩ := accepted_selects hS hrun hone hq hu hc
  cases (hK _ hf).symm.trans hp
  obtain ⟨e, h₁, h₂, h₃⟩ := id hpre.1
  exact ⟨h, σ', q, F, t, e, lam, hr, fun x hx => (alone_run hrun hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd).1 x (List.mem_append_right _ hx), hq, hu, hc, hl, hen, h₁, ⟨hp, ha, h₂, _, h₃⟩, had, hpre⟩

end

/-! ## An environment that is not whole (B6.7.1–2) -/

namespace Environment
variable {E : Environment} {st st' : Shared} {c q : Nat} {o : Obs} {w : Edge × Option LVal}

/-- A required part with a leaf that is not `Init` is a hole: the environment is not whole, whatever its other parts are (B6.7.2). -/
theorem unfilled_breaks {k r l : Nat} (hk : ∀ v ∈ E.variations, k ∈ v.filled) (hr : E.shape.locate st.S.P q k = some r) (hl : l ∈ region st.S r) (hi : st.S.I l ≠ .init) : ¬ E.Whole Θ st q := fun h => by
  obtain ⟨v, hv, hf, -⟩ := h.met
  obtain ⟨r', hr', hall⟩ := hf k (hk v hv)
  cases hr.symm.trans hr'
  exact hi (hall l hl).1

/-- **The O3 of a required capture makes the environment incomplete** (B6.7.1), although the content and the initialization of each leaf are unchanged: the pointer field has no active authority any more. -/
theorem released_breaks {g : Grant} (hg : ∀ v ∈ E.variations, g ∈ v.grants) {x l : Nat} (hl : E.shape.locate st.S.P q g.part = some l) (hx : HeldBy st.S x l) (hu : ∀ a b r, HeldBy st.S a r → HeldBy st.S b r → a = b)
    (hs : Succ c (.release x : Demand Θ) st o w st') : ¬ E.Whole Θ st' q ∧ st'.S.I = st.S.I ∧ st'.V = st.V := by
  have hsr := succ_release hs
  refine ⟨fun h => ?_, hsr.2.1, hsr.1⟩
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨z, hz, -⟩ := hpre.active
  have hS : st'.S = st.S.set (releaseEff (st.S.view c) x) := hS
  rw [releaseEff_eq hz] at hS
  have hP : st'.S.P = st.S.P := by rw [hS]; rfl
  obtain ⟨v, hv, -, hh⟩ := h.met
  obtain ⟨l', b, p, y, hl', hb, -⟩ := hh g (hg v hv)
  rw [hP, hl] at hl'; cases hl'
  by_cases hbx : b = x
  · exact hsr.2.2.2.1 l (hbx ▸ hb)
  · obtain ⟨y', hy', ya, yo, yh⟩ := hb
    rw [hS] at hy'
    have hy' : ((st.S.view c).A.set x { z with active := false })[b]? = some y' := hy'
    rw [List.getElem?_set_ne (Ne.symm hbx)] at hy'
    exact hbx (hu b x l ⟨y', hy', ya, yo, yh⟩ hx)

/-- **A conforming reinstallation gives the field again** (B6.7.2): the O8 of an authority of the mode of the field, on a place that the schema asks. The rest of the integrity, the use contract and the invocability have their own conditions. -/
theorem reinstalled {g : Grant} {x a l p : Nat} {y : Authority} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hl : E.shape.locate st.S.P q g.part = some l) (hy : st.S.A[x]? = some y) (hm : y.mode = g.mode)
    (hp : pointee st.S g.target x = some p) (hr : E.refers g.part st'.S p) (hs : Succ c (.install x a l : Demand Θ) st o w st') : E.Holds g st' q := by
  have hh := install_stores hs
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (storeEff (st.S.view c) x l) := hS
  have hA : st'.S.A[x]? = some { y with holder := .place l } := by
    rw [hS]; unfold storeEff
    rw [show (st.S.view c).A[x]? = some y from hy]
    exact List.getElem?_set_self (lt_of_getElem? hy)
  have hP : st'.S.P = st.S.P := by
    rw [hS]; unfold storeEff
    rw [show (st.S.view c).A[x]? = some y from hy]; rfl
  exact ⟨l, x, p, _, by rw [hP]; exact hl, hh, hA, hm, pointee_step hk.1.1.2 hk'.1.1.2 hs hp, hr⟩

/-! ## The consumption (B6.8.1) -/

/-- **A consumed instance is unavailable from the O4 that installs it** (B6.8.1; S1 §63), whatever the invocation returns, or if it never returns: each leaf of its place is `Moved`, without content, and holds no authority; an environment that requires a part is not whole there. The value is the new instance, at the
corresponding parts of the local receiver (`moved_whole`). -/
theorem consumed {a src a' dst : Nat} (hk : KInvCA st.S) (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') :
    (∀ l ∈ region st'.S src, st'.S.I l = .moved ∧ st'.V l = none) ∧ (∀ x r, partOf st.S.P r src → ¬ HeldBy st'.S x r) ∧
      ∀ k r l, (∀ v ∈ E.variations, k ∈ v.filled) → E.shape.locate st'.S.P src k = some r → l ∈ region st'.S r → l ∈ region st'.S src → ¬ E.Whole Θ st' src := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hreg : region st'.S src = region st.S src := (succ_extends hs).region_eq hpre.srcUsable.lt
  have hst := succ_transfer hk hs
  have hI : ∀ l ∈ region st'.S src, st'.S.I l = .moved ∧ st'.V l = none := fun l hl => by
    rw [hreg] at hl
    obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hl
    obtain ⟨r', -, -, -, -, -, h⟩ := moved_whole hk hs l h₃
    exact ⟨(h h₂).2.2, hst.1.2.1 l hl⟩
  refine ⟨hI, fun x r hr hx => ?_, fun k r l hv hr hl hl' => unfilled_breaks hv hr hl (by rw [(hI l hl').1]; nofun)⟩
  rcases (hst.2.1 x r).1 hx with ⟨-, h⟩ | ⟨r₀, -, h₁, h₂⟩
  · exact h hr
  · exact PreservationAux.not_partOf_src' hk.1.1.2 hpre.disjoint (corr_partOf (s := st.S.flat) hk.1.1.2 hpre.dstUsable.lt _ _ _ (Nat.lt_succ_self _) h₂) hr

end Environment

/-! ## The duties of an environment (B6.8.2–4) -/

/-- **T1 field by field** (B5.6.4; B6.8.2–3): for each field of the consumed environment, each duty that it bore has been discharged by an operation that its resource declares, or is due in a survivor for which the contract declares it, in the charge on an error, or has passed to a context that the call has launched, for which the contract declares it; and nothing is due in this field afterwards. -/
theorem Relinquished.field {B : Allowance} {g : Sig} {t : Entering} {p : Nat} {st st' : Shared} {i : Reply} {h : Past Θ X} (hR : Relinquished B g t p st i h st') (hw : WF3 st.S.flat) (hw' : WF3 st'.S.flat) {f : Nat} (hf : partOf st.S.P f p) (hf' : partOf st'.S.P f p) :
    (∀ r, Belongs st'.S f r → ¬ Owing Θ st' r) ∧ ∀ r, Belongs st.S f r → Bearer Θ st r → (∃ o, Course r h o ∧ ∀ q, o = some q → (∃ s, Outlives st st' (.place s) ∧ Belongs st'.S s q ∧ Owing Θ st' q ∧ B (.place s) (.duty q)) ∧ (i = .failure → Charged g t st'.S q)) ∨
      ∃ d q, Handed r h d q ∧ B (.context d) (.duty q) := by
  have up : ∀ {S : SC}, WF3 S.flat → ∀ {r}, partOf S.P f p → Belongs S f r → Belongs S p r := fun hw _ hf h => h.elim (fun h => .inl (SyncInitAux.partOf_trans hw h hf)) fun h => .inr (Belongs.owned hw (.inl hf) h)
  refine ⟨fun r hr => hR.consumed.1 r (up hw' hf' hr), fun r hr hb => ?_⟩
  refine (hR.settled r (up hw hf hr) hb).imp_left fun ⟨o, hc, h₁⟩ => ?_
  exact ⟨o, hc, fun q hq => ⟨h₁ q hq, fun hi => (hR.returned hi).1 r q (up hw hf hr) hb (hq ▸ hc)⟩⟩

/-- T1 field by field on a history without launch (B5.6.4; B6.8.2–3): for each field of the consumed environment, each duty that it bore has been discharged by an operation that its resource declares, or is due in a survivor for which the contract declares it, in the charge on an error; and nothing is due in this field afterwards. -/
theorem Relinquished.field_alone {B : Allowance} {g : Sig} {t : Entering} {p : Nat} {st st' : Shared} {i : Reply} {h : Past Θ X} (hR : Relinquished B g t p st i h st') (hn : ∀ x ∈ h, ∀ d, ¬ x.Creates d) (hw : WF3 st.S.flat) (hw' : WF3 st'.S.flat) {f : Nat} (hf : partOf st.S.P f p) (hf' : partOf st'.S.P f p) :
    (∀ r, Belongs st'.S f r → ¬ Owing Θ st' r) ∧ ∀ r, Belongs st.S f r → Bearer Θ st r → ∃ o, Course r h o ∧ ∀ q, o = some q → (∃ s, Outlives st st' (.place s) ∧ Belongs st'.S s q ∧ Owing Θ st' q ∧ B (.place s) (.duty q)) ∧ (i = .failure → Charged g t st'.S q) :=
  have ⟨h₁, h₂⟩ := hR.field hw hw' hf hf'
  ⟨h₁, fun r hr hb => (h₂ r hr hb).resolve_right fun ⟨_, _, h, _⟩ => Handed.none hn h⟩

/-! ### The terminator (B6.8.2) -/

variable (Θ) in
/-- An instance of the environment can bear a duty: the value is whole and a part of it, or a storage that it owns, owes its end. A derived access that it holds does not give it the duty of the owner of its referent (B6.8.2). -/
def Environment.Burdened (E : Environment) : Prop := ∃ st q r, E.Whole Θ st q ∧ Belongs st.S q r ∧ Owing Θ st r

/-- **The terminator of an anonymous environment** (B6.8.2; B5.6.4): a function of the table whose receiver is this environment, consumed by an `end self` signature. Its verification contains T1 at every outcome (`Pact.Settles`). -/
structure Terminator (T : Table Θ X) (E : Environment) (f : Nat) (C : Callable Θ X) : Prop where
  pact : T.pacts f = some C.contract
  env : C.env = E
  ends : C.sig.endSelf = true

/-- **The availability of the terminator** (B6.8.2), which is checked before the closure is used: an anonymous environment that can bear a duty has one. A named state can have a separate terminator, and an environment without duty needs none. -/
def Terminable (T : Table Θ X) (E : Environment) : Prop := E.Burdened Θ → ∃ f C, Terminator T E f C

/-- An environment that can bear a duty, and that only functions without `end self` receive, is not terminable: the calls that do not consume it cannot supply its end. -/
theorem unterminated {T : Table Θ X} {E : Environment} (hb : E.Burdened Θ) (hn : ∀ f (C : Callable Θ X), T.pacts f = some C.contract → C.env = E → C.sig.endSelf = false) : ¬ Terminable T E := fun h => by
  obtain ⟨f, C, ht⟩ := h hb
  have := hn f C ht.pact ht.env
  rw [ht.ends] at this; cases this

/-- **The terminator discharges each duty of the environment that it receives** (B6.8.2–3; B5.6.4), at each of its actual returns in an accepted program: T1 on the actual operations of the invocation, for the actual outcome. A prefix that does not return gives nothing. -/
theorem terminated {D : Dom Θ Empty} {m : Mach} {P : Program Θ Empty} (hS : SafeAccepted D (Ext.empty Θ) m P) {E : Environment} {C : Callable Θ Empty} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty}
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (ht : Terminator D.table E I.fn C) :
    ∃ (lam : C.Param) (t : Entering) (st : Shared) (past : Past Θ Empty) (r : Nat) (i : Reply), st.S.nF = I.frame ∧ t.receiver = some r ∧ C.sig.Gives t σ'.st i ∧ Relinquished (C.bound i lam 0 t st) C.sig t r st i past σ'.st := by
  obtain ⟨lam, t, st, past, r, i, h₁, -, -, -, h₂, h₃, -, h₄⟩ := accepted_relinquished hS hr hone hs hq hk (K := C.contract) ht.pact ht.ends
  exact ⟨lam, t, st, _, r, i, h₁, h₂, h₃, h₄⟩

/-! ### The passive ends (B6.8.4) -/

/-- A boundary that ends a value or a storage without a consumer (B2.3.2; B6.8.4): O12, O13 and O7. The O3 of an authority is another one: it bears on the responsibility of a carrier. -/
def Boundary.Passive : Boundary → Prop
  | .endV _ | .free _ | .exit => True
  | .release _ => False

variable (Θ) in
/-- The termination contracts do not distinguish the passive boundaries nor the contexts (B2.3.2): a value whose end one of them admits is due at no boundary. -/
def EvenEnds : Prop := ∀ (c c' : Nat) (st : Shared) (r : Nat) (k k' : Boundary), k.Passive → Θ.EndAdmissible ⟨c, st⟩ (partAt st r) k → Θ.EndAdmissible ⟨c', st⟩ (partAt st r) k'

/-- The boundary of an end of storage or of a value (B2.3.2). -/
def Demand.boundary : Demand Θ → Option Boundary
  | .endV p => some (.endV p)
  | .free p _ => some (.free p)
  | .bootExit | .exit | .finish => some .exit
  | _ => none

/-- **No passive end abandons a duty** (B6.8.4; B2.3.2), at each O12, O13 and O7 that an accepted program asks: each affected part, a part of a partial aggregate, a part of physical size zero and a storage that it owns without content included, admits its end at this boundary. If the termination contracts are even, nothing is due there. A replacement ends the
previous value by its O12, and is one of these. A program that never reaches the end of a value has no conclusion on it. -/
theorem accepted_ends_nothing_due {D : Dom Θ Empty} {m : Mach} {P : Program Θ Empty} (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {c : Nat}
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) {d : Demand Θ} (hd : request P q = some (.core d)) {k : Boundary} (hk : d.boundary = some k) {r : Nat} (hl : r < σ.st.S.P.length) (he : Ended σ.st.S c d r) :
    Θ.EndAdmissible ⟨c, σ.st⟩ (partAt σ.st r) k ∧ (EvenEnds Θ → ¬ Owing Θ σ.st r) := by
  have h := accepted_ends hS hr hone hq hd
  have key : Θ.EndAdmissible ⟨c, σ.st⟩ (partAt σ.st r) k := by
    cases d <;> cases hk <;> exact h r (List.mem_range.2 hl) he
  exact ⟨key, fun hev ⟨_, c', k', hn⟩ => hn (hev _ _ _ _ _ _ (by cases d <;> cases hk <;> trivial) key)⟩

/-! ## What a later part reads (B6.15.2) -/

/-- **What a callable exports to a part on the concurrent transmission** (B6.15.2), at an instance and for a context. The declared eligibility, the dependences that the instance has, the exercise of its rights by the current frame and the capability of the context (S2 C43) are four data: none is deduced from another, and no transmission, wait or
publication is in them. -/
structure Exported where
  eligible : Eligibility
  actual : Dependence → Prop
  footprint : Nat → Prop
  exercised : Nat → Mode → Prop
  capable : Nat → Mode → Prop

/-- The data of the instance at `q` (B6.15.2): the captures, the holders and the owners, the anchors, the duties and the pins are in `actual`; the prefix effects, the transmission and the restitution are the relations of the contract. -/
def Callable.exported (C : Callable Θ X) (reg : SyncReg) (c : Nat) (st : Shared) (q : Nat) : Exported where
  eligible := C.eligible
  actual := Actual Θ st (.place q)
  footprint l := ∃ r, Belongs st.S q r ∧ l ∈ region st.S r
  exercised a m := (∃ r, Belongs st.S q r ∧ HeldBy st.S a r) ∧ (st.S.view c).ExercisableAt a m
  capable a m := (∃ r, Belongs st.S q r ∧ HeldBy st.S a r) ∧ CapAttr st.S reg c a m

end Ern.ControlFlow
