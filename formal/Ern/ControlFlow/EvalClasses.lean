import Ern.ControlFlow.EvalExec
import Ern.Lib.HandlePool

/-!
# Evaluation model: requests, classes and observations

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.1, B1.4.1.2
and B1.4.1.5. The design text is not normative; the frozen specifications prevail.

* `fronts_congr`, `erun_same_request` (B1.4.1.1, B1.4.1.5): the request a context presents is a
  function of its control state; it is stable while the control state is unchanged, whatever the
  other contexts do.
* `TypeContracts.StoreFree`, `class_store_free` (B1.4.1.1): under type contracts that do not read
  the logical store, the class of a request does not depend on the store.
* `shared_state` (C37, C39): a successful `readShared`, RMW or compare-and-exchange leaves the
  inherited state unchanged.
* `lstep_obs`, `lstep_obs_state`, `eclass_obs` (B1.4.1.2): the class of a request and its
  inherited successor do not depend on the observation.
* `ok_all_obs` (B1.4.1.2): a request of class `ok` has a successor for every observation of its
  domain.
* `ok_wf`, `illFormed_vacuous` (B1.4.1.2, B1.4.7): a request of class `ok` is well formed; on a
  request with an empty observation domain, the classes quantified over every observation hold
  together, vacuously.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The request of a context (B1.4.1.1, B1.4.1.5) -/

/-- **B1.4.1.5**: the request a context presents is determined by its control state: two contexts
with the same control state, in any two configurations, whatever their states, their logical
stores and their other contexts, are in front of the same requests. Fragment: every interface. -/
theorem fronts_congr {I : OpInterface} {cfg₁ cfg₂ : Config I} {c₁ c₂ : Nat}
    (h : cfg₁.thr c₁ = cfg₂.thr c₂) (r : I.Req) : cfg₁.Fronts c₁ r ↔ cfg₂.Fronts c₂ r := by
  unfold Config.Fronts; rw [h]

/-- B1.4.1.5: a context is in front of at most one request. Fragment: every interface. -/
theorem fronts_unique {I : OpInterface} {cfg : Config I} {c : Nat} {r r' : I.Req}
    (h : cfg.Fronts c r) (h' : cfg.Fronts c r') : r = r' := by
  obtain ⟨th, hd, hth, hh⟩ := h
  obtain ⟨th', hd', hth', hh'⟩ := h'
  rw [hth] at hth'; cases hth'
  rw [hh] at hh'; cases hh'
  rfl

/-- B1.2.8: under the reading `globalStop`, a run with results from a configuration with a trapped
context is empty: no context progresses, and every component of the configuration is unchanged.
Fragment: every interface. -/
theorem erun_globalStop {I : OpInterface} {P : RealParams I} {R : ResultFn I}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)}
    (h : ERun P R .globalStop cfg tr cfg') (ht : cfg.SomeTrapped) : tr = [] ∧ cfg' = cfg := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact absurd hs (eglobalStop_no_step ht)

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- **B1.4.1.1**: along a run with results from a configuration satisfying `ECtxInv`, a context
that takes no step stays in front of the same request, whatever the other contexts do. Fragment:
the enriched instance, every result function, both readings of the scope of a trap. -/
theorem erun_same_request {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) {d : Nat}
    {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (hno : ∀ x ∈ tr, x.1.ctx ≠ d) (r : EReq) : cfg.Fronts d r ↔ cfg'.Fronts d r :=
  fronts_congr (hth.trans (erun_other_ref h hi hth hno).symm) r

/-! ## The class of a request and the logical store (B1.4.1.1) -/

/-- A successful step of the enriched instance exists exactly when the type contract of the
request holds and the reference machine has a step for its label (Spec 1 §66.3, §67.3). -/
theorem evalStep_exists_iff {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState} :
    (∃ st', EvalStep ks L K T D r c o st st') ↔
      T.Permits r c st.1 st.2 ∧ ∃ s', LStep ks L (eLabel r c o) st.1 s' :=
  ⟨fun ⟨st', hp, hs, _⟩ => ⟨hp, st'.1, hs⟩,
   fun ⟨hp, s', hs⟩ => ⟨(s', updateV ks D r c o st.1 s' st.2), hp, hs, rfl⟩⟩

/-- The type contracts do not read the logical store (Spec 1 §66.3, §67.3; B1.4.1.1). -/
def TypeContracts.StoreFree (T : TypeContracts) : Prop :=
  ∀ st V V' c a ls, (T.readOK st V c a ls ↔ T.readOK st V' c a ls) ∧
    ∀ w, T.writeOK st V c a ls w ↔ T.writeOK st V' c a ls w

/-- The type contracts of the fragment do not read the logical store. -/
theorem fragContracts_storeFree (ks : KShared) (K : TyContract) :
    (fragContracts ks K).StoreFree :=
  fun _ _ _ _ _ _ => ⟨Iff.rfl, fun _ => Iff.rfl⟩

/-- Under contracts that do not read the logical store, what a contract permits does not depend
on the store. -/
theorem permits_storeFree (hT : T.StoreFree) (r : EReq) (c : Nat) (s : RefState)
    (V V' : VStore) : T.Permits r c s V ↔ T.Permits r c s V' := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact (hT s V V' c a ls).1
    | write a ls => exact (hT s V V' c a ls).2 w
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- **B1.4.1.1**: at a fixed request, context, observation, inherited state and contracts, the
class of a request does not depend on the logical store, when the type contracts do not read it
(`TypeContracts.StoreFree`), which holds for the contracts of the fragment
(`fragContracts_storeFree`). Fragment: the enriched instance, the four classes of the interface. -/
theorem class_store_free (hT : T.StoreFree) (r : EReq) (c : Nat) (o : EObs ks K r)
    (s : RefState) (V V' : VStore) :
    ((∃ st', (evalInterface ks L K T D).step r c o (s, V) st') ↔
      ∃ st', (evalInterface ks L K T D).step r c o (s, V') st') ∧
    ((evalInterface ks L K T D).fail r c o (s, V) ↔
      (evalInterface ks L K T D).fail r c o (s, V')) ∧
    ((evalInterface ks L K T D).reject r c o (s, V) ↔
      (evalInterface ks L K T D).reject r c o (s, V')) ∧
    ((evalInterface ks L K T D).notEnabled r c o (s, V) ↔
      (evalInterface ks L K T D).notEnabled r c o (s, V')) := by
  have hp := permits_storeFree hT r c s V V'
  refine ⟨?_, ⟨fun h => ⟨hp.1 h.1, h.2⟩, fun h => ⟨hp.2 h.1, h.2⟩⟩,
    ⟨fun h => h.elim (fun hn => .inl fun x => hn (hp.2 x)) .inr,
     fun h => h.elim (fun hn => .inl fun x => hn (hp.1 x)) .inr⟩,
    ⟨fun h => ⟨hp.1 h.1, h.2⟩, fun h => ⟨hp.2 h.1, h.2⟩⟩⟩
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (evalStep_exists_iff (st := (s, V))).1 h
    exact (evalStep_exists_iff (st := (s, V'))).2 ⟨hp.1 h1, h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := (evalStep_exists_iff (st := (s, V'))).1 h
    exact (evalStep_exists_iff (st := (s, V))).2 ⟨hp.2 h1, h2⟩

/-- B1.4.1.1, B1.3.5: the same for the classes of the control layer, when the availability of a
realization does not read the logical store either. -/
theorem ctlClass_store_free (hT : T.StoreFree) {P : RealParams (evalInterface ks L K T D)}
    (hP : ∀ r c s V V', P.avail r c (s, V) ↔ P.avail r c (s, V')) (r : EReq) (c : Nat)
    (o : EObs ks K r) (s : RefState) (V V' : VStore) :
    (P.Ok r c o (s, V) ↔ P.Ok r c o (s, V')) ∧ (P.Fail r c o (s, V) ↔ P.Fail r c o (s, V')) := by
  obtain ⟨h1, h2, -, -⟩ := class_store_free (L := L) (D := D) hT r c o s V V'
  have ha := hP r c s V V'
  exact ⟨⟨fun h => ⟨h1.1 h.1, h.2.imp id ha.1⟩, fun h => ⟨h1.2 h.1, h.2.imp id ha.2⟩⟩,
    ⟨fun h => h.imp h2.1 fun x => ⟨h1.1 x.1, x.2.1, fun y => x.2.2 (ha.2 y)⟩,
     fun h => h.imp h2.2 fun x => ⟨h1.2 x.1, x.2.1, fun y => x.2.2 (ha.1 y)⟩⟩⟩

/-! ## Shared atomic steps keep the inherited state (C37, C39) -/

/-- Writing back the view of a context is the identity (C2). -/
theorem set_view (s : SC) (c : Nat) : s.set (s.view c) = s := by
  cases s; rfl

/-- C39: the preconditions of an RMW do not read the value it observes. -/
theorem rmw_pre_obs {s : SC} {c a : Nat} {region : List Nat} {ord : Option MemOrder} (v v' : Nat)
    (h : WriteSharedCPre ks s c a region ord (.rmw v)) :
    WriteSharedCPre ks s c a region ord (.rmw v') := by
  refine ⟨h.o11, ?_, fun _ => h.rmwInit (by simp)⟩
  obtain ⟨l, sz, al, h1, h2, h3, h4⟩ := h.discipline
  refine ⟨l, sz, al, h1, h2, h3, ?_⟩
  cases ord with
  | none => exact h4
  | some o => exact h4

/-- C39; Spec 1 §68 effect: a successful RMW leaves the inherited state unchanged: it modifies a
leaf that is `Init` and stays `Init`. -/
theorem rmw_state {c a v : Nat} {region : List Nat} {ord : Option MemOrder} {st st' : RefState}
    (h : LStep ks L (.writeShared c a region ord (.rmw v)) st st') : st' = st := by
  cases h with
  | @writeShared s s' reg ar _ _ _ _ _ h =>
    obtain ⟨hp, e⟩ := Guarded.ok_iff.1 h
    have hi : write3Eff (s.view c) region = s.view c :=
      Ern.Lib.HandlePool.write3Eff_of_init (hp.rmwInit (by simp))
    rw [e, writeSharedCEff, hi, set_view]

/-- C39, C40; Spec 1 §68 effect: a successful compare-and-exchange leaves the inherited state
unchanged on both branches. -/
theorem cas_state {c a l : Nat} {succ fail : MemOrder} {br : CasBranch} {st st' : RefState}
    (h : LStep ks L (.cas c a l succ fail br) st st') : st' = st := by
  cases br with
  | failure v =>
    cases h with
    | cas h =>
      rcases h with ⟨-, e⟩ | ⟨-, h⟩
      · cases e
      · rw [readShared_ok_eq h]
  | success v =>
    cases h with
    | @cas s s' reg ar _ _ _ _ _ _ h =>
      rcases h with ⟨-, e⟩ | ⟨-, h⟩
      · cases e
      · have h' : WriteSharedCRel ks s c a [l] (some succ) (.rmw v) (.ok s') := h
        exact rmw_state (L := L) (.writeShared h')

/-- **C37, C39**: a successful `readShared`, RMW or compare-and-exchange of the enriched instance
leaves the inherited state unchanged, whatever it observes. Fragment: the three requests with a
shared atomic read component. -/
theorem shared_state {r : EReq} {c : Nat} {o : EObs ks K r} {s s' : RefState}
    (h : LStep ks L (eLabel r c o) s s')
    (hr : (∃ a l ord, r = .readShared a l ord) ∨ (∃ a l ord f, r = .rmw a l ord f) ∨
      ∃ a l su fa e rep, r = .cas a l su fa e rep) : s' = s := by
  rcases hr with ⟨a, l, ord, rfl⟩ | ⟨a, l, ord, f, rfl⟩ | ⟨a, l, su, fa, e, rep, rfl⟩
  · have h' : LStep ks L (.readShared c a l ord o.1) s s' := h
    cases h' with
    | readShared _ => rfl
  · have h' : LStep ks L (.writeShared c a [l] (some ord) (.rmw o.1)) s s' := h
    exact rmw_state h'
  · have h' : LStep ks L (.cas c a l su fa ((EReq.cas a l su fa e rep).toRefObs o)) s s' := h
    exact cas_state h'

/-! ## The class of a request and the observation (B1.4.1.2) -/

/-- In a partition into four classes, the first class excludes the others. -/
theorem exactlyOne_first {a b c d : Prop} (h : ExactlyOne4 a b c d) (ha : a) :
    ¬ b ∧ ¬ c ∧ ¬ d := by
  rcases h with ⟨-, h2, h3, h4⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨h2, h3, h4⟩
  · exact absurd ha h1
  · exact absurd ha h1
  · exact absurd ha h1

/-- B1.2.4 on the reference instance: the existence of a successful step does not depend on the
observation supplied (`refReject_obs`): the observed value of a `readShared` is not read (C37),
and the two branches of a compare-and-exchange succeed together (C39). -/
theorem ref_step_obs {r : RefReq} {c : Nat} (o o' : RefObs r) {s : RefState}
    (h : ∃ s', LStep ks L (refLabel r c o) s s') : ∃ s', LStep ks L (refLabel r c o') s s' := by
  obtain ⟨hf, hr, hn⟩ := exactlyOne_first (refClasses ks L r c o s) h
  rcases refClasses ks L r c o' s with ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, -, h'⟩
  · exact h'
  · exact absurd h' hf
  · exact absurd (refReject_obs o' o h') hr
  · exact absurd h' hn

/-- **B1.4.1.2**: on the enriched instance, the existence of an inherited transition for a request
does not depend on the observation: the value an RMW observes is not read by its preconditions
(C39), nor the value of a `readShared` (C37), and the two branches of a compare-and-exchange have
a transition together (C39). Fragment: every request, every pair of observations. -/
theorem lstep_obs (r : EReq) (c : Nat) (o o' : EObs ks K r) {s : RefState}
    (h : ∃ s', LStep ks L (eLabel r c o) s s') : ∃ s', LStep ks L (eLabel r c o') s s' := by
  cases r with
  | readShared a l ord => exact ref_step_obs (r := .readShared a l ord) _ _ h
  | cas a l su fa e rep => exact ref_step_obs (r := .cas a l su fa) _ _ h
  | rmw a l ord f =>
    obtain ⟨s', h⟩ := h
    have h' : LStep ks L (.writeShared c a [l] (some ord) (.rmw o.1)) s s' := h
    cases h' with
    | @writeShared s₀ _ reg ar _ _ _ _ _ h' =>
      exact ⟨_, show LStep ks L (.writeShared c a [l] (some ord) (.rmw o'.1)) (s₀, reg, ar) _ from
        .writeShared (Guarded.ok (rmw_pre_obs _ _ (Guarded.ok_iff.1 h').1))⟩
  | _ => exact h

/-- **B1.4.1.2**: the inherited successor of a request does not depend on the observation: two
successful steps of one request from one state, with any two observations, reach the same
inherited state. Fragment: every request. -/
theorem lstep_obs_state (r : EReq) (c : Nat) (o o' : EObs ks K r) {s s₁ s₂ : RefState}
    (h₁ : LStep ks L (eLabel r c o) s s₁) (h₂ : LStep ks L (eLabel r c o') s s₂) : s₁ = s₂ := by
  cases r with
  | readShared a l ord =>
    rw [shared_state h₁ (.inl ⟨a, l, ord, rfl⟩), shared_state h₂ (.inl ⟨a, l, ord, rfl⟩)]
  | rmw a l ord f =>
    rw [shared_state h₁ (.inr (.inl ⟨a, l, ord, f, rfl⟩)),
      shared_state h₂ (.inr (.inl ⟨a, l, ord, f, rfl⟩))]
  | cas a l su fa e rep =>
    rw [shared_state h₁ (.inr (.inr ⟨a, l, su, fa, e, rep, rfl⟩)),
      shared_state h₂ (.inr (.inr ⟨a, l, su, fa, e, rep, rfl⟩))]
  | _ => exact lstep_det h₁ h₂

/-- B1.4.1.2: the class `fail` of the reference instance does not read the observation of an
enriched request. -/
theorem refFail_toRef {r : EReq} {c : Nat} (o o' : EObs ks K r) {s : RefState}
    (h : refFail ks (r.toRef o) c s) : refFail ks (r.toRef o') c s := by
  cases r <;> exact h

/-- **B1.4.1.2**: on the enriched instance, the class of a request does not depend on the
observation: each of the four classes holds for one observation of the domain exactly when it
holds for every other. Fragment: every request, context and state, every contracts. -/
theorem eclass_obs (r : EReq) (c : Nat) (o o' : EObs ks K r) (st : EState) :
    ((∃ st', (evalInterface ks L K T D).step r c o st st') →
      ∃ st', (evalInterface ks L K T D).step r c o' st st') ∧
    ((evalInterface ks L K T D).fail r c o st → (evalInterface ks L K T D).fail r c o' st) ∧
    ((evalInterface ks L K T D).reject r c o st → (evalInterface ks L K T D).reject r c o' st) ∧
    ((evalInterface ks L K T D).notEnabled r c o st →
      (evalInterface ks L K T D).notEnabled r c o' st) := by
  have hstep : ∀ o₁ o₂ : EObs ks K r, (∃ st', EvalStep ks L K T D r c o₁ st st') →
      ∃ st', EvalStep ks L K T D r c o₂ st st' := fun o₁ o₂ h =>
    evalStep_exists_iff.2
      ⟨(evalStep_exists_iff.1 h).1, lstep_obs r c o₁ o₂ (evalStep_exists_iff.1 h).2⟩
  have hfail : ∀ o₁ o₂ : EObs ks K r, (evalInterface ks L K T D).fail r c o₁ st →
      (evalInterface ks L K T D).fail r c o₂ st := fun o₁ o₂ h => ⟨h.1, refFail_toRef o₁ o₂ h.2⟩
  have hne : ∀ o₁ o₂ : EObs ks K r, (evalInterface ks L K T D).notEnabled r c o₁ st →
      (evalInterface ks L K T D).notEnabled r c o₂ st :=
    fun o₁ o₂ h => ⟨h.1, refNotEnabled_toRef o₁ o₂ h.2⟩
  refine ⟨hstep o o', hfail o o', fun h => ?_, hne o o'⟩
  rcases evalClasses ks L K T D r c o st with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨h1, h2, -, h4⟩ |
    ⟨-, -, h3, -⟩
  · exact absurd h h3
  · exact absurd h h3
  · rcases evalClasses ks L K T D r c o' st with ⟨x, -⟩ | ⟨-, x, -⟩ | ⟨-, -, x, -⟩ |
      ⟨-, -, -, x⟩
    · exact absurd (hstep o' o x) h1
    · exact absurd (hfail o' o x) h2
    · exact x
    · exact absurd (hne o' o x) h4
  · exact absurd h h3

/-- **B1.4.1.2**: a request of class `ok` in the control layer for one observation is of class
`ok` for every observation of its domain: every observation has a successor. For a
compare-and-exchange, the class is that of both branches. Fragment: the enriched instance, every
realization parameters. -/
theorem ok_all_obs {P : RealParams (evalInterface ks L K T D)} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st : EState} (h : P.Ok r c o st) (o' : EObs ks K r) : P.Ok r c o' st :=
  ⟨(eclass_obs r c o o' st).1 h.1, h.2⟩

/-- B1.4.1.2: every observation of the domain of a request of class `ok` has the same inherited
successor. -/
theorem ok_obs_state {r : EReq} {c : Nat} {o o' : EObs ks K r} {st st₁ st₂ : EState}
    (h₁ : EvalStep ks L K T D r c o st st₁) (h₂ : EvalStep ks L K T D r c o' st st₂) :
    st₁.1 = st₂.1 :=
  lstep_obs_state r c o o' h₁.2.1 h₂.2.1

/-! ## Empty observation domains (B1.4.1.2, B1.4.7) -/

/-- **B1.4.1.2, B1.4.7**: a request of class `ok` is well formed: its observation domain is
inhabited. A request with an empty domain is of class `ok` by no vacuity: the class is stated with
an observation. Fragment: the enriched instance. -/
theorem ok_wf {P : RealParams (evalInterface ks L K T D)} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st : EState} (_ : P.Ok r c o st) : r.WF ks K :=
  (wf_iff_obs r).2 ⟨o⟩

/-- **B1.4.1.2, B1.4.7**: on a request that is not well formed, the statuses of the control
infrastructure that quantify over every observation hold together, vacuously: a context in front
of such a request both has a pending request of class `reject` and waits legally. The formation
condition of a typed read excludes these requests; under an inhabited typed contract every
request is well formed (`wf_of_inhabited`) and the two statuses exclude each other
(`legalWait_not_pendingReject`, `evalInterface_regular`). -/
theorem illFormed_vacuous {cfg : Config (evalInterface ks L K T D)} {c : Nat} {r : EReq}
    (hf : cfg.Fronts c r) (hw : ¬ r.WF ks K) : cfg.PendingReject c ∧ cfg.LegalWait c :=
  ⟨⟨r, hf, fun o => absurd ((wf_iff_obs r).2 ⟨o⟩) hw⟩,
   ⟨r, hf, fun o => absurd ((wf_iff_obs r).2 ⟨o⟩) hw⟩⟩

end Ern.ControlFlow
