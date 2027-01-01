import Ern.ControlFlow.Restitution

/-!
# The end of a context, and what waits for it (B7.9–15; B5.9; S2 C6–C8)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.9–15, B5.9, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C6–C8, C16.

* `finish_effect`: what a C7 changes: the completion of its own context, and the parent of the live contexts that its frame had created directly; `concurrent_finish`: in an accepted program it is the request of an initial frame, alone;
* `life_by_finish`: no other operation records a completion;
* `call_exit_effect`: an O7 beside live contexts gives a new parent to the frames directly attached to its frame, and to no other; `end_needs_origin`: a derivative that would survive without a surviving origin prevents both ends;
* `launched_count`: the contexts are the boot one and those that the operations of the history have created, one for each; `joined_created`: in an accepted program none is awaited that was not created;
* `terminal_iff_done`: the end of the program, by the ends of the launched contexts;
* `waits_still`, `waits_kept`: a request that is not enabled has no transition of its own, and the steps of the others keep it with its bindings.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {st st' : Shared} {a c d : Nat} {r : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- **What the end of a context changes** (B7.11; S2 C7): its frame was alone; the completion is recorded by this very step; the other contexts keep their stacks and their lives; the live contexts whose initial frame has this frame as parent have its parent, and the others keep theirs. It gives no result, and registries do not change. -/
theorem finish_effect (hk : KInvCA st.S) (hs : Succ c (.finish : Demand Θ) st o w st') :
    c ≠ 0 ∧ (∃ f p, st.S.stk c = [f] ∧ st.S.ctxParent c = some p ∧ p ∈ st.S.frames ∧ p ≠ f ∧ ∀ e, st'.S.Live e → st'.S.ctxParent e = if st.S.ctxParent e = some f then some p else st.S.ctxParent e) ∧
      lifeOf st'.S c = some .done ∧ st'.S.stk c = [] ∧ (∀ e, e ≠ c → lifeOf st'.S e = lifeOf st.S e ∧ st'.S.stk e = st.S.stk e) ∧ st'.L = st.L ∧ w = (.normal, none) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hpre : TermPre Θ.ks.toK st.S c := hpre
  have hS : st'.S = termEffC st.S c := hS
  obtain ⟨f, hf⟩ := List.length_eq_one_iff.1 hpre.initialOnly
  obtain ⟨p, hp⟩ : ∃ p, st.S.ctxParent c = some p := by
    have := hpre.hasParent
    cases h : st.S.ctxParent c with
    | none => rw [h] at this; exact this.elim
    | some p => exact ⟨p, rfl⟩
  have hpp := hpre.hasParent
  rw [hp] at hpp
  obtain ⟨-, hr⟩ := termEffC_reparent hk.1.1.1 hpre.initialOnly (by rw [hp]; nofun)
  have hlt : c < st.S.C.length := Nat.lt_of_not_le fun h => by unfold SC.stk at hf; rw [List.getElem?_eq_none h] at hf; cases hf
  have hC : ∀ e : Nat, st'.S.C[e]? = ((st.S.C.modify c fun x => { x with stack := [], life := .done })[e]?).map fun x : Ctx => if x.life = .live ∧ x.parent = some ((st.S.stk c).headD 0) then { x with parent := some ((st.S.ctxParent c).getD 0) } else x := fun e => by
    rw [hS]; show (reparent _ _ _)[e]? = _; unfold reparent; rw [List.getElem?_map]
  refine ⟨hpre.nonInitial, ⟨f, p, hf, hp, hpp.1, fun e => hpp.2 (by rw [hf, e]; exact .head _), fun e he => ?_⟩, ?_, ?_, fun e he => ?_, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  · have := hr e (hS ▸ he)
    rw [hS, this, hf, hp]; rfl
  · unfold lifeOf; rw [hC c, List.getElem?_modify]
    obtain ⟨x, hx⟩ : ∃ x, st.S.C[c]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [hx]; simp
  · unfold SC.stk; rw [hC c, List.getElem?_modify]
    obtain ⟨x, hx⟩ : ∃ x, st.S.C[c]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [hx]; simp
  · have : ∀ e : Nat, e ≠ c → st'.S.C[e]? = (st.S.C[e]?).map fun x : Ctx => if x.life = .live ∧ x.parent = some ((st.S.stk c).headD 0) then { x with parent := some ((st.S.ctxParent c).getD 0) } else x := fun e he => by
      rw [hC e, List.getElem?_modify]; simp [Ne.symm he]
    unfold lifeOf SC.stk
    rw [this e he]
    cases st.S.C[e]? with
    | none => exact ⟨rfl, rfl⟩
    | some x => simp only [Option.map_some]; split <;> exact ⟨rfl, rfl⟩

/-- **Only a C7 records a completion**, and only that of its own context (B7.11; B5.9; S2 C7): no observation, no signal, no end of another frame, of the parent included. -/
theorem life_by_finish (hk : KInvCA st.S) (hs : Succ a r st o w st') (h₀ : lifeOf st.S c = some .live) (h₁ : lifeOf st'.S c = some .done) : a = c ∧ r = .finish := by
  have hl : c < st.S.C.length := lifeOf_ne_none.1 (by rw [h₀]; nofun)
  by_cases hr : r = .finish
  · subst hr
    refine ⟨Decidable.byContradiction fun hne => ?_, rfl⟩
    have := ((finish_effect hk hs).2.2.2.2.1 c (fun e => hne e.symm)).1
    rw [h₀, h₁] at this; cases this
  · exfalso
    have hne : st.S.stk c ≠ [] := hk.1.1.1.nonempty c (live_iff_life.2 h₀)
    have hstk := succ_stk hk hs
    have : st'.S.stk c ≠ [] := by
      cases r with
      | bootEnter | enter => rw [hstk.2 c]; split <;> first | exact List.cons_ne_nil _ _ | exact hne
      | bootExit | exit => rw [hstk.2 c]; split <;> first | exact hstk.1 | exact hne
      | launch => rw [hstk c (Nat.ne_of_lt hl)]; exact hne
      | finish => exact absurd rfl hr
      | _ => rw [hstk c]; exact hne
    have := live_iff_life.1 (SC.live_of_stk this)
    rw [h₁] at this; cases this

/-- **What a return beside live contexts changes** (B7.9–10; S2 C6): the live contexts whose initial frame has the frame that ends as parent have its caller as parent, and the others keep theirs. This creates no right, and waits for nobody. -/
theorem call_exit_effect (hk : KInvCA st.S) (hs : Succ c (.exit : Demand Θ) st o w st') :
    ∃ f g l, st.S.stk c = f :: g :: l ∧ st'.S.stk c = g :: l ∧ (∀ e, e ≠ c → st'.S.stk e = st.S.stk e) ∧ ∀ e, st'.S.Live e → st'.S.ctxParent e = if st.S.ctxParent e = some f then some g else st.S.ctxParent e := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = exitEffC st.S c := hS
  have hstk := succ_stk hk hs
  obtain ⟨-, hr⟩ := exitEffC_reparent hk.1.1.1 hstk.1
  obtain ⟨h₀, h⟩ := hstk
  obtain ⟨f, g, l, hl⟩ : ∃ f g l, st.S.stk c = f :: g :: l := by
    cases hl : st.S.stk c with
    | nil => rw [hl] at h₀; exact absurd rfl h₀
    | cons f l' => cases l' with
      | nil => rw [hl] at h₀; exact absurd rfl h₀
      | cons g l => exact ⟨f, g, l, rfl⟩
  refine ⟨f, g, l, hl, (h c).trans ((ite_eq_left rfl).trans (by rw [hl]; rfl)), fun e he => (h e).trans (ite_eq_right he), fun e he => ?_⟩
  have := hr e (hS ▸ he)
  rw [hS, this, hl]; rfl

/-- **A derivative that would survive without a surviving origin prevents the end** (B7.9–10; S1 §73.4), of a call as of a context: neither O7 nor C7 waits for it, nor ends it. -/
theorem end_needs_origin {j : Nat} {z : Authority} (hz : st.S.A[j]? = some z) (ho : z.origin ≠ none) (hj : Survives (st.S.view c) (st.S.view c).F.tail j) (hn : ∀ b ∈ st.S.flat.ancs j, ¬ Survives (st.S.view c) (st.S.view c).F.tail b) :
    ¬ Legal c (.exit : Demand Θ) st ∧ ¬ Legal c (.finish : Demand Θ) st := by
  have hlt := lt_of_getElem? hz
  have hn' : firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs j) = none := by
    unfold firstSurv
    exact List.find?_eq_none.2 fun b hb => by simpa using hn b hb
  have ho' : (st.S.view c).org j ≠ none := by unfold S3.org; rw [show (st.S.view c).A[j]? = some z from hz]; exact ho
  exact ⟨fun h => (h.1 : ExitPreC Θ.ks.toK st.S c).origins j (List.mem_range.2 hlt) hj ho' hn', fun h => (h.1 : TermPre Θ.ks.toK st.S c).origins j (List.mem_range.2 hlt) hj ho' hn'⟩

end

/-! ## In the machine (B1.3; B7.11–15) -/

section
variable {P : Program Θ Empty} {m : Mach} {σ : Config (Ctl Θ Empty)}

/-- **A request that is not enabled has no transition of its own** (B1.3; B7.14): neither a result, nor a step, nor an edge. Nothing is said of its physical attempts. -/
theorem waits_still {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (hn : ¬ Enabled d σ.st) {a : Act Θ Empty} {τ : RunState (Ctl Θ Empty)} (hs : Step P (Ext.empty Θ) m σ a τ) : a.ctx ≠ c := by
  intro e
  subst e
  have same : ∀ {q'}, σ.Q a.ctx = some q' → q' = q := fun h => Option.some.inj (h.symm.trans hq)
  cases hs with
  | tau hq' ht => cases same hq'; rw [request_of_tau ht] at hr; cases hr
  | op hq' hr' _ hout =>
    cases same hq'
    cases hr'.symm.trans hr
    obtain ⟨_, h, -⟩ := hout
    exact hn (kout_ok h.1 h.2.2.1).2.1
  | failed => exact (by assumption : Empty).elim
  | complete hq' hp => cases same hq'; unfold request at hr; rw [hp] at hr; cases hr
  | trap hq' hu hc =>
    cases same hq'
    unfold request at hr; rw [hc] at hr
    split at hr <;> simp_all [Phase.User]
  | exhausted hq' hr' _ => cases same hq'; cases hr'.symm.trans hr; exact hn trivial

/-- **The steps of the others keep a pending request**, with its operands and its continuation (B7.14; B1.1.3): it is classified again in the state that is reached. -/
theorem waits_kept (hσ : ControlLive σ) {σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hs : Step P (Ext.empty Θ) m σ a (.running σ')) {c : Nat} (hc : c ≠ a.ctx) {q : Ctl Θ Empty} (hq : σ.Q c = some q) : σ'.Q c = some q ∧ ∀ r, request P q = some r → (σ'.Q c).bind (request P) = some r := by
  have h := others_kept hσ hs hc hq
  exact ⟨h, fun r hr => by rw [h]; exact hr⟩

/-! ## The launched contexts (B7.11; B7.35, steps 4 and 5) -/

/-- The operation created a context. -/
def Act.Launch : Act Θ X → Bool
  | .op _ (.core (.launch _ _ _)) _ _ _ => true
  | _ => false

/-- The request creates a context. -/
def Demand.Creates : Demand Θ → Bool
  | .launch _ _ _ => true
  | _ => false

theorem succ_created {st st' : Shared} {a : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ a d st o w st') : st'.S.C.length = st.S.C.length + if d.Creates then 1 else 0 := by
  cases d with
  | launch ps s vs => rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; show (launchEff _ _ _ _ _).C.length = _; rw [launchEff_C]; simp [Demand.Creates]
  | _ => exact succ_contexts hs nofun

/-- **The contexts of an execution are the initial one and one for each successful creation of the history** (B7.35, steps 4 and 5; B7.11): after `k` successes `k` contexts have been created, `k = 0` included; an abandoned launch and a waiting request count for nothing. -/
theorem launched_count {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : σ.st.S.C.length = 1 + (h.filter fun x => x.2.Launch).length := by
  have hf : ∀ {s s' : RunState (Ctl Θ Empty)} {h : Trail Θ}, Run (Step P (Ext.empty Θ) m) s h s' → (sharedAt s').S.C.length = (sharedAt s).S.C.length + (h.filter fun x => x.2.Launch).length := by
    intro s s' h hr
    induction hr with
    | nil => rfl
    | cons hs _ ih =>
      rw [ih, List.filter_cons]
      cases hs with
      | @op _ _ r _ out _ _ _ hout =>
        cases r with
        | ext x => exact x.elim
        | core d =>
          obtain ⟨_, hsu, -⟩ := hout
          have := succ_created hsu
          refine (congrArg (· + _) (show _ = _ from this)).trans ?_
          cases d <;> simp [Act.Launch, Demand.Creates, sharedAt] <;> omega
      | failed => exact (by assumption : Empty).elim
      | tau | complete | trap | exhausted => rfl
  exact (hf hr).trans rfl

variable {N : Concert Θ Empty} {D : Roster → Dom Θ Empty}

/-- **In an accepted program each awaited context has been created** (B7.35, step 5; S2 C8): the target of a pending C8 is known, so it is one of the launched contexts, or the initial one. No supposed identity is observed. -/
theorem joined_created (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c d : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hj : request P q = some (.core (.join d))) :
    d < 1 + (h.filter fun x => x.2.Launch).length ∧ σ.st.S.Live c := by
  obtain ⟨h₁, h₂⟩ : JoinLegal σ.st.S c d := ((concurrent_safe hS hr (c := c)).2 q _ hq hj).1.1
  refine ⟨?_, h₁⟩
  rw [← launched_count hr]
  exact Nat.lt_of_not_le fun h => h₂ (List.getElem?_eq_none h)

/-- **Once the boot has recorded its completion, the program is over exactly when each launched context has ended** (B5.9; B7.13; S2 C7): a surviving independent task delays it, for ever if it does not end. The status of the entry, the end of its frame, and the completion of the boot come before, and are none of these ends. -/
theorem terminal_iff_done {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hb : BootCompleted σ) : NormalTerminal σ ↔ ∀ c, 0 < c → c < 1 + (h.filter fun x => x.2.Launch).length → lifeOf σ.st.S c = some .done := by
  rw [← launched_count hr]
  constructor
  · intro ⟨_, ht⟩ c hc hl
    exact (live_or_done (lifeOf_ne_none.2 hl)).resolve_left (ht c (Nat.ne_of_gt hc))
  · intro ht
    refine ⟨hb, fun c hc hl => ?_⟩
    have hlt := lifeOf_ne_none.1 (by rw [live_iff_life.1 hl]; nofun)
    have := ht c (Nat.pos_of_ne_zero hc) hlt
    rw [live_iff_life.1 hl] at this; cases this

/-- **In an accepted program the C7 is asked for an initial frame, alone** (B7.11; S2 C7): the nested calls have returned, the context is not the initial one, and each condition of the end holds in the state where it is asked, whatever the others have done. -/
theorem concurrent_finish (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hj : request P q = some (.core .finish)) :
    TermPre Θ.ks.toK σ.st.S c ∧ EndsOK c (.finish : Demand Θ) σ.st .exit := by
  have hl := ((concurrent_safe hS hr (c := c)).2 q _ hq hj).1
  exact ⟨hl.1, hl.2.2⟩

end

end Ern.ControlFlow
