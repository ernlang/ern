import Ern.ControlFlow.Fragment
import Ern.ConcurrencyModel.RefinementPinnedLive

/-!
# The local obligations of an accepted program (B8.4, point 1; B1.6–8; B5.9; B7.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.4, point 1: `InitOK`, `ElabOK`, `ContentPres` and `LocalPres`, on every prefix of `D(P)`, finite or infinite, ended, waiting, stopped or cut. No graph of events is there.

* `EndedCoherent`: a context whose life is over has neither control, nor frame, nor request, and each live one has a control (B1.6; B5.9);
* `LocalObligations`: what holds at a prefix: the inherited invariants, the contents, the relation of the state with the facts of the judgment, the provenance of the identities, and the obligations of each pending request;
* `Accepted.obliged`, `Accepted.local`: an accepted program satisfies them at each prefix of `D(P)`, with no `PendingReject`; `Accepted.init`: the case of the empty prefix;
* `Accepted.next`: each transition from there leads to another prefix, or is a global stop that the text or the exhaustion of the stack gives; `Accepted.waits`: a request that is not enabled waits, and nothing is a rejection;
* `terminal_still`, `waiting_not_terminal`: what a terminal configuration is, and what it is not. No progress and no termination is there.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **`EndedCoherent`** (B1.6; B5.9; Appendix A, P36; S2 C2, C3, C7): the live contexts are those that have a control, and each one has a frame; a context whose life is over, or that does not exist, has neither control, nor frame, nor request; one that has existed keeps its identity and the record of its completion; and the initial context lives, with the frame of the base under its other ones, after its entry too. -/
structure EndedCoherent (P : Program Θ Empty) (σ : Config (Ctl Θ Empty)) : Prop where
  live : ∀ c, σ.st.S.Live c → (∃ q, σ.Q c = some q) ∧ σ.st.S.stk c ≠ []
  over : ∀ c, ¬ σ.st.S.Live c → σ.Q c = none ∧ σ.st.S.stk c = [] ∧ (σ.Q c).bind (request P) = none
  kept : ∀ c < σ.st.S.C.length, ¬ σ.st.S.Live c → lifeOf σ.st.S c = some .done
  base : σ.st.S.Live 0 ∧ (σ.st.S.stk 0).getLast? = some 0

/-- What a request that ends something owes to the type of what it ends (B2.3.2; B3.7.3; B5.9). -/
def Concludes (c : Nat) (r : Demand Θ) (st : Shared) : Prop := match r with
  | .endV p => EndsOK c r st (.endV p)
  | .free p _ => EndsOK c r st (.free p)
  | .bootExit | .exit | .finish => EndsOK c r st .exit
  | .release x => Θ.EndAdmissible ⟨c, st⟩ (carrier st x) (.release x)
  | _ => True

/-- **`LocalObligations`** at the prefix `h` that reaches `σ` (B8.4, point 1).

* `kernel`, `pinned`, `library`: `WF3`, `Inv3`, `AnchorOrderHeld`, `NoOrphan` and `ConcurrentWF` (S2 C20), `I5`, and the invariants of the registries;
* `content`, `bound`: `StoredInv` and `HeldAtLeaf`; each number that the state contains is that of an identity that exists (B1.1.5; B3.9.1);
* `confined`: S2 C51.2(c), first part;
* `ended`: `EndedCoherent`;
* `named`: once the code has started, each control names existing identities only (B1.5);
* `related`: the state and the controls are in the relation of the facts of the judgment, for the uses of the contexts that the history has created: the preparation of the entry, or the joint invariant with the common one of the terms (B7.1);
* `legal`, `closing`, `orderly`: the next request of each context, which waits or not: it is legal, it does not fail, the end that it announces is admissible, and it is disciplined after what its context has done (B1.2; B2.3.2; B3.7.3; B7.2; B7.21; B7.33);
* `launches`: the public contract of a creation is ready where it is asked (B7.1; B7.3). -/
structure LocalObligations (Γ : Judging Θ) (P : Program Θ Empty) (h : Trail Θ) (σ : Config (Ctl Θ Empty)) : Prop where
  kernel : KInvCA σ.st.S
  pinned : I5 Θ.ks.toK σ.st.S.flat
  library : LibInv Θ.L σ.st.kern
  content : ContentInv Θ σ.st
  bound : IdsBound σ.st.S
  confined : ConfinedOnce Θ.ks σ.st
  ended : EndedCoherent P σ
  named : ∀ c q, σ.Q c = some q → q.phase.Begun → NamesExisting σ
  related : ∃ ρ : Roster, (∀ c, Enrolled ρ P c h) ∧ ∃ B A C Out O, Γ.terms.Enters (Γ.domain ρ) ρ (Ext.empty Θ) .typed P B A C Out O ∧
    ((∃ k st, Preparing (Γ.domain ρ) P B (records h σ.st) σ k st) ∨ Concerted Γ.terms (Γ.domain ρ) .typed P ρ Out (records h σ.st) σ)
  legal : ∀ c q r, σ.Q c = some q → request P q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st
  closing : ∀ c q r, σ.Q c = some q → request P q = some (.core r) → Concludes c r σ.st
  orderly : ∀ c q r, σ.Q c = some q → request P q = some (.core r) → ∃ ρ : Roster, (∀ c', Enrolled ρ P c' h) ∧ (Γ.terms.crew ρ).Orderly c ((records h σ.st).filter (·.ownOp c)) r σ.st
  launches : ∀ c q cl x, σ.Q c = some q → q.phase.User → q.cur = .run (.launch cl x) → ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering), Γ.terms.tasks F.name = some K ∧ P.resolve F.name = some F ∧
    P.launching q.env cl = some (F, t) ∧ t.Boards K.pact.sig ∧ K.pact.pre (K.param c t σ.st) c t σ.st

section
variable {Γ : Judging Θ} {P : Program Θ Empty}

theorem Accepted.contract (hA : Accepted Γ P) : InitContract P := (hA.safe.accepted fun _ => none).formed

/-- **`EndedCoherent` holds in each configuration that the machine reaches** (B1.6; B5.9), accepted or not. -/
theorem ended_run {m : Mach} (hP : InitContract P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : EndedCoherent P σ := by
  have hi := init_contentInv hP
  have hl := controlLive_run (Ext.empty_lawful m) hi.2 hr
  have hk := ((contentInv_run hP.disjoint Ext.empty_keepsContent hr hi.1).2 σ (.inl rfl)).kernel
  refine ⟨fun c hc => ⟨Option.ne_none_iff_exists'.1 ((hl c).2 hc), hk.1.1.1.nonempty c hc⟩, fun c hc => ?_, fun c hc hl => ?_, base_never_exits hP (Ext.empty_lawful m) hr⟩
  · have hq : σ.Q c = none := Classical.byContradiction fun h => hc ((hl c).1 h)
    exact ⟨hq, Classical.byContradiction fun h => hc (SC.live_of_stk h), by rw [hq]; rfl⟩
  · cases hlf : lifeOf σ.st.S c with
    | none => exact absurd hlf (lifeOf_ne_none.2 hc)
    | some x => cases x with
      | live => exact absurd (live_iff_life.2 hlf) hl
      | done => rfl

/-- **The local obligations hold at each prefix of each execution of an accepted program** (B8.4, point 1), and no pending request is a rejection. -/
theorem Accepted.obliged (hA : Accepted Γ P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ)) :
    LocalObligations Γ P h σ ∧ ∀ c, ¬ Pending P (Ext.empty Θ) σ c .reject := by
  have hP := hA.contract
  have hi := init_contentInv hP
  have hc := (contentInv_run hP.disjoint Ext.empty_keepsContent hr hi.1).2 σ (.inl rfl)
  have ht := run_public (Ext.empty_lawful _) hr rfl _ (.inl rfl)
  have typed := (concurrent_typed hA.safe (t := .fin h (.running σ)) ⟨hP, hr⟩).2 h σ
  refine ⟨⟨hc.kernel, reached_i5 hP.disjoint hP.statics ht.restricted.run, (trace_inv hP.disjoint ht.restricted hi.1.kernel (init_library hP)).2, hc, (run_idsBound hP hr).2, concurrent_confined hA.safe hr, ended_run hP hr,
    fun c q hq hb => names_run_at hA.grounded hr hq hb, ?_, fun c q r hq hr' => (concurrent_safe hA.safe hr).2 q r hq hr', fun c q r hq hr' => ?_, fun c q r hq hr' => ?_, fun c q cl x hq hu hcur => concurrent_launch hA.safe hr hq hu hcur⟩, fun c => (concurrent_safe hA.safe hr).1⟩
  · obtain ⟨ρ, hρ⟩ := enrolls hr
    exact ⟨ρ, hρ, concurrent_state hA.safe hr hρ⟩
  · have := (typed c q r (.inl ⟨rfl, rfl⟩) hq hr').2.2
    unfold Concludes; split <;> simp_all
  · obtain ⟨ρ, h₁, -, h₂⟩ := concurrent_orderly hA.safe hr hq hr'
    exact ⟨ρ, h₁, h₂⟩

/-- **On `D(P)`** (B1.8; B8.4, point 1): at each cut of each pre-execution, the infinite ones and those that no graph admits included. -/
theorem Accepted.local (hA : Accepted Γ P) {t : Trace Θ Empty} (ht : TypedPre P (Ext.empty Θ) t) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hc : t.Cut h (.running σ)) : LocalObligations Γ P h σ ∧ ∀ c, ¬ Pending P (Ext.empty Θ) σ c .reject :=
  hA.obliged (ht.cut hc).2

/-- `InitOK` (B8.4, point 1): at the start. -/
theorem Accepted.init (hA : Accepted Γ P) : LocalObligations Γ P [] P.init := (hA.obliged (.nil _)).1

/-- **Each transition from such a prefix leads to another one** (B1.1.4; B8.4, `LocalPres` and `ContentPres`), or it is a global stop, which keeps the configuration: a `trap` of the text, or the exhaustion of the stack at a legal O6 (B1-D01; B5.7.1). -/
theorem Accepted.next (hA : Accepted Γ P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ)) {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (hs : Step P (Ext.empty Θ) .typed σ a s) :
    (∃ σ', s = .running σ' ∧ LocalObligations Γ P (h ++ [(σ, a)]) σ' ∧ ∀ c, ¬ Pending P (Ext.empty Θ) σ' c .reject) ∨ (s = .stopped σ ∧ ((∃ c q, a = .trap c ∧ σ.Q c = some q ∧ q.cur = .run .trap) ∨ ∃ c ps u, a = .exhausted c ∧ Legal c (.enter ps u : Demand Θ) σ.st)) := by
  cases hs with
  | trap hq _ hc => exact .inr ⟨rfl, .inl ⟨_, _, rfl, hq, hc⟩⟩
  | exhausted _ _ hl => exact .inr ⟨rfl, .inr ⟨_, _, _, rfl, hl⟩⟩
  | tau h₁ h₂ => exact .inl ⟨_, rfl, hA.obliged (run_then hr rfl (.tau h₁ h₂))⟩
  | op h₁ h₂ h₃ h₄ => exact .inl ⟨_, rfl, hA.obliged (run_then hr rfl (.op h₁ h₂ h₃ h₄))⟩
  | failed h₁ h₂ h₃ => exact .inl ⟨_, rfl, hA.obliged (run_then hr rfl (.failed h₁ h₂ h₃))⟩
  | complete h₁ h₂ => exact .inl ⟨_, rfl, hA.obliged (run_then hr rfl (.complete h₁ h₂))⟩

/-- **A pending request of an accepted program succeeds or waits** (B1.2; B1.3; B7.14): it is neither a rejection nor a failure. If it is enabled, each observation that the typed machine admits has its transition; if not, it has none of its own, and each transition of another context keeps it. -/
theorem Accepted.waits (hA : Accepted Γ P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} {r : Demand Θ} (hq : σ.Q c = some q) (hreq : request P q = some (.core r)) :
    (Enabled r σ.st ∧ Pending P (Ext.empty Θ) σ c .ok ∧ ∀ o, Adm .typed r σ.st o → ∃ a σ', a.ctx = c ∧ Step P (Ext.empty Θ) .typed σ a (.running σ')) ∨
      (¬ Enabled r σ.st ∧ Pending P (Ext.empty Θ) σ c .waiting ∧ ∀ a s, Step P (Ext.empty Θ) .typed σ a s → a.ctx ≠ c ∧ ∀ σ', s = .running σ' → σ'.Q c = some q) := by
  obtain ⟨hl, hf⟩ := (hA.obliged hr).1.legal c q r hq hreq
  have hlive := controlLive_run (Ext.empty_lawful _) (init_contentInv hA.contract).2 hr
  by_cases he : Enabled r σ.st
  · exact .inl ⟨he, ⟨q, _, hq, hreq, hl, he, hf⟩, fun o ho => ⟨_, _, rfl, step_native hq hreq hl he hf ho⟩⟩
  · refine .inr ⟨he, ⟨q, _, hq, hreq, hl, he⟩, fun a s hs => ⟨waits_still hq hreq he hs, ?_⟩⟩
    rintro σ' rfl
    exact (waits_kept hlive hs (Ne.symm (waits_still hq hreq he hs)) hq).1

end

section
variable {P : Program Θ Empty} {σ : Config (Ctl Θ Empty)}

/-- **A terminal configuration has no transition and no request, thus no wait** (B1.6; B5.9). -/
theorem terminal_still (he : EndedCoherent P σ) (ht : NormalTerminal σ) : (∀ c, (σ.Q c).bind (request P) = none) ∧ ∀ (m : Mach) a s, ¬ Step P (Ext.empty Θ) m σ a s := by
  obtain ⟨⟨q₀, hq₀, hp⟩, hn⟩ := ht
  have hreq : request P q₀ = none := by unfold request; rw [hp]
  have at_ : ∀ {c q}, σ.Q c = some q → q = q₀ := fun {c q} hq => by
    by_cases hc : c = 0
    · subst hc; exact Option.some.inj (hq.symm.trans hq₀)
    · rw [(he.over c (hn c hc)).1] at hq; cases hq
  have hu : ¬ q₀.phase.User := by rw [hp]; exact id
  refine ⟨fun c => ?_, fun m a s hs => ?_⟩
  · cases hq : σ.Q c with
    | none => rfl
    | some q => rw [at_ hq]; exact hreq
  · cases hs with
    | tau h₁ h₂ => cases at_ h₁; exact hu (tauStep_iff.1 h₂).1
    | op h₁ h₂ => cases at_ h₁; rw [hreq] at h₂; cases h₂
    | failed h₁ h₂ => cases at_ h₁; rw [hreq] at h₂; cases h₂
    | complete h₁ h₂ => cases at_ h₁; rw [hp] at h₂; cases h₂
    | trap h₁ h₂ => cases at_ h₁; exact hu h₂
    | exhausted h₁ h₂ => cases at_ h₁; rw [hreq] at h₂; cases h₂

/-- **A configuration where a context waits is not terminal** (B1.3; B1.6; B7.14), were it without any transition. -/
theorem waiting_not_terminal (he : EndedCoherent P σ) {c : Nat} {k : OpClass} (hw : Pending P (Ext.empty Θ) σ c k) : ¬ NormalTerminal σ := fun ht => by
  obtain ⟨q, r, hq, hr, -⟩ := hw
  have := (terminal_still he ht).1 c
  rw [hq, Option.bind_some, hr] at this; cases this

end

end Ern.ControlFlow
