import Ern.ControlFlow.Standing
import Ern.ControlFlow.Window
import Ern.ControlFlow.Renumber

/-!
# An execution of an accepted program, step by step (B1.6; B1.8; B7.2; B8.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.6, B1.8, B7.2 and B8.4. What holds in each configuration that the typed machine reaches from the start of an accepted program of the fragment, and what the history says of its successive steps.

* `Arrives`: the machine reaches the configuration; `Arrives.facts` and the following ones: the obligations of B8.4, point 1, and what the condition of formation gives;
* `Unrolled`: the configurations and the steps of a recorded execution, with those who act and the history.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-- The typed machine reaches the configuration from the start of the program (B1.6; B1.8). -/
def Arrives (P : Program Θ Empty) (σ : Config (Ctl Θ Empty)) : Prop := ∃ h, Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ)

section
variable {σ σ' : Config (Ctl Θ Empty)}

theorem Arrives.next (h : Arrives P σ) {a : Act Θ Empty} (hs : Step P (Ext.empty Θ) .typed σ a (.running σ')) : Arrives P σ' := let ⟨_, hr⟩ := h; ⟨_, hr.append (.cons hs (.nil _))⟩

/-- The invariants of B8.4, point 1, there. -/
structure Soundly (Γ : Judging Θ) (P : Program Θ Empty) (B : Bounds) (σ : Config (Ctl Θ Empty)) : Prop where
  kernel : KInvCA σ.st.S
  library : LibInv Θ.L σ.st.kern
  content : ContentInv Θ σ.st
  confined : ConfinedOnce Θ.ks σ.st
  live : ControlLive σ
  legal : ∀ c q r, σ.Q c = some q → request P q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st
  worded : Worded B P σ
  seated : ∀ c q, σ.Q c = some q → q.Seated σ.st.S
  scope : (∀ q, σ.Q 0 = some q → q.phase.Begun) → P.scope.Le (idsOf σ.st.S)

theorem Arrives.soundly (hA : Accepted Γ P) (hB : Fragment B P) (h : Arrives P σ) : Soundly Γ P B σ := by
  obtain ⟨t, hr⟩ := h
  obtain ⟨hl, -⟩ := hA.obliged hr
  refine ⟨hl.kernel, hl.library, hl.content, hl.confined, fun c => ⟨fun hq => ?_, fun hv => ?_⟩, hl.legal, discreet_run hB.discreet hr, seated_run hA.grounded hr, fun hb => ?_⟩
  · exact Classical.byContradiction fun hn => hq (hl.ended.over c hn).1
  · obtain ⟨⟨q, hq⟩, -⟩ := hl.ended.live c hv; rw [hq]; nofun
  · obtain ⟨h₁, h₂⟩ := scope_run hr hb
    exact ⟨fun a ha => Nat.lt_of_lt_of_le ha h₁, fun p hp => Nat.lt_of_lt_of_le hp h₂⟩

/-- Where a second context has existed, the code of the entry has started (B1.6; B7.3). -/
theorem Soundly.begun (h : Soundly Γ P B σ) (hC : σ.st.S.C.length ≠ 1) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) : q.phase.Begun := fun n hp => by
  by_cases hc : c = 0
  · subst hc; exact hC ((h.worded.entry q hq).2.1 ⟨n, hp⟩)
  · rw [(h.worded.tasks c q hc hq).1] at hp; cases hp

/-- The declared user code asks for identities that its control names (B2.1.4; B4.1; B5.9.1). -/
theorem asks_inside {R : IdSet} {q : Ctl Θ Empty} (hi : q.Inside R .none []) (hb : q.phase.Begun) (hst : ∀ t, P.status = some t → (R.auth t.a ∧ R.place t.p) ∧ R.auth t.r ∧ R.place t.d) {d : Demand Θ} (hr : request P q = some (.core d)) : d.Inside R := by
  by_cases hu : q.phase.User
  · rcases hi.request hu hr with ⟨d', hd, h | h | h⟩ | ⟨h, -⟩ | ⟨t, ht, hd⟩
    · cases hd; exact h
    · obtain ⟨_, _, u, -, -, h, -⟩ := h; exact h.elim
    · obtain ⟨_, _, _, _, _, _, -, -, -, -, ⟨o, -, ho⟩, -⟩ := h; exact (over_op ho).elim
    · exact absurd rfl h.1
    · cases hd; exact hst t ht.1
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | prep n => exact absurd rfl (hb n)
    | entry | body => exact absurd trivial hu
    | returned | completed => cases cur <;> cases hr
    | delivered => cases cur with
      | run p => cases p with
        | skip => cases k with
          | nil => cases hr; exact trivial
          | cons => cases hr
        | _ => cases hr
      | _ => cases hr

/-- **The transitions to a running configuration** (B1.1.3; B1.2): a step without request, that keeps the shared state, or a successful operation. -/
theorem step_shapes {m : Mach} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∃ c q q', σ.Q c = some q ∧ (a = .tau c ∧ tauStep q = some q' ∨ a = .complete ∧ c = 0 ∧ q.phase = .returned ∧ q' = { q with phase := .completed }) ∧ σ' = σ.next c ⟨some q', none⟩ σ.st) ∨
      ∃ c q d o w, a = .op c (.core d) o (labels σ.st c d o) ((P.born q σ.st.S).map Prod.fst) ∧ σ.Q c = some q ∧ request P q = some (.core d) ∧ Adm m d σ.st o ∧ Succ c d σ.st o w σ'.st ∧
        σ' = σ.next c ⟨if d.retires then none else some (resumeDone P q w.1 w.2), P.born q σ.st.S⟩ σ'.st := by
  cases h with
  | tau hq ht => exact .inl ⟨_, _, _, hq, .inl ⟨rfl, ht⟩, rfl⟩
  | complete hq hp => exact .inl ⟨_, _, _, hq, .inr ⟨rfl, rfl, hp, rfl⟩, rfl⟩
  | failed => exact (by assumption : Empty).elim
  | @op c q r o out hq hr ho hout =>
    cases r with
    | ext x => exact x.elim
    | core d =>
      obtain ⟨res, hs, hw, hlb, hf, hrt⟩ := hout
      have hb : P.brings q σ.st.S out = P.born q σ.st.S := by unfold Program.brings; rw [hf]; rfl
      refine .inr ⟨c, q, d, o, res, by rw [hlb, hb], hq, hr, ho, hs, ?_⟩
      show σ.next c ⟨_, _⟩ out.st = σ.next c ⟨_, _⟩ out.st
      rw [hb, hrt, hw]; rfl

/-- What is legal in such a configuration, and waits for nothing, is done there (B1.2; B1.3), for an observation of its form. -/
theorem Soundly.doable (h : Soundly Γ P B σ) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} {o : Obs} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (he : Enabled d σ.st) (ho : Shape σ.st.S d o) : ∃ w s, Succ c d σ.st o w s := by
  obtain ⟨hl, hf⟩ := h.legal c q d hq hr
  exact ⟨_, effect c d o σ.st, ho, hl.2, ((kout_agrees ho he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩

/-! ## Two contexts whose requests are both pending (B7.22; S2 C35, C43–C46) -/

/-- **A context has a capability on each leaf that its request changes** (S2 C22.6, C43), but for a creation. -/
theorem Demand.Alters.grasps {st : Shared} {d : Demand Θ} {l : Nat} (h : d.Alters st.S l) (hw : ∀ a b p, d = .install a b p → isLeaf st.S.P p ∧ p < st.S.P.length) (hn : ¬ d.Launches) : d.Grasps st l .observe := by
  cases d with
  | store | rmw | cas => exact ⟨h, rfl⟩
  | install a b p => cases h; obtain ⟨h₁, h₂⟩ := hw a b l rfl; exact mem_footprint.2 ⟨h₂, h₁, h₂, .inl rfl⟩
  | write | endV | transfer => exact h
  | launch => exact absurd trivial hn
  | _ => exact h.elim

/-- **A request that is pending in the same configuration changes no ordinary leaf on which another context has a capability** (B7.22; S2 C35, C38, C45). -/
theorem Soundly.apart (h : Soundly Γ P B σ) {a c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q a = some q) (hr : request P q = some (.core d)) (hac : c ≠ a) {l : Nat} (hc : cap σ.st.S σ.st.L.reg c l ≠ none) (ho : Ordinary Θ l) : ¬ d.Alters σ.st.S l := by
  have key : ∀ o, Enabled d σ.st → Shape σ.st.S d o → ¬ d.Alters σ.st.S l := fun o he hs => by
    obtain ⟨w, s, hs⟩ := h.doable hq hr he hs
    exact foreign_apart h.kernel hs h.confined hac hc ho
  cases d with
  | write | endV | install | store => exact key .none trivial rfl
  | transfer | launch => obtain ⟨o, ho⟩ := relays_inhabited _; exact key o trivial ho
  | rmw => exact key (.val 0) trivial trivial
  | cas => exact key (.cas 0 false) trivial trivial
  | _ => exact id

end

/-! ## The steps of a recorded execution (B1.8; B8.4) -/

/-- **A recorded execution of the typed machine, step by step** (B1.8; B7.23–25): its steps, that a global stop does not count among; who acts at each point; and its history, whose successes are its operations. -/
structure Unrolled (P : Program Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) : Prop where
  start : cfg 0 = P.init
  step : ∀ i a, going acts i = some a → Step P (Ext.empty Θ) .typed (cfg i) a (.running (cfg (i + 1)))
  rest : ∀ i, going acts i = none → cfg (i + 1) = cfg i
  who : ∀ i a, going acts i = some a → doer acts more i = some a.ctx
  log : ∀ i c d o lbls new, going acts i = some (.op c (.core d) o lbls new) → annals cfg acts more i = some (.done c d o (cfg i).st (cfg (i + 1)).st)
  logged : ∀ i c d o st st', annals cfg acts more i = some (.done c d o st st') → (∃ lbls new, going acts i = some (.op c (.core d) o lbls new)) ∧ st = (cfg i).st ∧ st' = (cfg (i + 1)).st

section
variable {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)}

theorem Records.unrolled {t : Trace Θ Empty} (hP : InitContract P) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) : Unrolled P cfg acts more := by
  obtain ⟨hp, h₀⟩ := h.proceeds hP ht
  have idle : ∀ i a, going acts i = some a → more i = none ∧ acts i = some a := fun i a ha => by
    have ha' : acts i = some a := (Option.filter_eq_some_iff.1 ha).1
    refine ⟨?_, ha'⟩
    cases hm : more i with
    | none => rfl
    | some x => have := h.apart i x hm; rw [ha'] at this; cases this
  refine ⟨h₀, hp.step, hp.rest, fun i a ha => ?_, fun i c d o lbls new ha => ?_, fun i c d o st st' hx => ?_⟩
  · obtain ⟨h₁, h₂⟩ := idle i a ha
    unfold doer; rw [h₁, h₂]; rfl
  · obtain ⟨h₁, -⟩ := idle i _ ha
    show (more i).or ((going acts i).bind _) = _
    rw [h₁, ha]; rfl
  · replace hx : (more i).or ((going acts i).bind fun a => happens a (cfg i).st (cfg (i + 1)).st) = some (.done c d o st st') := hx
    cases hm : more i with
    | some x => rw [hm] at hx; cases hx; exact absurd hm (h.added.only i _ _ _ _ _)
    | none =>
      rw [hm] at hx
      cases ha : going acts i with
      | none => rw [ha] at hx; cases hx
      | some a =>
        rw [ha] at hx
        replace hx : happens a (cfg i).st (cfg (i + 1)).st = some (.done c d o st st') := hx
        cases a with
        | op c' r o' lbls new => cases r with
          | ext x => exact x.elim
          | core d' => cases hx; exact ⟨⟨_, _, rfl⟩, rfl, rfl⟩
        | _ => cases hx

theorem Unrolled.arrives (h : Unrolled P cfg acts more) : ∀ i, Arrives P (cfg i)
  | 0 => ⟨[], by rw [h.start]; exact .nil _⟩
  | i + 1 => by
    cases ha : going acts i with
    | none => rw [h.rest i ha]; exact h.arrives i
    | some a => exact (h.arrives i).next (h.step i a ha)

/-- No context is forgotten (S2 C2, C4). -/
theorem Unrolled.contexts (h : Unrolled P cfg acts more) {i j : Nat} (hij : i ≤ j) : (cfg i).st.S.C.length ≤ (cfg j).st.S.C.length := by
  refine grows_le (f := fun k => (cfg k).st.S.C.length) (fun k => ?_) hij
  show (cfg k).st.S.C.length ≤ (cfg (k + 1)).st.S.C.length
  cases ha : going acts k with
  | none => rw [h.rest k ha]; exact Nat.le_refl _
  | some a =>
    rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, _, _, _, _, hs, _⟩
    · rw [e]; exact Nat.le_refl _
    · rw [succ_created hs]; split <;> omega

/-- **What the images of some steps leave to a context that does none of them** (B7.2.2; S2 C45, L1): a configuration that the machine reaches, the same places and their structure, and a capability that does not decrease. -/
theorem Replay.foreign (hP : InitContract P) {K : Nat → Prop} {φ : Relabel} {i n : Nat} {σ' : Config (Ctl Θ Empty)} (h : Replay P cfg acts K φ i n σ') (hi : Arrives P (cfg i)) {c : Nat} (hc : ∀ j a, i ≤ j → j < n → K j → going acts j = some a → a.ctx ≠ c) :
    i ≤ n ∧ Arrives P σ' ∧ Extends (cfg i).st.S.P σ'.st.S.P ∧ ∀ l, capRank (cap (cfg i).st.S (cfg i).st.L.reg c l) ≤ capRank (cap σ'.st.S σ'.st.L.reg c l) := by
  induction h with
  | start => exact ⟨Nat.le_refl _, hi, .refl _, fun _ => Nat.le_refl _⟩
  | skip h _ ih => obtain ⟨h₁, h₂⟩ := ih fun j a hj hn => hc j a hj (Nat.lt_succ_of_lt hn); exact ⟨Nat.le_succ_of_le h₁, h₂⟩
  | @step n σ σ₁ a a' h hk ha him hs ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih fun j a hj hn => hc j a hj (Nat.lt_succ_of_lt hn)
    have hE := Ext.empty_lawful (Θ := Θ) .typed
    have hne : a'.ctx ≠ c := by
      have := hc n a h₁ (Nat.lt_succ_self n) hk ha
      have e : a'.ctx = a.ctx := by
        cases a with
        | tau c => cases a' <;> first | exact him | exact him.elim
        | op c r => cases r with
          | ext x => exact x.elim
          | core d => cases a' <;> first | exact him.1 | exact him.elim
        | complete => cases a' <;> first | rfl | exact him.elim
        | _ => cases a' <;> exact him.elim
      rw [e]; exact this
    refine ⟨Nat.le_succ_of_le h₁, h₂.next hs, ?_, fun l => Nat.le_trans (h₄ l) ?_⟩
    · refine h₃.trans ?_
      rcases step_shapes hs with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, _, _, _, _, hsu, _⟩
      · rw [e]; exact .refl _
      · exact succ_extends hsu
    · obtain ⟨t, hr⟩ := h₂
      exact foreign_rank_trace hP.disjoint hP.statics (step_trace hE hs) (run_public hE hr rfl _ (.inl rfl)) fun x hx => by rw [step_requests hs x hx]; exact hne

end

end Ern.ControlFlow
