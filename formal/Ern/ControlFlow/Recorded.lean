import Ern.ControlFlow.Sourced
import Ern.ControlFlow.Pointer

/-!
# From a pre-execution to its history of events (B1.8; B7.23–25; B8.3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.8, B7.23–25 and B8.3. A pre-execution is a finite or an infinite sequence of transitions; its events come from these transitions, and from what a realization adds between them: the attempts of the pending requests, and the private phases of an operation that the program stops.

* `Timeline`: the transitions of the pre-execution, at some points of a time where other things can happen; a transition without event, a point where nothing happens and the end of the pre-execution stay distinct;
* `Records`: a time of the pre-execution, with the additions of a realization; `Records.proceeds`, `Records.unfolding`: its operations are a history on its states, and the global stop leaves the last configuration;
* `Timeline.plain`: each pre-execution has one, without addition;
* `Records.producer`, `Records.produces`: each event has its producer: the transition with its context, its control and its request, or the attempt, or the private phase, and its position there; and each position of a producer has its event.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-! ## The points of a pre-execution -/

namespace Trace
variable {X : Type}

/-- The transition of rank `k`, with the configuration before it. -/
def at? : Trace Θ X → Nat → Option (Config (Ctl Θ X) × Act Θ X)
  | .fin h _, k => h[k]?
  | .inf σ a, k => some (σ k, a k)

/-- The last configuration of a finite pre-execution; a global stop keeps it (B1-D01). -/
def last? : Trace Θ X → Option (Config (Ctl Θ X))
  | .fin _ (.running σ) | .fin _ (.stopped σ) => some σ
  | .inf _ _ => none

end Trace

/-- The transition is a global stop of the program (B1-D01; B5.7.1). -/
def Act.Stops {X : Type} : Act Θ X → Bool
  | .trap _ | .exhausted _ => true
  | _ => false

/-- The transitions but the global stop, which gives no next configuration. -/
def going {X : Type} (acts : Nat → Option (Act Θ X)) (i : Nat) : Option (Act Θ X) := (acts i).filter fun a => !a.Stops

/-- **A time of the pre-execution `t`** (B1.8; B7.23–25): each transition of `t` takes place at one point, in the order of `t`, and nothing else is a transition. The other points keep the configuration: they are neither transitions without event, nor an end. After the last transition the time stays at the last configuration. -/
structure Timeline (t : Trace Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (τ : Nat → Nat) : Prop where
  mono : ∀ k, τ k < τ (k + 1)
  takes : ∀ k σ a, t.at? k = some (σ, a) → cfg (τ k) = σ ∧ acts (τ k) = some a
  only : ∀ i a, acts i = some a → ∃ k σ, i = τ k ∧ t.at? k = some (σ, a)
  rest : ∀ i, acts i = none → cfg (i + 1) = cfg i
  last : ∀ σ, t.last? = some σ → ∀ i, (∀ k p, t.at? k = some p → τ k < i) → cfg i = σ

namespace Timeline
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {τ : Nat → Nat}

theorem mono_lt (h : Timeline t cfg acts τ) {k l : Nat} (hkl : k < l) : τ k < τ l := by
  induction hkl with
  | refl => exact h.mono k
  | step _ ih => exact Nat.lt_trans ih (h.mono _)

theorem mono_le (h : Timeline t cfg acts τ) {k l : Nat} (hkl : k ≤ l) : τ k ≤ τ l := (Nat.eq_or_lt_of_le hkl).elim (fun e => e ▸ Nat.le_refl _) fun h' => Nat.le_of_lt (h.mono_lt h')

/-- The configuration is the same between two points without a transition. -/
theorem still (h : Timeline t cfg acts τ) {i j : Nat} (hij : i ≤ j) (hn : ∀ m, i ≤ m → m < j → acts m = none) : cfg j = cfg i := by
  induction hij with
  | refl => rfl
  | @step j hij ih => exact (h.rest j (hn j hij (Nat.lt_succ_self j))).trans (ih fun m h₁ h₂ => hn m h₁ (Nat.lt_succ_of_lt h₂))

/-- **Each pre-execution has its own time**, where only its transitions take place. -/
theorem plain (t : Trace Θ Empty) (hne : t.at? 0 = none → t.last? ≠ none) : ∃ cfg acts, Timeline t cfg acts id ∧ ∀ i, acts i = (t.at? i).map (·.2) := by
  -- the ranks of a pre-execution have no hole
  have hole : ∀ {k l p}, t.at? l = some p → k ≤ l → ∃ p', t.at? k = some p' := fun {k l p} hl hk => by
    cases t with
    | inf σ a => exact ⟨_, rfl⟩
    | fin h s => exact ⟨_, List.getElem?_eq_getElem (Nat.lt_of_le_of_lt hk (List.getElem?_eq_some_iff.1 hl).1)⟩
  obtain ⟨σ₀, h₀⟩ : ∃ σ₀, ∀ σ, t.last? = some σ → σ₀ = σ := by
    cases hl : t.last? with
    | none =>
      cases h0 : t.at? 0 with
      | none => exact absurd hl (hne h0)
      | some p => exact ⟨p.1, nofun⟩
    | some σ => exact ⟨σ, fun _ h => Option.some.inj h⟩
  refine ⟨fun i => ((t.at? i).map (·.1)).getD σ₀, fun i => (t.at? i).map (·.2), ⟨fun k => Nat.lt_succ_self k, fun k σ a h => ?_, fun i a h => ?_, fun i h => ?_, fun σ hσ i hi => ?_⟩, fun _ => rfl⟩
  · show ((t.at? k).map (·.1)).getD σ₀ = σ ∧ _; rw [h]; exact ⟨rfl, by simp [h]⟩
  · obtain ⟨⟨σ, a'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
    cases h₂; exact ⟨i, σ, rfl, h₁⟩
  · have h₁ : t.at? i = none := by simpa using h
    have h₂ : t.at? (i + 1) = none := by
      cases h₂ : t.at? (i + 1) with
      | none => rfl
      | some p => obtain ⟨p', h⟩ := hole h₂ (Nat.le_succ i); rw [h₁] at h; cases h
    show ((t.at? (i + 1)).map (·.1)).getD σ₀ = ((t.at? i).map (·.1)).getD σ₀; rw [h₁, h₂]
  · have : t.at? i = none := by
      cases h : t.at? i with
      | none => rfl
      | some p => exact absurd (hi i p h) (Nat.lt_irrefl _)
    show ((t.at? i).map (·.1)).getD σ₀ = σ; rw [this]; exact h₀ σ hσ

/-- The same transitions, one point later. -/
theorem later (h : Timeline t cfg acts τ) : Timeline t (fun i => cfg (i - 1)) (fun i => if i = 0 then none else acts (i - 1)) fun k => τ k + 1 where
  mono k := Nat.succ_lt_succ (h.mono k)
  takes k σ a hk := by simpa using h.takes k σ a hk
  only i a hi := by
    cases i with
    | zero => cases hi
    | succ i => obtain ⟨k, σ, e, hk⟩ := h.only i a (by simpa using hi); exact ⟨k, σ, congrArg (· + 1) e, hk⟩
  rest i hi := by
    cases i with
    | zero => rfl
    | succ i => exact h.rest i (by simpa using hi)
  last σ hσ i hi := h.last σ hσ (i - 1) fun k p hk => by have := hi k p hk; omega

end Timeline

/-! ## The transitions of a pre-execution -/

section
variable {P : Program Θ Empty} {m : Mach} {t : Trace Θ Empty} {σ₀ : Config (Ctl Θ Empty)}

/-- A transition that is no global stop leads to a running configuration (B1-D01). -/
theorem step_going {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) : (a.Stops = false ∧ ∃ σ', s = .running σ') ∨ (a.Stops = true ∧ s = .stopped σ) := by
  cases h with
  | trap | exhausted => exact .inr ⟨rfl, rfl⟩
  | _ => exact .inl ⟨rfl, _, rfl⟩

/-- The elements of a finite run are its successive transitions. -/
theorem run_at {κ α : Type} {S : Config κ → α → RunState κ → Prop} {s s' : RunState κ} {h : List (Config κ × α)} (hr : Run S s h s') : (∀ σ a, h[0]? = some (σ, a) → s = .running σ) ∧ (h = [] → s = s') ∧
    ∀ (k : Nat) σ a, h[k]? = some (σ, a) → ∃ s₁, S σ a s₁ ∧ (∀ σ' a', h[k + 1]? = some (σ', a') → s₁ = .running σ') ∧ (h[k + 1]? = none → s₁ = s') := by
  induction hr with
  | nil => exact ⟨nofun, fun _ => rfl, nofun⟩
  | @cons σ a s₁ s₂ h hs hr ih =>
    refine ⟨fun σ' a' e => by cases e; rfl, nofun, fun k σ' a' hk => ?_⟩
    cases k with
    | zero =>
      cases hk
      refine ⟨s₁, hs, fun σ' a' e => ih.1 σ' a' (by simpa using e), fun e => ih.2.1 ?_⟩
      cases h with
      | nil => rfl
      | cons => cases e
    | succ k => exact ih.2.2 k σ' a' (by simpa using hk)

/-- What the machine does at the rank `k` (B1.8): a transition to the next configuration, or a global stop, after which there is nothing. -/
theorem Progress.at_rank (ht : Progress P (Ext.empty Θ) m σ₀ t) {k : Nat} {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hk : t.at? k = some (σ, a)) :
    (a.Stops = false ∧ ∃ σ', Step P (Ext.empty Θ) m σ a (.running σ') ∧ (∀ σ₁ a₁, t.at? (k + 1) = some (σ₁, a₁) → σ₁ = σ') ∧ (t.at? (k + 1) = none → t.last? = some σ')) ∨
      a.Stops = true ∧ t.at? (k + 1) = none ∧ t.last? = some σ := by
  cases t with
  | inf σ' a' =>
    cases hk
    have hs := ht.2 k
    rcases step_going hs with ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl ⟨h, _, hs, fun σ₁ a₁ e => by cases e; rfl, nofun⟩
    · cases h
  | fin h s =>
    obtain ⟨s₁, hs, h₁, h₂⟩ := (run_at ht).2.2 k σ a hk
    rcases step_going hs with ⟨h₃, σ', rfl⟩ | ⟨h₃, rfl⟩
    · refine .inl ⟨h₃, σ', hs, fun σ₁ a₁ e => ?_, fun e => ?_⟩
      · cases h₁ σ₁ a₁ e; rfl
      · rw [← h₂ e]; rfl
    · have hn : h[k + 1]? = none := by
        cases h₄ : h[k + 1]? with
        | none => rfl
        | some p => obtain ⟨σ', a'⟩ := p; cases h₁ σ' a' h₄
      exact .inr ⟨h₃, hn, by rw [← h₂ hn]; rfl⟩

theorem Progress.first (ht : Progress P (Ext.empty Θ) m σ₀ t) : (∀ p, t.at? 0 = some p → p.1 = σ₀) ∧ (t.at? 0 = none → t.last? = some σ₀) := by
  cases t with
  | inf σ a => exact ⟨fun p e => by cases e; exact ht.1, nofun⟩
  | fin h s =>
    obtain ⟨h₁, h₂, -⟩ := run_at ht
    refine ⟨fun p e => by obtain ⟨σ, a⟩ := p; cases h₁ σ a e; rfl, fun e => ?_⟩
    have : h = [] := by cases h with | nil => rfl | cons => cases e
    rw [← h₂ this]; rfl

end

/-! ## The records of a pre-execution -/

/-- **A time of the pre-execution `t` with what a realization adds to it** (B1.8; B7.5; B7.12; B7.14; B7.23–25): at the points without transition, the attempts of the contexts on their pending requests, and the private phases, begun, of a pending request that could succeed, when the program stops there. The global stop has no event: that such phases come at a point after it says nothing of an order with it. Where the program declares contents for leaves that `V` does not follow, their initial writes take the first point, whatever the pre-execution is, an empty one included; without them there is no record (B1.6). -/
structure Records (P : Program Θ Empty) (t : Trace Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) : Prop where
  time : ∃ τ, Timeline t cfg acts τ
  added : Attended P .raw cfg (going acts) more
  apart : ∀ i x, more i = some x → acts i = none
  opens : ∀ x, P.opening = some x → more 0 = some x

section
variable {P : Program Θ Empty} {m : Mach} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)}

/-- **The transitions of the pre-execution are those of the machine along its time** (B1.1.4; B1.8), from the initial configuration. -/
theorem Timeline.proceeds {τ : Nat → Nat} (h : Timeline t cfg acts τ) (hP : InitContract P) (ht : Progress P (Ext.empty Θ) m P.init t) : Proceeds P m cfg (going acts) ∧ cfg 0 = P.init := by
  -- what follows a transition
  have next : ∀ {k σ a}, t.at? k = some (σ, a) → (∀ σ₁ a₁, t.at? (k + 1) = some (σ₁, a₁) → cfg (τ k + 1) = σ₁) ∧ (t.at? (k + 1) = none → ∀ σ₁, t.last? = some σ₁ → cfg (τ k + 1) = σ₁) := fun {k σ a} hk => by
    refine ⟨fun σ₁ a₁ e => ?_, fun e σ₁ hl => h.last σ₁ hl _ fun l p hp => ?_⟩
    · rw [← (h.takes _ _ _ e).1]
      refine (h.still (h.mono k) fun i h₁ h₂ => ?_).symm
      cases hi : acts i with
      | none => rfl
      | some b =>
        obtain ⟨l, _, rfl, -⟩ := h.only i b hi
        have : k < l := Decidable.byContradiction fun hn => absurd (h.mono_le (Nat.not_lt.1 hn)) (by omega)
        exact absurd (show τ (k + 1) ≤ τ l from h.mono_le this) (by omega)
    · have : l ≤ k := Decidable.byContradiction fun hn => by
        have hle : k + 1 ≤ l := by omega
        cases t with
        | inf => cases e
        | fin h' s => rw [show Trace.at? (.fin h' s) l = h'[l]? from rfl, List.getElem?_eq_none (Nat.le_trans (List.getElem?_eq_none_iff.1 e) hle)] at hp; cases hp
      have := h.mono_le this; omega
  have h0 : cfg 0 = P.init := by
    obtain ⟨h₁, h₂⟩ := ht.first
    cases h0 : t.at? 0 with
    | none =>
      refine h.last _ (h₂ h0) 0 fun k p hp => ?_
      cases t with
      | inf => cases h0
      | fin h' s =>
        have : h'.length ≤ 0 := List.getElem?_eq_none_iff.1 h0
        rw [show Trace.at? (.fin h' s) k = h'[k]? from rfl, List.getElem?_eq_none (by omega)] at hp; cases hp
    | some p =>
      rw [← h₁ p h0, ← (h.takes 0 p.1 p.2 h0).1]
      refine (h.still (Nat.zero_le _) fun i _ h₂ => ?_).symm
      cases hi : acts i with
      | none => rfl
      | some b => obtain ⟨l, _, rfl, -⟩ := h.only i b hi; exact absurd (h.mono_le (Nat.zero_le l)) (by omega)
  refine ⟨⟨by rw [h0]; exact (init_contentInv hP).2, by rw [h0]; exact (init_contentInv hP).1.kernel, hP.disjoint, fun i a ha => ?_, fun i hi => ?_⟩, h0⟩
  · obtain ⟨ha, hns⟩ := Option.filter_eq_some_iff.1 ha
    obtain ⟨k, σ, rfl, hk⟩ := h.only i a ha
    rw [(h.takes k σ a hk).1]
    rcases ht.at_rank hk with ⟨-, σ', hs, h₁, h₂⟩ | ⟨hst, -⟩
    · have : cfg (τ k + 1) = σ' := by
        cases hk' : t.at? (k + 1) with
        | none => exact (next hk).2 hk' _ (h₂ hk')
        | some p => obtain ⟨σ₁, a₁⟩ := p; rw [(next hk).1 σ₁ a₁ hk', h₁ σ₁ a₁ hk']
      rw [this]; exact hs
    · rw [hst] at hns; cases hns
  · cases ha : acts i with
    | none => exact h.rest i ha
    | some a =>
      have hst : a.Stops = true := by
        unfold going at hi; rw [ha] at hi
        cases hs : a.Stops with
        | true => rfl
        | false => simp [Option.filter, hs] at hi
      obtain ⟨k, σ, rfl, hk⟩ := h.only i a ha
      rcases ht.at_rank hk with ⟨hns, -⟩ | ⟨-, h₁, h₂⟩
      · rw [hst] at hns; cases hns
      · rw [(next hk).2 h₁ _ h₂, (h.takes k σ a hk).1]

/-- The history of the pre-execution with these additions. -/
abbrev annals (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) : Nat → Option (Happening Θ) := historyWith cfg (going acts) more

theorem Records.proceeds (h : Records P t cfg acts more) (hP : InitContract P) (ht : Progress P (Ext.empty Θ) m P.init t) : Proceeds P m cfg (going acts) ∧ cfg 0 = P.init :=
  let ⟨_, hτ⟩ := h.time
  hτ.proceeds hP ht

/-- **The operations, the attempts and the private phases of a recorded pre-execution are a history on its states** (B7.5; B7.14; B7.23–25), finite or infinite, ended, waiting, stopped or cut. -/
theorem Records.unfolding (h : Records P t cfg acts more) (hP : InitContract P) (ht : Progress P (Ext.empty Θ) m P.init t) : Unfolding (annals cfg acts more) fun i => (cfg i).st :=
  attended_unfolding (h.proceeds hP ht).1 ⟨h.added.idle, h.added.tried, h.added.begun, h.added.only, h.added.seen, h.added.initial⟩

/-- **The initial writes of the declarations come first** (B1.6): the same transitions one point later, with these writes at the first point, are recorded. -/
theorem Timeline.opened {τ : Nat → Nat} (h : Timeline t cfg acts τ) (h₀ : cfg 0 = P.init) : Records P t (fun i => cfg (i - 1)) (fun i => if i = 0 then none else acts (i - 1)) P.prelude := by
  -- the first point is that of the initial writes
  have at0 : ∀ {i x}, P.prelude i = some x → i = 0 ∧ x = .initial P.founds P.initShared := fun {i x} hx => by
    unfold Program.prelude at hx
    split at hx
    · exact ⟨‹_›, (Program.opening_some.1 hx).2⟩
    · cases hx
  refine ⟨⟨_, h.later⟩, ⟨fun i x hx => ?_, fun i c d v st hx => ?_, fun i c d o st st' n hx => ?_, fun i c d o st st' hx => ?_, fun i c d o st st' n hx => ?_, fun i ws st hx => ?_⟩, fun i x hx => by rw [(at0 hx).1]; rfl, fun x hx => hx⟩
  · rw [(at0 hx).1]; rfl
  · cases (at0 hx).2
  · cases (at0 hx).2
  · cases (at0 hx).2
  · cases (at0 hx).2
  · obtain ⟨rfl, e⟩ := at0 hx; exact ⟨rfl, congrArg (·.st) h₀, hx⟩

/-- Each pre-execution of the program is recorded, without any addition but the initial writes of its declarations. -/
theorem annals_plain (hP : InitContract P) (ht : Progress P (Ext.empty Θ) m P.init t) : ∃ cfg acts, Records P t cfg acts P.prelude := by
  obtain ⟨cfg, acts, h, -⟩ := Timeline.plain t fun h => by rw [ht.first.2 h]; nofun
  exact ⟨_, _, h.opened (h.proceeds hP ht).2⟩

/-! ## The producer of an event (B7.23–25; B8.3) -/

/-- **What produces the entry `i` of a recorded history** (B7.23–25; B8.3): a transition of the pre-execution, of rank `k`, by the context `c` whose control `q` asks for `d`; an attempt of a context on its pending request; the private phases, begun, of a pending request; or, before all of them, the declarations of the program, for the initial writes (B1.6). The activation, the occurrence and the invocation of the producer are those of its control. -/
inductive Producer (P : Program Θ Empty) (t : Trace Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (i : Nat) : Happening Θ → Prop where
  | transition {k c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (hk : t.at? k = some (cfg i, .op c (.core d) o lbls new)) (hq : (cfg i).Q c = some q) (hr : request P q = some (.core d)) : Producer P t cfg i (.done c d o (cfg i).st (cfg (i + 1)).st)
  | attempt {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (v : Nat) (hq : (cfg i).Q c = some q) (hr : request P q = some (.core d)) : Producer P t cfg i (.tried c d v (cfg i).st)
  | phase {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (o : Obs) (st' : Shared) (n : Nat) (hq : (cfg i).Q c = some q) (hr : request P q = some (.core d)) (hs : ∃ w, Succ c d (cfg i).st o w st') : Producer P t cfg i (.begun c d o (cfg i).st st' n)
  | initial (hi : i = 0) (ho : P.opening = some (.initial P.founds (cfg i).st)) : Producer P t cfg i (.initial P.founds (cfg i).st)

/-- **Each event has its producer** (B8.3, `GraphCover`, from the graph): its entry is one of these, and the event is there at its position, with the context and the kind that this producer gives. No success, no return and no creation stands behind another event. -/
theorem Records.producer {ρ : Realization Θ} (h : Records P t cfg acts more) (hP : InitContract P) (ht : Progress P (Ext.empty Θ) m P.init t) (e : (ρ.chronicle (annals cfg acts more)).Ev) :
    ∃ x, annals cfg acts more e.1 = some x ∧ Producer P t cfg e.1 x ∧ ∃ hk : e.2.1 < (ρ.events x).length, ((ρ.chronicle (annals cfg acts more)) e.1)[e.2.1] = ⟨(ρ.events x)[e.2.1].1, ⟨e.1, e.2.1⟩, ρ.mark (ρ.events x)[e.2.1].2⟩ := by
  obtain ⟨x, hx, hk⟩ := Realization.event e
  refine ⟨x, hx, ?_, hk⟩
  have hU := h.unfolding hP ht
  obtain ⟨τ, hτ⟩ := h.time
  have hpr := (hτ.proceeds hP ht).1
  unfold annals historyWith at hx
  cases hm : more e.1 with
  | some y =>
    rw [hm] at hx; cases hx
    cases x with
    | initial ws st =>
      obtain ⟨h₀, hs, ho⟩ := h.added.initial _ _ _ hm
      cases (Program.opening_some.1 ho).2
      rw [← hs, ← h₀] at ho ⊢
      exact .initial h₀ ho
    | done c d o st st' => exact absurd hm (h.added.only _ _ _ _ _ _)
    | tried c d v st => obtain ⟨rfl, q, hq, hr⟩ := h.added.tried _ _ _ _ _ hm; exact .attempt v hq hr
    | begun c d o st st' n => obtain ⟨rfl, ⟨q, hq, hr⟩, hs, -⟩ := h.added.begun _ _ _ _ _ _ _ hm; exact .phase o st' n hq hr hs
  | none =>
    rw [hm] at hx
    obtain ⟨a, ha, hx⟩ := Option.bind_eq_some_iff.1 (show historyOf cfg (going acts) e.1 = some x from hx)
    have hs := hpr.step _ _ ha
    obtain ⟨ha, -⟩ := Option.filter_eq_some_iff.1 ha
    obtain ⟨k, σ, hi, hat⟩ := hτ.only _ _ ha
    have hσ := (hτ.takes k σ a hat).1
    rw [← hi] at hσ
    subst hσ
    cases a with
    | op c r o lbls new =>
      cases r with
      | ext x => exact x.elim
      | core d =>
        cases hx
        obtain ⟨q, hq, hr⟩ : ∃ q, (cfg e.1).Q c = some q ∧ request P q = some (.core d) := by
          generalize cfg (e.1 + 1) = σ' at hs
          cases hs with
          | op hq hr => exact ⟨_, hq, hr⟩
        exact .transition hat hq hr
    | _ => cases hx

/-- **Each position of a producer has its event** (B8.3, `GraphCover`, towards the graph): those of a transition of the pre-execution, in their number and their order, none if it has none. -/
theorem Records.produces {ρ : Realization Θ} (h : Records P t cfg acts more) {k : Nat} {σ : Config (Ctl Θ Empty)} {c : Nat} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (hk : t.at? k = some (σ, .op c (.core d) o lbls new)) :
    ∃ i, cfg i = σ ∧ annals cfg acts more i = some (.done c d o σ.st (cfg (i + 1)).st) ∧ ∀ j, j < (ρ.events (.done c d o σ.st (cfg (i + 1)).st)).length ↔ ∃ e : (ρ.chronicle (annals cfg acts more)).Ev, e.1 = i ∧ e.2.1 = j := by
  obtain ⟨τ, hτ⟩ := h.time
  obtain ⟨h₁, h₂⟩ := hτ.takes _ _ _ hk
  have hx : annals cfg acts more (τ k) = some (.done c d o σ.st (cfg (τ k + 1)).st) := by
    unfold annals historyWith
    cases hm : more (τ k) with
    | some y => rw [h.apart _ _ hm] at h₂; cases h₂
    | none =>
      show historyOf cfg (going acts) (τ k) = _
      unfold historyOf going
      rw [h₂, ← h₁]; rfl
  refine ⟨τ k, h₁, hx, fun j => ⟨fun hj => ⟨produced hx j hj, rfl, rfl⟩, fun ⟨e, he, hj⟩ => ?_⟩⟩
  obtain ⟨x, hx', hk', -⟩ := Realization.event e
  rw [he] at hx'
  cases hx.symm.trans hx'
  exact hj ▸ hk'

end

end Ern.ControlFlow
