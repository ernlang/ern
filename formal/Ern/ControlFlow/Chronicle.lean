import Ern.ConcurrencyModel.EventFinitePast
import Ern.ConcurrencyModel.SafeTrace

/-!
# Graphs from a chronicle of events (B7.23–25; S2 C26–C34)

`specs/ERN_Control_Flow_Specification_v0.md`, B7.23–25, and `specs/ERN_Concurrency_Model_Specification_v0.md`, C26–C34. A chronicle gives, for each entry of a history, finite or infinite, the events that its phases produce, in their order. It does not mention the graph.

* `Chronicle.graph`: a candidate graph on these events: `po` is the order of the events of each context, and `rf` and `mo` are data. The interleaving is in no relation;
* `Chronicle.last`: one choice of these data, where each read takes the last modification before it;
* `last_consistent`: this graph satisfies the seven conditions of C34 and has a finite causal past, if the lifecycle edges go forward and each read finds such a source with its value (`Chronicle.Sound`). Without atomic unit the second part is empty. This says that a graph exists: another one can correspond to the same history, and nothing is said of its races.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Relation

/-- **A chronicle** (B7.23–25): the events that each entry of a history produces, in their order. An entry can produce none. -/
abbrev Chronicle (U V S : Type) := Nat → List (Event Nat U V S)

namespace Chronicle
variable {U V S : Type} (T : Chronicle U V S)

/-- An event of the chronicle: its entry and its position there (S2 C27, origin). -/
def Ev : Type := (i : Nat) × Fin (T i).length

/-- The event `a` is produced before the event `b`. This order is that of the history: it is not a relation of the graph. -/
def Before (a b : T.Ev) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 < b.2.1

variable {T}

theorem Before.irrefl {a : T.Ev} : ¬ T.Before a a := fun h => by rcases h with h | ⟨-, h⟩ <;> exact Nat.lt_irrefl _ h

theorem Before.trans {a b c : T.Ev} (h : T.Before a b) (h' : T.Before b c) : T.Before a c := by
  unfold Before at *; omega

theorem Before.total {a b : T.Ev} (h : a ≠ b) : T.Before a b ∨ T.Before b a := by
  obtain ⟨i, ⟨k, hk⟩⟩ := a
  obtain ⟨j, ⟨l, hl⟩⟩ := b
  unfold Before
  by_cases e : i = j
  · subst e
    by_cases e' : k = l
    · subst e'; exact absurd rfl h
    · dsimp only; omega
  · dsimp only; omega

variable (T)

/-- **A candidate graph on the events of a chronicle** (B7.23–25; S2 C26, C28): `po` orders the events of each context, across its entries and inside each one; `rf` and `mo` are data, on which the inherited conditions bear. -/
def graph (uRange : U → Range) (rf mo : T.Ev → T.Ev → Prop) : Graph T.Ev Nat U V S where
  ev a := (T a.1)[a.2.1]
  uRange := uRange
  po a b := ((T a.1)[a.2.1]).ctx = ((T b.1)[b.2.1]).ctx ∧ T.Before a b
  rf := rf
  mo := mo
  po_irrefl _ h := h.2.irrefl
  po_trans h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  po_ctx h := h.1
  po_total h hne := (Before.total hne).imp (⟨h, ·⟩) (⟨h.symm, ·⟩)

/-- The graph without `rf` nor `mo`: the attributes of its events are those of the chronicle. -/
def bare (uRange : U → Range) : Graph T.Ev Nat U V S := T.graph uRange (fun _ _ => False) fun _ _ => False

/-- One choice of the data (S2 C31): the modifications of a unit in the order of the history, and for each read the last one before it. -/
def last (uRange : U → Range) : Graph T.Ev Nat U V S :=
  T.graph uRange (fun w r => T.Before w r ∧ ∃ u, (T.bare uRange).ModOn w u ∧ (T.bare uRange).ReadOn r u ∧ ∀ x, T.Before w x → T.Before x r → ¬ (T.bare uRange).ModOn x u)
    fun a b => T.Before a b ∧ ∃ u, (T.bare uRange).ModOn a u ∧ (T.bare uRange).ModOn b u

/-- **What a chronicle has to satisfy** for the choice above: the lifecycle edges go forward (S2 C32.2–3), and each read of a unit finds the last modification before it, with the value that it reads. -/
structure Sound (uRange : U → Range) : Prop where
  spawned : ∀ a b c, (T.bare uRange).sync? a = some (.spawn c) → (T.bare uRange).sync? b = some (.start c) → T.Before a b
  completed : ∀ a b c, (T.bare uRange).sync? a = some (.complete c) → (T.bare uRange).sync? b = some (.join c) → T.Before a b
  sourced : ∀ r u, (T.bare uRange).ReadOn r u → ∃ w, T.Before w r ∧ (T.bare uRange).ModOn w u ∧ (∀ x, T.Before w x → T.Before x r → ¬ (T.bare uRange).ModOn x u) ∧ ∃ v, (T.bare uRange).valW w = some v ∧ (T.bare uRange).valR r = some v

variable {T} {uRange : U → Range}

theorem unit_unique {E C : Type} {G : Graph E C U V S} {e : E} {u u' : U} (h : G.unitOf e = some u) (h' : G.unitOf e = some u') : u = u' := Option.some.inj (h.symm.trans h')

/-- Each edge of `po`, of `sw`, of `rf`, of `mo` and of `rb` goes forward. -/
theorem last_forward (h : T.Sound uRange) {a b : T.Ev} : ((T.last uRange).PoSwRf a b ∨ (T.last uRange).EcoBase a b) → T.Before a b := by
  have hrb : (T.last uRange).RB a b → T.Before a b := fun ⟨⟨w, hr, hm⟩, hne⟩ => by
    obtain ⟨h₁, u, h₂, h₃, h₄⟩ := hr
    obtain ⟨g₁, u', g₂, g₃⟩ := hm
    cases unit_unique h₂.1 g₂.1
    exact (Before.total hne).resolve_right fun hb => h₄ b g₁ hb g₃
  rintro ((hpo | hsw | hrf) | (hrf | hmo | hrb'))
  · exact hpo.2
  · rcases hsw with ⟨u, m, hrel, hacq, hrs, hrf⟩ | ⟨c, h₁, h₂⟩ | ⟨c, h₁, h₂⟩
    · rcases hrs with rfl | ⟨-, hmo, -⟩
      · exact hrf.1
      · exact hmo.1.trans hrf.1
    · exact h.spawned a b c h₁ h₂
    · exact h.completed a b c h₁ h₂
  · exact hrf.1
  · exact hrf.1
  · exact hmo.1
  · exact hrb hrb'

theorem trans_forward {R : T.Ev → T.Ev → Prop} (h : ∀ {a b}, R a b → T.Before a b) {a b : T.Ev} (hr : TransGen R a b) : T.Before a b := by
  induction hr with
  | single h' => exact h h'
  | tail _ h' ih => exact ih.trans (h h')

/-- **The seven conditions of C34, and a finite causal past** (B7.23–25; S2 C34), for a finite or an infinite chronicle. -/
theorem last_consistent (h : T.Sound uRange) : (T.last uRange).EventConsistent ∧ (T.last uRange).FiniteCausalPast := by
  have hpsr : ∀ {a b}, (T.last uRange).PoSwRf a b → T.Before a b := fun h' => last_forward h (.inl h')
  have hb : ∀ {a b}, (T.last uRange).HB a b → T.Before a b := fun h' => trans_forward (fun h' => hpsr (h'.elim .inl fun h => .inr (.inl h))) h'
  have heco : ∀ {a b}, (T.last uRange).ECO a b → T.Before a b := fun h' => trans_forward (fun h' => last_forward h (.inr h')) h'
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro w r ⟨-, u, h₁, h₂, -⟩; exact ⟨u, h₁, h₂⟩
  · intro r u hr
    obtain ⟨w, h₁, h₂, h₃, -⟩ := h.sourced r u hr
    refine ⟨⟨w, h₁, u, h₂, hr, h₃⟩, ?_⟩
    rintro w₁ w₂ ⟨g₁, u₁, g₂, g₃, g₄⟩ ⟨k₁, u₂, k₂, k₃, k₄⟩
    cases unit_unique g₃.1 k₃.1
    refine Classical.byContradiction fun hne => ?_
    rcases Before.total hne with hlt | hlt
    · exact g₄ w₂ hlt k₁ k₂
    · exact k₄ w₁ hlt g₁ g₂
  · rintro w r ⟨g₁, u, g₂, g₃, g₄⟩
    obtain ⟨w', h₁, h₂, h₃, hv⟩ := h.sourced r u g₃
    have : w' = w := Classical.byContradiction fun hne => by
      rcases Before.total hne with hlt | hlt
      · exact h₃ w hlt g₁ g₂
      · exact g₄ w' hlt h₁ h₂
    exact this ▸ hv
  · rintro a b ⟨-, u, h₁, h₂⟩; exact ⟨u, h₁, h₂⟩
  · intro u
    refine ⟨fun a _ h' => h'.1.irrefl, ?_, fun a b ha hb hne => ?_⟩
    · rintro a b c ha - hc ⟨h₁, -⟩ ⟨h₂, -⟩; exact ⟨h₁.trans h₂, u, ha, hc⟩
    · exact (Before.total hne).imp (⟨·, u, ha, hb⟩) (⟨·, u, hb, ha⟩)
  · rintro w r hr - ⟨g₁, u, g₂, g₃, g₄⟩
    refine ⟨⟨g₁, u, g₂, g₃.1, .rmw, hr, trivial⟩, ?_⟩
    rintro x ⟨⟨k₁, u₁, k₂, k₃⟩, ⟨k₄, -⟩⟩
    cases unit_unique g₂.1 k₂.1
    exact g₄ x k₁ k₄ k₃
  · rintro a b hab (rfl | he)
    · exact (hb hab).irrefl
    · exact ((hb hab).trans (heco he)).irrefl
  · exact fun a h' => (hb h').irrefl
  · exact fun a h' => (trans_forward hpsr h').irrefl
  · refine fun a h' => (trans_forward (R := (T.last uRange).PSC) (fun {a b} h' => ?_) h').irrefl
    rcases h'.2.1 with hpo | ⟨x, y, h₁, h₂, h₃⟩ | ⟨h₁, -⟩ | hmo | hrb
    · exact hpo.2
    · exact (h₁.2.trans (hb h₂)).trans h₃.2
    · exact hb h₁
    · exact hmo.1
    · exact last_forward h (.inr (.inr (.inr hrb)))
  · -- the events before a given one are finitely many
    intro e
    refine ⟨(List.range (e.1 + 1)).flatMap fun i => (List.finRange (T i).length).map fun k => ⟨i, k⟩, fun d hd => ?_⟩
    have hbd := trans_forward hpsr hd
    refine List.mem_flatMap.2 ⟨d.1, List.mem_range.2 ?_, List.mem_map.2 ⟨d.2, List.mem_finRange _, rfl⟩⟩
    unfold Before at hbd; omega

end Chronicle

end Ern.ControlFlow
