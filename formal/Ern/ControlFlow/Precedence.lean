import Ern.ControlFlow.Recorded
import Ern.ControlFlow.Relabel

/-!
# The order that a history justifies between its steps (B7.21; B7.26–29; B8.4; S2 C28, C32, C48, C49)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.26–29 and B8.4. This order is read on the history of the producers, without any graph. It has four sources, and no other one:

* `Tie.own`: the order of what one context does, its attempts and its interrupted phases included;
* `Tie.created`: from the publication of a creation to what the created context does;
* `Tie.completed`: from the end of a context to each successful observation of it (C8);
* `Tie.released`: from the last operation that has put a lock at disposal to the acquisition that follows it, for the same instance on the same controller, without another operation of the protocol between them.

An end of a right, the value of an atomic observation, and the interleaving itself give no link.

* `doer`: who acts at a point of the history; `Earlier`: the transitive closure; `LeadsTo`: a step precedes the point where a context stands.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- Who acts at each point of a recorded pre-execution (B1.1.8; B7.23–25): the context of the transition, one without event included, that of the attempt, or that of the interrupted phases. Nobody acts for the initial writes: `Unfolding.opens_first` gives their order. -/
def doer (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (i : Nat) : Option Nat := match more i with
  | some (.tried c _ _ _) | some (.begun c _ _ _ _ _) | some (.done c _ _ _ _) => some c
  | some (.initial _ _) => none
  | none => (acts i).map Act.ctx

/-- The entry `i` puts the lock of the entry `e` of the registry at disposal, on the controller `u` (S2 C17, C18, C48): a release, or a recovery. -/
def Relinquishes (H : Nat → Option (Happening Θ)) (i e u : Nat) : Prop := ∃ c op o st st', H i = some (.done c (.mutex op) o st st') ∧ ((∃ m g, op = .unlock m g) ∨ ∃ m, op = .recover m) ∧ lockAt Θ.L st.S st.L.reg op.value.2 = some e ∧ controllerAt Θ.L st.S op.value.2 = some u

/-- The entry `i` is a successful acquisition of this lock (S2 C16, C48). -/
def Seizes (H : Nat → Option (Happening Θ)) (i e u : Nat) : Prop := ∃ c m s o st st', H i = some (.done c (.mutex (.acquire m s)) o st st') ∧ lockAt Θ.L st.S st.L.reg m.2 = some e ∧ controllerAt Θ.L st.S m.2 = some u

/-- **What the history itself puts in order** (B7.21; B7.26–29; S2 C28, C32, C48, C49), one link at a time. -/
inductive Tie (who : Nat → Option Nat) (H : Nat → Option (Happening Θ)) (i j : Nat) : Prop where
  | own {c : Nat} (h : i < j) (hi : who i = some c) (hj : who j = some c)
  | created {c : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {o : Obs} {st st' : Shared} (h : i < j) (hi : H i = some (.done c (.launch ps s vs) o st st')) (hj : who j = some st.S.C.length)
  | completed {n c : Nat} {o o' : Obs} {st st' st₁ st₁' : Shared} (h : i < j) (hi : H i = some (.done n .finish o st st')) (hj : H j = some (.done c (.join n) o' st₁ st₁'))
  | released {e u : Nat} (h : i < j) (hi : Relinquishes H i e u) (hj : Seizes H j e u) (hn : ∀ k, i < k → k < j → ∀ u', ¬ Relinquishes H k e u' ∧ ¬ Seizes H k e u')

/-- **The order of the history** (B8.4): the least transitive relation that contains the links. It is strict, since each link goes forward. -/
def Earlier (who : Nat → Option Nat) (H : Nat → Option (Happening Θ)) : Nat → Nat → Prop := Relation.TransGen (Tie who H)

/-- The entry `i` creates the context `d` (B7.3; B7.5). -/
def Begets (H : Nat → Option (Happening Θ)) (i d : Nat) : Prop := ∃ c ps s vs o st st', H i = some (.done c (.launch ps s vs) o st st') ∧ st.S.C.length = d

/-- **The step `i` precedes the point where the context `d` stands before the entry `n`** (B7.26–29): it is a step of `d` or its creation, or precedes one of them. -/
def LeadsTo (who : Nat → Option Nat) (H : Nat → Option (Happening Θ)) (i d n : Nat) : Prop := ∃ k, k < n ∧ (k = i ∨ Earlier who H i k) ∧ (who k = some d ∨ Begets H k d)

section
variable {who : Nat → Option Nat} {H : Nat → Option (Happening Θ)} {i j k d n : Nat}

theorem Tie.lt (h : Tie who H i j) : i < j := by cases h <;> assumption

theorem Earlier.lt (h : Earlier who H i j) : i < j := by
  induction h with
  | single h => exact h.lt
  | tail _ h ih => exact Nat.lt_trans ih h.lt

theorem Earlier.irrefl : ¬ Earlier who H i i := fun h => Nat.lt_irrefl _ h.lt

theorem Earlier.trans (h : Earlier who H i j) (h' : Earlier who H j k) : Earlier who H i k := Relation.TransGen.trans h h'

/-- What precedes the point where a context stands precedes what it does there. -/
theorem LeadsTo.earlier (h : LeadsTo who H i d n) (hn : who n = some d) : Earlier who H i n := by
  obtain ⟨k, hk, h₁, h₂⟩ := h
  have hl : Tie who H k n := by
    rcases h₂ with h | ⟨c, ps, s, vs, o, st, st', h, rfl⟩
    · exact .own hk h hn
    · exact .created hk h hn
  rcases h₁ with rfl | h₁
  · exact .single hl
  · exact h₁.trans (.single hl)

/-- What precedes a step that reaches a point reaches it. -/
theorem LeadsTo.before (h : LeadsTo who H k d n) (h' : Earlier who H i k) : LeadsTo who H i d n := by
  obtain ⟨l, hl, h₁, h₂⟩ := h
  exact ⟨l, hl, .inr (h₁.elim (fun e => e ▸ h') h'.trans), h₂⟩

end

end Ern.ControlFlow
