import Ern.ControlFlow.Window
import Ern.Corpus.ControlFlowRejoined
import Ern.Corpus.ControlFlowCountRuns
import Ern.Corpus.ControlFlowCancelled
import Ern.Corpus.ControlFlowBatched
import Ern.Corpus.ControlFlowBarred
import Ern.Corpus.ControlFlowDetached
import Ern.Corpus.ControlFlowLoaned

/-!
# Control flow corpus: the premises of the composition, on the accepted programs (test module)

The premises of the composition (B8.4; B8.7) hold together on the accepted programs with several contexts, their variants included: a launched task, a value given to a task beside a neighbour, a fixed number of tasks, a counter under a lock, a handle that a task outlives, a cancellation, a flag that the entry observes, and a detached task.

* `caps_blind`, `caps_represents`, `caps_excludes`, `caps_established`: the contracts of others, for the contracts of the witnesses and the reference realization. No leaf is `Synchronized` there, so the law of the protocols says nothing: it is inhabited elsewhere;
* `*_fits`: the acceptance, the fragment and the uniqueness of the representative, for each program;
* `relayed_outside`: a task that creates a context is outside of the fragment, and is refused by no rule here;
* `test_grounded`: the literal of a test is among what a text names: a test on a place that does not exist is refused, and the same one on a datum is accepted.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Premises

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-! ## The contracts of others (B8.7) -/

theorem caps_blind : Blind (capΘ at4 sat ends) where
  pureDom φ f vs h := by
    show wPureDom f (vs.map φ.val)
    replace h : wPureDom f vs := h
    unfold wPureDom at h
    split at h <;> first | exact h.elim | exact h
  pureFn φ f vs h hc := by
    show wPureFn f (vs.map φ.val) = φ.val (wPureFn f vs)
    replace h : wPureDom f vs := h
    replace hc : φ.Carries vs (wPureFn f vs) := hc
    unfold wPureDom at h
    split at h <;> first | exact h.elim | rfl | skip
    all_goals
      obtain ⟨u, hu, h₁, h₂, h₃⟩ := hc _ (.head _)
      cases List.mem_singleton.1 hu
      simp only [wPureFn, List.map, Relabel.val] at h₃ ⊢
      rw [h₃]
      congr 1; omega
  modDom φ f vs h := by obtain ⟨n, rfl⟩ := h; exact ⟨n, rfl⟩
  modFn φ f vs v h := by obtain ⟨n, rfl⟩ := h; rfl
  modRes φ f vs v v' h := rfl

theorem caps_represents : Represents (capΘ at4 sat ends) := ⟨fun x _ _ => by show 50 + x % 50 < 100; omega, fun _ _ _ _ _ _ => Iff.rfl⟩

theorem caps_observed {l : Nat} : ¬ Ordinary (capΘ at4 sat ends) l ↔ l ∈ at4 := by
  have e : ∀ l, (capΘ at4 sat ends).ks.SharedDiscipline l = if l ∈ at4 then some (.atomic 4 4) else none := fun _ => rfl
  refine ⟨fun h => Classical.byContradiction fun hn => h ⟨fun h' => ?_, ?_⟩, fun h h' => h'.1 ?_⟩
  · replace h' : Option.map Discipline.cls ((capΘ at4 sat ends).ks.SharedDiscipline l) = some 0 := h'
    rw [e, ite_eq_right hn] at h'; cases h'
  · rw [e, ite_eq_right hn]; nofun
  · show Option.map Discipline.cls ((capΘ at4 sat ends).ks.SharedDiscipline l) = some 0
    rw [e, ite_eq_left h]; rfl

theorem caps_excludes : Excludes (capΘ at4 sat ends) := fun _ _ _ _ _ l _ _ _ hs _ _ => by
  have hs : (if l ∈ at4 then some (Discipline.atomic 4 4) else none) = some .synchronized := hs
  split at hs <;> cases hs

/-- **The contracts of others hold together** for the witnesses, with the reference realization. -/
theorem caps_established : Aim.Established (reference (capΘ at4 sat ends)) := ⟨caps_blind, caps_represents, caps_excludes, reference_lawful fun _ _ => ⟨by show 0 < 100; omega, by show 1 < 100; omega⟩⟩

theorem caps_sized (l : Nat) : ¬ ZeroAtomic (capΘ at4 sat ends).ks l := fun ⟨al, h⟩ => by
  have h : (if l ∈ at4 then some (Discipline.atomic 4 4) else none) = some (.atomic 0 al) := h
  split at h <;> cases h

/-- Each leaf that is not ordinary is an atomic unit here (S2 C38). -/
theorem caps_unit {l : Nat} (h : ¬ Ordinary (capΘ at4 sat ends) l) : OneUnit (capΘ at4 sat ends) l := by
  refine ⟨?_, caps_sized l⟩
  show Option.map Discipline.cls (if l ∈ at4 then some (Discipline.atomic 4 4) else none) = some 0
  rw [ite_eq_left (caps_observed.1 h)]; rfl

/-- The fragment, for these contracts: its conditions are decided on the text. -/
theorem caps_fragment {P : Program (capΘ at4 sat ends) Empty} {B : Bounds} (h : P.Discreet B) (hs : ∀ t, P.status = some t → P.scope.auth t.a ∧ P.scope.auth t.r) (ho : ∀ l ∈ at4, l < (S3.init P.statics).P.length + P.locals.length) (hm : B.moves = false ∨ at4 = []) : Fragment B P :=
  ⟨h, hs, fun l hl => ho l (caps_observed.1 hl), fun hb l _ hl _ _ => by
    rcases hm with hm | hm
    · rw [hm] at hb; cases hb
    · have := caps_observed.1 hl; rw [hm] at this; cases this⟩

end

/-- What the composition asks for a program: its acceptance, and the two conditions on its text and on its places. -/
structure Suited {Θ : Contracts} (Γ : Judging Θ) (B : Bounds) (P : Program Θ Empty) : Prop where
  accepted : Accepted Γ P
  fragment : Fragment B P
  single : Single P

/-! ## The programs -/

section
open Woven

theorem launch_fits : Suited ⟨concert Launched.terms, fun ρ => Woven.weaving (entryWeave Launched.terms .typed ρ)⟩ { tasks := [10] } Launched.program :=
  ⟨⟨Launched.launch_accepted .typed, Launched.launch_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun nofun (.inl rfl), caps_sized, by decide +kernel⟩

theorem loan_fits {n : Nat} (hn : Loaned.Tried n) : Suited ⟨concert Loaned.terms, fun ρ => Woven.weaving (entryWeave Loaned.terms .typed ρ)⟩ { tasks := [12] } (Loaned.program n) :=
  ⟨⟨Loaned.loan_accepted hn .typed, Loaned.loan_grounded hn, nofun⟩, caps_fragment (by rcases hn with rfl | rfl <;> decide +kernel) nofun nofun (.inl rfl), caps_sized, by rcases hn with rfl | rfl <;> decide +kernel⟩

theorem crossed_fits : Suited ⟨concert Loaned.terms₂, fun ρ => Woven.weaving (entryWeave Loaned.terms₂ .typed ρ)⟩ { tasks := [12, 10] } Loaned.crossed :=
  ⟨⟨Loaned.crossed_accepted .typed, Loaned.crossed_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun nofun (.inl rfl), caps_sized, by decide +kernel⟩

theorem batch_fits {n x : Nat} (h : Batched.Tried n x) : Suited ⟨concert (Φ := Batched.Φ) Batched.terms, fun ρ => Woven.weaving (entryWeave (Φ := Batched.Φ) Batched.terms .typed ρ)⟩ { tasks := [16, 17, 18] } (Batched.program n x) :=
  ⟨⟨Batched.batch_accepted h .typed, Batched.batch_grounded h, nofun⟩, caps_fragment (by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> decide +kernel) nofun (by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> decide +kernel) (.inl rfl), caps_sized,
    by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> decide +kernel⟩

theorem counter_fits : Suited ⟨Yard.terms, fun ρ => Woven.weaving (Yard.deskWeave .typed ρ)⟩ { tasks := [20, 21] } Yard.program :=
  ⟨⟨Yard.counter_accepted .typed, Yard.counter_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun (by decide +kernel) (.inl rfl), caps_sized, by decide +kernel⟩

theorem cancelled_fits {n : Nat} (hn : Cancelled.Tried n) : Suited ⟨concert (Φ := Cancelled.Φ) Cancelled.terms, fun ρ => Woven.weaving (entryWeave (Φ := Cancelled.Φ) Cancelled.terms .typed ρ)⟩ { tasks := [14, 15] } (Cancelled.program n) :=
  ⟨⟨Cancelled.cancelled_accepted hn .typed, Cancelled.cancelled_grounded hn, nofun⟩, caps_fragment (by rcases hn with rfl | rfl <;> decide +kernel) nofun (by rcases hn with rfl | rfl <;> decide +kernel) (.inl rfl), caps_sized, by rcases hn with rfl | rfl <;> decide +kernel⟩

theorem asking_fits : Suited ⟨concert (Φ := Peeking.Φ) Peeking.terms, fun ρ => Woven.weaving (entryWeave (Φ := Peeking.Φ) Peeking.terms .typed ρ)⟩ { tasks := [21] } Peeking.asking :=
  ⟨⟨Peeking.asking_accepted .typed, Peeking.asking_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun (by decide +kernel) (.inl rfl), caps_sized, by decide +kernel⟩

theorem detached_fits {n : Nat} (hn : Detached.Tried n) : Suited ⟨concert Detached.terms, fun ρ => Woven.weaving (entryWeave Detached.terms .typed ρ [1])⟩ { tasks := [13], moves := true } (Detached.program n) :=
  ⟨⟨Detached.detached_accepted hn .typed, Detached.detached_grounded hn, fun t h => by cases h; rcases hn with rfl | rfl <;> exact ⟨by show _ < _; decide, by show _ < _; decide⟩⟩, caps_fragment (by rcases hn with rfl | rfl <;> decide +kernel) (fun t h => by cases h; rcases hn with rfl | rfl <;> exact ⟨by show _ < _; decide, by show _ < _; decide⟩) nofun (.inr rfl), caps_sized,
    by rcases hn with rfl | rfl <;> decide +kernel⟩

theorem handled_text : ∀ v < 49, (Handled.program v).Discreet { tasks := [32], first := [30], late := [31], moves := true, reads := true } := by decide +kernel

theorem handled_fits {v : Nat} (hv : v < 49) : Suited ⟨concert (Φ := []) Handled.terms, fun ρ => Woven.weaving (manned (Φ := []) Handled.offers Handled.terms .typed [] ρ)⟩ { tasks := [32], first := [30], late := [31], moves := true, reads := true } (Handled.program v) :=
  ⟨⟨Handled.handled_accepted hv .typed, Handled.handled_grounded v, nofun⟩, caps_fragment (handled_text v hv) nofun nofun (.inr rfl), caps_sized, (show ∀ p < (Handled.program 0).statics.length + (Handled.program 0).locals.length, ((footprint (enterP (S3.init (Handled.program 0).statics) (Handled.program 0).locals) p).filter fun l => decide (AtomicLeaf (Θo []).ks l)).length ≤ 1 by decide +kernel)⟩

/-- A task that creates a context is outside of the fragment, for these parts: this refuses nothing. -/
theorem relayed_outside : ¬ (Handled.relayed).Discreet { tasks := [32, 33], first := [30], late := [31], moves := true, reads := true } := by decide +kernel

end

/-! ## What a test names (B4.5.1) -/

/-- An entry that tests the value `v` only. -/
def tested (v : LVal) : Program (capΘ [] (fun _ _ _ => True) (fun _ _ _ => True)) Empty where
  statics := []
  initV := fun _ => none
  locals := []
  entryEnv := fun _ => none
  entry := .cond (.lit v) .skip .skip
  funs := []

/-- **The literal of a test names identities as any other operand** (B4.5.1): the entry is not grounded if they do not exist. -/
theorem test_grounded : ¬ (tested (.desig 1000 1000)).Grounded ∧ (tested (.data [1])).Grounded :=
  ⟨fun h => absurd (show 1000 < 0 from h.entry.1.1) (by decide), ⟨fun _ h => absurd h List.not_mem_nil, ⟨trivial, trivial, trivial⟩, nofun⟩⟩

end Ern.Corpus.ControlFlow.Premises
