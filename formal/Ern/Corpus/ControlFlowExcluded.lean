import Ern.ControlFlow.Fragment
import Ern.Corpus.ControlFlowSynchronized

/-!
# Control flow corpus: a named protocol that excludes, and one that does not (test module)

The law of the named protocols (`Excludes`: S2 C35, C44–C46, C51.2(d); B7.22; P37), on the leaf `x` of the class `Synchronized` that a lock protects.

* `Strict`: before the registration of the lock an access needs an effective `Modify` of its context on `x`; after it, the grant that the lock records. `strict_excludes`: this protocol satisfies the law, in every state of the kernel; `strict_sections`: the two sections run under it, with their two stores in order;
* `held_not_excluding`: `Held` asks for nothing while no lock is registered: in a state of the kernel, two contexts then satisfy it at once on a leaf that both can store in.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Synchronized

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted

/-- The recorded grant of the first lock is active, and a frame of the context holds it (S2 C16, C17). -/
def Granted (st : Kern) (c : Nat) : Prop := OptP ((st.2.1[0]?).bind (·.grant)) (fun g => OptP (st.1.A[g]?) (fun a => a.active = true ∧ ∃ f ∈ st.1.stk c, a.holder = .frame f) False) False

/-- **A named protocol that excludes** (S2 C35, C44, C52): while no lock is registered, the access needs an effective `Modify` of the context on `x`; then, the grant of the lock. -/
def Strict (st : Kern) (c : Nat) : Prop := (st.2.1 = [] ∧ ∃ a ∈ List.range st.1.A.length, CapAttr st.1 st.2.1 c a .modify ∧ effective st.1.flat a 3 = some .modify) ∨ (st.2.1 ≠ [] ∧ Granted st c)

instance (st : Kern) (c : Nat) : Decidable (Granted st c) := by unfold Granted; infer_instance
instance (st : Kern) (c : Nat) : Decidable (Strict st c) := by unfold Strict; infer_instance

/-- **The protocol satisfies the law in every state** (B7.22; P37; S2 C44–C46), reached by a program or not: an effective `Modify` leaves no capability to another context, and one frame is that of one context. -/
theorem strict_excludes : Excludes (Θs Strict) := fun st c d a b l hC hI hne hs _ hb ⟨pc, pd⟩ => by
  have hl : l = 3 := by
    have hs : (if l = 2 then some (Discipline.atomic 4 4) else if l = 3 then some .synchronized else none) = some .synchronized := hs
    split at hs
    · cases hs
    · split at hs
      · assumption
      · cases hs
  subst hl
  obtain ⟨m, hbm, hbl⟩ := hb
  replace pc : Strict st c := pc
  replace pd : Strict st d := pd
  rcases pc with ⟨-, x, -, hx, he⟩ | ⟨hr, hg⟩
  · exact capAttr_compat hC.1.nodup hI.1.1 hC.2 hne hx rfl b 3 m he hbm hbl
  · rcases pd with ⟨hr', -⟩ | ⟨-, hg'⟩
    · exact hr hr'
    · unfold Granted at hg hg'
      cases h₁ : (st.2.1[0]?).bind (·.grant) with
      | none => rw [h₁] at hg; exact hg
      | some g =>
        rw [h₁] at hg hg'
        cases h₂ : st.1.A[g]? with
        | none => simp only [OptP, h₂] at hg
        | some y =>
          simp only [OptP, h₂] at hg hg'
          obtain ⟨-, f, hf, e⟩ := hg
          obtain ⟨-, f', hf', e'⟩ := hg'
          rw [e] at e'; cases e'
          exact hne (ReparentAux.stk_unique hC.1.nodup hf hf')

/-- **The two sections under it** (B7.22; B7.28; S2 C44, C48, C52, C51.2(d)): the entry builds `x` by its own right before the registration, and each task stores in `x` under the grant. Each has an observation of `x` when it stores, and the other one too; the two stores are in order. -/
theorem strict_sections : Went [] blank (sections Strict) (fun H s => Conforms (reference (Θs Strict)) H s (sections Strict).length ∧ Cleared (reference (Θs Strict)) H 14 17) ∧
    (∀ c ∈ [1, 2], ∀ i ∈ [14, 17], cap (before (sections Strict) i).S (before (sections Strict) i).L.reg c 3 = some .observe) ∧ SyncLeaf (Θs Strict).ks 3 := by
  have h : passing Ready₃ (sections Strict) (origin [] blank) 0 [] (fun ys _ => okay (reference (Θs Strict)) ys && (ys.all (fun y => settledAt y.2) && decide (Linking (reference (Θs Strict)) ys 1 14 2 17))) = true := by decide +kernel
  obtain ⟨h₁, h₂⟩ := passing_spec ready_goes h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  obtain ⟨g₁, g₂, hord⟩ := okay_iff.1 h₂.1
  have hU := went_unfolding (Θ := Θs Strict) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  obtain ⟨g₃, g₄, g₅⟩ := orderly_of hord pass_lists hU g₁
  refine ⟨⟨h₁, conforming hU (by decide) rfl (fun i hi => ?_) (fun i c d v st hx => ?_) g₃ g₄ g₅ (g₂.sources pass_lists), (of_decide_eq_true h₂.2.2 : Linking _ _ 1 14 2 17).cleared hord pass_lists hU⟩, by decide +kernel, rfl⟩
  · unfold historyAt; rw [List.getElem?_eq_none hi]; rfl
  · obtain ⟨x, hx', e⟩ := Option.map_eq_some_iff.1 hx
    have := List.all_eq_true.1 h₂.2.1 _ ((pass_lists.mem i _).1 hx)
    cases this

/-- **`Held` does not exclude**: the state of the kernel is the one of the script before the first section, with no lock registered. Each task has a capability on `x`, and `Held` asks for nothing. The law is on every state of the kernel, so `Held` is outside of it, though the two sections are ordered under it. -/
theorem held_not_excluding : ¬ Excludes (Θs Held) := fun hE => by
  have hU := went_unfolding (Θ := Θs Held) (fun _ _ h => h.elim) (show StaticsOK [] by decide) sections_ordered.1.1
  have hk := hU.kernels 13
  have hc : Capable ((before (sections Held) 13).S, [], []) 1 6 3 ∧ Capable ((before (sections Held) 13).S, [], []) 2 7 3 := by
    have : (CapAttr (before (sections Held) 13).S [] 1 6 .observe ∧ Allows (effective (before (sections Held) 13).S.flat 6 3) .observe) ∧ CapAttr (before (sections Held) 13).S [] 2 7 .observe ∧ Allows (effective (before (sections Held) 13).S.flat 7 3) .observe := by decide +kernel
    exact ⟨⟨_, this.1⟩, _, this.2⟩
  exact hE ((before (sections Held) 13).S, [], []) 1 2 6 7 3 hk.1.1 hk.1.2.1 (by decide) rfl hc.1 hc.2 ⟨.inl rfl, .inl rfl⟩

end Ern.Corpus.ControlFlow.Synchronized
