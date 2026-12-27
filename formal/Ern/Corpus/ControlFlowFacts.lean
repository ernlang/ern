import Ern.Corpus.ControlFlowQuiet

/-!
# Control flow corpus: derivations on points (test module)

A fact domain whose facts are the predicates on the bindings and the state, without interference, and the rules of the judgment on it for the plans of the witnesses.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Facts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet

variable {Θ : Contracts}

/-- The domains of the facts on the bindings and the state, on the layers that satisfy `I`, with the contracts `pacts`, the relation on the prefixes `du`, the permitted stops `S` and the condition `G` on the
requests. -/
abbrev domOf (pacts : Nat → Option (Pact Θ Empty)) (I : List (Layer Θ Empty) → Prop) (du : List (Layer Θ Empty) → Prop) (S : List (Layer Θ Empty) → Halt → Prop) (G : Ask Θ Empty → Routes → Nat → Point → Prop) :
    Dom Θ Empty where
  Fact := Point → Prop
  γ A _ L pt := I L ∧ A pt
  rely _ s s' := s' = s
  Ob := Unit
  Holds _ := True
  Duty _ _ _ _ _ := True
  pacts := pacts
  due := du
  stops := S
  guard := G

section
variable {pacts : Nat → Option (Pact Θ Empty)} {I du : List (Layer Θ Empty) → Prop} {S : List (Layer Θ Empty) → Halt → Prop} {G : Ask Θ Empty → Routes → Nat → Point → Prop} {m : Mach} {c : Nat}
  {A B C : Point → Prop} {p q : Plan Θ Empty}

/-- The normal exit alone, with the fact `B`. -/
def one (B : Point → Prop) : Outs (domOf pacts I du S G)
  | none => some B
  | some _ => none

theorem kept (A : Point → Prop) : Kept (domOf pacts I du S G) c A := fun _ _ st' h hr => by
  have hr : st' = _ := hr
  subst hr; exact h

theorem d_skip : Derives (domOf pacts I du S G) (Ext.empty Θ) m c A (.run .skip) (one A) [] := .skip (kept A) rfl

theorem d_seq (h : Derives (domOf pacts I du S G) (Ext.empty Θ) m c A (.run p) (one B) []) (h' : Derives (domOf pacts I du S G) (Ext.empty Θ) m c B (.run q) (one C) []) :
    Derives (domOf pacts I du S G) (Ext.empty Θ) m c A (.run (.seq p q)) (one C) [] :=
  .seq (o₁ := []) (o₂ := []) (kept A) h (fun B' hB => by cases hB; exact h') fun w B' hB => by cases hB

theorem d_block {ℓ : Nat} (h : Derives (domOf pacts I du S G) (Ext.empty Θ) m c A (.run p) (one B) []) :
    Derives (domOf pacts I du S G) (Ext.empty Θ) m c A (.run (.block ℓ none p)) (one B) [] :=
  .block (kept A) h (fun B' hB => ⟨B, rfl, kept B, by cases hB; exact .refl _⟩) (fun w B' _ hB => by cases hB) fun w B' _ hB => by cases hB

theorem d_cond {t : Opd} {A₁ A₂ : Point → Prop} (h : ∀ pt, A pt → ∃ b, testOf pt.env t = some b ∧ if b then A₁ pt else A₂ pt)
    (h₁ : Derives (domOf pacts I du S G) (Ext.empty Θ) m c A₁ (.run p) (one B) []) (h₂ : Derives (domOf pacts I du S G) (Ext.empty Θ) m c A₂ (.run q) (one B) []) :
    Derives (domOf pacts I du S G) (Ext.empty Θ) m c A (.run (.cond t p q)) (one B) [] := by
  refine .cond (O := []) (o₁ := []) (o₂ := []) (side := fun b => some (if b then A₁ else A₂)) (kept A) (fun _ L pt hp => ?_) (fun B' hB => by cases hB; exact h₁) fun B' hB => by cases hB; exact h₂
  obtain ⟨b, hb, hA⟩ := h pt hp.2
  exact ⟨b, _, hb, rfl, hp.1, by cases b <;> exact hA⟩

end

end Ern.Corpus.ControlFlow.Facts
