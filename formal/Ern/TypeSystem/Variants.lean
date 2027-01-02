import Ern.TypeSystem.Forms

/-!
# The codes of a sum and its whole transfer (TS-009)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-009. The physical disposition of TS-010 is not represented: the positions are separate, and nothing here is a compact representation.

* `Filled`: each leaf of a form has a code of the existing domain of its class. No code is added for a position that is not active: the domain is the one that the representation supplier gives to this class;
* `filled_iff`: a form can be filled exactly when each of its leaf classes has a code. `no_filler`: without the filler of one position, the representation does not cover the instance; this is a limit of the representation, and no condition on a type parameter;
* `sum_filled`: a sum with the codes of its active payload is completed by fillers at the other positions;
* `whole_init`, `hole_refused`: a whole O4 requires every source leaf `Init`, inactive positions included (S1 §63.3; S3 B5.2.2).
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The existing domain of the codes of each leaf class, as the representation supplier gives it (TS-009, TS-031). -/
abbrev Codes := LeafTy → Nat → Prop

/-- The codes are in the domains of the leaves, position by position. -/
inductive Filled (R : Codes) : List LeafTy → List Nat → Prop where
  | nil : Filled R [] []
  | cons {l : LeafTy} {c : Nat} {ls : List LeafTy} {cs : List Nat} : R l c → Filled R ls cs → Filled R (l :: ls) (c :: cs)

variable {R : Codes}

theorem Filled.append {ls ls' : List LeafTy} {cs cs' : List Nat} (h : Filled R ls cs) (h' : Filled R ls' cs') : Filled R (ls ++ ls') (cs ++ cs') := by
  induction h with
  | nil => exact h'
  | cons hc _ ih => exact .cons hc ih

theorem Filled.length {ls : List LeafTy} {cs : List Nat} (h : Filled R ls cs) : cs.length = ls.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **A list of leaves can be filled exactly when each class has a code in its own domain** (TS-009: "The representation supplier shall justify lawful production of every filler in its existing domain"). -/
theorem filled_iff {ls : List LeafTy} : (∃ cs, Filled R ls cs) ↔ ∀ l ∈ ls, ∃ c, R l c := by
  induction ls with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => ⟨[], .nil⟩⟩
  | cons l ls ih =>
    constructor
    · rintro ⟨_, h⟩
      cases h with | cons hc hs => exact List.forall_mem_cons.2 ⟨⟨_, hc⟩, ih.1 ⟨_, hs⟩⟩
    · intro h
      obtain ⟨⟨c, hc⟩, hs⟩ := List.forall_mem_cons.1 h
      obtain ⟨cs, hcs⟩ := ih.2 hs
      exact ⟨c :: cs, .cons hc hcs⟩

/-- **A representation without a required filler cannot cover the instance** (TS-009): a leaf class without code leaves no complete list of codes. -/
theorem no_filler {ls : List LeafTy} {l : LeafTy} (hl : l ∈ ls) (hn : ∀ c, ¬ R l c) (cs : List Nat) : ¬ Filled R ls cs := fun h => by
  obtain ⟨c, hc⟩ := filled_iff.1 ⟨cs, h⟩ l hl; exact hn c hc

theorem leavesOf_append (l l' : List Form) : Form.leavesOf (l ++ l') = Form.leavesOf l ++ Form.leavesOf l' := by
  induction l with
  | nil => simp [Form.leavesOf]
  | cons x l ih => simp [Form.leavesOf, ih]

/-- **The codes of a sum with separate positions** (TS-009): the code `i` of the discriminant, the codes `cs` of the active payload, and a filler at each position of the payloads `pre` and `post` of the other alternatives. The fillers are codes of the existing domains; the active codes are unchanged, and only
them are named by the program projections. -/
theorem sum_filled {n i : Nat} {pre act post : List Form} {cs : List Nat} (hi : R (.tag n) i) (ha : Filled R (Form.leavesOf act) cs) (hf : ∀ l ∈ Form.leavesOf pre ++ Form.leavesOf post, ∃ c, R l c) :
    ∃ xs ys, Filled R (Form.node (.leaf (.tag n) :: (pre ++ act ++ post))).leaves (i :: (xs ++ cs ++ ys)) := by
  obtain ⟨xs, hx⟩ := filled_iff.2 fun l hl => hf l (List.mem_append_left _ hl)
  obtain ⟨ys, hy⟩ := filled_iff.2 fun l hl => hf l (List.mem_append_right _ hl)
  refine ⟨xs, ys, ?_⟩
  simp only [Form.leaves, Form.leavesOf, leavesOf_append, List.cons_append, List.nil_append]
  exact .cons hi ((hx.append ha).append hy)

/-! ## The whole O4 (S1 §63.3) -/

variable {Θ : Contracts} {st : Shared} {c a src a' dst : Nat}

/-- **A whole O4 requires each source leaf `Init`** (S1 §63.3; S3 B5.2.2; TS-009), whatever alternative is active. -/
theorem whole_init (h : Legal c (.transfer a src a' dst : Demand Θ) st) : ∀ l ∈ region st.S src, st.S.I l = .init := fun l hl => (show TransferPreC Θ.ks.toK st.S c src dst from h.1).srcInit l hl

/-- So one position that is left `Uninit` prevents it, an inactive one included. -/
theorem hole_refused {l : Nat} (hl : l ∈ region st.S src) (hu : st.S.I l = .uninit) : ¬ Legal c (.transfer a src a' dst : Demand Θ) st := fun h => by
  have := whole_init h l hl; rw [hu] at this; cases this

end Ern.TypeSystem
