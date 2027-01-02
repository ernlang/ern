import Ern.ControlFlow.Residue

/-!
# The kinds of writes (TS-029)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-029; S3 B3.3.2–3. The content of a leaf does not say which resource it bears: the contracts of the types give it, by `ρ`, for every leaf of a state. So a write is classified on all the leaves, and not on those that it touches: a write of a discriminant can lose a payload.

* `WriteKind`, `writeKind`: the kind of a write, from the state before it and the one that it would give: it takes a resource away from a leaf, or it preserves the resources of an initialized destination, or it establishes a content;
* `kept_resources`: a write of the two last kinds loses no resource; `overwrites`: overwriting a resource by another content is of the first kind, whatever the legality of the O10 is;
* `preserved`, `established`: what is enough for the two other kinds.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- What the contracts of the types say: the resource that each leaf bears in a state, if it bears one. -/
abbrev Bears (R : Type) := Shared → Nat → Option R

/-- The kinds of TS-029. A write that `loses` a resource of a leaf is no initialization and no preserving write: the old value needs a designated end, a discharge by its protocol or a transfer before it. -/
inductive WriteKind where
  | establishes
  | preserves
  | loses
deriving DecidableEq, Repr

variable {R : Type} (ρ : Bears R)

/-- The resource `r` is borne by some leaf of the state. -/
def Borne (st : Shared) (r : R) : Prop := ∃ l, ρ st l = some r

open Classical in
/-- **The kind of the write at the place `p` that would take the state `st` to `st'`** (TS-029: "Classify the operation before execution"). -/
noncomputable def writeKind (st st' : Shared) (p : Nat) : WriteKind :=
  if ∃ l r, ρ st l = some r ∧ ρ st' l ≠ some r then .loses
  else if (∃ l ∈ region st.S p, st.S.I l = .init) ∧ ∀ l, ρ st' l = ρ st l then .preserves else .establishes

variable {ρ} {st st' : Shared} {p : Nat}

/-- **An initialization or a preserving write loses no resource** (TS-029). -/
theorem kept_resources (h : writeKind ρ st st' p ≠ .loses) {r : R} (hr : Borne ρ st r) : Borne ρ st' r := by
  obtain ⟨l, hl⟩ := hr
  refine Classical.byContradiction fun hn => h ?_
  unfold writeKind
  exact ite_eq_left ⟨l, r, hl, fun h' => hn ⟨l, h'⟩⟩

/-- **Overwriting a resource by another content is of neither kind** (TS-029: "Overwriting one open file with another does not"), even if the new content is a resource too, and even if the O10 is legal. -/
theorem overwrites {l : Nat} {r : R} (hr : ρ st l = some r) (hn : ρ st' l ≠ some r) : writeKind ρ st st' p = .loses := by
  unfold writeKind; exact ite_eq_left ⟨l, r, hr, hn⟩

/-- A write of an initialized destination that changes the resource of no leaf preserves them: "An ordinary increment may qualify". -/
theorem preserved {l : Nat} (hl : l ∈ region st.S p) (hi : st.S.I l = .init) (h : ∀ l, ρ st' l = ρ st l) : writeKind ρ st st' p = .preserves := by
  unfold writeKind
  rw [ite_eq_right (by rintro ⟨l, r, h₁, h₂⟩; exact h₂ ((h l).trans h₁)), ite_eq_left ⟨⟨l, hl, hi⟩, h⟩]

/-- A write that takes nothing away establishes the content of a destination that is not `Init`, or where it brings a resource. -/
theorem established (h : ∀ l r, ρ st l = some r → ρ st' l = some r) (hn : (∀ l ∈ region st.S p, st.S.I l ≠ .init) ∨ ∃ l, ρ st' l ≠ ρ st l) : writeKind ρ st st' p = .establishes := by
  unfold writeKind
  rw [ite_eq_right (by rintro ⟨l, r, h₁, h₂⟩; exact h₂ (h l r h₁)), ite_eq_right]
  rintro ⟨⟨l, hl, hi⟩, he⟩
  rcases hn with hn | ⟨l, hn⟩
  · exact hn l hl hi
  · exact hn (he l)

end Ern.TypeSystem
