import Ern.TypeSystem.Types

/-!
# The key of a local operator (TS-013)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-013. Nothing here composes the declarations of several modules, and no conversion is introduced: both belong to the interface rules.

* `Key`: an operator with the exact ordered pair of the resolved types of its operands;
* `Table.Coherent`: at most one entry for each key. `Table.find`: the entry of a use, by its key alone;
* `coherent_unique`, `alias_conflict`, `reversed_key`: an entry is the only one of its key; two entries whose written types resolve to one pair conflict, whatever synonyms write them; the reversed pair is another key when its two types are different.
-/

namespace Ern.TypeSystem

/-- The binary operators of the bounded exception (TS-013): their names carry no meaning here. -/
inductive Operator where
  | add | sub | mul | div
deriving DecidableEq, Repr

/-- The key of an entry (TS-013): the operator and the ordered pair of resolved operand types. -/
structure Key where
  op : Operator
  left : Ty
  right : Ty
deriving DecidableEq, Repr

/-- A declared entry: its operator, its written operand types, and the function that it designates. -/
structure Entry where
  op : Operator
  left : Ty
  right : Ty
  fn : Nat
deriving DecidableEq, Repr

variable {Γ : TypeCtx}

/-- The entry has the key `k`: its written types resolve to those of `k`. -/
def Entry.Has (Γ : TypeCtx) (e : Entry) (k : Key) : Prop := e.op = k.op ∧ Resolves Γ e.left k.left ∧ Resolves Γ e.right k.right

/-- An entry has one key. -/
theorem Entry.Has.det {e : Entry} {k k' : Key} (h : e.Has Γ k) (h' : e.Has Γ k') : k = k' := by
  obtain ⟨_, _, _⟩ := k; obtain ⟨_, _, _⟩ := k'
  obtain ⟨h₁, h₂, h₃⟩ := h; obtain ⟨h₁', h₂', h₃'⟩ := h'
  simp only [Key.mk.injEq]
  exact ⟨h₁.symm.trans h₁', h₂.det h₂', h₃.det h₃'⟩

/-- **At most one entry for each key** (TS-013): two positions of the table never have one key. -/
def Coherent (Γ : TypeCtx) (T : List Entry) : Prop := ∀ (i j : Nat) (e e' : Entry) (k : Key), T[i]? = some e → T[j]? = some e' → e.Has Γ k → e'.Has Γ k → i = j

/-- The entry of a use is the only one of its key. -/
theorem coherent_unique {T : List Entry} (h : Coherent Γ T) {e e' : Entry} {k : Key} (he : e ∈ T) (he' : e' ∈ T) (hk : e.Has Γ k) (hk' : e'.Has Γ k) : e = e' := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  obtain ⟨j, hj⟩ := List.getElem?_of_mem he'
  obtain rfl := h i j e e' k hi hj hk hk'
  rw [hi] at hj; exact Option.some.inj hj

/-- **Two entries for one key conflict** (TS-013), even if synonyms write their types in two ways: the same resolved types give the same key. -/
theorem key_conflict {T : List Entry} {i j : Nat} (hij : i ≠ j) {e e' : Entry} (he : T[i]? = some e) (he' : T[j]? = some e') (ho : e.op = e'.op) (hl : Same Γ e.left e'.left) (hr : Same Γ e.right e'.right) : ¬ Coherent Γ T := fun h => by
  obtain ⟨l, h₁, h₂⟩ := hl
  obtain ⟨r, h₃, h₄⟩ := hr
  exact hij (h i j e e' ⟨e.op, l, r⟩ he he' ⟨rfl, h₁, h₃⟩ ⟨ho.symm, h₂, h₄⟩)

/-- **The reversed pair of two different types is another key** (TS-013). -/
theorem reversed_key {op : Operator} {t u : Ty} (h : t ≠ u) : Key.mk op t u ≠ Key.mk op u t := fun e => h (Key.mk.inj e).2.1

section
variable [DecidablePred Γ.target.f16] [DecidablePred Γ.target.f32] [DecidablePred Γ.target.f64]

variable (Γ) in
/-- The key of an entry, computed with `n` steps. -/
def Entry.key (n : Nat) (e : Entry) : Option Key := (resolve Γ n e.left).bind fun l => (resolve Γ n e.right).map fun r => ⟨e.op, l, r⟩

theorem Entry.key_has {n : Nat} {e : Entry} {k : Key} (h : e.key Γ n = some k) : e.Has Γ k := by
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, (resolve_sound n).1 _ _ hl, (resolve_sound n).1 _ _ hr⟩

/-- The coherence of a table from its computed keys: each entry has one, and they are pairwise different. -/
theorem coherent_of_keys {n : Nat} {T : List Entry} {ks : List Key} (h : T.map (Entry.key Γ n) = ks.map some) (hk : ks.Nodup) : Coherent Γ T := by
  have key : ∀ (i : Nat) (e : Entry) (k : Key), T[i]? = some e → e.Has Γ k → ks[i]? = some k := fun i e k he hk => by
    have h₁ : (T.map (Entry.key Γ n))[i]? = some (e.key Γ n) := by rw [List.getElem?_map, he]; rfl
    rw [h, List.getElem?_map] at h₁
    obtain ⟨k', h₂, h₃⟩ := Option.map_eq_some_iff.1 h₁
    rw [h₂, (Entry.key_has h₃.symm).det hk]
  intro i j e e' k he he' h₁ h₂
  have hi := key i e k he h₁
  have hj := key j e' k he' h₂
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 hk).1 (hi.trans hj.symm)

end

end Ern.TypeSystem
