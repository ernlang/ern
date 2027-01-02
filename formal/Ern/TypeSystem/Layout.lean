import Ern.ControlFlow.Shapes
import Ern.TypeSystem.Types

/-!
# Ordered forms and their positions (TS-007, TS-014)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-007 and TS-014 (second paragraph).

* `Form`: the finite ordered tree of the in-place parts of a resolved form, with the class of each leaf. It holds no offset, no padding and no physical order;
* `Form.shape`: the inherited `UnitShape` of a form: each node comes before its parts, which keep their order;
* `Form.pos`: the position of a path of parts. It is a bijection between the paths of the form and the positions of its shape (`Form.pos_lt`, `Form.pos_surj`, `Form.pos_inj`), the root is at 0, and it goes along the traversal of the children (`Form.shape_up`, `Form.shape_kids`), in the shape and in every state where this shape is
  placed (`grafted_kids`);
* `consumed_keeps`: an O4 moves no position: the children of every place are the same after it.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The class of a leaf of a form (TS-007, TS-009, TS-031): a scalar, the discriminant of an enumeration with `n` alternatives, a pointer, the phase leaf of the protocol of a declaration, the in-place part of the owner of a separate storage, a shared cell, or the position of a part without bytes that holds no datum
(a `void`, a value without component, an empty array). -/
inductive LeafTy where
  | scalar (p : Prim)
  | tag (n : Nat)
  | ptr (m : Mode) (t : Ty)
  | phase (d : Nat)
  | owner (d : Nat) (as : Args)
  | cell (k : Sharing) (t : Ty)
  | mark
deriving DecidableEq, Repr

/-- The finite ordered tree of the in-place parts (TS-007). -/
inductive Form where
  | leaf (l : LeafTy)
  | node (fs : List Form)

/-- The class of the leaf at the root of a form, if it is one. -/
def Form.label : Form → Option LeafTy
  | .leaf l => some l
  | .node _ => none

mutual
/-- The number of the positions of a form. -/
def Form.size : Form → Nat
  | .leaf _ => 1
  | .node fs => Form.sizes fs + 1
def Form.sizes : List Form → Nat
  | [] => 0
  | f :: fs => f.size + Form.sizes fs
end

mutual
/-- The classes of the leaves, in order. -/
def Form.leaves : Form → List LeafTy
  | .leaf l => [l]
  | .node fs => Form.leavesOf fs
def Form.leavesOf : List Form → List LeafTy
  | [] => []
  | f :: fs => f.leaves ++ Form.leavesOf fs
end

section
variable (κ : Option LeafTy → Nat)

mutual
/-- The elements of the shape of a form at the base `b`, under the parent `u`: the node, then its parts in order. `κ` gives the abstract kind of each element (S1 §40), from its class. -/
def Form.lay : Nat → Option Nat → Form → UnitShape
  | _, u, .leaf l => [(u, κ (some l))]
  | b, u, .node fs => (u, κ none) :: Form.lays (b + 1) (some b) fs
def Form.lays : Nat → Option Nat → List Form → UnitShape
  | _, _, [] => []
  | b, u, f :: fs => f.lay b u ++ Form.lays (b + f.size) u fs
end

/-- **The inherited shape of a form** (TS-007, TS-014; S3 B2.1.3–4): one root, at the index zero. -/
def Form.shape (f : Form) : UnitShape := f.lay κ 0 none

end

mutual
/-- The part at a path, a list of ranks. -/
def Form.at : Form → List Nat → Option Form
  | f, [] => some f
  | .leaf _, _ :: _ => none
  | .node fs, i :: p => Form.ats fs i p
def Form.ats : List Form → Nat → List Nat → Option Form
  | [], _, _ => none
  | f :: _, 0, p => f.at p
  | _ :: fs, i + 1, p => Form.ats fs i p
end

mutual
/-- **The position of a path** (TS-007, TS-014). -/
def Form.pos : Form → List Nat → Option Nat
  | _, [] => some 0
  | .leaf _, _ :: _ => none
  | .node fs, i :: p => (Form.poss fs i p).map (· + 1)
def Form.poss : List Form → Nat → List Nat → Option Nat
  | [], _, _ => none
  | f :: _, 0, p => f.pos p
  | f :: fs, i + 1, p => (Form.poss fs i p).map (f.size + ·)
end

theorem Form.pos_nil (f : Form) : f.pos [] = some 0 := by cases f <;> rfl
theorem Form.at_nil (f : Form) : f.at [] = some f := by cases f <;> rfl
theorem Form.size_pos (f : Form) : 0 < f.size := by cases f <;> simp [Form.size]

mutual
/-- A path has a position exactly when it leads to a part. -/
theorem Form.pos_at : ∀ (f : Form) (p : List Nat), (f.pos p).isSome = (f.at p).isSome
  | f, [] => by rw [f.pos_nil, f.at_nil]; rfl
  | .leaf _, _ :: _ => rfl
  | .node fs, i :: p => by simp only [Form.pos, Form.at, Option.isSome_map]; exact Form.poss_ats fs i p
theorem Form.poss_ats : ∀ (fs : List Form) (i : Nat) (p : List Nat), (Form.poss fs i p).isSome = (Form.ats fs i p).isSome
  | [], _, _ => rfl
  | f :: _, 0, p => by simp only [Form.poss, Form.ats]; exact f.pos_at p
  | f :: fs, i + 1, p => by simp only [Form.poss, Form.ats, Option.isSome_map]; exact Form.poss_ats fs i p
end

mutual
/-- The positions are those of the shape. -/
theorem Form.pos_lt : ∀ (f : Form) (p : List Nat) (k : Nat), f.pos p = some k → k < f.size
  | f, [], k, h => by rw [f.pos_nil] at h; cases h; exact f.size_pos
  | .leaf _, _ :: _, _, h => by cases h
  | .node fs, i :: p, k, h => by
    simp only [Form.pos] at h
    obtain ⟨k', h', rfl⟩ := Option.map_eq_some_iff.1 h
    have := Form.poss_lt fs i p k' h'
    simp only [Form.size]; omega
theorem Form.poss_lt : ∀ (fs : List Form) (i : Nat) (p : List Nat) (k : Nat), Form.poss fs i p = some k → k < Form.sizes fs
  | [], _, _, _, h => by cases h
  | f :: fs, 0, p, k, h => by have := f.pos_lt p k h; simp only [Form.sizes]; omega
  | f :: fs, i + 1, p, k, h => by
    simp only [Form.poss] at h
    obtain ⟨k', h', rfl⟩ := Option.map_eq_some_iff.1 h
    have := Form.poss_lt fs i p k' h'
    simp only [Form.sizes]; omega
end

mutual
/-- **Each position is that of a path.** -/
theorem Form.pos_surj : ∀ (f : Form) (k : Nat), k < f.size → ∃ p, f.pos p = some k
  | .leaf l, k, h => ⟨[], by simp only [Form.size] at h; rw [Form.pos_nil, show k = 0 by omega]⟩
  | .node fs, 0, _ => ⟨[], rfl⟩
  | .node fs, k + 1, h => by
    obtain ⟨i, p, h'⟩ := Form.poss_surj fs k (by simp only [Form.size] at h; omega)
    exact ⟨i :: p, by simp only [Form.pos, h', Option.map_some]⟩
theorem Form.poss_surj : ∀ (fs : List Form) (k : Nat), k < Form.sizes fs → ∃ i p, Form.poss fs i p = some k
  | [], k, h => absurd h (Nat.not_lt_zero _)
  | f :: fs, k, h => by
    by_cases hk : k < f.size
    · obtain ⟨p, hp⟩ := f.pos_surj k hk; exact ⟨0, p, hp⟩
    · obtain ⟨i, p, hp⟩ := Form.poss_surj fs (k - f.size) (by simp only [Form.sizes] at h; omega)
      exact ⟨i + 1, p, by simp only [Form.poss, hp, Option.map_some]; rw [show f.size + (k - f.size) = k by omega]⟩
end

mutual
/-- **Two paths with one position are one path.** -/
theorem Form.pos_inj : ∀ (f : Form) (p q : List Nat) (k : Nat), f.pos p = some k → f.pos q = some k → p = q
  | _, [], [], _, _, _ => rfl
  | .leaf _, _ :: _, _, _, h, _ => by cases h
  | .leaf _, _, _ :: _, _, _, h => by cases h
  | .node fs, [], i :: q, k, h, h' => by
    simp only [Form.pos] at h h'; cases h
    obtain ⟨_, _, h'⟩ := Option.map_eq_some_iff.1 h'; exact absurd h' (Nat.succ_ne_zero _)
  | .node fs, i :: p, [], k, h, h' => by
    simp only [Form.pos] at h h'; cases h'
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; exact absurd h (Nat.succ_ne_zero _)
  | .node fs, i :: p, j :: q, k, h, h' => by
    simp only [Form.pos] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 h'
    obtain rfl : b = a := Nat.succ.inj e
    obtain ⟨rfl, rfl⟩ := Form.poss_inj fs i j p q _ ha hb; rfl
theorem Form.poss_inj : ∀ (fs : List Form) (i j : Nat) (p q : List Nat) (k : Nat), Form.poss fs i p = some k → Form.poss fs j q = some k → i = j ∧ p = q
  | [], _, _, _, _, _, h, _ => by cases h
  | f :: _, 0, 0, p, q, k, h, h' => ⟨rfl, f.pos_inj p q k h h'⟩
  | f :: fs, 0, j + 1, p, q, k, h, h' => by
    have := f.pos_lt p k h
    simp only [Form.poss] at h'; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h'; omega
  | f :: fs, i + 1, 0, p, q, k, h, h' => by
    have := f.pos_lt q k h'
    simp only [Form.poss] at h; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; omega
  | f :: fs, i + 1, j + 1, p, q, k, h, h' => by
    simp only [Form.poss] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 h'
    obtain rfl : b = a := by omega
    obtain ⟨rfl, rfl⟩ := Form.poss_inj fs i j p q _ ha hb; exact ⟨rfl, rfl⟩
end

mutual
/-- The parts of a node are in the order of their ranks. -/
theorem Form.pos_mono : ∀ (f : Form) (p : List Nat) (i j : Nat) (k l : Nat), i < j → f.pos (p ++ [i]) = some k → f.pos (p ++ [j]) = some l → k < l
  | .leaf _, [], _, _, _, _, _, h, _ | .leaf _, _ :: _, _, _, _, _, _, h, _ => by cases h
  | .node fs, [], i, j, k, l, hij, h, h' => by
    simp only [List.nil_append, Form.pos] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := Form.poss_mono fs i j a b hij ha hb; omega
  | .node fs, n :: p, i, j, k, l, hij, h, h' => by
    simp only [List.cons_append, Form.pos] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := Form.poss_mono' fs n p i j a b hij ha hb; omega
theorem Form.poss_mono : ∀ (fs : List Form) (i j : Nat) (k l : Nat), i < j → Form.poss fs i [] = some k → Form.poss fs j [] = some l → k < l
  | [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, _, 0, _, _, hij, _, _ => absurd hij (Nat.not_lt_zero _)
  | f :: fs, 0, j + 1, k, l, _, h, h' => by
    have := f.pos_lt [] k h
    simp only [Form.poss] at h'; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h'; omega
  | f :: fs, i + 1, j + 1, k, l, hij, h, h' => by
    simp only [Form.poss] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := Form.poss_mono fs i j a b (Nat.lt_of_succ_lt_succ hij) ha hb; omega
theorem Form.poss_mono' : ∀ (fs : List Form) (n : Nat) (p : List Nat) (i j : Nat) (k l : Nat), i < j → Form.poss fs n (p ++ [i]) = some k → Form.poss fs n (p ++ [j]) = some l → k < l
  | [], _, _, _, _, _, _, _, h, _ => by cases h
  | f :: _, 0, p, i, j, k, l, hij, h, h' => f.pos_mono p i j k l hij h h'
  | f :: fs, n + 1, p, i, j, k, l, hij, h, h' => by
    simp only [Form.poss] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := Form.poss_mono' fs n p i j a b hij ha hb; omega
end

mutual
/-- A part comes after the part that contains it. -/
theorem Form.pos_lt_child : ∀ (f : Form) (q : List Nat) (i j k : Nat), f.pos q = some j → f.pos (q ++ [i]) = some k → j < k
  | .leaf _, [], _, _, _, _, h | .leaf _, _ :: _, _, _, _, _, h => by cases h
  | .node fs, [], i, j, k, h, h' => by
    rw [Form.pos_nil] at h; cases h
    simp only [List.nil_append, Form.pos] at h'
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h'; exact Nat.succ_pos _
  | .node fs, m :: q, i, j, k, h, h' => by
    simp only [List.cons_append, Form.pos] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact Nat.succ_lt_succ (Form.poss_lt_child fs m q i a b ha hb)
theorem Form.poss_lt_child : ∀ (fs : List Form) (m : Nat) (q : List Nat) (i j k : Nat), Form.poss fs m q = some j → Form.poss fs m (q ++ [i]) = some k → j < k
  | [], _, _, _, _, _, h, _ => by cases h
  | f :: _, 0, q, i, j, k, h, h' => f.pos_lt_child q i j k h h'
  | f :: fs, m + 1, q, i, j, k, h, h' => by
    simp only [Form.poss] at h h'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := Form.poss_lt_child fs m q i a b ha hb; omega
end

section
variable {κ : Option LeafTy → Nat}

mutual
theorem Form.lay_length : ∀ (f : Form) (b : Nat) (u : Option Nat), (f.lay κ b u).length = f.size
  | .leaf _, _, _ => rfl
  | .node fs, b, u => by simp only [Form.lay, Form.size, List.length_cons, Form.lays_length fs]
theorem Form.lays_length : ∀ (fs : List Form) (b : Nat) (u : Option Nat), (Form.lays κ b u fs).length = Form.sizes fs
  | [], _, _ => rfl
  | f :: fs, b, u => by simp only [Form.lays, Form.sizes, List.length_append, f.lay_length, Form.lays_length fs]
end

theorem Form.shape_length (f : Form) : (f.shape κ).length = f.size := f.lay_length 0 none

/-- The parent of the element at the end of a path: the element before its last step, or `u` for the first one. -/
def parentAt (b : Nat) (u : Option Nat) (q : List Nat → Option Nat) : List Nat → Option Nat
  | [] => u
  | i :: p => (q ((i :: p).dropLast)).map (b + ·)

mutual
/-- The element of the shape at the position of a path: its parent is at the position of the path without its last step, and its kind is that of its class. -/
theorem Form.lay_get : ∀ (f : Form) (b : Nat) (u : Option Nat) (p : List Nat) (k : Nat), f.pos p = some k → ∃ g, f.at p = some g ∧ (f.lay κ b u)[k]? = some (parentAt b u f.pos p, κ g.label)
  | f, b, u, [], k, h => by
    rw [f.pos_nil] at h; cases h
    exact ⟨f, f.at_nil, by cases f <;> rfl⟩
  | .leaf _, _, _, _ :: _, _, h => by cases h
  | .node fs, b, u, i :: p, k, h => by
    simp only [Form.pos] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g, hg, he⟩ := Form.lays_get fs (b + 1) (some b) i p a ha
    refine ⟨g, hg, ?_⟩
    simp only [Form.lay, List.getElem?_cons_succ]
    rw [he]
    cases p with
    | nil => simp [parentAt, Form.pos]
    | cons j p =>
      simp only [parentAt, List.dropLast, Form.pos]
      cases Form.poss fs i ((j :: p).dropLast) <;> simp <;> omega
theorem Form.lays_get : ∀ (fs : List Form) (b : Nat) (u : Option Nat) (i : Nat) (p : List Nat) (k : Nat), Form.poss fs i p = some k → ∃ g, Form.ats fs i p = some g ∧ (Form.lays κ b u fs)[k]? = some (parentAt b u (Form.poss fs i) p, κ g.label)
  | [], _, _, _, _, _, h => by cases h
  | f :: fs, b, u, 0, p, k, h => by
    obtain ⟨g, hg, he⟩ := f.lay_get b u p k h
    refine ⟨g, hg, ?_⟩
    have hk : k < (f.lay κ b u).length := by rw [f.lay_length]; exact f.pos_lt p k h
    simp only [Form.lays]
    rw [List.getElem?_append_left hk, he]
    cases p <;> rfl
  | f :: fs, b, u, i + 1, p, k, h => by
    simp only [Form.poss] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g, hg, he⟩ := Form.lays_get fs (b + f.size) u i p a ha
    refine ⟨g, hg, ?_⟩
    simp only [Form.lays]
    rw [List.getElem?_append_right (by rw [f.lay_length]; omega), f.lay_length, Nat.add_sub_cancel_left, he]
    cases p with
    | nil => rfl
    | cons j p =>
      simp only [parentAt, Form.poss]
      cases Form.poss fs i ((j :: p).dropLast) <;> simp <;> omega
end

/-- **The parent of the part at `p ++ [i]` is the part at `p`** (TS-014): the bijection goes along the traversal of the children. -/
theorem Form.shape_up {f : Form} {p : List Nat} {i k : Nat} (h : f.pos (p ++ [i]) = some k) : (f.shape κ).up k = f.pos p := by
  obtain ⟨g, -, he⟩ := f.lay_get (κ := κ) 0 none _ _ h
  unfold UnitShape.up Form.shape
  rw [he, Option.bind_some]
  cases p with
  | nil => simp [parentAt, Form.pos_nil]
  | cons j p =>
    simp only [List.cons_append, parentAt]
    rw [show (j :: (p ++ [i])).dropLast = j :: p from List.dropLast_concat (l₁ := j :: p)]
    cases f.pos (j :: p) <;> simp

/-- The root has no parent, and no other part is without one. -/
theorem Form.shape_root {f : Form} {k : Nat} (hk : k < f.size) : (f.shape κ).up k = none ↔ k = 0 := by
  obtain ⟨p, hp⟩ := f.pos_surj k hk
  rcases List.eq_nil_or_concat p with rfl | ⟨q, i, rfl⟩
  · rw [f.pos_nil] at hp; cases hp
    obtain ⟨g, -, he⟩ := f.lay_get (κ := κ) 0 none _ _ f.pos_nil
    simp [UnitShape.up, Form.shape, he, parentAt]
  · rw [List.concat_eq_append] at hp
    rw [Form.shape_up hp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exfalso
      obtain ⟨g, hg, he⟩ := f.lay_get (κ := κ) 0 none _ _ hp
      have hlt : k < (f.shape κ).length := by rw [f.shape_length]; exact hk
      -- a path that leads to a part has a prefix that does
      have key : ∀ (f : Form) (q : List Nat) (i : Nat), (f.at (q ++ [i])).isSome → (f.at q).isSome := by
        intro f q
        induction q generalizing f with
        | nil => intro i _; rw [f.at_nil]; rfl
        | cons j q ih =>
          intro i h
          cases f with
          | leaf => simp [Form.at] at h
          | node fs =>
            simp only [List.cons_append, Form.at] at h ⊢
            induction fs generalizing j with
            | nil => simp [Form.ats] at h
            | cons g gs ih' => cases j with
              | zero => simp only [Form.ats] at h ⊢; exact ih g i h
              | succ j => simp only [Form.ats] at h ⊢; exact ih' j h
      have := key f q i (by rw [hg]; rfl)
      rw [← f.pos_at, h] at this; cases this
    · subst h
      have := f.pos_inj _ [] 0 hp f.pos_nil
      simp at this

/-- **The children of the part at `p` are the parts at `p ++ [0]`, `p ++ [1]`, …, in this order** (TS-007, TS-014): the order of the siblings is the declared one. -/
theorem Form.shape_kids {f : Form} {p : List Nat} {j : Nat} (h : f.pos p = some j) : ∃ n, (∀ i, i < n ↔ (f.pos (p ++ [i])).isSome) ∧ (f.shape κ).kids j = (List.range n).map fun i => (f.pos (p ++ [i])).getD 0 := by
  -- the number of the children
  have hcount : ∃ n, ∀ i, i < n ↔ (f.pos (p ++ [i])).isSome := by
    have key : ∀ (f : Form) (q : List Nat), ∃ n, ∀ i, i < n ↔ (f.at (q ++ [i])).isSome := by
      have list : ∀ fs : List Form, ∀ i, i < fs.length ↔ (Form.ats fs i []).isSome := by
        intro fs
        induction fs with
        | nil => intro i; simp [Form.ats]
        | cons g gs ih => intro i; cases i with
          | zero => simp [Form.ats, Form.at_nil]
          | succ i => simp only [List.length_cons, Nat.add_lt_add_iff_right, Form.ats]; exact ih i
      intro f q
      induction q generalizing f with
      | nil => cases f with
        | leaf => exact ⟨0, fun i => by simp [Form.at]⟩
        | node fs => exact ⟨fs.length, fun i => by simp only [List.nil_append, Form.at]; exact list fs i⟩
      | cons j q ih => cases f with
        | leaf => exact ⟨0, fun i => by simp [Form.at]⟩
        | node fs =>
          simp only [List.cons_append, Form.at]
          induction fs generalizing j with
          | nil => exact ⟨0, fun i => by simp [Form.ats]⟩
          | cons g gs ih' => cases j with
            | zero => simp only [Form.ats]; exact ih g
            | succ j => simp only [Form.ats]; exact ih' j
    obtain ⟨n, hn⟩ := key f p
    exact ⟨n, fun i => by rw [f.pos_at]; exact hn i⟩
  obtain ⟨n, hn⟩ := hcount
  refine ⟨n, hn, ?_⟩
  have hs : ∀ i < n, f.pos (p ++ [i]) = some ((f.pos (p ++ [i])).getD 0) := fun i hi => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((hn i).1 hi); rw [hk]; rfl
  have h₁ : ((f.shape κ).kids j).Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  have h₂ : ((List.range n).map fun i => (f.pos (p ++ [i])).getD 0).Pairwise (· < ·) :=
    List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => f.pos_mono p a b _ _ hab (hs a (List.mem_range.1 ha)) (hs b (List.mem_range.1 hb)))
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h (Nat.lt_asymm h')) h₁ h₂ ((List.perm_ext_iff_of_nodup (h₁.imp Nat.ne_of_lt) (h₂.imp Nat.ne_of_lt)).2 fun k => ?_)
  unfold UnitShape.kids
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, f.shape_length]
  constructor
  · rintro ⟨hk, hu⟩
    obtain ⟨q, hq⟩ := f.pos_surj k hk
    rcases List.eq_nil_or_concat q with rfl | ⟨q, i, rfl⟩
    · rw [f.pos_nil] at hq; cases hq
      rw [(Form.shape_root f.size_pos).2 rfl] at hu; cases hu
    · rw [List.concat_eq_append] at hq
      rw [Form.shape_up hq] at hu
      obtain rfl := f.pos_inj _ _ _ hu h
      exact ⟨i, (hn i).2 (by rw [hq]; rfl), by rw [hq]; rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨f.pos_lt _ _ (hs i hi), (Form.shape_up (hs i hi)).trans h⟩

/-- A shape of a form has one root, and each parent comes before its parts (S1 §71.1): it is a shape that an O6 or an O14 can place. -/
theorem Form.shape_oneRoot (f : Form) : (f.shape κ).OneRoot := by
  refine ⟨fun h => ?_, fun k hk => ?_⟩
  · have := f.shape_length (κ := κ); rw [h] at this; exact absurd this.symm (Nat.ne_of_gt f.size_pos)
  · rw [List.mem_range, f.shape_length] at hk
    obtain ⟨p, hp⟩ := f.pos_surj k hk
    show OptP ((f.shape κ).up k) _ _
    cases hu : (f.shape κ).up k with
    | none => exact (Form.shape_root hk).1 hu
    | some j =>
      rcases List.eq_nil_or_concat p with rfl | ⟨q, i, rfl⟩
      · rw [f.pos_nil] at hp; cases hp; rw [(Form.shape_root hk).2 rfl] at hu; cases hu
      · rw [List.concat_eq_append] at hp
        rw [Form.shape_up hp] at hu
        exact Form.pos_lt_child f q i j k hu hp

/-- **In a state where the shape is placed at `b`, the children of the place of a part are the places of its parts, in order** (TS-014: "Prove a bijection of structural positions with part paths, preserved under child traversal"). -/
theorem grafted_kids {f : Form} {P : List Place} {b : Nat} (hg : Grafted P b (f.shape κ)) {p : List Nat} {j : Nat} (h : f.pos p = some j) :
    ∃ n, (∀ i, i < n ↔ (f.pos (p ++ [i])).isSome) ∧ kids P (b + j) = (List.range n).map fun i => b + (f.pos (p ++ [i])).getD 0 := by
  obtain ⟨n, hn, hk⟩ := Form.shape_kids (κ := κ) h
  refine ⟨n, hn, ?_⟩
  rw [hg.kids (by rw [f.shape_length]; exact f.pos_lt _ _ h)]
  unfold UnitShape.kids at hk
  rw [hk, List.map_map]; rfl

end

/-- **Consuming a part moves no position** (TS-007: "Consumption of a field does not renumber other paths"; S1 §63, effect): after a successful O4 the places are as many, and the children of each place are the same ones, in the same order. -/
theorem consumed_keeps {Θ : Contracts} {c a src a' dst : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') :
    st'.S.P.length = st.S.P.length ∧ (∀ x, kids st'.S.P x = kids st.S.P x) ∧ ∀ q r, partOf st'.S.P q r ↔ partOf st.S.P q r := by
  have hS : st'.S = transferEffC st.S c src dst := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hl : st'.S.P.length = st.S.P.length := by rw [hS]; exact transfer_len st.S.flat src dst
  have hp : parentOf st'.S.P = parentOf st.S.P := by rw [hS]; exact transfer_parentOf st.S.flat src dst
  exact ⟨hl, fun x => by unfold kids; rw [hl, hp], fun q r => by unfold partOf; rw [hl, hp]⟩

end Ern.TypeSystem
