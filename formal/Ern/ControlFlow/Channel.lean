import Ern.ControlFlow.Shapes

/-!
# The channel of a recoverable result (B5.1.1–2, B5.2.2)

`Request.Channel` is the declaration: the leaf of the discriminant, the code of each alternative and the parts of each payload, on the ordered shape of
the result. This module gives its meaning:

* `UnitShape.within`: the parts of an element of a static shape; `UnitShape.locate`: the place that an element of the shape designates in a value of this
  shape, wherever it is stored. `locate_grafted`, `corr_locate`: it is the element itself where the shape is placed, and the correspondent of this element
  for an O4 (S1 §63.2);
* `Channel.Formed`: two distinct codes, a discriminant which is a leaf, and payloads apart from it (B5.1.1);
* `Channel.Decodes`: the pure operation that the channel declares separates the two codes for a test, which only separates zero from the other scalars (B1.4.1, B1.4.6). A content that
  is none of the two codes carries no alternative, whatever this operation gives on it;
* `Channel.Carries`: the alternative that a content carries. It is a property of the content, and no operation reads it here.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The elements of a static shape -/

/-- The elements of the shape whose parent is `j`, in their order. -/
def UnitShape.kids (s : UnitShape) (j : Nat) : List Nat := (List.range s.length).filter fun i => decide (s.up i = some j)

/-- `i` is a part of the element `j` of the shape, within `n` steps: `j` itself, or an element whose parent is a part of `j`. -/
def UnitShape.withinF (s : UnitShape) (j : Nat) : Nat → Nat → Bool
  | 0, i => decide (i = j)
  | n + 1, i => decide (i = j) || (s.up i).any (s.withinF j n)

/-- `i` is a part of the element `j` of the shape (S1 §40). -/
def UnitShape.within (s : UnitShape) (j i : Nat) : Bool := s.withinF j i i

/-- The element `i` of the shape is a leaf. -/
def UnitShape.leaf (s : UnitShape) (i : Nat) : Bool := decide (i < s.length) && (s.kids i).isEmpty

/-- The place of the element `i` of the shape `s` in the value at `p`, within `n` steps. -/
def UnitShape.locateF (s : UnitShape) (P : List Place) (p : Nat) : Nat → Nat → Option Nat
  | 0, i => if i = 0 then some p else none
  | n + 1, i => if i = 0 then some p else
      match s.up i with
      | some j => if j < i then (s.locateF P p n j).bind fun q => (Access.kids P q)[posIn i (s.kids j)]? else none
      | none => none

/-- The place that the element `i` of the shape `s` designates in the value at `p` (S1 §40, §63.2): `p` for the root, and for another element the part at its position under the
place of its parent. -/
def UnitShape.locate (s : UnitShape) (P : List Place) (p i : Nat) : Option Nat := s.locateF P p i i

theorem UnitShape.locateF_fuel (s : UnitShape) (P : List Place) (p : Nat) : ∀ n m i, i ≤ n → i ≤ m → s.locateF P p n i = s.locateF P p m i
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, i, h, _ => by obtain rfl : i = 0 := by omega
                            simp [locateF]
  | n + 1, 0, i, _, h => by obtain rfl : i = 0 := by omega
                            simp [locateF]
  | n + 1, m + 1, i, h₁, h₂ => by
    simp only [locateF]
    split
    · rfl
    · split
      · split
        · rw [locateF_fuel s P p n m _ (by omega) (by omega)]
        · rfl
      · rfl

theorem UnitShape.locate_root (s : UnitShape) (P : List Place) (p : Nat) : s.locate P p 0 = some p := by simp [locate, locateF]

theorem UnitShape.locate_step {s : UnitShape} {P : List Place} {p i j : Nat} (h0 : i ≠ 0) (hj : s.up i = some j) (hlt : j < i) :
    s.locate P p i = (s.locate P p j).bind fun q => (Access.kids P q)[posIn i (s.kids j)]? := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  unfold locate
  simp only [locateF, h0, ↓reduceIte, hj, hlt]
  rw [locateF_fuel s P p n j _ (by omega) (Nat.le_refl j)]

section
variable {P : List Place} {b : Nat} {s : UnitShape}

private theorem posIn_shift (b : Nat) : ∀ (l : List Nat) (i : Nat), posIn (b + i) (l.map (b + ·)) = posIn i l
  | [], _ => rfl
  | a :: l, i => by
    simp only [List.map_cons, posIn, posIn_shift b l i]
    by_cases h : a = i
    · simp [h]
    · simp [h]

/-- **The correspondent of an element of a placed shape is the place that this element designates** (S1 §63.2): in an O4 from the shape placed at `b`, the content of an element goes
there. -/
theorem corr_locate (hs : s.OneRoot) (h : Grafted P b s) (hd : ∀ q r, parentOf P q = some r → r < q) (d : Nat) : ∀ {i}, i < s.length →
    corr P b d (b + i) = s.locate P d i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0; rw [Nat.add_zero, corr_src, UnitShape.locate_root]
    · obtain ⟨j, hj⟩ := hs.up_some hi h0
      have hlt := hs.up_lt hi hj
      have hp : parentOf P (b + i) = some (b + j) := by rw [h.parent i hi, hj]; rfl
      rw [corr_step (by omega) hp (hd _ _ hp), ih j hlt (Nat.lt_trans hlt hi), UnitShape.locate_step h0 hj hlt, h.kids (Nat.lt_trans hlt hi)]
      show Option.bind _ (fun p' => _[posIn (b + i) ((s.kids j).map (b + ·))]?) = _
      rw [posIn_shift]

theorem posIn_get : ∀ {l : List Nat} {i : Nat}, i ∈ l → l[posIn i l]? = some i
  | a :: l, i, h => by
    unfold posIn
    split
    · rename_i e; rw [e]; rfl
    · rename_i e; rw [List.getElem?_cons_succ]; exact posIn_get ((List.mem_cons.1 h).resolve_left fun h => e h.symm)

/-- Where the shape is placed, an element designates its own place (S1 §40). -/
theorem locate_grafted (hs : s.OneRoot) (h : Grafted P b s) : ∀ {i}, i < s.length → s.locate P b i = some (b + i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0; rw [UnitShape.locate_root]; rfl
    · obtain ⟨j, hj⟩ := hs.up_some hi h0
      have hlt := hs.up_lt hi hj
      rw [UnitShape.locate_step h0 hj hlt, ih j hlt (Nat.lt_trans hlt hi), Option.bind_some, h.kids (Nat.lt_trans hlt hi)]
      show ((s.kids j).map (b + ·))[_]? = _
      rw [List.getElem?_map, posIn_get (l := s.kids j) (List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hj⟩)]; rfl

end

/-! ## The channel (B5.1.1) -/

/-- The formation of a channel on the shape of the result (B5.1.1; B5.2.2): the two codes are distinct, whatever they are; the discriminant is a leaf; and the parts of each payload are elements
of the shape, apart from the discriminant and from each other. The payloads of the two alternatives can overlap. -/
def Channel.Formed (h : Channel) (s : UnitShape) : Prop :=
  h.success ≠ h.failure ∧ s.leaf h.disc = true ∧
    ∀ l ∈ [h.successParts, h.failureParts], (∀ i ∈ l, i < s.length ∧ s.within i h.disc = false) ∧ l.Pairwise fun i j => s.within i j = false ∧ s.within j i = false

instance (h : Channel) (s : UnitShape) : Decidable (h.Formed s) := by unfold Channel.Formed; infer_instance

/-- An alternative of a recoverable result (B5.1.1). -/
inductive Alternative where
  | success
  | failure
deriving DecidableEq, Repr

namespace Channel
variable (h : Channel)

/-- The code of an alternative. -/
def code : Alternative → Nat
  | .success => h.success
  | .failure => h.failure

/-- The parts of the payload of an alternative. -/
def parts : Alternative → List Nat
  | .success => h.successParts
  | .failure => h.failureParts

/-- The alternative that the content `v` of the discriminant carries: none if it is not one of the two codes. -/
def Carries (v : Nat) (x : Alternative) : Prop := v = h.code x

instance (v : Nat) (x : Alternative) : Decidable (h.Carries v x) := by unfold Carries; infer_instance

/-- A content carries at most one alternative (B5.1.1): the codes are distinct. -/
theorem Carries.unique {h : Channel} {s : UnitShape} (hf : h.Formed s) {v : Nat} {x y : Alternative} (hx : h.Carries v x) (hy : h.Carries v y) : x = y := by
  have hne := hf.1
  cases x <;> cases y <;> first | rfl | (have := hx.symm.trans hy; exact absurd this hne) | (have := hy.symm.trans hx; exact absurd this hne)

/-- The pure operation `f` decodes the channel (B1.4.1, B1.4.6): it gives zero on the code of the success and another scalar on that of the error, which a test separates. -/
def Decodes {Θ : Contracts} (f : Θ.PureOp) : Prop :=
  (Θ.pureFn f [.data [h.success]]).one? = some 0 ∧ ∃ n, (Θ.pureFn f [.data [h.failure]]).one? = some n ∧ n ≠ 0

theorem decodes_iff {Θ : Contracts} {f : Θ.PureOp} : h.Decodes f ↔
    (Θ.pureFn f [.data [h.success]]).one? = some 0 ∧ ((Θ.pureFn f [.data [h.failure]]).one?.any fun n => decide (n ≠ 0)) = true := by
  unfold Decodes
  refine and_congr_right fun _ => ?_
  cases (Θ.pureFn f [.data [h.failure]]).one? <;> simp

instance {Θ : Contracts} (f : Θ.PureOp) : Decidable (h.Decodes f) := decidable_of_iff _ (h.decodes_iff).symm

end Channel

end Ern.ControlFlow
