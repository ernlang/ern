import Ern.TypeSystem.Layout

/-!
# The separation before a split (TS-042, TS-043)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-011, TS-042 and TS-043; S1 §61, §23 and §80.

* `verdict`: the defined checks on the evaluated indices, in the order of TS-042: the bounds of each one, then the separation of the leaves that the elements cover. An element can cover several leaves, one for each column of a realization by columns; and two distinct indices can cover one leaf;
* `checked_split`: **if the checks pass, the O2 is legal** where the source is exercised and modifies each of these leaves. The conclusion is on the leaves, and the indices are not in it;
* `overlap_rejects`: a direct O2 on regions that share a leaf is illegal, unless the contract of the kernel declares them disjoint; `false_declaration`: then this contract is not sound;
* `elements_apart`: two distinct elements of a placed form share no leaf: the separation by structural composition.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The result of the defined checks (TS-042: "A negative defined check may deliver the specified alternative without derivation"). -/
inductive Separated where
  | separate (rs : List (List Nat))
  | overlap
  | outOfBounds
deriving DecidableEq, Repr

/-- No leaf is in both regions. -/
def Apart (r r' : List Nat) : Prop := ∀ l ∈ r, l ∉ r'

instance (r r' : List Nat) : Decidable (Apart r r') := by unfold Apart; infer_instance

/-- **The checks on the indices `is`**, each evaluated once (TS-042, TS-043). `cover i` holds the leaves of the element `i` of the view, and nothing if `i` is outside its bounds: the bounds of every index come first, then the separation of the leaves. -/
def verdict (cover : Nat → Option (List Nat)) (is : List Nat) : Separated := match is.mapM cover with
  | none => .outOfBounds
  | some rs => if rs.Pairwise Apart then .separate rs else .overlap

variable {cover : Nat → Option (List Nat)} {is : List Nat} {rs : List (List Nat)}

theorem verdict_separate (h : verdict cover is = .separate rs) : is.mapM cover = some rs ∧ rs.Pairwise Apart := by
  unfold verdict at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨by assumption, by assumption⟩
    · cases h

/-- The effective `Modify` of the source on a leaf excludes every exclusive right that it has already given on it (S1 §43, §61.3). -/
theorem undistributed {s : S3} {src p : Nat} (h : effective s src p = some .modify) (j : Nat) : ¬ DistribExcl s src j p := fun hd => by
  unfold DistribExcl OptP at hd
  split at hd
  · rename_i y hy
    obtain ⟨x, -, -, -, he⟩ := effective_some h
    have hm : Mode.modify ∈ descModes s src p := mem_descModes.2 ⟨j, y, hy, hd.1, hd.2.2.1, hd.2.1, hd.2.2.2⟩
    unfold effOf at he
    rw [ite_eq_right (List.ne_nil_of_mem hm), ite_eq_left hm] at he
    cases he
  · exact hd.elim

/-- **If the checks pass, the O2 is legal** (TS-042: "Only then perform O2"; S1 §61), where the source is active, the current frame exercises its `Modify`, and the source modifies each leaf of the regions. The separation comes from the leaves of the elements, and not from the inequality of the indices. -/
theorem checked_split {k : K} {s : S3} {src : Nat} (h : verdict cover is = .separate rs) (ha : s.Active src) (he : s.ExercisableAt src .modify) (hm : ∀ r ∈ rs, ∀ p ∈ r, effective s src p = some .modify) : SplitPre k s src rs where
  active := ha
  exercisable := he
  modifyOn := hm
  within r hr p hp := by
    have := hm r hr p hp
    obtain ⟨x, hx, -, hf, -⟩ := effective_some this
    exact ⟨by unfold S3.afp; rw [hx]; exact hf, by rw [this]; nofun⟩
  disjoint := (verdict_separate h).2.imp .inl
  notDistributed r hr p hp j _ := undistributed (hm r hr p hp) j

/-- **Two regions of a direct request that share a leaf** make it illegal (S1 §61.3), unless the contract of the kernel declares them disjoint. -/
theorem overlap_rejects {k : K} {s : S3} {src l i j : Nat} {r r' : List Nat} (hi : rs[i]? = some r) (hj : rs[j]? = some r') (hij : i < j) (hl : l ∈ r) (hl' : l ∈ r') (hk : ¬ k.DeclaredDisjoint r r') : ¬ SplitPre k s src rs := fun h => by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.pairwise_iff_getElem.1 h.disjoint i j hi' hj' hij).elim (fun h => h l hl hl') hk

/-- **A false declaration of separation fails the soundness obligation** (TS-042; S1 §23, §80), even if a local check trusts it. -/
theorem false_declaration {k : K} {l : Nat} {r r' : List Nat} (hk : k.DeclaredDisjoint r r') (hl : l ∈ r) (hl' : l ∈ r') : ¬ DDSound k := fun h => h r r' hk l hl hl'

/-- **Two distinct elements of a placed form share no leaf** (TS-042: "pairwise disjointness by structural composition"), whatever their types are. -/
theorem elements_apart {κ : Option LeafTy → Nat} {f : Form} {S : SC} {b i j k l : Nat} {p : List Nat} (hw : WF3 S.flat) (hg : Grafted S.P b (f.shape κ)) (hij : i ≠ j) (hi : f.pos (p ++ [i]) = some k) (hj : f.pos (p ++ [j]) = some l) : Apart (region S (b + k)) (region S (b + l)) := by
  have hd : ∀ q r, parentOf S.P q = some r → r < q := parents_before hw
  -- the two elements have one parent, which comes before them
  have hup : ∀ {n e}, f.pos (p ++ [n]) = some e → parentOf S.P (b + e) = (f.pos p).map (b + ·) := fun {n e} h => by
    have := hg.parent e (by rw [f.shape_length]; exact f.pos_lt _ _ h)
    rwa [Form.shape_up h] at this
  have hne : b + k ≠ b + l := fun e => hij (by
    obtain rfl : k = l := by omega
    simpa using f.pos_inj _ _ _ hi hj)
  -- neither is above the other
  have hno : ∀ {x y n e n' e'}, f.pos (p ++ [n]) = some e → f.pos (p ++ [n']) = some e' → x = b + e → y = b + e' → y ∉ chain (parentOf S.P) x := fun h h' hx hy hm => by
    subst hx; subst hy
    obtain ⟨o, ho, hlt, hm⟩ := mem_chain hm
    have h₂ : parentOf S.P (b + _) = some o := (hup h').trans ((hup h).symm.trans ho)
    have := hd _ _ h₂
    rcases hm with e | hm
    · omega
    · have := chain_lt hm; omega
  intro x hx hx'
  rcases SyncInitAux.footprint_comparable (t := S.flat) hw hx hx' with h | h
  · exact h.2.elim hne fun hm => hno hi hj rfl rfl hm
  · exact h.2.elim (fun e => hne e.symm) fun hm => hno hj hi rfl rfl hm

end Ern.TypeSystem
