import Ern.ControlFlow.Ferried

/-!
# The renaming of the fresh places (B7.3; B7.6; B8.3; S1 §63.2)

A creation of another context, or an allocation, shifts the numbers of the fresh places. The names that a realization has given before the publication are reconciled by an injective renaming, which keeps the old places, the positions and the shapes.

* `Renames`: an injective renaming between two registries, which keeps the structure;
* `Renames.corr`, `Renames.sameShape`, `Renames.footprint`: the positional correspondence, the shapes and the leaves go with it;
* `frame_renames`: a new frame of the same local shape, placed after two registries of which the second one extends the first one.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-- **A renaming of the places** (B7.6; S1 §40): increasing, so injective, and it keeps the parent; the children of a renamed place are the renamed children. -/
structure Renames (P P' : List Place) (φ : Nat → Nat) : Prop where
  mono : ∀ {x y}, x < y → y < P.length → φ x < φ y
  bound : ∀ {x}, x < P.length → φ x < P'.length
  below : ∀ {x p}, parentOf P x = some p → p < x
  parent : ∀ {x}, x < P.length → parentOf P' (φ x) = (parentOf P x).map φ
  closed : ∀ {x y}, x < P.length → y < P'.length → parentOf P' y = some (φ x) → ∃ z < P.length, y = φ z

section
variable {P P' : List Place} {φ : Nat → Nat} {s d r x y : Nat}

theorem Renames.inj (h : Renames P P' φ) (hx : x < P.length) (hy : y < P.length) (e : φ x = φ y) : x = y := by
  rcases Nat.lt_trichotomy x y with hl | hl | hl
  · have := h.mono hl hy; omega
  · exact hl
  · have := h.mono hl hx; omega

theorem Renames.kids (h : Renames P P' φ) (hx : x < P.length) : kids P' (φ x) = (kids P x).map φ := by
  have hb : ∀ {z}, z ∈ Access.kids P x ↔ z < P.length ∧ parentOf P z = some x := by simp [Access.kids]
  have hb' : ∀ {z}, z ∈ Access.kids P' (φ x) ↔ z < P'.length ∧ parentOf P' z = some (φ x) := by simp [Access.kids]
  have ho : ∀ (Q : List Place) (n : Nat), (Access.kids Q n).Pairwise (· < ·) := fun Q n => List.pairwise_lt_range.sublist List.filter_sublist
  have ho' : ((Access.kids P x).map φ).Pairwise (· < ·) := List.pairwise_map.2 ((ho P x).imp_of_mem fun _ hb₂ hlt => h.mono hlt (hb.1 hb₂).1)
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (Nat.lt_trans h₁ h₂) (Nat.lt_irrefl _)) (ho P' _) ho' ?_
  refine (List.perm_ext_iff_of_nodup ((ho P' _).imp Nat.ne_of_lt) (ho'.imp Nat.ne_of_lt)).2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hb'.1 hz
    obtain ⟨w, hw, rfl⟩ := h.closed hx h₁ h₂
    rw [h.parent hw] at h₂
    cases hp : parentOf P w with
    | none => rw [hp] at h₂; cases h₂
    | some p =>
      rw [hp] at h₂
      have : p = x := h.inj (Nat.lt_trans (h.below hp) hw) hx (Option.some.inj h₂)
      exact List.mem_map_of_mem (hb.2 ⟨hw, by rw [hp, this]⟩)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h₁, h₂⟩ := hb.1 hw
    exact hb'.2 ⟨h.bound h₁, by rw [h.parent h₁, h₂]; rfl⟩

theorem Renames.leaf (h : Renames P P' φ) (hx : x < P.length) : isLeaf P' (φ x) ↔ isLeaf P x := by
  have key : ∀ {Q : List Place} {n : Nat}, isLeaf Q n ↔ Access.kids Q n = [] := by
    intro Q n; unfold isLeaf Access.kids; simp only [List.filter_eq_nil_iff, List.mem_range, decide_eq_true_eq, ne_eq]
  rw [key, key, h.kids hx, List.map_eq_nil_iff]

theorem Renames.partOf (h : Renames P P' φ) (hP : ∀ {x p}, parentOf P' x = some p → p < x) (hy : y < P.length) : ∀ (n : Nat) {x : Nat}, x < n → x < P.length → (partOf P' (φ x) (φ y) ↔ partOf P x y)
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, hn, hx => by
    have up : ∀ {Q : List Place} (_ : ∀ {x p}, parentOf Q x = some p → p < x) {a b : Nat}, a < Q.length → (Access.partOf Q a b ↔ a = b ∨ ∃ p, parentOf Q a = some p ∧ Access.partOf Q p b) := fun {Q} hQ {a b} ha => by
      unfold Access.partOf
      constructor
      · rintro ⟨-, rfl | hc⟩
        · exact .inl rfl
        · obtain ⟨o, h₁, h₂, h₃⟩ := mem_chain hc
          exact .inr ⟨o, h₁, Nat.lt_trans h₂ ha, h₃.imp Eq.symm id⟩
      · rintro (rfl | ⟨p, h₁, -, h₂⟩)
        · exact ⟨ha, .inl rfl⟩
        · refine ⟨ha, .inr ?_⟩
          rw [chain_cons h₁ (hQ h₁)]
          exact h₂.elim (fun e => e ▸ .head _) fun h => .tail _ h
    rw [up hP (h.bound hx), up h.below hx, h.parent hx]
    refine or_congr ⟨h.inj hx hy, fun e => by rw [e]⟩ ⟨fun ⟨p, h₁, h₂⟩ => ?_, fun ⟨p, h₁, h₂⟩ => ?_⟩
    · cases hp : parentOf P x with
      | none => rw [hp] at h₁; cases h₁
      | some q =>
        rw [hp] at h₁; cases h₁
        have hq := h.below hp
        exact ⟨q, rfl, (Renames.partOf h hP hy n (by omega) (by omega)).1 h₂⟩
    · have hq := h.below h₁
      exact ⟨φ p, by rw [h₁]; rfl, (Renames.partOf h hP hy n (by omega) (by omega)).2 h₂⟩

theorem posIn_renamed {l : List Nat} (hf : ∀ b ∈ l, φ b = φ r → b = r) : posIn (φ r) (l.map φ) = posIn r l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, posIn, show φ a = φ r ↔ a = r from ⟨hf a (.head _), fun e => by rw [e]⟩]
    rw [ih fun b hb => hf b (.tail _ hb)]

/-- **The positional correspondence goes with the renaming** (S1 §63.2). -/
theorem Renames.corr (h : Renames P P' φ) (hs : s < P.length) (hd : d < P.length) : ∀ (n : Nat) {r : Nat}, r < n → r < P.length →
    corr P' (φ s) (φ d) (φ r) = (corr P s d r).map φ ∧ ∀ q, Access.corr P s d r = some q → q < P.length
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, r, hn, hr => by
    by_cases e : r = s
    · subst e
      have : ∀ (Q : List Place) (a b : Nat), Access.corr Q a b a = some b := fun Q a b => by unfold Access.corr; cases a <;> simp [corrF]
      rw [this, this]; exact ⟨rfl, fun q hq => by cases hq; exact hd⟩
    · have e' : φ r ≠ φ s := fun he => e (h.inj hr hs he)
      cases hp : parentOf P r with
      | none =>
        have none_ : ∀ {Q : List Place} {a b x : Nat}, x ≠ a → parentOf Q x = none → Access.corr Q a b x = none := fun {Q a b x} hx hn => by
          unfold Access.corr; cases x <;> simp [corrF, hx, hn]
        rw [none_ e' (by rw [h.parent hr, hp]; rfl), none_ e hp]
        exact ⟨rfl, nofun⟩
      | some p =>
        have hpr := h.below hp
        have hpl : p < P.length := Nat.lt_trans hpr hr
        obtain ⟨ih₁, ih₂⟩ := Renames.corr h hs hd n (r := p) (by omega) hpl
        rw [corr_step e' (by rw [h.parent hr, hp]; rfl) (h.mono hpr hr), corr_step e hp hpr, ih₁]
        cases hc : Access.corr P s d p with
        | none => exact ⟨rfl, nofun⟩
        | some p' =>
          have hp' := ih₂ p' hc
          have mem : ∀ {z x}, z ∈ Access.kids P x → z < P.length := fun hz => by simp [Access.kids] at hz; exact hz.1
          simp only [Option.map_some, Option.bind_some, h.kids hp', h.kids hpl, List.getElem?_map]
          rw [posIn_renamed fun b hb e => h.inj (mem hb) hr e]
          exact ⟨rfl, fun q hq => mem (List.mem_of_getElem? hq)⟩

/-- **The shape goes with the renaming** (S1 §63.2). -/
theorem Renames.sameShape (h : Renames P P' φ) (hP : ∀ {x p}, parentOf P' x = some p → p < x) (hs : s < P.length) (hd : d < P.length) (hsh : SameShape P s d) : SameShape P' (φ s) (φ d) := by
  -- a part of a renamed place is a renamed place
  have back : ∀ (n : Nat) {t x : Nat}, x < n → t < P.length → Access.partOf P' x (φ t) → ∃ z < P.length, x = φ z := by
    intro n
    induction n with
    | zero => exact fun h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      rintro t x hn ht ⟨hx, rfl | hc⟩
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨o, h₁, h₂, h₃⟩ := mem_chain hc
        obtain ⟨z, hz, rfl⟩ := ih (x := o) (by omega) ht ⟨Nat.lt_trans h₂ hx, h₃.imp Eq.symm id⟩
        exact h.closed hz hx h₁
  refine ⟨fun r' hr' hp => ?_, fun z' hz' hp => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := back _ (Nat.lt_succ_self _) hs hp
    have hk := hsh.1 r (List.mem_range.2 hr) ((h.partOf hP hs _ (Nat.lt_succ_self _) hr).1 hp)
    obtain ⟨h₁, h₂⟩ := h.corr hs hd _ (Nat.lt_succ_self _) hr
    rw [h₁]
    cases hc : Access.corr P s d r with
    | none => rw [hc] at hk; exact hk
    | some q =>
      rw [hc] at hk
      show (Access.kids P' (φ q)).length = (Access.kids P' (φ r)).length
      rw [h.kids (h₂ q hc), h.kids hr, List.length_map, List.length_map]; exact hk
  · obtain ⟨z, hz, rfl⟩ := back _ (Nat.lt_succ_self _) hd hp
    obtain ⟨r, hr, hrs, hc⟩ := hsh.2 z (List.mem_range.2 hz) ((h.partOf hP hd _ (Nat.lt_succ_self _) hz).1 hp)
    have hr := List.mem_range.1 hr
    exact ⟨φ r, List.mem_range.2 (h.bound hr), (h.partOf hP hs _ (Nat.lt_succ_self _) hr).2 hrs, by rw [(h.corr hs hd _ (Nat.lt_succ_self _) hr).1, hc]; rfl⟩

end

/-! ## A new frame, shifted by the creations of the others -/

/-- The renaming that a shift of the fresh numbers gives (B7.6): the old places keep their number, and the place `i` of the new frame, numbered from `N`, is numbered from `N'`. -/
def shifted (N N' x : Nat) : Nat := if x < N then x else x - N + N'

theorem shifted_old {N N' x : Nat} (h : x < N) : shifted N N' x = x := ite_eq_left h

theorem shifted_new {N N' i : Nat} : shifted N N' (N + i) = N' + i := by unfold shifted; rw [ite_eq_right (by omega)]; omega

/-- **The same local shape, placed in two states of which the second one extends the first one** (S1 §72; S2 C4, C5; B7.6): the two new frames correspond by the shift, which keeps the old places. -/
theorem frame_renames {T T' : SC} {a : Nat} {s : UnitShape} (he : Extends T.P T'.P) (hw : WF3 (spawnCreate T a (s.at T.P.length)).flat) (hw' : WF3 (spawnCreate T' a (s.at T'.P.length)).flat) :
    Renames (spawnCreate T a (s.at T.P.length)).P (spawnCreate T' a (s.at T'.P.length)).P (shifted T.P.length T'.P.length) := by
  obtain ⟨hl, hp, hf⟩ := he
  have hlen : ∀ (U : SC), (spawnCreate U a (s.at U.P.length)).P.length = U.P.length + s.length := fun U => by
    show (shapeP U.P _ (s.at U.P.length).toShape).length = _
    simp [shapeP, LocalShape.toShape, UnitShape.at]
  have old : ∀ (U : SC) {x : Nat}, x < U.P.length → parentOf (spawnCreate U a (s.at U.P.length)).P x = parentOf U.P x := fun U {x} hx => by
    show parentOf (shapeP U.P _ _) x = _
    simp only [parentOf, shapeP, List.getElem?_append_left hx]
  have new : ∀ (U : SC) (i : Nat), parentOf (spawnCreate U a (s.at U.P.length)).P (U.P.length + i) = ((s[i]?).bind (·.1)).map (U.P.length + ·) := fun U i => by
    show parentOf (shapeP U.P _ _) _ = _
    unfold parentOf shapeP
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map]
    by_cases hi : i < s.length
    · simp [LocalShape.toShape, UnitShape.at, hi]
    · simp [LocalShape.toShape, UnitShape.at, hi]
  have oldlt : ∀ {x p : Nat}, x < T.P.length → parentOf T.P x = some p → p < T.P.length := fun hx h => by
    have := (hw.parent_lt ((old T hx).trans h)).1
    omega
  have split : ∀ {U : SC} {y : Nat}, U.P.length ≤ y → ∃ i, y = U.P.length + i := fun h => ⟨_, (Nat.add_sub_cancel' h).symm⟩
  refine ⟨fun {x y} hxy hy => ?_, fun {x} hx => ?_, fun h => (hw.parent_lt h).1, fun {x} hx => ?_, fun {x y} hx hy h => ?_⟩
  · unfold shifted; split <;> split <;> omega
  · rw [hlen] at hx ⊢; unfold shifted; split <;> omega
  · by_cases hxl : x < T.P.length
    · rw [shifted_old hxl, old T' (Nat.lt_of_lt_of_le hxl hl), hp x hxl, old T hxl]
      cases hq : parentOf T.P x with
      | none => rfl
      | some p => rw [Option.map_some, shifted_old (oldlt hxl hq)]
    · obtain ⟨i, rfl⟩ := split (Nat.le_of_not_lt hxl)
      rw [shifted_new, new, new, Option.map_map]
      congr 1; funext j; exact shifted_new.symm
  · by_cases hyl : y < T'.P.length
    · rw [old T' hyl] at h
      by_cases hyo : y < T.P.length
      · exact ⟨y, by rw [hlen]; omega, (shifted_old hyo).symm⟩
      · have h₁ := hf y _ (Nat.le_of_not_lt hyo) h
        have h₂ := (hw'.parent_lt ((old T' hyl).trans h)).1
        unfold shifted at h₁ h₂; split at h₁ <;> simp_all <;> omega
    · obtain ⟨i, rfl⟩ := split (Nat.le_of_not_lt hyl)
      rw [hlen] at hy
      exact ⟨T.P.length + i, by rw [hlen]; omega, shifted_new.symm⟩

/-- **The names given before the publication are reconciled** (B7.6; B8.3): the part `l` of an old place `p` goes to the element `i` of the local shape in one state exactly when it does in the other one, whatever the creations in between. -/
theorem frame_position {T T' : SC} {a : Nat} {s : UnitShape} (he : Extends T.P T'.P) (hw : WF3 (spawnCreate T a (s.at T.P.length)).flat) (hw' : WF3 (spawnCreate T' a (s.at T'.P.length)).flat) {p q l i : Nat} (hp : p < T.P.length) (hl : l < T.P.length) (hq : q < s.length) (hi : i < s.length) :
    corr (spawnCreate T' a (s.at T'.P.length)).P p (T'.P.length + q) l = some (T'.P.length + i) ↔ corr (spawnCreate T a (s.at T.P.length)).P p (T.P.length + q) l = some (T.P.length + i) := by
  have hR := frame_renames (a := a) (s := s) he hw hw'
  have hlen : (spawnCreate T a (s.at T.P.length)).P.length = T.P.length + s.length := by
    show (shapeP T.P _ (s.at T.P.length).toShape).length = _
    simp [shapeP, LocalShape.toShape, UnitShape.at]
  obtain ⟨h₁, h₂⟩ := hR.corr (s := p) (d := T.P.length + q) (by rw [hlen]; omega) (by rw [hlen]; omega) _ (Nat.lt_succ_self l) (by rw [hlen]; omega)
  rw [shifted_old hp, shifted_old hl, shifted_new] at h₁
  rw [h₁]
  constructor
  · intro h
    cases hc : corr (spawnCreate T a (s.at T.P.length)).P p (T.P.length + q) l with
    | none => rw [hc] at h; cases h
    | some x =>
      rw [hc] at h
      exact congrArg some (hR.inj (h₂ x hc) (by rw [hlen]; omega) ((Option.some.inj h).trans shifted_new.symm))
  · intro h; rw [h]; exact congrArg some shifted_new

end Ern.ControlFlow
