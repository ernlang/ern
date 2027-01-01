import Ern.ControlFlow.Equivariant
import Ern.ControlFlow.Pointer
import Ern.MemoryModel.Access.Rename.Places

/-!
# The places of two states under a renaming (B1.5; S1 §40, §49, §63.2, §71, §72)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5. Two executions create the same storage, one of them with less storage of others between: the places of the second one are, renamed, some of the places of the first one, with all their parents and all their parts.

* `Trees`: this relation, on the parents only: the owners, the initialization and the contents are apart;
* `Trees.partOf`, `Trees.leaf`, `Trees.region`, `Trees.kids`, `Trees.corr`, `Trees.shape`: the parts, the leaves, the regions, the children, the correspondences and the ordered shapes go with it;
* `Trees.grow`, `Trees.skip`: the same shape is placed in the two states; a shape is placed in the first one only.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- Each parent is an earlier place (S1 §49). -/
def Descends (P : List Place) : Prop := ∀ q r, parentOf P q = some r → r < q

/-- **The places of `P'` are the images by `f` of the places `R` of `P`** (B1.5; S1 §40, §49): each one of them has its image, and only one; the parents and the parts of a place of `R` are in `R`, with the parents of the images; and a place keeps the distance to its parts. -/
structure Trees (f : Nat → Nat) (R : Nat → Prop) (P P' : List Place) : Prop where
  dom : ∀ p, R p → p < P.length
  into : ∀ p, R p → f p < P'.length
  onto : ∀ q, q < P'.length → ∃ p, R p ∧ f p = q
  inj : ∀ p q, R p → R q → f p = f q → p = q
  parent : ∀ p, R p → parentOf P' (f p) = (parentOf P p).map f
  up : ∀ p q, R p → parentOf P p = some q → R q
  down : ∀ p q, R p → parentOf P q = some p → R q
  rigid : ∀ p q, R p → parentOf P q = some p → f q = f p + (q - p)

theorem parentOf_lt {P : List Place} {q r : Nat} (h : parentOf P q = some r) : q < P.length := Classical.byContradiction fun hn => by
  unfold parentOf at h; rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at h; cases h

theorem posIn_image {f : Nat → Nat} {r : Nat} : ∀ {l : List Nat}, (∀ a ∈ l, f a = f r → a = r) → posIn (f r) (l.map f) = posIn r l
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, posIn, posIn_image (l := l) fun b hb => h b (.tail _ hb)]
    by_cases e : a = r
    · simp [e]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (h a (.head _) e')]

namespace Trees
variable {f : Nat → Nat} {R : Nat → Prop} {P P' : List Place}

/-- The parents of the images are the images of the parents. -/
theorem parent_iff (h : Trees f R P P') {p q : Nat} (hp : R p) (hq : R q) : parentOf P' (f q) = some (f p) ↔ parentOf P q = some p := by
  rw [h.parent q hq]
  constructor
  · intro e
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 e
    rw [hr, h.inj r p (h.up q r hq hr) hp e]
  · intro e; rw [e]; rfl

theorem descends (h : Trees f R P P') (hd : Descends P) : Descends P' := fun q r e => by
  obtain ⟨p, hp, rfl⟩ := h.onto q (parentOf_lt e)
  rw [h.parent p hp] at e
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 e
  have := h.rigid o p (h.up p o hp ho) ho
  have := hd p o ho; omega

/-- The parts of a place of `R` are in `R`, at their distance. -/
theorem parts (h : Trees f R P P') {p : Nat} (hp : R p) : ∀ n q, q < n → Access.partOf P q p → R q ∧ p ≤ q ∧ f q = f p + (q - p)
  | 0, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, q, hq, ⟨hl, hq'⟩ => by
    rcases hq' with rfl | hc
    · exact ⟨hp, Nat.le_refl _, by omega⟩
    · obtain ⟨o, ho, hlt, hc⟩ := mem_chain hc
      obtain ⟨h₁, h₂, h₃⟩ := h.parts hp n o (by omega) ⟨Nat.lt_trans hlt hl, hc.imp Eq.symm id⟩
      have := h.rigid o q h₁ ho
      exact ⟨h.down o q h₁ ho, by omega, by omega⟩

/-- The places of which a place of `R` is a part are in `R`. -/
theorem above (h : Trees f R P P') {p : Nat} : ∀ n q, q < n → R q → Access.partOf P q p → R p
  | 0, _, hq, _, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, q, hq, hR, ⟨hl, hq'⟩ => by
    rcases hq' with rfl | hc
    · exact hR
    · obtain ⟨o, ho, hlt, hc⟩ := mem_chain hc
      exact h.above n o (by omega) (h.up q o hR ho) ⟨Nat.lt_trans hlt hl, hc.imp Eq.symm id⟩

theorem partOf (h : Trees f R P P') (hd : Descends P) {p : Nat} (hp : R p) : ∀ n q, q < n → R q → (Access.partOf P' (f q) (f p) ↔ Access.partOf P q p)
  | 0, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, q, hq, hR => by
    have hd' := h.descends hd
    constructor
    · rintro ⟨hl, e | hc⟩
      · exact ⟨h.dom q hR, .inl (h.inj q p hR hp e)⟩
      · obtain ⟨o', ho', hlt, hc⟩ := mem_chain hc
        rw [h.parent q hR] at ho'
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ho'
        have hlt := hd q o ho
        have := (h.partOf hd hp n o (by omega) (h.up q o hR ho)).1 ⟨Nat.lt_trans (hd' _ _ ((h.parent q hR).trans (by rw [ho]; rfl))) hl, hc.imp Eq.symm id⟩
        refine ⟨h.dom q hR, .inr ?_⟩
        rw [chain_cons ho hlt]; exact List.mem_cons.2 (this.2.imp Eq.symm id)
    · rintro ⟨hl, e | hc⟩
      · exact ⟨h.into q hR, .inl (by rw [e])⟩
      · obtain ⟨o, ho, hlt, hc⟩ := mem_chain hc
        have := (h.partOf hd hp n o (by omega) (h.up q o hR ho)).2 ⟨Nat.lt_trans hlt hl, hc.imp Eq.symm id⟩
        have ho' : parentOf P' (f q) = some (f o) := by rw [h.parent q hR, ho]; rfl
        refine ⟨h.into q hR, .inr ?_⟩
        rw [chain_cons ho' (hd' _ _ ho')]; exact List.mem_cons.2 (this.2.imp Eq.symm id)

theorem kids (h : Trees f R P P') (hd : Descends P) {p : Nat} (hp : R p) : Access.kids P' (f p) = (Access.kids P p).map f := by
  apply Rename.eq_of_sorted_mem (Rename.kids_sorted P' _)
  · rw [List.pairwise_map]
    refine (Rename.kids_sorted P p).imp_of_mem fun {a b} ha hb hab => ?_
    have ha := (mem_kids.1 ha).2; have hb := (mem_kids.1 hb).2
    have h₁ := h.rigid p a hp ha; have h₂ := h.rigid p b hp hb
    have := hd a p ha; omega
  · intro a
    rw [mem_kids, List.mem_map]
    constructor
    · rintro ⟨hl, e⟩
      obtain ⟨q, hq, rfl⟩ := h.onto a hl
      exact ⟨q, mem_kids.2 ⟨h.dom q hq, (h.parent_iff hp hq).1 e⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq := (mem_kids.1 hq).2
      have hR := h.down p q hp hq
      exact ⟨h.into q hR, (h.parent_iff hp hR).2 hq⟩

theorem leaf (h : Trees f R P P') (hd : Descends P) {p : Nat} (hp : R p) : isLeaf P' (f p) ↔ isLeaf P p := by
  rw [← kids_nil_iff, ← kids_nil_iff, h.kids hd hp, List.map_eq_nil_iff]

/-- The region of the image is the image of the region, in the same order (S1 §40). -/
theorem region (h : Trees f R P P') (hd : Descends P) {p : Nat} (hp : R p) : footprint P' (f p) = (footprint P p).map f := by
  have sorted : ∀ (Q : List Place) (x : Nat), (footprint Q x).Pairwise (· < ·) := fun Q x => List.pairwise_lt_range.filter _
  apply Rename.eq_of_sorted_mem (sorted P' _)
  · rw [List.pairwise_map]
    refine (sorted P p).imp_of_mem fun {a b} ha hb hab => ?_
    have h₁ := h.parts hp _ a (Nat.lt_succ_self a) (mem_footprint.1 ha).2.2
    have h₂ := h.parts hp _ b (Nat.lt_succ_self b) (mem_footprint.1 hb).2.2
    omega
  · intro a
    rw [mem_footprint, List.mem_map]
    constructor
    · rintro ⟨hl, hlf, hpt⟩
      obtain ⟨q, hq, rfl⟩ := h.onto a hl
      exact ⟨q, mem_footprint.2 ⟨h.dom q hq, (h.leaf hd hq).1 hlf, (h.partOf hd hp _ q (Nat.lt_succ_self q) hq).1 hpt⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hl, hlf, hpt⟩ := mem_footprint.1 hq
      have hR := (h.parts hp _ q (Nat.lt_succ_self q) hpt).1
      exact ⟨h.into q hR, (h.leaf hd hR).2 hlf, (h.partOf hd hp _ q (Nat.lt_succ_self q) hR).2 hpt⟩

theorem region_mem (h : Trees f R P P') {p l : Nat} (hp : R p) (hl : l ∈ footprint P p) : R l := (h.parts hp _ l (Nat.lt_succ_self l) (mem_footprint.1 hl).2.2).1

/-- The correspondence of two images (S1 §63.2). -/
theorem corr (h : Trees f R P P') (hd : Descends P) {src dst : Nat} (hs : R src) (ht : R dst) : ∀ n r, r < n → R r → Access.corr P' (f src) (f dst) (f r) = (Access.corr P src dst r).map f ∧ ∀ x, Access.corr P src dst r = some x → R x
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, r, hn, hr => by
    have hd' := h.descends hd
    by_cases e : r = src
    · subst e; rw [corr_src, corr_src]; exact ⟨rfl, fun x hx => by cases hx; exact ht⟩
    · have e' : f r ≠ f src := fun e' => e (h.inj r src hr hs e')
      cases hp : parentOf P r with
      | none =>
        rw [corr_out e (by rw [hp]; nofun), corr_out e' (by rw [h.parent r hr, hp]; nofun)]
        exact ⟨rfl, nofun⟩
      | some p =>
        have hp' : parentOf P' (f r) = some (f p) := by rw [h.parent r hr, hp]; rfl
        have hRp := h.up r p hr hp
        obtain ⟨h₁, h₂⟩ := h.corr hd hs ht n p (by have := hd r p hp; omega) hRp
        rw [corr_step e hp (hd r p hp), corr_step e' hp' (hd' _ _ hp'), h₁]
        cases hc : Access.corr P src dst p with
        | none => exact ⟨rfl, nofun⟩
        | some x =>
          have hx := h₂ x hc
          simp only [Option.map_some, Option.bind_some]
          have hpos : posIn (f r) (Access.kids P' (f p)) = posIn r (Access.kids P p) := by
            rw [h.kids hd hRp]
            exact posIn_image fun a ha e => h.inj a r (h.down p a hRp (mem_kids.1 ha).2) hr e
          rw [hpos, h.kids hd hx, List.getElem?_map]
          exact ⟨rfl, fun y hy => h.down x y hx (mem_kids.1 (List.mem_of_getElem? hy)).2⟩

/-- **The images have the same ordered shape** (S1 §63.2). -/
theorem sameShape (h : Trees f R P P') (hd : Descends P) {src dst : Nat} (hs : R src) (ht : R dst) : SameShape P' (f src) (f dst) ↔ SameShape P src dst := by
  have hc := fun r hr => h.corr hd hs ht _ r (Nat.lt_succ_self r) hr
  have key : ∀ r, R r → (OptP (Access.corr P' (f src) (f dst) (f r)) (fun r' => (Access.kids P' r').length = (Access.kids P' (f r)).length) False ↔
      OptP (Access.corr P src dst r) (fun r' => (Access.kids P r').length = (Access.kids P r).length) False) := fun r hr => by
    obtain ⟨h₁, h₂⟩ := hc r hr
    rw [h₁, h.kids hd hr]
    cases he : Access.corr P src dst r with
    | none => rfl
    | some x => simp only [Option.map_some, OptP]; rw [h.kids hd (h₂ x he), List.length_map, List.length_map]
  unfold SameShape
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun r hr hp => ?_, fun z hz hp => ?_⟩
    · have hR := (h.parts hs _ r (Nat.lt_succ_self r) hp).1
      exact (key r hR).1 (h₁ (f r) (List.mem_range.2 (h.into r hR)) ((h.partOf hd hs _ r (Nat.lt_succ_self r) hR).2 hp))
    · have hR := (h.parts ht _ z (Nat.lt_succ_self z) hp).1
      obtain ⟨r', hr', hp', hc'⟩ := h₂ (f z) (List.mem_range.2 (h.into z hR)) ((h.partOf hd ht _ z (Nat.lt_succ_self z) hR).2 hp)
      obtain ⟨r, hr, rfl⟩ := h.onto r' (List.mem_range.1 hr')
      rw [(hc r hr).1] at hc'
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hc'
      exact ⟨r, List.mem_range.2 (h.dom r hr), (h.partOf hd hs _ r (Nat.lt_succ_self r) hr).1 hp', by rw [hx, h.inj x z ((hc r hr).2 x hx) hR e]⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun r' hr' hp => ?_, fun z' hz' hp => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := h.onto r' (List.mem_range.1 hr')
      exact (key r hr).2 (h₁ r (List.mem_range.2 (h.dom r hr)) ((h.partOf hd hs _ r (Nat.lt_succ_self r) hr).1 hp))
    · obtain ⟨z, hz, rfl⟩ := h.onto z' (List.mem_range.1 hz')
      obtain ⟨r, hr, hp', hc'⟩ := h₂ z (List.mem_range.2 (h.dom z hz)) ((h.partOf hd ht _ z (Nat.lt_succ_self z) hz).1 hp)
      have hR := (h.parts hs _ r (Nat.lt_succ_self r) hp').1
      exact ⟨f r, List.mem_range.2 (h.into r hR), (h.partOf hd hs _ r (Nat.lt_succ_self r) hR).2 hp', by rw [(hc r hR).1, hc']; rfl⟩

/-- A shape placed in the first state only (S1 §71, §72). -/
theorem skip (h : Trees f R P P') {Q : List Place} (he : Extends P Q) : Trees f R Q P' where
  dom p hp := Nat.lt_of_lt_of_le (h.dom p hp) he.len
  into := h.into
  onto := h.onto
  inj := h.inj
  parent p hp := by rw [he.parent p (h.dom p hp)]; exact h.parent p hp
  up p q hp e := h.up p q hp (by rw [← he.parent p (h.dom p hp)]; exact e)
  down p q hp e := h.down p q hp (by
    rw [← he.parent q ?_]
    · exact e
    · exact Nat.lt_of_not_le fun hge => absurd (h.dom p hp) (Nat.not_lt.2 (he.fresh q p hge e)))
  rigid p q hp e := h.rigid p q hp (by
    rw [← he.parent q ?_]
    · exact e
    · exact Nat.lt_of_not_le fun hge => absurd (h.dom p hp) (Nat.not_lt.2 (he.fresh q p hge e)))

/-- **The same shape placed in the two states** (S1 §71, §72; S2 C4), one block for one block. -/
theorem grow (h : Trees f R P P') (hd : Descends P) {Q Q' : List Place} {n : Nat} (he : Extends P Q) (he' : Extends P' Q') (hn : Q.length = P.length + n) (hn' : Q'.length = P'.length + n) (hf : ∀ j < n, f (P.length + j) = P'.length + j)
    (hs : ∀ j < n, ∃ o : Option Nat, parentOf Q (P.length + j) = o.map (P.length + ·) ∧ parentOf Q' (P'.length + j) = o.map (P'.length + ·) ∧ ∀ i ∈ o, i < j) : Trees f (fun p => R p ∨ P.length ≤ p ∧ p < Q.length) Q Q' where
  dom p hp := hp.elim (fun hp => Nat.lt_of_lt_of_le (h.dom p hp) he.len) And.right
  into p hp := by
    rcases hp with hp | ⟨h₁, h₂⟩
    · exact Nat.lt_of_lt_of_le (h.into p hp) he'.len
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁; rw [hf j (by omega)]; omega
  onto q hq := by
    by_cases hlt : q < P'.length
    · obtain ⟨p, hp, e⟩ := h.onto q hlt; exact ⟨p, .inl hp, e⟩
    · exact ⟨P.length + (q - P'.length), .inr ⟨Nat.le_add_right .., by omega⟩, by rw [hf _ (by omega)]; omega⟩
  inj p q hp hq e := by
    rcases hp with hp | ⟨h₁, h₂⟩ <;> rcases hq with hq | ⟨h₃, h₄⟩
    · exact h.inj p q hp hq e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₃
      rw [hf j (by omega)] at e; have := h.into p hp; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      rw [hf j (by omega)] at e; have := h.into q hq; omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₃
      rw [hf i (by omega), hf j (by omega)] at e; omega
  parent p hp := by
    rcases hp with hp | ⟨h₁, h₂⟩
    · rw [he.parent p (h.dom p hp), he'.parent _ (h.into p hp)]; exact h.parent p hp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨o, h₃, h₄, h₅⟩ := hs j (by omega)
      rw [hf j (by omega), h₃, h₄]
      cases o with
      | none => rfl
      | some i => simp only [Option.map_some]; rw [hf i (by have := h₅ i rfl; omega)]
  up p q hp e := by
    rcases hp with hp | ⟨h₁, h₂⟩
    · rw [he.parent p (h.dom p hp)] at e; exact .inl (h.up p q hp e)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨o, h₃, -, h₅⟩ := hs j (by omega)
      rw [h₃] at e
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 e
      exact .inr ⟨Nat.le_add_right .., by have := h₅ i hi; omega⟩
  down p q hp e := by
    by_cases hq : q < P.length
    · rw [he.parent q hq] at e
      rcases hp with hp | ⟨h₁, h₂⟩
      · exact .inl (h.down p q hp e)
      · exact absurd (hd q p e) (by omega)
    · exact .inr ⟨Nat.le_of_not_lt hq, parentOf_lt e⟩
  rigid p q hp e := by
    by_cases hq : q < P.length
    · rw [he.parent q hq] at e
      rcases hp with hp | ⟨h₁, h₂⟩
      · exact h.rigid p q hp e
      · exact absurd (hd q p e) (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hq)
      have hj : j < n := by have := parentOf_lt e; omega
      obtain ⟨o, h₃, -, h₅⟩ := hs j hj
      rw [h₃] at e
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 e
      have := h₅ i hi
      rw [hf j hj, hf i (by omega)]; omega

theorem congr (h : Trees f R P P') {g : Nat → Nat} (e : ∀ p, R p → f p = g p) : Trees g R P P' where
  dom := h.dom
  into p hp := by rw [← e p hp]; exact h.into p hp
  onto q hq := by obtain ⟨p, hp, h'⟩ := h.onto q hq; exact ⟨p, hp, by rw [← e p hp]; exact h'⟩
  inj p q hp hq h' := h.inj p q hp hq (by rw [e p hp, e q hq]; exact h')
  parent p hp := by
    rw [← e p hp, h.parent p hp]
    cases ho : parentOf P p with
    | none => rfl
    | some o => exact congrArg some (e o (h.up p o hp ho))
  up := h.up
  down := h.down
  rigid p q hp h' := by rw [← e p hp, ← e q (h.down p q hp h')]; exact h.rigid p q hp h'

/-- **The images have the same static shape** (S1 §63.2; B4.5.2). -/
theorem shape (h : Trees f R P P') (hd : Descends P) {q : Nat} (hq : R q) {s : UnitShape} : HasShape P' (f q) s ↔ HasShape P q s := by
  unfold HasShape
  refine and_congr_right fun hs => ?_
  let g : Nat → Nat := fun p => if p < P.length then f p else P'.length + (p - P.length)
  have old : ∀ p, R p → f p = g p := fun p hp => (ite_eq_left (h.dom p hp)).symm
  have new : ∀ j, g (P.length + j) = P'.length + j := fun j => by simp only [g]; rw [ite_eq_right (by omega)]; omega
  have ht : Trees g (fun p => R p ∨ P.length ≤ p ∧ p < (s.laid P).length) (s.laid P) (s.laid P') :=
    (h.congr old).grow hd laid_extends laid_extends (n := s.length) laid_len laid_len (fun j _ => new j) fun j hj => ⟨s.up j, laid_new, laid_new, fun i hi => hs.up_lt hj hi⟩
  have hpos : 0 < s.length := List.length_pos_iff.2 hs.1
  have hb : P.length < (s.laid P).length := by rw [laid_len]; omega
  have := ht.sameShape (laid_down hs hd) (src := q) (dst := P.length) (.inl hq) (.inr ⟨Nat.le_refl _, hb⟩)
  rw [← old q hq, show g P.length = P'.length by simpa using new 0] at this
  exact this

end Trees

end Ern.ControlFlow
