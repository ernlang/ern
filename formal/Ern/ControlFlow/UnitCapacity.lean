import Ern.ControlFlow.UnitQuiescent
import Ern.ConcurrencyModel.Contract

/-!
# Scopes with automatic storage: provider and capacity at the grain of the kernel

General statements on the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§48, §70, §71) for the capacity of the units of block B2 of the control flow design text
(B2.1.4, B2.1.5, "Reference capacity contract").

* `capKS` (B2.1.4): the capacity contract on a shared contract
  (`specs/ERN_Concurrency_Model_Specification_v0.1.md`, C2).
* `capK_allocStatic`, `capK_fail_iff`, `capK_ok_iff` (§71): the outcomes of an allocation under
  the capacity contract.
* `alloc_load` (§71): an `ok` allocation for a slot creates a unit and adds its places to the load.
* `free_load` (§70): an `ok` `free` of a unit removes it and its size from the load, the slots
  being places with no structural parent owned by a frame.
* `free_never_fails`, `HDealloc` (§70.2; B2.1.4): `free` has no `fail` outcome; the hypothesis on
  the contract for the roots the units receive.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2

open Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree Ern.ConcurrencyModel

/-! ## The capacity contract (B2.1.4) -/

/-- The capacity contract on a shared contract (B2.1.4, "Reference capacity contract"; Spec 2,
C2): `capK` on the kernel contract it extends. -/
def capKS (base : KShared) (slots : List Nat) (cap : Nat) : KShared :=
  { base with toK := capK base.toK slots cap }

/-- The preconditions of `writeShared` do not read `K.Satisfiable` (§68). -/
theorem capK_writeShared {base : K} {slots : List Nat} {cap : Nat} {s : S3} {a : Nat}
    {ls : List Nat} :
    WriteSharedPre (capK base slots cap) s a ls ↔ WriteSharedPre base s a ls :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- The static preconditions of `alloc` do not read `K.Satisfiable` (§71.1–§71.3). -/
theorem capK_allocStatic {base : K} {slots : List Nat} {cap : Nat} {s : S3} {pr ow : Nat}
    {ls : LocalShape} :
    AllocStatic (capK base slots cap) s pr ow ls ↔ AllocStatic base s pr ow ls :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5,
      h.6.imp id fun ⟨v, hv, hw⟩ => ⟨v, hv, capK_writeShared.1 hw⟩, h.7, h.8⟩,
   fun h => ⟨h.1, h.2, h.3, h.4, h.5,
      h.6.imp id fun ⟨v, hv, hw⟩ => ⟨v, hv, capK_writeShared.2 hw⟩, h.7, h.8⟩⟩

/-- **`fail` under the capacity contract** (§71 outcomes; B2.1.4): exactly when the static
preconditions hold and the load plus the requested places exceeds the capacity. -/
theorem capK_fail_iff {base : K} {slots : List Nat} {cap : Nat} {s : S3} {pr ow : Nat}
    {ls : LocalShape} :
    AllocStep (capK base slots cap) pr ow ls s .fail ↔
      AllocStatic base s pr ow ls ∧ cap < load s slots + ls.length := by
  constructor
  · intro h
    cases h with
    | fail hst hns => exact ⟨capK_allocStatic.1 hst, Nat.lt_of_not_le hns⟩
  · rintro ⟨hst, hlt⟩
    exact .fail (capK_allocStatic.2 hst) (Nat.not_le.2 hlt)

/-- **`ok` under the capacity contract** (§71 outcomes; B2.1.4): exactly when the static
preconditions hold and the load plus the requested places does not exceed the capacity; the state
is then the effect of §71. -/
theorem capK_ok_iff {base : K} {slots : List Nat} {cap : Nat} {s s' : S3} {pr ow : Nat}
    {ls : LocalShape} :
    AllocStep (capK base slots cap) pr ow ls s (.ok s') ↔
      AllocStatic base s pr ow ls ∧ load s slots + ls.length ≤ cap ∧ s' = allocEff s ow ls := by
  constructor
  · intro h
    cases h with
    | ok hst hs => exact ⟨capK_allocStatic.1 hst, hs, rfl⟩
  · rintro ⟨hst, hle, rfl⟩
    exact .ok (capK_allocStatic.2 hst) hle

/-! ## Sums over the places -/

/-- The sum over a filter is the sum of the indicator. -/
theorem sum_filter_map (l : List Nat) (p : Nat → Prop) [DecidablePred p] (f : Nat → Nat) :
    ((l.filter fun x => decide (p x)).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : p x
    · simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, ih, Nat.zero_add]

/-- The length of a filter is the sum of its indicator. -/
theorem length_filter_sum (l : List Nat) (p : Nat → Prop) [DecidablePred p] :
    (l.filter fun x => decide (p x)).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : p x
    · simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.length_cons, List.map_cons,
        List.sum_cons, ih]
      omega
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, ih, Nat.zero_add]

/-- Sums over a range agree when the summands agree on it. -/
theorem sum_range_congr {n : Nat} {f g : Nat → Nat} (h : ∀ u, u < n → f u = g u) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  congr 1
  exact List.map_congr_left fun u hu => h u (List.mem_range.1 hu)

/-- A sum over `range (n + m)` splits at `n`. -/
theorem sum_range_add (n m : Nat) (f : Nat → Nat) :
    ((List.range (n + m)).map f).sum =
      ((List.range n).map f).sum + ((List.range m).map fun i => f (n + i)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append, ih, List.range_succ,
      List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- Removing one summand of a sum over a range. -/
theorem sum_range_remove {n u : Nat} (hu : u < n) {f g : Nat → Nat}
    (hfg : ∀ v, v < n → v ≠ u → g v = f v) (hg : g u = 0) :
    ((List.range n).map g).sum + f u = ((List.range n).map f).sum := by
  induction n with
  | zero => exact absurd hu (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hun : u = n
    · subst hun
      rw [sum_range_congr (g := f) fun v hv => hfg v (Nat.lt_succ_of_lt hv) (Nat.ne_of_lt hv), hg]
      omega
    · have := ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) hun)
        fun v hv => hfg v (Nat.lt_succ_of_lt hv)
      rw [hfg n (Nat.lt_succ_self n) (fun e => hun e.symm)]
      omega

/-- A sum of zeros. -/
theorem sum_range_zero (m : Nat) : ((List.range m).map fun _ => (0 : Nat)).sum = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    rfl

/-- A sum of ones. -/
theorem sum_range_one (m : Nat) : ((List.range m).map fun _ => (1 : Nat)).sum = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    rfl

/-- The load as a sum over the places (B2.1.4). -/
theorem load_eq (s : S3) (slots : List Nat) :
    load s slots = ((List.range s.P.length).map fun u =>
      if IsUnit s slots u then size s u else 0).sum :=
  sum_filter_map _ _ _

/-- The size as a sum over the places (B2.1.4). -/
theorem size_eq (s : S3) (u : Nat) :
    size s u = ((List.range s.P.length).map fun q => if partOf s.P q u then 1 else 0).sum :=
  length_filter_sum _ _

/-! ## Allocation (§71) -/

/-- **Accounting of an allocation** (§71, `ok` effect; B2.1.4). Under `WF3` (§49), after an `ok`
allocation whose owner is a slot, the new root is a unit, and the load grows by the number of
places of the shape. -/
theorem alloc_load {k : K} {slots : List Nat} {pr ow : Nat} {ls : LocalShape} {s s' : S3}
    (hw : WF3 s) (how : ow ∈ slots) (h : AllocStep k pr ow ls s (.ok s')) :
    IsUnit s' slots s.P.length ∧ load s' slots = load s slots + ls.length := by
  have hf := alloc_ok_facts h
  cases h with
  | ok hst _ =>
  have hlen : (allocEff s ow ls).P.length = s.P.length + ls.length := hf.2.1
  have hpos : 0 < ls.length := List.length_pos_iff.2 hst.nonempty
  have hP : (allocEff s ow ls).P = allocP s ow ls := rfl
  have hnew : IsUnit (allocEff s ow ls) slots s.P.length :=
    ⟨hf.2.2.2.1, ⟨ow, how, hf.2.2.2.2.1⟩, (hf.2.2.1 _ (Nat.le_refl _) (by omega)).1⟩
  refine ⟨hnew, ?_⟩
  -- the former places
  have hiu : ∀ u, u < s.P.length →
      (IsUnit (allocEff s ow ls) slots u ↔ IsUnit s slots u) := by
    intro u hu
    have hget : (allocEff s ow ls).P[u]? = s.P[u]? := Alloc.allocP_lt hu
    unfold IsUnit OwnedRoot
    rw [hget]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => Alloc.usable_back hw h hu, Alloc.usable_old⟩
  have hsz : ∀ u, u < s.P.length → size (allocEff s ow ls) u = size s u := by
    intro u hu
    rw [size_eq, size_eq, hlen, sum_range_add]
    have h2 : ((List.range ls.length).map fun i =>
        if partOf (allocEff s ow ls).P (s.P.length + i) u then 1 else 0).sum = 0 := by
      rw [sum_range_congr (g := fun _ => 0) fun i _ => ?_, sum_range_zero]
      have : ¬ partOf (allocEff s ow ls).P (s.P.length + i) u := by
        rintro ⟨-, h | h⟩
        · omega
        · have := Alloc.chain_ge hst.shapeOK (s.P.length + i + 1) (s.P.length + i)
            (Nat.lt_succ_self _) (Nat.le_add_right _ _) u h
          omega
      simp only [this, ↓reduceIte]
    rw [h2, Nat.add_zero]
    exact sum_range_congr fun q hq => by
      simp only [hP, Alloc.partOf_old hq]
  -- the new places
  have hroot : size (allocEff s ow ls) s.P.length = ls.length := by
    rw [size_eq, hlen, sum_range_add]
    have h1 : ((List.range s.P.length).map fun q =>
        if partOf (allocEff s ow ls).P q s.P.length then 1 else 0).sum = 0 := by
      rw [sum_range_congr (g := fun _ => 0) fun q hq => ?_, sum_range_zero]
      have : ¬ partOf (allocEff s ow ls).P q s.P.length := by
        rintro ⟨-, h | h⟩
        · omega
        · have := chain_lt h; omega
      simp only [this, ↓reduceIte]
    have h2 : ((List.range ls.length).map fun i =>
        if partOf (allocEff s ow ls).P (s.P.length + i) s.P.length then 1 else 0).sum =
        ls.length := by
      rw [sum_range_congr (g := fun _ => 1) fun i hi => ?_, sum_range_one]
      have := alloc_new_partOf_root hst (s.P.length + i + 1) (s.P.length + i)
        (Nat.lt_succ_self _) (Nat.le_add_right _ _) (by omega)
      simp only [hP, this, ↓reduceIte]
    rw [h1, h2, Nat.zero_add]
  have hnotroot : ∀ i, 0 < i → i < ls.length → ¬ IsUnit (allocEff s ow ls) slots (s.P.length + i) := by
    rintro i hi hil ⟨hr, -⟩
    have hpo : parentOf (allocEff s ow ls).P (s.P.length + i) = none := by
      unfold OwnedRoot at hr
      unfold parentOf
      cases hq : (allocEff s ow ls).P[s.P.length + i]? with
      | none => rfl
      | some pl => rw [hq] at hr; exact hr.1
    have := hf.2.2.2.2.2.1 _ (Nat.le_add_right _ _) (by omega) hpo
    omega
  rw [load_eq, load_eq, hlen, sum_range_add]
  have hfst : ((List.range s.P.length).map fun u =>
      if IsUnit (allocEff s ow ls) slots u then size (allocEff s ow ls) u else 0).sum =
      ((List.range s.P.length).map fun u => if IsUnit s slots u then size s u else 0).sum :=
    sum_range_congr fun u hu => by
      by_cases hs : IsUnit s slots u
      · simp only [(hiu u hu).2 hs, hs, ↓reduceIte, hsz u hu]
      · simp only [mt (hiu u hu).1 hs, hs, ↓reduceIte]
  have hsnd : ((List.range ls.length).map fun i =>
      if IsUnit (allocEff s ow ls) slots (s.P.length + i) then
        size (allocEff s ow ls) (s.P.length + i) else 0).sum = ls.length := by
    have := sum_range_remove (n := ls.length) (u := 0) hpos
      (f := fun i => if IsUnit (allocEff s ow ls) slots (s.P.length + i) then
        size (allocEff s ow ls) (s.P.length + i) else 0) (g := fun _ => 0)
      (fun v hvl hv => by
        simp only [hnotroot v (Nat.pos_of_ne_zero hv) hvl, ↓reduceIte])
      rfl
    rw [← this]
    simp only [sum_range_zero, Nat.zero_add, Nat.add_zero, hnew, ↓reduceIte, hroot]
  rw [hfst, hsnd]

/-! ## `free` (§70) -/

/-- The predicate of `OptP` on a present value. -/
theorem optP_some {α : Type} {o : Option α} {a : α} {p : α → Prop} {q : Prop} (h : o = some a)
    (hp : OptP o p q) : p a := by
  rw [h] at hp; exact hp

/-- `free` has no `fail` outcome (§70: `reject` or `ok`). -/
theorem free_never_fails {k : K} {p auth : Nat} {s : S3} : ¬ FreeStep k p auth s .fail :=
  fun h => nomatch h

/-- A place with no structural parent is a part only of itself (§40). -/
theorem partOf_noParent {P : List Place} {q r : Nat} (hq : parentOf P q = none)
    (h : partOf P q r) : q = r := by
  rcases h with ⟨-, h | h⟩
  · exact h
  · rw [chain_none hq] at h; cases h

/-- **A freed unit is no longer a unit** (§70, `ok` effect; B2.1.4): after an `ok` `free p`, the
place `p` is dead, whatever the slots. -/
theorem free_not_unit {k : K} {slots : List Nat} {u auth : Nat} {s s' : S3}
    (h : FreeStep k u auth s (.ok s')) : ¬ IsUnit s' slots u := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  rintro ⟨-, -, hu⟩
  have hu' : (freeS s u).Usable u := (cleanup_usable _ u).1 hu
  have hdu : (freeS s u).dead u = true := by
    show (s.dead u || decide (FreedPlace s.P u u)) = true
    rw [Bool.or_eq_true, decide_eq_true_iff]
    exact .inr (.inl ⟨hu'.lt, .inl rfl⟩)
  cases hu' with
  | frame _ hd _ _ => rw [hdu] at hd; cases hd
  | place _ hd _ _ => rw [hdu] at hd; cases hd

/-- **Accounting of a `free`** (§70, `ok` effect; B2.1.4). When the slots are places with no
structural parent owned by a frame, after an `ok` `free` of a unit `u`, `u` is no longer a unit
and the load falls by the size of `u`. -/
theorem free_load {k : K} {slots : List Nat} {u auth : Nat} {s s' : S3}
    (hsl : ∀ sl ∈ slots, parentOf s.P sl = none ∧
      OptP (s.P[sl]?) (fun pl => pl.owner.isPlace = false) False)
    (hu : IsUnit s slots u) (h : FreeStep k u auth s (.ok s')) :
    ¬ IsUnit s' slots u ∧ load s' slots = load s slots - size s u := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  have hsz : size (freeEff s u) = size s := rfl
  obtain ⟨hur, ⟨slu, hslu, huo⟩, huu⟩ := hu
  obtain ⟨plu, hplu⟩ : ∃ pl, s.P[u]? = some pl := by
    unfold OwnedRoot at hur
    cases hq : s.P[u]? with
    | none => rw [hq] at hur; exact hur.elim
    | some pl => exact ⟨pl, rfl⟩
  have hur' : plu.parent = none ∧ plu.owner.isPlace = true :=
    by unfold OwnedRoot at hur; rw [hplu] at hur; exact hur
  have hdead : ∀ q, (freeS s u).dead q = (s.dead q || decide (FreedPlace s.P u q)) := fun _ => rfl
  have hUs : ∀ q, (freeEff s u).Usable q ↔ (freeS s u).Usable q := fun q => cleanup_usable _ q
  -- the slots are not released
  have hnslot : ∀ sl ∈ slots, ¬ FreedPlace s.P u sl := by
    intro sl hsl' hfp
    obtain ⟨hsp, hso⟩ := hsl sl hsl'
    rcases hfp with hpo | hown
    · have e := partOf_noParent hsp hpo
      subst e
      have h' : plu.owner.isPlace = false := (optP_some hplu hso :)
      rw [hur'.2] at h'; cases h'
    · cases hown with
      | @direct _ _ pl hpl ho _ =>
        have h' : pl.owner.isPlace = false := (optP_some hpl hso :)
        rw [ho] at h'; cases h'
      | @step _ _ pl hpl ho _ =>
        have h' : pl.owner.isPlace = false := (optP_some hpl hso :)
        rw [ho] at h'; cases h'
  -- a root owned by a slot, other than `u`, is not released
  have hnv : ∀ v sl, v ≠ u → sl ∈ slots → parentOf s.P v = none →
      OptP (s.P[v]?) (fun pl => pl.owner = .place sl) False → ¬ FreedPlace s.P u v := by
    intro v sl hvu hsl' hvp hvo hfp
    rcases hfp with hpo | hown
    · exact hvu (partOf_noParent hvp hpo)
    · cases hown with
      | @direct _ o pl hpl ho hpart =>
        have h' : pl.owner = .place sl := (optP_some hpl hvo :)
        rw [h'] at ho; cases ho
        exact hnslot sl hsl' (.inl hpart)
      | @step _ o pl hpl ho hown' =>
        have h' : pl.owner = .place sl := (optP_some hpl hvo :)
        rw [h'] at ho; cases ho
        exact hnslot sl hsl' (.inr hown')
  have hback : ∀ q, (freeEff s u).Usable q → s.Usable q := fun q h =>
    S3.Usable.mono (s := s) (s' := freeS s u) rfl (fun _ h => h)
      (fun q h => by rw [hdead, Bool.or_eq_false_iff] at h; exact h.1) ((hUs q).1 h)
  have hslot : ∀ sl ∈ slots, s.Usable sl → (freeS s u).Usable sl := by
    intro sl hsl' h
    cases h with
    | frame hpl hd ho hf =>
      refine .frame hpl ?_ ho hf
      rw [hdead, hd, Bool.false_or, decide_eq_false_iff_not]
      exact hnslot sl hsl'
    | @place _ _ pl hpl _ ho _ =>
      obtain ⟨-, hso⟩ := hsl sl hsl'
      have h' : pl.owner.isPlace = false := (optP_some hpl hso :)
      rw [ho] at h'; cases h'
  have hfwd : ∀ v sl, v ≠ u → sl ∈ slots → parentOf s.P v = none →
      OptP (s.P[v]?) (fun pl => pl.owner = .place sl) False → s.Usable v →
      (freeS s u).Usable v := by
    intro v sl hvu hsl' hvp hvo hv
    have hnf := hnv v sl hvu hsl' hvp hvo
    cases hv with
    | @frame _ _ pl hpl _ ho _ =>
      have h' : pl.owner = .place sl := (optP_some hpl hvo :)
      rw [h'] at ho; cases ho
    | @place _ _ pl hpl hd ho hou =>
      have h' : pl.owner = .place sl := (optP_some hpl hvo :)
      rw [h'] at ho; cases ho
      refine .place hpl ?_ h' (hslot _ hsl' hou)
      rw [hdead, hd, Bool.false_or, decide_eq_false_iff_not]
      exact hnf
  have hiu : ∀ v, v ≠ u → (IsUnit (freeEff s u) slots v ↔ IsUnit s slots v) := by
    intro v hvu
    constructor
    · rintro ⟨hr, ho, hv⟩
      exact ⟨hr, ho, hback v hv⟩
    · rintro ⟨hr, ⟨sl, hsl', ho⟩, hv⟩
      have hvp : parentOf s.P v = none := by
        unfold parentOf
        cases hq : s.P[v]? with
        | none => rfl
        | some pl =>
          unfold OwnedRoot at hr; rw [hq] at hr; exact hr.1
      exact ⟨hr, ⟨sl, hsl', ho⟩, (hUs v).2 (hfwd v sl hvu hsl' hvp ho hv)⟩
  have hnu : ¬ (freeEff s u).Usable u := by
    intro h
    have hdu : (freeS s u).dead u = true := by
      rw [hdead, Bool.or_eq_true, decide_eq_true_iff]
      exact .inr (.inl ⟨huu.lt, .inl rfl⟩)
    cases (hUs u).1 h with
    | frame _ hd _ _ => rw [hdu] at hd; cases hd
    | place _ hd _ _ => rw [hdu] at hd; cases hd
  have hnotu : ¬ IsUnit (freeEff s u) slots u := fun h => hnu h.2.2
  refine ⟨hnotu, ?_⟩
  have hsum := sum_range_remove (n := s.P.length) (u := u) huu.lt
    (f := fun v => if IsUnit s slots v then size s v else 0)
    (g := fun v => if IsUnit (freeEff s u) slots v then size s v else 0)
    (fun v _ hv => by
      by_cases h' : IsUnit s slots v
      · simp only [h', (hiu v hv).2 h', ↓reduceIte]
      · simp only [h', mt (hiu v hv).1 h', ↓reduceIte])
    (by simp only [hnotu, ↓reduceIte])
  have hisu : IsUnit s slots u := ⟨hur, ⟨slu, hslu, huo⟩, huu⟩
  simp only [hisu, ↓reduceIte] at hsum
  rw [load_eq, load_eq, hsz]
  show ((List.range s.P.length).map fun v =>
    if IsUnit (freeEff s u) slots v then size s v else 0).sum = _
  omega

/-! ## Deallocation contracts (§70.2; B2.1.4) -/

/-- The deallocation hypothesis on a contract (§70.2; B2.1.4): `K.Deallocable r` and `K.FreeCompat r auth` for every root `r` in
`Roots`, the identities the units receive. The predicates of §48 read identities, not the state
(§70.2). -/
def HDealloc (k : K) (auth : Nat) (Roots : Nat → Prop) : Prop :=
  ∀ r, Roots r → k.Deallocable r ∧ k.FreeCompat r auth

end Ern.ControlFlow.B2
