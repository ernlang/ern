import Ern.ControlFlow.Covered

/-!
# Finite computations of the designation (B3.5.2, B3.5.4)

* `Bounded`: a predicate whose elements lie in one list;
* `explore_total`, `solve_total`: the two computations of `Ern.ControlFlow.Solve` end on finite data, and more fuel does
  not change their result;
* `Skel.node_bounded`, `Skel.reached_bounded`: the static controls that the edges reach are finitely many.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Finite predicates -/

/-- The elements of `S` lie in one list. -/
def Bounded {V : Type} (S : V → Prop) : Prop := ∃ L : List V, ∀ v, S v → v ∈ L

namespace Bounded

variable {V W U : Type}

theorem of_mem (l : List V) : Bounded (· ∈ l) := ⟨l, fun _ h => h⟩

theorem mono {S T : V → Prop} (h : Bounded T) (hs : ∀ v, S v → T v) : Bounded S :=
  let ⟨L, hL⟩ := h; ⟨L, fun v hv => hL v (hs v hv)⟩

theorem le (n : Nat) : Bounded (· ≤ n) := ⟨List.range (n + 1), fun _ h => List.mem_range.2 (Nat.lt_succ_of_le h)⟩

theorem bool : Bounded (fun _ : Bool => True) := ⟨[true, false], fun b _ => by cases b <;> simp⟩

theorem or {S T : V → Prop} (h : Bounded S) (h' : Bounded T) : Bounded (fun v => S v ∨ T v) :=
  let ⟨L, hL⟩ := h; let ⟨L', hL'⟩ := h'
  ⟨L ++ L', fun v hv => List.mem_append.2 (hv.imp (hL v) (hL' v))⟩

theorem image {S : V → Prop} (h : Bounded S) (f : V → W) : Bounded (fun w => ∃ v, S v ∧ w = f v) :=
  let ⟨L, hL⟩ := h; ⟨L.map f, fun _ ⟨v, hv, e⟩ => List.mem_map.2 ⟨v, hL v hv, e.symm⟩⟩

theorem image₂ {S : V → Prop} {T : W → Prop} (h : Bounded S) (h' : Bounded T) (f : V → W → U) :
    Bounded (fun u => ∃ v w, S v ∧ T w ∧ u = f v w) :=
  let ⟨L, hL⟩ := h; let ⟨L', hL'⟩ := h'
  ⟨L.flatMap fun v => L'.map (f v), fun _ ⟨v, w, hv, hw, e⟩ =>
    List.mem_flatMap.2 ⟨v, hL v hv, List.mem_map.2 ⟨w, hL' w hw, e.symm⟩⟩⟩

theorem bind {S : V → Prop} {T : V → W → Prop} (h : Bounded S) (h' : ∀ v, Bounded (T v)) :
    Bounded (fun w => ∃ v, S v ∧ T v w) := by
  obtain ⟨L, hL⟩ := h
  have : ∃ M : List W, ∀ v ∈ L, ∀ w, T v w → w ∈ M := by
    clear hL
    induction L with
    | nil => exact ⟨[], fun _ h => by cases h⟩
    | cons v L ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨M', hM'⟩ := h' v
      refine ⟨M' ++ M, fun u hu w hw => List.mem_append.2 ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact .inl (hM' w hw)
      · exact .inr (hM u hu w hw)
  obtain ⟨M, hM⟩ := this
  exact ⟨M, fun w ⟨v, hv, hw⟩ => hM v (hL v hv) w hw⟩

theorem option {S : V → Prop} (h : Bounded S) : Bounded (fun o : Option V => ∀ v ∈ o, S v) :=
  ((of_mem [none]).or (h.image some)).mono fun o ho => by
    cases o with
    | none => exact .inl (List.mem_singleton.2 rfl)
    | some v => exact .inr ⟨v, ho v rfl, rfl⟩

theorem list {S : V → Prop} (h : Bounded S) : ∀ n : Nat, Bounded (fun l : List V => l.length ≤ n ∧ ∀ v ∈ l, S v)
  | 0 => (of_mem [[]]).mono fun l ⟨h, _⟩ => List.mem_singleton.2 (List.length_eq_zero_iff.1 (Nat.le_zero.1 h))
  | n + 1 => ((of_mem [[]]).or (h.image₂ (list h n) List.cons)).mono fun l ⟨hl, hs⟩ => by
    cases l with
    | nil => exact .inl (List.mem_singleton.2 rfl)
    | cons v l =>
      exact .inr ⟨v, l, hs v (List.mem_cons_self ..), ⟨Nat.le_of_succ_le_succ hl,
        fun u hu => hs u (List.mem_cons_of_mem _ hu)⟩, rfl⟩

end Bounded

/-- The lists without repetition of elements of a finite predicate are finitely many. -/
theorem Bounded.nodup {V : Type} {S : V → Prop} (h : Bounded S) :
    Bounded (fun l : List V => l.Nodup ∧ ∀ v ∈ l, S v) := by
  obtain ⟨L, hL⟩ := id h
  exact (h.list L.length).mono fun l ⟨hn, hs⟩ => ⟨hn.length_le_of_subset fun v hv => hL v (hs v hv), hs⟩

/-! ## The exploration ends -/

section
variable {V : Type} [DecidableEq V] {next : V → List V}

theorem explore_mono : ∀ {n m : Nat} {seen todo R : List V}, explore next n seen todo = some R → n ≤ m →
    explore next m seen todo = some R
  | _, _, _, [], _, h, _ => by simpa only [explore] using h
  | 0, _, _, _ :: _, _, h, _ => by cases h
  | n + 1, 0, _, _ :: _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, seen, v :: todo, R, h, hm => by
    simp only [explore] at h ⊢
    split at h <;> rename_i hv
    · rw [ite_eq_left hv]; exact explore_mono h (Nat.le_of_succ_le_succ hm)
    · rw [ite_eq_right hv]; exact explore_mono h (Nat.le_of_succ_le_succ hm)

theorem explore_total {Q : V → Prop} (hQ : ∀ v, Q v → ∀ u ∈ next v, Q u) (hb : Bounded Q) {todo : List V}
    (ht : ∀ v ∈ todo, Q v) : ∃ n R, explore next n [] todo = some R := by
  obtain ⟨L, hL⟩ := hb
  suffices ∀ (k : Nat) (seen todo : List V), (L.filter fun v => decide (v ∉ seen)).length ≤ k → (∀ v ∈ todo, Q v) →
      ∃ n R, explore next n seen todo = some R from this _ [] todo (Nat.le_refl _) ht
  intro k
  induction k with
  | zero =>
    intro seen todo hk ht
    have hall : ∀ v, Q v → v ∈ seen := fun v hv => Classical.byContradiction fun hn => by
      have : v ∈ L.filter fun v => decide (v ∉ seen) := List.mem_filter.2 ⟨hL v hv, decide_eq_true hn⟩
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hk)] at this
      cases this
    induction todo with
    | nil => exact ⟨0, seen, rfl⟩
    | cons v todo ih =>
      obtain ⟨n, R, h⟩ := ih fun u hu => ht u (List.mem_cons_of_mem _ hu)
      exact ⟨n + 1, R, by rw [explore, ite_eq_left (hall v (ht v (List.mem_cons_self ..)))]; exact h⟩
  | succ k ihk =>
    intro seen todo hk ht
    induction todo with
    | nil => exact ⟨0, seen, rfl⟩
    | cons v todo ih =>
      by_cases hv : v ∈ seen
      · obtain ⟨n, R, h⟩ := ih fun u hu => ht u (List.mem_cons_of_mem _ hu)
        exact ⟨n + 1, R, by rw [explore, ite_eq_left hv]; exact h⟩
      · have hvQ := ht v (List.mem_cons_self ..)
        have hlt : (L.filter fun u => decide (u ∉ v :: seen)).length < (L.filter fun u => decide (u ∉ seen)).length := by
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          have h₁ : (L.countP fun u => decide (u ∉ v :: seen)) ≤ (L.erase v).countP fun u => decide (u ∉ seen) := by
            have hp := List.perm_cons_erase (hL v hvQ)
            rw [hp.countP_eq, List.countP_cons]
            simp only [List.mem_cons, true_or, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
            exact List.countP_mono_left fun u _ h => by
              simp only [not_or, decide_eq_true_eq] at h ⊢; exact h.2
          have hp := List.perm_cons_erase (hL v hvQ)
          rw [hp.countP_eq (p := fun u => decide (u ∉ seen)), List.countP_cons]
          simp only [hv, not_false_eq_true, decide_true, ite_true]
          omega
        obtain ⟨n, R, h⟩ := ihk (v :: seen) (next v ++ todo) (by omega) fun u hu => (List.mem_append.1 hu).elim
          (hQ v hvQ u) fun hu => ht u (List.mem_cons_of_mem _ hu)
        exact ⟨n + 1, R, by rw [explore, ite_eq_right hv]; exact h⟩

end

/-! ## The resolution of the demands ends -/

section
variable {R : Type} [DecidableEq R] {D : List (Row R)}

theorem addAll_le {A : Type} [DecidableEq A] {xs row : List A} : row.length ≤ (addAll xs row).length ∧
    ((addAll xs row).length = row.length → addAll xs row = row) := by
  induction xs generalizing row with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons x xs ih =>
    show row.length ≤ (addAll xs (if x ∈ row then row else x :: row)).length ∧ _
    by_cases h : x ∈ row
    · have := ih (row := row)
      simpa only [addAll, List.foldl_cons, h, ite_true] using this
    · have := (ih (row := x :: row)).1
      simp only [h, ite_false]
      simp only [List.length_cons] at this
      refine ⟨by omega, fun e => ?_⟩
      have e' : (addAll xs (x :: row)).length = row.length := by
        simpa only [addAll, List.foldl_cons, h, ite_false] using e
      omega

/-- The number of the facts of the entries. -/
def Tbl.card (T : Tbl R) : Nat := (T.map fun t => t.1.length + t.2.length).sum

omit [DecidableEq R] in
theorem card_set {T : Tbl R} {v : Nat} {x : List R × List (R × R)} (hv : v < T.length)
    (h₁ : (entryOf T v).1.length ≤ x.1.length) (h₂ : (entryOf T v).2.length ≤ x.2.length) :
    T.card + ((x.1.length - (entryOf T v).1.length) + (x.2.length - (entryOf T v).2.length)) = Tbl.card (T.set v x) := by
  induction T generalizing v with
  | nil => cases hv
  | cons t T ih =>
    cases v with
    | zero =>
      simp only [entryOf, List.getD_cons_zero] at h₁ h₂ ⊢
      simp only [Tbl.card, List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ v =>
      have := ih (Nat.lt_of_succ_lt_succ hv) (by simpa [entryOf] using h₁) (by simpa [entryOf] using h₂)
      simp only [entryOf, List.getD_cons_succ] at this ⊢
      simp only [Tbl.card, List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢
      omega

omit [DecidableEq R] in
theorem set_entryOf {T : Tbl R} {v : Nat} : T.set v (entryOf T v) = T := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · rename_i hi
    subst hi
    split
    · rename_i hl; rw [List.getElem?_eq_getElem hl]; simp [entryOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    · rename_i hl; rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)]
  · rfl

/-- The entries contain each fact once, and only roles of `A`. -/
structure Fits (D : List (Row R)) (A : List R) (T : Tbl R) : Prop where
  length : T.length = D.length
  nodup : ∀ v, (entryOf T v).1.Nodup ∧ (entryOf T v).2.Nodup
  roles : ∀ v, (∀ r ∈ (entryOf T v).1, r ∈ A) ∧ ∀ p ∈ (entryOf T v).2, p.1 ∈ A ∧ p.2 ∈ A

omit [DecidableEq R] in
theorem Fits.set {A : List R} {T : Tbl R} (h : Fits D A T) {v : Nat} {x : List R × List (R × R)}
    (h₁ : x.1.Nodup ∧ x.2.Nodup) (h₂ : (∀ r ∈ x.1, r ∈ A) ∧ ∀ p ∈ x.2, p.1 ∈ A ∧ p.2 ∈ A) : Fits D A (T.set v x) where
  length := by rw [List.length_set]; exact h.length
  nodup u := by rw [entryOf_set]; split <;> first | exact h₁ | exact h.nodup u
  roles u := by rw [entryOf_set]; split <;> first | exact h₂ | exact h.roles u

omit [DecidableEq R] in
theorem Fits.card_le {A : List R} {T : Tbl R} (h : Fits D A T) :
    T.card ≤ D.length * (A.length + (A.flatMap fun a => A.map (a, ·)).length) := by
  have hc : ∀ t ∈ T, t.1.length + t.2.length ≤ A.length + (A.flatMap fun a => A.map (a, ·)).length := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem ht
    have e : entryOf T v = T[v] := by simp [entryOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
    refine Nat.add_le_add ((e ▸ (h.nodup v).1).length_le_of_subset fun r hr => (h.roles v).1 r (e ▸ hr))
      ((e ▸ (h.nodup v).2).length_le_of_subset fun p hp => ?_)
    have := (h.roles v).2 p (e ▸ hp)
    exact List.mem_flatMap.2 ⟨p.1, this.1, List.mem_map.2 ⟨p.2, this.2, rfl⟩⟩
  rw [← h.length]
  clear h
  induction T with
  | nil => exact Nat.zero_le _
  | cons t T ih =>
    have h₁ := hc t (List.mem_cons_self ..)
    have h₂ := ih fun u hu => hc u (List.mem_cons_of_mem _ hu)
    simp only [Tbl.card, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h₂ ⊢
    omega

/-- The roles of the rows. -/
def rolesOf (D : List (Row R)) : List R := D.flatMap fun d =>
  d.need ++ d.sup.flatMap (fun p => [p.1, p.2]) ++ d.bars.flatMap (fun p => [p.1, p.2]) ++
    d.links.flatMap fun e => e.map.flatMap fun p => [p.1, p.2]

omit [DecidableEq R] in
theorem mem_rolesOf {v : Nat} {r : R} (h : r ∈ (D.getD v {}).need ∨ (∃ p ∈ (D.getD v {}).sup, r = p.1 ∨ r = p.2) ∨
    (∃ p ∈ (D.getD v {}).bars, r = p.1 ∨ r = p.2) ∨ ∃ e ∈ (D.getD v {}).links, ∃ p ∈ e.map, r = p.1 ∨ r = p.2) :
    r ∈ rolesOf D := by
  by_cases hv : v < D.length
  · have e : D.getD v {} = D[v] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
    rw [e] at h
    refine List.mem_flatMap.2 ⟨D[v], List.getElem_mem hv, ?_⟩
    simpa only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_assoc] using h
  · have e : D.getD v {} = {} := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]
    rw [e] at h
    simp at h

theorem reqs_roles {T : Tbl R} {v : Nat} : ∀ r ∈ reqs D T v, r ∈ rolesOf D := by
  intro r hr
  simp only [reqs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  apply mem_rolesOf (v := v)
  rcases hr with ((hr | ⟨e, he, p, ⟨hp, -⟩, rfl⟩) | ⟨p, ⟨hp, -⟩, rfl⟩) | ⟨p, ⟨hp, -⟩, rfl⟩
  · exact .inl hr
  · exact .inr (.inr (.inr ⟨e, he, p, hp, .inl rfl⟩))
  · exact .inr (.inl ⟨p, hp, .inr rfl⟩)
  · exact .inr (.inr (.inl ⟨p, hp, .inr rfl⟩))

theorem arisens_roles {T : Tbl R} {v : Nat} : ∀ q ∈ arisens D T v, q.2.1 ∈ rolesOf D ∧ q.2.2 ∈ rolesOf D := by
  intro q hq
  simp only [arisens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨e, he, p, ⟨hp, -⟩ | ⟨q, -, p₁, ⟨h₁, -⟩, p₂, ⟨h₂, -⟩, rfl⟩, rfl⟩ := hq
  · exact ⟨mem_rolesOf (v := e.dst) (.inr (.inr (.inl ⟨p, hp, .inl rfl⟩))),
      mem_rolesOf (v := e.dst) (.inr (.inr (.inl ⟨p, hp, .inr rfl⟩)))⟩
  · exact ⟨mem_rolesOf (v := v) (.inr (.inr (.inr ⟨e, he, p₁, h₁, .inr rfl⟩))),
      mem_rolesOf (v := v) (.inr (.inr (.inr ⟨e, he, p₂, h₂, .inr rfl⟩)))⟩

/-- A step of the iteration keeps the entries in the finite data and does not lose a fact; without a new fact, the entries
do not change. -/
theorem mark_spec {T : Tbl R} (h : Fits D (rolesOf D) T) {q : Nat × (R × R)} (hq : q.2.1 ∈ rolesOf D ∧ q.2.2 ∈ rolesOf D) :
    Fits D (rolesOf D) (mark T q) ∧ T.card ≤ (mark T q).card ∧ ((mark T q).card = T.card → mark T q = T) := by
  have h₂ := addAll_le (xs := [q.2]) (row := (entryOf T q.1).2)
  refine ⟨h.set ⟨(h.nodup _).1, nodup_addAll (h.nodup _).2⟩ ⟨(h.roles _).1, fun p hp => ?_⟩, ?_⟩
  · rcases mem_addAll.1 hp with hp | hp
    · rw [List.mem_singleton.1 hp]; exact hq
    · exact (h.roles _).2 p hp
  · by_cases hv : q.1 < T.length
    · have := card_set (x := ((entryOf T q.1).1, addAll [q.2] (entryOf T q.1).2)) hv (Nat.le_refl _) h₂.1
      refine ⟨by unfold mark; omega, fun e => ?_⟩
      unfold mark at e ⊢
      rw [h₂.2 (by have := h₂.1; simp only at *; omega)]
      exact set_entryOf
    · have : mark T q = T := by unfold mark; exact List.set_eq_of_length_le (Nat.le_of_not_lt hv)
      rw [this]; exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem marks_spec {qs : List (Nat × (R × R))} : ∀ {T : Tbl R}, Fits D (rolesOf D) T →
    (∀ q ∈ qs, q.2.1 ∈ rolesOf D ∧ q.2.2 ∈ rolesOf D) →
    Fits D (rolesOf D) (qs.foldl mark T) ∧ T.card ≤ (qs.foldl mark T).card ∧
      ((qs.foldl mark T).card = T.card → qs.foldl mark T = T ∧ ∀ q ∈ qs, mark T q = T) := by
  induction qs with
  | nil => exact fun h _ => ⟨h, Nat.le_refl _, fun _ => ⟨rfl, fun _ h => by cases h⟩⟩
  | cons q qs ih =>
    intro T h hq
    obtain ⟨h₁, h₂, h₃⟩ := mark_spec h (hq q (List.mem_cons_self ..))
    obtain ⟨g₁, g₂, g₃⟩ := ih h₁ fun q' h' => hq q' (List.mem_cons_of_mem _ h')
    simp only [List.foldl_cons]
    refine ⟨g₁, Nat.le_trans h₂ g₂, fun e => ?_⟩
    have e₁ := h₃ (by omega)
    rw [e₁] at g₃ g₂ e ⊢
    obtain ⟨e₂, e₃⟩ := g₃ e
    exact ⟨e₂, fun q' h' => (List.mem_cons.1 h').elim (fun h => h ▸ e₁) (e₃ q')⟩

theorem bump_spec {T : Tbl R} (h : Fits D (rolesOf D) T) {v : Nat} (hv : v < D.length) :
    Fits D (rolesOf D) (bump D T v) ∧ T.card ≤ (bump D T v).card ∧ ((bump D T v).card = T.card → bump D T v = T ∧
      (∀ r ∈ reqs D T v, r ∈ (entryOf T v).1) ∧ ∀ q ∈ arisens D T v, mark T q = T) := by
  have a := addAll_le (xs := reqs D T v) (row := (entryOf T v).1)
  have h₀ : Fits D (rolesOf D) (T.set v (addAll (reqs D T v) (entryOf T v).1, (entryOf T v).2)) :=
    h.set ⟨nodup_addAll (h.nodup _).1, (h.nodup _).2⟩ ⟨fun r hr => (mem_addAll.1 hr).elim (reqs_roles r)
      ((h.roles _).1 r), (h.roles _).2⟩
  have hc := card_set (x := (addAll (reqs D T v) (entryOf T v).1, (entryOf T v).2)) (h.length ▸ hv) a.1 (Nat.le_refl _)
  obtain ⟨g₁, g₂, g₃⟩ := marks_spec (qs := arisens D T v) h₀ arisens_roles
  unfold bump
  refine ⟨g₁, by omega, fun e => ?_⟩
  have e₁ : addAll (reqs D T v) (entryOf T v).1 = (entryOf T v).1 := a.2 (by have := a.1; simp only at *; omega)
  have e₀ : T.set v (addAll (reqs D T v) (entryOf T v).1, (entryOf T v).2) = T := by rw [e₁]; exact set_entryOf
  rw [e₀] at g₃ e ⊢
  obtain ⟨e₂, e₃⟩ := g₃ e
  exact ⟨e₂, fun r hr => by rw [← e₁]; exact mem_addAll.2 (.inl hr), e₃⟩

theorem bumps_spec {vs : List Nat} : ∀ {T : Tbl R}, Fits D (rolesOf D) T → (∀ v ∈ vs, v < D.length) →
    Fits D (rolesOf D) (vs.foldl (bump D) T) ∧ T.card ≤ (vs.foldl (bump D) T).card ∧
      ((vs.foldl (bump D) T).card = T.card → ∀ v ∈ vs,
        (∀ r ∈ reqs D T v, r ∈ (entryOf T v).1) ∧ ∀ q ∈ arisens D T v, mark T q = T) := by
  induction vs with
  | nil => exact fun h _ => ⟨h, Nat.le_refl _, fun _ _ h => by cases h⟩
  | cons v vs ih =>
    intro T h hv
    obtain ⟨h₁, h₂, h₃⟩ := bump_spec h (hv v (List.mem_cons_self ..))
    obtain ⟨g₁, g₂, g₃⟩ := ih h₁ fun u hu => hv u (List.mem_cons_of_mem _ hu)
    simp only [List.foldl_cons]
    refine ⟨g₁, Nat.le_trans h₂ g₂, fun e => ?_⟩
    obtain ⟨e₁, e₂⟩ := h₃ (by omega)
    rw [e₁] at g₃ e
    exact fun u hu => (List.mem_cons.1 hu).elim (fun h => h ▸ e₂) (g₃ e u)

theorem solveFrom_total {vs : List Nat} (hv : ∀ v ∈ vs, v < D.length) (hs : ∀ v < D.length, v ∈ vs)
    (hd : ∀ v < D.length, ∀ e ∈ (D.getD v {}).links, e.dst < D.length) :
    ∀ (k : Nat) {T : Tbl R}, Fits D (rolesOf D) T → D.length * ((rolesOf D).length +
      ((rolesOf D).flatMap fun a => (rolesOf D).map (a, ·)).length) ≤ T.card + k → ∃ T', solveFrom D vs k T = some T' := by
  intro k
  have key : ∀ {T : Tbl R}, Fits D (rolesOf D) T → (vs.foldl (bump D) T).card = T.card → Steady D T := by
    intro T h e
    refine ⟨h.length, fun v hv' => ?_⟩
    obtain ⟨h₁, h₂⟩ := (bumps_spec h hv).2.2 e v (hs v (List.mem_range.1 hv'))
    refine ⟨h₁, fun q hq => ?_⟩
    have hl : q.1 < T.length := by
      simp only [arisens, List.mem_flatMap, List.mem_map] at hq
      obtain ⟨e, he, p, -, rfl⟩ := hq
      rw [h.length]; exact hd v (List.mem_range.1 hv') e he
    have : entryOf (mark T q) q.1 = ((entryOf T q.1).1, addAll [q.2] (entryOf T q.1).2) := by
      unfold mark; rw [entryOf_set, ite_eq_left ⟨rfl, hl⟩]
    rw [h₂ q hq] at this
    rw [this]
    exact mem_addAll.2 (.inl (List.mem_singleton.2 rfl))
  induction k with
  | zero =>
    intro T h hk
    have h₁ := (bumps_spec h hv).2.1
    have h₂ := (bumps_spec h hv).1.card_le
    exact ⟨T, by rw [solveFrom, ite_eq_left (key h (by omega))]⟩
  | succ k ih =>
    intro T h hk
    by_cases hst : Steady D T
    · exact ⟨T, by rw [solveFrom, ite_eq_left hst]⟩
    · have h₁ := (bumps_spec h hv).2.1
      have hne : (vs.foldl (bump D) T).card ≠ T.card := fun e => hst (key h e)
      obtain ⟨T', h'⟩ := ih (bumps_spec h hv).1 (by omega)
      exact ⟨T', by rw [solveFrom, ite_eq_right hst]; exact h'⟩

theorem solveFrom_mono {vs : List Nat} : ∀ {n m : Nat} {T T' : Tbl R}, solveFrom D vs n T = some T' → n ≤ m →
    solveFrom D vs m T = some T'
  | 0, m, T, T', h, _ => by
    simp only [solveFrom] at h
    split at h <;> rename_i hs
    · cases m <;> rw [solveFrom, ite_eq_left hs] <;> exact h
    · cases h
  | n + 1, 0, _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, T, T', h, hm => by
    simp only [solveFrom] at h ⊢
    split at h <;> rename_i hs
    · rw [ite_eq_left hs]; exact h
    · rw [ite_eq_right hs]; exact solveFrom_mono h (Nat.le_of_succ_le_succ hm)

/-- The resolution ends on the rows whose links stay among them. -/
theorem solve_total (hd : ∀ v < D.length, ∀ e ∈ (D.getD v {}).links, e.dst < D.length) : ∃ n T, solve D n = some T := by
  have h0 : ∀ v, entryOf (List.replicate D.length (([], []) : List R × List (R × R))) v = ([], []) := by
    intro v
    simp only [entryOf, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  refine ⟨_, solveFrom_total (fun v hv => ?_) (fun v hv => ?_) hd _ (T := List.replicate D.length ([], [])) ⟨?_, fun v => ?_, fun v => ?_⟩
    (Nat.le_add_left _ _)⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, or_self] at hv
    obtain ⟨u, hu, rfl⟩ := hv; exact hu
  · exact List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, List.mem_cons_self ..⟩
  · exact List.length_replicate
  · rw [h0]; exact ⟨List.nodup_nil, List.nodup_nil⟩
  · rw [h0]; exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

end

/-! ## The static controls are finitely many (B3.5.2) -/

namespace Skel

theorem size_pos (p : Skel) : 0 < p.size := by cases p <;> simp only [size] <;> omega

/-- A sub-plan lies inside its plan. -/
theorem sub_le : ∀ {p q : Skel} {i : Nat}, p.sub i = some q → i + q.size ≤ p.size
  | p, q, 0, h => by cases p <;> (simp only [sub] at h; cases h; exact Nat.le_of_eq (Nat.zero_add _))
  | .op _ _ p r, q, i + 1, h | .seq p r, q, i + 1, h | .cond p r, q, i + 1, h | .edge _ p r, q, i + 1, h => by
    simp only [sub] at h
    simp only [size]
    split at h
    · have := sub_le h; omega
    · have := sub_le h; omega
  | .loop p, q, i + 1, h | .block _ _ p, q, i + 1, h | .scope _ p, q, i + 1, h | .register _ p, q, i + 1, h => by
    simp only [sub] at h
    simp only [size]
    have := sub_le h; omega
  | .skip, _, i + 1, h | .exit _ _, _, i + 1, h | .trap, _, i + 1, h | .intro _ _, _, i + 1, h | .call, _, i + 1, h => by simp only [sub] at h; cases h

theorem sub_lt {p q : Skel} {i : Nat} (h : p.sub i = some q) : i < p.size := by
  have := sub_le h; have := q.size_pos; omega

theorem next_le {P : Skel} {i : Nat} (h : i < P.size) : i < next i (P.sub i) ∧ next i (P.sub i) ≤ P.size := by
  cases hs : P.sub i with
  | none => exact ⟨Nat.lt_succ_self _, h⟩
  | some q =>
    have := sub_le hs
    cases q <;> simp only [next, size] at this ⊢ <;> omega

theorem hop_le (v : Option (Option Way)) : ∀ q : Skel, hop v q ≤ q.size
  | .edge w p q => by
    have h₁ := hop_le v p
    have h₂ := hop_le v q
    cases v with
    | none => exact Nat.zero_le _
    | some v' => simp only [hop, size]; split <;> omega
  | .skip | .op _ _ _ _ | .seq _ _ | .cond _ _ | .loop _ | .block _ _ _ | .exit _ _ | .trap | .scope _ _ | .intro _ _ | .call
  | .register _ _ => Nat.zero_le _

/-- The sites, ways, names and requests that a plan mentions. -/
structure Uses (P : Skel) (W : Way → Prop) (B : Nat → Prop) (F : EndOp → Prop) : Prop where
  way : ∀ {i w o}, P.sub i = some (.exit w o) → W w
  name : ∀ {i x o}, P.sub i = some (.intro x o) → B x
  fin : ∀ {i d}, P.declAt i = some d → ∀ w s, ∀ x ∈ d.endsAt w s, F x

theorem uses_bounded (P : Skel) : ∃ W B F, Uses P W B F ∧ Bounded W ∧ Bounded B ∧ Bounded F := by
  have hp := Bounded.le P.size
  refine ⟨fun w => ∃ i, i ≤ P.size ∧ ∃ o, P.sub i = some (.exit w o), fun x => ∃ i, i ≤ P.size ∧ ∃ o, P.sub i = some (.intro x o),
    fun x => ∃ i, i ≤ P.size ∧ ∃ d, P.declAt i = some d ∧ ∃ t ∈ d.ends, x = t.2,
    ⟨fun h => ⟨_, Nat.le_of_lt (sub_lt h), _, h⟩,
      fun h => ⟨_, Nat.le_of_lt (sub_lt h), _, h⟩, fun {i d} h w s x hx => ?_⟩, hp.bind fun i => ?_, hp.bind fun i => ?_, hp.bind fun i => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have hi : i < P.size := by
      cases hs : P.sub i with
      | none => simp only [declAt, hs] at h; cases h
      | some q => exact sub_lt hs
    exact ⟨i, Nat.le_of_lt hi, d, h, t, (List.mem_filter.1 ht).1, rfl⟩
  · cases h : P.sub i with
    | none => exact ⟨[], fun _ ⟨_, h⟩ => by cases h⟩
    | some q => cases q <;> first
      | exact ⟨[_], fun _ ⟨_, h⟩ => by cases h; exact List.mem_singleton.2 rfl⟩
      | exact ⟨[], fun _ ⟨_, h⟩ => by cases h⟩
  · cases h : P.sub i with
    | none => exact ⟨[], fun _ ⟨_, h⟩ => by cases h⟩
    | some q => cases q <;> first
      | exact ⟨[_], fun _ ⟨_, h⟩ => by cases h; exact List.mem_singleton.2 rfl⟩
      | exact ⟨[], fun _ ⟨_, h⟩ => by cases h⟩
  · cases h : P.declAt i with
    | none => exact ⟨[], fun _ ⟨_, h, _⟩ => by cases h⟩
    | some d => exact ⟨d.ends.map (·.2), fun x ⟨_, h, t, ht, hx⟩ => by cases h; exact List.mem_map.2 ⟨t, ht, hx.symm⟩⟩

/-- The key of a continuation: the keys of a stack decrease from its top. -/
def key : SKont → Nat
  | .seq i | .loop i | .block i => 2 * i + 1
  | .scope A => 2 * A.pos + 1
  | .closing _ _ r _ => 2 * r

section
variable (P : Skel) (W : Way → Prop) (B : Nat → Prop)

/-- An activation of a static control: its registered sites follow its position, each once. -/
def FrmOK (A : Frm) : Prop :=
  A.pos ≤ P.size ∧ (A.acts.Nodup ∧ ∀ r ∈ A.acts, A.pos < r ∧ r ≤ P.size) ∧ A.binds.Pairwise (· < ·) ∧ ∀ x ∈ A.binds, B x

/-- What remains of a closing: the end of the list of a declared edge. -/
def Rest (w : Option Way) (A : Frm) (t : List STodo) : Prop :=
  (∀ v ∈ w, W v) ∧ P.FrmOK B A ∧ (∀ r, .act r ∈ t → A.pos < r ∧ r ≤ P.size) ∧
    ∃ A' w', P.FrmOK B A' ∧ (∀ v ∈ w', W v) ∧ t <:+ P.agenda A' w'

/-- The continuations are nested: their keys decrease from the top, which is below `m`. -/
def Nest : List SKont → Nat → Prop
  | [], _ => True
  | .seq i :: k, m | .loop i :: k, m | .block i :: k, m => 2 * i + 1 < m ∧ i < P.size ∧ Nest k (2 * i + 1)
  | .scope A :: k, m => 2 * A.pos + 1 < m ∧ P.FrmOK B A ∧ Nest k (2 * A.pos + 1)
  | .closing w A r t :: k, m => 2 * r < m ∧ A.pos < r ∧ r ≤ P.size ∧ P.Rest W B w A t ∧ Nest k (2 * A.pos + 1)

/-- The static controls that the edges reach. -/
def NodeOK (n : Node) : Prop := match n.cur with
  | .done => Nest P W B n.kont (2 * P.size + 2)
  | .run i | .opening i | .launch i => i ≤ P.size ∧ Nest P W B n.kont (2 * i + 1)
  | .leave w => W w ∧ Nest P W B n.kont (2 * P.size + 2)
  | .close w A t => P.Rest W B w A t ∧ Nest P W B n.kont (2 * A.pos + 1)

end

variable {P : Skel} {W : Way → Prop} {B : Nat → Prop} {F : EndOp → Prop}

theorem Nest.mono {k : List SKont} {m m' : Nat} (h : Nest P W B k m) (hm : m ≤ m') : Nest P W B k m' := by
  cases k with
  | nil => trivial
  | cons κ k => cases κ <;> exact ⟨Nat.lt_of_lt_of_le h.1 hm, h.2⟩

theorem Nest.length_le : ∀ {k : List SKont} {m : Nat}, Nest P W B k m → k.length ≤ m
  | [], _, _ => Nat.zero_le _
  | .seq i :: k, m, h | .loop i :: k, m, h | .block i :: k, m, h => by
    have := h.2.2.length_le; have := h.1; simp only [List.length_cons]; omega
  | .scope A :: k, m, h => by have := h.2.2.length_le; have := h.1; simp only [List.length_cons]; omega
  | .closing w A r t :: k, m, h => by
    have := h.2.2.2.2.length_le; have := h.1; have := h.2.1; simp only [List.length_cons]; omega

theorem Nest.top {k : List SKont} {m : Nat} (h : Nest P W B k m) (hm : m ≤ 2 * P.size + 2) :
    Nest P W B k (2 * P.size + 2) := h.mono hm

theorem goto_ok {k : List SKont} {i j : Nat} (hi : i ≤ P.size) (hj : j ≤ 2 * i + 1) (h : Nest P W B k j) :
    P.NodeOK W B ⟨P.goto k i, k⟩ := by
  have hle : i + ((P.sub i).map (hop (wayOf k))).getD 0 ≤ P.size := by
    cases hs : P.sub i with
    | none => simpa using hi
    | some q =>
      have := sub_le hs
      have := hop_le (wayOf k) q
      simp only [Option.map_some, Option.getD_some]
      omega
  unfold goto
  simp only
  split
  · exact h.mono (by omega)
  · exact ⟨hle, h.mono (by omega)⟩

theorem agenda_rest {A : Frm} (hA : P.FrmOK B A) {w : Option Way} (hw : ∀ v ∈ w, W v) :
    P.Rest W B w A (P.agenda A w) := by
  refine ⟨hw, hA, fun r hr => ?_, A, w, hA, hw, List.suffix_refl _⟩
  unfold agenda at hr
  split at hr
  · cases hr
  · rename_i d _
    have hf : ∀ l : List EndOp, STodo.act r ∉ l.map .fin := fun l h => by
      obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
    simp only [List.mem_append, List.mem_flatMap] at hr
    rcases hr with (((hr | ⟨r', hr', hr⟩) | hr) | hr)
    · exact absurd hr (hf _)
    · split at hr
      · rcases List.mem_append.1 hr with hr | hr
        · split at hr
          · cases List.mem_singleton.1 hr; exact hA.2.1.2 r hr'
          · cases hr
        · exact absurd hr (hf _)
      · cases hr
    · exact absurd hr (hf _)
    · split at hr
      · exact absurd hr (hf _)
      · cases hr

theorem Rest.tail {w : Option Way} {A : Frm} {x : STodo} {t : List STodo} (h : P.Rest W B w A (x :: t)) :
    P.Rest W B w A t :=
  let ⟨h₁, h₂, h₃, A', w', h₄, h₅, h₆⟩ := h
  ⟨h₁, h₂, fun r hr => h₃ r (List.mem_cons_of_mem _ hr), A', w', h₄, h₅, (List.suffix_cons _ _).trans h₆⟩

theorem onLex_ok {f : Frm → Option Frm} {m₀ : Nat}
    (hf : ∀ A A', 2 * A.pos + 1 < m₀ → P.FrmOK B A → f A = some A' → A'.pos = A.pos ∧ P.FrmOK B A') :
    ∀ {k k' : List SKont} {m : Nat}, m ≤ m₀ → Nest P W B k m → P.onLex f k = some k' → Nest P W B k' m
  | [], _, _, _, _, h => by cases h
  | .seq i :: k, _, m, hm, h, e | .loop i :: k, _, m, hm, h, e | .block i :: k, _, m, hm, h, e => by
    simp only [onLex] at e
    obtain ⟨k', e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.1, h.2.1, onLex_ok hf (by have := h.1; omega) h.2.2 e'⟩
  | .closing _ _ _ _ :: _, _, _, _, _, e => by simp only [onLex] at e; cases e
  | .scope A :: k, _, m, hm, h, e => by
    simp only [onLex] at e
    split at e
    · split at e
      · obtain ⟨k', e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact ⟨h.1, h.2.1, onLex_ok hf (by have := h.1; omega) h.2.2 e'⟩
      · obtain ⟨A', e', rfl⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨h₁, h₂⟩ := hf A A' (by have := h.1; omega) h.2.1 e'
        exact ⟨h₁ ▸ h.1, h₂, h₁ ▸ h.2.2⟩
    · cases e

theorem insName_mem {x y : Nat} : ∀ {l : List Nat}, y ∈ insName x l → y = x ∨ y ∈ l
  | [], h => .inl (List.mem_singleton.1 h)
  | z :: l, h => by
    simp only [insName] at h
    split at h
    · exact .inr h
    · split at h
      · exact List.mem_cons.1 h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (List.mem_cons_self ..)
        · exact (insName_mem h).imp id (List.mem_cons_of_mem _)

theorem insName_sorted {x : Nat} : ∀ {l : List Nat}, l.Pairwise (· < ·) → (insName x l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | z :: l, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    simp only [insName]
    split
    · exact h
    · split
      · rename_i hlt
        exact List.pairwise_cons.2 ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hlt) fun hy =>
          Nat.lt_trans hlt (h₁ y hy), h⟩
      · exact List.pairwise_cons.2 ⟨fun y hy => (insName_mem hy).elim (fun e => by omega) (h₁ y), insName_sorted h₂⟩

theorem succ_ok (hu : Uses P W B F) {n : Node} (h : P.NodeOK W B n) : ∀ e ∈ P.succ n, P.NodeOK W B e.2 := by
  obtain ⟨c, k⟩ := n
  intro e he
  cases c with
  | done =>
    have h : Nest P W B k (2 * P.size + 2) := h
    rcases k with _ | ⟨κ, k⟩
    · cases he
    · cases κ with
      | seq i =>
        cases List.mem_singleton.1 he
        have := next_le h.2.1
        exact goto_ok this.2 (by omega) h.2.2
      | loop i =>
        cases List.mem_singleton.1 he
        exact goto_ok (j := 2 * i + 2) h.2.1 (by omega) (show Nest P W B (.loop i :: k) _ from ⟨by omega, h.2⟩)
      | block i => cases List.mem_singleton.1 he; exact h.2.2.mono (by have := h.1; omega)
      | scope A => cases List.mem_singleton.1 he; exact ⟨agenda_rest h.2.1 (fun _ h => by cases h), h.2.2⟩
      | closing w A r t => cases List.mem_singleton.1 he; exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  | leave w =>
    have h : W w ∧ Nest P W B k (2 * P.size + 2) := h
    rcases k with _ | ⟨κ, k⟩
    · cases he
    · cases κ with
      | seq i | loop i => cases List.mem_singleton.1 he; exact ⟨h.1, h.2.2.2.mono (by have := h.2.1; omega)⟩
      | block i =>
        simp only [succ] at he
        split at he
        · cases List.mem_singleton.1 he
          have := h.2.2.2.mono (m' := 2 * P.size + 2) (by have := h.2.1; omega)
          split
          · exact this
          · exact ⟨h.1, this⟩
        · cases he
      | scope A => cases List.mem_singleton.1 he; exact ⟨agenda_rest h.2.2.1 (fun _ e => by cases e; exact h.1), h.2.2.2⟩
      | closing w A r t => cases he
  | launch r => cases List.mem_singleton.1 he; exact h
  | opening i =>
    have h : i ≤ P.size ∧ Nest P W B k (2 * i + 1) := h
    simp only [succ] at he
    split at he
    · rename_i d hd
      cases List.mem_singleton.1 he
      have hi : i < P.size := by
        cases hs : P.sub i with
        | none => simp only [declAt, hs] at hd; cases hd
        | some q => exact sub_lt hs
      refine goto_ok (j := 2 * i + 2) hi (by omega) ⟨by simp only; omega, ⟨h.1, ⟨List.nodup_nil, fun _ h => by cases h⟩,
        List.Pairwise.nil, fun _ h => by cases h⟩, h.2⟩
    · cases he
  | close w A t =>
    have h : P.Rest W B w A t ∧ Nest P W B k (2 * A.pos + 1) := h
    rcases t with _ | ⟨x | r, t⟩
    · simp only [succ] at he
      split at he
      · cases List.mem_singleton.1 he
        exact ⟨⟨h.1.1, h.1.2.1, fun _ h => (List.not_mem_nil h).elim, A, w, h.1.2.1, h.1.1, List.nil_suffix⟩, h.2⟩
      · cases List.mem_singleton.1 he
        have := h.2.mono (m' := 2 * P.size + 2) (by have := h.1.2.1.1; omega)
        cases w with
        | none => exact this
        | some w => exact ⟨h.1.1 w rfl, this⟩
    · cases List.mem_singleton.1 he; exact ⟨h.1.tail, h.2⟩
    · cases List.mem_singleton.1 he
      have hr := h.1.2.2.1 r (List.mem_cons_self ..)
      exact ⟨hr.2, by show 2 * r < 2 * r + 1; omega, hr.1, hr.2, h.1.tail, h.2⟩
  | run i =>
    have h : i ≤ P.size ∧ Nest P W B k (2 * i + 1) := h
    have hk : Nest P W B k (2 * P.size + 2) := h.2.mono (by have := h.1; omega)
    simp only [succ] at he
    cases hs : P.sub i with
    | none => rw [hs] at he; cases he
    | some q =>
      have hi := sub_lt hs
      have hn := next_le hi
      rw [hs] at he hn
      have hg : P.NodeOK W B ⟨P.goto k (i + 1), k⟩ := goto_ok hi (by omega) h.2
      have hg' : P.NodeOK W B ⟨P.goto k (next i (some q)), k⟩ := goto_ok hn.2 (by omega) h.2
      cases q with
      | skip | trap | call => cases he
      | op o x p q =>
        dsimp only at he
        rcases List.mem_cons.1 he with rfl | he
        · exact hk
        · split at he
          · cases List.mem_singleton.1 he; exact hg
          · cases he
      | seq p q =>
        cases List.mem_singleton.1 he
        exact goto_ok (j := 2 * i + 2) hi (by omega) ⟨by omega, hi, h.2⟩
      | cond p q =>
        rcases List.mem_cons.1 he with rfl | he
        · exact hg
        · cases List.mem_singleton.1 he; exact hg'
      | edge w p q => cases List.mem_singleton.1 he; exact hg'
      | loop p =>
        cases List.mem_singleton.1 he
        exact goto_ok (j := 2 * i + 2) hi (by omega) ⟨by omega, hi, h.2⟩
      | block ℓ x p =>
        cases List.mem_singleton.1 he
        exact goto_ok (j := 2 * i + 2) hi (by omega) ⟨by omega, hi, h.2⟩
      | exit w o => cases List.mem_singleton.1 he; exact ⟨hu.way hs, hk⟩
      | scope d p => cases List.mem_singleton.1 he; exact h
      | intro x o =>
        dsimp only at he
        split at he
        · rename_i k' hk'
          cases List.mem_singleton.1 he
          exact onLex_ok (fun A A' _ hA e => by
            cases e
            exact ⟨rfl, hA.1, hA.2.1, insName_sorted hA.2.2.1, fun y hy => (insName_mem hy).elim
              (fun e => e ▸ hu.name hs) (hA.2.2.2 y)⟩) (Nat.le_refl _) hk hk'
        · cases he
      | register a p =>
        dsimp only at he
        split at he
        · rename_i k' hk'
          cases List.mem_singleton.1 he
          have := onLex_ok (m₀ := 2 * i + 1) (fun A A' hlt hA e => by
            unfold enlist at e
            split at e
            · cases e
            · rename_i hr
              cases e
              exact ⟨rfl, hA.1, ⟨List.nodup_cons.2 ⟨hr, hA.2.1.1⟩, fun r hr => (List.mem_cons.1 hr).elim
                (fun e => by subst e; exact ⟨by have : 2 * A.pos + 1 < 2 * r + 1 := hlt; show A.pos < r; omega, h.1⟩) (hA.2.1.2 r)⟩, hA.2.2⟩) (Nat.le_refl _) h.2 hk'
          exact this.mono (by have := h.1; omega)
        · cases he

theorem first_ok : P.NodeOK W B P.first := goto_ok (j := 0) (Nat.zero_le _) (Nat.zero_le _) trivial

theorem frmOK_bounded (hB : Bounded B) : Bounded (P.FrmOK B) := by
  have h := ((Bounded.le P.size).image₂ (Bounded.nodup (Bounded.le P.size)) (fun (i : Nat) (l : List Nat) => (i, l))).image₂
    (((Bounded.nodup hB).image₂ Bounded.bool (fun (l : List Nat) (b : Bool) => (l, b))))
    (fun x y => (⟨x.1, x.2, y.1, y.2⟩ : Frm))
  exact h.mono fun A hA => ⟨(A.pos, A.acts), (A.binds, A.made), ⟨_, _, hA.1, ⟨hA.2.1.1, fun r hr => (hA.2.1.2 r hr).2⟩, rfl⟩,
    ⟨_, _, ⟨hA.2.2.1.imp Nat.ne_of_lt, hA.2.2.2⟩, trivial, rfl⟩, rfl⟩

theorem suffix_bounded {V : Type} (l : List V) : Bounded (· <:+ l) :=
  ((Bounded.le l.length).image l.drop).mono fun t h => by
    obtain ⟨u, rfl⟩ := h
    exact ⟨u.length, by simp, by simp⟩

theorem rest_bounded (hW : Bounded W) (hB : Bounded B) : Bounded (fun t => ∃ w A, P.Rest W B w A t) :=
  ((frmOK_bounded (P := P) hB).bind fun A => hW.option.bind fun w => suffix_bounded (P.agenda A w)).mono
    fun _ ⟨_, _, _, _, _, A, w, h₁, h₂, h₃⟩ => ⟨A, h₁, w, h₂, h₃⟩

/-- A continuation of a nested stack. -/
def KontOK (P : Skel) (W : Way → Prop) (B : Nat → Prop) : SKont → Prop
  | .seq i | .loop i | .block i => i ≤ P.size
  | .scope A => P.FrmOK B A
  | .closing w A r t => r ≤ P.size ∧ P.Rest W B w A t

theorem Nest.all : ∀ {k : List SKont} {m : Nat}, Nest P W B k m → ∀ κ ∈ k, KontOK P W B κ
  | [], _, _, _, h => by cases h
  | .seq i :: k, _, h, κ, hκ | .loop i :: k, _, h, κ, hκ | .block i :: k, _, h, κ, hκ =>
    (List.mem_cons.1 hκ).elim (fun e => e ▸ Nat.le_of_lt h.2.1) (h.2.2.all κ)
  | .scope A :: k, _, h, κ, hκ => (List.mem_cons.1 hκ).elim (fun e => e ▸ h.2.1) (h.2.2.all κ)
  | .closing w A r t :: k, _, h, κ, hκ => (List.mem_cons.1 hκ).elim (fun e => e ▸ ⟨h.2.2.1, h.2.2.2.1⟩) (h.2.2.2.2.all κ)

theorem kontOK_bounded (hW : Bounded W) (hB : Bounded B) : Bounded (KontOK P W B) := by
  have hp := Bounded.le P.size
  have hf := frmOK_bounded (P := P) hB
  refine ((hp.image SKont.seq).or ((hp.image SKont.loop).or ((hp.image SKont.block).or ((hf.image SKont.scope).or
    ((hW.option.image₂ hf (fun w (A : Frm) => (w, A))).image₂ (hp.image₂ (rest_bounded (P := P) hW hB) fun (r : Nat) t => (r, t))
      fun x y => SKont.closing x.1 x.2 y.1 y.2))))).mono fun κ h => ?_
  cases κ with
  | seq i => exact .inl ⟨i, h, rfl⟩
  | loop i => exact .inr (.inl ⟨i, h, rfl⟩)
  | block i => exact .inr (.inr (.inl ⟨i, h, rfl⟩))
  | scope A => exact .inr (.inr (.inr (.inl ⟨A, h, rfl⟩)))
  | closing w A r t =>
    exact .inr (.inr (.inr (.inr ⟨(w, A), (r, t), ⟨w, A, h.2.1, h.2.2.1, rfl⟩, ⟨r, t, h.1, ⟨w, A, h.2⟩, rfl⟩, rfl⟩)))

/-- **The static controls are finitely many** (B3.5.2). -/
theorem node_bounded (hW : Bounded W) (hB : Bounded B) : Bounded (P.NodeOK W B) := by
  have hp := Bounded.le P.size
  have hk : Bounded fun k : List SKont => ∃ m, m ≤ 2 * P.size + 2 ∧ Nest P W B k m :=
    ((kontOK_bounded (P := P) hW hB).list (2 * P.size + 2)).mono fun k ⟨m, hm, h⟩ =>
      ⟨Nat.le_trans h.length_le hm, h.all⟩
  have hc : Bounded fun c : SCur => c = .done ∨ (∃ i, i ≤ P.size ∧ c = .run i) ∨ (∃ i, i ≤ P.size ∧ c = .opening i) ∨
      (∃ i, i ≤ P.size ∧ c = .launch i) ∨ (∃ w, W w ∧ c = .leave w) ∨ ∃ x t, (∃ (w : Option Way) (A : Frm), (∀ v ∈ w, W v) ∧
        P.FrmOK B A ∧ x = (w, A)) ∧ (∃ w A, P.Rest W B w A t) ∧ c = .close x.1 x.2 t :=
    (Bounded.of_mem [SCur.done] |>.mono fun _ h => List.mem_singleton.2 h).or <| (hp.image SCur.run).or <|
      (hp.image SCur.opening).or <| (hp.image SCur.launch).or <| (hW.image SCur.leave).or <|
        (hW.option.image₂ (frmOK_bounded (P := P) hB) fun w A => (w, A)).image₂ (rest_bounded (P := P) hW hB)
          fun x t => SCur.close x.1 x.2 t
  refine (hc.image₂ hk Node.mk).mono fun ⟨c, k⟩ h => ⟨c, k, ?_, ?_, rfl⟩
  · cases c with
    | done => exact .inl rfl
    | run i => exact .inr (.inl ⟨i, h.1, rfl⟩)
    | opening i => exact .inr (.inr (.inl ⟨i, h.1, rfl⟩))
    | launch i => exact .inr (.inr (.inr (.inl ⟨i, h.1, rfl⟩)))
    | leave w => exact .inr (.inr (.inr (.inr (.inl ⟨w, h.1, rfl⟩))))
    | close w A t => exact .inr (.inr (.inr (.inr (.inr ⟨(w, A), t, ⟨w, A, h.1.1, h.1.2.1, rfl⟩, ⟨w, A, h.1⟩, rfl⟩))))
  · cases c with
    | done => exact ⟨_, Nat.le_refl _, h⟩
    | run i | opening i | launch i => exact ⟨_, by have := h.1; omega, h.2⟩
    | leave w => exact ⟨_, Nat.le_refl _, h.2⟩
    | close w A t => exact ⟨_, by have := h.1.2.1.1; omega, h.2⟩

/-- The nodes that the edges reach from the start of a plan. -/
theorem reached_bounded (P : Skel) : Bounded (Reach (fun n => (P.succ n).map (·.2)) P.first) := by
  obtain ⟨W, B, F, hu, hW, hB, -⟩ := uses_bounded P
  refine (node_bounded (P := P) hW hB).mono fun n h => ?_
  induction h with
  | start => exact first_ok
  | step _ hm ih => obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact succ_ok hu ih e he

end Skel

end Ern.ControlFlow
