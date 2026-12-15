import Ern.ControlFlow.B3.Props

/-!
# B3 — the solution read by designation, and the order of a cohort

Statements of block B3 of the control flow design text, sections B3.5.4 to B3.5.6. The design text
is not normative; the frozen specifications prevail.

* `Ctx.res_solution`: the demands and suspended-route facts read by designation are the least
  solution of the joint equations.
* `Ctx.order_spec`: a successful cohort order is a permutation of the cohort respecting the
  precedence; a failure exhibits a part of the cohort where every request has a predecessor.
* `Ctx.ending_not_again`: a unit ended on an edge is not a candidate again after the target unless
  the target defines it.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3


/-- Erasing a member shortens a list by one and leaves a permutation of the rest. -/
theorem erase_mem_spec (u : Nat) :
    ∀ l : List Nat, u ∈ l → (l.erase u).length + 1 = l.length ∧ l.Perm (u :: l.erase u)
  | [], h => absurd h List.not_mem_nil
  | v :: l, h => by
    by_cases hv : v = u
    · subst hv
      rw [List.erase_cons_head]
      exact ⟨rfl, List.Perm.refl _⟩
    · rw [List.erase_cons_tail (by rw [beq_iff_eq]; exact hv)]
      have hl : u ∈ l := (List.mem_cons.mp h).resolve_left (fun e => hv e.symm)
      obtain ⟨h1, h2⟩ := erase_mem_spec u l hl
      refine ⟨by rw [List.length_cons, List.length_cons, h1], ?_⟩
      exact (List.Perm.cons v h2).trans (List.Perm.swap u v _)

namespace Ctx
variable (C : Ctx)

theorem maxRank_none (l : List Nat) : C.maxRank l = none ↔ l = [] := by
  induction l with
  | nil => simp [maxRank]
  | cons u us _ =>
    cases hm : C.maxRank us with
    | none => simp [maxRank, hm]
    | some v =>
      by_cases hg : C.rankGt u v = true <;> simp [maxRank, hm, hg]

theorem maxRank_mem : ∀ (l : List Nat) (u : Nat), C.maxRank l = some u → u ∈ l
  | [], _, h => by simp [maxRank] at h
  | v :: us, u, h => by
    simp only [maxRank] at h
    cases hm : C.maxRank us with
    | none => rw [hm] at h; cases h; simp
    | some w =>
      by_cases hg : C.rankGt v w = true
      · simp only [hm, hg, ↓reduceIte, Option.some.injEq] at h; subst h; simp
      · simp only [hm, hg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; exact List.mem_cons_of_mem _ (maxRank_mem us _ hm)

/-- **The order of a cohort respects the precedence** (B3.5.6): when it succeeds, the ordered
requests are a permutation of the cohort, and no request is ended after a request that it must
precede. -/
theorem orderF_ok (cl : List (Nat × BS)) :
    ∀ (f : Nat) (rem acc out : List Nat), rem.length ≤ f → C.orderF cl f rem acc = .ok out →
      ∃ σ, out = acc.reverse ++ σ ∧ σ.Perm rem ∧ σ.Pairwise (fun x y => prec cl y x = false)
  | 0, rem, acc, out, hf, h => by
    have : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)
    subst this
    simp only [orderF, Except.ok.injEq] at h
    exact ⟨[], by simp [h], List.Perm.refl _, List.Pairwise.nil⟩
  | f + 1, rem, acc, out, hf, h => by
    unfold orderF at h
    by_cases hr : rem = []
    · subst hr
      simp only [↓reduceIte, Except.ok.injEq] at h
      exact ⟨[], by simp [← h], List.Perm.refl _, List.Pairwise.nil⟩
    · simp only [hr, ↓reduceIte] at h
      cases hm : C.maxRank (rem.filter fun b => !rem.any fun a => prec cl a b) with
      | none => rw [hm] at h; cases h
      | some u =>
        rw [hm] at h
        have hu := C.maxRank_mem _ u hm
        rw [List.mem_filter] at hu
        obtain ⟨hur, hfree⟩ := hu
        obtain ⟨hel, hep⟩ := erase_mem_spec u rem hur
        have hlen : (rem.erase u).length ≤ f := by omega
        obtain ⟨σ, ho, hp, hpw⟩ := orderF_ok cl f (rem.erase u) (u :: acc) out hlen h
        refine ⟨u :: σ, by simp [ho], ?_, ?_⟩
        · exact (List.Perm.cons u hp).trans hep.symm
        · refine List.Pairwise.cons ?_ hpw
          intro y hy
          have hy' : y ∈ rem := List.mem_of_mem_erase (hp.subset hy)
          simp only [Bool.not_eq_true', List.any_eq_false] at hfree
          simpa using hfree y hy'

/-- **A cohort is refused only on a cycle of its precedence** (B3.5.6): the requests left when
the order fails are a nonempty part of the cohort in which each one must be preceded by another. -/
theorem orderF_error (cl : List (Nat × BS)) :
    ∀ (f : Nat) (rem acc e : List Nat), C.orderF cl f rem acc = .error e →
      e ≠ [] ∧ e ⊆ rem ∧ ∀ b ∈ e, ∃ a ∈ e, prec cl a b = true
  | 0, rem, acc, e, h => by simp [orderF] at h
  | f + 1, rem, acc, e, h => by
    unfold orderF at h
    by_cases hr : rem = []
    · subst hr; simp at h
    · simp only [hr, ↓reduceIte] at h
      cases hm : C.maxRank (rem.filter fun b => !rem.any fun a => prec cl a b) with
      | none =>
        rw [hm] at h
        cases h
        rw [C.maxRank_none] at hm
        refine ⟨hr, fun x hx => hx, fun b hb => ?_⟩
        have hnot : b ∉ rem.filter fun b => !rem.any fun a => prec cl a b := by
          rw [hm]; exact List.not_mem_nil
        rw [List.mem_filter] at hnot
        have hany : rem.any (fun a => prec cl a b) = true := by
          cases hc : rem.any (fun a => prec cl a b)
          · exact absurd ⟨hb, by rw [hc]; rfl⟩ hnot
          · rfl
        exact List.any_eq_true.mp hany
      | some u =>
        rw [hm] at h
        obtain ⟨h1, h2, h3⟩ := orderF_error cl f (rem.erase u) (u :: acc) e h
        exact ⟨h1, fun x hx => List.mem_of_mem_erase (h2 hx), h3⟩

/-- The node tables of a designation context generate sets of units. -/
theorem eqs_WF : C.eqs.WF := by
  intro t ht
  simp only [eqs, tab, List.mem_map, List.mem_range] at ht
  obtain ⟨n, _, rfl⟩ := ht
  unfold nt
  split <;> simp [BS.length_ofList, BS.none, eqs]

/-- **The designation reads a solution of the joint equations** (B3.5.4): the computed demands and
suspended-route facts are a fixed point, below every solution. -/
theorem res_solution :
    C.eqs.round (C.res.Lv, C.res.Sp) = (C.res.Lv, C.res.Sp) ∧
    ∀ st, SLe (C.eqs.round st) st → SLe (C.res.Lv, C.res.Sp) st :=
  ⟨C.eqs.solve_fixed C.eqs_WF, fun st h => C.eqs.solve_least st h⟩

/-- **The demands of a node are covered by its demand set** (B3.5.4, B3.5.5): on a reachable node,
every unit it requires (uses and lifetime demands) is live before it in the solution read by
designation. -/
theorem uses_covered (n u : Nat) (hr : (C.res.E.nd n).reach = true)
    (hu : (C.res.E.nd n).gen.mem u = true) : (C.res.Lv.getD n (BS.none C.nU)).mem u = true := by
  have hfix : (C.eqs.round (C.res.Lv, C.res.Sp)).1 = C.res.Lv := congrArg Prod.fst C.res_solution.1
  have hn : n < C.eqs.T.length := by
    by_cases h : n < C.eqs.T.length
    · exact h
    · exfalso
      have : C.eqs.nd n = NT.empty := by
        simp only [Eqs.nd, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt h), Option.getD_none]
      have hr' : (C.eqs.nd n).reach = true := hr
      rw [this] at hr'
      exact absurd hr' (by decide)
  rw [← hfix]
  simp only [Eqs.round, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
    Option.map_some, Option.getD_some]
  have hr' : (C.eqs.nd n).reach = true := hr
  simp only [Eqs.liveIn, hr', ↓reduceIte]
  exact close_ext _ _ _ u (by rw [BS.mem_or]; simp only [Bool.or_eq_true]; exact Or.inl hu)

/-- A cohort lists each unit once. -/
theorem cohort_nodup (R : Res) (n k : Nat) : (C.cohort R n k).Nodup := by
  unfold cohort ending
  split
  · exact (List.nodup_range.filter _).filter _
  · exact List.nodup_nil

/-- **The order of a cohort** (B3.5.6): a successful order is a permutation of the cohort that
respects the precedence; a failure leaves a nonempty part of the cohort in which each request must
be preceded by another. -/
theorem order_spec (R : Res) (n k : Nat) :
    (∀ out, C.order R n k = .ok out → out.Perm (C.cohort R n k) ∧
      out.Pairwise (fun x y => prec ((C.cohort R n k).map fun a => (a, C.reachFrom R n a)) y x
        = false)) ∧
    (∀ e, C.order R n k = .error e → e ≠ [] ∧ e ⊆ C.cohort R n k ∧
      ∀ b ∈ e, ∃ a ∈ e, prec ((C.cohort R n k).map fun a => (a, C.reachFrom R n a)) a b = true) := by
  refine ⟨fun out h => ?_, fun e h => C.orderF_error _ _ _ _ _ h⟩
  obtain ⟨σ, ho, hp, hpw⟩ := C.orderF_ok _ _ _ [] out (Nat.le_refl _) h
  simp only [List.reverse_nil, List.nil_append] at ho
  subst ho
  exact ⟨hp, hpw⟩

/-- **No unit is ended twice on an edge** (B3.5.5, B3.5.6): the ordered ends of a cohort are
distinct. -/
theorem order_nodup (R : Res) (n k : Nat) (out : List Nat) (h : C.order R n k = .ok out) :
    out.Nodup :=
  ((C.order_spec R n k).1 out h).1.nodup_iff.mpr (C.cohort_nodup R n k)

/-- **An individual end is not designated twice along an edge** (B3.5.5): a unit ended on an edge
of a reachable node is not a candidate for an end after the target node unless that node defines
it again. -/
theorem ending_not_again (n k m k' u : Nat) (hr : (C.res.E.nd n).reach = true)
    (he : (C.res.E.nd n).edges.getD k none = some m) (hu : u ∈ C.ending C.res n k)
    (hu' : u ∈ C.ending C.res m k') : (C.defs m).contains u = true := by
  simp only [ending, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hu hu'
  rcases hu'.2.1.1 with hl | hd
  · exfalso
    have hin : (lE C.res n k).mem u = true := by
      simp only [lE, he, Eqs.edgeL, hr, ↓reduceIte]
      exact close_ext _ _ _ u hl
    rw [hin] at hu
    exact absurd hu.2.1.2 (by simp)
  · exact hd

end Ctx

end Ern.ControlFlow.B3
