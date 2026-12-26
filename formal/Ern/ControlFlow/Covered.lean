import Ern.ControlFlow.Designated

/-!
# What the frontiers guarantee on the flow (B3.5.4, B3.5.5)

* `Runs`: a path of the flow that follows a role by its correspondences;
* `Decls.Ends.unused`: after its individual end, a role is no operand and no support of anything on any path;
* `Decls.Ends.first`: the individual end is at the first frontier: the role is required at every earlier point;
* `Decls.Ends.once`: on a path that keeps it, it has no second individual end;
* `Decls.corr_inj`: the correspondence of an O4 is injective on the parts of its source;
* `carry_injective`: two distinct roles keep distinct names along an edge, apart from the instances of one site and from
  the two occurrences of one unit, which the formation refuses.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Γ : Decls} {P : Skel}

/-- A path of the flow along which the role `r` at `v` becomes `r'` at `v'` (B3.5.4). -/
inductive Runs (Γ : Decls) (P : Skel) (v : Spot) (r : Role) : Spot → Role → Prop where
  | refl : Runs Γ P v r v r
  | step {u : Spot} {x y : Role} {e : Issue × Node} : Runs Γ P v r u x → e ∈ P.succ u.1 → (x, y) ∈ (Γ.link P u e).map →
      Runs Γ P v r (Γ.link P u e).dst y

theorem Runs.reached {v v' : Spot} {r r' : Role} (h : Runs Γ P v r v' r') (hv : Γ.Reached P v) : Γ.Reached P v' := by
  induction h with
  | refl => exact hv
  | step _ he _ ih => exact .step ih (List.mem_map.2 ⟨_, he, rfl⟩)

/-- A role that nothing requires is not required later on any path that keeps it (B3.5.4). -/
theorem Runs.not_needed {v v' : Spot} {r r' : Role} (h : Runs Γ P v r v' r') (hv : Γ.Reached P v)
    (hn : ¬ Γ.Needed P v r) : ¬ Γ.Needed P v' r' := by
  induction h with
  | refl => exact hn
  | step hr he hp ih => exact fun hy => ih (.back (hr.reached hv) (List.mem_map.2 ⟨_, he, rfl⟩) hp hy)

theorem Decls.Edge.dst {e : Option (Spot × (Issue × Node))} (h : Γ.Edge P e) : Γ.Reached P (Γ.linkOf P e).dst := by
  rcases e with _ | ⟨v, e⟩
  · exact .start
  · exact .step h.1 (List.mem_map.2 ⟨e, h.2, rfl⟩)

/-- **The demands cover the plan** (B3.5.3, B3.5.4): after an individual end, no action exercises the role, nothing that
survives needs it, and no required role leans on it, on any path. -/
theorem Decls.Ends.unused {e : Option (Spot × (Issue × Node))} {r : Role} (h : Γ.Ends P e r) (he : Γ.Edge P e)
    {v : Spot} {r' : Role} (hr : Runs Γ P (Γ.linkOf P e).dst r v r') :
    r' ∉ Γ.uses P v.1 v.2 ∧ r' ∉ Γ.persist P v.2 ∧ ∀ x, Γ.Needed P v x → (x, r') ∉ Γ.sups P v.2 := by
  have hn := hr.not_needed he.dst h.1.2.2.1
  have hv := hr.reached he.dst
  exact ⟨fun hu => hn (.need hv (List.mem_append_left _ hu)), fun hu => hn (.need hv (List.mem_append_right _ hu)),
    fun x hx hs => hn (.sup hx hs)⟩

/-! ## Injectivity of the correspondences (B3.2.1) -/

theorem Ref.age_inj {i : Nat} {a b : Ref} (h : a.age i = b.age i) : a = b ∨ (a.age i).old = true := by
  by_cases ha : a.site = i
  · exact .inr (by simp [Ref.age, ha])
  · by_cases hb : b.site = i
    · refine absurd ?_ ha
      have := congrArg Ref.site h
      simp [Ref.age, ha, hb] at this
    · exact .inl (by simpa [Ref.age, ha, hb] using h)

theorem Ref.age_site {i : Nat} {a : Ref} (h : (a.age i).site = i) : (a.age i).old = true := by
  by_cases ha : a.site = i
  · simp [Ref.age, ha]
  · simp [Ref.age, ha] at h

theorem Decls.gather_inj {i : Nat} {xs : List Nat} {s : Sym} {a b : Ref} (h : Decls.gather i xs s a = Decls.gather i xs s b) :
    a = b ∨ (Decls.gather i xs s a).old = true := by
  unfold Decls.gather at *
  split at h <;> rename_i k ha <;> split at h <;> rename_i k' hb
  · obtain rfl : k = k' := by injection h
    obtain ⟨hk, h₁, -⟩ := List.findIdx?_eq_some_iff_getElem.1 ha
    obtain ⟨_, h₂, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hb
    left
    cases hc : s.desig (.var xs[k]) with
    | none => simp [hc] at h₁
    | some t =>
      simp only [hc, decide_eq_true_eq] at h₁ h₂
      exact h₁.symm.trans h₂
  · have := Ref.age_site (i := i + 1) (a := b) (by rw [← h])
    rw [← h] at this
    cases this
  · have := Ref.age_site (i := i + 1) (a := a) (by rw [h])
    rw [h] at this
    cases this
  · exact Ref.age_inj h

theorem pick_isSome {K A : Type} [DecidableEq K] {l : List (K × A)} {k : K} {a : A} (h : (k, a) ∈ l) :
    (pick l k).isSome := by
  unfold pick
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨_, h, decide_eq_true rfl⟩

theorem Decls.parent_lt {p q : Ref} (h : Γ.parent P p = some q) : q.ix < p.ix := by
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i hj; cases h; exact hj
  · cases h

theorem Decls.mem_kids {p q : Ref} (h : q ∈ Γ.kids P p) : Γ.parent P q = some p :=
  of_decide_eq_true (List.mem_filter.1 h).2

theorem Decls.kids_nodup (p : Ref) : (Γ.kids P p).Nodup := by
  refine List.Nodup.sublist List.filter_sublist ?_
  exact List.Pairwise.map _ (fun a b h e => h (congrArg Ref.ix e)) List.nodup_range

theorem Decls.corr_go {src dst : Ref} : ∀ {n : Nat} {r u : Ref}, Decls.corr.go Γ P src dst n r = some u →
    dst.ix ≤ u.ix ∧ (r ≠ src → dst.ix < u.ix)
  | n + 1, r, u, h => by
    simp only [Decls.corr.go] at h
    split at h
    · rename_i hr; cases h; exact ⟨Nat.le_refl _, fun hn => absurd hr hn⟩
    · obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q', hq', h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.1 h
      have h₁ := Decls.parent_lt (Decls.mem_kids (List.mem_of_getElem? h))
      have h₂ := (Decls.corr_go hq').1
      exact ⟨by omega, fun _ => by omega⟩

theorem Decls.corr_go_inj {src dst : Ref} : ∀ {n m : Nat} {r r' u : Ref}, Decls.corr.go Γ P src dst n r = some u →
    Decls.corr.go Γ P src dst m r' = some u → r = r'
  | n + 1, m + 1, r, r', u, h, h' => by
    have g := Decls.corr_go h
    have g' := Decls.corr_go h'
    simp only [Decls.corr.go] at h h'
    split at h <;> rename_i hr <;> split at h' <;> rename_i hr'
    · exact hr.trans hr'.symm
    · cases h; exact absurd (g'.2 hr') (Nat.lt_irrefl _)
    · cases h'; exact absurd (g.2 hr) (Nat.lt_irrefl _)
    · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, hk, hu⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q', hq', h'⟩ := Option.bind_eq_some_iff.1 h'
      obtain ⟨p', hp', h'⟩ := Option.bind_eq_some_iff.1 h'
      obtain ⟨k', hk', hu'⟩ := Option.bind_eq_some_iff.1 h'
      obtain rfl : p = p' := Option.some.inj
        ((Decls.mem_kids (List.mem_of_getElem? hu)).symm.trans (Decls.mem_kids (List.mem_of_getElem? hu')))
      obtain rfl : q = q' := Decls.corr_go_inj hp hp'
      obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.1 hu'
      obtain rfl : k = k' := (Decls.kids_nodup p).getElem_inj.1 (e₁.trans e₂.symm)
      obtain ⟨_, a, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
      obtain ⟨_, b, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hk'
      exact (of_decide_eq_true a).symm.trans (of_decide_eq_true b)

/-- The correspondence of an O4 is injective on the parts of the source (S1 §63.2). -/
theorem Decls.corr_inj {src dst r r' u : Ref} (h : Γ.corr P src dst r = some u) (h' : Γ.corr P src dst r' = some u) :
    r = r' := Decls.corr_go_inj h h'

theorem Role.rename_inj {f g : Ref → Ref} (hf : ∀ a b, f a = f b → a = b ∨ (f a).old = true)
    (hg : ∀ a b, g a = g b → a = b ∨ (g a).old = true) {r r' : Role} (h : r.rename f g = r'.rename f g) :
    r = r' ∨ (r.rename f g).old = true := by
  cases r <;> cases r' <;> simp only [Role.rename, Role.aut.injEq, Role.val.injEq, reduceCtorEq] at h
  · exact (hf _ _ h).imp (congrArg _) id
  · exact (hg _ _ h).imp (congrArg _) id

theorem mem_link {v : Spot} {e : Issue × Node} {r x : Role} (h : (r, x) ∈ (Γ.link P v e).map) :
    r ∈ v.2.roles ∧ Γ.carry P v.1 e.1 v.2 r = some x ∧ (Γ.link P v e).dst.2.Present x := by
  obtain ⟨r', hr, h⟩ := List.mem_filterMap.1 h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i hp; cases h; exact ⟨hr, hy, hp⟩
  · cases h

/-- Distinct roles keep distinct names along an edge (B3.2.1, B3.5.4). The exceptions are the instances of one site, which
share an `old` name, and the two occurrences that an O4 would put on one unit. -/
theorem carry_injective {v : Spot} {e : Issue × Node} {r r' x : Role} (h : (r, x) ∈ (Γ.link P v e).map)
    (h' : (r', x) ∈ (Γ.link P v e).map) : r = r' ∨ x.old = true ∨ ∃ i, Γ.Collides P v.1 v.2 i := by
  obtain ⟨hm, hc, hp⟩ := mem_link h
  obtain ⟨hm', hc', -⟩ := mem_link h'
  have ren : ∀ f g : Ref → Ref, (∀ a b, f a = f b → a = b ∨ (f a).old = true) →
      (∀ a b, g a = g b → a = b ∨ (g a).old = true) → r.rename f g = x → r'.rename f g = x →
      r = r' ∨ x.old = true ∨ ∃ i, Γ.Collides P v.1 v.2 i := fun f g hf hg e₁ e₂ =>
    (Role.rename_inj hf hg (e₁.trans e₂.symm)).imp id fun h => .inl (e₁ ▸ h)
  have hid : ∀ a b : Ref, id a = id b → a = b ∨ (id a).old = true := fun _ _ h => .inl h
  have hage : ∀ i, ∀ a b : Ref, a.age i = b.age i → a = b ∨ (a.age i).old = true := fun _ _ _ h => Ref.age_inj h
  have harr : ∀ j t, ∀ a b : Ref, Γ.arrive j t a = Γ.arrive j t b → a = b ∨ (Γ.arrive j t a).old = true := by
    intro j t a b h
    unfold Decls.arrive at *
    split
    · rename_i hc; simp only [hc, ite_true] at h; exact .inl h
    · rename_i hc; simp only [hc] at h; exact Decls.gather_inj h
  have hsame : ∀ {r y : Role}, some r = some y → r = y := fun h => by injection h
  have hjoin : ∀ {m : Option Nat} {t : Sym}, some (m.elim r fun j => r.rename (Γ.arrive j t) id) = some x →
      some (m.elim r' fun j => r'.rename (Γ.arrive j t) id) = some x →
      r = r' ∨ x.old = true ∨ ∃ i, Γ.Collides P v.1 v.2 i := by
    intro m t h₁ h₂
    cases m with
    | none => exact .inl ((hsame h₁).trans (hsame h₂).symm)
    | some j => exact ren _ _ (harr j t) hid (hsame h₁) (hsame h₂)
  have hkept : ∀ {c c' : Prop} [Decidable c] [Decidable c'], (if c then some r else none) = some x →
      (if c' then some r' else none) = some x → r = r' ∨ x.old = true ∨ ∃ i, Γ.Collides P v.1 v.2 i := by
    intro c c' _ _ h₁ h₂
    exact .inl ((Option.ite_none_right_eq_some.1 h₁).2 |> hsame |>.trans (hsame (Option.ite_none_right_eq_some.1 h₂).2).symm)
  have hself : some r = some x → some r' = some x → r = r' ∨ x.old = true ∨ ∃ i, Γ.Collides P v.1 v.2 i :=
    fun h₁ h₂ => .inl ((hsame h₁).trans (hsame h₂).symm)
  cases hn : v.1.cur with
  | done | leave w | launch i => simp only [Decls.carry, hn] at hc hc'; exact hjoin hc hc'
  | opening i =>
    simp only [Decls.carry, hn] at hc hc'
    cases hu : (P.declAt i).bind (·.unit) with
    | none => simp only [hu] at hc hc'; exact hself hc hc'
    | some u =>
      simp only [hu] at hc hc'
      split at hc
      · rename_i hd; simp only [hd, ite_true] at hc'; exact ren _ _ (hage _) (hage _) (hsame hc) (hsame hc')
      · rename_i hd; simp only [hd] at hc'; exact hself hc hc'
  | close w A t =>
    rcases t with _ | ⟨a | a, t⟩
    · simp only [Decls.carry, hn] at hc hc'
      split at hc
      · rename_i hd; simp only [hd, ite_true] at hc'; exact hkept hc hc'
      · rename_i hd; simp only [hd] at hc'; exact hself hc hc'
    · simp only [Decls.carry, hn] at hc hc'; exact hkept hc hc'
    · simp only [Decls.carry, hn] at hc hc'; exact hjoin hc hc'
  | run i =>
    simp only [Decls.carry, hn] at hc hc'
    split at hc
    · rename_i o y p q hs
      simp only [hs] at hc'
      by_cases ha : e.1 = .alt
      · simp only [ha, ite_true] at hc hc'; exact hself hc hc'
      · simp only [ha, ite_false] at hc hc'
        have hder : ∀ d : Opd, (if (v.2.desig d).isSome then some (r.rename (Ref.age (i + 1)) (Ref.age (i + 1))) else some r) = some x →
            (if (v.2.desig d).isSome then some (r'.rename (Ref.age (i + 1)) (Ref.age (i + 1))) else some r') = some x →
            r = r' ∨ x.old = true ∨ ∃ i, Γ.Collides P v.1 v.2 i := by
          intro d h₁ h₂
          split at h₁
          · rename_i hd; simp only [hd, ite_true] at h₂; exact ren _ _ (hage _) (hage _) (hsame h₁) (hsame h₂)
          · rename_i hd; simp only [hd] at h₂; exact hself h₁ h₂
        cases o with
        | derive d | split d rs => exact hder d hc hc'
        | transfer o d =>
          simp only at hc hc'
          split at hc
          · rename_i a p' b q' ho hd
            simp only [ho, hd] at hc'
            rcases r with a | u <;> rcases r' with a' | u'
            · exact hself hc hc'
            · simp only at hc hc'
              cases hc
              split at hc' <;> try split at hc'
              all_goals cases hc'
            · simp only at hc hc'
              cases hc'
              split at hc <;> try split at hc
              all_goals cases hc
            · simp only at hc hc'
              split at hc
              · rename_i w hw
                split at hc
                · split at hc'
                  · rename_i w' hw'
                    split at hc'
                    · cases hc
                      cases hc'
                      have hocc : ∀ {u}, Role.val u ∈ v.2.roles → ∃ k, (u, k) ∈ v.2.occ := by
                        intro u h
                        rcases List.mem_append.1 h with h | h
                        · obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
                        · obtain ⟨⟨_, k⟩, h₀, e⟩ := List.mem_map.1 h; cases e; exact ⟨k, h₀⟩
                      obtain ⟨k, hk⟩ := hocc hm
                      obtain ⟨k', hk'⟩ := hocc hm'
                      have col : ∀ {u u' k k'}, (u, k) ∈ v.2.occ → (u', k') ∈ v.2.occ → Γ.Part P u p' →
                          Γ.carried P p' q' u = some u' → ∃ i, Γ.Collides P v.1 v.2 i := by
                        intro u u' k k' h₁ h₂ hu hw
                        refine ⟨i, hn, ?_⟩
                        simp only [hs, ho, hd]
                        exact ⟨_, h₁, hu, _, hw, pick_isSome h₂⟩
                      by_cases hu : Γ.Part P u p' <;> by_cases hu' : Γ.Part P u' p'
                      · have hv : ∀ {u}, Γ.Part P u p' → Γ.carried P p' q' u = some w →
                            Γ.corr P p' q' u = some w ∨ u = w := by
                          intro u hu h
                          simp only [Decls.carried, Decls.moved, hu, ite_true] at h
                          split at h
                          · cases hcu : Γ.corr P p' q' u with
                            | none => rw [hcu] at h; right; cases h; rfl
                            | some y => rw [hcu] at h; left; cases h; rfl
                          · cases h
                        rcases hv hu hw with h₁ | rfl
                        · rcases hv hu' hw' with h₂ | rfl
                          · exact .inl (Decls.corr_inj h₁ h₂ ▸ rfl)
                          · exact .inr (.inr (col hk hk' hu hw))
                        · exact .inr (.inr (col hk' hk hu' hw'))
                      · have : u' = w := by simpa [Decls.carried, hu'] using hw'
                        exact .inr (.inr (col hk (this ▸ hk') hu hw))
                      · have : u = w := by simpa [Decls.carried, hu] using hw
                        exact .inr (.inr (col hk' (this ▸ hk) hu' hw'))
                      · left
                        have h₁ : u = w := by simpa [Decls.carried, hu] using hw
                        have h₂ : u' = w := by simpa [Decls.carried, hu'] using hw'
                        rw [h₁, h₂]
                    · cases hc'
                  · cases hc'
                · cases hc
              · cases hc
          · rename_i hno
            split at hc'
            · rename_i ho hd; exact absurd hd (hno _ _ _ _ ho)
            · exact hself hc hc'
        | _ => exact hkept hc hc'
    · rename_i hs
      split at hc'
      · rename_i o y p q hs'; exact absurd hs' (hs o y p q)
      · exact hjoin hc hc'

/-- **The first frontier** (B3.5.5, steps 1 and 2): where a role that an edge keeps has its individual end, it was
required at every earlier point of its segment, in a plan without formation error. No earlier frontier was free. -/
theorem Decls.Ends.first (hc : ∀ c, ¬ Γ.Faulty P c) {v₀ v : Spot} {r₀ r r' : Role} (hv₀ : Γ.Reached P v₀)
    (hr : Runs Γ P v₀ r₀ v r) {x : Issue × Node} (hx : x ∈ P.succ v.1) (hm : (r, r') ∈ (Γ.link P v x).map)
    (h : Γ.Ends P (some (v, x)) r') : Γ.Needed P v₀ r₀ := by
  refine Classical.byContradiction fun hn => ?_
  have hn := hr.not_needed hv₀ hn
  have hv := hr.reached hv₀
  have hE : Γ.Edge P (some (v, x)) := ⟨hv, hx⟩
  rcases h.1.2.2.2 with hnew | ⟨⟨r₁, r₂⟩, hp, e, hb⟩
  · have := (List.mem_filter.1 hnew).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this.2 (List.mem_map.2 ⟨_, hm, rfl⟩)
  · obtain rfl : r₂ = r' := e
    rcases carry_injective hp hm with e | ho | ⟨i, hi⟩
    · exact hn (e ▸ hb)
    · exact hc (.multiple r₂) ⟨_, hE, ho, h.1.1, .inr h⟩
    · exact hc (.collision i) ⟨v, hv, hi⟩

/-- **One individual end** (B3.5.5, step 3): after the individual end of a role, a path that keeps the role has no second
one, in a plan without formation error. Only an operation that creates the role again opens a new segment. -/
theorem Decls.Ends.once (hc : ∀ c, ¬ Γ.Faulty P c) {e : Option (Spot × (Issue × Node))} {r : Role} (h : Γ.Ends P e r)
    (he : Γ.Edge P e) {v : Spot} {r' : Role} (hr : Runs Γ P (Γ.linkOf P e).dst r v r') {x : Issue × Node}
    (hx : x ∈ P.succ v.1) {r'' : Role} (hm : (r', r'') ∈ (Γ.link P v x).map) : ¬ Γ.Ends P (some (v, x)) r'' :=
  fun h' => h.1.2.2.1 (h'.first hc he.dst hr hx hm)

end Ern.ControlFlow
