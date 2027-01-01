import Ern.ControlFlow.Designate

/-!
# The designation agrees with its rule (B3.1.1, B3.5.4–B3.5.7)

* `exploreFlow_spec`: the explored flow is `Flow0`, and its table is the least solution of the demands;
* `Queue.unique`, `Queue.exists_iff`: a cohort has one order, and it has none exactly when its precedences have a cycle;
* `placement_ok`, `placement_error`: the computation returns the ends of the relation `Decls.Places`, or a cause that
  holds; `designate_iff` and `designated_unique`: one of the two holds, and never both;
* `designated_skel`: the contracts of a plan have no part in it;
* `erase_designated`: the designated plan without the inserted ends is the base plan.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Finite orders -/

theorem Rank.lt_irrefl (a : Rank) : Rank.lt a a = false := by simp [Rank.lt]

theorem Rank.lt_trans {a b c : Rank} (h₁ : Rank.lt a b = true) (h₂ : Rank.lt b c = true) : Rank.lt a c = true := by
  simp only [Rank.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem Rank.lt_total {a b : Rank} (h : a ≠ b) : Rank.lt a b = true ∨ Rank.lt b a = true := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  simp only [Rank.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.mk.injEq] at *
  omega

theorem Role.proj_inj {a b : Role} (h : a.proj = b.proj) : a = b := by
  rcases a with ⟨s, i, o⟩ | ⟨s, i, o⟩ <;> rcases b with ⟨s', i', o'⟩ | ⟨s', i', o'⟩ <;>
    simp only [Role.proj, Prod.mk.injEq] at h <;> try omega
  all_goals
    obtain ⟨-, rfl, rfl, h⟩ := h
    cases o <;> cases o' <;> simp_all [Bool.toNat]

/-- A strict total order, as a Boolean relation. -/
structure Strict {A : Type} (lt : A → A → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true
  total : ∀ {a b}, a ≠ b → lt a b = true ∨ lt b a = true

theorem Sym.later_strict (s : Sym) : Strict s.later where
  irrefl a := by simp [Sym.later, Rank.lt_irrefl]
  trans {a b c} h₁ h₂ := by
    simp only [Sym.later, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
    rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact .inl (Rank.lt_trans h₂ h₁)
    · exact .inl (e₂ ▸ h₁)
    · exact .inl (e₁ ▸ h₂)
    · exact .inr ⟨e₁.trans e₂, Rank.lt_trans h₂ h₁⟩
  total {a b} h := by
    simp only [Sym.later, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hr : s.rank a = s.rank b
    · rcases Rank.lt_total (fun e => h (Role.proj_inj e)) with hp | hp
      · exact .inr (.inr ⟨hr.symm, hp⟩)
      · exact .inl (.inr ⟨hr, hp⟩)
    · rcases Rank.lt_total hr with hp | hp
      · exact .inr (.inl hp)
      · exact .inl (.inl hp)

/-- A nonempty list has a first element for a strict order. -/
theorem exists_first {A : Type} {lt : A → A → Bool} (hi : ∀ a, lt a a = false)
    (ht : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true) :
    ∀ {l : List A}, l ≠ [] → ∃ m ∈ l, ∀ a ∈ l, lt a m = false
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton.2 rfl, fun b hb => by rw [List.mem_singleton.1 hb]; exact hi a⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hl⟩ := exists_first hi ht (l := b :: l) (by simp)
    cases hc : lt a m with
    | false => exact ⟨m, List.mem_cons_of_mem _ hm, fun c hcm => by
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact hc
        · exact hl c hcm⟩
    | true => exact ⟨a, List.mem_cons_self .., fun c hcm => by
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact hi _
        · cases hca : lt c a with
          | false => rfl
          | true => rw [← hl c hcm, ht hca hc]⟩

/-- The first element is unique. -/
theorem Strict.first_unique {A : Type} {lt : A → A → Bool} (h : Strict lt) {l : List A} {m m' : A} (hm : m ∈ l)
    (hm' : m' ∈ l) (h₁ : ∀ a ∈ l, lt a m = false) (h₂ : ∀ a ∈ l, lt a m' = false) : m = m' :=
  Classical.byContradiction fun e => by
    rcases h.total e with hl | hl
    · rw [h₂ m hm] at hl; cases hl
    · rw [h₁ m' hm'] at hl; cases hl

/-! ## The order of a cohort (B3.5.6) -/

section
variable {before : Role → Role → Prop} {later : Role → Role → Bool}

/-- One set of requests has one order: neither the paths nor the order of the exploration changes it. -/
theorem Queue.unique (hl : Strict later) {l q : List Role} (h : Queue before later l q) :
    ∀ {l' q' : List Role}, (∀ r, r ∈ l ↔ r ∈ l') → Queue before later l' q' → q = q' := by
  induction h with
  | nil =>
    intro l' q' he h'
    cases h' with
    | nil => rfl
    | cons hr _ _ _ => exact absurd ((he _).2 hr) (by simp)
  | @cons l q r hr hf hm hq ih =>
    intro l' q' he h'
    cases h' with
    | nil => exact absurd ((he _).1 hr) (by simp)
    | @cons _ q' r' hr' hf' hm' hq' =>
      have hfr : ∀ x, Free before l x ↔ Free before l' x := fun x => by unfold Free; simp only [he]
      have e : r = r' := Classical.byContradiction fun e => by
        rcases hl.total e with h | h
        · rw [hm' r ((he _).1 hr) ((hfr _).1 hf)] at h; cases h
        · rw [hm r' ((he _).2 hr') ((hfr _).2 hf')] at h; cases h
      subst e
      rw [ih (fun x => by simp only [List.mem_filter, he]) hq']

/-- The order has the requests, each once. -/
theorem Queue.mem {l q : List Role} (h : Queue before later l q) : (∀ r, r ∈ q ↔ r ∈ l) ∧ q.Nodup := by
  induction h with
  | nil => simp
  | @cons l q r hr hf hm hq ih =>
    refine ⟨fun x => ?_, List.nodup_cons.2 ⟨fun hx => ?_, ih.2⟩⟩
    · rw [List.mem_cons, ih.1, List.mem_filter]
      by_cases hx : x = r <;> simp [hx, hr]
    · simpa using List.mem_filter.1 ((ih.1 r).1 hx)

/-- The order respects the precedences. -/
theorem Queue.respects {l q : List Role} (h : Queue before later l q) :
    q.Pairwise fun a b => ¬ before b a := by
  induction h with
  | nil => exact .nil
  | @cons l q r hr hf hm hq ih =>
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
    obtain ⟨hxl, hxr⟩ := List.mem_filter.1 ((hq.mem.1 x).1 hx)
    exact hf x hxl (by simpa using hxr)

/-- A cohort without an order has a cycle, and a cycle has no order. -/
theorem Queue.exists_iff (hl : Strict later) (l : List Role) :
    (∃ q, Queue before later l q) ↔ ¬ Cyclic before (· ∈ l) := by
  constructor
  · rintro ⟨q, hq⟩ ⟨C, hC, hc⟩
    induction hq generalizing C with
    | nil =>
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil C hC
      exact absurd (hc r hr).1 (by simp)
    | @cons l q r hr hf hm hq ih =>
      have hn : r ∉ C := fun h => by
        obtain ⟨-, r', hr', hne, hb⟩ := hc r h
        exact hf r' (hc r' hr').1 hne hb
      exact ih C hC fun x hx => ⟨List.mem_filter.2 ⟨(hc x hx).1, by simpa using fun (e : x = r) => hn (e ▸ hx)⟩, (hc x hx).2⟩
  · intro hc
    generalize hn : l.length = n
    induction n using Nat.strongRecOn generalizing l with
    | _ n ih =>
      by_cases hl0 : l = []
      · subst hl0; exact ⟨[], .nil⟩
      · have hf : ∃ r ∈ l, Free before l r := Classical.byContradiction fun h => hc ⟨l, hl0, fun r hr => ⟨hr,
          Classical.byContradiction fun h₂ => h ⟨r, hr, fun r' h₁ hn hb => h₂ ⟨r', h₁, hn, hb⟩⟩⟩⟩
        classical
        obtain ⟨r, hr, hrf⟩ := hf
        obtain ⟨m, hm, hmax⟩ := exists_first hl.irrefl hl.trans (l := l.filter fun x => decide (Free before l x))
          (List.ne_nil_of_mem (List.mem_filter.2 ⟨hr, by simpa using hrf⟩))
        obtain ⟨hml, hmf⟩ := List.mem_filter.1 hm
        obtain ⟨q, hq⟩ := ih (l.filter (decide <| · ≠ m)).length (by
            rw [← hn]
            exact List.length_filter_lt_length_iff_exists.2 ⟨m, hml, by simp⟩) _ (fun ⟨C, hC, h⟩ => hc ⟨C, hC, fun x hx =>
              ⟨(List.mem_filter.1 (h x hx).1).1, (h x hx).2⟩⟩) rfl
        exact ⟨m :: q, .cons hml (by simpa using hmf) (fun r' h h' => hmax r' (List.mem_filter.2 ⟨h, by simpa using h'⟩)) hq⟩

end

/-- The computed order is that of the rule. -/
theorem lineup_sound {before later : Role → Role → Bool} : ∀ {n : Nat} {l q : List Role},
    lineup before later n l = some q → Queue (fun a b => before a b = true) later l q
  | _, [], q, h => by simp only [lineup, Option.some.injEq] at h; exact h ▸ .nil
  | 0, _ :: _, _, h => by cases h
  | n + 1, a :: l, q, h => by
    simp only [lineup] at h
    split at h
    · rename_i r hr
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      have hm := List.mem_filter.1 (List.mem_of_find?_eq_some hr)
      have hp := List.find?_some hr
      simp only [List.all_eq_true, Bool.not_eq_true'] at hp
      exact .cons hm.1 (by simpa using hm.2) (fun r' h h' => hp r' (List.mem_filter.2 ⟨h, by simpa using h'⟩)) (lineup_sound hq)
    · cases h

/-- The computation has an order when the rule has one, with a fuel of one unit for each request. -/
theorem lineup_complete {before later : Role → Role → Bool} (hl : Strict later) {l q : List Role}
    (h : Queue (fun a b => before a b = true) later l q) : ∀ {n : Nat}, l.length ≤ n → lineup before later n l = some q := by
  induction h with
  | nil => intro n _; cases n <;> rfl
  | @cons l q r hr hf hm hq ih =>
    intro n hn
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hr)
    obtain _ | n := n
    · simp at hn
    · have hr' : r ∈ (a :: l).filter fun r => decide (Free (fun a b => before a b = true) (a :: l) r) :=
        List.mem_filter.2 ⟨hr, by simpa using hf⟩
      have hp : ∀ x ∈ (a :: l).filter fun r => decide (Free (fun a b => before a b = true) (a :: l) r), later x r = false :=
        fun x hx => hm x (List.mem_filter.1 hx).1 (by simpa using (List.mem_filter.1 hx).2)
      simp only [lineup]
      split
      · rename_i r' h'
        have h₂ := List.find?_some h'
        simp only [List.all_eq_true, Bool.not_eq_true'] at h₂
        obtain rfl := hl.first_unique (List.mem_of_find?_eq_some h') hr' h₂ hp
        rw [ih (by
          have := List.length_filter_lt_length_iff_exists (p := (decide <| · ≠ r')).2 ⟨r', hr, by simp⟩
          omega)]
        rfl
      · rename_i h'
        have := List.find?_eq_none.1 h' r hr'
        simp only [List.all_eq_true, Bool.not_eq_true'] at this
        exact absurd hp this

/-! ## The explored flow (B3.5.2–B3.5.4) -/

variable {Γ : Decls} {P : Skel}

/-- The explored flow is `Flow0`, and its table is the least solution of the demands. -/
theorem exploreFlow_spec {n : Nat} {F : Explored} (h : exploreFlow Γ P n = some F) :
    (∀ v, v ∈ F.spots ↔ Γ.Reached P v) ∧ ∀ v, Γ.Reached P v →
      (∀ r, r ∈ (F.at' v).1 ↔ Γ.Needed P v r) ∧ ∀ c x, (c, x) ∈ (F.at' v).2 ↔ Γ.Arisen P v c x := by
  simp only [exploreFlow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨vs, hvs, T, hT, rfl⟩ := h
  have hs : ∀ v, v ∈ vs ↔ Γ.Reached P v := explore_iff hvs
  have hi : ∀ v, Γ.Reached P v → vs.idxOf v < vs.length := fun v hv => List.idxOf_lt_length_iff.2 ((hs v).2 hv)
  have hg : ∀ v, Γ.Reached P v → (vs.map (rowAt Γ P vs)).getD (vs.idxOf v) {} = rowAt Γ P vs v := fun v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hi v hv), List.getElem_idxOf]
    rfl
  have hd : ∀ v, Γ.Reached P v → ∀ e ∈ (Γ.sys P).links v, Γ.Reached P e.dst := by
    intro v hv e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact .step hv (List.mem_map.2 ⟨e', he', rfl⟩)
  have hx : ∀ w (hw : w < vs.length), vs.idxOf vs[w] = w := fun w hw =>
    (explore_nodup hvs .nil).idxOf_getElem w hw
  obtain ⟨hf₁, hf₂⟩ := least_image (S := Γ.sys P) (S' := sysOf (vs.map (rowAt Γ P vs))) (vs.idxOf ·)
    (fun u v hu hv e => by
      have h₁ := List.getElem_idxOf (hi u hu)
      have h₂ := List.getElem_idxOf (hi v hv)
      have e' : vs.idxOf u = vs.idxOf v := e
      simp only [e'] at h₁
      exact h₁.symm.trans h₂)
    (fun w => by
      simp only [sysOf, List.length_map]
      exact ⟨fun hw => ⟨vs[w], (hs _).1 (List.getElem_mem hw), hx w hw⟩, fun ⟨v, hv, e⟩ => e ▸ hi v hv⟩)
    hd (fun v hv => by simp only [sysOf, hg v hv]; rfl) (fun v hv => by simp only [sysOf, hg v hv]; rfl)
    (fun v hv => by simp only [sysOf, hg v hv]; rfl)
    (fun v hv => by simp only [sysOf, hg v hv, rowAt, Decls.sys, List.map_map]; rfl)
  exact ⟨hs, fun v hv => ⟨fun r => (solve_iff hT (.req (vs.idxOf v) r)).trans (hf₁ v r hv).symm,
    fun c x => (solve_iff hT (.arisen (vs.idxOf v) c x)).trans (hf₂ v c x hv).symm⟩⟩

/-! ## The edges and their requests (B3.5.5) -/

/-- An explored edge agrees with the flow: its demands are the least ones. -/
structure Arc.Fits (Γ : Decls) (P : Skel) (e : Arc) : Prop where
  edge : Γ.Edge P e.from?
  before : ∀ r, r ∈ e.before ↔ Γ.NeededBefore P e.from? r
  after : ∀ r, r ∈ e.after.1 ↔ Γ.Needed P (Γ.linkOf P e.from?).dst r
  arisen : ∀ c x, (c, x) ∈ e.after.2 ↔ Γ.Arisen P (Γ.linkOf P e.from?).dst c x

/-- The explored edges are those of the flow. -/
theorem steps_spec {n : Nat} {F : Explored} (h : exploreFlow Γ P n = some F) :
    (∀ e ∈ F.steps Γ P, e.Fits Γ P) ∧ ∀ e, Γ.Edge P e → ∃ a ∈ F.steps Γ P, a.from? = e := by
  obtain ⟨h₁, h₂⟩ := exploreFlow_spec h
  constructor
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · have hi : Γ.Reached P (Γ.init P) := .start
      exact ⟨trivial, fun r => ⟨fun h => (List.not_mem_nil h).elim, False.elim⟩, (h₂ _ hi).1, (h₂ _ hi).2⟩
    · obtain ⟨v, hv, he⟩ := List.mem_flatMap.1 he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      have hr := (h₁ v).1 hv
      have hd : Γ.Reached P (Γ.link P v e').dst := .step hr (List.mem_map.2 ⟨e', he', rfl⟩)
      exact ⟨⟨hr, he'⟩, (h₂ v hr).1, (h₂ _ hd).1, (h₂ _ hd).2⟩
  · rintro (_ | ⟨v, e⟩) he
    · exact ⟨_, List.mem_cons_self .., rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v, (h₁ v).2 he.1, List.mem_map.2 ⟨e, he.2, rfl⟩⟩), rfl⟩

theorem pick_mem {K A : Type} [DecidableEq K] {l : List (K × A)} {k : K} {a : A} (h : pick l k = some a) : (k, a) ∈ l := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  exact this ▸ List.mem_of_find?_eq_some hp

theorem Sym.Open.mem {s : Sym} {r : Role} (h : s.Open r) : r ∈ s.roles := by
  rcases r with a | u
  · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, pick_mem hy, rfl⟩)
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, pick_mem hy, rfl⟩)

theorem nodup_addAll {A : Type} [DecidableEq A] {xs row : List A} (h : row.Nodup) : (addAll xs row).Nodup := by
  induction xs generalizing row with
  | nil => exact h
  | cons x xs ih =>
    refine ih (row := if x ∈ row then row else x :: row) ?_
    split
    · exact h
    · rename_i hx; exact List.nodup_cons.2 ⟨hx, h⟩

theorem Arc.Fits.lapses {e : Arc} (h : e.Fits Γ P) (r : Role) :
    Lapses Γ P (· ∈ e.before) (· ∈ e.after.1) (Γ.linkOf P e.from?) r ↔
      Lapses Γ P (Γ.NeededBefore P e.from?) (Γ.Needed P (Γ.linkOf P e.from?).dst) (Γ.linkOf P e.from?) r := by
  simp only [Lapses, h.before, h.after]

/-- The computed requests are those of the rule, each once. -/
theorem Arc.Fits.cohort {e : Arc} (h : e.Fits Γ P) :
    (∀ r, r ∈ e.cohort Γ P ↔ Γ.Ends P e.from? r) ∧ (e.cohort Γ P).Nodup := by
  refine ⟨fun r => ?_, nodup_addAll .nil⟩
  have hd : ∀ r, r ∈ (Γ.linkOf P e.from?).dst.2.roles.filter (fun r => decide (Lapses Γ P (· ∈ e.before) (· ∈ e.after.1)
      (Γ.linkOf P e.from?) r)) ↔ Lapses Γ P (Γ.NeededBefore P e.from?) (Γ.Needed P (Γ.linkOf P e.from?).dst)
      (Γ.linkOf P e.from?) r := fun r => by
    rw [List.mem_filter, decide_eq_true_eq, h.lapses]
    exact ⟨And.right, fun hr => ⟨hr.1.mem, hr⟩⟩
  simp only [Arc.cohort, mem_addAll, List.not_mem_nil, or_false, Decls.Ends, Asked]
  rw [List.mem_filter, hd]
  refine and_congr_right fun _ => ?_
  rw [List.all_eq_true]
  constructor
  · intro ha u hu
    simpa using ha (.val u) ((hd _).2 hu)
  · intro ha x hx
    rcases x with a | u
    · rfl
    · simpa using ha u ((hd _).1 hx)

/-! ## The precedences (B3.5.6) -/

/-- What a role requires, by the exploration of its direct requirements. -/
theorem leans_iff {s : Sym} {ars : List (Role × Role)} {arisen : Role → Role → Prop}
    (h : ∀ c x, (c, x) ∈ ars ↔ arisen c x) (x y : Role) : Leans Γ P s arisen x y ↔ Reach (pulls Γ P s ars) x y := by
  constructor
  · intro hl
    induction hl with
    | refl => exact .start
    | sup _ hp ih =>
      exact .step ih (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hp, by simp⟩, rfl⟩))
    | bar _ hp ha ih =>
      exact .step ih (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hp, by simp [h, ha]⟩, rfl⟩))
  · intro hr
    induction hr with
    | start => exact .refl
    | step _ hu ih =>
      simp only [pulls, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      rcases hu with ⟨p, ⟨hp, e⟩, rfl⟩ | ⟨p, ⟨hp, e, ha⟩, rfl⟩
      · exact .sup ih (e ▸ hp)
      · exact .bar ih (e ▸ hp) (e ▸ (h _ _).1 ha)

theorem needs_spec {e : Arc} {n : Nat} : ∀ {l : List Role} {t : List (Role × List Role)}, e.needs Γ P n l = some t →
    ∀ r ∈ l, ∃ c, pick t r = some c ∧ explore (pulls Γ P (Γ.linkOf P e.from?).dst.2 e.after.2) n []
      (Γ.reach P (Γ.linkOf P e.from?).dst.2 r) = some c
  | [], _, _, r, hr => by cases hr
  | a :: l, t, h, r, hr => by
    simp only [Arc.needs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, t, ht, rfl⟩ := h
    by_cases e : a = r
    · subst e; exact ⟨c, by simp [pick], hc⟩
    · obtain ⟨c', h₁, h₂⟩ := needs_spec ht r ((List.mem_cons.1 hr).resolve_left fun h => e h.symm)
      exact ⟨c', by simpa [pick, List.find?_cons, e] using h₁, h₂⟩

/-- The computed precedence is that of the rule. -/
theorem Arc.Fits.before? {e : Arc} (h : e.Fits Γ P) {n : Nat} {l : List Role} {t : List (Role × List Role)}
    (ht : e.needs Γ P n l = some t) {a b : Role} (ha : a ∈ l) :
    e.before? Γ P (fun r => (pick t r).getD []) a b = true ↔ Γ.Precedes P e.from? a b := by
  obtain ⟨c, hc, hx⟩ := needs_spec ht a ha
  have hq : ∀ y, y ∈ c ↔ ∃ x ∈ Γ.reach P (Γ.linkOf P e.from?).dst.2 a,
      Leans Γ P (Γ.linkOf P e.from?).dst.2 (Γ.Arisen P (Γ.linkOf P e.from?).dst) x y := fun y => by
    simp only [explore_from hx, leans_iff h.arisen]
  simp only [Arc.before?, hc, Option.getD_some, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Decls.Precedes]
  constructor
  · rintro (⟨y, hy, hyb⟩ | ⟨x, hx, y, hy, hxy⟩)
    · obtain ⟨x, hxa, hl⟩ := (hq y).1 hy
      exact .requires hxa hl hyb
    · rcases hxy with ⟨h₁, h₂⟩ | hxy
      · exact .suspends hx hy h₁ ((h.arisen _ _).1 h₂)
      · rcases x with c | u <;> rcases y with o | v
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hxy
          rcases hxy with hxy | hxy
          · exact .descendant hx hy hxy
          · exact .declared hx hy hxy
        · cases hxy
        · simp only [List.any_eq_true, decide_eq_true_eq] at hxy
          obtain ⟨⟨q, o'⟩, hq, h₁, rfl⟩ := hxy
          exact .dependent hq hx h₁ hy
        · cases hxy
  · intro hp
    cases hp with
    | descendant hx hy hd => exact .inr ⟨_, hx, _, hy, .inr (by simp [hd])⟩
    | dependent hq hx hp hy =>
      exact .inr ⟨_, hx, _, hy, .inr (List.any_eq_true.2 ⟨_, hq, by simpa using hp⟩)⟩
    | requires hx hl hy => exact .inl ⟨_, (hq _).2 ⟨_, hx, hl⟩, hy⟩
    | suspends hx hy hb ha => exact .inr ⟨_, hx, _, hy, .inl ⟨hb, (h.arisen _ _).2 ha⟩⟩
    | declared hx hy hb => exact .inr ⟨_, hx, _, hy, .inr (by simp [hb])⟩

/-- The computed order of an explored edge is that of the rule, and there is none exactly when the precedences have a
cycle. -/
theorem Arc.Fits.queue {e : Arc} (h : e.Fits Γ P) {n : Nat} {q : Option (List Role)} (hq : e.queue Γ P n = some q) :
    (∀ l, q = some l ↔ Γ.Orders P e.from? l) ∧ (q = none ↔ Cyclic (Γ.Precedes P e.from?) (Γ.Ends P e.from?)) := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨hc, hnd⟩ := h.cohort
  have hs := (Γ.linkOf P e.from?).dst.2.later_strict
  have hb : ∀ a ∈ e.cohort Γ P, ∀ b, (e.before? Γ P (fun r => (pick t r).getD []) a b = true ↔ Γ.Precedes P e.from? a b) :=
    fun a ha b => h.before? ht ha
  have hQ : ∀ {l' : List Role}, (∀ r ∈ l', r ∈ e.cohort Γ P) → ∀ l,
      Queue (fun a b => e.before? Γ P (fun r => (pick t r).getD []) a b = true) (Γ.linkOf P e.from?).dst.2.later l' l ↔
        Queue (Γ.Precedes P e.from?) (Γ.linkOf P e.from?).dst.2.later l' l := by
    intro l' hl' l
    have hf : ∀ {l' : List Role}, (∀ r ∈ l', r ∈ e.cohort Γ P) → ∀ r,
        Free (fun a b => e.before? Γ P (fun r => (pick t r).getD []) a b = true) l' r ↔ Free (Γ.Precedes P e.from?) l' r :=
      fun hl' r => forall_congr' fun x => ⟨fun h hx hn hp => h hx hn ((hb x (hl' x hx) r).2 hp),
        fun h hx hn hp => h hx hn ((hb x (hl' x hx) r).1 hp)⟩
    constructor <;> intro hq
    · induction hq with
      | nil => exact .nil
      | cons hr hf' hm _ ih =>
        exact .cons hr ((hf hl' _).1 hf') (fun r' h₁ h₂ => hm r' h₁ ((hf hl' _).2 h₂))
          (ih fun r hr => hl' r (List.mem_filter.1 hr).1)
    · induction hq with
      | nil => exact .nil
      | cons hr hf' hm _ ih =>
        exact .cons hr ((hf hl' _).2 hf') (fun r' h₁ h₂ => hm r' h₁ ((hf hl' _).1 h₂))
          (ih fun r hr => hl' r (List.mem_filter.1 hr).1)
  have h₁ : ∀ l, lineup (e.before? Γ P fun r => (pick t r).getD []) (Γ.linkOf P e.from?).dst.2.later
      (e.cohort Γ P).length (e.cohort Γ P) = some l ↔ Γ.Orders P e.from? l := by
    intro l
    constructor
    · exact fun hl => ⟨_, hc, hnd, (hQ (fun _ h => h) l).1 (lineup_sound hl)⟩
    · rintro ⟨c, hc', -, hl⟩
      obtain ⟨l', hl'⟩ := (Queue.exists_iff hs (e.cohort Γ P)).2 (fun hy => (Queue.exists_iff hs c).1 ⟨l, hl⟩ (by
        obtain ⟨C, h₁, h₂⟩ := hy
        exact ⟨C, h₁, fun r hr => ⟨(hc' r).2 ((hc r).1 (h₂ r hr).1), (h₂ r hr).2⟩⟩))
      have e := hl.unique hs (fun r => (hc' r).trans (hc r).symm) hl'
      exact lineup_complete hs ((hQ (fun _ h => h) l).2 (e ▸ hl')) (Nat.le_refl _)
  refine ⟨h₁, ?_⟩
  rw [Option.eq_none_iff_forall_ne_some]
  have h₂ := Queue.exists_iff (before := Γ.Precedes P e.from?) hs (e.cohort Γ P)
  have hy : Cyclic (Γ.Precedes P e.from?) (· ∈ e.cohort Γ P) ↔ Cyclic (Γ.Precedes P e.from?) (Γ.Ends P e.from?) := by
    simp only [Cyclic, hc]
  rw [← hy]
  constructor
  · intro hn
    exact Classical.byContradiction fun h => by
      obtain ⟨q, hq⟩ := h₂.2 h
      exact hn q (lineup_complete hs ((hQ (fun _ h => h) q).2 hq) (Nat.le_refl _))
  · intro hy l hl
    exact h₂.1 ⟨l, (hQ (fun _ h => h) l).1 (lineup_sound hl)⟩ hy

theorem Decls.Orders.unique {e : Option (Spot × (Issue × Node))} {q q' : List Role} (h : Γ.Orders P e q)
    (h' : Γ.Orders P e q') : q = q' := by
  obtain ⟨c, hc, -, hq⟩ := h
  obtain ⟨c', hc', -, hq'⟩ := h'
  exact hq.unique (Sym.later_strict _) (fun r => (hc r).trans (hc' r).symm) hq'

/-! ## The operands of the ends (B3.5.2) -/

theorem Opd.lt_irrefl {N : List Nat} (o : Opd) : o.lt N o = false := by cases o <;> simp [Opd.lt, nameLt]

theorem Opd.lt_trans {N : List Nat} {a b c : Opd} (h₁ : a.lt N b = true) (h₂ : b.lt N c = true) : a.lt N c = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [Opd.lt, nameLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at * <;> grind

theorem firstOpd_some {N : List Nat} {q : Opd → Bool} {os : List Opd} {o : Opd} (h : firstOpd N q os = some o) :
    o ∈ os ∧ q o = true ∧ ∀ o' ∈ os, q o' = true → o'.lt N o = false := by
  obtain ⟨h₁, h₂⟩ := List.mem_filter.1 (List.mem_of_find?_eq_some h)
  have h₃ := List.find?_some h
  simp only [List.all_eq_true, Bool.not_eq_true'] at h₃
  exact ⟨h₁, h₂, fun o' ho hq => h₃ o' (List.mem_filter.2 ⟨ho, hq⟩)⟩

theorem firstOpd_none {N : List Nat} {q : Opd → Bool} {os : List Opd} (h : firstOpd N q os = none) : ∀ o ∈ os, q o = false := by
  intro o ho
  cases hq : q o with
  | false => rfl
  | true =>
    obtain ⟨m, hm, hl⟩ := exists_first (lt := Opd.lt N) Opd.lt_irrefl Opd.lt_trans
      (List.ne_nil_of_mem (List.mem_filter.2 ⟨ho, hq⟩))
    have := List.find?_eq_none.1 h m hm
    exact absurd (List.all_eq_true.2 fun a ha => by simp [hl a ha]) this

theorem Role.endBy_opd (r : Role) (o : Opd) : (r.endBy o).opd = o := by cases r <;> rfl

theorem Sym.names_cons {s : Sym} {es : List EndOp} {r : Role} {q : List Role} :
    s.Names es (r :: q) ↔ ∃ o ∈ s.operands r, ∃ es', es = r.endBy o :: es' ∧ s.Names es' q :=
  ⟨fun h => by cases h with | cons ho h => exact ⟨_, ho, _, rfl, h⟩, fun ⟨_, ho, _, e, h⟩ => e ▸ .cons ho h⟩

theorem Sym.names_nil {s : Sym} {es : List EndOp} : s.Names es [] ↔ es = [] :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩

theorem Sym.Names.length {s : Sym} {es : List EndOp} {q : List Role} (h : s.Names es q) : es.length = q.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Sym.Names.cons_opd {s : Sym} {es : List EndOp} {o : Opd} {r : Role} {q : List Role}
    (h : s.Names (r.endBy o :: es) q) : ∃ r' q', q = r' :: q' ∧ r'.endBy o = r.endBy o ∧ o ∈ s.operands r' ∧ s.Names es q' := by
  cases q with
  | nil => cases Sym.names_nil.1 h
  | cons r' q' =>
    obtain ⟨o₂, ho₂, _, e, hn'⟩ := Sym.names_cons.1 h
    injection e with e e₂
    have e' := congrArg EndOp.opd e
    simp only [Role.endBy_opd] at e'
    subst e' e₂
    exact ⟨r', q', rfl, e.symm, ho₂, hn'⟩

theorem serveFrom_some {N : List Nat} {s : Sym} {q : List Role} : ∀ {ts : List (Sym × List Role)} {es : List EndOp},
    serveFrom N s q ts = some es → s.Names es q ∧ (∀ t ∈ ts, t.1.Names es t.2) ∧
      ∀ es', s.Names es' q → (∀ t ∈ ts, t.1.Names es' t.2) → ∀ x ∈ es.zip es', x.2.opd.lt N x.1.opd = false := by
  induction q with
  | nil =>
    intro ts es h
    simp only [serveFrom] at h
    split at h
    · rename_i hall
      cases h
      exact ⟨.nil, fun t ht => by rw [List.isEmpty_iff.1 (List.all_eq_true.1 hall t ht)]; exact .nil,
        fun _ _ _ x hx => by simp at hx⟩
    · cases h
  | cons r q ih =>
    intro ts es h
    simp only [serveFrom, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨o, ho, es, hes, rfl⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := firstOpd_some ho
    obtain ⟨i₀, i₁, i₂⟩ := ih hes
    have hts : ∀ t ∈ ts, ∃ r' q', t.2 = r' :: q' ∧ r'.endBy o = r.endBy o ∧ o ∈ t.1.operands r' := by
      intro t ht
      have := List.all_eq_true.1 h₂ t ht
      cases hq : t.2 with
      | nil => simp [hq] at this
      | cons r' q' => exact ⟨r', q', rfl, by simpa [hq] using this⟩
    refine ⟨.cons h₁ i₀, fun t ht => ?_, fun es' he he' x hx => ?_⟩
    · obtain ⟨r', q', hq, he, ho'⟩ := hts t ht
      have := i₁ (t.1, t.2.tail) (List.mem_map.2 ⟨t, ht, rfl⟩)
      rw [hq] at this ⊢
      exact he ▸ .cons ho' this
    · obtain ⟨o', ho', es'', rfl, hn⟩ := Sym.names_cons.1 he
      have hc := fun t ht => (he' t ht).cons_opd
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [Role.endBy_opd]
        refine h₃ o' ho' (List.all_eq_true.2 fun t ht => ?_)
        obtain ⟨r', q', hq, h₁, h₂, -⟩ := hc t ht
        simp [hq, h₁, h₂]
      · refine i₂ es'' hn (fun t ht => ?_) x hx
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        obtain ⟨r', q', hq, -, -, h⟩ := hc t' ht'
        simpa [hq] using h

theorem serveFrom_none {N : List Nat} {s : Sym} {q : List Role} : ∀ {ts : List (Sym × List Role)},
    serveFrom N s q ts = none → ¬ ∃ es, s.Names es q ∧ ∀ t ∈ ts, t.1.Names es t.2 := by
  induction q with
  | nil =>
    rintro ts h ⟨es, he, ht⟩
    simp only [serveFrom] at h
    split at h
    · cases h
    · rename_i hall
      obtain rfl := Sym.names_nil.1 he
      exact hall (List.all_eq_true.2 fun t h => List.isEmpty_iff.2 (List.eq_nil_of_length_eq_zero (ht t h).length.symm))
  | cons r q ih =>
    rintro ts h ⟨es, he, ht⟩
    obtain ⟨o, ho, es, rfl, hn⟩ := Sym.names_cons.1 he
    have hc := fun t h => (ht t h).cons_opd
    simp only [serveFrom, Option.bind_eq_none_iff, Option.map_eq_none_iff] at h
    cases hf : firstOpd N (fun o => ts.all fun t => t.2.head?.any fun r' =>
        decide (r'.endBy o = r.endBy o ∧ o ∈ t.1.operands r')) (s.operands r) with
    | none =>
      have := firstOpd_none hf o ho
      rw [List.all_eq_true.2 fun t ht => by
        obtain ⟨r', q', hq, h₁, h₂, -⟩ := hc t ht
        simp [hq, h₁, h₂]] at this
      cases this
    | some o' =>
      refine ih (h o' hf) ⟨es, hn, fun t ht => ?_⟩
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      obtain ⟨r', q', hq, -, -, hn'⟩ := hc t' ht'
      simpa [hq] using hn'

/-- The computed ends serve all the lists of requests, with the first operands. -/
theorem serve_some {N : List Nat} {L : List (Sym × List Role)} {es : List EndOp} (h : serve N L = some es) :
    (∀ t ∈ L, t.1.Names es t.2) ∧ (L ≠ [] → ∀ es', (∀ t ∈ L, t.1.Names es' t.2) →
      ∀ x ∈ es.zip es', x.2.opd.lt N x.1.opd = false) := by
  rcases L with _ | ⟨⟨s, q⟩, ts⟩
  · exact ⟨fun _ h => (List.not_mem_nil h).elim, fun h => absurd rfl h⟩
  · obtain ⟨h₁, h₂, h₃⟩ := serveFrom_some h
    exact ⟨List.forall_mem_cons.2 ⟨h₁, h₂⟩, fun _ es' he => h₃ es' (List.forall_mem_cons.1 he).1 (List.forall_mem_cons.1 he).2⟩

/-- Without a computed list, no list of ends serves the lists of requests. -/
theorem serve_none {N : List Nat} {L : List (Sym × List Role)} (h : serve N L = none) :
    L ≠ [] ∧ ¬ ∃ es, ∀ t ∈ L, t.1.Names es t.2 := by
  rcases L with _ | ⟨⟨s, q⟩, ts⟩
  · cases h
  · exact ⟨by simp, fun ⟨es, he⟩ => serveFrom_none h ⟨es, (List.forall_mem_cons.1 he).1, (List.forall_mem_cons.1 he).2⟩⟩

/-! ## The formation errors (B3.5.7) -/

theorem orders_spec {n : Nat} : ∀ {L : List Arc} {l : List (Arc × Option (List Role))}, orders Γ P n L = some l →
    l.map (·.1) = L ∧ ∀ t ∈ l, t.1.queue Γ P n = some t.2
  | [], l, h => by cases h; exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | e :: L, l, h => by
    simp only [orders, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, l, hl, rfl⟩ := h
    obtain ⟨h₁, h₂⟩ := orders_spec hl
    exact ⟨by simp [h₁], List.forall_mem_cons.2 ⟨hq, h₂⟩⟩

/-- The ordered edges of the explored flow: each is an edge of the flow with its order, and each edge is there. -/
structure Ordered (Γ : Decls) (P : Skel) (l : List (Arc × Option (List Role))) : Prop where
  fits : ∀ t ∈ l, t.1.Fits Γ P
  order : ∀ t ∈ l, (∀ q, t.2 = some q ↔ Γ.Orders P t.1.from? q) ∧
    (t.2 = none ↔ Cyclic (Γ.Precedes P t.1.from?) (Γ.Ends P t.1.from?))
  all : ∀ e, Γ.Edge P e → ∃ t ∈ l, t.1.from? = e

theorem ordered {n : Nat} {F : Explored} (hF : exploreFlow Γ P n = some F) {l : List (Arc × Option (List Role))}
    (hl : orders Γ P n (F.steps Γ P) = some l) : Ordered Γ P l := by
  obtain ⟨h₁, h₂⟩ := orders_spec hl
  obtain ⟨h₃, h₄⟩ := steps_spec hF
  have hf : ∀ t ∈ l, t.1.Fits Γ P := fun t ht => h₃ _ (h₁ ▸ List.mem_map.2 ⟨t, ht, rfl⟩)
  refine ⟨hf, fun t ht => (hf t ht).queue (h₂ t ht), fun e he => ?_⟩
  obtain ⟨a, ha, rfl⟩ := h₄ e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (h₁ ▸ ha)
  exact ⟨t, ht, rfl⟩

/-- The errors read at the vertices. -/
theorem mem_faults {F : Explored} {c : Cause} : c ∈ F.faults Γ P ↔ ∃ v ∈ F.spots,
    (∃ i, v.1.cur = .run i ∧ ((c = .unsupported i ∧ ∃ x p q, P.sub i = some (.op .other x p q)) ∨
      (c = .repeats i ∧ P.Repeats v.1) ∨ (c = .collision i ∧ Γ.Collides P v.1 v.2 i))) ∨
    ∃ i os, Γ.asks P v.1 = some (i, os) ∧ ((c = .unresolved i ∧ ∃ o ∈ os, v.2.desig o = none) ∨
      (c = .route i ∧ Γ.route i = [] ∧ ∃ o ∈ os, Decls.Stored v.2 o) ∨
      (c = .ambiguous i ∧ ∃ v' ∈ F.spots, v.1 = v'.1 ∧ ∃ o ∈ os, v.2.desig o ≠ v'.2.desig o)) := by
  simp only [Explored.faults, List.mem_flatMap, List.mem_append]
  refine exists_congr fun v => and_congr_right fun _ => or_congr ?_ ?_
  · rcases hv : v.1.cur with _ | i | _ | _ | _ | _ <;> simp only [reduceCtorEq, false_and, exists_false,
      List.not_mem_nil, SCur.run.injEq, exists_eq_left', List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
    rw [← or_assoc]
    refine or_congr ?_ and_comm
    rcases hs : P.sub i with _ | p
    · simp [Skel.Repeats, hv, hs]
    · rcases p with _ | ⟨h, _, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first
        | (cases h <;> simp [Skel.Repeats, hv, hs])
        | simp [Skel.Repeats, hv, hs, and_comm]
  · rcases ha : Γ.asks P v.1 with _ | ⟨i, os⟩
    · simp
    · simp only [Option.some.injEq, Prod.mk.injEq, List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
      constructor
      · rintro ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩)
        · exact ⟨i, os, ⟨rfl, rfl⟩, .inl ⟨rfl, h⟩⟩
        · exact ⟨i, os, ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, h⟩)⟩
        · exact ⟨i, os, ⟨rfl, rfl⟩, .inr (.inr ⟨rfl, h⟩)⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
        · exact .inl (.inl ⟨h, rfl⟩)
        · exact .inl (.inr ⟨h, rfl⟩)
        · exact .inr ⟨h, rfl⟩

/-- The errors read at the vertices hold. -/
theorem faults_sound {n : Nat} {F : Explored} (hF : exploreFlow Γ P n = some F) {c : Cause}
    (h : c ∈ F.faults Γ P) : Γ.Faulty P c := by
  obtain ⟨h₁, -⟩ := exploreFlow_spec hF
  obtain ⟨v, hv, h'⟩ := mem_faults.1 h
  clear h
  have hr := (h₁ v).1 hv
  rcases h' with ⟨i, hi, ⟨rfl, x, p, q, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | ⟨i, os, ha, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, v', hv', e, h⟩⟩
  · exact ⟨v, hr, hi, x, p, q, h⟩
  · exact ⟨v, hr, hi, h⟩
  · exact ⟨v, hr, h⟩
  · exact ⟨v, hr, os, ha, h⟩
  · exact ⟨v, hr, os, ha, h⟩
  · exact ⟨v, v', hr, (h₁ v').1 hv', e, os, ha, h⟩

theorem mem_forks {F : Explored} {c : Cause} : c ∈ F.forks ↔ ∃ v ∈ F.spots, ∃ a, .aut a ∈ (F.at' v).1 ∧
    (∃ v' ∈ F.spots, v.1 = v'.1 ∧ Decls.Forked v.2 v'.2 a) ∧ c = .role a := by
  simp only [Explored.forks, List.mem_flatMap, List.mem_filterMap]
  refine exists_congr fun v => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨r, hr, h⟩
    rcases r with a | u
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact ⟨a, hr, h.1, h.2.symm⟩
    · cases h
  · rintro ⟨a, ha, h, rfl⟩
    exact ⟨.aut a, ha, by simp only [h, ite_true]⟩

/-- The errors read at an ordered edge. -/
theorem mem_arc_faults {e : Arc} {q : Option (List Role)} {c : Cause} : c ∈ e.faults Γ P q ↔
    (∃ r ∈ (Γ.linkOf P e.from?).dst.2.roles, (r.old = true ∧ (Γ.linkOf P e.from?).dst.2.Open r ∧
      (r ∈ e.after.1 ∨ r ∈ e.cohort Γ P)) ∧ c = .multiple r) ∨
    (q = none ∧ c = .cyclic (Decls.nodeOf P e.from?)) ∨
    (∃ r ∈ e.cohort Γ P, (Γ.linkOf P e.from?).dst.2.operands r = [] ∧ c = .unnamed r) ∨
    ((Decls.boundary P e.from? = none ∧ e.cohort Γ P ≠ []) ∧ c = .nowhere (Decls.nodeOf P e.from?)) := by
  simp only [Arc.faults, List.mem_append, List.mem_filterMap, List.mem_ite_nil_right, List.mem_singleton,
    Option.ite_none_right_eq_some, Option.some.injEq, or_assoc]
  refine or_congr ?_ (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  · exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => eq_comm
  · exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => eq_comm

theorem arc_faults_sound {l : List (Arc × Option (List Role))} (hl : Ordered Γ P l) {t : Arc × Option (List Role)}
    (ht : t ∈ l) {c : Cause} (h : c ∈ t.1.faults Γ P t.2) : Γ.Faulty P c := by
  have hf := hl.fits t ht
  have hc := hf.cohort.1
  have h' := mem_arc_faults.1 h
  clear h
  rcases h' with ⟨r, -, ⟨h₁, h₂, h₃⟩, rfl⟩ | ⟨h, rfl⟩ | ⟨r, hr, h, rfl⟩ | ⟨⟨h₁, h₂⟩, rfl⟩
  · exact ⟨_, hf.edge, h₁, h₂, h₃.imp (hf.after _).1 (hc _).1⟩
  · exact ⟨_, hf.edge, rfl, (hl.order t ht).2.1 h⟩
  · exact ⟨_, hf.edge, (hc _).1 hr, h⟩
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h₂
    exact ⟨_, hf.edge, rfl, h₁, r, (hc _).1 hr⟩

theorem forks_sound {n : Nat} {F : Explored} (hF : exploreFlow Γ P n = some F) {c : Cause}
    (h : c ∈ F.forks) : Γ.Faulty P c := by
  obtain ⟨h₁, h₂⟩ := exploreFlow_spec hF
  obtain ⟨v, hv, a, ha, ⟨v', hv', e, h'⟩, rfl⟩ := mem_forks.1 h
  have hr := (h₁ v).1 hv
  exact ⟨v, v', hr, (h₁ v').1 hv', e, ((h₂ v hr).1 _).1 ha, h'⟩

/-! ## The boundaries -/

theorem mem_slots {l : List (Arc × Option (List Role))} {p : Slot} :
    p ∈ slots P l ↔ ∃ t ∈ l, Decls.boundary P t.1.from? = some p := by
  have : ∀ (xs ys : List Slot), p ∈ xs.foldl (fun q p => if p ∈ q then q else q ++ [p]) ys ↔ p ∈ xs ∨ p ∈ ys := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro ys
      rw [List.foldl_cons, ih]
      split
      · rename_i hx
        simp only [List.mem_cons]
        exact ⟨fun h => h.imp .inr id, fun h => h.elim (fun h => h.elim (fun h => .inr (h ▸ hx)) .inl) .inr⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim .inr fun h => .inl (.inl h),
          fun h => h.elim (fun h => h.elim (fun h => .inr (.inr h)) .inl) fun h => .inr (.inl h)⟩
  rw [slots, this]
  simp [List.mem_filterMap]

/-- When each edge of the boundary has an order, the computed ends are the first ones that serve it. -/
theorem placed_spec {l : List (Arc × Option (List Role))} (hl : Ordered Γ P l) {p : Slot}
    (ho : ∀ t ∈ l, Decls.boundary P t.1.from? = some p → t.2 ≠ none) :
    (∀ es, placed Γ P l p = some es → Γ.Serves P p es ∧ ((∃ e, Γ.Edge P e ∧ Decls.boundary P e = some p) →
      ∀ es', Γ.Serves P p es' → ∀ x ∈ es.zip es', x.2.opd.lt (Γ.mentions P) x.1.opd = false)) ∧
    (placed Γ P l p = none → ¬ ∃ es, Γ.Serves P p es) := by
  have hm : ∀ {t}, t ∈ l → Decls.boundary P t.1.from? = some p → ((Γ.linkOf P t.1.from?).dst.2, t.2.getD []) ∈
      ((l.filter fun t => decide (Decls.boundary P t.1.from? = some p)).map fun t =>
        ((Γ.linkOf P t.1.from?).dst.2, t.2.getD [])) := fun ht hp =>
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ht, by simpa using hp⟩, rfl⟩
  have hq : ∀ {t}, t ∈ l → Decls.boundary P t.1.from? = some p → Γ.Orders P t.1.from? (t.2.getD []) := by
    intro t ht hp
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (ho t ht hp)
    rw [hq]
    exact ((hl.order t ht).1 q).1 hq
  have hs : ∀ es, (∀ t ∈ (l.filter fun t => decide (Decls.boundary P t.1.from? = some p)).map fun t =>
      ((Γ.linkOf P t.1.from?).dst.2, t.2.getD []), t.1.Names es t.2) ↔ Γ.Serves P p es := by
    intro es
    constructor
    · intro h e he hp
      obtain ⟨t, ht, rfl⟩ := hl.all e he
      exact ⟨_, hq ht hp, h _ (hm ht hp)⟩
    · intro h x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
      have hp : Decls.boundary P t.1.from? = some p := by simpa using hp
      obtain ⟨q, h₁, h₂⟩ := h _ (hl.fits t ht).edge hp
      exact h₁.unique (hq ht hp) ▸ h₂
  constructor
  · intro es he
    obtain ⟨h₁, h₂⟩ := serve_some he
    refine ⟨(hs es).1 h₁, fun ⟨e, he, hp⟩ es' h' => h₂ ?_ es' ((hs es').2 h')⟩
    obtain ⟨t, ht, rfl⟩ := hl.all e he
    exact List.ne_nil_of_mem (hm ht hp)
  · intro he ⟨es, h⟩
    exact (serve_none he).2 ⟨es, (hs es).2 h⟩

theorem exists_names {s : Sym} : ∀ {q : List Role}, (∀ r ∈ q, s.operands r ≠ []) → ∃ es, s.Names es q
  | [], _ => ⟨[], .nil⟩
  | r :: q, h => by
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (h r (List.mem_cons_self ..))
    obtain ⟨es, hes⟩ := exists_names (q := q) fun r hr => h r (List.mem_cons_of_mem _ hr)
    exact ⟨_, .cons ho hes⟩

/-- The table of the boundaries gives the computed ends of each of them. -/
theorem endsIn_filterMap {l : List (Arc × Option (List Role))} {p : Slot} : ∀ {xs : List Slot},
    endsIn (xs.filterMap fun p => match placed Γ P l p with
      | some (e :: es) => some (p, e :: es)
      | _ => none) p = if p ∈ xs then (placed Γ P l p).getD [] else []
  | [] => rfl
  | x :: xs => by
    have ih := endsIn_filterMap (l := l) (p := p) (xs := xs)
    unfold endsIn at *
    by_cases e : x = p
    · subst e
      rcases hx : placed Γ P l x with _ | _ | ⟨a, es⟩
      · simp only [List.filterMap_cons, hx, ih]; split <;> simp
      · simp only [List.filterMap_cons, hx, ih]; split <;> simp
      · simp [hx, pick]
    · have hp : p ∈ x :: xs ↔ p ∈ xs := ⟨fun h => (List.mem_cons.1 h).resolve_left fun h => e h.symm, List.mem_cons_of_mem _⟩
      simp only [hp, ← ih, List.filterMap_cons]
      split
      · rfl
      · rename_i y hy
        split at hy
        · cases hy; simp [pick, e]
        · cases hy

theorem endsIn_table (l : List (Arc × Option (List Role))) (p : Slot) :
    endsIn (table Γ P l) p = if p ∈ slots P l then (placed Γ P l p).getD [] else [] := endsIn_filterMap

/-- The result of a completed computation: a call, or the first of the causes, or the table. -/
theorem placement_form {n : Nat} {r : Except Cause (List (Slot × List EndOp))} (h : placement Γ P n = some r) :
    (∃ i, P.called = some i ∧ r = .error (.calls i)) ∨ P.called = none ∧ ((¬ P.Base ∧ r = .error .prepared) ∨ P.Base ∧ ∃ F l, exploreFlow Γ P n = some F ∧ Ordered Γ P l ∧
      ((∃ c cs, causes Γ P F l = c :: cs ∧ r = .error c) ∨ (causes Γ P F l = [] ∧ r = .ok (table Γ P l)))) := by
  unfold placement at h
  split at h
  · rename_i i hc; cases h; exact .inl ⟨i, hc, rfl⟩
  rename_i hcall
  refine .inr ⟨hcall, ?_⟩
  split at h
  · rename_i hb
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨F, hF, l, hl, h⟩ := h
    refine .inr ⟨hb, F, l, hF, ordered hF hl, ?_⟩
    split at h
    · rename_i c cs hc; exact .inl ⟨c, cs, hc, h.symm⟩
    · rename_i hc; exact .inr ⟨hc, h.symm⟩
  · rename_i hb; cases h; exact .inl ⟨hb, rfl⟩

/-- **A call is reported** (B3.6.3), by its own cause, whatever the fuel, the declarations and the rest of the plan, and wherever
it is: in an alternative that the flow does not reach, in the body of an action, in a plan with another formation error. It is
neither an exhausted computation, nor a formation error, nor a verdict on the call. -/
theorem placement_call {i : Nat} (h : P.called = some i) (n : Nat) : placement Γ P n = some (.error (.calls i)) := by
  unfold placement; rw [h]

/-- The cause of a call is not a formation error (B3.5.7, B3.6.3), so an error of `placement` that is one says that the plan has no
call. -/
theorem placement_formation {n : Nat} {c : Cause} (h : placement Γ P n = some (.error c)) (hc : c.Formation) : P.called = none := by
  cases hcall : P.called with
  | none => rfl
  | some i => rw [placement_call hcall n] at h; cases h; exact hc.elim

/-- A call at any position is reported. -/
theorem placement_calls {i : Nat} (h : P.sub i = some .call) (n : Nat) :
    ∃ j, P.sub j = some .call ∧ placement Γ P n = some (.error (.calls j)) := by
  cases hc : P.called with
  | none => exact absurd h (P.called_spec.2 hc i)
  | some j => exact ⟨j, (P.called_spec.1 j hc).2, placement_call hc n⟩

/-- Without an error at the edges, each has an order and operands for its requests. -/
theorem edges_clean {l : List (Arc × Option (List Role))} (h : l.flatMap (fun t => t.1.faults Γ P t.2) = []) :
    (∀ t ∈ l, t.2 ≠ none) ∧ ∀ t ∈ l, ∀ r ∈ t.1.cohort Γ P, (Γ.linkOf P t.1.from?).dst.2.operands r ≠ [] := by
  have hc : ∀ t ∈ l, ∀ c, c ∉ t.1.faults Γ P t.2 := fun t ht c hc => by
    have : c ∈ l.flatMap (fun t => t.1.faults Γ P t.2) := List.mem_flatMap.2 ⟨t, ht, hc⟩
    rw [h] at this
    cases this
  exact ⟨fun t ht hn => hc t ht _ (mem_arc_faults.2 (.inr (.inl ⟨hn, rfl⟩))),
    fun t ht r hr hn => hc t ht _ (mem_arc_faults.2 (.inr (.inr (.inl ⟨r, hr, hn, rfl⟩))))⟩

/-- A computed cause holds. -/
theorem placement_error {n : Nat} {c : Cause} (h : placement Γ P n = some (.error c)) : Γ.Faulty P c := by
  rcases placement_form h with ⟨i, hi, e⟩ | ⟨-, ⟨hb, e⟩ | ⟨-, F, l, hF, hO, ⟨c', cs, hc, e⟩ | ⟨-, e⟩⟩⟩
  · cases e; exact (P.called_spec.1 i hi).2
  · cases e; exact hb
  · cases e
    have hm : c ∈ causes Γ P F l := by rw [hc]; exact List.mem_cons_self ..
    rcases List.mem_append.1 hm with hm' | hm'
    · rcases List.mem_append.1 hm' with hm' | hm'
      · rcases List.mem_append.1 hm' with hm' | hm'
        · exact faults_sound hF hm'
        · obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 hm'
          exact arc_faults_sound hO ht h
      · exact forks_sound hF hm'
    · obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hm'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hp
      obtain ⟨hp, rfl⟩ := hp
      by_cases he : l.flatMap (fun t => t.1.faults Γ P t.2) = []
      · obtain ⟨h₁, h₂⟩ := edges_clean he
        refine ⟨fun e he hb => ?_, (placed_spec hO fun t ht _ => h₁ t ht).2 hp⟩
        obtain ⟨t, ht, rfl⟩ := hO.all e he
        obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (h₁ t ht)
        have ho := ((hO.order t ht).1 q).1 hq
        obtain ⟨c, hc, -, hQ⟩ := id ho
        obtain ⟨es, hes⟩ := exists_names (s := (Γ.linkOf P t.1.from?).dst.2) (q := q) fun r hr =>
          h₂ t ht r (((hO.fits t ht).cohort.1 r).2 ((hc r).1 ((hQ.mem.1 r).1 hr)))
        exact ⟨q, es, ho, hes⟩
      · exfalso
        have hh : Cause.conditional p ∈ F.faults Γ P ++ l.flatMap (fun t => t.1.faults Γ P t.2) := by
          have hn : F.faults Γ P ++ l.flatMap (fun t => t.1.faults Γ P t.2) ≠ [] := fun h => he (List.append_eq_nil_iff.1 h).2
          unfold causes at hc
          generalize F.faults Γ P ++ l.flatMap (fun t => t.1.faults Γ P t.2) = A at hc hn
          rcases A with _ | ⟨a, A⟩
          · exact absurd rfl hn
          · rw [List.append_assoc] at hc
            injection hc with e
            exact e ▸ List.mem_cons_self ..
        rcases List.mem_append.1 hh with hh | hh
        · simp [mem_faults] at hh
        · obtain ⟨t, -, h⟩ := List.mem_flatMap.1 hh
          simp [mem_arc_faults] at h
  · cases e

/-- A computed table gives the ends of each boundary, and no formation error holds. -/
theorem placement_ok {n : Nat} {t : List (Slot × List EndOp)} (h : placement Γ P n = some (.ok t)) :
    (∀ c, ¬ Γ.Faulty P c) ∧ Γ.Places P (endsIn t) := by
  rcases placement_form h with ⟨_, -, e⟩ | ⟨hcall, ⟨-, e⟩ | ⟨hb, F, l, hF, hO, ⟨c', cs, -, e⟩ | ⟨hc, e⟩⟩⟩
  · cases e
  · cases e
  · cases e
  cases e
  obtain ⟨hc, hc₄⟩ := List.append_eq_nil_iff.1 hc
  obtain ⟨hc, hc₃⟩ := List.append_eq_nil_iff.1 hc
  obtain ⟨hc₁, hc₂⟩ := List.append_eq_nil_iff.1 hc
  obtain ⟨h₁, h₂⟩ := exploreFlow_spec hF
  obtain ⟨e₁, e₂⟩ := edges_clean hc₂
  have hp := fun p => placed_spec (p := p) hO fun t ht _ => e₁ t ht
  have hs : ∀ p, (∃ e, Γ.Edge P e ∧ Decls.boundary P e = some p) ↔ p ∈ slots P l := fun p =>
    ⟨fun ⟨e, he, hb⟩ => by obtain ⟨t, ht, rfl⟩ := hO.all e he; exact mem_slots.2 ⟨t, ht, hb⟩,
      fun h => by obtain ⟨t, ht, hb⟩ := mem_slots.1 h; exact ⟨_, (hO.fits t ht).edge, hb⟩⟩
  have hn : ∀ p, p ∈ slots P l → ∃ es, placed Γ P l p = some es := fun p hp => by
    cases h : placed Γ P l p with
    | some es => exact ⟨es, rfl⟩
    | none =>
      have : Cause.conditional p ∈ (slots P l).filterMap fun p =>
          if placed Γ P l p = none then some (Cause.conditional p) else none :=
        List.mem_filterMap.2 ⟨p, hp, by simp [h]⟩
      rw [hc₄] at this
      cases this
  have no₁ : ∀ {c}, c ∉ F.faults Γ P := by rw [hc₁]; exact List.not_mem_nil
  have no₂ : ∀ {t : Arc × Option (List Role)} {c}, t ∈ l → c ∉ t.1.faults Γ P t.2 := fun {t c} ht hc => by
    have : c ∈ l.flatMap (fun t => t.1.faults Γ P t.2) := List.mem_flatMap.2 ⟨t, ht, hc⟩
    rw [hc₂] at this
    cases this
  constructor
  · intro c hf
    cases c with
    | calls i => exact P.called_spec.2 hcall i hf
    | prepared => exact hf hb
    | unsupported i =>
      obtain ⟨v, hv, hi, h⟩ := hf
      exact no₁ (mem_faults.2 ⟨v, (h₁ v).2 hv, .inl ⟨i, hi, .inl ⟨rfl, h⟩⟩⟩)
    | unresolved i =>
      obtain ⟨v, hv, os, ha, h⟩ := hf
      exact no₁ (mem_faults.2 ⟨v, (h₁ v).2 hv, .inr ⟨i, os, ha, .inl ⟨rfl, h⟩⟩⟩)
    | ambiguous i =>
      obtain ⟨v, v', hv, hv', e, os, ha, h⟩ := hf
      exact no₁ (mem_faults.2 ⟨v, (h₁ v).2 hv, .inr ⟨i, os, ha, .inr (.inr ⟨rfl, v', (h₁ v').2 hv', e, h⟩)⟩⟩)
    | role a =>
      obtain ⟨v, v', hv, hv', e, ha, h⟩ := hf
      have : Cause.role a ∈ F.forks := mem_forks.2 ⟨v, (h₁ v).2 hv, a, ((h₂ v hv).1 _).2 ha, ⟨v', (h₁ v').2 hv', e, h⟩, rfl⟩
      rw [hc₃] at this
      cases this
    | collision i =>
      obtain ⟨v, hv, h⟩ := hf
      exact no₁ (mem_faults.2 ⟨v, (h₁ v).2 hv, .inl ⟨i, h.1, .inr (.inr ⟨rfl, h⟩)⟩⟩)
    | conditional p =>
      by_cases h : p ∈ slots P l
      · obtain ⟨es, he⟩ := hn p h
        exact hf.2 ⟨es, ((hp p).1 es he).1⟩
      · exact hf.2 ⟨[], fun e he hb => absurd ((hs p).1 ⟨e, he, hb⟩) h⟩
    | repeats i =>
      obtain ⟨v, hv, hi, h⟩ := hf
      exact no₁ (mem_faults.2 ⟨v, (h₁ v).2 hv, .inl ⟨i, hi, .inr (.inl ⟨rfl, h⟩)⟩⟩)
    | multiple r =>
      obtain ⟨e, he, ho, hop, h⟩ := hf
      obtain ⟨t, ht, rfl⟩ := hO.all e he
      exact no₂ ht (mem_arc_faults.2 (.inl ⟨r, hop.mem, ⟨ho, hop,
        h.imp ((hO.fits t ht).after _).2 ((hO.fits t ht).cohort.1 _).2⟩, rfl⟩))
    | route i =>
      obtain ⟨v, hv, os, ha, h⟩ := hf
      exact no₁ (mem_faults.2 ⟨v, (h₁ v).2 hv, .inr ⟨i, os, ha, .inr (.inl ⟨rfl, h⟩)⟩⟩)
    | cyclic n =>
      obtain ⟨e, he, -, h⟩ := hf
      obtain ⟨t, ht, rfl⟩ := hO.all e he
      exact e₁ t ht ((hO.order t ht).2.2 h)
    | unnamed r =>
      obtain ⟨e, he, hr, h⟩ := hf
      obtain ⟨t, ht, rfl⟩ := hO.all e he
      exact e₂ t ht r (((hO.fits t ht).cohort.1 r).2 hr) h
    | nowhere n =>
      obtain ⟨e, he, -, hb, r, hr⟩ := hf
      obtain ⟨t, ht, rfl⟩ := hO.all e he
      exact no₂ ht (mem_arc_faults.2 (.inr (.inr (.inr
        ⟨⟨hb, List.ne_nil_of_mem (((hO.fits t ht).cohort.1 r).2 hr)⟩, rfl⟩))))
  · refine ⟨fun p => ?_, fun p es he hs' => ?_, fun p h => ?_⟩
    · rw [endsIn_table]
      split
      · rename_i h
        obtain ⟨es, he⟩ := hn p h
        rw [he]
        exact ((hp p).1 es he).1
      · rename_i h
        exact fun e he hb => absurd ((hs p).1 ⟨e, he, hb⟩) h
    · obtain ⟨es', he'⟩ := hn p ((hs p).1 he)
      rw [endsIn_table, ite_eq_left ((hs p).1 he), he']
      exact ((hp p).1 es' he').2 he es hs'
    · rw [endsIn_table] at h
      split at h
      · rename_i hm; exact (hs p).2 hm
      · exact absurd rfl h

/-! ## One result (B3.1.1) -/

theorem Opd.lt_total {N : List Nat} {o o' : Opd} (h : o.lt N o' = false) (h' : o'.lt N o = false) (hl : ∀ v, o ≠ .lit v)
    (hl' : ∀ v, o' ≠ .lit v) : o = o' := by
  cases o <;> cases o' <;> first
    | exact absurd rfl (hl _)
    | exact absurd rfl (hl' _)
    | (simp only [Opd.lt, nameLt, decide_eq_false_iff_not, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq] at h h'
       grind)

theorem Sym.operands_ne_lit {s : Sym} {r : Role} {o : Opd} (h : o ∈ s.operands r) (v : LVal) : o ≠ .lit v := by
  rintro rfl
  obtain ⟨p, -, h⟩ := List.mem_flatMap.1 h
  split at h
  · split at h
    · split at h <;> simp at h
    · simp at h
    · cases h
  · cases h

/-- Two lists of ends of the same requests, each the first one, are equal. -/
theorem Sym.Names.eq_of_first {N : List Nat} {s : Sym} {q : List Role} : ∀ {es es' : List EndOp}, s.Names es q → s.Names es' q →
    (∀ x ∈ es.zip es', x.2.opd.lt N x.1.opd = false) → (∀ x ∈ es'.zip es, x.2.opd.lt N x.1.opd = false) → es = es' := by
  induction q with
  | nil => intro es es' h h' _ _; rw [Sym.names_nil.1 h, Sym.names_nil.1 h']
  | cons r q ih =>
    intro es es' h h' h₁ h₂
    obtain ⟨o, ho, es, rfl, hn⟩ := Sym.names_cons.1 h
    obtain ⟨o', ho', es', rfl, hn'⟩ := Sym.names_cons.1 h'
    have e₁ := h₁ _ (List.mem_cons_self ..)
    have e₂ := h₂ _ (List.mem_cons_self ..)
    simp only [Role.endBy_opd] at e₁ e₂
    rw [Opd.lt_total e₂ e₁ (Sym.operands_ne_lit ho) (Sym.operands_ne_lit ho'),
      ih hn hn' (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx))]

/-- The frontiers determine the ends of each boundary. -/
theorem Decls.Places.unique {ins ins' : Slot → List EndOp} (h : Γ.Places P ins) (h' : Γ.Places P ins') : ins = ins' := by
  funext p
  by_cases he : ∃ e, Γ.Edge P e ∧ Decls.boundary P e = some p
  · obtain ⟨e, he', hb⟩ := id he
    obtain ⟨q, hq, hn⟩ := h.edge p e he' hb
    obtain ⟨q', hq', hn'⟩ := h'.edge p e he' hb
    exact hn.eq_of_first (hq.unique hq' ▸ hn') (h.first p _ he (h'.edge p)) (h'.first p _ he (h.edge p))
  · have h₁ : ins p = [] := Classical.byContradiction fun hn => he (h.only p hn)
    have h₂ : ins' p = [] := Classical.byContradiction fun hn => he (h'.only p hn)
    rw [h₁, h₂]

section
variable {Θ : Contracts} {X : Type}

/-- **One designated plan** for the declarations and a base plan (B3.1.1, B3.5.5). -/
theorem designated_unique {b d d' : Plan Θ X} (h : Designated Γ b d) (h' : Designated Γ b d') : d = d' := by
  obtain ⟨-, ins, hi, rfl⟩ := h
  obtain ⟨-, ins', hi', rfl⟩ := h'
  rw [hi.unique hi']

/-- **`Designate` agrees with its relation** (B3.1.1): a completed computation returns `d` exactly when `d` is the designated
plan, and an error exactly when a formation error holds, or the plan is not represented (`Cause.Formation`). -/
theorem designate_iff {n : Nat} {b : Plan Θ X} {r : Except Cause (Plan Θ X)} (h : designate Γ n b = some r) :
    (∀ d, r = .ok d ↔ Designated Γ b d) ∧ ((∃ c, r = .error c) ↔ ∃ c, Γ.Faulty b.skel c) := by
  obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 h
  rcases r' with c | t
  · have hf := placement_error hr
    exact ⟨fun d => ⟨fun e => (nomatch e), fun hd => absurd hf (hd.1 c)⟩, fun _ => ⟨c, hf⟩, fun _ => ⟨c, rfl⟩⟩
  · obtain ⟨h₁, h₂⟩ := placement_ok hr
    have hd : Designated Γ b (b.insert (endsIn t)) := ⟨h₁, _, h₂, rfl⟩
    exact ⟨fun d => ⟨fun e => by cases e; exact hd, fun h => congrArg _ (designated_unique hd h)⟩,
      fun ⟨_, e⟩ => (nomatch e), fun ⟨c, hc⟩ => absurd hc (h₁ c)⟩

/-- **The designation does not read the contracts** (B3.1.1; B3.5.5, step 5): two base plans with one skeleton, under two
systems of contracts, receive the same ends at the same boundaries, or the same errors. No verdict of the legality is a
premise. -/
theorem designated_skel {Θ' : Contracts} {X' : Type} {b d : Plan Θ X} {b' : Plan Θ' X'} (hs : b.skel = b'.skel) :
    (Designated Γ b d → ∃ ins, d = b.insert ins ∧ Designated Γ b' (b'.insert ins)) ∧
      ∀ n, placement Γ b.skel n = placement Γ b'.skel n := by
  refine ⟨fun ⟨h, ins, hi, e⟩ => ⟨ins, e, ?_⟩, fun n => by rw [hs]⟩
  exact ⟨fun c => hs ▸ h c, ins, hs ▸ hi, rfl⟩

/-! ## The insertion keeps the base plan (B3.1.1) -/

theorem isFins_finsOf : ∀ {es : List EndOp}, es ≠ [] → (finsOf es : Plan Θ X).isFins = true
  | [], h => absurd rfl h
  | [e], _ => rfl
  | e :: e' :: es, _ => by
    show (Plan.isFin _ && (finsOf (e' :: es)).isFins) = true
    rw [isFins_finsOf (by simp)]
    rfl

theorem erase_before {es : List EndOp} {p : Plan Θ X} : (before es p).erase = p.erase := by
  unfold before
  split
  · rfl
  · rename_i h; simp only [Plan.erase, isFins_finsOf h, ite_true]

/-- A base plan has no list of ends to remove. -/
theorem base_isFin {p : Plan Θ X} (h : p.skel.Base) : p.isFin = false := by
  cases p with
  | op o x p q => cases o <;> first | rfl | exact h.1.elim
  | _ => rfl

theorem weave_isFin {ins : Slot → List EndOp} {ws : List (Option Way)} {ℓ : Nat} {p : Plan Θ X} (h : p.skel.Base)
    (v : Option (Option Way)) (i : Nat) : (p.weave ins ws ℓ v i).isFin = false := by
  cases p with
  | op o x p q =>
    simp only [Plan.weave]
    split
    · cases o <;> first | rfl | exact h.1.elim
    · split <;> rfl
  | scope d p => simp only [Plan.weave]; split <;> rfl
  | _ => rfl

theorem weave_isFins {ins : Slot → List EndOp} {ws : List (Option Way)} {ℓ : Nat} {p : Plan Θ X} (h : p.skel.Base)
    (v : Option (Option Way)) (i : Nat) : (p.weave ins ws ℓ v i).isFins = false := by
  cases p with
  | op o x p q =>
    simp only [Plan.weave]
    split
    · cases o <;> first | rfl | exact h.1.elim
    · split
      · rfl
      · cases o <;> first | rfl | exact h.1.elim
  | seq p q =>
    show (Plan.isFin _ && Plan.isFins _) = false
    rw [weave_isFin h.1]
    rfl
  | scope d p => simp only [Plan.weave]; split <;> rfl
  | _ => rfl

theorem base_isFins {p : Plan Θ X} (h : p.skel.Base) : p.isFins = false := by
  cases p with
  | seq p q => show (Plan.isFin _ && Plan.isFins _) = false; rw [base_isFin h.1]; rfl
  | op o x p q => exact base_isFin h
  | _ => rfl

theorem erase_block {ℓ : Nat} {x : Option Nat} {p : Plan Θ X}
    (h : ∀ o y a e q r, p = .seq (.op o y (.seq a e) q) r → (o.skel.isCas && r.isFins) = false) :
    (Plan.block ℓ x p).erase = .block ℓ x p.erase := by
  conv => lhs; unfold Plan.erase
  split
  all_goals first
    | contradiction
    | (rename_i h' _ _ _; exact (h' _ _ _ rfl).elim)
    | (rename_i e; injection e with e₁ e₂ e₃; subst e₁ e₂ e₃
       first
       | rfl
       | (rw [h _ _ _ _ _ _ rfl]; rfl))

theorem erase_base {p : Plan Θ X} (h : p.skel.Base) : p.erase = p := by
  induction p with
  | op o x p q ihp ihq => simp only [Plan.erase, ihp h.2.1, ihq h.2.2]
  | seq p q ihp ihq =>
    simp only [Plan.erase, base_isFins (p := p) h.1, base_isFins (p := q) h.2, ihp h.1, ihq h.2]
    rfl
  | cond t p q ihp ihq => simp only [Plan.erase, ihp h.1, ihq h.2]
  | loop p ih => simp only [Plan.erase, ih h]
  | block ℓ x p ih =>
    rw [erase_block (by rintro o y a e q r rfl; rw [base_isFins (p := r) h.2, Bool.and_false]), ih h]
  | scope d p ih => simp only [Plan.erase, show d.ends = [] from h.1, ite_true, ih h.2]
  | register a p ih => simp only [Plan.erase, ih h.2]
  | edge w p q => exact h.elim
  | _ => rfl

theorem erase_choose {f : Option Way → Plan Θ X} {p : Plan Θ X} : ∀ {ws : List (Option Way)},
    (choose f p ws).erase = p.erase
  | [] => rfl
  | w :: ws => by simp only [choose, Plan.erase]; exact erase_choose

theorem erase_weave {ins : Slot → List EndOp} {ws : List (Option Way)} {ℓ : Nat} {p : Plan Θ X} (h : p.skel.Base) :
    ∀ (v : Option (Option Way)) (i : Nat), (p.weave ins ws ℓ v i).erase = p := by
  induction p with
  | op o x p q ihp ihq =>
    intro v i
    simp only [Plan.weave]
    split
    · simp only [Plan.erase, erase_before, ihp h.2.1, ihq h.2.2]
    · rename_i he
      split
      · rename_i d hd
        simp only [Plan.erase, hd, SHead.isCas, Bool.true_and, isFins_finsOf he, ite_true, erase_before, ihp h.2.1, ihq h.2.2]
      · have hf : ∀ (p q : Plan Θ X), (Plan.op o x p q).isFins = false := fun p q => by
          cases o <;> first | rfl | exact h.1.elim
        simp only [Plan.erase, hf, isFins_finsOf he, ite_true, erase_before, ihp h.2.1, ihq h.2.2]
        rfl
  | seq p q ihp ihq =>
    intro v i
    simp only [Plan.weave, Plan.erase, weave_isFins (p := p) h.1, weave_isFins (p := q) h.2, ihp h.1, ihq h.2]
    rfl
  | cond t p q ihp ihq => intro v i; simp only [Plan.weave, Plan.erase, erase_before, ihp h.1, ihq h.2]
  | loop p ih => intro v i; simp only [Plan.weave, Plan.erase, ih h]
  | block ℓ' x p ih =>
    intro v i
    simp only [Plan.weave]
    rw [erase_block, ih h]
    intro o y a e q r he
    cases p with
    | seq p₁ p₂ =>
      simp only [Plan.weave, Plan.seq.injEq] at he
      rw [← he.2, weave_isFins h.2, Bool.and_false]
    | op o' x' p₁ p₂ =>
      simp only [Plan.weave] at he
      split at he
      · cases he
      · split at he
        · cases he
        · rename_i hn
          injection he with he _
          injection he with he _ _ _
          subst he
          have : o'.skel.isCas = false := by
            unfold SHead.isCas
            split
            · rename_i d hd; exact absurd hd (hn d)
            · rfl
          rw [this, Bool.false_and]
    | scope d p => simp only [Plan.weave] at he; split at he <;> cases he
    | _ => cases he
  | scope d p ih =>
    intro v i
    have hd : d.ends = [] := h.1
    simp only [Plan.weave]
    split
    · simp only [Plan.erase, hd, ite_true, erase_before, ih h.2]
    · rename_i he
      simp only [Plan.erase, he, ite_false, hd, ite_true, erase_before, ih h.2]
  | register a p ih => intro v i; simp only [Plan.weave, Plan.erase, erase_choose, erase_base h.2]
  | edge w p q => exact h.elim
  | _ => intros; rfl

/-- **The insertion keeps the base plan** (B3.1.1; B3.5.5, step 3): without the inserted ends, the designated plan is the
base plan, with every explicit and structural operation at its place. -/
theorem erase_insert {ins : Slot → List EndOp} {b : Plan Θ X} (h : b.skel.Base) : (b.insert ins).erase = b := by
  unfold Plan.insert
  rw [erase_before, erase_weave h]

theorem erase_designated {b d : Plan Θ X} (h : Designated Γ b d) : d.erase = b := by
  obtain ⟨hc, ins, -, rfl⟩ := h
  exact erase_insert (Classical.byContradiction fun hb => hc .prepared hb)

end

end Ern.ControlFlow
