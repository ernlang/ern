import Ern.ControlFlow.AlphaJudge

/-!
# The computed results commute with a renaming of the source (B3.1.1, B3.5.7, B3.6.5; P26)

* `causes_ren`: the computed formation errors are the renamed ones, in the same order;
* `designate_ren`: `Designate` returns the renamed designated plan, or the renamed error;
* `judge_ren`: the verdict is the same one, with its unmet obligations at the renamed nodes.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The exploration -/

section
variable {V W : Type} [DecidableEq V] [DecidableEq W] {g : V → W} {Q : V → Prop}

omit [DecidableEq V] [DecidableEq W] in
theorem mem_map_on (hi : ∀ u v, Q u → Q v → g u = g v → u = v) {l : List V} (hl : ∀ v ∈ l, Q v) {v : V} (hv : Q v) : g v ∈ l.map g ↔ v ∈ l :=
  List.mem_map.trans ⟨fun ⟨_, hu, e⟩ => hi _ _ (hl _ hu) hv e ▸ hu, fun h => ⟨v, h, rfl⟩⟩

theorem idxOf_map_on (hi : ∀ u v, Q u → Q v → g u = g v → u = v) {v : V} (hv : Q v) : ∀ {l : List V}, (∀ v ∈ l, Q v) → (l.map g).idxOf (g v) = l.idxOf v
  | [], _ => rfl
  | u :: l, hl => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_on hi hv fun v h => hl v (.tail _ h)]
    by_cases h : u = v
    · simp [h]
    · have : g u ≠ g v := fun e => h (hi _ _ (hl u (.head _)) hv e)
      simp [h, this]

theorem explore_map {next : V → List V} {next' : W → List W} (hQ : ∀ v, Q v → ∀ u ∈ next v, Q u) (hi : ∀ u v, Q u → Q v → g u = g v → u = v)
    (hn : ∀ v, Q v → next' (g v) = (next v).map g) : ∀ {n : Nat} {seen todo : List V}, (∀ v ∈ seen, Q v) → (∀ v ∈ todo, Q v) →
    explore next' n (seen.map g) (todo.map g) = (explore next n seen todo).map (·.map g)
  | n, seen, [], _, _ => by cases n <;> rfl
  | 0, _, _ :: _, _, _ => rfl
  | n + 1, seen, v :: todo, hs, ht => by
    have hv := ht v (.head _)
    have ht' : ∀ u ∈ todo, Q u := fun u h => ht u (.tail _ h)
    simp only [List.map_cons, explore, mem_map_on hi hs hv]
    split
    · exact explore_map hQ hi hn hs ht'
    · rw [hn v hv, ← List.map_append]
      exact explore_map hQ hi hn (seen := v :: seen) (List.forall_mem_cons.2 ⟨hv, hs⟩)
        fun u h => (List.mem_append.1 h).elim (hQ v hv u) (ht' u)

omit [DecidableEq V] [DecidableEq W] in
theorem flatMap_same {h h' : V → List W} : ∀ {l : List V}, (∀ v ∈ l, h v = h' v) → l.flatMap h = l.flatMap h'
  | [], _ => rfl
  | v :: l, e => by rw [List.flatMap_cons, List.flatMap_cons, e v (.head _), flatMap_same fun v hv => e v (.tail _ hv)]

omit [DecidableEq V] [DecidableEq W] in
theorem filterMap_same {h h' : V → Option W} : ∀ {l : List V}, (∀ v ∈ l, h v = h' v) → l.filterMap h = l.filterMap h'
  | [], _ => rfl
  | v :: l, e => by rw [List.filterMap_cons, List.filterMap_cons, e v (.head _), filterMap_same fun v hv => e v (.tail _ hv)]

end

section
variable {f : Alpha} {Γ : Decls} {P : Skel}

open Decls

/-! ## The formation errors (B3.5.7) -/

def Arc.ren (f : Alpha) (e : Arc) : Arc := { e with from? := f.edge e.from? }
def Explored.ren (f : Alpha) (F : Explored) : Explored := { F with spots := F.spots.map f.spot }

theorem rowAt_ren {vs : List Spot} (hv : ∀ v ∈ vs, Γ.Reached P v) {v : Spot} (h : Γ.Reached P v) :
    rowAt (Γ.ren f) (P.ren f) (vs.map f.spot) (f.spot v) = rowAt Γ P vs v := by
  have hl : ((P.ren f).succ (f.spot v).1).map (fun e => let l := (Γ.ren f).link (P.ren f) (f.spot v) e; (⟨(vs.map f.spot).idxOf l.dst, l.map, l.new⟩ : Link Nat Role)) =
      (P.succ v.1).map fun e => let l := Γ.link P v e; ⟨vs.idxOf l.dst, l.map, l.new⟩ := by
    show ((P.ren f).succ (v.1.ren f)).map _ = _
    rw [Skel.succ_ren, List.map_map]
    refine List.map_congr_left fun e he => ?_
    have hr : Γ.Reached P (Γ.link P v e).dst := .step h (List.mem_map_of_mem he)
    simp only [Function.comp, show (Γ.ren f).link (P.ren f) (f.spot v) (e.1, e.2.ren f) = _ from link_ren]
    exact congrArg (fun i => (⟨i, _, _⟩ : Link Nat Role)) (idxOf_map_on (Q := Γ.Reached P) (fun u v hu hv => spot_inj hu hv) hr hv)
  unfold rowAt
  rw [hl]
  simp only [Alpha.spot, uses_ren, persist_ren, sups_ren, bars_ren]

/-- The computed flow of the renamed source, with the same solution (B3.5.2–4). -/
theorem exploreFlow_ren {n : Nat} : exploreFlow (Γ.ren f) (P.ren f) n = (exploreFlow Γ P n).map (·.ren f) := by
  have he : explore ((Γ.ren f).next (P.ren f)) n [] [(Γ.ren f).init (P.ren f)] = (explore (Γ.next P) n [] [Γ.init P]).map (·.map f.spot) := by
    rw [init_ren]
    exact explore_map (Q := Γ.Reached P) (seen := []) (todo := [Γ.init P]) (fun v hv u hu => .step hv hu) (fun u v hu hv => spot_inj hu hv)
      (fun v _ => next_ren) (fun _ h => by cases h) fun v h => by rw [List.mem_singleton.1 h]; exact .start
  unfold exploreFlow
  rw [he]
  cases hx : explore (Γ.next P) n [] [Γ.init P] with
  | none => rfl
  | some vs =>
    have hv : ∀ v ∈ vs, Γ.Reached P v := fun v h => (explore_iff hx v).1 h
    simp only [Option.map_some, Option.bind_some, List.map_map]
    have hm : vs.map (rowAt (Γ.ren f) (P.ren f) (vs.map f.spot) ∘ f.spot) = vs.map (rowAt Γ P vs) := List.map_congr_left fun v h => rowAt_ren hv (hv v h)
    rw [hm, Option.map_map]; rfl

section
variable {F : Explored} (hF : ∀ v, v ∈ F.spots ↔ Γ.Reached P v)
include hF

theorem at_ren {v : Spot} (hv : Γ.Reached P v) : (F.ren f).at' (f.spot v) = F.at' v := by
  show entryOf F.table ((F.spots.map f.spot).idxOf (f.spot v)) = _
  rw [idxOf_map_on (Q := Γ.Reached P) (fun u v hu hv => spot_inj hu hv) hv fun v h => (hF v).1 h]; rfl

theorem steps_ren : (F.ren f).steps (Γ.ren f) (P.ren f) = (F.steps Γ P).map (·.ren f) := by
  unfold Explored.steps
  rw [List.map_cons, List.map_flatMap, init_ren, at_ren hF .start]
  refine congrArg (_ :: ·) ?_
  show (F.spots.map f.spot).flatMap _ = _
  rw [List.flatMap_map]
  refine flatMap_same fun v hv => ?_
  have hr := (hF v).1 hv
  show ((P.ren f).succ (v.1.ren f)).map _ = _
  rw [Skel.succ_ren, List.map_map, List.map_map]
  refine List.map_congr_left fun e he => ?_
  have hr' : Γ.Reached P (Γ.link P v e).dst := .step hr (List.mem_map_of_mem he)
  simp only [Function.comp, show (Γ.ren f).link (P.ren f) (f.spot v) (e.1, e.2.ren f) = _ from link_ren, at_ren hF hr]
  rw [show ((Γ.link P v e).dst.1.ren f, (Γ.link P v e).dst.2.ren f) = f.spot (Γ.link P v e).dst from rfl, at_ren hF hr']
  rfl

end

section
variable {e : Arc}

theorem cohort_ren : (e.ren f).cohort (Γ.ren f) (P.ren f) = e.cohort Γ P := by
  have hl : ∀ r, Lapses (Γ.ren f) (P.ren f) (· ∈ e.before) (· ∈ e.after.1) ((Γ.ren f).linkOf (P.ren f) (f.edge e.from?)) r ↔
      Lapses Γ P (· ∈ e.before) (· ∈ e.after.1) (Γ.linkOf P e.from?) r := fun r => by
    rw [linkOf_ren]; unfold Lapses
    exact and_congr open_ren (and_congr individual_ren Iff.rfl)
  have hi : ∀ u r, (Γ.ren f).Inside (P.ren f) ((Γ.ren f).linkOf (P.ren f) (f.edge e.from?)).dst.2 u r ↔ Γ.Inside P (Γ.linkOf P e.from?).dst.2 u r := fun u r => by
    rw [linkOf_ren]; exact inside_ren
  have hr : ((Γ.ren f).linkOf (P.ren f) (f.edge e.from?)).dst.2.roles = (Γ.linkOf P e.from?).dst.2.roles := by rw [linkOf_ren]; rfl
  unfold Arc.cohort
  simp only [Arc.ren, hl, hr, hi]

theorem needs_ren {n : Nat} : ∀ {l : List Role}, (e.ren f).needs (Γ.ren f) (P.ren f) n l = e.needs Γ P n l
  | [] => rfl
  | r :: l => by
    have hp : pulls (Γ.ren f) (P.ren f) ((Γ.linkOf P e.from?).dst.2.ren f) = pulls Γ P (Γ.linkOf P e.from?).dst.2 := by
      funext ars r; simp only [pulls, sups_ren, bars_ren]
    simp only [Arc.needs, needs_ren (l := l)]
    simp only [Arc.ren, linkOf_ren, Alpha.spot, hp, reach_ren]

theorem before_ren? {need : Role → List Role} {a b : Role} : (e.ren f).before? (Γ.ren f) (P.ren f) need a b = e.before? Γ P need a b := by
  unfold Arc.before?
  simp only [Arc.ren, linkOf_ren, Alpha.spot, reach_ren, bars_ren, descends_ren, part_ren]
  rfl

theorem queue_ren {n : Nat} : (e.ren f).queue (Γ.ren f) (P.ren f) n = e.queue Γ P n := by
  unfold Arc.queue
  simp only [cohort_ren, needs_ren]
  refine congrArg (fun g => Option.map g _) (funext fun t => ?_)
  rw [show (e.ren f).before? (Γ.ren f) (P.ren f) (fun r => (pick t r).getD []) = e.before? Γ P fun r => (pick t r).getD [] from funext fun a => funext fun b => before_ren?]
  simp only [Arc.ren, linkOf_ren]; rfl

theorem arc_faults_ren {q : Option (List Role)} (he : Γ.Edge P e.from?) : (e.ren f).faults (Γ.ren f) (P.ren f) q = (e.faults Γ P q).map (·.ren f) := by
  have ho : ∀ r, ((Γ.linkOf P e.from?).dst.2.ren f).operands r = [] ↔ (Γ.linkOf P e.from?).dst.2.operands r = [] := fun r => by
    have h := fun o' => operands_ren (f := f) (names_sorted (linkOf_reached he)) (r := r) (o' := o')
    simp only [List.eq_nil_iff_forall_not_mem]
    exact ⟨fun h' o hm => h' _ ((h _).2 ⟨o, hm, rfl⟩), fun h' o' hm => by obtain ⟨o, hm, -⟩ := (h o').1 hm; exact h' o hm⟩
  unfold Arc.faults
  simp only [cohort_ren]
  simp only [Arc.ren, linkOf_ren, Alpha.spot, open_ren, ho, boundary_ren, nodeOf_ren, List.map_append, List.map_filterMap]
  refine congr (congrArg _ (congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_)) ?_
  · exact congrArg (fun g => List.filterMap g _) (funext fun r => by split <;> rfl)
  · split <;> rfl
  · exact congrArg (fun g => List.filterMap g _) (funext fun r => by split <;> rfl)
  · split <;> rfl

end

/-- The ordered edges of the renamed flow. -/
def ordersRen (f : Alpha) (l : List (Arc × Option (List Role))) : List (Arc × Option (List Role)) := l.map fun t => (t.1.ren f, t.2)

theorem orders_arcs_ren {n : Nat} : ∀ {L : List Arc}, orders (Γ.ren f) (P.ren f) n (L.map (·.ren f)) = (orders Γ P n L).map (ordersRen f)
  | [] => rfl
  | e :: L => by
    simp only [List.map_cons, orders, queue_ren, orders_arcs_ren (L := L)]
    cases e.queue Γ P n with
    | none => rfl
    | some q => cases orders Γ P n L <;> rfl

section
variable {F : Explored} (hF : ∀ v, v ∈ F.spots ↔ Γ.Reached P v)
include hF

theorem faults_ren : (F.ren f).faults (Γ.ren f) (P.ren f) = (F.faults Γ P).map (·.ren f) := by
  unfold Explored.faults
  rw [List.map_flatMap]
  show (F.spots.map f.spot).flatMap _ = _
  rw [List.flatMap_map]
  refine flatMap_same fun v hv => ?_
  have hr := (hF v).1 hv
  rw [List.map_append]
  refine congr (congrArg _ ?_) ?_
  · have hc := fun i => collides_ren (f := f) (Γ := Γ) (P := P) (n := v.1) (s := v.2) (i := i)
    have hrep : ∀ i, (P.ren f).onLex (Skel.enlist i) (v.1.kont.map (·.ren f)) = none ↔ P.onLex (Skel.enlist i) v.1.kont = none := fun i => by
      rw [Skel.onLex_ren (f := f) (g := Skel.enlist i) fun A => by unfold Skel.enlist; show (if i ∈ A.acts then _ else _) = _; split <;> rfl]
      cases P.onLex (Skel.enlist i) v.1.kont <;> simp
    obtain ⟨⟨cur, kont⟩, s⟩ := v
    cases cur with
    | run i =>
      simp only [Alpha.spot, Node.ren, SCur.ren] at hc ⊢
      simp only [Skel.sub_ren, hc, List.map_append]
      refine congr (congrArg _ ?_) (by split <;> rfl)
      cases P.sub i with
      | none => rfl
      | some p =>
        cases p with
        | op h x p q => cases h <;> rfl
        | register a p =>
          simp only [Option.map_some, Skel.ren, hrep]
          split <;> rfl
        | _ => rfl
    | _ => rfl
  · rw [show (f.spot v).1 = v.1.ren f from rfl, asks_ren]
    cases Γ.asks P v.1 with
    | none => rfl
    | some t =>
      obtain ⟨i, os⟩ := t
      have ex' : ∀ {Q' Q : Opd → Prop}, (∀ o, Q' (o.ren f) ↔ Q o) → ((∃ o ∈ os.map (·.ren f), Q' o) ↔ ∃ o ∈ os, Q o) := fun h => by
        constructor
        · rintro ⟨o', hm, hq⟩; obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm; exact ⟨o, ho, (h o).1 hq⟩
        · rintro ⟨o, hm, hq⟩; exact ⟨o.ren f, List.mem_map_of_mem hm, (h o).2 hq⟩
      have h₁ : (∃ o ∈ os.map (·.ren f), (f.spot v).2.desig o = none) ↔ ∃ o ∈ os, v.2.desig o = none :=
        ex' fun o => by rw [show (f.spot v).2 = v.2.ren f from rfl, Sym.desig_ren]
      have h₂ : ((Γ.ren f).route i = [] ∧ ∃ o ∈ os.map (·.ren f), Decls.Stored (f.spot v).2 o) ↔ (Γ.route i = [] ∧ ∃ o ∈ os, Decls.Stored v.2 o) :=
        and_congr List.map_eq_nil_iff (ex' fun o => stored_ren)
      have h₃ : (∃ v' ∈ (F.ren f).spots, v.1.ren f = v'.1 ∧ ∃ o ∈ os.map (·.ren f), (f.spot v).2.desig o ≠ v'.2.desig o) ↔
          ∃ v' ∈ F.spots, v.1 = v'.1 ∧ ∃ o ∈ os, v.2.desig o ≠ v'.2.desig o := by
        have hd : ∀ u : Spot, (∃ o ∈ os.map (·.ren f), (f.spot v).2.desig o ≠ (f.spot u).2.desig o) ↔ ∃ o ∈ os, v.2.desig o ≠ u.2.desig o := fun u =>
          ex' fun o => by rw [show (f.spot v).2 = v.2.ren f from rfl, show (f.spot u).2 = u.2.ren f from rfl, Sym.desig_ren, Sym.desig_ren]
        constructor
        · rintro ⟨w, hw, e, h⟩
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
          exact ⟨u, hu, (node_eq hr ((hF u).1 hu)).1 e, (hd u).1 h⟩
        · rintro ⟨u, hu, e, h⟩
          exact ⟨f.spot u, List.mem_map_of_mem hu, (node_eq hr ((hF u).1 hu)).2 e, (hd u).2 h⟩
      simp only [Option.map_some, h₁, h₂, h₃, List.map_append]
      refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_ <;> split <;> rfl

theorem forks_ren : (F.ren f).forks = F.forks.map (·.ren f) := by
  unfold Explored.forks
  rw [List.map_flatMap]
  show (F.spots.map f.spot).flatMap _ = _
  rw [List.flatMap_map]
  refine flatMap_same fun v hv => ?_
  have hr := (hF v).1 hv
  rw [at_ren hF hr, List.map_filterMap]
  refine congrArg (fun g => List.filterMap g _) (funext fun r => ?_)
  cases r with
  | val u => rfl
  | aut a =>
    have h : (∃ v' ∈ (F.ren f).spots, (f.spot v).1 = v'.1 ∧ Forked (f.spot v).2 v'.2 a) ↔ ∃ v' ∈ F.spots, v.1 = v'.1 ∧ Forked v.2 v'.2 a := by
      constructor
      · rintro ⟨w, hw, h₁, h₂⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
        exact ⟨u, hu, (node_eq hr ((hF u).1 hu)).1 h₁, h₂⟩
      · rintro ⟨u, hu, h₁, h₂⟩
        exact ⟨f.spot u, List.mem_map_of_mem hu, (node_eq hr ((hF u).1 hu)).2 h₁, h₂⟩
    simp only [h]; split <;> rfl

end

theorem slots_ren {l : List (Arc × Option (List Role))} : slots (P.ren f) (ordersRen f l) = slots P l := by
  unfold slots ordersRen
  rw [List.filterMap_map]
  refine congrArg (List.foldl _ _) (congrArg (fun g => List.filterMap g _) (funext fun t => boundary_ren))

theorem placed_ren {l : List (Arc × Option (List Role))} (hl : ∀ t ∈ l, Γ.Edge P t.1.from?) {p : Slot} :
    placed (Γ.ren f) (P.ren f) (ordersRen f l) p = none ↔ placed Γ P l p = none := by
  -- the lists of requests at the boundary
  let L := (l.filter fun t => decide (boundary P t.1.from? = some p)).map fun t => ((Γ.linkOf P t.1.from?).dst.2, t.2.getD [])
  have hL : ((ordersRen f l).filter fun t => decide (boundary (P.ren f) t.1.from? = some p)).map (fun t => (((Γ.ren f).linkOf (P.ren f) t.1.from?).dst.2, t.2.getD [])) =
      L.map fun t => (t.1.ren f, t.2) := by
    unfold ordersRen
    rw [List.filter_map, List.map_map, List.map_map]
    refine congr (congrArg _ (funext fun t => ?_)) (List.filter_congr fun t _ => ?_)
    · simp only [Function.comp, Arc.ren, linkOf_ren]; rfl
    · simp only [Function.comp, Arc.ren, boundary_ren]
  have hs : ∀ t ∈ L, t.1.names.Pairwise fun a b => NKey.lt a.1 b.1 = true := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact names_sorted (linkOf_reached (hl u (List.mem_filter.1 hu).1))
  have hn : (∃ es, ∀ t ∈ L.map (fun t => (t.1.ren f, t.2)), t.1.Names es t.2) ↔ (∃ es, ∀ t ∈ L, t.1.Names es t.2) ∨ L = [] := by
    constructor
    · rintro ⟨es', h⟩
      by_cases hne : L = []
      · exact .inr hne
      · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨es, -, rfl⟩ := (names_ren (hs t ht)).1 (h _ (List.mem_map_of_mem ht))
        exact .inl ⟨es, fun u hu => (names_map (hs u hu)).1 (h _ (List.mem_map_of_mem hu))⟩
    · rintro (⟨es, h⟩ | e)
      · refine ⟨es.map (·.ren f), fun t' ht' => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
        exact (names_map (hs t ht)).2 (h t ht)
      · exact ⟨[], fun t ht => by rw [e] at ht; cases ht⟩
  have key : ∀ {N : List Nat} {M : List (Sym × List Role)}, serve N M = none ↔ M ≠ [] ∧ ¬ ∃ es, ∀ t ∈ M, t.1.Names es t.2 := fun {N M} =>
    ⟨serve_none, fun h => by
      cases hx : serve N M with
      | none => rfl
      | some es => exact absurd ⟨es, (serve_some hx).1⟩ h.2⟩
  show serve _ _ = none ↔ serve _ L = none
  rw [hL, key, key, hn]
  simp only [ne_eq, List.map_eq_nil_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun h => h₂ (.inl h)⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, fun h => h.elim h₂ h₁⟩⟩

theorem orders_from {n : Nat} : ∀ {L : List Arc} {l : List (Arc × Option (List Role))}, orders Γ P n L = some l → ∀ t ∈ l, t.1 ∈ L
  | [], l, h, t, ht => by cases h; cases ht
  | e :: L, l, h, t, ht => by
    simp only [orders, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨q, -, l', hl, rfl⟩ := h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .head _
    · exact .tail _ (orders_from hl t ht)

/-- **The computed formation errors of the renamed source are those of the source, in the same order** (B3.5.7; P26). -/
theorem causes_ren {F : Explored} {l : List (Arc × Option (List Role))} (hF : ∀ v, v ∈ F.spots ↔ Γ.Reached P v) (hl : ∀ t ∈ l, Γ.Edge P t.1.from?) :
    causes (Γ.ren f) (P.ren f) (F.ren f) (ordersRen f l) = (causes Γ P F l).map (·.ren f) := by
  unfold causes
  simp only [List.map_append, faults_ren hF, forks_ren hF, slots_ren]
  refine congr (congrArg _ (congr (congrArg _ (congr (congrArg _ rfl) ?_)) rfl)) ?_
  · rw [List.map_flatMap]
    unfold ordersRen
    rw [List.flatMap_map]
    exact flatMap_same fun t ht => arc_faults_ren (hl t ht)
  · rw [List.map_filterMap]
    refine congrArg (fun g => List.filterMap g _) (funext fun p => ?_)
    simp only [placed_ren hl]; split <;> rfl

section
variable {Θ : Contracts} {X : Type}

/-- The renamed result of `Designate`. -/
def renamed (f : Alpha) : Except Cause (Plan Θ X) → Except Cause (Plan Θ X)
  | .ok d => .ok (d.ren f)
  | .error c => .error (c.ren f)

theorem designate_error {n : Nat} {b : Plan Θ X} {c : Cause} : designate Γ n b = some (.error c) ↔
    (∃ i, b.skel.called = some i ∧ c = .calls i) ∨ b.skel.called = none ∧
    ((¬ b.skel.Base ∧ c = .prepared) ∨ b.skel.Base ∧ ∃ F, exploreFlow Γ b.skel n = some F ∧ ∃ l, orders Γ b.skel n (F.steps Γ b.skel) = some l ∧
      (causes Γ b.skel F l).head? = some c) := by
  unfold designate placement
  cases hcl : b.skel.called with
  | some i =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, or_false]
    exact ⟨fun h => by cases h; rfl, fun h => by rw [h]; rfl⟩
  | none =>
  simp only [reduceCtorEq, false_and, exists_false, false_or, true_and]
  by_cases hb : b.skel.Base
  · simp only [hb, ite_true, not_true, false_and, false_or, true_and, Option.map_eq_some_iff, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, ⟨F, hF, l, hl, rfl⟩, he⟩
      refine ⟨F, hF, l, hl, ?_⟩
      cases hc : causes Γ b.skel F l with
      | nil => rw [hc] at he; cases he
      | cons c' cs => rw [hc] at he; cases he; rfl
    · rintro ⟨F, hF, l, hl, hc⟩
      refine ⟨_, ⟨F, hF, l, hl, rfl⟩, ?_⟩
      cases hx : causes Γ b.skel F l with
      | nil => rw [hx] at hc; cases hc
      | cons c' cs => rw [hx] at hc; cases hc; rfl
  · simp only [hb, ite_false, not_false_eq_true, true_and, false_and, or_false]
    exact ⟨fun h => by cases h; rfl, fun h => by rw [h]; rfl⟩

/-- **`Designate` commutes with a renaming of the source** (B3.1.1; P26): the plan or the error that it returns for the renamed source is the
renamed one. -/
theorem designate_ren {n m : Nat} {b : Plan Θ X} {r r' : Except Cause (Plan Θ X)} (h : designate Γ n b = some r)
    (h' : designate (Γ.ren f) m (b.ren f) = some r') : r' = renamed f r := by
  have h := designate_mono (Nat.le_max_left n m) h
  have h' := designate_mono (Nat.le_max_right n m) h'
  cases r with
  | ok d => exact ((designate_iff h').1 _).2 (designated_ren (((designate_iff h).1 d).1 rfl))
  | error c =>
    refine Option.some.inj (h'.symm.trans (designate_error.2 ?_))
    have hcl : (b.ren f).skel.called = b.skel.called := by rw [Plan.skel_ren, Skel.called_ren]
    rw [hcl]
    rcases designate_error.1 h with ⟨i, hi, rfl⟩ | ⟨hn, ⟨hb, rfl⟩ | ⟨hb, F, hF, l, hl, hc⟩⟩
    · exact .inl ⟨i, hi, rfl⟩
    all_goals refine .inr ⟨hn, ?_⟩
    · exact .inl ⟨by rwa [Plan.skel_ren, Skel.base_ren], rfl⟩
    · have hs := (exploreFlow_spec hF).1
      refine .inr ⟨by rwa [Plan.skel_ren, Skel.base_ren], F.ren f, by rw [Plan.skel_ren, exploreFlow_ren, hF]; rfl, ordersRen f l, ?_, ?_⟩
      · rw [Plan.skel_ren, steps_ren hs, orders_arcs_ren, hl]; rfl
      · rw [Plan.skel_ren, causes_ren hs fun t ht => ((steps_spec hF).1 _ (orders_from hl t ht)).1, List.head?_map, hc]; rfl

/-! ## The verdict (B3.6.5–6) -/

variable {G : Rules}

theorem solve_nodes {p : Plan Θ X} {n m : Nat} {R R' : List Node} {T T' : Tab} (h : (p.flow Γ G).solve n = some (R, T))
    (h' : ((p.ren f).flow (Γ.ren f) (G.ren f)).solve m = some (R', T')) : R' = R.map (·.ren f) := by
  have h := FSys.solve_mono h (Nat.le_max_left n m)
  have h' := FSys.solve_mono h' (Nat.le_max_right n m)
  unfold FSys.solve at h h'
  obtain ⟨R₁, hR, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e
  obtain ⟨R₂, hR', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h'; cases e
  have hf : ((p.ren f).flow (Γ.ren f) (G.ren f)).first = (p.flow Γ G).first.ren f := by
    show (p.ren f).skel.first = p.skel.first.ren f; rw [Plan.skel_ren, Skel.first_ren]
  rw [hf] at hR'
  have := explore_map (g := (·.ren f)) (Q := (p.flow Γ G).Reached) (next := fun v => ((p.flow Γ G).succ v).map (·.2))
    (next' := fun v => (((p.ren f).flow (Γ.ren f) (G.ren f)).succ v).map (·.2)) (fun v hv u hu => hv.step hu) (fun u v hu hv => node_inj hu hv)
    (fun v _ => by
      show ((p.ren f).skel.succ (v.ren f)).map _ = _
      rw [Plan.skel_ren, Skel.succ_ren, List.map_map, List.map_map]; rfl)
    (n := max n m) (seen := []) (todo := [(p.flow Γ G).first]) (fun _ h => by cases h) fun v h => by rw [List.mem_singleton.1 h]; exact .start
  rw [hR] at this
  exact Option.some.inj (hR'.symm.trans this)

/-- **The computed unmet obligations of the renamed plan are those of the plan, in the same order, at the renamed nodes** (B3.6.6; P26). -/
theorem check_ren {p : Plan Θ X} {n m : Nat} {l l' : List (Node × Clause)} (h : p.check Γ G n = some l)
    (h' : (p.ren f).check (Γ.ren f) (G.ren f) m = some l') : l' = l.map fun t => (t.1.ren f, t.2) := by
  obtain ⟨⟨R, T⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨R', T'⟩, hr', rfl⟩ := Option.map_eq_some_iff.1 h'
  have e := solve_nodes hr hr'
  subst e
  obtain ⟨hR, hT⟩ := FSys.solve_iff hr
  obtain ⟨hR', hT'⟩ := FSys.solve_iff hr'
  unfold Plan.unmet
  simp only [List.flatMap_map, List.map_flatMap]
  refine flatMap_same fun v hv => ?_
  have hr₀ := (hR v).1 hv
  obtain ⟨S, hS, hf⟩ := hT v hr₀
  obtain ⟨S', hS', hf'⟩ := hT' (v.ren f) (flow_reached.2 ⟨v, hr₀, rfl⟩)
  rw [hS, hS', obls_ren]
  have hc : ∀ φ : Query, (φ.ren f).chk S' false = φ.chk S false := fun φ => by
    rw [Bool.eq_iff_iff, Query.chk_iff, Query.chk_iff, may_ren]
    exact ⟨Query.may_mono fun a b h => (hf a b).2 ((flows_ren hr₀).1 ((hf' _ b).1 h)), Query.may_mono fun a b h => (hf' _ b).2 ((flows_ren hr₀).2 ((hf a b).1 h))⟩
  show ((dues f _).filter _).map _ = _
  unfold dues
  rw [List.filter_map, List.map_map, List.map_map, List.filter_congr fun c _ => (hc c.2)]
  rfl

/-- The renamed verdict. -/
def verdictRen (f : Alpha) : Except Cause (List (Node × Clause)) → Except Cause (List (Node × Clause))
  | .ok l => .ok (l.map fun t => (t.1.ren f, t.2))
  | .error c => .error (c.ren f)

/-- **The verdict commutes with a renaming of the source** (B3.6.5–6, B3.7; P26): for the renamed source it is the renamed formation error, or the
same unmet obligations at the renamed nodes. In particular a source and its renamings are accepted together. -/
theorem judge_ren {n m : Nat} {b : Plan Θ X} {r r' : Except Cause (List (Node × Clause))} (h : judge Γ G n b = some r)
    (h' : judge (Γ.ren f) (G.ren f) m (b.ren f) = some r') : r' = verdictRen f r := by
  unfold judge at h h'
  split at h
  · rename_i d hd
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    split at h'
    · rename_i d' hd'
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 h'
      cases designate_ren hd hd'
      rw [Rules.on_ren] at hl'
      exact congrArg _ (check_ren hl hl')
    · rename_i c hd'; cases designate_ren hd hd'
    · cases h'
  · rename_i c hd
    cases h
    split at h'
    · rename_i d' hd'; cases designate_ren hd hd'
    · rename_i c' hd'; cases h'; cases designate_ren hd hd'; rfl
    · cases h'
  · cases h

end

end

end Ern.ControlFlow
