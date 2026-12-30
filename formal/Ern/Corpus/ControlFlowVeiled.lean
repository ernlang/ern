import Ern.Corpus.ControlFlowEngaged

/-!
# Control flow corpus: bindings that the data know in part (test module)

The data of an activation can say nothing of a name: that its value is one datum, no more (B1.4.6). A request that is formed on the known bindings is formed, and is the same, on the actual ones.

* `Below`: the bindings of `env₀` are among those of `env`; `request_below`, `bound_below`, `disciplined_below`: what is asked is the same;
* `Veiled`: the actual bindings, for the known ones and for the names of an unknown datum;
* `lacking`: the names that are gone.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- Each binding of `env₀` is one of `env`. -/
def Below (env₀ env : Env) : Prop := ∀ x v, env₀ x = some v → env x = some v

section
variable {Θ : Contracts} {X : Type} {env₀ env : Env} (hb : Below env₀ env)
include hb

theorem eval_below {o : Opd} {v : LVal} (h : o.eval env₀ = some v) : o.eval env = some v := by
  cases o with
  | lit => exact h
  | var x => exact hb x v h
  | nth x i =>
    simp only [Opd.eval] at h ⊢
    cases hx : env₀ x with
    | none => rw [hx] at h; cases h
    | some u => rw [hx] at h; rw [hb x u hx]; exact h

theorem sort_below {A : Type} {f : LVal → Option A} {o : Opd} {a : A} (h : (o.eval env₀).bind f = some a) : (o.eval env).bind f = some a := by
  obtain ⟨v, hv, hf⟩ := Option.bind_eq_some_iff.1 h
  rw [eval_below hb hv]; exact hf

theorem evalAll_below : ∀ {l : List Opd} {vs : List LVal}, evalAll env₀ l = some vs → evalAll env l = some vs
  | [], _, h => h
  | o :: l, _, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
    show (o.eval env).bind _ = _
    rw [eval_below hb hv]; show (evalAll env l).map _ = _; rw [evalAll_below hvs]; rfl

theorem desigsOf_below : ∀ {l : List Opd} {vs : List (Nat × Nat)}, desigsOf env₀ l = some vs → desigsOf env l = some vs
  | [], _, h => h
  | o :: l, _, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb hv]; show (desigsOf env l).map _ = _; rw [desigsOf_below hvs]; rfl

theorem capture_below : ∀ {l : List (Nat × Opd)} {vs : List (Nat × LVal)}, capture env₀ l = some vs → capture env l = some vs
  | [], _, h => h
  | (x, o) :: l, _, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
    show (o.eval env).bind _ = _
    rw [eval_below hb hv]; show (capture env l).map _ = _; rw [capture_below hvs]; rfl

theorem placesOf_below : ∀ {l : List Opd} {vs : List Nat}, placesOf env₀ l = some vs → placesOf env l = some vs
  | [], _, h => h
  | o :: l, _, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb hv]; show (placesOf env l).map _ = _; rw [placesOf_below hvs]; rfl

theorem regionsOf_below : ∀ {l : List (List Opd)} {vs : List (List Nat)}, regionsOf env₀ l = some vs → regionsOf env l = some vs
  | [], _, h => h
  | o :: l, _, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
    show (placesOf env o).bind _ = _
    rw [placesOf_below hb hv]; show (regionsOf env l).map _ = _; rw [regionsOf_below hvs]; rfl

theorem bound_below {c : Call} {t : Entering} (h : c.bound env₀ = some t) : c.bound env = some t := by
  obtain ⟨vs, h₁, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨is, h₂, h⟩ := Option.bind_eq_some_iff.1 h
  show (capture env c.args).bind _ = _
  rw [capture_below hb h₁]
  show (desigsOf env c.implicit).bind _ = _
  rw [desigsOf_below hb h₂]
  cases hd : c.dest with
  | none => rw [hd] at h; exact h
  | some d =>
    rw [hd] at h
    obtain ⟨t', h₃, h⟩ := Option.map_eq_some_iff.1 h
    show ((d.eval env).bind LVal.desig?).map _ = _
    rw [sort_below hb h₃]; exact congrArg some h

theorem ended_below {e : EndOp} {d : Demand Θ} (h : e.request env₀ = some d) : e.request env = some d := by
  cases e with
  | release o | endV o =>
    obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).map _ = _
    rw [sort_below hb h₁]; exact congrArg some h

/-- A request that the known bindings form is the one that the actual bindings form (B1.1.7). -/
theorem request_below {h : Head Θ X} {r : Req Θ X} (hr : h.request env₀ = some r) : h.request env = some r := by
  cases h with
  | value => exact hr
  | fin e =>
    obtain ⟨d, h₁, h⟩ := Option.map_eq_some_iff.1 hr
    show (e.request env).map _ = _
    rw [ended_below hb h₁]; exact congrArg some h
  | pure f args | ext x args =>
    obtain ⟨vs, h₁, h⟩ := Option.map_eq_some_iff.1 hr
    show (evalAll env args).map _ = _
    rw [evalAll_below hb h₁]; exact congrArg some h
  | readV o | follow o _ | endV o | observe o _ | derive o _ | release o | pin o =>
    obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 hr
    show ((o.eval env).bind LVal.desig?).map _ = _
    rw [sort_below hb h₁]; exact congrArg some h
  | join o =>
    obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 hr
    show ((o.eval env).bind LVal.one?).map _ = _
    rw [sort_below hb h₁]; exact congrArg some h
  | write o e | store o _ e | transfer o e | depend o e | install o e | unpin o e =>
    obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h₂, h⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb h₁, Option.bind_some, sort_below hb h₂]; exact congrArg some h
  | rmw o _ f args =>
    obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h₂, h⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb h₁, Option.bind_some, evalAll_below hb h₂]; exact congrArg some h
  | split o rs =>
    obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h₂, h⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb h₁, Option.bind_some, regionsOf_below hb h₂]; exact congrArg some h
  | cas o _ _ _ e n =>
    obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h₂, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, h₃, h⟩ := Option.map_eq_some_iff.1 h
    show ((o.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb h₁, Option.bind_some, sort_below hb h₂, Option.bind_some, sort_below hb h₃]; exact congrArg some h
  | mutex o =>
    obtain ⟨o', h₁, h⟩ := Option.map_eq_some_iff.1 hr
    show (o.bound fun d => (d.eval env).bind LVal.desig?).map _ = _
    have : (o.bound fun d => (d.eval env).bind LVal.desig?) = some o' := by
      cases o with
      | create m | acquire m _ | recover m =>
        obtain ⟨t, h₁, e⟩ := Option.map_eq_some_iff.1 h₁
        show ((m.eval env).bind LVal.desig?).map _ = _
        rw [sort_below hb h₁]; exact congrArg some e
      | unlock m g =>
        obtain ⟨t, h₁, e⟩ := Option.bind_eq_some_iff.1 h₁
        obtain ⟨u, h₂, e⟩ := Option.map_eq_some_iff.1 e
        show ((m.eval env).bind LVal.desig?).bind _ = _
        rw [sort_below hb h₁]; show ((g.eval env).bind LVal.desig?).map _ = _
        rw [sort_below hb h₂]; exact congrArg some e
    rw [this]; exact congrArg some h

/-- The needs of what is asked are the same (B3.2.2). -/
theorem needs_below {k : Ask Θ X} {ns : List Need} (hn : k.needs env₀ = some ns) : k.needs env = some ns := by
  cases k with
  | free | call => exact hn
  | unit u =>
    obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨u', h₂, h⟩ := Option.map_eq_some_iff.1 h
    show ((u.prov.eval env).bind LVal.desig?).bind _ = _
    rw [sort_below hb h₁, Option.bind_some, sort_below hb h₂]; exact congrArg some h
  | launch c F =>
    obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 hn
    show (c.bound env).map _ = _
    rw [bound_below hb h₁]; exact congrArg some h
  | head h =>
    have on : ∀ {o : Opd} {m : Mode}, (((o.eval env₀).bind LVal.desig?).map fun t => [Need.access t.1 [t.2] m]) = some ns → (((o.eval env).bind LVal.desig?).map fun t => [Need.access t.1 [t.2] m]) = some ns := fun h => by
      obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 h
      rw [sort_below hb h₁]; exact congrArg some h
    have held : ∀ {o : Opd}, (((o.eval env₀).bind LVal.desig?).map fun t => [Need.holder t.1]) = some ns → (((o.eval env).bind LVal.desig?).map fun t => [Need.holder t.1]) = some ns := fun h => by
      obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 h
      rw [sort_below hb h₁]; exact congrArg some h
    cases h with
    | value | pure | join | ext => exact hn
    | readV | follow | observe | store | rmw | cas | write | endV | depend | install | pin | unpin | derive => exact on hn
    | release => exact held hn
    | fin e =>
      cases e with
      | release => exact held hn
      | endV => exact on hn
    | split o rs =>
      obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨u, h₂, h⟩ := Option.map_eq_some_iff.1 h
      show ((o.eval env).bind LVal.desig?).bind _ = _
      rw [sort_below hb h₁, Option.bind_some, regionsOf_below hb h₂]; exact congrArg some h
    | transfer o e =>
      obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨u, h₂, h⟩ := Option.map_eq_some_iff.1 h
      show ((o.eval env).bind LVal.desig?).bind _ = _
      rw [sort_below hb h₁, Option.bind_some, sort_below hb h₂]; exact congrArg some h
    | mutex o =>
      obtain ⟨o', h₁, h⟩ := Option.map_eq_some_iff.1 hn
      show (o.bound fun d => (d.eval env).bind LVal.desig?).map _ = _
      have hm := request_below (Θ := Θ) (X := X) hb (h := .mutex o) (r := .core (.mutex o')) (by show (o.bound _).map _ = _; rw [h₁]; rfl)
      obtain ⟨o₁, h₂, e⟩ := Option.map_eq_some_iff.1 hm
      cases e
      rw [h₂]; exact congrArg some h

/-- **What respects a reserved authority on the known bindings respects it on the actual ones** (B4.6.2), if it forms a request there. -/
theorem disciplined_below {k : Ask Θ X} {Rs : Routes} {a : Nat} {s : S3} (h : Disciplined a s env₀ k Rs) (hf : ∀ d, k.request env = some (.core d) → k.request env₀ = some (.core d)) : Disciplined a s env k Rs := by
  obtain ⟨us, h₁, h₂⟩ := h
  refine ⟨us, ?_, fun d hd => h₂ d (hf d hd)⟩
  obtain ⟨ns, h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₁
  show (k.needs env).bind _ = _
  rw [needs_below hb h₃, Option.bind_some]
  have decl : ∀ {ns : List Need} {Rs : Routes} {us : List Use}, declared env₀ ns Rs = some us → declared env ns Rs = some us := fun {ns} => by
    induction ns with
    | nil => intro Rs us h; cases Rs with | nil => exact h | cons => cases h
    | cons n ns ih =>
      intro Rs us h
      cases Rs with
      | nil => cases h
      | cons R Rs =>
        obtain ⟨r, h₁, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨us', h₂, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨ds, h₃, e⟩ := Option.map_eq_some_iff.1 h₁
        show (routeOf env R).bind _ = _
        unfold routeOf
        rw [desigsOf_below hb h₃, Option.map_some, Option.bind_some, ih h₂, e]; exact congrArg some h
  exact decl h₄

end

/-! ## The bindings of the data -/

/-- The actual bindings `env` are those of `env₀`, and give one datum to each name of `fog`. -/
def Veiled (fog : List Nat) (env₀ env : Env) : Prop := Below env₀ env ∧ ∀ x ∈ fog, ∃ v, env x = some (.data [v])

theorem Veiled.refl {env : Env} : Veiled [] env env := ⟨fun _ _ h => h, nofun⟩

/-- The names without `xs`. -/
def lacking (xs : List Nat) (e : Names) : Names := e.filter fun t => decide (t.1 ∉ xs)

theorem look_lacking {xs : List Nat} {e : Names} {x : Nat} : look (lacking xs e) x = if x ∈ xs then none else look e x := by
  unfold look lacking
  induction e with
  | nil => simp
  | cons t e ih =>
    by_cases h : t.1 ∈ xs
    · rw [List.filter_cons_of_neg (by simpa using h), ih]
      split
      · rfl
      · rename_i hx
        rw [List.find?_cons_of_neg (by simpa using fun e : t.1 = x => hx (e ▸ h))]
    · rw [List.filter_cons_of_pos (by simpa using h)]
      by_cases e : t.1 = x
      · subst e; rw [ite_eq_right h, List.find?_cons_of_pos (by simp), List.find?_cons_of_pos (by simp)]
      · rw [List.find?_cons_of_neg (by simpa using e), List.find?_cons_of_neg (by simpa using e)]; exact ih

/-- The binding of a known value. -/
theorem Veiled.bind {fog : List Nat} {env₀ env : Env} (h : Veiled fog env₀ env) (x : Option Nat) (v : Option LVal) : Veiled (fog.filter fun y => decide (some y ≠ x)) (ControlFlow.bind env₀ x v) (ControlFlow.bind env x v) := by
  cases x with
  | none => exact ⟨h.1, fun y hy => h.2 y (List.mem_filter.1 hy).1⟩
  | some x =>
    cases v with
    | none => exact ⟨h.1, fun y hy => h.2 y (List.mem_filter.1 hy).1⟩
    | some v =>
      refine ⟨fun y u hy => ?_, fun y hy => ?_⟩
      · show (if y = x then _ else _) = _
        have hy : (if y = x then some v else env₀ y) = some u := hy
        split at hy
        · rename_i e; rw [ite_eq_left e]; exact hy
        · rename_i e; rw [ite_eq_right e]; exact h.1 y u hy
      · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hy
        obtain ⟨u, hu⟩ := h.2 y h₁
        exact ⟨u, (ite_eq_right fun e => of_decide_eq_true h₂ (congrArg some e)).trans hu⟩

/-- The binding of an unknown datum. -/
theorem Veiled.blur {fog : List Nat} {env₀ env : Env} (h : Veiled fog env₀ env) {x n : Nat} : Veiled (x :: fog) (unbind env₀ [x]) (ControlFlow.bind env (some x) (some (.data [n]))) := by
  refine ⟨fun y u hy => ?_, fun y hy => ?_⟩
  · have hy : (if y ∈ [x] then none else env₀ y) = some u := hy
    split at hy
    · cases hy
    · rename_i hne; exact (ite_eq_right fun e : y = x => hne (List.mem_singleton.2 e)).trans (h.1 y u hy)
  · show ∃ v, (if y = x then _ else _) = _
    split
    · exact ⟨n, rfl⟩
    · rename_i hne; exact h.2 y ((List.mem_cons.1 hy).resolve_left hne)

/-- The names that are gone (B2.8.1, step 5). -/
theorem Veiled.unbind {fog : List Nat} {env₀ env : Env} (h : Veiled fog env₀ env) (xs : List Nat) : Veiled (fog.filter fun y => decide (y ∉ xs)) (ControlFlow.unbind env₀ xs) (ControlFlow.unbind env xs) := by
  refine ⟨fun y u hy => ?_, fun y hy => ?_⟩
  · have hy : (if y ∈ xs then none else env₀ y) = some u := hy
    split at hy
    · cases hy
    · rename_i hne; exact (ite_eq_right hne).trans (h.1 y u hy)
  · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hy
    obtain ⟨u, hu⟩ := h.2 y h₁
    exact ⟨u, (ite_eq_right (of_decide_eq_true h₂)).trans hu⟩

/-- The captured values of an action (B2.7.3). -/
theorem Veiled.install {vs : List (Nat × LVal)} : ∀ {fog : List Nat} {env₀ env : Env}, Veiled fog env₀ env → Veiled (fog.filter fun y => decide (y ∉ vs.map (·.1))) (ControlFlow.install env₀ vs) (ControlFlow.install env vs) := by
  induction vs with
  | nil => intro fog env₀ env h; rw [List.filter_eq_self.2 fun y _ => by simp]; exact h
  | cons v vs ih =>
    intro fog env₀ env h
    have := ih (h.bind (some v.1) (some v.2))
    rw [List.filter_filter] at this
    rw [show (fog.filter fun y => decide (y ∉ (v :: vs).map (·.1))) = fog.filter fun y => decide (y ∉ vs.map (·.1)) && decide (some y ≠ some v.1) from List.filter_congr fun y _ => by
      simp only [List.map_cons, List.mem_cons, not_or, Option.some.injEq, ne_eq, Bool.decide_and]
      exact Bool.and_comm _ _]
    exact this

end Ern.Corpus.ControlFlow.Roles
