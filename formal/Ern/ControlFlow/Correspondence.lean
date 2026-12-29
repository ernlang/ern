import Ern.ControlFlow.Stowing
import Ern.ControlFlow.Matching

/-!
# The designations of a literal, from its fields to what it stores (B6.3.2–4)

The history before the boundary gives each reservation with the authority and the place that the source of its field designated (`Matched`). The requests of the engagement are then read under the names of the boundary: each O3 ends the
reservation of a field, each fresh O1 `Modify` is on the place of its source, and each O8 stores the reservation itself for a `&x`, and the replacement drawn from this same source for a `&mut`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {L : Literal Θ Empty} {T : ResultSlot Θ} {st : Shared} {c f N : Nat} {V₀ : Content} {env₀ env : Env}

/-- Inside the engagement (B6.3.2; B6.3.4): the requests that remain are the last ones of the literal; the names are those of the boundary, but those of the replacements; and each replacement whose O1 is done is on the place that its source designated at the boundary. -/
structure Faithful (L : Literal Θ Empty) (env₀ : Env) (_ : Shared) (env : Env) (l : List (Head Θ Empty × Option Nat)) : Prop where
  rest : l <:+ L.engagement
  same : ∀ y, (∀ v ∈ L.moves, v.taken ≠ y) → env y = env₀ y
  drawn : ∀ v ∈ L.moves, (.derive v.src .modify, some v.taken) ∈ l ∨ ∃ a b p, env v.taken = some (.desig a p) ∧ v.src.eval env₀ = some (.desig b p)

/-- The requests of an engagement: the O3 of a reservation to replace, the O1 of a replacement, or a request of the establishment of a field. -/
theorem mem_engagement {h : Head Θ Empty × Option Nat} (hh : h ∈ L.engagement) :
    (∃ v ∈ L.moves, h = (.release (.var v.held), none)) ∨ (∃ v ∈ L.moves, h = (.derive v.src .modify, some v.taken)) ∨ ∃ x ∈ L.fields, h ∈ (x.takes.established x.into : List (Head Θ Empty × Option Nat)) := by
  rw [Literal.engagement_moves] at hh
  rcases List.mem_append.1 hh with hh | hh
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hh; exact .inl ⟨v, hv, rfl⟩
  · rcases List.mem_append.1 hh with hh | hh
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hh; exact .inr (.inl ⟨v, hv, rfl⟩)
    · simp only [establishing, Option.toList_none, List.map_nil, List.nil_append] at hh
      exact .inr (.inr (List.mem_flatMap.1 hh))

theorem established_binds {t : Feeding} {d : Opd} : ∀ h ∈ (t.established d : List (Head Θ Empty × Option Nat)), h.2 = none := fun h hh => by
  cases t <;> simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
  · rcases hh with rfl | rfl <;> rfl
  all_goals subst hh; rfl

/-- The source of a field reads no name of the literal: it designates what it designated at the boundary. -/
theorem Faithful.source (hL : L.Formed) (hF : Faithful L env₀ st env l) {x : Field Θ Empty} (hx : x ∈ L.fields) : x.takes.source.eval env = x.takes.source.eval env₀ :=
  agree_eval (got := L.moves) (fun _ h => h) hF.same fun y hy => (hL.fixed x hx y hy).1

theorem Faithful.into (hL : L.Formed) (hF : Faithful L env₀ st env l) {x : Field Θ Empty} (hx : x ∈ L.fields) : x.into.eval env = x.into.eval env₀ :=
  agree_eval (got := L.moves) (fun _ h => h) hF.same fun y hy => (hL.fixed x hx y hy).2

/-- **Each request of the engagement keeps these links** (B6.3.4). -/
theorem faithful_kept (hL : L.Formed) : Lasting (Faithful L env₀) L T c f V₀ N env₀ := by
  intro st st' env h l d o w _ _ _ _ hr _ hs hF
  have hrest : l <:+ L.engagement := (List.suffix_cons h l).trans hF.rest
  have hsrc : ∀ {v : Moving}, v ∈ L.moves → v.src.eval env = v.src.eval env₀ := fun {v} hv => by
    obtain ⟨x, hx, ht⟩ := Literal.mem_moves.1 hv
    have := hF.source hL hx; rwa [ht, v.source] at this
  have plain : h.2 = none → (∀ v ∈ L.moves, h ≠ (.derive v.src .modify, some v.taken)) → Faithful L env₀ st' (bind env h.2 (result st.S d o).2) l := fun h₁ h₂ => by
    rw [h₁, show bind env none (result st.S d o).2 = env from rfl]
    exact ⟨hrest, hF.same, fun v hv => (hF.drawn v hv).imp_left fun hm => (List.mem_cons.1 hm).resolve_left fun e => h₂ v hv e.symm⟩
  rcases mem_engagement (hF.rest.subset (.head _)) with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨x, hx, hh⟩
  · exact plain rfl fun _ _ => nofun
  · have hr : (((v.src.eval env).bind LVal.desig?).map fun t => (Req.core (.derive t.1 t.2 .modify) : Req Θ Empty)) = some (.core d) := hr
    obtain ⟨⟨b, p⟩, hv', hd⟩ := Option.map_eq_some_iff.1 hr
    cases hd
    have hb : v.src.eval env = some (.desig b p) := by
      cases hu : v.src.eval env with
      | none => rw [hu] at hv'; cases hv'
      | some u => rw [hu] at hv'; cases u <;> cases hv'; rfl
    have henv : ∀ y, bind env (some v.taken) (result st.S (.derive b p .modify : Demand Θ) o).2 y = if y = v.taken then some (.desig st.S.A.length p) else env y := fun _ => rfl
    refine ⟨hrest, fun y hy => ?_, fun u hu => ?_⟩
    · rw [henv, ite_eq_right (Ne.symm (hy v hv))]; exact hF.same y hy
    · by_cases e : u = v
      · subst e; exact .inr ⟨_, b, p, by rw [henv, ite_eq_left rfl], (hsrc hu).symm.trans hb⟩
      · have hne : u.taken ≠ v.taken := pairwise_all (fun _ _ => Ne.symm) (moves_apart hL) u hu v hv e
        rcases hF.drawn u hu with hm | ⟨a, b', p', g₁, g₂⟩
        · exact .inl ((List.mem_cons.1 hm).resolve_left fun e => hne (Option.some.inj (congrArg Prod.snd e)))
        · exact .inr ⟨a, b', p', by rw [henv, ite_eq_right hne]; exact g₁, g₂⟩
  · refine plain (established_binds h hh) fun v _ e => ?_
    have := established_binds h hh; rw [e] at this; cases this

/-- What the establishment of a field asks for in the element `q` (B5.4.1; B6.3.2), with the names `env₀` of the boundary: the O4 through the replacement, on the place of the source, and its O3; the O8 of the reservation itself for a `&x`; for a `&mut`, that of the replacement, on the place of
the source; the O10 of what was read; the O4 of a nested production. -/
def Feeding.Establishes (T : ResultSlot Θ) (q : Nat) (env₀ env : Env) : Feeding → Demand Θ → Prop
  | .move o _ t, d => ∃ a b p, env t = some (.desig a p) ∧ o.eval env₀ = some (.desig b p) ∧ (d = .transfer a p T.auth q ∨ d = .release a)
  | .share _ h, d => ∃ e p, env₀ h = some (.desig e p) ∧ d = .install e T.auth q
  | .lend o _ t, d => ∃ a b p, env t = some (.desig a p) ∧ o.eval env₀ = some (.desig b p) ∧ d = .install a T.auth q
  | .copy _ y, d => ∃ vs, env₀ y = some (.data vs) ∧ d = .write T.auth q vs
  | .nested o, d => ∃ a p, o.eval env₀ = some (.desig a p) ∧ d = .transfer a p T.auth q

/-- During the establishments, every replacement is drawn. -/
theorem Faithful.placed (hF : Faithful L env₀ st env (h :: l)) : (∃ v ∈ L.moves, h = (.release (.var v.held), none)) ∨ (∃ v ∈ L.moves, h = (.derive v.src .modify, some v.taken)) ∨
    (∃ x ∈ L.fields, h ∈ (x.takes.established x.into : List (Head Θ Empty × Option Nat))) ∧ ∀ v ∈ L.moves, ∃ a b p, env v.taken = some (.desig a p) ∧ v.src.eval env₀ = some (.desig b p) := by
  obtain ⟨pre, hpre⟩ := hF.rest
  rw [Literal.engagement_moves, ← List.append_assoc] at hpre
  have early : h ∈ L.moves.map (fun v => ((.release (.var v.held), none) : Head Θ Empty × Option Nat)) ++ L.moves.map (fun v => (.derive v.src .modify, some v.taken)) →
      (∃ v ∈ L.moves, h = (.release (.var v.held), none)) ∨ ∃ v ∈ L.moves, h = (.derive v.src .modify, some v.taken) := fun hh => by
    rcases List.mem_append.1 hh with hh | hh <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hh
    · exact .inl ⟨v, hv, rfl⟩
    · exact .inr ⟨v, hv, rfl⟩
  have late : (∀ g ∈ h :: l, g ∈ (establishing none L.fields : List (Head Θ Empty × Option Nat))) → (∃ x ∈ L.fields, h ∈ (x.takes.established x.into : List (Head Θ Empty × Option Nat))) ∧
      ∀ v ∈ L.moves, ∃ a b p, env v.taken = some (.desig a p) ∧ v.src.eval env₀ = some (.desig b p) := fun hin => by
    have each : ∀ g ∈ h :: l, ∃ x ∈ L.fields, g ∈ (x.takes.established x.into : List (Head Θ Empty × Option Nat)) := fun g hg => by
      have := hin g hg
      simp only [establishing, Option.toList_none, List.map_nil, List.nil_append] at this
      exact List.mem_flatMap.1 this
    refine ⟨each h (.head _), fun v hv => (hF.drawn v hv).resolve_left fun hm => ?_⟩
    obtain ⟨x, -, hx⟩ := each _ hm
    cases established_binds _ hx
  rcases List.append_eq_append_iff.1 hpre with ⟨m, h₁, h₂⟩ | ⟨m, h₁, h₂⟩
  · cases m with
    | nil => exact .inr (.inr (late fun g hg => by rw [h₂] at hg; exact hg))
    | cons g m =>
      obtain ⟨rfl, -⟩ := List.cons.inj h₂
      exact (early (by rw [h₁]; exact List.mem_append_right _ (.head _))).imp_right .inl
  · exact .inr (.inr (late fun g hg => by rw [h₂]; exact List.mem_append_right _ hg))

/-- **Each request of the engagement, under the designations of the boundary** (B6.3.2; B6.3.4): the O3 of the reservation of a field, the fresh O1 `Modify` on the authority and the place that its source designated, or what the establishment of a field asks for, in its own element. -/
theorem faithful_request (hL : L.Formed) (hR : Resolved L T N env₀) (hF : Faithful L env₀ st env (h :: l)) {d : Demand Θ} (hr : h.1.request env = some (.core d)) :
    (∃ v ∈ L.moves, ∃ e p, env₀ v.held = some (.desig e p) ∧ d = .release e) ∨ (∃ v ∈ L.moves, ∃ b p, v.src.eval env₀ = some (.desig b p) ∧ d = .derive b p .modify) ∨
      ∃ x ∈ L.fields, x.takes.Establishes T (T.place + x.part) env₀ env d := by
  have hsrc : ∀ {v : Moving}, v ∈ L.moves → v.src.eval env = v.src.eval env₀ := fun {v} hv => by
    obtain ⟨x, hx, ht⟩ := Literal.mem_moves.1 hv
    have := hF.source hL hx; rwa [ht, v.source] at this
  have desig : ∀ {o : Opd} {u : Nat × Nat}, (o.eval env).bind LVal.desig? = some u → o.eval env = some (.desig u.1 u.2) := fun {o u} hu => by
    cases ho : o.eval env with
    | none => rw [ho] at hu; cases hu
    | some w => rw [ho] at hu; cases w <;> cases hu; rfl
  have held : ∀ {x : Field Θ Empty} {y : Nat}, x ∈ L.fields → ((∃ u : Moving, x.takes = u.takes ∧ u.held = y) ∨ ∃ o, x.takes = .share o y) → env y = env₀ y := fun hx hy => hF.same _ fun v hv => taken_held hL hv hx hy
  rcases hF.placed with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨⟨x, hx, hh⟩, hd⟩
  · obtain ⟨x, hx, ht⟩ := Literal.mem_moves.1 hv
    simp only [Head.request, Option.map_eq_some_iff] at hr
    obtain ⟨⟨e, p⟩, hu, hr⟩ := hr
    cases hr
    exact .inl ⟨v, hv, e, p, (held hx (.inl ⟨v, ht, rfl⟩)).symm.trans (desig hu), rfl⟩
  · simp only [Head.request, Option.map_eq_some_iff] at hr
    obtain ⟨⟨b, p⟩, hu, hr⟩ := hr
    cases hr
    exact .inr (.inl ⟨v, hv, b, p, (hsrc hv).symm.trans (desig hu), rfl⟩)
  · refine .inr (.inr ⟨x, hx, ?_⟩)
    have hinto : (x.into.eval env).bind LVal.desig? = some (T.auth, T.place + x.part) := by rw [hF.into hL hx, hR.into x hx]; rfl
    have hsr := hF.source hL hx
    have drawn : ∀ {v : Moving}, x.takes = v.takes → ∃ a b p, env v.taken = some (.desig a p) ∧ v.src.eval env₀ = some (.desig b p) := fun ht => hd _ (Literal.mem_moves.2 ⟨x, hx, ht⟩)
    cases ht : x.takes with
    | move o y t =>
      rw [ht] at hh; simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
      obtain ⟨a, b, p, h₁, h₂⟩ := drawn (ht.trans Moving.of_move)
      have h₁ : env t = some (.desig a p) := h₁
      refine ⟨a, b, p, h₁, h₂, ?_⟩
      rcases hh with rfl | rfl
      · simp only [Head.request, hinto, show (Opd.var t).eval env = _ from h₁, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
        exact .inl hr.symm
      · simp only [Head.request, show (Opd.var t).eval env = _ from h₁, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
        exact .inr hr.symm
    | share o y =>
      rw [ht] at hh; simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh
      simp only [Head.request, hinto, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
      obtain ⟨⟨e, p⟩, hu, rfl⟩ := hr
      exact ⟨e, p, (held hx (.inr ⟨o, ht⟩)).symm.trans (desig (Option.bind_eq_some_iff.2 hu)), rfl⟩
    | lend o y t =>
      rw [ht] at hh; simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh
      obtain ⟨a, b, p, h₁, h₂⟩ := drawn (ht.trans Moving.of_lend)
      have h₁ : env t = some (.desig a p) := h₁
      simp only [Head.request, hinto, show (Opd.var t).eval env = _ from h₁, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
      exact ⟨a, b, p, h₁, h₂, hr.symm⟩
    | copy o y =>
      rw [ht] at hh; simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh
      have hy : env y = env₀ y := hF.same _ fun v hv e => by
        obtain ⟨x', hx', ht'⟩ := Literal.mem_moves.1 hv
        obtain rfl := names_apart hL hx' hx (y := y) (by rw [ht', v.names, ← e]; exact .tail _ (.head _)) (by rw [ht]; exact .head _)
        obtain ⟨o', h', t', b⟩ := v; rw [ht] at ht'; cases b <;> cases ht'
      simp only [Head.request, hinto, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨vs, ⟨u, hu, hv⟩, hr⟩ := hr
      cases hr
      have hu : env y = some u := hu
      refine ⟨vs, ?_, rfl⟩
      rw [← hy, hu]; cases u <;> cases hv; rfl
    | nested o =>
      rw [ht] at hh hsr; simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh
      simp only [Head.request, hinto, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
      obtain ⟨⟨a, p⟩, hu, rfl⟩ := hr
      exact ⟨a, p, hsr.symm.trans (desig (Option.bind_eq_some_iff.2 hu)), rfl⟩

/-- The designation of each field of a formed literal is fixed once (B5.4.1). -/
theorem Literal.Formed.steady (hL : L.Formed) {C : Plan Θ Empty} : (L.guarded C).Steady := by
  show (L.fields.flatMap _).Pairwise _
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, hL.sources.imp_of_mem fun {x x'} hx hx' hs t ht t' ht' o y e z hz => ?_⟩
  · refine List.pairwise_cons.2 ⟨fun _ _ _ _ => nofun, ?_⟩
    cases x.takes.position <;> simp
  · -- a later field spares the name of the source
    have hsrc : o = x.takes.source := by
      subst e
      rcases List.mem_cons.1 ht with ht | ht
      · cases ht
      · obtain ⟨a, ha, ht⟩ := List.mem_map.1 ht
        cases hx₁ : x.takes <;> rw [hx₁] at ha <;> simp only [Feeding.position, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil] at ha <;> subst ha <;> cases ht <;> rfl
    subst hsrc
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact hs z hz
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht'
      have hn : a.2 ∈ L.names := by
        refine List.mem_flatMap.2 ⟨x', hx', ?_⟩
        cases hx₁ : x'.takes <;> rw [hx₁] at ha <;> simp only [Feeding.position, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil] at ha <;> subst ha <;> exact .head _
      refine ⟨fun e => ?_, trivial, trivial⟩
      have := (hL.fixed x hx _ hn).1
      cases Option.some.inj e
      cases hx₁ : x.takes.source <;> rw [hx₁] at hz this <;> cases hz <;> exact this rfl

/-- The conditions `J` and `J'` go together through an engagement. -/
theorem Lasting.and {J J' : Shared → Env → List (Head Θ Empty × Option Nat) → Prop} (h : Lasting J L T c f V₀ N env₀) (h' : Lasting J' L T c f V₀ N env₀) : Lasting (fun st env l => J st env l ∧ J' st env l) L T c f V₀ N env₀ :=
  fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ hj => ⟨h h₁ h₂ h₃ h₄ h₅ h₆ h₇ hj.1, h' h₁ h₂ h₃ h₄ h₅ h₆ h₇ hj.2⟩

end

section
variable {P : Program Θ Empty} {m : Mach} {L : Literal Θ Empty} {T : ResultSlot Θ} {C : Plan Θ Empty} {c f : Nat}

/-- Inside the engagement of `L` in the context `c`, with the vacant leaves of the pointer fields that wait and the designations of the boundary. -/
abbrev Constructing (L : Literal Θ Empty) (T : ResultSlot Θ) (C : Plan Θ Empty) (K : List (Kont Θ Empty)) (c f : Nat) (V₀ : Content) (N : Nat) (env₀ : Env) : Config (Ctl Θ Empty) → Prop :=
  EngagedWith (fun st env l => Roomed L T c st env l ∧ Faithful L env₀ st env l) L T C K c f V₀ N env₀

/-- **The construction of an environment, from its boundary, on every execution** (B6.3.1–4; B8.2.1; S1 §63, §65). Under the conditions of the preparation and those of the pointer fields, at each state of the engagement:

* the request is the O3 of the reservation of a field, the fresh O1 `Modify` on the authority and the place that a source designated at the boundary, or the establishment of a field in its own element, under the same designations;
* an O4 is legal, and an O8 is legal, contract included.

On each prefix the engagement goes on, or it has been completed, with every field established. No success is assumed: a request without successor ends the prefix. -/
theorem literal_constructed (hP : InitContract P) (hL : L.Formed) {h₀ h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {i N M : Nat} {B : List Nat} {au : List (Nat × Nat)} {v : Env}
    {σ : Config (Ctl Θ Empty)} {st : RunState (Ctl Θ Empty)} {K' : List (Kont Θ Empty)} (hr₀ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ)) (hone : Unlaunched h₀) (hlk : ∀ x ∈ h₀, ¬ x.2.Locks) (hn : (L.guarded C).Names (upTo N M))
    (hi : EarlyInv (L.guarded C) c i K' f B N M (L.guarded C).stages [] au v σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hcur : q.cur = .run (L.guarded C).rest)
    (hk : q.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare) (hp : L.Prepared T f σ.st q.env) (hroom : L.Room T σ.st.S) (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h st) :
    let Inside := Constructing L T C (.scope ((L.guarded C).act i) :: K') c f σ.st.V σ.st.S.A.length q.env
    (∀ σ', Inside σ' → ∀ q', σ'.Q c = some q' → q'.cur ≠ .run C → ∀ d, request P q' = some (.core d) →
        ((∃ v ∈ L.moves, ∃ e p, q.env v.held = some (.desig e p) ∧ d = .release e) ∨ (∃ v ∈ L.moves, ∃ b p, v.src.eval q.env = some (.desig b p) ∧ d = .derive b p .modify) ∨
          ∃ x ∈ L.fields, x.takes.Establishes T (T.place + x.part) q.env q'.env d) ∧
        ((∃ a p b r, d = .transfer a p b r) ∨ (∃ a b r, d = .install a b r) → Legal c d σ'.st)) ∧
      (((∀ x ∈ h, Inside x.1) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → Inside σ') ∨
        ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧ (∀ x ∈ h₁, Inside x.1) ∧ Inside σ₁ ∧
          σ₁.Q c = some q₁ ∧ q₁.phase.User ∧ q₁.cur = .run C ∧ q₁.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare ∧ Setting L T f σ.st.V σ₁.st q₁.env L.fields [] none) := by
  have hal := run_alone hr₀ hone σ (.inl rfl)
  have hc : c = 0 := Classical.byContradiction fun hc => by rw [hal c hc] at hq; cases hq
  have hal' : ∀ d, d ≠ c → σ.Q d = none := fun d hd => hal d (hc ▸ hd)
  have hsole : ∀ d, d ≠ c → σ.st.S.stk d = [] := fun d hd => by
    refine Classical.byContradiction fun hne => ?_
    exact (hi.live d).2 (SC.live_of_stk hne) (hal' d hd)
  have hroomed : Roomed L T c σ.st q.env L.engagement := ⟨hsole, [], L.fields, _, rfl, Literal.engagement_moves.trans (List.append_assoc ..).symm, fun h hh x a => by
    rcases List.mem_append.1 hh with hh | hh <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 hh <;> nofun, hroom.vacant⟩
  have hfaith : Faithful L q.env σ.st q.env L.engagement := ⟨List.suffix_refl _, fun _ _ => rfl, fun v hv => .inl (by
    rw [Literal.engagement_moves]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun v => ((.derive v.src .modify, some v.taken) : Head Θ Empty × Option Nat)) hv)))⟩
  obtain ⟨hR, he⟩ := engaged_start_with (J := fun st env l => Roomed L T c st env l ∧ Faithful L q.env st env l) hL hn hi hq hcur hk (run_library hr₀ hlk) hal' hp ⟨hroomed, hfaith⟩
  refine ⟨fun σ' h' q' hq' hC d hr' => ?_, engaged_run_with hP.disjoint hL hR (Lasting.and (roomed_kept hL hR) (faithful_kept hL)) hr rfl he⟩
  obtain ⟨h₁, l, g₁, g₂, g₃, g₄⟩ := h'.asking hq' hr' hC
  refine ⟨faithful_request hL hR g₄ g₁, ?_⟩
  rintro (⟨a, p, b, r, rfl⟩ | ⟨a, b, r, rfl⟩)
  · exact engaged_legal hL hR h'.engaged hq' hr' hC
  · obtain ⟨B', hB⟩ := h'.stack
    exact (engaging_stows hL hR h'.kernel h'.lib hB hroom g₂ g₃ g₁).1

/-- **At the boundary, each field that has reserved its source is matched with its O1** (B5.4.1; B6.3.4): the fresh identity that its name is bound to is the one that the activation of the literal has acquired, at the position of this field, on the authority and the place that its source designated there; the source still designates them.
The same authority is due, on this place, held by the frame. -/
theorem fields_matched (hL : L.Formed) {i N M : Nat} {B : List Nat} {au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)} {K : List (Kont Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hi : EarlyInv (L.guarded C) c i K f B N M (L.guarded C).stages [] au v σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hk : q.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K).map Kont.bare)
    (hm : ∀ e ∈ au, ∃ o b p, Matched (L.guarded C) c i K h (L.guarded C).stages v q e.1 e.2 o b p) :
    ∀ x ∈ L.fields, ∀ y, x.reserved = some y → ∃ e b p, Matched (L.guarded C) c i K h (L.guarded C).stages v q y e x.takes.source b p ∧ q.env y = some (.desig e p) ∧ x.takes.source.eval q.env = some (.desig b p) ∧ Outstanding σ.st.S f e p := by
  intro x hx y hy
  have hau : au.map (·.1) = L.fields.filterMap Field.reserved := hi.names.trans early_reserves
  obtain ⟨⟨y', e⟩, he, rfl⟩ := List.mem_map.1 (show y ∈ au.map (·.1) by rw [hau]; exact List.mem_filterMap.2 ⟨x, hx, hy⟩)
  obtain ⟨o, b, p, hM⟩ := hm _ he
  obtain ⟨h₁, p', h₂, h₃⟩ := hi.taken _ he
  cases (Option.some.inj (hM.bound.symm.trans h₂))
  have hyx : y' ∈ x.takes.names := by
    unfold Field.reserved at hy
    cases ht : x.takes <;> rw [ht] at hy <;> cases hy <;> exact .head _
  have ho : o = x.takes.source := by
    obtain ⟨x', hx', ht | ⟨⟨hd, n⟩, ha, ht⟩⟩ := Literal.mem_early hM.stage
    · cases ht
    · cases ht
      have : y' ∈ x'.takes.names ∧ o = x'.takes.source := by
        cases ht : x'.takes <;> rw [ht] at ha <;> cases ha <;> exact ⟨.head _, rfl⟩
      rw [this.2, names_apart hL hx' hx this.1 hyx]
  subst ho
  have henv : EnvIn (shownBut σ.st.S au) ((L.guarded C).own v) q.env := by
    obtain ⟨q₀, hq₀, -, -, -, hpos⟩ := hi.pos
    cases Option.some.inj (hq₀.symm.trans hq); cases hpos <;> assumption
  exact ⟨e, b, p, hM, (henv.2 _ h₁).trans h₂, hM.still.eval hk, h₃⟩

end

end Ern.ControlFlow
