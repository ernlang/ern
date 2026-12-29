import Ern.ControlFlow.Capacity
import Ern.ControlFlow.Designated
import Ern.ControlFlow.Structured

/-!
# The formation, the hygiene and the capacity bound of a designated plan (B2.1.4, B2.6.1, B2.7.1, B3.1.1)

The inserted ends create no unit and register no action, and each one names a role by a name of the source. A designated plan has
then the bound of its base plan, and it keeps its formation and its hygiene.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type} {ins : Slot → List EndOp} {ws : List (Option Way)} {ℓ : Nat}

theorem bounds_finsOf : ∀ {es : List EndOp}, (finsOf es : Plan Θ X).bounds = (0, 0)
  | [] | [_] => rfl
  | _ :: e :: es => by
    show (max (max 0 0) (finsOf (e :: es) : Plan Θ X).bounds.1, max (max 0 0) (finsOf (e :: es) : Plan Θ X).bounds.2) = _
    rw [bounds_finsOf (es := e :: es)]; rfl

theorem bounds_before {es : List EndOp} {p : Plan Θ X} : (before es p).bounds = p.bounds := by
  unfold before; split
  · rfl
  · simp [Plan.bounds, bounds_finsOf]

theorem bounds_choose {f : Option Way → Plan Θ X} {p : Plan Θ X} (h : ∀ w, (f w).bounds = p.bounds) :
    ∀ {ws : List (Option Way)}, (choose f p ws).bounds = p.bounds
  | [] => rfl
  | w :: ws => by simp [choose, Plan.bounds, h, bounds_choose h]

/-- The inserted ends leave the bounds of a plan unchanged (B2.1.4). -/
theorem bounds_weave : ∀ {p : Plan Θ X} {v : Option (Option Way)} {i : Nat}, (p.weave ins ws ℓ v i).bounds = p.bounds
  | .op o x p q, v, i => by
    simp only [Plan.weave]
    split
    · simp only [Plan.bounds, bounds_before, bounds_weave (p := p), bounds_weave (p := q)]
    · split <;> simp [Plan.bounds, bounds_before, bounds_finsOf, bounds_weave (p := p), bounds_weave (p := q)]
  | .seq p q, v, i => by simp only [Plan.weave, Plan.bounds, bounds_weave (p := p), bounds_weave (p := q)]
  | .cond t p q, v, i => by
    simp only [Plan.weave, Plan.bounds, bounds_before, bounds_weave (p := p), bounds_weave (p := q)]
  | .loop p, v, i | .block _ _ p, v, i => by simp only [Plan.weave, Plan.bounds, bounds_weave (p := p)]
  | .scope d p, v, i => by
    simp only [Plan.weave]
    split
    · simp only [Plan.bounds, bounds_before, bounds_weave (p := p)]
    · simp [Plan.bounds, bounds_before, bounds_weave (p := p), ScopeDecl.around, ScopeDecl.size]
  | .register a p, v, i => by
    simp only [Plan.weave, Plan.bounds]
    rw [bounds_choose fun w => by rw [bounds_before, bounds_weave (p := p)]]
  | .edge _ _ _, _, _ | .skip, _, _ | .exit _ _, _, _ | .trap, _, _ | .intro _ _, _, _ | .call _, _, _ | .launch _ _, _, _ => rfl

variable {R : Reserve}

theorem tidy_finsOf : ∀ {es : List EndOp}, (∀ e ∈ es, e.Tidy R) → (finsOf es : Plan Θ X).Tidy R
  | [], _ => trivial
  | [e], h => ⟨by have := h e (List.mem_singleton_self _); cases e <;> exact this, trivial, trivial⟩
  | e :: e' :: es, h => ⟨⟨by have := h e (List.mem_cons_self ..); cases e <;> exact this, trivial, trivial⟩,
      tidy_finsOf fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem tidy_before {es : List EndOp} {p : Plan Θ X} (h : ∀ e ∈ es, e.Tidy R) (hp : p.Tidy R) : (before es p).Tidy R := by
  unfold before; split
  · exact hp
  · exact ⟨tidy_finsOf h, hp⟩

theorem tidy_choose {f : Option Way → Plan Θ X} {p : Plan Θ X} (h : ∀ w, (f w).Tidy R) (hp : p.Tidy R) :
    ∀ {ws : List (Option Way)}, (choose f p ws).Tidy R
  | [] => hp
  | _ :: _ => ⟨h _, tidy_choose h hp⟩

theorem tidy_weave (hi : ∀ s, ∀ e ∈ ins s, e.Tidy R) : ∀ {p : Plan Θ X} {v : Option (Option Way)} {i : Nat},
    p.Tidy R → (p.weave ins ws ℓ v i).Tidy R
  | .op o x p q, v, i, ⟨h, hp, hq⟩ => by
    have hp' : (before (ins (.after i true v)) (p.weave ins ws ℓ v (i + 1))).Tidy R := tidy_before (hi _) (tidy_weave hi hp)
    have hq' : (q.weave ins ws ℓ v (i + 1 + p.skel.size)).Tidy R := tidy_weave hi hq
    simp only [Plan.weave]
    split
    · exact ⟨h, hp', hq'⟩
    · split
      · exact ⟨⟨h, ⟨hp', fun _ e => nomatch e⟩, hq'⟩, tidy_finsOf (hi _)⟩
      · exact ⟨⟨h, hp', hq'⟩, tidy_finsOf (hi _)⟩
  | .seq p q, v, i, h => ⟨tidy_weave hi h.1, tidy_weave hi h.2⟩
  | .cond t p q, v, i, h => ⟨tidy_before (hi _) (tidy_weave hi h.1), tidy_before (hi _) (tidy_weave hi h.2)⟩
  | .loop p, v, i, h | .block _ _ p, v, i, h => tidy_weave (p := p) hi h
  | .scope d p, v, i, h => by
    simp only [Plan.weave]
    split
    · exact ⟨h.1, tidy_before (hi _) (tidy_weave hi h.2)⟩
    · refine ⟨⟨fun u hu => (nomatch hu), fun e he => ?_⟩, h.1, tidy_before (hi _) (tidy_weave hi h.2)⟩
      obtain ⟨w, -, he⟩ := List.mem_flatMap.1 he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact hi _ e' he'
  | .register a p, v, i, h => ⟨h.1, h.2.1, tidy_choose (fun w => tidy_before (hi _) (tidy_weave hi h.2.2)) h.2.2⟩
  | .edge _ _ _, _, _, h | .skip, _, _, h | .exit _ _, _, _, h | .trap, _, _, h | .intro _ _, _, _, h | .call _, _, _, h | .launch _ _, _, _, h => h

/-! ## Formation (B2.6.1, B2.7.1–3) -/

theorem sites_finsOf : ∀ {es : List EndOp}, (finsOf es : Plan Θ X).sites = []
  | [] | [_] => rfl
  | _ :: e :: es => sites_finsOf (es := e :: es)

theorem sites_before {es : List EndOp} {p : Plan Θ X} : (before es p).sites = p.sites := by
  unfold before; split
  · rfl
  · simp only [Plan.sites, sites_finsOf, List.nil_append]

theorem sites_choose {f : Option Way → Plan Θ X} {p : Plan Θ X} (h : ∀ w, (f w).sites = p.sites) :
    ∀ {ws : List (Option Way)}, (choose f p ws).sites = p.sites
  | [] => rfl
  | w :: _ => h w

/-- The inserted ends register nothing (B2.7.1). -/
theorem sites_weave : ∀ {p : Plan Θ X} {v : Option (Option Way)} {i : Nat}, (p.weave ins ws ℓ v i).sites = p.sites
  | .op o x p q, v, i => by
    simp only [Plan.weave]
    split
    · simp only [Plan.sites, sites_before, sites_weave (p := p), sites_weave (p := q)]
    · split <;> simp only [Plan.sites, sites_before, sites_finsOf, sites_weave (p := p), sites_weave (p := q), List.append_nil]
  | .seq p q, v, i => by simp only [Plan.weave, Plan.sites, sites_weave (p := p), sites_weave (p := q)]
  | .cond t p q, v, i => by
    simp only [Plan.weave, Plan.sites, sites_before, sites_weave (p := p), sites_weave (p := q)]
  | .loop p, v, i | .block _ _ p, v, i => by simp only [Plan.weave, Plan.sites, sites_weave (p := p)]
  | .scope d p, v, i => by
    simp only [Plan.weave]
    split <;> simp only [Plan.sites, sites_before, sites_weave (p := p), ite_true]
  | .register _ _, _, _ | .edge _ _ _, _, _ | .skip, _, _ | .exit _ _, _, _ | .trap, _, _ | .intro _ _, _, _ | .call _, _, _ | .launch _ _, _, _ => rfl

theorem formed_finsOf {T : List Nat} {l : Bool} : ∀ {es : List EndOp}, (finsOf es : Plan Θ X).Formed T l
  | [] => trivial
  | [_] => ⟨trivial, trivial⟩
  | _ :: e :: es => ⟨⟨trivial, trivial⟩, formed_finsOf (es := e :: es)⟩

theorem formed_before {T : List Nat} {l : Bool} {es : List EndOp} {p : Plan Θ X} (h : p.Formed T l) :
    (before es p).Formed T l := by
  unfold before; split
  · exact h
  · exact ⟨formed_finsOf, h⟩

theorem formed_choose {T : List Nat} {l : Bool} {f : Option Way → Plan Θ X} {p : Plan Θ X} (hp : p.Formed T l)
    (h : ∀ w, (f w).Formed T l ∧ (f w).sites = p.sites) : ∀ {ws : List (Option Way)}, (choose f p ws).Formed T l
  | [] => hp
  | w :: _ => ⟨(h w).1, formed_choose hp h, (h w).2.trans (sites_choose fun w => (h w).2).symm⟩

/-- The inserted ends keep the formation of a plan: the block that keeps the failure branch of a CAS apart has its own
target. -/
theorem formed_weave : ∀ {p : Plan Θ X} {v : Option (Option Way)} {i : Nat} {T : List Nat} {l : Bool},
    p.Formed T l → (p.weave ins ws ℓ v i).Formed T l
  | .op o x p q, v, i, T, l, h => by
    have hp : (before (ins (.after i true v)) (p.weave ins ws ℓ v (i + 1))).Formed T l := formed_before (formed_weave h.1)
    have hq : (q.weave ins ws ℓ v (i + 1 + p.skel.size)).Formed T l := formed_weave h.2
    simp only [Plan.weave]
    split
    · exact ⟨hp, hq⟩
    · split
      · exact ⟨⟨⟨hp.mono (fun _ => List.mem_cons_of_mem _) id, List.mem_cons_self⟩,
          hq.mono (fun _ => List.mem_cons_of_mem _) id⟩, formed_finsOf⟩
      · exact ⟨⟨hp, hq⟩, formed_finsOf⟩
  | .seq p q, v, i, T, l, h => ⟨formed_weave h.1, formed_weave h.2⟩
  | .cond t p q, v, i, T, l, h => ⟨formed_before (formed_weave h.1), formed_before (formed_weave h.2)⟩
  | .loop p, v, i, T, l, h | .block _ _ p, v, i, T, l, h => formed_weave (p := p) h
  | .scope d p, v, i, T, l, h => by
    have hp : (Plan.scope d (before (ins (.body i v)) (p.weave ins ws ℓ v (i + 1)))).Formed T l :=
      ⟨formed_before (formed_weave h.1), fun hr => by rw [sites_before, sites_weave]; exact h.2 hr⟩
    simp only [Plan.weave]
    split
    · exact hp
    · exact ⟨hp.mono (fun _ => id) (by simp), nofun⟩
  | .register a p, v, i, T, l, h => by
    have hs : ∀ w, (before (ins (.body i (some w))) (p.weave ins ws ℓ (some w) (i + 1))).sites = p.sites := fun w => by
      rw [sites_before, sites_weave]
    simp only [Plan.weave]
    exact ⟨h.1, formed_choose h.2.1 fun w => ⟨formed_before (formed_weave h.2.1), hs w⟩, fun hr => by
      rw [sites_choose hs]; exact h.2.2 hr⟩
  | .edge _ _ _, _, _, _, _, h | .skip, _, _, _, _, h | .exit _ _, _, _, _, _, h | .trap, _, _, _, _, h
  | .intro _ _, _, _, _, _, h | .call _, _, _, _, _, h | .launch _ _, _, _, _, _, h => h

/-! ## Calls (B3.6.3, B4.6.1) -/

theorem callFree_finsOf : ∀ {es : List EndOp}, (finsOf es : Plan Θ X).CallFree
  | [] => trivial
  | [_] => ⟨trivial, trivial⟩
  | _ :: e :: es => ⟨⟨trivial, trivial⟩, callFree_finsOf (es := e :: es)⟩

theorem callFree_before {es : List EndOp} {p : Plan Θ X} (h : p.CallFree) : (before es p).CallFree := by
  unfold before; split
  · exact h
  · exact ⟨callFree_finsOf, h⟩

theorem callFree_choose {f : Option Way → Plan Θ X} {p : Plan Θ X} (h : ∀ w, (f w).CallFree) (hp : p.CallFree) :
    ∀ {ws : List (Option Way)}, (choose f p ws).CallFree
  | [] => hp
  | _ :: _ => ⟨h _, callFree_choose h hp⟩

theorem callFree_weave : ∀ {p : Plan Θ X} {v : Option (Option Way)} {i : Nat}, p.CallFree → (p.weave ins ws ℓ v i).CallFree
  | .op o x p q, v, i, h => by
    have hp : (before (ins (.after i true v)) (p.weave ins ws ℓ v (i + 1))).CallFree := callFree_before (callFree_weave h.1)
    have hq : (q.weave ins ws ℓ v (i + 1 + p.skel.size)).CallFree := callFree_weave h.2
    simp only [Plan.weave]
    split
    · exact ⟨hp, hq⟩
    · split
      · exact ⟨⟨⟨hp, trivial⟩, hq⟩, callFree_finsOf⟩
      · exact ⟨⟨hp, hq⟩, callFree_finsOf⟩
  | .seq p q, v, i, h => ⟨callFree_weave h.1, callFree_weave h.2⟩
  | .cond t p q, v, i, h => ⟨callFree_before (callFree_weave h.1), callFree_before (callFree_weave h.2)⟩
  | .loop p, v, i, h | .block _ _ p, v, i, h => callFree_weave (p := p) h
  | .scope d p, v, i, h => by
    simp only [Plan.weave]
    split <;> exact callFree_before (callFree_weave (p := p) h)
  | .register a p, v, i, h => by
    simp only [Plan.weave]
    exact callFree_choose (p := p) (fun w => callFree_before (callFree_weave (p := p) h)) h
  | .edge _ _ _, _, _, h | .skip, _, _, h | .exit _ _, _, _, h | .trap, _, _, h | .intro _ _, _, _, h | .call _, _, _, h | .launch _ _, _, _, h => h

section
variable {Γ : Decls} {b d : Plan Θ X}

/-- **A designated plan has no call** (B3.6.3): the computation reports each one (`placement_call`), and inserts none. -/
theorem designated_callFree (h : Designated Γ b d) : b.CallFree ∧ d.CallFree := by
  have hb : b.CallFree := Plan.callFree_iff.2 (Option.eq_none_iff_forall_ne_some.2 fun i hi =>
    h.1 (.calls i) (b.skel.called_spec.1 i hi).2)
  obtain ⟨-, ins, -, rfl⟩ := h
  exact ⟨hb, callFree_before (callFree_weave hb)⟩

/-- **A designated plan keeps the formation of its base plan** (B2.6.1, B2.7.1–3, B3.1.1): the results on the executions of a
formed plan apply to it. -/
theorem designated_formed {T : List Nat} {l : Bool} (h : Designated Γ b d) (hb : b.Formed T l) : d.Formed T l := by
  obtain ⟨-, ins, -, rfl⟩ := h
  exact formed_before (formed_weave hb)

/-- A designated plan needs the capacity of its base plan (B2.1.4). -/
theorem designated_peak (h : Designated Γ b d) : d.peak = b.peak := by
  obtain ⟨-, ins, -, rfl⟩ := h
  unfold Plan.peak Plan.insert
  rw [bounds_before, bounds_weave]

/-- Each inserted end designates its role by a name of the source, not by an internal place (B2.1.4, B3.2.2). -/
theorem places_tidy {ins : Slot → List EndOp} {P : Skel} (h : Γ.Places P ins) (s : Slot) : ∀ e ∈ ins s, e.Tidy R := by
  intro e he
  obtain ⟨a, ha, hs⟩ := h.only s (List.ne_nil_of_mem he)
  obtain ⟨q, -, hn⟩ := h.edge s a ha hs
  have key : ∀ {s : Sym} {es : List EndOp} {q : List Role}, s.Names es q → ∀ e ∈ es, e.Tidy R := by
    intro s es q hn
    induction hn with
    | nil => intro e he; cases he
    | @cons o r es q ho _ ih =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · have : o.Tidy R := by
          cases o with
          | lit v => exact absurd rfl (Sym.operands_ne_lit ho v)
          | _ => trivial
        cases r <;> exact this
      · exact ih e he
  exact key hn e he

/-- A designated plan keeps the hygiene of its base plan (B2.1.4). -/
theorem designated_tidy (h : Designated Γ b d) (hb : b.Tidy R) : d.Tidy R := by
  obtain ⟨-, ins, hi, rfl⟩ := h
  exact tidy_before (places_tidy hi _) (tidy_weave (places_tidy hi) hb)

end

end Ern.ControlFlow
