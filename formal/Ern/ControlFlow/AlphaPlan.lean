import Ern.ControlFlow.Alpha
import Ern.ControlFlow.Hygiene

/-!
# The designation commutes with a renaming of the source (B3.1.1, B3.5.5, B3.5.6; P26)

* `Decls.reached_ren`, `Decls.needed_ren`: the flow, the demands and the suspensions of the renamed source are those of the source;
* `Decls.faulty_ren`: so are its formation errors;
* `designated_ren`: its designated plan is the renamed designated plan.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {f : Alpha}

theorem Opd.ren_inj {o o' : Opd} (h : o.ren f = o'.ren f) : o = o' := by
  cases o <;> cases o' <;> simp only [Opd.ren, Opd.var.injEq, Opd.nth.injEq, Opd.lit.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact f.name_inj h
  · exact ⟨f.name_inj h.1, h.2⟩

theorem EndOp.ren_inj {e e' : EndOp} (h : e.ren f = e'.ren f) : e = e' := by
  cases e <;> cases e' <;> simp only [EndOp.ren, EndOp.release.injEq, EndOp.endV.injEq, reduceCtorEq] at h ⊢ <;> exact Opd.ren_inj h

theorem map_inj {A B : Type} {g : A → B} : ∀ {l l' : List A}, (∀ a ∈ l, ∀ b ∈ l', g a = g b → a = b) → l.map g = l'.map g → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: l, b :: l', hi, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hi a (.head _) b (.head _) h.1, map_inj (fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)) h.2]

theorem STodo.ren_inj {τ τ' : STodo} (h : τ.ren f = τ'.ren f) : τ = τ' := by
  cases τ <;> cases τ' <;> simp only [STodo.ren, STodo.fin.injEq, STodo.act.injEq, reduceCtorEq] at h ⊢
  · exact EndOp.ren_inj h
  · exact h

theorem Frm.ren_inj {A A' : Frm} (hA : A.binds.Pairwise (· < ·)) (hA' : A'.binds.Pairwise (· < ·)) (h : A.ren f = A'.ren f) : A = A' := by
  obtain ⟨p, a, b, m⟩ := A; obtain ⟨p', a', b', m'⟩ := A'
  simp only [Frm.ren, Frm.mk.injEq] at h ⊢
  refine ⟨h.1, h.2.1, names_ext hA hA' fun x => ?_, h.2.2.2⟩
  have := congrArg (f.name x ∈ ·) h.2.2.1
  simp only [mem_sortNames, List.mem_map, eq_iff_iff] at this
  constructor
  · intro hx; obtain ⟨y, hy, e⟩ := this.1 ⟨x, hx, rfl⟩; exact f.name_inj e ▸ hy
  · intro hx; obtain ⟨y, hy, e⟩ := this.2 ⟨x, hx, rfl⟩; exact f.name_inj e ▸ hy

variable {P : Skel} {W : Way → Prop} {B : Nat → Prop}

theorem SKont.ren_inj {κ κ' : SKont} (h₁ : Skel.KontOK P W B κ) (h₂ : Skel.KontOK P W B κ') (h : κ.ren f = κ'.ren f) : κ = κ' := by
  cases κ <;> cases κ' <;> simp only [SKont.ren, SKont.seq.injEq, SKont.loop.injEq, SKont.block.injEq, SKont.scope.injEq, SKont.closing.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact Frm.ren_inj h₁.2.2.1 h₂.2.2.1 h
  · exact ⟨h.1, Frm.ren_inj h₁.2.2.1.2.2.1 h₂.2.2.1.2.2.1 h.2.1, h.2.2.1, map_inj (fun _ _ _ _ => STodo.ren_inj) h.2.2.2⟩

theorem Node.ren_inj {n n' : Node} (h₁ : P.NodeOK W B n) (h₂ : P.NodeOK W B n') (h : n.ren f = n'.ren f) : n = n' := by
  obtain ⟨c, k⟩ := n; obtain ⟨c', k'⟩ := n'
  have hk : ∀ {c : SCur} {k : List SKont}, P.NodeOK W B ⟨c, k⟩ → ∀ κ ∈ k, Skel.KontOK P W B κ := fun {c k} h => by
    cases c with
    | done => exact Skel.Nest.all h
    | run i | opening i | launch i | leave w | close w A t => exact Skel.Nest.all h.2
  simp only [Node.ren, Node.mk.injEq] at h ⊢
  refine ⟨?_, map_inj (fun a ha b hb => SKont.ren_inj (hk h₁ a ha) (hk h₂ b hb)) h.2⟩
  have h := h.1
  cases c <;> cases c' <;> simp only [SCur.ren, SCur.run.injEq, SCur.leave.injEq, SCur.launch.injEq, SCur.opening.injEq, SCur.close.injEq, reduceCtorEq] at h ⊢
  any_goals exact h
  exact ⟨h.1, Frm.ren_inj h₁.1.2.1.2.2.1 h₂.1.2.1.2.2.1 h.2.1, map_inj (fun _ _ _ _ => STodo.ren_inj) h.2.2⟩

theorem Sym.ren_inj {s s' : Sym} (h₁ : s.names.Pairwise fun a b => NKey.lt a.1 b.1 = true) (h₂ : s'.names.Pairwise fun a b => NKey.lt a.1 b.1 = true)
    (h : s.ren f = s'.ren f) : s = s' := by
  obtain ⟨n, a, b, c, d, e, g⟩ := s; obtain ⟨n', a', b', c', d', e', g'⟩ := s'
  simp only [Sym.ren, Sym.mk.injEq] at h ⊢
  refine ⟨assoc_ext NKey.lt_strict h₁ h₂ fun k => ?_, h.2⟩
  rw [← keysRen_pick (f := f), h.1, keysRen_pick]

end

namespace Decls
variable {f : Alpha} {Γ : Decls} {P : Skel}

/-- A vertex of the renamed flow. -/
def _root_.Ern.ControlFlow.Alpha.spot (f : Alpha) (v : Spot) : Spot := (v.1.ren f, v.2.ren f)

/-! ## The flow and the demands (B3.5.2–B3.5.4) -/

theorem next_ren {v : Spot} : (Γ.ren f).next (P.ren f) (f.spot v) = (Γ.next P v).map f.spot := by
  simp only [next, Alpha.spot, Skel.succ_ren, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp, post_ren]; rfl

theorem init_ren : (Γ.ren f).init (P.ren f) = f.spot (Γ.init P) := by
  simp only [init, Alpha.spot, Skel.first_ren]; exact congrArg _ Sym.canon_ren

/-- **The flow of the renamed source** (B3.5.2). -/
theorem reached_ren {w : Spot} : (Γ.ren f).Reached (P.ren f) w ↔ ∃ v, Γ.Reached P v ∧ f.spot v = w := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨_, .start, init_ren.symm⟩
    | step _ hm ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      rw [next_ren] at hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      exact ⟨u, .step hv hu, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    induction hv with
    | start => rw [← init_ren]; exact .start
    | step _ hm ih => exact .step ih (by rw [next_ren]; exact List.mem_map_of_mem hm)

theorem spot_inj {u v : Spot} (hu : Γ.Reached P u) (hv : Γ.Reached P v) (h : f.spot u = f.spot v) : u = v := by
  obtain ⟨W, B, F, hU, -, -, -⟩ := P.uses_bounded
  obtain ⟨N, hN⟩ := cap_exists Γ P
  have key : ∀ {v}, Γ.Reached P v → P.NodeOK W B v.1 ∧ v.2.Le N := fun {v} h => by
    induction h with
    | start => exact ⟨Skel.first_ok, hN.entry⟩
    | step _ hm ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      exact ⟨Skel.succ_ok hU ih.1 e he, hN.post ih.1 ih.2⟩
  obtain ⟨h₁, h₂⟩ := key hu
  obtain ⟨h₃, h₄⟩ := key hv
  simp only [Alpha.spot, Prod.mk.injEq] at h
  exact Prod.ext (Node.ren_inj h₁ h₃ h.1) (Sym.ren_inj h₂.names.1 h₄.names.1 h.2)

theorem names_sorted {v : Spot} (hv : Γ.Reached P v) : v.2.names.Pairwise fun a b => NKey.lt a.1 b.1 = true := by
  obtain ⟨W, B, F, hU, -, -, -⟩ := P.uses_bounded
  obtain ⟨N, hN⟩ := cap_exists Γ P
  have key : P.NodeOK W B v.1 ∧ v.2.Le N := by
    induction hv with
    | start => exact ⟨Skel.first_ok, hN.entry⟩
    | step _ hm ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      exact ⟨Skel.succ_ok hU ih.1 e he, hN.post ih.1 ih.2⟩
  exact key.2.names.1

theorem sys_ren : (∀ v r, Γ.Reached P v → (Γ.Needed P v r ↔ (Γ.ren f).Needed (P.ren f) (f.spot v) r)) ∧
    ∀ v c x, Γ.Reached P v → (Γ.Arisen P v c x ↔ (Γ.ren f).Arisen (P.ren f) (f.spot v) c x) := by
  refine least_image (S := Γ.sys P) (S' := (Γ.ren f).sys (P.ren f)) f.spot (fun u v hu hv => spot_inj hu hv) (fun w => reached_ren) (fun v hv l hl => ?_)
    (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_) fun v _ => ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl; exact Reach.step hv (List.mem_map_of_mem he)
  · show (Γ.ren f).uses _ _ _ ++ _ = _; simp only [Alpha.spot, uses_ren, persist_ren]; rfl
  · exact sups_ren
  · exact bars_ren
  · show ((P.ren f).succ (v.1.ren f)).map _ = ((P.succ v.1).map _).map _
    rw [Skel.succ_ren, List.map_map, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    exact link_ren

theorem needed_ren {v : Spot} {r : Role} (hv : Γ.Reached P v) : (Γ.ren f).Needed (P.ren f) (f.spot v) r ↔ Γ.Needed P v r := (sys_ren.1 v r hv).symm
theorem arisen_ren {v : Spot} {c x : Role} (hv : Γ.Reached P v) : (Γ.ren f).Arisen (P.ren f) (f.spot v) c x ↔ Γ.Arisen P v c x := (sys_ren.2 v c x hv).symm

/-! ## The edges and their frontiers (B3.5.5) -/

abbrev _root_.Ern.ControlFlow.Alpha.edge (f : Alpha) (e : Option (Spot × (Issue × Node))) : Option (Spot × (Issue × Node)) :=
  e.map fun t => (f.spot t.1, (t.2.1, t.2.2.ren f))

theorem edge_ren {e' : Option (Spot × (Issue × Node))} : (Γ.ren f).Edge (P.ren f) e' ↔ ∃ e, Γ.Edge P e ∧ f.edge e = e' := by
  cases e' with
  | none => exact ⟨fun _ => ⟨none, trivial, rfl⟩, fun _ => trivial⟩
  | some t =>
    constructor
    · rintro ⟨hv, he⟩
      obtain ⟨v, hv, e⟩ := reached_ren.1 hv
      rw [← e, show (f.spot v).1 = v.1.ren f from rfl, Skel.succ_ren] at he
      obtain ⟨x, hx, e'⟩ := List.mem_map.1 he
      exact ⟨some (v, x), ⟨hv, hx⟩, congrArg some (Prod.ext e e')⟩
    · rintro ⟨e, he, h⟩
      cases e with
      | none => cases h
      | some x =>
        cases h
        exact ⟨reached_ren.2 ⟨_, he.1, rfl⟩, by rw [show (f.spot x.1).1 = x.1.1.ren f from rfl, Skel.succ_ren]; exact List.mem_map.2 ⟨_, he.2, rfl⟩⟩

variable {e : Option (Spot × (Issue × Node))}

theorem linkOf_ren : (Γ.ren f).linkOf (P.ren f) (f.edge e) = ⟨f.spot (Γ.linkOf P e).dst, (Γ.linkOf P e).map, (Γ.linkOf P e).new⟩ := by
  cases e with
  | none =>
    show (Γ.ren f).entryLink (P.ren f) = _
    have hc : (Γ.ren f).entry.canon = Γ.entry.canon.ren f := Sym.canon_ren
    simp only [entryLink, init_ren, hc]; rfl
  | some t => exact link_ren

theorem linkOf_reached (h : Γ.Edge P e) : Γ.Reached P (Γ.linkOf P e).dst := by
  cases e with
  | none => exact .start
  | some t => exact .step h.1 (List.mem_map_of_mem h.2)

theorem boundary_ren : boundary (P.ren f) (f.edge e) = boundary P e := by
  cases e with
  | none => rfl
  | some t =>
    obtain ⟨⟨⟨cur, kont⟩, s⟩, e, n⟩ := t
    show pointOf (P.ren f) ((⟨cur, kont⟩ : Node).ren f) e = pointOf P ⟨cur, kont⟩ e
    cases cur with
    | run i =>
      unfold pointOf; simp only [Node.ren, SCur.ren]; rw [Skel.sub_ren, Skel.wayOf_ren]
      cases P.sub i with
      | none => rfl
      | some p => cases p <;> first | rfl | (cases e <;> rfl)
    | opening i =>
      unfold pointOf; simp only [Node.ren, SCur.ren]; rw [Skel.declAt_ren, Skel.wayOf_ren]
      cases P.declAt i with
      | none => rfl
      | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u <;> rfl
    | close w A t => cases t with
      | nil =>
        unfold pointOf; simp only [Node.ren, SCur.ren, List.map_nil]
        rw [show (A.ren f).pos = A.pos from rfl, show (A.ren f).made = A.made from rfl, Skel.sub_ren, Skel.wayOf_ren]
        cases P.sub A.pos with
        | none => rfl
        | some p => cases p <;> rfl
      | cons τ t => cases τ <;> rfl
    | _ => rfl

theorem nodeOf_ren : nodeOf (P.ren f) (f.edge e) = (nodeOf P e).ren f := by
  cases e with
  | none => exact Skel.first_ren
  | some t => rfl

theorem neededBefore_ren (h : Γ.Edge P e) {r : Role} : (Γ.ren f).NeededBefore (P.ren f) (f.edge e) r ↔ Γ.NeededBefore P e r := by
  cases e with
  | none => exact Iff.rfl
  | some t => exact needed_ren h.1

theorem individual_ren {s : Sym} {r : Role} : (Γ.ren f).Individual (P.ren f) (s.ren f) r ↔ Γ.Individual P s r := by
  cases r with
  | aut a => simp only [Individual, classOf_ren]; exact Iff.rfl
  | val u => exact Iff.rfl

theorem inside_ren {s : Sym} {u : Ref} {r : Role} : (Γ.ren f).Inside (P.ren f) (s.ren f) u r ↔ Γ.Inside P s u r := by
  cases r with
  | aut a => simp only [Inside, part_ren]; exact Iff.rfl
  | val u => simp only [Inside, part_ren]

theorem ends_ren (h : Γ.Edge P e) {r : Role} : (Γ.ren f).Ends (P.ren f) (f.edge e) r ↔ Γ.Ends P e r := by
  have hl : ∀ r, Lapses (Γ.ren f) (P.ren f) ((Γ.ren f).NeededBefore (P.ren f) (f.edge e)) ((Γ.ren f).Needed (P.ren f) ((Γ.ren f).linkOf (P.ren f) (f.edge e)).dst)
      ((Γ.ren f).linkOf (P.ren f) (f.edge e)) r ↔ Lapses Γ P (Γ.NeededBefore P e) (Γ.Needed P (Γ.linkOf P e).dst) (Γ.linkOf P e) r := fun r => by
    rw [linkOf_ren]
    unfold Lapses
    refine and_congr open_ren (and_congr individual_ren (and_congr (not_congr (needed_ren (linkOf_reached h))) (or_congr Iff.rfl ?_)))
    exact exists_congr fun p => and_congr Iff.rfl (and_congr Iff.rfl (neededBefore_ren h))
  unfold Ends Asked
  refine and_congr (hl r) (forall_congr' fun u => imp_congr (hl _) (not_congr ?_))
  rw [linkOf_ren]; exact inside_ren

/-! ## The orders of the ends (B3.5.6) -/

theorem reach_ren {s : Sym} {r : Role} : (Γ.ren f).reach (P.ren f) (s.ren f) r = Γ.reach P s r := by
  cases r with
  | aut a => rfl
  | val u => simp only [reach, open_ren, inside_ren]; rfl

theorem leans_ren {s : Sym} {a a' : Role → Role → Prop} (ha : ∀ c x, a' c x ↔ a c x) {x y : Role} :
    Leans (Γ.ren f) (P.ren f) (s.ren f) a' x y ↔ Leans Γ P s a x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | sup _ h ih => exact .sup ih (by rwa [sups_ren] at h)
    | bar _ h h' ih => exact .bar ih (by rwa [bars_ren] at h) ((ha _ _).1 h')
  · intro h
    induction h with
    | refl => exact .refl
    | sup _ h ih => exact .sup ih (by rwa [sups_ren])
    | bar _ h h' ih => exact .bar ih (by rwa [bars_ren]) ((ha _ _).2 h')

theorem ahead_ren {s : Sym} {a a' : Role → Role → Prop} (ha : ∀ c x, a' c x ↔ a c x) {x y : Role} :
    Ahead (Γ.ren f) (P.ren f) (s.ren f) a' x y ↔ Ahead Γ P s a x y := by
  constructor
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃⟩) <;> rw [reach_ren] at * 
    · exact .descendant h₁ h₂ (descends_ren.1 h₃)
    · exact .dependent h₁ h₂ (by rwa [part_ren] at h₃) h₄
    · exact .requires h₁ ((leans_ren ha).1 h₂) h₃
    · exact .suspends h₁ h₂ (by rwa [bars_ren] at h₃) ((ha _ _).1 h₄)
    · exact .declared h₁ h₂ h₃
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃⟩) <;> rw [← reach_ren (f := f)] at *
    · exact .descendant h₁ h₂ (descends_ren.2 h₃)
    · exact .dependent h₁ h₂ (by rwa [part_ren]) h₄
    · exact .requires h₁ ((leans_ren ha).2 h₂) h₃
    · exact .suspends h₁ h₂ (by rwa [bars_ren]) ((ha _ _).2 h₄)
    · exact .declared h₁ h₂ h₃

theorem precedes_ren (h : Γ.Edge P e) : (Γ.ren f).Precedes (P.ren f) (f.edge e) = Γ.Precedes P e := by
  funext a b
  refine propext ?_
  unfold Precedes
  rw [linkOf_ren]
  exact ahead_ren fun c x => arisen_ren (linkOf_reached h)

theorem orders_ren (h : Γ.Edge P e) {q : List Role} : (Γ.ren f).Orders (P.ren f) (f.edge e) q ↔ Γ.Orders P e q := by
  unfold Orders
  simp only [ends_ren h, precedes_ren h]
  rw [linkOf_ren]; exact Iff.rfl

/-! ## The operands of the ends (B3.5.2) -/

/-- The operands of the name `x` that designate the role `r` through its value `v`. -/
def opdsOf (r : Role) (v : SVal) (x : Nat) : List Opd :=
  let hit := fun (t : Ref × Ref) => match r with
    | .aut a => decide (t.1 = a)
    | .val u => decide (t.2 = u)
  match v with
  | .desig a q => if hit (a, q) then [.var x] else []
  | .desigs l => ((List.range l.length).filter fun i => (l[i]?).any hit).map (.nth x)
  | .other => []

theorem opdsOf_ren {r : Role} {v : SVal} {x : Nat} : opdsOf r v (f.name x) = (opdsOf r v x).map (·.ren f) := by
  cases v with
  | other => rfl
  | desig a q => cases r <;> (simp only [opdsOf]; split <;> rfl)
  | desigs l => simp only [opdsOf, List.map_map]; rfl

theorem mem_operands {s : Sym} {r : Role} {o : Opd} : o ∈ s.operands r ↔ ∃ p ∈ s.names, p.1.1 = 0 ∧ o ∈ opdsOf r p.2 p.1.2.1 := by
  show o ∈ s.names.flatMap (fun p => if p.1.1 = 0 then opdsOf r p.2 p.1.2.1 else []) ↔ _
  rw [List.mem_flatMap]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  split
  · rename_i h; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h; exact ⟨fun h' => (by cases h'), fun h' => absurd h'.1 h⟩

theorem operands_ren {s : Sym} (hs : s.names.Pairwise fun a b => NKey.lt a.1 b.1 = true) {r : Role} {o' : Opd} :
    o' ∈ (s.ren f).operands r ↔ ∃ o ∈ s.operands r, o.ren f = o' := by
  have hm : ∀ k v, (NKey.ren f k, v) ∈ keysRen f s.names ↔ (k, v) ∈ s.names := fun k v => by
    rw [pick_keyed NKey.lt_strict keysRen_sorted, keysRen_pick, pick_keyed NKey.lt_strict hs]
  have hi : ∀ p ∈ keysRen f s.names, ∃ k, p.1 = NKey.ren f k := fun p hp => Classical.byContradiction fun hn => by
    have := (pick_keyed NKey.lt_strict keysRen_sorted (k := p.1) (a := p.2)).1 hp
    rw [keysRen_none fun k e => hn ⟨k, e⟩] at this; cases this
  have h₀ : ∀ k : NKey, (NKey.ren f k).1 = 0 ↔ k.1 = 0 := fun k => by unfold NKey.ren; grind
  have hx : ∀ k : NKey, k.1 = 0 → (NKey.ren f k).2.1 = f.name k.2.1 := fun k h => by unfold NKey.ren; rw [ite_eq_left h]
  simp only [mem_operands]
  constructor
  · rintro ⟨⟨k', v⟩, hp, h, ho⟩
    obtain ⟨k, hk⟩ := hi _ hp
    simp only at hk; subst hk
    have hk₀ := (h₀ k).1 h
    simp only [hx k hk₀, opdsOf_ren] at ho
    obtain ⟨o, ho₁, rfl⟩ := List.mem_map.1 ho
    exact ⟨o, ⟨(k, v), (hm k v).1 hp, hk₀, ho₁⟩, rfl⟩
  · rintro ⟨o, ⟨⟨k, v⟩, hp, h, ho⟩, rfl⟩
    refine ⟨(NKey.ren f k, v), (hm k v).2 hp, (h₀ k).2 h, ?_⟩
    simp only [hx k h, opdsOf_ren]; exact List.mem_map_of_mem ho

theorem endBy_ren {r : Role} {o : Opd} : r.endBy (o.ren f) = (r.endBy o).ren f := by cases r <;> rfl

theorem names_ren {s : Sym} (hs : s.names.Pairwise fun a b => NKey.lt a.1 b.1 = true) {q : List Role} : ∀ {es' : List EndOp},
    (s.ren f).Names es' q ↔ ∃ es, s.Names es q ∧ es.map (·.ren f) = es' := by
  induction q with
  | nil =>
    intro es'; rw [Sym.names_nil]
    constructor
    · rintro rfl; exact ⟨[], .nil, rfl⟩
    · rintro ⟨es, h, rfl⟩; rw [Sym.names_nil.1 h]; rfl
  | cons r q ih =>
    intro es'; rw [Sym.names_cons]
    constructor
    · rintro ⟨o', ho', es₁, rfl, h'⟩
      obtain ⟨o, ho, rfl⟩ := (operands_ren hs).1 ho'
      obtain ⟨es, h, rfl⟩ := ih.1 h'
      exact ⟨r.endBy o :: es, .cons ho h, by rw [List.map_cons, endBy_ren]⟩
    · rintro ⟨es, h, rfl⟩
      obtain ⟨o, ho, es₁, rfl, h₁⟩ := Sym.names_cons.1 h
      exact ⟨o.ren f, (operands_ren hs).2 ⟨o, ho, rfl⟩, _, by rw [List.map_cons, endBy_ren], ih.2 ⟨_, h₁, rfl⟩⟩

theorem names_map {s : Sym} (hs : s.names.Pairwise fun a b => NKey.lt a.1 b.1 = true) {q : List Role} {es : List EndOp} :
    (s.ren f).Names (es.map (·.ren f)) q ↔ s.Names es q := by
  rw [names_ren hs]
  exact ⟨fun ⟨es₁, h, e⟩ => map_inj (fun _ _ _ _ => EndOp.ren_inj) e ▸ h, fun h => ⟨es, h, rfl⟩⟩

theorem serves_ren {p : Slot} {es : List EndOp} : (Γ.ren f).Serves (P.ren f) p (es.map (·.ren f)) ↔ Γ.Serves P p es := by
  constructor
  · intro h e he hb
    obtain ⟨q, hq, hn⟩ := h (f.edge e) (edge_ren.2 ⟨e, he, rfl⟩) (boundary_ren.trans hb)
    rw [linkOf_ren] at hn
    exact ⟨q, (orders_ren he).1 hq, (names_map (names_sorted (linkOf_reached he))).1 hn⟩
  · intro h e' he' hb
    obtain ⟨e, he, rfl⟩ := edge_ren.1 he'
    obtain ⟨q, hq, hn⟩ := h e he (boundary_ren.symm.trans hb)
    refine ⟨q, (orders_ren he).2 hq, ?_⟩
    rw [linkOf_ren]; exact (names_map (names_sorted (linkOf_reached he))).2 hn

theorem serves_image {p : Slot} {es' : List EndOp} (h : (Γ.ren f).Serves (P.ren f) p es') (he : ∃ e, Γ.Edge P e ∧ boundary P e = some p) :
    ∃ es, Γ.Serves P p es ∧ es.map (·.ren f) = es' := by
  obtain ⟨e, he, hb⟩ := he
  obtain ⟨q, hq, hn⟩ := h (f.edge e) (edge_ren.2 ⟨e, he, rfl⟩) (boundary_ren.trans hb)
  rw [linkOf_ren] at hn
  obtain ⟨es, -, rfl⟩ := (names_ren (names_sorted (linkOf_reached he))).1 hn
  exact ⟨es, serves_ren.1 h, rfl⟩

/-! ## The formation errors (B3.5.7) -/

theorem _root_.Ern.ControlFlow.Skel.base_ren : ∀ {P : Skel}, (P.ren f).Base ↔ P.Base
  | .op h x p q => by
    simp only [Skel.ren, Skel.Base, Skel.base_ren (P := p), Skel.base_ren (P := q)]
    cases h <;> exact Iff.rfl
  | .seq p q | .cond p q => by simp only [Skel.ren, Skel.Base, Skel.base_ren (P := p), Skel.base_ren (P := q)]
  | .edge _ p q => Iff.rfl
  | .loop p | .block _ _ p => Skel.base_ren (P := p)
  | .scope d p => by
    simp only [Skel.ren, Skel.Base, Skel.base_ren (P := p), ScopeDecl.ren, List.map_eq_nil_iff]
  | .register a p => by
    simp only [Skel.ren, Skel.Base, Skel.base_ren (P := p), ActDecl.ren, ScopeDecl.ren, List.map_eq_nil_iff]
  | .skip | .exit _ _ | .trap | .intro _ _ | .call => Iff.rfl

theorem asks_ren {n : Node} : (Γ.ren f).asks (P.ren f) (n.ren f) = (Γ.asks P n).map fun t => (t.1, t.2.map (·.ren f)) := by
  have ho : ∀ h : SHead, (h.ren f).operands = h.operands.map (·.ren f) := fun h => by
    cases h <;> simp [SHead.ren, SHead.operands, List.map_flatten]
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | run i =>
    unfold asks; simp only [Node.ren, SCur.ren]; rw [Skel.sub_ren]
    cases P.sub i with
    | none => rfl
    | some p =>
      cases p <;> try rfl
      simp only [Option.map_some, Skel.ren, ho, List.map_append]; rfl
  | opening i =>
    unfold asks; simp only [Node.ren, SCur.ren]; rw [Skel.declAt_ren]
    cases P.declAt i with
    | none => rfl
    | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u <;> rfl
  | _ => rfl

theorem stored_ren {s : Sym} {o : Opd} : Stored (s.ren f) (o.ren f) ↔ Stored s o := by unfold Stored; rw [Sym.desig_ren]; exact Iff.rfl

theorem collides_ren {n : Node} {s : Sym} {i : Nat} : (Γ.ren f).Collides (P.ren f) (n.ren f) (s.ren f) i ↔ Γ.Collides P n s i := by
  have hc : (n.ren f).cur = .run i ↔ n.cur = .run i := by
    obtain ⟨cur, kont⟩ := n; cases cur <;> simp [Node.ren, SCur.ren]
  unfold Collides
  refine and_congr hc ?_
  rw [Skel.sub_ren]
  cases P.sub i with
  | none => exact Iff.rfl
  | some p =>
    cases p <;> try exact Iff.rfl
    rename_i h x a b
    cases h <;> try exact Iff.rfl
    rename_i o d
    simp only [Option.map_some, Skel.ren, SHead.ren, Sym.desig_ren, part_ren, carried_ren]
    exact Iff.rfl

theorem cur_run {n : Node} {i : Nat} : (n.ren f).cur = .run i ↔ n.cur = .run i := by
  obtain ⟨cur, kont⟩ := n; cases cur <;> simp [Node.ren, SCur.ren]

theorem repeats_ren {n : Node} : (P.ren f).Repeats (n.ren f) ↔ P.Repeats n := by
  unfold Skel.Repeats
  refine exists_congr fun i => ?_
  have hl : ∀ k : List SKont, (P.ren f).onLex (Skel.enlist i) (k.map (·.ren f)) = none ↔ P.onLex (Skel.enlist i) k = none := fun k => by
    rw [Skel.onLex_ren (f := f) (g := Skel.enlist i) fun A => by unfold Skel.enlist; show (if i ∈ A.acts then _ else _) = _; split <;> rfl]
    cases P.onLex (Skel.enlist i) k <;> simp
  constructor
  · rintro ⟨a, p, h₁, h₂, h₃⟩
    rw [Skel.sub_ren] at h₂
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 h₂
    cases q <;> cases e
    exact ⟨_, _, cur_run.1 h₁, hq, (hl _).1 h₃⟩
  · rintro ⟨a, p, h₁, h₂, h₃⟩
    exact ⟨a.ren f, p.ren f, cur_run.2 h₁, by rw [Skel.sub_ren, h₂]; rfl, (hl _).2 h₃⟩

/-- A renamed formation error (B3.5.7; P26): its node is renamed; a position and a role name nothing of the source. -/
def _root_.Ern.ControlFlow.Cause.ren (f : Alpha) : Cause → Cause
  | .cyclic n => .cyclic (n.ren f)
  | .nowhere n => .nowhere (n.ren f)
  | c => c

theorem node_eq {v v' : Spot} (h₁ : Γ.Reached P v) (h₂ : Γ.Reached P v') : (f.spot v).1 = (f.spot v').1 ↔ v.1 = v'.1 := by
  obtain ⟨W, B, F, hU, -, -, -⟩ := P.uses_bounded
  have key : ∀ {v}, Γ.Reached P v → P.NodeOK W B v.1 := fun {v} h => by
    induction h with
    | start => exact Skel.first_ok
    | step _ hm ih => obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact Skel.succ_ok hU ih e he
  exact ⟨fun h => Node.ren_inj (key h₁) (key h₂) h, fun h => by show v.1.ren f = v'.1.ren f; rw [h]⟩

theorem doubled_ren (h : Γ.Edge P e) {r : Role} : (Γ.ren f).Doubled (P.ren f) (f.edge e) r ↔ Γ.Doubled P e r := by
  unfold Doubled
  rw [linkOf_ren, needed_ren (linkOf_reached h), ends_ren h]; exact Iff.rfl

/-- **The formation errors of the renamed source are those of the source**, renamed (B3.5.7; P26). -/
theorem faulty_ren {c' : Cause} : (Γ.ren f).Faulty (P.ren f) c' ↔ ∃ c, Γ.Faulty P c ∧ c.ren f = c' := by
  have re : ∀ {Q' : Spot → Prop} {Q : Spot → Prop}, (∀ v, Γ.Reached P v → (Q' (f.spot v) ↔ Q v)) →
      ((∃ w, (Γ.ren f).Reached (P.ren f) w ∧ Q' w) ↔ ∃ v, Γ.Reached P v ∧ Q v) := fun h =>
    ⟨fun ⟨w, hw, hq⟩ => by obtain ⟨v, hv, rfl⟩ := reached_ren.1 hw; exact ⟨v, hv, (h v hv).1 hq⟩,
      fun ⟨v, hv, hq⟩ => ⟨f.spot v, reached_ren.2 ⟨v, hv, rfl⟩, (h v hv).2 hq⟩⟩
  have ed : ∀ {Q' Q : Option (Spot × (Issue × Node)) → Prop}, (∀ e, Γ.Edge P e → (Q' (f.edge e) ↔ Q e)) →
      ((∃ e, (Γ.ren f).Edge (P.ren f) e ∧ Q' e) ↔ ∃ e, Γ.Edge P e ∧ Q e) := fun h =>
    ⟨fun ⟨w, hw, hq⟩ => by obtain ⟨v, hv, rfl⟩ := edge_ren.1 hw; exact ⟨v, hv, (h v hv).1 hq⟩,
      fun ⟨v, hv, hq⟩ => ⟨f.edge v, edge_ren.2 ⟨v, hv, rfl⟩, (h v hv).2 hq⟩⟩
  have asked : ∀ {v : Spot} {i : Nat} {Q' Q : List Opd → Prop}, (∀ os, Q' (os.map (·.ren f)) ↔ Q os) →
      ((∃ os, (Γ.ren f).asks (P.ren f) (f.spot v).1 = some (i, os) ∧ Q' os) ↔ ∃ os, Γ.asks P v.1 = some (i, os) ∧ Q os) := by
    intro v i Q' Q h
    rw [show (f.spot v).1 = v.1.ren f from rfl, asks_ren]
    constructor
    · rintro ⟨os', ho, hq⟩
      obtain ⟨⟨j, os⟩, hos, e⟩ := Option.map_eq_some_iff.1 ho
      cases e
      exact ⟨os, hos, (h os).1 hq⟩
    · rintro ⟨os, hos, hq⟩
      exact ⟨os.map (·.ren f), by rw [hos]; rfl, (h os).2 hq⟩
  have some' : ∀ {Q' Q : Opd → Prop}, (∀ o, Q' (o.ren f) ↔ Q o) → ∀ os : List Opd, (∃ o ∈ os.map (·.ren f), Q' o) ↔ ∃ o ∈ os, Q o := by
    intro Q' Q h os
    constructor
    · rintro ⟨o', hm, hq⟩; obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm; exact ⟨o, ho, (h o).1 hq⟩
    · rintro ⟨o, hm, hq⟩; exact ⟨o.ren f, List.mem_map_of_mem hm, (h o).2 hq⟩
  -- a cause that names no node
  have same : ∀ {c : Cause}, c.ren f = c → ((Γ.ren f).Faulty (P.ren f) c ↔ Γ.Faulty P c) →
      (∀ c₀ : Cause, c₀.ren f = c → c₀ = c) → ((Γ.ren f).Faulty (P.ren f) c ↔ ∃ c₀, Γ.Faulty P c₀ ∧ c₀.ren f = c) := fun e h hu =>
    h.trans ⟨fun h => ⟨_, h, e⟩, fun ⟨c₀, h, e'⟩ => hu c₀ e' ▸ h⟩
  have node : ∀ {T' : Option (Spot × (Issue × Node)) → Prop} {T : Option (Spot × (Issue × Node)) → Prop} {n' : Node}, (∀ e, Γ.Edge P e → (T' (f.edge e) ↔ T e)) →
      ((∃ e, (Γ.ren f).Edge (P.ren f) e ∧ nodeOf (P.ren f) e = n' ∧ T' e) ↔ ∃ n, (∃ e, Γ.Edge P e ∧ nodeOf P e = n ∧ T e) ∧ n.ren f = n') := by
    intro T' T n' h
    constructor
    · rintro ⟨w, hw, rfl, ht⟩
      obtain ⟨e, he, rfl⟩ := edge_ren.1 hw
      exact ⟨_, ⟨e, he, rfl, (h e he).1 ht⟩, nodeOf_ren.symm⟩
    · rintro ⟨n, ⟨e, he, rfl, ht⟩, rfl⟩
      exact ⟨f.edge e, edge_ren.2 ⟨e, he, rfl⟩, nodeOf_ren, (h e he).2 ht⟩
  cases c' with
  | calls i =>
    refine same rfl ?_ (by rintro ⟨⟩ h <;> cases h <;> rfl)
    show (P.ren f).sub i = _ ↔ P.sub i = _
    rw [Skel.sub_ren]
    constructor
    · intro h
      obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.1 h
      cases s <;> first | exact hs | cases e
    · intro h; rw [h]; rfl
  | prepared => exact same rfl (not_congr Skel.base_ren) (by rintro ⟨⟩ h <;> cases h <;> rfl)
  | unsupported i =>
    refine same rfl (re fun v _ => and_congr cur_run ?_) (by rintro ⟨⟩ h <;> cases h <;> rfl)
    rw [Skel.sub_ren]
    constructor
    · rintro ⟨x, p, q, h⟩
      obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.1 h
      cases s with
      | op h' x a b => cases h' <;> simp only [Skel.ren, SHead.ren, Skel.op.injEq, reduceCtorEq, false_and] at e; exact ⟨_, _, _, hs⟩
      | _ => cases e
    · rintro ⟨x, p, q, h⟩; exact ⟨_, _, _, by rw [h]; rfl⟩
  | unresolved i =>
    exact same rfl (re fun v _ => asked (some' fun o => by rw [show (f.spot v).2 = v.2.ren f from rfl, Sym.desig_ren])) (by rintro ⟨⟩ h <;> cases h <;> rfl)
  | ambiguous i =>
    refine same rfl ?_ (by rintro ⟨⟩ h <;> cases h <;> rfl)
    constructor
    · rintro ⟨w, w', hw, hw', he, h⟩
      obtain ⟨v, hv, rfl⟩ := reached_ren.1 hw
      obtain ⟨v', hv', rfl⟩ := reached_ren.1 hw'
      exact ⟨v, v', hv, hv', (node_eq hv hv').1 he, (asked (some' fun o => by
        rw [show (f.spot v).2 = v.2.ren f from rfl, show (f.spot v').2 = v'.2.ren f from rfl, Sym.desig_ren, Sym.desig_ren])).1 h⟩
    · rintro ⟨v, v', hv, hv', he, h⟩
      exact ⟨f.spot v, f.spot v', reached_ren.2 ⟨v, hv, rfl⟩, reached_ren.2 ⟨v', hv', rfl⟩, (node_eq hv hv').2 he, (asked (some' fun o => by
        rw [show (f.spot v).2 = v.2.ren f from rfl, show (f.spot v').2 = v'.2.ren f from rfl, Sym.desig_ren, Sym.desig_ren])).2 h⟩
  | role a =>
    refine same rfl ?_ (by rintro ⟨⟩ h <;> cases h <;> rfl)
    constructor
    · rintro ⟨w, w', hw, hw', he, hn, h⟩
      obtain ⟨v, hv, rfl⟩ := reached_ren.1 hw
      obtain ⟨v', hv', rfl⟩ := reached_ren.1 hw'
      exact ⟨v, v', hv, hv', (node_eq hv hv').1 he, (needed_ren hv).1 hn, h⟩
    · rintro ⟨v, v', hv, hv', he, hn, h⟩
      exact ⟨f.spot v, f.spot v', reached_ren.2 ⟨v, hv, rfl⟩, reached_ren.2 ⟨v', hv', rfl⟩, (node_eq hv hv').2 he, (needed_ren hv).2 hn, h⟩
  | collision i => exact same rfl (re fun v _ => collides_ren) (by rintro ⟨⟩ h <;> cases h <;> rfl)
  | conditional p =>
    refine same rfl (and_congr ?_ (not_congr ?_)) (by rintro ⟨⟩ h <;> cases h <;> rfl)
    · constructor
      · intro h e he hb
        obtain ⟨q, es', hq, hn⟩ := h (f.edge e) (edge_ren.2 ⟨e, he, rfl⟩) (boundary_ren.trans hb)
        rw [linkOf_ren] at hn
        obtain ⟨es, hn, -⟩ := (names_ren (names_sorted (linkOf_reached he))).1 hn
        exact ⟨q, es, (orders_ren he).1 hq, hn⟩
      · intro h e' he' hb
        obtain ⟨e, he, rfl⟩ := edge_ren.1 he'
        obtain ⟨q, es, hq, hn⟩ := h e he (boundary_ren.symm.trans hb)
        refine ⟨q, es.map (·.ren f), (orders_ren he).2 hq, ?_⟩
        rw [linkOf_ren]; exact (names_map (names_sorted (linkOf_reached he))).2 hn
    · constructor
      · rintro ⟨es', h⟩
        by_cases he : ∃ e, Γ.Edge P e ∧ boundary P e = some p
        · obtain ⟨es, h, -⟩ := serves_image h he; exact ⟨es, h⟩
        · exact ⟨[], fun e h₁ h₂ => absurd ⟨e, h₁, h₂⟩ he⟩
      · rintro ⟨es, h⟩; exact ⟨_, serves_ren.2 h⟩
  | repeats i => exact same rfl (re fun v _ => and_congr cur_run repeats_ren) (by rintro ⟨⟩ h <;> cases h <;> rfl)
  | multiple r => exact same rfl (ed fun e he => doubled_ren he) (by rintro ⟨⟩ h <;> cases h <;> rfl)
  | route i =>
    refine same rfl (re fun v _ => asked fun os => and_congr ?_ (some' (fun o => stored_ren) os)) (by rintro ⟨⟩ h <;> cases h <;> rfl)
    exact List.map_eq_nil_iff
  | cyclic n' =>
    have h := node (T' := fun e => Cyclic ((Γ.ren f).Precedes (P.ren f) e) ((Γ.ren f).Ends (P.ren f) e)) (T := fun e => Cyclic (Γ.Precedes P e) (Γ.Ends P e))
      (n' := n') fun e he => by simp only [Cyclic, precedes_ren he, ends_ren he]
    refine h.trans ⟨fun ⟨n, h, e⟩ => ⟨.cyclic n, h, congrArg _ e⟩, ?_⟩
    rintro ⟨c, hc, e⟩; cases c <;> cases e; exact ⟨_, hc, rfl⟩
  | unnamed r =>
    refine same rfl (ed fun e he => and_congr (ends_ren he) ?_) (by rintro ⟨⟩ h <;> cases h <;> rfl)
    rw [linkOf_ren, ← List.isEmpty_iff, ← List.isEmpty_iff]
    have := fun o' => operands_ren (f := f) (names_sorted (linkOf_reached he)) (r := r) (o' := o')
    constructor
    · intro h
      cases hl : (Γ.linkOf P e).dst.2.operands r with
      | nil => rfl
      | cons o l =>
        have hm := (this _).2 ⟨o, by rw [hl]; exact .head _, rfl⟩
        rw [show ((Γ.linkOf P e).dst.2.ren f).operands r = [] from List.isEmpty_iff.1 h] at hm; cases hm
    · intro h
      cases hl : ((Γ.linkOf P e).dst.2.ren f).operands r with
      | nil => exact List.isEmpty_iff.2 hl
      | cons o l =>
        obtain ⟨o₁, hm, -⟩ := (this o).1 (by rw [hl]; exact List.Mem.head _)
        rw [List.isEmpty_iff.1 h] at hm; cases hm
  | nowhere n' =>
    have h := node (T' := fun e => boundary (P.ren f) e = none ∧ ∃ r, (Γ.ren f).Ends (P.ren f) e r) (T := fun e => boundary P e = none ∧ ∃ r, Γ.Ends P e r)
      (n' := n') fun e he => by simp only [boundary_ren, ends_ren he]
    refine h.trans ⟨fun ⟨n, h, e⟩ => ⟨.nowhere n, h, congrArg _ e⟩, ?_⟩
    rintro ⟨c, hc, e⟩; cases c <;> cases e; exact ⟨_, hc, rfl⟩

/-! ## The names of the ends (B3.5.2) -/

theorem _root_.Ern.ControlFlow.Skel.binders_ren : ∀ {P : Skel}, (P.ren f).binders = P.binders.map f.name
  | .op _ x p q => by cases x <;> simp [Skel.ren, Skel.binders, Skel.binders_ren (P := p), Skel.binders_ren (P := q)]
  | .seq p q | .cond p q | .edge _ p q => by simp only [Skel.ren, Skel.binders, Skel.binders_ren (P := p), Skel.binders_ren (P := q), List.map_append]
  | .loop p => Skel.binders_ren (P := p)
  | .block _ x p => by cases x <;> simp [Skel.ren, Skel.binders, Skel.binders_ren (P := p)]
  | .scope d p => by
    obtain ⟨_, _, u, _, _⟩ := d
    cases u <;> simp [Skel.ren, Skel.binders, Skel.binders_ren (P := p), ScopeDecl.ren, UnitDecl.ren, Function.comp_def]
  | .intro x _ => rfl
  | .register a p => by
    obtain ⟨_, _, _, ⟨_, _, u, _, _⟩⟩ := a
    cases u <;> simp [Skel.ren, Skel.binders, Skel.binders_ren (P := p), ActDecl.ren, ScopeDecl.ren, UnitDecl.ren, Function.comp_def]
  | .skip | .exit _ _ | .trap | .call => rfl

theorem mentions_ren : (Γ.ren f).mentions (P.ren f) = (Γ.mentions P).map f.name := by
  unfold mentions
  rw [Skel.binders_ren, List.map_append]
  refine congrArg (· ++ _) ?_
  show (Γ.entry.names.map fun p => (p.1.ren f, p.2)).filterMap _ = _
  rw [List.filterMap_map, List.map_filterMap]
  refine congrArg (fun g => List.filterMap g Γ.entry.names) (funext fun p => ?_)
  obtain ⟨⟨a, x, c⟩, v⟩ := p
  simp only [Function.comp, NKey.ren]
  by_cases h₀ : a = 0
  · simp [h₀]
  · by_cases h₁ : a = 1
    · simp [h₁]
    · simp [h₀, h₁]

theorem idxOf_ren {x : Nat} : ∀ {l : List Nat}, (l.map f.name).idxOf (f.name x) = l.idxOf x
  | [] => rfl
  | y :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_ren]
    by_cases h : y = x
    · simp [h]
    · have : f.name y ≠ f.name x := fun e => h (f.name_inj e)
      simp [h, this]

/-- The names of a state that an operand can read are mentioned by the source. -/
def Mentioned (N : List Nat) (s : Sym) : Prop := ∀ p ∈ s.names, p.1.1 = 0 → p.1.2.1 ∈ N

theorem opd_lt_ren {N : List Nat} {o o' : Opd} (ho : ∀ x, (o = .var x ∨ ∃ i, o = .nth x i) → x ∈ N) : (o.ren f).lt (N.map f.name) (o'.ren f) = o.lt N o' := by
  have key : ∀ x y, x ∈ N → nameLt (N.map f.name) (f.name x) (f.name y) = nameLt N x y := fun x y hx => by
    unfold nameLt
    rw [idxOf_ren, idxOf_ren]
    by_cases h : N.idxOf x = N.idxOf y
    · have e : x = y := by
        have hx' := List.idxOf_lt_length_of_mem hx
        have hy' : N.idxOf y < N.length := h ▸ hx'
        have h₁ := List.getElem_idxOf hx'
        have h₂ := List.getElem_idxOf hy'
        rw [← h₁, ← h₂]; simp only [h]
      subst e; simp
    · simp [h]
  have eq : ∀ x y : Nat, (f.name x = f.name y) = (x = y) := fun x y => propext ⟨f.name_inj, fun e => by rw [e]⟩
  cases o <;> cases o' <;> simp only [Opd.ren, Opd.lt, eq] <;> first | rfl | (rw [key _ _ (ho _ (.inl rfl))]) | (rw [key _ _ (ho _ (.inr ⟨_, rfl⟩))])

/-! ### The mentioned names -/

section
variable {N : List Nat} {s : Sym}

theorem Mentioned.name (h : Mentioned N s) {k : NKey} {v : Option SVal} (hk : k.1 = 0 → k.2.1 ∈ N) : Mentioned N (s.name k v) := by
  cases v with
  | some v =>
    intro p hp h₀
    rcases mem_upd hp with rfl | hp
    · exact hk h₀
    · exact h p hp h₀
  | none => intro p hp h₀; exact h p (List.mem_filter.1 hp).1 h₀

theorem Mentioned.rename (h : Mentioned N s) {g g' : Ref → Ref} : Mentioned N (s.rename g g') := fun p hp h₀ => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h q hq h₀

/-- The operations on the roles keep the names. -/
theorem same_names {s s' : Sym} (e : s'.names = s.names) (h : Mentioned N s) : Mentioned N s' := by unfold Mentioned; rw [e]; exact h

theorem bury_names : ∀ {n : Nat} {q : Ref → Bool} {s : Sym}, (bury n q s).names = s.names
  | 0, _, _ => rfl
  | n + 1, q, s => by
    simp only [bury]
    split
    · rfl
    · rw [bury_names]; rfl

theorem mentioned_effect (h : Mentioned N s) {i : Nat} {o : SHead} {x : Option Nat} (hx : ∀ y, x = some y → y ∈ N) : Mentioned N (Γ.effect P i o x s) := by
  have out : ∀ {s : Sym} {v : SVal}, Mentioned N s → Mentioned N (match (generalizing := false) x with | some x => s.name (nVar x) (some v) | none => s) := by
    intro s v h
    cases x with
    | none => exact h
    | some y => exact h.name fun _ => hx y rfl
  have ev : ∀ {p : Ref} {s : Sym}, Mentioned N s → Mentioned N (Γ.endValue P p s) := fun h =>
    same_names (by simp only [endValue, settle, bury_names]; rfl) h
  cases o with
  | derive d =>
    simp only [effect]
    split
    · exact out (same_names (s := s.rename _ _) rfl h.rename)
    · exact out h
  | split d rs =>
    simp only [effect]
    split
    · exact out (same_names (s := s.rename _ _) rfl h.rename)
    · exact out h
  | write d | cas d =>
    simp only [effect]
    split
    · exact out (same_names (s := s) rfl h)
    · exact out h
  | endV d =>
    simp only [effect]
    split
    · exact ev h
    · exact h
  | release d =>
    simp only [effect]
    split
    · exact same_names (s := s) rfl h
    · exact h
  | transfer o d =>
    simp only [effect]
    split
    · exact same_names (s := s) rfl h
    · exact h
  | depend d y =>
    simp only [effect]
    split
    · exact same_names (s := s) rfl h
    · exact h
  | install y d =>
    simp only [effect]
    split
    · exact same_names (s := s) rfl h
    · exact h
  | unpin d =>
    simp only [effect]
    split
    · exact same_names (s := s) rfl h
    · exact h
  | pin d =>
    simp only [effect]
    split
    · exact out (same_names (s := s) rfl h)
    · exact out h
  | fin e =>
    cases e with
    | release d =>
      simp only [effect]
      split
      · exact same_names (s := s) rfl h
      · exact h
    | endV d =>
      simp only [effect]
      split
      · exact ev h
      · exact h
  | pass | read d | other => exact out h

theorem foldl_mentioned {A : Type} {g : Sym → A → Sym} : ∀ {l : List A} {s : Sym}, (∀ a ∈ l, ∀ s, Mentioned N s → Mentioned N (g s a)) → Mentioned N s →
    Mentioned N (l.foldl g s)
  | [], _, _, h => h
  | a :: l, _, hg, h => foldl_mentioned (l := l) (fun b hb => hg b (.tail _ hb)) (hg a (.head _) _ h)

end

theorem binders_sub : ∀ {P Q : Skel} {i : Nat}, P.sub i = some Q → ∀ x ∈ Q.binders, x ∈ P.binders := by
  intro P
  induction P with
  | op h y p q ihp ihq =>
    intro Q i hi x hx
    cases i with
    | zero => cases hi; exact hx
    | succ i =>
      simp only [Skel.sub] at hi
      split at hi
      · exact List.mem_append_right _ (List.mem_append_left _ (ihp hi x hx))
      · exact List.mem_append_right _ (List.mem_append_right _ (ihq hi x hx))
  | seq p q ihp ihq | cond p q ihp ihq | edge w p q ihp ihq =>
    intro Q i hi x hx
    cases i with
    | zero => cases hi; exact hx
    | succ i =>
      simp only [Skel.sub] at hi
      split at hi
      · exact List.mem_append_left _ (ihp hi x hx)
      · exact List.mem_append_right _ (ihq hi x hx)
  | loop p ih =>
    intro Q i hi x hx
    cases i with
    | zero => cases hi; exact hx
    | succ i => exact ih hi x hx
  | block ℓ y p ih | scope d p ih =>
    intro Q i hi x hx
    cases i with
    | zero => cases hi; exact hx
    | succ i => exact List.mem_append_right _ (ih hi x hx)
  | register a p ih =>
    intro Q i hi x hx
    cases i with
    | zero => cases hi; exact hx
    | succ i => exact List.mem_append_right _ (List.mem_append_right _ (ih hi x hx))
  | _ =>
    intro Q i hi x hx
    cases i with
    | zero => cases hi; exact hx
    | succ i => cases hi

/-- The names of every reached state are mentioned by the source. -/
theorem reached_mentioned {v : Spot} (hv : Γ.Reached P v) : Mentioned (Γ.mentions P) v.2 := by
  have bind : ∀ {i : Nat} {Q : Skel} {x : Nat}, P.sub i = some Q → x ∈ Q.binders → x ∈ Γ.mentions P := fun h hx =>
    List.mem_append_right _ (binders_sub h _ hx)
  induction hv with
  | start =>
    have : ∀ (l b : List (NKey × SVal)), (∀ p ∈ l, p.1.1 = 0 → p.1.2.1 ∈ Γ.mentions P) → (∀ p ∈ b, p.1.1 = 0 → p.1.2.1 ∈ Γ.mentions P) →
        ∀ p ∈ l.foldl (fun l p => upd NKey.lt p.1 p.2 l) b, p.1.1 = 0 → p.1.2.1 ∈ Γ.mentions P := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons q l ih =>
        intro b h h'
        refine ih _ (fun p hp => h p (.tail _ hp)) fun p hp h₀ => ?_
        rcases mem_upd hp with rfl | hp
        · exact h q (.head _) h₀
        · exact h' p hp h₀
    refine this Γ.entry.names [] (fun p hp h₀ => ?_) (fun _ h => by cases h)
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨p, hp, by rw [ite_eq_left h₀]⟩)
  | @step v v' _ hm ih =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    obtain ⟨n, s⟩ := v
    show Mentioned _ (Γ.post P n e.1 s)
    have ih : Mentioned (Γ.mentions P) s := ih
    have hrb : Mentioned (Γ.mentions P) (rebind P n s) := by
      have no : ∀ {k : NKey}, k.1 ≠ 0 → k.1 = 0 → k.2.1 ∈ Γ.mentions P := fun h h' => absurd h' h
      obtain ⟨cur, kont⟩ := n
      unfold rebind
      split
      · split
        · rename_i ℓ x p hs
          split
          · refine Mentioned.name ?_ (no (by decide))
            split
            · exact ih.name fun _ => bind hs (List.mem_append_left _ (by simp [nVar]))
            · exact ih
          · exact ih
        · exact ih
      · split
        · exact ih.name (no (by decide))
        · rename_i x o hs; exact ih.name fun _ => bind hs (.head _)
        · exact foldl_mentioned (fun a _ s h => h.name (no (by simp [nCap]))) ih
        · exact ih
      · split
        · rename_i a p hs
          refine Mentioned.name (Mentioned.name (foldl_mentioned (fun q hq s h => ?_) ih) (no (by simp [nKept]))) (no (by decide))
          split
          · exact h.name fun _ => bind hs (List.mem_append_left _ (List.mem_map_of_mem hq))
          · exact h
        · exact ih
      · exact (ih.name (no (by decide))).name (no (by simp [nKept]))
      · split
        · exact ih
        · exact fun p hp h₀ => ih p (List.mem_filter.1 hp).1 h₀
      · exact ih
    have hloc : Mentioned (Γ.mentions P) (let t := rebind P n s; (join P n).elim t fun j => t.rename (Γ.arrive j t) id) := by
      cases join P n with
      | none => exact hrb
      | some j => exact hrb.rename
    unfold post
    split
    · split
      · rename_i i _ h x p q hs
        have hx : ∀ y, x = some y → y ∈ Γ.mentions P := fun y e => bind hs (List.mem_append_left _ (by simp [e]))
        split
        · split
          · exact ih.name fun _ => hx _ rfl
          · exact ih
        · exact mentioned_effect ih hx
      · exact hloc
    · split
      · rename_i i _ u hu
        unfold allocate
        split
        · refine foldl_mentioned (fun q hq s h => h.name fun _ => ?_) (same_names (s := s.rename _ _) rfl ih.rename)
          obtain ⟨d, hd, hdu⟩ := Option.bind_eq_some_iff.1 hu
          unfold Skel.declAt at hd
          split at hd
          · rename_i hs; cases hd
            exact bind hs (List.mem_append_left _ (by rw [hdu]; exact List.mem_map.2 ⟨q, hq, rfl⟩))
          · rename_i hs; cases hd
            exact bind hs (List.mem_append_right _ (List.mem_append_left _ (by rw [hdu]; exact List.mem_map.2 ⟨q, hq, rfl⟩)))
          · cases hd
        · exact ih
      · exact ih
    · exact mentioned_effect ih nofun
    · split
      · unfold deallocate
        split
        · exact same_names (by rw [bury_names]; rfl) ih
        · exact ih
      · exact hrb
    · exact hloc

theorem opdsOf_name {r : Role} {v : SVal} {x : Nat} {o : Opd} (h : o ∈ opdsOf r v x) : o = .var x ∨ ∃ i, o = .nth x i := by
  cases v with
  | other => cases h
  | desig a q => cases r <;> (simp only [opdsOf] at h; split at h <;> first | (cases List.mem_singleton.1 h; exact .inl rfl) | cases h)
  | desigs l => obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact .inr ⟨i, rfl⟩

/-- **The frontiers of the renamed source** (B3.5.5): the same boundaries, with the renamed ends. The first operands correspond, since the order
of the names is that of their mention. -/
theorem places_ren {ins : Slot → List EndOp} (h : Γ.Places P ins) : (Γ.ren f).Places (P.ren f) fun p => (ins p).map (·.ren f) where
  edge p := serves_ren.2 (h.edge p)
  only p hp := by
    obtain ⟨e, he, hb⟩ := h.only p fun e => hp (by rw [e]; rfl)
    exact ⟨f.edge e, edge_ren.2 ⟨e, he, rfl⟩, boundary_ren.trans hb⟩
  first p es' he hs t ht := by
    obtain ⟨e', he', hb⟩ := he
    obtain ⟨e, he, rfl⟩ := edge_ren.1 he'
    have hb : boundary P e = some p := boundary_ren.symm.trans hb
    obtain ⟨es, hes, rfl⟩ := serves_image hs ⟨e, he, hb⟩
    rw [List.zip_map] at ht
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 ht
    have hf := h.first p es ⟨e, he, hb⟩ hes (a, b) hab
    have hn : ∀ x : EndOp, (x.ren f).opd = x.opd.ren f := fun x => by cases x <;> rfl
    show Opd.lt _ (b.ren f).opd (a.ren f).opd = false
    rw [mentions_ren, hn, hn, opd_lt_ren]
    · exact hf
    · intro x hx
      obtain ⟨q, -, hn⟩ := hes e he hb
      have hm := reached_mentioned (linkOf_reached he)
      have key : ∀ {es : List EndOp} {q : List Role}, (Γ.linkOf P e).dst.2.Names es q → ∀ b ∈ es, ∀ x, (b.opd = .var x ∨ ∃ i, b.opd = .nth x i) → x ∈ Γ.mentions P := by
        intro es q h
        induction h with
        | nil => intro b hb; cases hb
        | @cons o r es q ho _ ih =>
          intro b hb x hx
          rcases List.mem_cons.1 hb with rfl | hb
          · rw [Role.endBy_opd] at hx
            obtain ⟨p, hp, h₀, ho⟩ := mem_operands.1 ho
            have := hm p hp h₀
            rcases opdsOf_name ho with e | ⟨i, e⟩ <;> rw [e] at hx <;> rcases hx with hx | ⟨j, hx⟩ <;> cases hx <;> exact this
          · exact ih b hb x hx
      exact key hn b (List.of_mem_zip hab).2 x hx

end Decls

/-! ## The plans -/

section
variable {Θ : Contracts} {X : Type} (f : Alpha)

/-- The renamed operation: its operands (P26). -/
def Head.ren : Head Θ X → Head Θ X
  | .value τ v => .value τ v
  | .pure g os => .pure g (os.map (·.ren f))
  | .readV d => .readV (d.ren f)
  | .follow d s => .follow (d.ren f) s
  | .write d e => .write (d.ren f) (e.ren f)
  | .endV d => .endV (d.ren f)
  | .observe d o => .observe (d.ren f) o
  | .store d o e => .store (d.ren f) o (e.ren f)
  | .rmw d o g os => .rmw (d.ren f) o g (os.map (·.ren f))
  | .cas d s c q e n => .cas (d.ren f) s c q (e.ren f) (n.ren f)
  | .join t => .join (t.ren f)
  | .derive d m => .derive (d.ren f) m
  | .release d => .release (d.ren f)
  | .split d rs => .split (d.ren f) (rs.map (·.map (·.ren f)))
  | .transfer o d => .transfer (o.ren f) (d.ren f)
  | .depend d y => .depend (d.ren f) (y.ren f)
  | .install y d => .install (y.ren f) (d.ren f)
  | .pin d => .pin (d.ren f)
  | .unpin d t => .unpin (d.ren f) (t.ren f)
  | .mutex o => .mutex (o.map (·.ren f))
  | .fin e => .fin (e.ren f)
  | .ext x os => .ext x (os.map (·.ren f))

/-- A renamed designation of a function: a name of the interface is kept, and an operand is renamed. -/
def Callee.ren : Callee → Callee
  | .code g => .code g
  | .held d s => .held (d.ren f) s

/-- A renamed call: its operands and its destination. The function, its parameters and its site are names of the interface, which
the renaming of a caller keeps. -/
def Call.ren (c : Call) : Call :=
  { c with fn := c.fn.ren f, args := c.args.map fun e => (e.1, e.2.ren f), implicit := c.implicit.map (·.ren f), dest := c.dest.map (·.ren f) }

/-- The renamed plan: its names, its registration sites and its scopes (P26). The labels of its blocks are kept. A launch renames its operands and the name of its result. -/
def Plan.ren : Plan Θ X → Plan Θ X
  | .skip => .skip
  | .op h x p q => .op (h.ren f) (x.map f.name) p.ren q.ren
  | .seq p q => .seq p.ren q.ren
  | .cond t p q => .cond (t.ren f) p.ren q.ren
  | .loop p => .loop p.ren
  | .block ℓ x p => .block ℓ (x.map f.name) p.ren
  | .exit w o => .exit w (o.map (·.ren f))
  | .trap => .trap
  | .scope d p => .scope (d.ren f) p.ren
  | .intro x o => .intro (f.name x) (o.ren f)
  | .register a p => .register (a.ren f) p.ren
  | .edge w p q => .edge w p.ren q.ren
  | .call c => .call (c.ren f)
  | .launch c x => .launch (c.ren f) (x.map f.name)

variable {f}

theorem Head.skel_ren {h : Head Θ X} : (h.ren f).skel = h.skel.ren f := by cases h <;> rfl

theorem Plan.skel_ren : ∀ {p : Plan Θ X}, (p.ren f).skel = p.skel.ren f
  | .op h x p q => by simp only [ren, skel, Skel.ren, Head.skel_ren, skel_ren (p := p), skel_ren (p := q)]
  | .seq p q | .cond _ p q | .edge _ p q => by simp only [ren, skel, Skel.ren, skel_ren (p := p), skel_ren (p := q)]
  | .loop p | .block _ _ p | .scope _ p | .register _ p => by simp only [ren, skel, Skel.ren, skel_ren (p := p)]
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => rfl

theorem finsOf_ren : ∀ {es : List EndOp}, (finsOf (es.map (·.ren f)) : Plan Θ X) = (finsOf es).ren f
  | [] => rfl
  | [_] => rfl
  | e :: e' :: es => by
    show Plan.seq (.op (.fin (e.ren f)) none .skip .skip) (finsOf ((e' :: es).map (·.ren f))) = _
    rw [finsOf_ren]; rfl

theorem before_ren {es : List EndOp} {p : Plan Θ X} : before (es.map (·.ren f)) (p.ren f) = (before es p).ren f := by
  cases es with
  | nil => rfl
  | cons e es => show Plan.seq (finsOf ((e :: es).map (·.ren f))) (p.ren f) = _; rw [finsOf_ren]; rfl

theorem Skel.points_ren {ws : List (Option Way)} {v : Option (Option Way)} : ∀ {P : Skel} {i : Nat}, (P.ren f).points ws v i = P.points ws v i
  | .op _ _ p q, i | .seq p q, i | .edge _ p q, i | .cond p q, i => by
    simp only [Skel.ren, Skel.points, Skel.size_ren, Skel.points_ren (P := p), Skel.points_ren (P := q)]
  | .loop p, i | .block _ _ p, i | .scope _ p, i => by simp only [Skel.ren, Skel.points, Skel.points_ren (P := p)]
  | .register _ _, _ | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ | .call, _ => rfl

theorem Skel.ways_ren : ∀ {P : Skel}, (P.ren f).ways = P.ways
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => by simp only [Skel.ren, Skel.ways, Skel.ways_ren (P := p), Skel.ways_ren (P := q)]
  | .loop p | .scope _ p | .register _ p | .block _ _ p => Skel.ways_ren (P := p)
  | .exit _ _ | .skip | .trap | .intro _ _ | .call => rfl

theorem Skel.fresh_ren : ∀ {P : Skel}, (P.ren f).fresh = P.fresh
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => by simp only [Skel.ren, Skel.fresh, Skel.fresh_ren (P := p), Skel.fresh_ren (P := q)]
  | .loop p | .scope _ p | .register _ p => Skel.fresh_ren (P := p)
  | .block _ _ p => by simp only [Skel.ren, Skel.fresh, Skel.fresh_ren (P := p)]
  | .exit _ _ | .skip | .trap | .intro _ _ | .call => rfl

theorem choose_ren {g g' : Option Way → Plan Θ X} {p : Plan Θ X} (hg : ∀ w, g' w = (g w).ren f) : ∀ {ws : List (Option Way)},
    choose g' (p.ren f) ws = (choose g p ws).ren f
  | [] => rfl
  | w :: ws => by simp only [choose, Plan.ren, hg, choose_ren hg]

theorem weave_ren {ins : Slot → List EndOp} {ws : List (Option Way)} {ℓ : Nat} : ∀ {p : Plan Θ X} {v : Option (Option Way)} {i : Nat},
    (p.ren f).weave (fun s => (ins s).map (·.ren f)) ws ℓ v i = (p.weave ins ws ℓ v i).ren f := by
  have hsz : ∀ p : Plan Θ X, (p.ren f).skel.size = p.skel.size := fun p => by rw [Plan.skel_ren, Skel.size_ren]
  intro p
  induction p with
  | op h x p q ihp ihq =>
    intro v i
    simp only [Plan.ren, Plan.weave, ihp, ihq, hsz, before_ren, finsOf_ren, List.map_eq_nil_iff]
    split
    · rfl
    · rw [Head.skel_ren]; cases h <;> rfl
  | seq p q ihp ihq => intro v i; simp only [Plan.ren, Plan.weave, ihp, ihq, hsz]
  | cond t p q ihp ihq => intro v i; simp only [Plan.ren, Plan.weave, ihp, ihq, hsz, before_ren]
  | loop p ih | block ℓ' x p ih => intro v i; simp only [Plan.ren, Plan.weave, ih]
  | scope d p ih =>
    intro v i
    have he : (ws.flatMap fun w => ((ins (.freed i w v)).map (·.ren f)).map fun e => ((w, Pos.start), e)) =
        (ws.flatMap fun w => (ins (.freed i w v)).map fun e => ((w, Pos.start), e)).map fun e => ((e.1.1, e.1.2.ren f), e.2.ren f) := by
      simp only [List.map_flatMap, List.map_map]; rfl
    simp only [Plan.ren, Plan.weave, ih, before_ren, he, List.map_eq_nil_iff]
    split <;> rfl
  | register a p ih =>
    intro v i
    simp only [Plan.ren, Plan.weave, Plan.skel_ren, Skel.points_ren, ne_eq, List.map_eq_nil_iff]
    exact congrArg _ (choose_ren fun w => by rw [ih, before_ren])
  | _ => intros; rfl

theorem insert_ren {ins : Slot → List EndOp} {p : Plan Θ X} : (p.ren f).insert (fun s => (ins s).map (·.ren f)) = (p.insert ins).ren f := by
  unfold Plan.insert
  rw [Plan.skel_ren, Skel.fresh_ren, show (p.skel.ren f).closings = p.skel.closings by unfold Skel.closings; rw [Skel.ways_ren], weave_ren, before_ren]

/-- **The designation commutes with every admissible renaming of the source** (B3.1.1, B3.5.5, B3.5.6; P26): the renamed plan is designated by the
renamed declarations for the renamed base plan. -/
theorem designated_ren {Γ : Decls} {b d : Plan Θ X} (h : Designated Γ b d) : Designated (Γ.ren f) (b.ren f) (d.ren f) := by
  obtain ⟨hc, ins, hi, rfl⟩ := h
  refine ⟨fun c hf => ?_, _, ?_, insert_ren.symm⟩
  · rw [Plan.skel_ren] at hf
    obtain ⟨c₀, h, -⟩ := Decls.faulty_ren.1 hf
    exact hc c₀ h
  · rw [Plan.skel_ren]; exact Decls.places_ren hi

/-- Each designated plan of the renamed source is a renamed designated plan. -/
theorem designated_ren_iff {Γ : Decls} {b d' : Plan Θ X} : Designated (Γ.ren f) (b.ren f) d' ↔ ∃ d, Designated Γ b d ∧ d.ren f = d' := by
  constructor
  · intro h
    obtain ⟨n, r, hr⟩ := designate_total Γ b
    obtain ⟨h₁, h₂⟩ := designate_iff hr
    rcases r with c | d
    · obtain ⟨c, hc⟩ := h₂.1 ⟨c, rfl⟩
      exact absurd (by rw [Plan.skel_ren]; exact Decls.faulty_ren.2 ⟨c, hc, rfl⟩) (h.1 (c.ren f))
    · have hd := (h₁ d).1 rfl
      exact ⟨d, hd, designated_unique (designated_ren hd) h⟩
  · rintro ⟨d, h, rfl⟩; exact designated_ren h

end

end Ern.ControlFlow
