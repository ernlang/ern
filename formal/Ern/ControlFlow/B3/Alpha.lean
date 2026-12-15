import Ern.ControlFlow.B3.Designate

/-!
# B3 — designation under a fresh renaming of the roles

Statements of block B3 of the control flow design text, sections B3.2.1 and B3.5.6, and of B1-P26.
The design text is not normative; the frozen specifications prevail.

* `POp.ren_comp`, `POp.ren_congr`: composition and congruence of renamings.
* `Graph.canon_ren`, `Graph.canon_ren_inj`, `Contract.canon_ren_inj`: the canonical form depends
  only on the creation ranks.
* `Formed_ren`: formation is invariant under a fresh renaming.
* `designateP_ren`: the designation of a renamed plan is the canonical designation of the plan,
  renamed back through the creation sites of the renamed plan.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3


theorem Route.ren_comp (σ τ : Nat → Nat) (w : Route) : (w.ren σ).ren τ = w.ren (τ ∘ σ) := by
  cases w <;> rfl

theorem PElem.ren_comp (σa σp τa τp : Nat → Nat) (e : PElem) :
    (e.ren σa σp).ren τa τp = e.ren (τa ∘ σa) (τp ∘ σp) := by
  cases e with
  | mk p q r => simp [PElem.ren, Option.map_map]

theorem POp.ren_comp (σa σp τa τp : Nat → Nat) (op : POp) :
    (op.ren σa σp).ren τa τp = op.ren (τa ∘ σa) (τp ∘ σp) := by
  cases op <;> simp [POp.ren, Route.ren_comp, PElem.ren_comp, List.map_map, Function.comp_def]

theorem Route.ren_congr {σ τ : Nat → Nat} (w : Route) (h : ∀ r ∈ w.roles, σ r = τ r) :
    w.ren σ = w.ren τ := by
  cases w with
  | root => rfl
  | via r => simp [Route.ren, h r (by simp [Route.roles])]

theorem PElem.ren_congr {σa σp τa τp : Nat → Nat} (e : PElem)
    (ha : ∀ r ∈ e.root.toList, σa r = τa r) (hp : ∀ q ∈ e.place :: e.parent.toList, σp q = τp q) :
    e.ren σa σp = e.ren τa τp := by
  cases e with
  | mk p q r =>
    simp only [PElem.ren, PElem.mk.injEq]
    refine ⟨hp p (by simp), ?_, ?_⟩
    · cases q <;> simp_all
    · cases r <;> simp_all

theorem POp.ren_congr {σa σp τa τp : Nat → Nat} (op : POp)
    (ha : ∀ r ∈ op.refA, σa r = τa r) (hp : ∀ q ∈ op.refP, σp q = τp q) :
    op.ren σa σp = op.ren τa τp := by
  cases op with
  | skip | exit => rfl
  | enter ls =>
    simp only [POp.ren, POp.enter.injEq]
    apply List.map_congr_left
    intro e he
    apply PElem.ren_congr
    · intro r hr; apply ha; simp only [POp.refA, List.mem_filterMap]; exact ⟨e, he, by simpa using hr⟩
    · intro q hq
      apply hp
      simp only [POp.refP, List.mem_append, List.mem_map, List.mem_filterMap]
      simp only [List.mem_cons, Option.mem_toList] at hq
      rcases hq with rfl | hq
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, by simpa using hq⟩
  | alloc pr ow sh =>
    simp only [POp.ren, POp.alloc.injEq]
    refine ⟨hp pr (by simp [POp.refP]), hp ow (by simp [POp.refP]), ?_⟩
    apply List.map_congr_left
    intro e he
    apply PElem.ren_congr
    · intro r hr; apply ha; simp only [POp.refA, List.mem_filterMap]; exact ⟨e, he, by simpa using hr⟩
    · intro q hq
      apply hp
      simp only [POp.refP, List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap]
      simp only [List.mem_cons, Option.mem_toList] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e, he, by simpa using hq⟩))
  | derive r s rg m =>
    simp only [POp.ren, POp.derive.injEq]
    exact ⟨ha r (by simp [POp.refA]), ha s (by simp [POp.refA]),
      List.map_congr_left (fun q hq => hp q (by simpa [POp.refP] using hq)), trivial⟩
  | store a p w =>
    simp only [POp.ren, POp.store.injEq]
    exact ⟨ha a (by simp [POp.refA]), hp p (by simp [POp.refP]),
      Route.ren_congr w (fun r hr => ha r (by simp [POp.refA, hr]))⟩
  | release a => simp [POp.ren, ha a (by simp [POp.refA])]
  | iRelease a => simp [POp.ren, ha a (by simp [POp.refA])]
  | transfer s d w dw =>
    simp only [POp.ren, POp.transfer.injEq]
    exact ⟨hp s (by simp [POp.refP]), hp d (by simp [POp.refP]),
      Route.ren_congr w (fun r hr => ha r (by simp [POp.refA, hr])),
      Route.ren_congr dw (fun r hr => ha r (by simp [POp.refA, hr]))⟩
  | read a ls =>
    simp only [POp.ren, POp.read.injEq]
    exact ⟨ha a (by simp [POp.refA]), List.map_congr_left (fun q hq => hp q (by simpa [POp.refP] using hq))⟩
  | write a ls =>
    simp only [POp.ren, POp.write.injEq]
    exact ⟨ha a (by simp [POp.refA]), List.map_congr_left (fun q hq => hp q (by simpa [POp.refP] using hq))⟩
  | depend q x =>
    simp only [POp.ren, POp.depend.injEq]
    exact ⟨hp q (by simp [POp.refP]), ha x (by simp [POp.refA])⟩
  | endUse p w =>
    simp only [POp.ren, POp.endUse.injEq]
    exact ⟨hp p (by simp [POp.refP]), Route.ren_congr w (fun r hr => ha r (by simp [POp.refA, hr]))⟩
  | iEndUse p w =>
    simp only [POp.ren, POp.iEndUse.injEq]
    exact ⟨hp p (by simp [POp.refP]), Route.ren_congr w (fun r hr => ha r (by simp [POp.refA, hr]))⟩
  | free p au => simp [POp.ren, hp p (by simp [POp.refP])]

theorem POp.newA_ren (σa σp : Nat → Nat) (op : POp) : (op.ren σa σp).newA = op.newA.map σa := by
  cases op <;> simp [POp.ren, POp.newA, PElem.ren, List.filterMap_map, List.map_filterMap,
    Function.comp_def]

theorem POp.newP_ren (σa σp : Nat → Nat) (op : POp) : (op.ren σa σp).newP = op.newP.map σp := by
  cases op <;> simp [POp.ren, POp.newP, PElem.ren, Function.comp_def]

theorem Graph.sitesA_ren (σa σp : Nat → Nat) (G : Graph) :
    (G.ren σa σp).sitesA = G.sitesA.map σa := by
  simp [Graph.sitesA, Graph.ren, List.flatMap, List.map_flatten, POp.newA_ren, Function.comp_def]

theorem Graph.sitesP_ren (σa σp : Nat → Nat) (G : Graph) :
    (G.ren σa σp).sitesP = G.sitesP.map σp := by
  simp [Graph.sitesP, Graph.ren, List.flatMap, List.map_flatten, POp.newP_ren, Function.comp_def]

theorem idxOf_map_of_inj (σ : Nat → Nat) (x : Nat) :
    ∀ (l : List Nat), (∀ y ∈ l, σ y = σ x → y = x) → (l.map σ).idxOf (σ x) = l.idxOf x
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hy : y = x
    · subst hy
      have e1 : (σ y == σ y) = true := decide_eq_true rfl
      have e2 : (y == y) = true := decide_eq_true rfl
      rw [e1, e2]; rfl
    · have : σ y ≠ σ x := fun e => hy (h y List.mem_cons_self e)
      simp only [beq_iff_eq, this, hy, ite_false]
      rw [idxOf_map_of_inj σ x l (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- `σ` is injective on the list `l`. -/
def InjOn (σ : Nat → Nat) (l : List Nat) : Prop := ∀ x ∈ l, ∀ y ∈ l, σ x = σ y → x = y

/-- Every role referred to by a node of `G` has a creation site. -/
def RefsIn (G : Graph) : Prop :=
  ∀ n ∈ G, (∀ r ∈ n.op.refA, r ∈ G.sitesA) ∧ (∀ q ∈ n.op.refP, q ∈ G.sitesP)

/-- **Renaming the roles injectively does not change the canonical form** (B3.5.6, B1-P26): the
canonical plan, on which designation is computed, depends only on the creation ranks. -/
theorem Graph.canon_ren (G : Graph) (σa σp : Nat → Nat) (hR : RefsIn G)
    (ha : InjOn σa G.sitesA) (hp : InjOn σp G.sitesP) : (G.ren σa σp).canon = G.canon := by
  unfold Graph.canon
  rw [Graph.sitesA_ren, Graph.sitesP_ren]
  simp only [Graph.ren, List.map_map]
  apply List.map_congr_left
  intro n hn
  simp only [Function.comp_apply, Node.mk.injEq, and_true, POp.ren_comp]
  apply POp.ren_congr
  · intro r hr
    exact idxOf_map_of_inj σa r _ (fun y hy e => ha y hy r ((hR n hn).1 r hr) e)
  · intro q hq
    exact idxOf_map_of_inj σp q _ (fun y hy e => hp y hy q ((hR n hn).2 q hq) e)

theorem Route.roles_ren (σ : Nat → Nat) (w : Route) : (w.ren σ).roles = w.roles.map σ := by
  cases w <;> rfl

theorem POp.refA_ren (σa σp : Nat → Nat) (op : POp) : (op.ren σa σp).refA = op.refA.map σa := by
  cases op <;> simp [POp.ren, POp.refA, PElem.ren, Route.roles_ren, List.filterMap_map,
    List.map_filterMap, Function.comp_def]

theorem POp.refP_ren (σa σp : Nat → Nat) (op : POp) : (op.ren σa σp).refP = op.refP.map σp := by
  cases op <;> simp [POp.ren, POp.refP, PElem.ren, List.filterMap_map, List.map_filterMap,
    Function.comp_def]

theorem nodup_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) :
    (l.map σ).Nodup ↔ l.Nodup := by
  simp only [List.Nodup, List.pairwise_map]
  exact List.Pairwise.iff (fun a b => ⟨fun h e => h (congrArg σ e), fun h e => h (hσ e)⟩)

theorem mem_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) (x : Nat) :
    σ x ∈ l.map σ ↔ x ∈ l := by
  simp only [List.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => hσ e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem contains_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) (x : Nat) :
    (l.map σ).contains (σ x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact mem_map_inj hσ l x

theorem all_mem_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l m : List Nat) :
    (l.map σ).all (· ∈ m.map σ) = l.all (· ∈ m) := by
  simp only [List.all_map, Function.comp_def, mem_map_inj hσ]

theorem shapeOK_ren {σa σp : Nat → Nat} (hp : Function.Injective σp) (ls : List PElem) :
    shapeOK (ls.map (PElem.ren σa σp)) = shapeOK ls := by
  simp only [shapeOK, List.length_map]
  congr 1
  funext i
  by_cases hi : i < ls.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    cases e : ls[i] with
    | mk p q r =>
      simp only [PElem.ren, Option.isSome_map, Option.isNone_map]
      cases q with
      | none => rfl
      | some q =>
        simp only [List.map_take, List.map_map, Function.comp_def, PElem.ren, Option.map_some]
        rw [show (List.take i (ls.map fun x => σp x.place)) =
          (List.take i (ls.map (·.place))).map σp by simp [List.map_take, Function.comp_def]]
        rw [contains_map_inj hp]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)]

theorem POp.sitesOK_ren {σa σp : Nat → Nat} (hp : Function.Injective σp) (op : POp) :
    (op.ren σa σp).sitesOK = op.sitesOK := by
  cases op <;> simp [POp.ren, POp.sitesOK, shapeOK_ren hp, List.filter_map, Function.comp_def,
    PElem.ren]

theorem Contract.refA_ren (σa σp : Nat → Nat) (Γ : Contract) :
    (Γ.ren σa σp).refA = Γ.refA.map σa := by
  simp [Contract.ren, Contract.refA, List.map_flatMap, List.flatMap_map, Route.roles_ren]

theorem Contract.refP_ren (σa σp : Nat → Nat) (Γ : Contract) :
    (Γ.ren σa σp).refP = Γ.refP.map σp := by
  simp [Contract.ren, Contract.refP, Function.comp_def]

/-- **Formation is invariant under a fresh renaming of the roles** (B3.2.1, B1-P26). -/
theorem Formed_ren (G : Graph) (Γ : Contract) {σa σp : Nat → Nat} (ha : Function.Injective σa)
    (hp : Function.Injective σp) : Formed (G.ren σa σp) (Γ.ren σa σp) = Formed G Γ := by
  simp only [Formed, Graph.sitesA_ren, Graph.sitesP_ren, nodup_map_inj ha, nodup_map_inj hp,
    Contract.refA_ren, Contract.refP_ren, all_mem_map_inj ha, all_mem_map_inj hp]
  congr 2
  simp only [Graph.ren, List.all_map, Function.comp_def, POp.sitesOK_ren hp, POp.refA_ren,
    POp.refP_ren, all_mem_map_inj ha, all_mem_map_inj hp, List.length_map]
  congr 1
  congr 1
  funext n
  congr 1
  cases n.op <;> rfl

theorem idxIn_map_comp {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) :
    (idxIn (l.map σ)) ∘ σ = idxIn l := by
  funext x
  exact idxOf_map_of_inj σ x l (fun y _ e => hσ e)

/-- **Renaming the roles freshly does not change the canonical plan** (B3.5.6, B1-P26). -/
theorem Graph.canon_ren_inj (G : Graph) {σa σp : Nat → Nat} (ha : Function.Injective σa)
    (hp : Function.Injective σp) : (G.ren σa σp).canon = G.canon := by
  unfold Graph.canon
  rw [Graph.sitesA_ren, Graph.sitesP_ren]
  simp only [Graph.ren, List.map_map]
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply, POp.ren_comp, idxIn_map_comp ha, idxIn_map_comp hp]

theorem Contract.ren_comp (σa σp τa τp : Nat → Nat) (Γ : Contract) :
    (Γ.ren σa σp).ren τa τp = Γ.ren (τa ∘ σa) (τp ∘ σp) := by
  simp [Contract.ren, List.map_map, Function.comp_def, Route.ren_comp]

/-- **Renaming the roles freshly does not change the canonical contract** (B3.5.1, B1-P26). -/
theorem Contract.canon_ren_inj (G : Graph) (Γ : Contract) {σa σp : Nat → Nat}
    (ha : Function.Injective σa) (hp : Function.Injective σp) :
    (Γ.ren σa σp).canon (G.ren σa σp) = Γ.canon G := by
  unfold Contract.canon
  rw [Graph.sitesA_ren, Graph.sitesP_ren, Contract.ren_comp, idxIn_map_comp ha,
    idxIn_map_comp hp]

/-- The designated plan of a canonical computation, renamed back to the roles of `G` through its
creation sites (B3.5.6). -/
def backTo (G : Graph) : Except FErr Graph → Except FErr Graph
  | .error e => .error (e.ren (fun u => G.sitesA.getD u u) (fun u => G.sitesP.getD u u))
  | .ok H => .ok (H.ren (fun u => G.sitesA.getD u u) (fun u => G.sitesP.getD u u))

theorem designateP_eq (pol : SuspPolicy) (G : Graph) (Γ : Contract) :
    designateP pol G Γ =
      if Formed G Γ then backTo G (designateC G.canon (Γ.canon G) pol) else .error .malformed := by
  unfold designateP
  by_cases h : Formed G Γ = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    cases designateC G.canon (Γ.canon G) pol <;> rfl
  · simp [h]

/-- **Designation is invariant under a fresh renaming of the roles** (B3.5.6, B1-P26): the
designation of the renamed plan and of the plan are the same canonical result, each renamed back
through its own creation sites; formation is unchanged. -/
theorem designateP_ren (pol : SuspPolicy) (G : Graph) (Γ : Contract) {σa σp : Nat → Nat}
    (ha : Function.Injective σa) (hp : Function.Injective σp) :
    designateP pol (G.ren σa σp) (Γ.ren σa σp) =
      if Formed G Γ then backTo (G.ren σa σp) (designateC G.canon (Γ.canon G) pol)
      else .error .malformed := by
  rw [designateP_eq, Formed_ren G Γ ha hp, Graph.canon_ren_inj G ha hp,
    Contract.canon_ren_inj G Γ ha hp]

end Ern.ControlFlow.B3
