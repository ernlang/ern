import Ern.ControlFlow.Track

/-!
# The finite vocabulary of a plan (B3.6.1)

* `Vocab`: the atoms on the names that a plan reads or binds, its internal literals, its roles, common positions included, its types and its
  sites;
* `obls_within`, `edge_within`: the obligations of every reached node, and the effects of its edges, read these atoms only;
* `vocab_bounded`: they are finitely many;
* `vocab_decides`: two valuations that agree on them agree on every obligation and on the facts after every edge.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## What a query reads -/

/-- The query reads atoms of `V` only (B3.6.2). -/
def Query.Within (V : Atom → Prop) : Query → Prop
  | .fact f => V f
  | .not φ => φ.Within V
  | .con φ ψ | .dis φ ψ => φ.Within V ∧ (ψ ()).Within V
  | _ => _root_.True

/-- The effect reads atoms of `V` only for the facts of `V`, and it establishes such facts only (B3.6.3). -/
def Eff.Within (V : Atom → Prop) (E : Eff) : Prop := (∀ f, V f → (E.keep f).Within V) ∧ ∀ g ∈ E.gain, V g.1 ∧ g.2.Within V

section
variable {V : Atom → Prop}

@[simp] theorem Query.within_tt : Query.tt.Within V := trivial
@[simp] theorem Query.within_ff : Query.ff.Within V := trivial
@[simp] theorem Query.within_any : Query.any.Within V := trivial
@[simp] theorem Query.within_fact {f : Atom} : (Query.fact f).Within V ↔ V f := Iff.rfl
@[simp] theorem Query.within_not {φ : Query} : (Query.not φ).Within V ↔ φ.Within V := Iff.rfl
@[simp] theorem Query.within_and {φ ψ : Query} : (φ.and ψ).Within V ↔ φ.Within V ∧ ψ.Within V := Iff.rfl
@[simp] theorem Query.within_or {φ ψ : Query} : (φ.or ψ).Within V ↔ φ.Within V ∧ ψ.Within V := Iff.rfl
@[simp] theorem Query.within_imp {φ ψ : Query} : (φ.imp ψ).Within V ↔ φ.Within V ∧ ψ.Within V := Iff.rfl
@[simp] theorem Query.within_when {p : Prop} [Decidable p] : (Query.when p).Within V := by unfold Query.when; split <;> trivial

@[simp] theorem Query.within_all {α : Type} {l : List α} {φ : α → Query} : (Query.all l φ).Within V ↔ ∀ a ∈ l, (φ a).Within V := by
  induction l with
  | nil => simp [Query.all]
  | cons a l ih => simp [Query.all, ih]

@[simp] theorem Query.within_ex {α : Type} {l : List α} {φ : α → Query} : (Query.ex l φ).Within V ↔ ∀ a ∈ l, (φ a).Within V := by
  induction l with
  | nil => simp [Query.ex]
  | cons a l ih => simp [Query.ex, ih]

theorem Query.within_subst {σ : Atom → Query} (hσ : ∀ f, V f → (σ f).Within V) : ∀ {φ : Query}, φ.Within V → (φ.subst σ).Within V
  | .fact _, h => hσ _ h
  | .not φ, h => within_subst (φ := φ) hσ h
  | .con φ ψ, h | .dis φ ψ, h => ⟨within_subst (φ := φ) hσ h.1, within_subst (φ := ψ ()) hσ h.2⟩
  | .tt, _ | .ff, _ | .any, _ => trivial

/-- A query has the same truth in two valuations that agree on what it reads. -/
theorem Query.holds_congr {u : Bool} {t t' : Atom → Bool} (ht : ∀ f, V f → t f = t' f) : ∀ {φ : Query}, φ.Within V → φ.holds u t = φ.holds u t'
  | .fact _, h => ht _ h
  | .not φ, h => by simp only [holds, holds_congr (φ := φ) ht h]
  | .con φ ψ, h | .dis φ ψ, h => by simp only [holds, holds_congr (φ := φ) ht h.1, holds_congr (φ := ψ ()) ht h.2]
  | .tt, _ | .ff, _ | .any, _ => rfl

/-- And the same possible truths in two states that agree on what it reads. -/
theorem Query.may_congr {S S' : AState} (hS : ∀ f, V f → ∀ b, S f b ↔ S' f b) : ∀ {φ : Query} {b : Bool}, φ.Within V → (φ.may S b ↔ φ.may S' b)
  | .fact _, _, h => hS _ h _
  | .not φ, _, h => may_congr (φ := φ) hS h
  | .con φ ψ, true, h | .dis φ ψ, false, h => and_congr (may_congr (φ := φ) hS h.1) (may_congr (φ := ψ ()) hS h.2)
  | .con φ ψ, false, h | .dis φ ψ, true, h => or_congr (may_congr (φ := φ) hS h.1) (may_congr (φ := ψ ()) hS h.2)
  | .tt, _, _ | .ff, _, _ | .any, _, _ => Iff.rfl

/-- The same for an effect that may also list, under a false condition, a fact outside of `V`. -/
def Eff.Near (V : Atom → Prop) (E : Eff) : Prop :=
  (∀ f, V f → (E.keep f).Within V) ∧ ∀ g ∈ E.gain, (V g.1 ∨ g.2 = .ff) ∧ g.2.Within V

theorem Eff.Within.near {E : Eff} (h : E.Within V) : E.Near V := ⟨h.1, fun g hg => ⟨.inl (h.2 g hg).1, (h.2 g hg).2⟩⟩

theorem Eff.Near.post {E : Eff} (h : E.Near V) {f : Atom} (hf : V f) : (E.post f).Within V := by
  unfold Eff.post
  simp only [Query.within_or, Query.within_and, Query.within_fact, Query.within_ex, List.mem_filter]
  exact ⟨⟨hf, h.1 f hf⟩, fun g hg => (h.2 g hg.1).2⟩

theorem Eff.Near.also {E E' : Eff} (h : E.Near V) (h' : E'.Near V) : (E.also E').Near V :=
  ⟨fun f hf => ⟨h.1 f hf, h'.1 f hf⟩, fun g hg => (List.mem_append.1 hg).elim (h.2 g) (h'.2 g)⟩

theorem Eff.Within.also {E E' : Eff} (h : E.Within V) (h' : E'.Within V) : (E.also E').Within V :=
  ⟨fun f hf => ⟨h.1 f hf, h'.1 f hf⟩, fun g hg => (List.mem_append.1 hg).elim (h.2 g) (h'.2 g)⟩

theorem Eff.Within.next {E E' : Eff} (h : E.Within V) (h' : E'.Within V) : (E.next E').Within V := by
  refine ⟨fun f hf => ⟨h.1 f hf, Query.within_subst (fun f hf => h.near.post hf) (h'.1 f hf)⟩, fun g hg => ?_⟩
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨(h'.2 g' hg').1, Query.within_subst (fun f hf => h.near.post hf) (h'.2 g' hg').2⟩
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨(h.2 g' hg').1, (h.2 g' hg').2, Query.within_subst (fun f hf => h.near.post hf) (h'.1 _ (h.2 g' hg').1)⟩

theorem Eff.within_empty : Eff.Within V {} := ⟨fun _ _ => trivial, fun _ h => by cases h⟩

end

/-! ## The vocabulary -/

/-- The atoms on the names `ks`, the components `js` of their values, and the roles, the types and the sites of the plan (B3.6.1). The names of
the authorities include the common positions of the joins (`rightsOf`). -/
def Vocab (Γ : Decls) (P : Skel) (G : Rules) (ks : List NKey) (js : List Nat) : Atom → Prop
  | .bound k => k ∈ ks
  | .right k j a => k ∈ ks ∧ j ∈ js ∧ a ∈ auths Γ P G
  | .place k j p => k ∈ ks ∧ j ∈ js ∧ p ∈ store Γ P
  | .fits k ts => k ∈ ks ∧ ts ∈ [] :: shapes Γ P G
  | .owing k t => k ∈ ks ∧ t ∈ singles Γ P G
  | .oblig k i => k ∈ ks ∧ i < P.size
  | .act a | .excl a | .framed a => a ∈ auths Γ P G
  | .held a p | .foot a p | .dep p a => a ∈ auths Γ P G ∧ p ∈ store Γ P
  | .via a b | .org a b => a ∈ auths Γ P G ∧ b ∈ auths Γ P G
  | .live p | .ini p _ | .due p => p ∈ store Γ P
  | .own i h => i ∈ unitSites P ∧ h ∈ store Γ P
  | .pinned i p => i < P.size ∧ p ∈ store Γ P
  | .caller => True

section
variable {Θ : Contracts} {X : Type}

/-- The operands that the plan and its declarations name (B3.2.1, B3.2.2). -/
def Plan.operands (Γ : Decls) (G : Rules) (D : Plan Θ X) : List Opd :=
  (List.range D.skel.size).flatMap fun i => D.readsAt i ++ G.route i ++ (Γ.common i).map .var

/-- The names of the parts of the automatic units. -/
def Skel.parted (P : Skel) : List NKey :=
  (List.range P.size).flatMap fun i => ((P.declAt i).bind (·.unit)).elim [] fun u => u.parts.map (nVar ·.1)

/-- The names of the vocabulary: the payload, the names that an edge or the entry binds, and those of the operands. -/
def Plan.keys (Γ : Decls) (G : Rules) (D : Plan Θ X) : List NKey :=
  nPay :: (bindable D.skel G ++ D.skel.parted) ++ (Plan.operands Γ G D).filterMap fun o => (compOf o).map (·.1)

/-- The components of their values. -/
def Plan.comps (Γ : Decls) (G : Rules) (D : Plan Θ X) : List Nat :=
  List.range (width Γ D.skel + 1) ++ (Plan.operands Γ G D).filterMap fun o => (compOf o).map (·.2)

/-- **The vocabulary of a plan** (B3.6.1). -/
def Plan.Atoms (Γ : Decls) (G : Rules) (D : Plan Θ X) : Atom → Prop := Vocab Γ D.skel G (Plan.keys Γ G D) (Plan.comps Γ G D)

end

/-! ## The queries -/

section
variable {Γ : Decls} {P : Skel} {G : Rules} {ks : List NKey} {js : List Nat}

/-- The operand has its name and its component in the vocabulary. -/
def Opd.Known (ks : List NKey) (js : List Nat) (o : Opd) : Prop := ∀ c, compOf o = some c → c.1 ∈ ks ∧ c.2 ∈ js

local notation "V" => Vocab Γ P G ks js

theorem store_leaf {p l : Ref} (hp : p ∈ store Γ P) (hl : l ∈ Γ.leaves P p) : l ∈ store Γ P := by
  obtain ⟨h₁, h₂, -⟩ := Decls.leaves_mem.1 hl
  obtain ⟨-, e⟩ := Decls.above_eq h₂
  obtain ⟨g₁, g₂, g₃⟩ := mem_store.1 hp
  have e₁ : p.site = l.site := by rw [e]
  have e₂ : p.old = l.old := by rw [e]
  exact mem_store.2 ⟨e₁ ▸ g₁, e₁ ▸ h₁, e₂ ▸ g₃⟩

theorem store_part {p q : Ref} (hp : p ∈ store Γ P) (hq : q ∈ Γ.parts P p) : q ∈ store Γ P := by
  obtain ⟨h₁, h₂⟩ := Decls.parts_mem.1 hq
  obtain ⟨-, e⟩ := Decls.above_eq h₂
  obtain ⟨g₁, g₂, g₃⟩ := mem_store.1 hp
  have e₁ : p.site = q.site := by rw [e]
  have e₂ : p.old = q.old := by rw [e]
  exact mem_store.2 ⟨e₁ ▸ g₁, e₁ ▸ h₁, e₂ ▸ g₃⟩

theorem store_above {l p : Ref} (hl : l ∈ store Γ P) (hp : p ∈ Γ.above P l) : p ∈ store Γ P := by
  obtain ⟨h, e⟩ := Decls.above_eq (Γ := Γ) (K := P) hp
  obtain ⟨g₁, g₂, g₃⟩ := mem_store.1 hl
  rw [e]
  exact mem_store.2 ⟨g₁, Nat.lt_of_le_of_lt h g₂, g₃⟩

theorem within_anc : ∀ {n : Nat} {c p : Ref}, c ∈ auths Γ P G → (anc Γ P G n c p).Within V
  | 0, _, _, _ => trivial
  | n + 1, c, p, hc => by
    simp only [anc, Query.within_ex, Query.within_and, Query.within_fact]
    exact fun o ho => ⟨⟨hc, ho⟩, by split; · trivial
                                    · exact within_anc ho⟩

theorem within_desc {c p : Ref} (hc : c ∈ auths Γ P G) : (desc Γ P G c p).Within V := within_anc hc
theorem within_chain {a j : Ref} (ha : a ∈ auths Γ P G) : (chain Γ P G a j).Within V := by
  unfold chain; split
  · trivial
  · exact within_desc ha
theorem within_derived {a : Ref} (ha : a ∈ auths Γ P G) : (derived Γ P G a).Within V := by
  simp only [derived, Query.within_ex, Query.within_fact]; exact fun o ho => ⟨ha, ho⟩

theorem within_allows {m : Mode} {a l : Ref} (ha : a ∈ auths Γ P G) (hl : l ∈ store Γ P) : (allows Γ P G m a l).Within V := by
  simp only [allows, Query.within_and, Query.within_fact, Query.within_all, Query.within_not]
  refine ⟨⟨ha, ha, hl⟩, by split <;> first | exact ha | trivial, fun c hc => ⟨⟨hc, hl⟩, by split <;> first | exact hc | trivial, within_desc hc⟩⟩

theorem within_exer {R : Ref → Ref → Query} (hR : ∀ a b, a ∈ auths Γ P G → b ∈ auths Γ P G → (R a b).Within V) {m : Mode} :
    ∀ {n : Nat} {a : Ref}, a ∈ auths Γ P G → (exer Γ P G R m n a).Within V
  | 0, _, _ => trivial
  | n + 1, a, ha => by
    simp only [exer, Query.within_and, Query.within_or, Query.within_fact, Query.within_ex, Query.within_all]
    exact ⟨⟨ha, by split <;> first | exact ha | trivial⟩, ha, fun h hh => ⟨⟨ha, hh⟩, fun b hb => ⟨hR a b ha hb, within_exer hR hb,
      fun l hl => within_allows hb (store_leaf hh hl)⟩⟩⟩

theorem within_exercise {R : Ref → Ref → Query} (hR : ∀ a b, a ∈ auths Γ P G → b ∈ auths Γ P G → (R a b).Within V) {m : Mode} {a : Ref}
    (ha : a ∈ auths Γ P G) : (exercise Γ P G R m a).Within V := within_exer hR ha

theorem within_grounds {R : Ref → Ref → Query} (hR : ∀ a b, a ∈ auths Γ P G → b ∈ auths Γ P G → (R a b).Within V) {m : Mode} {a p : Ref}
    (ha : a ∈ auths Γ P G) (hp : p ∈ store Γ P) : (grounds Γ P G R m a p).Within V := by
  simp only [grounds, Query.within_and, Query.within_all]
  exact ⟨within_exercise hR ha, fun l hl => within_allows ha (store_leaf hp hl)⟩

theorem within_dies {sel : Ref → Bool} : ∀ {n i : Nat}, i ∈ unitSites P → (dies Γ P sel n i).Within V
  | 0, _, _ => trivial
  | n + 1, i, hi => by
    simp only [dies, Query.within_ex, Query.within_and, Query.within_fact]
    refine fun h hh => ⟨⟨hi, hh⟩, ?_⟩
    split
    · trivial
    · split
      · trivial
      · rename_i j e
        exact within_dies (shape_unit (i := j) (j := h.ix) (e ▸ (mem_store.1 hh).2.1))

theorem within_gone {sel : Ref → Bool} {h : Ref} (hh : h ∈ store Γ P) : (gone Γ P sel h).Within V := by
  unfold gone; split
  · trivial
  · split
    · trivial
    · rename_i j e
      exact within_dies (shape_unit (i := j) (j := h.ix) (e ▸ (mem_store.1 hh).2.1))

theorem within_home {p : Ref} (hp : p ∈ store Γ P) : (home Γ P G p).Within V := within_gone hp
theorem within_homeR {a : Ref} (ha : a ∈ auths Γ P G) : (homeR Γ P G a).Within V := by
  simp only [homeR, Query.within_or, Query.within_fact, Query.within_ex, Query.within_and]
  exact ⟨ha, fun h hh => ⟨⟨ha, hh⟩, within_home hh⟩⟩

theorem within_anchorOK {x q : Ref} (hx : x ∈ auths Γ P G) (hq : q ∈ store Γ P) : (anchorOK Γ P G x q).Within V := by
  simp only [anchorOK, Query.within_and, Query.within_fact, Query.within_all, Query.within_imp, Query.within_not]
  exact ⟨hx, fun r hr => ⟨⟨within_chain hx, within_derived hr, within_homeR hr⟩, within_home hq⟩⟩

theorem within_valids {l : Ref} (hl : l ∈ store Γ P) : (valids Γ P G l).Within V := by
  simp only [valids, Query.within_all, Query.within_imp, Query.within_fact]
  exact fun q hq x hx => ⟨⟨hx, store_above hl hq⟩, hx⟩

theorem within_lost {cover : Bool} {sel : Ref → Bool} {a : Ref} (ha : a ∈ auths Γ P G) : (lost Γ P cover sel a).Within V := by
  simp only [lost, Query.within_or, Query.within_ex, Query.within_and, Query.within_fact]
  refine ⟨fun h hh => ⟨⟨ha, hh⟩, within_gone hh⟩, ?_⟩
  split
  · simp only [Query.within_ex, Query.within_and, Query.within_fact]; exact fun h hh => ⟨⟨ha, hh⟩, within_gone hh⟩
  · trivial

theorem within_dead {cover : Bool} {sel : Ref → Bool} {q : Ref} (hq : q ∈ store Γ P) : (dead Γ P cover sel q).Within V := by
  unfold dead; split
  · trivial
  · exact within_gone hq

/-! ## The operands -/

theorem within_onRight {o : Opd} (ho : o.Known ks js) {a : Ref} (ha : a ∈ auths Γ P G) : (onRight o a).Within V := by
  unfold onRight
  cases h : compOf o with
  | none => trivial
  | some c => exact ⟨(ho c h).1, (ho c h).2, ha⟩

theorem within_onPlace {o : Opd} (ho : o.Known ks js) {p : Ref} (hp : p ∈ store Γ P) : (onPlace o p).Within V := by
  unfold onPlace
  cases h : compOf o with
  | none => trivial
  | some c => exact ⟨(ho c h).1, (ho c h).2, hp⟩

theorem within_onOblig {o : Opd} (ho : o.Known ks js) {i : Nat} (hi : i < P.size) : (onOblig o i).Within V := by
  unfold onOblig; split
  · exact ⟨(ho _ rfl).1, hi⟩
  · trivial

theorem within_fitsAt {o : Opd} (ho : o.Known ks js) {ts : List Nat} (ht : ts ∈ [] :: shapes Γ P G) : (fitsAt G o ts).Within V := by
  unfold fitsAt; split
  · exact Query.within_when
  · exact ⟨(ho _ rfl).1, ht⟩
  · trivial

theorem within_boundAt {o : Opd} (ho : o.Known ks js) : (boundAt Γ P G o).Within V := by
  unfold boundAt; split
  · trivial
  · exact (ho _ rfl).1
  · simp only [Query.within_ex, Query.within_fact]; exact fun a ha => ⟨(ho _ rfl).1, (ho _ rfl).2, ha⟩

theorem within_covers {o : Opd} (ho : o.Known ks js) {l : Ref} (hl : l ∈ store Γ P) : (covers Γ P o l).Within V := by
  simp only [covers, Query.within_ex]; exact fun p hp => within_onPlace ho (store_above hl hp)

theorem within_unsure {t : Nat} : (unsure G t).Within V := by unfold unsure; split <;> trivial

theorem within_owingAt {o : Opd} (ho : o.Known ks js) {t : Nat} (ht : t ∈ singles Γ P G) : (owingAt G o t).Within V := by
  unfold owingAt; split
  · exact Query.within_when
  · exact ⟨(ho _ rfl).1, ht⟩
  · trivial

theorem within_forRight {o : Opd} (ho : o.Known ks js) {φ : Ref → Query} (h : ∀ a ∈ auths Γ P G, (φ a).Within V) :
    (forRight Γ P G o φ).Within V := by
  simp only [forRight, Query.within_all, Query.within_imp]; exact fun a ha => ⟨within_onRight ho ha, h a ha⟩

theorem within_forPlace {o : Opd} (ho : o.Known ks js) {φ : Ref → Query} (h : ∀ p ∈ store Γ P, (φ p).Within V) :
    (forPlace Γ P o φ).Within V := by
  simp only [forPlace, Query.within_all, Query.within_imp]; exact fun a ha => ⟨within_onPlace ho ha, h a ha⟩

theorem within_leafAll {o : Opd} (ho : o.Known ks js) {φ : Ref → Query} (h : ∀ l ∈ store Γ P, (φ l).Within V) : (leafAll Γ P o φ).Within V :=
  within_forPlace ho fun p hp => by simp only [Query.within_all]; exact fun l hl => h l (store_leaf hp hl)

/-- The types of a leaf and of a place are in the vocabulary. -/
theorem mem_shapes {ts : List Nat} : ts ∈ shapes Γ P G ↔ ts ∈ (store Γ P).map (typesOf Γ P G) ∨ ts ∈ (store Γ P).map (fun l => [G.ty (kindOf Γ P l)]) ∨
    ∃ i < P.size, ts ∈ (match P.sub i with
      | some (.op _ _ _ _) => (if G.out i = [] then [] else [G.out i]) ++ (G.args i).map ([·])
      | some (.cond _ _) => [[G.truth i]]
      | _ => []) := by
  have key : ∀ (L l : List (List Nat)), ts ∈ L.foldl (fun l t => if t ∈ l then l else l ++ [t]) l ↔ ts ∈ l ∨ ts ∈ L := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro l
      simp only [List.foldl_cons, ih, List.mem_cons]
      split
      · rename_i h
        exact ⟨fun h' => h'.elim .inl (fun h' => .inr (.inr h')), fun h' => h'.elim .inl fun h' => h'.elim (fun e => .inl (e ▸ h)) .inr⟩
      · simp only [List.mem_append, List.mem_singleton, or_assoc]
  unfold shapes
  rw [key]
  simp only [List.not_mem_nil, false_or, List.mem_append, List.mem_flatMap, List.mem_range, or_assoc]
  exact Iff.rfl

theorem place_shape {p : Ref} (hp : p ∈ store Γ P) : typesOf Γ P G p ∈ shapes Γ P G := mem_shapes.2 (.inl (List.mem_map_of_mem hp))
theorem leaf_shape {l : Ref} (hl : l ∈ store Γ P) : [G.ty (kindOf Γ P l)] ∈ shapes Γ P G :=
  mem_shapes.2 (.inr (.inl (List.mem_map.2 ⟨l, hl, rfl⟩)))
theorem leaf_single {l : Ref} (hl : l ∈ store Γ P) : G.ty (kindOf Γ P l) ∈ singles Γ P G :=
  List.mem_filterMap.2 ⟨_, leaf_shape hl, rfl⟩
theorem arg_shape {i t : Nat} {h : SHead} {x : Option Nat} {a f : Skel} (hi : P.sub i = some (.op h x a f)) (hl : i < P.size) (ht : t ∈ G.args i) :
    [t] ∈ shapes Γ P G := mem_shapes.2 (.inr (.inr ⟨i, hl, by rw [hi]; exact List.mem_append_right _ (List.mem_map.2 ⟨t, ht, rfl⟩)⟩))
theorem out_shape {i : Nat} {h : SHead} {x : Option Nat} {a f : Skel} (hi : P.sub i = some (.op h x a f)) (hl : i < P.size) (hn : G.out i ≠ []) :
    G.out i ∈ shapes Γ P G := mem_shapes.2 (.inr (.inr ⟨i, hl, by rw [hi]; simp only [hn, ite_false]; exact List.mem_append_left _ (List.mem_singleton_self _)⟩))

/-! ## The obligations -/

/-- The obligations read atoms of the vocabulary only. -/
def Inside (W : Atom → Prop) (l : List Obl) : Prop := ∀ c ∈ l, c.2.Within W

theorem Inside.append {W : Atom → Prop} {l l' : List Obl} (h : Inside W l) (h' : Inside W l') : Inside W (l ++ l') :=
  fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)
theorem Inside.cons {W : Atom → Prop} {c : Obl} {l : List Obl} (h : c.2.Within W) (h' : Inside W l) : Inside W (c :: l) :=
  fun c' hc => (List.mem_cons.1 hc).elim (fun e => e ▸ h) (h' c')
theorem Inside.nil {W : Atom → Prop} : Inside W [] := fun _ h => by cases h

section
variable {R : Ref → Ref → Query} (hR : ∀ a b, a ∈ auths Γ P G → b ∈ auths Γ P G → (R a b).Within (Vocab Γ P G ks js))

theorem reads_resolved {o : Opd} (ho : o.Known ks js) : Inside V (resolved Γ P G o) :=
  .cons (by simp only [Query.within_ex]; exact fun a ha => within_onRight ho ha) <|
    .cons (by simp only [Query.within_ex]; exact fun a ha => within_onPlace ho ha) .nil

theorem within_live {o : Opd} (ho : o.Known ks js) : (forPlace Γ P o fun p => .fact (.live p)).Within V := within_forPlace ho fun _ hp => hp

include hR in
theorem reads_reaching {o : Opd} (ho : o.Known ks js) : Inside V (reaching Γ P G R o) :=
  .append (reads_resolved ho) <| .cons (within_live ho) <|
    .cons (within_forRight ho fun _ ha => within_exercise hR ha) <|
    .cons (within_forRight ho fun _ ha => within_leafAll ho fun _ hl => within_allows ha hl) <|
    .cons (within_leafAll ho fun _ hl => within_valids hl) .nil

include hR in
theorem reads_modifying {o : Opd} (ho : o.Known ks js) : Inside V (modifying Γ P G R o) :=
  .append (reads_resolved ho) <| .cons (within_live ho) <|
    .cons (within_forRight ho fun _ ha => within_exercise hR ha) <|
    .cons (within_forRight ho fun _ ha => within_leafAll ho fun _ hl => within_allows ha hl) .nil

theorem within_filled {o : Opd} (ho : o.Known ks js) : (filled Γ P o).2.Within V := within_leafAll ho fun _ hl => hl

include hR in
theorem within_ordinary {o : Opd} (ho : o.Known ks js) : (ordinary Γ P G R o).2.Within V :=
  within_forPlace ho fun _ _ => Query.within_imp.2 ⟨Query.within_when, within_forRight ho fun _ ha =>
    Query.within_and.2 ⟨within_exercise hR ha, within_leafAll ho fun _ hl => within_allows ha hl⟩⟩

theorem within_atomicLeaf {o : Opd} (ho : o.Known ks js) : (atomicLeaf Γ P G o).2.Within V :=
  within_forPlace ho fun _ _ => by split <;> first | exact Query.within_when | trivial

theorem within_overwriting {i : Nat} {o : Opd} (ho : o.Known ks js) : (overwriting Γ P G i o).2.Within V := by
  unfold overwriting; split
  · exact within_leafAll ho fun _ hl => hl
  · trivial

theorem within_unheld {o : Opd} (ho : o.Known ks js) : (unheld Γ P G o).2.Within V :=
  within_leafAll ho fun l hl => by
    simp only [Query.within_all, Query.within_not, Query.within_and, Query.within_fact]; exact fun a ha => ⟨⟨ha, hl⟩, within_derived ha⟩

theorem within_typed {o e : Opd} (ho : o.Known ks js) (he : e.Known ks js) : (typed Γ P G o e).2.Within V :=
  within_forPlace ho fun _ hp => within_fitsAt he (.tail _ (place_shape hp))

theorem within_alone {o : Opd} (ho : o.Known ks js) : (alone Γ P G o).2.Within V :=
  within_forRight ho fun a _ => within_leafAll ho fun l hl => by
    simp only [Query.within_all, Query.within_not]; exact fun b hb => within_allows (List.mem_filter.1 hb).1 hl

theorem within_scalars {i : Nat} {h : SHead} {x : Option Nat} {a f : Skel} (hi : P.sub i = some (.op h x a f)) (hl : i < P.size) {os : List Opd}
    (ho : ∀ o ∈ os, o.Known ks js) : (scalars G os (G.args i)).2.Within V := by
  simp only [scalars, Query.within_and, Query.within_all]
  exact ⟨Query.within_when, fun t ht => within_fitsAt (ho _ (List.of_mem_zip ht).1) (.tail _ (arg_shape hi hl (List.of_mem_zip ht).2))⟩

theorem pinner_lt {i : Nat} (h : i ∈ pinners P) : i < P.size := List.mem_range.1 (List.mem_filter.1 h).1

theorem mem_leafs {l : Ref} (h : l ∈ (store Γ P).filter fun l => (Γ.kids P l).isEmpty) : l ∈ store Γ P := (List.mem_filter.1 h).1

theorem reads_endable {cover : Bool} {sel : Ref → Bool} {g : Ref} :
    ∀ c ∈ endable Γ P G cover sel g, c.1 ≠ .descendant ∨ g ∈ auths Γ P G → c.2.Within V := by
  intro c hc hg'
  simp only [endable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · have hg' : g ∈ auths Γ P G := hg'.resolve_left (by simp)
    simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_or, Query.within_fact, Query.within_ex]
    exact fun j hj => ⟨⟨hj, within_derived hj, fun l hl => ⟨⟨hj, mem_leafs hl⟩, within_gone (mem_leafs hl)⟩⟩, within_chain hg', within_lost hj⟩
  · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_not, Query.within_fact]
    exact fun j hj => ⟨⟨hj, within_lost hj⟩, fun a ha => ⟨within_lost ha, within_desc hj⟩⟩
  · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_or, Query.within_not, Query.within_fact]
    refine fun q hq => ⟨⟨hq, ?_⟩, fun x hx => ⟨⟨⟨hx, hq⟩, ?_⟩, within_lost hx, ?_⟩⟩
    · split
      · exact within_gone hq
      · exact within_dead hq
    · split
      · trivial
      · exact within_gone hq
    · split
      · trivial
      · simp only [Query.within_and, Query.within_not, Query.within_ex, Query.within_fact]
        exact ⟨within_derived hx, fun l hl => ⟨hx, (List.mem_filter.1 hl).1⟩⟩
  · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_not, Query.within_fact]
    exact fun l hl => ⟨within_gone (mem_leafs hl), Query.within_when, fun i hi p hp => ⟨pinner_lt hi, store_above (mem_leafs hl) hp⟩⟩

theorem within_discharged {sel : Ref → Bool} : (discharged Γ P sel).2.Within V := by
  simp only [discharged, Query.within_all, Query.within_not, Query.within_and, Query.within_fact]
  exact fun l hl => ⟨hl, within_gone hl⟩

include hR in
theorem reads_endObls {own : Bool} {e : EndOp} (he : ∀ o, e = .release o ∨ e = .endV o → o.Known ks js) : Inside V (endObls Γ P G R own e) := by
  cases e with
  | endV o =>
    have ho := he o (.inr rfl)
    simp only [endObls]
    refine .append (.append (.append (.append (reads_modifying hR ho) fun c hc => ?_) fun c hc => ?_) ?_) ?_
    · obtain ⟨hc, hn⟩ := List.mem_filter.1 hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact Query.within_imp.2 ⟨within_onPlace ho hp, reads_endable c' hc' (.inl (of_decide_eq_true hn))⟩
    · obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨g, hg, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact Query.within_imp.2 ⟨Query.within_and.2 ⟨within_onPlace ho hp, within_onRight ho hg⟩,
        reads_endable c' (List.mem_filter.1 hc').1 (.inr hg)⟩
    · exact .cons (within_forPlace ho fun _ _ => within_discharged) .nil
    · split
      · refine .cons (within_forPlace ho fun p _ => ?_) .nil
        simp only [Query.within_all, Query.within_not, Query.within_and, Query.within_fact]
        exact fun i hi h hh => ⟨⟨hi, hh⟩, Query.within_when⟩
      · exact .nil
  | release o =>
    have ho := he o (.inl rfl)
    refine .cons (by simp only [Query.within_ex]; exact fun a ha => within_onRight ho ha) <|
      .cons (within_forRight ho fun a ha => ⟨ha, within_derived ha⟩) <|
      .cons (within_forRight ho fun a ha => ?_) <| .cons (within_forRight ho fun a ha => ?_) <|
      .cons (within_forRight ho fun a ha => ?_) <| .cons (within_forRight ho fun a ha => ?_) .nil
    · simp only [Query.within_or, Query.within_fact, Query.within_ex, Query.within_and]
      exact ⟨ha, fun h hh => ⟨⟨ha, hh⟩, fun b hb => ⟨hR a b ha hb, within_grounds hR hb hh⟩⟩⟩
    · simp only [Query.within_all, Query.within_not, Query.within_and, Query.within_fact]; exact fun j hj => ⟨hj, within_desc hj⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_fact]; exact fun q hq => ⟨⟨ha, hq⟩, ha, hq⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_fact, Query.within_not]; exact fun h hh => ⟨⟨ha, hh⟩, fun l hl => store_leaf hh hl⟩

end

theorem within_recorded {a b : Ref} (ha : a ∈ auths Γ P G) (hb : b ∈ auths Γ P G) : (recorded a b).Within V := ⟨ha, hb⟩

theorem within_routed {i : Nat} (hr : ∀ o ∈ G.route i, o.Known ks js) {a b : Ref} (hb : b ∈ auths Γ P G) : (routed G i a b).Within V := by
  simp only [routed, Query.within_ex]; exact fun o ho => within_onRight (hr o ho) hb

/-- Each place of a unit is one of the plan; its site is that of the opening. -/
theorem rightsOf_auths {s : Nat} {c : Ref} (hs : s ≤ P.size) (h : c ∈ rightsOf Γ P G s) : c ∈ auths Γ P G := List.mem_flatMap.2 ⟨s, mem_sites.2 hs, h⟩
theorem spotsOf_store {s : Nat} {c : Ref} (hs : s ≤ P.size) (h : c ∈ spotsOf Γ P s) : c ∈ store Γ P := List.mem_flatMap.2 ⟨s, mem_sites.2 hs, h⟩

theorem within_vacant {i : Nat} (hi : i < P.size) : (vacant Γ P G (i + 1)).2.Within V := by
  simp only [vacant, Query.within_and, Query.within_all, Query.within_not, Query.within_fact]
  exact ⟨fun a ha => rightsOf_auths hi ha, fun p hp => spotsOf_store hi hp, fun p hp => ⟨hi, hp⟩⟩

/-! ## The effects -/

/-- The facts that a list of conditions establishes are in the vocabulary, with their conditions. -/
def Lists (W : Atom → Prop) (l : List (Atom × Query)) : Prop := ∀ g ∈ l, W g.1 ∧ g.2.Within W

theorem zero_comp (hj : List.range (width Γ P + 1) ⊆ js) : 0 ∈ js := hj (List.mem_range.2 (Nat.succ_pos _))

theorem gives_fromOpd (hj : List.range (width Γ P + 1) ⊆ js) {k : NKey} (hk : k ∈ ks) {o : Opd} (ho : o.Known ks js) : Lists V (fromOpd Γ P G k o) := by
  intro g hg
  simp only [fromOpd, List.mem_append, List.mem_cons, List.mem_map] at hg
  rcases hg with ((((((rfl | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) | hg) | ⟨ts, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hg)
  · exact ⟨hk, within_boundAt ho⟩
  · exact ⟨⟨hk, zero_comp hj, ha⟩, within_onRight ho ha⟩
  · exact ⟨⟨hk, zero_comp hj, hp⟩, within_onPlace ho hp⟩
  · split at hg
    · obtain ⟨j, hj', hg⟩ := List.mem_flatMap.1 hg
      have hj' : j + 1 ∈ js := hj (List.mem_range.2 (Nat.succ_lt_succ (List.mem_range.1 hj')))
      rcases List.mem_append.1 hg with hg | hg <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
      · exact ⟨⟨hk, hj', ha⟩, (ho _ rfl).1, hj', ha⟩
      · exact ⟨⟨hk, hj', ha⟩, (ho _ rfl).1, hj', ha⟩
    · cases hg
  · exact ⟨⟨hk, .tail _ ht⟩, within_fitsAt ho (.tail _ ht)⟩
  · exact ⟨⟨hk, ht⟩, within_owingAt ho ht⟩
  · split at hg
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg; exact ⟨⟨hk, pinner_lt hi⟩, (ho _ rfl).1, pinner_lt hi⟩
    · cases hg

theorem gives_fromKey (hj : List.range (width Γ P + 1) ⊆ js) {k k' : NKey} (hk : k ∈ ks) (hk' : k' ∈ ks) : Lists V (fromKey Γ P G k k') := by
  intro g hg
  simp only [fromKey, List.mem_append, List.mem_cons, List.mem_map] at hg
  rcases hg with (((rfl | hg) | ⟨ts, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨i, hi, rfl⟩
  · exact ⟨hk, hk'⟩
  · obtain ⟨j, hj', hg⟩ := List.mem_flatMap.1 hg
    rcases List.mem_append.1 hg with hg | hg <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg <;> exact ⟨⟨hk, hj hj', ha⟩, hk', hj hj', ha⟩
  · exact ⟨⟨hk, .tail _ ht⟩, hk', .tail _ ht⟩
  · exact ⟨⟨hk, ht⟩, hk', ht⟩
  · exact ⟨⟨hk, pinner_lt hi⟩, hk', pinner_lt hi⟩

/-- The value given to a name is that of an operand or of a name of the vocabulary. -/
def Origin.Known (ks : List NKey) (js : List Nat) : Origin → Prop
  | .none => True
  | .opd o => o.Known ks js
  | .key k => k ∈ ks

theorem within_rebinds (hj : List.range (width Γ P + 1) ⊆ js) {l : List (NKey × Origin)} (hl : ∀ p ∈ l, p.1 ∈ ks ∧ p.2.Known ks js) :
    (rebinds Γ P G l).Within V := by
  refine ⟨fun _ _ => Query.within_when, fun g hg => ?_⟩
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨h₁, h₂⟩ := hl p (lasts_sub hp)
  split at hg
  · cases hg
  · rename_i o e; rw [e] at h₂; exact gives_fromOpd hj h₁ h₂ g hg
  · rename_i k e; rw [e] at h₂; exact gives_fromKey hj h₁ h₂ g hg

theorem within_giving {x : Option Nat} {g : NKey → List (Atom × Query)} {E : Eff} (hx : ∀ n, x = some n → nVar n ∈ ks)
    (hg : ∀ k ∈ ks, Lists V (g k)) (hE : E.Within V) : (giving x g E).Within V := by
  cases x with
  | none => exact hE
  | some n =>
    refine .also ⟨fun _ _ => Query.within_when, fun _ h => by cases h⟩ ⟨hE.1, fun g' h => ?_⟩
    exact (List.mem_append.1 h).elim (hg _ (hx n rfl) g') (hE.2 g')

theorem gives_ofTypes {ts : List Nat} (ht : ts ∈ [] :: shapes Γ P G) {k : NKey} (hk : k ∈ ks) : Lists V (ofTypes Γ P G ts k) := by
  intro g hg
  simp only [ofTypes, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | rfl | ⟨t, ht', rfl⟩
  · exact ⟨hk, trivial⟩
  · exact ⟨⟨hk, ht⟩, trivial⟩
  · exact ⟨⟨hk, ht'⟩, within_unsure⟩

theorem gives_ofLit {v : LVal} {k : NKey} (hk : k ∈ ks) : Lists V (ofLit Γ P G v k) := by
  intro g hg
  simp only [ofLit, List.mem_append, List.mem_cons, List.mem_map] at hg
  rcases hg with (rfl | ⟨ts, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · exact ⟨hk, trivial⟩
  · exact ⟨⟨hk, .tail _ ht⟩, by unfold fitsAt; split <;> first | exact Query.within_when | trivial | (rename_i e; cases e)⟩
  · exact ⟨⟨hk, ht⟩, by unfold owingAt; split <;> first | exact Query.within_when | trivial | (rename_i e; cases e)⟩

theorem gives_ofPlace {d : Opd} (hd : d.Known ks js) {k : NKey} (hk : k ∈ ks) : Lists V (ofPlace Γ P G d k) := by
  intro g hg
  simp only [ofPlace, List.mem_append, List.mem_cons, List.mem_map] at hg
  rcases hg with (rfl | ⟨ts, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · exact ⟨hk, trivial⟩
  · refine ⟨⟨hk, .tail _ ht⟩, ?_⟩
    simp only [Query.within_ex, Query.within_and]; exact fun p hp => ⟨within_onPlace hd hp, Query.within_when⟩
  · refine ⟨⟨hk, ht⟩, ?_⟩
    simp only [Query.within_ex, Query.within_and]
    refine fun p hp => ⟨within_onPlace hd hp, ?_⟩
    split
    · rename_i l e
      split
      · exact store_leaf hp (e ▸ List.mem_singleton_self _)
      · exact within_unsure
    · trivial

theorem within_dueOf {e : Option Opd} (he : ∀ o, e = some o → o.Known ks js) {l : Ref} (hl : l ∈ store Γ P) : (dueOf Γ P G e l).Within V := by
  unfold dueOf; split
  · exact Query.within_when
  · rename_i x
    exact ⟨⟨(he _ rfl _ rfl).1, leaf_single hl⟩, ⟨(he _ rfl _ rfl).1, .tail _ (leaf_shape hl)⟩, within_unsure⟩
  · exact within_unsure

theorem within_written {o : Opd} (ho : o.Known ks js) {e : Option Opd} (he : ∀ o, e = some o → o.Known ks js) {m : Option Bool} :
    (written Γ P G o e m).Within V := by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · simp only [written]; split
    · split
      · trivial
      · exact within_covers ho hf
    · split
      · trivial
      · exact within_covers ho hf
    · trivial
  · obtain ⟨l, hl, hg⟩ := List.mem_flatMap.1 hg
    have hl := mem_leafs hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨hl, hl, within_covers ho hl⟩
    · exact ⟨hl, within_covers ho hl, within_dueOf he hl⟩

theorem within_hit {cover : Bool} {sel : Ref → Bool} {f : Atom} (hf : V f) (hu : ∀ i ∈ unitSites P, (⟨i + 1, 0, false⟩ : Ref) ∈ store Γ P) :
    (hit Γ P cover sel f).Within V := by
  cases f with
  | act a | excl a | framed a => exact within_lost hf
  | held a _ | foot a _ | via a _ | org a _ => exact within_lost hf.1
  | live q => exact within_dead hf
  | ini l s =>
    show (if s = .uninit then dead Γ P cover sel l else gone Γ P sel l).Within V
    split
    · exact within_dead hf
    · exact within_gone hf
  | own i h => exact within_dead (hu i hf.1)
  | dep q a => exact within_gone hf.2
  | due q => exact within_gone hf
  | _ => trivial

theorem within_ending {α : Type} {l : List α} {c : α → Query} {cover : Bool} {sel : α → Ref → Bool} (hc : ∀ a ∈ l, (c a).Within V)
    (hu : ∀ i ∈ unitSites P, (⟨i + 1, 0, false⟩ : Ref) ∈ store Γ P) : (ending Γ P l c cover sel).Within V := by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · simp only [ending, Query.within_not, Query.within_ex, Query.within_and]; exact fun a ha => ⟨hc a ha, within_hit hf hu⟩
  · simp only [ending] at hg
    split at hg
    · cases hg
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
      have hq := mem_leafs hq
      refine ⟨hq, hq, ?_⟩
      simp only [Query.within_ex, Query.within_and]; exact fun a ha => ⟨hc a ha, Query.within_when⟩

theorem gives_newRight {n : Ref} (hn : n ∈ auths Γ P G) {m : Mode} {org foot : Ref → Query} (ho : ∀ a ∈ auths Γ P G, (org a).Within V)
    (hf : ∀ l ∈ store Γ P, (foot l).Within V) : Lists V (newRight Γ P G n m org foot) := by
  intro g hg
  simp only [newRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with (((rfl | rfl) | hg) | ⟨a, ha, rfl⟩) | ⟨l, hl, rfl⟩
  · exact ⟨hn, trivial⟩
  · exact ⟨hn, trivial⟩
  · split at hg
    · cases List.mem_singleton.1 hg; exact ⟨hn, trivial⟩
    · cases hg
  · exact ⟨⟨hn, ha⟩, ho a ha⟩
  · exact ⟨⟨hn, mem_leafs hl⟩, hf l (mem_leafs hl)⟩

theorem within_transferring {o d : Opd} (ho : o.Known ks js) (hd : d.Known ks js) : (transferring Γ P G o d).Within V := by
  have hon : ∀ {p q}, p ∈ store Γ P → q ∈ store Γ P → (Query.and (onPlace o p) (onPlace d q)).Within V := fun hp hq =>
    ⟨within_onPlace ho hp, within_onPlace hd hq⟩
  have hout : ∀ {h : Ref}, h ∈ store Γ P → (Query.ex (Γ.above P h) fun p => onPlace o p).Within V := fun hh => by
    simp only [Query.within_ex]; exact fun p hp => within_onPlace ho (store_above hh hp)
  have hto : ∀ {h h' : Ref}, (Query.ex (pairs Γ P) fun t => if goes Γ P t.1 t.2 h h' then Query.and (onPlace o t.1) (onPlace d t.2) else .ff).Within V :=
    fun {h h'} => by
      simp only [Query.within_ex]
      intro t ht
      obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      split
      · exact hon hp hq
      · trivial
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · cases f with
    | held a h => exact hout hf.2
    | own i h => exact hout hf.2
    | dep h a => exact hout hf.2
    | due h => exact hout hf
    | via a b =>
      simp only [transferring, Query.within_not, Query.within_ex, Query.within_and, Query.within_fact]
      exact fun h hh => ⟨⟨hf.1, hh⟩, fun p hp => within_onPlace ho (store_above hh hp)⟩
    | ini l s =>
      simp only [transferring]
      split
      · exact hout hf
      · exact ⟨hout hf, within_covers hd hf⟩
    | _ => trivial
  · simp only [transferring, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (⟨a, ha, (⟨h', hh', rfl⟩ | ⟨b, hb, rfl⟩) | ⟨q', hq', rfl⟩⟩ | ⟨i, hi, h', hh', rfl⟩) | ⟨l', hl', rfl | rfl | rfl⟩
    · refine ⟨⟨ha, hh'⟩, ?_⟩
      rw [Query.within_ex]; exact fun h hh => ⟨⟨ha, hh⟩, hto⟩
    · refine ⟨⟨ha, hb⟩, within_onRight hd hb, ?_⟩
      rw [Query.within_ex]; exact fun h hh => ⟨⟨ha, hh⟩, hout hh⟩
    · refine ⟨⟨ha, hq'⟩, ?_⟩
      rw [Query.within_ex]; exact fun h hh => ⟨⟨ha, hh⟩, hto⟩
    · refine ⟨⟨hi, hh'⟩, ?_⟩
      rw [Query.within_ex]; exact fun h hh => ⟨⟨hi, hh⟩, hto⟩
    · have := mem_leafs hl'; exact ⟨this, this, within_covers hd this⟩
    · have := mem_leafs hl'; exact ⟨this, this, hout this⟩
    · refine ⟨mem_leafs hl', ?_⟩
      rw [Query.within_ex]; exact fun h hh => ⟨mem_leafs hh, hto⟩

end

/-! ## The operations and the edges of a plan -/

section
variable {Θ : Contracts} {X : Type} {Γ : Decls} {G : Rules} {D : Plan Θ X}

local notation "V" => Plan.Atoms Γ G D

theorem range_comps : List.range (width Γ D.skel + 1) ⊆ Plan.comps Γ G D := fun _ h => List.mem_append_left _ h

theorem known_operand {o : Opd} (ho : o ∈ Plan.operands Γ G D) : o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun c hc =>
  ⟨.tail _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨o, ho, by rw [hc]; rfl⟩)),
    List.mem_append_right _ (List.mem_filterMap.2 ⟨o, ho, by rw [hc]; rfl⟩)⟩

theorem known_read {i : Nat} (hi : i < D.skel.size) {o : Opd} (ho : o ∈ D.readsAt i) : o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) :=
  known_operand (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ (List.mem_append_left _ ho)⟩)
theorem known_route {i : Nat} (hi : i < D.skel.size) {o : Opd} (ho : o ∈ G.route i) : o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) :=
  known_operand (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ (List.mem_append_right _ ho)⟩)
theorem known_common {i x : Nat} (hi : i < D.skel.size) (hx : x ∈ Γ.common i) : (Opd.var x).Known (Plan.keys Γ G D) (Plan.comps Γ G D) :=
  known_operand (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ (List.mem_map_of_mem hx)⟩)

theorem pay_key : nPay ∈ Plan.keys Γ G D := .head _
theorem bind_key {k : NKey} (h : k ∈ bindable D.skel G) : k ∈ Plan.keys Γ G D := .tail _ (List.mem_append_left _ (List.mem_append_left _ h))
theorem site_key {i : Nat} (hi : i < D.skel.size) {k : NKey} (h : k ∈ nKept i :: match D.skel.sub i with
    | some (.op _ (some x) _ _) | some (.block _ (some x) _) | some (.intro x _) => [nVar x]
    | some (.register a _) => a.prep.flatMap fun p => [nVar p.1, nCap i p.1]
    | some (.scope d _) => d.unit.elim [] fun u => u.parts.map (nVar ·.1)
    | _ => []) : k ∈ Plan.keys Γ G D :=
  bind_key (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, h⟩))

theorem sub_lt {i : Nat} {p : Skel} (h : D.skel.sub i = some p) : i < D.skel.size := by
  have := Skel.sub_le h; have := p.size_pos; omega

theorem out_key {i : Nat} {h : SHead} {x : Nat} {a f : Skel} (hi : D.skel.sub i = some (.op h (some x) a f)) : nVar x ∈ Plan.keys Γ G D :=
  site_key (sub_lt hi) (by rw [hi]; exact .tail _ (List.mem_singleton_self _))

/-- The places and the root of each automatic unit are named: its shape has a root (B2.1.4). -/
def Rooted (Γ : Decls) (P : Skel) : Prop := ∀ i ∈ unitSites P, Decls.rootsOf (Γ.shape P (i + 1)) ≠ []

theorem rooted_sites {P : Skel} (h : Rooted Γ P) {i : Nat} (hi : i ∈ unitSites P) : (⟨i + 1, 0, false⟩ : Ref) ∈ store Γ P ∧
    (⟨i + 1, 0, false⟩ : Ref) ∈ auths Γ P G ∧ (⟨i + 1, (Decls.rootsOf (Γ.shape P (i + 1))).headD 0, false⟩ : Ref) ∈ store Γ P := by
  obtain ⟨d, u, hd, hu⟩ := mem_unitSites.1 hi
  obtain ⟨h₁, h₂, h₃, -⟩ := unit_site (Γ := Γ) (K := P) (n := i) (u := u) (by rw [hd]; exact hu)
  have hr := h i hi
  cases e : Decls.rootsOf (Γ.shape P (i + 1)) with
  | nil => exact absurd e hr
  | cons r l =>
    have hm : r ∈ Decls.rootsOf (Γ.shape P (i + 1)) := e ▸ .head _
    have hlt := List.mem_range.1 (List.mem_filter.1 hm).1
    refine ⟨mem_store.2 ⟨h₁, by simp only; omega, rfl⟩, mem_auths.2 ⟨List.mem_map.2 ⟨0, List.mem_range.2 ?_, rfl⟩, h₁⟩, mem_store.2 ⟨h₁, hlt, rfl⟩⟩
    rw [h₃, ← h₂, e]; exact Nat.succ_pos _

theorem out_forms {i : Nat} {h : SHead} {x : Option Nat} {a f : Skel} (hi : D.skel.sub i = some (.op h x a f)) :
    G.out i ∈ [] :: shapes Γ D.skel G := by
  by_cases h : G.out i = []
  · rw [h]; exact .head _
  · exact .tail _ (out_shape hi (sub_lt hi) h)

theorem made_width {P : Skel} {i : Nat} (hi : i < P.size) : madeAt Γ P i < width Γ P := by
  have key : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl (fun n i => max n (madeAt Γ P i)) n ∧
      ∀ i ∈ l, madeAt Γ P i ≤ l.foldl (fun n i => max n (madeAt Γ P i)) n := by
    intro l
    induction l with
    | nil => exact fun n => ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro n
      obtain ⟨h₁, h₂⟩ := ih (max n (madeAt Γ P a))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h₁, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · exact Nat.le_trans (Nat.le_max_right _ _) h₁
      · exact h₂ i hi
  exact Nat.lt_succ_of_le ((key _ 0).2 i (List.mem_range.2 hi))

/-- The effect of an end of rights, individual or not. -/
theorem within_end {i : Nat} {e : EndOp} (he : ∀ o, e = .release o ∨ e = .endV o → o.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) (hu : Rooted Γ D.skel) :
    (headEff (Θ := Θ) (X := X) Γ D.skel G i (.fin e) none).Within V := by
  cases e with
  | endV d => exact within_ending (fun p hp => within_onPlace (he d (.inr rfl)) hp) fun i hi => (rooted_sites (G := G) hu hi).1
  | release d =>
    have hd := he d (.inl rfl)
    refine ⟨fun f hf => ?_, fun _ h => by cases h⟩
    cases f with
    | act a | excl a | framed a => exact within_onRight hd hf
    | held a _ | via a _ | org a _ | foot a _ => exact within_onRight hd hf.1
    | dep q a => exact ⟨within_onRight hd hf.1, hf⟩
    | _ => trivial

/-- The effect of an O8. -/
theorem within_install {i : Nat} {y d : Opd} {x : Option Nat} (hy : y.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) (hd : d.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) :
    (headEff (Θ := Θ) (X := X) Γ D.skel G i (.install y d) x).Within V := by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · cases f with
    | framed a => exact within_onRight hy hf
    | held a _ | via a _ => exact within_onRight hy hf.1
    | ini l s =>
      simp only [headEff]; split
      · trivial
      · exact within_onPlace hd hf
    | due l =>
      simp only [headEff]; split
      · trivial
      · exact within_onPlace hd hf
    | _ => trivial
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨a, ha, hg⟩ := List.mem_flatMap.1 hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact ⟨⟨ha, hp⟩, within_onRight hy ha, within_onPlace hd hp⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg; exact ⟨⟨ha, hb⟩, within_onRight hy ha, within_onRight hd hb⟩
    · obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨hp, hp, within_onPlace hd hp⟩
      · refine ⟨hp, ?_⟩
        split
        · trivial
        · exact ⟨within_onPlace hd hp, within_dueOf (fun _ e => by cases e) hp⟩

/-- The effect of an operation of the plan. -/
theorem within_headEff {i : Nat} {h : Head Θ X} {x : Option Nat} {a f : Plan Θ X} (hi : D.sub i = some (.op h x a f)) (hu : Rooted Γ D.skel) :
    (headEff Γ D.skel G i h x).Within V := by
  have hs : D.skel.sub i = some (.op h.skel x a.skel f.skel) := by rw [D.sub_skel, hi]; rfl
  have hl := sub_lt hs
  have hx : ∀ n, x = some n → nVar n ∈ Plan.keys Γ G D := fun n e => out_key (e ▸ hs)
  have ho : ∀ o ∈ h.reads, o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun o ho => known_read hl (by simp only [Plan.readsAt, hi]; exact ho)
  have he : Eff.Within V {} := Eff.within_empty
  have hnew : ∀ j < madeAt Γ D.skel i, (⟨i + 1, j, false⟩ : Ref) ∈ auths Γ D.skel G := fun j hj =>
    mem_auths.2 ⟨List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, hl⟩
  have old : ∀ f, V f → (Query.when (renewed (i + 1) f = false)).Within V := fun _ _ => Query.within_when
  have hj0 : 0 ∈ Plan.comps Γ G D := zero_comp range_comps
  have rel : ∀ d, d ∈ h.reads → (headEff (Θ := Θ) (X := X) Γ D.skel G i (.fin (.release d)) none).Within V := fun d hd =>
    within_end (fun o e => by rcases e with e | e <;> cases e; exact ho d hd) hu
  have fin : ∀ d, d ∈ h.reads → (headEff (Θ := Θ) (X := X) Γ D.skel G i (.fin (.endV d)) none).Within V := fun d hd =>
    within_end (fun o e => by rcases e with e | e <;> cases e; exact ho d hd) hu
  cases h with
  | value τ v => exact within_giving hx (fun k hk => gives_ofLit hk) he
  | pure g args => exact within_giving hx (fun k hk => gives_ofTypes (out_forms hs) hk) he
  | readV d => exact within_giving hx (fun k hk => gives_ofPlace (ho d (by simp [Head.reads])) hk) he
  | observe d o => exact within_giving hx (fun k hk => gives_ofPlace (ho d (by simp [Head.reads])) hk) he
  | write d e => exact within_written (ho d (by simp [Head.reads])) fun o e' => by cases e'; exact ho _ (by simp [Head.reads])
  | store d o' e => exact within_written (ho d (by simp [Head.reads])) fun o e' => by cases e'; exact ho _ (by simp [Head.reads])
  | rmw d o' g args => exact within_giving hx (fun k hk => gives_ofTypes (out_forms hs) hk) (within_written (ho d (by simp [Head.reads])) fun _ e => by cases e)
  | cas d s g c e n =>
    exact within_giving hx (fun k hk => gives_ofPlace (ho d (by simp [Head.reads])) hk)
      (within_written (ho d (by simp [Head.reads])) fun o e' => by cases e'; exact ho _ (by simp [Head.reads]))
  | endV d => exact fin d (by simp [Head.reads])
  | release d => exact rel d (by simp [Head.reads])
  | fin e =>
    cases e with
    | endV d => exact fin d (by simp [Head.reads])
    | release d => exact rel d (by simp [Head.reads])
  | derive d m =>
    have hd := ho d (by simp [Head.reads])
    have hn := hnew 0 (by unfold madeAt; rw [hs]; exact Nat.succ_pos _)
    refine .also ⟨old, fun _ h => by cases h⟩ (within_giving hx (fun k hk g hg => ?_) ⟨fun _ _ => trivial, gives_newRight hn
      (fun a ha => within_onRight hd ha) fun l hl => within_covers hd hl⟩)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with (rfl | rfl) | ⟨p, hp, rfl⟩
    · exact ⟨hk, trivial⟩
    · exact ⟨⟨hk, hj0, hn⟩, trivial⟩
    · exact ⟨⟨hk, hj0, hp⟩, within_onPlace hd hp⟩
  | split d rs =>
    have hd := ho d (by simp [Head.reads])
    have hrs : ∀ {r : List Opd × Nat}, r ∈ rs.zipIdx → r.2 < rs.length ∧ ∀ o ∈ r.1, o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun {r} hr =>
      have h₁ := List.mk_mem_zipIdx_iff_getElem?.1 (show (r.1, r.2) ∈ rs.zipIdx from hr)
      ⟨lt_of_getElem? h₁, fun o hm => ho o (.tail _ (List.mem_flatten.2 ⟨r.1, List.mem_of_getElem? h₁, hm⟩))⟩
    have hmk : madeAt Γ D.skel i = rs.length := by unfold madeAt; rw [hs]; rfl
    have hn : ∀ {r : List Opd × Nat}, r ∈ rs.zipIdx → (⟨i + 1, r.2, false⟩ : Ref) ∈ auths Γ D.skel G := fun hr => hnew _ (hmk ▸ (hrs hr).1)
    have hjs : ∀ {r : List Opd × Nat}, r ∈ rs.zipIdx → r.2 + 1 ∈ Plan.comps Γ G D := fun hr =>
      range_comps (List.mem_range.2 (by have := made_width (Γ := Γ) hl; have := (hrs hr).1; omega))
    refine .also ⟨old, fun _ h => by cases h⟩ (within_giving hx (fun k hk g hg => ?_) ⟨fun _ _ => trivial, fun g hg => ?_⟩)
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨hk, trivial⟩
      · obtain ⟨r, hr, hg⟩ := List.mem_flatMap.1 hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨⟨hk, hjs hr, hn hr⟩, trivial⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
          refine ⟨⟨hk, hjs hr, hp⟩, ?_⟩
          split
          · rename_i o e; exact within_onPlace ((hrs hr).2 o (e ▸ List.mem_singleton_self _)) hp
          · exact within_onPlace hd hp
    · obtain ⟨r, hr, hg⟩ := List.mem_flatMap.1 hg
      refine gives_newRight (hn hr) (fun a ha => within_onRight hd ha) (fun l hl => ?_) g hg
      simp only [Query.within_ex]; exact fun o hm => within_covers ((hrs hr).2 o hm) hl
  | transfer o d => exact within_transferring (ho o (by simp [Head.reads])) (ho d (by simp [Head.reads]))
  | depend d y =>
    refine ⟨fun _ _ => trivial, fun g hg => ?_⟩
    obtain ⟨q, hq, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    exact ⟨⟨ha, hq⟩, within_onPlace (ho d (by simp [Head.reads])) hq, within_onRight (ho y (by simp [Head.reads])) ha⟩
  | install y d => exact within_install (ho y (by simp [Head.reads])) (ho d (by simp [Head.reads]))
  | pin d =>
    have hd := ho d (by simp [Head.reads])
    refine .also ⟨fun _ _ => Query.within_when, fun _ h => by cases h⟩ (within_giving hx (fun k hk g hg => ?_) ⟨fun _ _ => trivial, fun g hg => ?_⟩)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
      rcases hg with (rfl | rfl) | ⟨t, ht, rfl⟩
      · exact ⟨hk, trivial⟩
      · exact ⟨⟨hk, hl⟩, trivial⟩
      · exact ⟨⟨hk, ht⟩, within_unsure⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg; exact ⟨⟨hl, hp⟩, within_onPlace hd hp⟩
  | unpin d t =>
    refine ⟨fun f hf => ?_, fun _ h => by cases h⟩
    cases f with
    | pinned j _ => exact within_onOblig (ho t (by simp [Head.reads])) hf.1
    | _ => trivial
  | join _ | follow _ _ | mutex _ | ext _ _ => exact he

/-- The effect of the O14 of a unit of the plan. -/
theorem within_creating {i : Nat} {d : ScopeDecl} {u : UnitDecl} (hd : D.skel.declAt i = some d) (hdu : d.unit = some u) (hu : Rooted Γ D.skel)
    (ho : u.owner.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) (hk : ∀ p ∈ u.parts, nVar p.1 ∈ Plan.keys Γ G D) : (creating Γ D.skel G i u).Near V := by
  have hiu : i ∈ unitSites D.skel := mem_unitSites.2 ⟨d, u, hd, hdu⟩
  obtain ⟨hl, h₂, h₃, -⟩ := unit_site (Γ := Γ) (K := D.skel) (n := i) (u := u) (by rw [hd]; exact hdu)
  have hj0 : 0 ∈ Plan.comps Γ G D := zero_comp range_comps
  refine .also ⟨fun _ _ => Query.within_when, fun _ h => by cases h⟩ (.also (within_rebinds range_comps fun p hp => ?_).near ⟨fun _ _ => trivial, fun g hg => ?_⟩)
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp; exact ⟨hk p' hp', trivial⟩
  have yes : ∀ {f : Atom} {φ : Query}, V f → φ.Within V → (V f ∨ φ = .ff) ∧ φ.Within V := fun h h' => ⟨.inl h, h'⟩
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
    have hp := spotsOf_store hl hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact yes hp trivial
    · exact yes hp Query.within_when
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hg; exact yes ⟨hiu, hh⟩ (within_onPlace ho hh)
  · obtain ⟨r, hr, hg⟩ := List.mem_flatMap.1 hg
    have hr' := List.mk_mem_zipIdx_iff_getElem?.1 (show (r.1, r.2) ∈ (Decls.rootsOf u.shape).zipIdx from hr)
    have hn : (⟨i + 1, r.2, false⟩ : Ref) ∈ auths Γ D.skel G :=
      mem_auths.2 ⟨List.mem_map.2 ⟨r.2, List.mem_range.2 (h₃ ▸ lt_of_getElem? hr'), rfl⟩, hl⟩
    have hrp : (⟨i + 1, r.1, false⟩ : Ref) ∈ store Γ D.skel :=
      mem_store.2 ⟨hl, by simp only; rw [h₂]; exact List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? hr')).1, rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with (((rfl | rfl) | ⟨h, hh, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨l, hl', rfl⟩
    · exact yes hn trivial
    · exact yes hn trivial
    · exact yes ⟨hn, hh⟩ (within_onPlace ho hh)
    · exact yes ⟨hn, hb⟩ (within_onRight ho hb)
    · exact yes ⟨hn, store_leaf hrp hl'⟩ trivial
  · obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
    have hp := hk p (lasts_sub hp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact yes hp trivial
    · exact yes ⟨hp, hj0, (rooted_sites (G := G) hu hiu).2.1⟩ trivial
    · refine ⟨?_, Query.within_when⟩
      by_cases hlt : p.2 < u.shape.length
      · exact .inl ⟨hp, hj0, mem_store.2 ⟨hl, h₂ ▸ hlt, rfl⟩⟩
      · exact .inr (ite_eq_right hlt)

theorem named_within {xs : List Nat} (hx : ∀ x ∈ xs, (Opd.var x).Known (Plan.keys Γ G D) (Plan.comps Γ G D)) {r : Ref} (hr : r ∈ auths Γ D.skel G) :
    (named xs r).Within V := by
  simp only [named, Query.within_ex, Query.within_fact]; exact fun x hx' => ⟨(hx x hx' _ rfl).1, (hx x hx' _ rfl).2, hr⟩

/-- The arrival at a join with common positions. -/
theorem within_merging {j : Nat} (hj : j < D.skel.size) : (merging Γ D.skel G j (Γ.common j)).Within V := by
  have hx : ∀ x ∈ Γ.common j, (Opd.var x).Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun x h => known_common hj h
  have hb : ∀ {r c : Ref}, r ∈ auths Γ D.skel G → (becomes j (Γ.common j) r c).Within V := fun {r c} hr => by
    unfold becomes; split
    · split
      · rename_i x e
        have := hx x (List.mem_of_getElem? e)
        exact ⟨⟨(this _ rfl).1, (this _ rfl).2, hr⟩, named_within (fun y hy => hx y (List.mem_of_mem_take hy)) hr⟩
      · trivial
    · split
      · exact named_within hx hr
      · trivial
  have one : ∀ {c : Ref} {F : Ref → Atom}, (∀ r ∈ auths Γ D.skel G, V (F r)) → c ∈ auths Γ D.skel G →
      V (F c) ∧ (Query.ex (auths Γ D.skel G) fun r => .and (becomes j (Γ.common j) r c) (.fact (F r))).Within V := fun hF hc => by
    refine ⟨hF _ hc, ?_⟩
    simp only [Query.within_ex, Query.within_and, Query.within_fact]; exact fun r hr => ⟨hb hr, hF r hr⟩
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · simp only [merging, Query.within_all]
    have : ∀ a ∈ f.auts, a ∈ auths Γ D.skel G := by
      intro a ha
      cases f with
      | via x y | org x y =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hf.1
        · cases List.mem_singleton.1 ha; exact hf.2
      | right k i c => cases List.mem_singleton.1 ha; exact hf.2.2
      | act c | excl c | framed c => cases List.mem_singleton.1 ha; exact hf
      | held c h | foot c h | dep h c => cases List.mem_singleton.1 ha; exact hf.1
      | _ => cases ha
    intro a ha
    split
    · trivial
    · exact named_within hx (this a ha)
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
      have hc : c ∈ auths Γ D.skel G := rightsOf_auths hj hc
      simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl | rfl | ⟨k, hk, i, hi, rfl⟩) | ⟨h, hh, rfl | rfl | rfl⟩
      · exact one (fun r hr => hr) hc
      · exact one (fun r hr => hr) hc
      · exact one (fun r hr => hr) hc
      · have hk : k ∈ Plan.keys Γ G D := hk.elim (fun e => e ▸ pay_key) bind_key
        exact one (F := (.right k i ·)) (fun r hr => ⟨hk, range_comps hi, hr⟩) hc
      · exact one (F := (.held · h)) (fun r hr => ⟨hr, hh⟩) hc
      · exact one (F := (.foot · h)) (fun r hr => ⟨hr, hh⟩) hc
      · exact one (F := (.dep h ·)) (fun r hr => ⟨hr, hh⟩) hc
    · obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
      obtain ⟨c', hc', hg⟩ := List.mem_flatMap.1 hg
      split at hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
          (refine ⟨⟨hc, hc'⟩, ?_⟩
           simp only [Query.within_ex, Query.within_and, Query.within_fact]
           exact fun r hr => ⟨hb hr, fun r' hr' => ⟨hb hr', hr, hr'⟩⟩)
      · cases hg

/-! ## The nodes -/

/-- The ends that the declarations of the plan name have their operands in the vocabulary. -/
def EndKnown (Γ : Decls) (G : Rules) (D : Plan Θ X) (e : EndOp) : Prop :=
  ∀ o, e = .release o ∨ e = .endV o → o.Known (Plan.keys Γ G D) (Plan.comps Γ G D)

theorem decl_reads {i : Nat} {d : ScopeDecl} (h : D.skel.declAt i = some d) : i < D.skel.size ∧ ∀ o ∈ d.reads, o ∈ D.readsAt i := by
  unfold Skel.declAt at h
  cases hs : D.sub i with
  | none => rw [D.sub_skel, hs] at h; cases h
  | some p =>
    have hl : i < D.skel.size := sub_lt (p := p.skel) (by rw [D.sub_skel, hs]; rfl)
    rw [D.sub_skel, hs] at h
    refine ⟨hl, fun o ho => ?_⟩
    unfold Plan.readsAt; rw [hs]
    cases p <;> cases h
    · exact ho
    · exact List.mem_append_right _ ho

theorem decl_uses : Skel.Uses D.skel (fun _ => True) (fun _ => True) (EndKnown Γ G D) := by
  refine ⟨fun _ => trivial, fun _ => trivial, fun {i d} hd w p x hx o ho => ?_⟩
  obtain ⟨hl, h⟩ := decl_reads hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  refine known_read hl (h o (List.mem_append_right _ (List.mem_map.2 ⟨e, (List.mem_filter.1 he).1, ?_⟩)))
  rcases ho with ho | ho <;> rw [ho]

/-- The static controls that the edges reach. -/
abbrev Node.Sited (D : Plan Θ X) (n : Node) : Prop := D.skel.NodeOK (fun _ => True) (fun _ => True) n

theorem reached_sited {n : Node} (h : (D.flow Γ G).Reached n) : n.Sited D := by
  induction h with
  | start => exact Skel.first_ok
  | step _ hm ih => obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact Skel.succ_ok (decl_uses (Γ := Γ) (G := G)) ih e he

theorem agenda_known {A : Frm} {w : Option Way} {e : EndOp} (h : STodo.fin e ∈ D.skel.agenda A w) : EndKnown Γ G D e := by
  have hu := decl_uses (Γ := Γ) (G := G) (D := D)
  unfold Skel.agenda at h
  split at h
  · cases h
  · rename_i d hd
    have fin : ∀ p, STodo.fin e ∈ (d.endsAt w p).map STodo.fin → EndKnown Γ G D e := fun p h => by
      obtain ⟨x, hx, e'⟩ := List.mem_map.1 h; cases e'; exact hu.fin hd w p _ hx
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact fin _ h
    · obtain ⟨r, -, h⟩ := List.mem_flatMap.1 h
      split at h
      · rcases List.mem_append.1 h with h | h
        · split at h
          · cases List.mem_singleton.1 h
          · cases h
        · exact fin _ h
      · cases h
    · exact fin _ h
    · split at h
      · exact fin _ h
      · cases h

theorem rest_known {w : Option Way} {A : Frm} {t : List STodo} (h : D.skel.Rest (fun _ => True) (fun _ => True) w A t) {e : EndOp}
    (he : .fin e ∈ t) : EndKnown Γ G D e := by
  obtain ⟨-, -, -, A', w', -, -, u, hu⟩ := h
  exact agenda_known (A := A') (w := w') (hu ▸ List.mem_append_right u he)

theorem frame_lt {w : Option Way} {A : Frm} {t : List STodo} {r : Nat} (h : D.skel.Rest (fun _ => True) (fun _ => True) w A t) (hr : .act r ∈ t) :
    A.pos < D.skel.size := by have := h.2.2.1 r hr; omega

theorem kept_key {i : Nat} (hi : i < D.skel.size) : nKept i ∈ Plan.keys Γ G D := site_key hi (.head _)

theorem act_keys {i : Nat} {a : ActDecl} {p : Skel} (h : D.skel.sub i = some (.register a p)) {x : Nat × Opd} (hx : x ∈ a.prep) :
    nVar x.1 ∈ Plan.keys Γ G D ∧ nCap i x.1 ∈ Plan.keys Γ G D ∧ x.2.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := by
  have hl := sub_lt h
  have hm : ∀ k ∈ [nVar x.1, nCap i x.1], k ∈ Plan.keys Γ G D := fun k hk =>
    site_key hl (by rw [h]; exact .tail _ (List.mem_flatMap.2 ⟨x, hx, hk⟩))
  refine ⟨hm _ (.head _), hm _ (.tail _ (.head _)), known_read hl ?_⟩
  rw [D.sub_skel] at h
  cases hs : D.sub i with
  | none => rw [hs] at h; cases h
  | some q =>
    rw [hs] at h
    cases q <;> cases h
    simp only [Plan.readsAt, hs]; exact List.mem_append_left _ (List.mem_map_of_mem hx)

/-- The bindings of an edge without request. -/
theorem within_binding {n : Node} (hn : n.Sited D) : (binding Γ D.skel G n).Within V := by
  have he : Eff.Within V {} := Eff.within_empty
  have hp : nPay ∈ Plan.keys Γ G D := pay_key
  have rb : ∀ {l : List (NKey × Origin)}, (∀ p ∈ l, p.1 ∈ Plan.keys Γ G D ∧ p.2.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) →
      (rebinds Γ D.skel G l).Within V := within_rebinds range_comps
  have pays : ∀ p ∈ [((nPay, .none) : NKey × Origin)], p.1 ∈ Plan.keys Γ G D ∧ p.2.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := by
    intro p h; cases List.mem_singleton.1 h; exact ⟨hp, trivial⟩
  obtain ⟨cur, kont⟩ := n
  unfold binding
  split
  · split
    · rename_i ℓ x p e
      split
      · refine rb fun p h => ?_
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨site_key (sub_lt e) (by rw [e]; exact .tail _ (List.mem_singleton_self _)), hp⟩
        · exact pays p h
      · exact he
    · split
      · exact rb pays
      · exact he
    · exact he
  · rename_i i _
    split
    · rename_i w o e
      refine rb fun p h => ?_
      cases List.mem_singleton.1 h
      refine ⟨hp, known_read (sub_lt e) ?_⟩
      rw [D.sub_skel] at e
      cases hs : D.sub i with
      | none => rw [hs] at e; cases e
      | some q => rw [hs] at e; cases q <;> cases e; simp only [Plan.readsAt, hs]; exact List.mem_singleton_self _
    · exact rb pays
    · rename_i x o e
      refine rb fun p h => ?_
      cases List.mem_singleton.1 h
      refine ⟨site_key (sub_lt e) (by rw [e]; exact .tail _ (List.mem_singleton_self _)), known_read (sub_lt e) ?_⟩
      rw [D.sub_skel] at e
      cases hs : D.sub i with
      | none => rw [hs] at e; cases e
      | some q => rw [hs] at e; cases q <;> cases e; simp only [Plan.readsAt, hs]; exact List.mem_singleton_self _
    · rename_i a p e
      refine rb fun p h => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨-, h₂, h₃⟩ := act_keys (Γ := Γ) (G := G) e hx
      exact ⟨h₂, h₃⟩
    · exact he
  · rename_i w A r t e₁
    cases e₁
    have hA : nKept A.pos ∈ Plan.keys Γ G D := kept_key (frame_lt hn.1 (.head _))
    split
    · rename_i a p e
      refine rb fun p h => ?_
      rcases List.mem_append.1 h with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        obtain ⟨h₁, h₂, -⟩ := act_keys (Γ := Γ) (G := G) e hx
        exact ⟨h₁, h₂⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨hA, hp⟩
        · exact pays p h
    · exact he
  · rename_i w A r t k e₁ e₂
    cases e₁; cases e₂
    have hA : nKept A.pos ∈ Plan.keys Γ G D := kept_key (by have := hn.2.1; have := hn.2.2.1; omega)
    refine rb fun p h => ?_
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hp, hA⟩
    · cases List.mem_singleton.1 h; exact ⟨hA, trivial⟩
  · split
    · exact he
    · exact ⟨fun _ _ => Query.within_when, fun _ h => by cases h⟩
  · exact he

theorem join_lt {n : Node} (hn : n.Sited D) {j : Nat} (h : Decls.join D.skel n = some j) : j < D.skel.size := by
  obtain ⟨cur, kont⟩ := n
  unfold Decls.join at h
  split at h
  · split at h
    · rename_i e
      split at h
      · cases h; exact sub_lt e
      · cases h
    · cases h
  · rename_i e₁ e₂; cases e₁; cases e₂; cases h; exact hn.2.1
  · rename_i e₁ e₂; cases e₁; cases e₂; cases h; exact hn.2.1
  · split at h
    · rename_i e; cases h; exact sub_lt e
    · cases h
  · cases h

theorem within_arriving {n : Node} (hn : n.Sited D) : (arriving Γ D.skel G n).Within V := by
  unfold arriving; split
  · rename_i j hj
    split
    · exact within_binding hn
    · exact (within_binding hn).next (within_merging (join_lt hn hj))
  · exact within_binding hn

theorem unit_reads {i : Nat} {d : ScopeDecl} {u : UnitDecl} (hd : D.skel.declAt i = some d) (hu : d.unit = some u) :
    u.prov.Known (Plan.keys Γ G D) (Plan.comps Γ G D) ∧ u.owner.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := by
  obtain ⟨hl, h⟩ := decl_reads hd
  constructor <;> exact known_read hl (h _ (List.mem_append_left _ (by simp [hu])))

/-- **The effect of each edge of a reached node reads and establishes facts of the vocabulary only** (B3.6.1, B3.6.3). -/
theorem edge_within (hr : Rooted Γ D.skel) {n : Node} (hn : n.Sited D) (e : Issue) :
    (edgeEff Γ D.skel G D.headAt n e).Near V := by
  have he : Eff.Within V {} := Eff.within_empty
  obtain ⟨cur, kont⟩ := n
  unfold edgeEff
  split
  · rename_i i _
    split
    · rename_i h₀ x a f h e₁ e₂
      have hi : ∃ a' f', D.sub i = some (.op h x a' f') := by
        unfold Plan.headAt at e₂
        rw [D.sub_skel] at e₁
        cases hs : D.sub i with
        | none => rw [hs] at e₁; cases e₁
        | some q => rw [hs] at e₁ e₂; cases q <;> cases e₁; cases e₂; exact ⟨_, _, rfl⟩
      obtain ⟨a', f', hi⟩ := hi
      split
      · split
        · rename_i d _ _ _ _ _
          exact (within_giving (fun n en => out_key (en ▸ e₁)) (fun k hk => gives_ofPlace (known_read (sub_lt e₁) (by
            simp only [Plan.readsAt, hi, Head.reads]; exact .head _)) hk) he).near
        · exact he.near
      · exact (within_headEff hi hr).near
    · exact (within_arriving hn).near
  · rename_i i _
    split
    · rename_i u hu
      obtain ⟨d, hd, hdu⟩ := Option.bind_eq_some_iff.1 hu
      refine within_creating hd hdu hr (unit_reads hd hdu).2 fun p hp => ?_
      exact .tail _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (decl_reads hd).1, by
        rw [hu]; exact List.mem_map.2 ⟨p, hp, rfl⟩⟩)))
    · exact he.near
  · rename_i w A x t e₁
    cases e₁
    exact (within_end (rest_known (Γ := Γ) (G := G) hn.1 (.head _)) hr).near
  · rename_i w A
    split
    · exact (within_ending (fun _ _ => Query.within_tt) fun i hi => (rooted_sites (G := G) hr hi).1).near
    · exact (within_binding hn).near
  · exact (within_arriving hn).near

/-! ## The obligations of the nodes -/

theorem subst_transferring {o d : Opd} (ho : o.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) (hd : d.Known (Plan.keys Γ G D) (Plan.comps Γ G D)) {φ : Query}
    (h : φ.Within V) : (after (transferring Γ D.skel G o d) φ).Within V :=
  Query.within_subst (fun _ hf => (within_transferring ho hd).near.post hf) h

/-- The obligations of an operation of the plan. -/
theorem demands_within {i : Nat} {h : Head Θ X} {x : Option Nat} {a f : Plan Θ X} (hi : D.sub i = some (.op h x a f)) :
    Inside V (demands Γ D.skel G i h) := by
  have hs : D.skel.sub i = some (.op h.skel x a.skel f.skel) := by rw [D.sub_skel, hi]; rfl
  have hl := sub_lt hs
  have ho : ∀ o ∈ h.reads, o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun o ho => known_read hl (by simp only [Plan.readsAt, hi]; exact ho)
  have hR : ∀ a b, a ∈ auths Γ D.skel G → b ∈ auths Γ D.skel G → (routed G i a b).Within V := fun a b _ hb =>
    within_routed (fun o ho => known_route hl ho) hb
  have hrec : ∀ a b, a ∈ auths Γ D.skel G → b ∈ auths Γ D.skel G → (recorded a b).Within V := fun a b ha hb => within_recorded ha hb
  have w : ∀ {p : Prop} [Decidable p] {c : Clause}, Inside V [(c, .when p)] := .cons Query.within_when .nil
  have hv : (vacant Γ D.skel G (i + 1)).2.Within V := within_vacant hl
  have one : ∀ {c : Obl}, c.2.Within V → Inside V [c] := fun h => .cons h .nil
  cases h with
  | value τ v => exact w
  | pure g args => exact .cons Query.within_when (one (within_scalars hs hl ho))
  | readV d =>
    have hd := ho d (by simp [Head.reads])
    exact .append (reads_reaching hR hd) (.cons (within_filled hd) (one (within_ordinary hR hd)))
  | write d e =>
    have hd := ho d (by simp [Head.reads])
    exact .append (reads_modifying hR hd) <| .cons (within_alone hd) <| .cons (within_leafAll hd fun _ hl => within_valids hl) <|
      .cons (within_typed hd (ho e (by simp [Head.reads]))) <| .cons (within_unheld hd) (one (within_overwriting hd))
  | endV d => exact reads_endObls (own := false) (e := .endV d) hR fun o e => by rcases e with e | e <;> cases e; exact ho d (by simp [Head.reads])
  | release d => exact reads_endObls (own := true) (e := .release d) hR fun o e => by rcases e with e | e <;> cases e; exact ho d (by simp [Head.reads])
  | fin e =>
    refine reads_endObls hrec fun o h => ?_
    rcases h with rfl | rfl <;> exact ho o (by simp [Head.reads])
  | observe d o =>
    have hd := ho d (by simp [Head.reads])
    exact .append (reads_reaching hR hd) (.cons (within_filled hd) (.cons (within_atomicLeaf hd) w))
  | store d o e =>
    have hd := ho d (by simp [Head.reads])
    exact .append (reads_reaching hR hd) (.cons (within_atomicLeaf hd) (.cons (within_typed hd (ho e (by simp [Head.reads]))) (.cons Query.within_when (one (within_overwriting hd)))))
  | rmw d o g args =>
    have hd := ho d (by simp [Head.reads])
    exact .append (reads_reaching hR hd) (.cons (within_filled hd) (.cons (within_atomicLeaf hd) (.cons (within_scalars hs hl fun o h => ho o (.tail _ h))
      (.cons Query.within_when (one (within_overwriting hd))))))
  | cas d s g c e n =>
    have hd := ho d (by simp [Head.reads])
    exact .append (reads_reaching hR hd) (.cons (within_filled hd) (.cons (within_atomicLeaf hd) (.cons (within_typed hd (ho n (by simp [Head.reads])))
      (.cons (within_scalars hs hl fun o h => ho o (by cases List.mem_singleton.1 h; simp [Head.reads])) (.cons Query.within_when (one (within_overwriting hd)))))))
  | derive d m =>
    have hd := ho d (by simp [Head.reads])
    refine .append (reads_resolved hd) <| .cons (within_live hd) <| .cons (within_forRight hd fun _ ha => within_exercise hR ha) <|
      .cons (within_forRight hd fun _ ha => within_leafAll hd fun _ hl => within_allows ha hl) <| .cons (within_forRight hd fun a ha => ?_) <|
      .cons (within_forRight hd fun a ha => within_leafAll hd fun l hl' => ?_) (one hv)
    · simp only [Query.within_all, Query.within_imp, Query.within_fact]; exact fun x hx => ⟨within_desc ha, hx⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact, Query.within_not]
      exact fun b hb => ⟨⟨hb, ⟨hb, hl'⟩, within_chain ha⟩, by split <;> first | exact hb | trivial⟩
  | split d rs =>
    have hd := ho d (by simp [Head.reads])
    have hrs : ∀ o ∈ rs.flatten, o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun o h => ho o (.tail _ h)
    refine .append (.append (reads_resolved hd) fun c hc => ?_) <| .cons (within_live hd) <| .cons (within_forRight hd fun _ ha => within_exercise hR ha) <|
      .cons ?_ (one hv)
    · obtain ⟨o, hm, hc⟩ := List.mem_flatMap.1 hc
      have ho := hrs o hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simp only [Query.within_ex]; exact fun p hp => within_onPlace ho hp
      · exact within_live ho
      · exact within_forRight hd fun _ ha => within_leafAll ho fun _ hl => within_allows ha hl
    · have hz : ∀ {r : List Opd × Nat}, r ∈ rs.zipIdx → ∀ o ∈ r.1, o.Known (Plan.keys Γ G D) (Plan.comps Γ G D) := fun {r} hr o hm =>
        hrs o (List.mem_flatten.2 ⟨r.1, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 (show (r.1, r.2) ∈ rs.zipIdx from hr)), hm⟩)
      simp only [Query.within_all]
      exact fun r hr r' hr' o hm o' hm' => within_leafAll (hz hr o hm) fun l hl => within_covers (hz (List.mem_filter.1 hr').1 o' hm') hl
  | transfer o d =>
    have ho' := ho o (by simp [Head.reads])
    have hd := ho d (by simp [Head.reads])
    refine .append (.append (reads_modifying hR ho') (reads_modifying hR hd)) <|
      .cons (within_forPlace ho' fun _ _ => within_forPlace hd fun _ _ => Query.within_when) <|
      .cons (within_forPlace ho' fun _ _ => within_forPlace hd fun _ _ => Query.within_when) <|
      .cons (within_forPlace ho' fun _ _ => within_forPlace hd fun _ hq => within_gone hq) <|
      .cons (within_leafAll ho' fun _ hl => hl) <| .cons (within_leafAll hd fun _ hl => hl) <|
      .cons (within_forPlace ho' fun p hp => within_forRight ho' fun g hg => ?_) <| .cons (within_forPlace ho' fun p hp => ?_) <|
      .cons (within_forPlace ho' fun p hp => ?_) <| .cons (subst_transferring ho' hd ?_) <| .cons (within_forPlace ho' fun p hp => ?_) <|
      .cons (subst_transferring ho' hd (within_forPlace hd fun q hq => ?_)) <|
      one ⟨within_leafAll ho' fun _ _ => Query.within_when, within_leafAll hd fun _ _ => Query.within_when⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_or, Query.within_fact, Query.within_ex]
      exact fun j hj => ⟨⟨⟨hj, within_derived hj⟩, fun l hl => ⟨hj, store_leaf hp hl⟩⟩, within_chain hg, fun h hh => ⟨hj, store_part hp hh⟩⟩
    · simp only [Query.within_all, Query.within_and, Query.within_fact, Query.within_not]
      exact fun l hl => ⟨Query.within_when, fun k hk r hr => ⟨pinner_lt hk, store_above (store_leaf hp hl) hr⟩⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact]
      exact fun q hq x hx => ⟨⟨within_gone hq, hx, hq⟩, hx⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact]
      exact fun q hq x hx => ⟨⟨hq, hx, hq⟩, within_anchorOK hx hq⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact, Query.within_ex]
      refine fun x hx => ⟨fun h hh => ⟨⟨hx, hh⟩, within_gone hh⟩, subst_transferring ho' hd ?_⟩
      simp only [Query.within_all, Query.within_imp, Query.within_fact]
      exact fun h hh => ⟨⟨hx, hh⟩, within_anchorOK hx hh⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_fact, Query.within_not]
      exact fun h hh a ha => ⟨⟨ha, store_part hq hh⟩, fun l hl => ⟨ha, store_leaf (store_part hq hh) hl⟩⟩
  | depend d y =>
    have hd := ho d (by simp [Head.reads])
    have hy := ho y (by simp [Head.reads])
    exact .append (reads_modifying hR hd) <| .cons (by simp only [Query.within_ex]; exact fun a ha => within_onRight hy ha) <|
      .cons (within_forPlace hd fun _ hq => within_forRight hy fun _ hx => within_anchorOK hx hq) w
  | install y d =>
    have hy := ho y (by simp [Head.reads])
    have hd := ho d (by simp [Head.reads])
    have hE : ∀ {φ : Query}, φ.Within V → (after (headEff (Θ := Θ) (X := X) Γ D.skel G i (.install y d) none) φ).Within V := fun hφ =>
      Query.within_subst (fun _ hf => (within_install (i := i) hy hd).near.post hf) hφ
    refine .append (reads_modifying hR hd) <| .cons (by simp only [Query.within_ex]; exact fun a ha => within_onRight hy ha) <|
      .cons (within_forRight hy fun a ha => ⟨ha, within_derived ha⟩) <| .cons (within_forPlace hd fun _ _ => Query.within_when) <|
      .cons (within_forPlace hd fun p hp => ?_) <| .cons (within_forRight hy fun a ha => ?_) <|
      .cons (within_forRight hy fun _ ha => within_forPlace hd fun _ hp => within_anchorOK ha hp) <|
      .cons (hE (within_forRight hd fun _ hb => within_forPlace hd fun _ hp => within_grounds hR hb hp)) <|
      .cons (hE ?_) (one (within_overwriting hd))
    · simp only [Query.within_all, Query.within_not, Query.within_fact]; exact fun a ha => ⟨ha, hp⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_fact]
      exact fun l hl => ⟨⟨ha, hl⟩, within_forPlace hd fun _ _ => within_gone hl⟩
    · simp only [Query.within_all, Query.within_imp, Query.within_fact]; exact fun h hh x hx => ⟨⟨hx, hh⟩, within_anchorOK hx hh⟩
  | pin d => exact .append (reads_modifying hR (ho d (by simp [Head.reads]))) (one hv)
  | unpin d t =>
    have hd := ho d (by simp [Head.reads])
    have ht := ho t (by simp [Head.reads])
    refine .append (reads_modifying hR hd) <| .cons (by simp only [Query.within_ex]; exact fun j hj => within_onOblig ht (pinner_lt hj)) (one ?_)
    simp only [Query.within_all, Query.within_imp, Query.within_and]
    exact fun j hj => ⟨within_onOblig ht (pinner_lt hj), Query.within_when, within_forPlace hd fun _ hp => ⟨pinner_lt hj, hp⟩⟩
  | join _ | follow _ _ | mutex _ | ext _ _ => exact one trivial

theorem exiting_within : Inside V (exiting Γ D.skel G) := by
  refine .cons trivial <| .cons ?_ <| .cons ?_ <| .cons ?_ <| .cons ?_ .nil
  · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact, Query.within_not, Query.within_ex]
    exact fun q hq => ⟨⟨hq, within_home hq⟩, fun x hx => ⟨⟨hx, hq⟩, fun y hy => ⟨within_chain hx, hy, within_homeR hy⟩⟩⟩
  · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact, Query.within_not, Query.within_ex]
    exact fun a ha => ⟨⟨ha, within_homeR ha, within_derived ha⟩, fun y hy => ⟨within_desc ha, hy, within_homeR hy⟩⟩
  · simp only [Query.within_all, Query.within_imp, Query.within_and, Query.within_fact, Query.within_not]
    exact fun l hl => ⟨⟨mem_leafs hl, within_home (mem_leafs hl)⟩, Query.within_when, fun i hi p hp => ⟨pinner_lt hi, store_above (mem_leafs hl) hp⟩⟩
  · simp only [Query.within_all, Query.within_and, Query.within_fact, Query.within_not]
    exact fun l hl => ⟨hl, within_home hl⟩

theorem shaped_within {n : Node} : Inside V (shaped Γ D.skel G D.testAt n) := by
  have one : ∀ {c : Obl}, c.2.Within V → Inside V [c] := fun h => .cons h .nil
  have rd : ∀ {i : Nat} {p : Plan Θ X}, D.sub i = some p → i < D.skel.size := fun h => sub_lt (p := _) (by rw [D.sub_skel, h]; rfl)
  unfold shaped
  split
  · exact .nil
  · split
    · refine one ?_; split
      · exact pay_key
      · trivial
    · exact .nil
  · exact one trivial
  · exact one trivial
  · rename_i i _
    split
    · exact .nil
    · exact one trivial
    · rename_i w o e
      rw [D.sub_skel] at e
      cases hs : D.sub i with
      | none => rw [hs] at e; cases e
      | some q =>
        rw [hs] at e; cases q <;> cases e
        exact one (within_boundAt (known_read (rd hs) (by simp only [Plan.readsAt, hs]; exact List.mem_singleton_self _)))
    · rename_i x o e
      rw [D.sub_skel] at e
      cases hs : D.sub i with
      | none => rw [hs] at e; cases e
      | some q =>
        rw [hs] at e; cases q <;> cases e
        exact one ⟨within_boundAt (known_read (rd hs) (by simp only [Plan.readsAt, hs]; exact List.mem_singleton_self _)), Query.within_when⟩
    · rename_i a p e
      refine one ⟨?_, Query.within_when⟩
      simp only [Query.within_all]; exact fun x hx => within_boundAt (act_keys (Γ := Γ) (G := G) e hx).2.2
    · rename_i a b e
      refine one ?_
      have hl := sub_lt e
      unfold Plan.testAt
      split
      · rename_i t p q hs
        exact within_fitsAt (known_read hl (by simp only [Plan.readsAt, hs]; exact List.mem_singleton_self _))
          (.tail _ (mem_shapes.2 (.inr (.inr ⟨i, hl, by rw [e]; exact List.mem_singleton_self _⟩))))
      · trivial
    · exact .nil
  · rename_i r _ _ _
    split
    · rename_i a p e
      refine one ?_
      simp only [Query.within_all, Query.within_fact]; exact fun x hx => (act_keys (Γ := Γ) (G := G) e hx).2.1
    · exact one trivial
  · exact .nil

/-- A due unit in a static control is that of a declaration. -/
def Node.Units (D : Plan Θ X) (n : Node) : Prop := ∀ A ∈ n.frames, A.made = true → A.pos ∈ unitSites D.skel

theorem onLex_units {g : Frm → Option Frm} (hg : ∀ A A', g A = some A' → A'.pos = A.pos ∧ A'.made = A.made) :
    ∀ {k k' : List SKont}, D.skel.onLex g k = some k' → (∀ A, (SKont.scope A ∈ k ∨ ∃ w r t, SKont.closing w A r t ∈ k) → A.made = true → A.pos ∈ unitSites D.skel) →
      ∀ A, (SKont.scope A ∈ k' ∨ ∃ w r t, SKont.closing w A r t ∈ k') → A.made = true → A.pos ∈ unitSites D.skel := by
  intro k
  induction k with
  | nil => intro k' h; cases h
  | cons κ k ih =>
    intro k' h hk
    have hk' : ∀ A, (SKont.scope A ∈ k ∨ ∃ w r t, SKont.closing w A r t ∈ k) → A.made = true → A.pos ∈ unitSites D.skel := fun A hA =>
      hk A (hA.imp (.tail _) fun ⟨w, r, t, h⟩ => ⟨w, r, t, .tail _ h⟩)
    have rest : ∀ {κ' : SKont}, (∀ A, κ' ≠ .scope A) → (∀ w A r t, κ' ≠ .closing w A r t) → (D.skel.onLex g k).map (κ' :: ·) = some k' →
        ∀ A, (SKont.scope A ∈ k' ∨ ∃ w r t, SKont.closing w A r t ∈ k') → A.made = true → A.pos ∈ unitSites D.skel := by
      intro κ' h₁ h₂ h A hA
      obtain ⟨k₁, hk₁, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ih hk₁ hk' A ?_
      rcases hA with hA | ⟨w, r, t, hA⟩
      · exact .inl ((List.mem_cons.1 hA).resolve_left fun e => h₁ _ e.symm)
      · exact .inr ⟨w, r, t, (List.mem_cons.1 hA).resolve_left fun e => h₂ _ _ _ _ e.symm⟩
    cases κ with
    | seq i | loop i | block i => exact rest (fun _ e => by cases e) (fun _ _ _ _ e => by cases e) h
    | closing => cases h
    | scope F =>
      unfold Skel.onLex at h
      split at h
      · split at h
        · obtain ⟨k₁, hk₁, rfl⟩ := Option.map_eq_some_iff.1 h
          intro A hA hm
          rcases hA with hA | ⟨w, r, t, hA⟩
          · rcases List.mem_cons.1 hA with e | hA
            · cases e; exact hk _ (.inl (.head _)) hm
            · exact ih hk₁ hk' A (.inl hA) hm
          · rcases List.mem_cons.1 hA with e | hA
            · cases e
            · exact ih hk₁ hk' A (.inr ⟨w, r, t, hA⟩) hm
        · obtain ⟨F', hF, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨e₁, e₂⟩ := hg _ _ hF
          intro A hA hm
          rcases hA with hA | ⟨w, r, t, hA⟩
          · rcases List.mem_cons.1 hA with e | hA
            · cases e; rw [e₁]; exact hk _ (.inl (.head _)) (e₂ ▸ hm)
            · exact hk' A (.inl hA) hm
          · rcases List.mem_cons.1 hA with e | hA
            · cases e
            · exact hk' A (.inr ⟨w, r, t, hA⟩) hm
      · cases h

theorem units_iff {n : Node} : n.Units D ↔ (∀ A, (SKont.scope A ∈ n.kont ∨ ∃ w r t, SKont.closing w A r t ∈ n.kont) → A.made = true → A.pos ∈ unitSites D.skel) ∧
    ∀ w A t, n.cur = .close w A t → A.made = true → A.pos ∈ unitSites D.skel := by
  have hf : ∀ A, A ∈ n.frames ↔ ((∃ i, n.cur = .opening i ∧ A = ⟨i, [], [], false⟩) ∨ ∃ w t, n.cur = .close w A t) ∨
      (SKont.scope A ∈ n.kont ∨ ∃ w r t, SKont.closing w A r t ∈ n.kont) := by
    intro A
    unfold Node.frames
    rw [List.mem_append]
    refine or_congr ?_ ?_
    · split
      · rename_i i e; simp [e]
      · rename_i w A' t e; simp only [e, List.mem_singleton]; constructor
        · rintro rfl; exact .inr ⟨w, t, rfl⟩
        · rintro (⟨_, h, -⟩ | ⟨_, _, h⟩) <;> cases h; rfl
      · rename_i h₁ h₂
        constructor
        · intro h; cases h
        · rintro (⟨i, h, -⟩ | ⟨w, t, h⟩)
          · exact absurd h (h₁ i)
          · exact absurd h (h₂ w A t)
    · rw [List.mem_filterMap]
      constructor
      · rintro ⟨κ, hκ, h⟩
        cases κ <;> cases h
        · exact .inl hκ
        · exact .inr ⟨_, _, _, hκ⟩
      · rintro (h | ⟨w, r, t, h⟩) <;> exact ⟨_, h, rfl⟩
  constructor
  · exact fun h => ⟨fun A hA => h A ((hf A).2 (.inr hA)), fun w A t e => h A ((hf A).2 (.inl (.inr ⟨w, t, e⟩)))⟩
  · rintro ⟨h₁, h₂⟩ A hA hm
    rcases (hf A).1 hA with (⟨i, -, rfl⟩ | ⟨w, t, e⟩) | h
    · cases hm
    · exact h₂ w A t e hm
    · exact h₁ A h hm

/-- The due units of a reached node. -/
theorem reached_units {n : Node} (h : (D.flow Γ G).Reached n) : n.Units D := by
  have hgoto : ∀ k i w A t, D.skel.goto k i ≠ .close w A t := fun k i w A t => by unfold Skel.goto; simp only; split <;> nofun
  induction h with
  | start => exact units_iff.2 ⟨fun A h => (by rcases h with h | ⟨_, _, _, h⟩ <;> cases h), fun w A t e => absurd e (hgoto _ _ _ _ _)⟩
  | @step v v' _ hm ih =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    obtain ⟨h₁, h₂⟩ := units_iff.1 ih
    obtain ⟨cur, kont⟩ := v
    change e ∈ D.skel.succ ⟨cur, kont⟩ at he
    refine units_iff.2 ?_
    have h₁ : ∀ A, (SKont.scope A ∈ kont ∨ ∃ w r t, SKont.closing w A r t ∈ kont) → A.made = true → A.pos ∈ unitSites D.skel := h₁
    have h₂ : ∀ w A t, cur = .close w A t → A.made = true → A.pos ∈ unitSites D.skel := h₂
    have tl : ∀ {κ : SKont} {k : List SKont}, kont = κ :: k → ∀ A, (SKont.scope A ∈ k ∨ ∃ w r t, SKont.closing w A r t ∈ k) → A.made = true →
        A.pos ∈ unitSites D.skel := fun e A hA => h₁ A (e ▸ hA.imp (.tail _) fun ⟨w, r, t, h⟩ => ⟨w, r, t, .tail _ h⟩)
    have push : ∀ {κ : SKont} {k : List SKont}, (∀ A, κ ≠ .scope A) → (∀ w A r t, κ ≠ .closing w A r t) →
        (∀ A, (SKont.scope A ∈ k ∨ ∃ w r t, SKont.closing w A r t ∈ k) → A.made = true → A.pos ∈ unitSites D.skel) →
        ∀ A, (SKont.scope A ∈ κ :: k ∨ ∃ w r t, SKont.closing w A r t ∈ κ :: k) → A.made = true → A.pos ∈ unitSites D.skel := fun g₁ g₂ h A hA =>
      h A (hA.imp (fun h => (List.mem_cons.1 h).resolve_left fun e => g₁ _ e.symm) fun ⟨w, r, t, h⟩ => ⟨w, r, t, (List.mem_cons.1 h).resolve_left fun e => g₂ _ _ _ _ e.symm⟩)
    have no : ∀ {c : SCur}, (∀ w A t, c ≠ .close w A t) → ∀ w A t, c = .close w A t → A.made = true → A.pos ∈ unitSites D.skel := fun h w A t e => absurd e (h w A t)
    have one : ∀ {x : Issue × Node}, e ∈ [x] → e = x := List.mem_singleton.1
    cases cur with
    | done =>
      cases kont with
      | nil => cases he
      | cons κ k =>
        cases κ with
        | seq i => cases one he; exact ⟨tl rfl, no (hgoto _ _)⟩
        | loop i => cases one he; exact ⟨h₁, no (hgoto _ _)⟩
        | block i => cases one he; exact ⟨tl rfl, no nofun⟩
        | scope F => cases one he; exact ⟨tl rfl, fun w A t e => by cases e; exact h₁ _ (.inl (.head _))⟩
        | closing w F r t => cases one he; exact ⟨tl rfl, fun w A t e => by cases e; exact h₁ _ (.inr ⟨_, _, _, .head _⟩)⟩
    | run i =>
      have step : ∀ {k : List SKont} {j : Nat}, (∀ A, (SKont.scope A ∈ k ∨ ∃ w r t, SKont.closing w A r t ∈ k) → A.made = true → A.pos ∈ unitSites D.skel) →
          (∀ A, (SKont.scope A ∈ k ∨ ∃ w r t, SKont.closing w A r t ∈ k) → A.made = true → A.pos ∈ unitSites D.skel) ∧
            ∀ w A t, D.skel.goto k j = .close w A t → A.made = true → A.pos ∈ unitSites D.skel := fun h => ⟨h, no (hgoto _ _)⟩
      cases hs : D.skel.sub i with
      | none => simp only [Skel.succ, hs] at he; cases he
      | some p =>
        cases p <;> simp only [Skel.succ, hs] at he
        case op h x a f =>
          rcases List.mem_cons.1 he with rfl | he
          · exact ⟨h₁, no nofun⟩
          · split at he
            · cases one he; exact step h₁
            · cases he
        case seq => cases one he; exact step (push nofun nofun h₁)
        case cond =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> exact step h₁
        case edge => cases one he; exact step h₁
        case loop => cases one he; exact step (push nofun nofun h₁)
        case block => cases one he; exact step (push nofun nofun h₁)
        case exit => cases one he; exact ⟨h₁, no nofun⟩
        case scope => cases one he; exact ⟨h₁, no nofun⟩
        case intro =>
          split at he
          · rename_i k' hk; cases one he
            exact ⟨onLex_units (fun A A' h => by cases h; exact ⟨rfl, rfl⟩) hk h₁, no nofun⟩
          · cases he
        case register =>
          split at he
          · rename_i k' hk; cases one he
            exact ⟨onLex_units (fun A A' h => by unfold Skel.enlist at h; split at h <;> cases h; exact ⟨rfl, rfl⟩) hk h₁, no nofun⟩
          · cases he
        all_goals cases he
    | leave w =>
      cases kont with
      | nil => cases he
      | cons κ k =>
        cases κ with
        | seq i | loop i => cases one he; exact ⟨tl rfl, no nofun⟩
        | block i =>
          simp only [Skel.succ] at he
          split at he
          · cases one he; exact ⟨tl rfl, no (by split <;> nofun)⟩
          · cases he
        | scope F => cases one he; exact ⟨tl rfl, fun w A t e => by cases e; exact h₁ _ (.inl (.head _))⟩
        | closing => cases he
    | launch r => cases one he; exact ⟨h₁, no nofun⟩
    | opening i =>
      simp only [Skel.succ] at he
      split at he
      · rename_i d hd
        cases one he
        refine ⟨fun A hA hm => ?_, no (hgoto _ _)⟩
        rcases hA with hA | ⟨w, r, t, hA⟩
        · rcases List.mem_cons.1 hA with e | hA
          · cases e
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hm
            exact mem_unitSites.2 ⟨d, u, hd, hu⟩
          · exact h₁ A (.inl hA) hm
        · exact h₁ A (.inr ⟨w, r, t, (List.mem_cons.1 hA).resolve_left nofun⟩) hm
      · cases he
    | close w F t =>
      have hF := h₂ w F t rfl
      cases t with
      | nil =>
        simp only [Skel.succ] at he
        split at he
        · cases one he; exact ⟨h₁, fun w A t e hm => by cases e; cases hm⟩
        · cases one he; exact ⟨h₁, no (by unfold Skel.closed; split <;> nofun)⟩
      | cons τ t =>
        cases τ with
        | fin x => cases one he; exact ⟨h₁, fun w A t e => by cases e; exact hF⟩
        | act r =>
          cases one he
          refine ⟨fun A hA hm => ?_, no nofun⟩
          rcases hA with hA | ⟨w, r, t, hA⟩
          · exact h₁ A (.inl ((List.mem_cons.1 hA).resolve_left nofun)) hm
          · rcases List.mem_cons.1 hA with e | hA
            · cases e; exact hF hm
            · exact h₁ A (.inr ⟨w, r, t, hA⟩) hm

/-- **The obligations of each reached node read facts of the vocabulary only** (B3.6.1, B3.6.3, B3.6.6). -/
theorem obls_within (hr : Rooted Γ D.skel) {n : Node} (hn : n.Sited D) (hm : n.Units D) : Inside V (D.obls Γ G n) := by
  have hrec : ∀ a b, a ∈ auths Γ D.skel G → b ∈ auths Γ D.skel G → (recorded a b).Within V := fun a b ha hb => within_recorded ha hb
  have one : ∀ {c : Obl}, c.2.Within V → Inside V [c] := fun h => .cons h .nil
  unfold Plan.obls oblsAt
  refine .append (.cons Query.within_when (.append shaped_within ?_)) ?_
  · unfold rejoined; split
    · rename_i j hj
      split
      · exact .nil
      · have hl := join_lt hn hj
        refine one (Query.within_subst (fun _ hf => (within_binding hn).near.post hf) ?_)
        simp only [Query.within_all, Query.within_imp, Query.within_fact]
        exact fun c hc => ⟨rightsOf_auths hl hc, named_within (fun x hx => known_common hl hx) (rightsOf_auths hl hc)⟩
    · exact .nil
  · split
    · rename_i i _
      cases h : D.headAt i with
      | none => exact .nil
      | some h' =>
        unfold Plan.headAt at h
        split at h
        · rename_i h'' x a f e; cases h; exact demands_within e
        · cases h
    · rename_i i _
      cases h : (D.skel.declAt i).bind (·.unit) with
      | none => exact .nil
      | some u =>
        obtain ⟨d, hd, hdu⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨hp, ho⟩ := unit_reads (Γ := Γ) (G := G) hd hdu
        have hl := (decl_reads hd).1
        have hR : ∀ a b, a ∈ auths Γ D.skel G → b ∈ auths Γ D.skel G → (routed G i a b).Within V := fun a b _ hb =>
          within_routed (fun o ho => known_route hl ho) hb
        exact .append (.append (reads_modifying hR hp) (reads_modifying hR ho)) <| .cons Query.within_when <|
          .cons (within_leafAll hp fun _ hl => hl) <| .cons Query.within_when (one (within_vacant hl))
    · rename_i w A e t e₁
      obtain ⟨cur, kont⟩ := n
      cases e₁
      exact reads_endObls hrec (rest_known (Γ := Γ) (G := G) hn.1 (.head _))
    · rename_i w A e₁
      split
      · rename_i hA
        obtain ⟨-, hr₀, hp₀⟩ := rooted_sites (G := G) hr ((units_iff.1 hm).2 _ _ _ e₁ hA)
        exact .cons hp₀ <| .cons Query.within_when <| .cons (within_grounds hrec hr₀ hp₀) <| .append (one within_discharged)
          fun c hc => reads_endable c hc (.inr hr₀)
      · exact .nil
    · split
      · exact exiting_within
      · exact .nil
    · exact .nil

/-- **The vocabulary is finite** (B3.6.1). -/
theorem vocab_bounded : Bounded V := by
  have ks := Bounded.of_mem (Plan.keys Γ G D)
  have js := Bounded.of_mem (Plan.comps Γ G D)
  have as := Bounded.of_mem (auths Γ D.skel G)
  have ps := Bounded.of_mem (store Γ D.skel)
  have is := (Bounded.le D.skel.size)
  have two : ∀ {A B : Type} {S : A → Prop} {T : B → Prop}, Bounded S → Bounded T → ∀ F : A → B → Atom, Bounded fun f => ∃ a b, S a ∧ T b ∧ f = F a b :=
    fun h h' F => h.image₂ h' F
  have kj := ks.image₂ js (fun k j => (k, j))
  refine Bounded.mono (T := fun f =>
    (∃ k, k ∈ Plan.keys Γ G D ∧ f = .bound k) ∨ (∃ x a, (∃ k j, k ∈ Plan.keys Γ G D ∧ j ∈ Plan.comps Γ G D ∧ x = (k, j)) ∧ a ∈ auths Γ D.skel G ∧ f = .right x.1 x.2 a) ∨
    (∃ x p, (∃ k j, k ∈ Plan.keys Γ G D ∧ j ∈ Plan.comps Γ G D ∧ x = (k, j)) ∧ p ∈ store Γ D.skel ∧ f = .place x.1 x.2 p) ∨
    (∃ k ts, k ∈ Plan.keys Γ G D ∧ ts ∈ [] :: shapes Γ D.skel G ∧ f = .fits k ts) ∨ (∃ k t, k ∈ Plan.keys Γ G D ∧ t ∈ singles Γ D.skel G ∧ f = .owing k t) ∨
    (∃ k i, k ∈ Plan.keys Γ G D ∧ i ≤ D.skel.size ∧ f = .oblig k i) ∨ (∃ a, a ∈ auths Γ D.skel G ∧ f = .act a) ∨ (∃ a, a ∈ auths Γ D.skel G ∧ f = .excl a) ∨
    (∃ a, a ∈ auths Γ D.skel G ∧ f = .framed a) ∨ (∃ a p, a ∈ auths Γ D.skel G ∧ p ∈ store Γ D.skel ∧ f = .held a p) ∨
    (∃ a p, a ∈ auths Γ D.skel G ∧ p ∈ store Γ D.skel ∧ f = .foot a p) ∨ (∃ a p, a ∈ auths Γ D.skel G ∧ p ∈ store Γ D.skel ∧ f = .dep p a) ∨
    (∃ a c, a ∈ auths Γ D.skel G ∧ c ∈ auths Γ D.skel G ∧ f = .via a c) ∨ (∃ a c, a ∈ auths Γ D.skel G ∧ c ∈ auths Γ D.skel G ∧ f = .org a c) ∨
    (∃ p, p ∈ store Γ D.skel ∧ f = .live p) ∨ (∃ p x, p ∈ store Γ D.skel ∧ x ∈ [InitSt.uninit, .init, .moved] ∧ f = .ini p x) ∨ (∃ p, p ∈ store Γ D.skel ∧ f = .due p) ∨
    (∃ i p, i ≤ D.skel.size ∧ p ∈ store Γ D.skel ∧ f = .own i p) ∨ (∃ i p, i ≤ D.skel.size ∧ p ∈ store Γ D.skel ∧ f = .pinned i p) ∨ f ∈ [Atom.caller]) ?_ ?_
  · exact (ks.image _).or <| (two kj as fun x a => .right x.1 x.2 a).or <| (two kj ps fun x p => .place x.1 x.2 p).or <| (two ks (Bounded.of_mem _) .fits).or <|
      (two ks (Bounded.of_mem _) .owing).or <| (two ks is .oblig).or <| (as.image _).or <| (as.image _).or <| (as.image _).or <| (two as ps .held).or <|
      (two as ps .foot).or <| (two as ps fun a p => .dep p a).or <| (two as as .via).or <| (two as as .org).or <| (ps.image _).or <|
      (two ps (Bounded.of_mem _) .ini).or <| (ps.image _).or <| (two is ps .own).or <| (two is ps .pinned).or (Bounded.of_mem _)
  · intro f hf
    cases f with
    | bound k => exact .inl ⟨k, hf, rfl⟩
    | right k j a => exact .inr (.inl ⟨(k, j), a, ⟨k, j, hf.1, hf.2.1, rfl⟩, hf.2.2, rfl⟩)
    | place k j p => exact .inr (.inr (.inl ⟨(k, j), p, ⟨k, j, hf.1, hf.2.1, rfl⟩, hf.2.2, rfl⟩))
    | fits k ts => iterate 3 apply Or.inr
                   exact .inl ⟨k, ts, hf.1, hf.2, rfl⟩
    | owing k t => iterate 4 apply Or.inr
                   exact .inl ⟨k, t, hf.1, hf.2, rfl⟩
    | oblig k i => iterate 5 apply Or.inr
                   exact .inl ⟨k, i, hf.1, Nat.le_of_lt hf.2, rfl⟩
    | act a => iterate 6 apply Or.inr
               exact .inl ⟨a, hf, rfl⟩
    | excl a => iterate 7 apply Or.inr
                exact .inl ⟨a, hf, rfl⟩
    | framed a => iterate 8 apply Or.inr
                  exact .inl ⟨a, hf, rfl⟩
    | held a p => iterate 9 apply Or.inr
                  exact .inl ⟨a, p, hf.1, hf.2, rfl⟩
    | foot a p => iterate 10 apply Or.inr
                  exact .inl ⟨a, p, hf.1, hf.2, rfl⟩
    | dep p a => iterate 11 apply Or.inr
                 exact .inl ⟨a, p, hf.1, hf.2, rfl⟩
    | via a c => iterate 12 apply Or.inr
                 exact .inl ⟨a, c, hf.1, hf.2, rfl⟩
    | org a c => iterate 13 apply Or.inr
                 exact .inl ⟨a, c, hf.1, hf.2, rfl⟩
    | live p => iterate 14 apply Or.inr
                exact .inl ⟨p, hf, rfl⟩
    | ini p x => iterate 15 apply Or.inr
                 exact .inl ⟨p, x, hf, by cases x <;> simp, rfl⟩
    | due p => iterate 16 apply Or.inr
               exact .inl ⟨p, hf, rfl⟩
    | own i p => iterate 17 apply Or.inr
                 exact .inl ⟨i, p, Nat.le_of_lt (List.mem_range.1 (List.mem_filter.1 hf.1).1), hf.2, rfl⟩
    | pinned i p => iterate 18 apply Or.inr
                    exact .inl ⟨i, p, Nat.le_of_lt hf.1, hf.2, rfl⟩
    | caller => iterate 19 apply Or.inr
                exact List.mem_singleton_self _

/-- **Nothing outside of the vocabulary decides** (B3.6.1): two valuations that agree on it give, at each reached node, the same truth to the
obligations and, after each of its edges, the same truth to the facts of the vocabulary. So exact facts are asked of this finite
projection only. -/
theorem vocab_decides (hr : Rooted Γ D.skel) {n : Node}
    (hn : (D.flow Γ G).Reached n) {t t' : Atom → Bool} (ht : ∀ f, V f → t f = t' f) :
    (∀ c ∈ D.obls Γ G n, c.2.True t ↔ c.2.True t') ∧ ∀ e f, V f → (edgeEff Γ D.skel G D.headAt n e).tick t f = (edgeEff Γ D.skel G D.headAt n e).tick t' f := by
  have hs := reached_sited hn
  refine ⟨fun c hc => ?_, fun e f hf => ?_⟩
  · unfold Query.True; rw [Query.holds_congr ht (obls_within hr hs (reached_units hn) c hc)]
  · exact Query.holds_congr ht ((edge_within hr hs e).post hf)

theorem tidy_sub {R : Reserve} : ∀ {D p : Plan Θ X} {i : Nat}, D.Tidy R → D.sub i = some p → p.Tidy R := by
  intro D
  induction D with
  | op h x a f ha hf =>
    intro p i hd hi
    cases i with
    | zero => cases hi; exact hd
    | succ i => simp only [Plan.sub] at hi; split at hi <;> first | exact ha hd.2.1 hi | exact hf hd.2.2 hi
  | seq a f ha hf | cond t a f ha hf | edge w a f ha hf =>
    intro p i hd hi
    cases i with
    | zero => cases hi; exact hd
    | succ i => simp only [Plan.sub] at hi; split at hi <;> first | exact ha hd.1 hi | exact hf hd.2 hi
  | loop a ha | block ℓ x a ha =>
    intro p i hd hi
    cases i with
    | zero => cases hi; exact hd
    | succ i => exact ha (by exact hd) hi
  | scope d a ha =>
    intro p i hd hi
    cases i with
    | zero => cases hi; exact hd
    | succ i => exact ha hd.2 hi
  | register d a ha =>
    intro p i hd hi
    cases i with
    | zero => cases hi; exact hd
    | succ i => exact ha hd.2.2 hi
  | _ =>
    intro p i hd hi
    cases i with
    | zero => cases hi; exact hd
    | succ i => cases hi

/-- The units of a plan of the fragment have a root (B2.1.4). -/
theorem tidy_rooted {R : Reserve} (h : D.Tidy R) : Rooted Γ D.skel := by
  intro i hi
  obtain ⟨d, u, hd, hu⟩ := mem_unitSites.1 hi
  have hs : Γ.shape D.skel (i + 1) = u.shape := (unit_site (Γ := Γ) (K := D.skel) (n := i) (u := u) (by rw [hd]; exact hu)).2.1
  have ht : d.Tidy R := by
    unfold Skel.declAt at hd
    rw [D.sub_skel] at hd
    cases e : D.sub i with
    | none => rw [e] at hd; cases hd
    | some q =>
      rw [e] at hd
      have := tidy_sub h e
      cases q <;> cases hd
      · exact this.1
      · exact this.2.1
  obtain ⟨-, -, h₁, h₂⟩ := ht.1 u hu
  have h₀ : 0 < u.shape.length := List.length_pos_iff.2 h₁
  have := h₂ 0 (List.mem_range.2 h₀)
  rw [hs]
  refine List.ne_nil_of_mem (a := 0) (List.mem_filter.2 ⟨List.mem_range.2 h₀, ?_⟩)
  cases e : (u.shape[0]?).bind (·.1) with
  | none => rfl
  | some r => rw [e] at this; exact absurd this (Nat.not_lt_zero r)

end

end Ern.ControlFlow
