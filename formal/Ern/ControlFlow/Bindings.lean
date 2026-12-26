import Ern.ControlFlow.Known

/-!
# The values of the names and their facts (B1.1.4, B3.6.1)

* `Keys`: the facts on the names hold of their values, and a value whose content has a duty has this fact;
* `resolved_sound`: an operand that the judgment resolves designates one named authority and one named place;
* `Keys.rebinds`, `Keys.giving`: the bindings of an edge.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The component of a value that a fact reads: 0 for a designation, `j + 1` for the designation `j` of an O2. -/
def LVal.comp : LVal → Nat → Option (Nat × Nat)
  | .desig a p, 0 => some (a, p)
  | .desigs l, j + 1 => l[j]?
  | _, _ => none

/-- The value of an operand, from those of the names. -/
def Opd.value (val : NKey → Option LVal) : Opd → Option LVal
  | .lit v => some v
  | .var x => val (nVar x)
  | .nth x i => match val (nVar x) with
    | some (.desigs l) => l[i]?.map fun t => .desig t.1 t.2
    | _ => none

/-- The values that the control gives to the names of its bindings. -/
def Gives (env : Env) (val : NKey → Option LVal) : Prop := (∀ x, val (nVar x) = env x) ∧ ∀ a p, val (nLit a p) = some (.desig a p)

theorem Gives.eval {env : Env} {val : NKey → Option LVal} (h : Gives env val) (o : Opd) : o.value val = o.eval env := by
  cases o <;> simp only [Opd.value, Opd.eval, h.1]
  rfl

/-- What a fact on a name says of the values `val` of the names (B3.6.1), on the identities that `ρ` names. -/
def Atom.Says (Γ : Decls) (K : Skel) (Θ : Contracts) (G : Rules) (ρ : Naming) (val : NKey → Option LVal) : Atom → Prop
  | .bound k => ∃ v, val k = some v
  | .right k j a => ∃ v x, val k = some v ∧ v.comp j = some x ∧ ρ.aut a = some x.1
  | .place k j p => ∃ v x, val k = some v ∧ v.comp j = some x ∧ ρ.plc Γ K p = some x.2
  | .fits k ts => ∃ vs, val k = some (.data vs) ∧ G.AllOf Θ ts vs
  | .oblig k i => ∃ o, val k = some (.data [o]) ∧ ρ.pin i = some o
  | _ => True

/-- The facts on the names, for the values `val` (B3.6.1). A fact whose absence can only cause a refusal needs only to be sound;
the duty of a content is announced as soon as the content has it, for the names `N` that the plan reads (B3.7.3). -/
structure Keys (Γ : Decls) (K : Skel) (Θ : Contracts) (G : Rules) (N : NKey → Prop) (ρ : Naming) (val : NKey → Option LVal)
    (t : Atom → Bool) : Prop where
  says : ∀ f, t f = true → f.Says Γ K Θ G ρ val
  owing : ∀ k τ v, N k → τ ∈ singles Γ K G → val k = some (.data [v]) → G.owes τ v = true → t (.owing k τ) = true

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {N : NKey → Prop} {ρ : Naming} {s : S3} {t : Atom → Bool}
  {val : NKey → Option LVal}

theorem Keys.bound (h : Keys Γ K Θ G N ρ val t) (k : NKey) (hf : t (.bound k) = true) : ∃ v, val k = some v := h.says _ hf
theorem Keys.right (h : Keys Γ K Θ G N ρ val t) (k : NKey) (j : Nat) (a : Ref) (hf : t (.right k j a) = true) :
    ∃ v x, val k = some v ∧ v.comp j = some x ∧ ρ.aut a = some x.1 := h.says _ hf
theorem Keys.place (h : Keys Γ K Θ G N ρ val t) (k : NKey) (j : Nat) (p : Ref) (hf : t (.place k j p) = true) :
    ∃ v x, val k = some v ∧ v.comp j = some x ∧ ρ.plc Γ K p = some x.2 := h.says _ hf
theorem Keys.fits (h : Keys Γ K Θ G N ρ val t) (k : NKey) (ts : List Nat) (hf : t (.fits k ts) = true) :
    ∃ vs, val k = some (.data vs) ∧ G.AllOf Θ ts vs := h.says _ hf
theorem Keys.oblig (h : Keys Γ K Θ G N ρ val t) (k : NKey) (i : Nat) (hf : t (.oblig k i) = true) :
    ∃ o, val k = some (.data [o]) ∧ ρ.pin i = some o := h.says _ hf

theorem Rules.validAll_allOf : ∀ {ts vs : List Nat}, validAll G ts vs = true → G.AllOf Θ ts vs
  | [], [], _ => trivial
  | t :: ts, v :: vs, h => by
    simp only [validAll, Bool.and_eq_true] at h
    exact ⟨.inl h.1, validAll_allOf h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- An operand designates the authority `a`. -/
theorem Keys.onRight (h : Keys Γ K Θ G N ρ val t) {o : Opd} {a : Ref} (hl : ∀ a p, val (nLit a p) = some (.desig a p))
    (ha : (onRight o a).True t) : ∃ i p, (o.value val).bind LVal.desig? = some (i, p) ∧ ρ.aut a = some i := by
  unfold Ern.ControlFlow.onRight compOf at ha
  cases o with
  | lit v => cases v with
    | desig i p =>
      obtain ⟨v, x, h₁, h₂, h₃⟩ := h.right _ _ _ (Query.true_fact.1 ha)
      rw [hl] at h₁; cases h₁; cases h₂; exact ⟨i, p, rfl, h₃⟩
    | _ => exact absurd ha Query.true_ff
  | var x =>
    obtain ⟨v, x, h₁, h₂, h₃⟩ := h.right _ _ _ (Query.true_fact.1 ha)
    cases v with
    | desig i p => cases h₂; exact ⟨i, p, by simp [Opd.value, h₁, LVal.desig?], h₃⟩
    | _ => cases h₂
  | nth x n =>
    obtain ⟨v, x, h₁, h₂, h₃⟩ := h.right _ _ _ (Query.true_fact.1 ha)
    cases v with
    | desigs l =>
      simp only [LVal.comp] at h₂
      exact ⟨x.1, x.2, by simp [Opd.value, h₁, h₂, LVal.desig?], h₃⟩
    | _ => cases h₂

theorem Keys.onPlace (h : Keys Γ K Θ G N ρ val t) {o : Opd} {p : Ref} (hl : ∀ a p, val (nLit a p) = some (.desig a p))
    (hp : (onPlace o p).True t) : ∃ i j, (o.value val).bind LVal.desig? = some (i, j) ∧ ρ.plc Γ K p = some j := by
  unfold Ern.ControlFlow.onPlace compOf at hp
  cases o with
  | lit v => cases v with
    | desig i p =>
      obtain ⟨v, x, h₁, h₂, h₃⟩ := h.place _ _ _ (Query.true_fact.1 hp)
      rw [hl] at h₁; cases h₁; cases h₂; exact ⟨i, p, rfl, h₃⟩
    | _ => exact absurd hp Query.true_ff
  | var x =>
    obtain ⟨v, x, h₁, h₂, h₃⟩ := h.place _ _ _ (Query.true_fact.1 hp)
    cases v with
    | desig i p => cases h₂; exact ⟨i, p, by simp [Opd.value, h₁, LVal.desig?], h₃⟩
    | _ => cases h₂
  | nth x n =>
    obtain ⟨v, x, h₁, h₂, h₃⟩ := h.place _ _ _ (Query.true_fact.1 hp)
    cases v with
    | desigs l =>
      simp only [LVal.comp] at h₂
      exact ⟨x.1, x.2, by simp [Opd.value, h₁, h₂, LVal.desig?], h₃⟩
    | _ => cases h₂

/-- What an operand designates, when the judgment resolves it: one named authority and one named place (B3.2.1). -/
structure Resolves (Γ : Decls) (K : Skel) (ρ : Naming) (env : Env) (t : Atom → Bool) (o : Opd) (a p : Ref) (i j : Nat) : Prop where
  eval : (o.eval env).bind LVal.desig? = some (i, j)
  aut : ρ.aut a = some i
  plc : ρ.plc Γ K p = some j
  right : ∀ a', (onRight o a').True t ↔ a' = a
  place : ∀ p', (onPlace o p').True t ↔ p' = p

theorem resolve_place (hn : Names Γ K Θ G ρ s) (h : Keys Γ K Θ G N ρ val t) {env : Env} (he : Gives env val) {o : Opd}
    (hp : (Query.ex (store Γ K) (onPlace o)).True t) : ∃ p i j, (o.eval env).bind LVal.desig? = some (i, j) ∧
      ρ.plc Γ K p = some j ∧ ∀ p', (onPlace o p').True t ↔ p' = p := by
  obtain ⟨p, -, hp⟩ := Query.true_ex.1 hp
  obtain ⟨i, j, h₁, h₂⟩ := h.onPlace he.2 hp
  refine ⟨p, i, j, he.eval o ▸ h₁, h₂, fun p' => ⟨fun h' => ?_, fun e => e ▸ hp⟩⟩
  obtain ⟨i', j', h₃, h₄⟩ := h.onPlace he.2 h'
  rw [h₁] at h₃; cases h₃; exact hn.plcInj h₄ h₂

theorem resolve_right (hn : Names Γ K Θ G ρ s) (h : Keys Γ K Θ G N ρ val t) {env : Env} (he : Gives env val) {o : Opd}
    (ha : (Query.ex (auths Γ K G) (onRight o)).True t) : ∃ a i j, (o.eval env).bind LVal.desig? = some (i, j) ∧
      ρ.aut a = some i ∧ ∀ a', (onRight o a').True t ↔ a' = a := by
  obtain ⟨a, -, ha⟩ := Query.true_ex.1 ha
  obtain ⟨i, j, h₁, h₂⟩ := h.onRight he.2 ha
  refine ⟨a, i, j, he.eval o ▸ h₁, h₂, fun a' => ⟨fun h' => ?_, fun e => e ▸ ha⟩⟩
  obtain ⟨i', j', h₃, h₄⟩ := h.onRight he.2 h'
  rw [h₁] at h₃; cases h₃; exact hn.autInj _ _ _ h₄ h₂

theorem resolved_sound (hn : Names Γ K Θ G ρ s) (h : Keys Γ K Θ G N ρ val t) {env : Env} (he : Gives env val) {o : Opd}
    (ho : ∀ c ∈ resolved Γ K G o, c.2.True t) : ∃ a p i j, Resolves Γ K ρ env t o a p i j := by
  obtain ⟨a, i, j, h₁, h₂, h₃⟩ := resolve_right hn h he (ho (.operand, _) List.mem_cons_self)
  obtain ⟨p, i', j', h₄, h₅, h₆⟩ := resolve_place hn h he (ho (.operand, _) (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [h₁] at h₄; cases h₄
  exact ⟨a, p, i, j, h₁, h₂, h₅, h₃, h₆⟩

variable {env : Env} {o : Opd} {a p : Ref} {i j : Nat}

theorem Resolves.forRight (h : Resolves Γ K ρ env t o a p i j) (hn : Names Γ K Θ G ρ s) {φ : Ref → Query} :
    (forRight Γ K G o φ).True t ↔ (φ a).True t := by
  simp only [Ern.ControlFlow.forRight, Query.true_all, Query.true_imp, h.right]
  exact ⟨fun h' => h' a (hn.autIn _ _ h.aut).1 rfl, fun h' _ _ e => e ▸ h'⟩

theorem Resolves.forPlace (h : Resolves Γ K ρ env t o a p i j) {φ : Ref → Query} :
    (forPlace Γ K o φ).True t ↔ (φ p).True t := by
  simp only [Ern.ControlFlow.forPlace, Query.true_all, Query.true_imp, h.place]
  exact ⟨fun h' => h' p (Naming.plc_store h.plc) rfl, fun h' _ _ e => e ▸ h'⟩

theorem Resolves.leafAll (h : Resolves Γ K ρ env t o a p i j) {φ : Ref → Query} :
    (leafAll Γ K o φ).True t ↔ ∀ l ∈ Γ.leaves K p, (φ l).True t := by
  unfold Ern.ControlFlow.leafAll; rw [h.forPlace, Query.true_all]

/-- The leaves that an operand covers are those of its place. -/
theorem Resolves.covers (h : Resolves Γ K ρ env t o a p i j) {l : Ref} : (covers Γ K o l).True t ↔ Γ.Part K l p := by
  simp only [Ern.ControlFlow.covers, Query.true_ex, h.place]
  exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun hq => ⟨p, hq, rfl⟩⟩

/-! ## What an effect establishes (B3.6.3) -/

/-- The list `l` of an effect establishes the fact `f`. -/
def Gains (l : List (Atom × Query)) (t : Atom → Bool) (f : Atom) : Prop := ∃ g ∈ l, g.1 = f ∧ g.2.True t

section
variable {f : Atom} {l l' : List (Atom × Query)}

@[simp] theorem gains_nil : ¬ Gains [] t f := nofun
@[simp] theorem gains_cons {g : Atom × Query} : Gains (g :: l) t f ↔ (g.1 = f ∧ g.2.True t) ∨ Gains l t f := by
  simp [Gains]
@[simp] theorem gains_append : Gains (l ++ l') t f ↔ Gains l t f ∨ Gains l' t f := by
  simp [Gains, or_and_right, exists_or]
@[simp] theorem gains_map {A : Type} {xs : List A} {φ : A → Atom × Query} :
    Gains (xs.map φ) t f ↔ ∃ x ∈ xs, (φ x).1 = f ∧ (φ x).2.True t := by
  simp only [Gains, List.mem_map]
  exact ⟨fun ⟨_, ⟨x, h, e⟩, h'⟩ => ⟨x, h, e ▸ h'⟩, fun ⟨x, h, h'⟩ => ⟨_, ⟨x, h, rfl⟩, h'⟩⟩
@[simp] theorem gains_flatMap {A : Type} {xs : List A} {φ : A → List (Atom × Query)} :
    Gains (xs.flatMap φ) t f ↔ ∃ x ∈ xs, Gains (φ x) t f := by
  simp only [Gains, List.mem_flatMap]
  exact ⟨fun ⟨g, ⟨x, h, h'⟩, h''⟩ => ⟨x, h, g, h', h''⟩, fun ⟨x, h, g, h', h''⟩ => ⟨g, ⟨x, h, h'⟩, h''⟩⟩

theorem Eff.tick_gains {E : Eff} : E.tick t f = true ↔ (t f = true ∧ (E.keep f).True t) ∨ Gains E.gain t f := Eff.tick_iff

theorem Eff.tick_also {E E' : Eff} : (E.also E').tick t f = true ↔
    (t f = true ∧ (E.keep f).True t ∧ (E'.keep f).True t) ∨ Gains E.gain t f ∨ Gains E'.gain t f := by
  rw [tick_gains]; simp only [Eff.also, Query.true_and, gains_append]

theorem Eff.tick_none : (({} : Eff).tick t) = t := by
  funext f; refine Bool.eq_iff_iff.2 ?_; rw [tick_gains]; simp

/-- The announcement of a result, and an effect on the roles that it is announced with. -/
theorem Eff.tick_giving_also {x : Option Nat} {g : NKey → List (Atom × Query)} {E E' : Eff} :
    (E.also (giving x g E')).tick t = (giving x g (E.also E')).tick t := by
  funext f
  refine Bool.eq_iff_iff.2 ?_
  cases x with
  | none => rfl
  | some x =>
    simp only [giving, tick_also]
    simp only [Eff.also, forget, Query.true_and, gains_append, gains_nil, false_or, and_left_comm, or_left_comm]

end

/-! ## Bindings (B1.1.4, B1.2, B2.2.1, B2.7.1) -/

theorem Atom.Says.congr {val' : NKey → Option LVal} {f : Atom} (h : ∀ k, f.key = some k → val' k = val k)
    (hf : f.Says Γ K Θ G ρ val) : f.Says Γ K Θ G ρ val' := by
  cases f <;> first | trivial | (simp only [Atom.Says] at hf ⊢; rw [h _ rfl]; exact hf)

/-- The facts `l` on the name `k` hold of the value `v`, and announce the duty of its content. -/
structure Tells (Γ : Decls) (K : Skel) (Θ : Contracts) (G : Rules) (ρ : Naming) (t : Atom → Bool) (k : NKey) (v : Option LVal)
    (l : List (Atom × Query)) : Prop where
  key : ∀ g ∈ l, g.1.key = some k
  says : ∀ f, Gains l t f → f.Says Γ K Θ G ρ fun _ => v
  owing : ∀ τ w, τ ∈ singles Γ K G → v = some (.data [w]) → G.owes τ w = true → Gains l t (.owing k τ)

/-- The names that an operand reads for the duty of its content are among those of the plan. -/
def Opd.In (N : NKey → Prop) : Opd → Prop
  | .var x => N (nVar x)
  | _ => True

theorem Keys.owingAt (h : Keys Γ K Θ G N ρ val t) {o : Opd} (hN : o.In N) {τ w : Nat} (hτ : τ ∈ singles Γ K G)
    (hv : o.value val = some (.data [w])) (ho : G.owes τ w = true) : (owingAt G o τ).True t := by
  cases o with
  | lit v => cases hv; exact Query.true_when.2 ho
  | var x => exact Query.true_fact.2 (h.owing _ _ _ hN hτ hv ho)
  | nth x i =>
    simp only [Opd.value] at hv
    split at hv
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hv; cases h
    · cases hv

theorem Keys.boundAt (h : Keys Γ K Θ G N ρ val t) {o : Opd} (ho : (boundAt Γ K G o).True t) : ∃ v, o.value val = some v := by
  cases o with
  | lit v => exact ⟨v, rfl⟩
  | var x => exact h.bound _ (Query.true_fact.1 ho)
  | nth x i =>
    obtain ⟨a, -, ha⟩ := Query.true_ex.1 ho
    obtain ⟨v, y, h₁, h₂, -⟩ := h.right _ _ _ (Query.true_fact.1 ha)
    cases v with
    | desigs l => simp only [LVal.comp] at h₂; exact ⟨.desig y.1 y.2, by simp [Opd.value, h₁, h₂]⟩
    | _ => cases h₂

theorem Keys.fitsAt (h : Keys Γ K Θ G N ρ val t) {o : Opd} {ts : List Nat} (ho : (fitsAt G o ts).True t) :
    ∃ vs, o.value val = some (.data vs) ∧ G.AllOf Θ ts vs := by
  unfold Ern.ControlFlow.fitsAt at ho
  split at ho
  · exact ⟨_, rfl, Rules.validAll_allOf (Query.true_when.1 ho)⟩
  · exact h.fits _ _ (Query.true_fact.1 ho)
  · exact absurd ho Query.true_ff

theorem comp_desig {v : LVal} {i p : Nat} (h : v.desig? = some (i, p)) : v.comp 0 = some (i, p) := by
  cases v <;> cases h; rfl

/-- The facts that a name takes from an operand hold of its value. -/
theorem Keys.tells_opd (h : Keys Γ K Θ G N ρ val t) (hl : ∀ a p, val (nLit a p) = some (.desig a p)) (k : NKey) {o : Opd}
    (hN : o.In N) : Tells Γ K Θ G ρ t k (o.value val) (fromOpd Γ K G k o) where
  key g hg := by
    simp only [fromOpd, List.mem_cons, List.mem_append, List.mem_map] at hg
    rcases hg with (((((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | hg) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | hg <;> first | rfl | skip
    · cases o with
      | var x =>
        simp only [List.mem_flatMap, List.mem_append, List.mem_map] at hg
        obtain ⟨_, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := hg <;> rfl
      | _ => cases hg
    · cases o with
      | var x => obtain ⟨_, -, rfl⟩ := List.mem_map.1 hg; rfl
      | _ => cases hg
  says f hf := by
    simp only [fromOpd, gains_cons, gains_append, gains_map] at hf
    rcases hf with (((((⟨rfl, hf⟩ | ⟨a, -, rfl, hf⟩) | ⟨p, -, rfl, hf⟩) | hf) | ⟨ts, -, rfl, hf⟩) | ⟨_, -, rfl, hf⟩) | hf
    · exact h.boundAt hf
    · obtain ⟨i, p, h₁, h₂⟩ := h.onRight hl hf
      obtain ⟨v, h₁, h₃⟩ := Option.bind_eq_some_iff.1 h₁
      exact ⟨v, _, h₁, comp_desig h₃, h₂⟩
    · obtain ⟨i, p, h₁, h₂⟩ := h.onPlace hl hf
      obtain ⟨v, h₁, h₃⟩ := Option.bind_eq_some_iff.1 h₁
      exact ⟨v, _, h₁, comp_desig h₃, h₂⟩
    · cases o with
      | var x =>
        simp only [gains_flatMap, gains_append, gains_map] at hf
        obtain ⟨j, -, ⟨a, -, rfl, hf⟩ | ⟨p, -, rfl, hf⟩⟩ := hf
        · exact h.right _ _ _ (Query.true_fact.1 hf)
        · exact h.place _ _ _ (Query.true_fact.1 hf)
      | _ => exact absurd hf gains_nil
    · exact h.fitsAt hf
    · trivial
    · cases o with
      | var x => obtain ⟨i, -, rfl, hf'⟩ := gains_map.1 hf; exact h.oblig _ _ (Query.true_fact.1 hf')
      | _ => exact absurd hf gains_nil
  owing τ w hτ hv ho := by
    simp only [fromOpd, gains_cons, gains_append, gains_map]
    exact .inl (.inr ⟨τ, hτ, rfl, h.owingAt hN hτ hv ho⟩)

/-- The facts that a name takes from another one hold of its value. -/
theorem Keys.tells_key (h : Keys Γ K Θ G N ρ val t) (k : NKey) {k' : NKey} (hN : N k') :
    Tells Γ K Θ G ρ t k (val k') (fromKey Γ K G k k') where
  key g hg := by
    simp only [fromKey, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hg
    rcases hg with (((rfl | ⟨_, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> rfl
  says f hf := by
    simp only [fromKey, gains_cons, gains_append, gains_map, gains_flatMap, Query.true_fact] at hf
    rcases hf with (((⟨rfl, hf⟩ | ⟨_, -, ⟨_, -, rfl, hf⟩ | ⟨_, -, rfl, hf⟩⟩) | ⟨_, -, rfl, hf⟩) | ⟨_, -, rfl, hf⟩) | ⟨_, -, rfl, hf⟩
    all_goals first | exact h.says _ hf | trivial
  owing τ w hτ hv ho := by
    simp only [fromKey, gains_cons, gains_append, gains_map, Query.true_fact]
    exact .inl (.inr ⟨τ, hτ, rfl, h.owing _ _ _ hN hτ hv ho⟩)

/-- The value that a binding gives. -/
def Origin.value (val : NKey → Option LVal) : Origin → Option LVal
  | .none => .none
  | .opd o => o.value val
  | .key k => val k

/-- What a binding reads is among the names of the plan. -/
def Origin.In (N : NKey → Prop) : Origin → Prop
  | .none => True
  | .opd o => o.In N
  | .key k => N k

/-- The values after the bindings `l`, done at once. -/
def rebound (val : NKey → Option LVal) (l : List (NKey × Origin)) (k : NKey) : Option LVal :=
  match pick (lasts l) k with
  | some o => o.value val
  | none => val k

section
variable {κ A : Type} [DecidableEq κ]

theorem lasts_sub : ∀ {l : List (κ × A)} {p : κ × A}, p ∈ lasts l → p ∈ l
  | q :: l, p, h => by
    unfold lasts at h
    split at h
    · exact List.mem_cons_of_mem _ (lasts_sub h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lasts_sub h)

theorem pick_lasts : ∀ {l : List (κ × A)} {p : κ × A}, p ∈ lasts l → pick (lasts l) p.1 = some p.2
  | q :: l, p, h => by
    unfold lasts at h ⊢
    split at h
    · rename_i hq; rw [ite_eq_left hq]; exact pick_lasts h
    · rename_i hq
      rw [ite_eq_right hq]
      rcases List.mem_cons.1 h with rfl | h
      · simp [pick]
      · have : q.1 ≠ p.1 := fun e => hq (List.any_eq_true.2 ⟨p, lasts_sub h, by simp [e]⟩)
        have ih := pick_lasts h
        unfold pick at ih ⊢
        rw [List.find?_cons, decide_eq_false this]; exact ih

theorem lasts_key : ∀ {l : List (κ × A)} {k : κ}, k ∈ l.map (·.1) → ∃ p ∈ lasts l, p.1 = k
  | q :: l, k, h => by
    unfold lasts
    split
    · rename_i hq
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨p, hp, e⟩ := List.any_eq_true.1 hq
        exact lasts_key (List.mem_map.2 ⟨p, hp, of_decide_eq_true e⟩)
      · exact lasts_key h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨q, List.mem_cons_self, rfl⟩
      · obtain ⟨p, hp, e⟩ := lasts_key h; exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem pick_none {l : List (κ × A)} {k : κ} (h : k ∉ l.map (·.1)) : pick l k = none := by
  cases hp : pick l k with
  | none => rfl
  | some a => exact absurd (List.mem_map.2 ⟨_, pick_mem hp, rfl⟩) h

theorem pick_lasts_none {l : List (κ × A)} {k : κ} (h : k ∉ l.map (·.1)) : pick (lasts l) k = none :=
  pick_none fun hk => h (by obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; exact List.mem_map.2 ⟨p, lasts_sub hp, e⟩)

end

/-- Bindings change no fact on the roles. -/
theorem tick_rebinds {l : List (NKey × Origin)} {f : Atom} (hf : f.key = none)
    (hg : ∀ p ∈ l, ∀ g ∈ (match p.2 with | .none => [] | .opd o => fromOpd Γ K G p.1 o | .key k => fromKey Γ K G p.1 k),
      g.1.key ≠ none) : (rebinds Γ K G l).tick t f = t f := by
  refine Bool.eq_iff_iff.2 ?_
  rw [Eff.tick_gains]
  simp only [rebinds, hf, Option.any_none, Query.true_when, and_true, gains_flatMap]
  refine or_iff_left ?_
  rintro ⟨p, hp, g, hg', e, -⟩
  exact hg p (lasts_sub hp) g hg' (by rw [e, hf])

/-- The facts after bindings hold of the values after them (B1.1.4, B3.6.3). -/
theorem Keys.rebinds (h : Keys Γ K Θ G N ρ val t) (hl : ∀ a p, val (nLit a p) = some (.desig a p)) {l : List (NKey × Origin)}
    (hN : ∀ p ∈ l, p.2.In N) : Keys Γ K Θ G N ρ (rebound val l) ((rebinds Γ K G l).tick t) ∧
      ∀ f, f.key = none → (rebinds Γ K G l).tick t f = t f := by
  have tell : ∀ p ∈ l, Tells Γ K Θ G ρ t p.1 (p.2.value val)
      (match p.2 with | .none => [] | .opd o => fromOpd Γ K G p.1 o | .key k => fromKey Γ K G p.1 k) := by
    rintro ⟨k, o⟩ hp
    cases o with
    | none => exact ⟨nofun, fun f hf => absurd hf gains_nil, fun _ _ _ hv => nomatch hv⟩
    | opd o => exact h.tells_opd hl k (hN _ hp)
    | key k' => exact h.tells_key k (hN _ hp)
  have same : ∀ {k}, k ∉ l.map (·.1) → rebound val l k = val k := fun hk => by unfold rebound; rw [pick_lasts_none hk]
  refine ⟨⟨fun f hf => ?_, fun k τ w hk hτ hv ho => ?_⟩, fun f hf => tick_rebinds hf fun p hp g hg => by rw [(tell p hp).key g hg]; nofun⟩
  · rw [Eff.tick_gains] at hf
    simp only [Ern.ControlFlow.rebinds, gains_flatMap, Query.true_when] at hf
    rcases hf with ⟨hf, hk⟩ | ⟨p, hp, hf⟩
    · refine (h.says f hf).congr fun k e => same fun hm => ?_
      rw [e] at hk; simp [hm] at hk
    · have ht := tell p (lasts_sub hp)
      refine (ht.says f hf).congr fun k e => ?_
      obtain ⟨g, hg, rfl, -⟩ := hf
      rw [ht.key g hg] at e; cases e
      unfold rebound; rw [pick_lasts hp]
  · rw [Eff.tick_gains]
    simp only [Ern.ControlFlow.rebinds, gains_flatMap, Query.true_when]
    by_cases hm : k ∈ l.map (·.1)
    · obtain ⟨p, hp, rfl⟩ := lasts_key hm
      unfold rebound at hv; rw [pick_lasts hp] at hv
      exact .inr ⟨p, hp, (tell p (lasts_sub hp)).owing τ w hτ hv ho⟩
    · rw [same hm] at hv
      exact .inl ⟨h.owing _ _ _ hk hτ hv ho, by simp [Atom.key, hm]⟩

/-- The value of a name replaced. -/
def given' (val : NKey → Option LVal) (x : Option Nat) (v : Option LVal) (k : NKey) : Option LVal :=
  if ∃ n, x = some n ∧ k = nVar n then v else val k

/-- The facts after the announcement of a result hold with it (B1.2, B3.6.3), if those of the announced effect of the operation
hold without it. -/
theorem Keys.giving {E : Eff} {x : Option Nat} {g : NKey → List (Atom × Query)} {v : Option LVal}
    (h : Keys Γ K Θ G N ρ val (E.tick t)) (hE : ∀ e ∈ E.gain, e.1.key = none)
    (hg : ∀ n, x = some n → Tells Γ K Θ G ρ t (nVar n) v (g (nVar n))) :
    Keys Γ K Θ G N ρ (given' val x v) ((giving x g E).tick t) := by
  cases x with
  | none => exact ⟨fun f hf => (h.says f hf).congr fun k _ => by simp [given'], fun k τ w hk hτ hv ho =>
      h.owing k τ w hk hτ (by simpa [given'] using hv) ho⟩
  | some n =>
    have ht := hg n rfl
    refine ⟨fun f hf => ?_, fun k τ w hk hτ hv ho => ?_⟩
    · simp only [Ern.ControlFlow.giving, Eff.tick_also, forget, gains_nil, false_or, gains_append, Query.true_when] at hf
      rcases hf with ⟨hf, hk, hE'⟩ | hf | hf
      · refine (h.says f (Eff.tick_gains.2 (.inl ⟨hf, hE'⟩))).congr fun k e => ?_
        have : k ≠ nVar n := fun e' => by rw [e, e'] at hk; simp at hk
        simp [given', this]
      · refine (ht.says f hf).congr fun k e => ?_
        obtain ⟨g, hg, rfl, -⟩ := hf
        rw [ht.key g hg] at e; cases e; simp [given']
      · obtain ⟨e, he, rfl, he'⟩ := hf
        exact (h.says _ (Eff.tick_gains.2 (.inr ⟨e, he, rfl, he'⟩))).congr fun k e' => by rw [hE e he] at e'; cases e'
    · simp only [Ern.ControlFlow.giving, Eff.tick_also, forget, gains_nil, false_or, gains_append, Query.true_when]
      by_cases hkn : k = nVar n
      · subst hkn
        exact .inr (.inl (ht.owing τ w hτ (by simpa [given'] using hv) ho))
      · have := Eff.tick_gains.1 (h.owing k τ w hk hτ (by simpa [given', hkn] using hv) ho)
        rcases this with ⟨h₁, h₂⟩ | h₁
        · exact .inl ⟨h₁, by simp [Atom.key, hkn], h₂⟩
        · exact .inr (.inr h₁)

/-- The announcement of a result changes no fact on the roles. -/
theorem tick_giving {E : Eff} {x : Option Nat} {g : NKey → List (Atom × Query)} (hg : ∀ n, ∀ e ∈ g (nVar n), e.1.key ≠ none)
    {f : Atom} (hf : f.key = none) : (giving x g E).tick t f = E.tick t f := by
  cases x with
  | none => rfl
  | some n =>
    refine Bool.eq_iff_iff.2 ?_
    rw [Ern.ControlFlow.giving, Eff.tick_also, Eff.tick_gains]
    simp only [forget, gains_nil, false_or, gains_append, Query.true_when, hf, Option.any_none, true_and]
    refine or_congr Iff.rfl (or_iff_right ?_)
    rintro ⟨e, he, rfl, -⟩; exact hg n e he hf

end
end Ern.ControlFlow
