import Ern.ControlFlow.Finite

/-!
# The flow is finite and the designation is total (B3.1.1, B3.5.2)

* `Sym.Le`: the names, the ranks and the lists of a symbolic state stay below a bound;
* `flow_finite`: the vertices of the flow are finitely many;
* `designate_total`: with enough fuel, `designate` returns a plan or a formation error.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Ordered lists -/

section
variable {K A B : Type} {lt : K → K → Bool}

theorem foldl_pres {Q : B → Prop} {f : B → A → B} : ∀ {l : List A} {b : B}, (∀ b, ∀ a ∈ l, Q b → Q (f b a)) → Q b →
    Q (l.foldl f b)
  | [], _, _, h => h
  | a :: l, _, hf, h => foldl_pres (l := l) (fun b a' ha => hf b a' (List.mem_cons_of_mem _ ha)) (hf _ a (List.mem_cons_self ..) h)

/-- A list of values with their keys, in the order of the keys, whose entries satisfy `S` and `T`. -/
def Keyed (lt : K → K → Bool) (S : K → Prop) (T : A → Prop) (l : List (K × A)) : Prop :=
  l.Pairwise (fun a b => lt a.1 b.1 = true) ∧ ∀ p ∈ l, S p.1 ∧ T p.2

/-- An ordered list of elements that satisfy `S`. -/
def Listed (lt : K → K → Bool) (S : K → Prop) (l : List K) : Prop := l.Pairwise (fun a b => lt a b = true) ∧ ∀ x ∈ l, S x

variable {S : K → Prop} {T : A → Prop}

theorem Keyed.nil : Keyed lt S T [] := ⟨.nil, fun _ h => (List.not_mem_nil h).elim⟩
theorem Listed.nil : Listed lt S [] := ⟨.nil, fun _ h => (List.not_mem_nil h).elim⟩

theorem Keyed.filter {l : List (K × A)} (h : Keyed lt S T l) (q : K × A → Bool) : Keyed lt S T (l.filter q) :=
  ⟨h.1.sublist List.filter_sublist, fun p hp => h.2 p (List.mem_filter.1 hp).1⟩

theorem Listed.filter {l : List K} (h : Listed lt S l) (q : K → Bool) : Listed lt S (l.filter q) :=
  ⟨h.1.sublist List.filter_sublist, fun p hp => h.2 p (List.mem_filter.1 hp).1⟩

theorem Keyed.map {T' : B → Prop} {l : List (K × A)} (h : Keyed lt S T l) {f : K × A → K × B} (hk : ∀ p, (f p).1 = p.1)
    (hf : ∀ p, S p.1 → T p.2 → T' (f p).2) : Keyed lt S T' (l.map f) := by
  refine ⟨List.pairwise_map.2 (h.1.imp fun {a b} hab => by rw [hk, hk]; exact hab), fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := h.2 q hq
  exact ⟨hk q ▸ this.1, hf q this.1 this.2⟩

variable [DecidableEq K]

theorem mem_upd {k : K} {a : A} {p : K × A} : ∀ {l : List (K × A)}, p ∈ upd lt k a l → p = (k, a) ∨ p ∈ l
  | [], h => .inl (List.mem_singleton.1 h)
  | q :: l, h => by
    simp only [upd] at h
    split at h
    · exact (List.mem_cons.1 h).imp id (List.mem_cons_of_mem _)
    · split at h
      · exact List.mem_cons.1 h
      · exact (List.mem_cons.1 h).elim (fun e => .inr (e ▸ List.mem_cons_self ..)) fun h =>
          (mem_upd h).imp id (List.mem_cons_of_mem _)

theorem Keyed.upd (hs : Strict lt) {k : K} {a : A} (hk : S k) (ha : T a) : ∀ {l : List (K × A)}, Keyed lt S T l →
    Keyed lt S T (upd lt k a l)
  | [], _ => ⟨List.pairwise_singleton _ _, fun p hp => by rw [List.mem_singleton.1 hp]; exact ⟨hk, ha⟩⟩
  | q :: l, h => by
    have hm : ∀ p ∈ Ern.ControlFlow.upd lt k a (q :: l), S p.1 ∧ T p.2 := fun p hp => (mem_upd hp).elim (fun e => e ▸ ⟨hk, ha⟩) (h.2 p)
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h.1
    refine ⟨?_, hm⟩
    simp only [Ern.ControlFlow.upd]
    split
    · rename_i e; exact List.pairwise_cons.2 ⟨fun p hp => by have := h₁ p hp; rw [← e] at this; exact this, h₂⟩
    · rename_i hne
      split
      · rename_i hlt
        exact List.pairwise_cons.2 ⟨fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hlt) fun hp =>
          hs.trans hlt (h₁ p hp), h.1⟩
      · rename_i hlt
        refine List.pairwise_cons.2 ⟨fun p hp => (mem_upd hp).elim (fun e => ?_) (h₁ p),
          (Keyed.upd hs hk ha ⟨h₂, fun p hp => h.2 p (List.mem_cons_of_mem _ hp)⟩).1⟩
        rw [e]; exact (hs.total hne).resolve_left hlt

theorem mem_ins {k x : K} : ∀ {l : List K}, x ∈ ins lt k l → x = k ∨ x ∈ l
  | [], h => .inl (List.mem_singleton.1 h)
  | y :: l, h => by
    simp only [ins] at h
    split at h
    · exact .inr h
    · split at h
      · exact List.mem_cons.1 h
      · exact (List.mem_cons.1 h).elim (fun e => .inr (e ▸ List.mem_cons_self ..)) fun h =>
          (mem_ins h).imp id (List.mem_cons_of_mem _)

theorem Listed.ins (hs : Strict lt) {k : K} (hk : S k) : ∀ {l : List K}, Listed lt S l → Listed lt S (ins lt k l)
  | [], _ => ⟨List.pairwise_singleton _ _, fun p hp => by rw [List.mem_singleton.1 hp]; exact hk⟩
  | y :: l, h => by
    have hm : ∀ p ∈ Ern.ControlFlow.ins lt k (y :: l), S p := fun p hp => (mem_ins hp).elim (fun e => e ▸ hk) (h.2 p)
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h.1
    refine ⟨?_, hm⟩
    simp only [Ern.ControlFlow.ins]
    split
    · exact h.1
    · rename_i hne
      split
      · rename_i hlt
        exact List.pairwise_cons.2 ⟨fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hlt) fun hp =>
          hs.trans hlt (h₁ p hp), h.1⟩
      · rename_i hlt
        refine List.pairwise_cons.2 ⟨fun p hp => (mem_ins hp).elim (fun e => ?_) (h₁ p),
          (Listed.ins hs hk ⟨h₂, fun p hp => h.2 p (List.mem_cons_of_mem _ hp)⟩).1⟩
        rw [e]; exact (hs.total hne).resolve_left hlt

omit [DecidableEq K] in
theorem Keyed.bounded (hs : Strict lt) (hS : Bounded S) (hT : Bounded T) : Bounded (Keyed lt S T) :=
  (Bounded.nodup (hS.image₂ hT Prod.mk)).mono fun _ h =>
    ⟨h.1.imp (fun {a b} hab e => by rw [e, hs.irrefl] at hab; cases hab), fun p hp => ⟨p.1, p.2, (h.2 p hp).1, (h.2 p hp).2, rfl⟩⟩

omit [DecidableEq K] in
theorem Listed.bounded (hs : Strict lt) (hS : Bounded S) : Bounded (Listed lt S) :=
  (Bounded.nodup hS).mono fun _ h => ⟨h.1.imp (fun {a b} hab e => by rw [e, hs.irrefl] at hab; cases hab), h.2⟩

theorem pick_all {l : List (K × A)} (h : Keyed lt S T l) {k : K} {a : A} (hp : pick l k = some a) : T a :=
  (h.2 _ (pick_mem hp)).2

end

/-! ## The orders of the names -/

theorem Ref.lt_strict : Strict Ref.lt where
  irrefl a := by simp [Ref.lt]
  trans {a b c} h₁ h₂ := by
    obtain ⟨i, j, o⟩ := a; obtain ⟨i', j', o'⟩ := b; obtain ⟨i'', j'', o''⟩ := c
    cases o <;> cases o' <;> cases o'' <;> simp [Ref.lt] at * <;> omega
  total {a b} h := by
    obtain ⟨i, j, o⟩ := a; obtain ⟨i', j', o'⟩ := b
    cases o <;> cases o' <;> simp [Ref.lt] at * <;> omega

theorem NKey.lt_strict : Strict NKey.lt where
  irrefl a := by simp [NKey.lt]
  trans {a b c} h₁ h₂ := by simp [NKey.lt] at *; omega
  total {a b} h := by
    obtain ⟨i, j, k⟩ := a; obtain ⟨i', j', k'⟩ := b
    simp [NKey.lt] at *; omega

theorem natLt_strict : Strict natLt where
  irrefl a := by simp [natLt]
  trans {a b c} h₁ h₂ := by simp [natLt] at *; omega
  total {a b} h := by simp [natLt]; omega

theorem pairLt_strict : Strict pairLt where
  irrefl a := by simp [pairLt, Ref.lt_strict.irrefl]
  trans {a b c} h₁ h₂ := by
    simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
    rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact .inl (Ref.lt_strict.trans h₁ h₂)
    · exact .inl (e₂ ▸ h₁)
    · exact .inl (e₁ ▸ h₂)
    · exact .inr ⟨e₁.trans e₂, Ref.lt_strict.trans h₁ h₂⟩
  total {a b} h := by
    simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h₁ : a.1 = b.1
    · have h₂ : a.2 ≠ b.2 := fun e => h (Prod.ext h₁ e)
      exact (Ref.lt_strict.total h₂).imp (fun h => .inr ⟨h₁, h⟩) fun h => .inr ⟨h₁.symm, h⟩
    · exact (Ref.lt_strict.total h₁).imp .inl .inl

/-! ## Bounded symbolic states -/

/-- The name uses numbers up to `N`. -/
def Ref.Le (N : Nat) (r : Ref) : Prop := r.site ≤ N ∧ r.ix ≤ N

def SVal.Le (N : Nat) : SVal → Prop
  | .other => True
  | .desig a p => a.Le N ∧ p.Le N
  | .desigs l => l.length ≤ N ∧ ∀ t ∈ l, t.1.Le N ∧ t.2.Le N

def SAuth.Le (N : Nat) (y : SAuth) : Prop :=
  (∀ r ∈ y.hold, r.Le N) ∧ (∀ r ∈ y.via, r.Le N) ∧ (∀ r ∈ y.org, r.Le N) ∧ y.foot.length ≤ N ∧ ∀ r ∈ y.foot, r.Le N

def Rank.Le (N : Nat) (k : Rank) : Prop := k.1 ≤ N ∧ k.2.1 ≤ N ∧ k.2.2.1 ≤ N + 1 ∧ k.2.2.2 ≤ N

def NKey.Le (N : Nat) (k : NKey) : Prop := k.1 ≤ N + 3 ∧ k.2.1 ≤ N ∧ k.2.2 ≤ N

/-- The state is in canonical order and uses numbers up to `N`. -/
structure Sym.Le (N : Nat) (s : Sym) : Prop where
  names : Keyed NKey.lt (NKey.Le N) (SVal.Le N) s.names
  rights : Keyed Ref.lt (Ref.Le N) (SAuth.Le N) s.rights
  occ : Keyed Ref.lt (Ref.Le N) (Rank.Le N) s.occ
  est : Listed Ref.lt (Ref.Le N) s.est
  deps : Listed pairLt (fun d => d.1.Le N ∧ d.2.Le N) s.deps
  stores : Keyed natLt (· ≤ N) (Ref.Le N) s.stores
  pins : Listed Ref.lt (Ref.Le N) s.pins

theorem Ref.le_bounded (N : Nat) : Bounded (Ref.Le N) :=
  (((Bounded.le N).image₂ (Bounded.le N) fun i j => (i, j)).image₂ Bounded.bool fun p o => (⟨p.1, p.2, o⟩ : Ref)).mono
    fun r h => ⟨(r.site, r.ix), r.old, ⟨_, _, h.1, h.2, rfl⟩, trivial, rfl⟩

theorem SVal.le_bounded (N : Nat) : Bounded (SVal.Le N) := by
  have hp := (Ref.le_bounded N).image₂ (Ref.le_bounded N) Prod.mk
  refine ((Bounded.of_mem [SVal.other]).or ((hp.image fun p => SVal.desig p.1 p.2).or ((hp.list N).image SVal.desigs))).mono
    fun v h => ?_
  cases v with
  | other => exact .inl (List.mem_singleton.2 rfl)
  | desig a p => exact .inr (.inl ⟨(a, p), ⟨a, p, h.1, h.2, rfl⟩, rfl⟩)
  | desigs l => exact .inr (.inr ⟨l, ⟨h.1, fun t ht => ⟨t.1, t.2, (h.2 t ht).1, (h.2 t ht).2, rfl⟩⟩, rfl⟩)

theorem SAuth.le_bounded (N : Nat) : Bounded (SAuth.Le N) := by
  have hr := Ref.le_bounded N
  refine (((hr.option.image₂ hr.option Prod.mk).image₂ hr.option Prod.mk).image₂ ((hr.list N).image₂ Bounded.bool Prod.mk)
    fun x y => (⟨x.1.1, x.1.2, x.2, y.1, y.2⟩ : SAuth)).mono fun y h => ?_
  exact ⟨((y.hold, y.via), y.org), (y.foot, y.on), ⟨_, _, ⟨_, _, h.1, h.2.1, rfl⟩, h.2.2.1, rfl⟩, ⟨_, _, h.2.2.2, trivial, rfl⟩, rfl⟩

theorem Rank.le_bounded (N : Nat) : Bounded (Rank.Le N) :=
  ((Bounded.le N).image₂ ((Bounded.le N).image₂ ((Bounded.le (N + 1)).image₂ (Bounded.le N) Prod.mk) Prod.mk) Prod.mk).mono
    fun k h => ⟨k.1, k.2, h.1, ⟨_, _, h.2.1, ⟨_, _, h.2.2.1, h.2.2.2, rfl⟩, rfl⟩, rfl⟩

theorem NKey.le_bounded (N : Nat) : Bounded (NKey.Le N) :=
  ((Bounded.le (N + 3)).image₂ ((Bounded.le N).image₂ (Bounded.le N) Prod.mk) Prod.mk).mono
    fun k h => ⟨k.1, k.2, h.1, ⟨_, _, h.2.1, h.2.2, rfl⟩, rfl⟩

theorem Sym.le_bounded (N : Nat) : Bounded (Sym.Le N) := by
  have hr := Ref.le_bounded N
  have h₁ := Keyed.bounded NKey.lt_strict (NKey.le_bounded N) (SVal.le_bounded N)
  have h₂ := Keyed.bounded Ref.lt_strict hr (SAuth.le_bounded N)
  have h₃ := Keyed.bounded Ref.lt_strict hr (Rank.le_bounded N)
  have h₄ := Listed.bounded Ref.lt_strict hr
  have h₅ := Listed.bounded pairLt_strict ((hr.image₂ hr Prod.mk).mono (S := fun d => d.1.Le N ∧ d.2.Le N)
    fun d h => ⟨d.1, d.2, h.1, h.2, rfl⟩)
  have h₆ := Keyed.bounded natLt_strict (Bounded.le N) hr
  refine (((h₁.image₂ h₂ Prod.mk).image₂ (h₃.image₂ h₄ Prod.mk) Prod.mk).image₂ ((h₅.image₂ h₆ Prod.mk).image₂ h₄ Prod.mk)
    fun x y => (⟨x.1.1, x.1.2, x.2.1, x.2.2, y.1.1, y.1.2, y.2⟩ : Sym)).mono fun s h => ?_
  exact ⟨((s.names, s.rights), (s.occ, s.est)), ((s.deps, s.stores), s.pins),
    ⟨_, _, ⟨_, _, h.names, h.rights, rfl⟩, ⟨_, _, h.occ, h.est, rfl⟩, rfl⟩,
    ⟨_, _, ⟨_, _, h.deps, h.stores, rfl⟩, h.pins, rfl⟩, rfl⟩

/-! ## The numbers of a plan -/

/-- The numbers that a plan and the declarations use at the positions of the plan stay below `N`. -/
structure Cap (Γ : Decls) (P : Skel) (N : Nat) : Prop where
  one : 1 ≤ N
  size : P.size ≤ N
  shape : ∀ i, (Γ.shape P i).length ≤ N
  common : ∀ i < P.size, (Γ.common i).length ≤ N
  out : ∀ {i h x a b}, P.sub i = some (.op h (some x) a b) → x ≤ N
  split : ∀ {i d rs x a b}, P.sub i = some (.op (.split d rs) x a b) → rs.length ≤ N ∧ ∀ r ∈ rs, r.length ≤ N
  block : ∀ {i ℓ x p}, P.sub i = some (.block ℓ (some x) p) → x ≤ N
  intro : ∀ {i x o}, P.sub i = some (.intro x o) → x ≤ N
  prep : ∀ {i a p}, P.sub i = some (.register a p) → ∀ q ∈ a.prep, q.1 ≤ N
  parts : ∀ {i d u}, P.declAt i = some d → d.unit = some u → ∀ q ∈ u.parts, q.1 ≤ N ∧ q.2 ≤ N
  entry : Γ.entry.canon.Le N

section
variable {N : Nat}

theorem SVal.Le.map {f g : Ref → Ref} (hf : ∀ r, r.Le N → (f r).Le N) (hg : ∀ r, r.Le N → (g r).Le N) (v : SVal) :
    v.Le N → SVal.Le N (match v with
      | .desig a q => .desig (f a) (g q)
      | .desigs l => .desigs (l.map fun t => (f t.1, g t.2))
      | .other => .other) := by
  intro h
  cases v with
  | other => trivial
  | desig a p => exact ⟨hf _ h.1, hg _ h.2⟩
  | desigs l =>
    refine ⟨by rw [List.length_map]; exact h.1, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨hf _ (h.2 u hu).1, hg _ (h.2 u hu).2⟩

theorem opt_map {f : Ref → Ref} (hf : ∀ r, r.Le N → (f r).Le N) {o : Option Ref} (h : ∀ r ∈ o, r.Le N) :
    ∀ r ∈ o.map f, r.Le N := fun r hr => by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact hf u (h u hu)

theorem list_map {f : Ref → Ref} (hf : ∀ r, r.Le N → (f r).Le N) {l : List Ref} (h : l.length ≤ N ∧ ∀ r ∈ l, r.Le N) :
    (l.map f).length ≤ N ∧ ∀ r ∈ l.map f, r.Le N :=
  ⟨by rw [List.length_map]; exact h.1, fun r hr => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr; exact hf u (h.2 u hu)⟩

namespace Sym.Le

theorem rename {f g : Ref → Ref} (hf : ∀ r, r.Le N → (f r).Le N) (hg : ∀ r, r.Le N → (g r).Le N) {s : Sym} (h : s.Le N) :
    (s.rename f g).Le N where
  names := h.names.map (fun _ => rfl) fun p _ hp => SVal.Le.map hf hg p.2 hp
  rights := foldl_pres (fun l p hp hl => by
    have := h.rights.2 p hp
    refine hl.upd Ref.lt_strict (hf _ this.1) ?_
    have hy : SAuth.Le N { p.2 with hold := p.2.hold.map g, via := p.2.via.map f, org := p.2.org.map f, foot := p.2.foot.map g } :=
      ⟨opt_map hg this.2.1, opt_map hf this.2.2.1, opt_map hf this.2.2.2.1, list_map hg this.2.2.2.2⟩
    unfold Sym.merge
    split <;> exact hy) .nil
  occ := foldl_pres (fun l p hp hl => hl.upd Ref.lt_strict (hg _ (h.occ.2 p hp).1) (h.occ.2 p hp).2) .nil
  est := foldl_pres (fun l p hp hl => hl.ins Ref.lt_strict (hg _ (h.est.2 p hp))) .nil
  deps := foldl_pres (fun l p hp hl => hl.ins pairLt_strict ⟨hg _ (h.deps.2 p hp).1, hf _ (h.deps.2 p hp).2⟩) .nil
  stores := h.stores.map (fun _ => rfl) fun p _ hp => hg _ hp
  pins := foldl_pres (fun l p hp hl => hl.ins Ref.lt_strict (hg _ (h.pins.2 p hp))) .nil

theorem name {k : NKey} {v : Option SVal} (hk : k.Le N) (hv : ∀ x ∈ v, x.Le N) {s : Sym} (h : s.Le N) : (s.name k v).Le N := by
  cases v with
  | none => exact { h with names := h.names.filter _ }
  | some v => exact { h with names := h.names.upd NKey.lt_strict hk (hv v rfl) }

theorem unname {k : NKey} {s : Sym} (h : s.Le N) : (s.name k none).Le N := { h with names := h.names.filter _ }

theorem eval {s : Sym} (h : s.Le N) {o : Opd} : ∀ v ∈ s.eval o, v.Le N := by
  intro v hv
  cases o with
  | lit c =>
    cases c with
    | desig a p =>
      cases hv
      cases hk : pick s.names (nLit a p) with
      | none => trivial
      | some w => exact pick_all h.names hk
    | _ => cases hv; trivial
  | var x => exact pick_all h.names hv
  | nth x i =>
    simp only [Sym.eval, Option.mem_def] at hv
    split at hv
    · rename_i l hl
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact (pick_all h.names hl).2 t (List.mem_of_getElem? ht)
    · cases hv

theorem desig {s : Sym} (h : s.Le N) {o : Opd} {a p : Ref} (hd : s.desig o = some (a, p)) : a.Le N ∧ p.Le N := by
  unfold Sym.desig at hd
  split at hd
  · rename_i b q he
    cases hd
    exact h.eval _ he
  · cases hd

end Sym.Le

theorem Ref.Le.age {i : Nat} {r : Ref} (h : r.Le N) : (r.age i).Le N := by unfold Ref.age; split <;> exact h

variable {Γ : Decls} {P : Skel}

theorem above_le {p : Ref} (h : p.Le N) : ∀ q ∈ Γ.above P p, q.Le N := by
  suffices ∀ n {p : Ref}, p.Le N → ∀ q ∈ Decls.above.go Γ P n p, q.Le N from this _ h
  intro n
  induction n with
  | zero => intro p _ q hq; cases hq
  | succ n ih =>
    intro p h q hq
    simp only [Decls.above.go] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h
    · split at hq
      · rename_i r hr
        refine ih ?_ q hq
        have hlt := Decls.parent_lt hr
        have hs : r.site = p.site := by
          obtain ⟨j, -, hr⟩ := Option.bind_eq_some_iff.1 hr
          split at hr
          · cases hr; rfl
          · cases hr
        exact ⟨hs ▸ h.1, by have := h.2; omega⟩
      · cases hq

theorem Cap.places (hN : Cap Γ P N) {p q : Ref} (h : p.Le N) {f : Ref → Bool}
    (hq : q ∈ ((List.range (Γ.shape P p.site).length).map fun j => { p with ix := j }).filter f) : q.Le N := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hq).1
  exact ⟨h.1, Nat.le_trans (Nat.le_of_lt (List.mem_range.1 hj)) (hN.shape p.site)⟩

theorem Cap.leaves (hN : Cap Γ P N) {p : Ref} (h : p.Le N) : ∀ q ∈ Γ.leaves P p, q.Le N :=
  fun _ hq => hN.places h (List.mem_filter.1 hq).1

theorem over_le {p : Ref} (h : p.Le N) : ∀ q ∈ Γ.over P p, q.Le N :=
  fun q hq => above_le h q (List.mem_filter.1 hq).1

theorem Cap.meet (hN : Cap Γ P N) {p : Ref} (h : p.Le N) : ∀ q ∈ Γ.meet P p, q.Le N :=
  fun q hq => (List.mem_append.1 hq).elim (over_le h q) fun hq => hN.places h (List.mem_filter.1 hq).1

theorem Cap.moved (hN : Cap Γ P N) {src dst r : Ref} (hd : dst.Le N) (hr : r.Le N) : (Γ.moved P src dst r).Le N := by
  have go : ∀ n {r u : Ref}, Decls.corr.go Γ P src dst n r = some u → u.Le N := by
    intro n
    induction n with
    | zero => intro r u h; cases h
    | succ n ih =>
      intro r u h
      simp only [Decls.corr.go] at h
      split at h
      · cases h; exact hd
      · obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨q', hq', h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.1 h
        exact hN.places (ih hq') (List.mem_of_getElem? h)
  unfold Decls.moved
  split
  · cases h : Γ.corr P src dst r with
    | none => exact hr
    | some u => exact go _ h
  · exact hr

/-! ## The effects stay below the bound -/

theorem openAll_le {i : Nat} (hi : i ≤ N) {us : List Ref} (hu : ∀ u ∈ us, u.Le N) {s : Sym} (h : s.Le N) :
    (Decls.openAll i us s).Le N :=
  { h with occ := foldl_pres (fun l u hu' hl => by
      split
      · exact hl
      · have := hu u hu'
        exact hl.upd Ref.lt_strict this ⟨hi, Nat.zero_le _, Nat.succ_le_succ this.1, this.2⟩) h.occ }

theorem settle_le {p : Ref} {s : Sym} (h : s.Le N) : (Γ.settle P p s).Le N := { h with occ := h.occ.filter _ }

theorem ended_le {a : Ref} {s : Sym} (h : s.Le N) : (Decls.ended a s).Le N :=
  { h with rights := h.rights.map (fun p => by split <;> rfl) fun p _ hp => by split <;> exact hp }

theorem erase_le {q : Ref → Bool} {s : Sym} (h : s.Le N) : (Decls.erase q s).Le N :=
  { h with
    rights := h.rights.map (fun p => by split <;> rfl) fun p _ hp => by split <;> exact hp
    occ := h.occ.filter _
    est := h.est.filter _
    deps := h.deps.filter _
    pins := h.pins.filter _ }

theorem raze_le {j : Nat} {s : Sym} (h : s.Le N) : (Decls.raze j s).Le N :=
  erase_le { h with
    stores := h.stores.filter _
    rights := h.rights.map (fun p => by split <;> rfl) fun p _ hp => by split <;> exact hp }

theorem bury_le : ∀ {n : Nat} {q : Ref → Bool} {s : Sym}, s.Le N → (Decls.bury n q s).Le N
  | 0, _, _, h => h
  | n + 1, q, s, h => by
    simp only [Decls.bury]
    split
    · exact h
    · exact bury_le (raze_le h)

variable (hN : Cap Γ P N)
include hN

theorem Cap.establish {i : Nat} (hi : i ≤ N) {p : Ref} (hp : p.Le N) {s : Sym} (h : s.Le N) : (Γ.establish P i p s).Le N :=
  openAll_le hi (hN.meet hp) { h with est := foldl_pres (fun _ q hq hl => hl.ins Ref.lt_strict (hN.leaves hp q hq)) h.est }

theorem Cap.transport {i : Nat} (hi : i ≤ N) {src dst via : Ref} (hd : dst.Le N) (hv : via.Le N) {s : Sym} (h : s.Le N) :
    (Γ.transport P i src dst via s).Le N := by
  have hf : ∀ r, r.Le N → (Γ.moved P src dst r).Le N := fun r hr => hN.moved hd hr
  refine openAll_le hi (hN.meet hd) (settle_le { h with
    rights := h.rights.map (fun p => by split <;> first | rfl | (split <;> rfl)) fun p _ hp => ?_
    est := foldl_pres (fun _ q hq hl => hl.ins Ref.lt_strict (hN.leaves hd q hq)) (h.est.filter _)
    deps := foldl_pres (fun _ d hd hl => hl.ins pairLt_strict ⟨hf _ (h.deps.2 d hd).1, (h.deps.2 d hd).2⟩) .nil
    stores := h.stores.map (fun _ => rfl) fun p _ hp => hf _ hp
    occ := foldl_pres (fun l o ho hl => ?_) .nil })
  · split
    · rename_i q hq
      split
      · exact ⟨fun r hr => by cases hr; exact hf _ (hp.1 _ hq), fun r hr => by cases hr; exact hv, hp.2.2⟩
      · exact hp
    · exact hp
  · have := h.occ.2 o ho
    split
    · split
      · exact hl.upd Ref.lt_strict (hf _ this.1) this.2
      · exact hl
    · exact hl.upd Ref.lt_strict this.1 this.2

theorem Cap.effect {i : Nat} {o : SHead} {x : Option Nat} (hi : i + 1 ≤ N) (hx : ∀ y ∈ x, y ≤ N)
    (hs : ∀ d rs, o = .split d rs → rs.length ≤ N ∧ ∀ r ∈ rs, r.length ≤ N) {s : Sym} (h : s.Le N) :
    (Γ.effect P i o x s).Le N := by
  have hout : ∀ {v : SVal} {s : Sym}, v.Le N → s.Le N → Sym.Le N (match (generalizing := false) x with
      | some x => s.name (nVar x) (some v)
      | none => s) := by
    intro v s hv h
    split
    · rename_i y
      exact h.name ⟨Nat.zero_le _, hx y rfl, Nat.zero_le _⟩ fun _ e => by cases e; exact hv
    · exact h
  have hoth : ∀ {s : Sym}, s.Le N → Sym.Le N (match (generalizing := false) x with
      | some x => s.name (nVar x) (some .other)
      | none => s) := fun h => hout (v := .other) trivial h
  have hnew : ∀ j, j ≤ N → Ref.Le N ⟨i + 1, j, false⟩ := fun j hj => ⟨hi, hj⟩
  have hage : ∀ r : Ref, r.Le N → (r.age (i + 1)).Le N := fun r hr => hr.age
  have hend : ∀ d : Opd, Sym.Le N (match (generalizing := false) s.desig d with
      | some (_, p) => Γ.endValue P p s
      | none => s) := fun d => by
    split
    · exact settle_le (bury_le (erase_le h))
    · exact h
  have hrel : ∀ d : Opd, Sym.Le N (match (generalizing := false) s.desig d with
      | some (a, _) => Decls.ended a s
      | none => s) := fun d => by
    split
    · exact ended_le h
    · exact h
  have hwr : ∀ d : Opd, Sym.Le N (match (generalizing := false) s.desig d with
      | some (_, p) => (match (generalizing := false) x with
        | some x => (Γ.establish P (i + 1) p s).name (nVar x) (some .other)
        | none => Γ.establish P (i + 1) p s)
      | none => (match (generalizing := false) x with
        | some x => s.name (nVar x) (some .other)
        | none => s)) := fun d => by
    split
    · rename_i a p hd; exact hoth (hN.establish hi (h.desig hd).2 h)
    · exact hoth h
  cases o with
  | pass | read d | other => exact hoth h
  | write d | cas d => exact hwr d
  | endV d => exact hend d
  | release d => exact hrel d
  | fin e => cases e with
    | release d => exact hrel d
    | endV d => exact hend d
  | derive d =>
    simp only [Decls.effect]
    split
    · rename_i a p hd
      obtain ⟨ha, hp⟩ := h.desig hd
      have h' := h.rename hage hage
      have hy : SAuth.Le N { org := some (a.age (i + 1)), foot := [p.age (i + 1)] } :=
        ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun r e => by cases e; exact hage _ ha, hN.one,
          fun r hr => by rw [List.mem_singleton.1 hr]; exact hage _ hp⟩
      exact hout ⟨hnew 0 (Nat.zero_le _), hage _ hp⟩
        { h' with rights := h'.rights.upd Ref.lt_strict (hnew 0 (Nat.zero_le _)) hy }
    · exact hoth h
  | split d rs =>
    obtain ⟨hl, hl'⟩ := hs d rs rfl
    simp only [Decls.effect]
    split
    · rename_i a p hd
      obtain ⟨ha, hp⟩ := h.desig hd
      have h' := h.rename hage hage
      have hz : ∀ t ∈ (rs.map fun r => r.filterMap fun o => (s.desig o).map fun t => t.2.age (i + 1)).zipIdx,
          t.2 ≤ N ∧ t.1.length ≤ N ∧ ∀ q ∈ t.1, q.Le N := by
        rintro ⟨q, j⟩ ht
        obtain ⟨-, hj, hq⟩ := List.mem_zipIdx ht
        rw [List.length_map] at hj
        have hm : q ∈ rs.map fun r => r.filterMap fun o => (s.desig o).map fun t => t.2.age (i + 1) := by
          rw [hq]; exact List.getElem_mem _
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
        refine ⟨by simp only at hj ⊢; omega, Nat.le_trans (List.length_filterMap_le ..) (hl' r hr), fun q hq => ?_⟩
        obtain ⟨o, -, ho⟩ := List.mem_filterMap.1 hq
        obtain ⟨⟨b, q'⟩, ho', rfl⟩ := Option.map_eq_some_iff.1 ho
        exact hage _ (h.desig ho').2
      refine hout ⟨by rw [List.length_map, List.length_zipIdx, List.length_map]; exact hl, fun t ht => ?_⟩
        { h' with rights := foldl_pres (fun _ r hr hl => hl.upd Ref.lt_strict (hnew _ (hz r hr).1)
          ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun r e => by cases e; exact hage _ ha, (hz r hr).2⟩) h'.rights }
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
      refine ⟨hnew _ (hz r hr).1, ?_⟩
      have := (hz r hr).2.2
      dsimp only
      split
      · rename_i q hq; exact this q (hq ▸ List.mem_singleton.2 rfl)
      · exact hage _ hp
    · exact hoth h
  | transfer o d =>
    simp only [Decls.effect]
    split
    · rename_i _ p a q _ hd; exact hN.transport hi (h.desig hd).2 (h.desig hd).1 h
    · exact h
  | depend d y =>
    simp only [Decls.effect]
    split
    · rename_i _ p a _ hd hy
      exact openAll_le hi (over_le (h.desig hd).2) { h with deps := h.deps.ins pairLt_strict ⟨(h.desig hd).2, (h.desig hy).1⟩ }
    · exact h
  | install y d =>
    simp only [Decls.effect]
    split
    · rename_i b _ a p _ hd
      refine hN.establish hi (h.desig hd).2 { h with
        rights := h.rights.map (fun p => by split <;> rfl) fun p _ hp => ?_ }
      split
      · exact ⟨fun r e => by cases e; exact (h.desig hd).2, fun r e => by cases e; exact (h.desig hd).1, hp.2.2⟩
      · exact hp
    · exact h
  | pin d =>
    simp only [Decls.effect]
    split
    · rename_i a p hd; exact hoth { h with pins := h.pins.ins Ref.lt_strict (h.desig hd).2 }
    · exact hoth h
  | unpin d =>
    simp only [Decls.effect]
    split
    · exact { h with pins := h.pins.filter _ }
    · exact h

theorem Cap.site {i : Nat} (hi : i < P.size) : i + 1 ≤ N := Nat.le_trans hi hN.size

theorem Cap.allocate {i : Nat} {d : ScopeDecl} {u : UnitDecl} (hi : i < P.size) (hd : P.declAt i = some d)
    (hu : d.unit = some u) {s : Sym} (h : s.Le N) : (Decls.allocate i u s).Le N := by
  have hs := hN.site hi
  have hage : ∀ r : Ref, r.Le N → (r.age (i + 1)).Le N := fun r hr => hr.age
  unfold Decls.allocate
  split
  · rename_i a o ho
    obtain ⟨ha, ho⟩ := h.desig ho
    have h' := h.rename hage hage
    have hl : u.shape.length ≤ N := by
      have := hN.shape (i + 1)
      simpa only [Decls.shape, hd, hu, Option.bind_some, Option.elim_some] using this
    have hr : ∀ r ∈ (Decls.rootsOf u.shape).zipIdx, r.1 ≤ N ∧ r.2 ≤ N := by
      rintro ⟨r, j⟩ hr
      obtain ⟨-, hj, hr⟩ := List.mem_zipIdx hr
      have hm : r ∈ Decls.rootsOf u.shape := by rw [hr]; exact List.getElem_mem _
      have h₁ := List.mem_range.1 (List.mem_filter.1 hm).1
      have h₂ : (Decls.rootsOf u.shape).length ≤ u.shape.length := by
        have := List.length_filter_le (fun j => ((u.shape[j]?).bind (·.1)).isNone) (List.range u.shape.length)
        rwa [List.length_range] at this
      exact ⟨by simp only; omega, by simp only at hj ⊢; omega⟩
    refine foldl_pres (fun _ p hp hl => ?_) { h' with
      rights := foldl_pres (fun _ r hr' hl => ?_) h'.rights
      stores := h'.stores.upd (S := (· ≤ N)) natLt_strict hs (hage _ ho) }
    · have := hN.parts hd hu p hp
      exact hl.name ⟨Nat.zero_le _, this.1, Nat.zero_le _⟩ fun _ e => by cases e; exact ⟨⟨hs, Nat.zero_le _⟩, hs, this.2⟩
    · exact hl.upd Ref.lt_strict ⟨hs, (hr r hr').2⟩ ⟨fun _ e => by cases e; exact hage _ ho, fun _ e => by cases e; exact hage _ ha,
        fun _ e => (nomatch e), hN.one, fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨hs, (hr r hr').1⟩⟩
  · exact h

omit hN in
theorem deallocate_le {i : Nat} {s : Sym} (h : s.Le N) : (Decls.deallocate i s).Le N := by
  unfold Decls.deallocate
  split
  · exact bury_le (raze_le h)
  · exact h

theorem Cap.arrive {i : Nat} (hi : i < P.size) {s : Sym} : ∀ r : Ref, r.Le N → (Γ.arrive i s r).Le N := by
  intro r hr
  unfold Decls.arrive
  split
  · exact hr
  · unfold Decls.gather
    split
    · rename_i k hk
      obtain ⟨h, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
      exact ⟨hN.site hi, Nat.le_trans (Nat.le_of_lt h) (hN.common i hi)⟩
    · exact hr.age

theorem Cap.rebind {W : Way → Prop} {B : Nat → Prop} {n : Node} (hn : P.NodeOK W B n) {s : Sym} (h : s.Le N) :
    (Decls.rebind P n s).Le N := by
  have hpay : nPay.Le N := ⟨by show 2 ≤ N + 3; omega, Nat.zero_le _, Nat.zero_le _⟩
  have hpick : ∀ {k : NKey}, ∀ v ∈ pick s.names k, SVal.Le N v := fun v hv => pick_all h.names hv
  obtain ⟨c, k⟩ := n
  unfold Decls.rebind
  split
  · split
    · rename_i hb
      split
      · refine Sym.Le.unname ?_
        split
        · rename_i hv; exact h.name ⟨Nat.zero_le _, hN.block hb, Nat.zero_le _⟩ fun _ e => by cases e; exact hpick _ hv
        · exact h
      · exact h
    · exact h
  · split
    · exact h.name hpay fun v hv => by
        obtain ⟨o, -, hv⟩ := Option.bind_eq_some_iff.1 hv
        exact h.eval v hv
    · rename_i hx; exact h.name ⟨Nat.zero_le _, hN.intro hx, Nat.zero_le _⟩ h.eval
    · rename_i hx
      exact foldl_pres (Q := Sym.Le N) (fun _ p hp hl => hl.name
        ⟨by show 1 ≤ N + 3; omega, Nat.le_trans (Nat.le_of_lt (Skel.sub_lt hx)) hN.size, hN.prep hx p hp⟩ h.eval) h
    · exact h
  · rename_i w A r t e₁
    split
    · rename_i a p hx
      refine Sym.Le.unname (Sym.Le.name ⟨by show 3 ≤ N + 3; omega, ?_, Nat.zero_le _⟩ hpick ?_)
      · have e₁ : c = _ := e₁
        subst e₁
        exact Nat.le_trans hn.1.2.1.1 hN.size
      · refine foldl_pres (Q := Sym.Le N) (fun _ p hp hl => ?_) h
        split
        · rename_i hv; exact hl.name ⟨Nat.zero_le _, hN.prep hx p hp, Nat.zero_le _⟩ fun _ e => by cases e; exact hpick _ hv
        · exact hl
    · exact h
  · exact (h.name hpay hpick).unname
  · split
    · exact h
    · exact { h with names := h.names.filter _ }
  · exact h

theorem Cap.post {W : Way → Prop} {B : Nat → Prop} {n : Node} (hn : P.NodeOK W B n) {e : Issue} {s : Sym} (h : s.Le N) :
    (Γ.post P n e s).Le N := by
  have hr := hN.rebind hn h
  have hj : ∀ {o : Option Nat}, (∀ j ∈ o, j < P.size) → ∀ {t : Sym}, t.Le N →
      Sym.Le N (o.elim t fun j => t.rename (Γ.arrive j t) id) := by
    intro o ho t ht
    cases o with
    | none => exact ht
    | some j => exact ht.rename (hN.arrive (ho j rfl)) fun _ h => h
  have hjoin : ∀ j ∈ Decls.join P n, j < P.size := by
    intro j hj
    obtain ⟨c, k⟩ := n
    unfold Decls.join at hj
    split at hj
    · split at hj
      · rename_i hb
        split at hj
        · cases hj; exact Skel.sub_lt hb
        · cases hj
      · cases hj
    · rename_i e₁ e₂
      subst e₁ e₂
      cases hj; exact hn.2.1
    · rename_i e₁ e₂
      subst e₁ e₂
      cases hj; exact hn.2.1
    · split at hj
      · rename_i hb; cases hj; exact Skel.sub_lt hb
      · cases hj
    · cases hj
  unfold Decls.post
  split
  · split
    · rename_i o x p q hs
      split
      · split
        · exact h.name ⟨Nat.zero_le _, hN.out hs, Nat.zero_le _⟩ fun _ e => by cases e; trivial
        · exact h
      · exact hN.effect (hN.site (Skel.sub_lt hs)) (fun y hy => by cases hy; exact hN.out hs)
          (fun d rs e => by subst e; exact hN.split hs) h
    · exact hj hjoin hr
  · split
    · rename_i i _ _ u hu
      obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 hu
      have hi : i < P.size := by
        cases hs : P.sub i with
        | none => simp only [Skel.declAt, hs] at hd; cases hd
        | some q => exact Skel.sub_lt hs
      exact hN.allocate hi hd hu h
    · exact h
  · exact hN.effect hN.one (fun _ h => by cases h) (fun _ _ e => by cases e) h
  · split
    · exact deallocate_le h
    · exact hr
  · exact hj hjoin hr

end

/-- The numbers of finitely many data have a common bound. -/
theorem common_bound {A : Type} {Q : Nat → A → Prop} (hm : ∀ {n m a}, n ≤ m → Q n a → Q m a) (he : ∀ a, ∃ n, Q n a) :
    ∀ l : List A, ∃ n, ∀ a ∈ l, Q n a
  | [] => ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | a :: l => by
    obtain ⟨n, h⟩ := he a
    obtain ⟨m, h'⟩ := common_bound (Q := Q) hm he l
    exact ⟨n + m, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ hm (Nat.le_add_right ..) h)
      fun hb => hm (Nat.le_add_left ..) (h' b hb)⟩

theorem Ref.Le.mono {n m : Nat} (h : n ≤ m) {r : Ref} (hr : r.Le n) : r.Le m := ⟨Nat.le_trans hr.1 h, Nat.le_trans hr.2 h⟩

theorem Ref.exists_le (r : Ref) : ∃ n, r.Le n := ⟨r.site + r.ix, Nat.le_add_right .., Nat.le_add_left ..⟩

theorem Keyed.mono {K A : Type} {lt : K → K → Bool} {S S' : K → Prop} {T T' : A → Prop} (hS : ∀ k, S k → S' k)
    (hT : ∀ a, T a → T' a) {l : List (K × A)} (h : Keyed lt S T l) : Keyed lt S' T' l :=
  ⟨h.1, fun p hp => ⟨hS _ (h.2 p hp).1, hT _ (h.2 p hp).2⟩⟩

theorem Listed.mono {K : Type} {lt : K → K → Bool} {S S' : K → Prop} (hS : ∀ k, S k → S' k) {l : List K} (h : Listed lt S l) :
    Listed lt S' l := ⟨h.1, fun p hp => hS _ (h.2 p hp)⟩

theorem Sym.Le.mono {n m : Nat} (h : n ≤ m) {s : Sym} (hs : s.Le n) : s.Le m := by
  have hr : ∀ r : Ref, r.Le n → r.Le m := fun _ => Ref.Le.mono h
  refine ⟨hs.names.mono (fun k hk => ⟨Nat.le_trans hk.1 (Nat.add_le_add_right h 3), Nat.le_trans hk.2.1 h, Nat.le_trans hk.2.2 h⟩) fun v hv => ?_,
    hs.rights.mono hr fun y hy => ⟨fun r e => hr r (hy.1 r e), fun r e => hr r (hy.2.1 r e), fun r e => hr r (hy.2.2.1 r e),
      Nat.le_trans hy.2.2.2.1 h, fun r e => hr r (hy.2.2.2.2 r e)⟩,
    hs.occ.mono hr fun k hk => ⟨Nat.le_trans hk.1 h, Nat.le_trans hk.2.1 h, Nat.le_trans hk.2.2.1 (Nat.succ_le_succ h),
      Nat.le_trans hk.2.2.2 h⟩, hs.est.mono hr, hs.deps.mono fun d hd => ⟨hr _ hd.1, hr _ hd.2⟩,
    hs.stores.mono (fun _ hi => Nat.le_trans hi h) hr, hs.pins.mono hr⟩
  cases v with
  | other => trivial
  | desig a p => exact ⟨hr _ hv.1, hr _ hv.2⟩
  | desigs l => exact ⟨Nat.le_trans hv.1 h, fun t ht => ⟨hr _ (hv.2 t ht).1, hr _ (hv.2 t ht).2⟩⟩

/-- The entries of a list, without its order. -/
theorem Sym.exists_le (s : Sym) : ∃ n, s.canon.Le n := by
  have hrm : ∀ {n m : Nat} {r : Ref}, n ≤ m → r.Le n → r.Le m := fun h => Ref.Le.mono h
  have opt : ∀ o : Option Ref, ∃ n, ∀ r ∈ o, r.Le n := fun o => by
    cases o with
    | none => exact ⟨0, fun _ e => (nomatch e)⟩
    | some r => obtain ⟨n, h⟩ := r.exists_le; exact ⟨n, fun _ e => by cases e; exact h⟩
  have h₁ := common_bound (Q := fun n (p : NKey × SVal) => p.1.Le n ∧ p.2.Le n)
    (fun {n m p} h hp => ⟨⟨Nat.le_trans hp.1.1 (Nat.add_le_add_right h 3), Nat.le_trans hp.1.2.1 h, Nat.le_trans hp.1.2.2 h⟩, by
      have hv := hp.2
      cases hx : p.2 with
      | other => trivial
      | desig a q => rw [hx] at hv; exact ⟨hrm h hv.1, hrm h hv.2⟩
      | desigs l => rw [hx] at hv; exact ⟨Nat.le_trans hv.1 h, fun t ht => ⟨hrm h (hv.2 t ht).1, hrm h (hv.2 t ht).2⟩⟩⟩)
    (fun p => by
      have hv : ∃ n, p.2.Le n := by
        cases p.2 with
        | other => exact ⟨0, trivial⟩
        | desig a q =>
          obtain ⟨n, h⟩ := a.exists_le; obtain ⟨m, h'⟩ := q.exists_le
          exact ⟨n + m, hrm (Nat.le_add_right ..) h, hrm (Nat.le_add_left ..) h'⟩
        | desigs l =>
          obtain ⟨n, h⟩ := common_bound (Q := fun n (t : Ref × Ref) => t.1.Le n ∧ t.2.Le n) (fun h ht => ⟨hrm h ht.1, hrm h ht.2⟩)
            (fun t => by
              obtain ⟨n, h⟩ := t.1.exists_le; obtain ⟨m, h'⟩ := t.2.exists_le
              exact ⟨n + m, hrm (Nat.le_add_right ..) h, hrm (Nat.le_add_left ..) h'⟩) l
          exact ⟨n + l.length, Nat.le_add_left .., fun t ht => ⟨hrm (Nat.le_add_right ..) (h t ht).1, hrm (Nat.le_add_right ..) (h t ht).2⟩⟩
      obtain ⟨n, h⟩ := hv
      refine ⟨p.1.1 + p.1.2.1 + p.1.2.2 + n, ⟨by omega, by omega, by omega⟩, ?_⟩
      cases hx : p.2 with
      | other => trivial
      | desig a q => rw [hx] at h; exact ⟨hrm (Nat.le_add_left ..) h.1, hrm (Nat.le_add_left ..) h.2⟩
      | desigs l =>
        rw [hx] at h
        exact ⟨Nat.le_trans h.1 (Nat.le_add_left ..), fun t ht => ⟨hrm (Nat.le_add_left ..) (h.2 t ht).1, hrm (Nat.le_add_left ..) (h.2 t ht).2⟩⟩) s.names
  have h₂ := common_bound (Q := fun n (p : Ref × SAuth) => p.1.Le n ∧ p.2.Le n)
    (fun h hp => ⟨hrm h hp.1, fun r e => hrm h (hp.2.1 r e), fun r e => hrm h (hp.2.2.1 r e), fun r e => hrm h (hp.2.2.2.1 r e),
      Nat.le_trans hp.2.2.2.2.1 h, fun r e => hrm h (hp.2.2.2.2.2 r e)⟩)
    (fun p => by
      obtain ⟨n₀, h₀⟩ := p.1.exists_le
      obtain ⟨n₁, h₁⟩ := opt p.2.hold
      obtain ⟨n₂, h₂⟩ := opt p.2.via
      obtain ⟨n₃, h₃⟩ := opt p.2.org
      obtain ⟨n₄, h₄⟩ := common_bound (Q := fun n (r : Ref) => r.Le n) hrm Ref.exists_le p.2.foot
      exact ⟨n₀ + n₁ + n₂ + n₃ + n₄ + p.2.foot.length, hrm (by omega) h₀, fun r e => hrm (by omega) (h₁ r e),
        fun r e => hrm (by omega) (h₂ r e), fun r e => hrm (by omega) (h₃ r e), by omega, fun r e => hrm (by omega) (h₄ r e)⟩) s.rights
  have h₃ := common_bound (Q := fun n (p : Ref × Rank) => p.1.Le n ∧ p.2.Le n)
    (fun h hp => ⟨hrm h hp.1, Nat.le_trans hp.2.1 h, Nat.le_trans hp.2.2.1 h, Nat.le_trans hp.2.2.2.1 (Nat.succ_le_succ h),
      Nat.le_trans hp.2.2.2.2 h⟩)
    (fun p => by
      obtain ⟨n, h⟩ := p.1.exists_le
      exact ⟨n + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2, hrm (by omega) h, by omega, by omega, by omega, by omega⟩) s.occ
  have h₄ := common_bound (Q := fun n (r : Ref) => r.Le n) hrm Ref.exists_le s.est
  have h₅ := common_bound (Q := fun n (t : Ref × Ref) => t.1.Le n ∧ t.2.Le n) (fun h ht => ⟨hrm h ht.1, hrm h ht.2⟩)
    (fun t => by
      obtain ⟨n, h⟩ := t.1.exists_le; obtain ⟨m, h'⟩ := t.2.exists_le
      exact ⟨n + m, hrm (Nat.le_add_right ..) h, hrm (Nat.le_add_left ..) h'⟩) s.deps
  have h₆ := common_bound (Q := fun n (t : Nat × Ref) => t.1 ≤ n ∧ t.2.Le n) (fun h ht => ⟨Nat.le_trans ht.1 h, hrm h ht.2⟩)
    (fun t => by obtain ⟨n, h⟩ := t.2.exists_le; exact ⟨t.1 + n, Nat.le_add_right .., hrm (Nat.le_add_left ..) h⟩) s.stores
  have h₇ := common_bound (Q := fun n (r : Ref) => r.Le n) hrm Ref.exists_le s.pins
  obtain ⟨n₁, h₁⟩ := h₁; obtain ⟨n₂, h₂⟩ := h₂; obtain ⟨n₃, h₃⟩ := h₃; obtain ⟨n₄, h₄⟩ := h₄
  obtain ⟨n₅, h₅⟩ := h₅; obtain ⟨n₆, h₆⟩ := h₆; obtain ⟨n₇, h₇⟩ := h₇
  have hle : ∀ {k}, k ∈ [n₁, n₂, n₃, n₄, n₅, n₆, n₇] → k ≤ n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  generalize n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ = n at hle
  have hv : ∀ v : SVal, v.Le n₁ → v.Le n := fun v hv => by
    have h := hle (k := n₁) (by simp)
    cases v with
    | other => trivial
    | desig a p => exact ⟨hrm h hv.1, hrm h hv.2⟩
    | desigs l => exact ⟨Nat.le_trans hv.1 h, fun t ht => ⟨hrm h (hv.2 t ht).1, hrm h (hv.2 t ht).2⟩⟩
  have l₁ := hle (k := n₁) (by simp)
  have l₂ := hle (k := n₂) (by simp)
  have l₃ := hle (k := n₃) (by simp)
  exact ⟨n, {
    names := foldl_pres (fun _ p hp hl => hl.upd NKey.lt_strict ⟨by have := (h₁ p hp).1.1; omega, by have := (h₁ p hp).1.2.1; omega,
      by have := (h₁ p hp).1.2.2; omega⟩ (hv _ (h₁ p hp).2)) .nil
    rights := foldl_pres (fun _ p hp hl => hl.upd Ref.lt_strict (hrm l₂ (h₂ p hp).1)
      (let hy := (h₂ p hp).2; ⟨fun r e => hrm l₂ (hy.1 r e), fun r e => hrm l₂ (hy.2.1 r e), fun r e => hrm l₂ (hy.2.2.1 r e),
        Nat.le_trans hy.2.2.2.1 l₂, fun r e => hrm l₂ (hy.2.2.2.2 r e)⟩)) .nil
    occ := foldl_pres (fun _ p hp hl => hl.upd Ref.lt_strict (hrm l₃ (h₃ p hp).1)
      (let hk := (h₃ p hp).2; ⟨Nat.le_trans hk.1 l₃, Nat.le_trans hk.2.1 l₃, Nat.le_trans hk.2.2.1 (Nat.succ_le_succ l₃),
        Nat.le_trans hk.2.2.2 l₃⟩)) .nil
    est := foldl_pres (fun _ p hp hl => hl.ins Ref.lt_strict (hrm (hle (by simp)) (h₄ p hp))) .nil
    deps := foldl_pres (fun _ p hp hl => hl.ins pairLt_strict
      ⟨hrm (hle (by simp)) (h₅ p hp).1, hrm (hle (by simp)) (h₅ p hp).2⟩) .nil
    stores := foldl_pres (fun _ p hp hl => hl.upd (S := (· ≤ n)) natLt_strict (Nat.le_trans (h₆ p hp).1 (hle (by simp)))
      (hrm (hle (by simp)) (h₆ p hp).2)) .nil
    pins := foldl_pres (fun _ p hp hl => hl.ins Ref.lt_strict (hrm (hle (by simp)) (h₇ p hp))) .nil }⟩

theorem cap_exists (Γ : Decls) (P : Skel) : ∃ N, Cap Γ P N := by
  obtain ⟨e, he⟩ := Γ.entry.exists_le
  obtain ⟨n, hn⟩ := common_bound (A := Nat) (Q := fun n i =>
      (Γ.shape P (i + 1)).length ≤ n ∧ (Γ.common i).length ≤ n ∧
      (∀ h x a b, P.sub i = some (.op h (some x) a b) → x ≤ n) ∧
      (∀ d rs x a b, P.sub i = some (.op (.split d rs) x a b) → rs.length ≤ n ∧ ∀ r ∈ rs, r.length ≤ n) ∧
      (∀ ℓ x p, P.sub i = some (.block ℓ (some x) p) → x ≤ n) ∧ (∀ x o, P.sub i = some (.intro x o) → x ≤ n) ∧
      (∀ a p, P.sub i = some (.register a p) → ∀ q ∈ a.prep, q.1 ≤ n) ∧
      ∀ d u, P.declAt i = some d → d.unit = some u → ∀ q ∈ u.parts, q.1 ≤ n ∧ q.2 ≤ n)
    (fun h ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨by omega, by omega, fun _ _ _ _ e => Nat.le_trans (h₃ _ _ _ _ e) h,
      fun _ _ _ _ _ e => ⟨Nat.le_trans (h₄ _ _ _ _ _ e).1 h, fun r hr => Nat.le_trans ((h₄ _ _ _ _ _ e).2 r hr) h⟩,
      fun _ _ _ e => Nat.le_trans (h₅ _ _ _ e) h, fun _ _ e => Nat.le_trans (h₆ _ _ e) h,
      fun _ _ e q hq => Nat.le_trans (h₇ _ _ e q hq) h,
      fun _ _ e e' q hq => ⟨Nat.le_trans (h₈ _ _ e e' q hq).1 h, Nat.le_trans (h₈ _ _ e e' q hq).2 h⟩⟩)
    (fun i => by
      have key : ∀ l : List Nat, ∃ n, ∀ a ∈ l, a ≤ n := common_bound (fun h h' => Nat.le_trans h' h) fun a => ⟨a, Nat.le_refl _⟩
      have hu : ∃ n, ∀ d u, P.declAt i = some d → d.unit = some u → ∀ q ∈ u.parts, q.1 ≤ n ∧ q.2 ≤ n := by
        cases hd : P.declAt i with
        | none => exact ⟨0, fun _ _ e => (nomatch e)⟩
        | some d =>
          cases hu : d.unit with
          | none => exact ⟨0, fun _ _ e e' => by cases e; rw [hu] at e'; cases e'⟩
          | some u =>
            obtain ⟨n, h⟩ := key (u.parts.map (·.1) ++ u.parts.map (·.2))
            exact ⟨n, fun _ _ e e' q hq => by
              cases e; rw [hu] at e'; cases e'
              exact ⟨h _ (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)),
                h _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))⟩⟩
      obtain ⟨m, hu⟩ := hu
      have hs : ∃ n, (∀ h x a b, P.sub i = some (.op h (some x) a b) → x ≤ n) ∧
          (∀ d rs x a b, P.sub i = some (.op (.split d rs) x a b) → rs.length ≤ n ∧ ∀ r ∈ rs, r.length ≤ n) ∧
          (∀ ℓ x p, P.sub i = some (.block ℓ (some x) p) → x ≤ n) ∧ (∀ x o, P.sub i = some (.intro x o) → x ≤ n) ∧
          ∀ a p, P.sub i = some (.register a p) → ∀ q ∈ a.prep, q.1 ≤ n := by
        cases hq : P.sub i with
        | none => exact ⟨0, by simp⟩
        | some q => cases q with
          | op h x a b =>
            obtain ⟨n, hn⟩ := key (x.toList ++ match h with
              | .split _ rs => rs.length :: rs.map List.length
              | _ => [])
            refine ⟨n, fun _ _ _ _ e => by cases e; exact hn _ (List.mem_append_left _ (List.mem_singleton.2 rfl)),
              fun _ _ _ _ _ e => ?_, by simp, by simp, by simp⟩
            cases e
            exact ⟨hn _ (List.mem_append_right _ (List.mem_cons_self ..)), fun r hr =>
              hn _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, hr, rfl⟩)))⟩
          | block ℓ x p => exact ⟨x.getD 0, by simp, by simp, fun _ _ _ e => by cases e; exact Nat.le_refl _, by simp, by simp⟩
          | intro x o => exact ⟨x, by simp, by simp, by simp, fun _ _ e => by cases e; exact Nat.le_refl _, by simp⟩
          | register a p =>
            obtain ⟨n, hn⟩ := key (a.prep.map (·.1))
            exact ⟨n, by simp, by simp, by simp, by simp, fun _ _ e q hq => by cases e; exact hn _ (List.mem_map.2 ⟨q, hq, rfl⟩)⟩
          | _ => exact ⟨0, by simp⟩
      obtain ⟨k, h₃, h₄, h₅, h₆, h₇⟩ := hs
      refine ⟨(Γ.shape P (i + 1)).length + (Γ.common i).length + m + k, by omega, by omega, fun _ _ _ _ e => ?_, fun _ _ _ _ _ e => ⟨?_, fun r hr => ?_⟩,
        fun _ _ _ e => ?_, fun _ _ e => ?_, fun _ _ e q hq => ?_, fun _ _ e e' q hq => ⟨?_, ?_⟩⟩
      · have := h₃ _ _ _ _ e; omega
      · have := (h₄ _ _ _ _ _ e).1; omega
      · have := (h₄ _ _ _ _ _ e).2 r hr; omega
      · have := h₅ _ _ _ e; omega
      · have := h₆ _ _ e; omega
      · have := h₇ _ _ e q hq; omega
      · have := (hu _ _ e e' q hq).1; omega
      · have := (hu _ _ e e' q hq).2; omega)
    (List.range P.size)
  have at' : ∀ {i q}, P.sub i = some q → i ∈ List.range P.size := fun h => List.mem_range.2 (Skel.sub_lt h)
  have hd : ∀ {i d}, P.declAt i = some d → i ∈ List.range P.size := fun {i d} h => by
    cases hs : P.sub i with
    | none => simp only [Skel.declAt, hs] at h; cases h
    | some q => exact at' hs
  refine ⟨1 + P.size + Γ.places.length + e + n, by omega, by omega, fun i => ?_, fun i hi => ?_, fun h => ?_, fun h => ⟨?_, fun r hr => ?_⟩,
    fun h => ?_, fun h => ?_, fun h q hq => ?_, fun h h' q hq => ⟨?_, ?_⟩, he.mono (by omega)⟩
  · cases i with
    | zero => show Γ.places.length ≤ _; omega
    | succ i =>
      cases h : P.declAt i with
      | none => simp [Decls.shape, h]
      | some d => have := (hn i (hd h)).1; omega
  · have := (hn i (List.mem_range.2 hi)).2.1; omega
  · have := (hn _ (at' h)).2.2.1 _ _ _ _ h; omega
  · have := ((hn _ (at' h)).2.2.2.1 _ _ _ _ _ h).1; omega
  · have := ((hn _ (at' h)).2.2.2.1 _ _ _ _ _ h).2 r hr; omega
  · have := (hn _ (at' h)).2.2.2.2.1 _ _ _ h; omega
  · have := (hn _ (at' h)).2.2.2.2.2.1 _ _ h; omega
  · have := (hn _ (at' h)).2.2.2.2.2.2.1 _ _ h q hq; omega
  · have := ((hn _ (hd h)).2.2.2.2.2.2.2 _ _ h h' q hq).1; omega
  · have := ((hn _ (hd h)).2.2.2.2.2.2.2 _ _ h h' q hq).2; omega

/-! ## Conclusions -/

/-- **The flow is finite** (B3.5.2): the edges reach finitely many vertices from the entry, for any declarations and any
plan. -/
theorem flow_finite (Γ : Decls) (P : Skel) : Bounded (Γ.Reached P) := by
  obtain ⟨W, B, F, hu, hW, hB, -⟩ := P.uses_bounded
  obtain ⟨N, hN⟩ := cap_exists Γ P
  refine (((Skel.node_bounded (P := P) hW hB).image₂ (Sym.le_bounded N) Prod.mk)).mono fun v h => ?_
  suffices P.NodeOK W B v.1 ∧ v.2.Le N from ⟨v.1, v.2, this.1, this.2, rfl⟩
  induction h with
  | start => exact ⟨Skel.first_ok, hN.entry⟩
  | step _ hm ih =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact ⟨Skel.succ_ok hu ih.1 e he, hN.post ih.1 ih.2⟩

section
variable {Γ : Decls} {P : Skel}

theorem needs_mono {e : Arc} {n m : Nat} (hm : n ≤ m) : ∀ {l : List Role} {t : List (Role × List Role)},
    e.needs Γ P n l = some t → e.needs Γ P m l = some t
  | [], _, h => h
  | r :: l, t, h => by
    simp only [Arc.needs] at h ⊢
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [explore_mono hc hm, needs_mono hm ht]
    rfl

theorem orders_mono {n m : Nat} (hm : n ≤ m) : ∀ {l : List Arc} {t : List (Arc × Option (List Role))},
    orders Γ P n l = some t → orders Γ P m l = some t
  | [], _, h => h
  | e :: l, t, h => by
    simp only [orders] at h ⊢
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hq
    simp only [Arc.queue, needs_mono hm hu, Option.map_some, Option.bind_some, orders_mono hm ht]

theorem needs_total (e : Arc) : ∀ l : List Role, ∃ n t, e.needs Γ P n l = some t
  | [] => ⟨0, _, rfl⟩
  | r :: l => by
    obtain ⟨n, t, h⟩ := needs_total e l
    have hb : Bounded fun x => x ∈ Γ.reach P (Γ.linkOf P e.from?).dst.2 r ∨
        ∃ y, x ∈ pulls Γ P (Γ.linkOf P e.from?).dst.2 e.after.2 y := by
      refine (Bounded.of_mem (Γ.reach P (Γ.linkOf P e.from?).dst.2 r ++ (Γ.sups P (Γ.linkOf P e.from?).dst.2).map (·.2) ++
        (Γ.bars P (Γ.linkOf P e.from?).dst.2).map (·.2))).mono fun x h => ?_
      rcases h with h | ⟨y, h⟩
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · rcases List.mem_append.1 h with h | h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩))
        · exact List.mem_append_right _ (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
    obtain ⟨m, c, hc⟩ := explore_total (next := pulls Γ P (Γ.linkOf P e.from?).dst.2 e.after.2) (fun _ _ u hu => .inr ⟨_, hu⟩) hb
      (todo := Γ.reach P (Γ.linkOf P e.from?).dst.2 r) fun v hv => .inl hv
    refine ⟨n + m, (r, c) :: t, ?_⟩
    simp only [Arc.needs, explore_mono hc (Nat.le_add_left ..), needs_mono (Nat.le_add_right ..) h]
    rfl

theorem orders_total : ∀ l : List Arc, ∃ n t, orders Γ P n l = some t
  | [] => ⟨0, _, rfl⟩
  | e :: l => by
    obtain ⟨n, t, h⟩ := orders_total l
    obtain ⟨m, u, hu⟩ := needs_total (Γ := Γ) (P := P) e (e.cohort Γ P)
    refine ⟨n + m, ?_⟩
    simp only [orders, Arc.queue, needs_mono (Nat.le_add_left m n) hu, orders_mono (Nat.le_add_right n m) h, Option.map_some,
      Option.bind_some]
    exact ⟨_, rfl⟩

theorem exploreFlow_total (Γ : Decls) (P : Skel) : ∃ n F, exploreFlow Γ P n = some F := by
  obtain ⟨n, vs, hvs⟩ := explore_total (next := Γ.next P) (Q := Γ.Reached P) (fun _ h _ hu => .step h hu) (flow_finite Γ P)
    (todo := [Γ.init P]) fun v hv => List.mem_singleton.1 hv ▸ .start
  have hm : ∀ v, v ∈ vs ↔ Γ.Reached P v := explore_iff hvs
  obtain ⟨m, T, hT⟩ := solve_total (D := vs.map (rowAt Γ P vs)) (by
    intro v hv e he
    rw [List.length_map] at hv ⊢
    have h₁ : (vs.map (rowAt Γ P vs)).getD v {} = rowAt Γ P vs vs[v] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
    rw [h₁] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact List.idxOf_lt_length_of_mem ((hm _).2 (.step ((hm _).1 (List.getElem_mem hv)) (List.mem_map.2 ⟨x, hx, rfl⟩))))
  refine ⟨n + m, ⟨vs, T⟩, ?_⟩
  unfold exploreFlow
  rw [explore_mono hvs (Nat.le_add_right n m), Option.bind_some, solve, solveFrom_mono hT (Nat.le_add_left m n)]
  rfl

theorem exploreFlow_mono {n m : Nat} (hm : n ≤ m) {F : Explored} (h : exploreFlow Γ P n = some F) :
    exploreFlow Γ P m = some F := by
  unfold exploreFlow at h ⊢
  obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [explore_mono hvs hm, Option.bind_some, solve, solveFrom_mono hT hm]
  rfl

/-- More fuel does not change a result. -/
theorem placement_mono {n m : Nat} (hm : n ≤ m) {r : Except Cause (List (Slot × List EndOp))} (h : placement Γ P n = some r) :
    placement Γ P m = some r := by
  unfold placement at h ⊢
  cases hc : P.called with
  | some i => rw [hc] at h; exact h
  | none =>
  simp only [hc] at h ⊢
  split at h
  · rename_i hb
    rw [ite_eq_left hb]
    obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [exploreFlow_mono hm hF, Option.bind_some, orders_mono hm hl]
    rfl
  · rename_i hb
    rw [ite_eq_right hb]
    exact h

theorem placement_total (Γ : Decls) (P : Skel) : ∃ n r, placement Γ P n = some r := by
  cases hc : P.called with
  | some i => exact ⟨0, _, placement_call hc 0⟩
  | none =>
  by_cases hb : P.Base
  · obtain ⟨n, F, hF⟩ := exploreFlow_total Γ P
    obtain ⟨m, l, hl⟩ := orders_total (Γ := Γ) (P := P) (F.steps Γ P)
    refine ⟨n + m, ?_⟩
    unfold placement
    simp only [hc]
    rw [ite_eq_left hb, exploreFlow_mono (Nat.le_add_right n m) hF, Option.bind_some, orders_mono (Nat.le_add_left m n) hl]
    exact ⟨_, rfl⟩
  · exact ⟨0, .error .prepared, by unfold placement; simp only [hc]; rw [ite_eq_right hb]⟩

variable {Θ : Contracts} {X : Type}

theorem designate_mono {n m : Nat} (hm : n ≤ m) {b : Plan Θ X} {r : Except Cause (Plan Θ X)} (h : designate Γ n b = some r) :
    designate Γ m b = some r := by
  obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold designate
  rw [placement_mono hm hr]
  rfl

/-- **`Designate` is total** (B3.1.1, B3.5.5): for any declarations and any plan, enough fuel gives a result, which more fuel
does not change (`designate_mono`). -/
theorem designate_total (Γ : Decls) (b : Plan Θ X) : ∃ n r, designate Γ n b = some r := by
  obtain ⟨n, r, h⟩ := placement_total Γ b.skel
  exact ⟨n, _, by unfold designate; rw [h]; rfl⟩

/-- A base plan has its designated plan, or a formation error holds, and never both (B3.1.1). -/
theorem designated_or_faulty (Γ : Decls) (b : Plan Θ X) :
    (∃ d, Designated Γ b d ∧ ∀ d', Designated Γ b d' → d' = d) ∨ ∃ c, Γ.Faulty b.skel c := by
  obtain ⟨n, r, h⟩ := designate_total Γ b
  obtain ⟨h₁, h₂⟩ := designate_iff h
  rcases r with c | d
  · exact .inr (h₂.1 ⟨c, rfl⟩)
  · exact .inl ⟨d, (h₁ d).1 rfl, fun d' h' => designated_unique h' ((h₁ d).1 rfl)⟩

end

end Ern.ControlFlow
