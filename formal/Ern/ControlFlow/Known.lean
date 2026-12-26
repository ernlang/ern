import Ern.ControlFlow.Naming

/-!
# The names of the live identities and the queries on them (B3.2.1, B3.6.1, B3.6.2)

* `Naming`, `Means`: what the names of a plan designate, and what an atom on the roles says of a state;
* `Names`, `Roles`: the names cover the live identities, once each, and the facts on the roles are exact;
* the derived queries on the state: origin chains, effective rights, exercise by the designated route, storage that dies, frames
  and anchors.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The names of the identities -/

/-- What the names of a plan designate in an execution (B3.2.1): the first place of each site, whose places follow it in the
order of its shape; the authorities; and the last obligation of a pinning site. A name without identity is absent. -/
structure Naming where
  base : Nat → Option Nat
  aut : Ref → Option Nat
  pin : Nat → Option Nat

section
variable (Γ : Decls) (K : Skel) (G : Rules)

/-- The place that a name designates. -/
def Naming.plc (ρ : Naming) (p : Ref) : Option Nat :=
  if p.old = false ∧ p.ix < (Γ.shape K p.site).length then (ρ.base p.site).map (· + p.ix) else none

/-- What an atom on the roles says of the state `s` (B3.6.1). A fact on an authority that is not active, or on a place that is not
usable, is false. -/
def Means (ρ : Naming) (s : S3) : Atom → Prop
  | .act a => ∃ i, ρ.aut a = some i ∧ s.Active i
  | .excl a => ∃ i y, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ y.mode = .modify
  | .framed a => ∃ i y, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ y.holder = .frame s.top
  | .held a h => ∃ i y p, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ ρ.plc Γ K h = some p ∧ y.holder = .place p
  | .org a o => ∃ i y j, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ ρ.aut o = some j ∧ y.origin = some j
  | .foot a l => ∃ i y p, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ ρ.plc Γ K l = some p ∧ p ∈ y.footprint
  | .live p => ∃ i, ρ.plc Γ K p = some i ∧ s.Usable i
  | .ini l x => ∃ i, ρ.plc Γ K l = some i ∧ isLeaf s.P i ∧ s.Usable i ∧ s.I i = x
  | .own i h => ∃ r pl p, ρ.base (i + 1) = some r ∧ s.Usable r ∧ s.P[r]? = some pl ∧ ρ.plc Γ K h = some p ∧ pl.owner = .place p
  | .dep q a => ∃ i j, ρ.plc Γ K q = some i ∧ s.Usable i ∧ ρ.aut a = some j ∧ j ∈ s.D i
  | .pinned i p => ∃ o z r, ρ.pin i = some o ∧ s.pins[o]? = some z ∧ z.active = true ∧ ρ.plc Γ K p = some r ∧ z.place = r
  | _ => False

/-- The atoms on the roles of the plan. -/
def Atom.Role : Atom → Prop
  | .act a | .excl a | .framed a => a ∈ auths Γ K G
  | .held a p | .foot a p | .dep p a => a ∈ auths Γ K G ∧ p ∈ store Γ K
  | .org a o => a ∈ auths Γ K G ∧ o ∈ auths Γ K G
  | .live p | .ini p _ => p ∈ store Γ K
  | .own i h => i ∈ unitSites K ∧ h ∈ store Γ K
  | .pinned i p => i ∈ pinners K ∧ p ∈ store Γ K
  | _ => False

/-- The facts on the roles are exact: the truths `t` are those of the state (B3.6.1). -/
def Roles (ρ : Naming) (s : S3) (t : Atom → Bool) : Prop := ∀ f, f.Role Γ K G → (t f = true ↔ Means Γ K ρ s f)

variable {Γ K G}

theorem mem_sites {i : Nat} : i ∈ sites K ↔ i ≤ K.size := by simp [sites, Nat.lt_succ_iff]

theorem mem_store {p : Ref} : p ∈ store Γ K ↔ p.site ≤ K.size ∧ p.ix < (Γ.shape K p.site).length ∧ p.old = false := by
  simp only [store, List.mem_flatMap, spotsOf, List.mem_map, List.mem_range, mem_sites]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨hi, hj, rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨p.site, h₁, p.ix, h₂, by cases p; simp only at h₃; subst h₃; rfl⟩

theorem mem_auths {a : Ref} : a ∈ auths Γ K G ↔ a ∈ rightsOf Γ K G a.site ∧ a.site ≤ K.size := by
  simp only [auths, List.mem_flatMap, mem_sites]
  have : ∀ i, a ∈ rightsOf Γ K G i → a.site = i := by
    intro i h
    cases i <;> (obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; rfl)
  constructor
  · rintro ⟨i, hi, h⟩; cases this i h; exact ⟨h, hi⟩
  · rintro ⟨h, hi⟩; exact ⟨_, hi, h⟩

theorem mem_unitSites {i : Nat} : i ∈ unitSites K ↔ ∃ d u, K.declAt i = some d ∧ d.unit = some u := by
  simp only [unitSites, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 hu
    exact ⟨d, u, hd, hu⟩
  · rintro ⟨d, u, hd, hu⟩
    refine ⟨?_, by rw [hd]; simp [hu]⟩
    unfold Skel.declAt at hd
    cases hs : K.sub i with
    | none => rw [hs] at hd; cases hd
    | some p => exact Skel.sub_lt hs

/-- A place of the plan has a declared unit, or is one of the entry. -/
theorem shape_unit {i j : Nat} (h : j < (Γ.shape K (i + 1)).length) : i ∈ unitSites K := by
  cases hd : (K.declAt i).bind (·.unit) with
  | none => simp [Decls.shape, hd] at h
  | some u =>
    obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 hd
    exact mem_unitSites.2 ⟨d, u, hd, hu⟩

theorem Naming.plc_some {ρ : Naming} {p : Ref} {i : Nat} : ρ.plc Γ K p = some i ↔
    p.old = false ∧ p.ix < (Γ.shape K p.site).length ∧ ∃ b, ρ.base p.site = some b ∧ i = b + p.ix := by
  unfold Naming.plc
  split
  · rename_i h
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨b, hb, e⟩ => ⟨h.1, h.2, b, hb, e.symm⟩, fun ⟨_, _, b, hb, e⟩ => ⟨b, hb, e.symm⟩⟩
  · rename_i h
    exact ⟨nofun, fun ⟨h₁, h₂, _⟩ => absurd ⟨h₁, h₂⟩ h⟩

theorem Naming.plc_store {ρ : Naming} {p : Ref} {i : Nat} (h : ρ.plc Γ K p = some i) : p ∈ store Γ K := by
  obtain ⟨h₁, h₂, -⟩ := plc_some.1 h
  refine mem_store.2 ⟨?_, h₂, h₁⟩
  cases hs : p.site with
  | zero => exact Nat.zero_le _
  | succ i => rw [hs] at h₂; exact List.mem_range.1 (List.mem_filter.1 (shape_unit h₂)).1
end

/-- The place `i` of an execution has the class that the judgment reads for the kind `k` (B1.1.6, B3.6.1; S2 C35–C38). -/
structure Kinded (Θ : Contracts) (G : Rules) (k i : Nat) : Prop where
  ty : G.ty k = Θ.ty i
  atomic : G.atomic k = true ↔ AtomicLeaf Θ.ks i
  plain : Θ.ks.SharedDiscipline i ≠ some .synchronized
  fixed : G.fixed k = false → ¬ Θ.ks.toK.Pinned i
  shared : G.shared k = true → Θ.ks.toK.SharedMutable i
  sized : G.sized k = true → ¬ ZeroAtomic Θ.ks i

/-- The names cover the live identities, once each (B3.2.1): each active authority, each usable place and each active obligation
has one name, and the places of a site are those of its declared shape. A unit is owned by a place; a usable place of the entry
belongs to a frame, the current one unless it is declared below. -/
structure Names (Γ : Decls) (K : Skel) (Θ : Contracts) (G : Rules) (ρ : Naming) (s : S3) : Prop where
  laid : ∀ i b, ρ.base i = some b → Laid s.P (Γ.shape K i) b
  apart : ∀ i j b c, ρ.base i = some b → ρ.base j = some c → i ≠ j →
    b + (Γ.shape K i).length ≤ c ∨ c + (Γ.shape K j).length ≤ b
  autIn : ∀ a i, ρ.aut a = some i → a ∈ auths Γ K G ∧ i < s.A.length
  autInj : ∀ a b i, ρ.aut a = some i → ρ.aut b = some i → a = b
  auts : ∀ i, s.Active i → ∃ a, ρ.aut a = some i
  plcs : ∀ i, s.Usable i → ∃ p, ρ.plc Γ K p = some i
  pinIn : ∀ i o, ρ.pin i = some o → i ∈ pinners K ∧ o < s.pins.length
  pinInj : ∀ i j o, ρ.pin i = some o → ρ.pin j = some o → i = j
  pins : ∀ o z, s.pins[o]? = some z → z.active = true → (∃ i, ρ.pin i = some o) ∧ z.leaves = footprint s.P z.place ∧
    s.Usable z.place
  unit : ∀ i b, ρ.base (i + 1) = some b → 0 < (Γ.shape K (i + 1)).length ∧
    (∀ j < (Γ.shape K (i + 1)).length, partOf s.P (b + j) b) ∧
    ∃ o, ∀ j < (Γ.shape K (i + 1)).length, ∃ pl, s.P[b + j]? = some pl ∧ pl.owner = .place o
  entry : ∀ b, ρ.base 0 = some b → ∀ j < (Γ.shape K 0).length, s.Usable (b + j) → ∃ pl f, s.P[b + j]? = some pl ∧
    pl.owner = .frame f ∧ (G.outer ⟨0, j, false⟩ = false ↔ f = s.top)
  kinds : ∀ p i, ρ.plc Γ K p = some i → Kinded Θ G (kindOf Γ K p) i

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {ρ : Naming} {s : S3} {t : Atom → Bool}

/-! ## Places -/

theorem Names.plcInj (hn : Names Γ K Θ G ρ s) {p q : Ref} {i : Nat} (h : ρ.plc Γ K p = some i) (h' : ρ.plc Γ K q = some i) :
    p = q := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  obtain ⟨h₁', h₂', c, hc, e⟩ := Naming.plc_some.1 h'
  by_cases hs : p.site = q.site
  · rw [hs, hc] at hb
    cases hb
    cases p; cases q
    simp only at hs h₁ h₁' e
    subst hs h₁ h₁'
    congr; omega
  · have := hn.apart _ _ _ _ hb hc hs; omega

/-- The place that contains a named place is named, and is one that contains the name. -/
theorem Names.part (hn : Names Γ K Θ G ρ s) {p : Ref} {i x : Nat} (h : ρ.plc Γ K p = some i) :
    partOf s.P i x ↔ ∃ q, Γ.Part K p q ∧ ρ.plc Γ K q = some x := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  rw [(hn.laid _ _ hb).part_iff rfl h₂]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hle, e⟩ := Decls.above_eq hq
    refine ⟨q, hq, Naming.plc_some.2 ⟨by rw [e]; exact h₁, by rw [e]; exact Nat.lt_of_le_of_lt hle h₂, b, by rw [e]; exact hb, rfl⟩⟩
  · rintro ⟨q, hq, hx⟩
    obtain ⟨-, e⟩ := Decls.above_eq hq
    obtain ⟨-, -, c, hc, rfl⟩ := Naming.plc_some.1 hx
    rw [show q.site = p.site by rw [e], hb] at hc
    cases hc; exact ⟨q, hq, rfl⟩

theorem Names.part' (hn : Names Γ K Θ G ρ s) {p q : Ref} {i j : Nat} (h : ρ.plc Γ K p = some i) (h' : ρ.plc Γ K q = some j) :
    partOf s.P i j ↔ Γ.Part K p q := by
  rw [hn.part h]
  exact ⟨fun ⟨q', hq, e⟩ => hn.plcInj e h' ▸ hq, fun hq => ⟨q, hq, h'⟩⟩

/-- What is a part of a named place is named. -/
theorem Names.part_of (hn : Names Γ K Θ G ρ s) {q : Ref} {i j : Nat} (h : ρ.plc Γ K q = some j) (hp : partOf s.P i j) :
    ∃ p, ρ.plc Γ K p = some i ∧ Γ.Part K p q := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  obtain ⟨g₁, g₂⟩ := (hn.laid _ _ hb).part_in hp (Nat.le_add_right ..) (by omega)
  have hi : ρ.plc Γ K ⟨q.site, i - b, false⟩ = some i := Naming.plc_some.2 ⟨rfl, by simp only; omega, b, hb, by simp only; omega⟩
  exact ⟨_, hi, (hn.part' hi h).1 hp⟩

theorem Names.leaf (hn : Names Γ K Θ G ρ s) {p : Ref} {i : Nat} (h : ρ.plc Γ K p = some i) :
    isLeaf s.P i ↔ (Γ.kids K p).isEmpty = true := by
  obtain ⟨-, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  exact (hn.laid _ _ hb).leaf_iff rfl h₂

theorem Decls.leaves_mem {p l : Ref} : l ∈ Γ.leaves K p ↔ l.ix < (Γ.shape K p.site).length ∧ Γ.Part K l p ∧
    (Γ.kids K l).isEmpty = true := by
  unfold Decls.leaves; rw [List.mem_filter, Decls.parts_mem, and_assoc]

/-- The leaves of a named place, in the order of its shape. -/
theorem Names.footprint_eq (hn : Names Γ K Θ G ρ s) {p : Ref} {i : Nat} (h : ρ.plc Γ K p = some i) :
    ∃ b, (∀ l ∈ Γ.leaves K p, ρ.plc Γ K l = some (b + l.ix)) ∧ footprint s.P i = (Γ.leaves K p).map fun l => b + l.ix := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  refine ⟨b, fun l hl => ?_, (hn.laid _ _ hb).footprint_eq rfl h₂⟩
  obtain ⟨g₁, g₂, -⟩ := Decls.leaves_mem.1 hl
  obtain ⟨-, e⟩ := Decls.above_eq g₂
  have e₁ : p.site = l.site := by rw [e]
  have e₂ : p.old = l.old := by rw [e]
  exact Naming.plc_some.2 ⟨e₂ ▸ h₁, e₁ ▸ g₁, b, e₁ ▸ hb, rfl⟩

theorem Names.footprint (hn : Names Γ K Θ G ρ s) {p : Ref} {i l : Nat} (h : ρ.plc Γ K p = some i) :
    l ∈ footprint s.P i ↔ ∃ q ∈ Γ.leaves K p, ρ.plc Γ K q = some l := by
  obtain ⟨b, h₁, h₂⟩ := hn.footprint_eq h
  rw [h₂, List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e ▸ h₁ q hq⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, by rw [h₁ q hq] at e; exact Option.some.inj e⟩⟩

/-- The leaves of a named place are named. -/
theorem Names.leaf_of (hn : Names Γ K Θ G ρ s) {p l : Ref} {i : Nat} (h : ρ.plc Γ K p = some i) (hl : l ∈ Γ.leaves K p) :
    ∃ j, ρ.plc Γ K l = some j ∧ j ∈ Access.footprint s.P i := by
  obtain ⟨b, h₁, h₂⟩ := hn.footprint_eq h
  exact ⟨_, h₁ l hl, by rw [h₂]; exact List.mem_map_of_mem hl⟩

/-! ## Origins (S1 §43) -/

/-- What the exactness of the facts gives, for each form of atom. -/
theorem Roles.act (hr : Roles Γ K G ρ s t) {a : Ref} (ha : a ∈ auths Γ K G) :
    t (.act a) = true ↔ ∃ i, ρ.aut a = some i ∧ s.Active i := hr _ ha
theorem Roles.excl (hr : Roles Γ K G ρ s t) {a : Ref} (ha : a ∈ auths Γ K G) : t (.excl a) = true ↔
    ∃ i y, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ y.mode = .modify := hr _ ha
theorem Roles.framed (hr : Roles Γ K G ρ s t) {a : Ref} (ha : a ∈ auths Γ K G) : t (.framed a) = true ↔
    ∃ i y, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ y.holder = .frame s.top := hr _ ha
theorem Roles.held (hr : Roles Γ K G ρ s t) {a h : Ref} (ha : a ∈ auths Γ K G) (hh : h ∈ store Γ K) : t (.held a h) = true ↔
    ∃ i y p, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ ρ.plc Γ K h = some p ∧ y.holder = .place p := hr _ ⟨ha, hh⟩
theorem Roles.org (hr : Roles Γ K G ρ s t) {a o : Ref} (ha : a ∈ auths Γ K G) (ho : o ∈ auths Γ K G) : t (.org a o) = true ↔
    ∃ i y j, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ ρ.aut o = some j ∧ y.origin = some j := hr _ ⟨ha, ho⟩
theorem Roles.foot (hr : Roles Γ K G ρ s t) {a l : Ref} (ha : a ∈ auths Γ K G) (hl : l ∈ store Γ K) : t (.foot a l) = true ↔
    ∃ i y p, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ ρ.plc Γ K l = some p ∧ p ∈ y.footprint := hr _ ⟨ha, hl⟩
theorem Roles.live (hr : Roles Γ K G ρ s t) {p : Ref} (hp : p ∈ store Γ K) : t (.live p) = true ↔
    ∃ i, ρ.plc Γ K p = some i ∧ s.Usable i := hr _ hp
theorem Roles.ini (hr : Roles Γ K G ρ s t) {l : Ref} {x : InitSt} (hl : l ∈ store Γ K) : t (.ini l x) = true ↔
    ∃ i, ρ.plc Γ K l = some i ∧ isLeaf s.P i ∧ s.Usable i ∧ s.I i = x := hr _ hl
theorem Roles.own (hr : Roles Γ K G ρ s t) {i : Nat} {h : Ref} (hi : i ∈ unitSites K) (hh : h ∈ store Γ K) :
    t (.own i h) = true ↔ ∃ r pl p, ρ.base (i + 1) = some r ∧ s.Usable r ∧ s.P[r]? = some pl ∧ ρ.plc Γ K h = some p ∧
      pl.owner = .place p := hr _ ⟨hi, hh⟩
theorem Roles.dep (hr : Roles Γ K G ρ s t) {q a : Ref} (hq : q ∈ store Γ K) (ha : a ∈ auths Γ K G) : t (.dep q a) = true ↔
    ∃ i j, ρ.plc Γ K q = some i ∧ s.Usable i ∧ ρ.aut a = some j ∧ j ∈ s.D i := hr _ ⟨ha, hq⟩
theorem Roles.pinned (hr : Roles Γ K G ρ s t) {i : Nat} {p : Ref} (hi : i ∈ pinners K) (hp : p ∈ store Γ K) :
    t (.pinned i p) = true ↔ ∃ o z r, ρ.pin i = some o ∧ s.pins[o]? = some z ∧ z.active = true ∧ ρ.plc Γ K p = some r ∧
      z.place = r := hr _ ⟨hi, hp⟩

/-- The kernel facts on origins that the queries use (S1 §49.5, §51). -/
structure Origins (s : S3) : Prop where
  lt : ∀ (b : Nat) (y : Authority) (a : Nat), s.A[b]? = some y → y.origin = some a → a < b
  act : I2 s

theorem Origins.chain_cons (ho : Origins s) {i o : Nat} {y : Authority} (hy : s.A[i]? = some y) (h : y.origin = some o) :
    s.ancs i = o :: s.ancs o := by
  have : s.org i = some o := by simp [S3.org, hy, h]
  exact Access.chain_cons this (ho.lt _ _ _ hy h)

theorem Origins.root {i : Nat} {y : Authority} (hy : s.A[i]? = some y) (h : y.origin = none) : s.ancs i = [] :=
  chain_none (by simp [S3.org, hy, h])

theorem chain_nodup {org : Nat → Option Nat} : ∀ n i, i < n → (Access.chain org i).Nodup
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    cases ho : org i with
    | none => rw [chain_none ho]; exact List.nodup_nil
    | some o =>
      by_cases hlt : o < i
      · rw [Access.chain_cons ho hlt, List.nodup_cons]
        exact ⟨fun hm => Nat.lt_irrefl _ (chain_lt hm), chain_nodup n o (by omega)⟩
      · have : Access.chain org i = [] := by
          cases hc : Access.chain org i with
          | nil => rfl
          | cons x l =>
            obtain ⟨o', ho', hlt', -⟩ := mem_chain (org := org) (i := i) (x := x) (by rw [hc]; exact List.mem_cons_self)
            rw [ho] at ho'; cases ho'; exact absurd hlt' hlt
        rw [this]; exact List.nodup_nil

/-- The origin chain of an active authority is not longer than the list of the names. -/
theorem Names.chain_length (hn : Names Γ K Θ G ρ s) (ho : Origins s) {i : Nat} (hi : s.Active i) :
    (s.ancs i).length ≤ (auths Γ K G).length := by
  refine Nat.le_trans (List.Nodup.length_le_of_subset (l₂ := (auths Γ K G).filterMap ρ.aut) (chain_nodup _ i (Nat.lt_succ_self _))
    fun x hx => ?_) (List.length_filterMap_le ..)
  obtain ⟨a, ha⟩ := hn.auts x (ho.act.ancs_active hi x hx)
  exact List.mem_filterMap.2 ⟨a, (hn.autIn _ _ ha).1, ha⟩

theorem anc_sound (hr : Roles Γ K G ρ s t) (ho : Origins s) : ∀ {n : Nat} {a p : Ref}, a ∈ auths Γ K G →
    (anc Γ K G n a p).True t → ∃ i j, ρ.aut a = some i ∧ s.Active i ∧ ρ.aut p = some j ∧ j ∈ s.ancs i
  | 0, _, _, _, h => absurd h Query.true_ff
  | n + 1, a, p, ha, h => by
    simp only [anc, Query.true_ex, Query.true_and, Query.true_fact, Query.true_ite] at h
    obtain ⟨o, hoa, h₁, h₂⟩ := h
    obtain ⟨i, y, j, hi, hy, ya, hj, hoj⟩ := (hr.org ha hoa).1 h₁
    split at h₂
    · rename_i e; subst e
      exact ⟨i, j, hi, ⟨y, hy, ya⟩, hj, by rw [ho.chain_cons hy hoj]; exact List.mem_cons_self⟩
    · obtain ⟨j', k, hj', -, hk, hm⟩ := anc_sound hr ho hoa h₂
      rw [hj] at hj'; cases hj'
      exact ⟨i, k, hi, ⟨y, hy, ya⟩, hk, by rw [ho.chain_cons hy hoj]; exact List.mem_cons_of_mem _ hm⟩

theorem anc_complete (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) : ∀ {n : Nat} {a p : Ref} {i j : Nat},
    (s.ancs i).length ≤ n → ρ.aut a = some i → s.Active i → ρ.aut p = some j → j ∈ s.ancs i → (anc Γ K G n a p).True t := by
  intro n
  induction n with
  | zero => intro a p i j hl _ _ _ hj; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at hj; cases hj
  | succ n ih =>
    intro a p i j hl ha hi hp hj
    obtain ⟨y, hy, ya⟩ := hi
    obtain ⟨o, hoy, hlt, hm⟩ := mem_chain hj
    have hoy : y.origin = some o := by simpa [S3.org, hy] using hoy
    have hc := ho.chain_cons hy hoy
    have hact : s.Active o := ho.act.ancs_active ⟨y, hy, ya⟩ o (by rw [hc]; exact List.mem_cons_self)
    obtain ⟨c, hcn⟩ := hn.auts o hact
    have hca := (hn.autIn _ _ hcn).1
    simp only [anc, Query.true_ex, Query.true_and, Query.true_fact, Query.true_ite]
    refine ⟨c, hca, (hr.org (hn.autIn _ _ ha).1 hca).2 ⟨i, y, o, ha, hy, ya, hcn, hoy⟩, ?_⟩
    split
    · exact Query.true_tt
    · rename_i hne
      rcases hm with rfl | hm
      · exact absurd (hn.autInj _ _ _ hcn hp) hne
      · rw [hc] at hl
        exact ih (by simp only [List.length_cons] at hl; omega) hcn hact hp hm

/-- `desc` is the origin chain of an active authority (S1 §43). -/
theorem desc_iff (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {a p : Ref} (ha : a ∈ auths Γ K G) :
    (desc Γ K G a p).True t ↔ ∃ i j, ρ.aut a = some i ∧ s.Active i ∧ ρ.aut p = some j ∧ j ∈ s.ancs i :=
  ⟨anc_sound hr ho ha, fun ⟨_, _, h₁, h₂, h₃, h₄⟩ => anc_complete hn hr ho (hn.chain_length ho h₂) h₁ h₂ h₃ h₄⟩

/-- `chain` is an authority or one of its origins (S1 §63.4). -/
theorem chain_iff (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {a p : Ref} {i j : Nat}
    (ha : ρ.aut a = some i) (hi : s.Active i) (hp : ρ.aut p = some j) : (chain Γ K G a p).True t ↔ RightChain s i j := by
  unfold Ern.ControlFlow.chain RightChain
  rw [Query.true_ite]
  split
  · rename_i e; subst e; rw [ha] at hp; cases hp; simp
  · rename_i hne
    rw [desc_iff hn hr ho (hn.autIn _ _ ha).1]
    constructor
    · rintro ⟨i', j', h₁, -, h₂, h₃⟩
      rw [ha] at h₁; rw [hp] at h₂; cases h₁; cases h₂; exact .inr h₃
    · rintro (rfl | h)
      · exact absurd (hn.autInj _ _ _ hp ha) hne
      · exact ⟨i, j, ha, hi, hp, h⟩

/-- `derived` is the presence of an origin, for an active authority (S1 §42). -/
theorem derived_iff (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {a : Ref} {i : Nat} {y : Authority}
    (ha : ρ.aut a = some i) (hy : s.A[i]? = some y) (ya : y.active = true) : (derived Γ K G a).True t ↔ y.origin ≠ none := by
  have haa := (hn.autIn _ _ ha).1
  simp only [derived, Query.true_ex, Query.true_fact]
  constructor
  · rintro ⟨o, hoa, h⟩
    obtain ⟨i', y', j, h₁, h₂, -, -, h₃⟩ := (hr.org haa hoa).1 h
    rw [ha] at h₁; cases h₁; rw [hy] at h₂; cases h₂; rw [h₃]; nofun
  · intro h
    obtain ⟨o, hoy⟩ := Option.ne_none_iff_exists'.1 h
    have hact := ho.act.ancs_active ⟨y, hy, ya⟩ o (by rw [ho.chain_cons hy hoy]; exact List.mem_cons_self)
    obtain ⟨c, hc⟩ := hn.auts o hact
    exact ⟨c, (hn.autIn _ _ hc).1, (hr.org haa (hn.autIn _ _ hc).1).2 ⟨i, y, o, ha, hy, ya, hc, hoy⟩⟩

/-! ## Effective rights and exercise (S1 §43) -/

theorem allows_sound (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {m : Mode} {a l : Ref}
    (hl : l ∈ store Γ K) (ha : a ∈ auths Γ K G) (h : (allows Γ K G m a l).True t) :
    ∃ i p, ρ.aut a = some i ∧ ρ.plc Γ K l = some p ∧ Access.Allows (effective s i p) m ∧ s.Active i ∧ p ∈ s.afp i := by
  simp only [allows, Query.true_and, Query.true_fact, Query.true_all, Query.true_not] at h
  obtain ⟨⟨-, h₂⟩, h₃, h₄⟩ := h
  obtain ⟨i, y, p, hi, hy, ya, hp, hpy⟩ := (hr.foot ha hl).1 h₂
  refine ⟨i, p, hi, hp, ?_, ⟨y, hy, ya⟩, by simp only [S3.afp, hy]; exact hpy⟩
  rw [effective_eq hy ya hpy]
  have hds : ∀ m' ∈ descModes s i p, m = .observe ∧ m' = .observe := by
    intro m' hm'
    obtain ⟨j, z, hz, za, hpz, hij, rfl⟩ := mem_descModes.1 hm'
    obtain ⟨c, hc⟩ := hn.auts j ⟨z, hz, za⟩
    have hca := (hn.autIn _ _ hc).1
    have hd : (desc Γ K G c a).True t := (desc_iff hn hr ho hca).2 ⟨j, i, hc, ⟨z, hz, za⟩, hi, hij⟩
    have := h₄ c hca
    simp only [not_and] at this
    have := this ((hr.foot hca hl).2 ⟨j, z, p, hc, hz, za, hp, hpz⟩)
    cases m with
    | modify => exact absurd hd (this Query.true_tt)
    | observe =>
      refine ⟨rfl, ?_⟩
      cases hz' : z.mode with
      | observe => rfl
      | modify => exact absurd hd (this (Query.true_fact.2 ((hr.excl hca).2 ⟨j, z, hc, hz, za, hz'⟩)))
  unfold effOf
  split
  · cases m with
    | observe => exact .inl rfl
    | modify =>
      obtain ⟨i', y', h₁, h₂, -, h₃⟩ := (hr.excl ha).1 (Query.true_fact.1 h₃)
      rw [hi] at h₁; cases h₁; rw [hy] at h₂; cases h₂; exact .inr h₃
  · rename_i hne
    obtain ⟨m', hm'⟩ := List.exists_mem_of_ne_nil _ hne
    rw [(hds m' hm').1, ite_eq_right (fun h => by cases (hds _ h).2)]
    exact .inl rfl

/-- The leaves of a named place are within a right that the facts give (S1 §43). -/
theorem allows_place (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {m : Mode} {a p : Ref} {i j : Nat}
    (ha : ρ.aut a = some i) (hp : ρ.plc Γ K p = some j) (h : ∀ l ∈ Γ.leaves K p, (allows Γ K G m a l).True t) :
    ∀ l ∈ Access.footprint s.P j, Access.Allows (effective s i l) m := by
  intro l hl
  obtain ⟨q, hq, hql⟩ := (hn.footprint hp).1 hl
  obtain ⟨i', l', h₁, h₂, h₃, -⟩ := allows_sound hn hr ho (Naming.plc_store hql) (hn.autIn _ _ ha).1 (h q hq)
  rw [ha] at h₁; cases h₁; rw [hql] at h₂; cases h₂; exact h₃

theorem exer_sound (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {R : Ref → Ref → Query} {m : Mode} :
    ∀ {n : Nat} {a : Ref}, a ∈ auths Γ K G → (exer Γ K G R m n a).True t → ∃ i, ρ.aut a = some i ∧ s.ExercisableAt i m
  | 0, _, _, h => absurd h Query.true_ff
  | n + 1, a, haa, h => by
    simp only [exer, Query.true_and, Query.true_or, Query.true_ex, Query.true_fact, Query.true_all] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    obtain ⟨i, hi, y, hy, ya⟩ := (hr.act haa).1 h₁
    have hm : m.le y.mode := by
      cases m with
      | observe => exact .inl rfl
      | modify =>
        obtain ⟨i', y', e₁, e₂, -, e₃⟩ := (hr.excl haa).1 (Query.true_fact.1 h₂)
        rw [hi] at e₁; cases e₁; rw [hy] at e₂; cases e₂; exact .inr e₃
    refine ⟨i, hi, ?_⟩
    rcases h₃ with h₃ | ⟨h, hh, h₃, b, hb, -, h₄, h₅⟩
    · obtain ⟨i', y', e₁, e₂, -, e₃⟩ := (hr.framed haa).1 h₃
      rw [hi] at e₁; cases e₁; rw [hy] at e₂; cases e₂
      exact .base hy ya hm e₃
    · obtain ⟨i', y', p, e₁, e₂, -, e₃, e₄⟩ := (hr.held haa hh).1 h₃
      rw [hi] at e₁; cases e₁; rw [hy] at e₂; cases e₂
      obtain ⟨j, hj, hx⟩ := exer_sound hn hr ho hb h₄
      exact .held hy ya hm e₄ hx (allows_place hn hr ho hj e₃ h₅)

theorem exercise_sound (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {R : Ref → Ref → Query} {m : Mode}
    {a : Ref} {i : Nat} (ha : ρ.aut a = some i) (h : (exercise Γ K G R m a).True t) : s.ExercisableAt i m := by
  obtain ⟨j, hj, hx⟩ := exer_sound hn hr ho (hn.autIn _ _ ha).1 h
  rw [ha] at hj; cases hj; exact hx

/-- An exercisable authority with the right on every leaf of a place grounds this right (S1 §43). -/
theorem grounds_sound (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (ho : Origins s) {R : Ref → Ref → Query} {m : Mode}
    {a p : Ref} {i j : Nat} (ha : ρ.aut a = some i) (hp : ρ.plc Γ K p = some j) (h : (exercise Γ K G R m a).True t)
    (h' : ∀ l ∈ Γ.leaves K p, (allows Γ K G m a l).True t) : Grounds s m j i :=
  ⟨List.mem_range.2 (hn.autIn _ _ ha).2, exercise_sound hn hr ho ha h, allows_place hn hr ho ha hp h'⟩

/-! ## Ownership (S1 §40, §44) -/

/-- Through its owners, the place `i` reaches a place of `Q`. -/
inductive Owned (s : S3) (Q : Nat → Prop) : Nat → Prop where
  | here {i : Nat} : Q i → Owned s Q i
  | step {i o : Nat} {pl : Place} : s.P[i]? = some pl → pl.owner = .place o → Owned s Q o → Owned s Q i

/-- What a place selected by `sel` designates. -/
def Marked (Γ : Decls) (K : Skel) (ρ : Naming) (sel : Ref → Bool) (i : Nat) : Prop :=
  ∃ h, sel h = true ∧ ρ.plc Γ K h = some i

/-- The owner of a named place of a unit: that of the root of its unit. -/
theorem Names.owner (hn : Names Γ K Θ G ρ s) {p : Ref} {n i : Nat} (hs : p.site = n + 1) (h : ρ.plc Γ K p = some i) :
    ∃ r pl pr o, ρ.base (n + 1) = some r ∧ s.P[i]? = some pl ∧ s.P[r]? = some pr ∧ pl.owner = .place o ∧ pr.owner = .place o ∧
      partOf s.P i r := by
  obtain ⟨-, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  rw [hs] at h₂ hb
  obtain ⟨-, g₁, o, g₂⟩ := hn.unit _ _ hb
  obtain ⟨pl, h₃, h₄⟩ := g₂ _ h₂
  obtain ⟨pr, h₅, h₆⟩ := g₂ 0 (by omega)
  exact ⟨b, pl, pr, o, hb, h₃, h₅, h₄, h₆, g₁ _ h₂⟩

/-- A usable place owned by a place is of a unit of the plan, and its owner is usable. -/
theorem Names.owned (hn : Names Γ K Θ G ρ s) {p : Ref} {i o : Nat} {pl : Place} (h : ρ.plc Γ K p = some i) (hu : s.Usable i)
    (hpl : s.P[i]? = some pl) (ho : pl.owner = .place o) : (∃ n, p.site = n + 1) ∧ s.Usable o := by
  refine ⟨?_, ?_⟩
  · cases hs : p.site with
    | succ n => exact ⟨n, rfl⟩
    | zero =>
      obtain ⟨-, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
      rw [hs] at h₂ hb
      obtain ⟨pl', f, h₃, h₄, -⟩ := hn.entry b hb _ h₂ hu
      rw [hpl] at h₃; cases h₃; rw [ho] at h₄; cases h₄
  · cases hu with
    | frame h₁ _ h₂ => rw [hpl] at h₁; cases h₁; rw [ho] at h₂; cases h₂
    | place h₁ _ h₂ h₃ => rw [hpl] at h₁; cases h₁; rw [ho] at h₂; cases h₂; exact h₃

/-- The roots of a unit are usable with each of its places. -/
theorem Names.root_usable (hn : Names Γ K Θ G ρ s) (hd : ∀ i r, partOf s.P i r → s.dead i = s.dead r) {p : Ref} {n i r : Nat}
    (hs : p.site = n + 1) (h : ρ.plc Γ K p = some i) (hb : ρ.base (n + 1) = some r) : s.Usable i ↔ s.Usable r := by
  obtain ⟨r', pl, pr, o, hb', h₁, h₂, h₃, h₄, h₅⟩ := hn.owner hs h
  rw [hb] at hb'; cases hb'
  have := hd _ _ h₅
  exact ⟨fun h => h.of_same h₁ h₂ (h₄.trans h₃.symm) this.symm, fun h => h.of_same h₂ h₁ (h₃.trans h₄.symm) this⟩

section
variable (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (hd : ∀ i r, partOf s.P i r → s.dead i = s.dead r)
include hn hr hd

omit hd in
theorem dies_sound {sel : Ref → Bool} : ∀ {n i : Nat} {r : Nat}, i ∈ unitSites K → ρ.base (i + 1) = some r →
    (dies Γ K sel n i).True t → ∃ pl o, s.P[r]? = some pl ∧ pl.owner = .place o ∧ Owned s (Marked Γ K ρ sel) o
  | 0, _, _, _, _, h => absurd h Query.true_ff
  | n + 1, i, r, hi, hb, h => by
    simp only [dies, Query.true_ex, Query.true_and, Query.true_fact, Query.true_ite] at h
    obtain ⟨q, hq, h₁, h₂⟩ := h
    obtain ⟨r', pl, o, hb', hu, hpl, ho, how⟩ := (hr.own hi hq).1 h₁
    rw [hb] at hb'; cases hb'
    refine ⟨pl, o, hpl, how, ?_⟩
    split at h₂
    · rename_i hsel; exact .here ⟨q, hsel, ho⟩
    · split at h₂
      · exact absurd h₂ Query.true_ff
      · rename_i j hs
        obtain ⟨r₁, pl₁, pr₁, o₁, hb₁, g₁, g₂, g₃, g₄, -⟩ := hn.owner hs ho
        obtain ⟨-, h₃, -⟩ := Naming.plc_some.1 ho
        rw [hs] at h₃
        obtain ⟨pl₂, o₂, g₅, g₆, g₇⟩ := dies_sound (shape_unit h₃) hb₁ h₂
        rw [g₂] at g₅; cases g₅; rw [g₄] at g₆; cases g₆
        exact .step g₁ g₃ g₇

/-- One step of `dies`, on Boolean premises. -/
def diesR (Γ : Decls) (K : Skel) (t : Atom → Bool) (sel : Ref → Bool) (f : Nat → Bool) (i : Nat) : Bool :=
  decide (i < K.size) && (store Γ K).any fun h => t (.own i h) && (sel h || match h.site with
    | 0 => false
    | j + 1 => f j)

omit hn hr hd in
theorem diesR_rule {sel : Ref → Bool} : KRule K.size (diesR Γ K t sel) where
  mono p q hpq a h := by
    unfold diesR at h ⊢
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨h₁, x, hx, h₂, h₃⟩ := h
    refine ⟨h₁, x, hx, h₂, h₃.imp id fun h => ?_⟩
    split at h
    · cases h
    · exact hpq _ h
  bound p a h := by
    unfold diesR at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  loc p q hpq a := by
    unfold diesR
    refine congrArg _ (any_congr' fun h hh => ?_)
    have := (mem_store.1 hh).1
    split
    · rfl
    · rename_i j hj; rw [hpq j (by omega)]

omit hn hr hd in
theorem dies_iter {sel : Ref → Bool} : ∀ {n i : Nat}, i < K.size →
    ((dies Γ K sel n i).True t ↔ kiter (diesR Γ K t sel) n i = true)
  | 0, _, _ => by simp [dies, kiter]
  | n + 1, i, hi => by
    simp only [dies, kiter, diesR, Query.true_ex, Query.true_and, Query.true_fact, Query.true_ite, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, hi, true_and]
    refine exists_congr fun h => and_congr_right fun hh => and_congr_right fun _ => ?_
    have := (mem_store.1 hh).1
    by_cases hs : sel h = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ite_false, false_or]
      cases hj : h.site with
      | zero => simp
      | succ j => exact dies_iter (by omega)

theorem dies_complete {sel : Ref → Bool} {o : Nat} (h : Owned s (Marked Γ K ρ sel) o) (hu : s.Usable o) :
    ∀ {i r : Nat} {pl : Place}, i ∈ unitSites K → ρ.base (i + 1) = some r → s.Usable r → s.P[r]? = some pl →
      pl.owner = .place o → ∃ n, kiter (diesR Γ K t sel) n i = true := by
  induction h with
  | @here o hq =>
    intro i r pl hi hb hur hpl how
    obtain ⟨q, hsel, hq⟩ := hq
    refine ⟨1, ?_⟩
    simp only [kiter, diesR, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true]
    exact ⟨List.mem_range.1 (List.mem_filter.1 hi).1, q, Naming.plc_store hq,
      (hr.own hi (Naming.plc_store hq)).2 ⟨r, pl, o, hb, hur, hpl, hq, how⟩, .inl hsel⟩
  | @step o o' po hpo hoo' _ ih =>
    intro i r pl hi hb hur hpl how
    obtain ⟨q, hq⟩ := hn.plcs o hu
    obtain ⟨⟨m, hs⟩, hu'⟩ := hn.owned hq hu hpo hoo'
    obtain ⟨r₁, pl₁, pr₁, o₁, hb₁, g₁, g₂, g₃, g₄, -⟩ := hn.owner hs hq
    rw [hpo] at g₁; cases g₁; rw [hoo'] at g₃; cases g₃
    obtain ⟨-, h₃, -⟩ := Naming.plc_some.1 hq
    rw [hs] at h₃
    obtain ⟨n, hk⟩ := ih hu' (shape_unit h₃) hb₁ ((hn.root_usable hd hs hq hb₁).1 hu) g₂ g₄
    refine ⟨n + 1, ?_⟩
    simp only [kiter, diesR, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true]
    exact ⟨List.mem_range.1 (List.mem_filter.1 hi).1, q, Naming.plc_store hq,
      (hr.own hi (Naming.plc_store hq)).2 ⟨r, pl, o, hb, hur, hpl, hq, how⟩, .inr (by rw [hs]; exact hk)⟩

/-- `gone` is the ownership by a selected place (S1 §40), for a usable place. -/
theorem gone_iff {sel : Ref → Bool} {p : Ref} {i : Nat} (hp : ρ.plc Γ K p = some i) (hu : s.Usable i) :
    (gone Γ K sel p).True t ↔ Owned s (Marked Γ K ρ sel) i := by
  unfold gone
  rw [Query.true_ite]
  split
  · rename_i hs; exact iff_of_true Query.true_tt (.here ⟨p, hs, hp⟩)
  · rename_i hs
    cases hsite : p.site with
    | zero =>
      refine iff_of_false Query.true_ff fun h => ?_
      cases h with
      | here h => obtain ⟨q, hq, hq'⟩ := h; exact hs (hn.plcInj hp hq' ▸ hq)
      | step h₁ h₂ _ => obtain ⟨⟨n, e⟩, -⟩ := hn.owned hp hu h₁ h₂; rw [hsite] at e; cases e
    | succ n =>
      obtain ⟨r, pl, pr, o, hb, h₁, h₂, h₃, h₄, -⟩ := hn.owner hsite hp
      obtain ⟨-, h₅, -⟩ := Naming.plc_some.1 hp
      rw [hsite] at h₅
      have hi := shape_unit h₅
      have hlt : n < K.size := List.mem_range.1 (List.mem_filter.1 hi).1
      constructor
      · intro h
        obtain ⟨pl', o', g₁, g₂, g₃⟩ := dies_sound hn hr hi hb h
        rw [h₂] at g₁; cases g₁; rw [h₄] at g₂; cases g₂
        exact .step h₁ h₃ g₃
      · intro h
        cases h with
        | here h => obtain ⟨q, hq, hq'⟩ := h; exact absurd (hn.plcInj hp hq' ▸ hq) hs
        | step g₁ g₂ g₃ =>
          rw [h₁] at g₁; cases g₁; rw [h₃] at g₂; cases g₂
          have huo := (hn.owned hp hu h₁ h₃).2
          obtain ⟨m, hm⟩ := dies_complete hn hr hd g₃ huo hi hb ((hn.root_usable hd hsite hp hb).1 hu) h₂ h₄
          exact (dies_iter hlt).2 (kiter_up diesR_rule m n hm)

/-- `home` is the belonging to the current frame (S1 §44), for a usable place. -/
theorem home_iff {p : Ref} {i : Nat} (hp : ρ.plc Γ K p = some i) (hu : s.Usable i) :
    (home Γ K G p).True t ↔ FrameOf s i s.top := by
  unfold home
  rw [gone_iff hn hr hd hp hu]
  constructor
  · intro h
    clear hp
    induction h with
    | here h =>
      obtain ⟨q, hs, hq⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
      obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 hq
      rw [hs.1] at h₂ hb
      obtain ⟨pl, f, g₁, g₂, g₃⟩ := hn.entry b hb _ h₂ hu
      have : G.outer ⟨0, q.ix, false⟩ = false := by
        have e : (⟨0, q.ix, false⟩ : Ref) = q := by cases q; simp only at hs h₁ ⊢; rw [hs.1, h₁]
        rw [e]; exact hs.2
      exact .frame g₁ (by rw [g₂, g₃.1 this])
    | step h₁ h₂ _ ih =>
      refine .place h₁ h₂ (ih ?_)
      cases hu with
      | frame g₁ _ g₂ => rw [h₁] at g₁; cases g₁; rw [h₂] at g₂; cases g₂
      | place g₁ _ g₂ g₃ => rw [h₁] at g₁; cases g₁; rw [h₂] at g₂; cases g₂; exact g₃
  · intro h
    have key : ∀ i f, FrameOf s i f → f = s.top → s.Usable i →
        Owned s (Marked Γ K ρ fun h => decide (h.site = 0) && !G.outer h) i := by
      intro i f h
      induction h with
      | @frame q f pl h₁ h₂ =>
        intro e hu
        obtain ⟨p, hp⟩ := hn.plcs _ hu
        cases hs : p.site with
        | zero =>
          obtain ⟨g₁, g₂, b, hb, rfl⟩ := Naming.plc_some.1 hp
          rw [hs] at g₂ hb
          obtain ⟨pl', f', g₃, g₄, g₅⟩ := hn.entry b hb _ g₂ hu
          rw [h₁] at g₃; cases g₃; rw [h₂] at g₄; cases g₄
          refine .here ⟨p, ?_, hp⟩
          have e' : (⟨0, p.ix, false⟩ : Ref) = p := by cases p; simp only at hs g₁ ⊢; rw [hs, g₁]
          rw [e'] at g₅
          simp [hs, g₅.2 e]
        | succ n =>
          obtain ⟨-, pl', -, o, -, g₁, -, g₃, -⟩ := hn.owner hs hp
          rw [h₁] at g₁; cases g₁; rw [h₂] at g₃; cases g₃
      | place h₁ h₂ _ ih =>
        intro e hu
        refine .step h₁ h₂ (ih e ?_)
        cases hu with
        | frame g₁ _ g₂ => rw [h₁] at g₁; cases g₁; rw [h₂] at g₂; cases g₂
        | place g₁ _ g₂ g₃ => rw [h₁] at g₁; cases g₁; rw [h₂] at g₂; cases g₂; exact g₃
    exact key i _ h rfl hu

/-- `homeR` is the belonging of the holder of an active authority to the current frame (S1 §44). -/
theorem homeR_iff (hl : ∀ (a : Nat) (y : Authority), s.A[a]? = some y → y.active = true → HolderLive s y.holder) {a : Ref} {i : Nat}
    {y : Authority} (ha : ρ.aut a = some i) (hy : s.A[i]? = some y) (ya : y.active = true) :
    (homeR Γ K G a).True t ↔ s.hframe y.holder = some s.top := by
  have haa := (hn.autIn _ _ ha).1
  have hlive := hl _ _ hy ya
  simp only [homeR, Query.true_or, Query.true_fact, Query.true_ex, Query.true_and]
  constructor
  · rintro (h | ⟨q, hq, h₁, h₂⟩)
    · obtain ⟨i', y', e₁, e₂, -, e₃⟩ := (hr.framed haa).1 h
      rw [ha] at e₁; cases e₁; rw [hy] at e₂; cases e₂
      rw [e₃]; rfl
    · obtain ⟨i', y', p, e₁, e₂, -, e₃, e₄⟩ := (hr.held haa hq).1 h₁
      rw [ha] at e₁; cases e₁; rw [hy] at e₂; cases e₂
      rw [e₄] at hlive ⊢
      exact pframe_iff.2 ((home_iff hn hr hd e₃ hlive).1 h₂)
  · intro h
    cases hh : y.holder with
    | frame f =>
      rw [hh] at h
      cases h
      exact .inl ((hr.framed haa).2 ⟨i, y, ha, hy, ya, hh⟩)
    | place p =>
      rw [hh] at h hlive
      obtain ⟨q, hq⟩ := hn.plcs p hlive
      exact .inr ⟨q, Naming.plc_store hq, (hr.held haa (Naming.plc_store hq)).2 ⟨i, y, p, ha, hy, ya, hq, hh⟩,
        (home_iff hn hr hd hq hlive).2 (pframe_iff.1 h)⟩
end

/-! ## Storage that dies (S1 §69, §70) -/

section
variable (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (hw : WF3 s)
include hn hr hw

/-- What an O12 on a named place ends: its parts and the storage that they own (S1 §69). -/
theorem gone_parts {p q : Ref} {i j : Nat} (hp : ρ.plc Γ K p = some i) (hq : ρ.plc Γ K q = some j) (hu : s.Usable j) :
    (gone Γ K (partsOf Γ K p) q).True t ↔ partOf s.P j i ∨ OwnedIn s.P i j := by
  rw [gone_iff hn hr (fun _ _ => hw.deadOf) hq hu]
  constructor
  · intro h
    clear hq hu
    induction h with
    | here h =>
      obtain ⟨r, h₁, h₂⟩ := h
      exact .inl ((hn.part' h₂ hp).2 (of_decide_eq_true h₁))
    | step h₁ h₂ _ ih =>
      rcases ih with h | h
      · exact .inr (.direct h₁ h₂ h)
      · exact .inr (.step h₁ h₂ h)
  · rintro (h | h)
    · exact .here ⟨q, decide_eq_true ((hn.part' hq hp).1 h), hq⟩
    · clear hq hu
      induction h with
      | direct h₁ h₂ h₃ =>
        obtain ⟨r, hr₁, hr₂⟩ := hn.part_of hp h₃
        exact .step h₁ h₂ (.here ⟨r, decide_eq_true hr₂, hr₁⟩)
      | step h₁ h₂ _ ih => exact .step h₁ h₂ ih

/-- What the O13 of a unit ends: its places and the storage that they own (S1 §70). -/
theorem gone_unit {q : Ref} {n r j : Nat} (hb : ρ.base (n + 1) = some r) (hq : ρ.plc Γ K q = some j) (hu : s.Usable j) :
    (gone Γ K (ofUnit n) q).True t ↔ FreedPlace s.P r j := by
  rw [gone_iff hn hr (fun _ _ => hw.deadOf) hq hu]
  have hin : ∀ {q : Ref} {j : Nat}, ρ.plc Γ K q = some j → (partOf s.P j r ↔ q.site = n + 1) := by
    intro q j hq
    obtain ⟨h₁, h₂, b, hb', rfl⟩ := Naming.plc_some.1 hq
    constructor
    · intro h
      by_cases hs : q.site = n + 1
      · exact hs
      · have hlt := (hn.unit _ _ hb).1
        have := (hn.laid _ _ hb).part_in h (Nat.le_refl _) (by omega)
        have := hn.apart _ _ _ _ hb hb' (Ne.symm hs); omega
    · intro hs
      rw [hs, hb] at hb'; cases hb'
      rw [hs] at h₂
      exact (hn.unit _ _ hb).2.1 _ h₂
  constructor
  · intro h
    clear hq hu
    induction h with
    | here h =>
      obtain ⟨r, h₁, h₂⟩ := h
      exact .inl ((hin h₂).2 (of_decide_eq_true h₁))
    | step h₁ h₂ _ ih =>
      rcases ih with h | h
      · exact .inr (.direct h₁ h₂ h)
      · exact .inr (.step h₁ h₂ h)
  · rintro (h | h)
    · exact .here ⟨q, decide_eq_true ((hin hq).1 h), hq⟩
    · clear hq hu
      induction h with
      | @direct i o pl h₁ h₂ h₃ =>
        have h₄ := (hn.laid _ _ hb).part_in h₃ (Nat.le_refl _) (by have := (hn.unit _ _ hb).1; omega)
        have : ρ.plc Γ K ⟨n + 1, o - r, false⟩ = some o := Naming.plc_some.2 ⟨rfl, by simp only; omega, r, hb, by simp only; omega⟩
        exact .step h₁ h₂ (.here ⟨_, by simp [ofUnit], this⟩)
      | step h₁ h₂ _ ih => exact .step h₁ h₂ ih

end

/-! ## Anchors (S1 §44) -/

theorem Origins.anchor (ho : Origins s) : ∀ n x, x < n → ∀ y, s.A[x]? = some y → ∃ z, s.A[s.effAnchor x]? = some z ∧
    z.origin = none ∧ RightChain s x (s.effAnchor x)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, h, y, hy => by
    cases hoy : y.origin with
    | none =>
      have : s.effAnchor x = x := by simp only [S3.effAnchor, Origins.root hy hoy, List.getLastD_nil]
      rw [this]; exact ⟨y, hy, hoy, .inl rfl⟩
    | some o =>
      have hlt := ho.lt _ _ _ hy hoy
      obtain ⟨yo, hyo, -⟩ := ho.act _ _ _ hy hoy
      obtain ⟨z, h₁, h₂, h₃⟩ := ho.anchor n o (by omega) yo hyo
      have e : s.effAnchor x = s.effAnchor o := by simp only [S3.effAnchor, ho.chain_cons hy hoy, List.getLastD_cons]
      rw [e]
      refine ⟨z, h₁, h₂, .inr ?_⟩
      rw [ho.chain_cons hy hoy]
      rcases h₃ with h₃ | h₃
      · rw [h₃]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h₃

/-- `anchorOK` (S1 §44): the effective anchor of `x` is active, and in the current frame only if the place `i` is. -/
theorem anchor_sound (hn : Names Γ K Θ G ρ s) (hr : Roles Γ K G ρ s t) (hd : ∀ i r, partOf s.P i r → s.dead i = s.dead r)
    (ho : Origins s) (hl : ∀ (a : Nat) (y : Authority), s.A[a]? = some y → y.active = true → HolderLive s y.holder) {x q : Ref}
    {i : Nat} (hx : x ∈ auths Γ K G) (hq : ρ.plc Γ K q = some i) (hu : s.Usable i) (h : (anchorOK Γ K G x q).True t) :
    ∃ a z, ρ.aut x = some a ∧ s.Active a ∧ s.A[s.effAnchor a]? = some z ∧ z.active = true ∧
      (s.hframe z.holder = some s.top → s.pframe i = some s.top) := by
  simp only [anchorOK, Query.true_and, Query.true_fact, Query.true_all, Query.true_imp, Query.true_not] at h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨a, ha, y, hy, ya⟩ := (hr.act hx).1 h₁
  obtain ⟨z, hz, hoz, hc⟩ := ho.anchor _ a (Nat.lt_succ_self _) y hy
  have hact : s.Active (s.effAnchor a) := by
    rcases hc with hc | hc
    · rw [hc]; exact ⟨y, hy, ya⟩
    · exact ho.act.ancs_active ⟨y, hy, ya⟩ _ hc
  have za : z.active = true := by obtain ⟨z', hz', za⟩ := hact; rw [hz] at hz'; cases hz'; exact za
  refine ⟨a, z, ha, ⟨y, hy, ya⟩, hz, za, fun hf => ?_⟩
  obtain ⟨r, hrn⟩ := hn.auts _ hact
  refine pframe_iff.2 ((home_iff hn hr hd hq hu).1 (h₂ r (hn.autIn _ _ hrn).1 ⟨(chain_iff hn hr ho ha ⟨y, hy, ya⟩ hrn).2 hc, ?_, ?_⟩))
  · exact fun hdr => (derived_iff hn hr ho hrn hz za).1 hdr hoz
  · exact (homeR_iff hn hr hd hl hrn hz za).2 hf


theorem Grounds.right {s : S3} {m : Mode} {q g : Nat} (h : Grounds s m q g) : HasRight s m q := ⟨g, h⟩

end

end Ern.ControlFlow
