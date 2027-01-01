import Ern.ControlFlow.Stowing

/-!
# An environment in an owned unit (B6.3.1–2; B6.8.1; S1 §43, §63, §65)

The destination of `Literal.Prepared` is a root place of the current frame, the place `P` of a result included; a projection of one is a part of its shape, so that the same results hold for it. A unit owned by a place is another case: its root authority is held by this place, and the frame exercises it through a route.
The conditions of an O4 and of an O8 to one of its leaves are stated here on the state of the request, with this route; they are not those of a frame root.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-- The unit `u`, of the shape `s`, is owned by the leaf `h` of the current frame of `c`, which holds its root authority `r`; the authority `b` of this frame has the effective mode `Modify` on `h`; and `r` is the origin of no other. -/
structure Possessed (s : UnitShape) (S : SC) (c b h r u : Nat) : Prop where
  shape : s.OneRoot
  grafted : Grafted S.P u s
  owner : (∃ pl, S.P[u]? = some pl ∧ pl.parent = none ∧ pl.owner = .place h) ∧ S.dead u = false
  leaf : isLeaf S.P h ∧ S.flat.pframe h = some (S.view c).top
  access : (∃ y, S.A[b]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame (S.view c).top) ∧ effective S.flat b h = some .modify
  root : ∃ y, S.A[r]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .place h ∧ ∀ l, l ∈ y.footprint ↔ l ∈ region S u
  childless : Childless S r

section
variable {Θ : Contracts} {s : UnitShape} {S : SC} {st : Shared} {c b h r u : Nat} {V₀ : Content}

/-- The root authority has its own mode on every leaf of the unit (S1 §43). -/
theorem Possessed.effective (hp : Possessed s S c b h r u) {l : Nat} (hl : l ∈ region S u) : effective S.flat r l = some .modify := by
  obtain ⟨y, hy, ya, ym, -, yl⟩ := hp.root
  have : descModes S.flat r l = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by
    obtain ⟨j, z, -, -, -, hj, -⟩ := Access.mem_descModes.1 hm; exact hp.childless.not_anc _ j (Nat.lt_succ_self j) hj
  unfold Access.effective; rw [show S.flat.A[r]? = some y from hy]; simp [ya, (yl l).2 hl, this, effOf, ym]

/-- The frame exercises the root authority of the unit through the place that owns it (S1 §43; B6.6.3). -/
theorem Possessed.route (hp : Possessed s S c b h r u) : RouteTo (S.view c) .modify r [b] := by
  obtain ⟨y, hy, ya, ym, yh, -⟩ := hp.root
  obtain ⟨⟨z, hz, za, zm, zh⟩, he⟩ := hp.access
  refine ⟨⟨y, h, hy, ya, by rw [ym]; trivial, yh, fun l hl => ?_⟩, z, hz, za, by rw [zm]; trivial, zh⟩
  have : l = h := (mem_footprint.1 hl).2.2.2.resolve_right fun hm => leaf_not_above hp.leaf.1 (Nat.lt_succ_self _) (mem_footprint.1 hl).1 hm
  subst this
  rw [show Access.effective (S.view c) b l = _ from he]; decide

/-- A leaf of an element of the unit is one of the unit. -/
theorem Possessed.field (hk : KInvCA S) (hp : Possessed s S c b h r u) {k l : Nat} (hk₁ : k < s.length) (hl : l ∈ region S (u + k)) : l ∈ region S u := by
  obtain ⟨h₁, h₂, -, h₃⟩ := mem_footprint.1 hl
  have h₄ : partOf S.P (u + k) u := (hp.grafted.part hp.shape).2 ⟨Nat.le_add_right .., Nat.add_lt_add_left hk₁ _⟩
  obtain ⟨-, h₄⟩ := h₄
  refine mem_footprint.2 ⟨h₁, h₂, h₁, ?_⟩
  rcases h₃ with rfl | h₃
  · exact h₄
  · rcases h₄ with e | h₄
    · exact .inr (e ▸ h₃)
    · exact .inr (chain_trans (parents_before hk.1.1.2) _ l (Nat.lt_succ_self _) (u + k) h₃ u h₄)

/-- **An element of the unit is a usable destination of the frame** (S1 §40, §43), of the same frame as the place that owns the unit. -/
theorem Possessed.right (hk : KInvCA S) (hp : Possessed s S c b h r u) {k : Nat} (hk₁ : k < s.length) :
    HasRight (S.view c) .modify (u + k) ∧ S.flat.Usable (u + k) ∧ S.flat.pframe (u + k) = some (S.view c).top := by
  have hlt : u + k < S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk₁ _) hp.grafted.fits
  have hr := hp.route
  obtain ⟨y, hy, -⟩ := hp.root
  obtain ⟨l, hl⟩ := footprint_ne (parents_before hk.1.1.2) _ (u + k) (Nat.le_refl _) hlt
  have hlu := hp.field hk hk₁ hl
  obtain ⟨y', hy', ya, -, -, yl⟩ := hp.root
  refine ⟨⟨r, List.mem_range.2 (lt_of_getElem? hy), exercise_route.2 ⟨_, hr⟩, fun l hl => ?_⟩, ?_, ?_⟩
  · rw [show Access.effective (S.view c) r l = _ from hp.effective (hp.field hk hk₁ hl)]; decide
  · exact usable_up hk.1.1.2 (mem_footprint.1 hl).2.2 (covered_usable hk hy' ya ((yl l).2 hlu)).2.2
  · obtain ⟨pl, pr, h₁, h₂, h₃⟩ := WF3.ownerOf hk.1.1.2 (show partOf S.flat.P (u + k) u from (hp.grafted.part hp.shape).2 ⟨Nat.le_add_right .., Nat.add_lt_add_left hk₁ _⟩)
    obtain ⟨⟨pr', h₄, -, h₅⟩, -⟩ := hp.owner
    cases Option.some.inj (h₂.symm.trans h₄)
    exact pframe_iff.2 (.place h₁ (h₃.trans h₅) (pframe_iff.1 hp.leaf.2))

/-- **The O4 of a movable value to an element of an owned unit is legal** (S1 §63.1–9; B6.3.2), contract included, under the conditions of the source that `field_legal` asks for, and for a destination that the frame reaches through the place that owns it. -/
theorem owned_moves (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hp : Possessed s st.S c b h r u) {k a p : Nat} (hk₁ : k < s.length) (hs : Sway st.S (st.S.view c).top a p) (hm : Movable Θ st V₀ p (u + k)) (hb : ∀ l ∈ region st.S (u + k), st.S.I l ≠ .init) :
    Legal c (.transfer a p r (u + k) : Demand Θ) st := by
  obtain ⟨hr, hu, -⟩ := hp.right hk hk₁
  obtain ⟨l₀, hl₀⟩ : ∃ l, l ∈ region st.S p := footprint_ne (parents_before hk.1.1.2) _ p (Nat.le_refl _) hm.place.1
  obtain ⟨⟨y, hy, ya, ym, yh, -⟩, -⟩ := hs.sole l₀ hl₀
  have hsu : st.S.flat.Usable p := usable_up hk.1.1.2 (mem_footprint.1 hl₀).2.2 (hm.usable l₀ hl₀)
  have hpre : KPre c (.transfer a p r (u + k) : Demand Θ) st :=
    plain_transfer hk (SC.live_of_hasRight hr) ⟨List.mem_range.2 (lt_of_getElem? hy), .base hy ya (by rw [ym]; decide) yh, fun l hl => by
      rw [show Access.effective (st.S.view c) a l = _ from (sole_guards hk (hs.sole l hl)).2.1]; decide⟩ hsu hr hu hm.shape hm.init hb hm.pins hm.plain
  exact ⟨hpre, encap_of_no_entry hL hpre, hm.alike, fun l hl h => absurd h (hm.unsynced.1 l hl), fun l hl h => absurd h (hm.unsynced.2 l hl)⟩

/-- **The O8 of an authority of the frame to a vacant leaf of an owned unit is legal** (S1 §65.1–5; B6.3.2), contract included: the authority `x` is active and derived, it covers neither this leaf nor the place that owns the unit, and it is not the access of the frame to this place. -/
theorem owned_stores (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (ht : Topmost st.S (st.S.view c).top) (hp : Possessed s st.S c b h r u) {k x : Nat} (hk₁ : k < s.length) (hlf : s.leaf k = true) (hv : Vacant st.S (u + k)) (hxb : x ≠ b)
    (hx : ∃ y, st.S.A[x]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame (st.S.view c).top ∧ u + k ∉ y.footprint) (hd : Θ.ks.SharedDiscipline (u + k) ≠ some .synchronized)
    (hrep : Ordinary Θ (u + k) → Θ.Valid (u + k) (Θ.repr x)) : Legal c (.install x r (u + k) : Demand Θ) st := by
  obtain ⟨-, -, hpf⟩ := hp.right hk hk₁
  have hleaf : isLeaf st.S.P (u + k) := by
    rw [← kids_nil_iff, hp.grafted.kids hk₁]
    unfold UnitShape.leaf at hlf
    rw [Bool.and_eq_true, List.isEmpty_iff] at hlf
    exact List.map_eq_nil_iff.2 hlf.2
  have hlu : u + k ∈ region st.S u := by
    have hlt : u + k < st.S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk₁ _) hp.grafted.fits
    exact hp.field hk hk₁ (mem_footprint.2 ⟨hlt, hleaf, hlt, .inl rfl⟩)
  refine Stowable.legal hk hL ht ⟨hx, ⟨hleaf, hpf⟩, hv, r, [b], hp.route, fun hm => ?_, hp.effective hlu⟩ hd hrep
  obtain ⟨y, hy, -, -, yh, -⟩ := hx
  rcases List.mem_cons.1 hm with rfl | hm
  · obtain ⟨z, hz, -, -, zh, -⟩ := hp.root
    cases Option.some.inj (hy.symm.trans hz); rw [yh] at zh; cases zh
  · exact hxb (List.mem_singleton.1 hm)

end

end Ern.ControlFlow
