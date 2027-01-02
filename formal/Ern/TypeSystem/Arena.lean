import Ern.MemoryModel.Arena

/-!
# The fresh typed arena (TS-044 to TS-047)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-044 to TS-047; S1 §69 and §76–§78. The contract of a library that promises fresh typed storage, on the relations of S1 for O12, O17, O18 and O19.

* `Fresh`: the invariant of TS-047: no available leaf is `Init`, and no active authority is held at a node of a place that is promised as fresh;
* `Drained`, `endUse_drained`: what one O12 of the whole `storage` place gives, whatever the initialization of its leaves was;
* `init_fresh`, `reset_fresh`: **an O17 or an O19 of a drained storage establishes the invariant**; `reset_keeps_content`, `register_keeps_content`: O17 and O19 alone do not;
* `issue_fresh`: **a successful O18 keeps it, and gives it for the emitted places**, if its destination is outside the storage;
* `Installs`, `installs_only`: the operations that put an authority at a place, and no other one does;
* `Admits`, `Loses`: the exclusions of TS-045 and TS-047, on the request and the state before it: a client writes, pins and installs nothing at an available position, and does not lose the access through `internal`; `access_kept`, `pins_only`: no other operation loses this access, or pins a leaf;
* `Serves`, `serves_fresh`, `serves_bound`: at every boundary of the protocol the invariant holds, `internal` is active with its access to the whole storage, its holder is outside the storage, and no available position is pinned;
* `reset_ready`: the conditions of the O19 in the state after the O12.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Arena

variable {k : K} {s s' : S3} {E : ArenaEntry}

/-- The place `q` of the storage is available as a whole: an O18 can emit it (TS-047). -/
def Promised (s : S3) (E : ArenaEntry) (q : Nat) : Prop := partOf s.P q E.storage ∧ ∀ l ∈ footprint s.P q, l ∈ E.available

/-- **The invariant of a fresh typed arena** (TS-047: "Every available leaf is non-`Init` and holds no active authority. For every subtree promised as a fresh place, exclude active authorities held at any node of the place"). A node of a promised place is promised itself. -/
structure Fresh (s : S3) (E : ArenaEntry) : Prop where
  uninit : ∀ l ∈ E.available, s.I l ≠ .init
  bare : ∀ (j : Nat) (y : Authority) (q : Nat), s.A[j]? = some y → y.active = true → y.holder = .place q → ¬ Promised s E q

instance (s : S3) (E : ArenaEntry) (q : Nat) : Decidable (Promised s E q) := by unfold Promised; infer_instance

instance (s : S3) (E : ArenaEntry) : Decidable (Fresh s E) :=
  decidable_of_iff ((∀ l ∈ E.available, s.I l ≠ .init) ∧ ∀ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun y => y.active = true → ∀ q ∈ List.range s.P.length, y.holder = .place q → ¬ Promised s E q) True)
    ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun j y q hj ha hq hp => by
      have := h₂ j (List.mem_range.2 (lt_of_getElem? hj)); rw [hj] at this
      exact this ha q (List.mem_range.2 hp.1.1) hq hp⟩, fun h => ⟨h.uninit, fun j _ => by
      cases hj : s.A[j]? with
      | none => trivial
      | some y => exact fun ha q _ hq => h.bare j y q hj ha hq⟩⟩

/-- An available leaf holds no active authority. -/
theorem Fresh.leaf (h : Fresh s E) (hin : ∀ l ∈ E.available, l ∈ footprint s.P E.storage) {l j : Nat} {y : Authority} (hl : l ∈ E.available) (hj : s.A[j]? = some y) (ha : y.active = true) : y.holder ≠ .place l := fun he => by
  obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 (hin l hl)
  refine h.bare j y l hj ha he ⟨h₃, fun x hx => ?_⟩
  rw [mem_footprint_leaf h₂ h₁] at hx; rw [hx]; exact hl

/-! ## The end of the storage -/

/-- No leaf of the place is `Init`, and no active authority is held at one of its nodes. -/
structure Drained (s : S3) (p : Nat) : Prop where
  uninit : ∀ l ∈ footprint s.P p, s.I l ≠ .init
  bare : ∀ (j : Nat) (y : Authority) (q : Nat), s.A[j]? = some y → y.active = true → y.holder = .place q → ¬ partOf s.P q p

/-- **One O12 of the whole place drains it** (TS-046; S1 §69, effect): no leaf had to be initialized, and every old value is lost there. -/
theorem endUse_drained {p : Nat} (h : EndUseStep k p s (.ok s')) : Drained s' p := by
  refine ⟨fun l hl => ?_, fun j y q hj ha hq hp => ?_⟩
  · have hP : s'.P = s.P := by obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
    rw [hP] at hl; rw [endUse_uninit h l hl]; nofun
  · obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact (EndFree.endUse_active hj ha).2.1 (by rw [hq]; exact hp)

/-- A promised place of a drained storage is bare, and its leaves are not `Init`. -/
theorem Drained.fresh (h : Drained s E.storage) (hin : ∀ l ∈ E.available, l ∈ footprint s.P E.storage) : Fresh s E := ⟨fun l hl => h.uninit l (hin l hl), fun j y q hj ha hq hp => h.bare j y q hj ha hq hp.1⟩

/-! ## The registration and the reset -/

variable {L L' : LState} {i : Nat}

/-- **The O12 of the whole `storage` place, then the O17, establish the invariant** (TS-046, TS-047), with every leaf available: the old values are lost at the O12, those of the caller included, even where nothing is ever issued. -/
theorem init_fresh {others : List (List Nat)} {storage internal : Nat} (hE : EndUseStep k storage s (.ok L.kern)) (hN : NewArenaStep others storage internal L (.ok L')) :
    ∃ E, L'.arenas[L.arenas.length]? = some E ∧ E.storage = storage ∧ E.internal = internal ∧ E.issued = [] ∧ (∀ l, l ∈ E.available ↔ l ∈ footprint L'.kern.P storage) ∧ Fresh L'.kern E := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hN
  exact ⟨⟨storage, internal, footprint L.kern.P storage, []⟩, by simp [newArenaEff], rfl, rfl, rfl, fun _ => Iff.rfl, Drained.fresh (endUse_drained hE) fun _ h => h⟩

/-- **The O12 of the whole `storage` place, then the O19, establish it again** (TS-046, TS-047), whatever the contents and the issuances were before. -/
theorem reset_fresh (hE : L.arenas[i]? = some E) (hU : EndUseStep k E.storage s (.ok L.kern)) (hR : ResetD i L (.ok L')) :
    L'.arenas[i]? = some (resetMeta L.kern E) ∧ (∀ l, l ∈ (resetMeta L.kern E).available ↔ l ∈ footprint L'.kern.P E.storage) ∧ Fresh L'.kern (resetMeta L.kern E) := by
  obtain ⟨hk, hE', hP, hI, -, hA, hn⟩ := reset_effect hE hR
  have hd := endUse_drained hU
  refine ⟨hE', fun l => by rw [hP]; exact Iff.rfl, Drained.fresh (E := resetMeta L.kern E) ⟨fun l hl => ?_, fun j y q hj ha hq hp => ?_⟩ fun l hl => by rw [hP]; exact hl⟩
  · rw [hI]; exact hd.uninit l (by rw [hP] at hl; exact hl)
  · have hlt : j < L.kern.A.length := by
      refine Nat.lt_of_not_le fun hle => ?_
      rcases Nat.eq_or_lt_of_le hle with e | hlt
      · subst e; exact hn ⟨y, hj, ha⟩
      · rw [hk] at hj
        have := lt_of_getElem? hj
        simp [resetKEff] at this; omega
    rw [hA j hlt] at hj
    exact hd.bare j y q hj ha hq (by rw [hP] at hp; exact hp)

/-- **An O19 alone does not establish the invariant** (TS-044, TS-047: "O17 and O19 alone cannot prove it"): a leaf that is `Init` before it is available and `Init` after it. -/
theorem reset_keeps_content (hE : L.arenas[i]? = some E) (hR : ResetD i L (.ok L')) {l : Nat} (hl : l ∈ footprint L.kern.P E.storage) (hI : L.kern.I l = .init) : ¬ Fresh L'.kern (resetMeta L.kern E) := fun h => by
  obtain ⟨-, -, -, hI', -⟩ := reset_effect hE hR
  exact h.uninit l hl (by rw [hI']; exact hI)

/-- Nor does an O17 alone. -/
theorem register_keeps_content {others : List (List Nat)} {storage internal : Nat} (hN : NewArenaStep others storage internal L (.ok L')) {l : Nat} (hl : l ∈ footprint L.kern.P storage) (hI : L.kern.I l = .init) :
    ∀ E, L'.arenas[L.arenas.length]? = some E → ¬ Fresh L'.kern E := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hN
  intro E hE h
  simp only [newArenaEff, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hE
  subst hE
  exact h.uninit l hl hI

/-! ## The issue -/

/-- The place `q` of the storage is emitted by the issue of the region: all its leaves are in it. -/
def Emitted (s : S3) (E : ArenaEntry) (region : List Nat) (q : Nat) : Prop := partOf s.P q E.storage ∧ ∀ l ∈ footprint s.P q, l ∈ region

/-- **A successful O18 keeps the invariant, and gives it for each place that it emits** (TS-047, item 4: "Carry the pre-issue invariant over to the actual emitted places immediately before construction or exposure"): in the state after it, no leaf of the region is `Init`, and no active authority is held at a node of an emitted place. The
destination is outside the storage: it is a premise of the library contract (TS-045), and S1 §77.2 asks only that it be outside the region. -/
theorem issue_fresh {region : List Nat} {dst : Nat} (hE : L.arenas[i]? = some E) (hF : Fresh L.kern E) (hin : ∀ l ∈ E.available, l ∈ footprint L.kern.P E.storage) (hI : IssueD k i region dst L (.ok L')) (hd : ¬ partOf L.kern.P dst E.storage) :
    L'.arenas[i]? = some (issueMeta L.kern E region) ∧ Fresh L'.kern (issueMeta L.kern E region) ∧
      ((∀ l ∈ region, L'.kern.I l ≠ .init) ∧ ∀ q, Emitted L'.kern E region q → ∀ (j : Nat) (y : Authority), L'.kern.A[j]? = some y → y.active = true → y.holder ≠ .place q) := by
  obtain ⟨hk, hE', -, hA, hI', -, -⟩ := issue_effect hE hI
  have hav : ∀ l ∈ region, l ∈ E.available := by
    cases hI with | ok hE₁ _ hav _ _ => rw [hE] at hE₁; cases hE₁; exact hav
  have hP : L'.kern.P = L.kern.P := by rw [hk]; rfl
  have hne : ∀ l ∈ E.available, l ≠ dst := fun l hl e => hd (e ▸ (mem_footprint.1 (hin l hl)).2.2)
  -- an active authority at a node of the storage was there before
  have old : ∀ {j : Nat} {y : Authority} {q : Nat}, L'.kern.A[j]? = some y → y.holder = .place q → partOf L.kern.P q E.storage → L.kern.A[j]? = some y := fun {j y q} hj hq hp => by
    by_cases hlt : j < L.kern.A.length
    · rw [← hA j hlt]; exact hj
    · rw [hk] at hj
      have : j = L.kern.A.length := by
        have := lt_of_getElem? hj
        simp [issueKEff] at this; omega
      subst this
      simp only [issueKEff, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; cases hq; exact absurd hp hd
  refine ⟨hE', ⟨fun l hl => ?_, fun j y q hj ha hq hp => ?_⟩, fun l hl => ?_, fun q hq j y hj ha hh => ?_⟩
  · have hl := (List.mem_filter.1 hl).1
    rw [hI' l (hne l hl)]; exact hF.uninit l hl
  · have hp' : partOf L.kern.P q E.storage := by have := hp.1; rw [hP] at this; exact this
    refine hF.bare j y q (old hj hq hp') ha hq ⟨hp', fun l hl => ?_⟩
    exact (List.mem_filter.1 (hp.2 l (by rw [hP]; exact hl))).1
  · rw [hI' l (hne l (hav l hl))]; exact hF.uninit l (hav l hl)
  · have hp' : partOf L.kern.P q E.storage := by have := hq.1; rw [hP] at this; exact this
    exact hF.bare j y q (old hj hh hp') ha hh ⟨hp', fun l hl => hav l (hq.2 l (by rw [hP]; exact hl))⟩

/-! ## What an operation of the client can install -/

/-- The operation puts an authority at the place `q`: an O8 into it, an O4 whose destination has `q` at the place of a part of the source, or an O14 whose storage `q` owns (S1 §63, §65, §71, effects). -/
def Installs (s : S3) (q : Nat) : KernelOp → Prop
  | .store _ p => q = p
  | .transfer src dst => ∃ p, partOf s.P p src ∧ mvTo s.P src dst (.place p) = .place q
  | .alloc _ ow _ => q = ow
  | _ => False

/-- **No other operation puts an active authority at a place** (S1 §60–§75, effects): one that is active there after a successful operation was there before, or the operation has installed it. -/
theorem installs_only {op : KernelOp} (h : op.Step k s (.ok s')) {j q : Nat} {y : Authority} (hj : s'.A[j]? = some y) (ha : y.active = true) (hq : y.holder = .place q) (hn : ¬ Installs s q op) : ∃ y', s.A[j]? = some y' ∧ y'.active = true ∧ y'.holder = .place q := by
  -- an operation that appends authorities: an appended one is not held at `q`
  have app : ∀ {l : List Authority}, (s.A ++ l)[j]? = some y → (∀ z ∈ l, z.holder ≠ .place q) → ∃ y', s.A[j]? = some y' ∧ y'.active = true ∧ y'.holder = .place q := fun {l} hj hl => by
    by_cases hlt : j < s.A.length
    · rw [List.getElem?_append_left hlt] at hj; exact ⟨y, hj, ha, hq⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
      exact absurd hq (hl y (List.mem_of_getElem? hj))
  have same : s'.A = s.A → ∃ y', s.A[j]? = some y' ∧ y'.active = true ∧ y'.holder = .place q := fun e => ⟨y, by rw [← e]; exact hj, ha, hq⟩
  -- the roots of a new shape are held by its owner
  have roots : ∀ (ls : LocalShape) (hd : Holder) (i : Nat), shapeOwner ls.toShape hd i = hd := fun ls hd i => by
    unfold shapeOwner LocalShape.toShape
    rw [List.getElem?_map]; cases ls[i]? <;> rfl
  cases op with
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact app hj fun z hz => by cases List.mem_singleton.1 hz; nofun
  | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact app hj fun z hz => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; nofun
  | release a =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
    obtain ⟨x, hx, -⟩ := hp.active
    rw [releaseEff_eq hx] at hj
    have hj : (s.A.set a { x with active := false })[j]? = some y := hj
    by_cases e : a = j
    · subst e; rw [List.getElem?_set_self (lt_of_getElem? hx)] at hj; cases hj; cases ha
    · rw [List.getElem?_set_ne e] at hj; exact ⟨y, hj, ha, hq⟩
  | transfer src dst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have hj : (s.A.map fun y => if heldIn s.P src y.holder then { y with holder := mvTo s.P src dst y.holder } else y)[j]? = some y := hj
    rw [List.getElem?_map] at hj
    obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 hj
    split at e
    · rename_i hh
      subst e
      cases hzh : z.holder with
      | frame f => rw [hzh] at hh; exact absurd hh id
      | place p => rw [hzh] at hh; exact absurd ⟨p, hh, by rw [← hzh]; exact hq⟩ hn
    · subst e; exact ⟨z, hz, ha, hq⟩
  | depend | read | write | writeShared | pin | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same rfl
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have hj : (mapI (fun j y => if j ∈ ps then { y with holder := .frame s.nF } else y) 0 s.A ++ (rootIdx ls.toShape).map fun i => (⟨.modify, none, footprint (enterP s ls) (s.P.length + i), shapeOwner ls.toShape (.frame s.nF) i, true⟩ : Authority))[j]? = some y := hj
    by_cases hlt : j < s.A.length
    · rw [List.getElem?_append_left (by rw [length_mapI]; exact hlt), getElem?_mapI] at hj
      obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 hj
      split at e
      · subst e; cases hq
      · subst e; exact ⟨z, hz, ha, hq⟩
    · rw [List.getElem?_append_right (by rw [length_mapI]; exact Nat.le_of_not_lt hlt)] at hj
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hj)
      rw [show (shapeOwner ls.toShape (.frame s.nF) i) = .frame s.nF from roots ls _ i] at hq; cases hq
  | exit =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have hj : (mapI (exitG s s.F.tail) 0 s.A)[j]? = some y := hj
    rw [getElem?_mapI] at hj
    obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 hj
    unfold exitG at e
    split at e
    · split at e <;> subst e <;> exact ⟨z, hz, ha, hq⟩
    · subst e; cases ha
  | endUse p => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨y, (EndFree.endUse_active hj ha).1, ha, hq⟩
  | free p a => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨y, (EndFree.free_active hj ha).1, ha, hq⟩
  | alloc pr ow ls =>
    cases h with
    | ok =>
      refine app hj fun z hz => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      show shapeOwner _ _ _ ≠ _
      rw [roots]; exact fun e => hn (Holder.place.inj e).symm
  | store a p =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
    have hd := hp.derivedHeld
    cases hx : s.A[a]? with
    | none => rw [hx] at hd; exact hd.elim
    | some x =>
      rw [storeEff_eq hx] at hj
      have hj : (s.A.set a { x with holder := .place p })[j]? = some y := hj
      by_cases e : a = j
      · subst e; rw [List.getElem?_set_self (lt_of_getElem? hx)] at hj; cases hj; exact absurd (Holder.place.inj hq).symm hn
      · rw [List.getElem?_set_ne e] at hj; exact ⟨y, hj, ha, hq⟩

/-- No operation makes a place a part of a former one: a part of the storage after it was one before (S1 §40; §71, §72, effects). -/
theorem kstep_part (h : KStep k s s') {p q : Nat} (hp : p < s.P.length) (hq : partOf s'.P q p) : partOf s.P q p := by
  have shape : ∀ {hd : Holder} {ls : List (Option Nat × Option Nat × Nat)}, ShapeOK s.P.length ls → partOf (shapeP s.P hd ls) q p → partOf s.P q p := fun {hd ls} hok hq => by
    by_cases hlt : q < s.P.length
    · refine ⟨hlt, hq.2.imp id fun hc => ?_⟩
      rwa [chain_congr fun j hj => parentOf_shapeP_lt (Nat.lt_of_le_of_lt hj hlt)] at hc
    · rcases hq.2 with rfl | hc
      · exact absurd hp hlt
      · have := chainF_shapeP_ge hok _ _ (Nat.le_of_not_lt hlt) _ hc; omega
  cases h with
  | transfer hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact (transfer_partOf s _ _ q p).1 hq
  | enter hs => obtain ⟨hp', rfl⟩ := Guarded.ok_iff.1 hs; exact shape hp'.localsOK hq
  | alloc hs => cases hs with | ok hst _ => exact shape hst.shapeOK hq
  | release hs =>
    obtain ⟨hp', rfl⟩ := Guarded.ok_iff.1 hs
    obtain ⟨x, hx, -⟩ := hp'.active
    rw [releaseEff_eq hx] at hq; exact hq
  | store hs =>
    obtain ⟨hp', rfl⟩ := Guarded.ok_iff.1 hs
    have hd := hp'.derivedHeld
    rename_i a d
    cases hx : s.A[a]? with
    | none => rw [hx] at hd; exact hd.elim
    | some x => rw [storeEff_eq hx] at hq; exact hq
  | derive hs | split hs | depend hs | exit hs | read hs | write hs | writeShared hs | pin hs | unpin hs | endUse hs | free hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact hq

/-- No operation removes a place (S1 §60–§75, effects). -/
theorem kstep_places (h : KStep k s s') : s.P.length ≤ s'.P.length := by
  have shape : ∀ (hd : Holder) (ls : List (Option Nat × Option Nat × Nat)), s.P.length ≤ (shapeP s.P hd ls).length := fun hd ls => by simp [shapeP]
  cases h with
  | transfer hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; simp [transferEff]
  | enter hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact shape _ _
  | alloc hs => cases hs with | ok => exact shape _ _
  | release hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; unfold releaseEff; split <;> exact Nat.le_refl _
  | store hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; unfold storeEff; split <;> exact Nat.le_refl _
  | derive hs | split hs | depend hs | exit hs | read hs | write hs | writeShared hs | pin hs | unpin hs | endUse hs | free hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact Nat.le_refl _

/-! ## The access of the library to its storage -/

/-- The place `q` goes with the value at `p`: it is a part of it, or a part of a storage that it owns (S1 §40). -/
def Inside (P : List Place) (p q : Nat) : Prop := partOf P q p ∨ OwnedIn P p q

instance (P : List Place) (p q : Nat) : Decidable (Inside P p q) := by unfold Inside; infer_instance

/-- The operation pins the leaf `l`: an O15 of a place that contains it (S1 §74). -/
def Pins (s : S3) (l : Nat) : KernelOp → Prop
  | .pin p => l ∈ footprint s.P p
  | _ => False

instance (s : S3) (l : Nat) (op : KernelOp) : Decidable (Pins s l op) := by unfold Pins; split <;> infer_instance

/-- **The operation loses the access of the library to its storage** (TS-045: "Preserve the actual route through `internal` and all supports"), where `v` is the arena value, the place that holds `internal`. It reads the request and the state before it:

* an O3 of `internal`;
* an O12 or an O13 of a value that the arena value goes with; an O13 of a unit with a leaf of the storage;
* the O7 of the frame of the arena value, which is not usable without this frame;
* an O4 that takes the arena value along, to a place that overlaps the storage or that the storage owns (TS-045: "keeps the arena holder … outside the administered storage"). Another O4 of the arena value is no loss. -/
def Loses (s : S3) (E : ArenaEntry) (v : Nat) : KernelOp → Prop
  | .release a => a = E.internal
  | .endUse p => Inside s.P p v
  | .free p _ => Inside s.P p v ∨ ∃ l ∈ footprint s.P E.storage, Inside s.P p l
  | .exit => ¬ ({ s with F := s.F.tail } : S3).Usable v
  | .transfer src dst => Inside s.P src v ∧ (overlap s.P E.storage dst ∨ OwnedIn s.P E.storage dst)
  | _ => False

instance (s : S3) (E : ArenaEntry) (v : Nat) (op : KernelOp) : Decidable (Loses s E v op) := by unfold Loses; split <;> infer_instance

/-- **What the library contract admits of the client** (TS-045, TS-047), on the request and the state before it: no write, no installation at a node of a promised place and no pin of an available position, and no loss of the access through `internal`. -/
structure Admits (s : S3) (E : ArenaEntry) (op : KernelOp) : Prop where
  writes : ∀ l ∈ E.available, ¬ op.Writes s l
  installs : ∀ q, Promised s E q → ¬ Installs s q op
  pins : ∀ l ∈ E.available, ¬ Pins s l op
  keeps : ∀ v, arenaValue s E = some v → ¬ Loses s E v op

/-- **The access of the library**: `internal` is active with its own mode `Modify` and exactly the footprint of the usable `storage` (S1 §55, `ArenaInv`), and the arena value that holds it does not go with the storage. -/
structure Access (s : S3) (E : ArenaEntry) : Prop where
  inv : EntryInv s E
  outside : ∃ v, arenaValue s E = some v ∧ ¬ Inside s.P E.storage v

theorem arenaValue_some {v : Nat} : arenaValue s E = some v ↔ ∃ y, s.A[E.internal]? = some y ∧ y.holder = .place v := by
  unfold arenaValue
  cases s.A[E.internal]? with
  | none => simp
  | some y => cases h : y.holder <;> simp [h]

/-- Two places with a common part have a common leaf. -/
theorem overlap_of_part (hw : WF3 s) {q a b : Nat} (h₁ : partOf s.P q a) (h₂ : partOf s.P q b) : overlap s.P a b := by
  obtain ⟨l, hl⟩ := exists_mem_footprint hw _ q (Nat.lt_succ_self _) h₁.1
  exact ⟨l, footprint_sub hw h₁ hl, footprint_sub hw h₂ hl⟩

/-- The parts of a storage have one owner, so what owns one owns the other. -/
theorem owned_part (hw : WF3 s) {p q r : Nat} (hq : partOf s.P q r) (h : OwnedIn s.P p q) : OwnedIn s.P p r := by
  obtain ⟨pq, pr, h₁, h₂, h₃⟩ := hw.ownerOf hq
  cases h with
  | direct g₁ g₂ g₃ => rw [h₁] at g₁; cases g₁; exact .direct h₂ (h₃ ▸ g₂) g₃
  | step g₁ g₂ g₃ => rw [h₁] at g₁; cases g₁; exact .step h₂ (h₃ ▸ g₂) g₃

/-- **What a place owns after an O4**: it owned it before, or the value that moved owned it and its destination meets this place or goes with it (S1 §63, effect). -/
theorem transfer_owned (hw : WF3 s) {src dst r q : Nat} (hd : dst < s.P.length) (h : OwnedIn (transferEff s src dst).P r q) : OwnedIn s.P r q ∨ (OwnedIn s.P src q ∧ (overlap s.P r dst ∨ OwnedIn s.P r dst)) := by
  induction h with
  | @direct q o pl hpl ho hp =>
    rw [transfer_P_get] at hpl
    obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.1 hpl
    have hp := (transfer_partOf s src dst _ _).1 hp
    by_cases hh : heldIn s.P src p₀.owner
    · obtain ⟨o', e, hr⟩ := mvTo_part hw hd hh
      rw [ite_eq_left hh] at ho
      have ho : mvTo s.P src dst p₀.owner = .place o := ho
      rw [e] at ho; cases ho
      cases e' : p₀.owner with
      | frame g => rw [e'] at hh; exact hh.elim
      | place o₀ => rw [e'] at hh; exact .inr ⟨.direct hp₀ e' hh, .inl (overlap_of_part hw hp hr)⟩
    · rw [ite_eq_right hh] at ho; exact .inl (.direct hp₀ ho hp)
  | @step q o pl hpl ho _ ih =>
    rw [transfer_P_get] at hpl
    obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.1 hpl
    by_cases hh : heldIn s.P src p₀.owner
    · obtain ⟨o', e, hr⟩ := mvTo_part hw hd hh
      rw [ite_eq_left hh] at ho
      have ho : mvTo s.P src dst p₀.owner = .place o := ho
      rw [e] at ho; cases ho
      cases e' : p₀.owner with
      | frame g => rw [e'] at hh; exact hh.elim
      | place o₀ => rw [e'] at hh; exact .inr ⟨.direct hp₀ e' hh, ih.elim (fun h => .inr (owned_part hw hr h)) And.right⟩
    · rw [ite_eq_right hh] at ho
      exact ih.imp (.step hp₀ ho) fun h => ⟨.step hp₀ ho h.1, h.2⟩

/-- Where the former places are the same, nothing new goes with a former place. -/
theorem inside_back (hw : WF3 s) (hk : KStep k s s') (hP : ∀ q < s.P.length, s'.P[q]? = s.P[q]?) {r q : Nat} (hr : r < s.P.length) (hq : q < s.P.length) (h : Inside s'.P r q) : Inside s.P r q := by
  rcases h with h | h
  · exact .inl (kstep_part hk hr h)
  refine .inr ?_
  induction h with
  | direct g₁ g₂ g₃ => rw [hP _ hq] at g₁; exact .direct g₁ g₂ (kstep_part hk hr g₃)
  | step g₁ g₂ _ ih => rw [hP _ hq] at g₁; exact .step g₁ g₂ (ih (hw.owners.2.1 _ _ _ g₁ g₂))

/-- **No other operation loses the access** (S1 §60–§75, effects): after a successful operation that `Loses` does not hold, `internal` is active, and the place that holds it does not go with the storage. -/
theorem access_kept {op : KernelOp} (hw : WF3 s) (hA : Access s E) (h : op.Step k s (.ok s')) (hn : ∀ v, arenaValue s E = some v → ¬ Loses s E v op) : s'.Active E.internal ∧ ∃ v, arenaValue s' E = some v ∧ ¬ Inside s'.P E.storage v := by
  obtain ⟨v, hv, hout⟩ := hA.outside
  have hn := hn v hv
  obtain ⟨y, hy, hh⟩ := arenaValue_some.1 hv
  have ya : y.active = true := by obtain ⟨y', hy', ya⟩ := hA.inv.1.active; rw [hy] at hy'; cases hy'; exact ya
  have hlt : E.internal < s.A.length := lt_of_getElem? hy
  have hsu : E.storage < s.P.length := hA.inv.1.storageUsable.lt
  have hvu : s.Usable v := by have := hw.holders _ y hy ya; rw [hh] at this; exact this
  have hk : KStep k s s' := kstep_iff.2 ⟨op, h⟩
  -- the same authority, with the same holder, on the same former places
  have same : s'.A[E.internal]? = some y → (∀ q < s.P.length, s'.P[q]? = s.P[q]?) → s'.Active E.internal ∧ ∃ v, arenaValue s' E = some v ∧ ¬ Inside s'.P E.storage v := fun h₁ h₂ =>
    ⟨⟨y, h₁, ya⟩, v, arenaValue_some.2 ⟨y, h₁, hh⟩, fun hi => hout (inside_back hw hk h₂ hsu hvu.lt hi)⟩
  have app : ∀ {l : List Authority}, (s.A ++ l)[E.internal]? = some y := fun {l} => by rw [List.getElem?_append_left hlt]; exact hy
  have shape : ∀ {hd : Holder} {ls : List (Option Nat × Option Nat × Nat)}, ∀ q < s.P.length, (shapeP s.P hd ls)[q]? = s.P[q]? := fun {hd ls} q hq => List.getElem?_append_left hq
  cases op with
  | derive | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same app fun _ _ => rfl
  | depend | read | write | writeShared | pin | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same hy fun _ _ => rfl
  | alloc => cases h with | ok => exact same app shape
  | release a =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
    obtain ⟨x, hx, -⟩ := hp.active
    rw [releaseEff_eq hx] at same ⊢
    exact same (by show (s.A.set a _)[E.internal]? = _; rw [List.getElem?_set_ne hn]; exact hy) fun _ _ => rfl
  | store a p =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
    have hd := hp.derivedHeld
    cases hx : s.A[a]? with
    | none => rw [hx] at hd; exact hd.elim
    | some x =>
      rw [hx] at hd
      rw [storeEff_eq hx] at same ⊢
      have hne : a ≠ E.internal := fun e => by subst e; rw [hy] at hx; cases hx; have := hd.2.2; rw [hh] at this; cases this
      exact same (by show (s.A.set a _)[E.internal]? = _; rw [List.getElem?_set_ne hne]; exact hy) fun _ _ => rfl
  | enter ps ls =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
    have hne : E.internal ∉ ps := fun hm => by have := hp.params _ hm; rw [hy] at this; have := this.2.1; rw [hh] at this; cases this
    refine same ?_ shape
    show (mapI _ 0 s.A ++ _)[E.internal]? = _
    rw [List.getElem?_append_left (by rw [length_mapI]; exact hlt), getElem?_mapI, hy]
    simp [hne]
  | exit =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have hsv : Survives s s.F.tail E.internal := by
      unfold Survives; rw [hy]; refine ⟨ya, ?_⟩; rw [hh]; exact Classical.not_not.1 hn
    have hg : ∃ y', (exitEff s).A[E.internal]? = some y' ∧ y'.active = true ∧ y'.holder = .place v := by
      refine ⟨exitG s s.F.tail E.internal y, by show (mapI _ 0 s.A)[E.internal]? = _; rw [getElem?_mapI, hy, Nat.zero_add]; rfl, ?_⟩
      unfold exitG; rw [ite_eq_left hsv]; split <;> exact ⟨ya, hh⟩
    obtain ⟨y', h₁, h₂, h₃⟩ := hg
    exact ⟨⟨y', h₁, h₂⟩, v, arenaValue_some.2 ⟨y', h₁, h₃⟩, hout⟩
  | endUse p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    refine same ?_ fun _ _ => rfl
    have h₁ : ¬ heldIn s.P p y.holder := by rw [hh]; exact fun h => hn (.inl h)
    have h₂ : HolderLive (endUseS s p) y.holder := by rw [hh]; exact Classical.byContradiction fun h => hn (.inr (EndFree.owned_of_endUseS hvu h))
    rw [endUseEff, EndFree.cleanup_get, EndFree.endUseS_get, hy]; simp [h₁, h₂]
  | free p a =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    refine same ?_ fun _ _ => rfl
    have h₁ : ¬ ((∃ l ∈ y.footprint, FreedPlace s.P p l) ∨ heldIn s.P p y.holder) := by
      rintro (⟨l, hl, hf⟩ | h)
      · exact hn (.inr ⟨l, (hA.inv.1.fpEq l).1 (by unfold S3.afp; rw [hy]; exact hl), hf⟩)
      · rw [hh] at h; exact hn (.inl (.inl h))
    have h₂ : HolderLive (freeS s p) y.holder := by rw [hh]; exact Classical.byContradiction fun h => hn (.inl (EndFree.freed_of_freeS hvu h))
    rw [freeEff, EndFree.cleanup_get, EndFree.freeS_get, hy]; simp only [Option.map_some]; rw [ite_eq_right h₁, ite_eq_left h₂]
  | transfer src dst =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h
    have hd : dst < s.P.length := hp.dstUsable.lt
    have hg : (transferEff s src dst).A[E.internal]? = some (if heldIn s.P src y.holder then { y with holder := mvTo s.P src dst y.holder } else y) := by
      show (s.A.map _)[E.internal]? = _; rw [List.getElem?_map, hy]; rfl
    by_cases hs : heldIn s.P src y.holder
    · -- the arena value moves: it is a part of the destination, which is apart from the storage
      obtain ⟨v', e, hv'⟩ := mvTo_part hw hd hs
      rw [ite_eq_left hs] at hg
      refine ⟨⟨_, hg, ya⟩, v', arenaValue_some.2 ⟨_, hg, e⟩, fun hi => hn ?_⟩
      have hs : Inside s.P src v := .inl (by rw [hh] at hs; exact hs)
      refine ⟨hs, ?_⟩
      rcases hi with hi | hi
      · exact .inl (overlap_of_part hw ((transfer_partOf s src dst _ _).1 hi) hv')
      · rcases transfer_owned hw hd hi with hi | ⟨-, hi⟩
        · exact .inr (owned_part hw hv' hi)
        · exact hi
    · rw [ite_eq_right hs] at hg
      refine ⟨⟨_, hg, ya⟩, v, arenaValue_some.2 ⟨_, hg, hh⟩, ?_⟩
      rintro (hi | hi)
      · exact hout (.inl ((transfer_partOf s src dst _ _).1 hi))
      · rcases transfer_owned hw hd hi with hi | ⟨h₁, h₂⟩
        · exact hout (.inr hi)
        · exact hn ⟨.inr h₁, h₂⟩

/-- **No other operation pins a leaf** (S1 §74, §75, effects). -/
theorem pins_only {op : KernelOp} (h : op.Step k s (.ok s')) {l : Nat} (hl : s.pin l = false) (hn : ¬ Pins s l op) : s'.pin l = false := by
  cases op with
  | pin p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have hn : l ∉ footprint s.P p := hn
    show (s.pins ++ [_]).any _ = false
    rw [List.any_append, show s.pins.any _ = false from hl]; simpa using hn
  | unpin o =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    refine List.any_eq_false.2 fun z hz => ?_
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hz
    have hj : (s.pins.modify o fun ob => { ob with active := false })[j]? = some z := hj
    rw [List.getElem?_modify] at hj
    obtain ⟨z₀, hz₀, e⟩ := Option.map_eq_some_iff.1 hj
    have := List.any_eq_false.1 (show s.pins.any _ = false from hl) z₀ (List.mem_of_getElem? hz₀)
    split at e
    · subst e; simp
    · subst e; exact this
  | release a => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; unfold releaseEff; split <;> exact hl
  | store a p => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; unfold storeEff; split <;> exact hl
  | alloc => cases h with | ok => exact hl
  | _ => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact hl

/-! ## The boundaries of the protocol -/

/-- **The states at the boundaries of the library contract** of the entry `i` (TS-045, TS-046, TS-047), from a state that the kernel reaches. The exclusions of the contract are the premises of the rules, on the request and the state before it:

* `start`: one O12 of the whole storage, then the O17;
* `client`: an operation of the kernel that the contract admits (`Admits`): it writes, pins and installs nothing at an available position, and it does not lose the access through `internal`;
* `issue`: an O18 whose destination is outside the storage;
* `reset`: one O12 of the whole storage, then the O19. -/
inductive Serves (k : K) (statics : Statics) (i : Nat) : LState → Prop where
  | start {s : S3} {L L' : LState} {others : List (List Nat)} {storage internal : Nat} : Reachable k statics s → EndUseStep k storage s (.ok L.kern) → L.arenas.length = i → NewArenaStep others storage internal L (.ok L') → Serves k statics i L'
  | client {L : LState} {E : ArenaEntry} {op : KernelOp} {s' : S3} : Serves k statics i L → L.arenas[i]? = some E → op.Step k L.kern (.ok s') → Admits L.kern E op → Serves k statics i ⟨s', L.arenas⟩
  | issue {L L' : LState} {E : ArenaEntry} {region : List Nat} {dst : Nat} : Serves k statics i L → L.arenas[i]? = some E → IssueD k i region dst L (.ok L') → ¬ partOf L.kern.P dst E.storage → Serves k statics i L'
  | reset {L L' : LState} {E : ArenaEntry} {s₁ : S3} : Serves k statics i L → L.arenas[i]? = some E → EndUseStep k E.storage L.kern (.ok s₁) → ResetD i ⟨s₁, L.arenas⟩ (.ok L') → Serves k statics i L'

variable {statics : Statics}

/-- **The invariant holds at every boundary** (TS-047: "Maintain this invariant at every exposed boundary"), for a storage that exists, whose available leaves are its own. -/
theorem serves_fresh (h : Serves k statics i L) : ∃ E, L.arenas[i]? = some E ∧ E.storage < L.kern.P.length ∧ (∀ l ∈ E.available, l ∈ footprint L.kern.P E.storage) ∧ Fresh L.kern E := by
  induction h with
  | @start s₀ L₀ L' others storage internal _ hU hi hN =>
    subst hi
    obtain ⟨E, h₁, h₂, -, -, h₃, h₄⟩ := init_fresh hU hN
    refine ⟨E, h₁, ?_, fun l hl => by rw [h₂]; exact (h₃ l).1 hl, h₄⟩
    obtain ⟨hp, he⟩ := Guarded.ok_iff.1 hU
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hN
    rw [h₂]; show _ < L₀.kern.P.length; rw [he]; exact hp.usable.lt
  | @client L E op s' _ hE hs hc ih =>
    obtain ⟨E', hE', hlt, hin, hF⟩ := ih
    rw [hE] at hE'; cases hE'
    have hk : KStep k L.kern s' := kstep_iff.2 ⟨op, hs⟩
    refine ⟨E, hE, ?_, fun l hl => (kstep_fp hk hlt l).2 (hin l hl), fun l hl hI => hc.writes l hl (init_only_by_writes hs (hF.uninit l hl) hI), fun j y q hj ha hq hp => ?_⟩
    · exact Nat.lt_of_lt_of_le hlt (kstep_places hk)
    · have h₁ : partOf L.kern.P q E.storage := kstep_part hk hlt hp.1
      have h₂ : Promised L.kern E q := ⟨h₁, fun l hl => hp.2 l ((kstep_fp hk h₁.1 l).2 hl)⟩
      obtain ⟨y', hy', ha', hq'⟩ := installs_only hs hj ha hq (hc.installs q h₂)
      exact hF.bare j y' q hy' ha' hq' h₂
  | issue _ hE hI hd ih =>
    obtain ⟨E', hE', hlt, hin, hF⟩ := ih
    rw [hE] at hE'; cases hE'
    obtain ⟨h₁, h₂, -⟩ := issue_fresh hE hF hin hI hd
    obtain ⟨hk, -⟩ := issue_effect hE hI
    refine ⟨_, h₁, by rw [hk]; exact hlt, fun l hl => ?_, h₂⟩
    rw [hk]; exact hin l (List.mem_filter.1 hl).1
  | @reset L L' E s₁ _ hE hU hR ih =>
    obtain ⟨h₁, h₂, h₃⟩ := reset_fresh (L := ⟨s₁, L.arenas⟩) (s := L.kern) hE hU hR
    obtain ⟨-, he⟩ := Guarded.ok_iff.1 hU
    obtain ⟨-, -, hP, -⟩ := reset_effect (L := ⟨s₁, L.arenas⟩) hE hR
    obtain ⟨E', hE', hlt, -, -⟩ := ih
    rw [hE] at hE'; cases hE'
    exact ⟨_, h₁, by rw [hP, show (⟨s₁, L.arenas⟩ : LState).kern = s₁ from rfl, he]; exact hlt, fun l hl => (h₂ l).1 hl, h₃⟩

/-- The entry alone, as a library state: the invariants of S1 §55 are read entry by entry. -/
theorem entry_alone (h : EntryInv s E) : LInv ⟨s, [E]⟩ := fun F hF => by
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨y, hy, -⟩ := h.1.active
  exact ⟨lt_of_getElem? hy, fun _ => h⟩

/-- One O12 of the whole storage keeps the access (S1 §69, effect): the arena value does not go with the storage. -/
theorem access_after_end (hdd : DDSound k) (hst : StaticsOK statics) (hr : Reachable k statics s) (hA : Access s E) (hU : EndUseStep k E.storage s (.ok s')) : Access s' E := by
  have hw := (reachable_kinv hdd hst hr).1
  have hk : KStep k s s' := .endUse hU
  obtain ⟨ha, hv⟩ := access_kept (op := .endUse E.storage) hw hA hU fun v hv h => by
    obtain ⟨v', hv', hn⟩ := hA.outside; rw [hv] at hv'; cases hv'; exact hn h
  exact ⟨((lInv_kernel (L := ⟨s, [E]⟩) hk hw (reachable_kinv hdd hst (hr.step hk)).2.1.2.2 (entry_alone hA.inv)) E (List.mem_singleton_self _)).2 ha, hv⟩

/-- **At every boundary the library keeps its access** (TS-045, TS-046, TS-047): besides the freshness of the available positions (`serves_fresh`), `internal` is active, with its own mode `Modify` and exactly the footprint of the usable storage, its holder is outside the storage, and no available position is pinned. Domain: a kernel whose declared
separation is sound and a well-formed initialization (S1 §47, §80). -/
theorem serves_bound (hdd : DDSound k) (hst : StaticsOK statics) (h : Serves k statics i L) : Reachable k statics L.kern ∧ ∃ E, L.arenas[i]? = some E ∧ Fresh L.kern E ∧ Access L.kern E ∧ ∀ l ∈ E.available, L.kern.pin l = false := by
  -- no leaf of a place that an O12 ends is pinned
  have free : ∀ {s s' : S3} {p : Nat}, EndUseStep k p s (.ok s') → ∀ l ∈ footprint s.P p, s'.pin l = false := fun {s s' p} hU l hl => by
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hU
    exact (hp.notPinned l (List.mem_range.2 (mem_footprint.1 hl).1) (.inl hl)).1
  suffices h' : Reachable k statics L.kern ∧ ∃ E, L.arenas[i]? = some E ∧ Access L.kern E ∧ ∀ l ∈ E.available, L.kern.pin l = false by
    obtain ⟨hr, E, hE, hA, hp⟩ := h'
    obtain ⟨E', hE', -, -, hF⟩ := serves_fresh h
    rw [hE] at hE'; cases hE'
    exact ⟨hr, E, hE, hF, hA, hp⟩
  induction h with
  | @start s₀ L₀ L' others storage internal hr hU hi hN =>
    subst hi
    have hd := endUse_drained hU
    have hr' : Reachable k statics L₀.kern := hr.step (.endUse hU)
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hN
    refine ⟨hr', ⟨storage, internal, footprint L₀.kern.P storage, []⟩, by simp [newArenaEff], ⟨newEntry_inv hp.base, ?_⟩, fun l hl => ?_⟩
    · have h₁ := hp.base.internalAuth
      have h₂ := hp.base.heldByPlace
      cases hy : L₀.kern.A[internal]? with
      | none => rw [hy] at h₁; exact h₁.elim
      | some y =>
        rw [hy] at h₁ h₂
        have h₂ : y.holder.isPlace = true := h₂
        cases hh : y.holder with
        | frame f => rw [hh] at h₂; cases h₂
        | place v =>
          refine ⟨v, arenaValue_some.2 ⟨y, hy, hh⟩, ?_⟩
          rintro (hi | hi)
          · exact hd.bare _ y v hy h₁.1 hh hi
          · -- what the storage owned is dead after the O12
            have hu : L₀.kern.Usable v := by have := hp.base.wf3.holders _ y hy h₁.1; rw [hh] at this; exact this
            obtain ⟨-, he⟩ := Guarded.ok_iff.1 hU
            have hdead : L₀.kern.dead v = false := by cases hu <;> assumption
            have hi : OwnedIn L₀.kern.P storage v := hi
            rw [he] at hdead hi
            have : (s₀.dead v || decide (OwnedIn s₀.P storage v)) = false := hdead
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
            exact this.2 hi
    · have hl : l ∈ footprint L₀.kern.P storage := hl
      refine free hU l ?_
      obtain ⟨-, he⟩ := Guarded.ok_iff.1 hU
      rw [he] at hl; exact hl
  | @client L E op s' _ hE hs hc ih =>
    obtain ⟨hr, E', hE', hA, hp⟩ := ih
    rw [hE] at hE'; cases hE'
    have hk : KStep k L.kern s' := kstep_iff.2 ⟨op, hs⟩
    have hw := (reachable_kinv hdd hst hr).1
    obtain ⟨ha, hv⟩ := access_kept hw hA hs hc.keeps
    exact ⟨hr.step hk, E, hE, ⟨((lInv_kernel (L := ⟨L.kern, [E]⟩) hk hw (reachable_kinv hdd hst (hr.step hk)).2.1.2.2 (entry_alone hA.inv)) E (List.mem_singleton_self _)).2 ha, hv⟩, fun l hl => pins_only hs (hp l hl) (hc.pins l hl)⟩
  | @issue L L' E region dst _ hE hI _ ih =>
    obtain ⟨hr, E', hE', hA, hp⟩ := ih
    rw [hE] at hE'; cases hE'
    obtain ⟨hk, hE₁, -, hA', -⟩ := issue_effect hE hI
    obtain ⟨v, hv, hout⟩ := hA.outside
    obtain ⟨y, hy, hh⟩ := arenaValue_some.1 hv
    have hy' : L'.kern.A[E.internal]? = some y := (hA' _ (lt_of_getElem? hy)).trans hy
    have ha : L'.kern.Active E.internal := by obtain ⟨y', hy₁, ya⟩ := hA.inv.1.active; rw [hy] at hy₁; cases hy₁; exact ⟨y, hy', ya⟩
    have hP : L'.kern.P = L.kern.P := by rw [hk]; rfl
    cases hI with
    | @ok E₁ s₁ s₂ hE₂ hst' hav hsp hsto =>
      rw [hE] at hE₂; cases hE₂
      have hr' : Reachable k statics s₂ := (hr.step (.split hsp)).step (.store hsto)
      have hone := lInv_issue (L := ⟨L.kern, [E]⟩) (L' := ⟨s₂, [issueMeta L.kern E region]⟩) (i := 0) (.ok (E := E) rfl hst' hav hsp hsto) (entry_alone hA.inv)
      refine ⟨hr', _, hE₁, ⟨(hone _ (List.mem_singleton_self _)).2 ha, v, arenaValue_some.2 ⟨y, hy', hh⟩, by rw [hP]; exact hout⟩, fun l hl => ?_⟩
      have hpin : s₂.pins = L.kern.pins := by rw [show s₂ = issueKEff L.kern E region dst from hk]; rfl
      show s₂.pins.any _ = false
      rw [hpin]; exact hp l (List.mem_filter.1 hl).1
  | @reset L L' E s₁ _ hE hU hR ih =>
    obtain ⟨hr, E', hE', hA, -⟩ := ih
    rw [hE] at hE'; cases hE'
    have hA₁ := access_after_end hdd hst hr hA hU
    have hr₁ : Reachable k statics s₁ := hr.step (.endUse hU)
    obtain ⟨hk, hE₁, hP, -, -, hA', -⟩ := reset_effect (L := ⟨s₁, L.arenas⟩) hE hR
    obtain ⟨v, hv, hout⟩ := hA₁.outside
    obtain ⟨y, hy, hh⟩ := arenaValue_some.1 hv
    have hy' : L'.kern.A[E.internal]? = some y := (hA' _ (lt_of_getElem? hy)).trans hy
    have ha : L'.kern.Active E.internal := by obtain ⟨y', hy₁, ya⟩ := hA₁.inv.1.active; rw [hy] at hy₁; cases hy₁; exact ⟨y, hy', ya⟩
    cases hR with
    | @ok E₁ s₂ s₃ hE₂ hdv hrl hno =>
      rw [show (⟨s₁, L.arenas⟩ : LState).arenas[i]? = some E from hE] at hE₂; cases hE₂
      have hr' : Reachable k statics s₃ := (hr₁.step (.derive hdv)).step (.release hrl)
      have hone := lInv_reset (L := ⟨s₁, [E]⟩) (L' := ⟨s₃, [resetMeta s₁ E]⟩) (i := 0) (.ok (E := E) rfl hdv hrl hno) (entry_alone hA₁.inv)
      refine ⟨hr', _, hE₁, ⟨(hone _ (List.mem_singleton_self _)).2 ha, v, arenaValue_some.2 ⟨y, hy', hh⟩, by rw [hP]; exact hout⟩, fun l hl => ?_⟩
      have hpin : s₃.pins = s₁.pins := by rw [show s₃ = resetKEff s₁ E from hk]; rfl
      show s₃.pins.any _ = false
      rw [hpin]
      have hl : l ∈ footprint s₁.P E.storage := hl
      refine free hU l ?_
      obtain ⟨-, he⟩ := Guarded.ok_iff.1 hU
      rw [he] at hl; exact hl

/-! ## The conditions of the O19 after the O12 (TS-046) -/

/-- **What the O12 leaves of the conditions of the O19**, at a boundary of the contract (TS-046: "Before committing to the end establish both the O12 conditions and the ability to perform O19 in its result"). `internal` stays active by the contract (`serves_bound`). The caller still has to establish, before the O12, that no active derivative of
`internal` covers the storage and that no usable place depends on such an authority, and, in the result, that the current frame modifies the arena value: no rule of the contract gives it, since a client can be in another frame, or modify the arena value through an access that is stored in the storage and ends with it. -/
theorem reset_ready (hdd : DDSound k) (hst : StaticsOK statics) (hS : Serves k statics i L) (hE : L.arenas[i]? = some E) (hc : ∀ j ∈ List.range L.kern.A.length, E.internal ∈ L.kern.ancs j → L.kern.Active j → ∀ l ∈ L.kern.afp j, l ∉ footprint L.kern.P E.storage) (hn : ResetNoDeps L.kern E)
    (hU : EndUseStep k E.storage L.kern (.ok s')) (hm : MetaRight s' E) : ResetPre s' E := by
  obtain ⟨hreach, E', hE', -, hA, -⟩ := serves_bound hdd hst hS
  rw [hE] at hE'; cases hE'
  have ha := (access_after_end hdd hst hreach hA hU).inv.1.active
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hU
  generalize L.kern = s at *
  have hr : EndFree.OnlyReleases s (endUseEff s E.storage) := (EndFree.endUseS_releases s E.storage).trans (EndFree.cleanup_releases _)
  have hfp : ∀ j, (endUseEff s E.storage).afp j = s.afp j := fun j => by
    unfold S3.afp
    cases hz : (endUseEff s E.storage).A[j]? with
    | none =>
      have : s.A.length ≤ j := by rw [← hr.1]; exact List.getElem?_eq_none_iff.1 hz
      rw [List.getElem?_eq_none_iff.2 this]
    | some z => obtain ⟨y, hy, -, -, hf, -⟩ := hr.2 j z hz; rw [hy]; exact hf
  refine ⟨ha, hm, fun j hj hi hja l hl => ?_, fun q hq hu x hx hi l hl => ?_⟩
  · obtain ⟨z, hz, za⟩ := hja
    obtain ⟨y, hy, -, -, -, -, hact⟩ := hr.2 j z hz
    rw [hfp] at hl; rw [hr.ancs] at hi
    exact hc j (by rw [← hr.1]; exact hj) hi ⟨y, hy, hact za⟩ l hl
  · rw [hfp] at hl; rw [hr.ancs] at hi
    refine hn q hq (EndFree.endUseS_usable ((EndFree.cleanup_usable _ q).1 hu)) x ?_ hi l hl
    have hx : x ∈ if partOf s.P q E.storage then [] else s.D q := hx
    split at hx
    · cases hx
    · exact hx

end Ern.TypeSystem
