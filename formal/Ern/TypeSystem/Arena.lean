import Ern.MemoryModel.Arena

/-!
# The fresh typed arena (TS-044 to TS-047)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-044 to TS-047; S1 §69 and §76–§78. The contract of a library that promises fresh typed storage, on the relations of S1 for O12, O17, O18 and O19.

* `Fresh`: the invariant of TS-047: no available leaf is `Init`, and no active authority is held at a node of a place that is promised as fresh;
* `Drained`, `endUse_drained`: what one O12 of the whole `storage` place gives, whatever the initialization of its leaves was;
* `init_fresh`, `reset_fresh`: **an O17 or an O19 of a drained storage establishes the invariant**; `reset_keeps_content`, `register_keeps_content`: O17 and O19 alone do not;
* `issue_fresh`: **a successful O18 keeps it, and gives it for the emitted places**, if its destination is outside the storage;
* `Serves`, `serves_fresh`: the invariant at every boundary of the protocol. The exclusions of TS-045 and TS-047 are premises of its rules: a destination outside the storage, no write of an available position, and no installation there;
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

/-! ## The boundaries of the protocol -/

/-- **The states at the boundaries of the library contract** of the entry `i` (TS-045, TS-046, TS-047). The exclusions of the contract are the premises of the rules:

* `start`: one O12 of the whole storage, then the O17;
* `client`: an operation of the kernel that writes no available position, and that installs no authority at a node of a promised place: one that is active there was there before;
* `issue`: an O18 whose destination is outside the storage;
* `reset`: one O12 of the whole storage, then the O19. -/
inductive Serves (k : K) (i : Nat) : LState → Prop where
  | start {s : S3} {L L' : LState} {others : List (List Nat)} {storage internal : Nat} : EndUseStep k storage s (.ok L.kern) → L.arenas.length = i → NewArenaStep others storage internal L (.ok L') → Serves k i L'
  | client {L : LState} {E : ArenaEntry} {op : KernelOp} {s' : S3} : Serves k i L → L.arenas[i]? = some E → op.Step k L.kern (.ok s') → (∀ l ∈ E.available, ¬ op.Writes L.kern l) →
      (∀ (j : Nat) (y : Authority) (q : Nat), s'.A[j]? = some y → y.active = true → y.holder = .place q → Promised s' E q → ∃ (j' : Nat) (y' : Authority), L.kern.A[j']? = some y' ∧ y'.active = true ∧ y'.holder = .place q ∧ Promised L.kern E q) → Serves k i ⟨s', L.arenas⟩
  | issue {L L' : LState} {E : ArenaEntry} {region : List Nat} {dst : Nat} : Serves k i L → L.arenas[i]? = some E → IssueD k i region dst L (.ok L') → ¬ partOf L.kern.P dst E.storage → Serves k i L'
  | reset {L L' : LState} {E : ArenaEntry} {s₁ : S3} : Serves k i L → L.arenas[i]? = some E → EndUseStep k E.storage L.kern (.ok s₁) → ResetD i ⟨s₁, L.arenas⟩ (.ok L') → Serves k i L'

/-- **The invariant holds at every boundary** (TS-047: "Maintain this invariant at every exposed boundary"). -/
theorem serves_fresh (h : Serves k i L) : ∃ E, L.arenas[i]? = some E ∧ (∀ l ∈ E.available, l ∈ footprint L.kern.P E.storage) ∧ Fresh L.kern E := by
  induction h with
  | start hU hi hN =>
    subst hi
    obtain ⟨E, h₁, h₂, -, -, h₃, h₄⟩ := init_fresh hU hN
    exact ⟨E, h₁, fun l hl => by rw [h₂]; exact (h₃ l).1 hl, h₄⟩
  | @client L E op s' _ hE hs hw hb ih =>
    have hk : KStep k L.kern s' := kstep_iff.2 ⟨op, hs⟩
    obtain ⟨E', hE', hin, hF⟩ := ih
    rw [hE] at hE'; cases hE'
    refine ⟨E, hE, fun l hl => ?_, fun l hl hI => hw l hl (init_only_by_writes hs (hF.uninit l hl) hI), fun j y q hj ha hq hp => ?_⟩
    · exact (kstep_fp hk (footprint_lt (hin l hl)) l).2 (hin l hl)
    · obtain ⟨j', y', h₁, h₂, h₃, h₄⟩ := hb j y q hj ha hq hp
      exact hF.bare j' y' q h₁ h₂ h₃ h₄
  | issue _ hE hI hd ih =>
    obtain ⟨E', hE', hin, hF⟩ := ih
    rw [hE] at hE'; cases hE'
    obtain ⟨h₁, h₂, -⟩ := issue_fresh hE hF hin hI hd
    obtain ⟨hk, -⟩ := issue_effect hE hI
    refine ⟨_, h₁, fun l hl => ?_, h₂⟩
    rw [hk]; exact hin l (List.mem_filter.1 hl).1
  | @reset L L' E s₁ _ hE hU hR _ =>
    obtain ⟨h₁, h₂, h₃⟩ := reset_fresh (L := ⟨s₁, L.arenas⟩) (s := L.kern) hE hU hR
    exact ⟨_, h₁, fun l hl => (h₂ l).1 hl, h₃⟩

/-! ## The conditions of the O19 after the O12 (TS-046) -/

/-- **What the O12 leaves of the conditions of the O19** (TS-046: "Before committing to the end establish both the O12 conditions and the ability to perform O19 in its result"). The O12 adds no covering derivative and no dependency; what has to be established in its result is that `internal` is still active, and that the frame still modifies the arena value. -/
theorem reset_ready (h : ResetPre s E) (hU : EndUseStep k E.storage s (.ok s')) (ha : s'.Active E.internal) (hm : MetaRight s' E) : ResetPre s' E := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hU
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
    exact h.noCover j (by rw [← hr.1]; exact hj) hi ⟨y, hy, hact za⟩ l hl
  · rw [hfp] at hl; rw [hr.ancs] at hi
    refine h.noDeps q hq (EndFree.endUseS_usable ((EndFree.cleanup_usable _ q).1 hu)) x ?_ hi l hl
    have hx : x ∈ if partOf s.P q E.storage then [] else s.D q := hx
    split at hx
    · cases hx
    · exact hx

end Ern.TypeSystem
