import Ern.ControlFlow.Content
import Ern.ControlFlow.Shapes

/-!
# The structural projection of a creation (B7.3, R2)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.3 (R2), B7.5, B7.6; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C4, C5; `specs/ERN_Memory_Model_Specification_v0.1.md`, §43, §63.

* `Attained`: from the roles before the creation, what the new frame will reach: the yielded authorities, those that a transferred value carries, the root authorities of the storages that it owns, then what the places that they cover hold. The modes and the suspensions are not read, no legality is asked for, and no witness is an input. It is decided;
* `Grasped`: the same closure from a frame, read on an actual state;
* `attained_grasped`: on an actual creation, both agree on each authority that existed before it: the old positions keep their names, and the new ones are those of the destinations;
* `Unreached`: the rule of the witnesses, and what it gives on the published state.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-! ## The two closures -/

/-- **What the created frame will reach** (B7.3, R2), from the roles in the state `S` before the creation: `ps` are the yielded authorities, `gifts` the leaves of the accesses that are still to be acquired for it, and `srcs` the sources of the transfers. An authority that a part of a source holds goes with it, a root authority of a storage that it owns included; and
one that a place holds is reached if an authority so reached, or a gift, covers this whole place. -/
inductive Attained (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) : Nat → Prop where
  | given {a : Nat} {y : Authority} : S.A[a]? = some y → y.active = true → a ∈ ps → Attained S srcs ps gifts a
  | moved {a p src : Nat} {y : Authority} : S.A[a]? = some y → y.active = true → y.holder = .place p → src ∈ srcs → partOf S.P p src → Attained S srcs ps gifts a
  | gifted {a p : Nat} {y : Authority} {F : List Nat} : S.A[a]? = some y → y.active = true → y.holder = .place p → F ∈ gifts → (∀ l ∈ footprint S.P p, l ∈ F) → Attained S srcs ps gifts a
  | held {a p b : Nat} {y : Authority} : S.A[a]? = some y → y.active = true → y.holder = .place p → Attained S srcs ps gifts b → (∀ l ∈ footprint S.P p, l ∈ S.flat.afp b) → Attained S srcs ps gifts a

/-- One step of `Attained` (decision procedure for B7.3, R2). -/
def attainedR (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (E : Nat → Bool) (a : Nat) : Bool := match S.A[a]? with
  | some y => y.active && (decide (a ∈ ps) || match y.holder with
    | .frame _ => false
    | .place p => srcs.any (fun src => decide (partOf S.P p src)) || gifts.any (fun F => decide (∀ l ∈ footprint S.P p, l ∈ F)) || (List.range S.A.length).any fun b => decide (∀ l ∈ footprint S.P p, l ∈ S.flat.afp b) && E b)
  | none => false

section
variable {S : SC} {srcs ps : List Nat} {gifts : List (List Nat)}

theorem attainedR_rule : KRule S.A.length (attainedR S srcs ps gifts) where
  mono p q hpq a h := by
    unfold attainedR at h ⊢
    split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      refine ⟨h.1, h.2.imp_right fun h => ?_⟩
      split at h
      · cases h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
        exact h.imp_right fun ⟨b, hb, hc, he⟩ => ⟨b, hb, hc, hpq b he⟩
    · cases h
  bound p a h := by
    unfold attainedR at h
    split at h
    · exact lt_of_getElem? ‹_›
    · cases h
  loc p q hpq a := by
    unfold attainedR
    split
    · congr 2; split
      · rfl
      · congr 1; exact any_congr' fun b hb => by rw [hpq b (List.mem_range.1 hb)]
    · rfl

theorem attained_of_kiter : ∀ k a, kiter (attainedR S srcs ps gifts) k a = true → Attained S srcs ps gifts a
  | 0, _, h => by simp [kiter] at h
  | k + 1, a, h => by
    simp only [kiter, attainedR] at h
    split at h
    · rename_i y hy
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, h | h⟩ := h
      · exact .given hy ha h
      · split at h
        · cases h
        · rename_i p hp
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with (⟨src, h₁, h₂⟩ | ⟨F, h₁, h₂⟩) | ⟨b, -, h₂, h₃⟩
          · exact .moved hy ha hp h₁ h₂
          · exact .gifted hy ha hp h₁ h₂
          · exact .held hy ha hp (attained_of_kiter k b h₃) h₂
    · cases h

/-- **The computation is the rule, in both directions** (B7.3, R2), on every state and for all the operands, without any premise of legality. -/
theorem attained_iff {a : Nat} : Attained S srcs ps gifts a ↔ kiter (attainedR S srcs ps gifts) (S.A.length + 1) a = true := by
  refine ⟨fun h => ?_, attained_of_kiter _ a⟩
  have step : ∀ {a}, attainedR S srcs ps gifts (kiter (attainedR S srcs ps gifts) (S.A.length + 1)) a = true → kiter (attainedR S srcs ps gifts) (S.A.length + 1) a = true := fun h => by
    rw [← kiter_fix attainedR_rule]; exact h
  induction h with
  | given hy ha h => exact step (by simp [attainedR, hy, ha, h])
  | moved hy ha hp h₁ h₂ => exact step (by simp only [attainedR, hy, ha, hp, Bool.true_and, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]; exact .inr (.inl (.inl ⟨_, h₁, h₂⟩)))
  | gifted hy ha hp h₁ h₂ => exact step (by simp only [attainedR, hy, ha, hp, Bool.true_and, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]; exact .inr (.inl (.inr ⟨_, h₁, h₂⟩)))
  | @held _ _ b _ hy ha hp _ h₂ ih =>
    exact step (by
      simp only [attainedR, hy, ha, hp, Bool.true_and, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      exact .inr (.inr ⟨b, List.mem_range.2 (kiter_bound attainedR_rule _ _ ih), h₂, ih⟩))

instance (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (a : Nat) : Decidable (Attained S srcs ps gifts a) := decidable_of_iff _ attained_iff.symm

theorem Attained.active {a : Nat} (h : Attained S srcs ps gifts a) : S.flat.Active a := by
  cases h <;> exact ⟨_, by assumption, by assumption⟩

end

/-- **What the frame `f` reaches in the state `S`** (B7.3, R2; S1 §43 without the modes): what it holds, then what a place that one authority so reached covers whole holds. -/
inductive Grasped (S : SC) (f : Nat) : Nat → Prop where
  | base {a : Nat} {y : Authority} : S.A[a]? = some y → y.active = true → y.holder = .frame f → Grasped S f a
  | held {a p b : Nat} {y : Authority} : S.A[a]? = some y → y.active = true → y.holder = .place p → Grasped S f b → (∀ l ∈ footprint S.P p, l ∈ S.flat.afp b) → Grasped S f a

/-- Each exercise of the current frame of a context is in this closure (S1 §43): the closure forgets the modes and the suspensions. The converse fails, and nothing here gives an exercise. -/
theorem grasped_of_exercise {S : SC} {c a : Nat} {m : Mode} (h : (S.view c).ExercisableAt a m) : Grasped S (S.view c).top a := by
  induction h with
  | base hy ha _ hh => exact .base hy ha hh
  | @held a p b m y hy ha _ hh _ hcov ih =>
    refine .held hy ha hh ih fun l hl => ?_
    have := hcov l hl
    cases he : effective (S.view c) b l with
    | none => rw [he] at this; exact this.elim
    | some e =>
      obtain ⟨z, hz, -, hlz, -⟩ := effective_some he
      unfold S3.afp; rw [show S.flat.A[b]? = some z from hz]; exact hlz

/-! ## The holders after the transfers of a creation (S2 C5; S1 §63) -/

section
variable {a : Nat}

/-- An authority that a place holds, and that no source has, keeps its holder; one that a part of a source holds goes to a destination. -/
theorem transfers_holder {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin a T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) →
    ∀ {j : Nat} {y : Authority} {p : Nat}, T.A[j]? = some y → y.holder = .place p →
      ∃ z, (transfersEff a T vs).A[j]? = some z ∧ Upheld y z ∧ ((∃ v ∈ vs, partOf T.P p v.1) ∧ (∃ v ∈ vs, ∃ p', partOf T.P p' v.2 ∧ z.holder = .place p') ∨ (∀ v ∈ vs, ¬ partOf T.P p v.1) ∧ z.holder = .place p)
  | [], T, _, _, _, j, y, p, hy, hh => ⟨y, hy, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨nofun, hh⟩⟩
  | v :: vs, T, ⟨hp, hrest⟩, hk, hown, j, y, p, hy, hh => by
    have hk₁ := valTransfer_base hk hp (hown v (.head _))
    have hown₁ : ∀ w ∈ vs, TransferPreserveAux.FrameOwned (transferEffC T a v.1 v.2).P w.2 := fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))
    have hpart : ∀ {r q}, partOf (transferEffC T a v.1 v.2).P r q ↔ partOf T.P r q := fun {r q} => transfer_partOf (T.view a) v.1 v.2 r q
    have hget : (transferEffC T a v.1 v.2).A[j]? = some (if heldIn T.P v.1 y.holder then { y with holder := mvTo T.P v.1 v.2 y.holder } else y) := by
      show (transferEff (T.view a) v.1 v.2).A[j]? = _
      rw [transfer_A_get, show (T.view a).A[j]? = some y from hy]; rfl
    by_cases hin : partOf T.P p v.1
    · -- it goes to the first destination, or further
      obtain ⟨r', he, hr'⟩ := mvTo_part (s := T.flat) (h := .place p) hk.2.1 hp.dstUsable.lt hin
      rw [ite_eq_left (show heldIn T.P v.1 y.holder by rw [hh]; exact hin)] at hget
      obtain ⟨z, hz, hu, hz'⟩ := transfers_holder (T := transferEffC T a v.1 v.2) hrest hk₁ hown₁ hget (show mvTo T.P v.1 v.2 y.holder = .place r' by rw [hh]; exact he)
      refine ⟨z, hz, ⟨hu.active, hu.origin, hu.mode, hu.footprint⟩, .inl ⟨⟨v, .head _, hin⟩, ?_⟩⟩
      rcases hz' with ⟨-, w, hw, p', h₁, h₂⟩ | ⟨-, h⟩
      · exact ⟨w, .tail _ hw, p', hpart.1 h₁, h₂⟩
      · exact ⟨v, .head _, r', hr', h⟩
    · rw [ite_eq_right (show ¬ heldIn T.P v.1 y.holder by rw [hh]; exact hin)] at hget
      obtain ⟨z, hz, hu, hz'⟩ := transfers_holder (T := transferEffC T a v.1 v.2) hrest hk₁ hown₁ hget hh
      refine ⟨z, hz, hu, ?_⟩
      rcases hz' with ⟨⟨w, hw, h₁⟩, w', hw', p', h₃, h₄⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨⟨w, .tail _ hw, hpart.1 h₁⟩, w', .tail _ hw', p', hpart.1 h₃, h₄⟩
      · exact .inr ⟨fun w hw => by rcases List.mem_cons.1 hw with rfl | hw; exact hin; exact fun h => h₁ w hw (hpart.2 h), h₂⟩

end

/-! ## The projection and the published state (B7.3, R2; B7.5) -/

section
variable {k : K} {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)}

/-- **What the calculation of the projection needs of a creation** (B7.3, R2; S2 C4, C5, items 1 to 4): the yielded authorities, the places of the new frame, and the transfer phases, one after the other. The conditions on the final state, the protection of the origins included, are not in it. -/
structure Loaded (k : K) (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Prop where
  live : S.stk c ≠ []
  params : ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False
  locals : ShapeOK S.P.length ls.toShape
  fresh : ∀ v ∈ vs, FreshRootLocal S ls v.2
  transfers : ∃ fin, ValTransfersPre k fin c (spawnCreate S c ls) vs

/-- A legal creation has them. -/
theorem _root_.Ern.ControlFlow.LaunchPre.loaded (hp : LaunchPre k S c ps ls vs) : Loaded k S c ps ls vs := by
  cases vs with
  | nil => have hp : SpawnPre S c ps ls := hp; exact ⟨hp.creatorLive, hp.params, hp.localsOK, nofun, S.flat, trivial⟩
  | cons v vs => have hp : SpawnValPre k S c ps ls (v :: vs) := hp; exact ⟨hp.creatorLive, hp.params, hp.localsOK, hp.freshDst, _, hp.transfers⟩

theorem Loaded.base (hk : KInvCA S) (hp : Loaded k S c ps ls vs) : TransferPreserveAux.KBase (spawnCreate S c ls) ∧ ∀ v ∈ vs, TransferPreserveAux.FrameOwned (spawnCreate S c ls).P v.2 :=
  ⟨TransferPreserveAux.spawn_base hk hp.live (fun _ h => absurd h List.not_mem_nil) hp.locals, fun w hw => TransferPreserveAux.spawn_frameOwned (hp.fresh w hw)⟩

/-- A creation extends the places: the old ones keep their parts (S2 C4, C5). -/
theorem launch_extends (hls : ShapeOK S.P.length ls.toShape) : Extends S.P (launchEff S c ps ls vs).P := by
  have made : ∀ ps, Extends S.P (spawnEff S c ps ls).P := fun ps => by
    show Extends S.P (shapeP S.P (.frame S.nF) ls.toShape)
    refine ⟨by simp [shapeP], fun q hq => by simp only [parentOf, shapeP, List.getElem?_append_left hq], fun q r hq hp => ?_⟩
    unfold parentOf shapeP at hp
    rw [List.getElem?_append_right hq] at hp
    cases hi : (List.range ls.toShape.length)[q - S.P.length]? with
    | none => rw [List.getElem?_map, hi] at hp; cases hp
    | some i =>
      rw [List.getElem?_map, hi] at hp
      have hi' := List.getElem?_eq_some_iff.1 hi
      have : q - S.P.length = i := by simpa using hi'.2
      have hlt : i < ls.toShape.length := by simpa [this] using hi'.1
      have := (hls i (List.mem_range.2 hlt)).1
      have hp : (ls.toShape[i]?).bind (·.1) = some r := hp
      rw [hp] at this; exact this.1
  cases vs with
  | nil => exact made ps
  | cons v vs =>
    obtain ⟨h₁, h₂⟩ := transfers_parents c (v :: vs) (spawnCreate S c ls)
    have h := made []
    have h₁ : (launchEff S c ps ls (v :: vs)).P.length = (spawnEff S c [] ls).P.length := h₁
    have h₂ : parentOf (launchEff S c ps ls (v :: vs)).P = parentOf (spawnEff S c [] ls).P := h₂
    exact ⟨by rw [h₁]; exact h.len, fun q hq => by rw [h₂]; exact h.parent q hq, fun q r hq hp => by rw [h₂] at hp; exact h.fresh q r hq hp⟩

/-- **The holder of an authority that a place holds, after a creation** (S2 C4, C5; S1 §63): the same place, if no source has it; a part of a destination otherwise. -/
theorem launch_holder (hk : KInvCA S) (hp : Loaded k S c ps ls vs) {j p : Nat} {y : Authority} (hy : S.A[j]? = some y) (ya : y.active = true) (hh : y.holder = .place p) :
    ∃ z, (launchEff S c ps ls vs).A[j]? = some z ∧ Upheld y z ∧ ((∃ v ∈ vs, partOf S.P p v.1) ∧ (∃ v ∈ vs, ∃ p', partOf (launchEff S c ps ls vs).P p' v.2 ∧ z.holder = .place p') ∨ (∀ v ∈ vs, ¬ partOf S.P p v.1) ∧ z.holder = .place p) := by
  have hlt := lt_of_getElem? hy
  have hu : S.flat.Usable p := by have := hk.1.1.2.holders j y hy ya; rw [hh] at this; exact this
  have hjp : j ∉ ps := fun hj => by
    have := hp.params j hj
    rw [show (S.view c).A[j]? = some y from hy] at this
    have := this.2.1; rw [hh] at this; cases this
  have made : ∀ ps', j ∉ ps' → (spawnEff S c ps' ls).A[j]? = some y := fun ps' hj => by
    show (mapI _ 0 S.A ++ _)[j]? = _
    rw [List.getElem?_append_left (by rw [length_mapI]; exact hlt), getElem?_mapI, hy]
    simp [hj]
  cases vs with
  | nil => exact ⟨y, made ps hjp, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨nofun, hh⟩⟩
  | cons v vs =>
    obtain ⟨hb₁, hb₂⟩ := hp.base hk
    obtain ⟨fin, htr⟩ := hp.transfers
    obtain ⟨z, hz, hz₁, hz₂⟩ := transfers_holder htr hb₁ hb₂ (made [] nofun) hh
    have hx : Extends S.P (spawnCreate S c ls).P := launch_extends (c := c) (ps := []) (vs := []) hp.locals
    have hz₃ : (launchEff S c ps ls (v :: vs)).A[j]? = some z := by
      show (yieldEff (transfersEff c (spawnCreate S c ls) (v :: vs)) ps S.nF).A[j]? = _
      rw [SyncInitAux.yield_get, hz]
      simp [TransferPreserveAux.yieldF, hjp]
    refine ⟨z, hz₃, hz₁, ?_⟩
    have hpp : ∀ {r q}, partOf (launchEff S c ps ls (v :: vs)).P r q ↔ partOf (spawnCreate S c ls).P r q := fun {r q} => by
      obtain ⟨h₁, h₂⟩ := transfers_parents c (v :: vs) (spawnCreate S c ls)
      show partOf (transfersEff c (spawnCreate S c ls) (v :: vs)).P r q ↔ _
      unfold partOf; rw [h₁, h₂]
    rcases hz₂ with ⟨⟨w, hw, h₁⟩, w', hw', p', h₂, h₃⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨⟨w, hw, (hx.partOf hu.lt).1 h₁⟩, w', hw', p', hpp.2 h₂, h₃⟩
    · exact .inr ⟨fun w hw h => h₁ w hw ((hx.partOf hu.lt).2 h), h₂⟩

/-- A legal creation keeps the invariants of the kernel (S2 C4, C5, C20, C23). -/
theorem launch_kernel (hk : KInvCA S) (hp : LaunchPre k S c ps ls vs) : KInvCA (launchEff S c ps ls vs) := by
  cases vs with
  | nil => exact spawn_preservesC hk (Guarded.ok_iff.2 ⟨hp, rfl⟩)
  | cons v vs => exact spawnVal_preservesC hk (Guarded.ok_iff.2 ⟨hp, rfl⟩)

/-- A root local of the new frame gives it a root authority, which covers its place (S2 C4; S1 §72). -/
theorem fresh_authority (hp : Loaded k S c ps ls vs) {d : Nat} (hd : FreshRootLocal S ls d) : ∃ (j : Nat) (z : Authority), S.A.length ≤ j ∧ (launchEff S c ps ls vs).A[j]? = some z ∧ z.active = true ∧ z.holder = .frame S.nF ∧ z.footprint = footprint (launchEff S c ps ls vs).P d := by
  obtain ⟨i, hi, rfl⟩ := hd
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
  have made : ∀ ps, (spawnEff S c ps ls).A[S.A.length + n]? = some ⟨.modify, none, footprint (enterP (S.view c) ls) (S.P.length + i), shapeOwner ls.toShape (.frame S.nF) i, true⟩ := fun ps => by
    show (mapI _ 0 S.A ++ (rootIdx ls.toShape).map _)[_]? = _
    rw [List.getElem?_append_right (by rw [length_mapI]; exact Nat.le_add_right _ _), length_mapI, Nat.add_sub_cancel_left, List.getElem?_map, hn]; rfl
  have hown : shapeOwner ls.toShape (.frame S.nF) i = .frame S.nF := by
    simp only [shapeOwner, LocalShape.toShape, List.getElem?_map]
    cases ls[i]? <;> rfl
  obtain ⟨hl, hq⟩ := launch_parents S c ps ls vs
  have hfoot : footprint (launchEff S c ps ls vs).P (S.P.length + i) = footprint (enterP (S.view c) ls) (S.P.length + i) := footprint_congr hl hq _
  refine ⟨S.A.length + n, ?_⟩
  cases vs with
  | nil => exact ⟨_, Nat.le_add_right _ _, made ps, rfl, hown, by rw [hfoot]⟩
  | cons v vs =>
    have hlen : S.A.length + n < (transfersEff c (spawnCreate S c ls) (v :: vs)).A.length := by
      rw [(transfers_deps c (v :: vs) (spawnCreate S c ls)).1]; exact lt_of_getElem? (made [])
    obtain ⟨x, hx⟩ : ∃ x, (transfersEff c (spawnCreate S c ls) (v :: vs)).A[S.A.length + n]? = some x := ⟨_, List.getElem?_eq_getElem hlen⟩
    obtain ⟨y, hy, hu, hr⟩ := transfers_auth c (v :: vs) (spawnCreate S c ls) _ x hx
    cases (show (spawnCreate S c ls).A[_]? = _ from made []).symm.trans hy
    have hnp : S.A.length + n ∉ ps := fun h => by
      have := hp.params _ h
      rw [show (S.view c).A[S.A.length + n]? = none from List.getElem?_eq_none (Nat.le_add_right _ _)] at this; exact this
    refine ⟨x, Nat.le_add_right _ _, ?_, hu.active, ?_, by rw [hu.footprint, hfoot]⟩
    · show (yieldEff (transfersEff c (spawnCreate S c ls) (v :: vs)) ps S.nF).A[_]? = _
      rw [SyncInitAux.yield_get, hx]; simp [TransferPreserveAux.yieldF, hnp]
    · have hr : Rehoused (shapeOwner ls.toShape (.frame S.nF) i) x.holder := hr
      rw [hown] at hr; exact hr.frame

/-- What the new frame reaches in the state that the creation calculates, the calculation has reached from the old roles: neither the protection of the origins nor any condition on the final state is supposed. -/
theorem grasped_attained (hk : KInvCA S) (hp : Loaded k S c ps ls vs) {a : Nat} (ha : a < S.A.length) (h : Grasped (launchEff S c ps ls vs) S.nF a) : Attained S (vs.map (·.1)) ps [] a := by
  have hx : Extends S.P (launchEff S c ps ls vs).P := launch_extends hp.locals
  have hbd := hk.1.1.1.bound
  have old : ∀ {p : Nat}, p < S.P.length → footprint (launchEff S c ps ls vs).P p = footprint S.P p := fun hp => hx.region_eq hp
  induction h with
  | @base a z hz za zh =>
    rcases launch_auth hz with ⟨y, hy, hu, ⟨hm, -⟩ | ⟨-, hr⟩⟩ | ⟨hge, -⟩
    · exact .given hy (hu.active ▸ za) hm
    · exfalso
      have ya : y.active = true := hu.active ▸ za
      rw [zh] at hr
      have hyh : y.holder = .frame S.nF := by
        rcases hr with h | ⟨_, _, _, h⟩
        · exact h.symm
        · cases h
      have := hk.1.1.2.holders a y hy ya
      rw [hyh] at this
      exact absurd (hbd _ this) (Nat.lt_irrefl _)
    · omega
  | @held a p' b z hz za zh hb hcov ih =>
    obtain ⟨y, hy⟩ : ∃ y, S.A[a]? = some y := ⟨_, List.getElem?_eq_getElem ha⟩
    rcases launch_auth hz with ⟨y', hy', hu, ⟨-, hh⟩ | ⟨-, hr⟩⟩ | ⟨hge, -⟩
    · rw [zh] at hh; cases hh
    · cases hy.symm.trans hy'
      have ya : y.active = true := hu.active ▸ za
      obtain ⟨p, hyh⟩ : ∃ p, y.holder = .place p := by
        rw [zh] at hr
        rcases hr with h | ⟨r, _, h, -⟩
        · exact ⟨p', h.symm⟩
        · exact ⟨r, h⟩
      obtain ⟨z', hz', -, h⟩ := launch_holder hk hp hy ya hyh
      cases hz.symm.trans hz'
      rcases h with ⟨⟨v, hv, hpv⟩, -⟩ | ⟨-, h⟩
      · exact .moved hy ya hyh (List.mem_map_of_mem hv) hpv
      · rw [zh] at h; cases h
        have hpl : p' < S.P.length := by
          have := hk.1.1.2.holders a y hy ya
          rw [hyh] at this; exact S3.Usable.lt this
        rw [old hpl] at hcov
        obtain ⟨l, hl⟩ : ∃ l, l ∈ footprint S.P p' := exists_mem_footprint (s := S.flat) hk.1.1.2 _ p' (Nat.lt_succ_self _) hpl
        have hbl : b < S.A.length := Classical.byContradiction fun hn => by
          have hll := hcov l hl
          unfold S3.afp at hll
          cases hzb : (launchEff S c ps ls vs).flat.A[b]? with
          | none => rw [hzb] at hll; cases hll
          | some zb =>
            rw [hzb] at hll
            rcases launch_auth (show (launchEff S c ps ls vs).A[b]? = some zb from hzb) with ⟨yb, hyb, -⟩ | ⟨-, hr⟩
            · exact hn (lt_of_getElem? hyb)
            · have := hr.footprint l hll
              have := (mem_footprint.1 hl).1
              omega
        refine .held hy ya hyh (ih hbl) fun l hl => ?_
        have := hcov l hl
        unfold S3.afp at this ⊢
        obtain ⟨yb, hyb⟩ : ∃ yb, S.A[b]? = some yb := ⟨_, List.getElem?_eq_getElem hbl⟩
        obtain ⟨zb, hzb, hub, -⟩ := launch_auth_old (c := c) (ps := ps) (ls := ls) (vs := vs) hyb
        rw [show (launchEff S c ps ls vs).flat.A[b]? = some zb from hzb] at this
        rw [show S.flat.A[b]? = some yb from hyb]
        show l ∈ yb.footprint
        rw [← hub.footprint]; exact this
    · omega

/-- And conversely, on a calculated state whose places are well formed. -/
theorem attained_grasps (hk : KInvCA S) (hp : Loaded k S c ps ls vs) (hk' : WF3 (launchEff S c ps ls vs).flat) {a : Nat} (h : Attained S (vs.map (·.1)) ps [] a) : Grasped (launchEff S c ps ls vs) S.nF a := by
  have hx : Extends S.P (launchEff S c ps ls vs).P := launch_extends hp.locals
  have old : ∀ {p : Nat}, p < S.P.length → footprint (launchEff S c ps ls vs).P p = footprint S.P p := fun hp => hx.region_eq hp
  have seat : ∀ {a p : Nat} {y : Authority}, S.A[a]? = some y → y.active = true → y.holder = .place p → (∃ v ∈ vs, partOf S.P p v.1) → Grasped (launchEff S c ps ls vs) S.nF a := fun {a p y} hy ya hh ⟨v, hv, hpv⟩ => by
    obtain ⟨z, hz, hu, h⟩ := launch_holder hk hp hy ya hh
    rcases h with ⟨-, w, hw, p', h₁, h₂⟩ | ⟨h, -⟩
    · obtain ⟨j, x, -, hx₁, hx₂, hx₃, hx₄⟩ := fresh_authority hp (hp.fresh w hw)
      refine .held hz (hu.active.trans ya) h₂ (.base hx₁ hx₂ hx₃) fun l hl => ?_
      unfold S3.afp
      rw [show (launchEff S c ps ls vs).flat.A[j]? = some x from hx₁]
      show l ∈ x.footprint
      rw [hx₄]
      exact footprint_sub (s := (launchEff S c ps ls vs).flat) hk' h₁ hl
    · exact absurd hpv (h v hv)
  induction h with
  | @given a y hy ya hm =>
    obtain ⟨z, hz, hu, ⟨-, hh⟩ | ⟨hn, -⟩⟩ := launch_auth_old (c := c) (ps := ps) (ls := ls) (vs := vs) hy
    · exact .base hz (hu.active.trans ya) hh
    · exact absurd hm hn
  | moved hy ya hh hs hpv =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    exact seat hy ya hh ⟨v, hv, hpv⟩
  | gifted _ _ _ h => cases h
  | @held a p b y hy ya hh hb hcov ih =>
    by_cases hs : ∃ v ∈ vs, partOf S.P p v.1
    · exact seat hy ya hh hs
    · obtain ⟨z, hz, hu, h⟩ := launch_holder hk hp hy ya hh
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hs
      · have hpl : p < S.P.length := by
          have := hk.1.1.2.holders a y hy ya
          rw [hh] at this; exact S3.Usable.lt this
        obtain ⟨yb, hyb, -⟩ := hb.active
        obtain ⟨zb, hzb, hub, -⟩ := launch_auth_old (c := c) (ps := ps) (ls := ls) (vs := vs) hyb
        refine .held hz (hu.active.trans ya) h ih fun l hl => ?_
        rw [old hpl] at hl
        have := hcov l hl
        unfold S3.afp at this ⊢
        rw [hyb] at this
        rw [show (launchEff S c ps ls vs).flat.A[b]? = some zb from hzb]
        show l ∈ zb.footprint
        rw [hub.footprint]; exact this


/-- **The projection is the closure of the published state** (B7.3, R2), on each authority that existed before the creation, in both directions: what the calculation reaches from the old roles is what the new frame reaches, with the old names for the old positions, and the fresh ones for the destinations only. -/
theorem attained_grasped (hk : KInvCA S) (hp : LaunchPre k S c ps ls vs) {a : Nat} (ha : a < S.A.length) : Grasped (launchEff S c ps ls vs) S.nF a ↔ Attained S (vs.map (·.1)) ps [] a :=
  ⟨grasped_attained hk hp.loaded ha, attained_grasps hk hp.loaded (launch_kernel hk hp).1.1.2⟩

end

/-! ## The rule of the witnesses (B7.3, R2) -/

section
variable {S : SC} {srcs ps : List Nat} {gifts : List (List Nat)}

/-- The created frame will reach the leaf `l`, an old one (B7.3, R2): an authority of the projection covers it, or an access that it will receive. This detection gives no exercise. An authority with an empty footprint is attained without reaching any leaf. -/
def Projected (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (l : Nat) : Prop := (∃ F ∈ gifts, l ∈ F) ∨ ∃ a ∈ List.range S.A.length, Attained S srcs ps gifts a ∧ l ∈ S.flat.afp a

instance (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (l : Nat) : Decidable (Projected S srcs ps gifts l) := by unfold Projected; infer_instance

/-- **The rule R2** (B7.3): the creator keeps a separate witness for the source `src` exactly if the created frame will reach no old leaf of it. -/
def Unreached (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (src : Nat) : Prop := ∀ l ∈ region S src, ¬ Projected S srcs ps gifts l

instance (S : SC) (srcs ps : List Nat) (gifts : List (List Nat)) (src : Nat) : Decidable (Unreached S srcs ps gifts src) := by unfold Unreached; infer_instance

/-- **What a preparation leaves of the roles** (B7.3, steps 3 and 4), between the state `S₀` where the operands are resolved and the state `S₁` of the request: the places are the same, and so are the authorities that places hold; each yielded authority was already there, or covers one of the accesses `gifts` that were still to be acquired, and all of them are acquired. The
ends of the reservations and the fresh O1 change what frames hold only. -/
structure Prepares (S₀ S₁ : SC) (ps₀ ps₁ : List Nat) (gifts : List (List Nat)) : Prop where
  places : S₁.P = S₀.P
  held : ∀ (a p : Nat), (∃ y, S₁.A[a]? = some y ∧ y.active = true ∧ y.holder = .place p) ↔ ∃ y, S₀.A[a]? = some y ∧ y.active = true ∧ y.holder = .place p
  covers : ∀ (a p : Nat), (∃ y, S₀.A[a]? = some y ∧ y.active = true ∧ y.holder = .place p) ∨ a ∈ ps₀ → ∀ l, l ∈ S₁.flat.afp a ↔ l ∈ S₀.flat.afp a
  kept : ∀ a ∈ ps₀, a ∈ ps₁ ∧ S₀.flat.Active a ∧ S₁.flat.Active a
  yielded : ∀ a ∈ ps₁, S₁.flat.Active a ∧ (a ∈ ps₀ ∨ ∃ F ∈ gifts, ∀ l, l ∈ S₁.flat.afp a ↔ l ∈ F)
  acquired : ∀ F ∈ gifts, ∃ a ∈ ps₁, ∀ l, l ∈ S₁.flat.afp a ↔ l ∈ F

/-- **The choice of the witnesses does not depend on them** (B7.3, R2, last paragraph): the projection that is calculated before the acquisitions, with the leaves of the accesses to come, reaches the same leaves as the projection of the state of the request. No witness is an input of the first one, and none hides a route in the second one. -/
theorem Prepares.projected {S₀ S₁ : SC} {ps₀ ps₁ : List Nat} (h : Prepares S₀ S₁ ps₀ ps₁ gifts) (l : Nat) : Projected S₁ srcs ps₁ [] l ↔ Projected S₀ srcs ps₀ gifts l := by
  have rng : ∀ {S : SC} {a l : Nat}, l ∈ S.flat.afp a → a ∈ List.range S.A.length := fun {S a l} hl => by
    unfold S3.afp at hl
    split at hl
    · exact List.mem_range.2 (lt_of_getElem? (show S.A[a]? = _ from ‹_›))
    · cases hl
  -- from the state of the request
  have back : ∀ {a}, Attained S₁ srcs ps₁ [] a → (Attained S₀ srcs ps₀ gifts a ∧ ∀ l, l ∈ S₁.flat.afp a ↔ l ∈ S₀.flat.afp a) ∨ ∃ F ∈ gifts, ∀ l, l ∈ S₁.flat.afp a ↔ l ∈ F := fun {a} ha => by
    induction ha with
    | @given a y hy ya hm =>
      obtain ⟨-, h₁ | h₁⟩ := h.yielded a hm
      · obtain ⟨-, ⟨y₀, hy₀, ya₀⟩, -⟩ := h.kept a h₁
        exact .inl ⟨.given hy₀ ya₀ h₁, h.covers a 0 (.inr h₁)⟩
      · exact .inr h₁
    | @moved a p src y hy ya hh hs hp =>
      obtain ⟨y₀, hy₀, ya₀, hh₀⟩ := (h.held a p).1 ⟨y, hy, ya, hh⟩
      rw [h.places] at hp
      exact .inl ⟨.moved hy₀ ya₀ hh₀ hs hp, h.covers a p (.inl ⟨y₀, hy₀, ya₀, hh₀⟩)⟩
    | gifted _ _ _ hF => cases hF
    | @held a p b y hy ya hh _ hc ih =>
      obtain ⟨y₀, hy₀, ya₀, hh₀⟩ := (h.held a p).1 ⟨y, hy, ya, hh⟩
      rw [h.places] at hc
      refine .inl ⟨?_, h.covers a p (.inl ⟨y₀, hy₀, ya₀, hh₀⟩)⟩
      rcases ih with ⟨h₁, h₂⟩ | ⟨F, hF, h₂⟩
      · exact .held hy₀ ya₀ hh₀ h₁ fun l hl => (h₂ l).1 (hc l hl)
      · exact .gifted hy₀ ya₀ hh₀ hF fun l hl => (h₂ l).1 (hc l hl)
  -- from the state of the resolved operands
  have forth : ∀ {a}, Attained S₀ srcs ps₀ gifts a → Attained S₁ srcs ps₁ [] a ∧ ∀ l, l ∈ S₁.flat.afp a ↔ l ∈ S₀.flat.afp a := fun {a} ha => by
    induction ha with
    | @given a y hy ya hm =>
      obtain ⟨h₁, -, y₁, hy₁, ya₁⟩ := h.kept a hm
      exact ⟨.given hy₁ ya₁ h₁, h.covers a 0 (.inr hm)⟩
    | @moved a p src y hy ya hh hs hp =>
      obtain ⟨y₁, hy₁, ya₁, hh₁⟩ := (h.held a p).2 ⟨y, hy, ya, hh⟩
      exact ⟨.moved hy₁ ya₁ hh₁ hs (by rw [h.places]; exact hp), h.covers a p (.inl ⟨y, hy, ya, hh⟩)⟩
    | @gifted a p y F hy ya hh hF hc =>
      obtain ⟨y₁, hy₁, ya₁, hh₁⟩ := (h.held a p).2 ⟨y, hy, ya, hh⟩
      obtain ⟨b, hb, hbF⟩ := h.acquired F hF
      obtain ⟨⟨yb, hyb, yba⟩, -⟩ := h.yielded b hb
      exact ⟨.held hy₁ ya₁ hh₁ (.given hyb yba hb) fun l hl => (hbF l).2 (hc l (by rw [← h.places]; exact hl)), h.covers a p (.inl ⟨y, hy, ya, hh⟩)⟩
    | @held a p b y hy ya hh _ hc ih =>
      obtain ⟨y₁, hy₁, ya₁, hh₁⟩ := (h.held a p).2 ⟨y, hy, ya, hh⟩
      exact ⟨.held hy₁ ya₁ hh₁ ih.1 fun l hl => (ih.2 l).2 (hc l (by rw [← h.places]; exact hl)), h.covers a p (.inl ⟨y, hy, ya, hh⟩)⟩
  constructor
  · rintro (⟨F, hF, -⟩ | ⟨a, -, ha, hl⟩)
    · cases hF
    · rcases back ha with ⟨h₁, h₂⟩ | ⟨F, hF, h₂⟩
      · exact .inr ⟨a, rng ((h₂ l).1 hl), h₁, (h₂ l).1 hl⟩
      · exact .inl ⟨F, hF, (h₂ l).1 hl⟩
  · rintro (⟨F, hF, hl⟩ | ⟨a, -, ha, hl⟩)
    · obtain ⟨b, hb, hbF⟩ := h.acquired F hF
      obtain ⟨⟨yb, hyb, yba⟩, -⟩ := h.yielded b hb
      exact .inr ⟨b, rng ((hbF l).2 hl), .given hyb yba hb, (hbF l).2 hl⟩
    · obtain ⟨h₁, h₂⟩ := forth ha
      exact .inr ⟨a, rng ((h₂ l).2 hl), h₁, (h₂ l).2 hl⟩

/-- So the rule gives the same witnesses at both states. -/
theorem Prepares.unreached {S₀ S₁ : SC} {ps₀ ps₁ : List Nat} (h : Prepares S₀ S₁ ps₀ ps₁ gifts) {src : Nat} : Unreached S₁ srcs ps₁ [] src ↔ Unreached S₀ srcs ps₀ gifts src := by
  unfold Unreached region
  rw [h.places]
  exact forall_congr' fun l => forall_congr' fun _ => not_congr (h.projected l)

end

section
variable {k : K} {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)}

/-- **Each old leaf that the created context reaches, by its frame and by the holders, the modes ignored, is in the projection** (B7.3, R2; first consequence): on the published state. -/
theorem reached_projected (hk : KInvCA S) (hp : LaunchPre k S c ps ls vs) {a l : Nat} (h : Grasped (launchEff S c ps ls vs) S.nF a) (hl : l ∈ (launchEff S c ps ls vs).flat.afp a) (hold : l < S.P.length) : Projected S (vs.map (·.1)) ps [] l := by
  unfold S3.afp at hl
  cases hz : (launchEff S c ps ls vs).flat.A[a]? with
  | none => rw [hz] at hl; cases hl
  | some z =>
    rw [hz] at hl
    rcases launch_auth (show (launchEff S c ps ls vs).A[a]? = some z from hz) with ⟨y, hy, hu, -⟩ | ⟨-, hr⟩
    · have ha := lt_of_getElem? hy
      refine .inr ⟨a, List.mem_range.2 ha, (attained_grasped hk hp ha).1 h, ?_⟩
      unfold S3.afp; rw [show S.flat.A[a]? = some y from hy]
      show l ∈ y.footprint
      rw [← hu.footprint]; exact hl
    · have := hr.footprint l hl; omega

/-- **A kept witness blocks no route of the created context** (B7.3, R2; second consequence), from the publication on: if its leaves are those of a source that the rule leaves without route, none of them is a leaf of what the new frame reaches. This compares footprints, and says nothing of the obstacles that were there before, of the exercise nor of the capability. -/
theorem witness_apart (hk : KInvCA S) (hp : LaunchPre k S c ps ls vs) {src : Nat} (hs : Unreached S (vs.map (·.1)) ps [] src) {a l : Nat} (h : Grasped (launchEff S c ps ls vs) S.nF a) (hl : l ∈ (launchEff S c ps ls vs).flat.afp a) : l ∉ region S src := fun hm =>
  hs l hm (reached_projected hk hp h hl (mem_footprint.1 hm).1)

end

end Ern.ControlFlow
