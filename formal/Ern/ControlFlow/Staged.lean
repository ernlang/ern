import Ern.ControlFlow.Rendering

/-!
# The place of the result, in the state (B4.6.1, B5.1.3, B5.2.2)

* `Staged`: the place `P` of an activation, a root of its frame of the shape of the result; `staged_region`: the leaves under an element of `P` are those of the shape;
* `spared_step`: a request that names no element of `P` leaves each leaf of `P` as it is: usable, with its initialization and its content (B1.4.5), whatever its context;
* `placed_step`: a head of a return establishes the leaves of the element that it designates, which become `Init`, and leaves the other ones as they are.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The shape -/

theorem UnitShape.withinF_fuel (s : UnitShape) (k : Nat) : ∀ n m i, (∀ i j, s.up i = some j → j < i) → i ≤ n → i ≤ m → s.withinF k n i = s.withinF k m i
  | 0, 0, _, _, _, _ => rfl
  | 0, m + 1, i, hs, h, _ => by
    obtain rfl : i = 0 := by omega
    unfold withinF
    cases hu : s.up 0 with
    | none => simp
    | some j => exact absurd (hs _ _ hu) (Nat.not_lt_zero _)
  | n + 1, 0, i, hs, _, h => by
    obtain rfl : i = 0 := by omega
    unfold withinF
    cases hu : s.up 0 with
    | none => simp
    | some j => exact absurd (hs _ _ hu) (Nat.not_lt_zero _)
  | n + 1, m + 1, i, hs, h₁, h₂ => by
    unfold withinF
    cases hu : s.up i with
    | none => rfl
    | some j =>
      have := hs _ _ hu
      simp only [Option.any_some]
      rw [withinF_fuel s k n m j hs (by omega) (by omega)]

theorem UnitShape.OneRoot.ups {s : UnitShape} (hs : s.OneRoot) : ∀ i j, s.up i = some j → j < i := fun i j h => by
  by_cases hi : i < s.length
  · exact hs.up_lt hi h
  · unfold UnitShape.up at h
    rw [List.getElem?_eq_none (Nat.not_lt.1 hi)] at h; cases h

theorem UnitShape.within_iff {s : UnitShape} (hs : s.OneRoot) {k i : Nat} : s.within k i = true ↔ i = k ∨ ∃ j, s.up i = some j ∧ s.within k j = true := by
  cases i with
  | zero =>
    unfold within withinF
    refine ⟨fun h => .inl (of_decide_eq_true h), fun h => decide_eq_true (h.resolve_right ?_)⟩
    rintro ⟨j, hj, -⟩; exact absurd (hs.ups _ _ hj) (Nat.not_lt_zero _)
  | succ i =>
    show s.withinF k (i + 1) (i + 1) = true ↔ _
    unfold withinF
    rw [Bool.or_eq_true, decide_eq_true_iff]
    refine or_congr Iff.rfl ?_
    cases hu : s.up (i + 1) with
    | none => simp
    | some j =>
      have := hs.ups _ _ hu
      simp only [Option.any_some, Option.some.injEq, exists_eq_left']
      rw [show s.within k j = s.withinF k j j from rfl, withinF_fuel s k i j j hs.ups (by omega) (Nat.le_refl _)]

theorem UnitShape.mem_leavesOf {s : UnitShape} {k i : Nat} : i ∈ s.leavesOf k ↔ i < s.length ∧ s.leaf i = true ∧ s.within k i = true := by
  unfold leavesOf; rw [List.mem_filter, List.mem_range, Bool.and_eq_true]

/-! ## The place -/

/-- The place `P` of the result of an activation of the frame `f` (B4.5.1, B4.6.1): a root place of this frame, with its root authority and the parts of the shape `s`. -/
structure Staged (T : ResultSlot Θ) (s : UnitShape) (f : Nat) (S : SC) : Prop where
  shape : s.OneRoot
  lodged : Lodged S f T.auth T.place
  grafted : Grafted S.P T.place s

/-- No mutex value guards the root authority of `P` (S1 §42; S2 C12): it is an original one, which no place stores. -/
theorem Staged.unguarded {T : ResultSlot Θ} {s : UnitShape} {f : Nat} {S : SC} (h : Staged T s f S) (L : MutexLayout) (v : Nat) : guardOf L S v ≠ some T.auth := fun e => by
  obtain ⟨l, y, hy, -, yo, -⟩ := guardOf_stored e
  obtain ⟨z, hz, -, zo, -⟩ := h.lodged.root
  cases Option.some.inj (hz.symm.trans hy); exact yo zo

/-- What the plans and the contexts can name while `P` is prepared and kept: everything that exists but `P` and its root authority. -/
abbrev ResultSlot.hide (T : ResultSlot Θ) (s : UnitShape) (S : SC) : IdSet := shown S (· = T.auth) fun q => T.place ≤ q ∧ q < T.place + s.length

section
variable {T : ResultSlot Θ} {s : UnitShape} {f : Nat} {S : SC}

theorem Staged.leaf (h : Staged T s f S) {i : Nat} (hi : i < s.length) : isLeaf S.P (T.place + i) ↔ s.leaf i = true := by
  have hk := h.grafted.kids hi
  have h₁ : isLeaf S.P (T.place + i) ↔ kids S.P (T.place + i) = [] := by
    unfold isLeaf
    refine ⟨fun H => List.eq_nil_iff_forall_not_mem.2 fun r hr => H r (mem_kids.1 hr).1 (mem_kids.1 hr).2, fun H r hr e => ?_⟩
    have : r ∈ kids S.P (T.place + i) := mem_kids.2 ⟨hr, e⟩
    rw [H] at this; cases this
  rw [h₁, hk]
  unfold UnitShape.leaf
  rw [Bool.and_eq_true, decide_eq_true_iff, List.isEmpty_iff]
  exact ⟨fun h => ⟨hi, List.map_eq_nil_iff.1 h⟩, fun h => List.map_eq_nil_iff.2 h.2⟩

theorem Staged.part (h : Staged T s f S) {k : Nat} (hk : k < s.length) : ∀ {i}, i < s.length → (partOf S.P (T.place + i) (T.place + k) ↔ s.within k i = true) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hl : T.place + i < S.P.length := by have := h.grafted.fits; omega
    rw [UnitShape.within_iff h.shape]
    have hp := h.grafted.parent i hi
    constructor
    · rintro ⟨-, e | hc⟩
      · exact .inl (by omega)
      · obtain ⟨o, ho, hlt, hor⟩ := mem_chain hc
        rw [hp] at ho
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 ho
        have hji := h.shape.up_lt hi hj
        exact .inr ⟨j, hj, (ih j hji (by omega)).1 ⟨by omega, hor.imp Eq.symm id⟩⟩
    · rintro (rfl | ⟨j, hj, hw'⟩)
      · exact ⟨hl, .inl rfl⟩
      · have hji := h.shape.up_lt hi hj
        have := (ih j hji (by omega)).2 hw'
        refine ⟨hl, .inr ?_⟩
        rw [chain_cons (o := T.place + j) (by rw [hp, hj]; rfl) (by omega)]
        exact this.2.elim (fun e => by rw [e]; exact .head _) fun h => .tail _ h

/-- **The leaves under an element of `P`** (S1 §40): those of the shape, placed. -/
theorem staged_region (h : Staged T s f S) (hw : WF3 S.flat) {k : Nat} (hk : k < s.length) {l : Nat} : l ∈ region S (T.place + k) ↔ ∃ i ∈ s.leavesOf k, l = T.place + i := by
  rw [show region S (T.place + k) = footprint S.P (T.place + k) from rfl, mem_footprint]
  constructor
  · rintro ⟨hl, hlf, hp⟩
    have h₁ : partOf S.P l T.place := by
      have h₂ : partOf S.P (T.place + k) T.place := (h.grafted.part h.shape).2 ⟨Nat.le_add_right .., by omega⟩
      exact SyncInitAux.partOf_trans hw hp h₂
    obtain ⟨g₁, g₂⟩ := (h.grafted.part h.shape).1 h₁
    obtain ⟨i, rfl⟩ : ∃ i, l = T.place + i := ⟨l - T.place, by omega⟩
    have hi : i < s.length := by omega
    exact ⟨i, UnitShape.mem_leavesOf.2 ⟨hi, (h.leaf hi).1 hlf, (h.part hk hi).1 hp⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨g₁, g₂, g₃⟩ := UnitShape.mem_leavesOf.1 hi
    have hp := (h.part hk g₁).2 g₃
    exact ⟨hp.1, (h.leaf g₁).2 g₂, hp⟩

theorem Staged.mem (h : Staged T s f S) (hw : WF3 S.flat) {i : Nat} (hi : i < s.length) (hl : s.leaf i = true) : T.place + i ∈ region S T.place := by
  have : i ∈ s.leavesOf 0 := UnitShape.mem_leavesOf.2 ⟨hi, hl, by
    have := (h.part (k := 0) (List.length_pos_iff.2 h.shape.1) hi).1 ((h.grafted.part h.shape).2 ⟨Nat.le_add_right .., by omega⟩)
    exact this⟩
  exact (staged_region h hw (k := 0) (List.length_pos_iff.2 h.shape.1)).2 ⟨i, this, rfl⟩

/-- A place that the plans can name shares no leaf with `P`. -/
theorem Staged.disjoint (h : Staged T s f S) (hw : WF3 S.flat) {q : Nat} (hq : (T.hide s S).place q) : ¬ overlap S.P q T.place := by
  rintro ⟨l, h₁, h₂⟩
  rcases SyncInitAux.footprint_comparable hw h₁ h₂ with hp | hp
  · exact hq.2 ((h.grafted.part h.shape).1 hp)
  · obtain ⟨pl, hpl, hr, -⟩ := h.lodged.place
    rcases hp.2 with e | hc
    · exact hq.2 (by rw [← e]; exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (List.length_pos_iff.2 h.shape.1)⟩)
    · obtain ⟨o, ho, -⟩ := mem_chain hc
      have ho : (S.P[T.place]?).bind (·.parent) = some o := ho
      rw [hpl, Option.bind_some, hr] at ho; cases ho

/-- A request that names shown identities acts on shown places. -/
theorem Demand.Inside.shown_targets {R : IdSet} {d : Demand Θ} (hd : d.Inside R) : ∀ p ∈ d.targets, R.place p := by
  intro p hp
  cases d <;> simp only [Demand.targets, List.mem_cons, List.not_mem_nil, or_false] at hp
  case launch => obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp; exact (hd.2 v hv).2
  all_goals first
    | (subst hp; first | exact hd.2 | exact hd | exact hd.1.2 | exact hd.2.2 | exact hd.2.1)
    | (rcases hp with rfl | rfl
       · exact hd.1.2
       · exact hd.2.2)
end

/-! ## The steps -/

section
variable {T : ResultSlot Θ} {s : UnitShape} {f c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem staged_step (hk : KInvCA st.S) (hs : Succ c d st o w st') (h : Staged T s f st.S) (hf : f ∈ st'.S.frames) : Staged T s f st'.S :=
  ⟨h.shape, lodged_step hk hs h.lodged hf, h.grafted.extends (succ_extends hs)⟩

/-- A leaf of `P` that a step does not act on is as before (B1.4.5): its initialization, and its content if it is ordinary. -/
theorem Staged.untouched (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Staged T s f st.S) (hf : f ∈ st'.S.frames) {i : Nat} (hi : i < s.length) (hl : s.leaf i = true)
    (hn : ¬ ActsOn st.S d (T.place + i)) : st'.S.I (T.place + i) = st.S.I (T.place + i) ∧ (Ordinary Θ (T.place + i) → st'.V (T.place + i) = st.V (T.place + i)) := by
  have h' := staged_step hk hs h hf
  have hl' : T.place + i < st.S.P.length := by have := h.grafted.fits; omega
  have hu : st'.S.flat.Usable (T.place + i) :=
    usable_of_partOf hk'.1.1.2 _ _ _ (Nat.lt_succ_self _) ((h'.grafted.part h'.shape).2 ⟨Nat.le_add_right .., by omega⟩) (h'.lodged.usable hf)
  have := untouched_step hk hs hl' ((h.leaf hi).2 hl) hu hn
  exact ⟨this.1, this.2.1⟩

/-- **A request that does not name `P` leaves it as it is** (B4.6.1; B5.1.3), whatever its context: each of its leaves keeps its initialization and its ordinary content. An independent mutation is not concerned. -/
theorem spared_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Staged T s f st.S) (hf : f ∈ st'.S.frames) (hd : ∀ p ∈ d.targets, (T.hide s st.S).place p) :
    ∀ i < s.length, s.leaf i = true → st'.S.I (T.place + i) = st.S.I (T.place + i) ∧ (Ordinary Θ (T.place + i) → st'.V (T.place + i) = st.V (T.place + i)) := fun _ hi hl =>
  h.untouched hk hk' hs hf hi hl (targets_acts (fun p hp => h.disjoint hk.1.1.2 (hd p hp)) (h.mem hk.1.1.2 hi hl))

/-! ## The heads of a return -/

/-- A leaf is its own region. -/
theorem region_single {S : SC} {l : Nat} (hl : isLeaf S.P l) (hlt : l < S.P.length) : region S l = [l] := by
  have hm : ∀ x, x ∈ footprint S.P l ↔ x = l := fun x => Arena.mem_footprint_leaf hl hlt
  have hnd : (footprint S.P l).Nodup := List.nodup_range.sublist List.filter_sublist
  show footprint S.P l = [l]
  generalize footprint S.P l = r at hm hnd
  cases r with
  | nil => exact absurd ((hm l).2 rfl) List.not_mem_nil
  | cons a r =>
    obtain rfl := (hm a).1 (.head _)
    cases r with
    | nil => rfl
    | cons b r => exact absurd ((hm b).1 (.tail _ (.head _))) fun e => (List.nodup_cons.1 hnd).1 (e ▸ .head _)

theorem ResultSlot.out_inj {k k' : Nat} (h : T.out k = T.out k') : k = k' := by
  simp only [ResultSlot.out, Opd.lit.injEq, LVal.desig.injEq] at h; omega

theorem ResultSlot.out_eval (env : Env) (k : Nat) : ((T.out k).eval env).bind LVal.desig? = some (T.auth, T.place + k) := rfl

/-- The element of `P` that a head designates, if it establishes one. -/
theorem covers_out {X : Type} {k : Nat} (hk : k < s.length) {hd : Head Θ X} (hh : (∃ e, hd = .write (T.out k) e) ∨ (∃ e, hd = .transfer e (T.out k)) ∨ ∃ e, hd = .install e (T.out k)) {i : Nat} :
    i ∈ Returning.covers T s hd ↔ i ∈ s.leavesOf k := by
  have key : i ∈ (((List.range s.length).filter fun k' => decide (T.out k = T.out k')).flatMap s.leavesOf) ↔ i ∈ s.leavesOf k := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨k', hk', hi⟩
      rw [List.mem_filter, decide_eq_true_iff] at hk'
      rw [T.out_inj hk'.2]; exact hi
    · exact fun hi => ⟨k, List.mem_filter.2 ⟨List.mem_range.2 hk, decide_eq_true rfl⟩, hi⟩
  rcases hh with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact key

/-- **What a head of a return does to `P`** (S1 §63, §65, §67; B1.4.5; B5.2.2): the leaves of the element that it establishes become `Init`, and the other ones are as they were. A head that establishes none names shown
identities only. -/
theorem placed_step {R : IdSet} (hR : R = T.hide s st.S) {v env : Env} (he : EnvIn R (T.own s v) env) {hd : Head Θ Empty} (hin : hd.Inside R (T.own s v) ∨ hd.Owned R (T.own s v))
    (hp : Returning.Places T s hd) (hr : hd.request env = some (.core d)) (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Staged T s f st.S) (hf : f ∈ st'.S.frames) :
    ((∀ i, i ∉ Returning.covers T s hd) ∧ d.Inside R ∨
        ∃ k < s.length, (∀ i, i ∈ Returning.covers T s hd ↔ i ∈ s.leavesOf k) ∧ ((∃ vs, d = .write T.auth (T.place + k) vs) ∨ (∃ a src, d = .transfer a src T.auth (T.place + k)) ∨ ∃ x, d = .install x T.auth (T.place + k))) ∧
      ∀ i < s.length, s.leaf i = true → (i ∈ Returning.covers T s hd → st'.S.I (T.place + i) = .init) ∧
        (i ∉ Returning.covers T s hd → st'.S.I (T.place + i) = st.S.I (T.place + i) ∧ (Ordinary Θ (T.place + i) → st'.V (T.place + i) = st.V (T.place + i))) := by
  subst hR
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hw := hk.1.1.2
  -- a head that designates no element
  have aside : (∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k) → d.Inside (T.hide s st.S) := fun hn => by
    have hh : hd.Inside (T.hide s st.S) (T.own s v) := hin.elim id fun hh => hh.1.inside fun o ho => (hh.2 o ho).resolve_right fun ⟨k, hk, e⟩ => hn o ho k hk e
    obtain ⟨d', hd', hdin⟩ := hh.request he hr
    cases hd'; exact hdin
  have none' : (∀ i, i ∉ Returning.covers T s hd) → d.Inside (T.hide s st.S) → ∀ i < s.length, s.leaf i = true → (i ∈ Returning.covers T s hd → st'.S.I (T.place + i) = .init) ∧
      (i ∉ Returning.covers T s hd → st'.S.I (T.place + i) = st.S.I (T.place + i) ∧ (Ordinary Θ (T.place + i) → st'.V (T.place + i) = st.V (T.place + i))) := fun h₁ h₂ i hi hl =>
    ⟨fun h => absurd h (h₁ i), fun _ => spared_step hk hk' hs h hf h₂.shown_targets i hi hl⟩
  -- an element is established
  have one : ∀ {k}, k < s.length → (∀ i, i ∈ Returning.covers T s hd ↔ i ∈ s.leavesOf k) → (∀ i ∈ s.leavesOf k, st'.S.I (T.place + i) = .init) → (∀ i < s.length, i ∉ s.leavesOf k → s.leaf i = true → ¬ ActsOn st.S d (T.place + i)) →
      ∀ i < s.length, s.leaf i = true → (i ∈ Returning.covers T s hd → st'.S.I (T.place + i) = .init) ∧
      (i ∉ Returning.covers T s hd → st'.S.I (T.place + i) = st.S.I (T.place + i) ∧ (Ordinary Θ (T.place + i) → st'.V (T.place + i) = st.V (T.place + i))) := fun {k} _ h₂ h₃ h₄ i hi hl =>
    ⟨fun hc => h₃ i ((h₂ i).1 hc), fun hc => h.untouched hk hk' hs hf hi hl (h₄ i hi (fun h => hc ((h₂ i).2 h)) hl)⟩
  have reg : ∀ {k i}, k < s.length → (T.place + i ∈ region st.S (T.place + k) ↔ i ∈ s.leavesOf k) := fun {k i} hk₁ =>
    (staged_region h hw hk₁).trans ⟨fun ⟨j, hj, e⟩ => (show i = j by omega) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  -- the destination of the head
  have dest : ∀ d₀ : Opd, (∃ k < s.length, d₀ = T.out k) ∨ ∀ k < s.length, d₀ ≠ T.out k := fun d₀ => by
    by_cases h : ∃ k < s.length, d₀ = T.out k
    · exact .inl h
    · exact .inr fun k hk e => h ⟨k, hk, e⟩
  have empty : ∀ {d₀ : Opd}, (∀ k < s.length, d₀ ≠ T.out k) → ∀ i, i ∉ ((List.range s.length).filter fun k => decide (d₀ = T.out k)).flatMap s.leavesOf := fun hn i hi => by
    obtain ⟨k, hk, -⟩ := List.mem_flatMap.1 hi
    rw [List.mem_filter, decide_eq_true_iff, List.mem_range] at hk; exact hn k hk.1 hk.2
  have shown : ∀ {o : Opd} {t}, o ∈ hd.opds → (∀ k < s.length, o ≠ T.out k) → (o.eval env).bind LVal.desig? = some t → (T.hide s st.S).place t.2 := fun {o t} ho hn ht => by
    have : o.Inside (T.hide s st.S) (T.own s v) := hin.elim (fun h => h.opds o ho) fun h => (h.2 o ho).resolve_right fun ⟨k, hk, e⟩ => hn k hk e
    exact (this.desig he ht).2
  cases hd with
  | write d₀ e =>
    rcases dest d₀ with ⟨k, hk₁, rfl⟩ | hn
    · have hr₁ : ((e.eval env).bind LVal.data?).map (fun vs => (Req.core (.write T.auth (T.place + k) vs) : Req Θ Empty)) = some (.core d) := hr
      obtain ⟨vs, -, hr'⟩ := Option.map_eq_some_iff.1 hr₁
      cases hr'
      have hc : ∀ i, i ∈ Returning.covers T s (.write (T.out k) e : Head Θ Empty) ↔ i ∈ s.leavesOf k := fun i => covers_out hk₁ (.inl ⟨e, rfl⟩)
      refine ⟨.inr ⟨k, hk₁, hc, .inl ⟨vs, rfl⟩⟩, one hk₁ hc (fun i hi => ?_) fun _ _ hi _ h' => hi ((reg hk₁).1 h')⟩
      rw [hS]; exact ite_eq_left ((reg hk₁).2 hi)
    · have hall : ∀ o ∈ (.write d₀ e : Head Θ Empty).opds, ∀ k < s.length, o ≠ T.out k := by
        intro o ho; simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hn
        · exact hp
      exact ⟨.inl ⟨empty hn, aside hall⟩, none' (empty hn) (aside hall)⟩
  | transfer e d₀ =>
    rcases dest d₀ with ⟨k, hk₁, rfl⟩ | hn
    · obtain ⟨t, ht, hr'⟩ := Option.bind_eq_some_iff.1 hr
      cases hr'
      have hc : ∀ i, i ∈ Returning.covers T s (.transfer e (T.out k) : Head Θ Empty) ↔ i ∈ s.leavesOf k := fun i => covers_out hk₁ (.inr (.inl ⟨e, rfl⟩))
      have hsrc := shown (.head _) hp ht
      refine ⟨.inr ⟨k, hk₁, hc, .inr (.inl ⟨t.1, t.2, rfl⟩)⟩, one hk₁ hc (fun i hi => ?_) fun i hi₀ hi hl h' => h'.elim (fun h' => ?_) fun h' => hi ((reg hk₁).1 h')⟩
      · rw [hS]; exact ite_eq_left ((reg hk₁).2 hi)
      · exact h.disjoint hw hsrc ⟨_, h', h.mem hw hi₀ hl⟩
    · have hall : ∀ o ∈ (.transfer e d₀ : Head Θ Empty).opds, ∀ k < s.length, o ≠ T.out k := by
        intro o ho; simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hp
        · exact hn
      exact ⟨.inl ⟨empty hn, aside hall⟩, none' (empty hn) (aside hall)⟩
  | install e d₀ =>
    rcases dest d₀ with ⟨k, hk₁, rfl⟩ | hn
    · obtain ⟨u, hu, hr'⟩ := Option.bind_eq_some_iff.1 hr
      cases hr'
      have hc : ∀ i, i ∈ Returning.covers T s (.install e (T.out k) : Head Θ Empty) ↔ i ∈ s.leavesOf k := fun i => covers_out hk₁ (.inr (.inr ⟨e, rfl⟩))
      refine ⟨.inr ⟨k, hk₁, hc, .inr (.inr ⟨u.1, rfl⟩)⟩, one hk₁ hc (fun i hi => ?_) fun _ _ hi _ h' => hi ((reg hk₁).1 h')⟩
      have hl : T.place + i = T.place + k := by
        have := (reg hk₁).2 hi
        rw [show region st.S (T.place + k) = [T.place + k] from region_single hpre.leaf hpre.usable.lt, List.mem_singleton] at this; exact this
      rw [hS, hl]
      show (storeEff (st.S.view c) u.1 (T.place + k)).I (T.place + k) = _
      have hdh := hpre.derivedHeld
      unfold storeEff
      split
      · exact ite_eq_left rfl
      · rename_i hn; rw [hn] at hdh; exact hdh.elim
    · have hall : ∀ o ∈ (.install e d₀ : Head Θ Empty).opds, ∀ k < s.length, o ≠ T.out k := by
        intro o ho; simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hn
        · exact hp
      exact ⟨.inl ⟨empty hn, aside hall⟩, none' (empty hn) (aside hall)⟩
  | _ => exact ⟨.inl ⟨fun _ => List.not_mem_nil, aside hp⟩, none' (fun _ => List.not_mem_nil) (aside hp)⟩

/-- The content that an O10 gives to a leaf of `P` (B1.4.5), if it is ordinary. -/
theorem written_leaf {a k v : Nat} (hs : Succ c (.write a (T.place + k) [v] : Demand Θ) st o w st') (h : Staged T s f st.S) (hk₁ : k < s.length) (hl : s.leaf k = true)
    (ho : Ordinary Θ (T.place + k)) : st'.V (T.place + k) = some v := by
  have hlf := (h.leaf hk₁).2 hl
  have hlt : T.place + k < st.S.P.length := by have := h.grafted.fits; omega
  rw [hs.2.2.2.1]
  show setContents Θ st.V (region st.S (T.place + k)) [v] (T.place + k) = some v
  rw [show region st.S (T.place + k) = [T.place + k] from region_single hlf hlt]
  unfold setContents; simp [ho, assoc]

end

end Ern.ControlFlow
