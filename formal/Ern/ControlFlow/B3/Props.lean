import Ern.ControlFlow.B3.Designate
import Ern.ControlFlow.B3.Fix

/-!
# B3 — general properties of designation

Statements of block B3 of the control flow design text, sections B3.5.4–B3.5.6. The design text
is not normative; the frozen specifications prevail.

* Boolean vectors: membership of union, difference and closure.
* `close_ext`, `close_mono`, `close_least`: the support closure (B3.5.4, `close_e`).
* `Eqs.round_mono`, `Eqs.solve_least`: the joint equations are monotone, and the computed solution
  is below every post-fixed point (B3.5.4, joint least solution).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-! ## Boolean vectors -/

/-- Inclusion of finite sets of units. -/
def BS.le (s t : BS) : Prop := ∀ i, s.mem i = true → t.mem i = true

theorem BS.le_refl (s : BS) : s.le s := fun _ h => h

theorem BS.le_trans {s t u : BS} (h1 : s.le t) (h2 : t.le u) : s.le u :=
  fun i h => h2 i (h1 i h)

@[simp] theorem BS.mem_nil (i : Nat) : BS.mem [] i = false := by
  simp [BS.mem]

@[simp] theorem BS.mem_cons_zero (a : Bool) (s : BS) : BS.mem (a :: s) 0 = a := by
  simp [BS.mem]

@[simp] theorem BS.mem_cons_succ (a : Bool) (s : BS) (i : Nat) :
    BS.mem (a :: s) (i + 1) = s.mem i := by
  simp [BS.mem]

@[simp] theorem BS.mem_or (s t : BS) (i : Nat) : (s.or t).mem i = (s.mem i || t.mem i) := by
  induction s generalizing t i with
  | nil => simp [BS.or]
  | cons a s ih =>
    cases t with
    | nil => simp [BS.or]
    | cons b t => cases i <;> simp [BS.or, ih]

@[simp] theorem BS.mem_diff (s t : BS) (i : Nat) :
    (s.diff t).mem i = (s.mem i && !t.mem i) := by
  induction s generalizing t i with
  | nil => simp [BS.diff]
  | cons a s ih =>
    cases t with
    | nil => simp [BS.diff]
    | cons b t => cases i <;> simp [BS.diff, ih]

theorem BS.length_or (s t : BS) : (s.or t).length = max s.length t.length := by
  induction s generalizing t with
  | nil => simp [BS.or]
  | cons a s ih =>
    cases t with
    | nil => simp [BS.or]
    | cons b t => simp [BS.or, ih, Nat.succ_max_succ]

theorem BS.length_diff (s t : BS) : (s.diff t).length = s.length := by
  induction s generalizing t with
  | nil => simp [BS.diff]
  | cons a s ih =>
    cases t with
    | nil => simp [BS.diff]
    | cons b t => simp [BS.diff, ih]

theorem BS.length_ofList (n : Nat) (xs : List Nat) : (BS.ofList n xs).length = n := by
  simp [BS.ofList]

@[simp] theorem BS.mem_none (n i : Nat) : (BS.none n).mem i = false := by
  simp only [BS.none, BS.mem, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

@[simp] theorem BS.mem_ofList (n : Nat) (xs : List Nat) (i : Nat) :
    (BS.ofList n xs).mem i = (decide (i < n) && xs.contains i) := by
  simp only [BS.ofList, BS.mem, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < n <;> simp [h]

@[simp] theorem BS.mem_map_range (k : Nat) (f : Nat → Bool) (x : Nat) :
    BS.mem ((List.range k).map f) x = (decide (x < k) && f x) := by
  simp only [BS.mem, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : x < k <;> simp [h]

theorem BS.mem_elems (s : BS) (u : Nat) : u ∈ s.elems ↔ s.mem u = true := by
  constructor
  · intro h
    simp only [BS.elems, List.mem_filter] at h
    exact h.2
  · intro h
    simp only [BS.elems, List.mem_filter, List.mem_range]
    refine ⟨?_, h⟩
    by_cases hl : u < s.length
    · exact hl
    · simp [BS.mem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hl)] at h

theorem BS.le_or_left (s t : BS) : s.le (s.or t) := fun i h => by simp [h]

theorem BS.le_or_right (s t : BS) : t.le (s.or t) := fun i h => by simp [h]

theorem BS.or_mono {s s' t t' : BS} (hs : s.le s') (ht : t.le t') : (s.or t).le (s'.or t') := by
  intro i h
  simp only [BS.mem_or, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (hs i h)
  · exact Or.inr (ht i h)

theorem BS.diff_mono {s s' : BS} (t : BS) (hs : s.le s') : (s.diff t).le (s'.diff t) := by
  intro i h
  simp only [BS.mem_diff, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨hs i h.1, h.2⟩

/-! ## Support closure (B3.5.4, `close_e`) -/

/-- The supports `sup` are included in `sup'`. -/
def SupLe (sup sup' : Nat → List Nat) : Prop := ∀ u i, i ∈ sup u → i ∈ sup' u

theorem mem_closeStep (n : Nat) (sup : Nat → List Nat) (X : BS) (i : Nat) :
    (closeStep n sup X).mem i = true ↔
      X.mem i = true ∨ (i < n ∧ ∃ u, X.mem u = true ∧ i ∈ sup u) := by
  simp only [closeStep, BS.mem_or, BS.mem_ofList, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, List.mem_flatMap, BS.mem_elems]

theorem closeStep_ext (n : Nat) (sup : Nat → List Nat) (X : BS) : X.le (closeStep n sup X) :=
  fun i h => (mem_closeStep n sup X i).2 (Or.inl h)

theorem closeStep_mono (n : Nat) {sup sup' : Nat → List Nat} {X Y : BS} (hs : SupLe sup sup')
    (hX : X.le Y) : (closeStep n sup X).le (closeStep n sup' Y) := by
  intro i h
  rw [mem_closeStep] at h ⊢
  rcases h with h | ⟨hi, u, hu, hiu⟩
  · exact Or.inl (hX i h)
  · exact Or.inr ⟨hi, u, hX u hu, hs u i hiu⟩

theorem repeat_closeStep_ext (n : Nat) (sup : Nat → List Nat) (X : BS) :
    ∀ k, X.le (Nat.repeat (closeStep n sup) k X)
  | 0 => BS.le_refl X
  | k + 1 => BS.le_trans (repeat_closeStep_ext n sup X k) (closeStep_ext n sup _)

theorem close_ext (n : Nat) (sup : Nat → List Nat) (X : BS) : X.le (close n sup X) :=
  repeat_closeStep_ext n sup X n

theorem repeat_closeStep_mono (n : Nat) {sup sup' : Nat → List Nat} {X Y : BS}
    (hs : SupLe sup sup') (hX : X.le Y) :
    ∀ k, (Nat.repeat (closeStep n sup) k X).le (Nat.repeat (closeStep n sup') k Y)
  | 0 => hX
  | k + 1 => closeStep_mono n hs (repeat_closeStep_mono n hs hX k)

theorem close_mono (n : Nat) {sup sup' : Nat → List Nat} {X Y : BS} (hs : SupLe sup sup')
    (hX : X.le Y) : (close n sup X).le (close n sup' Y) :=
  repeat_closeStep_mono n hs hX n

/-- **The closure is below every closed superset** (B3.5.4, `close_e` is least): a set `Y` that
contains `X` and every support, below `n`, of its members contains the closure. -/
theorem close_least (n : Nat) (sup : Nat → List Nat) (X Y : BS) (hX : X.le Y)
    (hY : ∀ u i, Y.mem u = true → i ∈ sup u → i < n → Y.mem i = true) :
    (close n sup X).le Y := by
  suffices ∀ k, (Nat.repeat (closeStep n sup) k X).le Y from this n
  intro k
  induction k with
  | zero => exact hX
  | succ k ih =>
    intro i h
    simp only [Nat.repeat] at h
    rw [mem_closeStep] at h
    rcases h with h | ⟨hi, u, hu, hiu⟩
    · exact ih i h
    · exact hY u i (ih u hu) hiu hi

/-! ## Monotonicity of the joint equations (B3.5.4) -/

/-- Pointwise inclusion of indexed sets of units. -/
def LLe (l l' : List BS) : Prop := ∀ m i, (l.getD m []).mem i = true → (l'.getD m []).mem i = true

/-- Pointwise inclusion of demands and suspended-route facts. -/
def SLe (a b : List BS × List BS) : Prop := LLe a.1 b.1 ∧ LLe a.2 b.2

theorem LLe.trans {a b c : List BS} (h1 : LLe a b) (h2 : LLe b c) : LLe a c :=
  fun m i h => h2 m i (h1 m i h)

theorem SLe.trans {a b c : List BS × List BS} (h1 : SLe a b) (h2 : SLe b c) : SLe a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem mem_getD_none (l : List BS) (m k i : Nat) :
    (l.getD m (BS.none k)).mem i = (l.getD m []).mem i := by
  simp only [List.getD_eq_getElem?_getD]
  cases l[m]? <;> simp

theorem getD_map_range {β : Type} (k : Nat) (f : Nat → β) (d : β) (n : Nat) :
    ((List.range k).map f).getD n d = if n < k then f n else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : n < k <;> simp [h]

theorem STab.sup_mono (pol : SuspPolicy) (T : STab) {Sp Sp' : List BS} (h : LLe Sp Sp') :
    SupLe (T.sup pol Sp) (T.sup pol Sp') := by
  intro u i hi
  unfold STab.sup at hi ⊢
  cases pol with
  | none => exact hi
  | cond | noReq =>
    simp only [List.mem_append, List.mem_filter] at hi ⊢
    rcases hi with hi | ⟨hi, hm⟩
    · exact Or.inl hi
    · exact Or.inr ⟨hi, h u i hm⟩

namespace Eqs
variable (E : Eqs)

theorem closeT_mono (T : STab) {Sp Sp' : List BS} {X Y : BS} (hS : LLe Sp Sp') (hX : X.le Y) :
    (E.closeT T Sp X).le (E.closeT T Sp' Y) :=
  close_mono E.nU (STab.sup_mono E.pol T hS) hX

theorem edgeL_mono {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (n : Nat)
    (e : Option Nat) : (E.edgeL Lv Sp n e).le (E.edgeL Lv' Sp' n e) := by
  cases e with
  | none => exact BS.le_refl _
  | some m =>
    unfold edgeL
    cases hr : (E.nd n).reach
    · simp only [Bool.false_eq_true, ite_false]; exact BS.le_refl _
    · simp only [ite_true]
      refine E.closeT_mono _ hS ?_
      intro i h
      rw [mem_getD_none] at h ⊢
      exact hL m i h

theorem foldl_or_mono {γ : Type} (g g' : γ → BS) (hg : ∀ e, (g e).le (g' e)) :
    ∀ (es : List γ) (a a' : BS), a.le a' →
      (es.foldl (fun acc e => acc.or (g e)) a).le (es.foldl (fun acc e => acc.or (g' e)) a')
  | [], _, _, h => h
  | e :: es, _, _, h => foldl_or_mono g g' hg es _ _ (BS.or_mono h (hg e))

theorem outL_mono {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (n : Nat) :
    (E.outL Lv Sp n).le (E.outL Lv' Sp' n) :=
  foldl_or_mono _ _ (E.edgeL_mono hL hS n) _ _ _ (BS.le_refl _)

theorem liveIn_mono {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (n : Nat) :
    (E.liveIn Lv Sp n).le (E.liveIn Lv' Sp' n) := by
  by_cases hr : (E.nd n).reach = true
  · simp only [liveIn, hr, ite_true]
    exact E.closeT_mono _ hS (BS.or_mono (BS.le_refl _) (BS.diff_mono _ (E.outL_mono hL hS n)))
  · simp only [liveIn, hr, ite_false, Bool.false_eq_true]; exact BS.le_refl _

theorem suspNew_mono {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (c : Nat) :
    (E.suspNew Lv Sp c).le (E.suspNew Lv' Sp' c) := by
  intro x h
  simp only [suspNew, BS.mem_map_range, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.mem_map, decide_eq_true_eq] at h ⊢
  obtain ⟨hx, ⟨hr, hc⟩, hq⟩ := h
  refine ⟨hx, ⟨hr, hc⟩, ?_⟩
  rcases hq with hq | ⟨_, ⟨e, he, rfl⟩, hm⟩
  · exact Or.inl hq
  · exact Or.inr ⟨_, ⟨e, he, rfl⟩, E.edgeL_mono hL hS _ e x hm⟩

/-- **The joint equations are monotone** (B3.5.4): more demands and more suspended-route facts
give more demands and more facts. -/
theorem round_mono {a b : List BS × List BS} (h : SLe a b) : SLe (E.round a) (E.round b) := by
  constructor
  · intro m i hm
    simp only [round, getD_map_range] at hm ⊢
    split at hm
    · simp only [‹_ < _›, ↓reduceIte]; exact E.liveIn_mono h.1 h.2 m i hm
    · simp at hm
  · intro c x hc
    simp only [round, getD_map_range] at hc ⊢
    split at hc
    · simp only [‹_ < _›, ↓reduceIte]
      rw [BS.mem_or] at hc ⊢
      simp only [Bool.or_eq_true] at hc ⊢
      rcases hc with hc | hc
      · rw [mem_getD_none] at hc ⊢; exact Or.inl (h.2 c x hc)
      · exact Or.inr (E.suspNew_mono h.1 h.2 c x hc)
    · simp at hc

theorem bot_le (y : List BS × List BS) : SLe E.bot y := by
  constructor <;> intro m i h <;>
    simp only [bot, List.getD_eq_getElem?_getD, List.getElem?_replicate] at h <;>
    split at h <;> simp at h

/-- **The computed demands are least** (B3.5.4, joint least solution): the solution of the joint
equations, iterated from bottom, is below every post-fixed point of the equations, demands and
suspended-route facts together. -/
theorem solve_least (y : List BS × List BS) (hy : SLe (E.round y) y) : SLe E.solve y :=
  iterFix_le SLe E.round (fun _ _ _ => SLe.trans) (fun _ _ => E.round_mono) y hy _ _ (E.bot_le y)

/-! ## The joint equations reach their fixed point (B3.5.4, finite domain) -/

theorem _root_.Ern.ControlFlow.B3.length_closeStep (n : Nat) (sup : Nat → List Nat) (X : BS) (h : X.length = n) :
    (closeStep n sup X).length = n := by
  simp only [closeStep, BS.length_or, BS.length_ofList, h, Nat.max_self]

theorem _root_.Ern.ControlFlow.B3.length_close (n : Nat) (sup : Nat → List Nat) (X : BS) (h : X.length = n) :
    (close n sup X).length = n := by
  suffices ∀ k, (Nat.repeat (closeStep n sup) k X).length = n from this n
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact length_closeStep n sup _ ih

/-- The demands are sets of `nU` units on each node, the suspended-route facts sets of `nA`
authority roles for each authority role. -/
def Shaped (st : List BS × List BS) : Prop :=
  st.1.length = E.T.length ∧ (∀ s ∈ st.1, s.length = E.nU) ∧
  st.2.length = E.nA ∧ ∀ s ∈ st.2, s.length = E.nA

/-- The node tables generate sets of `nU` units. -/
def WF : Prop := ∀ t ∈ E.T, t.gen.length = E.nU

theorem _root_.Ern.ControlFlow.B3.length_getD_of_all {l : List BS} {w : Nat} (h : ∀ s ∈ l, s.length = w) (m : Nat) :
    (l.getD m (BS.none w)).length = w := by
  simp only [List.getD_eq_getElem?_getD]
  cases hm : l[m]? with
  | none => simp [BS.none]
  | some s => exact h s (List.mem_of_getElem? hm)

theorem length_edgeL {Lv Sp : List BS} (hL : ∀ s ∈ Lv, s.length = E.nU) (n : Nat)
    (e : Option Nat) : (E.edgeL Lv Sp n e).length = E.nU := by
  cases e with
  | none => simp [edgeL, BS.none]
  | some m =>
    unfold edgeL
    cases (E.nd n).reach
    · simp [BS.none]
    · exact length_close _ _ _ (length_getD_of_all hL m)

theorem _root_.Ern.ControlFlow.B3.length_foldl_or {γ : Type} (g : γ → BS) (w : Nat) (hg : ∀ e, (g e).length = w) :
    ∀ (es : List γ) (a : BS), a.length = w → (es.foldl (fun acc e => acc.or (g e)) a).length = w
  | [], _, h => h
  | e :: es, a, h => length_foldl_or g w hg es _ (by simp [BS.length_or, h, hg e])

theorem length_liveIn (hW : E.WF) {Lv Sp : List BS} (hL : ∀ s ∈ Lv, s.length = E.nU) (n : Nat)
    (hn : n < E.T.length) : (E.liveIn Lv Sp n).length = E.nU := by
  have hg : (E.nd n).gen.length = E.nU := hW _ (by
    simp only [nd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn)
  have ho : (E.outL Lv Sp n).length = E.nU :=
    length_foldl_or _ _ (E.length_edgeL hL n) _ _ (by simp [BS.none])
  by_cases hr : (E.nd n).reach = true
  · simp only [liveIn, hr, ite_true]
    exact length_close _ _ _ (by simp [BS.length_or, BS.length_diff, hg, ho])
  · simp [liveIn, hr, BS.none]

theorem round_shaped (hW : E.WF) {st : List BS × List BS} (h : E.Shaped st) :
    E.Shaped (E.round st) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [round], ?_, by simp [round], ?_⟩
  · intro s hs
    simp only [round, List.mem_map, List.mem_range] at hs
    obtain ⟨n, hn, rfl⟩ := hs
    exact E.length_liveIn hW h2 n hn
  · intro s hs
    simp only [round, List.mem_map, List.mem_range] at hs
    obtain ⟨c, _, rfl⟩ := hs
    have hc := length_getD_of_all h4 c
    simp only [List.getD_eq_getElem?_getD] at hc
    simp [BS.length_or, hc, suspNew]

/-- The number of members of a set of units. -/
def _root_.Ern.ControlFlow.B3.BS.count (s : BS) : Nat := List.count true s

/-- The number of members of indexed sets of units. -/
def _root_.Ern.ControlFlow.B3.LCount (l : List BS) : Nat := (l.map BS.count).sum

theorem _root_.Ern.ControlFlow.B3.BS.count_le_length (s : BS) : BS.count s ≤ s.length := List.count_le_length

theorem _root_.Ern.ControlFlow.B3.BS.le_cons {a b : Bool} {s t : BS} (h : BS.le (a :: s) (b :: t)) :
    (a = true → b = true) ∧ s.le t :=
  ⟨fun ha => by simpa using h 0 (by simpa using ha), fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩

theorem _root_.Ern.ControlFlow.B3.BS.count_mono : ∀ (s t : BS), s.length = t.length → s.le t →
    BS.count s ≤ BS.count t ∧ (s ≠ t → BS.count s < BS.count t)
  | [], [], _, _ => ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | a :: s, b :: t, hl, h => by
    obtain ⟨hab, hst⟩ := BS.le_cons h
    obtain ⟨ih1, ih2⟩ := BS.count_mono s t (by simpa using hl) hst
    simp only [BS.count, List.count_cons] at ih1 ih2 ⊢
    constructor
    · cases a <;> cases b <;> simp_all <;> omega
    · intro hne
      by_cases hs : s = t
      · subst hs
        cases a <;> cases b <;> simp_all
      · have := ih2 hs
        cases a <;> cases b <;> simp_all <;> omega

theorem _root_.Ern.ControlFlow.B3.LCount_mono : ∀ (l l' : List BS), l.length = l'.length →
    (∀ i (h : i < l.length) (h' : i < l'.length), l[i].length = l'[i].length) → LLe l l' →
    LCount l ≤ LCount l' ∧ (l ≠ l' → LCount l < LCount l')
  | [], [], _, _, _ => ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | a :: l, b :: l', hl, hw, h => by
    have hab : a.le b := fun i hi => by simpa using h 0 i (by simpa using hi)
    have hll : LLe l l' := fun m i hi => by simpa using h (m + 1) i (by simpa using hi)
    obtain ⟨c1, c2⟩ := BS.count_mono a b (hw 0 (by simp) (by simp)) hab
    obtain ⟨i1, i2⟩ := LCount_mono l l' (by simpa using hl)
      (fun i h h' => by
        have := hw (i + 1) (Nat.succ_lt_succ h) (Nat.succ_lt_succ h')
        rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this) hll
    simp only [LCount, List.map_cons, List.sum_cons] at i1 i2 ⊢
    constructor
    · omega
    · intro hne
      by_cases hb : a = b
      · subst hb
        have := i2 (fun he => hne (by rw [he]))
        omega
      · have := c2 hb
        omega

theorem _root_.Ern.ControlFlow.B3.LCount_le (l : List BS) (w : Nat) (h : ∀ s ∈ l, s.length = w) :
    LCount l ≤ l.length * w := by
  induction l with
  | nil => simp [LCount]
  | cons a l ih =>
    simp only [LCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have ha := h a (by simp)
    have := BS.count_le_length a
    have := ih (fun s hs => h s (by simp [hs]))
    rw [Nat.succ_mul]
    omega

/-- **The joint equations reach their fixed point within the bound** (B3.5.4): on node tables that
generate sets of `nU` units, the iteration from bottom ends on a solution of the equations. -/
theorem solve_fixed (hW : E.WF) : E.round E.solve = E.solve := by
  let μ : List BS × List BS → Nat := fun st => LCount st.1 + LCount st.2
  let P : List BS × List BS → Prop := fun st => E.Shaped st ∧ SLe st (E.round st)
  refine iterFix_fixed E.round P μ (E.T.length * E.nU + E.nA * E.nA) ?_ ?_ ?_ E.bound E.bot ?_ ?_
  · intro st ⟨⟨h1, h2, h3, h4⟩, _⟩
    have := LCount_le st.1 _ h2
    have := LCount_le st.2 _ h4
    simp only [μ]
    rw [h1] at *; rw [h3] at *
    omega
  · intro st ⟨hs, hle⟩
    exact ⟨E.round_shaped hW hs, E.round_mono hle⟩
  · intro st ⟨⟨h1, h2, h3, h4⟩, hle⟩ hne
    obtain ⟨⟨r1, r2, r3, r4⟩⟩ := (⟨E.round_shaped hW ⟨h1, h2, h3, h4⟩⟩ : Nonempty (E.Shaped (E.round st)))
    have w1 : ∀ i (h : i < st.1.length) (h' : i < (E.round st).1.length),
        st.1[i].length = (E.round st).1[i].length := fun i h h' => by
      rw [h2 _ (List.getElem_mem h), r2 _ (List.getElem_mem h')]
    have w2 : ∀ i (h : i < st.2.length) (h' : i < (E.round st).2.length),
        st.2[i].length = (E.round st).2[i].length := fun i h h' => by
      rw [h4 _ (List.getElem_mem h), r4 _ (List.getElem_mem h')]
    obtain ⟨a1, a2⟩ := LCount_mono st.1 (E.round st).1 (by rw [h1, r1]) w1 hle.1
    obtain ⟨b1, b2⟩ := LCount_mono st.2 (E.round st).2 (by rw [h3, r3]) w2 hle.2
    simp only [μ]
    by_cases e1 : st.1 = (E.round st).1
    · have e2 : st.2 ≠ (E.round st).2 := fun e2 => hne (Prod.ext e1.symm e2.symm)
      have := b2 e2
      omega
    · have := a2 e1
      omega
  · refine ⟨⟨by simp [bot], ?_, by simp [bot], ?_⟩, E.bot_le _⟩
    · intro s hs; simp only [bot, List.mem_replicate] at hs; rw [hs.2]; simp [BS.none]
    · intro s hs; simp only [bot, List.mem_replicate] at hs; rw [hs.2]; simp [BS.none]
  · have : μ E.bot = 0 := by
      simp only [μ, bot, LCount, List.map_replicate]
      simp [BS.count, BS.none, List.count_replicate]
    simp only [bound, this]
    omega

end Eqs

/-! ## The support closure is closed (B3.5.4, `close`) -/

theorem BS.mem_lt {s : BS} {i : Nat} (h : s.mem i = true) : i < s.length := by
  by_cases hi : i < s.length
  · exact hi
  · simp [BS.mem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)] at h

theorem BS.full_of_count : ∀ (s : BS), BS.count s = s.length → ∀ i, i < s.length → s.mem i = true
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: s, h, i, hi => by
    have hc := BS.count_le_length s
    cases a with
    | false =>
      simp only [BS.count, List.count_cons, List.length_cons] at h hc
      simp at h; omega
    | true =>
      simp only [BS.count, List.count_cons, List.length_cons] at h
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases i with
      | zero => rfl
      | succ i =>
        rw [BS.mem_cons_succ]
        exact BS.full_of_count s (by simp only [BS.count]; omega) i (by simpa using hi)

theorem BS.ext_le : ∀ (s t : BS), s.length = t.length → s.le t → t.le s → s = t
  | [], [], _, _, _ => rfl
  | a :: s, b :: t, hl, h1, h2 => by
    obtain ⟨hab, hst⟩ := BS.le_cons h1
    obtain ⟨hba, hts⟩ := BS.le_cons h2
    have : a = b := by cases a <;> cases b <;> simp_all
    rw [this, BS.ext_le s t (by simpa using hl) hst hts]

theorem repeat_closeStep_length (n : Nat) (sup : Nat → List Nat) (X : BS) (h : X.length = n) :
    ∀ k, (Nat.repeat (closeStep n sup) k X).length = n
  | 0 => h
  | k + 1 => length_closeStep n sup _ (repeat_closeStep_length n sup X h k)

theorem repeat_closeStep_cases (n : Nat) (sup : Nat → List Nat) (X : BS) (h : X.length = n) :
    ∀ k, closeStep n sup (Nat.repeat (closeStep n sup) k X) = Nat.repeat (closeStep n sup) k X ∨
      k ≤ BS.count (Nat.repeat (closeStep n sup) k X)
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    have hk := repeat_closeStep_length n sup X h k
    by_cases hf : closeStep n sup (Nat.repeat (closeStep n sup) k X) = Nat.repeat (closeStep n sup) k X
    · left
      show closeStep n sup (closeStep n sup _) = closeStep n sup _
      rw [hf, hf]
    · right
      show k + 1 ≤ BS.count (closeStep n sup _)
      rcases repeat_closeStep_cases n sup X h k with hf' | hc
      · exact absurd hf' hf
      · have := (BS.count_mono _ _ (by rw [hk, length_closeStep n sup _ hk])
          (closeStep_ext n sup _)).2 (fun e => hf e.symm)
        omega

/-- **The support closure is closed** (B3.5.4, `close`): on a set of `n` units, `n` steps reach a
set that one more step leaves unchanged. With `close_ext` and `close_least`, `close n sup X` is the
least set of units containing `X` and closed under `sup`. -/
theorem close_closed (n : Nat) (sup : Nat → List Nat) (X : BS) (h : X.length = n) :
    closeStep n sup (close n sup X) = close n sup X := by
  unfold close
  rcases repeat_closeStep_cases n sup X h n with hf | hc
  · exact hf
  · have hl := repeat_closeStep_length n sup X h n
    have hfull := BS.full_of_count _ (Nat.le_antisymm (BS.count_le_length _) (by rw [hl]; exact hc))
    refine BS.ext_le _ _ (by rw [length_closeStep n sup _ hl]; exact hl.symm) ?_ (closeStep_ext n sup _)
    intro i hi
    have := BS.mem_lt hi
    rw [length_closeStep n sup _ hl] at this
    exact hfull i (by rw [hl]; exact this)

/-! ## List lemmas without choice -/

theorem nodup_range' : ∀ (s n : Nat), (List.range' s n).Nodup
  | _, 0 => List.nodup_nil
  | s, n + 1 => by
    rw [List.range'_succ]
    refine List.Pairwise.cons (fun b hb e => ?_) (nodup_range' (s + 1) n)
    rw [List.mem_range'_1] at hb
    subst e
    exact Nat.lt_irrefl _ hb.1

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  rw [List.range_eq_range']; exact nodup_range' 0 n

theorem getElem?_modAt {α : Type} (f : α → α) : ∀ (l : List α) (i m : Nat),
    (modAt l i f)[m]? = if m = i then l[m]?.map f else l[m]?
  | [], i, m => by simp only [modAt, List.modify_nil, List.getElem?_nil, Option.map_none]; split <;> rfl
  | a :: l, 0, 0 => by simp only [modAt, List.modify_zero_cons]; rfl
  | a :: l, 0, m + 1 => by simp only [modAt, List.modify_zero_cons]; rfl
  | a :: l, i + 1, 0 => by simp only [modAt, List.modify_succ_cons]; rfl
  | a :: l, i + 1, m + 1 => by
    simp only [modAt, List.modify_succ_cons, List.getElem?_cons_succ]
    have := getElem?_modAt f l i m
    simp only [modAt] at this
    rw [this]
    by_cases h : m = i
    · simp only [h, ↓reduceIte]
    · have h' : ¬ m + 1 = i + 1 := fun e => h (Nat.succ.inj e)
      simp only [h, h', ↓reduceIte]

theorem filter_nil_iff {α : Type} (p : α → Bool) : ∀ l : List α,
    l.filter p = [] ↔ ∀ a ∈ l, ¬ p a = true
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => rfl)⟩
  | a :: l => by
    rw [List.filter_cons]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte]
      exact ⟨(fun h => nomatch h), (fun h => absurd ha (h a List.mem_cons_self))⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      rw [filter_nil_iff p l]
      constructor
      · intro h b hb
        rcases List.mem_cons.mp hb with e | hb
        · exact e ▸ ha
        · exact h b hb
      · intro h b hb; exact h b (List.mem_cons_of_mem a hb)

end Ern.ControlFlow.B3
