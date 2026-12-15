import Ern.ControlFlow.B3.Judge
import Ern.ControlFlow.B3.Props

/-!
# B3 — the forward judgment: monotone equations, least solution, decision

Statements of sections B3.6.2, B3.6.5 and B3.6.6 of the B3 design text on the judgment of
`Judge`. The design text is not normative; the frozen specifications prevail.

* `JCtx.roundJ_mono`: the forward equations are monotone in the information order.
* `JCtx.solveJ_least`: the computed annotation lies below every annotation closed under them.
* `JCtx.okAt_anti`: a request proved in a state is proved in every state with fewer possibilities.
* `JCtx.Judged`: the relation decided, an annotation closed under the equations proving every
  request it reaches; `JCtx.judged_of_failing`, `JCtx.failing_of_judged`: the decision agrees
  with it, given that the computed annotation is a solution.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-! ## Information order (B3.6.2, B3.6.5) -/

/-- Fewer possibilities, componentwise. -/
def JLe (X Y : JS) : Prop := LLe X Y

/-- Information order on possibly unreachable states: `Unreachable` is the bottom. -/
def OLe : Option JS → Option JS → Prop
  | none, _ => True
  | some _, none => False
  | some X, some Y => JLe X Y

/-- Information order on annotations, pointwise. -/
def ALe (A B : List (Option JS)) : Prop := ∀ n, OLe (A.getD n none) (B.getD n none)

theorem JLe.refl (X : JS) : JLe X X := fun _ _ h => h

theorem JLe.trans {X Y Z : JS} (h1 : JLe X Y) (h2 : JLe Y Z) : JLe X Z := LLe.trans h1 h2

theorem OLe.refl : ∀ x : Option JS, OLe x x
  | none => trivial
  | some X => JLe.refl X

theorem OLe.trans : ∀ {x y z : Option JS}, OLe x y → OLe y z → OLe x z
  | none, _, _, _, _ => trivial
  | some _, none, _, h, _ => absurd h id
  | some _, some _, none, _, h => absurd h id
  | some _, some _, some _, h1, h2 => JLe.trans h1 h2

theorem ALe.refl (A : List (Option JS)) : ALe A A := fun _ => OLe.refl _

theorem ALe.trans {A B C : List (Option JS)} (h1 : ALe A B) (h2 : ALe B C) : ALe A C :=
  fun n => OLe.trans (h1 n) (h2 n)

/-! ## Components after the updates (B3.6.3) -/

theorem getD_pad (X : JS) (i m : Nat) : (pad X i).getD m [] = X.getD m [] := by
  simp only [pad, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : m < X.length
  · simp [h]
  · simp only [h]
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt h)]
    simp only [List.getElem?_replicate]
    by_cases h2 : m - X.length < i + 1 - X.length <;> simp [h2]

theorem length_pad (X : JS) (i : Nat) : i < (pad X i).length := by
  simp only [pad, List.length_append, List.length_replicate]; omega

theorem getD_setC (X : JS) (i m : Nat) (c : BS) :
    (setC X i c).getD m [] = if m = i then c else X.getD m [] := by
  simp only [setC, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : m = i
  · subst h; simp [length_pad]
  · have h' : ¬ i = m := fun e => h e.symm
    simp only [h', h, ↓reduceIte]
    have := getD_pad X i m
    simp only [List.getD_eq_getElem?_getD] at this
    exact this

theorem getD_orC (X : JS) (i m : Nat) (c : BS) :
    (orC X i c).getD m [] = if m = i then (X.getD i []).or c else X.getD m [] := by
  simp only [orC, modAt, List.getD_eq_getElem?_getD, List.getElem?_modify]
  have hp := getD_pad X i
  simp only [List.getD_eq_getElem?_getD] at hp
  by_cases h : m = i
  · subst h
    simp only [↓reduceIte]
    have hx := List.getElem?_eq_getElem (length_pad X m)
    have := hp m
    rw [hx] at this ⊢
    simp only [Option.getD_some] at this
    rw [← this]; rfl
  · have h' : ¬ i = m := fun e => h e.symm
    simp only [h', h, ↓reduceIte]
    rw [show ((fun a => a) <$> (pad X i)[m]?) = (pad X i)[m]? from by cases (pad X i)[m]? <;> rfl]
    exact hp m

theorem BS.or_nil (s : BS) : s.or [] = s := by cases s <;> rfl

theorem getD_join : ∀ (X Y : JS) (m : Nat), (X.join Y).getD m [] = (X.getD m []).or (Y.getD m [])
  | [], Y, m => by simp [JS.join, BS.or]
  | a :: X, [], m => by
    cases m <;> simp [JS.join, BS.or_nil]
  | a :: X, b :: Y, m => by
    cases m with
    | zero => simp [JS.join]
    | succ m => simpa [JS.join] using getD_join X Y m

/-! ## Monotone updates (B3.6.3) -/

theorem setC_JLe {X Y : JS} (h : JLe X Y) (i : Nat) (c : BS) : JLe (setC X i c) (setC Y i c) := by
  intro m j hm
  rw [getD_setC] at hm ⊢
  split at hm
  · simp [*]
  · simp only [*, ↓reduceIte]; exact h m j hm

theorem orC_JLe {X Y : JS} (h : JLe X Y) (i : Nat) (c : BS) : JLe (orC X i c) (orC Y i c) := by
  intro m j hm
  rw [getD_orC] at hm ⊢
  split at hm
  · simp only [*, ↓reduceIte]; exact BS.or_mono (h i) (BS.le_refl c) j hm
  · simp only [*, ↓reduceIte]; exact h m j hm

theorem foldl_JLe {β : Type} (f : JS → β → JS) (hf : ∀ b X Y, JLe X Y → JLe (f X b) (f Y b)) :
    ∀ (l : List β) (X Y : JS), JLe X Y → JLe (l.foldl f X) (l.foldl f Y)
  | [], _, _, h => h
  | b :: l, X, Y, h => foldl_JLe f hf l _ _ (hf b X Y h)

theorem join_JLe {X X' Y Y' : JS} (hX : JLe X X') (hY : JLe Y Y') : JLe (X.join Y) (X'.join Y') := by
  intro m j hm
  rw [getD_join] at hm ⊢
  exact BS.or_mono (hX m) (hY m) j hm

theorem le_join_left (X Y : JS) : JLe X (X.join Y) := by
  intro m j hm; rw [getD_join, BS.mem_or, hm]; rfl

theorem le_join_right (X Y : JS) : JLe Y (X.join Y) := by
  intro m j hm; rw [getD_join, BS.mem_or, hm, Bool.or_true]

theorem jjoin_OLe {x x' y y' : Option JS} (hx : OLe x x') (hy : OLe y y') :
    OLe (jjoin x y) (jjoin x' y') := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> simp only [jjoin, OLe] at hx hy ⊢
  all_goals first
    | trivial | exact hx | exact hy | exact join_JLe hx hy
    | exact JLe.trans hx (le_join_left _ _) | exact JLe.trans hy (le_join_right _ _)

/-! ## Monotone transfer and equations (B3.6.3, B3.6.5) -/

namespace JCtx
variable (J : JCtx)

theorem setPs_JLe {X Y : JS} (h : JLe X Y) (qs : List Nat) (v : Nat) :
    JLe (J.setPs X qs v) (J.setPs Y qs v) := by
  unfold setPs
  apply foldl_JLe _ _ _ _ _ h
  intro b X Y h
  exact setC_JLe h _ _

theorem endAs_JLe {X Y : JS} (h : JLe X Y) (xs ys : List Nat) :
    JLe (endAs X xs ys) (endAs Y xs ys) := by
  unfold endAs
  apply foldl_JLe
  · intro b X Y h; exact orC_JLe h _ _
  · apply foldl_JLe _ _ _ _ _ h
    intro b X Y h; exact setC_JLe h _ _

/-- **The transfer is monotone** (B3.6.5): with fewer possibilities before an operation, there are
fewer after it. -/
theorem jstep_JLe (n : Nat) (F : FS) {X Y : JS} (h : JLe X Y) :
    JLe (J.jstep n F X) (J.jstep n F Y) := by
  unfold jstep
  split
  · exact h
  · exact h
  · exact h
  · apply foldl_JLe _ _ _ _ _ (J.setPs_JLe h _ _)
    intro e X Y h; cases e.root <;> first | exact h | exact setC_JLe h _ _
  · apply foldl_JLe _ _ _ _ _ (J.setPs_JLe h _ _)
    intro e X Y h; cases e.root <;> first | exact h | exact setC_JLe h _ _
  · exact setC_JLe h _ _
  · exact J.setPs_JLe h _ _
  · exact setC_JLe h _ _
  · exact setC_JLe h _ _
  · exact J.setPs_JLe (J.setPs_JLe h _ _) _ _
  · exact J.setPs_JLe h _ _
  · exact J.setPs_JLe (endAs_JLe (J.setPs_JLe h _ _) _ _) _ _
  · exact J.setPs_JLe (endAs_JLe (J.setPs_JLe h _ _) _ _) _ _
  · exact J.setPs_JLe (endAs_JLe h _ _) _ _
  · exact J.setPs_JLe (endAs_JLe h _ _) _ _

theorem outJ_OLe (n : Nat) {x y : Option JS} (h : OLe x y) : OLe (J.outJ n x) (J.outJ n y) := by
  unfold outJ
  cases x with
  | none => exact trivial
  | some X =>
    cases y with
    | none => exact absurd h id
    | some Y =>
      cases J.fin n with
      | none => exact trivial
      | some F => exact J.jstep_JLe n F h

theorem foldl_OLe {β : Type} (f g : Option JS → β → Option JS)
    (hf : ∀ b x y, OLe x y → OLe (f x b) (g y b)) :
    ∀ (l : List β) (x y : Option JS), OLe x y → OLe (l.foldl f x) (l.foldl g y)
  | [], _, _, h => h
  | b :: l, x, y, h => foldl_OLe f g hf l _ _ (hf b x y h)

/-- **The forward equations are monotone** (B3.6.5) in the information order. -/
theorem roundJ_mono {A B : List (Option JS)} (h : ALe A B) : ALe (J.roundJ A) (J.roundJ B) := by
  intro n
  simp only [roundJ, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hn : n < J.G.length
  · simp only [List.getElem?_range hn, Option.map_some, Option.getD_some]
    refine foldl_OLe _ _ (fun m x y hxy => ?_) _ _ _ (OLe.refl _)
    split
    · exact jjoin_OLe hxy (J.outJ_OLe m (h m))
    · exact hxy
  · rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_range]; omega)]
    exact trivial

theorem bot_ALe (k : Nat) (B : List (Option JS)) : ALe (List.replicate k none) B := by
  intro n
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> exact trivial

/-- **The computed annotation is least** (B3.6.5): it lies below every annotation closed under
the forward equations. -/
theorem solveJ_least (B : List (Option JS)) (hB : ALe (J.roundJ B) B) : ALe J.solveJ B :=
  iterFix_le ALe J.roundJ (fun _ _ _ => ALe.trans) (fun _ _ => J.roundJ_mono) B hB _ _
    (bot_ALe _ B)

/-- **A proved request stays proved with fewer possibilities** (B3.6.2): the proof queries are
antitone in the information order. -/
theorem okAt_anti (n : Nat) {X Y : JS} (h : JLe X Y) (hY : J.okAt n Y = true) :
    J.okAt n X = true := by
  unfold okAt at hY ⊢
  cases hF : J.fin n with
  | none => simp [hF] at hY
  | some F =>
    simp only [hF] at hY ⊢
    cases hN : J.needOp F n with
    | none => simp [hN] at hY
    | some ns =>
      simp only [hN, List.all_eq_true] at hY ⊢
      intro nd hnd
      have := hY nd hnd
      simp only [sat, List.all_eq_true] at this ⊢
      intro v hv
      rw [BS.mem_elems] at hv
      exact this v ((BS.mem_elems _ v).mpr (h nd.1 v (by
        have := mem_getD_none X nd.1 0 v
        simpa [List.getD_eq_getElem?_getD] using hv)))

/-- **The judgment relation** (B3.6.5, B3.6.6): an annotation closed under the forward equations,
the entry seed included, in which every reachable request is proved. -/
def Judged : Prop :=
  ∃ A : List (Option JS), ALe (J.roundJ A) A ∧ ∀ n X, A.getD n none = some X → J.okAt n X = true

/-- **The decision accepts every judged plan** (B3.6.6): if some closed annotation proves every
reachable request, the least one does. -/
theorem failing_of_judged (h : J.Judged) : J.failing = [] := by
  obtain ⟨A, hA, hok⟩ := h
  have hle := J.solveJ_least A hA
  unfold failing
  rw [List.filter_eq_nil_iff]
  intro n _
  have hn := hle n
  cases hs : J.solveJ.getD n none with
  | none => simp
  | some X =>
    rw [hs] at hn
    cases ha : A.getD n none with
    | none => rw [ha] at hn; exact absurd hn id
    | some Y =>
      rw [ha] at hn
      simp [J.okAt_anti n hn (hok n Y ha)]

/-- **The decision accepts only judged plans** (B3.6.6), when the computed annotation is a
solution of the forward equations. -/
theorem judged_of_failing (hfix : J.roundJ J.solveJ = J.solveJ) (h : J.failing = []) :
    J.Judged := by
  refine ⟨J.solveJ, by rw [hfix]; exact ALe.refl _, fun n X hX => ?_⟩
  unfold failing at h
  rw [List.filter_eq_nil_iff] at h
  by_cases hn : n < J.G.length
  · have := h n (List.mem_range.mpr hn)
    rw [hX] at this
    simpa using this
  · exfalso
    have : J.solveJ.getD n none = none := by
      rw [← hfix]
      simp only [roundJ, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_range]; omega)]
      rfl
    rw [this] at hX; cases hX

end JCtx

/-- The computed annotation of the designated plan is a solution of its forward equations. -/
def fixOK (G : Graph) (Γ : Contract) : Bool :=
  match designate G Γ with
  | .ok H => H.canon.jctx.roundJ H.canon.jctx.solveJ == H.canon.jctx.solveJ
  | .error _ => false

/-- **The static judgment accepts every judged plan** (B3.6.6): designation succeeds and an
annotation of the canonical designated plan closed under the forward equations proves every
reachable request. -/
theorem judge_of_judged (G : Graph) (Γ : Contract)
    (h : ∃ H, designate G Γ = .ok H ∧ H.canon.jctx.Judged) : judge G Γ = true := by
  obtain ⟨H, hd, hj⟩ := h
  simp only [judge, hd, judgeC, H.canon.jctx.failing_of_judged hj]
  rfl

/-- **The static judgment accepts only judged plans** (B3.6.6), when the computed annotation of
the designated plan is a solution of its forward equations. -/
theorem judged_of_judge (G : Graph) (Γ : Contract) (h : judge G Γ = true)
    (hfix : fixOK G Γ = true) : ∃ H, designate G Γ = .ok H ∧ H.canon.jctx.Judged := by
  unfold judge at h
  unfold fixOK at hfix
  cases hd : designate G Γ with
  | error e => rw [hd] at h; cases h
  | ok H =>
    rw [hd] at h hfix
    refine ⟨H, rfl, H.canon.jctx.judged_of_failing (by simpa using hfix) ?_⟩
    simpa [judgeC] using h

end Ern.ControlFlow.B3
