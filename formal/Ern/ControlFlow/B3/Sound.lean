import Ern.ControlFlow.B3.JudgeProps
import Ern.MemoryModel.Access.Ops
import Ern.ControlFlow.B3.Render

/-!
# B3 — concretization of the judgment on kernel states, first soundness lemmas

Exploratory statements of sections B3.6.1 (concretization), B3.6.2 (soundness of the proof
queries) and B3.6.3 (soundness of the transfer) of the B3 design text, against the S3 kernel
state of S1. The design text is not normative; the frozen specifications prevail.

* `RoleMap`, `GammaA`, `GammaP`, `Gamma`: a kernel state and a binding of the roles to its
  identities are in the concretization of an abstract state when the actual status of every role
  is among its possibilities.
* `act_of_sat`, `inact_of_sat`, `init_of_sat`, `usable_of_sat`, `notInit_of_sat`: the direction of
  soundness of the atomic proof queries.
* `AgreeA`, `exer_frame_sound`, `read_sound`: the static facts of an authority role agree with its
  binding; then a proved request yields the S1 clauses it represents.
* `gamma_release`, `gamma_write`: the transfer of `release` and `write` preserves the
  concretization under the kernel effect.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

open Ern.MemoryModel.Access JCtx

/-- A binding of the roles of a plan to identities of a kernel state (B3.6.1, B3.2.1): authority
roles to authority indices, place roles to place indices. -/
structure RoleMap where
  a : Nat → Nat
  p : Nat → Nat

/-- The possibility of an initialization state (S1 §40). -/
def codeI : InitSt → Nat
  | .uninit => pUninit
  | .init => pInit
  | .moved => pMoved

/-- The actual status of the authority bound to role `r` is among its possibilities in `X`
(B3.6.1): active, inactive, or not yet created. -/
def GammaA (X : JS) (s : S3) (ρ : RoleMap) (r : Nat) : Prop :=
  match s.A[ρ.a r]? with
  | some y => (X.getD (cA r) []).mem (if y.active then aActive else aInactive) = true
  | none => (X.getD (cA r) []).mem aAbsent = true

instance (X : JS) (s : S3) (ρ : RoleMap) (r : Nat) : Decidable (GammaA X s ρ r) := by
  unfold GammaA; split <;> infer_instance

/-- The actual state of the place bound to role `q` is among its possibilities in `X` (B3.6.1):
usable with its initialization state, existing and not usable (dead), or not yet created. -/
def GammaP (nA : Nat) (X : JS) (s : S3) (ρ : RoleMap) (q : Nat) : Prop :=
  (s.Usable (ρ.p q) ∧ (X.getD (cP nA q) []).mem (codeI (s.I (ρ.p q))) = true) ∨
  (¬ s.Usable (ρ.p q) ∧ ρ.p q < s.P.length ∧ (X.getD (cP nA q) []).mem pDead = true) ∨
  (s.P.length ≤ ρ.p q ∧ (X.getD (cP nA q) []).mem pAbsent = true)

/-- **Concretization** (B3.6.1): every authority role and every place role of the plan is bound
to an identity whose actual status is among the possibilities of `X`. -/
def Gamma (nA nP : Nat) (X : JS) (s : S3) (ρ : RoleMap) : Prop :=
  (∀ r < nA, GammaA X s ρ r) ∧ ∀ q < nP, GammaP nA X s ρ q

instance (nA nP : Nat) (X : JS) (s : S3) (ρ : RoleMap) : Decidable (Gamma nA nP X s ρ) := by
  unfold Gamma GammaP; infer_instance

/-! ## Soundness of the atomic proof queries (B3.6.2) -/

theorem sat_mem {X : JS} {nd : Need} (h : sat X nd = true) {v : Nat}
    (hv : (X.getD nd.1 []).mem v = true) : nd.2.mem v = true := by
  simp only [sat, List.all_eq_true] at h
  exact h v ((BS.mem_elems _ v).mpr hv)

/-- **`Active` from the query** (B3.6.2; S1 §42): a role active in every possibility is bound to
an active authority. -/
theorem act_of_sat {X : JS} {s : S3} {ρ : RoleMap} {r : Nat} (hg : GammaA X s ρ r)
    (h : sat X (nAct r) = true) : s.Active (ρ.a r) := by
  unfold GammaA at hg
  cases hy : s.A[ρ.a r]? with
  | none => rw [hy] at hg; exact absurd (sat_mem h hg) Bool.false_ne_true
  | some y =>
    rw [hy] at hg
    cases ha : y.active with
    | true => exact ⟨y, hy, ha⟩
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hg
      exact absurd (sat_mem h hg) Bool.false_ne_true

/-- **Not `Active` from the query** (B3.6.2; S1 §42). -/
theorem inact_of_sat {X : JS} {s : S3} {ρ : RoleMap} {r : Nat} (hg : GammaA X s ρ r)
    (h : sat X (nInact r) = true) : ¬ s.Active (ρ.a r) := by
  rintro ⟨y, hy, ha⟩
  unfold GammaA at hg
  rw [hy] at hg
  simp only [ha, ↓reduceIte] at hg
  exact absurd (sat_mem h hg) Bool.false_ne_true

/-- **`Usable` from the query** (B3.6.2; S1 §40). -/
theorem usable_of_sat {nA : Nat} {X : JS} {s : S3} {ρ : RoleMap} {q : Nat}
    (hg : GammaP nA X s ρ q) (h : sat X (nUsable nA q) = true) : s.Usable (ρ.p q) := by
  rcases hg with ⟨hu, _⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩
  · exact hu
  · exact absurd (sat_mem h hm) Bool.false_ne_true
  · exact absurd (sat_mem h hm) Bool.false_ne_true

/-- **`Init` from the query** (B3.6.2; S1 §66.1): the place is usable and `Init`. -/
theorem init_of_sat {nA : Nat} {X : JS} {s : S3} {ρ : RoleMap} {q : Nat}
    (hg : GammaP nA X s ρ q) (h : sat X (nInit nA q) = true) :
    s.Usable (ρ.p q) ∧ s.I (ρ.p q) = .init := by
  rcases hg with ⟨hu, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩
  · refine ⟨hu, ?_⟩
    have := sat_mem h hm
    revert this
    cases s.I (ρ.p q) <;> first | exact fun _ => rfl | exact fun _ e => InitSt.noConfusion e | exact fun h => absurd h Bool.false_ne_true
  · exact absurd (sat_mem h hm) Bool.false_ne_true
  · exact absurd (sat_mem h hm) Bool.false_ne_true

/-- **Not `Init` from the query** (B3.6.2; S1 §63.3): the place is usable and not `Init`. -/
theorem notInit_of_sat {nA : Nat} {X : JS} {s : S3} {ρ : RoleMap} {q : Nat}
    (hg : GammaP nA X s ρ q) (h : sat X (nNotInit nA q) = true) :
    s.Usable (ρ.p q) ∧ s.I (ρ.p q) ≠ .init := by
  rcases hg with ⟨hu, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩
  · refine ⟨hu, ?_⟩
    have := sat_mem h hm
    revert this
    cases s.I (ρ.p q) <;> first | exact fun _ => rfl | exact fun _ e => InitSt.noConfusion e | exact fun h => absurd h Bool.false_ne_true
  · exact absurd (sat_mem h hm) Bool.false_ne_true
  · exact absurd (sat_mem h hm) Bool.false_ne_true

/-! ## Static agreement and soundness of the exercise query (B3.6.2; S1 §43) -/

/-- The static facts of authority role `r` agree with the authority bound to it (B3.6.1): its mode
is the mode of the role, and a role whose `Flow0` holder entry is the frame is held by the current
frame. -/
def AgreeA (J : JCtx) (F : FS) (s : S3) (ρ : RoleMap) (r : Nat) : Prop :=
  match s.A[ρ.a r]? with
  | some y => y.mode = (J.G.modeOf r).toMode ∧
      match F.a.getD r .absent with
      | .frame => y.holder = .frame s.top
      | _ => True
  | none => True

instance (J : JCtx) (F : FS) (s : S3) (ρ : RoleMap) (r : Nat) : Decidable (AgreeA J F s ρ r) := by
  unfold AgreeA; split
  · split <;> infer_instance
  · infer_instance

theorem allN_cons {x : Option (List Need)} {xs : List (Option (List Need))} {ns : List Need}
    (h : allN (x :: xs) = some ns) : ∃ a b, x = some a ∧ allN xs = some b ∧ ns = a ++ b := by
  unfold allN at h
  cases x with
  | none => cases h
  | some a =>
    cases hb : allN xs with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; cases h; exact ⟨a, b, rfl, rfl, rfl⟩

theorem allN_mem : ∀ {xs : List (Option (List Need))} {ns : List Need} {x : Option (List Need)},
    allN xs = some ns → x ∈ xs → ∃ c, x = some c ∧ ∀ nd ∈ c, nd ∈ ns
  | [], _, _, _, hx => nomatch hx
  | y :: ys, ns, x, h, hx => by
    obtain ⟨a, b, hy, hb, hns⟩ := allN_cons h
    rcases List.mem_cons.mp hx with e | hx
    · subst e; exact ⟨a, hy, fun nd hnd => hns ▸ List.mem_append_left b hnd⟩
    · obtain ⟨c, hc, hcb⟩ := allN_mem hb hx
      exact ⟨c, hc, fun nd hnd => hns ▸ List.mem_append_right a (hcb nd hnd)⟩

theorem mode_le_of_check (m a : AMode) (h : (m == .modify && a == .observe) = false) :
    m.toMode.le a.toMode := by
  cases m <;> cases a
  · exact Or.inl rfl
  · exact Or.inl rfl
  · cases h
  · exact Or.inr rfl

/-- **`ExercisableAt` from the exercise query, frame-held case** (B3.6.2; S1 §43, first case):
when the holder entry of `r` is the frame and the requirements of `exerN` are satisfied in a
concretized state whose static facts agree, the bound authority is exercisable at `m`. -/
theorem exer_frame_sound (J : JCtx) (F : FS) {X : JS} {s : S3} {ρ : RoleMap} {k r : Nat}
    {m : AMode} {ns : List Need} (h : J.exerN F (k + 1) r m = some ns)
    (hF : F.a.getD r .absent = .frame) (hs : ns.all (sat X) = true) (hg : GammaA X s ρ r)
    (ha : AgreeA J F s ρ r) : s.ExercisableAt (ρ.a r) m.toMode := by
  unfold exerN at h
  cases hc : (m == .modify && J.G.modeOf r == .observe) with
  | true => rw [hc] at h; cases h
  | false =>
    rw [hc, hF] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
    have hsat : sat X (nAct r) = true := by
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hs; exact hs
    obtain ⟨y, hy, hact⟩ := act_of_sat hg hsat
    unfold AgreeA at ha
    rw [hy, hF] at ha
    exact .base hy hact (ha.1 ▸ mode_le_of_check m _ hc) ha.2

/-- **A proved `read` yields the clauses of §66 it represents** (B3.6.3; S1 §66.1, §66.2): every
place role read is bound to a usable `Init` place, and, when the reading role is held by the
frame, its authority is exercisable in `Observe`. -/
theorem read_sound (J : JCtx) {n a : Nat} {ls : List Nat} {F : FS} {X : JS} {s : S3}
    {ρ : RoleMap} (hop : J.op n = .read a ls) (hfin : J.fin n = some F) (hok : J.okAt n X = true)
    (hg : Gamma J.S.nA J.S.nP X s ρ) (hl : ∀ l ∈ ls, l < J.S.nP) :
    (∀ l ∈ ls, s.Usable (ρ.p l) ∧ s.I (ρ.p l) = .init) ∧
    (a < J.S.nA → F.a.getD a .absent = .frame → AgreeA J F s ρ a →
      s.ExercisableAt (ρ.a a) .observe) := by
  unfold okAt at hok
  rw [hfin] at hok
  unfold needOp at hok
  simp only [hop] at hok
  cases hN : allN (J.exer F a .observe ::
      ls.map fun l => allN [some [nUsable J.S.nA l, nInit J.S.nA l], J.effNeed a l .observe]) with
  | none => rw [hN] at hok; cases hok
  | some ns =>
    rw [hN] at hok
    obtain ⟨e, b, he, hb, hns⟩ := allN_cons hN
    subst hns
    simp only [List.all_append, Bool.and_eq_true] at hok
    refine ⟨fun l hlm => ?_, fun ha hF hag => ?_⟩
    · have hall := allN_mem hb (List.mem_map_of_mem hlm)
      obtain ⟨c, hc, hcb⟩ := hall
      obtain ⟨c1, c2, hc1, _, hc12⟩ := allN_cons hc
      cases hc1
      have hsat : ∀ nd ∈ c, sat X nd = true := fun nd hnd =>
        List.all_eq_true.mp hok.2 nd (hcb nd hnd)
      have h1 := hsat (nInit J.S.nA l) (by rw [hc12]; simp)
      exact init_of_sat (hg.2 l (hl l hlm)) h1
    · exact exer_frame_sound J F he hF hok.1 (hg.1 a ha) hag

/-! ## Soundness of the transfer (B3.6.3) -/

/-- The binding is injective on the authority roles. -/
def RoleMap.InjA (ρ : RoleMap) (nA : Nat) : Prop := ∀ r < nA, ∀ r' < nA, ρ.a r = ρ.a r' → r = r'

/-- The binding is injective on the place roles. -/
def RoleMap.InjP (ρ : RoleMap) (nP : Nat) : Prop := ∀ q < nP, ∀ q' < nP, ρ.p q = ρ.p q' → q = q'

theorem cA_ne_cP (nA r q : Nat) (hr : r < nA) : cA r ≠ cP nA q := by
  simp only [cA, cP]; omega

/-- The kernel effect of `release` keeps places and initialization (S1 §62). -/
theorem releaseEff_P (s : S3) (x : Nat) :
    (releaseEff s x).P = s.P ∧ (releaseEff s x).I = s.I ∧ (releaseEff s x).F = s.F ∧
    (releaseEff s x).dead = s.dead := by
  unfold releaseEff; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem usable_congr {s t : S3} (hP : t.P = s.P) (hF : t.F = s.F) (hd : t.dead = s.dead) (q : Nat) :
    t.Usable q ↔ s.Usable q := by
  constructor
  · intro h
    induction h with
    | frame h1 h2 h3 h4 => exact .frame (hP ▸ h1) (hd ▸ h2) h3 (hF ▸ h4)
    | place h1 h2 h3 _ ih => exact .place (hP ▸ h1) (hd ▸ h2) h3 ih
  · intro h
    induction h with
    | frame h1 h2 h3 h4 => exact .frame (hP ▸ h1) (hd ▸ h2) h3 (hF ▸ h4)
    | place h1 h2 h3 _ ih => exact .place (hP ▸ h1) (hd ▸ h2) h3 ih

/-- **The transfer of `release` is sound** (B3.6.3; S1 §62): from a concretized state, the kernel
effect of releasing the authority bound to role `a` is in the concretization of the transferred
state. -/
theorem gamma_release {nA nP : Nat} {X : JS} {s : S3} {ρ : RoleMap} (hρ : ρ.InjA nA)
    (hg : Gamma nA nP X s ρ) {a : Nat} (ha : a < nA) (hact : s.Active (ρ.a a)) :
    Gamma nA nP (setC X (cA a) (ps 3 [aInactive])) (releaseEff s (ρ.a a)) ρ := by
  obtain ⟨y, hy, _⟩ := hact
  obtain ⟨hP, hI, hF, hd⟩ := releaseEff_P s (ρ.a a)
  have hA : (releaseEff s (ρ.a a)).A = s.A.set (ρ.a a) { y with active := false } := by
    unfold releaseEff; rw [hy]
  refine ⟨fun r hr => ?_, fun q hq => ?_⟩
  · by_cases hra : r = a
    · subst hra
      unfold GammaA
      rw [hA, List.getElem?_set_self (lt_of_getElem? hy), getD_setC]
      simp only [↓reduceIte]
      rfl
    · have hne : ρ.a a ≠ ρ.a r := fun e => hra (hρ a ha r hr e).symm
      have hget : (releaseEff s (ρ.a a)).A[ρ.a r]? = s.A[ρ.a r]? := by
        rw [hA, List.getElem?_set_ne hne]
      have hX : (setC X (cA a) (ps 3 [aInactive])).getD (cA r) [] = X.getD (cA r) [] := by
        rw [getD_setC]; simp only [cA, hra, ↓reduceIte]
      unfold GammaA
      rw [hget, hX]
      exact hg.1 r hr
  · have hX : (setC X (cA a) (ps 3 [aInactive])).getD (cP nA q) [] = X.getD (cP nA q) [] := by
      have hne : cP nA q ≠ cA a := fun e => cA_ne_cP nA a q ha e.symm
      rw [getD_setC]; simp only [hne, ↓reduceIte]
    have hu := usable_congr hP hF hd (ρ.p q)
    simp only [GammaP, hX, hu, hI, hP]
    exact hg.2 q hq

theorem getD_setPs (J : JCtx) (v m : Nat) : ∀ (qs : List Nat) (X : JS),
    (J.setPs X qs v).getD m [] =
      if qs.any (fun q => m == cP J.S.nA q) then ps 5 [v] else X.getD m []
  | [], X => rfl
  | q :: qs, X => by
    have ih := getD_setPs J v m qs (setC X (cP J.S.nA q) (ps 5 [v]))
    simp only [JCtx.setPs, List.foldl_cons] at ih ⊢
    rw [ih, getD_setC]
    by_cases h1 : qs.any (fun q => m == cP J.S.nA q) = true
    · simp only [h1, List.any_cons, Bool.or_true, ↓reduceIte]
    · by_cases h2 : m = cP J.S.nA q
      · subst h2
        have hb : ((q :: qs).any fun q' => cP J.S.nA q == cP J.S.nA q') = true := by
          rw [List.any_cons, show (cP J.S.nA q == cP J.S.nA q) = true from Nat.beq_refl _, Bool.true_or]
        rw [hb]
        simp only [↓reduceIte]
        split <;> rfl
      · have h3 : (m == cP J.S.nA q) = false := beq_false_of_ne h2
        simp only [h1, h2, h3, List.any_cons, Bool.false_or, ↓reduceIte]

/-- **The transfer of `write` is sound** (B3.6.3; S1 §67): from a concretized state, the kernel
effect of writing the places bound to the place roles `ls`, usable as §67 requires, is in the
concretization of the transferred state. -/
theorem gamma_write (J : JCtx) {nP : Nat} {X : JS} {s : S3} {ρ : RoleMap} (hρ : ρ.InjP nP)
    (hg : Gamma J.S.nA nP X s ρ) {ls : List Nat} (hl : ∀ q ∈ ls, q < nP)
    (hu : ∀ q ∈ ls, s.Usable (ρ.p q)) :
    Gamma J.S.nA nP (J.setPs X ls pInit) (write3Eff s (ls.map ρ.p)) ρ := by
  have hU : ∀ p, (write3Eff s (ls.map ρ.p)).Usable p ↔ s.Usable p := usable_congr rfl rfl rfl
  refine ⟨fun r hr => ?_, fun q hq => ?_⟩
  · have hne : ls.any (fun q => cA r == cP J.S.nA q) = false := by
      rw [List.any_eq_false]; intro q _ e
      exact cA_ne_cP J.S.nA r q hr (beq_iff_eq.mp e)
    have := hg.1 r hr
    unfold GammaA at this ⊢
    rw [getD_setPs]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact this
  · have hg2 := hg.2 q hq
    simp only [GammaP, getD_setPs, hU] at hg2 ⊢
    by_cases hm : q ∈ ls
    · have hany : ls.any (fun q' => cP J.S.nA q == cP J.S.nA q') = true :=
        List.any_eq_true.mpr ⟨q, hm, Nat.beq_refl _⟩
      have hI : (write3Eff s (ls.map ρ.p)).I (ρ.p q) = .init := by
        simp only [write3Eff, List.mem_map_of_mem hm, ↓reduceIte]
      simp only [hany, ↓reduceIte, hI]
      exact Or.inl ⟨hu q hm, rfl⟩
    · have hany : ls.any (fun q' => cP J.S.nA q == cP J.S.nA q') = false := by
        rw [List.any_eq_false]; intro q' hq' e
        have : q = q' := by have := beq_iff_eq.mp e; simp only [cP] at this; omega
        exact hm (this ▸ hq')
      have hnm : ρ.p q ∉ ls.map ρ.p := by
        intro h
        obtain ⟨q', hq', e⟩ := List.mem_map.mp h
        exact hm (hρ q' (hl q' hq') q hq e ▸ hq')
      have hI : (write3Eff s (ls.map ρ.p)).I (ρ.p q) = s.I (ρ.p q) := by
        simp only [write3Eff, hnm, ↓reduceIte]
      simp only [hany, Bool.false_eq_true, ↓reduceIte, hI]
      simpa only [write3Eff] using hg2

end Ern.ControlFlow.B3
