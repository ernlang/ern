import Ern.ControlFlow.Assign

/-!
# The transfers that leave an evaluation (B1.2, B2.4.1, B4.4.3, B5.5.3)

* `Plan.ways`: the resolved ways of the transfers that can leave a plan (B2.6): a transfer that an inner block intercepts does not leave it, and neither does one of the body of a
  deferred action (B2.7.3; B5.6.3) nor of a callee (B2.6.1);
* `Ctl.WaysIn`: a control that evaluates something above the continuations `K` can leave it by the ways of `W` only; `ways_step`: every step keeps it, so that a transfer that
  reaches `K` has one of them;
* `Ctl.Holds`: the activation of an evaluation region is on the control, as it was opened: its evaluation introduces and registers nothing in it (B2.2.2); `holds_step`.
-/

namespace Ern.ControlFlow

variable {Θ : Contracts} {X : Type}

/-! ## On a plan -/

/-- The ways of the transfers that can leave the plan (B1.2; B2.4.1; B2.6). The body of a registered action is evaluated later, in its own region, that no transfer leaves (B5.6.3). -/
def Plan.ways : Plan Θ X → List Way
  | .exit w _ => [w]
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => p.ways ++ q.ways
  | .loop p | .scope _ p => p.ways
  | .block ℓ _ p => p.ways.filter fun w => decide (w.target ≠ ℓ)
  | .skip | .trap | .intro _ _ | .register _ _ | .call _ | .launch _ _ => []

/-! ## On a control -/

/-- A transfer by `w` that goes through the continuations `M` reaches their end by a way of `W` (B1.2): it lands on a block of its target, it leaves neither the body of an action nor a callee. -/
def LetsOut (W : Way → Prop) : List (Kont Θ X) → Way → Prop
  | [], w => W w
  | .block ℓ _ :: k, w => w.target = ℓ ∨ LetsOut W k w
  | .seq _ :: k, w | .loop _ :: k, w | .scope _ :: k, w => LetsOut W k w
  | .closing _ _ _ _ _ :: _, _ | .frame _ :: _, _ => True

/-- What the continuation still evaluates has its ways in `A`. -/
def Kont.Ways (A : Way → Prop) : Kont Θ X → Prop
  | .seq p | .loop p => ∀ w ∈ p.ways, A w
  | .closing v _ _ _ _ => ∀ w, v = some w → A w
  | .block _ _ | .scope _ | .frame _ => True

def KontsWays (W : Way → Prop) : List (Kont Θ X) → Prop
  | [] => True
  | κ :: k => κ.Ways (LetsOut W k) ∧ KontsWays W k

def Cur.Ways (A : Way → Prop) : Cur Θ X → Prop
  | .run p | .opening _ p => ∀ w ∈ p.ways, A w
  | .leave w => A w
  | .close v _ _ => ∀ w, v = some w → A w

/-- The control, above the continuations `K`, can reach them by the transfers of `W` only (B1.2). -/
def Ctl.WaysIn (W : Way → Prop) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  ∃ M, q.kont.map Kont.bare = M ++ K.map Kont.bare ∧ q.cur.Ways (LetsOut W M) ∧ KontsWays W M

/-- **A step keeps the ways of a control** (B1.2; B2.4.1), unless the control is at the continuations `K`: there a transfer has a way of `W`. -/
theorem ways_step {W : Way → Prop} {K : List (Kont Θ X)} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (hq : q.WaysIn W K) (h : Move Θ X q e q') :
    q'.WaysIn W K ∨ q.kont.map Kont.bare = K.map Kont.bare ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w ∧ W w) := by
  obtain ⟨M, hM, hc, hk⟩ := hq
  -- a continuation is added
  have push : ∀ κ : Kont Θ X, q'.kont = κ :: q.kont → κ.bare.Ways (LetsOut W M) → q'.cur.Ways (LetsOut W (κ.bare :: M)) →
      q'.WaysIn W K ∨ q.kont.map Kont.bare = K.map Kont.bare ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w ∧ W w) := fun κ h₁ h₂ h₃ =>
    .inl ⟨κ.bare :: M, by rw [h₁, List.map_cons, hM]; rfl, h₃, h₂, hk⟩
  have same : q'.kont.map Kont.bare = q.kont.map Kont.bare → q'.cur.Ways (LetsOut W M) →
      q'.WaysIn W K ∨ q.kont.map Kont.bare = K.map Kont.bare ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w ∧ W w) := fun h₁ h₂ => .inl ⟨M, h₁.trans hM, h₂, hk⟩
  -- a continuation is removed
  have pop : ∀ {κ : Kont Θ X} {k : List (Kont Θ X)}, q.kont = κ :: k → q'.kont = k → (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w) →
      (∀ M', M = κ.bare :: M' → κ.bare.Ways (LetsOut W M') → q'.cur.Ways (LetsOut W M')) →
      q'.WaysIn W K ∨ q.kont.map Kont.bare = K.map Kont.bare ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w ∧ W w) := by
    intro κ k h₁ h₂ h₃ h₄
    cases M with
    | nil =>
      refine .inr ⟨hM, h₃.imp_right fun ⟨w, hw⟩ => ⟨w, hw, ?_⟩⟩
      rw [hw] at hc; exact hc
    | cons κ' M' =>
      rw [h₁, List.map_cons] at hM
      simp only [List.cons_append, List.cons.injEq] at hM
      obtain ⟨rfl, hM⟩ := hM
      exact .inl ⟨M', by rw [h₂]; exact hM, h₄ M' rfl hk.1, hk.2⟩
  cases h with
  | next => exact pop rfl rfl (.inl rfl) fun M' _ h => h
  | again =>
    cases M with
    | nil => exact .inr ⟨hM, .inl rfl⟩
    | cons κ' M' =>
      have h₁ := hM
      rw [List.map_cons] at h₁
      simp only [List.cons_append, List.cons.injEq] at h₁
      obtain ⟨h₁, -⟩ := h₁
      subst h₁
      exact same rfl hk.1
  | blockEnd | bodyEnd => exact pop rfl rfl (.inl rfl) fun M' _ _ => nofun
  | back => exact pop rfl rfl (.inl rfl) fun M' _ _ => nofun
  | finish => exact pop rfl rfl (.inl rfl) fun M' _ h => h
  | passSeq => exact pop rfl rfl (.inr ⟨_, rfl⟩) fun M' e _ => by subst e; exact hc
  | passLoop => exact pop rfl rfl (.inr ⟨_, rfl⟩) fun M' e _ => by subst e; exact hc
  | passBlock _ hn => exact pop rfl rfl (.inr ⟨_, rfl⟩) fun M' e _ => by subst e; exact hc.resolve_left hn
  | land => exact pop rfl rfl (.inr ⟨_, rfl⟩) fun M' _ _ => nofun
  | bodyLeft => exact pop rfl rfl (.inr ⟨_, rfl⟩) fun M' e _ => by subst e; exact fun w h => by cases h; exact hc
  | seq =>
    exact push _ rfl (fun w hw => hc w (List.mem_append_right _ hw)) fun w hw => hc w (List.mem_append_left _ hw)
  | cond => exact same rfl fun w hw => hc w (by split at hw <;> simp [Plan.ways, hw])
  | edge => exact same rfl fun w hw => hc w (List.mem_append_right _ hw)
  | loop => exact push _ rfl hc hc
  | @block _ _ _ ℓ =>
    refine push _ rfl trivial fun w hw => ?_
    by_cases ht : w.target = ℓ
    · exact .inl ht
    · exact .inr (hc w (List.mem_filter.2 ⟨hw, decide_eq_true ht⟩))
  | exit => exact same rfl (hc _ (.head _))
  | intro _ _ hl => exact same (onLexical_bare (f := (·.introduce _)) (fun _ => rfl) hl) nofun
  | register _ _ _ hl => exact same (onLexical_bare (f := (·.enroll _)) (fun _ => rfl) hl) nofun
  | enter => exact same rfl hc
  | opened | created => exact push _ rfl trivial hc
  | fin | free => exact same rfl hc
  | start => exact push _ rfl hc fun _ _ => trivial
  | retire =>
    refine same rfl ?_
    rename_i w _ _ _ _ _
    cases w with
    | none => exact nofun
    | some w => exact hc w rfl
  | op _ _ hp =>
    refine same rfl fun w hw => hc w ?_
    rcases hp with rfl | rfl | rfl | ⟨_, _, _, _, -, rfl⟩
    · cases hw
    · exact List.mem_append_left _ hw
    · exact List.mem_append_right _ hw
    · exact hw
  | call => exact push (.frame _) rfl trivial fun _ _ => trivial
  | deliver => exact same rfl nofun
  | epilogue | status | quit | ended | launch | complete => exact same rfl hc

/-- A plan that starts above `K` reaches it by the transfers that leave it only. -/
theorem ways_start {K : List (Kont Θ X)} {q : Ctl Θ X} {p : Plan Θ X} (hc : q.cur = .run p) (hk : q.kont.map Kont.bare = K.map Kont.bare) : q.WaysIn (· ∈ p.ways) K :=
  ⟨[], hk, by rw [hc]; exact fun _ h => h, trivial⟩

/-! ## The activation of an evaluation region -/

/-- The evaluation region `A` is open on the control, above the continuations `K`, exactly as it was opened (B2.2.2): what an evaluation introduces or registers goes to the
nearest lexical activation. -/
def Ctl.Holds (A : Activation Θ X) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop := ∃ N k, q.kont = N ++ .scope A :: k ∧ k.map Kont.bare = K.map Kont.bare

private theorem onLexical_past {f : Activation Θ X → Activation Θ X} (hf : ∀ A, ({ f A with binds := [], acts := [] } : Activation Θ X) = { A with binds := [], acts := [] })
    {A : Activation Θ X} (hA : A.decl.region = true) : ∀ {N k k' : List (Kont Θ X)}, onLexical f (N ++ .scope A :: k) = some k' →
      ∃ N' k₁, k' = N' ++ .scope A :: k₁ ∧ k₁.map Kont.bare = k.map Kont.bare
  | [], k, k', h => by
    simp only [List.nil_append, onLexical, hA, ite_true] at h
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨[], k₁, rfl, onLexical_bare hf h'⟩
  | κ :: N, k, k', h => by
    have rest : ∀ {κ' : Kont Θ X}, (onLexical f (N ++ .scope A :: k)).map (κ' :: ·) = some k' → ∃ N' k₁, k' = N' ++ .scope A :: k₁ ∧ k₁.map Kont.bare = k.map Kont.bare := fun {κ'} h => by
      obtain ⟨k₂, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨N', k₁, rfl, h₁⟩ := onLexical_past hf hA h'
      exact ⟨κ' :: N', k₁, rfl, h₁⟩
    cases κ with
    | seq | loop | block => exact rest h
    | closing | frame => cases h
    | scope A' =>
      simp only [List.cons_append, onLexical] at h
      split at h
      · exact rest h
      · cases h; exact ⟨_ :: N, k, rfl, rfl⟩

/-- **A step keeps an open evaluation region as it is** (B2.2.2), or is the start of its closing: at its normal end, or by the transfer that leaves it (B2.8.1). -/
theorem holds_step {A : Activation Θ X} (hA : A.decl.region = true) {K : List (Kont Θ X)} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (hq : q.Holds A K) (h : Move Θ X q e q') :
    q'.Holds A K ∨ (∃ k, q.kont = .scope A :: k ∧ k.map Kont.bare = K.map Kont.bare) ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w) := by
  obtain ⟨N, k, hN, hk⟩ := hq
  have push : ∀ κ : Kont Θ X, q'.kont = κ :: q.kont → q'.Holds A K := fun κ h => ⟨κ :: N, k, by rw [h, hN]; rfl, hk⟩
  have same : q'.kont = q.kont → q'.Holds A K := fun h => ⟨N, k, h.trans hN, hk⟩
  have pop : ∀ {κ : Kont Θ X} {k₁ : List (Kont Θ X)}, q.kont = κ :: k₁ → q'.kont = k₁ → (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w) →
      q'.Holds A K ∨ (∃ k, q.kont = .scope A :: k ∧ k.map Kont.bare = K.map Kont.bare) ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w) := by
    intro κ k₁ h₁ h₂ h₃
    cases N with
    | nil => exact .inr ⟨⟨k, hN, hk⟩, h₃⟩
    | cons κ' N =>
      rw [h₁] at hN; simp only [List.cons_append, List.cons.injEq] at hN
      exact .inl ⟨N, k, h₂.trans hN.2, hk⟩
  cases h with
  | next | blockEnd | bodyEnd | finish | back => exact pop rfl rfl (.inl rfl)
  | passSeq | passLoop | passBlock | land | bodyLeft => exact pop rfl rfl (.inr ⟨_, rfl⟩)
  | seq | loop | block | opened | created | start | call => exact .inl (push _ rfl)
  | again | cond | edge | exit | enter | fin | free | retire | op | launch | ended | epilogue | status | quit | complete => exact .inl (same rfl)
  | deliver =>
    left
    cases N with
    | nil => cases hN
    | cons κ N =>
      simp only [List.cons_append, List.cons.injEq] at hN
      exact ⟨_ :: N, k, by rw [hN.2]; rfl, hk⟩
  | intro _ _ hl =>
    simp only at hN; rw [hN] at hl
    obtain ⟨N', k₁, h₁, h₂⟩ := onLexical_past (f := (·.introduce _)) (fun _ => rfl) hA hl
    exact .inl ⟨N', k₁, h₁, h₂.trans hk⟩
  | register _ _ _ hl =>
    simp only at hN; rw [hN] at hl
    obtain ⟨N', k₁, h₁, h₂⟩ := onLexical_past (f := (·.enroll _)) (fun _ => rfl) hA hl
    exact .inl ⟨N', k₁, h₁, h₂.trans hk⟩

end Ern.ControlFlow
