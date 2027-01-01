import Ern.ControlFlow.Structured

/-!
# Designation, control values and assignment (B1.4.2–8, B1.5, B2.4.2, B3.3.2)

* the link between an evaluated control value and the branch that follows it (`operand_first`, `cond_follows`,
  `cas_follows`): the allowed sequences of `Order` read no value, so this is stated on the steps;
* the names that a part of a plan does not touch keep their values while it runs (`kept`), so a destination
  designated before an evaluation is the one of the requests that come after it (B1.4.2–5);
* a designation with its base, its indices, its projections and the controls that its contract places among
  them (`Desig`), an assignment and its protocol (`Assign`), as constructions of `Structured`. Their order is
  stated by `Walk` and `Replaces`, which follow from the independent order `Does` and `Tests`;
* the end of an old content under one protocol for every initialization state (`endUsePre_uniform`, `endV_empties`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The first exit of a segment of an execution -/

/-- A context without control stays without control (B1.1.3). -/
theorem gone_stays {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {s₀ s : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) s₀ h s) :
    ∀ σ, s₀ = .running σ → ControlLive σ → lifeOf σ.st.S c ≠ none → σ.Q c = none →
      (∀ p ∈ h, p.1.Q c = none) ∧ ctlAt c s = none := by
  induction hr with
  | nil => intro σ hs _ _ hq; subst hs; exact ⟨by simp, hq⟩
  | @cons σ a s₁ s₂ h hs hr' ih =>
    intro σ₀ h₀ hσ hl hq
    cases h₀
    cases s₁ with
    | stopped σ₂ =>
      have hsame : σ₂ = σ := by cases hs <;> rfl
      subst hsame; cases hr'
      exact ⟨by simpa using hq, hq⟩
    | running σ₂ =>
      have hσ₂ := controlLive_step hE hσ hs
      have hq₂ : σ₂.Q c = none :=
        (gone_trail hE (.cons hs (.nil _)) σ rfl hσ hl hq).2
      obtain ⟨h₁, h₂⟩ := ih σ₂ rfl hσ₂ (step_registered hE hs hl) hq₂
      exact ⟨List.forall_mem_cons.2 ⟨hq, h₁⟩, h₂⟩

/-- A condition `I` on the control of `c` that each of its steps keeps, or leaves with `O`: on every prefix, either
every control of `c` satisfies `I`, or there is a first one with `O`, and those before it satisfy `I`. -/
theorem run_segment {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {I O : Ctl Θ X → Prop} (hB : ∀ q, I q → q.phase.Begun)
    (hI : ∀ {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X}, ControlLive σ → Step P E m σ a (.running σ') →
      a.ctx = c → σ.Q c = some q → I q → σ'.Q c = some q' → I q' ∨ O q')
    {s₀ s : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) s₀ h s) :
    ∀ σ q, s₀ = .running σ → ControlLive σ → σ.Q c = some q → I q →
      ((∀ p ∈ h, ∀ q', p.1.Q c = some q' → I q') ∧ ∀ q', ctlAt c s = some q' → I q') ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) s₀ h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ O q₁ ∧
        ∀ p ∈ h₁, ∀ q', p.1.Q c = some q' → I q' := by
  induction hr with
  | nil =>
    intro σ q hs _ hq hi; subst hs
    exact .inl ⟨by simp, fun q' h => by rw [show σ.Q c = some q' from h] at hq; cases hq; exact hi⟩
  | @cons σ a s₁ s₂ h hs hr' ih =>
    intro σ₀ q h₀ hσ hq hi
    cases h₀
    have here : ∀ q', σ.Q c = some q' → I q' := fun q' h => by rw [h] at hq; cases hq; exact hi
    cases s₁ with
    | stopped σ₂ =>
      have hsame : σ₂ = σ := by cases hs <;> rfl
      subst hsame; cases hr'
      exact .inl ⟨by simpa using here, here⟩
    | running σ₂ =>
      have hσ₂ := controlLive_step hE hσ hs
      cases hq₂ : σ₂.Q c with
      | none =>
        have hreg : lifeOf σ₂.st.S c ≠ none :=
          step_registered hE hs (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp)
        obtain ⟨h₁, h₂⟩ := gone_stays hE hr' σ₂ rfl hσ₂ hreg hq₂
        refine .inl ⟨List.forall_mem_cons.2 ⟨here, fun p hp q' h => ?_⟩, fun q' h => ?_⟩
        · rw [h₁ p hp] at h; cases h
        · rw [h₂] at h; cases h
      | some q₂ =>
        have next : I q₂ ∨ O q₂ := by
          rcases step_move hE hσ hs hq (hB q hi) with ⟨-, hk⟩ | ⟨hd, -⟩
          · rw [hq₂] at hk; cases hk; exact .inl hi
          · exact hI hσ hs hd hq hi hq₂
        rcases next with hi₂ | ho
        · rcases ih σ₂ q₂ rfl hσ₂ hq₂ hi₂ with ⟨h₁, h₂⟩ | ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, h₃, h₄, h₅⟩
          · exact .inl ⟨List.forall_mem_cons.2 ⟨here, h₁⟩, h₂⟩
          · exact .inr ⟨(σ, a) :: h₁, h₂, σ₁, q₁, rfl, .cons hs hr₁, hr₂, h₃, h₄,
              List.forall_mem_cons.2 ⟨here, h₅⟩⟩
        · exact .inr ⟨[(σ, a)], h, σ₂, q₂, rfl, .cons hs (.nil _), hr', hq₂, ho, by simpa using here⟩

/-! ## The passage from an evaluation to what depends on it (B1.5, B2.4.2) -/

/-- A continuation without what its activations have introduced and registered, which the evaluation inside them
extends (B2.2.1, B2.7.1), and without the progress of the delivery of its invocation (B4.6.1). -/
def Kont.bare : Kont Θ X → Kont Θ X
  | .scope A => .scope { A with binds := [], acts := [] }
  | .frame I => .frame { I with sent := false }
  | κ => κ

theorem onLexical_bare {f : Activation Θ X → Activation Θ X}
    (hf : ∀ A, ({ f A with binds := [], acts := [] } : Activation Θ X) = { A with binds := [], acts := [] }) :
    ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → k'.map Kont.bare = k.map Kont.bare
  | [], _, h => by cases h
  | .scope A :: k, _, h => by
    simp only [onLexical] at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      simp [onLexical_bare hf h']
    · cases h; simp [Kont.bare, hf]
  | .seq q :: k, _, h | .loop q :: k, _, h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    simp [onLexical_bare hf h']
  | .block ℓ x :: k, _, h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    simp [onLexical_bare hf h']
  | .closing _ _ _ _ _ :: _, _, h | .frame _ :: _, _, h => by cases h

/-- The control evaluates something before `r`, which comes next with the continuations `K` (B1.5). -/
def Before (r : Plan Θ X) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  q.phase.User ∧ ∃ N, q.kont.map Kont.bare = N ++ .seq r :: K.map Kont.bare

/-- The control is at the start of `r`, or passes it over by a transfer, which activates nothing of it (B2.4.1). -/
def Reaches (r : Plan Θ X) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  q.kont.map Kont.bare = K.map Kont.bare ∧ (q.cur = .run r ∨ ∃ w, q.cur = .leave w)

/-- One step before `r` stays before it, or reaches it by a normal completion, or passes it over. -/
theorem before_step {r : Plan Θ X} {K : List (Kont Θ X)} {q q' : Ctl Θ X} {e : Option (Ev Θ X)}
    (hq : Before r K q) (h : Move Θ X q e q') : Before r K q' ∨ Reaches r K q' := by
  obtain ⟨hu, N, hN⟩ := hq
  have push : ∀ κ : Kont Θ X, q'.kont = κ :: q.kont → q'.phase = q.phase → Before r K q' := fun κ hk hp =>
    ⟨hp ▸ hu, κ.bare :: N, by rw [hk, List.map_cons, hN]; rfl⟩
  have same : q'.kont.map Kont.bare = q.kont.map Kont.bare → q'.phase = q.phase → Before r K q' :=
    fun hk hp => ⟨hp ▸ hu, N, hk.trans hN⟩
  have pop : ∀ {κ : Kont Θ X} {k : List (Kont Θ X)}, q.kont = κ :: k → q'.kont = k → q'.phase = q.phase →
      (∀ p, κ = .seq p → q'.cur = .run p ∨ ∃ w, q'.cur = .leave w) → Before r K q' ∨ Reaches r K q' := by
    intro κ k hk hk' hp hc
    rw [hk, List.map_cons] at hN
    cases N with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hN
      refine .inr ⟨by rw [hk']; exact hN.2, hc r ?_⟩
      cases κ with
      | seq p => exact hN.1
      | _ => cases hN.1
    | cons κ' N =>
      simp only [List.cons_append, List.cons.injEq] at hN
      exact .inl ⟨hp ▸ hu, N, by rw [hk']; exact hN.2⟩
  cases h with
  | next => exact pop rfl rfl rfl fun p h => by cases h; exact .inl rfl
  | blockEnd | bodyEnd | finish | back => exact pop rfl rfl rfl fun p h => by cases h
  | passSeq => exact pop rfl rfl rfl fun p h => .inr ⟨_, rfl⟩
  | passLoop | passBlock | land | bodyLeft => exact pop rfl rfl rfl fun p h => by cases h
  | seq | loop | block | opened | created | start | call => exact .inl (push _ rfl rfl)
  | again | cond | edge | exit | enter | fin | free | retire | op | launch | deliver => exact .inl (same rfl rfl)
  | intro _ _ hl => exact .inl (same (onLexical_bare (f := (·.introduce _)) (fun _ => rfl) hl) rfl)
  | register _ _ _ hl => exact .inl (same (onLexical_bare (f := (·.enroll _)) (fun _ => rfl) hl) rfl)
  | epilogue | status | quit | ended => cases N <;> cases hN
  | complete => exact hu.elim

/-- B1.5, B2.4.1: along every execution from a control that evaluates something before `r`, on every prefix, the
control of the context is still before `r`, or there is a first configuration where it no longer is: at the
start of `r`, or in a transfer, which passes `r` over. -/
theorem operand_first {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {r : Plan Θ X} {K : List (Kont Θ X)} {σ : Config (Ctl Θ X)} {q : Ctl Θ X} {s : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hk : q.kont = .seq r :: K) :
    ((∀ x ∈ h, ∀ q', x.1.Q c = some q' → Before r K q') ∧ ∀ q', ctlAt c s = some q' → Before r K q') ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ Reaches r K q₁ ∧
        ∀ x ∈ h₁, ∀ q', x.1.Q c = some q' → Before r K q' := by
  refine run_segment hE (I := Before r K) (O := Reaches r K) (fun q h => h.1.begun)
    (fun hσ hs hd hq hi hq' => ?_) hr σ q rfl hσ hq ⟨hu, [], by rw [hk]; rfl⟩
  rcases step_move hE hσ hs hq hi.1.begun with ⟨hn, -⟩ | ⟨-, q₁, hm, h₁⟩
  · exact absurd hd hn
  · rw [h₁ _ hq']; exact before_step hi hm

/-! ## The branch of an evaluated control value (B1.2, B1.4.6–8, B2.4.2) -/

/-- B2.4.2: the step from a condition reads the value that its operand carries then, and its result is the
alternative of this value; the other alternative is not entered. -/
theorem cond_follows {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} {t : Opd} {p r : Plan Θ X}
    (hσ : ControlLive σ) (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hu : q.phase.User)
    (hc : q.cur = .run (.cond t p r)) (hq' : σ'.Q a.ctx = some q') :
    ∃ b, testOf q.env t = some b ∧ q' = { q with cur := .run (if b then p else r) } := by
  rcases step_move hE hσ h hq hu.begun with ⟨hn, -⟩ | ⟨-, q₁, hm, h₁⟩
  · exact absurd rfl hn
  · rw [h₁ _ hq']
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc; subst hc
    generalize eventOf _ _ _ = ev at hm
    cases hm with
    | cond _ ht => exact ⟨_, ht, rfl⟩
    | complete => exact hu.elim

/-- The transitions of an operation in user code (B1.2): a success, a phase of a compound form, or a declared
failure. -/
theorem op_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X}
    {q : Ctl Θ X} {hd : Head Θ X} {d : Demand Θ} {x : Option Nat} {alt fail : Plan Θ X}
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hu : q.phase.User)
    (hc : q.cur = .run (.op hd x alt fail)) (hr : hd.request q.env = some (.core d)) :
    ∃ o w st', a = .op a.ctx (.core d) o (labels σ.st a.ctx d o) none ∧ Adm m d σ.st o ∧
      Succ a.ctx d σ.st o w st' ∧
      σ' = σ.next a.ctx ⟨some (resumeDone P q w.1 w.2), none⟩ st' := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hc hu hr; subst hc
  have ht : tauStep (⟨ph, env, pay, .run (.op hd x alt fail), k, n⟩ : Ctl Θ X) = none := by
    cases ph <;> first | rfl | exact hu.elim
  have hreq : request P (⟨ph, env, pay, .run (.op hd x alt fail), k, n⟩ : Ctl Θ X) = some (.core d) := by
    cases ph <;> first | exact hr | exact hu.elim
  cases h with
  | tau h₁ h₂ => simp only [Act.ctx] at hq; rw [hq] at h₁; cases h₁; rw [ht] at h₂; cases h₂
  | @op c q₁ r o out h₁ h₂ h₃ h₄ =>
    simp only [Act.ctx] at hq; rw [hq] at h₁; cases h₁
    rw [hreq] at h₂; cases h₂
    obtain ⟨res, hs, h₅, h₆, h₇, h₈⟩ := h₄
    obtain ⟨w, ls, fr, rt, st'⟩ := out
    simp only at h₅ h₆ h₇ h₈; subst h₅ h₆ h₇ h₈
    have hst := head_stays hr
    rw [brings_core hreq hst rfl, hst.retires]
    exact ⟨o, res, st', rfl, h₃, hs, rfl⟩
  | failed h₁ h₂ => simp only [Act.ctx] at hq; rw [hq] at h₁; cases h₁; rw [hreq] at h₂; cases h₂
  | complete h₁ h₂ =>
    simp only [Act.ctx] at hq; rw [hq] at h₁; cases h₁; simp only at h₂; subst h₂; exact hu.elim

/-- B1.2, B1.4.6–8: the continuation of a CAS is that of the branch in its own observation, with the observed
value bound: the next step after a success, the declared alternative after a failure. The branch satisfies
`BranchOK`: a success implies a match, and only a strong contract makes a match a success. -/
theorem cas_follows {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X}
    {q q' : Ctl Θ X} {hd : Head Θ X} {au p e n : Nat} {sc fl : MemOrder} {k : Θ.CmpOp} {x : Option Nat}
    {alt fail : Plan Θ X} (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hu : q.phase.User)
    (hc : q.cur = .run (.op hd x alt fail)) (hr : hd.request q.env = some (.core (.cas au p sc fl k e n)))
    (hq' : σ'.Q a.ctx = some q') :
    ∃ v b, (∃ lbls, a = .op a.ctx (.core (.cas au p sc fl k e n)) (.cas v b) lbls none) ∧
      BranchOK Θ m k e v b ∧
      q' = { q with env := bind q.env x (some (.data [v])), cur := .run (if b then .skip else alt) } := by
  obtain ⟨o, w, st', ha, ho, hs, rfl⟩ := op_step h hq hu hc hr
  obtain ⟨hsh, hb⟩ := ho
  cases o with
  | cas v b =>
    refine ⟨v, b, ⟨_, ha⟩, hb.2, ?_⟩
    have hw : w = result σ.st.S (.cas au p sc fl k e n) (.cas v b) := hs.2.2.2.2.2
    have : q' = resumeDone P q w.1 w.2 := by
      simpa [Config.next, CtlChange.apply] using hq'.symm
    rw [this, hw]
    obtain ⟨ph, env, pay, cur, K, i⟩ := q
    simp only at hc; subst hc
    cases ph <;> first | exact hu.elim | (cases b <;> rfl)
  | _ => exact hsh.elim

/-! ## A name that a part of a plan does not touch (B1.4.2–5, B2.2.1) -/

/-- The declaration `d` neither binds nor withdraws the name `y`. -/
def ScopeDecl.Spares (y : Nat) (d : ScopeDecl) : Prop :=
  y ∉ d.names ∧ ∀ u ∈ d.unit, y ∉ u.parts.map (·.1)

instance (y : Nat) (d : ScopeDecl) : Decidable (d.Spares y) := by unfold ScopeDecl.Spares; infer_instance

/-- The registration `a` (B2.7.1) does not capture under the name `y`, and the region of its body spares it. -/
def ActDecl.Spares (y : Nat) (a : ActDecl) : Prop := y ∉ a.prep.map (·.1) ∧ a.region.Spares y

instance (y : Nat) (a : ActDecl) : Decidable (a.Spares y) := by unfold ActDecl.Spares; infer_instance

/-- No step of the plan binds or withdraws the name `y`, its closings and registered actions included. A call neither: the
callee has its own names, and the caller finds its own again (B4.6.1). A launch binds the identity of the new context (B7.3). -/
def Plan.Spares (y : Nat) : Plan Θ X → Prop
  | .skip | .exit _ _ | .trap | .call _ => True
  | .launch _ x => x ≠ some y
  | .op _ x p q => x ≠ some y ∧ p.Spares y ∧ q.Spares y
  | .seq p q | .cond _ p q | .edge _ p q => p.Spares y ∧ q.Spares y
  | .loop p => p.Spares y
  | .block _ x p => x ≠ some y ∧ p.Spares y
  | .scope d p => d.Spares y ∧ p.Spares y
  | .intro x _ => x ≠ y
  | .register a p => a.Spares y ∧ p.Spares y

instance Plan.decSpares (y : Nat) : (p : Plan Θ X) → Decidable (p.Spares y)
  | .skip | .exit _ _ | .trap | .call _ => isTrue trivial
  | .launch _ x => inferInstanceAs (Decidable (x ≠ some y))
  | .op _ _ p q => haveI := Plan.decSpares y p; haveI := Plan.decSpares y q; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .seq p q | .cond _ p q | .edge _ p q =>
    haveI := Plan.decSpares y p; haveI := Plan.decSpares y q; inferInstanceAs (Decidable (_ ∧ _))
  | .loop p => Plan.decSpares y p
  | .block _ _ p | .scope _ p | .register _ p =>
    haveI := Plan.decSpares y p; inferInstanceAs (Decidable (_ ∧ _))
  | .intro x _ => inferInstanceAs (Decidable (x ≠ y))

theorem Plan.Spares.atEdge {y : Nat} (w : Option Way) : ∀ {p : Plan Θ X}, p.Spares y → (p.atEdge w).Spares y
  | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ | .register _ _, _ | .call _, _ | .launch _ _, _ => by assumption
  | .op _ _ p q, h => ⟨h.1, h.2.1.atEdge w, h.2.2.atEdge w⟩
  | .seq p q, h | .cond _ p q, h => ⟨h.1.atEdge w, h.2.atEdge w⟩
  | .loop p, h => Plan.Spares.atEdge w (p := p) h
  | .block _ _ p, h | .scope _ p, h => ⟨h.1, h.2.atEdge w⟩
  | .edge v p q, h => by
    simp only [Plan.atEdge]; split
    · exact h.1.atEdge w
    · exact h.2.atEdge w

def Action.Spares (y : Nat) (a : Action Θ X) : Prop := a.decl.region.Spares y ∧ y ∉ a.vals.map (·.1) ∧ a.body.Spares y

def Activation.Spares (y : Nat) (A : Activation Θ X) : Prop :=
  A.decl.Spares y ∧ y ∉ A.binds ∧ ∀ a ∈ A.acts, a.Spares y

def Todo.Spares (y : Nat) : Todo Θ X → Prop
  | .fin _ => True
  | .act a => a.Spares y

def Kont.Spares (y : Nat) : Kont Θ X → Prop
  | .seq p | .loop p => p.Spares y
  | .block _ x => x ≠ some y
  | .scope A => A.Spares y
  | .closing _ _ A a t => A.Spares y ∧ a.Spares y ∧ ∀ d ∈ t, d.Spares y
  | .frame _ => False

def Cur.Spares (y : Nat) : Cur Θ X → Prop
  | .run p => p.Spares y
  | .leave _ => True
  | .opening A p => A.Spares y ∧ p.Spares y
  | .close _ A t => A.Spares y ∧ ∀ d ∈ t, d.Spares y

/-- The control is inside a part that spares `y`, started above the continuations `K`, and `y` has the value `v`: in the current
bindings, or, while the part has an open call, in those that this call sets aside (B4.6.1). -/
def Within (y : Nat) (v : LVal) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  q.phase.Begun ∧ ((q.env y = some v ∧ q.cur.Spares y ∧
      ∃ N K', q.kont = N ++ K' ∧ (∀ κ ∈ N, κ.Spares y) ∧ K'.map Kont.bare = K.map Kont.bare) ∨
    ∃ M I N K', q.kont = M ++ .frame I :: (N ++ K') ∧ I.env y = some v ∧ (∀ κ ∈ N, κ.Spares y) ∧
      K'.map Kont.bare = K.map Kont.bare)

/-- The control has left this part, whose continuations it no longer has all. -/
def Beyond (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  ∃ κ K', K.map Kont.bare = κ :: K' ∧ (q.kont.map Kont.bare = K' ∨ q.kont.map Kont.bare = κ :: K')

theorem install_other {y : Nat} : ∀ {vs : List (Nat × LVal)} {env : Env}, y ∉ vs.map (·.1) →
    install env vs y = env y
  | [], _, _ => rfl
  | w :: vs, env, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show install (bind env (some w.1) (some w.2)) vs y = _
    rw [install_other h.2]
    simp [bind, h.1]

theorem bind_other {y : Nat} {env : Env} {x : Option Nat} {res : Option LVal} (h : x ≠ some y) :
    bind env x res y = env y := by
  cases x <;> cases res <;> simp_all [bind, eq_comm]

theorem capture_names {env : Env} : ∀ {l : List (Nat × Opd)} {vs : List (Nat × LVal)}, capture env l = some vs →
    vs.map (·.1) = l.map (·.1)
  | [], _, h => by cases h; rfl
  | (x, o) :: l, vs, h => by
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    simp [capture_names h']

/-- An entered activation changes the bindings of the parts of its unit only (B2.2.1). -/
theorem opening_env {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X}
    {q q' : Ctl Θ X} {A : Activation Θ X} {p : Plan Θ X} {y : Nat} (h : Step P E m σ a (.running σ'))
    (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (hc : q.cur = .opening A p) (hy : A.decl.Spares y)
    (hq' : σ'.Q a.ctx = some q') : q'.env y = q.env y := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hc hu; subst hc
  have req : ∀ {r : Req Θ X}, request P (⟨ph, env, pay, .opening A p, k, n⟩ : Ctl Θ X) = some r →
      ∃ d, r = .core d ∧ d.Stays := by
    intro r hr
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, d, -, -, hd, h⟩ |
      ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
    any_goals cases h
    exact ⟨d, rfl, unit_stays hd⟩
  cases h with
  | tau h₁ h₂ =>
    simp only [Act.ctx] at hq hq'; rw [hq] at h₁; cases h₁
    simp only [Config.next, CtlChange.apply, setAt, ite_true, Option.some.injEq] at hq'; subst hq'
    have := tau_move h₂
    generalize tauEvent _ = ev at this
    cases this with
    | opened => rfl
    | created _ hn =>
      exfalso
      cases ph <;> first | exact hu.elim | simp_all [tauStep, tauCur]
    | complete => exact hu.elim
  | @op c q₁ r o out h₁ h₂ h₃ h₄ =>
    simp only [Act.ctx] at hq hq'; rw [hq] at h₁; cases h₁
    obtain ⟨d, rfl, hst⟩ := req h₂
    obtain ⟨res, -, h₅, -, h₆, h₇⟩ := h₄
    simp only [Config.next, CtlChange.apply, brings_core h₂ hst h₆, h₇, hst.retires, setAt, ite_true, Bool.false_eq_true, ite_false,
      Option.some.injEq] at hq'
    subst hq'
    rw [h₅]
    have hr : ∀ e res, resumeDone P (⟨ph, env, pay, .opening A p, k, n⟩ : Ctl Θ X) e res =
        match A.created env res with
        | some (env, u) => ⟨ph, env, pay, .run p, .scope { A with unit := some u } :: k, n⟩
        | none => ⟨ph, env, pay, .opening A p, k, n⟩ := by
      intro e res; cases ph <;> first | rfl | exact hu.elim
    show (resumeDone P _ _ _).env y = _
    rw [hr]
    split
    · rename_i env' u' hcr
      obtain ⟨u, hu', hcr⟩ := Option.bind_eq_some_iff.1 hcr
      obtain ⟨o', -, hcr⟩ := Option.bind_eq_some_iff.1 hcr
      obtain ⟨t, -, hcr⟩ := Option.map_eq_some_iff.1 hcr
      cases hcr
      exact install_other (by simpa using hy.2 u hu')
    · rfl
  | failed h₁ h₂ =>
    simp only [Act.ctx] at hq; rw [hq] at h₁; cases h₁
    obtain ⟨d, h, -⟩ := req h₂; cases h
  | complete h₁ h₂ =>
    simp only [Act.ctx] at hq; rw [hq] at h₁; cases h₁; simp only at h₂; subst h₂; exact hu.elim

theorem onLexical_spares {y : Nat} {f : Activation Θ X → Activation Θ X}
    (hb : ∀ A, ({ f A with binds := [], acts := [] } : Activation Θ X) = { A with binds := [], acts := [] })
    (hf : ∀ A, A.Spares y → (f A).Spares y) :
    ∀ {N K k : List (Kont Θ X)}, onLexical f (N ++ K) = some k → (∀ κ ∈ N, κ.Spares y) →
      ∃ N' K', k = N' ++ K' ∧ (∀ κ ∈ N', κ.Spares y) ∧ K'.map Kont.bare = K.map Kont.bare
  | [], K, k, h, _ => ⟨[], k, rfl, by simp, onLexical_bare hb h⟩
  | .scope A :: N, K, k, h, hN => by
    simp only [List.cons_append, onLexical] at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨N', K', rfl, h₁, h₂⟩ := onLexical_spares hb hf h' (List.forall_mem_cons.1 hN).2
      exact ⟨_ :: N', K', rfl, List.forall_mem_cons.2 ⟨(List.forall_mem_cons.1 hN).1, h₁⟩, h₂⟩
    · cases h
      exact ⟨_ :: N, K, rfl, List.forall_mem_cons.2 ⟨hf _ (List.forall_mem_cons.1 hN).1,
        (List.forall_mem_cons.1 hN).2⟩, rfl⟩
  | .seq q :: N, K, k, h, hN | .loop q :: N, K, k, h, hN | .block ℓ x :: N, K, k, h, hN => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨N', K', rfl, h₁, h₂⟩ := onLexical_spares hb hf h' (List.forall_mem_cons.1 hN).2
    exact ⟨_ :: N', K', rfl, List.forall_mem_cons.2 ⟨(List.forall_mem_cons.1 hN).1, h₁⟩, h₂⟩
  | .closing _ _ _ _ _ :: _, _, _, h, _ | .frame _ :: _, _, _, h, _ => by cases h

/-- The control has left this part. If what follows it is in sequence, `y` still has the value `v` there. -/
def BeyondWith (y : Nat) (v : LVal) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  ∃ κ K', K.map Kont.bare = κ :: K' ∧ ((q.kont.map Kont.bare = K' ∧ ∀ p, κ = .seq p → q.env y = some v) ∨ q.kont.map Kont.bare = κ :: K' ∧ ∃ p, κ = .loop p)

/-- One step inside the part keeps the value of `y`, or leaves the part, with this value for what follows in sequence. -/
theorem within_step_env {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {y : Nat} {v : LVal}
    {K : List (Kont Θ X)} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hi : Within y v K q)
    (hq' : σ'.Q a.ctx = some q') : Within y v K q' ∨ BeyondWith y v K q' := by
  obtain ⟨hu, hi⟩ := hi
  have hopen := fun A p hu hc hy => opening_env (A := A) (p := p) (y := y) h hq hu hc hy hq'
  rcases step_move hE hσ h hq hu with ⟨hn, -⟩ | ⟨-, q₁, hm, h₁⟩
  · exact absurd rfl hn
  obtain rfl := h₁ _ hq'
  clear h₁ h hq hq'
  rcases hi with ⟨hv, hc, N, K', hk, hN, hK⟩ | ⟨M, I, N, K', hk, hv, hN, hK⟩
  rotate_left
  · -- the part has an open call
    rcases move_invocation hm hk with ⟨rfl, hc, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨M', hk', -⟩
    · exact .inl ⟨hu, .inr ⟨[], _, N, K', rfl, hv, hN, hK⟩⟩
    · exact .inl ⟨hu, .inl ⟨hv, by rw [hc]; trivial, N, K', rfl, hN, hK⟩⟩
    · exact .inl ⟨hm.begun, .inr ⟨M', I, N, K', hk', hv, hN, hK⟩⟩
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hu hv hc hk; subst hk
  -- a step that pops the first continuation
  have pop : ∀ {κ : Kont Θ X} {k : List (Kont Θ X)}, N ++ K' = κ :: k → q'.phase = ph → q'.kont = k →
      (κ.Spares y → q'.env y = some v ∧ q'.cur.Spares y) → (∀ p, κ.bare = .seq p → q'.env y = some v) → Within y v K q' ∨ BeyondWith y v K q' := by
    intro κ k hk hp hk' hs he
    cases N with
    | nil =>
      simp only [List.nil_append] at hk; subst hk
      exact .inr ⟨κ.bare, k.map Kont.bare, hK.symm, .inl ⟨by rw [hk'], he⟩⟩
    | cons κ' N =>
      simp only [List.cons_append, List.cons.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨h₁, h₂⟩ := hs (hN _ (.head _))
      exact .inl ⟨hp ▸ hu, .inl ⟨h₁, h₂, N, K', hk', fun κ h => hN κ (.tail _ h), hK⟩⟩
  have stay : q'.phase = ph → q'.kont = N ++ K' → q'.env y = some v → q'.cur.Spares y → Within y v K q' :=
    fun hp hk h₁ h₂ => ⟨hp ▸ hu, .inl ⟨h₁, h₂, N, K', hk, hN, hK⟩⟩
  have push : ∀ (κ : Kont Θ X), q'.phase = ph → q'.kont = κ :: (N ++ K') → κ.Spares y → q'.env y = some v →
      q'.cur.Spares y → Within y v K q' := fun κ hp hk h₀ h₁ h₂ =>
    ⟨hp ▸ hu, .inl ⟨h₁, h₂, κ :: N, K', by rw [hk]; rfl, List.forall_mem_cons.2 ⟨h₀, hN⟩, hK⟩⟩
  generalize eventOf _ _ _ = ev at hm
  generalize hkk : N ++ K' = kk at hm
  cases hm with
  | next => exact pop hkk rfl rfl (fun hs => ⟨hv, hs⟩) fun _ _ => hv
  | again =>
    cases N with
    | nil =>
      simp only [List.nil_append] at hkk; subst hkk
      exact .inr ⟨_, _, hK.symm, .inr ⟨rfl, _, rfl⟩⟩
    | cons κ N =>
      exact .inl (stay rfl hkk.symm hv (by
        simp only [List.cons_append, List.cons.injEq] at hkk
        obtain ⟨rfl, -⟩ := hkk
        exact hN _ (.head _)))
  | blockEnd | passSeq | passLoop | passBlock => exact pop hkk rfl rfl (fun _ => ⟨hv, trivial⟩) fun _ _ => hv
  | seq => exact .inl (push (.seq _) rfl (congrArg (_ :: ·) hkk.symm) hc.2 hv hc.1)
  | @cond _ _ _ _ _ _ _ _ b => exact .inl (stay rfl hkk.symm hv (by cases b <;> first | exact hc.2 | exact hc.1))
  | edge => exact .inl (stay rfl hkk.symm hv hc.2)
  | loop => exact .inl (push (.loop _) rfl (congrArg (_ :: ·) hkk.symm) hc hv hc)
  | block => exact .inl (push (.block _ _) rfl (congrArg (_ :: ·) hkk.symm) hc.1 hv hc.2)
  | exit => exact .inl (stay rfl hkk.symm hv trivial)
  | land => exact pop hkk rfl rfl (fun hs => ⟨by rw [← hv]; exact bind_other hs, trivial⟩) nofun
  | @intro _ _ _ _ _ w _ _ _ _ _ hl =>
    subst hkk
    obtain ⟨N', K'', h₁, h₂, h₃⟩ := onLexical_spares (f := (·.introduce _)) (fun _ => rfl)
      (fun A hA => ⟨hA.1, by simpa [Activation.introduce] using ⟨fun h => hc h.symm, hA.2.1⟩, hA.2.2⟩) hl hN
    refine .inl ⟨hu, .inl ⟨?_, trivial, N', K'', h₁, h₂, h₃.trans hK⟩⟩
    exact (bind_other (res := some w) fun h => hc (Option.some.inj h)).trans hv
  | register _ hcap _ hl =>
    subst hkk
    obtain ⟨N', K'', h₁, h₂, h₃⟩ := onLexical_spares (f := (·.enroll _)) (fun _ => rfl)
      (fun A hA => ⟨hA.1, hA.2.1, List.forall_mem_cons.2 ⟨⟨hc.1.2, by
        rw [capture_names hcap]; exact hc.1.1, hc.2⟩, hA.2.2⟩⟩) hl hN
    exact .inl ⟨hu, .inl ⟨hv, trivial, N', K'', h₁, h₂, h₃.trans hK⟩⟩
  | enter => exact .inl (stay rfl hkk.symm hv ⟨⟨hc.1, by simp, by simp⟩, hc.2⟩)
  | opened => exact .inl (push (.scope _) rfl (congrArg (_ :: ·) hkk.symm) hc.1 hv hc.2)
  | created => exact .inl (push (.scope _) rfl (congrArg (_ :: ·) hkk.symm) hc.1 ((hopen _ _ ‹_› rfl hc.1.1).trans hv) hc.2)
  | bodyEnd | bodyLeft =>
    refine pop hkk rfl rfl (fun hs => ⟨hv, hs, fun d hd => ?_⟩) fun _ _ => hv
    cases d with
    | fin => trivial
    | act a => exact hs.2.2 a (agenda_act hd).1
  | fin => exact .inl (stay rfl hkk.symm hv ⟨hc.1, fun d hd => hc.2 d (.tail _ hd)⟩)
  | start =>
    have ha := hc.2 _ (.head _)
    exact .inl (push (.closing _ _ _ _ _) rfl (congrArg (_ :: ·) hkk.symm) ⟨hc.1, ha, fun d hd => hc.2 d (.tail _ hd)⟩
      ((install_other ha.2.1).trans hv) ⟨ha.1, ha.2.2.atEdge _⟩)
  | finish => exact pop hkk rfl rfl (fun hs => ⟨hv, hs.1, hs.2.2⟩) fun _ _ => hv
  | free => exact .inl (stay rfl hkk.symm hv ⟨hc.1, by simp⟩)
  | @retire _ _ _ w A =>
    refine .inl (stay rfl hkk.symm ?_ (by cases w <;> trivial))
    show unbind env _ y = _
    simp [unbind, hc.1.2.1, hc.1.1.1, hv]
  | op _ he hp =>
    refine .inl (stay rfl hkk.symm ((he y (Ne.symm hc.1)).trans hv) ?_)
    rcases hp with rfl | rfl | rfl | ⟨_, _, _, _, -, rfl⟩
    · trivial
    · exact hc.2.1
    · exact hc.2.2
    · exact hc
  | call => exact .inl ⟨hu, .inr ⟨[], _, N, K', congrArg (_ :: ·) hkk.symm, hv, hN, hK⟩⟩
  | launch => exact .inl (stay rfl hkk.symm ((bind_other hc).trans hv) trivial)
  | ended => exact .inl (stay rfl hkk.symm hv trivial)
  | @deliver _ _ _ I k =>
    cases N with
    | nil =>
      simp only [List.nil_append] at hkk; subst hkk
      exact .inl ⟨hu, .inl ⟨hv, trivial, [], .frame { I with sent := true } :: k, rfl, by simp, by rw [← hK]; rfl⟩⟩
    | cons κ N =>
      simp only [List.cons_append, List.cons.injEq] at hkk
      obtain ⟨rfl, -⟩ := hkk
      exact (hN _ (.head _)).elim
  | back => exact pop hkk rfl rfl (fun hs => hs.elim) nofun
  | epilogue | status | quit => exact .inl ⟨fun _ h => (by cases h), .inl ⟨hv, trivial, N, K', hkk.symm, hN, hK⟩⟩
  | complete => exact .inl ⟨fun _ h => (by cases h), .inl ⟨hv, hc, N, K', hkk.symm, hN, hK⟩⟩

/-- One step inside the part keeps the value of `y`, or leaves the part. -/
theorem within_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {y : Nat} {v : LVal}
    {K : List (Kont Θ X)} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hi : Within y v K q)
    (hq' : σ'.Q a.ctx = some q') : Within y v K q' ∨ Beyond K q' :=
  (within_step_env hE hσ h hq hi hq').imp_right fun ⟨κ, K', h₁, h₂⟩ => ⟨κ, K', h₁, h₂.imp (·.1) (·.1)⟩

/-- B1.4.2–5, B3.3.2, step 3: a designation bound to `y` before a part of a plan that spares `y` is the value of
`y` in every configuration of this part, on every prefix, its calls included: the requests that name it there form their demand on
the target designated first. Their legality is evaluated in the state of their own step. -/
theorem kept {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c y : Nat} {v : LVal}
    {p : Plan Θ X} {σ : Config (Ctl Θ X)} {q : Ctl Θ X} {s : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run p) (hp : p.Spares y)
    (hv : q.env y = some v) :
    ((∀ x ∈ h, ∀ q', x.1.Q c = some q' → Within y v q.kont q') ∧
        ∀ q', ctlAt c s = some q' → Within y v q.kont q') ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ Beyond q.kont q₁ ∧
        ∀ x ∈ h₁, ∀ q', x.1.Q c = some q' → Within y v q.kont q' := by
  refine run_segment hE (I := Within y v q.kont) (O := Beyond q.kont) (fun q h => h.1)
    (fun hσ hs hd hq hi hq' => ?_) hr σ q rfl hσ hq
    ⟨hu.begun, .inl ⟨hv, by rw [hc]; exact hp, [], q.kont, rfl, by simp, rfl⟩⟩
  subst hd
  exact within_step hE hσ hs hq hi hq'

/-! ## Designations and assignments (B1.4.2–5, B1.5, B3.3.2) -/

variable (Θ) in
/-- An evaluation whose result is bound to a name for what follows: its region and the scope of the name. -/
structure Bound where
  scope : Layout
  name : Nat
  region : Layout
  value : Src Θ

variable (Θ) in
/-- A control that decides whether what follows is evaluated, with the declared outcome of a false one (B1.4.2–5,
row « use a designation »; B1.4.6–8): `els` is any construction, a `trap` or a transfer among others. -/
structure Check where
  join : Nat
  region : Layout
  value : Src Θ
  els : Stmt Θ

variable (Θ) in
/-- What comes before a use: a bound evaluation, or a control. -/
inductive Prior where
  | eval (b : Bound Θ)
  | check (k : Check Θ)

/-- The construction `c` after one stage. -/
def Prior.before : Prior Θ → Stmt Θ → Stmt Θ
  | .eval b, c => .block b.scope (.seq (.decl b.name (.leaf b.region b.value)) c)
  | .check k, c => .ite k.join (.test (.leaf k.region k.value)) c k.els

/-- The construction `c` after the stages `ss`, in order. -/
def staged (ss : List (Prior Θ)) (c : Stmt Θ) : Stmt Θ := ss.foldr Prior.before c

variable (Θ) in
/-- One step of the path of a designation (B1.4.2–5): the projection `f` of what precedes; or an index, the
control that its contract places after it, if any, and the projection `f` of what precedes at this index. The
projection is a pure operation on designations: it issues no request to the kernel. -/
inductive Access where
  | proj (f : Θ.PureOp) (scope : Layout) (name : Nat) (region : Layout)
  | index (i : Bound Θ) (check : Option (Check Θ)) (f : Θ.PureOp) (scope : Layout) (name : Nat) (region : Layout)

variable (Θ) in
/-- A designation (B1.4.2–5): a base and a path. -/
structure Desig where
  base : Bound Θ
  path : List (Access Θ)

/-- The stages of a step from the designation `x`, and the name of its result (B1.5: the base before the index, the
index before its control, the control before the projection). -/
def Access.stages (x : Nat) : Access Θ → List (Prior Θ)
  | .proj f L y M => [.eval ⟨L, y, M, .pure f [0] (.cons 0 (.name x) .nil)⟩]
  | .index i k f L y M => .eval i :: (k.map Prior.check).toList ++
      [.eval ⟨L, y, M, .pure f [0, 1] (.cons 0 (.name x) (.cons 1 (.name i.name) .nil))⟩]

def Access.name : Access Θ → Nat
  | .proj _ _ y _ | .index _ _ _ _ y _ => y

/-- The stages of a path from the designation `x`. -/
def pathStages : Nat → List (Access Θ) → List (Prior Θ)
  | _, [] => []
  | x, a :: as => a.stages x ++ pathStages a.name as

/-- The stages of a designation, in the order of B1.5. -/
def Desig.stages (d : Desig Θ) : List (Prior Θ) := .eval d.base :: pathStages d.base.name d.path

/-- The name of the target. -/
def Desig.name (d : Desig Θ) : Nat := (d.path.getLast?.map Access.name).getD d.base.name

variable (Θ) in
/-- The case of an assignment (B3.3.2), which its contract resolves: an initialization; a write that preserves the
resources; or a replacement, with the prescribed end `fin` of the old content: an O12, or the protocol that its
contract declares. When the represented states differ, a replacement ends the old content by one
protocol valid in all of them (`reset`), or under a control that its contract permits (`tested`). No case is
chosen from a state. -/
inductive Case where
  | init
  | preserve
  | reset (L : Layout) (fin : Src Θ)
  | tested (j : Nat) (M : Layout) (t : Src Θ) (L : Layout) (fin : Src Θ)

/-- The end of the old content before `c`, if the case prescribes one. -/
def Case.before : Case Θ → Stmt Θ → Stmt Θ
  | .init, c | .preserve, c => c
  | .reset L e, c => .seq (.leaf L e) c
  | .tested j M t L e, c => .seq (.ite j (.test (.leaf M t)) (.leaf L e) .nop) c

variable (Θ) in
/-- An assignment (B3.3.2): its destination, its new content, its case, and the operation that establishes the
content in the destination. -/
structure Assign where
  dest : Desig Θ
  content : Bound Θ
  kind : Case Θ
  region : Layout
  establish : Src Θ

/-- The construction of an assignment: the designation of the destination, the new content, the end of the old one
if it is prescribed, then the establishment (B3.3.2, steps 1–5). The operations of the last two name the
destination bound by the first one; the check of step 3 is their own legality. -/
def Assign.stmt (a : Assign Θ) : Stmt Θ :=
  staged (a.dest.stages ++ [.eval a.content]) (a.kind.before (.leaf a.region a.establish))

/-- `Walk B ss R ds o`: with the bindings `B`, the stages `ss` in order, then what `R` describes, issue `ds` and have
the outcome `o` (B1.5). Each stage starts after the complete evaluation of the one before it, closings of its
region included, and reads its binding; the scope of a binding is closed after all that follows it. After a
control that refuses, only its declared outcome is evaluated: nothing of what follows it issues a request
(B1.4.2–5; B1.4.6–8). A stage that does not complete leaves nothing to those that follow it: its own outcome,
a rejection included, is kept. -/
inductive Walk : List Nat → List (Prior Θ) → (List Nat → List (Deed Θ) → Outcome → Prop) → List (Deed Θ) →
    Outcome → Prop where
  | cut {B : List Nat} {ss : List (Prior Θ)} {R : List Nat → List (Deed Θ) → Outcome → Prop} : Walk B ss R [] .cut
  | before {B : List Nat} {ss : List (Prior Θ)} {R : List Nat → List (Deed Θ) → Outcome → Prop}
      {ds : List (Deed Θ)} {xs : List Nat} : Walk B ss R ds (.fall xs) → Walk B ss R ds .cut
  | last {B : List Nat} {R : List Nat → List (Deed Θ) → Outcome → Prop} {ds : List (Deed Θ)} {o : Outcome} :
      R B ds o → Walk B [] R ds o
  | evalStop {B : List Nat} {b : Bound Θ} {ss : List (Prior Θ)}
      {R : List Nat → List (Deed Θ) → Outcome → Prop} {ds ds' : List (Deed Θ)} {d : Bool} :
      Does B (.leaf b.region b.value) ds [] .cut → Wraps b.scope ds [] none ds' d → Walk B (.eval b :: ss) R ds' .cut
  | eval {B : List Nat} {b : Bound Θ} {ss : List (Prior Θ)} {R : List Nat → List (Deed Θ) → Outcome → Prop}
      {ds ds' ds'' : List (Deed Θ)} {o : Outcome} {d : Bool} : Does B (.leaf b.region b.value) ds [] (.fall []) →
      Walk (b.name :: B) ss R ds' o → Wraps b.scope (ds ++ ds') [] o.exit ds'' d →
      Walk B (.eval b :: ss) R ds'' (o.after d)
  | checkStop {B : List Nat} {k : Check Θ} {ss : List (Prior Θ)}
      {R : List Nat → List (Deed Θ) → Outcome → Prop} {ds : List (Deed Θ)} :
      Does B (.leaf k.region k.value) ds [] .cut → Walk B (.check k :: ss) R ds .cut
  | passed {B : List Nat} {k : Check Θ} {ss : List (Prior Θ)} {R : List Nat → List (Deed Θ) → Outcome → Prop}
      {ds ds' : List (Deed Θ)} {o : Outcome} : Does B (.leaf k.region k.value) ds [] (.fall []) → Walk B ss R ds' o →
      Walk B (.check k :: ss) R (ds ++ ds') (o.after true)
  | refused {B : List Nat} {k : Check Θ} {ss : List (Prior Θ)} {R : List Nat → List (Deed Θ) → Outcome → Prop}
      {ds ds' : List (Deed Θ)} {o : Outcome} : Does B (.leaf k.region k.value) ds [] (.fall []) → Does B k.els ds' [] o →
      Walk B (.check k :: ss) R (ds ++ ds') (o.after true)

/-- An evaluation in its region registers nothing, and it has no outcome but its normal completion (B2.3.1). -/
theorem Does.leaf_out {B : List Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)} {A : List (Later Θ)}
    {o : Outcome} (h : Does B (.leaf L s) ds A o) : A = [] ∧ (o = .cut ∨ o = .fall []) := by
  have mk : ∀ {ds : List (Deed Θ)} {o : Outcome}, Leaf B L s ds o → o = .cut ∨ o = .fall [] := by
    intro ds o h
    cases h with
    | cut => exact .inl rfl
    | @mk _ _ _ _ _ _ b => cases b <;> simp
  cases h with
  | cut => exact ⟨rfl, .inl rfl⟩
  | leaf h => exact ⟨rfl, mk h⟩
  | @before _ _ _ _ xs h =>
    generalize ho : Outcome.fall xs = o at h
    cases h with
    | leaf h => exact ⟨rfl, .inl rfl⟩
    | cut => cases ho
    | before => cases ho

theorem Outcome.after_fall {o : Outcome} {d : Bool} {xs : List Nat} (h : o.after d = .fall xs) :
    d = true ∧ ∃ ys, o = .fall ys := by
  cases d <;> cases o <;> simp_all [Outcome.after]

theorem Does.leaf_cut {B : List Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)} {A : List (Later Θ)}
    {o : Outcome} (h : Does B (.leaf L s) ds A o) : Does B (.leaf L s) ds [] .cut := by
  obtain ⟨rfl, rfl | rfl⟩ := h.leaf_out
  · exact h
  · exact .before h

/-- A declaration, then a construction (B2.2.1, B2.4.1). -/
theorem Does.bound_inv {B : List Nat} {x : Nat} {L : Layout} {s : Src Θ} {c : Stmt Θ} {ds : List (Deed Θ)}
    {A : List (Later Θ)} {o : Outcome} (h : Does B (.seq (.decl x (.leaf L s)) c) ds A o) :
    (Does B (.leaf L s) ds [] .cut ∧ A = [] ∧ o = .cut) ∨
      ∃ ds₁ ds₂ o₂, Does B (.leaf L s) ds₁ [] (.fall []) ∧ Does (x :: B) c ds₂ A o₂ ∧ ds = ds₁ ++ ds₂ ∧
        o = o₂.add [x] := by
  have decl : ∀ {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}, Does B (.decl x (.leaf L s)) ds A o →
      A = [] ∧ ((Does B (.leaf L s) ds [] .cut ∧ o = .cut) ∨ (Does B (.leaf L s) ds [] (.fall []) ∧ o = .fall [x])) := by
    have full : ∀ {ds : List (Deed Θ)} {A : List (Later Θ)} {xs : List Nat}, Does B (.leaf L s) ds A (.fall xs) →
        A = [] ∧ xs = [] := fun h => by
      obtain ⟨h₁, h₂ | h₂⟩ := h.leaf_out
      · cases h₂
      · exact ⟨h₁, by cases h₂; rfl⟩
    intro ds A o h
    cases h with
    | cut => exact ⟨rfl, .inl ⟨.cut, rfl⟩⟩
    | declStop h hn =>
      obtain ⟨rfl, rfl | rfl⟩ := h.leaf_out
      · exact ⟨rfl, .inl ⟨h, rfl⟩⟩
      · exact absurd rfl (hn _)
    | decl h => obtain ⟨rfl, rfl⟩ := full h; exact ⟨rfl, .inr ⟨h, rfl⟩⟩
    | @before _ _ _ _ xs h =>
      generalize ho : Outcome.fall xs = o at h
      cases h with
      | cut => cases ho
      | before => cases ho
      | declStop _ hn => exact absurd ho.symm (hn xs)
      | decl h => obtain ⟨rfl, rfl⟩ := full h; exact ⟨rfl, .inl ⟨.before h, rfl⟩⟩
  cases h with
  | cut => exact .inl ⟨.cut, rfl, rfl⟩
  | seqStop h hn =>
    obtain ⟨rfl, ⟨h₀, rfl⟩ | ⟨-, rfl⟩⟩ := decl h
    · exact .inl ⟨h₀, rfl, rfl⟩
    · exact absurd rfl (hn _)
  | seq h h' =>
    obtain ⟨rfl, ⟨-, h₁⟩ | ⟨h₀, h₁⟩⟩ := decl h
    · cases h₁
    · cases h₁; exact .inr ⟨_, _, _, h₀, by rw [List.append_nil]; exact h', rfl, rfl⟩
  | @before _ _ _ _ xs h =>
    generalize ho : Outcome.fall xs = o at h
    cases h with
    | cut => cases ho
    | before => cases ho
    | seqStop _ hn => exact absurd ho.symm (hn xs)
    | @seq _ _ _ _ _ _ _ _ o₂ h h' =>
      obtain ⟨rfl, ⟨-, h₁⟩ | ⟨h₀, h₁⟩⟩ := decl h
      · cases h₁
      · cases h₁
        cases o₂ with
        | fall ys => exact .inr ⟨_, _, _, h₀, by rw [List.append_nil]; exact .before h', rfl, rfl⟩
        | cut | go => cases ho

theorem Does.block_inv {B : List Nat} {L : Layout} {c : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)}
    {o : Outcome} (h : Does B (.block L c) ds A o) : A = [] ∧ ((ds = [] ∧ o = .cut) ∨
      ∃ ds₀ A₀ o₀ b, Does B c ds₀ A₀ o₀ ∧ Wraps L ds₀ A₀ o₀.exit ds b ∧
        (o = o₀.after b ∨ o = .cut ∧ ∃ xs, o₀.after b = .fall xs)) := by
  cases h with
  | cut => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | block h h' => exact ⟨rfl, .inr ⟨_, _, _, _, h, h', .inl rfl⟩⟩
  | @before _ _ _ _ xs h =>
    generalize ho : Outcome.fall xs = o at h
    cases h with
    | cut => cases ho
    | before => cases ho
    | block h h' => exact ⟨rfl, .inr ⟨_, _, _, _, h, h', .inr ⟨rfl, xs, ho.symm⟩⟩⟩

/-- A decision on one evaluation (B2.4.2): interrupted, or complete. -/
def Decided (B : List Nat) (t : Test Θ) (ds : List (Deed Θ)) (r : Choice) : Prop :=
  ∀ L s, t = .test (.leaf L s) → Does B (.leaf L s) ds [] .cut ∧
    (r = .stop .cut ∨ (r = .yes [] [] ∨ r = .no) ∧ Does B (.leaf L s) ds [] (.fall []))

theorem Decided.of_leaf {B : List Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {o : Outcome} (h : Does B c ds [] o)
    {r : Choice} (hr : o = .cut → r = .stop .cut) (hf : o = .fall [] → r = .yes [] [] ∨ r = .no) :
    Decided B (.test c) ds r := by
  intro L s ht
  cases ht
  obtain ⟨-, rfl | rfl⟩ := h.leaf_out
  · exact ⟨h, .inl (hr rfl)⟩
  · exact ⟨h.leaf_cut, .inr ⟨hf rfl, h⟩⟩

theorem Tests.decided {B : List Nat} : ∀ {t : Test Θ} {ds : List (Deed Θ)} {r : Choice},
    Tests B t ds r → Decided B t ds r
  | _, _, _, .cut => fun _ _ _ => ⟨.cut, .inl rfl⟩
  | _, _, _, .before h => fun L s ht => ⟨(Tests.decided h L s ht).1, .inl rfl⟩
  | _, _, _, .testStop h hn => .of_leaf h (fun e => by rw [e]) (fun e => absurd e (hn _))
  | _, _, _, .testYes h => .of_leaf h (fun e => by cases e) (fun _ => .inl rfl)
  | _, _, _, .testNo h => .of_leaf h (fun e => by cases e) (fun _ => .inr rfl)
  | _, _, _, .always => fun _ _ h => by cases h
  | _, _, _, .heldStop _ _ | _, _, _, .heldYes _ _ | _, _, _, .heldNo _ _ _ => fun _ _ h => by cases h
  | _, _, _, .bindStop _ _ _ | _, _, _, .bind _ => fun _ _ h => by cases h
  | _, _, _, .andStop _ | _, _, _, .andNo _ | _, _, _, .and _ _ => fun _ _ h => by cases h
  | _, _, _, .andMiss _ _ _ | _, _, _, .andOut _ _ _ => fun _ _ h => by cases h
  | _, _, _, .or _ | _, _, _, .orStop _ | _, _, _, .orNo _ | _, _, _, .orYes _ => fun _ _ h => by cases h

theorem Tests.leaf_inv {B : List Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)} {r : Choice}
    (h : Tests B (.test (.leaf L s)) ds r) : Does B (.leaf L s) ds [] .cut ∧
      (r = .stop .cut ∨ (r = .yes [] [] ∨ r = .no) ∧ Does B (.leaf L s) ds [] (.fall [])) :=
  h.decided L s rfl

/-- A decision, then the selected alternative (B2.4.2). -/
theorem Does.ite_inv {B : List Nat} {j : Nat} {L : Layout} {s : Src Θ} {a b : Stmt Θ} {ds : List (Deed Θ)}
    {A : List (Later Θ)} {o : Outcome} (h : Does B (.ite j (.test (.leaf L s)) a b) ds A o) : A = [] ∧
      ((Does B (.leaf L s) ds [] .cut ∧ o = .cut) ∨
        ∃ ds₁ ds₂ o₂, Does B (.leaf L s) ds₁ [] (.fall []) ∧ (Does B a ds₂ [] o₂ ∨ Does B b ds₂ [] o₂) ∧
          ds = ds₁ ++ ds₂ ∧ o = o₂.after true) := by
  have unw : ∀ {o : Outcome} {ds : List (Deed Θ)} {d : Bool}, Unwinds [] o.exit ds d →
      ds = [] ∧ o.after d = o.after true := by
    intro o ds d h
    generalize hx : o.exit = x at h
    cases h with
    | cut => cases o <;> simp_all [Outcome.exit, Outcome.after]
    | nil => exact ⟨rfl, rfl⟩
  cases h with
  | cut => exact ⟨rfl, .inl ⟨.cut, rfl⟩⟩
  | iteStop h =>
    obtain ⟨h₁, h₂ | ⟨h₂ | h₂, -⟩⟩ := h.leaf_inv <;> cases h₂
    exact ⟨rfl, .inl ⟨h₁, rfl⟩⟩
  | iteYes h h' h'' =>
    obtain ⟨-, h₂ | ⟨h₂ | h₂, h₁⟩⟩ := h.leaf_inv <;> cases h₂
    obtain ⟨rfl, h₃⟩ := unw h''
    exact ⟨rfl, .inr ⟨_, _, _, h₁, .inl h', by simp, h₃⟩⟩
  | iteNo h h' =>
    obtain ⟨-, h₂ | ⟨h₂ | h₂, h₁⟩⟩ := h.leaf_inv <;> cases h₂
    exact ⟨rfl, .inr ⟨_, _, _, h₁, .inr h', rfl, rfl⟩⟩
  | @before _ _ _ _ xs h =>
    generalize ho : Outcome.fall xs = o at h
    cases h with
    | cut => cases ho
    | before => cases ho
    | iteStop h => obtain ⟨-, h₂ | ⟨h₂ | h₂, -⟩⟩ := h.leaf_inv <;> cases h₂ <;> cases ho
    | iteYes h h' h'' =>
      obtain ⟨-, h₂ | ⟨h₂ | h₂, h₁⟩⟩ := h.leaf_inv <;> cases h₂
      obtain ⟨rfl, h₃⟩ := unw h''
      obtain ⟨-, ys, rfl⟩ := Outcome.after_fall (h₃ ▸ ho.symm)
      exact ⟨rfl, .inr ⟨_, _, .cut, h₁, .inl (.before h'), by simp, rfl⟩⟩
    | iteNo h h' =>
      obtain ⟨-, h₂ | ⟨h₂ | h₂, h₁⟩⟩ := h.leaf_inv <;> cases h₂
      obtain ⟨-, ys, rfl⟩ := Outcome.after_fall ho.symm
      exact ⟨rfl, .inr ⟨_, _, .cut, h₁, .inr (.before h'), rfl, rfl⟩⟩

/-- The order of one stage (B1.5). -/
theorem Prior.walk {p : Prior Θ} {c : Stmt Θ} {ss : List (Prior Θ)}
    {R : List Nat → List (Deed Θ) → Outcome → Prop}
    (hc : ∀ {B : List Nat} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}, Does B c ds A o →
      A = [] ∧ Walk B ss R ds o) {B : List Nat} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}
    (h : Does B (p.before c) ds A o) : A = [] ∧ Walk B (p :: ss) R ds o := by
  cases p with
  | eval b =>
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨ds₀, A₀, o₀, d, h₀, hw, ho⟩⟩ := Does.block_inv h
    · exact ⟨rfl, .cut⟩
    refine ⟨rfl, ?_⟩
    clear h
    rcases h₀.bound_inv with ⟨h, rfl, rfl⟩ | ⟨ds₁, ds₂, o₂, h, h', rfl, rfl⟩
    · have : o = .cut := by rcases ho with rfl | ⟨rfl, -⟩ <;> cases d <;> rfl
      subst this; exact .evalStop h hw
    · obtain ⟨rfl, hs⟩ := hc h'
      have hx : (o₂.add [b.name]).exit = o₂.exit := by cases o₂ <;> rfl
      have hy : (o₂.add [b.name]).after d = o₂.after d := by cases o₂ <;> cases d <;> rfl
      rw [hx] at hw; rw [hy] at ho
      rcases ho with rfl | ⟨rfl, xs, h₁⟩
      · exact .eval h hs hw
      · exact .before (xs := xs) (h₁ ▸ .eval h hs hw)
  | check k =>
    obtain ⟨rfl, ⟨h₀, rfl⟩ | ⟨ds₁, ds₂, o₂, h₀, h' | h', rfl, rfl⟩⟩ := Does.ite_inv h
    · exact ⟨rfl, .checkStop h₀⟩
    · exact ⟨rfl, .passed h₀ (hc h').2⟩
    · exact ⟨rfl, .refused h₀ h'⟩

/-- The order of the stages before a construction that registers nothing. -/
theorem staged_walk {c : Stmt Θ} {R : List Nat → List (Deed Θ) → Outcome → Prop}
    (hc : ∀ {B : List Nat} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}, Does B c ds A o →
      A = [] ∧ R B ds o) : ∀ (ss : List (Prior Θ)) {B : List Nat} {ds : List (Deed Θ)} {A : List (Later Θ)}
      {o : Outcome}, Does B (staged ss c) ds A o → A = [] ∧ Walk B ss R ds o
  | [], _, _, _, _, h => ⟨(hc h).1, .last (hc h).2⟩
  | _ :: ss, _, _, _, _, h => Prior.walk (fun h => staged_walk hc ss h) h

/-- Two constructions in sequence (B2.4.1). -/
theorem Does.seq_inv {B : List Nat} {a b : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}
    (h : Does B (.seq a b) ds A o) : (Does B a ds A o ∧ ∀ xs, o ≠ .fall xs) ∨
      ∃ ds₁ ds₂ A₁ A₂ xs o₂, Does B a ds₁ A₁ (.fall xs) ∧ Does (xs ++ B) b ds₂ A₂ o₂ ∧ ds = ds₁ ++ ds₂ ∧
        A = A₂ ++ A₁ ∧ o = o₂.add xs := by
  cases h with
  | cut => exact .inl ⟨.cut, by simp⟩
  | seqStop h hn => exact .inl ⟨h, hn⟩
  | seq h h' => exact .inr ⟨_, _, _, _, _, _, h, h', rfl, rfl, rfl⟩
  | @before _ _ _ _ xs h =>
    generalize ho : Outcome.fall xs = o at h
    cases h with
    | cut => cases ho
    | before => cases ho
    | seqStop _ hn => exact absurd ho.symm (hn xs)
    | @seq _ _ _ _ _ _ _ _ o₂ h h' =>
      cases o₂ with
      | fall ys => exact .inr ⟨_, _, _, _, _, _, h, .before h', rfl, rfl, rfl⟩
      | cut | go => cases ho

variable (Θ) in
/-- The replacement point of an assignment (B3.3.2, steps 3–5), with the bindings `B`: the end of the old content
if the case prescribes one, complete, then the establishment. An initialization and a preserving write issue
no end; a control permitted by the contract decides one. -/
inductive Replaces (a : Assign Θ) : List Nat → List (Deed Θ) → Outcome → Prop where
  | direct {B : List Nat} {ds : List (Deed Θ)} {o : Outcome} : a.kind = .init ∨ a.kind = .preserve →
      Does B (.leaf a.region a.establish) ds [] o → Replaces a B ds o
  | resetStop {B : List Nat} {L : Layout} {e : Src Θ} {ds : List (Deed Θ)} : a.kind = .reset L e →
      Does B (.leaf L e) ds [] .cut → Replaces a B ds .cut
  | reset {B : List Nat} {L : Layout} {e : Src Θ} {ds ds' : List (Deed Θ)} {o : Outcome} : a.kind = .reset L e →
      Does B (.leaf L e) ds [] (.fall []) → Does B (.leaf a.region a.establish) ds' [] o →
      Replaces a B (ds ++ ds') o
  | testedStop {B : List Nat} {j : Nat} {M L : Layout} {t e : Src Θ} {ds : List (Deed Θ)} :
      a.kind = .tested j M t L e → Does B (.leaf M t) ds [] .cut → Replaces a B ds .cut
  | testedEnd {B : List Nat} {j : Nat} {M L : Layout} {t e : Src Θ} {ds ds' : List (Deed Θ)} :
      a.kind = .tested j M t L e → Does B (.leaf M t) ds [] (.fall []) → Does B (.leaf L e) ds' [] .cut →
      Replaces a B (ds ++ ds') .cut
  | testedYes {B : List Nat} {j : Nat} {M L : Layout} {t e : Src Θ} {ds ds' ds'' : List (Deed Θ)} {o : Outcome} :
      a.kind = .tested j M t L e → Does B (.leaf M t) ds [] (.fall []) → Does B (.leaf L e) ds' [] (.fall []) →
      Does B (.leaf a.region a.establish) ds'' [] o → Replaces a B (ds ++ ds' ++ ds'') o
  | testedNo {B : List Nat} {j : Nat} {M L : Layout} {t e : Src Θ} {ds ds'' : List (Deed Θ)} {o : Outcome} :
      a.kind = .tested j M t L e → Does B (.leaf M t) ds [] (.fall []) →
      Does B (.leaf a.region a.establish) ds'' [] o → Replaces a B (ds ++ ds'') o

theorem Case.replaces {a : Assign Θ} {B : List Nat} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}
    (h : Does B (a.kind.before (.leaf a.region a.establish)) ds A o) : A = [] ∧ Replaces Θ a B ds o := by
  generalize hk : a.kind = k at h
  have fall : ∀ {B : List Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)} {A : List (Later Θ)}
      {xs : List Nat}, Does B (.leaf L s) ds A (.fall xs) → A = [] ∧ xs = [] := fun h => by
    obtain ⟨h₁, h₂ | h₂⟩ := h.leaf_out
    · cases h₂
    · exact ⟨h₁, by cases h₂; rfl⟩
  have add : ∀ o : Outcome, o.add [] = o := fun o => by cases o <;> simp [Outcome.add]
  cases k with
  | init => obtain ⟨rfl, -⟩ := h.leaf_out; exact ⟨rfl, .direct (.inl hk) h⟩
  | preserve => obtain ⟨rfl, -⟩ := h.leaf_out; exact ⟨rfl, .direct (.inr hk) h⟩
  | reset L e =>
    rcases h.seq_inv with ⟨h, hn⟩ | ⟨ds₁, ds₂, A₁, A₂, xs, o₂, h₁, h₂, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl | rfl⟩ := h.leaf_out
      · exact ⟨rfl, .resetStop hk h⟩
      · exact absurd rfl (hn _)
    · obtain ⟨rfl, rfl⟩ := fall h₁
      obtain ⟨rfl, -⟩ := h₂.leaf_out
      rw [add]; exact ⟨rfl, .reset hk h₁ h₂⟩
  | tested j M t L e =>
    have dec : ∀ {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome},
        Does B (.ite j (.test (.leaf M t)) (.leaf L e) .nop) ds A o → A = [] ∧
          ((o = .cut ∧ Replaces Θ a B ds .cut) ∨ (o = .fall [] ∧ ∀ {ds₂ : List (Deed Θ)} {o₂ : Outcome},
            Does B (.leaf a.region a.establish) ds₂ [] o₂ → Replaces Θ a B (ds ++ ds₂) o₂)) := by
      intro ds A o h
      obtain ⟨rfl, ⟨h₁, rfl⟩ | ⟨ds₁, ds₂, o₂, h₁, h₂ | h₂, rfl, rfl⟩⟩ := h.ite_inv
      · exact ⟨rfl, .inl ⟨rfl, .testedStop hk h₁⟩⟩
      · obtain ⟨-, rfl | rfl⟩ := h₂.leaf_out
        · exact ⟨rfl, .inl ⟨rfl, .testedEnd hk h₁ h₂⟩⟩
        · exact ⟨rfl, .inr ⟨rfl, fun h => .testedYes hk h₁ h₂ h⟩⟩
      · have nop : ds₂ = [] ∧ (o₂ = .cut ∨ o₂ = .fall []) := by
          cases h₂ with
          | cut => exact ⟨rfl, .inl rfl⟩
          | nop => exact ⟨rfl, .inr rfl⟩
          | @before _ _ _ _ xs h₃ =>
            generalize ho : Outcome.fall xs = o at h₃
            cases h₃ with
            | nop => exact ⟨rfl, .inl rfl⟩
            | cut => cases ho
            | before => cases ho
        obtain ⟨rfl, rfl | rfl⟩ := nop
        · rw [List.append_nil]; exact ⟨rfl, .inl ⟨rfl, .testedStop hk h₁.leaf_cut⟩⟩
        · rw [List.append_nil]; exact ⟨rfl, .inr ⟨rfl, fun h => .testedNo hk h₁ h⟩⟩
    rcases h.seq_inv with ⟨h, hn⟩ | ⟨ds₁, ds₂, A₁, A₂, xs, o₂, h₁, h₂, rfl, rfl, rfl⟩
    · obtain ⟨rfl, ⟨rfl, h₁⟩ | ⟨rfl, -⟩⟩ := dec h
      · exact ⟨rfl, h₁⟩
      · exact absurd rfl (hn _)
    · obtain ⟨rfl, ⟨h₃, -⟩ | ⟨h₃, hr⟩⟩ := dec h₁
      · cases h₃
      · cases h₃
        obtain ⟨rfl, -⟩ := h₂.leaf_out
        rw [add]; exact ⟨rfl, hr h₂⟩

/-- B1.4.2–5, B1.5, B3.3.2: along every execution that starts with the plan of an assignment, the requests of the
context, with the one at its head whatever its class, are on every prefix those of its stages in order: the
base of the destination, each index with its control, the new content, then the replacement point. -/
theorem assign_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat} {a : Assign Θ}
    {t : Plan Θ X × Fate × List Nat} (ht : a.stmt.elab T κ Γ = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    ∃ ds o, Walk Γ (a.dest.stages ++ [.eval a.content]) (Replaces Θ a) ds o ∧
      Reads (emitted c h ++ pendingItem c s) ds := by
  obtain ⟨ds, A, o, h₁, h₂⟩ := (structured_order hE ht hr hσ hq hu hcur hk).2
  exact ⟨ds, o, (staged_walk Case.replaces _ h₁).2, h₂⟩

/-- The order of a use of a designation, whatever the construction `c` that uses it and registers nothing. -/
theorem desig_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat} {d : Desig Θ} {L : Layout} {u : Src Θ}
    {t : Plan Θ X × Fate × List Nat} (ht : (staged d.stages (.leaf L u)).elab T κ Γ = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    ∃ ds o, Walk Γ d.stages (fun B ds o => Does B (.leaf L u) ds [] o) ds o ∧
      Reads (emitted c h ++ pendingItem c s) ds := by
  obtain ⟨ds, A, o, h₁, h₂⟩ := (structured_order hE ht hr hσ hq hu hcur hk).2
  exact ⟨ds, o, (staged_walk (fun h => ⟨h.leaf_out.1, h.leaf_out.1 ▸ h⟩) _ h₁).2, h₂⟩

/-! ## One protocol for every initialization state (B3.3.2, last paragraph) -/

theorem exercisable_init {s : S3} (I : Nat → InitSt) {a : Nat} {m : Mode} (h : s.ExercisableAt a m) :
    S3.ExercisableAt { s with I := I } a m := by
  induction h with
  | base h₁ h₂ h₃ h₄ => exact .base h₁ h₂ h₃ h₄
  | held h₁ h₂ h₃ h₄ _ h₆ ih => exact .held h₁ h₂ h₃ h₄ ih h₆

theorem endUsePre_init {k : K} {s : S3} (I : Nat → InitSt) {p : Nat} (h : EndUsePre k s p) :
    EndUsePre k { s with I := I } p := by
  have us : ∀ {q}, S3.Usable { s with I := I } q ↔ s.Usable q :=
    S3.Usable.congr (s := s) (s' := { s with I := I }) rfl rfl rfl
  have ue : ∀ {q}, (endUseS { s with I := I } p).Usable q ↔ (endUseS s p).Usable q :=
    S3.Usable.congr (s := endUseS s p) (s' := endUseS { s with I := I } p) rfl rfl rfl
  have hl : ∀ h, HolderLive (endUseS { s with I := I } p) h ↔ HolderLive (endUseS s p) h :=
    HolderLive.congr (s := endUseS s p) (s' := endUseS { s with I := I } p) rfl rfl rfl
  have el : ∀ {l}, EndingLeaf { s with I := I } p l ↔ EndingLeaf s p l := by
    intro l; unfold EndingLeaf; rw [us, ue]
  have hA : (endUseEff { s with I := I } p).A = (endUseEff s p).A := by
    show List.map _ _ = List.map _ _
    exact List.map_congr_left fun y _ => by simp only [hl]
  have act : ∀ {a}, (endUseEff { s with I := I } p).Active a ↔ (endUseEff s p).Active a := by
    intro a; unfold S3.Active; rw [hA]
  have acc : ∀ {j}, EndUseAccessOK s p j → EndUseAccessOK { s with I := I } p j := by
    intro j h
    unfold EndUseAccessOK at h ⊢
    simp only [el, hl]; exact h
  obtain ⟨a, ha, hx, hall⟩ := h.right
  obtain ⟨g, hg, ⟨hg₁, hg₂, hg₃⟩, hj⟩ := h.access
  exact {
    usable := us.2 h.usable
    right := ⟨a, ha, exercisable_init I hx, hall⟩
    access := ⟨g, hg, ⟨hg₁, exercisable_init I hg₂, hg₃⟩, fun j hj' => (hj j hj').imp id acc⟩
    keptDesc := fun a ha j hj h₁ h₂ h₃ => fun h₄ => h.keptDesc a ha j hj h₁ (fun h => h₂ (act.2 h)) h₃ (act.1 h₄)
    anchors := fun q hq hu x hx => by
      have := h.anchors q hq (ue.1 hu) x hx
      unfold EndUseAnchorOK at this ⊢
      simp only [hl]; exact this
    notPinned := fun l hl' he => h.notPinned l hl' (el.1 he) }

/-- The preconditions of O12 do not read the initialization of the leaves: `reset` prescribes one end, with the
same legality for the kernel in every represented state (S1 §69; B3.3.1). -/
theorem endUsePre_uniform {k : K} {s : S3} {I : Nat → InitSt} {p : Nat} :
    EndUsePre k { s with I := I } p ↔ EndUsePre k s p :=
  ⟨fun h => endUsePre_init (s := { s with I := I }) s.I h, endUsePre_init I⟩

/-- After an O12 no leaf of its place is `Init`, whatever its state before: this is what an O4 requires of its
destination (S1 §63.3, §69; B3.3.2, step 5). -/
theorem endV_empties {st : Shared} {c p l : Nat} {o : Obs} (h : l ∈ footprint st.S.P p) :
    (effect c (.endV p : Demand Θ) o st).S.I l = .uninit := by
  show (if l ∈ footprint st.S.P p then InitSt.uninit else _) = _
  simp [h]

end Ern.ControlFlow
