import Ern.ControlFlow.ScopeExec
import Ern.ConcurrencyModel.SafeTrace

/-!
# Scopes and concurrency: dependencies across contexts and non-superposition

The concurrent guarantee on `depend` of B2.8.4 of the control flow design text and the
non-superposition argument of B2.1.2, on the concurrency model: the scope of `depend` across
contexts (Spec 1 §64 re-indexed; C2, C3), the candidate availability predicate of an anchor and the
guarantee on a trace, the executor of the reference extended with `depend`, and the
non-superposition of two conflicting accesses under `LifetimeOrdered` and the correspondence
premises (C27, C30, C50, C51).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The scope of `depend` across contexts (Spec 1 §64; C2, C3) -/

/-- **The conditions of a successful `depend`** (Spec 1 §64.2, §64.3 re-indexed; C2, C3; B2.8.4).
A successful `depend q x` by `c` gives that `x` is active in the view of `c` and that the frame of
the holder of the effective anchor of `x` is an `ancestorC` of the frame of `q`. The preconditions
are the four conjuncts of `DependPreC`; none of them asks that `x` be exercisable by `c`. -/
theorem depend_ok {k : K} {c q x : Nat} {s s' : SC} (h : opStepC k (.depend q x) c s (.ok s')) :
    (s.view c).Active x ∧ EffAnchorOKC s x ((s.view c).pframe q) := by
  obtain ⟨hp, -⟩ := Guarded.ok_iff.1 h
  exact ⟨hp.anchorActive, hp.anchorOrder⟩

/-- **A `depend` whose anchor is not ordered is rejected** (Spec 1 §64.3 re-indexed; C2, C3;
B2.8.4). If the frame of the holder of the effective anchor of `x` is not an `ancestorC` of the
frame of `q`, every outcome of `depend q x` by `c` is `reject`. -/
theorem depend_reject {k : K} {c q x : Nat} {s : SC} {o : Outcome3 SC}
    (hna : ∀ z g f, s.A[s.flat.effAnchor x]? = some z → s.flat.hframe z.holder = some g →
      (s.view c).pframe q = some f → ¬ s.ancestorC g f)
    (h : opStepC k (.depend q x) c s o) : o = .reject := by
  have hn : ¬ EffAnchorOKC s x ((s.view c).pframe q) := by
    intro he
    unfold EffAnchorOKC at he
    cases hz : s.A[s.flat.effAnchor x]? with
    | none => simp only [OptP, hz] at he
    | some z =>
      cases hg : s.flat.hframe z.holder with
      | none => simp only [OptP, hz, hg] at he
      | some g =>
        cases hf : (s.view c).pframe q with
        | none => simp only [OptP, hz, hg, hf] at he
        | some f =>
          simp only [OptP, hz, hg, hf] at he
          exact hna z g f hz hg hf he
  cases h with
  | ok hp => exact (hn hp.anchorOrder).elim
  | reject _ => rfl

/-! ## Availability of an anchor (B2.8.4) -/

/-- The holder of an authority is a frame of the stack of `c` or a place whose frame is a frame
of that stack (B2.8.4). -/
def HeldByCtx (s : SC) (c : Nat) (z : Authority) : Prop :=
  match z.holder with
  | .frame f => f ∈ s.stk c
  | .place p => OptP (s.flat.pframe p) (· ∈ s.stk c) False

/-- Decidability of `HeldByCtx`. -/
instance (s : SC) (c : Nat) (z : Authority) : Decidable (HeldByCtx s c z) := by
  unfold HeldByCtx; split <;> infer_instance

/-- **Availability of an authority to a context** (B2.8.4, candidate predicate): the authority
`x`, or an authority of its origin chain, is held by a frame of the stack of `c` or by a place
whose frame is a frame of that stack. The exact predicate is left open by B2.8.4. -/
def Avail (s : SC) (c x : Nat) : Prop :=
  ∃ y ∈ x :: s.flat.ancs x, OptP (s.A[y]?) (HeldByCtx s c) False

/-- Decidability of `Avail`. -/
instance (s : SC) (c x : Nat) : Decidable (Avail s c x) := by
  unfold Avail; infer_instance

/-- The guarantee on `depend` along a trace (B2.8.4, candidate): every step `depend q x` of a
context `c`, from the state `σ i` before it, takes an anchor available to `c`. -/
def DepGuar (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) : Prop :=
  ∀ i (h : i < lbls.length) c q x, lbls[i] = .kernel c (.depend q x) → Avail (σ i).1 c x

/-! ## The executor of the reference with `depend` -/

section Exec

variable (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  [DecidablePred ks.toK.Deallocable] [∀ p a, Decidable (ks.toK.FreeCompat p a)]

/-- The successful step of a request of the reference, `depend` included (Spec 1 §64; C2). -/
def refStepD? : (r : RefReq) → Nat → RefObs r → RefState → Option RefState
  | .kernel (.depend q x), c, _, st =>
    if DependPreC st.1 c q x then some (dependEffC st.1 c q x, st.2.1, st.2.2) else none
  | r, c, o, st => refStepB? ks L r c o st

/-- **A computed step is a step** of the reference (C2). -/
theorem refStepD?_sound {r : RefReq} {c : Nat} {o : RefObs r} {st st' : RefState}
    (h : refStepD? ks L r c o st = some st') : LStep ks L (refLabel r c o) st st' := by
  unfold refStepD? at h
  split at h
  · split at h
    · rename_i hp
      cases h
      exact .kernel (Guarded.ok hp)
    · cases h
  · exact refStepB?_sound ks L h

end Exec

/-! ## Non-superposition (B2.1.2; C27, C30, C50, C51) -/

section NonSuperposition

variable {E U V S : Type} {G : Events.Graph E Nat U V S} {lbls : List Label} {K : StepEvents E}

/-- **Non-superposition of two conflicting accesses** (B2.1.2; C27, C30, C50, C51). Let a graph
satisfy `HbIrrefl`, `LifetimeOrdered`, `CorrQ2` and `CorrQ3`, and let the steps `i` and `j` have the
conflicting access events `a` and `d`, with no leaf accessed by both steps in the sense of
`StepAccess`. Then (a) their storage identities differ; (b) an end-validity event of one identity
is `hb`-before a begin-validity event of the other; (c) it is false that every begin-validity event
of the identity of `d` is `hb`-before `a` and every begin-validity event of the identity of `a` is
`hb`-before `d`. -/
theorem non_superposition {ks : KShared} {L : MutexLayout} {R : CtlOrders}
    {σ : Nat → SC × SyncReg × ArenaReg} (D : AccessData G lbls K) (hirr : G.HbIrrefl)
    (hlo : LifetimeOrdered G D) (hq2 : CorrQ2 ks L R σ lbls G K D) (hq3 : CorrQ3 D)
    {i j : Nat} {a d : E} (hi : K.ev i = some a) (hj : K.ev j = some d) (ha : G.IsAcc a)
    (hd : G.IsAcc d) (hc : G.Conflict a d)
    (hno : ¬ ∃ x y, StepAccess ks L R σ lbls i x ∧ StepAccess ks L R σ lbls j y ∧
      x.leaf = y.leaf) :
    D.sid a ≠ D.sid d ∧
    ((∃ v w, G.EndOf v (D.sid a) ∧ G.BeginOf w (D.sid d) ∧ G.HB v w) ∨
      (∃ v w, G.EndOf v (D.sid d) ∧ G.BeginOf w (D.sid a) ∧ G.HB v w)) ∧
    ¬ ((∀ w, G.BeginOf w (D.sid d) → G.HB w a) ∧ (∀ w, G.BeginOf w (D.sid a) → G.HB w d)) := by
  have hne : D.sid a ≠ D.sid d := fun he => by
    obtain ⟨x, y, hx, hy, hl, -, -⟩ := hq2 i j a d hi hj hc he
    exact hno ⟨x, y, hx, hy, hl⟩
  have hb := hq3 a d hc hne
  refine ⟨hne, hb, fun ⟨h₁, h₂⟩ => ?_⟩
  rcases hb with ⟨v, w, hv, hw, hvw⟩ | ⟨v, w, hv, hw, hvw⟩
  · exact hirr a ((hlo.before_end a v ha hv).trans (hvw.trans (h₁ w hw)))
  · exact hirr d ((hlo.before_end d v hd hv).trans (hvw.trans (h₂ w hw)))

end NonSuperposition

end Ern.ControlFlow
