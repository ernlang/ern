import Ern.ControlFlow.EvalOrder
import Ern.ControlFlow.ObsExec
import Ern.ControlFlow.SafeInstance

/-!
# Ordered evaluation on the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, section B1.5 (P23) and
section B1.1.7. The design text is not normative; the frozen specifications prevail.

* `seqList_po`: under a correspondence of the projection of a run with an event graph, the step
  events of the operation steps attributed to an operand of a list are before, for `po`, those
  of the operation steps attributed to a later operand (C28).
* `noReuse_obs`, `noReuse_safe`: on the instance and on the safe instance no created context
  takes the identity of an existing context: the premise `NoReuse` of the attribution holds along
  every run.
* `obs_erun_det`, `safe_erun_det`: at a fixed schedule and fixed observations, the trace and the
  configuration reached are determined, on the instance with observed leaves and on the safe
  instance.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- An operation step attributed to an operand has, at the same index of the projection of the
trace, a label whose requester is the context. -/
theorem opAttrib_label {c n : Nat} :
    ∀ (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D)))
      (m : Option Nat) (a i : Nat), (opAttrib c n m tr)[a]? = some (some i) →
      ∃ lbl, (oprojLabels tr)[a]? = some lbl ∧ lbl.requester = c
  | [], _, _, _, h => by simp [opAttrib] at h
  | (.ctl _, _) :: tr, _, a, i, h => opAttrib_label tr _ a i h
  | (.fail _ _ _, _) :: tr, _, a, i, h => opAttrib_label tr _ a i h
  | (.op d r o w, cfg) :: tr, m, a, i, h => by
    cases a with
    | zero =>
      refine ⟨eLabel r d o.1, rfl, ?_⟩
      have h' : (if d = c then m else none) = some i := Option.some.inj h
      split at h'
      · next hd => rw [← hd]; exact refLabel_requester _ d _
      · cases h'
    | succ a =>
      have h' : (opAttrib c n (nextPos c n m (.op d r o w, cfg)) tr)[a]? = some (some i) := by
        simpa [opAttrib] using h
      obtain ⟨lbl, hl, hr⟩ := opAttrib_label tr _ a i h'
      exact ⟨lbl, by simpa [oprojLabels, oLabelOf] using hl, hr⟩

/-- **Order of the step events of the operands for `po`** (B1.5, P23; C28). In a run of the
instance whose projection corresponds to an event graph, the step event of an operation step
attributed to an operand of a list is before, for `po`, the step event of an operation step
attributed to a later operand. -/
theorem seqList_po {E U V S : Type} {G : Events.Graph E Nat U V S}
    {σ : Nat → SC × SyncReg × ArenaReg} {ρ : StepEvents E}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hcor : Corresponds G σ (oprojLabels tr) ρ) {c n a b i j : Nat} {m : Option Nat}
    (ha : (opAttrib c n m tr)[a]? = some (some i)) (hb : (opAttrib c n m tr)[b]? = some (some j))
    (hij : i < j) {ea eb : E} (hea : ρ.ev a = some ea) (heb : ρ.ev b = some eb) :
    G.po ea eb := by
  obtain ⟨la, hla, hra⟩ := opAttrib_label tr m a i ha
  obtain ⟨lb, hlb, hrb⟩ := opAttrib_label tr m b j hb
  obtain ⟨ha', ea'⟩ := List.getElem?_eq_some_iff.1 hla
  obtain ⟨hb', eb'⟩ := List.getElem?_eq_some_iff.1 hlb
  exact hcor.po a b ha' hb' ea eb (opAttrib_order ha hb hij) (by rw [ea', eb', hra, hrb]) hea heb

/-! ## The identities of the created contexts (C4) -/

/-- A step of the instance does not shorten the context list (C4). -/
theorem estep_ctxs_le {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {cfg cfg' : Config (obsInterface ks L K T D)}
    {l : StepLabel (obsInterface ks L K T D)} (h : EStep P R cfg l cfg') :
    cfg.st.1.1.C.length ≤ cfg'.st.1.1.C.length := by
  cases l with
  | op c r o w =>
    have hl : LStep ks L (eLabel r c o.1) cfg.st.1 cfg'.st.1 := h.op_state.2.1
    obtain ⟨-, hlen, -, -, -, hcreate⟩ := lstep_stk hl
    by_cases hk : labelKind (eLabel r c o.1) = .create
    · rw [(hcreate hk).1]
      exact Nat.le_succ _
    · rw [hlen hk]
      exact Nat.le_refl _
  | ctl c => rw [estep_ctl_state h (fun h => h)]; exact Nat.le_refl _
  | fail c r o => rw [estep_ctl_state h (fun h => h)]; exact Nat.le_refl _

/-- **C4**: on the instance, the identity of a created context is the length of the context
list. Along every run, no created context takes the identity of a context of the context list of
the first state: the premise `NoReuse` of the attribution holds. -/
theorem noReuse_obs {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hrun : ERun P R pol cfg tr cfg') {c : Nat} :
    c < cfg.st.1.1.C.length → NoReuse c cfg.st tr := by
  induction hrun with
  | nil => exact fun _ => trivial
  | cons hst _ ih =>
    exact fun hc => ⟨fun _ _ _ _ _ _ => Nat.ne_of_gt hc,
      ih (Nat.lt_of_lt_of_le hc (estep_ctxs_le hst.2))⟩

/-- The initial context is a context of the context list of the initial state (Spec 1 §47;
C3). -/
theorem obsInit_ctx (statics : Statics) (V₀ : VStore) (p : Prog (obsInterface ks L K T D)) :
    0 < (obsInit ks L K T D statics V₀ p).st.1.1.C.length :=
  Nat.zero_lt_one

/-- **B1.1.7; B1.5, P23**, on the instance with observed leaves: at a fixed schedule and fixed
observations, the trace and the configuration reached are determined. -/
theorem obs_erun_det {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg₁ cfg₂ : Config (obsInterface ks L K T D)}
    {tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {ms : List (Move (obsInterface ks L K T D))} (h₁ : ERun P R pol cfg tr₁ cfg₁)
    (h₂ : ERun P R pol cfg tr₂ cfg₂) (f₁ : Follows ms tr₁) (f₂ : Follows ms tr₂) :
    tr₁ = tr₂ ∧ cfg₁ = cfg₂ :=
  erun_det (obsInterface_stepFunctional ks L K T D) h₁ h₂ f₁ f₂

section Safe

variable {pm : ProviderMeta} [DecidablePred ks.toK.SharedMutable]

/-- **B1.1.7; B1.5, P23**, on the safe instance: at a fixed schedule and fixed observations,
the trace and the configuration reached are determined. -/
theorem safe_erun_det {P : RealParams (safeInterface pm ks L K T D)}
    {R : ResultFn (safeInterface pm ks L K T D)} {pol : TrapPolicy}
    {cfg cfg₁ cfg₂ : Config (safeInterface pm ks L K T D)}
    {tr₁ tr₂ : List (StepLabel (safeInterface pm ks L K T D) ×
      Config (safeInterface pm ks L K T D))}
    {ms : List (Move (safeInterface pm ks L K T D))} (h₁ : ERun P R pol cfg tr₁ cfg₁)
    (h₂ : ERun P R pol cfg tr₂ cfg₂) (f₁ : Follows ms tr₁) (f₂ : Follows ms tr₂) :
    tr₁ = tr₂ ∧ cfg₁ = cfg₂ :=
  erun_det (safeInterface_stepFunctional pm ks L K T D) h₁ h₂ f₁ f₂

/-- A step of the safe instance does not shorten the context list (C4). -/
theorem safe_estep_ctxs_le {P : RealParams (safeInterface pm ks L K T D)}
    {R : ResultFn (safeInterface pm ks L K T D)} {cfg cfg' : Config (safeInterface pm ks L K T D)}
    {l : StepLabel (safeInterface pm ks L K T D)} (h : EStep P R cfg l cfg') :
    cfg.st.1.1.C.length ≤ cfg'.st.1.1.C.length := by
  cases l with
  | op c r o w =>
    have hl : LStep ks L (eLabel r c o.1) cfg.st.1 cfg'.st.1 := h.op_state.1.2.1
    obtain ⟨-, hlen, -, -, -, hcreate⟩ := lstep_stk hl
    by_cases hk : labelKind (eLabel r c o.1) = .create
    · rw [(hcreate hk).1]
      exact Nat.le_succ _
    · rw [hlen hk]
      exact Nat.le_refl _
  | ctl c => rw [estep_ctl_state h (fun h => h)]; exact Nat.le_refl _
  | fail c r o => rw [estep_ctl_state h (fun h => h)]; exact Nat.le_refl _

/-- **C4**, on the safe instance: along every run, no created context takes the identity of a
context of the context list of the first state: the premise `NoReuse` of the attribution
holds. -/
theorem noReuse_safe {P : RealParams (safeInterface pm ks L K T D)}
    {R : ResultFn (safeInterface pm ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (safeInterface pm ks L K T D)}
    {tr : List (StepLabel (safeInterface pm ks L K T D) ×
      Config (safeInterface pm ks L K T D))}
    (hrun : ERun P R pol cfg tr cfg') {c : Nat} :
    c < cfg.st.1.1.C.length → NoReuse c cfg.st tr := by
  induction hrun with
  | nil => exact fun _ => trivial
  | cons hst _ ih =>
    exact fun hc => ⟨fun _ _ _ _ _ _ => Nat.ne_of_gt hc,
      ih (Nat.lt_of_lt_of_le hc (safe_estep_ctxs_le hst.2))⟩

end Safe

end Ern.ControlFlow
