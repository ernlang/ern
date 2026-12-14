import Ern.ControlFlow.ScopeRefCap

/-!
# Structured control on the reference instance: assembly

The statements on the reference instance of the structured machine of the control flow design
text (B2.1.1, B2.1.4, B2.1.5, B2.8.1, B2.8.3), assembled for one execution of the context `c`
alone, under the capacity contract.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel B2

variable {I : OpInterface}

/-- An operation step is a step of the interface (B2.8.1). -/
theorem sstep_op_step {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {r : I.Req} {o : I.Obs r}
    {w : Nat} (h : SStep S cfg (.op c r o w) cfg') : I.step r c o cfg.st cfg'.st := by
  cases h with
  | op _ _ _ hstep _ hcfg => subst hcfg; exact hstep

/-- A control step leaves the state of the interface unchanged (B2.8.1). -/
theorem sstep_ctl_st {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat}
    (h : SStep S cfg (.ctl c) cfg') : cfg'.st = cfg.st := by
  cases h with
  | ctl _ _ _ _ hcfg => subst hcfg; rfl

/-- A finished control state runs nothing and has an empty continuation (B2.8.1). -/
theorem head_finished {S : ScopeOps I} {th : SThread I} (h : th.head S = .finished) :
    th.focus = .ret ∧ th.kont = [] := by
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases trapped with
  | true => cases h
  | false =>
  cases focus with
  | run p =>
    cases p <;> simp [SThread.head] at h
  | ret =>
    cases kont with
    | nil => exact ⟨rfl, rfl⟩
    | cons x k =>
      cases x with
      | seq _ => cases h
      | loop _ => cases h
      | act _ _ _ _ => cases h
      | closing kd rest res id =>
        cases kd <;> cases rest <;> simp [SThread.head] at h
  | xfer t cls =>
    cases kont with
    | nil => cases h
    | cons x k =>
      cases x with
      | seq _ => cases h
      | loop _ => cases h
      | act kd _ _ _ => cases kd <;> cases h
      | closing _ _ _ _ => cases h

/-- **Assembly on the reference instance** (B2.1.1, B2.1.4, B2.1.5, B2.8.1, B2.8.3). On the
reference instance under the capacity contract `capKS base slots cap`, let the context `c` start a
program whose deferred actions are at the level of the statements of an activation, hygienic for
the provider `pr` and the `slots`, of demand `apeak` within `cap`, with `ProviderOK` in its view and
no unit there, from a state that satisfies the invariants of the reference (`KInvCA`), under a sound
declared disjointness. At every configuration reached by steps of `c` alone:

* (a) `UnitsLive` and `UnitsExact`;
* (b) no allocation request in front of `c` is of class `fail`;
* (c) a unit that stops being one at a further step of `c` stops by the operation of `c` on the
  terminal request of that unit, in front of its closing item, and the postcondition of the closing
  (`ClosePost`) holds for that step;
* (d) if `c` has finished, no place is a unit and the load is zero;
* (e) every control step leaves the state of the reference unchanged. -/
theorem assembly (auth : Nat) {base : KShared} {L : MutexLayout} {slots : List Nat}
    {pr c cap : Nat} {p : SProg (refInterface (capKS base slots cap) L)}
    {cfg₀ cfg : SConfig (refInterface (capKS base slots cap) L)}
    {tr : List (StepLabel (refInterface (capKS base slots cap) L) ×
      SConfig (refInterface (capKS base slots cap) L))}
    (hdd : DDSound base.toK) (hk : KInvCA cfg₀.st.1)
    (hth : cfg₀.thr c = some (SThread.start p)) (hdt : p.deferTop = true)
    (hhyg : Hyg slots pr p) (hpo : ProviderOK (cfg₀.st.1.view c) pr slots)
    (hnu : ∀ u, ¬ IsUnit (cfg₀.st.1.view c) slots u) (hcap : p.apeak refUsize ≤ cap)
    (hr : SRun (refOps (capKS base slots cap) L auth) cfg₀ tr cfg)
    (hsolo : ∀ x ∈ tr, x.1.ctx = c) :
    (UnitsLive slots cfg c ∧ UnitsExact slots cfg c) ∧
    (∀ th, cfg.thr c = some th → ∀ r h,
      th.head (refOps (capKS base slots cap) L auth) = .req r h →
      ∀ pr' sl shape, r = .kernel (.alloc pr' sl shape) →
        ∀ o, ¬ (refInterface (capKS base slots cap) L).fail r c o cfg.st) ∧
    (∀ {l cfg'}, SStep (refOps (capKS base slots cap) L auth) cfg l cfg' → l.ctx = c → ∀ u,
      IsUnit (cfg.st.1.view c) slots u → ¬ IsUnit (cfg'.st.1.view c) slots u →
      ∃ th o w res ι k, cfg.thr c = some th ∧
        l = .op c (.kernel (.free u auth)) o w ∧ th.focus = .ret ∧
        th.kont = .closing (.unit u) [] res ι :: k ∧
        ClosePost (capKS base slots cap) L u c cfg.st cfg'.st) ∧
    (∀ th, cfg.thr c = some th → th.head (refOps (capKS base slots cap) L auth) = .finished →
      (∀ u, ¬ IsUnit (cfg.st.1.view c) slots u) ∧ load (cfg.st.1.view c) slots = 0) ∧
    (∀ {d cfg'}, SStep (refOps (capKS base slots cap) L auth) cfg (.ctl d) cfg' →
      cfg'.st = cfg.st) := by
  have hdd' : DDSound (capKS base slots cap).toK := hdd
  have hI := refInv_run auth hdd' hr hsolo (refInv_start hth hhyg hpo hnu hk)
  obtain ⟨⟨th₁, h₁, hF, hnd, hlive, hex⟩, -, -, -⟩ := hI
  obtain ⟨hco₁, hco₂, -, -⟩ := coherence auth hdd' hk hth hhyg hpo hnu hr hsolo
  refine ⟨⟨hco₁, hco₂⟩, fun th hth' r h hh pr' sl shape hra o => ?_, fun hs hl u hu hu' => ?_,
    fun th hth' hfin => ?_, fun hs => sstep_ctl_st hs⟩
  · -- (b): the request is that of an operation, of a scope or the terminal request of a unit
    rw [h₁] at hth'; cases hth'
    cases h with
    | none =>
      -- the terminal request of a unit is a `free`
      obtain ⟨focus, kont, env, trapped, fresh⟩ := th₁
      cases trapped with
      | true => cases hh
      | false =>
      cases focus with
      | run q => cases q <;> cases hh
      | ret =>
        cases kont with
        | nil => cases hh
        | cons x k =>
          cases x with
          | seq _ => cases hh
          | loop _ => cases hh
          | act _ _ _ _ => cases hh
          | closing kd rest _ _ =>
            cases kd <;> cases rest <;> cases hh <;> cases hra
      | xfer t cls =>
        cases kont with
        | nil => cases hh
        | cons x k =>
          cases x with
          | seq _ => cases hh
          | loop _ => cases hh
          | closing _ _ _ _ => cases hh
          | act kd _ _ _ => cases kd <;> cases hh
    | some h' =>
      rcases (head_handler hh).2 with ⟨req, w, x, hf, hreq⟩ | ⟨a, x, b, hf, hreq⟩
      · -- an operation is hygienic, hence not an allocation
        have hfo := hF.focus
        rw [hf] at hfo
        obtain ⟨op, hop, hhy⟩ := hfo.1.1 th₁.env
        rw [← hreq, hra] at hop
        cases hop
        exact hhy.elim
      · subst hreq
        exact (capacity auth hdd hk hth hdt hhyg hpo hnu hcap hr hsolo h₁ hf).2 o
  · -- (c): the end of a unit is the terminal request, with its postcondition
    obtain ⟨th, o, w, res, ι, k, hth', rfl, hf, hk'⟩ :=
      storage_end auth hdd' hk hth hhyg hpo hnu hr hsolo hs hl hu hu'
    exact ⟨th, o, w, res, ι, k, hth', rfl, hf, hk', close_post (sstep_op_step hs)⟩
  · -- (d): a finished context has no unit
    rw [h₁] at hth'; cases hth'
    have hkn := (head_finished hfin).2
    refine ⟨fun u hu => ?_, ?_⟩
    · have := hex u hu
      rw [hkn] at this
      cases this
    · rw [load_usum hnd hlive hex, hkn]
      rfl

end Ern.ControlFlow
