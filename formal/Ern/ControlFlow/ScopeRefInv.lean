import Ern.ControlFlow.ScopeRef
import Ern.ControlFlow.ScopeRefKernel
import Ern.ConcurrencyModel.Reachable

/-!
# Structured control on the reference instance: coherence of control and storage

Exploratory formalization of B2.1.1, B2.1.4, B2.1.5, B2.2.2 and B2.8.3 of the control flow design
text, on the reference instance (`refOps`; Spec 2, C2):

* `tstep_kunits`: the unit roots of a continuation change only through the opening of a scope
  and the terminal request of a unit (B2.8.1);
* `RefInv`, `refInv_step`: the invariant of a run of one context;
* `coherence`: at every configuration reached by the steps of `c` alone, `UnitsLive`,
  `UnitsExact`, the stack of `c` and `ProviderOK` (B2.1.1, B2.1.4, B2.2.2);
* `storage_end`: a unit stops being one only through the terminal request of its unit, taken in
  front of the closing of its item (B2.1.5, B2.8.3).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel B2

/-! ## Unit roots of a continuation (B2.8.1) -/

section Kunits

variable {I : OpInterface}

theorem kunits_seq {q : SProg I} {k : List (SKont I)} : kunits (.seq q :: k) = kunits k := rfl

theorem kunits_loop {b : SProg I} {k : List (SKont I)} : kunits (.loop b :: k) = kunits k := rfl

theorem unitsOf_nonunit {kd : AKind} {id : Nat} {l : List (AKind × Nat)}
    (h : ∀ r, kd ≠ .unit r) : unitsOf ((kd, id) :: l) = unitsOf l := by
  cases kd with
  | unit r => exact absurd rfl (h r)
  | root => rfl
  | iter => rfl
  | block _ => rfl

theorem kunits_act {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
    {k : List (SKont I)} : kunits (.act kd acts id bd :: k) = unitsOf ((kd, id) :: itemsOf k) := rfl

theorem kunits_closing {kd : AKind} {rest : List (SProg I)} {res : ARes} {id : Nat}
    {k : List (SKont I)} : kunits (.closing kd rest res id :: k) = unitsOf ((kd, id) :: itemsOf k) :=
  rfl

/-- A control step keeps the unit roots of the continuation (B2.4 to B2.8.1): it opens no unit and
removes none. -/
theorem ctl_kunits {th th' : SThread I} (h : th.ctlStep = some th') :
    kunits th'.kont = kunits th.kont := by
  cases ctlStep_shape h with
  | skip _ => rfl
  | seq _ => rfl
  | ite _ => rfl
  | xfer _ => rfl
  | block _ => rfl
  | loop _ => rfl
  | defer _ hr => exact congrArg unitsOf (register_items _ hr)
  | retSeq _ hk => rw [hk]; rfl
  | retAct _ hk => rw [hk]; rfl
  | retStart _ hk => rw [hk]; rfl
  | retEnd _ hk hnu hres =>
    rw [hk, kunits_closing, unitsOf_nonunit hnu]
    cases hres with
    | doneIter => rfl
    | doneOther _ => rfl
    | brk => rfl
    | next => rfl
    | named => rfl
    | blockHit => rfl
    | blockMiss _ => rfl
    | unit => rfl
  | xferSeq _ hk => rw [hk]; rfl
  | xferAct _ hk _ => rw [hk]; rfl

/-- **The unit roots along a step** (B2.8.1): kept by a control step, an operation and a failure
step; a scope adds the root it creates on top; the terminal request of a unit removes it from the
top. -/
theorem tstep_kunits {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    (h : TStep S c th l th') :
    kunits th'.kont = kunits th.kont ∨
      (∃ a x hd b o w v st, th.focus = .run (.scope a x hd b) ∧ l = .op c a.1 o w ∧
        th' = th.okStep S v st ∧ kunits th'.kont = S.newRoot a.1 st :: kunits th.kont) ∨
      ∃ u res id k o w, th.focus = .ret ∧ th.kont = .closing (.unit u) [] res id :: k ∧
        l = .op c (S.freeReq u).1 o w ∧ th'.kont = k ∧ kunits th.kont = u :: kunits k := by
  cases h with
  | ctl _ hc => exact .inl (ctl_kunits hc)
  | @op r hh o w v st hhd =>
    have hs := sokStep_shape hhd v st
    generalize hth' : th.okStep S v st = th₁ at hs
    cases hs with
    | op _ _ => exact .inl rfl
    | @scope a x hd b hf hr =>
      subst hr
      exact .inr (.inl ⟨a, x, hd, b, o, w, v, st, hf, rfl, hth'.symm, rfl⟩)
    | @free u res id k hf hk hr =>
      subst hr
      exact .inr (.inr ⟨u, res, id, k, o, w, hf, hk, rfl, rfl, by rw [hk]; rfl⟩)
  | fail _ _ =>
    rename_i hd _ _
    cases hd <;> exact .inl rfl

end Kunits

/-! ## Steps of the reference instance (C2) -/

section Ref

variable {ks : KShared} {L : MutexLayout}

/-- The successful step of a kernel request by `c` on the reference instance (C2). -/
theorem ref_kernel_step {op : KernelOp} {c : Nat} {o : RefObs (.kernel op)} {st st' : RefState}
    (h : (refInterface ks L).step (.kernel op) c o st st') :
    ∃ s', opStepC ks.toK op c st.1 (.ok s') ∧ st' = (s', st.2.1, st.2.2) := by
  generalize hl : refLabel (.kernel op) c o = l at h
  cases h with
  | kernel h' => cases hl; exact ⟨_, h', rfl⟩
  all_goals cases hl

/-- The view of a live context after writing back a state with its stack (C2). -/
theorem view_set_eq {s : SC} {c : Nat} {t : S3} (hc : s.Live c) (hF : t.F = (s.view c).F) :
    (s.set t).view c = t := SC.view_set hc hF

/-! ## The invariant of a run of one context -/

/-- The invariant of a run of the context `c` on the reference instance (B2.1.1, B2.1.4, B2.2.2):
its control state satisfies the hygiene forms; its unit roots are pairwise distinct, units in its
view, and every unit of its view is one of them; the contexts are those of the start; `ProviderOK`
holds in its view; the state satisfies the invariants of the reference (`KInvCA`). -/
structure RefInv (slots : List Nat) (pr c : Nat) (C₀ : List Ctx)
    (cfg : SConfig (refInterface ks L)) : Prop where
  thr : ∃ th, cfg.thr c = some th ∧ Forms (HygP slots pr) th ∧ (kunits th.kont).Nodup ∧
    (∀ r ∈ kunits th.kont, IsUnit (cfg.st.1.view c) slots r) ∧
    (∀ u, IsUnit (cfg.st.1.view c) slots u → u ∈ kunits th.kont)
  ctx : cfg.st.1.C = C₀
  pok : ProviderOK (cfg.st.1.view c) pr slots
  kinv : KInvCA cfg.st.1

/-- A unit in a view is a place of the state (§40). -/
theorem IsUnit.lt {s : S3} {slots : List Nat} {u : Nat} (h : IsUnit s slots u) : u < s.P.length :=
  h.2.2.lt

/-- **One step of the context `c` keeps the invariant** (B2.1.1, B2.1.4, B2.1.5, B2.8.1), and a
unit of the view of `c` that stops being one stops through the terminal request of its unit, taken
in front of the closing of its item. -/
theorem refInv_step (auth : Nat) {slots : List Nat} {pr c : Nat} {C₀ : List Ctx}
    (hdd : DDSound ks.toK) {cfg cfg' : SConfig (refInterface ks L)}
    {l : StepLabel (refInterface ks L)} (hI : RefInv slots pr c C₀ cfg)
    (hs : SStep (refOps ks L auth) cfg l cfg') (hl : l.ctx = c) :
    RefInv slots pr c C₀ cfg' ∧
      ∀ u, IsUnit (cfg.st.1.view c) slots u → ¬ IsUnit (cfg'.st.1.view c) slots u →
        ∃ th o w res ι k, cfg.thr c = some th ∧ l = .op c (.kernel (.free u auth)) o w ∧
          th.focus = .ret ∧ th.kont = .closing (.unit u) [] res ι :: k := by
  obtain ⟨⟨th, hth, hF, hnd, hlive, hex⟩, hC, hpo, hk⟩ := hI
  have hF₁ : ∀ {l' th'}, TStep (refOps ks L auth) c th l' th' → Forms (HygP slots pr) th' :=
    fun ht => forms_step (hygP_pred slots pr) hF ht
  cases hs with
  | @ctl _ c' th' th₁ hnt hth' hhd hcs hcfg =>
    simp only [StepLabel.ctx] at hl; subst c'; subst hcfg
    rw [hth] at hth'; cases hth'
    refine ⟨⟨⟨th₁, sget_sset_self hth, hF₁ (.ctl hhd hcs), ?_⟩, hC, hpo, hk⟩,
      fun u hu hu' => absurd hu hu'⟩
    rw [ctl_kunits hcs]; exact ⟨hnd, hlive, hex⟩
  | @fail _ c' th' r hd o hnt hth' hhd hfl hcfg =>
    simp only [StepLabel.ctx] at hl; subst c'; subst hcfg
    rw [hth] at hth'; cases hth'
    refine ⟨⟨⟨_, sget_sset_self hth, hF₁ (.fail o hhd), ?_⟩, hC, hpo, hk⟩,
      fun u hu hu' => absurd hu hu'⟩
    have : (th.failStep hd).kont = th.kont := by cases hd <;> rfl
    rw [this]; exact ⟨hnd, hlive, hex⟩
  | @op _ c' th' r hd o st' w hnt hth' hhd hstep hw hcfg =>
    simp only [StepLabel.ctx] at hl; subst c'; subst hcfg
    rw [hth] at hth'; cases hth'
    have ht : TStep (refOps ks L auth) c th (.op c r o w)
        (th.okStep (refOps ks L auth) ((refInterface ks L).obsVal r o) cfg.st) := .op o w _ _ hhd
    have hthr : (SConfig.mk st' (sset c (th.okStep (refOps ks L auth)
        ((refInterface ks L).obsVal r o) cfg.st) cfg.threads)).thr c =
        some (th.okStep (refOps ks L auth) ((refInterface ks L).obsVal r o) cfg.st) :=
      sget_sset_self hth
    have hFn := hF₁ ht
    have hs := sokStep_shape hhd ((refInterface ks L).obsVal r o) cfg.st
    generalize th.okStep (refOps ks L auth) ((refInterface ks L).obsVal r o) cfg.st = th₁
      at hs hthr hFn
    have hfo := hF.focus
    cases hs with
    | @op req w' x h' hf hr =>
      rw [hf] at hfo
      obtain ⟨⟨hreq, -⟩, -⟩ := hfo
      obtain ⟨op, hop, hhyg⟩ := hreq th.env
      rw [hop] at hr; subst hr
      obtain ⟨s', hops, rfl⟩ := ref_kernel_step hstep
      have hcl := opStepC_live hops
      have hwf := (PreservationAux.view_facts hk hcl).1
      obtain ⟨t, rfl, hcalm⟩ := hygC_calm hwf hpo hhyg hops
      have hV : (cfg.st.1.set t).view c = t := view_set_eq hcl hcalm.frames
      have hiu := calm_isUnit hpo hcalm
      refine ⟨⟨⟨_, hthr, hFn, ?_⟩, hC, ?_, lstep_kInvCA hdd hstep hk⟩, ?_⟩
      · show (kunits th.kont).Nodup ∧ (∀ r ∈ kunits th.kont, IsUnit ((cfg.st.1.set t).view c) slots r) ∧
          ∀ u, IsUnit ((cfg.st.1.set t).view c) slots u → u ∈ kunits th.kont
        rw [hV]
        exact ⟨hnd, fun r hr => (hiu r).2 (hlive r hr), fun u hu => hex u ((hiu u).1 hu)⟩
      · show ProviderOK ((cfg.st.1.set t).view c) pr slots
        rw [hV]; exact calm_providerOK hwf hpo hcalm
      · intro u hu hu'
        exact absurd (by show IsUnit ((cfg.st.1.set t).view c) slots u; rw [hV]; exact (hiu u).2 hu) hu'
    | @scope a x h' b hf hr =>
      rw [hf] at hfo
      obtain ⟨⟨hal, -, -⟩, -⟩ := hfo
      obtain ⟨sl, shape, ha, hsl, -⟩ := hal
      rw [ha] at hr; subst hr
      obtain ⟨s', hops, -⟩ := ref_kernel_step hstep
      have hcl := opStepC_live hops
      have hwf := (PreservationAux.view_facts hk hcl).1
      obtain ⟨hA, hst'⟩ := alloc_step_view hstep
      have hV : st'.1.view c = allocEff (cfg.st.1.view c) sl shape := by
        rw [hst']; exact view_set_eq hcl rfl
      obtain ⟨hold, hnew, hbeyond⟩ := alloc_units hwf hsl hA
      have hnr : (refOps ks L auth).newRoot a.1 cfg.st = (cfg.st.1.view c).P.length := rfl
      have hk' : KInvCA st'.1 := lstep_kInvCA hdd hstep hk
      refine ⟨⟨⟨_, hthr, hFn, ?_⟩, by rw [hst']; exact hC, ?_, hk'⟩, ?_⟩
      · show (_ :: kunits th.kont).Nodup ∧ (∀ r ∈ _ :: kunits th.kont, IsUnit (st'.1.view c) slots r) ∧
          ∀ u, IsUnit (st'.1.view c) slots u → u ∈ _ :: kunits th.kont
        rw [hV, hnr]
        refine ⟨List.nodup_cons.2 ⟨fun hm => Nat.lt_irrefl _ (IsUnit.lt (hlive _ hm)), hnd⟩,
          fun r hr => ?_, fun u hu => ?_⟩
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact hnew
          · exact (hold r (IsUnit.lt (hlive r hr))).2 (hlive r hr)
        · rcases Nat.lt_trichotomy u (cfg.st.1.view c).P.length with hlt | heq | hgt
          · exact List.mem_cons_of_mem _ (hex u ((hold u hlt).1 hu))
          · rw [heq]; exact List.mem_cons_self
          · exact absurd hu (hbeyond u hgt)
      · rw [hV]; exact alloc_providerOK hwf hpo hA
      · intro u hu hu'
        rw [hV] at hu'
        exact absurd ((hold u (IsUnit.lt hu)).2 hu) hu'
    | @free u res id k hf hk' hr =>
      subst hr
      obtain ⟨s', hops, rfl⟩ := ref_kernel_step hstep
      have hcl := opStepC_live hops
      have hwf := (PreservationAux.view_facts hk hcl).1
      obtain ⟨o₃, hR, ho⟩ := (hops : ViewStep (FreeStep ks.toK u auth) c cfg.st.1 (.ok s'))
      cases o₃ with
      | reject => cases ho
      | fail => cases ho
      | ok t =>
      cases ho
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
      have hV : (cfg.st.1.set (freeEff (cfg.st.1.view c) u)).view c = freeEff (cfg.st.1.view c) u :=
        view_set_eq hcl rfl
      have hku : kunits th.kont = u :: kunits k := by rw [hk']; rfl
      have hu : IsUnit (cfg.st.1.view c) slots u := hlive u (by rw [hku]; exact List.mem_cons_self)
      obtain ⟨hnu, hiu⟩ := free_units hpo.slots_frame hu hR
      rw [hku] at hnd
      obtain ⟨hun, hnd'⟩ := List.nodup_cons.1 hnd
      refine ⟨⟨⟨_, hthr, hFn, ?_⟩, hC, ?_, lstep_kInvCA hdd hstep hk⟩, ?_⟩
      · show (kunits k).Nodup ∧
          (∀ r ∈ kunits k, IsUnit ((cfg.st.1.set (freeEff (cfg.st.1.view c) u)).view c) slots r) ∧
          ∀ v, IsUnit ((cfg.st.1.set (freeEff (cfg.st.1.view c) u)).view c) slots v → v ∈ kunits k
        rw [hV]
        refine ⟨hnd', fun r hr => ?_, fun v hv => ?_⟩
        · have hru : r ≠ u := fun e => hun (e ▸ hr)
          exact (hiu r hru).2 (hlive r (by rw [hku]; exact List.mem_cons_of_mem _ hr))
        · have hvu : v ≠ u := fun e => hnu (e ▸ hv)
          have := hex v ((hiu v hvu).1 hv)
          rw [hku] at this
          rcases List.mem_cons.1 this with e | hm
          · exact absurd e hvu
          · exact hm
      · show ProviderOK ((cfg.st.1.set (freeEff (cfg.st.1.view c) u)).view c) pr slots
        rw [hV]; exact free_providerOK hwf hpo hu hR
      · intro v hv hv'
        have hvu : v = u := by
          by_cases e : v = u
          · exact e
          · exact absurd (by
              show IsUnit ((cfg.st.1.set (freeEff (cfg.st.1.view c) u)).view c) slots v
              rw [hV]; exact (hiu v e).2 hv) hv'
        subst hvu
        exact ⟨th, o, w, res, id, k, hth, rfl, hf, hk'⟩

/-- The invariant holds at a start where `c` runs a hygienic program, `ProviderOK` holds in its
view, no place is a unit there and the state satisfies the invariants of the reference. -/
theorem refInv_start {slots : List Nat} {pr c : Nat} {p : SProg (refInterface ks L)}
    {cfg₀ : SConfig (refInterface ks L)} (hth : cfg₀.thr c = some (SThread.start p))
    (hhyg : Hyg slots pr p) (hpo : ProviderOK (cfg₀.st.1.view c) pr slots)
    (hnu : ∀ u, ¬ IsUnit (cfg₀.st.1.view c) slots u) (hk : KInvCA cfg₀.st.1) :
    RefInv slots pr c cfg₀.st.1.C cfg₀ :=
  ⟨⟨_, hth, forms_start (P := HygP slots pr) hhyg, List.nodup_nil, fun _ hr => (by cases hr),
    fun u hu => absurd hu (hnu u)⟩, rfl, hpo, hk⟩

/-- The invariant along a run of the steps of `c` alone. -/
theorem refInv_run (auth : Nat) {slots : List Nat} {pr c : Nat} {C₀ : List Ctx}
    (hdd : DDSound ks.toK) :
    ∀ {cfg cfg' : SConfig (refInterface ks L)}
      {tr : List (StepLabel (refInterface ks L) × SConfig (refInterface ks L))},
      SRun (refOps ks L auth) cfg tr cfg' → (∀ x ∈ tr, x.1.ctx = c) →
      RefInv slots pr c C₀ cfg → RefInv slots pr c C₀ cfg'
  | _, _, _, .nil, _, hI => hI
  | _, _, _, .cons hs hr, hsolo, hI =>
    refInv_run auth hdd hr (fun x hx => hsolo x (List.mem_cons_of_mem _ hx))
      (refInv_step auth hdd hI hs (hsolo _ List.mem_cons_self)).1

/-- **Coherence of control and storage** (B2.1.1, B2.1.4, B2.2.2). On the reference instance, let
the context `c` start a program hygienic for the provider `pr` and the `slots`, with `ProviderOK`
in its view and no unit there, from a state that satisfies the invariants of the reference
(`KInvCA`), under a contract whose declared disjointness is sound. At every configuration reached
by steps of `c` alone: the unit roots of `c` are pairwise distinct units of its view
(`UnitsLive`), every unit of its view is one of them (`UnitsExact`), the stack of `c` is the one of
the start, and `ProviderOK` holds in its view. -/
theorem coherence (auth : Nat) {slots : List Nat} {pr c : Nat} {p : SProg (refInterface ks L)}
    {cfg₀ cfg : SConfig (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × SConfig (refInterface ks L))}
    (hdd : DDSound ks.toK) (hk : KInvCA cfg₀.st.1)
    (hth : cfg₀.thr c = some (SThread.start p)) (hhyg : Hyg slots pr p)
    (hpo : ProviderOK (cfg₀.st.1.view c) pr slots)
    (hnu : ∀ u, ¬ IsUnit (cfg₀.st.1.view c) slots u)
    (hr : SRun (refOps ks L auth) cfg₀ tr cfg) (hsolo : ∀ x ∈ tr, x.1.ctx = c) :
    UnitsLive slots cfg c ∧ UnitsExact slots cfg c ∧ cfg.st.1.stk c = cfg₀.st.1.stk c ∧
      ProviderOK (cfg.st.1.view c) pr slots := by
  obtain ⟨⟨th, hth', -, hnd, hlive, hex⟩, hC, hpo', -⟩ :=
    refInv_run auth hdd hr hsolo (refInv_start hth hhyg hpo hnu hk)
  refine ⟨fun th₁ h₁ => ?_, fun th₁ h₁ => ?_, by unfold SC.stk; rw [hC], hpo'⟩
  · rw [hth'] at h₁; cases h₁; exact ⟨hnd, hlive⟩
  · rw [hth'] at h₁; cases h₁; exact hex

/-- **End of storage by the terminal request only** (B2.1.5, B2.8.3, `StorageEnded`). Under the
hypotheses of `coherence`, at a configuration reached by steps of `c` alone, if a place is a unit
in the view of `c` before a step of `c` and no longer after it, that step is the operation step of
`c` on `free u auth`, taken in front of the closing of the item of `u` with no action left. -/
theorem storage_end (auth : Nat) {slots : List Nat} {pr c : Nat} {p : SProg (refInterface ks L)}
    {cfg₀ cfg cfg' : SConfig (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × SConfig (refInterface ks L))}
    {l : StepLabel (refInterface ks L)}
    (hdd : DDSound ks.toK) (hk : KInvCA cfg₀.st.1)
    (hth : cfg₀.thr c = some (SThread.start p)) (hhyg : Hyg slots pr p)
    (hpo : ProviderOK (cfg₀.st.1.view c) pr slots)
    (hnu : ∀ u, ¬ IsUnit (cfg₀.st.1.view c) slots u)
    (hr : SRun (refOps ks L auth) cfg₀ tr cfg) (hsolo : ∀ x ∈ tr, x.1.ctx = c)
    (hs : SStep (refOps ks L auth) cfg l cfg') (hl : l.ctx = c) {u : Nat}
    (hu : IsUnit (cfg.st.1.view c) slots u) (hu' : ¬ IsUnit (cfg'.st.1.view c) slots u) :
    ∃ th o w res ι k, cfg.thr c = some th ∧ l = .op c (.kernel (.free u auth)) o w ∧
      th.focus = .ret ∧ th.kont = .closing (.unit u) [] res ι :: k :=
  (refInv_step auth hdd (refInv_run auth hdd hr hsolo (refInv_start hth hhyg hpo hnu hk)) hs hl).2
    u hu hu'

end Ref

end Ern.ControlFlow
