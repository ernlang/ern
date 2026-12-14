import Ern.ControlFlow.ScopeCap
import Ern.ControlFlow.ScopeRefClose

/-!
# Structured control on the reference instance: capacity

Exploratory formalization of the capacity rule of B2.1.4 of the control flow design text on the
reference instance, under the capacity contract `capK` (Spec 1 §71; Spec 2, C2):

* `alloc_sizes`: an allocation keeps the size of the former places and gives its root the length
  of the shape (§71);
* `load_usum`: when the units of the view of a context are exactly its unit roots, the load is the
  sum of their sizes (B2.1.4);
* `capacity`: in front of the allocation request of a scope, `K.Satisfiable` holds in the view of
  the context, so the request is never of class `fail`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel B2

/-! ## Sizes (§40, §71) -/

/-- **Sizes across an allocation** (§71, `ok` effect; B2.1.4): the former places keep their size;
the new root has the length of the shape as size. -/
theorem alloc_sizes {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3}
    (h : AllocStep k pr ow ls s (.ok s')) :
    (∀ u, u < s.P.length → size s' u = size s u) ∧ size s' s.P.length = ls.length := by
  have hf := alloc_ok_facts h
  cases h with
  | ok hst _ =>
  have hlen : (allocEff s ow ls).P.length = s.P.length + ls.length := hf.2.1
  have hP : (allocEff s ow ls).P = allocP s ow ls := rfl
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [size_eq, size_eq, hlen, sum_range_add]
    have h2 : ((List.range ls.length).map fun i =>
        if partOf (allocEff s ow ls).P (s.P.length + i) u then 1 else 0).sum = 0 := by
      rw [sum_range_congr (g := fun _ => 0) fun i _ => ?_, sum_range_zero]
      have : ¬ partOf (allocEff s ow ls).P (s.P.length + i) u := by
        rintro ⟨-, h | h⟩
        · omega
        · have := Alloc.chain_ge hst.shapeOK (s.P.length + i + 1) (s.P.length + i)
            (Nat.lt_succ_self _) (Nat.le_add_right _ _) u h
          omega
      simp only [this, ↓reduceIte]
    rw [h2, Nat.add_zero]
    exact sum_range_congr fun q hq => by
      simp only [hP, Alloc.partOf_old hq]
  · rw [size_eq, hlen, sum_range_add]
    have h1 : ((List.range s.P.length).map fun q =>
        if partOf (allocEff s ow ls).P q s.P.length then 1 else 0).sum = 0 := by
      rw [sum_range_congr (g := fun _ => 0) fun q hq => ?_, sum_range_zero]
      have : ¬ partOf (allocEff s ow ls).P q s.P.length := by
        rintro ⟨-, h | h⟩
        · omega
        · have := chain_lt h; omega
      simp only [this, ↓reduceIte]
    have h2 : ((List.range ls.length).map fun i =>
        if partOf (allocEff s ow ls).P (s.P.length + i) s.P.length then 1 else 0).sum =
        ls.length := by
      rw [sum_range_congr (g := fun _ => 1) fun i hi => ?_, sum_range_one]
      have := alloc_new_partOf_root hst (s.P.length + i + 1) (s.P.length + i)
        (Nat.lt_succ_self _) (Nat.le_add_right _ _) (by omega)
      simp only [hP, this, ↓reduceIte]
    rw [h1, h2, Nat.zero_add]

/-! ## The load as the sum of the unit roots (B2.1.4) -/

/-- A sum over a range of the summands of the members of a list without duplicates, all in the
range, is the sum over the list. -/
theorem sum_range_mem {n : Nat} {f : Nat → Nat} :
    ∀ {l : List Nat}, l.Nodup → (∀ x ∈ l, x < n) →
      ((List.range n).map fun v => if v ∈ l then f v else 0).sum = (l.map f).sum
  | [], _, _ => by
    simp only [List.not_mem_nil, ↓reduceIte, List.map_nil, List.sum_nil]
    exact sum_range_zero n
  | x :: l, hnd, hlt => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    have ih := sum_range_mem (f := f) hnd' fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have := sum_range_remove (n := n) (u := x) (hlt x List.mem_cons_self)
      (f := fun v => if v ∈ x :: l then f v else 0) (g := fun v => if v ∈ l then f v else 0)
      (fun v _ hvx => by
        have : v ∈ x :: l ↔ v ∈ l := ⟨fun h => (List.mem_cons.1 h).resolve_left hvx,
          List.mem_cons_of_mem _⟩
        simp only [this])
      (by simp only [hx, ↓reduceIte])
    rw [← this, ih]
    simp only [List.mem_cons_self, ↓reduceIte, List.map_cons, List.sum_cons]
    omega

/-- **The load is the sum of the sizes of the unit roots** (B2.1.4), when the unit roots are
pairwise distinct and are exactly the units. -/
theorem load_usum {I : OpInterface} {s : S3} {slots : List Nat} {k : List (SKont I)}
    (hnd : (kunits k).Nodup) (hlive : ∀ r ∈ kunits k, IsUnit s slots r)
    (hex : ∀ u, IsUnit s slots u → u ∈ kunits k) : load s slots = usum (size s) k := by
  rw [load_eq, usum, ← sum_range_mem hnd fun x hx => IsUnit.lt (hlive x hx)]
  refine sum_range_congr fun u _ => ?_
  by_cases hu : IsUnit s slots u
  · simp only [hu, hex u hu, ↓reduceIte]
  · have : u ∉ kunits k := fun hm => hu (hlive u hm)
    simp only [hu, this, ↓reduceIte]

/-! ## The capacity invariant on the reference instance -/

section Cap

variable {ks : KShared} {L : MutexLayout}

/-- The capacity invariant of a run of the context `c` (B2.1.4): the invariant `RefInv`, the place
of the deferred actions, and `FCap` for the sizes of the requests and of the units of the view of
`c`. -/
def RefCapInv (slots : List Nat) (pr c cap : Nat) (C₀ : List Ctx)
    (cfg : SConfig (refInterface ks L)) : Prop :=
  RefInv slots pr c C₀ cfg ∧ ∀ th, cfg.thr c = some th →
    Forms DtP th ∧ FCap refUsize (size (cfg.st.1.view c)) cap th

/-- **One step of the context `c` keeps the capacity invariant** (B2.1.4). -/
theorem refCap_step (auth : Nat) {slots : List Nat} {pr c cap : Nat} {C₀ : List Ctx}
    (hdd : DDSound ks.toK) {cfg cfg' : SConfig (refInterface ks L)}
    {l : StepLabel (refInterface ks L)} (hI : RefCapInv slots pr c cap C₀ cfg)
    (hs : SStep (refOps ks L auth) cfg l cfg') (hl : l.ctx = c) :
    RefCapInv slots pr c cap C₀ cfg' := by
  refine ⟨(refInv_step auth hdd hI.1 hs hl).1, fun th₁ hth₁ => ?_⟩
  obtain ⟨⟨⟨th, hth, hF, hnd, hlive, hex⟩, hC, hpo, hk⟩, hcap⟩ := hI
  obtain ⟨hD, hFC⟩ := hcap th hth
  cases hs with
  | @ctl _ c' th' th₂ hnt hth' hhd hcs hcfg =>
    simp only [StepLabel.ctx] at hl; subst c'; subst hcfg
    rw [hth] at hth'; cases hth'
    simp only [SConfig.thr, sget_sset_self hth, Option.some.injEq] at hth₁; subst hth₁
    exact ⟨forms_step dtP_pred hD (TStep.ctl (c := c) hhd hcs), cap_ctl hD hFC hcs⟩
  | @fail _ c' th' r hd o hnt hth' hhd hfl hcfg =>
    simp only [StepLabel.ctx] at hl; subst c'; subst hcfg
    rw [hth] at hth'; cases hth'
    simp only [SConfig.thr, sget_sset_self hth, Option.some.injEq] at hth₁; subst hth₁
    exact ⟨forms_step dtP_pred hD (TStep.fail (c := c) o hhd), cap_fail hD hFC hhd⟩
  | @op _ c' th' r hd o st' w hnt hth' hhd hstep hw hcfg =>
    simp only [StepLabel.ctx] at hl; subst c'; subst hcfg
    rw [hth] at hth'; cases hth'
    simp only [SConfig.thr, sget_sset_self hth, Option.some.injEq] at hth₁; subst hth₁
    have hD₁ := forms_step dtP_pred hD (TStep.op (c := c) o w ((refInterface ks L).obsVal r o) cfg.st hhd)
    refine ⟨hD₁, ?_⟩
    have hs := sokStep_shape hhd ((refInterface ks L).obsVal r o) cfg.st
    generalize th.okStep (refOps ks L auth) ((refInterface ks L).obsVal r o) cfg.st = th₂ at hs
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
      show FCap (I := refInterface ks L) refUsize (size ((cfg.st.1.set t).view c)) cap _
      rw [hV]
      exact cap_op hFC fun r _ => calm_size hcalm r
    | @scope a x h' b hf hr =>
      rw [hf] at hfo
      obtain ⟨⟨hal, -, -⟩, -⟩ := hfo
      obtain ⟨sl, shape, ha, -, -⟩ := hal
      rw [ha] at hr; subst hr
      obtain ⟨s', hops, -⟩ := ref_kernel_step hstep
      have hcl := opStepC_live hops
      obtain ⟨hA, hst'⟩ := alloc_step_view hstep
      have hV : st'.1.view c = allocEff (cfg.st.1.view c) sl shape := by
        rw [hst']; exact view_set_eq hcl rfl
      obtain ⟨hold, hnew⟩ := alloc_sizes hA
      show FCap (I := refInterface ks L) refUsize (size (st'.1.view c)) cap _
      rw [hV]
      exact cap_scope hFC hf (fun r hr => hold r (IsUnit.lt (hlive r hr))) (by rw [ha]; exact hnew)
    | @free u res id k hf hk' hr =>
      subst hr
      obtain ⟨-, -, -, hV⟩ := free_step_view hstep
      show FCap (I := refInterface ks L) refUsize (size (st'.1.view c)) cap _
      rw [hV]
      exact cap_free hFC hk' fun _ _ => rfl

/-- The capacity invariant along a run of the steps of `c` alone. -/
theorem refCap_run (auth : Nat) {slots : List Nat} {pr c cap : Nat} {C₀ : List Ctx}
    (hdd : DDSound ks.toK) :
    ∀ {cfg cfg' : SConfig (refInterface ks L)}
      {tr : List (StepLabel (refInterface ks L) × SConfig (refInterface ks L))},
      SRun (refOps ks L auth) cfg tr cfg' → (∀ x ∈ tr, x.1.ctx = c) →
      RefCapInv slots pr c cap C₀ cfg → RefCapInv slots pr c cap C₀ cfg'
  | _, _, _, .nil, _, hI => hI
  | _, _, _, .cons hs hr, hsolo, hI =>
    refCap_run auth hdd hr (fun x hx => hsolo x (List.mem_cons_of_mem _ hx))
      (refCap_step auth hdd hI hs (hsolo _ List.mem_cons_self))

end Cap

/-- **Capacity** (B2.1.4). On the reference instance under the capacity contract
`capKS base slots cap`, let the context `c` start a program whose deferred actions are at the level
of the statements of an activation, hygienic for the provider `pr` and the `slots`, of demand
`apeak` within `cap`, with `ProviderOK` in its view and no unit there, from a state that satisfies
the invariants of the reference (`KInvCA`), under a sound declared disjointness. At every
configuration reached by steps of `c` alone where `c` is in front of the allocation request of a
scope, `K.Satisfiable` holds in the view of `c`: the request is never of class `fail`. -/
theorem capacity (auth : Nat) {base : KShared} {L : MutexLayout} {slots : List Nat}
    {pr c cap : Nat} {p : SProg (refInterface (capKS base slots cap) L)}
    {cfg₀ cfg : SConfig (refInterface (capKS base slots cap) L)}
    {tr : List (StepLabel (refInterface (capKS base slots cap) L) ×
      SConfig (refInterface (capKS base slots cap) L))}
    (hdd : DDSound base.toK) (hk : KInvCA cfg₀.st.1)
    (hth : cfg₀.thr c = some (SThread.start p)) (hdt : p.deferTop = true)
    (hhyg : Hyg slots pr p) (hpo : ProviderOK (cfg₀.st.1.view c) pr slots)
    (hnu : ∀ u, ¬ IsUnit (cfg₀.st.1.view c) slots u) (hcap : p.apeak refUsize ≤ cap)
    (hr : SRun (refOps (capKS base slots cap) L auth) cfg₀ tr cfg)
    (hsolo : ∀ x ∈ tr, x.1.ctx = c) {th : SThread (refInterface (capKS base slots cap) L)}
    (hth' : cfg.thr c = some th) {a : ReqOf (refInterface (capKS base slots cap) L) .plain}
    {x : Nat} {h : SHandler (refInterface (capKS base slots cap) L)}
    {b : SProg (refInterface (capKS base slots cap) L)} (hf : th.focus = .run (.scope a x h b)) :
    (∀ pr' sl shape, a.1 = .kernel (.alloc pr' sl shape) →
      (capKS base slots cap).toK.Satisfiable pr' shape (cfg.st.1.view c)) ∧
    ∀ o, ¬ (refInterface (capKS base slots cap) L).fail a.1 c o cfg.st := by
  have hI₀ : RefCapInv slots pr c cap cfg₀.st.1.C cfg₀ := by
    refine ⟨refInv_start hth hhyg hpo hnu hk, fun th₀ h₀ => ?_⟩
    rw [hth] at h₀; cases h₀
    exact ⟨forms_start (P := DtP) hdt, cap_start hcap⟩
  have hdd' : DDSound (capKS base slots cap).toK := hdd
  obtain ⟨⟨⟨th₁, h₁, hF, hnd, hlive, hex⟩, -, -, -⟩, hcapI⟩ := refCap_run auth hdd' hr hsolo hI₀
  rw [hth'] at h₁; cases h₁
  obtain ⟨-, hFC⟩ := hcapI th hth'
  have hhd := cap_head hFC hf
  have hload := load_usum hnd hlive hex
  have hal : ScopeAlloc pr slots a.1 := by
    have hfo := hF.focus
    rw [hf] at hfo
    exact hfo.1.1
  obtain ⟨sl, shape, ha, -, -⟩ := hal
  have hsat : (capKS base slots cap).toK.Satisfiable pr shape (cfg.st.1.view c) := by
    show load (cfg.st.1.view c) slots + shape.length ≤ cap
    rw [hload]
    rw [ha] at hhd
    exact hhd
  refine ⟨fun pr' sl' shape' ha' => ?_, fun o hfl => ?_⟩
  · rw [ha] at ha'
    cases ha'
    exact hsat
  · revert o
    rw [ha]
    intro o hfl
    exact (alloc_fail_iff.1 hfl).2 hsat

end Ern.ControlFlow
