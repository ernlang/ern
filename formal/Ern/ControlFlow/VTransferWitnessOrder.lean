import Ern.ControlFlow.VTransferWitness

/-!
# A transfer between two contexts: the order and the content read

Witnesses of the design text of the evaluation model, section B1.4.1.4, on the execution and
the two graphs of `VTransferWitness` (C33, C43–C47, C51; Spec 1 §63). They establish that a
conjunction of premises is inhabited; they replace no general proof.

* `witness_transfer_read`: with the graph in which the handoff is ordered, the execution is a
  `SafeConcurrentTrace` and satisfies `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and
  `ValidityCorr`; the logical store is coherent with the graph; `hb` relates the event of the
  transfer of context 2 to the event of the read of context 1, which reads the content of the
  source of the transfer; `hb` relates the event of the write of context 0 to the event of the
  transfer that moves its content; `hb` relates the event of the read of the local to the event
  of the frame exit that ends the validity of its storage.
* `witness_transfer_unordered`: with the graph in which the `acquire` read reads from the
  initial write, the same execution is a `SafeConcurrentTrace` and satisfies `VEffectCorr`,
  `ValidityOnce` and `ValidityCorr`; `EffectHandoff` does not hold, `hb` does not relate the
  event of the transfer to the event of the read, and the logical store is not coherent with
  the graph.

Each conclusion on `hb` and on the content is obtained by applying the general results to the
premises; the premises are obtained from their checks.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace XW

/-- The trace has seventeen operation steps. -/
theorem len : steps.length = 17 := by decide +kernel

/-- The step of rank `i`. -/
abbrev stepAt (i : Nat) (h : i < 17 := by decide) : ObsRec kAtomic (rawK (gK ty0)) :=
  steps[i]'(len ▸ h)

/-- The step of rank `i` is `stepAt i`. -/
theorem stepAt_eq (i : Nat) (h : i < 17) : steps[i]? = some (stepAt i h) :=
  List.getElem?_eq_getElem (len ▸ h)

set_option maxHeartbeats 4000000 in
/-- The graphs are consistent (C33). -/
theorem cons (twin : Bool) : (G twin).toGraph.EventConsistent := by
  cases twin <;> decide +kernel

set_option maxHeartbeats 8000000 in
/-- The run with each graph is an execution of the raw instance (B1.1.8; B1.8, P35). -/
theorem exec (twin : Bool) :
    OExecution (noRealFail (owI ty0 T D)) (obsResult kAtomic mutexLayout (rawK (gK ty0)) T D)
      .localStop atomicStatics OW42.V0 prog tr fin (G twin).toGraph K :=
  owExec [(10, 1), (11, 2)] ok (cons twin) (by cases twin <;> decide +kernel)
    (by decide +kernel) (by cases twin <;> decide +kernel)

/-- The correspondence, on the labels of the steps. -/
theorem corr (twin : Bool) : Corresponds (G twin).toGraph σ (olabels steps) K := by
  have h := (exec twin).corresponds
  rw [← obsRecs_labels] at h
  exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 32000000 in
/-- The execution is a `SafeConcurrentTrace` with each graph (C51): no pair of classified
accesses is in conflict between two contexts but on the `Atomic` unit, and the reference reads no
effect of a transfer. -/
theorem safe {pm : ProviderMeta} (twin : Bool) :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders σ (olabels steps) (G twin).toGraph K
      (dat twin) := by
  have hso : StepOrders kAtomic mutexLayout refOrders σ (olabels steps) (G twin).toGraph K :=
    stepOrders_of_check (listK_none (by decide +kernel)) (by cases twin <;> decide +kernel)
  have hul : UnitLeaf kAtomic mutexLayout refOrders σ (olabels steps) (G twin).toGraph K :=
    unitLeaf_of_check (listK_none (by decide +kernel)) (by cases twin <;> decide +kernel)
      (by cases twin <;> decide +kernel) (by cases twin <;> decide +kernel)
  exact ⟨labels_eq ▸ encapRun, cons twin, finitePast_fin _, by cases twin <;> decide +kernel,
    orderLegal_of_check (by cases twin <;> decide +kernel), hso, hul,
    confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
    confinedHandoff_of_check (by cases twin <;> decide +kernel),
    syncOrdered_of_check (by cases twin <;> decide +kernel),
    by decide +kernel, handoffOrdered_of_check (by cases twin <;> decide +kernel),
    ⟨by cases twin <;> decide +kernel, by cases twin <;> decide +kernel,
      by cases twin <;> decide +kernel⟩, (corr twin).lifecycle,
    lockEdge_none (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
/-- The condition on the controller leaves (C22). -/
theorem ctl : CtlAtomic kAtomic mutexLayout σ (olabels steps) :=
  ctlAtomic_of_check (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- The leaves of the effects of the steps are below 9. -/
theorem bound : TouchBound kAtomic steps 9 := by decide +kernel

set_option maxHeartbeats 16000000 in
/-- `VEffectCorr` holds of the execution, from its check. -/
theorem effectCorr : VEffectCorr kAtomic mutexLayout refOrders σ steps K :=
  veffectCorr_of_check bound (by decide +kernel)

set_option maxHeartbeats 16000000 in
/-- `ValidityOnce` holds of the execution, from its check. -/
theorem validityOnce : ValidityOnce kAtomic steps :=
  validityOnce_of_check bound (by decide +kernel)

set_option maxHeartbeats 16000000 in
/-- `ValidityCorr` holds of the execution with each graph, from its check: the storage identity
of a leaf is its place. -/
theorem validityCorr (twin : Bool) :
    ValidityCorr kAtomic steps (G twin).toGraph K (dat twin).sid id :=
  validityCorr_of_check bound (by cases twin <;> decide +kernel)

set_option maxHeartbeats 32000000 in
/-- `EffectHandoff` holds with the graph in which the handoff is ordered, from its check. -/
theorem effectHandoff :
    EffectHandoff kAtomic mutexLayout refOrders σ steps (G false).toGraph K :=
  effectHandoff_of_check bound (by decide +kernel)

/-! ## The steps of the witness -/

/-- Step 12: context 2 transfers the leaf 4 into the leaf 5. -/
theorem mv_req : ∃ w, (stepAt 12).req = .kernel (.transfer 4 5) w :=
  transferOf_eq (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- The transfer fixes the leaf 5, from the source 4, whose content is 9. -/
theorem mv_facts : (stepAt 12).ctx = 2 ∧ (stepAt 12).FixesV kAtomic 5 ∧
    xferSource (stepAt 12).req (stepAt 12).pre.1 (stepAt 12).post.1 5 = some 4 ∧
    VDomO kAtomic (stepAt 12).pre.1.1 4 ∧ (stepAt 12).pre.2 4 = some 9 ∧
    (stepAt 12).req.Realized = true := by
  decide +kernel

/-- The transfer reads the leaf 4. -/
theorem mv_reads : (stepAt 12).ReadsVO kAtomic 4 :=
  ⟨mv_facts.2.2.2.1, .inr ⟨5, mv_facts.2.2.1⟩⟩

set_option maxHeartbeats 4000000 in
/-- Step 16: context 1 reads the leaf 5. -/
theorem rd_reads : (stepAt 16).ctx = 1 ∧ (stepAt 16).ReadsVO kAtomic 5 := by
  obtain ⟨w, hw⟩ := readOf_eq (r := (stepAt 16).req) (a := 3) (ls := [5]) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, .inl ⟨3, [5], w, hw, List.mem_singleton.2 rfl⟩⟩

set_option maxHeartbeats 4000000 in
/-- Step 0: context 0 writes the leaf 4. -/
theorem wr_fixes : (stepAt 0).ctx = 0 ∧ (stepAt 0).FixesV kAtomic 4 ∧
    (stepAt 0).req.Realized = false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Step 4: context 0 reads the local of its frame, the leaf 7, by a classified access. -/
theorem loc_reads : (stepAt 4).ReadsVO kAtomic 7 ∧ (stepAt 4).vClass kAtomic 7 = .classified := by
  obtain ⟨w, hw⟩ := readOf_eq (r := (stepAt 4).req) (a := 2) (ls := [7]) (by decide +kernel)
  exact ⟨⟨by decide +kernel, .inl ⟨2, [7], w, hw, List.mem_singleton.2 rfl⟩⟩, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- Step 5: the frame exit ends the validity of the storage of the leaf 7. -/
theorem exit_ends : (stepAt 5).EndsValidityV kAtomic 7 ∧ (stepAt 5).ctx = (stepAt 4).ctx := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- No step between the transfer and the read fixes the leaf 5. -/
theorem lastFix : LastFixV kAtomic steps 5 12 16 := by
  have h : ∀ m (hm : m < steps.length), 12 < m → m < 16 → ¬ steps[m].FixesV kAtomic 5 := by
    decide +kernel
  refine ⟨by decide, ⟨_, stepAt_eq 12 (by decide), mv_facts.2.1⟩, fun m w h1 h2 hw => ?_⟩
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hw
  exact h m hm h1 h2

/-- The events of the steps of the witness. -/
theorem evs : K.ev 0 = some 1 ∧ K.ev 4 = some 5 ∧ K.ev 5 = some 6 ∧ K.ev 12 = some 15 ∧
    K.ev 16 = some 19 := by
  decide +kernel

end XW

/-- **Witness: a transfer by one context, then a read of the destination by another**
(B1.4.1.4; C33, C43–C47, C51; Spec 1 §63). Context 2 transfers the leaf 4 into the leaf 5, which
is not observed, then releases its authority; context 1 reads the leaf 5. With the graph in
which the `acquire` read of context 1 reads from the `release` write of context 2:

* the run is an execution and a `SafeConcurrentTrace`, and the premises `VEffectCorr`,
  `EffectHandoff`, `ValidityOnce` and `ValidityCorr` hold of it;
* the logical store is coherent with the graph (`vcoherence_ext`);
* `hb` relates the event of the transfer to the event of the read, and the read reads the
  content of the source before the transfer, which is 9;
* `hb` relates the event of the write of the leaf 4 by context 0 to the event of the transfer of
  context 2, which reads the leaf 4;
* `hb` relates the event of the read of the leaf 7 to the event of the frame exit that ends the
  validity of its storage (`classified_end_hb`), and the read is the earlier step. -/
theorem witness_transfer_read {pm : ProviderMeta} :
    OExecution (noRealFail (owI ty0 XW.T XW.D))
      (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) .localStop atomicStatics
      OW42.V0 XW.prog XW.tr XW.fin (XW.G false).toGraph XW.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps)
      (XW.G false).toGraph XW.K (XW.dat false) ∧
    VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K ∧
    EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G false).toGraph XW.K ∧
    ValidityOnce kAtomic XW.steps ∧
    ValidityCorr kAtomic XW.steps (XW.G false).toGraph XW.K (XW.dat false).sid id ∧
    VCoherent kAtomic XW.st₀ XW.steps (XW.G false).toGraph XW.K ∧
    (∃ y x, XW.steps[12]? = some y ∧ XW.steps[16]? = some x ∧ y.ctx = 2 ∧ x.ctx = 1 ∧
      y.req.IsTransfer = true ∧ y.FixesV kAtomic 5 ∧ x.ReadsVO kAtomic 5 ∧
      StepPrec (XW.G false).toGraph XW.K 12 16 ∧ x.pre.2 5 = y.pre.2 4 ∧
      y.pre.2 4 = some 9) ∧
    (∃ w y, XW.steps[0]? = some w ∧ XW.steps[12]? = some y ∧ w.ctx = 0 ∧ y.ctx = 2 ∧
      w.req.Realized = false ∧ w.FixesV kAtomic 4 ∧ y.ReadsVO kAtomic 4 ∧
      StepPrec (XW.G false).toGraph XW.K 0 12) ∧
    (∃ x y, XW.steps[4]? = some x ∧ XW.steps[5]? = some y ∧ x.ReadsVO kAtomic 7 ∧
      y.EndsValidityV kAtomic 7 ∧ StepPrec (XW.G false).toGraph XW.K 4 5 ∧ 4 < 5) := by
  have hS := XW.safe (pm := pm) false
  have hcor := XW.corr false
  have hvc := XW.validityCorr false
  have hcoh : VCoherent kAtomic XW.st₀ XW.steps (XW.G false).toGraph XW.K :=
    vcoherence_ext (testKS_dd _ _ _) atomicStatics_ok rfl XW.chain hcor hS XW.ctl
      XW.effectCorr XW.effectHandoff XW.validityOnce (vframe_obsD XW.chain)
  have h12 := XW.stepAt_eq 12 (by decide)
  have h16 := XW.stepAt_eq 16 (by decide)
  have h0 := XW.stepAt_eq 0 (by decide)
  have h4 := XW.stepAt_eq 4 (by decide)
  have h5 := XW.stepAt_eq 5 (by decide)
  obtain ⟨w, hreq⟩ := XW.mv_req
  have hwf : ConcurrentWF (XW.stepAt 12).pre.1.1 :=
    (encap_rights (pm := pm) (testKS_dd _ _ _) atomicStatics_ok rfl XW.chain
      (XW.labels_eq ▸ XW.encapRun) h12).2.1.1.1
  have hcontent : (XW.stepAt 16).pre.2 5 = (XW.stepAt 12).pre.2 4 :=
    vread_content_transfer XW.chain h16 XW.rd_reads.2 XW.lastFix h12 hwf hreq XW.mv_facts.2.2.1
  have hend : (XW.G false).toGraph.HB 5 6 :=
    classified_end_hb hvc hS.lifetime h4 h5 (.inr XW.loc_reads.1) XW.loc_reads.2
      XW.exit_ends.1 XW.evs.2.1 XW.evs.2.2.1
  refine ⟨XW.exec false, hS, XW.effectCorr, XW.effectHandoff, XW.validityOnce, hvc, hcoh,
    ⟨_, _, h12, h16, XW.mv_facts.1, XW.rd_reads.1, by rw [hreq]; rfl, XW.mv_facts.2.1,
      XW.rd_reads.2, hcoh.1 12 16 5 _ _ (by decide) h12 h16 XW.mv_facts.2.1 XW.rd_reads.2,
      hcontent, XW.mv_facts.2.2.2.2.1⟩,
    ⟨_, _, h0, h12, XW.wr_fixes.1, XW.mv_facts.1, XW.wr_fixes.2.2, XW.wr_fixes.2.1,
      XW.mv_reads, hcoh.1 0 12 4 _ _ (by decide) h0 h12 XW.wr_fixes.2.1 XW.mv_reads⟩,
    ⟨_, _, h4, h5, XW.loc_reads.1, XW.exit_ends.1, ⟨5, 6, XW.evs.2.1, XW.evs.2.2.1, hend⟩,
      classified_end_lt hcor hS.consistent.2.2.2.2.1 hvc hS.lifetime h4 h5
        (.inr XW.loc_reads.1) XW.loc_reads.2 XW.exit_ends.1 XW.exit_ends.2.symm XW.evs.2.1
        XW.evs.2.2.1⟩⟩

set_option maxHeartbeats 8000000 in
/-- **Witness: the same execution with a handoff that the graph does not order** (B1.4.1.4;
C33, C44–C46, C51). With the graph in which the `acquire` read of context 1 reads from the
initial write, of the same value, the run is an execution and a `SafeConcurrentTrace`, and
`VEffectCorr`, `ValidityOnce` and `ValidityCorr` hold of it. `EffectHandoff` does not hold: the
release of the authority of context 2 does not precede the read of context 1 for `hb`. `hb`
does not relate the event of the transfer to the event of the read, and the logical store is
not coherent with the graph: `EffectHandoff` follows from no other premise of
`vcoherence_ext`. -/
theorem witness_transfer_unordered {pm : ProviderMeta} :
    OExecution (noRealFail (owI ty0 XW.T XW.D))
      (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) .localStop atomicStatics
      OW42.V0 XW.prog XW.tr XW.fin (XW.G true).toGraph XW.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps)
      (XW.G true).toGraph XW.K (XW.dat true) ∧
    CtlAtomic kAtomic mutexLayout XW.σ (olabels XW.steps) ∧
    VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K ∧
    ValidityOnce kAtomic XW.steps ∧
    ValidityCorr kAtomic XW.steps (XW.G true).toGraph XW.K (XW.dat true).sid id ∧
    VFrame kAtomic XW.steps ∧
    ¬ EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G true).toGraph XW.K ∧
    ¬ StepPrec (XW.G true).toGraph XW.K 12 16 ∧
    ¬ VCoherent kAtomic XW.st₀ XW.steps (XW.G true).toGraph XW.K := by
  have h12 := XW.stepAt_eq 12 (by decide)
  have h16 := XW.stepAt_eq 16 (by decide)
  have hnp : ¬ StepPrec (XW.G true).toGraph XW.K 12 16 := by
    rintro ⟨a, b, ha, hb, h⟩
    obtain rfl := Option.some.inj (XW.evs.2.2.2.1.symm.trans ha)
    obtain rfl := Option.some.inj (XW.evs.2.2.2.2.symm.trans hb)
    exact absurd h (by decide +kernel)
  refine ⟨XW.exec true, XW.safe true, XW.ctl, XW.effectCorr, XW.validityOnce,
    XW.validityCorr true, vframe_obsD XW.chain, fun heh => ?_, hnp, fun hcoh =>
      hnp (hcoh.1 12 16 5 _ _ (by decide) h12 h16 XW.mv_facts.2.1 XW.rd_reads.2)⟩
  have hx := heh 12 16 _ _ 5 (by decide) h12 h16
    (by rw [XW.mv_facts.1, XW.rd_reads.1]; decide)
    (.inl ⟨.inl XW.mv_facts.2.1, .inl XW.rd_reads.2⟩)
    (.inl (noAccess_realized h12 XW.mv_facts.2.2.2.2.2 5)) (by decide +kernel)
  exact absurd hx (by decide +kernel)

end Ern.ControlFlow
