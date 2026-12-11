import Ern.ControlFlow.ObsStoreHolder
import Ern.ControlFlow.ObsStoreWitnessesDomain
import Ern.ControlFlow.VCoherence

/-!
# Witnesses of the passive representation under a transfer

Exploratory formalization of the design text of the evaluation model, section B1.4.3 (P09), with
Spec 1 §63 and §65. The design text is not normative; the frozen specifications prevail.

Executable witnesses on the statics of `kAtomic`:

* `witness_transfer_stored_applied`: on the run of `witness_obs_transfer_stored`, the four
  invariants hold before and after the transfer by `ochain_storedInv`, and the stored authority
  follows its leaf by `stored_follows_source`: the conclusions are obtained from the theorems,
  not computed on the last state;
* `witness_transfer_stored_contexts`: the same transfer by a second context, which receives the
  authority over the leaf that holds the stored authority; the four invariants hold before and
  after the steps of both contexts by `ochain_storedInv`;
* `witness_transfer_needs_hxfer`: a transfer from an observed leaf that holds a stored authority
  into a leaf that is not observed. The premise `HXfer` fails, every other premise of
  `step_storedRepr_transfer` holds, and the passive representation fails after the step.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- A prefix of a chain of steps is a chain of steps from the same state. -/
theorem ochain_take {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts}
    {D : DeferredV} {st : EState} {xs : List (ObsRec ks K)} (h : OChain L T D st xs) :
    ∀ n, OChain L T D st (xs.take n) := by
  induction h with
  | nil => intro n; rw [List.take_nil]; exact .nil
  | @cons y ys hs _ ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ m => exact .cons hs (ih m)

namespace OWS

/-- The operation steps of a run the executor follows form a chain from the first state. -/
theorem run_chain {p : Prog (owI ty0 T D)} {n : Nat} (hok : runs T p n) :
    OChain mutexLayout T D (ini T p).st (steps T p n) :=
  obsRecs_chain (owPreExec hok)

/-- The first state satisfies the kernel invariant of the reference (C20). -/
theorem ini_kInvCA (p : Prog (owI ty0 T D)) : KInvCA (ini T p).st.1.1 :=
  (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1

/-- The first state satisfies the four invariants: it has no derived authority (Spec 1 §47). -/
theorem ini_storedInv (p : Prog (owI ty0 T D)) : StoredInv id kAtomic (ini T p).st := by
  have hno : ∀ l a, ¬ StoredBy (bootSC atomicStatics) l a := fun l a hs => by
    obtain ⟨y, hy, -, ho, -⟩ := storedBy_iff.1 hs
    exact ho (boot_no_derived atomicStatics hy)
  exact ⟨v0_vinvO, fun l a hs _ => absurd hs (hno l a), fun l a _ ha _ => absurd ha (hno l a),
    boot_holderInit atomicStatics⟩

/-- `derive` of the authority 1 over leaf 2 and O8 `store` of it into the leaf `src`; `derive`
of the authority 2 over `src`; in a frame that receives the authority 2, with one local leaf of
identity 7, `transfer` of `src` into the local. -/
def progY (T : TypeContracts) (src : Nat) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 src) ()),
    owOp ty0 T D (.kernel (.derive 0 [src] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [2] [(none, 0)]) (), rfl⟩) .trap
      (owOp ty0 T D (.kernel (.transfer src 7) ()))]

/-- The body of a created context: in a frame that receives the authority 2, with one local leaf
of identity 7, `transfer` of leaf 5 into the local. -/
def bodyZ (T : TypeContracts) : Prog (owI ty0 T D) :=
  .frame (fun _ => ⟨.kernel (.enter [2] [(none, 0)]) (), rfl⟩) .trap
    (owOp ty0 T D (.kernel (.transfer 5 7) ()))

/-- `derive` of the authority 1 over leaf 2 and O8 `store` of it into leaf 5; `derive` of the
authority 2 over leaf 5; creation of context 1, which receives the authority 2 and runs
`bodyZ`. -/
def progZ (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.derive 0 [5] .modify) ()),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap (bodyZ T) (some 0)]

/-- Ten moves of context 0, then two moves of context 1. -/
def schZ (T : TypeContracts) : List (Move (owI ty0 T D)) :=
  (List.replicate 10 0 ++ List.replicate 2 1).map fun c =>
    owMv ty0 T D c (fun _ => 1) (fun _ => 1)

/-- The operation steps of the run of `progZ`. -/
abbrev stepsZ (T : TypeContracts) : List (ObsRec kAtomic (rawK (gK ty0))) :=
  owSteps ty0 T D OW42.V0 (progZ T) (schZ T) .localStop

end OWS

set_option maxHeartbeats 4000000 in
/-- **Witness: the transfer of a leaf that holds a stored authority, by the theorems** (Spec 1
§63; B1.4.3, P09). It is the run of `witness_obs_transfer_stored`. Its requests satisfy `DomReqO`
and `SharedWriteFreeO`, so the four invariants hold before and after the transfer
(`ochain_storedInv`), from the first state. The transfer moves the content of leaf 5 into leaf 7
and leaf 5 holds the stored authority 1: after the step, leaf 7 holds it with the content
`rep 1`, and leaf 5 neither holds it nor is in the domain (`stored_follows_source`). Only the
premises are computed on the run. -/
theorem witness_transfer_stored_applied :
    OWS.runs OWS.T (OWS.progX OWS.T) 11 ∧
    ∃ x, (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? = some x ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5 ∧ StoredBy x.pre.1.1 5 1 ∧
      StoredInv id kAtomic x.pre ∧ StoredInv id kAtomic x.post ∧
      StoredBy x.post.1.1 7 1 ∧ x.post.2 7 = some 1 ∧ ¬ StoredBy x.post.1.1 5 1 ∧
      ¬ VDomO kAtomic x.post.1.1 5 := by
  have hok : OWS.runs OWS.T (OWS.progX OWS.T) 11 := by decide +kernel
  have hch := OWS.run_chain hok
  have hreq : ∀ x ∈ OWS.steps OWS.T (OWS.progX OWS.T) 11,
      DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1 := by
    decide +kernel
  have hx : (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? =
      some (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hm := List.mem_of_getElem? hx
  obtain ⟨⟨hk, hpre⟩, -, hpost⟩ := ochain_storedInv (testKS_dd _ _ _) hch hreq
    (OWS.ini_kInvCA _) (OWS.ini_storedInv _) _ hm
  have hs : xferSource (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].req
      (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].pre.1
      (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].post.1 7 = some 5 := by decide +kernel
  have hb : StoredBy (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].pre.1.1 5 1 := by decide +kernel
  have hd : VDomO kAtomic (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].post.1.1 7 := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := stored_follows_source (hch.step_at hx) hk.1.1 (hreq _ hm).1
    hpre.2.2.2 hpre.2.1 hb hs
  exact ⟨hok, _, hx, hs, hb, hpre, hpost, h1, h2 hd, h3, h4⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: a context stores an authority into a leaf, another context transfers the leaf**
(Spec 1 §63, §65; B1.4.3, P09; C4). Context 0 stores the authority 1 into leaf 5 and creates
context 1 with the authority over leaf 5; context 1 transfers leaf 5 into a local leaf. The
requests of the six steps satisfy `DomReqO` and `SharedWriteFreeO`, so the four invariants hold
before and after each of them (`ochain_storedInv`), from the first state. Before the transfer of
context 1, leaf 5 holds the stored authority 1: `HolderInit` bears on it. After it, leaf 7 holds
the stored authority with the content `rep 1`, and leaf 5 neither holds it nor is in the domain
(`stored_follows_source`). Only the premises are computed on the run. -/
theorem witness_transfer_stored_contexts :
    owOk ty0 OWS.T OWS.D OW42.V0 (OWS.progZ OWS.T) (OWS.schZ OWS.T) .localStop = true ∧
    (∃ y, (OWS.stepsZ OWS.T)[1]? = some y ∧ y.ctx = 0 ∧ StoredBy y.post.1.1 5 1 ∧
      StoredInv id kAtomic y.post) ∧
    ∃ x, (OWS.stepsZ OWS.T)[5]? = some x ∧ x.ctx = 1 ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5 ∧ StoredBy x.pre.1.1 5 1 ∧
      StoredInv id kAtomic x.pre ∧ StoredInv id kAtomic x.post ∧
      StoredBy x.post.1.1 7 1 ∧ x.post.2 7 = some 1 ∧ ¬ StoredBy x.post.1.1 5 1 ∧
      ¬ VDomO kAtomic x.post.1.1 5 := by
  have hok :
      owOk ty0 OWS.T OWS.D OW42.V0 (OWS.progZ OWS.T) (OWS.schZ OWS.T) .localStop = true := by
    decide +kernel
  have hch : OChain mutexLayout OWS.T OWS.D (OWS.ini OWS.T (OWS.progZ OWS.T)).st
      (OWS.stepsZ OWS.T) := obsRecs_chain (owPreExec hok)
  have hreq : ∀ x ∈ OWS.stepsZ OWS.T,
      DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1 := by
    decide +kernel
  have hinv := ochain_storedInv (testKS_dd _ _ _) hch hreq (OWS.ini_kInvCA _)
    (OWS.ini_storedInv _)
  have hy : (OWS.stepsZ OWS.T)[1]? = some (OWS.stepsZ OWS.T)[1] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hx : (OWS.stepsZ OWS.T)[5]? = some (OWS.stepsZ OWS.T)[5] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hm := List.mem_of_getElem? hx
  obtain ⟨⟨hk, hpre⟩, -, hpost⟩ := hinv _ hm
  have hs : xferSource (OWS.stepsZ OWS.T)[5].req (OWS.stepsZ OWS.T)[5].pre.1
      (OWS.stepsZ OWS.T)[5].post.1 7 = some 5 := by decide +kernel
  have hb : StoredBy (OWS.stepsZ OWS.T)[5].pre.1.1 5 1 := by decide +kernel
  have hd : VDomO kAtomic (OWS.stepsZ OWS.T)[5].post.1.1 7 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := stored_follows_source (hch.step_at hx) hk.1.1 (hreq _ hm).1
    hpre.2.2.2 hpre.2.1 hb hs
  exact ⟨hok, ⟨_, hy, by decide +kernel, by decide +kernel,
      (hinv _ (List.mem_of_getElem? hy)).2.2⟩,
    _, hx, by decide +kernel, hs, hb, hpre, hpost, h1, h2 hd, h3, h4⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the premise `HXfer` is needed for the passive representation under a transfer**
(Spec 1 §63; B1.4.3, P09; B1.4.5). The `Atomic` leaf 1 holds the stored authority 1; it is
observed, so it is not in the domain of the store. Its `transfer` into the local leaf 7, which is
not observed, is a successful step from a state reached from the initial state. Before it, the
state is well formed, the four invariants hold, and `HXfer` fails. After it, leaf 7 holds the
stored authority 1 and is in the domain, and the store has no content for it: the passive
representation fails. -/
theorem witness_transfer_needs_hxfer :
    OWS.runs OWS.T (OWS.progY OWS.T 1) 11 ∧
    ∃ x, (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4]? = some x ∧
      ObsStep kAtomic mutexLayout (rawK (gK ty0)) OWS.T OWS.D x.req x.ctx x.obs x.pre x.post ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 1 ∧ ConcurrentWF x.pre.1.1 ∧
      StoredInv id kAtomic x.pre ∧ ¬ DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧
      StoredBy x.post.1.1 7 1 ∧ VDomO kAtomic x.post.1.1 7 ∧ x.post.2 7 = none ∧
      ¬ StoredRepr id kAtomic x.post.1.1 x.post.2 := by
  have hok : OWS.runs OWS.T (OWS.progY OWS.T 1) 11 := by decide +kernel
  have hch := OWS.run_chain hok
  have hx : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4]? =
      some (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hreq : ∀ x ∈ (OWS.steps OWS.T (OWS.progY OWS.T 1) 11).take 4,
      DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1 := by
    decide +kernel
  have hb : StoredBy (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].post.1.1 7 1 := by
    decide +kernel
  have hd : VDomO kAtomic (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].post.1.1 7 := by
    decide +kernel
  have hv : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].post.2 7 = none := by decide +kernel
  have h3 : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3]? =
      some (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have h3m : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3] ∈
      (OWS.steps OWS.T (OWS.progY OWS.T 1) 11).take 4 :=
    List.mem_of_getElem? (l := (OWS.steps OWS.T (OWS.progY OWS.T 1) 11).take 4) (i := 3)
      (by rw [List.getElem?_take]; simp only [Nat.lt_succ_self, ↓reduceIte]; exact h3)
  obtain ⟨-, hk, hpre⟩ := ochain_storedInv (testKS_dd _ _ _) (ochain_take hch 4) hreq
    (OWS.ini_kInvCA _) (OWS.ini_storedInv _) _ h3m
  have e : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].pre =
      (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3].post := hch.adjacent 3 _ _ h3 hx
  refine ⟨hok, _, hx, hch.step_at hx, by decide +kernel, e ▸ hk.1.1, e ▸ hpre,
    by decide +kernel, hb, hd, hv, fun hrep => ?_⟩
  have := hrep 7 1 hb hd
  rw [hv] at this
  cases this

end Ern.ControlFlow
