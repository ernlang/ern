import Ern.ControlFlow.ObsStoreWitnesses

/-!
# Witnesses on the domain of the logical store of the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

Executable witnesses on the statics of `kAtomic`:

* a root authority held by a place, an `Init` leaf of an unusable place, and a transfer
  (Spec 1 §63, §71, §73);
* the premises on stored names, written contents and observed leaves are inhabited;
* the hypotheses of `stores_differ_sync` and `stores_differ_stored` are inhabited;
* the fragment of `ochain_chain` is inhabited, on statics with no `Synchronized` leaf.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## A root held by a place, an unusable place, a transfer (Spec 1 §63, §71, §73) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: a root authority held by a place** (Spec 1 §71; B1.4.1.4). It is the program of
`witness_place_root`, run on the instance: the statics of `kAtomic` have a `Synchronized` leaf,
so the witness is not carried by the comparison of the two instances. After `alloc`, the root
authority of the allocated storage is held by the owner leaf 5; it has no origin, so leaf 5 holds
no stored authority: it is in the domain with its ordinary content, which a read returns. The
allocated leaf 7 enters the domain by its write. The steps satisfy `DomStepO` and the domain
invariant holds at the end. -/
theorem witness_obs_place_root :
    OWS.runs OWS.T (OWS.progR OWS.T) 10 ∧
    OptP ((OWS.fin OWS.T (OWS.progR OWS.T) 10).st.1.1.A[1]?)
      (fun y => y.active = true ∧ y.origin = none ∧ y.holder = .place 5) False ∧
    ¬ StoredAccess (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.1.1 5 ∧
    VDomO kAtomic (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.1.1 5 ∧
    (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.2 5 = some 0 ∧
    (OWS.fin OWS.T (OWS.progR OWS.T) 10).envAt 0 1 = some 0 ∧
    VDomO kAtomic (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.1.1 7 ∧
    (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.2 7 = some 9 ∧
    (OWS.fin OWS.T (OWS.progR OWS.T) 10).envAt 0 0 = some 9 ∧
    OWS.domSteps OWS.T (OWS.progR OWS.T) 10 ∧
    VInvO kAtomic (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.1.1
      (OWS.fin OWS.T (OWS.progR OWS.T) 10).st.2 := by
  have hok : OWS.runs OWS.T (OWS.progR OWS.T) 10 := by decide +kernel
  have hall : OWS.domSteps OWS.T (OWS.progR OWS.T) 10 := by decide +kernel
  have hvo := OWS.run_vinvO (T := OWS.T) (p := OWS.progR OWS.T) (n := 10) hok hall
  exact ⟨hok, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hall, hvo⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: a transfer under `HXfer`, and an `Init` leaf of an unusable place** (Spec 1 §63,
§73; B1.4.5). It is the program of `witness_dead_place`, run on the instance. The steps satisfy
`DomStepO`: the `transfer` of leaf 5 into the local leaf 7 satisfies `HXfer`, which is inhabited,
and the source of leaf 7 is leaf 5. After it, leaf 7 is in the domain with the content of leaf 5,
which a read returns, and leaf 5 is `Moved` and out of the store. After the frame exit, leaf 7 is
still an `Init` leaf, its place is not usable, it is not in the domain and the store has no
content for it. The domain invariant holds after the transfer and after the exit. -/
theorem witness_obs_dead_place :
    OWS.runs OWS.T (OWS.progD OWS.T) 8 ∧ OWS.runs OWS.T (OWS.progD OWS.T) 9 ∧
    OWS.domSteps OWS.T (OWS.progD OWS.T) 8 ∧ OWS.domSteps OWS.T (OWS.progD OWS.T) 9 ∧
    (∃ x, (OWS.steps OWS.T (OWS.progD OWS.T) 9)[2]? = some x ∧
      HXferReq kAtomic (gK ty0) x.req x.pre.1 x.post.1 ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5) ∧
    VDomO kAtomic (OWS.fin OWS.T (OWS.progD OWS.T) 8).st.1.1 7 ∧
    (OWS.fin OWS.T (OWS.progD OWS.T) 8).st.2 7 = some 0 ∧
    (OWS.fin OWS.T (OWS.progD OWS.T) 8).envAt 0 0 = some 0 ∧
    (OWS.fin OWS.T (OWS.progD OWS.T) 8).st.1.1.I 5 = .moved ∧
    (OWS.fin OWS.T (OWS.progD OWS.T) 8).st.2 5 = none ∧
    isLeaf (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.1.1.P 7 ∧
    (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.1.1.I 7 = .init ∧
    ¬ (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.1.1.flat.Usable 7 ∧
    ¬ VDomO kAtomic (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.1.1 7 ∧
    (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.2 7 = none ∧
    VInvO kAtomic (OWS.fin OWS.T (OWS.progD OWS.T) 8).st.1.1
      (OWS.fin OWS.T (OWS.progD OWS.T) 8).st.2 ∧
    VInvO kAtomic (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.1.1
      (OWS.fin OWS.T (OWS.progD OWS.T) 9).st.2 := by
  have hok8 : OWS.runs OWS.T (OWS.progD OWS.T) 8 := by decide +kernel
  have hok9 : OWS.runs OWS.T (OWS.progD OWS.T) 9 := by decide +kernel
  have hall8 : OWS.domSteps OWS.T (OWS.progD OWS.T) 8 := by decide +kernel
  have hall9 : OWS.domSteps OWS.T (OWS.progD OWS.T) 9 := by decide +kernel
  have hx : (OWS.steps OWS.T (OWS.progD OWS.T) 9)[2]? =
      some (OWS.steps OWS.T (OWS.progD OWS.T) 9)[2] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hvo8 := OWS.run_vinvO (T := OWS.T) (p := OWS.progD OWS.T) (n := 8) hok8 hall8
  have hvo9 := OWS.run_vinvO (T := OWS.T) (p := OWS.progD OWS.T) (n := 9) hok9 hall9
  exact ⟨hok8, hok9, hall8, hall9, ⟨_, hx, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hvo8, hvo9⟩

namespace OWS

/-- `derive` of the authority 1 over leaf 2 and O8 `store` of it into leaf 5; `derive` of the
authority 2 over leaf 5; in a frame that receives the authority 2, with one local leaf of
identity 7, `transfer` of leaf 5 into the local. -/
def progX (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [2] [(none, 0)]) (), rfl⟩) .trap
      (owOp ty0 T D (.kernel (.transfer 5 7) ()))]

end OWS

set_option maxHeartbeats 4000000 in
/-- **Witness: the transfer of a leaf that holds a stored authority** (Spec 1 §63; B1.4.3,
B1.4.5). Leaf 5 holds the stored authority 1 and has the content `rep 1`. The `transfer` of leaf
5 into the local leaf 7 is a successful step and satisfies `HXferReq`: after it, leaf 7 holds the
stored authority 1, is in the domain and has the content `rep 1`; leaf 5 holds no authority and
is out of the store. `StoredRepr` holds before and after the transfer: the stored authority and
its representation move together with the leaf. -/
theorem witness_obs_transfer_stored :
    OWS.runs OWS.T (OWS.progX OWS.T) 11 ∧ (OWS.steps OWS.T (OWS.progX OWS.T) 11).length = 5 ∧
    (∃ x, (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? = some x ∧
      HXferReq kAtomic (gK ty0) x.req x.pre.1 x.post.1 ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5 ∧ StoredBy x.pre.1.1 5 1 ∧
      x.pre.2 5 = some 1 ∧ StoredRepr id kAtomic x.pre.1.1 x.pre.2) ∧
    StoredBy (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.1.1 7 1 ∧
    VDomO kAtomic (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.1.1 7 ∧
    (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.2 7 = some 1 ∧
    ¬ StoredAccess (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.1.1 5 ∧
    (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.2 5 = none ∧
    StoredRepr id kAtomic (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.1.1
      (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.2 := by
  have hx : (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? =
      some (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4] :=
    List.getElem?_eq_getElem (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel,
    ⟨_, hx, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      storedRepr_of_check (by decide +kernel)⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, storedRepr_of_check (by decide +kernel)⟩

/-! ## The premises on stored names, written contents and observed leaves are inhabited -/

set_option maxHeartbeats 4000000 in
/-- **Witness: the premises of the validity of the store are inhabited** (Spec 1 §16.4; B1.4.3;
C36). On the run of `witness_obs_store_release`, which stores the name of an authority in leaf 5,
and on the run of `witness_obs_dead_place`, which transfers a content, every step satisfies
`NoUncoveredObservedEffect` and `HXferReq`. The contract admits every value, so every request
satisfies `HName` and `EReq.ValidWrites`; the second step of the first run stores the authority 1
in leaf 5. -/
theorem witness_obs_premises :
    (∀ x ∈ OWS.steps OWS.T (OWS.progC OWS.T) 12,
      NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1 ∧
      HXferReq kAtomic (gK ty0) x.req x.pre.1 x.post.1) ∧
    (∀ x ∈ OWS.steps OWS.T (OWS.progD OWS.T) 9,
      NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1 ∧
      HXferReq kAtomic (gK ty0) x.req x.pre.1 x.post.1) ∧
    (∃ x, (OWS.steps OWS.T (OWS.progC OWS.T) 12)[1]? = some x ∧
      storedIn x.req x.pre.1 5 = some 1) ∧
    (∀ (r : EReq) (s : RefState), HName (gK ty0) id r s) ∧
    (EReq.store 0 [4] none fun _ => 7).ValidWrites (gK ty0) := by
  have hx : (OWS.steps OWS.T (OWS.progC OWS.T) 12)[1]? =
      some (OWS.steps OWS.T (OWS.progC OWS.T) 12)[1] :=
    List.getElem?_eq_getElem (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, ⟨_, hx, by decide +kernel⟩,
    fun _ _ _ _ _ => .inl rfl, fun _ _ => .inl rfl⟩

/-! ## The two instances on one state (B1.4.1.4) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: the hypotheses of `stores_differ_sync` and `stores_differ_stored` are inhabited**
(B1.4.1.4). On the initial state, the store `bV0` has the domain `VDom` and the store `OW42.V0`
has the domain `VDomO`; the `Synchronized` leaf 3 is in `VDom`, and the two stores differ at it.
On the state of `witness_obs_write_stored` before the write, a store of domain `VDom` and the
store of the instance differ at leaf 5, which is in `VDomO` and holds a stored authority. -/
theorem witness_stores_differ :
    (VInv kAtomic (SC.ofS3 (S3.init atomicStatics)) bV0 ∧
      VInvO kAtomic (SC.ofS3 (S3.init atomicStatics)) OW42.V0 ∧
      VDom kAtomic (SC.ofS3 (S3.init atomicStatics)) 3 ∧ SyncLeaf kAtomic 3 ∧
      bV0 3 ≠ OW42.V0 3) ∧
    (VInv kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1
        (fun l => if VDom kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 l then some 0
          else none) ∧
      VInvO kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1
        (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.2 ∧
      VDomO kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 5 ∧
      StoredAccess (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 5 ∧
      (if VDom kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 5 then some 0 else none) ≠
        (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.2 5) := by
  have hv : VInv kAtomic (SC.ofS3 (S3.init atomicStatics)) bV0 :=
    vinv_of_seven rfl (by decide +kernel) fun _ h => bV0_none h
  have hd : VDom kAtomic (SC.ofS3 (S3.init atomicStatics)) 3 := by decide +kernel
  have hok : OWS.runs OWS.T (OWS.progA OWS.T) 6 := by decide +kernel
  have hall : OWS.domSteps OWS.T (OWS.progA OWS.T) 6 := by decide +kernel
  have hv' : VInv kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1
      (fun l => if VDom kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 l then some 0
        else none) := by
    intro l
    by_cases h : VDom kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 l <;> simp [h]
  have hvo := OWS.run_vinvO hok hall
  have hdo : VDomO kAtomic (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 5 := by decide +kernel
  have hs : StoredAccess (OWS.fin OWS.T (OWS.progA OWS.T) 6).st.1.1 5 := by decide +kernel
  exact ⟨⟨hv, v0_vinvO, hd, by decide, stores_differ_sync hv v0_vinvO hd (by decide)⟩,
    hv', hvo, hdo, hs, stores_differ_stored hv' hvo hdo hs⟩

/-! ## The fragment of the comparison of the two instances (B1.4.1.4) -/

namespace OWPlain

/-- The observation contract: the raw contract. -/
abbrev K0 : TyContract := rawK (gK ty0)
/-- The type contracts of the instance on the statics of `W10.kA`. -/
abbrev T : TypeContracts := obsContracts W10.kA (gK ty0)
/-- The deferred effect of the instance on the statics of `W10.kA`. -/
abbrev D : DeferredV := obsD W10.kA id
/-- The instance on the statics of `W10.kA`, which have one `Atomic` leaf and no `Synchronized`
leaf. -/
abbrev I : OpInterface := obsInterface W10.kA mutexLayout K0 T D

/-- An atomic `store` of 1 on the unit of leaf 0, then a `readShared` of it. -/
def prog : Prog I :=
  .seq (.op (fun _ => ⟨.store 0 [0] (some .relaxed) fun _ => 1, rfl⟩) (fun _ => 0) none .trap)
    (.op (fun _ => ⟨.readShared 0 0 .relaxed, rfl⟩) (fun _ => 0) (some 0) .trap)

/-- Context 0 alone; its read observes 1. -/
def sched : List (Move I) :=
  List.replicate 4 ⟨0, rawPickO W10.kA (gK ty0) (fun _ => 1) (fun _ => 0) false⟩

/-- The first configuration, with the empty store. -/
abbrev ini : Config I := obsInit W10.kA mutexLayout K0 T D W10.statics (fun _ => none) prog

/-- The executor follows the schedule. -/
def ok : Bool :=
  (obsIExec W10.kA mutexLayout K0 T D).eok (noRealFail I) (obsResult W10.kA mutexLayout K0 T D)
    .localStop ini sched

/-- The operation steps of the run. -/
abbrev steps : List (ObsRec W10.kA K0) :=
  obsRecs ini.st ((obsIExec W10.kA mutexLayout K0 T D).etrace (noRealFail I)
    (obsResult W10.kA mutexLayout K0 T D) .localStop ini sched)

end OWPlain

set_option maxHeartbeats 4000000 in
/-- **Witness: the fragment of `ochain_chain` is inhabited** (B1.4.1.4). The statics of `W10.kA`
have no `Synchronized` leaf. The run of an atomic `store` and a `readShared` has two steps, which
form a chain of the instance; no state of the chain has a stored authority and no step stores
one, so the steps satisfy `PlainSteps`. By `ochain_chain` they form a chain of the instance
`evalInterface` under the contracts `domContracts` and the deferred effect `storeD`, for every
residual content. -/
theorem witness_plain_fragment :
    (∀ l, ¬ SyncLeaf W10.kA l) ∧ OWPlain.ok = true ∧ OWPlain.steps.length = 2 ∧
    OChain mutexLayout OWPlain.T OWPlain.D OWPlain.ini.st OWPlain.steps ∧
    PlainSteps (OWPlain.steps.map ObsRec.toE) ∧
    ∀ resid : Nat → Nat → Nat, Chain mutexLayout (domContracts W10.kA (gK ty0))
      (storeD W10.kA resid) OWPlain.ini.st (OWPlain.steps.map ObsRec.toE) := by
  have hS : ∀ l, ¬ SyncLeaf W10.kA l := fun l h => by
    have h' : (if l = 0 then some (Discipline.atomic 4 4) else none) = some .synchronized := h
    split at h' <;> cases h'
  have hok : OWPlain.ok = true := by decide +kernel
  have hch : OChain mutexLayout OWPlain.T OWPlain.D OWPlain.ini.st OWPlain.steps :=
    obsRecs_chain (IExec.erun_of_ok _ _ _ hok)
  have hc : ∀ x ∈ OWPlain.steps, (∀ y ∈ x.pre.1.1.A, y.origin = none) ∧
      (∀ y ∈ x.post.1.1.A, y.origin = none) ∧
      storeTarget (eLabel x.req x.ctx x.obs.1) = none := by decide +kernel
  have hpl : PlainSteps (OWPlain.steps.map ObsRec.toE) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3⟩ := hc y hy
    exact ⟨no_stored_of_roots h1, no_stored_of_roots h2, fun l =>
      (storedIn_none_iff y.req y.ctx y.obs.1 y.pre.1 l).2 (by rw [h3]; exact fun e => by cases e)⟩
  exact ⟨hS, hok, by decide +kernel, hch, hpl, fun _ => ochain_chain hS hch hpl⟩

end Ern.ControlFlow
