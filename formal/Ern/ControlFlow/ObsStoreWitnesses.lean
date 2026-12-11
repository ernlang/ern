import Ern.ControlFlow.ObsWitnessBase
import Ern.ControlFlow.ObsStoreObserved
import Ern.ControlFlow.ObsCompare
import Ern.ControlFlow.PremiseWitnesses

/-!
# Witnesses on the logical store of the instance with observed leaves

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

Executable witnesses on the statics of `kAtomic`, in which leaf 1 is `Atomic`, leaf 3 is
`Synchronized`, leaf 4 is `Confined` and leaf 5 has no discipline:

* the second clause of the write contract and the premise `SharedWriteFreeO` are necessary to
  `StoredRepr`, and `VInvO` holds without them (Spec 1 §67.3, §68.3);
* the content of a leaf after `store` then `release`, the stale name, and a second `store` into
  the same target (Spec 1 §62, §65.2);
* an O8 `store` into a `Synchronized` leaf is a successful step of the reference, and no
  justified observation of the leaf is the representation of the stored name (C36).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## Checks on a state of the statics of `kAtomic` -/

/-- The initial store `OW42.V0` has the domain `VDomO` on the initial state. -/
theorem v0_vinvO : VInvO kAtomic (SC.ofS3 (S3.init atomicStatics)) OW42.V0 := by
  intro l
  unfold OW42.V0
  by_cases hd : VDomO kAtomic (SC.ofS3 (S3.init atomicStatics)) l
  · simp only [hd, ↓reduceIte, iff_true]
    have hlt : l < 7 := hd.2.1.lt
    have h7 : ∀ l, l < 7 → VDomO kAtomic (SC.ofS3 (S3.init atomicStatics)) l →
        (bV0 l).isSome = true := by decide +kernel
    exact h7 l hlt hd
  · simp only [hd, ↓reduceIte, iff_false]
    exact fun h => Bool.noConfusion h

/-- `StoredRepr` from a check bounded by the authorities and the places of the state. -/
theorem storedRepr_of_check {ks : KShared} {rep : Nat → Nat} {s : SC} {V : VStore}
    (h : ∀ b ∈ List.range s.A.length, ∀ l ∈ List.range s.P.length,
      StoredBy s l b → VDomO ks s l → V l = some (rep b)) : StoredRepr rep ks s V := by
  intro l b hb hd
  obtain ⟨y, hy, _⟩ := storedBy_iff.1 hb
  exact h b (List.mem_range.2 (lt_of_getElem? hy)) l (List.mem_range.2 hd.2.1.lt) hb hd

/-- A state whose authorities are all roots has no stored authority. -/
theorem no_stored_of_roots {s : SC} (h : ∀ y ∈ s.A, y.origin = none) (l : Nat) :
    ¬ StoredAccess s l := fun ⟨_, _, hb⟩ => by
  obtain ⟨y, hy, _, ho, _⟩ := storedBy_iff.1 hb
  exact ho (h y (List.mem_of_getElem? hy))

instance {ks : KShared} {K' : TyContract} [DecidableEq K'.Ty] (r : EReq) (s s' : RefState) :
    Decidable (HXferReq ks K' r s s') := by
  cases r with
  | kernel op w => cases op <;> unfold HXferReq <;> infer_instance
  | _ => unfold HXferReq <;> infer_instance

namespace OWS

/-- The deferred effect of the instance, with the identity as passive representation. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance, on a contract that admits every value. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK ty0)
/-- The type contracts without the second clause of the write contract. -/
abbrev Tn : TypeContracts := obsContractsNoHold kAtomic (gK ty0)

/-- Context 0 alone takes `n` moves; an observation is 1 for an `Atomic` unit and `gs` for a
`Synchronized` leaf. -/
def sch (T : TypeContracts) (n : Nat) (gs : Nat := 1) : List (Move (owI ty0 T D)) :=
  List.replicate n (owMv ty0 T D 0 (fun _ => 1) (fun _ => gs))

/-- The first configuration. -/
abbrev ini (T : TypeContracts) (p : Prog (owI ty0 T D)) : Config (owI ty0 T D) :=
  owInit ty0 T D OW42.V0 p

/-- The executor follows `n` moves. -/
abbrev runs (T : TypeContracts) (p : Prog (owI ty0 T D)) (n : Nat) (gs : Nat := 1) : Prop :=
  owOk ty0 T D OW42.V0 p (sch T n gs) .localStop = true

/-- The configuration after `n` moves. -/
abbrev fin (T : TypeContracts) (p : Prog (owI ty0 T D)) (n : Nat) (gs : Nat := 1) :
    Config (owI ty0 T D) :=
  owFinal ty0 T D OW42.V0 p (sch T n gs) .localStop

/-- The operation steps of the first `n` moves. -/
abbrev steps (T : TypeContracts) (p : Prog (owI ty0 T D)) (n : Nat) (gs : Nat := 1) :
    List (ObsRec kAtomic (rawK (gK ty0))) :=
  owSteps ty0 T D OW42.V0 p (sch T n gs) .localStop

/-- Every step of the first `n` moves satisfies `DomStepO`. -/
abbrev domSteps (T : TypeContracts) (p : Prog (owI ty0 T D)) (n : Nat) : Prop :=
  StepsAll (DomStepO kAtomic mutexLayout (rawK (gK ty0)) T D (gK ty0)) (ini T p)
    (owTrace ty0 T D OW42.V0 p (sch T n) .localStop)

/-- **B1.4.1.4**: a run whose steps satisfy `DomStepO` ends in a state that satisfies the domain
invariant: it is `orun_vinvO` from the initial state. -/
theorem run_vinvO {T : TypeContracts} {p : Prog (owI ty0 T D)} {n : Nat} (hok : runs T p n)
    (hall : domSteps T p n) : VInvO kAtomic (fin T p n).st.1.1 (fin T p n).st.2 :=
  (orun_vinvO (testKS_dd _ _ _) (owPreExec hok) hall
    (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1 v0_vinvO).2

/-- `derive` of an authority, of identity 1, over leaf 2; O8 `store` of it into leaf 5; an
ordinary write of 7 in leaf 5 through the root authority. -/
def progA (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.write 0 [5]) fun _ => 7)]

/-- An ordinary write of 7 in leaf 5, which holds no authority. -/
def progF (T : TypeContracts) : Prog (owI ty0 T D) :=
  owOp ty0 T D (.kernel (.write 0 [5]) fun _ => 7)

/-- `derive`; O8 `store` of the authority 1 into the `Confined` leaf 4; a non-atomic O11 `store`
of 7 in leaf 4 through the root authority. -/
def progB (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 4) ()),
    owOp ty0 T D (.store 0 [4] none fun _ => 7)]

/-- A non-atomic O11 `store` of 7 in leaf 4, which holds no authority. -/
def progG (T : TypeContracts) : Prog (owI ty0 T D) :=
  owOp ty0 T D (.store 0 [4] none fun _ => 7)

/-- A read of leaf 2 through the authority whose name is the content of variable 0. -/
def useName (T : TypeContracts) : Prog (owI ty0 T D) :=
  .op (fun env => ⟨.kernel (.read (env 0) [2]) (), rfl⟩) (fun _ => 0) (some 1) .trap

/-- `derive`; O8 `store` of the authority 1 into leaf 5; O3 `release` of it; a read of leaf 5,
bound to variable 0; a read through the name that was read. -/
def progC (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.release 1) ()),
    owOp ty0 T D (.kernel (.read 0 [5]) ()) (x := some 0), useName T]

/-- The program `progC` without the `release`. -/
def progU (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.read 0 [5]) ()) (x := some 0), useName T]

/-- Two authorities, of identities 1 and 2, stored one after the other into leaf 5. -/
def progT (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.derive 0 [1] .modify) ()),
    owOp ty0 T D (.kernel (.store 2 5) ())]

/-- `derive`; O8 `store` of the authority 1 into the `Synchronized` leaf 3; a read of leaf 3. -/
def progE (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 3) ()),
    owOp ty0 T D (.kernel (.read 0 [3]) ()) (x := some 0)]

/-- `alloc` with the provider 4 and the owner 5; a write and a read of the allocated leaf 7; a
read of the owner leaf. -/
def progR (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.alloc 4 5 [(none, 0)]) ()),
    owOp ty0 T D (.kernel (.write 1 [7]) fun _ => 9),
    owOp ty0 T D (.kernel (.read 1 [7]) ()) (x := some 0),
    owOp ty0 T D (.kernel (.read 0 [5]) ()) (x := some 1)]

/-- In a frame with one local leaf, of identity 7: `transfer` of leaf 5 into the local, a read of
the local, then the frame exit. -/
def progD (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (bseq [owOp ty0 T D (.kernel (.transfer 5 7) ()),
        owOp ty0 T D (.kernel (.read 2 [7]) ()) (x := some 0)])]

end OWS

/-! ## The second clause of the write contract (Spec 1 §67.3; B1.4.3) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: the second clause of the write contract is necessary to `StoredRepr`** (Spec 1
§67.3; B1.4.3). Leaf 5 holds the stored authority 1 and has the content `rep 1`. Under the
contracts without the second clause, the ordinary write of 7 in leaf 5 is a successful step:
`StoredRepr` held before it and fails after it, at leaf 5, whose content is 7; the steps satisfy
`DomStepO` and the domain invariant `VInvO` still holds. Under the contracts of the instance the
same write is of class `reject`. -/
theorem witness_obs_write_stored :
    OWS.runs OWS.Tn (OWS.progA OWS.Tn) 7 ∧
    StoredRepr id kAtomic (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 6).st.1.1
      (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 6).st.2 ∧
    StoredBy (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.1.1 5 1 ∧
    VDomO kAtomic (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.1.1 5 ∧
    (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.2 5 = some 7 ∧
    ¬ StoredRepr id kAtomic (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.1.1
      (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.2 ∧
    OWS.domSteps OWS.Tn (OWS.progA OWS.Tn) 7 ∧
    VInvO kAtomic (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.1.1
      (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.2 ∧
    OWS.runs OWS.T (OWS.progA OWS.T) 6 ∧
    (OWS.fin OWS.T (OWS.progA OWS.T) 6).PendingReject 0 := by
  have hok : OWS.runs OWS.Tn (OWS.progA OWS.Tn) 7 := by decide +kernel
  have hall : OWS.domSteps OWS.Tn (OWS.progA OWS.Tn) 7 := by decide +kernel
  have hb : StoredBy (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.1.1 5 1 := by decide +kernel
  have hd : VDomO kAtomic (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.1.1 5 := by decide +kernel
  have hv : (OWS.fin OWS.Tn (OWS.progA OWS.Tn) 7).st.2 5 = some 7 := by decide +kernel
  refine ⟨hok, storedRepr_of_check (by decide +kernel), hb, hd, hv, fun h => ?_, hall,
    OWS.run_vinvO hok hall, by decide +kernel,
    ⟨.kernel (.write 0 [5]) fun _ => 7, fronts_of_front? (by rfl),
      fun _ => .inl (by decide +kernel)⟩⟩
  have e := h 5 1 hb hd
  rw [hv] at e
  exact absurd e (by decide)

set_option maxHeartbeats 4000000 in
/-- **Twin: an ordinary write of a leaf that holds no authority** (Spec 1 §67.3). Under the
contracts of the instance the write of 7 in leaf 5 is a successful step; the state before it has
no stored authority, the content of leaf 5 is 7 after it, and `StoredRepr` holds. -/
theorem witness_obs_write_free :
    OWS.runs OWS.T (OWS.progF OWS.T) 1 ∧
    (∀ l, ¬ StoredAccess (OWS.ini OWS.T (OWS.progF OWS.T)).st.1.1 l) ∧
    (OWS.fin OWS.T (OWS.progF OWS.T) 1).st.2 5 = some 7 ∧
    StoredRepr id kAtomic (OWS.fin OWS.T (OWS.progF OWS.T) 1).st.1.1
      (OWS.fin OWS.T (OWS.progF OWS.T) 1).st.2 :=
  ⟨by decide +kernel, no_stored_of_roots (by decide +kernel), by decide +kernel,
    storedRepr_of_check (by decide +kernel)⟩

/-! ## The premise on the shared writes (Spec 1 §68.3; B1.4.3) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: `SharedWriteFreeO` is necessary to `StoredRepr`** (Spec 1 §68.3; B1.4.3). The
`Confined` leaf 4 holds the stored authority 1 and has the content `rep 1`. Under the contracts of
the instance, the non-atomic O11 `store` of 7 in leaf 4 is a successful step: no contract of
`TypeContracts` reads it. The step does not satisfy `SharedWriteFreeO`; `StoredRepr` held before
it and fails after it, at leaf 4, whose content is 7; the steps satisfy `DomStepO` and the domain
invariant `VInvO` still holds. -/
theorem witness_obs_shared_stored :
    OWS.runs OWS.T (OWS.progB OWS.T) 7 ∧
    StoredRepr id kAtomic (OWS.fin OWS.T (OWS.progB OWS.T) 6).st.1.1
      (OWS.fin OWS.T (OWS.progB OWS.T) 6).st.2 ∧
    (∃ x, (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2]? = some x ∧ ¬ x.req.OrdinaryWrite ∧
      x.req.written x.obs.1 4 = some 7 ∧ StoredAccess x.pre.1.1 4 ∧
      ¬ SharedWriteFreeO x.req x.obs.1 x.pre.1.1) ∧
    StoredBy (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.1.1 4 1 ∧
    VDomO kAtomic (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.1.1 4 ∧
    (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.2 4 = some 7 ∧
    ¬ StoredRepr id kAtomic (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.1.1
      (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.2 ∧
    OWS.domSteps OWS.T (OWS.progB OWS.T) 7 ∧
    VInvO kAtomic (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.1.1
      (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.2 := by
  have hok : OWS.runs OWS.T (OWS.progB OWS.T) 7 := by decide +kernel
  have hall : OWS.domSteps OWS.T (OWS.progB OWS.T) 7 := by decide +kernel
  have hb : StoredBy (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.1.1 4 1 := by decide +kernel
  have hd : VDomO kAtomic (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.1.1 4 := by decide +kernel
  have hv : (OWS.fin OWS.T (OWS.progB OWS.T) 7).st.2 4 = some 7 := by decide +kernel
  have hx : (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2]? =
      some (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have h1 : ¬ (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2].req.OrdinaryWrite := by decide +kernel
  have h2 : (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2].req.written
      (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2].obs.1 4 = some 7 := by decide +kernel
  have h3 : StoredAccess (OWS.steps OWS.T (OWS.progB OWS.T) 7)[2].pre.1.1 4 := by
    decide +kernel
  refine ⟨hok, storedRepr_of_check (by decide +kernel),
    ⟨_, hx, h1, h2, h3, fun h => h h1 4 (by rw [h2]; exact fun e => by cases e) h3⟩,
    hb, hd, hv, fun h => ?_, hall, OWS.run_vinvO hok hall⟩
  have e := h 4 1 hb hd
  rw [hv] at e
  exact absurd e (by decide)

set_option maxHeartbeats 4000000 in
/-- **Twin: a non-atomic O11 `store` into a leaf that holds no authority** (Spec 1 §68.3). The
`store` of 7 in the `Confined` leaf 4 is a successful step; the state before it has no stored
authority, so the step satisfies `SharedWriteFreeO`: the premise is inhabited. The content of
leaf 4 is 7 after it and `StoredRepr` holds. -/
theorem witness_obs_shared_free :
    OWS.runs OWS.T (OWS.progG OWS.T) 1 ∧
    (∀ o : EObs kAtomic (rawK (gK ty0)) (.store 0 [4] none fun _ => 7),
      SharedWriteFreeO (.store 0 [4] none fun _ => 7) o
        (OWS.ini OWS.T (OWS.progG OWS.T)).st.1.1) ∧
    (OWS.fin OWS.T (OWS.progG OWS.T) 1).st.2 4 = some 7 ∧
    StoredRepr id kAtomic (OWS.fin OWS.T (OWS.progG OWS.T) 1).st.1.1
      (OWS.fin OWS.T (OWS.progG OWS.T) 1).st.2 :=
  ⟨by decide +kernel, fun _ _ l _ => no_stored_of_roots (by decide +kernel) l, by decide +kernel,
    storedRepr_of_check (by decide +kernel)⟩

/-! ## A stored name after the release of its authority (Spec 1 §62, §65.2; B1.4.3) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: `store`, `release`, read, then use of the stale name** (Spec 1 §62, §65, §66.2;
B1.4.3). After the O8 `store` of the authority 1 into leaf 5, leaf 5 is in the domain, holds the
authority and has the content `rep 1`. After the O3 `release` of the authority, leaf 5 is still
in the domain with the same content and holds no stored authority; the read of leaf 5 returns
`rep 1`. The read through the name that was read is of class `reject`: the authority is no longer
active. -/
theorem witness_obs_store_release :
    OWS.runs OWS.T (OWS.progC OWS.T) 12 ∧
    (∃ x, (OWS.steps OWS.T (OWS.progC OWS.T) 12)[1]? = some x ∧ StoredBy x.post.1.1 5 1 ∧
      VDomO kAtomic x.post.1.1 5 ∧ x.post.2 5 = some 1) ∧
    VDomO kAtomic (OWS.fin OWS.T (OWS.progC OWS.T) 10).st.1.1 5 ∧
    (OWS.fin OWS.T (OWS.progC OWS.T) 10).st.2 5 = some 1 ∧
    ¬ StoredAccess (OWS.fin OWS.T (OWS.progC OWS.T) 10).st.1.1 5 ∧
    (OWS.fin OWS.T (OWS.progC OWS.T) 12).envAt 0 0 = some 1 ∧
    (OWS.fin OWS.T (OWS.progC OWS.T) 12).PendingReject 0 := by
  have hx : (OWS.steps OWS.T (OWS.progC OWS.T) 12)[1]? =
      some (OWS.steps OWS.T (OWS.progC OWS.T) 12)[1] :=
    List.getElem?_eq_getElem (by decide +kernel)
  refine ⟨by decide +kernel, ⟨_, hx, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨.kernel (.read 1 [2]) (), fronts_of_front? (by rfl), fun _ => .inr ?_⟩⟩
  show opStepC kAtomic.toK (.read 1 [2]) 0 (OWS.fin OWS.T (OWS.progC OWS.T) 12).st.1.1 .reject
  exact ⟨.reject, .reject (by decide +kernel), rfl⟩

set_option maxHeartbeats 4000000 in
/-- **Twin: the use of the name before the release** (Spec 1 §66.2). Without the `release`, the
read through the name read in leaf 5 is a successful step, the fourth of the run: the authority
is still active and leaf 5 still holds it. -/
theorem witness_obs_name_live :
    OWS.runs OWS.T (OWS.progU OWS.T) 10 ∧ (OWS.steps OWS.T (OWS.progU OWS.T) 10).length = 4 ∧
    (OWS.fin OWS.T (OWS.progU OWS.T) 9).envAt 0 0 = some 1 ∧
    StoredAccess (OWS.fin OWS.T (OWS.progU OWS.T) 10).st.1.1 5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: a second `store` into a target that holds an authority** (Spec 1 §65.2). Leaf 5
holds the stored authority 1, which is active. The O8 `store` of the authority 2 into leaf 5 is of
class `reject`, by `store_held_reject`. -/
theorem witness_obs_store_twice :
    OWS.runs OWS.T (OWS.progT OWS.T) 9 ∧
    StoredBy (OWS.fin OWS.T (OWS.progT OWS.T) 9).st.1.1 5 1 ∧
    (OWS.fin OWS.T (OWS.progT OWS.T) 9).PendingReject 0 := by
  have hb : StoredBy (OWS.fin OWS.T (OWS.progT OWS.T) 9).st.1.1 5 1 := by decide +kernel
  obtain ⟨y, hy, hact, _, hh⟩ := storedBy_iff.1 hb
  exact ⟨by decide +kernel, hb, .kernel (.store 2 5) (), fronts_of_front? (by rfl),
    fun _ => .inr (store_held_reject (ks := kAtomic) hy hact hh)⟩

/-! ## An O8 `store` into a `Synchronized` leaf (B1.4.1.4; C36) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: `NoUncoveredObservedEffect` is necessary** (B1.4.1.4; C36; Spec 1 §65). The O8
`store` of the authority 1 into the `Synchronized` leaf 3 is a successful step of the reference:
leaf 3 holds the stored authority after it. The step does not satisfy
`NoUncoveredObservedEffect`. No step of the run fixes leaf 3, so, for every graph and every
correspondence, every justified value of leaf 3 is its declared initial content 0, and 0 is
justified at the read; it is never the representation `rep 1 = 1` of the stored name. The read
of the run observes 0. Leaf 3 is not in the domain of the store, which has no content for it. -/
theorem witness_obs_sync_store :
    SyncLeaf kAtomic 3 ∧ OWS.runs OWS.T (OWS.progE OWS.T) 7 0 ∧
    (∃ x, (OWS.steps OWS.T (OWS.progE OWS.T) 7 0)[1]? = some x ∧ StoredBy x.post.1.1 3 1 ∧
      ¬ NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1) ∧
    (∀ {E U V S : Type} (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (j v : Nat),
      Justified kAtomic (OWS.ini OWS.T (OWS.progE OWS.T)).st
        (OWS.steps OWS.T (OWS.progE OWS.T) 7 0) G ρ OW42.init0 j 3 v → v = 0) ∧
    (∀ {E U V S : Type} (G : Events.Graph E Nat U V S) (ρ : StepEvents E),
      Justified kAtomic (OWS.ini OWS.T (OWS.progE OWS.T)).st
        (OWS.steps OWS.T (OWS.progE OWS.T) 7 0) G ρ OW42.init0 2 3 0) ∧
    id 1 ≠ OW42.init0 3 ∧
    (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).envAt 0 0 = some 0 ∧
    StoredAccess (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).st.1.1 3 ∧
    ¬ VDomO kAtomic (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).st.1.1 3 ∧
    (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).st.2 3 = none := by
  have hx : (OWS.steps OWS.T (OWS.progE OWS.T) 7 0)[1]? =
      some (OWS.steps OWS.T (OWS.progE OWS.T) 7 0)[1] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hn : ∀ k ∈ List.range (OWS.steps OWS.T (OWS.progE OWS.T) 7 0).length,
      fixS kAtomic (OWS.steps OWS.T (OWS.progE OWS.T) 7 0) 3 k = none := by decide +kernel
  have he : InitEligible (OWS.ini OWS.T (OWS.progE OWS.T)).st
      (OWS.steps OWS.T (OWS.progE OWS.T) 7 0) 2 3 := initEligible_iff.2 (by decide +kernel)
  exact ⟨by decide, by decide +kernel, ⟨_, hx, by decide +kernel, by decide +kernel⟩,
    fun _ _ _ _ h => justified_init_of_no_fix hn h,
    fun _ _ => justified_init_of_eligible hn he, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Ern.ControlFlow
