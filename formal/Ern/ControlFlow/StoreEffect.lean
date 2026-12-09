import Ern.ControlFlow.StoreDomain

/-!
# Evaluation model: the deferred effect on the logical store and the type contracts

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

* `xferSource`, `storeD` (B1.4.5; Spec 1 §59): an instance of the parameter `DeferredV` of the
  enriched instance, for the requests of `EReq.Deferred`, by one principle: the store is
  restricted to the domain `VDom` of the successor; a leaf that stays in the domain keeps its
  content; a leaf that enters it receives the content of the corresponding source leaf of a
  transfer (Spec 1 §63; C5) or a residual content when it stops holding a stored authority.
* `domContracts` (Spec 1 §15.4, §16.4, §66.3, §67.3, §82.3): an instance of the parameter
  `TypeContracts`.
* `store_kept`, `erun_store_kept` (B1.4.5): a leaf in the domain before and after a step that
  does not write it keeps its content.
* `WriteAcc`, `vinv_of_writeAcc`, `EntryCovered`, `vinv_of_entryCovered`, `NoGain`,
  `entryCovered_of_noGain` (B1.4.1.4, B1.4.5): the preservation of the domain invariant by a step
  reduced to conditions on the inherited states.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-! ## The deferred effect (B1.4.5) -/

/-- The source leaf whose content the step of a request moves into leaf `l` (B1.4.5): for a
`transfer` (Spec 1 §63), the leaf of the source that corresponds to `l`; for a by-value `spawn`
(C5), the same for the first of its transfers that has one, read on the places of the successor,
where the destinations exist. No other request moves a content. -/
def xferSource : EReq → RefState → RefState → Nat → Option Nat
  | .kernel (.transfer src dst) _, s, _, l =>
    (footprint s.1.P src).find? fun l' => decide (corr s.1.P src dst l' = some l)
  | .spawnVal _ _ vs, _, s', l =>
    vs.findSome? fun v =>
      (footprint s'.1.P v.1).find? fun l' => decide (corr s'.1.P v.1 v.2 l' = some l)
  | _, _, _, _ => none

/-- **The deferred effect of the fragment** (B1.4.5; Spec 1 §59), an instance of `DeferredV`, a
function of the request, the inherited state, its successor and the store:

* a leaf outside `VDom` of the successor has no content;
* a leaf in `VDom` before and after keeps its content;
* a leaf that enters `VDom` and held a stored authority, being already a usable `Init` leaf,
  receives the residual content `resid a l` of the authority `a` it held;
* another leaf that enters `VDom` receives the content of its source leaf `xferSource`, and none
  when it has no source.

The residual content `resid` is a parameter that nothing interprets, a function of the identity
of the authority and of the leaf. -/
def storeD (ks : KShared) (resid : Nat → Nat → Nat) : DeferredV := fun r _ s s' V l =>
  if VDom ks s'.1 l then
    if VDom ks s.1 l then V l
    else if StoredAccess s.1 l ∧ isLeaf s.1.P l ∧ s.1.flat.Usable l ∧ s.1.I l = .init then
      (storedName s.1 l).map fun a => resid a l
    else (xferSource r s s' l).bind V
  else none

/-- B1.4.5: after a deferred step the store is restricted to `VDom` of the successor. -/
theorem storeD_dom {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {s s' : RefState} {V : VStore}
    {l : Nat} (h : (storeD ks resid r c s s' V l).isSome = true) : VDom ks s'.1 l := by
  unfold storeD at h
  split at h
  · assumption
  · cases h

/-- B1.4.5: a leaf in `VDom` before and after a deferred step keeps its content. -/
theorem storeD_keep {resid : Nat → Nat → Nat} (r : EReq) (c : Nat) {s s' : RefState} (V : VStore)
    {l : Nat} (h : VDom ks s.1 l) (h' : VDom ks s'.1 l) : storeD ks resid r c s s' V l = V l := by
  simp only [storeD, h, h', ↓reduceIte]

/-! ## The type contracts (Spec 1 §66.3, §67.3) -/

/-- **The type contracts of the fragment** (Spec 1 §15.4, §16.4, §66.3, §67.3, §82.3), an instance
of `TypeContracts`:

* read: every leaf of the region that is in `VDom` has in the store a content that is a valid
  value of its declared type (Spec 1 §15.4, §66.3);
* write: every content written is a valid value of the declared type of its leaf, `Atomic` or not
  (Spec 1 §16.4, §67.3), and no written leaf holds a stored authority (Spec 1 §82.3).

The contract of the read reads the logical store: it does not satisfy
`TypeContracts.StoreFree`. -/
def domContracts (ks : KShared) (K : TyContract) : TypeContracts where
  readOK st V _ _ ls :=
    ∀ l ∈ ls, VDom ks st.1 l → OptP (V l) (fun v => K.Valid (K.tyOf l) v) False
  writeOK st _ _ _ ls w :=
    (∀ l ∈ ls, K.Valid (K.tyOf l) (w l)) ∧ ∀ l ∈ ls, ¬ StoredAccess st.1 l
  readDec _ _ _ _ _ := inferInstance
  writeDec _ _ _ _ _ _ := inferInstance

/-- The contract of the read of `domContracts`, as the existence of a valid content. -/
theorem domContracts_read_iff {st : RefState} {V : VStore} {c a : Nat} {ls : List Nat} :
    (domContracts ks K).readOK st V c a ls ↔
      ∀ l ∈ ls, VDom ks st.1 l → ∃ v, V l = some v ∧ K.Valid (K.tyOf l) v := by
  refine forall_congr' fun l => forall_congr' fun _ => forall_congr' fun _ => ?_
  cases h : V l with
  | none => exact ⟨fun h' => False.elim h', fun ⟨_, e, _⟩ => by cases e⟩
  | some v => exact ⟨fun h' => ⟨v, rfl, h'⟩, fun ⟨_, e, h'⟩ => Option.some.inj e ▸ h'⟩

/-! ## Contents kept (B1.4.5) -/

variable {D : DeferredV}

/-- **B1.4.5**: on the enriched instance with the deferred effect `storeD`, a leaf that is in
`VDom` before and after a successful step that does not write it keeps its content in the logical
store. Fragment: every request, every type contracts, every residual content. -/
theorem store_kept {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st') {l : Nat}
    (hd : VDom ks st.1.1 l) (hd' : VDom ks st'.1.1 l) (hw : r.written o l = none) :
    st'.2 l = st.2 l := by
  rw [h.2.2]
  unfold updateV
  cases hr : r.Deferred with
  | true => simp only [↓reduceIte]; exact storeD_keep r c st.2 hd hd'
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hw]

/-- The step with the label `lbl` writes no content in leaf `l` (B1.4.5). -/
def NotWritten (D : DeferredV) (l : Nat) : StepLabel (evalInterface ks L K T D) → Prop
  | .op _ r o _ => r.written o l = none
  | _ => True

/-- B1.4.5: a step with results that does not write leaf `l`, in `VDom` before and after it,
keeps the content of `l`. -/
theorem estep_store_kept {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))}
    {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
    {lbl : StepLabel (evalInterface ks L K T (storeD ks resid))} (h : EStep P R cfg lbl cfg')
    {l : Nat} (hd : VDom ks cfg.st.1.1 l) (hd' : VDom ks cfg'.st.1.1 l)
    (hw : NotWritten (storeD ks resid) l lbl) : cfg'.st.2 l = cfg.st.2 l := by
  cases lbl with
  | ctl c => rw [estep_ctl_state h id]
  | fail c r o => rw [estep_ctl_state h id]
  | op c r o w => exact store_kept h.op_state hd hd' hw

/-- **B1.4.5; Spec 1 §78, §86**: along a run with results at every configuration of which leaf `l`
is in `VDom`, and no step of which writes `l`, the content of `l` in the logical store is
unchanged. The steps of the run are arbitrary otherwise: in particular the release of a view, a
`reset` and a new `issue` on an administered leaf that stays in `VDom`. Fragment: the enriched
instance with `storeD`, every result function, both readings of the scope of a trap. -/
theorem erun_store_kept {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) ×
      Config (evalInterface ks L K T (storeD ks resid)))}
    (h : ERun P R pol cfg tr cfg') {l : Nat} (hd : VDom ks cfg.st.1.1 l)
    (hds : ∀ x ∈ tr, VDom ks x.2.st.1.1 l)
    (hw : ∀ x ∈ tr, NotWritten (storeD ks resid) l x.1) : cfg'.st.2 l = cfg.st.2 l := by
  induction h with
  | nil => rfl
  | @cons cfg cfg₁ cfg₂ lbl tr hs _ ih =>
    have h1 : VDom ks cfg₁.st.1.1 l := hds (lbl, cfg₁) List.mem_cons_self
    exact (ih h1 (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      fun x hx => hw x (List.mem_cons_of_mem _ hx)).trans
      (estep_store_kept hs.2 hd h1 (hw (lbl, cfg₁) List.mem_cons_self))

/-! ## The domain invariant along a step (B1.4.1.4, B1.4.5) -/

/-- The account of the domain by the writes of a request whose effect on the store is stated by
`updateV` (B1.4.5), between the inherited state `s` and its successor `s'`: a leaf that the step
writes and that is not `Atomic` is in `VDom` of the successor; every other leaf is in `VDom` of
the successor exactly when it was in `VDom`. -/
def WriteAcc (ks : KShared) (r : EReq) (o : EObs ks K r) (s s' : SC) : Prop :=
  (∀ l w, r.written o l = some w → ¬ AtomicLeaf ks l → VDom ks s' l) ∧
  ∀ l, (r.written o l = none ∨ AtomicLeaf ks l) → (VDom ks s' l ↔ VDom ks s l)

/-- **B1.4.1.4, B1.4.5**: a successful step of a request that is not deferred preserves `VInv`
when the writes of the request account for the change of the domain (`WriteAcc`). Fragment: every
type contracts, every deferred effect. -/
theorem vinv_of_writeAcc {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hacc : WriteAcc ks r o st.1.1 st'.1.1) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 := by
  intro l
  rw [h.2.2]
  unfold updateV
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  cases hw : r.written o l with
  | none => exact (hv l).trans (hacc.2 l (.inl hw)).symm
  | some w =>
    by_cases ha : AtomicLeaf ks l
    · simp only [ha, ↓reduceIte]
      exact (hv l).trans (hacc.2 l (.inr ha)).symm
    · simp only [ha, ↓reduceIte]
      exact ⟨fun _ => hacc.1 l w hw ha, fun _ => rfl⟩

/-- Conversely, when a successful step of a request that is not deferred preserves `VInv`, its
writes account for the change of the domain: `WriteAcc` is the exact condition. -/
theorem writeAcc_of_vinv {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hv : VInv ks st.1.1 st.2) (hv' : VInv ks st'.1.1 st'.2) :
    WriteAcc ks r o st.1.1 st'.1.1 := by
  have e : ∀ l, st'.2 l = match r.written o l with
      | some w => if AtomicLeaf ks l then st.2 l else some w
      | none => st.2 l := by
    intro l
    rw [h.2.2]
    unfold updateV
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨fun l w hw ha => (hv' l).1 ?_, fun l hl => ?_⟩
  · rw [e l, hw]; simp only [ha, ↓reduceIte]; rfl
  · rw [← hv l, ← hv' l, e l]
    rcases hl with hl | hl
    · rw [hl]
    · cases r.written o l with
      | none => rfl
      | some w => simp only [hl, ↓reduceIte]

/-- Every leaf that enters `VDom` between the inherited state `s` and its successor `s'` receives
a content from the deferred effect `storeD` (B1.4.5): it held a stored authority, being already a
usable `Init` leaf, or it has a source leaf with a content. -/
def EntryCovered (ks : KShared) (r : EReq) (s s' : RefState) (V : VStore) : Prop :=
  ∀ l, VDom ks s'.1 l → ¬ VDom ks s.1 l →
    (StoredAccess s.1 l ∧ isLeaf s.1.P l ∧ s.1.flat.Usable l ∧ s.1.I l = .init) ∨
    ∃ l', xferSource r s s' l = some l' ∧ (V l').isSome = true

/-- **B1.4.1.4, B1.4.5**: a successful step of a deferred request preserves `VInv` under the
deferred effect `storeD` exactly when every leaf that enters the domain is covered
(`EntryCovered`). Fragment: every type contracts, every residual content. -/
theorem vinv_iff_entryCovered {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st')
    (hr : r.Deferred = true) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 ↔ EntryCovered ks r st.1 st'.1 st.2 := by
  have e : st'.2 = storeD ks resid r c st.1 st'.1 st.2 := by
    rw [h.2.2]; unfold updateV; simp only [hr, ↓reduceIte]
  constructor
  · intro hv' l hd' hd
    have hs := (hv' l).2 hd'
    rw [e] at hs
    unfold storeD at hs
    simp only [hd', hd, ↓reduceIte] at hs
    by_cases hc : StoredAccess st.1.1 l ∧ isLeaf st.1.1.P l ∧ st.1.1.flat.Usable l ∧
        st.1.1.I l = .init
    · exact .inl hc
    · simp only [hc, ↓reduceIte] at hs
      cases hx : xferSource r st.1 st'.1 l with
      | none => rw [hx] at hs; cases hs
      | some l' => rw [hx] at hs; exact .inr ⟨l', rfl, hs⟩
  · intro hc l
    rw [e]
    constructor
    · exact storeD_dom
    · intro hd'
      unfold storeD
      simp only [hd', ↓reduceIte]
      by_cases hd : VDom ks st.1.1 l
      · simp only [hd, ↓reduceIte]; exact (hv l).2 hd
      · simp only [hd, ↓reduceIte]
        rcases hc l hd' hd with hs | ⟨l', hx, hl'⟩
        · simp only [hs, and_self, ↓reduceIte]
          rw [Option.isSome_map]
          exact storedName_isSome.2 hs.1
        · by_cases hs : StoredAccess st.1.1 l ∧ isLeaf st.1.1.P l ∧ st.1.1.flat.Usable l ∧
              st.1.1.I l = .init
          · simp only [hs, and_self, ↓reduceIte]
            rw [Option.isSome_map]
            exact storedName_isSome.2 hs.1
          · simp only [hs, ↓reduceIte, hx, Option.bind_some]
            exact hl'

/-- No leaf gains, between the state `s` and its successor `s'`, one of the conditions of `VDom`
that a state gives (B1.4.5): a leaf in `VDom` of the successor was already a usable `Init`
leaf. -/
def NoGain (ks : KShared) (s s' : SC) : Prop :=
  ∀ l, VDom ks s' l → isLeaf s.P l ∧ s.flat.Usable l ∧ s.I l = .init

/-- B1.4.5: when no leaf gains a condition of `VDom` that the state gives, every leaf that enters
`VDom` held a stored authority: the entries are covered, whatever the request. -/
theorem entryCovered_of_noGain {r : EReq} {s s' : RefState} {V : VStore}
    (h : NoGain ks s.1 s'.1) : EntryCovered ks r s s' V := by
  intro l hd' hd
  obtain ⟨hl, hu, hi⟩ := h l hd'
  by_cases hs : StoredAccess s.1 l
  · exact .inl ⟨hs, hl, hu, hi⟩
  · exact absurd ⟨hl, hu, hi, hd'.2.2.2.1, hs⟩ hd

end Ern.ControlFlow
