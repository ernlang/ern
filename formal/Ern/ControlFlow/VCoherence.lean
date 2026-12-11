import Ern.ControlFlow.SafeCompose
import Ern.ControlFlow.SyncSourceOrder

/-!
# Coherence of the logical store after the safety

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with
the theorems of the reference model of Spec 2 on the pairs in conflict (C44–C46, C51). The
design text is not normative; the frozen specifications prevail.

* `ObsRec.FixesV`, `ObsRec.ReadsVO`, `ObsRec.InvalidatesV`, `VConflict`: the effects of a step
  on a leaf that is not observed, and the conflict of two steps on such a leaf.
* Named premises: `VCovered` (the steps with such an effect have an event), `VAccessed` (the
  effects that fix or read have classified accesses), `InvOrdered` (the order of the pairs with
  an invalidation), `VFrame` (the law of the store on a leaf a step does not fix).
* `accFix_write`, `accRead_read`: `VAccessed` holds for an ordinary write and an ordinary read.
  `no_access_of_nil`: a step whose classification is empty has no access; it is the case of
  `transfer`, of the storage of an authority, of `issue` and of a `spawn` by value
  (`classify_unclassified`).
* `vpair_hb`, `vfix_read_hb`: under `SafeConcurrentTrace`, `hb` relates the event of a step
  that fixes a leaf to the event of a later step that reads it.
* `vconflict_order`: a conflict whose events `hb` orders is in the order of the trace.
* `vread_content_fix`, `vread_content_init`, `vread_content_init_hb`, `maxFixer_unique`: the
  content a step reads is the
  content fixed by the last step that fixes the leaf before it, a maximal step for `hb` among
  the steps that fix the leaf and precede the reader, or the content of the first state.

Nothing here is used by the composition of the safety.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The effects of a step on a leaf that is not observed (B1.4.1.4) -/

/-- The step fixes the content of the leaf `l`, which is not observed (B1.4.1.4): it writes it,
transfers a content into it, stores an authority there, or the leaf enters the domain of the
store by it. -/
def ObsRec.FixesV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  ¬ Observed ks l ∧
    (x.req.written x.obs.1 l ≠ none ∨ xferSource x.req x.pre.1 x.post.1 l ≠ none ∨
      storedIn x.req x.pre.1 l ≠ none ∨ (VDomO ks x.post.1.1 l ∧ ¬ VDomO ks x.pre.1.1 l))

instance (x : ObsRec ks K) (l : Nat) : Decidable (x.FixesV ks l) := by
  unfold ObsRec.FixesV; infer_instance

/-- The step reads the content of the leaf `l` of the domain of the store (B1.4.1.4): it returns
it, as an ordinary read whose region holds `l`, or it moves it, as the source of a `transfer` or
of a `spawn` by value. -/
def ObsRec.ReadsVO (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.pre.1.1 l ∧
    ((∃ a ls w, x.req = .kernel (.read a ls) w ∧ l ∈ ls) ∨
      ∃ l', xferSource x.req x.pre.1 x.post.1 l' = some l)

/-- The step invalidates the leaf `l` (B1.4.1.4): the leaf leaves the domain of the store by it,
because it is moved, not initialized or not usable after the step. -/
def ObsRec.InvalidatesV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.pre.1.1 l ∧ ¬ VDomO ks x.post.1.1 l

instance (x : ObsRec ks K) (l : Nat) : Decidable (x.InvalidatesV ks l) := by
  unfold ObsRec.InvalidatesV; infer_instance

/-- The two steps are in conflict on the leaf `l` (B1.4.1.4): one fixes or invalidates it, the
other reads, fixes or invalidates it. The relation is symmetric. -/
def VConflictAt (ks : KShared) (x y : ObsRec ks K) (l : Nat) : Prop :=
  ((x.FixesV ks l ∨ x.InvalidatesV ks l) ∧
      (y.ReadsVO ks l ∨ y.FixesV ks l ∨ y.InvalidatesV ks l)) ∨
    ((y.FixesV ks l ∨ y.InvalidatesV ks l) ∧
      (x.ReadsVO ks l ∨ x.FixesV ks l ∨ x.InvalidatesV ks l))

/-- `VConflict` (B1.4.1.4): the steps `i` and `j` of the list are in conflict on a leaf. -/
def VConflict (ks : KShared) (steps : List (ObsRec ks K)) (i j : Nat) : Prop :=
  ∃ x y l, steps[i]? = some x ∧ steps[j]? = some y ∧ VConflictAt ks x y l

theorem VConflictAt.symm {x y : ObsRec ks K} {l : Nat} (h : VConflictAt ks x y l) :
    VConflictAt ks y x l := Or.symm h

theorem VConflict.symm {steps : List (ObsRec ks K)} {i j : Nat} (h : VConflict ks steps i j) :
    VConflict ks steps j i := by
  obtain ⟨x, y, l, hx, hy, hc⟩ := h
  exact ⟨y, x, l, hy, hx, hc.symm⟩

/-! ## The named premises (B1.4.1.4; C27–C29, C50) -/

/-- Named premise of coverage (C27–C29, C50; B1.4.1.4), an obligation that the reference exports
and does not prove: every step that fixes, reads or invalidates a leaf has an event. -/
def VCovered {E : Type} (ks : KShared) (steps : List (ObsRec ks K)) (ρ : StepEvents E) : Prop :=
  ∀ i x, steps[i]? = some x →
    (∃ l, x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l) → ∃ e, ρ.ev i = some e

/-- Step `i` has a classified access that writes the leaf `l` and is not atomic. -/
def AccFix (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) (σ : Nat → RefState)
    (lbls : List Label) (i l : Nat) : Prop :=
  ∃ ax, StepAccess ks L Rc σ lbls i ax ∧ ax.leaf = l ∧ ax.kind.Writes ∧ ax.order = none

/-- Step `i` has a classified access to the leaf `l` that is not atomic. -/
def AccRead (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) (σ : Nat → RefState)
    (lbls : List Label) (i l : Nat) : Prop :=
  ∃ ax, StepAccess ks L Rc σ lbls i ax ∧ ax.leaf = l ∧ ax.order = none

/-- Named premise (B1.4.1.4): on the leaves of the store, the effects that fix and that read
have the corresponding classified accesses of the reference. It says nothing of the
invalidations. -/
structure VAccessed (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) (σ : Nat → RefState)
    (steps : List (ObsRec ks K)) : Prop where
  fix : ∀ i x l, steps[i]? = some x → x.FixesV ks l → AccFix ks L Rc σ (olabels steps) i l
  read : ∀ i x l, steps[i]? = some x → x.ReadsVO ks l → AccRead ks L Rc σ (olabels steps) i l

/-- Named premise (B1.4.1.4; C45–C47): the pairs in conflict of two contexts one step of which
invalidates the leaf have their events ordered by `hb` in the order of the trace. An
invalidation has no classified access: the relation is required separately. -/
def InvOrdered {E U V S : Type} (ks : KShared) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) : Prop :=
  ∀ i j x y l, i < j → steps[i]? = some x → steps[j]? = some y → x.ctx ≠ y.ctx →
    VConflictAt ks x y l → (x.InvalidatesV ks l ∨ y.InvalidatesV ks l) →
    ∀ a d, ρ.ev i = some a → ρ.ev j = some d → G.HB a d

/-- Named premise (B1.4.1.4, the law of the update of the store): a step keeps the content of a
leaf that is in the domain before and after it and that it does not fix. -/
def VFrame (ks : KShared) (steps : List (ObsRec ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l, ¬ x.FixesV ks l → VDomO ks x.pre.1.1 l → VDomO ks x.post.1.1 l →
    x.post.2 l = x.pre.2 l

/-! ## The labels of the steps -/

/-- The label of the step of rank `i`, and its requester. -/
theorem olabels_getElem {steps : List (ObsRec ks K)} {i : Nat} {y : ObsRec ks K}
    (hy : steps[i]? = some y) :
    ∃ h : i < (olabels steps).length,
      (olabels steps)[i] = eLabel y.req y.ctx y.obs.1 ∧ (olabels steps)[i].requester = y.ctx := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have e : (olabels steps)[i]'(by rw [List.length_map]; exact hi) =
      eLabel steps[i].req steps[i].ctx steps[i].obs.1 := List.getElem_map ..
  refine ⟨by rw [List.length_map]; exact hi, e, ?_⟩
  rw [e]
  exact refLabel_requester _ _ _

/-! ## The effects that have a classified access (B1.4.1.4; C36–C39) -/

/-- **B1.4.1.4; Spec 1 §67**: an ordinary write of a region that holds `l` has a classified
access that writes `l` and is not atomic. -/
theorem accFix_write {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {w : KWritten (.write a ls)}
    (hy : steps[i]? = some y) (hr : y.req = .kernel (.write a ls) w) (hl : l ∈ ls) :
    AccFix ks L Rc σ (olabels steps) i l := by
  obtain ⟨hi, e, -⟩ := olabels_getElem hy
  obtain ⟨c, r, o, pre, post⟩ := y
  subst hr
  refine ⟨⟨l, .write, none, .modify⟩, ⟨hi, _, by rw [e]; rfl, ?_⟩, rfl, trivial, rfl⟩
  exact List.mem_map.2 ⟨l, hl, rfl⟩

/-- **B1.4.1.4; Spec 1 §66**: an ordinary read of a region that holds `l` has a classified
access to `l` that is not atomic. -/
theorem accRead_read {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    (hy : steps[i]? = some y) (hr : y.req = .kernel (.read a ls) w) (hl : l ∈ ls) :
    AccRead ks L Rc σ (olabels steps) i l := by
  obtain ⟨hi, e, -⟩ := olabels_getElem hy
  obtain ⟨c, r, o, pre, post⟩ := y
  subst hr
  refine ⟨⟨l, .read, none, .observe⟩, ⟨hi, _, by rw [e]; rfl, ?_⟩, rfl, rfl⟩
  exact List.mem_map.2 ⟨l, hl, rfl⟩

/-- A step whose classification is empty has no classified access. -/
theorem no_access_of_nil {Rc : CtlOrders} {σ : Nat → RefState} {lbls : List Label} {i : Nat}
    (h : ∀ hi : i < lbls.length, classify ks L Rc (σ i) lbls[i] = some []) (ax : LeafAccess) :
    ¬ StepAccess ks L Rc σ lbls i ax := by
  rintro ⟨hi, acc, hc, hx⟩
  rw [h hi] at hc
  cases hc
  cases hx

/-- **C36–C39, C48**: the reference classifies no access for a `transfer`, for the storage of
an authority, for `issue` and for a `spawn` by value. -/
theorem classify_unclassified (Rc : CtlOrders) (st : RefState) (c : Nat) :
    (∀ src dst, classify ks L Rc st (.kernel c (.transfer src dst)) = some []) ∧
    (∀ a p, classify ks L Rc st (.kernel c (.store a p)) = some []) ∧
    (∀ i m dst, classify ks L Rc st (.issue c i m dst) = some []) ∧
    (∀ ps ls vs, classify ks L Rc st (.spawnVal c ps ls vs) = some []) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## The order of the fixing step and of the reading step (B1.4.1.4; C44–C46, C51) -/

instance (σ : Nat → RefState) (lbls : List Label) (i j : Nat) (x y : LeafAccess) :
    Decidable (ExclusivePair ks σ lbls i j x y) := by
  unfold ExclusivePair; infer_instance

section Order

variable {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics}
  {σ : Nat → RefState} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}

/-- **B1.4.1.4; C28, C43–C46, C51 items 2(c) and 2(f)**, with `pair_exhaustive`: in a
`SafeConcurrentTrace` from the initial state of Spec 1 §47, two steps `i < j` with classified
accesses to one leaf that is not `Synchronized`, one of which writes and one of which is not
atomic, have their events ordered by `hb`. Two steps of one context are ordered by `po`; a pair
in conflict is exclusive, or on a `Confined` leaf: a pair that is not exclusive is on a
`Synchronized` or `Confined` leaf. -/
theorem vpair_hb {lbls : List Label} {dat : AccessData G lbls ρ} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ lbls ρ) (hS : SafeConcurrentTrace pm ks L Rc σ lbls G ρ dat)
    (h12 : CtlAtomic ks L σ lbls) {i j : Nat} {ax ay : LeafAccess} (hij : i < j)
    (hi : StepAccess ks L Rc σ lbls i ax) (hj : StepAccess ks L Rc σ lbls j ay)
    (hl : ax.leaf = ay.leaf) (hns : ¬ SyncLeaf ks ax.leaf)
    (hw : ax.kind.Writes ∨ ay.kind.Writes) (hn : ax.order = none ∨ ay.order = none) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d :=
  if hc : ctxAt lbls i = ctxAt lbls j then
    hb_of_po (hcor.po i j hi.1 hj.1 a d hij
      (by rw [← ctxAt_eq hi.1, ← ctxAt_eq hj.1]; exact hc) ha hd)
  else
    have hp : ConflictPair ks L Rc σ lbls i j ax ay := ⟨hij, hi, hj, hl, hc, hw, hn⟩
    if hcf : ConfinedLeaf ks ax.leaf then pair_confined hdd hst h0 hcor hS hp hcf ha hd
    else if hex : ExclusivePair ks σ lbls i j ax ay then
      pair_exclusive hdd hst h0 hcor hS hp hex hcf ha hd
    else (pair_exhaustive hdd hst h0 hS h12 hp hex).elim (fun h => absurd h hns)
      (fun h => absurd h hcf)

variable {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ}

/-- Two steps of one context that have an event are ordered by `po` in the order of the
trace. -/
theorem osteps_po (hcor : Corresponds G σ (olabels steps) ρ) {i j : Nat} {y x : ObsRec ks K}
    {a d : E} (hy : steps[i]? = some y) (hx : steps[j]? = some x) (hij : i < j)
    (hc : y.ctx = x.ctx) (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.po a d := by
  obtain ⟨hi, -, ei⟩ := olabels_getElem hy
  obtain ⟨hj, -, ej⟩ := olabels_getElem hx
  exact hcor.po i j hi hj a d hij (by rw [ei, ej, hc]) ha hd

/-- **The order of a fixing step and of a later step, on one pair** (B1.4.1.4; C44–C46, C51
items 2(c) and 2(f)). In a `SafeConcurrentTrace`, let step `k` fix the leaf `l` and a later
step `j` have a classified access to it, both with an event. If the two steps are of one
context, or if they have the classified accesses of `AccFix` and `AccRead`, then `hb` relates
the event of `k` to that of `j`. Step `k` need not be the last step that fixes `l` before
`j`. -/
theorem vpair_fix_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) {k j l : Nat} {y x : ObsRec ks K} (hkj : k < j)
    (hy : steps[k]? = some y) (hx : steps[j]? = some x) (hno : ¬ Observed ks l)
    (hacc : y.ctx = x.ctx ∨
      (AccFix ks L Rc σ (olabels steps) k l ∧ AccRead ks L Rc σ (olabels steps) j l))
    {a d : E} (ha : ρ.ev k = some a) (hd : ρ.ev j = some d) : G.HB a d := by
  rcases hacc with hc | ⟨⟨ax, hax, hl₁, hw, hn⟩, ⟨ay, hay, hl₂, -⟩⟩
  · exact hb_of_po (osteps_po hcor hy hx hkj hc ha hd)
  · exact vpair_hb hdd hst h0 hcor hS h12 hkj hax hay (hl₁.trans hl₂.symm)
      (fun hs => hno (.inr (hl₁ ▸ hs))) (.inl hw) (.inl hn) ha hd

/-- **The fixing step precedes the reading step for `hb`** (B1.4.1.4; C44–C46, C51 items 2(c)
and 2(f)). In a `SafeConcurrentTrace` from the initial state of Spec 1 §47, under the coverage
`VCovered` and the classified accesses `VAccessed`: for every step `j` that reads the content of
a leaf `l` of the store and every earlier step `k` that fixes `l`, in particular the last one,
`hb` relates the event of `k` to that of `j`. -/
theorem vfix_read_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hcov : VCovered ks steps ρ)
    (hacc : VAccessed ks L Rc σ steps) {k j l : Nat} {y x : ObsRec ks K} (hkj : k < j)
    (hy : steps[k]? = some y) (hx : steps[j]? = some x) (hf : y.FixesV ks l)
    (hr : x.ReadsVO ks l) : StepPrec G ρ k j := by
  obtain ⟨a, ha⟩ := hcov k y hy ⟨l, .inl hf⟩
  obtain ⟨d, hd⟩ := hcov j x hx ⟨l, .inr (.inl hr)⟩
  exact ⟨a, d, ha, hd, vpair_fix_hb hdd hst h0 hcor hS h12 hkj hy hx hf.1
    (.inr ⟨hacc.fix k y l hy hf, hacc.read j x l hx hr⟩) ha hd⟩

/-! ## A conflict that `hb` orders is in the order of the trace (B1.4.1.4) -/

/-- The effects of the two steps on `l` are those that fix or read: the conflict involves no
invalidation. -/
def AccessConflictAt (ks : KShared) (x y : ObsRec ks K) (l : Nat) : Prop :=
  (x.FixesV ks l ∧ (y.ReadsVO ks l ∨ y.FixesV ks l)) ∨
    (y.FixesV ks l ∧ (x.ReadsVO ks l ∨ x.FixesV ks l))

/-- Under `VAccessed`, two steps `i < j` in a conflict of accesses on `l` have their events
ordered by `hb` in the order of the trace. -/
theorem accessConflict_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hacc : VAccessed ks L Rc σ steps) {i j l : Nat}
    {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x) (hy : steps[j]? = some y)
    (hc : AccessConflictAt ks x y l) {a d : E} (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) :
    G.HB a d := by
  if hctx : x.ctx = y.ctx then
    exact hb_of_po (osteps_po hcor hx hy hij hctx ha hd)
  else
    have key : ∀ {ax ay : LeafAccess}, StepAccess ks L Rc σ (olabels steps) i ax →
        StepAccess ks L Rc σ (olabels steps) j ay → ax.leaf = l → ay.leaf = l →
        ¬ Observed ks l → (ax.kind.Writes ∨ ay.kind.Writes) →
        (ax.order = none ∨ ay.order = none) → G.HB a d :=
      fun hax hay h₁ h₂ hno hw hn => vpair_hb hdd hst h0 hcor hS h12 hij hax hay
        (h₁.trans h₂.symm) (fun hs => hno (.inr (h₁ ▸ hs))) hw hn ha hd
    rcases hc with ⟨hf, hr | hf'⟩ | ⟨hf, hr | hf'⟩
    · obtain ⟨ax, hax, h₁, hw, hn⟩ := hacc.fix i x l hx hf
      obtain ⟨ay, hay, h₂, -⟩ := hacc.read j y l hy hr
      exact key hax hay h₁ h₂ hf.1 (.inl hw) (.inl hn)
    · obtain ⟨ax, hax, h₁, hw, hn⟩ := hacc.fix i x l hx hf
      obtain ⟨ay, hay, h₂, -, -⟩ := hacc.fix j y l hy hf'
      exact key hax hay h₁ h₂ hf.1 (.inl hw) (.inl hn)
    · obtain ⟨ay, hay, h₂, hw, hn⟩ := hacc.fix j y l hy hf
      obtain ⟨ax, hax, h₁, -⟩ := hacc.read i x l hx hr
      exact key hax hay h₁ h₂ hf.1 (.inr hw) (.inr hn)
    · obtain ⟨ay, hay, h₂, hw, hn⟩ := hacc.fix j y l hy hf
      obtain ⟨ax, hax, h₁, -, -⟩ := hacc.fix i x l hx hf'
      exact key hax hay h₁ h₂ hf.1 (.inr hw) (.inr hn)

/-- A conflict is a conflict of accesses or involves an invalidation. -/
theorem VConflictAt.cases {x y : ObsRec ks K} {l : Nat} (h : VConflictAt ks x y l) :
    AccessConflictAt ks x y l ∨ x.InvalidatesV ks l ∨ y.InvalidatesV ks l := by
  rcases h with ⟨hf | hi, hr | hf' | hi'⟩ | ⟨hf | hi, hr | hf' | hi'⟩
  · exact .inl (.inl ⟨hf, .inl hr⟩)
  · exact .inl (.inl ⟨hf, .inr hf'⟩)
  · exact .inr (.inr hi')
  · exact .inr (.inl hi)
  · exact .inr (.inl hi)
  · exact .inr (.inl hi)
  · exact .inl (.inr ⟨hf, .inl hr⟩)
  · exact .inl (.inr ⟨hf, .inr hf'⟩)
  · exact .inr (.inl hi')
  · exact .inr (.inr hi)
  · exact .inr (.inr hi)
  · exact .inr (.inr hi)

/-- Two steps `i < j` in conflict have their events ordered by `hb` in the order of the trace:
by `po` for one context, by the classified accesses for a conflict of accesses, by `InvOrdered`
for a conflict with an invalidation. -/
theorem vconflict_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hacc : VAccessed ks L Rc σ steps)
    (hinv : InvOrdered ks steps G ρ) {i j l : Nat} {x y : ObsRec ks K} (hij : i < j)
    (hx : steps[i]? = some x) (hy : steps[j]? = some y) (hc : VConflictAt ks x y l) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d := by
  if hctx : x.ctx = y.ctx then
    exact hb_of_po (osteps_po hcor hx hy hij hctx ha hd)
  else
    rcases hc.cases with h | h
    · exact accessConflict_hb hdd hst h0 hcor hS h12 hacc hij hx hy h ha hd
    · exact hinv i j x y l hij hx hy hctx hc h a d ha hd

/-- **A conflict that `hb` orders is in the order of the trace** (B1.4.1.4; C33, C34.5). In a
`SafeConcurrentTrace` from the initial state of Spec 1 §47, under `VAccessed` and `InvOrdered`:
if the steps `i` and `j` are in conflict and `hb` relates the event of `i` to that of `j`, then
`i` is before `j` in the trace. The conflicts of accesses use the classified accesses; the
conflicts with an invalidation use `InvOrdered` and no access. -/
theorem vconflict_order (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hacc : VAccessed ks L Rc σ steps)
    (hinv : InvOrdered ks steps G ρ) {i j : Nat} (hc : VConflict ks steps i j)
    (hp : StepPrec G ρ i j) : i < j := by
  obtain ⟨x, y, l, hx, hy, hc⟩ := hc
  obtain ⟨a, d, ha, hd, hb⟩ := hp
  have hirr : G.HbIrrefl := hS.consistent.2.2.2.2.1
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact h
  · subst h
    have e : a = d := Option.some.inj (ha.symm.trans hd)
    subst e
    exact absurd hb (hirr a)
  · exact absurd (G.hb_trans hb
      (vconflict_hb hdd hst h0 hcor hS h12 hacc hinv h hy hx hc.symm hd ha)) (hirr a)

/-- The same for a conflict of accesses, without `InvOrdered`. -/
theorem accessConflict_order (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hacc : VAccessed ks L Rc σ steps) {i j l : Nat}
    {x y : ObsRec ks K} (hx : steps[i]? = some x) (hy : steps[j]? = some y)
    (hc : AccessConflictAt ks x y l) (hp : StepPrec G ρ i j) : i < j := by
  obtain ⟨a, d, ha, hd, hb⟩ := hp
  have hirr : G.HbIrrefl := hS.consistent.2.2.2.2.1
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact h
  · subst h
    have e : a = d := Option.some.inj (ha.symm.trans hd)
    subst e
    exact absurd hb (hirr a)
  · exact absurd (G.hb_trans hb
      (accessConflict_hb hdd hst h0 hcor hS h12 hacc h hy hx hc.symm hd ha)) (hirr a)

/-! ## The content a step reads (B1.4.1.4) -/

/-- Step `k` is the last step before `j` that fixes the leaf `l` (B1.4.1.4). -/
def LastFixV (ks : KShared) (steps : List (ObsRec ks K)) (l k j : Nat) : Prop :=
  k < j ∧ (∃ y, steps[k]? = some y ∧ y.FixesV ks l) ∧
    ∀ m w, k < m → m < j → steps[m]? = some w → ¬ w.FixesV ks l

/-- Step `k` is maximal for `hb` among the steps that fix the leaf `l` and whose event precedes
that of step `j` (B1.4.1.4; C33). -/
def MaxFixer (ks : KShared) (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S)
    (ρ : StepEvents E) (l j k : Nat) : Prop :=
  (∃ y, steps[k]? = some y ∧ y.FixesV ks l) ∧ StepPrec G ρ k j ∧
    ∀ m w, steps[m]? = some w → w.FixesV ks l → StepPrec G ρ m j → ¬ StepPrec G ρ k m

/-- Two maximal fixing steps that are comparable for `hb` are one step. -/
theorem maxFixer_unique {l j k m : Nat} (h₁ : MaxFixer ks steps G ρ l j k)
    (h₂ : MaxFixer ks steps G ρ l j m) (hc : k = m ∨ StepPrec G ρ k m ∨ StepPrec G ρ m k) :
    k = m := by
  rcases hc with h | h | h
  · exact h
  · obtain ⟨⟨w, hw, hfw⟩, hmj, -⟩ := h₂
    exact absurd h (h₁.2.2 m w hw hfw hmj)
  · obtain ⟨⟨w, hw, hfw⟩, hkj, -⟩ := h₁
    exact absurd h (h₂.2.2 k w hw hfw hkj)

/-- Before a step there is a last step that fixes the leaf, or no step fixes it. -/
theorem lastFixV_or_none (steps : List (ObsRec ks K)) (l : Nat) :
    ∀ j, (∃ k, LastFixV ks steps l k j) ∨
      ∀ m w, m < j → steps[m]? = some w → ¬ w.FixesV ks l := by
  intro j
  induction j with
  | zero => exact .inr fun m _ hm => absurd hm (Nat.not_lt_zero m)
  | succ j ih =>
    have ext : (∀ w, steps[j]? = some w → ¬ w.FixesV ks l) →
        (∃ k, LastFixV ks steps l k (j + 1)) ∨
          ∀ m w, m < j + 1 → steps[m]? = some w → ¬ w.FixesV ks l := by
      intro hj
      rcases ih with ⟨k, hkj, hy, hno⟩ | hno
      · exact .inl ⟨k, Nat.lt_succ_of_lt hkj, hy, fun m w hkm hm hw =>
          if e : m = j then hj w (e ▸ hw)
          else hno m w hkm (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) e) hw⟩
      · exact .inr fun m w hm hw =>
          if e : m = j then hj w (e ▸ hw)
          else hno m w (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) e) hw
    cases hs : steps[j]? with
    | none => exact ext fun w hw => (by rw [hs] at hw; cases hw)
    | some z =>
      if hf : z.FixesV ks l then
        exact .inl ⟨j, Nat.lt_succ_self j, ⟨z, hs, hf⟩, fun m w hjm hm _ =>
          absurd hjm (Nat.not_lt.2 (Nat.le_of_lt_succ hm))⟩
      else
        exact ext fun w hw => by rw [hs] at hw; cases hw; exact hf

/-- The first step of a chain starts in the state of the chain. -/
theorem OChain.head_pre {st : EState} {steps : List (ObsRec ks K)} (h : OChain L T D st steps)
    {x : ObsRec ks K} (hx : steps[0]? = some x) : x.pre = st := by
  cases h with
  | nil => cases hx
  | cons _ _ => cases hx; rfl

/-- A step of a chain starts in the state the previous one reaches. -/
theorem OChain.adjacent {st : EState} {steps : List (ObsRec ks K)} (h : OChain L T D st steps) :
    ∀ m z x, steps[m]? = some z → steps[m + 1]? = some x → x.pre = z.post := by
  induction h with
  | nil => intro m z x hz; cases hz
  | @cons y ys _ hr ih =>
    intro m z x hz hx
    cases m with
    | zero =>
      cases hz
      exact hr.head_pre hx
    | succ m => exact ih m z x hz hx

section Keep

variable {st₀ : EState} {l : Nat}

/-- One step back: a step that does not fix `l` and after which `l` is in the domain has `l` in
the domain before it and keeps its content. -/
theorem vframe_back (hfr : VFrame ks steps) {w : ObsRec ks K} (hw : w ∈ steps)
    (hnf : ¬ w.FixesV ks l) (hpost : VDomO ks w.post.1.1 l) :
    VDomO ks w.pre.1.1 l ∧ w.post.2 l = w.pre.2 l := by
  have hpre : VDomO ks w.pre.1.1 l := Decidable.byContradiction fun h =>
    hnf ⟨hpost.2.2.2, .inr (.inr (.inr ⟨hpost, h⟩))⟩
  exact ⟨hpre, hfr w hw l hnf hpre hpost⟩

/-- The content of `l` before a step is the content after an earlier step when no step between
them fixes `l`. -/
theorem ochain_keep_from (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) :
    ∀ n k z x, steps[k]? = some z → steps[k + n + 1]? = some x → VDomO ks x.pre.1.1 l →
      (∀ m w, k < m → m < k + n + 1 → steps[m]? = some w → ¬ w.FixesV ks l) →
      x.pre.2 l = z.post.2 l := by
  intro n
  induction n with
  | zero =>
    intro k z x hz hx _ _
    rw [hch.adjacent k z x hz hx]
  | succ n ih =>
    intro k z x hz hx hd hno
    have hlt : k + n + 1 < steps.length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.1 hx).1
    have hw : steps[k + n + 1]? = some steps[k + n + 1] := List.getElem?_eq_getElem hlt
    have e : x.pre = steps[k + n + 1].post := hch.adjacent (k + n + 1) _ x hw hx
    have hnf : ¬ steps[k + n + 1].FixesV ks l :=
      hno (k + n + 1) _ (Nat.lt_succ_of_le (Nat.le_add_right k n)) (Nat.lt_succ_self _) hw
    obtain ⟨hpre, hk⟩ := vframe_back hfr (List.mem_of_getElem? hw) hnf (e ▸ hd)
    rw [e, hk]
    exact ih k z _ hz hw hpre fun m u hkm hm hu => hno m u hkm (Nat.lt_succ_of_lt hm) hu

/-- The content of `l` before a step is its content in the first state when no earlier step
fixes `l`. -/
theorem ochain_keep_init (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) :
    ∀ (n : Nat) (x : ObsRec ks K), steps[n]? = some x → VDomO ks x.pre.1.1 l →
      (∀ (m : Nat) (w : ObsRec ks K), m < n → steps[m]? = some w → ¬ w.FixesV ks l) →
      x.pre.2 l = st₀.2 l := by
  intro n
  induction n with
  | zero =>
    intro x hx _ _
    rw [hch.head_pre hx]
  | succ n ih =>
    intro x hx hd hno
    have hlt : n < steps.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.1 hx).1
    have hw : steps[n]? = some steps[n] := List.getElem?_eq_getElem hlt
    have e : x.pre = steps[n].post := hch.adjacent n _ x hw hx
    have hnf : ¬ steps[n].FixesV ks l := hno n _ (Nat.lt_succ_self _) hw
    obtain ⟨hpre, hk⟩ := vframe_back hfr (List.mem_of_getElem? hw) hnf (e ▸ hd)
    rw [e, hk]
    exact ih _ hw hpre fun m u hm hu => hno m u (Nat.lt_succ_of_lt hm) hu

/-- **The content read is the content fixed by a maximal step for `hb`** (B1.4.1.4; C33, C44–C46,
C51). On a chain of steps of the instance that is a `SafeConcurrentTrace` from the initial state
of Spec 1 §47, under `VCovered`, `VAccessed` and the law `VFrame` of the store: let step `j`
read the content of the leaf `l` and step `k` be the last step before `j` that fixes `l`. The
content `j` reads is the content of `l` after step `k`, and `k` is maximal for `hb` among the
steps that fix `l` and whose event precedes that of `j`. Neither the relation between the order
of the trace and `hb` nor the absence of a later fixing step is a premise. -/
theorem vread_content_fix (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hcov : VCovered ks steps ρ)
    (hacc : VAccessed ks L Rc σ steps) (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps)
    {j k : Nat} {x y : ObsRec ks K} (hx : steps[j]? = some x) (hr : x.ReadsVO ks l)
    (hk : LastFixV ks steps l k j) (hy : steps[k]? = some y) :
    x.pre.2 l = y.post.2 l ∧ MaxFixer ks steps G ρ l j k := by
  obtain ⟨hkj, ⟨y', hy', hf⟩, hno⟩ := hk
  have ey : y' = y := Option.some.inj (hy'.symm.trans hy)
  subst ey
  refine ⟨?_, ⟨y', hy, hf⟩, vfix_read_hb hdd hst h0 hcor hS h12 hcov hacc hkj hy hx hf hr,
    fun m w hw hfw hmj hkm => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hkj
    exact ochain_keep_from hch hfr n k y' x hy hx hr.1 hno
  · exact hno m w
      (accessConflict_order hdd hst h0 hcor hS h12 hacc hy hw (.inl ⟨hf, .inr hfw⟩) hkm)
      (accessConflict_order hdd hst h0 hcor hS h12 hacc hw hx (.inl ⟨hfw, .inl hr⟩) hmj) hw hfw

/-- **The content read when no step fixes the leaf** (B1.4.1.4): on a chain of steps of the
instance, under the law `VFrame` of the store, a step that reads the content of a leaf that no
earlier step fixes reads its content in the first state. -/
theorem vread_content_init (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) {j : Nat}
    {x : ObsRec ks K} (hx : steps[j]? = some x) (hr : x.ReadsVO ks l)
    (hno : ∀ m w, m < j → steps[m]? = some w → ¬ w.FixesV ks l) : x.pre.2 l = st₀.2 l :=
  ochain_keep_init hch hfr j x hx hr.1 hno

/-- **The content read when no fixing step precedes the reader for `hb`** (B1.4.1.4; C33). Under
the premises of `vfix_read_hb` and the law `VFrame`: if the event of no step that fixes the leaf
`l` precedes for `hb` the event of the step `j` that reads it, then `j` reads the content of `l`
in the first state. An earlier fixing step would precede `j` for `hb`. -/
theorem vread_content_init_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L σ (olabels steps)) (hcov : VCovered ks steps ρ)
    (hacc : VAccessed ks L Rc σ steps) (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps)
    {j : Nat} {x : ObsRec ks K} (hx : steps[j]? = some x) (hr : x.ReadsVO ks l)
    (hno : ∀ m w, steps[m]? = some w → w.FixesV ks l → ¬ StepPrec G ρ m j) :
    x.pre.2 l = st₀.2 l :=
  vread_content_init hch hfr hx hr fun m w hm hw hf =>
    hno m w hw hf (vfix_read_hb hdd hst h0 hcor hS h12 hcov hacc hm hw hx hf hr)

end Keep

end Order

/-! ## The law of the store on the instance (B1.4.5) -/

/-- **B1.4.5**: with the deferred effect `obsD`, the steps of a chain satisfy the law `VFrame`
of the store. -/
theorem vframe_obsD {rep : Nat → Nat} {st : EState} {steps : List (ObsRec ks K)}
    (hch : OChain L T (obsD ks rep) st steps) : VFrame ks steps := by
  intro x hx l hnf hpre hpost
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hs := hch.step_at (List.getElem?_eq_getElem hi)
  have hno : ¬ Observed ks l := hpre.2.2.2
  rw [hs.2.2]
  unfold updateVO
  cases hd : steps[i].req.Deferred with
  | true =>
    have hsi : storedIn steps[i].req steps[i].pre.1 l = none :=
      Decidable.byContradiction fun h => hnf ⟨hno, .inr (.inr (.inl h))⟩
    simp only [↓reduceIte, obsD, hpost, hpre, hsi]
  | false =>
    have hw : steps[i].req.written steps[i].obs.1 l = none :=
      Decidable.byContradiction fun h => hnf ⟨hno, .inl h⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hw]

end Ern.ControlFlow
