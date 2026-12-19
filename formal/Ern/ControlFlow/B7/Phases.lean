import Ern.ConcurrencyModel.SpawnValue

/-!
# B7 — the private phase machine of a launch and its equivalence with C4 and C5 (B7.5)

The four phases of B7.5 (Create, Transfer, Yield, Final), computed on private states that no
other context sees, beside the reference transition of the base (`SpawnValPre`, `spawnValEff`,
`SpawnPre`, `spawnEff`), which is unchanged. The machine reports the first phase and the first check
of that phase that fails.

* `createPhase`, `transferPhase`, `phases`: the four phases of C5 (C5.1–C5.4) in their order; the
  prior checks (`params`, `paramsApart`) are distinguished from the recheck at the yield
  (`paramsAtYield`, C5.3); the clause of Spec 1 §63.8 that reads the final state (`noSelfLock`) is
  checked at Final, on the state at the start of each transfer.
* `phases_iff`: the machine succeeds if and only if `SpawnValPre` holds, and its final state is then
  `spawnValEff`.
* `phases4`, `phases4_iff`: the same for C4 alone, with `SpawnPre` and `spawnEff`.

Not represented here: C22 (encapsulation level) and R1-M (discipline level), which stay outside this
equivalence; the events of the phases (block F10 of the design, `Ern.ControlFlow.B7.Events`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The checks of phase Create (C4.1, C4.3, C4.5, C5 item 2, C5 item 5), in their order. -/
inductive CreateCheck where
  | creatorLive
  | params
  | localsOK
  | freshDst
  | paramsApart
deriving DecidableEq, Repr

/-- The checks at the start of a transfer (C5.2, C5 items 1, 3, 4; Spec 1 §63.1–§63.6), in their
order. -/
inductive TransferCheck where
  | srcUsable
  | dstUsable
  | srcRight
  | sameShape
  | srcInit
  | dstUninit
  | disjoint
  | noOutsideDerived
  | notPinned
  | depsValid
deriving DecidableEq, Repr

/-- The checks of phase Final (C5.4; Spec 1 §63.6–§63.9, §72.3, §72.4), in their order; `noSelfLock
i` is Spec 1 §63.8 for the transfer `i`. -/
inductive FinalCheck where
  | noSelfLock (i : Nat)
  | anchorOrder
  | dstUsableAfter
  | originHidden
  | anchorOrderHeld
deriving DecidableEq, Repr

/-- The first failing check of the phase machine (B7.5): phase, transfer index, check. -/
inductive PhaseFail where
  | create (w : CreateCheck)
  | transfer (i : Nat) (w : TransferCheck)
  | yield
  | final (w : FinalCheck)
deriving DecidableEq, Repr

/-- A check: fails with `w` unless `p`. -/
def chk {ε : Type} (p : Prop) [Decidable p] (w : ε) : Except ε Unit :=
  if p then .ok () else .error w

/-- **Phase Create** (C5.1, B7.5 item 1): the prior checks of the creating context (C4.1, C4.3,
C4.5, C5 item 2, C5 item 5), then the new context, its frame and its locals, without any yield
(`spawnCreate`). -/
def createPhase (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Except PhaseFail SC := do
  chk (s.stk c ≠ []) (.create .creatorLive)
  chk (∀ a ∈ ps, OptP ((s.view c).A[a]?) (fun y => y.active = true ∧
    y.holder = .frame (s.view c).top ∧ y.origin ≠ none) False) (.create .params)
  chk (ShapeOK s.P.length ls.toShape) (.create .localsOK)
  chk (∀ v ∈ vs, FreshRootLocal s ls v.2) (.create .freshDst)
  chk (∀ a ∈ ps, ∀ v ∈ vs, ∀ l ∈ (s.view c).afp a, l ∉ footprint s.P v.1) (.create .paramsApart)
  return spawnCreate s c ls

/-- The checks at the start of the transfer of `(src, dst)` in state `t` (C5.2; the clauses of
`ValTransferPre` other than §63.8, which reads the final state). -/
def startChecks (k : K) [DecidablePred k.Pinned] (t : SC) (c src dst : Nat) (i : Nat) :
    Except PhaseFail Unit := do
  chk ((t.view c).Usable src) (.transfer i .srcUsable)
  chk ((t.view c).Usable dst) (.transfer i .dstUsable)
  chk (HasRight (t.view c) .modify src) (.transfer i .srcRight)
  chk (SameShape (t.view c).P src dst) (.transfer i .sameShape)
  chk (∀ l ∈ footprint (t.view c).P src, (t.view c).I l = .init) (.transfer i .srcInit)
  chk (∀ l ∈ footprint (t.view c).P dst, (t.view c).I l = .uninit) (.transfer i .dstUninit)
  chk (¬ overlap (t.view c).P src dst) (.transfer i .disjoint)
  chk (∃ g ∈ List.range (t.view c).A.length, Grounds (t.view c) .modify src g ∧
    ∀ j ∈ List.range (t.view c).A.length, ActiveDerivedOutside (t.view c) src j →
      RightChain (t.view c) g j) (.transfer i .noOutsideDerived)
  chk (∀ l ∈ footprint (t.view c).P src, ¬ k.Pinned l ∧ (t.view c).pin l = false)
    (.transfer i .notPinned)
  chk (∀ x ∈ movedDeps (t.view c) src, (t.view c).Active x) (.transfer i .depsValid)

/-- **Phase Transfer** (C5.2, B7.5 item 2): each pair in the explicit order, checked at the start
of its phase on the state produced by the earlier ones, then transferred by the effect of O4. -/
def transferPhase (k : K) [DecidablePred k.Pinned] (c : Nat) :
    Nat → SC → List (Nat × Nat) → Except PhaseFail SC
  | _, t, [] => .ok t
  | i, t, v :: vs => do
    startChecks k t c v.1 v.2 i
    transferPhase k c (i + 1) (transferEffC t c v.1 v.2) vs

/-- The clause of Spec 1 §63.8 for one transfer, read on the final state `fin` (C5.4). -/
def SelfLockFree (fin : S3) (t : SC) (c src : Nat) : Prop :=
  ∀ j ∈ List.range (t.view c).A.length,
    OptP ((t.view c).A[j]?) (fun y => heldIn (t.view c).P src y.holder) False → ¬ SelfLock fin j

/-- Decidability of the clause of Spec 1 §63.8 (C5.4). -/
instance (fin : S3) (t : SC) (c src : Nat) : Decidable (SelfLockFree fin t c src) := by
  unfold SelfLockFree; infer_instance

/-- Spec 1 §63.8 for every transfer, each on the state at its start, against the final state. -/
def selfLockChecks (fin : S3) (c : Nat) : Nat → SC → List (Nat × Nat) → Except PhaseFail Unit
  | _, _, [] => .ok ()
  | i, t, v :: vs => do
    chk (SelfLockFree fin t c v.1) (.final (.noSelfLock i))
    selfLockChecks fin c (i + 1) (transferEffC t c v.1 v.2) vs

/-- **The phase machine of C5** (B7.5): Create, Transfer, Yield (C5.3 recheck of the parameters,
then their yield to the new frame), Final (C5.4); the first failing check is reported; the final
state is the only public one. -/
def phases (k : K) [DecidablePred k.Pinned] (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape)
    (vs : List (Nat × Nat)) : Except PhaseFail SC := do
  let t0 ← createPhase s c ps ls vs
  let tn ← transferPhase k c 0 t0 vs
  chk (∀ a ∈ ps, OptP ((tn.view c).A[a]?) (fun y => y.active = true ∧
    y.holder = .frame (tn.view c).top ∧ y.origin ≠ none) False) .yield
  let fin := yieldEff tn ps s.nF
  selfLockChecks fin.flat c 0 t0 vs
  chk (AnchorOrderC fin) (.final .anchorOrder)
  chk (∀ v ∈ vs, fin.flat.Usable v.2) (.final .dstUsableAfter)
  chk (∀ p ∈ ps, ParamOriginHidden (fin.view s.C.length) p) (.final .originHidden)
  chk (AnchorOrderHeldC fin) (.final .anchorOrderHeld)
  return fin

/-! ## Equivalence with the reference transition -/

/-- A sequenced computation succeeds exactly when its first part succeeds and its continuation
succeeds on the result. -/
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

/-- A check succeeds exactly when its proposition holds. -/
theorem chk_ok {ε : Type} {p : Prop} [Decidable p] {w : ε} {u : Unit} :
    chk p w = .ok u ↔ p := by
  unfold chk; split <;> simp_all

/-- Sequencing a check: the continuation runs exactly when the proposition holds. -/
theorem chk_bind {ε α : Type} {p : Prop} [Decidable p] {w : ε} {f : Unit → Except ε α} {x : α} :
    (chk p w >>= f) = .ok x ↔ p ∧ f () = .ok x := by
  unfold chk; split <;> simp_all [bind, Except.bind]

/-- The start checks of a transfer succeed exactly when the clauses of `ValTransferPre` other than
§63.8 hold. -/
theorem startChecks_ok {k : K} [DecidablePred k.Pinned] {t : SC} {c src dst i : Nat} {u : Unit} :
    startChecks k t c src dst i = .ok u ↔
    (t.view c).Usable src ∧ (t.view c).Usable dst ∧ HasRight (t.view c) .modify src ∧
    SameShape (t.view c).P src dst ∧ (∀ l ∈ footprint (t.view c).P src, (t.view c).I l = .init) ∧
    (∀ l ∈ footprint (t.view c).P dst, (t.view c).I l = .uninit) ∧ ¬ overlap (t.view c).P src dst ∧
    (∃ g ∈ List.range (t.view c).A.length, Grounds (t.view c) .modify src g ∧
      ∀ j ∈ List.range (t.view c).A.length, ActiveDerivedOutside (t.view c) src j →
        RightChain (t.view c) g j) ∧
    (∀ l ∈ footprint (t.view c).P src, ¬ k.Pinned l ∧ (t.view c).pin l = false) ∧
    (∀ x ∈ movedDeps (t.view c) src, (t.view c).Active x) := by
  simp only [startChecks, chk_bind, chk_ok]

/-- `transfersEff` on no pair (C5.2), by definition. -/
theorem tEff_nil (c : Nat) (t : SC) : transfersEff c t [] = t := rfl

/-- `transfersEff` on a first pair (C5.2), by definition. -/
theorem tEff_cons (c : Nat) (t : SC) (v : Nat × Nat) (vs : List (Nat × Nat)) :
    transfersEff c t (v :: vs) = transfersEff c (transferEffC t c v.1 v.2) vs := rfl

/-- `ValTransfersPre` on no pair (C5.2), by definition. -/
theorem vtp_nil (k : K) (fin : S3) (c : Nat) (t : SC) : ValTransfersPre k fin c t [] = True := rfl

/-- `ValTransfersPre` on a first pair (C5.2), by definition. -/
theorem vtp_cons (k : K) (fin : S3) (c : Nat) (t : SC) (v : Nat × Nat) (vs : List (Nat × Nat)) :
    ValTransfersPre k fin c t (v :: vs) =
      (ValTransferPre k fin t c v.1 v.2 ∧ ValTransfersPre k fin c (transferEffC t c v.1 v.2) vs) :=
  rfl

/-- `ValTransfersPre` without its final-state clause (C5.2). -/
def StartPre (k : K) [DecidablePred k.Pinned] (c : Nat) : SC → List (Nat × Nat) → Prop
  | _, [] => True
  | t, v :: vs => (∃ u, startChecks k t c v.1 v.2 0 = .ok u) ∧ StartPre k c (transferEffC t c v.1 v.2) vs

/-- The final-state clause of `ValTransfersPre` for every transfer (C5.4, Spec 1 §63.8). -/
def SelfFree (fin : S3) (c : Nat) : SC → List (Nat × Nat) → Prop
  | _, [] => True
  | t, v :: vs => SelfLockFree fin t c v.1 ∧ SelfFree fin c (transferEffC t c v.1 v.2) vs

/-- The start checks do not depend on the index that labels their failure. -/
theorem startChecks_idx {k : K} [DecidablePred k.Pinned] {t : SC} {c src dst i j : Nat} :
    (∃ u, startChecks k t c src dst i = .ok u) ↔ (∃ u, startChecks k t c src dst j = .ok u) := by
  simp only [startChecks_ok]

/-- `ValTransfersPre` splits into its start clauses and its final-state clause (C5.2, C5.4). -/
theorem valTransfersPre_split {k : K} [DecidablePred k.Pinned] {fin : S3} {c : Nat} :
    ∀ {t : SC} {vs : List (Nat × Nat)},
      ValTransfersPre k fin c t vs ↔ StartPre k c t vs ∧ SelfFree fin c t vs
  | _, [] => by simp [vtp_nil, StartPre, SelfFree]
  | t, v :: vs => by
    rw [vtp_cons, valTransfersPre_split (t := transferEffC t c v.1 v.2) (vs := vs)]
    simp only [StartPre, SelfFree]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨⟨⟨(), startChecks_ok.2 ⟨h.srcUsable, h.dstUsable, h.srcRight, h.sameShape, h.srcInit,
        h.dstUninit, h.disjoint, h.noOutsideDerived, h.notPinned, h.depsValid⟩⟩, h1⟩,
        h.noSelfLock, h2⟩
    · rintro ⟨⟨⟨u, h⟩, h1⟩, hs, h2⟩
      obtain ⟨a, b, c', d, e, f, g, i', j, l⟩ := startChecks_ok.1 h
      exact ⟨⟨a, b, c', d, e, f, g, i', j, l, hs⟩, h1, h2⟩

/-- **Phase Transfer** succeeds exactly when every pair passes its start checks on the state
produced by the earlier transfers, and it then ends in `transfersEff` (C5.2). -/
theorem transferPhase_ok {k : K} [DecidablePred k.Pinned] {c : Nat} :
    ∀ {i : Nat} {t t' : SC} {vs : List (Nat × Nat)},
      transferPhase k c i t vs = .ok t' ↔ StartPre k c t vs ∧ t' = transfersEff c t vs
  | _, t, t', [] => by
    simp only [transferPhase, StartPre, tEff_nil, true_and, Except.ok.injEq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | i, t, t', v :: vs => by
    simp only [transferPhase, StartPre, tEff_cons]
    rw [bind_ok]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨h1, h2⟩ := transferPhase_ok.1 h
      exact ⟨⟨startChecks_idx.1 ⟨u, hu⟩, h1⟩, h2⟩
    · rintro ⟨⟨hs, h1⟩, h2⟩
      obtain ⟨u, hu⟩ := (startChecks_idx (i := 0) (j := i)).1 hs
      exact ⟨u, hu, transferPhase_ok.2 ⟨h1, h2⟩⟩

/-- The final-state checks of Spec 1 §63.8 succeed exactly when `SelfFree` holds (C5.4). -/
theorem selfLockChecks_ok {fin : S3} {c : Nat} :
    ∀ {i : Nat} {t : SC} {vs : List (Nat × Nat)} {u : Unit},
      selfLockChecks fin c i t vs = .ok u ↔ SelfFree fin c t vs
  | _, _, [], _ => by simp [selfLockChecks, SelfFree]
  | i, t, v :: vs, u => by
    rw [selfLockChecks, SelfFree, chk_bind, selfLockChecks_ok]

/-- **Phase Create** succeeds exactly when the prior checks hold, and it ends in `spawnCreate`
(C5.1). -/
theorem createPhase_ok {s t : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}
    {vs : List (Nat × Nat)} :
    createPhase s c ps ls vs = .ok t ↔ s.stk c ≠ [] ∧
      (∀ a ∈ ps, OptP ((s.view c).A[a]?) (fun y => y.active = true ∧
        y.holder = .frame (s.view c).top ∧ y.origin ≠ none) False) ∧
      ShapeOK s.P.length ls.toShape ∧ (∀ v ∈ vs, FreshRootLocal s ls v.2) ∧
      (∀ a ∈ ps, ∀ v ∈ vs, ∀ l ∈ (s.view c).afp a, l ∉ footprint s.P v.1) ∧
      t = spawnCreate s c ls := by
  simp only [createPhase, bind_ok, chk_ok, exists_const, pure, Except.pure, Except.ok.injEq]
  exact ⟨fun ⟨a, b, c', d, e, f⟩ => ⟨a, b, c', d, e, f.symm⟩,
    fun ⟨a, b, c', d, e, f⟩ => ⟨a, b, c', d, e, f.symm⟩⟩

/-- **The phase machine is the reference transition of C5** (B7.5; C5.1–C5.4, C5 items 1–5): the
four phases succeed in their order if and only if `SpawnValPre` holds, and their final state is
then `spawnValEff`. Every check of a phase is a field of `SpawnValPre`: Create gives `creatorLive`,
`params`, `localsOK`, `freshDst`, `paramsApart`; Transfer gives `transfers` but its §63.8 clause;
Yield gives `paramsAtYield`; Final gives the §63.8 clause of `transfers`, `anchorOrder`,
`dstUsableAfter`, `originHidden`, `anchorOrderHeld`. Fragment: every state, every request of C5. -/
theorem phases_iff (k : K) [DecidablePred k.Pinned] (s : SC) (c : Nat) (ps : List Nat)
    (ls : LocalShape) (vs : List (Nat × Nat)) (fin : SC) :
    phases k s c ps ls vs = .ok fin ↔ SpawnValPre k s c ps ls vs ∧ fin = spawnValEff s c ps ls vs := by
  simp only [phases, bind_ok, chk_ok, exists_const, pure, Except.pure, Except.ok.injEq,
    createPhase_ok, transferPhase_ok, selfLockChecks_ok]
  constructor
  · rintro ⟨t0, ⟨hl, hp, hsh, hf, hap, rfl⟩, tn, ⟨hst, rfl⟩, hy, hsl, hao, hdu, hoh, haoh, rfl⟩
    exact ⟨⟨hl, hp, hsh, hf, valTransfersPre_split.2 ⟨hst, hsl⟩, hap, hy, hao, hdu, hoh, haoh⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨hst, hsf⟩ := valTransfersPre_split.1 h.transfers
    exact ⟨_, ⟨h.creatorLive, h.params, h.localsOK, h.freshDst, h.paramsApart, rfl⟩,
      _, ⟨hst, rfl⟩, h.paramsAtYield, hsf, h.anchorOrder, h.dstUsableAfter, h.originHidden,
      h.anchorOrderHeld, rfl⟩

/-- **The first failing phase is a refusal of C5** (B7.5): when the machine stops at a check,
`SpawnValPre` does not hold; the refusal is the `reject` of the base, not a compensation. -/
theorem phases_error (k : K) [DecidablePred k.Pinned] (s : SC) (c : Nat) (ps : List Nat)
    (ls : LocalShape) (vs : List (Nat × Nat)) (e : PhaseFail)
    (h : phases k s c ps ls vs = .error e) : ¬ SpawnValPre k s c ps ls vs := fun hp => by
  rw [(phases_iff k s c ps ls vs _).2 ⟨hp, rfl⟩] at h
  cases h

/-- **The phase machine of C4 alone** (B7.5, C4.1–C4.5): Create with the yield of the parameters
(`spawnEff`), then Final (§72.3, §72.4); no transfer. -/
def phases4 (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) : Except PhaseFail SC := do
  chk (s.stk c ≠ []) (.create .creatorLive)
  chk (∀ a ∈ ps, OptP ((s.view c).A[a]?) (fun y => y.active = true ∧
    y.holder = .frame (s.view c).top ∧ y.origin ≠ none) False) (.create .params)
  chk (ShapeOK s.P.length ls.toShape) (.create .localsOK)
  let fin := spawnEff s c ps ls
  chk (∀ p ∈ ps, ParamOriginHidden (fin.view s.C.length) p) (.final .originHidden)
  chk (AnchorOrderHeldC fin) (.final .anchorOrderHeld)
  return fin

/-- **The phase machine of C4 is the reference transition** (B7.5; C4.1–C4.5): it succeeds if and
only if `SpawnPre` holds, and its final state is then `spawnEff`. Fragment: every state, every
request of C4. -/
theorem phases4_iff (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (fin : SC) :
    phases4 s c ps ls = .ok fin ↔ SpawnPre s c ps ls ∧ fin = spawnEff s c ps ls := by
  simp only [phases4, bind_ok, chk_ok, exists_const, pure, Except.pure, Except.ok.injEq]
  exact ⟨fun ⟨a, b, c', d, e, f⟩ => ⟨⟨a, b, c', d, e⟩, f.symm⟩,
    fun ⟨⟨a, b, c', d, e⟩, f⟩ => ⟨a, b, c', d, e, f.symm⟩⟩

end Ern.ControlFlow.B7
