import Ern.ControlFlow.ScopeStability
import Ern.ControlFlow.ScopeRefWitnesses
import Ern.ConcurrencyModel.WitnessSafeShared

/-!
# Scopes and concurrency: witnesses

Witnesses of B2.8.4 and B2.1.2 of the control flow design text on the concurrency model.

The witnesses on the reference run requests of contexts 0 and 1 from the initial state of Spec 1
§47 (the statics of `Ern.ControlFlow.ScopeRefW`: place 0 the provider, place 1 the slot, places 2
and 3 the outer places `x` and `y`, each with the root authority of its index held by frame 0), by
the executor of the reference extended with `depend`; every computed run is a run of the reference
(`LRun`). The verdict of a request is read in the relation of its operation (Spec 1 §58).

The graph witness of non-superposition reuses the accepted twin of the storage-reuse witness of the
concurrency model (`witness_s8_twin`): a write of `X` by context 1, a write of `Y` by context 0, on
the same bytes, with the end of validity of `X` before the begin of validity of `Y`; the accesses
of the two steps are on distinct leaves.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.ScopeConcW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.ScopeRefW

/-! ## Runs of requests of several contexts -/

/-- The initial state of the reference (Spec 1 §47). -/
def st0 : RefState := (SC.ofS3 (S3.init statics), [], [])

/-- The label of a request of a context. -/
def labC (x : RefReq × Nat) : Label := refLabel x.1 x.2 (refObs0 x.1)

/-- The requests `rs`, each with its context, from `st`, all successful. -/
def rr : RefState → List (RefReq × Nat) → Option RefState
  | st, [] => some st
  | st, x :: rs => (refStepD? KF mutexLayout x.1 x.2 (refObs0 x.1) st).bind fun st' => rr st' rs

/-- A computed run of requests is a run of the reference (C2). -/
theorem rr_sound : ∀ {st st' : RefState} {rs : List (RefReq × Nat)},
    rr st rs = some st' → LRun KF mutexLayout st (rs.map labC) st'
  | _, _, [], h => by cases h; exact .nil
  | st, _, x :: rs, h => by
    unfold rr at h
    cases hs : refStepD? KF mutexLayout x.1 x.2 (refObs0 x.1) st with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      exact .cons (refStepD?_sound KF mutexLayout hs) (rr_sound h)

/-- A computed reading of a reached state is the reading of a state reached by a run. -/
theorem reach_facts {α : Type} {rs : List (RefReq × Nat)} {f : RefState → α} {v : α}
    (h : (rr st0 rs).map f = some v) :
    ∃ st, LRun KF mutexLayout st0 (rs.map labC) st ∧ f st = v := by
  cases hr : rr st0 rs with
  | none => rw [hr] at h; cases h
  | some st => rw [hr, Option.map_some, Option.some.injEq] at h; exact ⟨st, rr_sound hr, h⟩

/-- A computed reading of a reached state and of the successful step of `r` by `c` from it is the
reading of a run and of a step of the reference. -/
theorem step_facts {α : Type} {rs : List (RefReq × Nat)} {r : RefReq} {c : Nat}
    {f : RefState → RefState → α} {v : α}
    (h : (rr st0 rs).bind (fun st => (refStepD? KF mutexLayout r c (refObs0 r) st).map (f st)) =
      some v) :
    ∃ st st', LRun KF mutexLayout st0 (rs.map labC) st ∧
      (RI KF).step r c (refObs0 r) st st' ∧ f st st' = v := by
  cases hr : rr st0 rs with
  | none => rw [hr] at h; cases h
  | some st =>
    rw [hr, Option.bind_some] at h
    cases hs : refStepD? KF mutexLayout r c (refObs0 r) st with
    | none => rw [hs] at h; cases h
    | some st' =>
      rw [hs, Option.map_some, Option.some.injEq] at h
      exact ⟨st, st', rr_sound hr, refStepD?_sound KF mutexLayout hs, h⟩

/-- The request `r` of `c` has a successful step from `st`. -/
def okB (r : RefReq) (c : Nat) (st : RefState) : Bool :=
  (refStepD? KF mutexLayout r c (refObs0 r) st).isSome

/-- The check gives a successful step of the reference (C2). -/
theorem okB_sound {r : RefReq} {c : Nat} {st : RefState} (h : okB r c st = true) :
    ∃ st', (RI KF).step r c (refObs0 r) st st' := by
  unfold okB at h
  cases hs : refStepD? KF mutexLayout r c (refObs0 r) st with
  | none => rw [hs] at h; cases h
  | some st' => exact ⟨st', refStepD?_sound KF mutexLayout hs⟩

/-- A successful kernel step of the reference is the `ok` outcome of its operation (C2). -/
theorem kstep_inv {op : KernelOp} {c : Nat} {st st' : RefState}
    (h : (RI KF).step (.kernel op) c () st st') : opStepC KF.toK op c st.1 (.ok st'.1) := by
  cases h with
  | kernel h => exact h

/-- A `depend` whose preconditions fail is `reject` (Spec 1 §64; C2). -/
theorem depend_rej {q x c : Nat} {st : RefState} (h : decide (DependPreC st.1 c q x) = false) :
    ∀ o, (RI KF).reject (.kernel (.depend q x)) c o st :=
  fun _ => show opStepC KF.toK (.depend q x) c st.1 .reject from
    Guarded.reject (of_decide_eq_false h)

/-! ## A dependency taken by a descendant context (B2.8.4) -/

/-- Context 0 allocates the unit of root 4 (authority 4, held by the slot 1), then creates
context 1 from its frame, with the local 5 (authority 5, held by the frame 1). -/
def remote : List (RefReq × Nat) := [(.kernel (.alloc 0 1 u1), 0), (.spawn [] [(none, 0)], 0)]

/-- **A dependency taken by a descendant context** (B2.8.4; Spec 1 §64, §70.3; C3, C4). Context 1
has no right on the root of the unit, in either mode, and the root authority 4 is not available to
it; `depend 5 4` by context 1 is `ok`, as `depend_ok` reads it: the anchor is active and ordered.
The `free` of the unit by context 0 is then `reject`. -/
theorem witness_remoteDepend :
    ∃ st st', LRun KF mutexLayout st0 (remote.map labC) st ∧
      (RI KF).step (.kernel (.depend 5 4)) 1 () st st' ∧
      ¬ HasRight (st.1.view 1) .observe 4 ∧ ¬ HasRight (st.1.view 1) .modify 4 ∧
      ¬ Avail st.1 1 4 ∧ (st.1.view 1).Active 4 ∧ EffAnchorOKC st.1 4 ((st.1.view 1).pframe 5) ∧
      ∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o st' := by
  obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := remote) (r := .kernel (.depend 5 4)) (c := 1)
    (f := fun (st st' : RefState) => (decide (HasRight (st.1.view 1) .observe 4),
      decide (HasRight (st.1.view 1) .modify 4), decide (Avail st.1 1 4),
      refRej? KF (.kernel (.free 4 0)) 0 st')) (v := (false, false, false, true))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
  obtain ⟨ha, ho⟩ := depend_ok (kstep_inv hs)
  exact ⟨st, st', hr, hs, of_decide_eq_false h₁, of_decide_eq_false h₂, of_decide_eq_false h₃, ha,
    ho, refRej?_sound KF mutexLayout h₄⟩

/-- **Twin (1): without the dependency** (Spec 1 §70): the `free` of the unit by context 0 is
`ok`. -/
theorem witness_remoteDepend_none :
    ∃ st, LRun KF mutexLayout st0 (remote.map labC) st ∧
      ∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st' := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := remote) (f := okB (.kernel (.free 4 0)) 0) (v := true)
    (by decide +kernel)
  exact ⟨st, hr, okB_sound hv⟩

/-- Context 0 allocates the unit of root 4, derives from its root authority the authority 5 over
the leaf 4, and creates context 1 from its frame, yielding 5 to it, with the local 5 (authority 6,
held by the frame 1). -/
def granted : List (RefReq × Nat) :=
  [(.kernel (.alloc 0 1 u1), 0), (.kernel (.derive 4 [4] .observe), 0), (.spawn [5] [(none, 0)], 0)]

/-- **Twin (2): an authorized dependency, ended before the closing** (B2.8.4; Spec 1 §64, §69,
§70; C4). The derivative 5 of the unit is yielded to context 1 at its creation and is available to
it; `depend 5 5` by context 1 is `ok`, and the `free` of the unit by context 0 is then `reject`;
after context 1 ends `5` and releases the derivative, the `free` is `ok`. -/
theorem witness_grantedDepend :
    (∃ st st', LRun KF mutexLayout st0 (granted.map labC) st ∧ Avail st.1 1 5 ∧
      (RI KF).step (.kernel (.depend 5 5)) 1 () st st' ∧
      ∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o st') ∧
    ∃ st, LRun KF mutexLayout st0 ((granted ++ [(RefReq.kernel (.depend 5 5), 1),
        (RefReq.kernel (.endUse 5), 1), (RefReq.kernel (.release 5), 1)]).map labC) st ∧
      ∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := granted) (r := .kernel (.depend 5 5)) (c := 1)
      (f := fun (st st' : RefState) => (decide (Avail st.1 1 5), refRej? KF (.kernel (.free 4 0)) 0 st'))
      (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, st', hr, of_decide_eq_true hv.1, hs, refRej?_sound KF mutexLayout hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := granted ++ [(RefReq.kernel (.depend 5 5), 1),
        (RefReq.kernel (.endUse 5), 1), (RefReq.kernel (.release 5), 1)])
      (f := okB (.kernel (.free 4 0)) 0) (v := true) (by decide +kernel)
    exact ⟨st, hr, okB_sound hv⟩

/-- Context 0 creates context 1 from the base frame (local 4), then enters a frame 2 with the
locals 5 and 6, writes 5, and allocates from the provider 5 the unit of root 7 (authority 7) for
the slot 6. -/
def unrelated : List (RefReq × Nat) :=
  [(.spawn [] [(none, 0)], 0), (.kernel (.enter [] [(none, 0), (none, 0)]), 0),
   (.kernel (.write 5 [5]), 0), (.kernel (.alloc 5 6 u1), 0)]

/-- **Twin (3): a context created before the entry in the frame** (Spec 1 §64.3; C3; B2.8.4).
The frame 2 of the holder of the anchor 7 is not an `ancestorC` of the frame 1 of the local 4 of
context 1: every outcome of `depend 4 7` by context 1 is `reject` (`depend_reject`), although the
other preconditions hold. -/
theorem witness_unrelatedDepend :
    ∃ st, LRun KF mutexLayout st0 (unrelated.map labC) st ∧
      (st.1.view 1).Usable 4 ∧ HasRight (st.1.view 1) .modify 4 ∧ (st.1.view 1).Active 7 ∧
      (∀ o, opStepC KF.toK (.depend 4 7) 1 st.1 o → o = .reject) ∧
      ∀ o, (RI KF).reject (.kernel (.depend 4 7)) 1 o st := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := unrelated)
    (f := fun st => ((decide ((st.1.view 1).Usable 4), decide (HasRight (st.1.view 1) .modify 4),
      decide ((st.1.view 1).Active 7)),
      ((st.1.A[st.1.flat.effAnchor 7]?).bind fun z => st.1.flat.hframe z.holder,
        (st.1.view 1).pframe 4, decide (st.1.ancestorC 2 1), decide (DependPreC st.1 1 4 7))))
    (v := ((true, true, true), (some 2, some 1, false, false))) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇⟩ := hv
  have hna : ∀ z g f, st.1.A[st.1.flat.effAnchor 7]? = some z → st.1.flat.hframe z.holder = some g →
      (st.1.view 1).pframe 4 = some f → ¬ st.1.ancestorC g f := by
    intro z g f hz hg hf
    rw [hz, Option.bind_some, hg, Option.some.injEq] at h₄
    rw [hf, Option.some.injEq] at h₅
    subst h₄ h₅
    exact of_decide_eq_false h₆
  exact ⟨st, hr, of_decide_eq_true h₁, of_decide_eq_true h₂, of_decide_eq_true h₃,
    fun _ h => depend_reject hna h, depend_rej h₇⟩

/-! ## The guarantee on `depend` along a run (B2.8.4) -/

/-- The state before the step `i` of a run of requests from the initial state. -/
def runStates (rs : List (RefReq × Nat)) (i : Nat) : RefState := (rr st0 (rs.take i)).getD st0

/-- Every prefix of the run of requests `rs` is computed. -/
def prefixesOk (rs : List (RefReq × Nat)) : Bool :=
  (List.range (rs.length + 1)).all fun i => (rr st0 (rs.take i)).isSome

/-- A computed run of requests is a run of the reference (C2). -/
theorem run_of_isSome {rs : List (RefReq × Nat)} (h : (rr st0 rs).isSome = true) :
    ∃ st, LRun KF mutexLayout st0 (rs.map labC) st := by
  cases hr : rr st0 rs with
  | none => rw [hr] at h; cases h
  | some st => exact ⟨st, rr_sound hr⟩

/-- Every step `depend q x` of a context `c` in `lbls` takes an anchor available to `c` in the
state before it, as a Boolean. -/
def depGuarB (σ : Nat → RefState) (lbls : List Label) : Bool :=
  (List.range lbls.length).all fun i => match lbls[i]? with
    | some (.kernel c (.depend _ x)) => decide (Avail (σ i).1 c x)
    | _ => true

/-- The check gives the guarantee on `depend` (B2.8.4). -/
theorem depGuar_of {σ : Nat → RefState} {lbls : List Label} (h : depGuarB σ lbls = true) :
    DepGuar σ lbls := by
  intro i hi c q x he
  have hc := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [List.getElem?_eq_getElem hi, he] at hc
  exact of_decide_eq_true hc

/-- The run of `granted`, then `depend 5 5`, `endUse 5` and `release 5` by context 1. -/
def grantedRun : List (RefReq × Nat) :=
  granted ++ [(.kernel (.depend 5 5), 1), (.kernel (.endUse 5), 1), (.kernel (.release 5), 1)]

/-- The run of `remote`, then `depend 5 4` by context 1. -/
def remoteRun : List (RefReq × Nat) := remote ++ [(.kernel (.depend 5 4), 1)]

/-- **Habitation of the guarantee on `depend`** (B2.8.4). The run of `grantedRun` is a run of the
reference, every prefix of it is computed, its step 3 is `depend 5 5` by context 1, and every
`depend` of it takes an anchor available to its context in the state before it. -/
theorem witness_depGuar :
    (∃ st, LRun KF mutexLayout st0 (grantedRun.map labC) st) ∧
      prefixesOk grantedRun = true ∧
      (grantedRun.map labC)[3]? = some (.kernel 1 (.depend 5 5)) ∧
      DepGuar (runStates grantedRun) (grantedRun.map labC) :=
  ⟨run_of_isSome (by decide +kernel), by decide +kernel, rfl, depGuar_of (by decide +kernel)⟩

/-- **Twin: a dependency on an anchor that is not available** (B2.8.4). The run of `remoteRun` is a
run of the reference, every prefix of it is computed, and the guarantee on `depend` fails at its
step 2, `depend 5 4` by context 1. -/
theorem witness_depGuar_fails :
    (∃ st, LRun KF mutexLayout st0 (remoteRun.map labC) st) ∧
      prefixesOk remoteRun = true ∧
      (remoteRun.map labC)[2]? = some (.kernel 1 (.depend 5 4)) ∧
      ¬ DepGuar (runStates remoteRun) (remoteRun.map labC) := by
  have hn : decide (Avail (runStates remoteRun 2).1 1 4) = false := by decide +kernel
  exact ⟨run_of_isSome (by decide +kernel), by decide +kernel, rfl,
    fun hd => of_decide_eq_false hn (hd 2 (by decide) 1 5 4 rfl)⟩

/-! ## Closing without order (B2.8.2) -/

/-- Context 0 allocates the unit of root 4, derives from its root authority the authority 5 in
mode `Modify` over the leaf 4, and creates context 1, yielding 5 to it; context 1 writes the leaf 4
through 5 and releases 5. -/
def unordered : List (RefReq × Nat) :=
  [(.kernel (.alloc 0 1 u1), 0), (.kernel (.derive 4 [4] .modify), 0), (.spawn [5] [], 0),
   (.kernel (.write 5 [4]), 1), (.kernel (.release 5), 1)]

/-- **Closing without order** (Spec 1 §70; C51; B2.8.2). Context 1 has written in the unit through
a yielded derivative, then released it; it is still live, and was neither terminated nor joined:
the run has no `terminate` and no `join`. The `free` of the unit by context 0 is `ok`: the kernel
asks for no `hb` order. -/
theorem witness_unordered :
    ∃ st, LRun KF mutexLayout st0 (unordered.map labC) st ∧ st.1.Live 1 ∧
      ∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st' := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := unordered)
    (f := fun st => (decide (st.1.Live 1), okB (.kernel (.free 4 0)) 0 st)) (v := (true, true))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  exact ⟨st, hr, of_decide_eq_true hv.1, okB_sound hv.2⟩

/-! ## Stability of the closing under another context (B2.8.4) -/

/-- An authority available to a context is an authority of the state. -/
theorem avail_lt {s : SC} {c x : Nat} (h : Avail s c x) : x < s.A.length := by
  obtain ⟨y, hy, ho⟩ := h
  have hx : s.A[x]? ≠ none := by
    intro hn
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [hn] at ho; exact ho
    · have horg : s.flat.org x = none := by
        show (s.A[x]?).bind (·.origin) = none
        rw [hn]; rfl
      unfold S3.ancs chain at hy
      cases x with
      | zero => cases hy
      | succ k =>
        unfold chainF at hy
        rw [horg] at hy
        cases hy
  match Nat.lt_or_ge x s.A.length with
  | .inl hl => exact hl
  | .inr hg => exact (hx (List.getElem?_eq_none_iff.2 hg)).elim

/-- `UnitUntouched`, checked on the authorities of the state. -/
theorem untouched_of {s : SC} {c p : Nat}
    (h : ∀ x < s.A.length, Avail s c x → ¬ Touches s p x ∧ ∀ z ∈ s.flat.ancs x, ¬ Touches s p z) :
    UnitUntouched s c p :=
  fun x hx => h x (avail_lt hx) hx

/-- **Habitation of the hypotheses of the stability of `read`** (B2.8.4). After `remote` and a
write of its local by context 1: `free 4 0` is enabled for context 0, the unit 4 is owned by the
slot 1, neither is touched by an authority available to context 1, and `read 5 [5]` by context 1
is `ok`; the authority 5 is available to context 1, so the hypotheses on the unit and its slot
constrain it; `freeStable_read` keeps `free 4 0` enabled after it. -/
theorem witness_stable_read :
    ∃ st st', LRun KF mutexLayout st0 ((remote ++ [(RefReq.kernel (.write 5 [5]), 1)]).map labC) st ∧
      (RI KF).step (.kernel (.read 5 [5])) 1 () st st' ∧
      FreePre KF.toK (st.1.view 0) 4 0 ∧ OptP (st.1.P[4]?) (fun pl => pl.owner = .place 1) False ∧
      Avail st.1 1 5 ∧ UnitUntouched st.1 1 4 ∧ UnitUntouched st.1 1 1 ∧
      FreePre KF.toK (st'.1.view 0) 4 0 := by
  obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := remote ++ [(RefReq.kernel (.write 5 [5]), 1)])
    (r := .kernel (.read 5 [5])) (c := 1)
    (f := fun (st _ : RefState) => (decide (FreePre KF.toK (st.1.view 0) 4 0),
      decide (OptP (st.1.P[4]?) (fun (pl : Place) => pl.owner = .place 1) False),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 4 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 4 z),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 1 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 1 z), decide (Avail st.1 1 5)))
    (v := (true, true, true, true, true)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
  have hu₁ := untouched_of (of_decide_eq_true h₃)
  have hu₂ := untouched_of (of_decide_eq_true h₄)
  exact ⟨st, st', hr, hs, of_decide_eq_true h₁, of_decide_eq_true h₂, of_decide_eq_true h₅, hu₁, hu₂,
    freeStable_read KF.toK 5 [5] st.1 st'.1 0 1 4 0 1 (by decide) (of_decide_eq_true h₁)
      (of_decide_eq_true h₂) hu₁ hu₂ (fun _ _ h => by cases h) (kstep_inv hs)⟩

/-- **The availability of the anchor of `depend` is needed** (B2.8.4). After `remote`, `free 4 0`
is enabled for context 0, neither the unit 4 nor its slot 1 is touched by an authority available
to context 1, and the anchor 4 is not available to context 1; `depend 5 4` by context 1 is `ok`
and `free 4 0` is no longer enabled: without the availability of the anchor, the statement of
stability fails for `depend`. -/
theorem witness_stable_depend_needs_avail :
    ∃ st st' : RefState, LRun KF mutexLayout st0 (remote.map labC) st ∧
      opStepC KF.toK (.depend 5 4) 1 st.1 (.ok st'.1) ∧
      FreePre KF.toK (st.1.view 0) 4 0 ∧ OptP (st.1.P[4]?) (fun pl => pl.owner = .place 1) False ∧
      UnitUntouched st.1 1 4 ∧ UnitUntouched st.1 1 1 ∧ ¬ Avail st.1 1 4 ∧
      ¬ FreePre KF.toK (st'.1.view 0) 4 0 := by
  obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := remote) (r := .kernel (.depend 5 4)) (c := 1)
    (f := fun (st st' : RefState) => (decide (FreePre KF.toK (st.1.view 0) 4 0),
      decide (OptP (st.1.P[4]?) (fun (pl : Place) => pl.owner = .place 1) False),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 4 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 4 z),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 1 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 1 z),
      decide (Avail st.1 1 4), decide (FreePre KF.toK (st'.1.view 0) 4 0)))
    (v := (true, true, true, true, false, false)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hv
  exact ⟨st, st', hr, kstep_inv hs, of_decide_eq_true h₁, of_decide_eq_true h₂,
    untouched_of (of_decide_eq_true h₃), untouched_of (of_decide_eq_true h₄),
    of_decide_eq_false h₅, of_decide_eq_false h₆⟩

/-! ## Non-superposition on a graph (B2.1.2; C27, C51) -/

/-- No leaf is accessed by both steps `i` and `j` in the sense of 11e, as a Boolean. -/
def noCommonLeafB (ks : KShared) (L : MutexLayout) (R : CtlOrders)
    (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) (i j : Nat) : Bool :=
  match lbls[i]?, lbls[j]? with
  | some li, some lj =>
    match classify ks L R (σ i) li, classify ks L R (σ j) lj with
    | some a, some b => a.all fun x => b.all fun y => x.leaf != y.leaf
    | _, _ => true
  | _, _ => true

/-- The check gives that no leaf is accessed by both steps (C36, C38, C39). -/
theorem noCommonLeaf_of {ks : KShared} {L : MutexLayout} {R : CtlOrders}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {i j : Nat}
    (h : noCommonLeafB ks L R σ lbls i j = true) :
    ¬ ∃ x y, StepAccess ks L R σ lbls i x ∧ StepAccess ks L R σ lbls j y ∧ x.leaf = y.leaf := by
  rintro ⟨x, y, ⟨hi, a, ha, hx⟩, ⟨hj, b, hb, hy⟩, hl⟩
  unfold noCommonLeafB at h
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  simp only [ha, hb, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact h x hx y hy hl

/-- A computed access of the step `i` is an access of that step (C36, C38, C39). -/
theorem stepAccess_of {ks : KShared} {L : MutexLayout} {R : CtlOrders}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {i l : Nat} {ls : List Nat}
    (hi : i < lbls.length)
    (h : (classify ks L R (σ i) lbls[i]).map (·.map (·.leaf)) = some ls) (hl : l ∈ ls) :
    ∃ x, StepAccess ks L R σ lbls i x ∧ x.leaf = l := by
  cases ha : classify ks L R (σ i) lbls[i] with
  | none => rw [ha] at h; cases h
  | some acc =>
    rw [ha, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact ⟨x, ⟨hi, acc, ha, hx⟩, rfl⟩

/-- **Twin of non-superposition: end, then begin** (B2.1.2; C27, C51). On the accepted twin of the
storage-reuse witness of the concurrency model, the write of `X` by context 1 (event 4, step 3) and
the write of `Y` by context 0 (event 11, step 9) conflict; no leaf is accessed by both steps;
`HbIrrefl`, `LifetimeOrdered`, Q2 and Q3 hold; the end of validity of `X` (event 9) is `hb`-before
the begin of validity of `Y` (event 10). `non_superposition` applies: the identities differ, an end
of one is `hb`-before a begin of the other, and the begins are not both `hb`-before the accesses. -/
theorem witness_reuse :
    s8tG.toGraph.HbIrrefl ∧ LifetimeOrdered s8tG.toGraph s8tD ∧
    CorrQ2 kAtomic mutexLayout refOrders s8tσ s8tL s8tG.toGraph s8tK s8tD ∧ CorrQ3 s8tD ∧
    s8tK.ev 3 = some 4 ∧ s8tK.ev 9 = some 11 ∧ s8tG.toGraph.IsAcc 4 ∧ s8tG.toGraph.IsAcc 11 ∧
    s8tG.toGraph.Conflict 4 11 ∧
    (∃ x, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 3 x ∧ x.leaf = 7) ∧
    (∃ y, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 9 y ∧ y.leaf = 8) ∧
    (¬ ∃ x y, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 3 x ∧
      StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 9 y ∧ x.leaf = y.leaf) ∧
    s8tG.toGraph.EndOf 9 (s8tD.sid 4) ∧ s8tG.toGraph.BeginOf 10 (s8tD.sid 11) ∧
    s8tG.toGraph.HB 9 10 ∧
    s8tD.sid 4 ≠ s8tD.sid 11 ∧
    ¬ ((∀ w, s8tG.toGraph.BeginOf w (s8tD.sid 11) → s8tG.toGraph.HB w 4) ∧
      (∀ w, s8tG.toGraph.BeginOf w (s8tD.sid 4) → s8tG.toGraph.HB w 11)) := by
  obtain ⟨hS, -, hq2, hq3, -⟩ := witness_s8_twin (pm := fun _ _ _ _ _ _ => true)
  have hirr : s8tG.toGraph.HbIrrefl := hS.consistent.2.2.2.2.1
  have hL := hS.lifetime
  have hno := noCommonLeaf_of (ks := kAtomic) (L := mutexLayout) (R := refOrders) (σ := s8tσ)
    (lbls := s8tL) (i := 3) (j := 9) (by decide +kernel)
  have hc : s8tG.toGraph.Conflict 4 11 := by decide +kernel
  obtain ⟨hne, -, hn⟩ := non_superposition (σ := s8tσ) s8tD hirr hL hq2 hq3 (i := 3) (j := 9)
    (a := 4) (d := 11) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hc hno
  exact ⟨hirr, hL, hq2, hq3, by decide, by decide, by decide +kernel, by decide +kernel, hc,
    stepAccess_of (by decide) (by decide +kernel) (List.mem_singleton_self 7),
    stepAccess_of (by decide) (by decide +kernel) (List.mem_singleton_self 8), hno,
    by decide, by decide, by decide +kernel, hne, hn⟩

end Ern.ControlFlow.ScopeConcW
