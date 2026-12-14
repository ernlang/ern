import Ern.ControlFlow.ScopeTerm
import Ern.ControlFlow.ScopeRefWitnesses

/-!
# Mandatory termination: witnesses on the reference instance

Witnesses of the termination contract of B2.3.2 of the control flow design text (Design Note 001
§2.3) on the reference instance, with the contract `carrierT`: a place carries an obligation when
it holds an active authority among the declared carriers.

The kernel witnesses run requests of context 0 from the initial state of Spec 1 §47 (the statics
of `Ern.ControlFlow.ScopeRefW`: place 0 the provider, place 1 the slot, places 2 and 3 the outer
places `x` and `y`, each with the root authority of its index held by frame 0); every computed run
is a run of the reference (`LRun`). The verdict of the last request is read in the reference
(`LStep`, the relation of its operation) and in the interface under the contract. The structured
witnesses run the structured machine of B2.8.1 on the interface under the contract, by the
executor of `Ern.ControlFlow.ScopeExec` guarded by the contract.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ern.ControlFlow.ScopeTermW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.ScopeRefW

/-! ## Kernel runs -/

/-- The initial state of the reference (Spec 1 §47). -/
def st0 : RefState := (SC.ofS3 (S3.init statics), [], [])

/-- The label of a request of context 0. -/
def lab (r : RefReq) : Label := refLabel r 0 (refObs0 r)

/-- The requests `rs` of context 0 from `st`, all successful. -/
def reqRun : RefState → List RefReq → Option RefState
  | st, [] => some st
  | st, r :: rs => (refStepB? KF mutexLayout r 0 (refObs0 r) st).bind fun st' => reqRun st' rs

/-- A computed run of requests is a run of the reference (C2). -/
theorem reqRun_sound : ∀ {st st' : RefState} {rs : List RefReq},
    reqRun st rs = some st' → LRun KF mutexLayout st (rs.map lab) st'
  | _, _, [], h => by cases h; exact .nil
  | st, _, r :: rs, h => by
    unfold reqRun at h
    cases hs : refStepB? KF mutexLayout r 0 (refObs0 r) st with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      exact .cons (refStepB?_sound KF mutexLayout hs) (reqRun_sound h)

/-- A computed reading of the state reached by the requests `rs` is the reading of a state
reached by a run of the reference. -/
theorem reach_facts {α : Type} {rs : List RefReq} {f : RefState → α} {v : α}
    (h : (reqRun st0 rs).map f = some v) :
    ∃ st, LRun KF mutexLayout st0 (rs.map lab) st ∧ f st = v := by
  cases hr : reqRun st0 rs with
  | none => rw [hr] at h; cases h
  | some st => rw [hr, Option.map_some, Option.some.injEq] at h; exact ⟨st, reqRun_sound hr, h⟩

/-- The witness contract of the carriers `cs` on the reference (B2.3.2). -/
abbrev CT (cs : List Nat) : TermContract (RI KF) := carrierT cs

/-- The reference under the contract of the carriers `cs` (B2.3.2). -/
abbrev TI (cs : List Nat) : OpInterface := termInterface (RI KF) (CT cs)

/-- The request `r` of context 0 has a successful step in the reference and ends a value that
carries an obligation. -/
def layerRejects (cs : List Nat) (r : RefReq) (st : RefState) : Bool :=
  (refStepB? KF mutexLayout r 0 (refObs0 r) st).isSome && !decide (CarrierOK cs r 0 st)

/-- The request `r` of context 0 has a successful step in the reference and ends no value that
carries an obligation. -/
def layerAccepts (cs : List Nat) (r : RefReq) (st : RefState) : Bool :=
  (refStepB? KF mutexLayout r 0 (refObs0 r) st).isSome && decide (CarrierOK cs r 0 st)

/-- **The kernel accepts, the layer rejects** (B2.3.2): the check gives a successful step in the
reference and the class `reject` under the contract. -/
theorem layerRejects_sound {cs : List Nat} {r : RefReq} {st : RefState}
    (h : layerRejects cs r st = true) :
    (∃ st', (RI KF).step r 0 (refObs0 r) st st') ∧ (TI cs).reject r 0 (refObs0 r) st := by
  unfold layerRejects at h
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hs : refStepB? KF mutexLayout r 0 (refObs0 r) st with
  | none => rw [hs] at h₁; cases h₁
  | some st' =>
    exact ⟨⟨st', refStepB?_sound KF mutexLayout hs⟩,
      term_reject (carrierT cs) (X := refIExecB KF mutexLayout) hs
        (fun hE => h₂ (endOK_carrier_iff.1 hE))⟩

/-- The check gives a successful step under the contract (B2.3.2). -/
theorem layerAccepts_sound {cs : List Nat} {r : RefReq} {st : RefState}
    (h : layerAccepts cs r st = true) : ∃ st', (TI cs).step r 0 (refObs0 r) st st' := by
  unfold layerAccepts at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hs : refStepB? KF mutexLayout r 0 (refObs0 r) st with
  | none => rw [hs] at h₁; cases h₁
  | some st' => exact ⟨st', refStepB?_sound KF mutexLayout hs, endOK_carrier_iff.2 h₂⟩

/-! ## The kernel accepts, the layer rejects -/

/-- A carrier derived from `x` (authority 4) stored in `y` (place 3) (Spec 1 §60, §65). -/
def carUse : List RefReq := [.kernel (.derive 2 [2] .observe), .kernel (.store 4 3)]

/-- A unit of root 4 and part 5, and a carrier derived from `x` (authority 5) stored in the part 5
(Spec 1 §60, §65, §71). -/
def carFree : List RefReq :=
  [.kernel (.alloc 0 1 u2), .kernel (.derive 2 [2] .observe), .kernel (.store 5 5)]

/-- A carrier derived from `x` (authority 4), passed to a frame whose local is the place 4, and
stored there (Spec 1 §60, §65, §72). -/
def carExit : List RefReq :=
  [.kernel (.derive 2 [2] .observe), .kernel (.enter [4] [(none, 0)]), .kernel (.store 4 4)]

/-- **The kernel accepts, the layer rejects: end of use** (B2.3.2; Design Note 001 §2.3; Spec 1
§69). The place 3 holds the carrier 4: `endUse 3` has a successful step in the reference and is
`reject` under the contract. Twins: after the `release` of the carrier, `endUse 3` is accepted;
after the `transfer` of 3 to the place 1, `endUse 3` is accepted and the obligation is at 1. -/
theorem witness_endUse :
    (∃ st, LRun KF mutexLayout st0 (carUse.map lab) st ∧ (CT [4]).obl st 3 ∧
      (∃ st', (RI KF).step (.kernel (.endUse 3)) 0 () st st') ∧
      (TI [4]).reject (.kernel (.endUse 3)) 0 () st) ∧
    (∃ st, LRun KF mutexLayout st0 ((carUse ++ [RefReq.kernel (.release 4)]).map lab) st ∧
      ∃ st', (TI [4]).step (.kernel (.endUse 3)) 0 () st st') ∧
    ∃ st, LRun KF mutexLayout st0 ((carUse ++ [RefReq.kernel (.transfer 3 1)]).map lab) st ∧
      (∃ st', (TI [4]).step (.kernel (.endUse 3)) 0 () st st') ∧ (CT [4]).obl st 1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carUse)
      (f := fun st => (decide ((CT [4]).obl st 3),
        layerRejects [4] (.kernel (.endUse 3)) st)) (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, of_decide_eq_true hv.1, layerRejects_sound hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carUse ++ [RefReq.kernel (.release 4)])
      (f := layerAccepts [4] (.kernel (.endUse 3))) (v := true) (by decide +kernel)
    exact ⟨st, hr, layerAccepts_sound hv⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carUse ++ [RefReq.kernel (.transfer 3 1)])
      (f := fun st => (layerAccepts [4] (.kernel (.endUse 3)) st,
        decide ((CT [4]).obl st 1))) (v := (true, true))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, layerAccepts_sound hv.1, of_decide_eq_true hv.2⟩

/-- **The kernel accepts, the layer rejects: end of a unit** (B2.3.2; Design Note 001 §2.3;
Spec 1 §70). The part 5 of the unit 4 holds the carrier 5: `free 4 0` has a successful step in the
reference and is `reject` under the contract. Twin: after the `release` of the carrier, it is
accepted. -/
theorem witness_free :
    (∃ st, LRun KF mutexLayout st0 (carFree.map lab) st ∧ (CT [5]).obl st 5 ∧
      (∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st') ∧
      (TI [5]).reject (.kernel (.free 4 0)) 0 () st) ∧
    ∃ st, LRun KF mutexLayout st0 ((carFree ++ [RefReq.kernel (.release 5)]).map lab) st ∧
      ∃ st', (TI [5]).step (.kernel (.free 4 0)) 0 () st st' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carFree)
      (f := fun st => (decide ((CT [5]).obl st 5),
        layerRejects [5] (.kernel (.free 4 0)) st)) (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, of_decide_eq_true hv.1, layerRejects_sound hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carFree ++ [RefReq.kernel (.release 5)])
      (f := layerAccepts [5] (.kernel (.free 4 0))) (v := true) (by decide +kernel)
    exact ⟨st, hr, layerAccepts_sound hv⟩

/-- **The kernel accepts, the layer rejects: frame exit** (B2.3.2; Design Note 001 §2.3; Spec 1
§72, §73). The local 4 of the entered frame holds the carrier 4: `exit` has a successful step in
the reference and is `reject` under the contract. Twin: after the `release` of the carrier, it is
accepted. -/
theorem witness_exit :
    (∃ st, LRun KF mutexLayout st0 (carExit.map lab) st ∧ (CT [4]).obl st 4 ∧
      (∃ st', (RI KF).step (.kernel .exit) 0 () st st') ∧
      (TI [4]).reject (.kernel .exit) 0 () st) ∧
    ∃ st, LRun KF mutexLayout st0 ((carExit ++ [RefReq.kernel (.release 4)]).map lab) st ∧
      ∃ st', (TI [4]).step (.kernel .exit) 0 () st st' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carExit)
      (f := fun st => (decide ((CT [4]).obl st 4),
        layerRejects [4] (.kernel .exit) st)) (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, of_decide_eq_true hv.1, layerRejects_sound hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carExit ++ [RefReq.kernel (.release 4)])
      (f := layerAccepts [4] (.kernel .exit)) (v := true) (by decide +kernel)
    exact ⟨st, hr, layerAccepts_sound hv⟩

/-- **Initialization is not the criterion** (B2.3.2; Spec 1 §71). After `alloc 0 1 [root]`, the
slot 1 has no `Init` leaf and holds the root authority 4 of the storage 4 it owns, taken as a
carrier: `endUse 1` has a successful step in the reference and is `reject` under the contract. -/
theorem witness_uninitOwner :
    ∃ st, LRun KF mutexLayout st0 ([RefReq.kernel (.alloc 0 1 [(none, 0)])].map lab) st ∧
      (∀ l ∈ footprint st.1.P 1, st.1.I l ≠ .init) ∧ OwnedIn st.1.P 1 4 ∧
      OptP (st.1.A[4]?) (fun y => y.origin = none ∧ 4 ∈ y.footprint ∧ y.holder = .place 1 ∧
        y.active = true) False ∧
      (∃ st', (RI KF).step (.kernel (.endUse 1)) 0 () st st') ∧
      (TI [4]).reject (.kernel (.endUse 1)) 0 () st := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := [RefReq.kernel (.alloc 0 1 [(none, 0)])])
    (f := fun st => (decide (∀ l ∈ footprint st.1.P 1, st.1.I l ≠ .init),
      decide (OwnedIn st.1.P 1 4), decide (OptP (st.1.A[4]?) (fun (y : Authority) => y.origin = none ∧
        4 ∈ y.footprint ∧ y.holder = .place 1 ∧ y.active = true) False),
      layerRejects [4] (.kernel (.endUse 1)) st)) (v := (true, true, true, true))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
  exact ⟨st, hr, of_decide_eq_true h₁, of_decide_eq_true h₂, of_decide_eq_true h₃,
    layerRejects_sound h₄⟩

/-! ## The structured machine under the contract -/

section Run

variable (cs : List Nat)

/-- The scope operations under the contract: `free r 0` ends the unit of root `r` (B2.8.1). -/
abbrev tops : ScopeOps (TI cs) := termOps (carrierT cs) (ops KF)

/-- The executor under the contract. -/
def tX : IExec (TI cs) := termIExec (carrierT cs) (refIExecB KF mutexLayout)

/-- A move of context 0. -/
def tmv : Move (TI cs) := ⟨0, refPick 0 false⟩

/-- The initial configuration: context 0 starts `p` from the initial state (Spec 1 §47). -/
def tinit (p : SProg (TI cs)) : SConfig (TI cs) := ⟨st0, [(0, SThread.start p)]⟩

/-- The run of `n` moves of context 0. -/
def trun (p : SProg (TI cs)) (n : Nat) :
    Option (List (StepLabel (TI cs) × SConfig (TI cs)) × SConfig (TI cs)) :=
  srunX (tX cs) (tops cs) (tinit cs p) (List.replicate n (tmv cs))

/-- An operation with a fixed request. -/
def top (r : RefReq) (hr : refKind r = .plain := by rfl) : SProg (TI cs) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) none .trap

/-- A scope whose unit has the shape `u2` (root 4, part 5), from the provider 0 for the slot 1
(B2.1.4). -/
def tsc (b : SProg (TI cs)) : SProg (TI cs) := .scope ⟨.kernel (.alloc 0 1 u2), rfl⟩ 0 .trap b

/-- The requests of the operation steps of a run. -/
def okR (tr : List (StepLabel (TI cs) × SConfig (TI cs))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .op _ r _ _ => some r
    | _ => none

/-- The requests of the failure steps of a run. -/
def failR (tr : List (StepLabel (TI cs) × SConfig (TI cs))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .fail _ r _ => some r
    | _ => none

/-- The request in front of context 0. -/
def headR (cfg : SConfig (TI cs)) : Option RefReq :=
  (cfg.thr 0).bind fun th => match th.head (tops cs) with
    | .req r _ => some r
    | _ => none

/-- Context 0 has finished. -/
def finished (cfg : SConfig (TI cs)) : Bool :=
  match cfg.thr 0 with
  | some th => match th.head (tops cs) with
    | .finished => true
    | _ => false
  | none => false

/-- Context 0 has trapped. -/
def trapped (cfg : SConfig (TI cs)) : Bool :=
  match cfg.thr 0 with
  | some th => th.trapped
  | none => false

end Run

section Facts

variable {cs : List Nat}

/-- A computed reading of a run is the reading of a run of the structured machine. -/
theorem trun_facts {α : Type} {p : SProg (TI cs)} {n : Nat}
    {f : List (StepLabel (TI cs) × SConfig (TI cs)) × SConfig (TI cs) → α} {v : α}
    (h : (trun cs p n).map f = some v) :
    ∃ tr cfg, SRun (tops cs) (tinit cs p) tr cfg ∧ f (tr, cfg) = v := by
  cases hr : trun cs p n with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨x.1, x.2, srunX_sound _ _ hr, h⟩

/-- **A terminal request refused by the contract blocks its context** (B2.3.2, B2.4.1): when the
check finds the kernel request in front of context 0 accepted by the reference and refused by the
contract, it is `reject` for every observation, and context 0 has no step. -/
theorem blocked {cfg : SConfig (TI cs)} {op : KernelOp} (hh : headR cs cfg = some (.kernel op))
    (hj : layerRejects cs (.kernel op) cfg.st = true) :
    (∀ o, (TI cs).reject (.kernel op) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (tops cs) cfg l cfg' := by
  have hr : ∀ o, (TI cs).reject (.kernel op) 0 o cfg.st := fun o => (layerRejects_sound hj).2
  refine ⟨hr, fun hl => ?_⟩
  unfold headR at hh
  cases hth : cfg.thr 0 with
  | none => rw [hth] at hh; cases hh
  | some th =>
    rw [hth, Option.bind_some] at hh
    split at hh
    · rename_i r' h hhd
      cases hh
      exact blocked_no_step hth hhd (fun o => .inl (hr o)) hl
    · cases hh

end Facts

/-! ## Exit of a scope under the contract -/

/-- The body that derives a carrier from `x` (authority 5) and stores it in the part 5. -/
def body0 (cs : List Nat) : SProg (TI cs) :=
  .seq (top cs (.kernel (.derive 2 [2] .observe))) (top cs (.kernel (.store 5 5)))

/-- The scope of `body0`, left by normal completion. -/
def exitN (cs : List Nat) : SProg (TI cs) := tsc cs (body0 cs)

/-- The scope of `body0`, left by a transfer to the enclosing block. -/
def exitX (cs : List Nat) : SProg (TI cs) :=
  .block 0 (tsc cs (.seq (body0 cs) (.xfer (.named 0) .normal)))

/-- `exitN` with a `defer` that releases the carrier. -/
def deferN (cs : List Nat) : SProg (TI cs) :=
  tsc cs (.seq (body0 cs) (.defer .always (top cs (.kernel (.release 5)))))

/-- `exitX` with a `defer` that releases the carrier. -/
def deferX (cs : List Nat) : SProg (TI cs) :=
  .block 0 (tsc cs (.seq (body0 cs) (.seq (.defer .always (top cs (.kernel (.release 5))))
    (.xfer (.named 0) .normal))))

/-- `exitN` where the value of the part 5 is transferred to `y` (place 3) before the exit, with
an `errdefer` that would release the carrier. -/
def moveOut (cs : List Nat) : SProg (TI cs) :=
  tsc cs (.seq (body0 cs) (.seq (.defer .onError (top cs (.kernel (.release 5))))
    (top cs (.kernel (.transfer 5 3)))))

/-- The requests of `body0` after the allocation of its unit. -/
def bodyReqs : List RefReq :=
  [.kernel (.alloc 0 1 u2), .kernel (.derive 2 [2] .observe), .kernel (.store 5 5)]

/-- **Exit of a scope under the contract** (B2.3.2, B2.7.2; B2.8.1 step 4). The part 5 of the unit
holds the carrier 5 at the exit. By normal completion, and by a transfer to the enclosing block,
the terminal request `free 4 0` is `reject` for every observation and context 0 has no step, with
no failure step and no trap; every operation step of the run satisfied the contract. -/
theorem witness_scopeExit :
    (∃ tr cfg, SRun (tops [5]) (tinit [5] (exitN [5])) tr cfg ∧ okR [5] tr = bodyReqs ∧
      failR [5] tr = [] ∧ trapped [5] cfg = false ∧ OpsEndOK (CT [5]) (tinit [5] (exitN [5])) tr ∧
      (∀ o, (TI [5]).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (tops [5]) cfg l cfg') ∧
    ∃ tr cfg, SRun (tops [5]) (tinit [5] (exitX [5])) tr cfg ∧ okR [5] tr = bodyReqs ∧
      failR [5] tr = [] ∧ trapped [5] cfg = false ∧ OpsEndOK (CT [5]) (tinit [5] (exitX [5])) tr ∧
      (∀ o, (TI [5]).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (tops [5]) cfg l cfg' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := exitN [5]) (n := 6)
      (f := fun x => ((okR [5] x.1, failR [5] x.1), (trapped [5] x.2, headR [5] x.2,
        layerRejects [5] (.kernel (.free 4 0)) x.2.st)))
      (v := ((bodyReqs, []), (false, some (.kernel (.free 4 0)), true))) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hv
    obtain ⟨hrj, hno⟩ := blocked h₄ h₅
    exact ⟨tr, cfg, hr, h₁, h₂, h₃, srun_endOK _ hr, hrj, hno⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := exitX [5]) (n := 10)
      (f := fun x => ((okR [5] x.1, failR [5] x.1), (trapped [5] x.2, headR [5] x.2,
        layerRejects [5] (.kernel (.free 4 0)) x.2.st)))
      (v := ((bodyReqs, []), (false, some (.kernel (.free 4 0)), true))) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hv
    obtain ⟨hrj, hno⟩ := blocked h₄ h₅
    exact ⟨tr, cfg, hr, h₁, h₂, h₃, srun_endOK _ hr, hrj, hno⟩

/-- **Twins of the exit under the contract** (B2.3.2, B2.7.2). A `defer` whose body releases the
carrier: both paths finish, the release before the terminal request. The value of the part 5 is
transferred to `y` before the exit, with an `errdefer` not selected on the normal exit: the path
finishes without the release, and the obligation is at the destination `y`. -/
theorem witness_scopeExit_twins :
    (∃ tr cfg, SRun (tops [5]) (tinit [5] (deferN [5])) tr cfg ∧
      okR [5] tr = bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)] ∧
      finished [5] cfg = true) ∧
    (∃ tr cfg, SRun (tops [5]) (tinit [5] (deferX [5])) tr cfg ∧
      okR [5] tr = bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)] ∧
      finished [5] cfg = true) ∧
    ∃ tr cfg, SRun (tops [5]) (tinit [5] (moveOut [5])) tr cfg ∧
      okR [5] tr = bodyReqs ++ [.kernel (.transfer 5 3), .kernel (.free 4 0)] ∧
      finished [5] cfg = true ∧ (CT [5]).obl cfg.st 3 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := deferN [5]) (n := 16)
      (f := fun x => (okR [5] x.1, finished [5] x.2))
      (v := (bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)], true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := deferX [5]) (n := 22)
      (f := fun x => (okR [5] x.1, finished [5] x.2))
      (v := (bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)], true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := moveOut [5]) (n := 15)
      (f := fun x => (okR [5] x.1, finished [5] x.2,
        decide ((CT [5]).obl x.2.st 3)))
      (v := (bodyReqs ++ [.kernel (.transfer 5 3), .kernel (.free 4 0)], true, true))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, of_decide_eq_true hv.2.2⟩

end Ern.ControlFlow.ScopeTermW
