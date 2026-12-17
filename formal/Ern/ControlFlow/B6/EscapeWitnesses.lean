import Ern.ControlFlow.B6.InvokeWitnesses
import Ern.ControlFlow.B6.Escape
import Ern.ControlFlow.B5.EndWitnesses

/-!
# B6 — witnesses of escape and results (B6.5, B6.9, B6.10; B4.6; B2 units)

The restated hand-written verdicts of the joined witness files `b6-temoins-etape2.lean` (B6.18)
and `b6-temoins-etape4.lean`, then functions
that build a closure and return it by the result protocol of block B4, the contract check
`escapeOK` against the kernel verdict, the premises of `O8` and `O4` evaluated one by one, and the
traces of delivered results before and after `O7`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe KOp KMode PStep Item Callee Env Ctx Desig Operand Impl PMode Ref
  elabCall)
open Ern.ControlFlow.B4.PW (toOp)
open Ern.ControlFlow.B5.W (uu)

/-! ## Restated verdicts (`b6-temoins-etape2.lean`, B6.18; `b6-temoins-etape4.lean`) -/

/-- A caller with a destination `0` and an input `1`; a callee that receives the result authority
`2` and an observation `3` of the input, with a local `2` and an environment `3`. -/
def maker : List Op :=
  [.enter [] [lf, lf], .write 1 [1], .derive 0 [0] .modify, .derive 1 [1] .observe,
   .enter [2, 3] [lf, lf], .write 4 [2]]

/-- Restated from B6.18, witness 4; `B6W1.environment_over_a_callee_local_cannot_be_returned` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). An environment that holds an observation of a local of the callee cannot be transferred to
the destination of the caller; used and released in the callee, it lets the callee return. An
environment that holds an observation derived from the parameter is transferred and survives the
return: the caller reads through it, cannot write the input, and can after releasing it. -/
theorem environment_over_a_callee_local_cannot_be_returned :
    obs (maker ++ [.derive 4 [2] .observe, .store 6 3, .transfer 3 0]) = .stopped 8 .reject ∧
    obs (maker ++ [.derive 4 [2] .observe, .store 6 3, .read 6 [2], .release 6, .exit]) =
      .accepted 11 ∧
    obs (maker ++ [.derive 3 [1] .observe, .store 6 3, .transfer 3 0, .exit, .read 6 [1]]) =
      .accepted 11 ∧
    obs (maker ++ [.derive 3 [1] .observe, .store 6 3, .transfer 3 0, .exit, .write 1 [1]]) =
      .stopped 10 .reject ∧
    obs (maker ++ [.derive 3 [1] .observe, .store 6 3, .transfer 3 0, .exit, .release 6,
      .write 1 [1]]) = .accepted 12 := by
  decide +kernel

/-- Restated from B6.18, witness 5; `B6W1.capture_of_a_unit_blocks_its_end_within_the_frame` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). Within one frame, an observation of a leaf of a unit, stored in a local of the frame, blocks
the `O13` of the unit; after its release the unit ends. -/
theorem capture_of_a_unit_blocks_its_end_within_the_frame :
    obs (uu ++ [.write 3 [4], .derive 3 [4] .observe, .store 4 0, .free 3 7]) =
      .stopped 6 .reject ∧
    obs (uu ++ [.write 3 [4], .derive 3 [4] .observe, .store 4 0, .read 4 [4], .release 4,
      .free 3 7]) = .accepted 9 := by
  decide +kernel

/-- An environment `0` of parts `1` and `2`, a second place `3` of the same shape, and an
observation of the part `1` stored in the part `2`. -/
def selfRef : List Op :=
  [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1], .derive 0 [1] .observe, .store 2 2]

/-- Restated from B6.18, witness 6; `B6W1.environment_observing_its_own_part_neither_moves_nor_ends` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). The kernel accepts the storage and the read through it. The environment can then neither be
transferred nor ended; after the release of the stored observation it is transferred, or
ended. -/
theorem environment_observing_its_own_part_neither_moves_nor_ends :
    obs selfRef = .accepted 4 ∧ obs (selfRef ++ [.read 2 [1]]) = .accepted 5 ∧
    obs (selfRef ++ [.transfer 0 3]) = .stopped 4 .reject ∧
    obs (selfRef ++ [.endUse 0]) = .stopped 4 .reject ∧
    obs (selfRef ++ [.release 2, .transfer 0 3]) = .accepted 6 ∧
    obs (selfRef ++ [.release 2, .endUse 0]) = .accepted 6 := by
  decide +kernel

/-- A source `0`, an environment `1`, a place `2` for a view and a second environment place `3`:
the capture `4` stored in the environment, and the view `5` derived from it and stored in `2`. -/
def viewed : List Op :=
  [.enter [] [lf, lf, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 4 1,
   .derive 4 [0] .observe, .store 5 2]

/-- Restated from B6.18, witness 8; `B6W1.result_derived_from_a_capture_keeps_the_capture_not_the_place` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). While the view is active the capture cannot be released and the environment cannot be ended,
but the environment is transferred to another place and both the view and the capture are still
read. After the view, the capture is released and the source is written. -/
theorem result_derived_from_a_capture_keeps_the_capture_not_the_place :
    obs viewed = .accepted 6 ∧
    obs (viewed ++ [.release 4]) = .stopped 6 .reject ∧
    obs (viewed ++ [.endUse 1]) = .stopped 6 .reject ∧
    obs (viewed ++ [.transfer 1 3, .read 5 [0], .read 4 [0]]) = .accepted 9 ∧
    obs (viewed ++ [.release 5, .release 4, .write 0 [0]]) = .accepted 9 := by
  decide +kernel


/-- Restated from `B6W2.view_returned_by_an_invocation_keeps_the_capture` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). After the return the caller reads through the view. The capture cannot be released and the
environment cannot be ended while the view is active; the environment is transferred to another
place and the view is still read. After the view, the capture is released and the source is
written. -/
theorem view_returned_by_an_invocation_keeps_the_capture :
    obs invoked = .accepted 11 ∧ obs (invoked ++ [.read 8 [0]]) = .accepted 12 ∧
    obs (invoked ++ [.release 4]) = .stopped 11 .reject ∧
    obs (invoked ++ [.endUse 1]) = .stopped 11 .reject ∧
    obs (invoked ++ [.transfer 1 3, .read 8 [0]]) = .accepted 13 ∧
    obs (invoked ++ [.release 8, .release 4, .write 0 [0]]) = .accepted 14 := by
  decide +kernel

/-- Restated from `B6W2.view_of_the_environment_survives_its_parameter_and_freezes_the_environment` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). The view survives the end of the parameter and is read by the caller. The environment can
then be neither transferred, nor ended, nor written; after the release of the view it is
transferred. -/
theorem view_of_the_environment_survives_its_parameter_and_freezes_the_environment :
    obs invokedOnValue = .accepted 10 ∧ obs (invokedOnValue ++ [.read 7 [1]]) = .accepted 11 ∧
    obs (invokedOnValue ++ [.transfer 1 3]) = .stopped 10 .reject ∧
    obs (invokedOnValue ++ [.endUse 1]) = .stopped 10 .reject ∧
    obs (invokedOnValue ++ [.write 1 [1]]) = .stopped 10 .reject ∧
    obs (invokedOnValue ++ [.release 7, .transfer 1 3]) = .accepted 12 := by
  decide +kernel

/-- A source `0`, an environment `1` holding the observation `3` of the source, and a
destination `2`. The caller replaces its reservation by the `Modify` authority `5`, derives the
result authority `6` and enters; the callee moves the environment into its local `3`, derives the
view `9` from the capture, stores it in its local `4` and delivers it. -/
def consumedWithView : List Op :=
  [.enter [] [lf, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 3 1,
   .derive 1 [1] .observe, .release 4, .derive 1 [1] .modify, .derive 2 [2] .modify,
   .enter [5, 6] [lf, lf], .transfer 1 3, .derive 3 [0] .observe, .store 9 4, .transfer 4 2]

/-- Restated from `B6W2.view_returned_by_a_consuming_invocation_outlives_the_capture` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). The return is accepted although the environment, and the capture it holds, end with the
callee. The caller then reads through the view, which restricts the source until its release.
Inside the callee, neither the release of the capture nor the end of the moved environment is
accepted while the view is active. -/
theorem view_returned_by_a_consuming_invocation_outlives_the_capture :
    obs consumedWithView = .accepted 13 ∧ obs (consumedWithView ++ [.exit]) = .accepted 14 ∧
    obs (consumedWithView ++ [.exit, .read 9 [0]]) = .accepted 15 ∧
    obs (consumedWithView ++ [.exit, .write 0 [0]]) = .stopped 14 .reject ∧
    obs (consumedWithView ++ [.exit, .release 9, .write 0 [0]]) = .accepted 16 ∧
    obs (consumedWithView ++ [.release 3, .exit]) = .stopped 13 .reject ∧
    obs (consumedWithView ++ [.endUse 3, .exit]) = .stopped 13 .reject := by
  decide +kernel

/-- A source `0`, an environment `1` whose observation `3` of the source has been released, and
a spare place `2`. -/
def withdrawn : List Op :=
  [.enter [] [lf, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 3 1, .release 3]

/-- Restated from `B6W2.withdrawn_capture_leaves_an_initialised_leaf` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). The leaf of the withdrawn capture is still transferred as an initialised value, and the
source is written again. The kernel accepts an invocation whose body does not exercise the
capture and rejects the read through it. A new observation stored in the same leaf is read by a
later invocation. -/
theorem withdrawn_capture_leaves_an_initialised_leaf :
    obs withdrawn = .accepted 5 ∧ obs (withdrawn ++ [.transfer 1 2]) = .accepted 6 ∧
    obs (withdrawn ++ [.write 0 [0]]) = .accepted 6 ∧
    obs (withdrawn ++ [.derive 1 [1] .observe, .enter [4] [], .exit]) = .accepted 8 ∧
    obs (withdrawn ++ [.derive 1 [1] .observe, .enter [4] [], .read 3 [0]]) =
      .stopped 7 .reject ∧
    obs (withdrawn ++ [.derive 0 [0] .observe, .store 4 1, .derive 1 [1] .observe, .enter [5] [],
      .read 4 [0], .exit]) = .accepted 11 := by
  decide +kernel

/-- The origin and the activity of the authority `a` after the run of `os` from the empty base
frame; `none` if the run is not accepted, if `a` does not exist or if it has no origin. -/
def originAfter (os : List Op) (a : Nat) : Option (Nat × Bool) :=
  match lrun kB (LState.init []) os with
  | none => none
  | some L =>
    match L.kern.A[a]? with
    | none => none
    | some e => e.origin.map fun o => (o, e.active)

/-- Restated from `B6W2.delivered_view_is_reanchored_on_the_first_surviving_origin` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). After a non-consuming invocation the view `8` keeps the capture `4` as its origin, and the
capture is active. A view `7` derived from the receiver parameter `4` has the root `1` of the
environment as its origin once the parameter has ended. Before the return of the consuming
invocation the view `9` has the capture `3` as its origin; after it, the capture is inactive and
the origin of the view is the root `0` of the source. -/
theorem delivered_view_is_reanchored_on_the_first_surviving_origin :
    originAfter invoked 8 = some (4, true) ∧
    originAfter invoked 4 = some (0, true) ∧
    originAfter invokedOnValue 7 = some (1, true) ∧
    originAfter invokedOnValue 4 = some (1, false) ∧
    originAfter consumedWithView 9 = some (3, true) ∧
    originAfter (consumedWithView ++ [.exit]) 9 = some (0, true) ∧
    originAfter (consumedWithView ++ [.exit]) 3 = some (0, false) := by
  decide +kernel


/-! ## Instruments -/

/-- The kernel state a run from the initial state reaches. -/
def ks (os : List Op) : Option S3 := (lrun kB L0 os).map (·.kern)

/-- The authority `a` after the run of `os`. -/
def au (os : List Op) (a : Nat) : Option Authority := (ks os).bind (·.A[a]?)

/-- The anchors of the place `p` after the run of `os` (S1 §64, §65). -/
def dOf (os : List Op) (p : Nat) : Option (List Nat) := (ks os).map (·.D p)

/-- The operations of an elaborated call plan without its last step (the state before `O7`). -/
def initP (p : Option (List (PStep Nat) × Ctx)) : List Op :=
  (p.map (·.1.dropLast.map (toOp ·.op))).getD []

/-- The retentions of an elaborated plan after a prefix. -/
def ret (iv : Bool) (L : LState) (pre : List Op) (p : Option (List (PStep Nat) × Ctx)) :
    Option (List (KeepKind × Prov)) := do
  let c ← cx L pre
  let q ← p
  pure (retained iv c q.1)

/-- The contract check of an elaborated plan after a prefix. -/
def esc (decl : List (KeepKind × Prov)) (iv : Bool) (L : LState) (pre : List Op)
    (p : Option (List (PStep Nat) × Ctx)) : Option Bool := do
  let c ← cx L pre
  let q ← p
  pure (escapeOK decl iv c q.1)

/-- The nine premises of `O8` (S1 §65.1, §65.2 ×4, §65.3, §65.4, §65.5 ×2), each decided. -/
def storeFields (s : S3) (a p : Nat) : List Bool :=
  [decide (OptP (s.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame s.top) False),
   decide (s.Usable p), decide (isLeaf s.P p), decide (HasRight s .modify p),
   decide (∀ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun z => z.active = true → z.holder ≠ .place p) True),
   decide (∀ l ∈ s.afp a, l ∉ footprint s.P p ∧
     ∀ q ∈ List.range s.P.length, OwnedIn s.P p q → l ∉ footprint s.P q),
   decide (EffAnchorOK s a (s.pframe p)), decide (HasRight (storeEff s a p) .modify p),
   decide (AnchorOrderHeld (storeEff s a p))]

/-- The fifteen premises of `O4` (S1 §63.1 ×4, §63.2, §63.3 ×3, §63.4, §63.5, §63.6 ×2, §63.7,
§63.8, §63.9), each decided, for the kernel `kB`. -/
def transferFields (s : S3) (src dst : Nat) : List Bool :=
  [decide (s.Usable src), decide (s.Usable dst), decide (HasRight s .modify src),
   decide (HasRight s .modify dst), decide (SameShape s.P src dst),
   decide (∀ l ∈ footprint s.P src, s.I l = .init), decide (∀ l ∈ footprint s.P dst, s.I l ≠ .init),
   decide (¬ overlap s.P src dst),
   decide (∃ g ∈ List.range s.A.length, Grounds s .modify src g ∧
     ∀ j ∈ List.range s.A.length, ActiveDerivedOutside s src j → RightChain s g j),
   decide (∀ l ∈ footprint s.P src, ¬ kB.Pinned l ∧ s.pin l = false),
   decide (∀ x ∈ movedDeps s src, s.Active x), decide (AnchorOrder (transferEff s src dst)),
   decide (∀ x ∈ List.range s.A.length, AnchorMoves s src x →
     ∀ q ∈ List.range s.P.length, (transferEff s src dst).Usable q →
       OptP ((transferEff s src dst).A[x]?) (fun y => y.active = true → y.holder = .place q →
         EffAnchorOK (transferEff s src dst) x ((transferEff s src dst).pframe q)) True),
   decide (NoLocalSelfLock s src dst), decide ((transferEff s src dst).Usable dst)]

/-- A call of block B4 after a prefix, with its destination, private locals and result place. -/
def callD (L : LState) (pre : List Op) (ops : List Operand) (dest : Option Desig)
    (sig : List (PMode × List (Option Nat × Nat))) (locs : List (Option Nat × Nat)) (body : List Item)
    (res : Option (Ref × Ref)) : Option (List (PStep Nat) × Ctx) := do
  let c ← cx L pre
  elabCall 2 (Env.top c.nA) c (.mk ops [] dest) (.mk sig locs body [] res)

/-- A body store of `a` into `p`. -/
def st (a p : Ref) (fp : List Ref) : Item := .step ⟨.store a p, .body, [⟨a, [], .observe, fp⟩]⟩

/-- A body derivation. -/
def dvo (a : Ref) (fp : List Ref) (m : KMode) : Item := .step ⟨.derive a fp m, .body, [⟨a, [], m, fp⟩]⟩

/-- A body that derives an observation of `fp` from `a` and stores it in the local `j`. -/
def viewAt (a : Ref) (fp : List Ref) (j : Nat) : List Item :=
  [.step ⟨.derive a fp .observe, .body, [⟨a, [], .observe, fp⟩]⟩,
   .step ⟨.store (.fresh 0) (.loc j), .body, [⟨.fresh 0, [], .observe, fp⟩, ⟨.root j, [], .modify, [.loc j]⟩]⟩]

/-! ## Frame boundary (B6.9.2, B6.9.4; B4.6; S1 §63.6, §63.7, §64, §73.4) -/

/-- A destination `0` (root `0`) and an input `1` (root `1`). -/
def preM : List Op := [.enter [] [lf, lf], .write 1 [1]]

/-- The destination `0`. -/
def dD : Desig := ⟨.abs 0, [.abs 0], .abs 0, []⟩

/-- The input `1`, passed in observation. -/
def pIn : Operand := .mk 0 .observeAccess (.desig ⟨.abs 1, [.abs 1], .abs 1, []⟩)

/-- Row 1: a function builds in its local `1` a closure observing its local root `0` and returns
it. -/
def f1 : Option (List (PStep Nat) × Ctx) :=
  callD L0 preM [] (some dD) [] [lf, lf] [wr (.root 0) [.loc 0], dvo (.root 0) [.loc 0] .observe,
    st (.fresh 0) (.loc 1) [.loc 0]] (some (.loc 1, .root 1))

/-- Row 2: the same closure is built, invoked under observation and its capture ended before the
root ends; nothing is returned. -/
def f2 : Option (List (PStep Nat) × Ctx) :=
  callD L0 preM [] none [] [lf, lf] [wr (.root 0) [.loc 0], dvo (.root 0) [.loc 0] .observe,
    st (.fresh 0) (.loc 1) [.loc 0],
    .call (invokeSite .observe ⟨.loc 1, [.loc 1], .root 1, []⟩ [] [] none)
      (.mk [(.observeAccess, [])] [] [rd (.abs 4) [.abs 2]] [] none),
    .step ⟨.release (.fresh 0), .body, [⟨.fresh 0, [], .observe, [.loc 0]⟩]⟩] none

/-- Row 3: the closure captures an observation derived from the parameter over the input of the
caller and is returned. -/
def f3 : Option (List (PStep Nat) × Ctx) :=
  callD L0 preM [pIn] (some dD) [(.observeAccess, [])] [lf]
    [dvo (.param 0) [.abs 1] .observe, st (.fresh 0) (.loc 0) [.abs 1]] (some (.loc 0, .root 0))

/-- Row 4: the closure holds an autonomous copy of the input. -/
def f4 : Option (List (PStep Nat) × Ctx) :=
  callD L0 preM [pIn] (some dD) [(.observeAccess, [])] [lf] [rd (.param 0) [.abs 1], wr (.root 0) [.loc 0]]
    (some (.loc 0, .root 0))

/-- **The four rows of B6.9.2 on functions that return a closure by the result protocol of block
B4** (B6.9.2, B6.9.4; S1 §63.6, §63.7, §72, §73.4). Row 1 stops at the delivering `O4` (step 7),
the capture of a dying local root. Row 2 is accepted. Row 3 is accepted; the parameter `2` from
which the capture `5` is derived ends at `O7` (inactive), the capture is re-anchored on the root
`1` of the caller place, the caller reads through it, and its place is written only after the end
of the capture. Row 4 is accepted and restricts nothing; the eligibility of the copy is an input of
formation, not checked here. -/
theorem frame_boundary_rows :
    ob L0 preM f1 = some ([.derive 0 [0] .modify, .enter [2] [(none, 0), (none, 0)], .write 3 [2],
      .derive 3 [2] .observe, .store 5 3, .transfer 3 0, .exit], .stopped 7 .reject) ∧
    vd L0 preM f2 = some (.accepted 12) ∧
    ob L0 preM f3 = some ([.derive 1 [1] .observe, .derive 0 [0] .modify, .enter [2, 3] [(none, 0)],
      .derive 2 [1] .observe, .store 5 2, .transfer 2 0, .exit], .accepted 9) ∧
    au (preM ++ initP f3) 5 = some ⟨.observe, some 2, [1], .place 0, true⟩ ∧
    au (cat preM f3) 5 = some ⟨.observe, some 1, [1], .place 0, true⟩ ∧
    (au (cat preM f3) 2).map (·.active) = some false ∧
    observe kB L0 (cat preM f3 ++ [.read 5 [1]]) = .accepted 10 ∧
    observe kB L0 (cat preM f3 ++ [.write 1 [1]]) = .stopped 9 .reject ∧
    observe kB L0 (cat preM f3 ++ [.release 5, .write 1 [1]]) = .accepted 11 ∧
    vd L0 preM f4 = some (.accepted 9) ∧
    observe kB L0 (cat preM f4 ++ [.write 1 [1]]) = .accepted 10 := by
  and_intros <;> decide +kernel

/-- An environment `1` of leaf `2` holding a value, and an input `3` (root `2`). -/
def preV : List Op := [.enter [] [lf, lf, pt 1, lf], .write 1 [2], .write 2 [3]]

/-- An invocation under modification that stores in the leaf of its receiver an observation
derived from its second parameter. -/
def fv : Option (List (PStep Nat) × Ctx) :=
  inv L0 preV .modify envD [.mk 1 .observeAccess (.desig ⟨.abs 3, [.abs 3], .abs 2, []⟩)] [] none
    [(.modifyAccess, []), (.observeAccess, [])] [] [dvo (.param 1) [.abs 3] .observe,
      st (.fresh 0) (.abs 2) [.abs 3]] none

/-- A holder `0` and an input `1`. -/
def preO : List Op := [.enter [] [lf, lf], .write 1 [1]]

/-- The two operands of `preO`: `Modify` over the holder, observation of the input. -/
def opsO : List Operand :=
  [.mk 0 .modifyAccess (.desig ⟨.abs 0, [.abs 0], .abs 0, []⟩),
   .mk 1 .observeAccess (.desig ⟨.abs 1, [.abs 1], .abs 1, []⟩)]

/-- A call that stores in the holder an observation derived from its second parameter. -/
def fo : Option (List (PStep Nat) × Ctx) :=
  callD L0 preO opsO none [(.modifyAccess, []), (.observeAccess, [])] []
    [dvo (.param 1) [.abs 1] .observe, st (.fresh 0) (.abs 0) [.abs 1]] none

/-- **Non-escape by default, at the contract level** (B6.9.4; S1 §63, §65): a retention of a
received access that the interface does not declare is refused by `escapeOK`, for a result
(row 3), for the receiver and for another modified place, while the kernel accepts each sequence;
the declared twins pass. -/
theorem undeclared_retentions_are_refused_by_the_contract :
    ret false L0 preM f3 = some [(.result, .param 0)] ∧ esc [] false L0 preM f3 = some false ∧
    esc [(.result, .param 0)] false L0 preM f3 = some true ∧
    vd L0 preV fv = some (.accepted 11) ∧ ret true L0 preV fv = some [(.receiver, .param 1)] ∧
    esc [] true L0 preV fv = some false ∧ esc [(.receiver, .param 1)] true L0 preV fv = some true ∧
    vd L0 preO fo = some (.accepted 10) ∧ ret false L0 preO fo = some [(.other, .param 1)] ∧
    esc [] false L0 preO fo = some false ∧ esc [(.other, .param 1)] false L0 preO fo = some true ∧
    ret false L0 preM f4 = some [] := by
  and_intros <;> decide +kernel

/-! ## Unit boundary (B6.9.3; B2 units; S1 §70) -/

/-- The unit of `uu` (owner `1`, root `3`, leaf `4`), its leaf captured in observation in the
environment `0`. -/
def cu : List Op := uu ++ [.write 3 [4], .derive 3 [4] .observe, .store 4 0]

/-- A frame with an environment leaf `2` and a unit of one leaf `3` owned by `1`. -/
def it1 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf], .write 3 [3]]

/-- **A closure that holds an access to a unit blocks its `O13`** (B6.9.3; S1 §70): moving the
closure to another place of an outer scope does not make the target survive; the twin uses and
ends the capture before the unit ends. Iteration binding: the capture taken in one activation does
not survive its unit; the twin takes an autonomous copy, which survives. -/
theorem unit_capture_blocks_the_end_after_a_move :
    obs cu = .accepted 6 ∧ obs (cu ++ [.transfer 0 2]) = .accepted 7 ∧
    obs (cu ++ [.transfer 0 2, .free 3 7]) = .stopped 7 .reject ∧
    obs (cu ++ [.transfer 0 2, .read 4 [4], .release 4, .free 3 7]) = .accepted 10 ∧
    obs (it1 ++ [.derive 3 [3] .observe, .store 4 2, .free 3 7]) = .stopped 6 .reject ∧
    obs (it1 ++ [.read 3 [3], .write 2 [2], .free 3 7, .read 2 [2]]) = .accepted 8 := by
  and_intros <;> decide +kernel

/-! ## Self-reference (B6.5.3; S1 §65.2, §65.3) -/

/-- An aggregate `0` of leaves `1`, `2` with an observation, or a `Modify` derivation, of the leaf
`1` from its root. -/
def scO : List Op := [.enter [] [lf, pt 0, pt 0], .write 0 [1], .derive 0 [1] .observe]
/-- See `scO`. -/
def scM : List Op := [.enter [] [lf, pt 0, pt 0], .write 0 [1], .derive 0 [1] .modify]

/-- **A capture that would cover its own storage leaf is refused by `O8`** (B6.5.3; S1 §65.2,
§65.3, §65.5), premises evaluated one by one. With an observation, §65.2 (`Modify` over the
target), §65.3 and §65.5 fail: the refusal does not isolate §65.3. With a `Modify` derivation,
every premise of §65.2 holds and §65.3 fails, with §65.5 (`keepsTarget`). -/
theorem self_cover_premises :
    (ks scO).map (storeFields · 1 1) = some [true, true, true, false, true, false, true, false, true] ∧
    obs (scO ++ [.store 1 1]) = .stopped 3 .reject ∧
    (ks scM).map (storeFields · 1 1) = some [true, true, true, true, true, false, true, false, true] ∧
    obs (scM ++ [.store 1 1]) = .stopped 3 .reject := by
  and_intros <;> decide +kernel

/-! ## Moving the holder under a descending view (B6.5.1, B6.10.3; S1 §63.5, §63.8) -/

/-- An environment `0` holding the `Modify` derivation `2` over the place `1`, or an observation. -/
def sl : List Op := [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0]
/-- See `sl`. -/
def slo : List Op := [.enter [] [lf, lf], .derive 1 [1] .observe, .store 2 0]

/-- A leaf `0` pinned in place. -/
def pinA : List Op := [.enter [] [lf, lf], .write 0 [0], .pin 0]

/-- The owner `1` of the unit of `uu`, whose leaf `4` is pinned. -/
def pinU : List Op := uu ++ [.write 1 [1], .write 3 [4], .pin 4]

/-- **The survival of an authority is not the stability of its place** (B6.5.1, B6.10.3; S1
§63.5, §63.8). After the environment of `viewed` moves, its capture is held by the new place and
still read; the old place is not read. A pinned leaf in place is refused at the transfer by §63.5
alone; the owner of pinned owned storage moves, the storage stays and is read. A moved
`Modify` authority that would cover a leaf of its new holder is refused by §63.8 alone; with an
observation, §63.1 (`Modify` over the destination) fails as well. -/
theorem holder_moves_under_a_view :
    au (viewed ++ [.transfer 1 3]) 4 = some ⟨.observe, some 0, [0], .place 3, true⟩ ∧
    obs (viewed ++ [.transfer 1 3, .read 4 [0]]) = .accepted 8 ∧
    obs (viewed ++ [.transfer 1 3, .read 1 [1]]) = .stopped 7 .reject ∧
    (ks pinA).map (transferFields · 0 1) =
      some [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true] ∧
    obs (pinA ++ [.transfer 0 1]) = .stopped 3 .reject ∧
    (ks pinU).map (transferFields · 1 2) =
      some [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] ∧
    obs (pinU ++ [.transfer 1 2, .read 3 [4]]) = .accepted 8 ∧
    (au (pinU ++ [.transfer 1 2]) 3).map (·.holder) = some (.place 2) ∧
    (ks sl).map (transferFields · 0 1) =
      some [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true] ∧
    obs (sl ++ [.transfer 0 1]) = .stopped 3 .reject ∧
    (ks slo).map (transferFields · 0 1) =
      some [true, true, true, false, true, true, true, true, true, true, true, true, true, false, true] := by
  and_intros <;> decide +kernel

/-! ## Delivered results (B6.10.1–B6.10.3; B4.6; S1 §73.4) -/

/-- (i) A view of an outer source through a surviving capture: `resTo` of `InvokeWitnesses`. -/
def d1 : Option (List (PStep Nat) × Ctx) := resTo preR 3 2

/-- (ii) A view of the environment leaf through the dying receiver parameter. -/
def d2 : Option (List (PStep Nat) × Ctx) :=
  inv L0 preL .observe envD [] [] (some ⟨.abs 3, [.abs 3], .abs 2, []⟩) [(.observeAccess, [])] [lf]
    (viewOf (.param 0) [.abs 2]) (some (.loc 0, .root 0))

/-- (iii) A view of an outer source through a consumed capture. -/
def d3 : Option (List (PStep Nat) × Ctx) :=
  mv L0 envE envD (some ⟨.abs 3, [.abs 3], .abs 2, []⟩) [lf] (viewAt (.abs 4) [.abs 0] 2)
    (some (.loc 2, .root 2))

/-- A source `0`, an environment `1` of leaf `2`, a destination `3`, and a place `4` holding the
observation `4` of the source from which the capture `5` is derived. -/
def preK : List Op :=
  [.enter [] [lf, lf, pt 1, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 4 4,
   .derive 4 [0] .observe, .store 5 2]

/-- (iii') The same consuming invocation over the capture `5`, whose origin `4` is held by a
place. -/
def d4 : Option (List (PStep Nat) × Ctx) :=
  mv L0 preK envD (some ⟨.abs 3, [.abs 3], .abs 2, []⟩) [lf] (viewAt (.abs 5) [.abs 0] 2)
    (some (.loc 2, .root 2))

/-- **Delivered results, traced before and after `O7`** (B6.10.1–B6.10.3; B4.6; S1 §73.4): the
delivery is the executed `O4` from `P` to `D`, then `O7`; for each case the identity, activity,
holder, direct origin, footprint and own mode of the view, and the anchors of `D`.
(i) The view `8` of the source keeps the capture `4` as origin, before and after.
(ii) The view `7` of the environment leaf has the receiver parameter `4` as origin before `O7`;
after it the parameter is inactive and the origin is the root `1` of the environment.
(iii) The view `10` of the source has the capture `4` as origin before `O7`; after it the capture,
ended with the moved environment, is inactive and the origin is the root `0` of the source; the
view restricts the source until its end.
(iii') With the intermediate observation `4` held by the place `4`, the view `11` is re-anchored on
`4`, the first surviving active origin, not on the root `0` that a prediction skipping it would
give. -/
theorem delivered_results_traced :
    au (preR ++ initP d1) 8 = some ⟨.observe, some 4, [0], .place 3, true⟩ ∧
    au (cat preR d1) 8 = some ⟨.observe, some 4, [0], .place 3, true⟩ ∧ dOf (cat preR d1) 3 = some [8] ∧
    vd L0 preL d2 = some (.accepted 10) ∧
    au (preL ++ initP d2) 7 = some ⟨.observe, some 4, [2], .place 3, true⟩ ∧
    au (cat preL d2) 7 = some ⟨.observe, some 1, [2], .place 3, true⟩ ∧
    (au (cat preL d2) 4).map (·.active) = some false ∧ dOf (cat preL d2) 3 = some [7] ∧
    vd L0 envE d3 = some (.accepted 16) ∧
    au (envE ++ initP d3) 10 = some ⟨.observe, some 4, [0], .place 3, true⟩ ∧
    au (cat envE d3) 10 = some ⟨.observe, some 0, [0], .place 3, true⟩ ∧
    (au (cat envE d3) 4).map (·.active) = some false ∧ dOf (cat envE d3) 3 = some [10] ∧
    observe kB L0 (cat envE d3 ++ [.read 10 [0]]) = .accepted 17 ∧
    observe kB L0 (cat envE d3 ++ [.write 0 [0]]) = .stopped 16 .reject ∧
    observe kB L0 (cat envE d3 ++ [.release 10, .write 0 [0]]) = .accepted 18 ∧
    vd L0 preK d4 = some (.accepted 16) ∧
    au (preK ++ initP d4) 11 = some ⟨.observe, some 5, [0], .place 3, true⟩ ∧
    au (cat preK d4) 11 = some ⟨.observe, some 4, [0], .place 3, true⟩ ∧
    au (cat preK d4) 4 = some ⟨.observe, some 0, [0], .place 4, true⟩ ∧
    (au (cat preK d4) 11).map (·.origin) ≠ some (some 0) := by
  and_intros <;> decide +kernel

/-- A destination `0` already `Init`. -/
def preI : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1]]

/-- A call that prepares an autonomous result in its local and delivers it to `0`. -/
def fI (pre : List Op) : Option (List (PStep Nat) × Ctx) :=
  callD L0 pre [] (some dD) [] [lf] [wr (.root 0) [.loc 0]] (some (.loc 0, .root 0))

/-- **Destination, single use of `r`, dying root, and the contract** (B6.10.3; B4.6; S1 §63.3,
§73.4): the autonomous result is delivered to an `Uninit` destination and refused at the final
transfer into an `Init` one (step 6); `r` (`2`) appears only at its derivation, at `O6` and at the final
transfer. A result depending on a dying local root stops at its delivery (row 1 of B6.9.2). At the
contract level, a body that delivers a view of a capture, or of the environment, under an interface
that announces an autonomous result is refused by `escapeOK` while the kernel accepts it; the
declared twins pass. -/
theorem result_destination_and_contract :
    ob L0 preM (fI preM) = some ([.derive 0 [0] .modify, .enter [2] [(none, 0)], .write 3 [2],
      .transfer 2 0, .exit], .accepted 7) ∧
    vd L0 preI (fI preI) = some (.stopped 6 .reject) ∧
    vd L0 preM f1 = some (.stopped 7 .reject) ∧
    ret true L0 preR d1 = some [(.result, .capture 4)] ∧ esc [] true L0 preR d1 = some false ∧
    esc [(.result, .capture 4)] true L0 preR d1 = some true ∧
    ret true L0 preL d2 = some [(.result, .param 0)] ∧ esc [] true L0 preL d2 = some false ∧
    esc [(.result, .param 0)] true L0 preL d2 = some true := by
  and_intros <;> decide +kernel

/-! ## Partial transfer, owner and outer dependency (B6.9.5, B6.5.1, B6.5.2) -/

/-- An environment `0` of parts `1` (holding the observation `3` of the source `3`) and `2`
(holding a value), and a spare place `4`. -/
def fa : List Op :=
  [.enter [] [lf, pt 0, pt 0, lf, lf], .write 0 [2], .write 1 [3], .derive 1 [3] .observe, .store 3 1]

/-- The owner `1` of the unit of `uu`, initialised, with the unit leaf `4` initialised. -/
def ob6 : List Op := uu ++ [.write 1 [1], .write 3 [4]]

/-- A place `0` made dependent (`O5`) on the `Modify` derivation `3` over the place `1`. -/
def dp : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .write 1 [1], .derive 1 [1] .modify, .depend 0 3]

/-- An observation of the place `1` stored (`O8`) in the place `0`. -/
def so : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .write 1 [1], .derive 1 [1] .observe, .store 3 0]

/-- A call whose body makes the holder `0` dependent on its second parameter. -/
def fd : Option (List (PStep Nat) × Ctx) :=
  callD L0 preO opsO none [(.modifyAccess, []), (.observeAccess, [])] []
    [.step ⟨.depend (.abs 0) (.param 1), .body, [⟨.param 0, [], .modify, [.abs 0]⟩]⟩] none

/-- **The verdicts the design leaves to S1** (B6.9.5, B6.5.1, B6.5.2), each with its deciding
clause. Transfer of one field (S1 §63): the other part and the authority it holds stay. Change of
owner of owned storage (§63, §71): the root authority of the storage follows the owner, the
storage stays in place and is read. `O5` (§64): the anchor is written through (no write is
forbidden by `O5` itself), cannot be released while the dependency holds (§62), gives no read of
its region to the dependent place, follows the moved value, and is released once the dependent
place has ended; the end of use of the support of its origin is accepted (§69). `O8` of an
observation (§65) forbids the incompatible write. An undeclared `O5` dependency in another
surviving place is refused at the contract level, while the kernel accepts it. -/
theorem partial_transfer_owner_and_outer_dependency :
    obs (fa ++ [.transfer 2 4]) = .accepted 6 ∧
    (au (fa ++ [.transfer 2 4]) 3).map (·.holder) = some (.place 1) ∧
    obs (fa ++ [.transfer 2 4, .read 3 [3]]) = .accepted 7 ∧
    obs (ob6 ++ [.transfer 1 2, .read 3 [4]]) = .accepted 7 ∧
    au (ob6 ++ [.transfer 1 2]) 3 = some ⟨.modify, none, [4, 5], .place 2, true⟩ ∧
    au ob6 3 = some ⟨.modify, none, [4, 5], .place 1, true⟩ ∧
    obs dp = .accepted 5 ∧ obs (dp ++ [.write 3 [1]]) = .accepted 6 ∧
    obs (dp ++ [.release 3]) = .stopped 5 .reject ∧ obs (dp ++ [.read 0 [1]]) = .stopped 5 .reject ∧
    obs (dp ++ [.transfer 0 2]) = .accepted 6 ∧ obs (dp ++ [.endUse 0, .release 3]) = .accepted 7 ∧
    obs (dp ++ [.endUse 1]) = .accepted 6 ∧
    obs (so ++ [.write 1 [1]]) = .stopped 5 .reject ∧ obs (so ++ [.read 3 [1]]) = .accepted 6 ∧
    vd L0 preO fd = some (.accepted 9) ∧ ret false L0 preO fd = some [(.dep, .param 1)] ∧
    esc [] false L0 preO fd = some false ∧ esc [(.dep, .param 1)] false L0 preO fd = some true := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
