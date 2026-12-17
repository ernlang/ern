import Ern.ControlFlow.B5.EdgePlan
import Ern.ControlFlow.B5.EdgeInstance

/-!
# B5 — witnesses of the delivered-error edge (B5.3.1–B5.3.3, B5.5.3, B5.1.2)

Representation of a discriminated result (local formalization hypothesis): a container place
with two leaf parts, the discriminant leaf and one payload slot common to both alternatives. A
delivery moves the whole container by one `O4` from `P` to `D`.

The scenario `f(move a, move b, k(move c, try g()))` inside an invocation `h` that propagates the
error of `g`. `hTop` is the caller of `h` and the start of `h`: the destination `D` of `h` (place
`0`, discriminant leaf `1`, payload leaf `2`, root authority `0`), the result derivative `r = 1` of
`h`, the `O6` of `h` (frame `2`) with locals `a = 3`, `b = 4`, `c = 5`, `P = 6` (leaves `7`, `8`) and
the destination of `g`, `9` (leaves `10`, `11`), root authorities `2`–`6`, and the writes of `a`,
`b`, `c`. Protocol `0` (`f`) reserves `a` and `b`, protocol `1` (`k`) reserves `c`; `g` has a copied
parameter, a private local `12`, and builds its error in its own container `13` (leaves `14`,
`15`). Verdicts are read with `Ern.ControlFlow.B4.obs` on `hTop` followed by the rendered plan.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs Obs KOp PStep)

/-- The caller of `h` and the start of `h` (see the module documentation). -/
def hTop : List Op := [.enter [] [lf, pt 0, pt 0], .derive 0 [1, 2] .modify,
  .enter [1] [lf, lf, lf, lf, pt 6, pt 6, lf, pt 9, pt 9], .write 2 [3], .write 3 [4], .write 4 [5]]

/-- The delivering sub-call `g` from the fresh identity `n` (B4.4–B4.6): result derivative over
the destination `9`, `O6` with a copied parameter local and the container `13`, installation,
body building the error in `13`, final `O4` of the whole container into `9`, `O7`. -/
def gSub (n : Nat) : List (PStep Nat) :=
  [⟨.derive 6 [10, 11] .modify, .result, []⟩, ⟨.enter [n] [lf, lf, pt 13, pt 13], .entry, []⟩,
   ⟨.write (n + 1) [12], .install 0, []⟩, ⟨.read (n + 1) [12], .body, []⟩,
   ⟨.write (n + 2) [14, 15], .body, []⟩, ⟨.transfer 13 9, .deliver, []⟩, ⟨.exit, .exit, []⟩]

/-- **The edge** (B5.3.1–B5.3.3, B5.5.3): two nested abandoned protocols, two reservations in the
outer one; the read of the discriminant `10`, the extraction of the payload `11` into the payload
part `8` of `P`, the preparation of the discriminant `7` of `P`, the end of the consumed container
`9`, the final `O4` from `P = 6` into `D = 0`. -/
def e1 : IEdge where
  act := 0
  protos := [⟨0, [⟨2, [3]⟩, ⟨3, [4]⟩]⟩, ⟨1, [⟨4, [5]⟩]⟩]
  next := 7
  sub := gSub 10
  discr := .read 6 [10]
  extract := [.transfer 11 8]
  prepare := [.write 5 [7]]
  close := [.endUse 9]
  deliver := .transfer 6 0

/-- The same edge with the withdrawals moved ahead of the read of the discriminant. -/
def early (e : IEdge) : List AStep :=
  acqAll e.act e.next e.protos ++ e.sub.map (fun s => ⟨s, .other, .plain⟩) ++
    withdrawals (keysAll e.act e.next e.protos) ++ [tagged .recover .discr e.discr] ++
    e.extract.map (tagged .recover .extract) ++ e.prepare.map (tagged .recover .prepare) ++
    e.close.map (tagged .close .close) ++ [tagged .deliver .deliver e.deliver, tagged .exit .plain .exit]

/-- The verdict of the kernel on `hTop` followed by an annotated plan. -/
def hobs (p : List AStep) : Obs := obs (hTop ++ p.map fun x => Ern.ControlFlow.B4.PW.toOp x.st.op)

/-- The kernel state after `hTop` followed by an annotated plan. -/
def hk (p : List AStep) : Option S3 := kst (hTop ++ p.map fun x => Ern.ControlFlow.B4.PW.toOp x.st.op)

/-- The frames, the initialization of the two leaves of `D`, and the activity of the authorities
`0`–`12` after a plan. -/
def hView (p : List AStep) : Option (List Nat × InitSt × InitSt × List (Option Bool)) :=
  (hk p).map fun s => (s.F, s.I 1, s.I 2, (List.range 13).map fun a => (s.A[a]?).map (·.active))

/-! ## The edge, elaborated and executed -/

/-- **The delivered-error edge** (B5.3.1–B5.3.3, B5.5.3): the elaborated plan satisfies the order
check and the designation discipline; the kernel accepts all its steps; the withdrawals are
`9, 8, 7`, the reverse of the acquisitions `7, 8, 9` and not their textual order; after the `O7`
of `h` the caller's frame is current, both leaves of `D` are `Init`, and every authority of `h`
and of `g` is inactive. -/
theorem delivered_error_edge :
    edgeOrder (elabEdge e1) = true ∧ desigDisc (elabEdge e1) = true ∧
    hobs (elabEdge e1) = .accepted 25 ∧
    ((elabEdge e1).filterMap wKey).map (·.ident) = [9, 8, 7] ∧
    (acquisitions (elabEdge e1)).map (·.ident) = [7, 8, 9] ∧
    hView (elabEdge e1) = some ([1, 0], .init, .init,
      [some true, some false, some false, some false, some false, some false, some false,
       some false, some false, some false, some false, some false, some false]) := by
  decide +kernel

/-- The facts read by `delivered_error_edge_withdrawals_run`. -/
theorem e1_facts :
    identsB (final kB [] hTop) (edgePre (elabEdge e1)) = true ∧
    Depth 0 (kops (edgePre (elabEdge e1))) = some 0 ∧
    dueKeys (edgePre (elabEdge e1)) = [⟨0, 0, 0, 7⟩, ⟨0, 0, 1, 8⟩, ⟨1, 0, 0, 9⟩] ∧
    (st hTop).top = 2 := by
  decide +kernel

/-- The state after `hTop` is reachable (S1 §47, §57). -/
theorem reach_hTop : Reachable kB [] (st hTop) :=
  (runsTo (k := kB) (by decide +kernel : (lrun kB (LState.init []) hTop).isSome = true)).reach

/-- **The general statements on the edge** (B5.5.1, B5.5.3, B5.5.4): `edge_withdrawals_run`
applies to the executed prefix of the edge, with three due reservations in two nested protocols:
each withdrawn reservation is `Due` for the frame `2` of `h`, current again, and the withdrawals
`9, 8, 7` form a run of accepted releases. -/
theorem delivered_error_edge_withdrawals_run :
    ∃ t, ARun kB (st hTop) (edgePre (elabEdge e1)) t ∧ (∀ a ∈ [9, 8, 7], Due t a 2) ∧
      t.top = 2 ∧ ReleaseRun t [9, 8, 7] (releaseAll t [9, 8, 7]) := by
  obtain ⟨hi, hD, -, htop⟩ := e1_facts
  obtain ⟨L', hrun⟩ := arun_of _ _ hi
  obtain ⟨hinv, -, hh⟩ := reachable_inv (KD.ddSound KB) (by decide) reach_hTop
  have he := anchorsExist_reachable reach_hTop
  obtain ⟨ho, hdd, -⟩ := delivered_error_edge
  have hw : ((edgeWs (elabEdge e1)).filterMap wKey).map (·.ident) = [9, 8, 7] := by decide +kernel
  have h := edge_withdrawals_run (KD.ddSound KB) hinv hh he hdd ho hrun hD
  simp only [hw, htop] at h
  exact ⟨L'.kern, hrun, h.1, h.2.1, h.2.2⟩

/-! ## Early withdrawal (B5.3.2) -/

/-- The edge whose preparation also writes the source `a` of the reservation `7`. -/
def e1c : IEdge := { e1 with prepare := [.write 5 [7], .write 2 [3]] }

/-- **An early withdrawal is refused by the order check and accepted by the kernel** (B5.3.2): the
withdrawals moved ahead of the read of the discriminant leave the designation discipline
satisfied and the kernel accepts the plan, while the order check refuses it. When the preparation
writes a reserved source, the edge in its designated order stops at that write (`reject`), and the
early withdrawal makes the write legal in the kernel: the order check refuses exactly that
plan. -/
theorem early_withdrawal_is_kernel_accepted_and_refused :
    edgeOrder (early e1) = false ∧ desigDisc (early e1) = true ∧ hobs (early e1) = .accepted 25 ∧
    edgeOrder (elabEdge e1c) = true ∧ hobs (elabEdge e1c) = .stopped 19 .reject ∧
    edgeOrder (early e1c) = false ∧ desigDisc (early e1c) = true ∧
      hobs (early e1c) = .accepted 26 := by
  decide +kernel

/-! ## A cut prefix is not the edge (B5.1.2, B5.3.3) -/

/-- **No proper prefix of the edge is an edge** (B5.1.2, B5.3.3): every proper prefix fails the
order check; cut inside `g`, before its final `O4`, the frame of `g` is current and `D` is not
`Init`; cut after the withdrawals, before the final `O4`, the frame of `h` is current and `D` is
not `Init`: no exit, delivery or completion is inferred. -/
theorem cut_prefix_is_not_the_edge :
    (List.range 19).all (fun n => !edgeOrder ((elabEdge e1).take n)) = true ∧
    (elabEdge e1).length = 19 ∧
    (hView ((elabEdge e1).take 8)).map (fun v => (v.1, v.2.1, v.2.2.1)) =
      some ([3, 2, 1, 0], .uninit, .uninit) ∧
    (hView ((elabEdge e1).take 17)).map (fun v => (v.1, v.2.1, v.2.2.1)) =
      some ([2, 1, 0], .uninit, .uninit) := by
  decide +kernel

/-! ## Empty list of due reservations (B5.5.3, B4.4.2) -/

/-- `m(try g())` inside `h`: one open protocol without reserved operand. -/
def e0 : IEdge := { e1 with protos := [⟨0, []⟩], sub := gSub 7 }

/-- **An edge with no due reservation** (B5.5.3): the protocol has no reserved operand, the edge
has no withdrawal, satisfies both checks and is accepted. -/
theorem edge_without_due_reservation :
    edgeOrder (elabEdge e0) = true ∧ desigDisc (elabEdge e0) = true ∧
    (elabEdge e0).filterMap wKey = [] ∧ hobs (elabEdge e0) = .accepted 19 := by
  decide +kernel

/-! ## Local handling keeps the reservations of the enclosing call (B5.3.2, B5.1.2) -/

/-- `f(move a, move b, k(move c, match g() { … }))`: the error of `g` is handled locally as the
operand of `k`; the delivered container is ended, then the call of `k` continues with the
replacement end of `9` and its replacement right. -/
def handled : List AStep :=
  acqAll 0 7 e1.protos ++ (gSub 10).map (fun s => ⟨s, .other, .plain⟩) ++
    [tagged .recover .discr (.read 6 [10]), tagged .body .plain (.endUse 9),
     ⟨⟨.release 9, .release 0, []⟩, .ownEnd ⟨1, 0, 0, 9⟩ .replace, .plain⟩,
     ⟨⟨.derive 4 [5] .modify, .modify 0, []⟩, .other, .plain⟩]

/-- **A locally handled error keeps the reservations of the enclosing call** (B5.3.2, B5.1.2):
the plan satisfies the designation discipline and is accepted; it is not an interrupted edge;
after it the reservations `7` and `8` of `f` are still active in the frame `2` of `h`, and the
reservation `9` of `k` has ended by its replacement `O3`. -/
theorem locally_handled_error_keeps_the_enclosing_reservations :
    desigDisc handled = true ∧ edgeOrder handled = false ∧ hobs handled = .accepted 20 ∧
    (hView handled).map (fun v => (v.1, v.2.2.2[7]?, v.2.2.2[8]?, v.2.2.2[9]?)) =
      some ([2, 1, 0], some (some true), some (some true), some (some false)) := by
  decide +kernel

/-! ## The discriminated container (B5.2.2, B5.3.3; S1 §63) -/

/-- **Whole-container `O4` and the inactive variant** (B5.2.2, S1 §63.3): with one part per
alternative, the leaf of the inactive variant stays `Uninit` and the whole-container `O4` is
rejected; with that leaf written the `O4` is accepted; part by part the transfers are accepted but
are not the single final `O4` of a delivery. With the common payload slot, the whole-container
`O4` is accepted and both leaves of the destination are `Init`; with the payload missing it is
rejected. -/
theorem discriminated_container_contrasts :
    obs [.enter [] [lf, pt 0, pt 0, pt 0, lf, pt 4, pt 4, pt 4], .write 0 [1, 2], .transfer 0 4] =
      .stopped 2 .reject ∧
    obs [.enter [] [lf, pt 0, pt 0, pt 0, lf, pt 4, pt 4, pt 4], .write 0 [1, 2, 3], .transfer 0 4] =
      .accepted 3 ∧
    obs [.enter [] [lf, pt 0, pt 0, pt 0, lf, pt 4, pt 4, pt 4], .write 0 [1, 2], .transfer 1 5,
      .transfer 2 6] = .accepted 4 ∧
    obs [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1, 2], .transfer 0 3] = .accepted 3 ∧
    inis [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1, 2], .transfer 0 3] =
      [some .uninit, some .moved, some .moved, some .uninit, some .init] ∧
    ini [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1, 2], .transfer 0 3] 5 = some .init ∧
    obs [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1], .transfer 0 3] =
      .stopped 2 .reject := by
  decide +kernel

/-! ## Restated kernel witnesses (B5.3.3, B5.5.5) -/

/-- `f(move x, try g())` where `g` returns normally and delivers into the temporary `2`. -/
def call : List Op :=
  pre ++ [.derive 0 [0] .observe, .derive 2 [2] .modify, .enter [5] [lf], .write 6 [4],
    .transfer 4 2, .exit]

/-- **After a delivering return** (B5.3.3): the result authority is ended by the exit, the
destination is `Init`, the reservation still lives and forbids the write of `x`; moving the
delivered value and releasing the reservation are accepted in both orders, then `x` is
writable. -/
theorem delivered_error_leaves_only_the_reservation_and_the_delivered_value :
    obs call = .accepted 9 ∧ act call 5 = some false ∧ act call 4 = some true ∧
    ini call 0 = some .init ∧ ini call 2 = some .init ∧
    obs (call ++ [.write 0 [0]]) = .stopped 9 .reject ∧
    obs (call ++ [.transfer 2 3, .release 4, .write 0 [0]]) = .accepted 12 ∧
    obs (call ++ [.release 4, .transfer 2 3, .write 0 [0]]) = .accepted 12 ∧
    ini (call ++ [.transfer 2 3]) 2 = some .moved ∧ ini (call ++ [.transfer 2 3]) 3 = some .init := by
  decide +kernel

/-- `f(move x, try g(read y))`: the delivered value depends on the parameter of `g`. -/
def callDep : List Op :=
  pre ++ [.derive 0 [0] .observe, .derive 1 [1] .observe, .derive 2 [2] .modify, .enter [5, 6] [lf],
    .write 7 [4], .depend 4 5, .transfer 4 2, .exit]

/-- **The delivered value is anchored on the source, not on a reservation** (B5.5.1, S1 §73.4):
the yielded `Observe` is ended, the delivered value is anchored on the root authority of `y`; the
reservation is released and `x`, `y` stay writable; `y` cannot end before the delivered value. -/
theorem delivered_error_is_anchored_on_the_source_not_on_a_reservation :
    obs callDep = .accepted 11 ∧ act callDep 5 = some false ∧ dep callDep 2 = some [1] ∧
    obs (callDep ++ [.release 4, .write 0 [0], .write 1 [1]]) = .accepted 14 ∧
    obs (callDep ++ [.endUse 1]) = .stopped 11 .reject ∧
    obs (callDep ++ [.endUse 2, .endUse 1]) = .accepted 13 := by
  decide +kernel

end Ern.ControlFlow.B5.W
