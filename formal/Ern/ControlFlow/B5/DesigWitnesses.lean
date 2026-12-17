import Ern.ControlFlow.B5.PlanKernel
import Ern.ControlFlow.B5.WitnessBase
import Ern.ControlFlow.B4.PlanWitnesses

/-!
# B5 — witnesses of the designation discipline and of persistence (B5.5.1, B5.5.2, B5.5.5)

Each annotated plan is read at two levels: level 2, the designation discipline
(`Ern.ControlFlow.B5.desigDisc`, which reads the plan and its annotations only), and level 3, the
verdict of the kernel on the rendered operations after the caller's prefix `pre` (frame `1`, four
locals, `x = 0` and `1` written; root authorities `0`–`3`, next authority `4`). A verdict is read
with `Ern.ControlFlow.B4.obs`.

* The two raw edges of B5.5.5, elaborated by `Ern.ControlFlow.B4.elabFail` unchanged and
  annotated by hand with their roles (the erasure is the elaborated plan): through the root the
  discipline admits and the kernel accepts; through the reservation the discipline refuses and
  the kernel rejects the withdrawal.
* Supplementary cases, each with its twin: a reservation only on a route; a reservation as direct
  anchor of an `O5`; a reservation stored by `O8`; an omitted or misleading authority witness; a
  place and an authority with equal numbers; the raw sequence `nested`.
* Persistence (B5.5.1): an observation yielded as such stops being due at its yield, then serves
  as parameter and provider of the callee's own reservation: the discipline admits it.

These single-reservation examples are neither an edge selected by a discriminant nor a test of
the order of several reservations (B5.5.5 [O]); a plan produced by a raw elaboration does not show
that a source program reaches it.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs Obs KOp PStep AWit Callee Site Operand Item Ref elabFail Phase)

/-- An annotated plan from a plan and its roles. -/
def ann (rs : List (Role × Tag)) (p : List (PStep Nat)) : List AStep :=
  List.zipWith (fun s rt => ⟨s, rt.1, rt.2⟩) p rs

/-- The verdict of the kernel on an annotated plan after `pre`. -/
def kobs (p : List AStep) : Obs := obs (pre ++ p.map fun x => Ern.ControlFlow.B4.PW.toOp x.st.op)

/-- A body step with its witnesses and role. -/
def bs (o : KOp Nat) (w : List (AWit Nat)) (r : Role) : AStep := ⟨⟨o, .body, w⟩, r, .plain⟩

/-- One witness. -/
def wn (a : Nat) (rt : List Nat) (m : Ern.ControlFlow.B4.KMode) (fp : List Nat) : AWit Nat :=
  ⟨a, rt, m, fp⟩

/-- The reservation of the outer operand `x` (local `0`): protocol `0`, activation `0`,
occurrence `0`, identity `4`. -/
def rx : RKey := ⟨0, 0, 0, 4⟩

/-- Its acquisition and its withdrawal. -/
def acqX : AStep := bs (.derive 0 [0] .observe) [wn 0 [0] .observe [0]] (.acquire rx)
def wdX : AStep := ⟨⟨.release 4, .recover, [wn 4 [] .observe [0]]⟩, .ownEnd rx .withdraw, .plain⟩

/-! ## Restated kernel witnesses (B5.5.5) -/

/-- **A dependency anchored on the reservation `4`** (B5.5.5, S1 §62.4): its `O3` is rejected
whatever the order, until the dependent place ends. -/
theorem anchor_on_a_reservation_blocks_its_release :
    dep (pre ++ [.derive 0 [0] .observe, .write 2 [2], .depend 2 4]) 2 = some [4] ∧
    obs (pre ++ [.derive 0 [0] .observe, .write 2 [2], .depend 2 4, .release 4]) = .stopped 6 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .write 2 [2], .depend 2 4, .endUse 2, .release 4]) =
      .accepted 8 := by
  decide +kernel

/-- Reservation `4` over the local `0`; the `Observe` `5` yielded to the sub-call is derived from
`4`; the delivered value depends on `5`. -/
def nested : List Op :=
  pre ++ [.derive 0 [0] .observe, .derive 4 [0] .observe, .derive 2 [2] .modify, .enter [5, 6] [lf],
    .write 7 [4], .depend 4 5, .transfer 4 2, .exit]

/-- **A parameter derived from a reservation reanchors the delivered value on it** (B5.5.5,
S1 §73.4): after the return the delivered value is anchored on the reservation `4`, whose release
is rejected until the value ends. -/
theorem parameter_derived_from_a_reservation_reanchors_on_it :
    obs nested = .accepted 11 ∧ dep nested 2 = some [4] ∧
    obs (nested ++ [.release 4]) = .stopped 11 .reject ∧
    obs (nested ++ [.transfer 2 3, .release 4]) = .stopped 12 .reject ∧
    obs (nested ++ [.endUse 2, .release 4]) = .accepted 13 := by
  decide +kernel

/-! ## The two raw edges of B5.5.5, elaborated by `elabFail` -/

/-- A callee whose result, in a private local, depends on its `ObserveAccess` parameter. -/
def depCallee : Callee := .mk [(.observeAccess, [])] [(none, 0)]
  [.step ⟨.write (.root 0) [.loc 0], .body, Ern.ControlFlow.B4.PW.w1 .modify (.root 0) [.loc 0]⟩,
   .step ⟨.depend (.loc 0) (.param 0), .body, Ern.ControlFlow.B4.PW.w1 .observe (.param 0) []⟩] []
  (some (.loc 0, .root 0))

/-- The inner site `g(x)`, its operand designated through the authority `src`. -/
def innerVia (src : Nat) : Site :=
  .mk [.mk 0 .observeAccess (.desig ⟨.abs 0, [.abs 0], .abs src, [.abs src]⟩)] []
    (some (Ern.ControlFlow.B4.PW.dx 2))

/-- The operands of `f(move x, g(x))`. -/
def opsVia (src : Nat) : List Operand :=
  [.mk 0 .moveValue (.desig (Ern.ControlFlow.B4.PW.dx 0)),
   .mk 1 .moveValue (.sub [.call (innerVia src) depCallee] (Ern.ControlFlow.B4.PW.dx 2))]

/-- The plan of the interrupted edge after the complete sub-plan of the second operand
(`Ern.ControlFlow.B4.elabFail`, unchanged). -/
def rawEdge (src : Nat) : Option (List (PStep Nat)) :=
  elabFail 3 Ern.ControlFlow.B4.PW.e0 Ern.ControlFlow.B4.PW.c0 (opsVia src) 1 50

/-- Its operations, the observation of the kernel, and the anchors of the delivered value before
the last step. -/
def edge (src : Nat) : Option (List (KOp Nat) × Obs × List Nat) :=
  (rawEdge src).map fun p =>
    (p.map (·.op), obs (pre ++ p.map (Ern.ControlFlow.B4.PW.toOp ·.op)),
      (Ern.ControlFlow.B4.PW.after p.dropLast).D 2)

/-- **Designation through the root** (B5.5.5): the two reservations are siblings, the delivered
value is anchored on the root, the withdrawal is accepted. -/
theorem designation_through_the_root_gives_an_accepted_edge :
    edge 0 = some ([.derive 0 [0] .observe, .derive 0 [0] .observe, .derive 2 [2] .modify,
      .enter [5, 6] [(none, 0)], .write 7 [4], .depend 4 5, .transfer 4 2, .exit, .release 4],
      .accepted 12, [0]) := by
  decide +kernel

/-- **Designation through a live reservation** (B5.5.5): the raw elaboration produces the plan,
the delivered value is anchored on `4`, the withdrawal is rejected. -/
theorem designation_through_a_live_reservation_is_elaborated_and_blocks_the_withdrawal :
    edge 4 = some ([.derive 0 [0] .observe, .derive 4 [0] .observe, .derive 2 [2] .modify,
      .enter [5, 6] [(none, 0)], .write 7 [4], .depend 4 5, .transfer 4 2, .exit, .release 4],
      .stopped 11 .reject, [4]) := by
  decide +kernel

/-- The roles of the steps of the raw edge: the outer reservation `4` (protocol `0`), the inner
reservation `5` (protocol `1`, yielded to `g`), the withdrawal of `4`. -/
def edgeRoles : List (Role × Tag) :=
  [(.acquire rx, .plain), (.acquire ⟨1, 0, 0, 5⟩, .plain), (.other, .plain),
   (.ownEnd ⟨1, 0, 0, 5⟩ .yield, .plain), (.other, .plain), (.other, .plain), (.other, .plain),
   (.other, .plain), (.ownEnd rx .withdraw, .plain)]

/-- **The discipline on the two raw edges** (B5.5.2, B5.5.5): the annotation erases to the
elaborated plan; the discipline admits the designation through the root and refuses the
designation through the reservation, from the plan alone; the kernel accepts the first and
rejects the withdrawal of the second. -/
theorem discipline_admits_the_root_edge_and_refuses_the_reservation_edge :
    (rawEdge 0).map (fun p => AStep.erase (ann edgeRoles p) == p) = some true ∧
    (rawEdge 4).map (fun p => AStep.erase (ann edgeRoles p) == p) = some true ∧
    (rawEdge 0).map (fun p => desigDisc (ann edgeRoles p)) = some true ∧
    (rawEdge 4).map (fun p => desigDisc (ann edgeRoles p)) = some false ∧
    (rawEdge 0).map (fun p => kobs (ann edgeRoles p)) = some (.accepted 12) ∧
    (rawEdge 4).map (fun p => kobs (ann edgeRoles p)) = some (.stopped 11 .reject) := by
  decide +kernel

/-! ## Supplementary cases, each with its twin (B5.5.2) -/

/-- A read of `x` whose witness has a route through the reservation `4` (`rt`), or through the
root `0`. -/
def routeCase (rt : Nat) : List AStep :=
  [acqX, bs (.read 0 [0]) [wn 0 [rt] .observe [0]] .other, wdX]

/-- **A reservation only on a route** (B5.5.2): the discipline refuses it, the kernel accepts the
plan (routes are not kernel operands); the twin through the root is admitted. -/
theorem reservation_on_a_route_is_refused_by_the_discipline_only :
    desigDisc (routeCase 4) = false ∧ kobs (routeCase 4) = .accepted 6 ∧
    desigDisc (routeCase 0) = true ∧ kobs (routeCase 0) = .accepted 6 := by
  decide +kernel

/-- A value in the local `2` anchored by `O5` on the authority `x`, ended before the withdrawal. -/
def anchorCase (x : Nat) : List AStep :=
  [acqX, bs (.write 2 [2]) [wn 2 [] .modify [2]] .other,
   bs (.depend 2 x) [wn 2 [] .modify [2]] .other, bs (.endUse 2) [wn 2 [] .modify [2]] .other, wdX]

/-- **A reservation as direct anchor of an `O5`** (B5.5.2, B5.5.5): the kernel accepts the plan
when the dependent ends before the withdrawal; the discipline refuses it. Without that end the
kernel rejects the withdrawal. The twin anchored on the root is admitted and accepted. -/
theorem reservation_as_o5_anchor_is_refused_by_the_discipline :
    desigDisc (anchorCase 4) = false ∧ kobs (anchorCase 4) = .accepted 8 ∧
    obs (pre ++ [.derive 0 [0] .observe, .write 2 [2], .depend 2 4, .release 4]) =
      .stopped 6 .reject ∧
    desigDisc (anchorCase 0) = true ∧ kobs (anchorCase 0) = .accepted 8 := by
  decide +kernel

/-- The reservation `4` stored in the local `2`, then withdrawn. -/
def storeCase : List AStep :=
  [acqX, bs (.store 4 2) [wn 4 [] .observe [0]] .other, wdX]

/-- A second `Observe` `5` over `x`, not a reservation, stored in the local `2`. -/
def storeTwin : List AStep :=
  [acqX, bs (.derive 0 [0] .observe) [wn 0 [0] .observe [0]] .other,
   bs (.store 5 2) [wn 5 [] .observe [0]] .other, wdX]

/-- **A reservation stored by `O8`** (B5.5.2: without storage): the kernel accepts the store and
the withdrawal through the holding place; the discipline refuses it. The twin storing another
`Observe` authority is admitted and accepted. -/
theorem stored_reservation_is_refused_by_the_discipline :
    desigDisc storeCase = false ∧ kobs storeCase = .accepted 6 ∧
    hold (pre ++ [.derive 0 [0] .observe, .store 4 2]) 4 = some (.place 2) ∧
    desigDisc storeTwin = true ∧ kobs storeTwin = .accepted 7 := by
  decide +kernel

/-- A second `Observe` over `x` from the authority `src`, with declared witnesses `w`. -/
def witCase (src : Nat) (w : List (AWit Nat)) : List AStep :=
  [acqX, bs (.derive src [0] .observe) w .other, wdX]

/-- **Omitted and misleading witnesses** (B5.5.2, B4.4): a derivation from the reservation whose
witness names the root is refused by the discipline, which reads the real operand; a derivation
from the root with no witness passes the discipline and fails the correspondence check; with its
witness, it passes both. The kernel accepts the derivations; the withdrawal after a derivation
from the reservation is rejected (live descendant). -/
theorem omitted_witness_is_caught_by_the_correspondence_check :
    desigDisc (witCase 4 [wn 0 [0] .observe [0]]) = false ∧
    kobs (witCase 4 [wn 0 [0] .observe [0]]) = .stopped 5 .reject ∧
    desigDisc (witCase 0 []) = true ∧ witMatchAll (witCase 0 []) = false ∧
    desigDisc (witCase 0 [wn 0 [0] .observe [0]]) = true ∧
    witMatchAll (witCase 0 [wn 0 [0] .observe [0]]) = true ∧
    kobs (witCase 0 [wn 0 [0] .observe [0]]) = .accepted 6 := by
  decide +kernel

/-- A nested frame with one local, the place `4` (root authority `5`), written through `a`. -/
def coinCase (a : Nat) (ls : List Nat) : List AStep :=
  [acqX, bs (.enter [] [(none, 0)]) [] .other, bs (.write a ls) [wn a [] .modify ls] .other,
   bs .exit [] .other, wdX]

/-- **A place and an authority with equal numbers** (B5.5.2; S1 §39, §42): writing the place `4`
through its root authority `5` while the reservation `4` is due is no designation of it: the
discipline admits and the kernel accepts. The twin writing through the authority `4` is refused by
the discipline and rejected by the kernel. -/
theorem equal_place_and_authority_numbers_are_no_designation :
    desigDisc (coinCase 5 [4]) = true ∧ kobs (coinCase 5 [4]) = .accepted 8 ∧
    desigDisc (coinCase 4 [0]) = false ∧ kobs (coinCase 4 [0]) = .stopped 5 .reject := by
  decide +kernel

/-- The raw sequence `nested`, annotated: the inner reservation `5` is derived from the outer
reservation `4`. -/
def nestedA : List AStep :=
  [acqX, bs (.derive 4 [0] .observe) [wn 4 [4] .observe [0]] (.acquire ⟨1, 0, 0, 5⟩),
   bs (.derive 2 [2] .modify) [wn 2 [2] .modify [2]] .other,
   bs (.enter [5, 6] [(none, 0)]) [] (.ownEnd ⟨1, 0, 0, 5⟩ .yield),
   bs (.write 7 [4]) [wn 7 [] .modify [4]] .other, bs (.depend 4 5) [wn 7 [] .modify [4]] .other,
   bs (.transfer 4 2) [wn 7 [] .modify [4], wn 6 [] .modify [2]] .other, bs .exit [] .other, wdX]

/-- **The raw sequence `nested`** (B5.5.5): the discipline refuses it at the derivation of the
inner reservation from the outer one; the kernel accepts the sequence and rejects the
withdrawal. -/
theorem raw_nested_is_refused_by_the_discipline :
    desigDisc nestedA = false ∧ kobs nestedA = .stopped 11 .reject := by
  decide +kernel

/-! ## Persistence: the own yield and the reuse after it (B5.5.1) -/

/-- `g(x)` with `x` in `ObserveAccess` and its result in the local `2`; in `g`, the nested call
`h(x)` with its own `ObserveAccess` reservation `7` derived from the parameter `4`. -/
def yieldReuse : List AStep :=
  [acqX, bs (.derive 2 [2] .modify) [wn 2 [2] .modify [2]] .other,
   bs (.enter [4, 5] [(none, 0)]) [] (.ownEnd rx .yield),
   bs (.derive 4 [0] .observe) [wn 4 [] .observe [0]] (.acquire ⟨1, 1, 0, 7⟩),
   bs (.enter [7] []) [] (.ownEnd ⟨1, 1, 0, 7⟩ .yield), bs .exit [] .other,
   bs (.write 6 [4]) [wn 6 [] .modify [4]] .other,
   bs (.transfer 4 2) [wn 6 [] .modify [4], wn 5 [] .modify [2]] .other, bs .exit [] .other]

/-- **An observation yielded as such stops being due at its yield** (B5.5.1): in its callee it
serves as parameter and as provider of the callee's own reservation. The discipline admits the
plan and the kernel accepts it. A rule that forbade every mention of the number `4` after the
yield would refuse this plan. -/
theorem yielded_observation_is_reused_in_its_callee :
    desigDisc yieldReuse = true ∧ kobs yieldReuse = .accepted 12 ∧
    (yieldReuse.drop 3).any (fun x => stepDesig 4 x.st) = true := by
  decide +kernel

/-! ## The conclusions of persistence on a reached state (B5.5.1, B5.5.3) -/

/-- **The conclusions of `plan_release_at_end`, decided on the reached states** (B5.5.3): a
computation, not an application of the theorem (applied in
`Ern.ControlFlow.B5.W.root_edge_due_release`). On the root edge, in the state before the
withdrawal, the reservation `4` is held by the frame `1`, current, releasable, and no place has it
among its anchors; on the reservation edge it is not releasable and the delivered value is
anchored on it. -/
theorem due_point_of_the_two_edges :
    (rawEdge 0).bind (fun p => (kst (pre ++ p.dropLast.map (Ern.ControlFlow.B4.PW.toOp ·.op))).map
      fun s => (s.top, decide (ReleasePre s 4), frameHeldB s 4,
        (List.range s.P.length).all fun q => !(s.D q).contains 4)) = some (1, true, true, true) ∧
    (rawEdge 4).bind (fun p => (kst (pre ++ p.dropLast.map (Ern.ControlFlow.B4.PW.toOp ·.op))).map
      fun s => (s.top, decide (ReleasePre s 4), frameHeldB s 4,
        (List.range s.P.length).all fun q => !(s.D q).contains 4)) = some (1, false, true, false) := by
  decide +kernel

end Ern.ControlFlow.B5.W
