import Ern.ControlFlow.B5.Aggregate
import Ern.ControlFlow.B5.WitnessBase
import Ern.ControlFlow.B4.PlanWitnesses

/-!
# B5 — witnesses of aggregate operand preparation and interrupted replacement (B5.4, B5.3.4)

From the caller's prefix `pre` (frame `1`, locals `0`–`3`, `x = 0` and `1` written, root
authorities `0`–`3`, next authority `4`). `g1` is a sub-call delivering its error into the
temporary `2` (result derivative `5`, private local `4` of root authority `6`).

* `f(move x, try g())` and the literal `Splash { logo: move x, background: try load() }`: on the
  failure the source is not consumed; after the withdrawal a registered error action may write it.
* `f(transform(move x), try g())`: the nested transfer has consumed `x`; its result is a real
  value with its own end.
* Under a reservation an overlapping ordinary modification is refused, an observation admitted.
* The success plan of a literal (`elabLit`): two direct moves of one source stop at the second
  `O1 Modify`, before any transfer; two sources are accepted; an empty footprint is admitted.
* An anonymous staged value bearing a duty, represented by a dynamic pin obligation (S1 §75),
  blocks the return of its frame; a named handle whose registered error action discharges it does
  not.
* `x = try f(x)` interrupted (B5.3.4): a consuming `f` leaves `x` moved, with no revival; an
  observing `f` leaves it `Init`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs Obs KOp PStep)

/-- A sub-call delivering into the temporary `2` from the next authority `n`. -/
def gAt (n l : Nat) : List Op :=
  [.derive 2 [2] .modify, .enter [n] [lf], .write (n + 1) [l], .transfer l 2, .exit]

/-- `f(move x, try g())`, or the literal `Splash { logo: move x, background: try load() }`, up to
the delivery of the error: the reservation `4` of `x`, then the sub-call. -/
def fx : List Op := pre ++ [.derive 0 [0] .observe] ++ gAt 5 4

/-- **On the failure the direct source is not consumed** (B5.4.1, B5.4.2): the reservation still
forbids the write of `x`; after its withdrawal `x` is `Init` and a registered error action may
write it. The plan creates one `O6`, that of the sub-call. -/
theorem failed_operand_leaves_the_direct_source :
    obs fx = .accepted 9 ∧ obs (fx ++ [.write 0 [0]]) = .stopped 9 .reject ∧
    obs (fx ++ [.release 4, .write 0 [0]]) = .accepted 11 ∧ ini (fx ++ [.release 4]) 0 = some .init ∧
    (fx.drop 3).countP (fun o => match o with | .enter _ _ => true | _ => false) = 1 := by
  decide +kernel

/-- `transform(move x)` into the temporary `3`: reservation `4`, result derivative `5`, replacement
end, replacement right `6`, `O6`, installation of `x` into the local `4`, final `O4`, `O7`; then the
failing sub-call `try g()`. -/
def tx : List Op := pre ++ [.derive 0 [0] .observe, .derive 3 [3] .modify, .release 4,
  .derive 0 [0] .modify, .enter [5, 6] [lf], .transfer 0 4, .transfer 4 3, .exit] ++ gAt 8 5

/-- **The nested transfer has consumed `x`** (B5.4.2): after the failure `x` is moved and cannot be
read; the result of `transform` is `Init` in its temporary and has its own end. -/
theorem nested_move_consumed_the_source :
    obs tx = .accepted 16 ∧ ini tx 0 = some .moved ∧ ini tx 3 = some .init ∧
    obs (tx ++ [.read 0 [0]]) = .stopped 16 .reject ∧ obs (tx ++ [.endUse 3]) = .accepted 17 := by
  decide +kernel

/-- **Under a reservation** (B5.4.2): an overlapping ordinary modification is refused, a compatible
observation is admitted, both as an access (`O10` against `O9`) and as the `O1` of a nested
operand (`Modify` against `Observe`). -/
theorem reservation_refuses_modification_admits_observation :
    obs (pre ++ [.derive 0 [0] .observe, .write 0 [0]]) = .stopped 4 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .read 0 [0]]) = .accepted 5 ∧
    obs (pre ++ [.derive 0 [0] .observe, .derive 0 [0] .modify]) = .stopped 4 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .derive 0 [0] .observe]) = .accepted 5 := by
  decide +kernel

/-! ## The success plan of a literal (B5.4.1) -/

/-- The rendered success plan of a literal after `pre`, its reservations from `4`. -/
def litOps (fs : List Field) : List Op := pre ++ (elabLit 4 fs).map (Ern.ControlFlow.B4.PW.toOp ·.op)

/-- **Two direct moves of one source** (B5.4.1): the plan ends both reservations in field order,
then takes the replacement rights in the same order; the first refusal is the second `O1 Modify`
over the same nonempty leaf, before any transfer. With two distinct sources the successive
transfers are accepted. With an empty footprint the second `O1 Modify` is admitted. -/
theorem two_direct_moves_of_one_source :
    (elabLit 4 [.move 0 [0] 0 2, .move 0 [0] 0 3]).map (·.op) =
      [.derive 0 [0] .observe, .derive 0 [0] .observe, .release 4, .release 5,
       .derive 0 [0] .modify, .derive 0 [0] .modify, .transfer 0 2, .transfer 0 3] ∧
    obs (litOps [.move 0 [0] 0 2, .move 0 [0] 0 3]) = .stopped 8 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .derive 0 [0] .observe, .release 4, .release 5,
      .derive 0 [0] .modify, .derive 0 [0] .modify]) = .stopped 8 .reject ∧
    obs (pre ++ [.derive 0 [0] .observe, .derive 0 [0] .observe, .release 4, .release 5,
      .derive 0 [0] .modify, .derive 0 [] .modify]) = .accepted 9 ∧
    (elabLit 4 [.move 0 [0] 0 2, .move 1 [1] 1 3]).map (·.op) =
      [.derive 0 [0] .observe, .derive 1 [1] .observe, .release 4, .release 5,
       .derive 0 [0] .modify, .derive 1 [1] .modify, .transfer 0 2, .transfer 1 3] ∧
    obs (litOps [.move 0 [0] 0 2, .move 1 [1] 1 3]) = .accepted 11 := by
  decide +kernel

/-! ## Values bearing a duty (B5.4.2) -/

/-- The frame `1` (places `0`, `1`), then the frame `2` of the invocation (places `2`, `3`) with its
staged value `3` written. -/
def dutyTop : List Op := [.enter [] [lf, lf], .write 0 [0], .enter [] [lf, lf], .write 3 [3]]

/-- **A staged value bearing a duty** (B5.4.2): the disposition check refuses an anonymous value
and admits a named handle with a registered error action. In the kernel, with the duty
represented by a dynamic pin obligation, the anonymous value blocks the `O7` of the invocation on
the edge; the registered error action discharges the obligation before the `O7`, which is then
accepted. -/
theorem anonymous_duty_value_is_refused :
    dispositionOK [⟨true, false, false⟩] = false ∧ dispositionOK [⟨true, true, true⟩] = true ∧
    dispositionOK [⟨true, true, false⟩] = false ∧ dispositionOK [⟨false, false, false⟩] = true ∧
    obs (dutyTop ++ [.pin 3, .exit]) = .stopped 5 .reject ∧
    obs (dutyTop ++ [.pin 3, .unpin 0, .exit]) = .accepted 7 := by
  decide +kernel

/-! ## Interrupted replacement `x = try f(x)` (B5.3.4) -/

/-- `x = try f(move x)`: `f` consumes `x` into its local `4` and delivers its error into the
temporary `2`. -/
def rxMove : List Op := pre ++ [.derive 0 [0] .observe, .derive 2 [2] .modify, .release 4,
  .derive 0 [0] .modify, .enter [5, 6] [lf, lf], .transfer 0 4, .write 8 [5], .transfer 5 2, .exit]

/-- `x = try f(read x)`: `f` observes `x` and delivers its error into the temporary `2`. -/
def rxRead : List Op := pre ++ [.derive 0 [0] .observe, .derive 2 [2] .modify, .enter [4, 5] [lf],
  .read 4 [0], .write 6 [4], .transfer 4 2, .exit]

/-- **Propagation before the replacement keeps the real effects of `f`** (B5.3.4): a consuming `f`
leaves `x` moved and unreadable, no old value revives; an observing `f` leaves `x` `Init`,
readable and writable. In both cases the error is `Init` in its temporary and no replacement of `x`
happened. -/
theorem interrupted_replacement_keeps_the_effects_of_f :
    obs rxMove = .accepted 12 ∧ ini rxMove 0 = some .moved ∧ ini rxMove 2 = some .init ∧
    obs (rxMove ++ [.read 0 [0]]) = .stopped 12 .reject ∧
    obs rxRead = .accepted 10 ∧ ini rxRead 0 = some .init ∧ ini rxRead 2 = some .init ∧
    obs (rxRead ++ [.write 0 [0]]) = .accepted 11 := by
  decide +kernel

end Ern.ControlFlow.B5.W
