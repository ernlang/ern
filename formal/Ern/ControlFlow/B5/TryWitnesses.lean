import Ern.ControlFlow.B5.TryMatch
import Ern.ControlFlow.B5.EdgeWitnesses

/-!
# B5 — witnesses of `try`, injection and construction (B5.2, B5.3.1, B5.3.2)

* Resolution of an injection (B5.2.1): identity, direct injection, absence, ambiguity, an
  undeclared variant of the same shape, no transitive search.
* `try` on the edge of `Ern.ControlFlow.B5.W.e1`: the error branch of its elaboration is the edge
  after the acquisitions; an ill-formed injection makes both elaborations ill-formed.
* Construction (B5.2.2): transport to the payload part of the designated variant, both
  discriminants established; no presumed shape equality between the source error and the target.
* A payload carrying an identity or effects reaches the checks of `O4` (S1 §63).
* The payload and its container (B5.3.1, B5.3.2): a stored authority follows the extracted payload;
  an observation does not replace the extraction; the residual container has its own end.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs Obs KOp PStep)

/-! ## Resolution (B5.2.1) -/

/-- The source error domain `10` (`FileError`). -/
def fileErr : Nat := 10

/-- `AppError`: `File(FileError)` designated for injection from `10`, `Other` of another payload. -/
def appErr : Domain := ⟨20, [⟨0, 10, some 10⟩, ⟨1, 30, none⟩]⟩

/-- A target with a variant of payload `FileError` that designates nothing. -/
def sameShape : Domain := ⟨21, [⟨0, 10, none⟩, ⟨1, 30, none⟩]⟩

/-- A target with two variants designating `10`. -/
def ambiguous : Domain := ⟨22, [⟨0, 10, some 10⟩, ⟨1, 10, some 10⟩]⟩

/-- A target designating `20` only, itself injecting `10`. -/
def outer : Domain := ⟨23, [⟨0, 20, some 20⟩]⟩

/-- **Resolution** (B5.2.1): identity for the same domain; the designated variant for a direct
injection; nothing for an undeclared variant of the same shape, for an ambiguous designation, and
through an intermediate domain. -/
theorem injection_resolution :
    resolveInj fileErr ⟨10, []⟩ = some .ident ∧ resolveInj fileErr appErr = some (.variant 0) ∧
    resolveInj fileErr sameShape = none ∧ resolveInj fileErr ambiguous = none ∧
    resolveInj fileErr outer = none ∧ resolveInj 20 outer = some (.variant 0) := by
  decide

/-! ## `try` on the edge of `e1` (B5.3.1) -/

/-- The end of the edge of `e1`: withdrawals, end of the container, final `O4`, `O7`. -/
def e1End : List (PStep Nat) :=
  (withdrawals (keysAll 0 7 e1.protos) ++ e1.close.map (tagged .close .close) ++
    [tagged .deliver .deliver e1.deliver, tagged .exit .plain .exit]).map (·.st)

/-- The `try g()` site of `e1`: the scrutinee is the sub-call `g`, its delivered container `9`
(discriminant `10`, payload `11`, root authority `6`), the same error domain as `h`. -/
def s1 (tgt : Domain) : TrySite :=
  ⟨⟨gSub 10, 10, 9, 6, 10, 11⟩, 3,
   ⟨5, tgt, fun | .ident => some 8 | .variant _ => none, fun | .ident => [7] | .variant _ => [], e1End⟩⟩

/-- **The elaboration of `try` gives the edge** (B5.3.1, B5.3.2): for the same domain, the common
prefix followed by the error branch is the plan of the edge `e1` after its acquisitions; the
reference match gives the same branches. With an ambiguous target, `try` and its match are both
ill-formed. -/
theorem try_site_is_the_edge :
    (elabTry (s1 ⟨10, []⟩)).map (fun p => p.1 ++ p.2.2) = some (((elabEdge e1).drop 3).map (·.st)) ∧
    elabMatch (asMatch (s1 ⟨10, []⟩)) = (elabTry (s1 ⟨10, []⟩)).map TryPlan.branches ∧
    elabTry (s1 ambiguous) = none ∧ elabMatch (asMatch (s1 ambiguous)) = none := by
  decide +kernel

/-! ## Construction (B5.2.2) -/

/-- `D = 0` and `P = 7` of the target layout (leaves: outer discriminant, inner discriminant,
common payload slot), the delivered source container `4` (discriminant `5`, payload `6`, root
authority `1`) written. -/
def injTop : List Op := [.enter [] [lf, pt 0, pt 0, pt 0, lf, pt 4, pt 4, lf, pt 7, pt 7, pt 7],
  .write 1 [5, 6]]

/-- The `try` site with the direct injection into `appErr`. -/
def s2 : TrySite :=
  ⟨⟨[], fileErr, 4, 1, 5, 6⟩, 3,
   ⟨2, appErr, fun | .variant 0 => some 10 | _ => none, fun | .variant 0 => [8, 9] | _ => [],
    [⟨.transfer 7 0, .deliver, []⟩]⟩⟩

/-- The rendered error path of a site after `injTop`. -/
def injObs (s : TrySite) : Option Obs :=
  (elabTry s).map fun p => obs (injTop ++ (p.1 ++ p.2.2).map (Ern.ControlFlow.B4.PW.toOp ·.op))

/-- **Construction by direct injection** (B5.2.2): the error branch moves the payload to the
payload part of the designated variant and writes both discriminants; the final whole-container
`O4` into `D` is then accepted and both discriminants and the payload of `D` are `Init`. The
whole source container is not shape-equal to the target: its `O4` into `P` is rejected. With only
the outer discriminant established, the final `O4` is rejected. -/
theorem direct_injection_construction :
    (elabTry s2).map (fun p => p.2.2.map (·.op)) =
      some [.transfer 6 10, .write 2 [8, 9], .transfer 7 0] ∧
    injObs s2 = some (.accepted 6) ∧
    inis (injTop ++ [.read 1 [5], .transfer 6 10, .write 2 [8, 9], .transfer 7 0]) =
      [some .uninit, some .init, some .init, some .init, some .uninit] ∧
    obs (injTop ++ [.transfer 4 7]) = .stopped 2 .reject ∧
    obs (injTop ++ [.transfer 6 10, .write 2 [8], .transfer 7 0]) = .stopped 4 .reject := by
  decide +kernel

/-! ## A payload with an identity or effects reaches the checks of `O4` (S1 §63, §44) -/

/-- The caller's frame `1` with its place `0` and the result derivative `1` over it; the callee's
frame `2` with a source `1`, a container `2` whose payload is the part `3`, and a free local `4`;
the source and the payload written. -/
def up : List Op := [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [lf, lf, pt 2, lf],
  .write 2 [1], .write 3 [3]]

/-- **The checks of `O4` see the identity and the effects of the payload** (S1 §63.6, §63.7, §44):
a plain payload moves into the caller's place; a payload storing an `Observe` over the callee's
source, or depending on it, does not (its effect would break `AnchorOrderHeld` or `AnchorOrder`),
while it moves within the callee's frame. -/
theorem payload_identity_reaches_the_transfer_checks :
    obs (up ++ [.transfer 3 0]) = .accepted 6 ∧
    obs (up ++ [.derive 2 [1] .observe, .store 5 3, .transfer 3 0]) = .stopped 7 .reject ∧
    (kst (up ++ [.derive 2 [1] .observe, .store 5 3])).map
      (fun s => decide (AnchorOrderHeld (transferEff s 3 0))) = some false ∧
    obs (up ++ [.derive 2 [1] .observe, .store 5 3, .transfer 3 4]) = .accepted 8 ∧
    obs (up ++ [.depend 3 2, .transfer 3 0]) = .stopped 6 .reject ∧
    (kst (up ++ [.depend 3 2])).map (fun s => decide (AnchorOrder (transferEff s 3 0))) = some false ∧
    obs (up ++ [.depend 3 2, .transfer 3 4]) = .accepted 7 := by
  decide +kernel

/-! ## The payload and its container (B5.3.1, B5.3.2) -/

/-- Source `0`; container `1` (root authority `1`) whose payload is the part `2`; free local `3`
(root authority `2`). -/
def box : List Op := [.enter [] [lf, lf, pt 1, lf], .write 0 [0], .write 1 [2]]

/-- The payload stores an `Observe` `3` over the source. -/
def sto : List Op := box ++ [.derive 0 [0] .observe, .store 3 2]

/-- **A stored authority follows the extracted payload** (B5.3.1, B5.3.2): extraction then end
of the container are accepted and the payload is `Init` in its new place; the stored authority
keeps forbidding the write of the source after the end of the container, until the new place
ends; a container ended without extraction ends the authority it holds. -/
theorem stored_authority_follows_the_extracted_payload :
    obs (box ++ [.transfer 2 3, .endUse 1, .read 2 [3]]) = .accepted 6 ∧
    ini (box ++ [.transfer 2 3, .endUse 1]) 3 = some .init ∧
    obs (sto ++ [.write 0 [0]]) = .stopped 5 .reject ∧
    obs (sto ++ [.transfer 2 3, .endUse 1, .write 0 [0]]) = .stopped 7 .reject ∧
    act (sto ++ [.transfer 2 3, .endUse 1]) 3 = some true ∧
    obs (sto ++ [.transfer 2 3, .endUse 1, .endUse 3, .write 0 [0]]) = .accepted 9 ∧
    obs (sto ++ [.endUse 1, .write 0 [0]]) = .accepted 7 ∧
    act (sto ++ [.endUse 1]) 3 = some false := by
  decide +kernel

/-- **An observation does not replace the extraction; the residual container has its own end**
(B5.3.1, B5.3.2): reading the payload then ending the container is accepted but ends the stored
authority with it; after the extraction the container (discriminant `Init`, payload moved) ends on
its own; ended first, the container no longer supplies the payload. -/
theorem observation_is_not_extraction :
    obs (sto ++ [.read 1 [2], .endUse 1]) = .accepted 7 ∧
    act (sto ++ [.read 1 [2], .endUse 1]) 3 = some false ∧
    obs (box ++ [.transfer 2 3, .endUse 1]) = .accepted 5 ∧
    obs (box ++ [.endUse 1, .transfer 2 3]) = .stopped 4 .reject := by
  decide +kernel

end Ern.ControlFlow.B5.W
