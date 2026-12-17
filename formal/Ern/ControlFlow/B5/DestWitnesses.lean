import Ern.ControlFlow.B5.EdgeWitnesses

/-!
# B5 — witnesses of the reserved destination (B5.3.3; B4.6.2)

On the delivered-error edge `e1` (destination `D`: the place `0` and its leaves `1` and `2`;
result authority `r`: the authority `1`):

* an `O5` anchoring the tag leaf of `P` on a leaf of `D` reaches `D` without exercising `r`: the
  kernel accepts the edge, the check `destReserved` refuses it;
* exercising `r` before the delivery, by a write of a leaf of `D`, makes the final `O4` rejected;
* the edge `e1` passes both.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.ControlFlow.B4 (KOp)

/-- The step names one of the places or leaves `ds` of the destination. -/
def touchesD (ds : List Nat) (x : AStep) : Bool :=
  match x.st.op with
  | .derive _ r _ => r.any ds.contains
  | .split _ rs => rs.any (·.any ds.contains)
  | .transfer s d => ds.contains s || ds.contains d
  | .depend q y => ds.contains q || ds.contains y
  | .read _ ls => ls.any ds.contains
  | .write _ ls => ls.any ds.contains
  | .writeShared _ ls => ls.any ds.contains
  | .pin p => ds.contains p
  | .endUse p => ds.contains p
  | .free p _ => ds.contains p
  | .store _ p => ds.contains p
  | _ => false

/-- **The destination is reserved for the protocol** (B4.6.2, B5.3.3): in an annotated plan, the
only step that names `D` is the final delivery. Not represented: implicit uses, provider chains,
holder changes and abstraction effects (B4.6.2); effects on `D` through places that are not named
in `ds`. -/
def destReserved (ds : List Nat) (p : List AStep) : Bool :=
  p.all fun x => !touchesD ds x || x.tag == .deliver

/-- The edge `e1` whose preparation also runs `ps`. -/
def eD (ps : List (KOp Nat)) : IEdge := { e1 with prepare := [.write 5 [7]] ++ ps }

/-- **Indirect reach of `D` without exercising `r`** (B5-T08; B4.6.2): the anchor of the tag leaf
`7` of `P` on the leaf `1` of `D` is accepted by the kernel and refused by `destReserved`; a write
of that leaf through `r` before the delivery makes the final `O4` rejected; `e1` is accepted by
both. -/
theorem indirect_reach_of_the_destination :
    hobs (elabEdge (eD [.depend 7 1])) = .accepted 26 ∧
    destReserved [0, 1, 2] (elabEdge (eD [.depend 7 1])) = false ∧
    hobs (elabEdge (eD [.write 1 [1]])) = .stopped 24 .reject ∧
    hobs (elabEdge e1) = .accepted 25 ∧ destReserved [0, 1, 2] (elabEdge e1) = true := by
  decide +kernel

end Ern.ControlFlow.B5.W
