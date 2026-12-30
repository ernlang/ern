import Ern.Corpus.ControlFlowWitnessed

/-!
# Control flow corpus: another context between the delivery of a result and the exit (test module)

B8.2.2, last paragraph; B4.6; B3.12.4; S1 §64, §73.4. After the final O4 the frame makes no more local action before its O7. Another context still can act.

* `remote_anchor`: just after the delivery the O7 is legal. An O5 of another context that anchors its own place on the root of the frame that ends makes it illegal; the same O5 on the right of the caller leaves it legal, and the O7 gives the anchor of the caller to this place.

The kernel admits the first O5 on the identity alone. That the frame can end is thus an obligation on the others (B7.2.1, P4, `AvailableAnchor`): a summary that says nothing does not discharge it.

The other parts of B8.2 are elsewhere: the delivery itself and an O5 before it, `deliveries`, `early_anchor`; the interposed origin, `interposed_origin`, `owner_kept`, `owner_restored`; an operand that leaves after a nested consumption, `ControlFlowInterrupted`; the preparation of an error under a reservation and the residual duty, `ControlFlowAbandoned`; the payload that is used on `continue`, `ControlFlowRepeated`; a consumed closure and its delegate, `ControlFlowIsolated`; the late anchors E to H, `ControlFlowTransmitted`; the lock moved under a remote grant, `ControlFlowSalvaged`; a skipped consuming call, `ControlFlowBarred`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-- D is the place 0. The called frame has `r`, the authority 1, on D, and its local P, the place 1, with the root authority 2. It creates the context 1, whose own place is the place 2. It writes 9 in P, and delivers it. -/
def handing (l : List Move) : List Move := [(0, .bootEnter [] [cell], .none), (0, .derive 0 0 .modify, .none), (0, .enter [1] [cell], .none), (0, .launch [] [cell] [], .none), (1, .write 3 2 [3], .none), (0, .write 2 1 [9], .none), (0, .transfer 2 1 1 0, .none)] ++ l

/-- **A step of another context after the final O4** (B8.2.2): the anchor that it takes on the frame that ends prevents the O7; the anchor on the right of the caller does not, and becomes the root of the caller at the exit. -/
theorem remote_anchor : Played (handing []) (fun st => ExitPreC Θf.ks.toK st.S 0) ∧ Played (handing [(1, .depend 3 2 2, .none)]) (fun st => ¬ ExitPreC Θf.ks.toK st.S 0) ∧
    Played (handing [(1, .depend 3 2 1, .none), (0, .exit, .none), (0, .readV 0 0, .content [9])]) (fun st => st.S.D 2 = [0]) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Scripts
