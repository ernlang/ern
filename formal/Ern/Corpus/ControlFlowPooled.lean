import Ern.Corpus.ControlFlowTransmitted

/-!
# Control flow corpus: contexts that wait, and the workers that run them (test module)

A physical worker is no part of the state of the model: a pool can run one semantic context after another, and nothing in S1, S2 or S3 reads which worker it is. What a context can do is in its rights, its routes and its pins.

* `older_worker` (CF-T41): a context that is older than a right has no access to it by its age; a direct transmission to a fresh context gives it; the route that a third party posts is judged apart, by R1-M;
* `same_worker` (CF-T42): the context that comes after another one, on the same worker, has nothing of it;
* `asleep_keeps`, `asleep_pin`, `resumed_elsewhere` (CF-T28 to CF-T30): **compatibility only** (B8.6; Q14, EX-15). A live context that does not advance keeps its rights, its pins and its dependences, and another context has none of them. No suspension, migration nor resumption is defined here: what a future protocol would have to justify stays with Specification 6.

These are scripts of the kernel and of the discipline: no program is accepted here. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles

/-- The context 1 is created first, with a local of its own. Then the creator derives the authority 2 on X, the place 0. -/
def older : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .launch [] [cell] [], .none), (0, .derive 0 0 .modify, .none)]

/-- **CF-T41** (B7.2.1, B7.32; C3, C4, C14–C15): the older context has no route to 2 and no capability on X, whatever its age. The same right, yielded at the creation of the context 2, gives it `Modify`. The posted route is another question: the context 1 of `nested`, which is older than the frame of A, reads a local of this frame through what A has stored, and R1-M refuses the creation of A. -/
theorem older_worker : Told older (fun h st => ¬ Available 1 h st 2 ∧ (cap st.S st.L.reg 1 0 = none ∧ ¬ Write3Pre (st.S.view 1) 2 [0])) ∧
    Told (older ++ [(0, .launch [2] [] [], .none)]) (fun h st => (∃ a < st.S.A.length, Available 2 h st a ∧ Write3Pre (st.S.view 2) a [0]) ∧ cap st.S st.L.reg 1 0 = none) ∧
    (Played nested (fun st => Creates 0 [3] [cell, cell] [(0, 0, 0)] st ∧ ¬ Unkept 0 [3] [cell, cell] [(0, 0, 0)] st) ∧ Played (nested ++ posting) (Outside 1 .observe 4 3)) :=
  ⟨told (by decide +kernel), told (by decide +kernel), posted.1, posted.2.1⟩

/-- The context 1 receives `Modify` on X, writes it, ends its right, and ends; the creator observes its end. -/
def served : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .launch [1] [] [], .none), (1, .write 1 0 [6], .none), (1, .finish, .none), (0, .join 1, .none)]

/-- **CF-T42** (C1–C8, C47): a worker that has run the context 1 then runs the context 2. The second one is a fresh context: without a yield it has no capability on X, whoever runs it, and the right 1 has ended with the first one. With a yield of its own it writes X, after the first one for the creator, which has observed its end. -/
theorem same_worker : Played (served ++ [(0, .launch [] [] [], .none)]) (fun st => (lifeOf st.S 1 = some .done ∧ lifeOf st.S 2 = some .live) ∧ cap st.S st.L.reg 2 0 = none ∧ ¬ Write3Pre (st.S.view 2) 1 [0]) ∧
    Played (served ++ [(0, .derive 0 0 .modify, .none), (0, .launch [2] [] [], .none), (2, .write 2 0 [7], .none)]) (fun st => cap st.S st.L.reg 2 0 = some .modify ∧ st.V 0 = some 7) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- The context 1 has `Modify` on X, and does nothing more. The creator goes on with its place 1. -/
def asleep : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .launch [2] [] [], .none), (0, .write 1 1 [1], .none), (0, .write 1 1 [2], .none)]

/-- **CF-T28**, compatibility (B8.6; S1 §43; C43): a context that does not advance is live, and keeps its right: the creator can neither write X, nor read it, nor derive on it, however long it waits. Once this context has given its right back, or has ended and is observed, the creator writes X. -/
theorem asleep_keeps : Played asleep (fun st => (lifeOf st.S 1 = some .live ∧ cap st.S st.L.reg 1 0 = some .modify) ∧ ¬ Write3Pre (st.S.view 0) 0 [0] ∧ ¬ Read3Pre (st.S.view 0) 0 [0] ∧ ¬ DerivePre (st.S.view 0) 0 [0] .modify) ∧
    Played (asleep ++ [(1, .release 2, .none), (0, .write 0 0 [8], .none)]) (fun st => st.V 0 = some 8) ∧ Played (asleep ++ [(1, .finish, .none), (0, .join 1, .none), (0, .write 0 0 [8], .none)]) (fun st => st.V 0 = some 8) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- X owns H, the place 1. The context 1 has received `Modify` on H, pins it, and ends its right. -/
def pinning : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .write 1 1 [7], .none), (0, .derive 1 1 .modify, .none), (0, .launch [2] [] [], .none), (1, .pin 2 1, .none), (1, .release 2, .none)]

/-- **CF-T29**, compatibility (B8.6; S1 §70.4, §74–§75; C51): the pin of a context that does not advance stays. The creator can write H again, and cannot free it. The O16 needs the right on the place, which the creator has again, and the end of the external access, which the contracts give; then the O13 is legal. -/
theorem asleep_pin : Played pinning (fun st => (lifeOf st.S 1 = some .live ∧ st.S.flat.pin 1 = true) ∧ HasRight (st.S.view 0) .modify 1 ∧ ¬ FreePre Θf.ks.toK (st.S.view 0) 1 1) ∧
    Played (pinning ++ [(0, .unpin 1 1 0, .none)]) (fun st => st.S.flat.pin 1 = false ∧ FreePre Θf.ks.toK (st.S.view 0) 1 1) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- **CF-T30**, compatibility (B8.6; C3, C9, C43–C51): a context 2 that a worker runs while the context 1 waits has no route to the right of 1, no capability on X, and a dependence that it would make on this right is refused by P4. The identity of the worker gives nothing. What gives it X is a transmission: the end of 1, its observation, and a yield to a fresh context. -/
theorem resumed_elsewhere : Told (asleep ++ [(0, .launch [] [cell] [], .none)]) (fun h st => (lifeOf st.S 1 = some .live ∧ cap st.S st.L.reg 1 0 = some .modify) ∧ (cap st.S st.L.reg 2 0 = none ∧ ¬ Available 2 h st 2) ∧ ¬ Write3Pre (st.S.view 2) 2 [0]) ∧
    Played (asleep ++ [(1, .finish, .none), (0, .join 1, .none), (0, .derive 0 0 .modify, .none), (0, .launch [3] [] [], .none), (2, .write 3 0 [9], .none)]) (fun st => cap st.S st.L.reg 2 0 = some .modify ∧ st.V 0 = some 9) :=
  ⟨told (by decide +kernel), played (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Scripts
