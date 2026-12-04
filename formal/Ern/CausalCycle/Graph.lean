import Ern.ConcurrencyModel.EventWitnesses
import Ern.ConcurrencyModel.EventFinitePast

/-!
# A cycle of `po ∪ sw ∪ rf` on an `EventConsistent` graph (C28, C31, C32.2, C33, C34)

The graph `CC` and its twin `CCt`, in the format of the witness graphs of `EventWitnesses`
(`lg`, `ini`, `rd`, `wr`, `sy`). Each verdict is computed on the definitions of the reference
(`EventGraph`, `EventFinitePast`) by evaluation (`decide +kernel`, through `EventDecide`). A witness
establishes the non-vacuity of a conjunction; it replaces no general proof.

Events of `CC`, numbered in the order given; `po` is that order within each context (C28):

* `c0`: `0` initial write of `x`, `1` initial write of `y`, `2` `spawn(c1)`, `3` `spawn(c3)`;
* `c1`: `4` `start(c1)`, `5` `R_rlx(x) = 42`, `6` `spawn(c2)`;
* `c2`: `7` `start(c2)`, `8` `W_rlx(y, 42)`;
* `c3`: `9` `start(c3)`, `10` `R_rlx(y) = 42`, `11` `spawn(c4)`;
* `c4`: `12` `start(c4)`, `13` `W_rlx(x, 42)`.

`rf`: `13 → 5`, `8 → 10`. `mo`: `0 → 13`, `1 → 8`. Units: `x = 0`, `y = 1`.
-/

namespace Ern.CausalCycle

open Relation
open Ern.ConcurrencyModel.Events
open Ern.ConcurrencyModel.Events.Witness

/-! ## Proof devices: deciding `po ∪ sw ∪ rf` on an enumerated graph -/

section Decide

variable {E C U V S : Type} (G : Graph E C U V S) [DecidableEq U] [Enum E] [DecidableEq E]
  [DecidableEq C] [DecidableEq V] [DecidableRel G.po] [DecidableRel G.rf] [DecidableRel G.mo]

/-- `po ∪ sw ∪ rf` (C34, `Graph.PoSwRf`) is decidable on an enumerated graph. A proof device, not
a rule. -/
instance decPoSwRf : DecidableRel G.PoSwRf := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Acyclicity of `po ∪ sw ∪ rf` (C34, `Graph.PoSwRf`, `Acyclic`) is decidable on an enumerated
graph. A proof device, not a rule. -/
instance decAcyclicPoSwRf : Decidable (Acyclic G.PoSwRf) := by unfold Acyclic; infer_instance

end Decide

/-! ## The graph `CC` -/

/-- The graph `CC` (C28, C31, C32.2): the reads of `c1` and `c3` read by `rf` the writes of the
contexts `c4` and `c2`, which `c3` and `c1` create after their reads. -/
def CC : ListGraph 14 (Fin 5) (Fin 2) Nat Unit := lg 14
  [ini 0 0, ini 0 1, sy 0 (.spawn 1), sy 0 (.spawn 3),
   sy 1 (.start 1), rd 1 0 .relaxed 42, sy 1 (.spawn 2),
   sy 2 (.start 2), wr 2 1 .relaxed 42,
   sy 3 (.start 3), rd 3 1 .relaxed 42, sy 3 (.spawn 4),
   sy 4 (.start 4), wr 4 0 .relaxed 42]
  [(13, 5), (8, 10)] [(0, 13), (1, 8)]

/-- **`CC`** (C34): the seven conjuncts of `EventConsistent` hold; for conjunct 6, C28. -/
theorem cc_consistent : CC.toGraph.EventConsistent := by decide +kernel

/-- **`CC`** (C34, finite causal past): the graph is finite. -/
theorem cc_finitePast : CC.toGraph.FiniteCausalPast :=
  CC.toGraph.finiteCausalPast_of_finite ⟨Enum.elems, Enum.complete⟩

/-- **`CC`** (C30, C33): no pair of events is in a race. -/
theorem cc_noRace : ∀ a b, ¬ CC.toGraph.Race a b := by decide +kernel

/-- **`CC`** (C28, C31, C32.2): the eight edges of the cycle, `po`, `sw` (context creation) and
`rf`. -/
theorem cc_edges : CC.toGraph.po 5 6 ∧ CC.toGraph.SW 6 7 ∧ CC.toGraph.po 7 8 ∧
    CC.toGraph.rf 8 10 ∧ CC.toGraph.po 10 11 ∧ CC.toGraph.SW 11 12 ∧ CC.toGraph.po 12 13 ∧
    CC.toGraph.rf 13 5 := by decide +kernel

/-- **`CC`** (C34, `Graph.PoSwRf`): the edges of `cc_edges` form a cycle of `po ∪ sw ∪ rf` through
the read of `x`. -/
theorem cc_cycle : Relation.TransGen CC.toGraph.PoSwRf 5 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-- **`CC`** (C34, `Graph.PoSwRf`, `Acyclic`): `po ∪ sw ∪ rf` is not acyclic. -/
theorem cc_not_acyclic : ¬ Acyclic CC.toGraph.PoSwRf := fun h => h 5 cc_cycle

/-! ## The twin `CCt` -/

/-- The twin `CCt` (C28, C31, C32.2): the events of `CC`, each read reading by `rf` the initial
write of its unit, every value `0`. -/
def CCt : ListGraph 14 (Fin 5) (Fin 2) Nat Unit := lg 14
  [ini 0 0, ini 0 1, sy 0 (.spawn 1), sy 0 (.spawn 3),
   sy 1 (.start 1), rd 1 0 .relaxed 0, sy 1 (.spawn 2),
   sy 2 (.start 2), wr 2 1 .relaxed 0,
   sy 3 (.start 3), rd 3 1 .relaxed 0, sy 3 (.spawn 4),
   sy 4 (.start 4), wr 4 0 .relaxed 0]
  [(0, 5), (1, 10)] [(0, 13), (1, 8)]

/-- **`CCt`** (C34): the seven conjuncts of `EventConsistent` hold. -/
theorem cct_consistent : CCt.toGraph.EventConsistent := by decide +kernel

/-- **`CCt`** (C30, C33): no pair of events is in a race. -/
theorem cct_noRace : ∀ a b, ¬ CCt.toGraph.Race a b := by decide +kernel

/-- **`CCt`** (C28, C31, C32.2; C34, `Graph.PoSwRf`, `Acyclic`): `po ∪ sw ∪ rf` is acyclic. -/
theorem cct_acyclic : Acyclic CCt.toGraph.PoSwRf := by decide +kernel

end Ern.CausalCycle
