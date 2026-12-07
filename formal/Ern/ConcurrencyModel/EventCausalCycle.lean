import Ern.ConcurrencyModel.EventWitnesses
import Ern.ConcurrencyModel.EventFinitePast

/-!
# Witness CC: a cycle of `po ∪ sw ∪ rf` through context creation (C28, C31, C32.2, C34)

The graph `CC` and its twin `CCt`, in the format of the witness graphs of `EventWitnesses`
(`lg`, `ini`, `rd`, `wr`, `sy`). Each verdict is computed on the definitions of C34 by evaluation
(`decide +kernel`, through `EventDecide`). A witness establishes the non-vacuity of a conjunction;
it replaces no general proof.

Events of `CC`, numbered in the order given; `po` is that order within each context (C28):

* `c0`: `0` initial write of `x`, `1` initial write of `y`, `2` `spawn(c1)`, `3` `spawn(c3)`;
* `c1`: `4` `start(c1)`, `5` `R_rlx(x) = 42`, `6` `spawn(c2)`;
* `c2`: `7` `start(c2)`, `8` `W_rlx(y, 42)`;
* `c3`: `9` `start(c3)`, `10` `R_rlx(y) = 42`, `11` `spawn(c4)`;
* `c4`: `12` `start(c4)`, `13` `W_rlx(x, 42)`.

`rf`: `13 → 5`, `8 → 10`. `mo`: `0 → 13`, `1 → 8`. Units: `x = 0`, `y = 1`. The cycle goes through
the two `spawn` to `start` edges of `sw` (C32.2).
-/

namespace Ern.ConcurrencyModel.Events

namespace Witness

open Relation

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

/-- **`CC`** (C34.6): rejected by conjunct 6 alone. -/
theorem cc_verdict : Verdict CC.toGraph true true true true true false true := by decide +kernel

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

/-- **`CC`** (C34.6, `Graph.PoSwRf`): the edges of `cc_edges` form a cycle of `po ∪ sw ∪ rf`
through the read of `x`. -/
theorem cc_cycle : TransGen CC.toGraph.PoSwRf 5 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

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

/-- **Twin of `CC`** (C34): the seven conjuncts of `EventConsistent` hold. -/
theorem cct_consistent : CCt.toGraph.EventConsistent := by decide +kernel

/-- **Twin of `CC`** (C30, C33): no pair of events is in a race. -/
theorem cct_noRace : ∀ a b, ¬ CCt.toGraph.Race a b := by decide +kernel

end Witness

end Ern.ConcurrencyModel.Events
