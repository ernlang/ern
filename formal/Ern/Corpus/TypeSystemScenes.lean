import Ern.Corpus.ControlFlowScenes

/-!
# Type system corpus: short names for the scenes (test module)

The operations of the programs of `Ern.Corpus.TypeSystemUnits` and the following modules, on the scene of `Ern.Corpus.ControlFlowScenes`: the contracts `Θk`, the provider 0, the slot 1, the device 2, and places from 3 on. The first operations of each run are those of the entry.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- O10 of `v`, O9 to the name `x`, O12, O4, O1 to the name `x`, O3, O8 and O5, on named places. -/
abbrev sets (p v : Nat) : PlanK := once (.write (.var p) (datum v))
abbrev reads (p x : Nat) : PlanK := once (.readV (.var p)) (some x)
abbrev ends (p : Nat) : PlanK := once (.endV (.var p))
abbrev moves (p q : Nat) : PlanK := once (.transfer (.var p) (.var q))
abbrev takes (p : Nat) (m : Mode) (x : Nat) : PlanK := once (.derive (.var p) m) (some x)
abbrev drops (x : Nat) : PlanK := once (.release (.var x))
abbrev stores (x p : Nat) : PlanK := once (.install (.var x) (.var p))
abbrev anchors (q x : Nat) : PlanK := once (.depend (.var q) (.var x))

/-- The element `i` of what `p` designates, and what the pointer field `p` designates at the shape `s`: both to the name `x`. -/
abbrev part (p i x : Nat) : PlanK := once (.pure (.field i) [.var p]) (some x)
abbrev follows (p : Nat) (s : UnitShape) (x : Nat) : PlanK := once (.follow (.var p) s) (some x)

/-- A scope with a unit of the shape `s`, whose provider is 0 and whose owner is the slot 1, which stays `Uninit`. -/
def inUnit (s : UnitShape) (ns : List (Nat × Nat)) (l : List PlanK) : PlanK := .scope { id := 9, unit := some ⟨.var 0, .var 1, s, ns⟩, names := ns.map (·.1) } (steps l)

/-- The entry has ended, in its own frame, with no open call. -/
abbrev Done (σ : Config (Ctl Θk Empty)) : Prop := standing σ = some (.completed, [0], 0)

end Ern.Corpus.TypeSystem.Scenes
