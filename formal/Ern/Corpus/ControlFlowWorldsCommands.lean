import Ern.Corpus.ControlFlowWorlds

/-!
# Control flow corpus: the commands of the entry on a world (test module)

C-ECS (D.8.3, point 3): the entry applies the commands of the three logs, one after the other, without any task. The entity 0 is resolved again before each one: its generation, then its location.

* `commands_resolved`: a migration, then an end that finds the entity in its new row, then a command that is stale;
* `commands_cut`: a cut inside the migration: the commands in place are several operations, and a contract that needs the whole set at once does not hold here;
* `commands_reused`: the row and the entity are used again between two commands; the commands that have the old generation leave the new entity as it is;
* `commands_careless`: the end with the location that has been read before the migration: each request is legal, and the wrong row is lost. Neither S1 nor S3 refuses it: the resolution is a duty of the protocol of the world.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Worlds

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Doubled

/-- The world after the batch, with the commands `k₀`, `k₁` and `k₂` in the logs. -/
def filled (k₀ k₁ k₂ : Nat) : Work := [(40, 1), (41, 2), (42, 3), (43, 4), (32, 5), (15, k₀), (16, k₁), (17, k₂)].map fun e => once (.write (.var e.1) (datum e.2))

/-- The three commands of the logs, as in `rows`. -/
def structural (k₀ k₁ k₂ : Nat) : Program (Θo Φ₀) Empty := world [] (filled k₀ k₁ k₂ ++ repair 0 ++ repair 1 ++ repair 2 ++ [commands [0, 1, 2] [0, 1, 2]])

/-- After the first command, an end, a new entity takes the identity 0 and the first row, with the value 7. -/
def reused : Program (Θo Φ₀) Empty := world [] (filled 2 2 1 ++ [apply 0, once (.write (.var 40) (datum 7)), apply 1, apply 2])

/-- The location is read once, before the two commands. -/
def careless : Program (Θo Φ₀) Empty := world [] (filled 1 2 1 ++ [once (.readV (.var 8)) (some 350), apply 0, once (.pure (.at 12) [.var 2, .var 350]) (some 351), once (.write (.var 351) (datum 0))])

/-- What the entry does before the commands: the initial world, then the column and the logs. -/
def before (k₀ k₁ k₂ : Nat) : List (Nat × Stride) := opening₆.take 22 ++ [(0, .did (.write 1 9 [1])), (0, .did (.write 1 10 [2])), (0, .did (.write 1 12 [3])), (0, .did (.write 1 13 [4])), (0, .did (.write 1 14 [5])), (0, .did (.write 2 21 [k₀])), (0, .did (.write 3 24 [k₁])), (0, .did (.write 4 27 [k₂]))]

/-- **Three commands on one entity**, seen by the tasks in the first row with the generation 0. The first one moves it to `Q`. The second one resolves it again, finds it there, and ends it: the row of `Q` is 0 and can be used again, the first row of `P` has not been touched, and the generation is 1. The third one is stale: it reads the generation and does nothing. -/
theorem commands_resolved (m : Mach) : Strolled (structural 1 2 1) m (before 1 2 1 ++ [(0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.read 2 21)), (0, .did (.read 6 29)), (0, .did (.read 5 28)), (0, .did (.read 1 9)), (0, .did (.write 1 15 [1])), (0, .did (.write 5 28 [8])), (0, .did (.read 3 24)), (0, .did (.read 6 29)), (0, .did (.read 5 28)), (0, .did (.write 1 15 [0])), (0, .did (.write 6 29 [1])), (0, .did (.read 4 27)), (0, .did (.read 6 29))]) fun σ => seen₆ σ = ([some 1, some 2, some 3, some 4, some 5], [some 0], [some 0, some 0], [some 8, some 1]) :=
  roamed [(0, 179, 0)] (by decide +kernel)

/-- **A cut inside the first command**: the row has been copied, and the location still gives the first one. Nothing says that a set of commands in place is one step. -/
theorem commands_cut (m : Mach) : Strolled (structural 1 2 1) m (before 1 2 1 ++ [(0, .did (.read 2 21)), (0, .did (.read 3 24)), (0, .did (.read 4 27)), (0, .did (.read 2 21)), (0, .did (.read 6 29)), (0, .did (.read 5 28)), (0, .did (.read 1 9)), (0, .did (.write 1 15 [1]))]) fun σ => seen₆ σ = ([some 1, some 2, some 3, some 4, some 5], [some 1], [some 0, some 0], [some 2, some 0]) :=
  roamed [(0, 140, 0)] (by decide +kernel)

/-- **The row and the identity are used again** with the generation 1: the two commands that the tasks have recorded for the generation 0 are left out, and the new entity keeps its value 7. -/
theorem commands_reused (m : Mach) : Strolled reused m (before 2 2 1 ++ [(0, .did (.read 2 21)), (0, .did (.read 6 29)), (0, .did (.read 5 28)), (0, .did (.write 1 9 [0])), (0, .did (.write 6 29 [1])), (0, .did (.write 1 9 [7])), (0, .did (.read 3 24)), (0, .did (.read 6 29)), (0, .did (.read 4 27)), (0, .did (.read 6 29))]) fun σ => seen₆ σ = ([some 7, some 2, some 3, some 4, some 5], [some 0], [some 0, some 0], [some 2, some 1]) :=
  roamed [(0, 140, 0)] (by decide +kernel)

/-- **A location that is not read again**: the entity is in `Q`, where its value stays, and the first row of `P` is lost, which is not its row any more. Each request of this execution is legal. -/
theorem commands_careless (m : Mach) : Strolled careless m (before 1 2 1 ++ [(0, .did (.read 5 28)), (0, .did (.read 2 21)), (0, .did (.read 6 29)), (0, .did (.read 5 28)), (0, .did (.read 1 9)), (0, .did (.write 1 15 [1])), (0, .did (.write 5 28 [8])), (0, .did (.write 1 9 [0]))]) fun σ => seen₆ σ = ([some 0, some 2, some 3, some 4, some 5], [some 1], [some 0, some 0], [some 8, some 0]) :=
  roamed [(0, 129, 0)] (by decide +kernel)

end Ern.Corpus.ControlFlow.Worlds
