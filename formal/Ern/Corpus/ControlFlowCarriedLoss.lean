import Ern.ConcurrencyModel.EventWitnesses
import Ern.Corpus.ControlFlowScripted

/-!
# Control flow corpus: what a publication carries (test module)

HC-06 and HC-07 of C.1; B7.26–29; S2 C31–C34, C40, C43–C49. Graphs of events, with the child 1 that writes the data `x` and loses its right on it, and the parent 0 that reads a flag, then `x`. The verdicts are on these graphs, and none is an acceptance of a program: that a program makes them, with its source of each value, is another question.

* `losing`: on the machine, the right of the child on `x` excludes the read of the parent up to its O3, and no more after it: this O3 is the last loss of C45;
* HC-06: `published_early`: the publication comes before the loss, and carries the write only; `published_late`: it comes after the loss, and carries both; `published_relaxed`: with a relaxed load, neither is carried, and the two accesses are a race;
* HC-07: `overwritten`: a plain relaxed store of a third context with the same value breaks the release sequence; `republished`: its release has no incoming order, and carries nothing of the child; `extended`: a relaxed read-modify-write that reads the publication continues the sequence, and both are carried; `crossed_units`: no `rf` goes from one unit to another.

The incoming order of a recovery is an obligation of its own: `recovery_unordered` and `recovery_ordered`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Rows

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ConcurrencyModel.Events.Witness Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Scripted

variable {k u : Nat}

/-- A plain write and a plain read of `x`, on bytes that no unit has. -/
def pw (c : Fin (k + 1)) : Ev k u := ⟨c, ⟨0, 0⟩, .marks (some (.plain ⟨100, 1⟩ .write)) none⟩
def pr (c : Fin (k + 1)) : Ev k u := ⟨c, ⟨0, 0⟩, .marks (some (.plain ⟨100, 1⟩ .read)) none⟩

/-! ## The loss on the machine -/

/-- `x`, the place 0, and the flag, the place 1, of the class `Atomic`. The child 1 has the right 2 on `x`, and the observation 3 of the flag; it writes `x`, and publishes. -/
def publishing : List (Deed [1] (fun _ _ _ => True) dueF) := [(0, .bootEnter [] [Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [0], .none), (0, .derive 0 0 .modify, .none), (0, .derive 1 1 .observe, .none), (0, .launch [2, 3] [] [], .none), (1, .write 2 0 [7], .none), (1, .store 3 1 (some .release) [1], .none)]

/-- **The last loss that the read of the parent needs** (S2 C43, C45): after the publication the child still has `Modify` on `x`, and the parent cannot read; the O3 of this right takes the capability away, and the read is legal then. The value 1 of the flag says nothing of it. -/
theorem losing : Did (publishing ++ [(0, .observe 1 1 .acquire, .val 1)]) (fun st => cap st.S st.L.reg 1 0 = some .modify ∧ ¬ Read3Pre (st.S.view 0) 0 (region st.S 0)) ∧
    Did (publishing ++ [(0, .observe 1 1 .acquire, .val 1), (1, .release 2, .none)]) (fun st => cap st.S st.L.reg 1 0 = none ∧ Read3Pre (st.S.view 0) 0 (region st.S 0)) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## HC-06 -/

/-- 0: the flag at 0; 1: `spawn`; 2: `start`; 3: the write `w`; 4, 5: what `e` and `e'` are; 6: the load of the flag by the parent, of order `o`, which reads the store `p`; 7: its read `r` of `x`. -/
def handed (e e' : Ev 1 1) (p : Fin 8) (o : MemOrder) : ListGraph 8 (Fin 2) (Fin 1) Nat Unit := Witness.lg 8 [Witness.ini 0 0, Witness.sy 0 (.spawn 1), Witness.sy 1 (.start 1), pw 1, e, e', Witness.rd 0 0 o 1, pr 0] [(p, 6)] [(0, p)]

/-- **HC-06, 06a** (S2 C32, C46): `w`, then the publication 4, then the loss 5. The parent reads the publication: `w` comes before `r`, and the loss does not. The condition of C46 fails, though the pair is no race. -/
theorem published_early : let G := (handed (Witness.wr 1 0 .release 1) (Witness.mk 1) 4 .acquire).toGraph
    G.EventConsistent ∧ G.HB 3 7 ∧ ¬ G.HB 5 7 ∧ ¬ G.Race 3 7 := by decide +kernel

/-- **HC-06, 06b**: `w`, the loss 4, then the publication 5, with the same source for the load: both come before `r`. -/
theorem published_late : let G := (handed (Witness.mk 1) (Witness.wr 1 0 .release 1) 5 .acquire).toGraph
    G.EventConsistent ∧ G.HB 3 7 ∧ G.HB 4 7 ∧ ∀ a b, ¬ G.Race a b := by decide +kernel

/-- **HC-06, 06c**: with a relaxed load neither comes before `r`, and `w` and `r` are a race. -/
theorem published_relaxed : let G := (handed (Witness.mk 1) (Witness.wr 1 0 .release 1) 5 .relaxed).toGraph
    G.EventConsistent ∧ ¬ G.HB 3 7 ∧ ¬ G.HB 4 7 ∧ G.Race 3 7 := by decide +kernel

/-! ## HC-07 -/

/-- 0: the flag at 0; 1, 2: the two `spawn`; 3: `start` of the child; 4: `w`; 5: its loss; 6: its publication; 7: `start` of the third context; 8: what `e` is; 9: the acquire load of the parent, which reads 8; 10: `r`. -/
def relayed₃ (e : Ev 2 1) (rf : List (Fin 11 × Fin 11)) : ListGraph 11 (Fin 3) (Fin 1) Nat Unit := Witness.lg 11 [Witness.ini 0 0, Witness.sy 0 (.spawn 1), Witness.sy 0 (.spawn 2), Witness.sy 1 (.start 1), pw 1, Witness.mk 1, Witness.wr 1 0 .release 1, Witness.sy 2 (.start 2), e, Witness.rd 0 0 .acquire 1, pr 0] ((8, 9) :: rf) [(0, 6), (6, 8), (0, 8)]

/-- **HC-07**: a plain relaxed store of the same value by another context (S2 C32, C48): it is no member of the release sequence, the load reads it, and nothing of the child comes before `r`. -/
theorem overwritten : let G := (relayed₃ (Witness.wr 2 0 .relaxed 1) []).toGraph
    G.EventConsistent ∧ ¬ G.RSMember 0 6 8 ∧ ¬ G.HB 4 10 ∧ ¬ G.HB 5 10 ∧ G.Race 4 10 := by decide +kernel

/-- **HC-07**: the same with a release: the load synchronizes with it, and it brings only what came before it, which has nothing of the child. -/
theorem republished : let G := (relayed₃ (Witness.wr 2 0 .release 1) []).toGraph
    G.EventConsistent ∧ G.SW 8 9 ∧ G.HB 8 10 ∧ ¬ G.HB 6 8 ∧ ¬ G.HB 4 10 ∧ ¬ G.HB 5 10 ∧ G.Race 4 10 := by decide +kernel

/-- **HC-07, the twin** (S2 C31, C32, C34.3): a relaxed read-modify-write of the same unit that reads the publication, its immediate predecessor in `mo`. It continues the sequence: the load synchronizes with the publication of the child, and the write and the loss come before `r`. -/
theorem extended : let G := (relayed₃ (Witness.up 2 0 .relaxed 1 1) [(6, 8)]).toGraph
    G.EventConsistent ∧ G.RSMember 0 6 8 ∧ G.SW 6 9 ∧ G.HB 4 10 ∧ G.HB 5 10 ∧ ∀ a b, ¬ G.Race a b := by decide +kernel

/-- **HC-07, the unit** (S2 C31, C34.1; D.8.2): an association that has moved to another unit gives no `rf` between the two units. -/
theorem crossed_units : ¬ (Witness.lg (k := 1) (u := 2) 6 [Witness.ini 0 0, Witness.ini 0 1, Witness.sy 0 (.spawn 1), Witness.sy 1 (.start 1), Witness.wr 1 0 .release 1, Witness.rd 0 1 .acquire 1] [(4, 5)] [(0, 4)]).toGraph.RfWF := by decide +kernel

/-! ## HC-08 -/

/-- **HC-08, the source and the edge of a failed comparison** (B7.22; S2 C32, C37, C40): after the publication of the child, a comparison of relaxed success and `acquire` failure expects 0 and reads 1: the flag keeps its value, and its only event on it is a load of the order of the failure. So it is the load of `published_late`, whose source is the publication and which synchronizes with it. -/
theorem failed_comparison : Did (publishing ++ [(0, .cas 1 1 .relaxed .acquire true 0 2, .cas 1 false)]) (fun _ => True) ∧ Did (publishing ++ [(0, .cas 1 1 .relaxed .acquire true 0 2, .cas 1 false), (0, .observe 1 1 .acquire, .val 1)]) (fun _ => True) ∧
    (∀ s s' : Shared, unitOf (region s.S 1) = some 1 → (reference (capΘ [1] (fun _ _ _ => True) dueF)).events (.done 0 (.cas 1 1 .relaxed .acquire true 0 2) (.cas 1 false) s s') = [(0, .load 1 .acquire 1)]) ∧
    let G := (handed (Witness.mk 1) (Witness.wr 1 0 .release 1) 5 .acquire).toGraph; G.SW 5 6 ∧ G.HB 4 7 :=
  ⟨did (by decide +kernel), did (by decide +kernel), fun s s' h => by simp [Realization.events, Realization.beat, h, Beat.all, Demand.fresh], by decide +kernel⟩
end Ern.Corpus.ControlFlow.Rows
