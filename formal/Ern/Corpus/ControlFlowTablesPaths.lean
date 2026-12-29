import Ern.Corpus.ControlFlowTables

/-!
# Control flow corpus: the execution of the table of closures (test module)

The program of `ControlFlowTables`, on both machines: the index 0 selects `direct` with the first environment, and the index 1 selects `adapted` with the second one.

* `setup` to `cleanup`: the operations of the successive parts; `table_runs`: the whole execution;
* `direct_traces`, `adapted_traces`: the effects of each body, which the public contract does not specify;
* `table_selects`: each target is entered under the same precondition, with its association.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Tables

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The execution, in parts -/

/-- The contents are established, and both environments are built. -/
def setup : List Event := [.enter [] 21, .write 0 0 [5], .write 1 1 [20], .write 2 2 [3], .write 3 3 [0], .write 4 4 [1], .write 5 5 [0], .write 9 19 [31], .write 10 20 [32], .derive 0 0 .observe, .read 4 4, .release 11, .derive 0 0 .modify, .install 12 7,
  .write 6 8 [1], .derive 1 1 .observe, .read 5 5, .release 13, .derive 1 1 .modify, .install 14 10, .write 7 11 [0], .read 9 19, .derive 6 6 .observe]

/-- The table is filled; the index 0 is read and checked; the entry gives the code 31 and the access to the first environment; both operands are prepared. -/
def firstCall : List Event := [.read 10 20, .derive 7 9 .observe, .release 15, .release 16, .derive 6 6 .modify, .derive 7 9 .modify, .write 8 14 [31], .install 17 15, .write 8 17 [32], .install 18 18, .read 3 3, .read 8 14, .read 8 15, .derive 17 6 .observe,
  .derive 2 2 .observe, .release 19, .release 20, .derive 17 6 .modify, .derive 2 2 .modify]

/-- `direct` adds the private part of the environment to the first counter, and writes 7 in the trace. -/
def firstReturn : List Event := [.enter [21, 22] 1, .write 23 21 [0], .read 21 7, .read 21 8, .read 12 0, .write 12 0 [6], .write 22 2 [7], .exit]

/-- The index becomes 1, which is read and checked; the entry gives the code 32 and the access to the second environment. -/
def secondCall : List Event := [.write 3 3 [1], .read 3 3, .read 8 17, .read 8 18, .derive 18 9 .observe, .derive 2 2 .observe, .release 24, .release 25, .derive 18 9 .modify, .derive 2 2 .modify]

/-- `adapted` calls `add` on the second counter, and writes 8 in the trace. -/
def secondReturn : List Event := [.enter [26, 27] 1, .write 28 22 [0], .read 26 10, .read 26 11, .derive 14 1 .observe, .release 29, .derive 14 1 .modify, .enter [30] 2, .write 31 23 [0], .write 32 24 [1], .read 30 1, .read 32 24, .write 30 1 [21], .exit, .write 27 2 [8], .exit]

/-- The accesses end; the owners read the counters. -/
def cleanup : List Event := [.read 8 18, .release 18, .read 8 15, .release 17, .read 7 10, .release 14, .read 6 7, .release 12, .read 0 0, .read 1 1, .exit]

theorem setup_traced (m : Mach) : Traced program m (setup) (stepped program 100 program.init) := Traced.start.next 100 (by decide +kernel)

theorem firstCall_traced (m : Mach) : Traced program m (setup ++ firstCall) (stepped program 184 program.init) := (setup_traced m).next 84 (by decide +kernel)

theorem firstReturn_traced (m : Mach) : Traced program m (setup ++ firstCall ++ firstReturn) (stepped program 219 program.init) := (firstCall_traced m).next 35 (by decide +kernel)

theorem secondCall_traced (m : Mach) : Traced program m (setup ++ firstCall ++ firstReturn ++ secondCall) (stepped program 270 program.init) := (firstReturn_traced m).next 51 (by decide +kernel)

theorem secondReturn_traced (m : Mach) : Traced program m (setup ++ firstCall ++ firstReturn ++ secondCall ++ secondReturn) (stepped program 338 program.init) := (secondCall_traced m).next 68 (by decide +kernel)

/-- **Both selections, one after the other** (B6.12; B6.14.1): each index is read in memory and checked, and each entry gives a function and the environment that has been built for it. Each counter is incremented once. The targets are those of `table_selects`. -/
theorem table_runs (m : Mach) : Walked program m (setup ++ firstCall ++ firstReturn ++ secondCall ++ secondReturn ++ cleanup) fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 44 = some (.data [6]) ∧ seenAt σ 45 = some (.data [21]) := (secondReturn_traced m).last 31 (by decide +kernel)

/-- `direct` leaves 7 in the trace, and the second counter as it was. -/
theorem direct_traces (m : Mach) : Walked program m (setup ++ firstCall ++ firstReturn) fun σ => (σ.st.V 0, σ.st.V 1, σ.st.V 2) = (some 6, some 20, some 7) := (firstReturn_traced m).walked (by decide +kernel)

/-- `adapted` leaves 8 there. -/
theorem adapted_traces (m : Mach) : Walked program m (setup ++ firstCall ++ firstReturn ++ secondCall ++ secondReturn) fun σ => (σ.st.V 0, σ.st.V 1, σ.st.V 2) = (some 6, some 21, some 8) := (secondCall_traced m).last 68 (by decide +kernel)

/-! ## The entries -/

/-- **Each target is selected and entered under the same public contract** (B6.12.4; B6.14.1): the first site enters `direct` when the counters contain 5 and 20, and the second one `adapted` when they contain 6 and 20; the precondition of the contract holds at both. -/
theorem table_selects (m : Mach) : Entered program m stepping (fun st => (st.V 0, st.V 1) = (some 5, some 20)) ∧ Entered program m stepping (fun st => (st.V 0, st.V 1) = (some 6, some 20)) :=
  ⟨(firstCall_traced m).entered (table_accepted m) (f := 31) rfl (by decide +kernel), (secondCall_traced m).entered (table_accepted m) (f := 32) rfl (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Tables
