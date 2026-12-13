import Ern.Corpus.MM2H

/-!
# Corpus DN001: memory machine cases (test module)

Test cases of corpus DN001, fixed by the task material, run on the relations of
`Ern.MemoryModel.Machine` (`specs/ERN_Memory_Model_Specification_v0.1.md`, Parts II–III). This is
a test module: no model module imports it.

Each case gives a state reached from the empty state, an admissible initial state (§9 ¶9), by an
execution of `ok` steps (`Exec`, §20.3), and the outcome of the read relation `ReadStep` at that
state (§20.1), decided by `decide` through the interpreter `read` and `read_sound` (§20.3). Each
docstring gives the identifier, the expected verdict with its source ("task material" and the
clause), the obtained verdict, the class (`N2`, memory machine) and the positive twin of each
`ub`. The run builders and the corpus context `ctxR`, `ctxW` are those of `Ern.Corpus.MM2H`.
-/

namespace Ern.Corpus.DN001Machine

open Ern.MemoryModel.Machine Ern.Corpus.MM2H

/-! ## T1 — two placements under an address-sensitive read obligation -/

/-- Read obligations of T1, a test instance of `ReadObl` (§15.6, §20.3): decidable part "the
address is a multiple of 4", static part `True`. -/
def ob4 : ReadObl Unit :=
  { dec := fun _ ac _ => ac.addr % 4 = 0, stat := fun _ _ _ => True,
    decInst := fun _ ac _ => inferInstanceAs (Decidable (ac.addr % 4 = 0)) }

/-- Executions of T1 from the empty state (§9 ¶9, §20.3): compatibility is equality of the
presented authority with the recorded token (§17), read obligations `ob4`, write obligations the
corpus context `ctxW`. -/
abbrev Run4 (ops : List (Op Unit)) (s : State) : Prop :=
  Exec (· = ·) ob4.toSpec ctxW ops State.empty s

/-- The operations of T1 with base `b`: creation of the allocation `0` in space `0` at base `b`,
size 4, alignment 1 (§9 ¶11), then a write of `Witness.w₀` over its 4 bytes (§16). -/
abbrev t1Ops (b : Nat) : List (Op Unit) :=
  [.alloc 0 b 4 1 none, .write ⟨b, 0, 4, .write⟩ () Witness.w₀]

/-- The state of T1 with base `b`, reached by `t1Ops b` (§9 ¶11, §16 ¶2). -/
abbrev t1 (b : Nat) : State := (State.empty.alloc 0 b 4 1 none).write ⟨b, 0, 4, .write⟩ Witness.w₀

/-- The typed read of the 4 bytes at base `b` (§12, §15). -/
def rd4 (b : Nat) : Access := ⟨b, 0, 4, .read⟩

/-- **T1** (class N2). Two executions from the empty state, in the same context: creation of 4
bytes, alignment 1, at base 4 in one and base 5 in the other; a write of the 4 bytes; a typed read
of the 4 bytes under the read obligation `ob4` ("address multiple of 4"). Expected (task material,
§9 ¶11, §15.6, §20.1, §20.3): the creations and writes `ok`, both states admissible; the read `ok`
at base 4, `ub` at base 5; base 4 is the positive twin of base 5. Obtained: the same. Both
executions are `Exec` from the empty state and their states `Admissible` (§9 ¶9); at base 4 the
read is `ok` with the written bytes; at base 5 it is `ub`, and the only failing condition is the
decidable part of the obligation (§15.6): the kernel conditions `CanRead` hold (§15.1–§15.3,
§15.5) and the static part is `True`. The write before the read is needed for §15.3. -/
theorem T1 :
    Run4 (t1Ops 4) (t1 4) ∧ Admissible (t1 4) ∧ Run4 (t1Ops 5) (t1 5) ∧ Admissible (t1 5) ∧
    ReadStep ob4.toSpec (rd4 4) () (t1 4) (.ok (writtenBytes Witness.w₀ 0 4)) ∧
    ReadStep ob4.toSpec (rd4 5) () (t1 5) .ub ∧
    CanRead (t1 5) (rd4 5) ∧ ¬ ob4.dec (t1 5) (rd4 5) () :=
  have h4 : Run4 (t1Ops 4) (t1 4) := run_write (run_alloc (.nil _) (by decide)) (by decide)
    (by decide) trivial
  have h5 : Run4 (t1Ops 5) (t1 5) := run_write (run_alloc (.nil _) (by decide)) (by decide)
    (by decide) trivial
  ⟨h4, h4.admissible admissible_empty, h5, h5.admissible admissible_empty,
    read_sound (hs := trivial) (by decide), read_sound (hs := trivial) (by decide), by decide,
    by decide⟩

/-! ## S84 — partial initialization -/

/-- The allocation `a8` of `Ern.Corpus.MM2H` (`[96, 104)`) after a write of `Witness.w₀` over its
first half `[96, 100)` (§16 ¶2). -/
abbrev s84 : State := a8.write ⟨96, 0, 4, .write⟩ Witness.w₀

/-- **S84** (class N2). Creation of 8 bytes; a write of the first half; a read of the second half.
Expected (task material, §84, §15.3, §16 ¶5): `ub`. Obtained: `ub`; §15.3 fails, the bytes
`[100, 104)` (offsets 4 to 7) are not initialized. Twin, the read of the first half: `ok` with the
written bytes (§16 ¶5). The obligations are the corpus context `ctxR`, `ctxW` (both parts
`True`). -/
theorem S84 :
    Run [.alloc 0 96 8 8 (some 7), .write ⟨96, 0, 4, .write⟩ () Witness.w₀] s84 ∧
    ReadStep ctxR ⟨100, 0, 4, .read⟩ () s84 .ub ∧
    ¬ (∃ a, s84.allocs 0 = some a ∧ a.InitRange 4 4) ∧
    ReadStep ctxR ⟨96, 0, 4, .read⟩ () s84 (.ok (writtenBytes Witness.w₀ 0 4)) :=
  ⟨run_write run_a8 (by decide) trivial trivial, readStep_of (by decide), by decide,
    readStep_of (by decide)⟩

end Ern.Corpus.DN001Machine
