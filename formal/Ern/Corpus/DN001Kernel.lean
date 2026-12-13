import Ern.Corpus.Runner

/-!
# Corpus DN001: kernel and arena cases (test module)

Test cases of corpus DN001, fixed by the task material, replayed on the reference kernel and arena
of `specs/ERN_Memory_Model_Specification_v0.1.md` (§60–§78). This is a test
module: no model module imports it.

Each case is a run from `LState.init []` (§47) by the corpus runner (`Ern.Corpus.Runner`):
`RunsTo k [] os L` states that every step is `ok` and that `L` is library-reachable and its kernel
state reachable (§57). The verdict of the step under test is stated with the relation of its
operation (`TransferStep`, `EndUseStep`, `FreeStep`, `IssueD`, …) on the reached state, and the
state after the step by equalities or predicates on the effect, all decided by `decide`.

Each docstring gives the identifiers of the case, the expected verdict with its source ("task
material" and the clause), the obtained verdict, the class (`N3` kernel, `Lib` library instance)
and the positive twin of each rejection. For a rejection it names the failing fields of the
precondition; `X → Pre` with `¬ X` shows that `X` is the only failing field. Where the task
material leaves a detail open (mode or origin of an anchor, kind of storage of `buf`), the case
takes the simplest instance and its docstring says so. No case is corrected to pass.

Notations of the task material: `A` an arena of storage `sto` and authority `internal`; `R` a
region of a leaf `r` of `sto`; `d1`, `d2` destination leaves; `buf` a storage unrelated to the
arena, here a local leaf of the frame; `root(p)` the root authority of the place `p`.

Place and authority identities are list indices (§38): `enterFrame` appends the locals and one
root authority per root local; `alloc` appends the shape and one root authority; `derive` and
`split` append the derived authorities; `issue` appends one block authority; `reset` appends one
(released) authority.
-/

namespace Ern.Corpus.DN001Kernel

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus

/-! ## Test contracts, shapes and field helpers (§48, §63, §70, §72) -/

/-- The empty test contract (§48): nothing shared, pinned, externally done or deallocable. -/
abbrev K0 : K := KD.toK {}

/-- Test contract of Q3 and Q3r (§70.2, §80): place 3 deallocable by the authority 7. -/
abbrev KF : K := KD.toK { dealloc := [3], compat := [(3, 7)] }

/-- A root leaf of a local shape (§72, §71.1). -/
abbrev lf : Option Nat × Nat := (none, 0)

/-- A leaf part of the shape element `p` (§72, §71.1). -/
abbrev pt (p : Nat) : Option Nat × Nat := (some p, 0)

/-- §63.7: every moved held authority satisfies `AnchorOrderHeld` in the resulting state; the
field `anchorOrderHeld` of `TransferPre`. -/
def MovedHeldOrder (s : S3) (src dst : Nat) : Prop :=
  ∀ x ∈ List.range s.A.length, AnchorMoves s src x →
    ∀ q ∈ List.range s.P.length, (transferEff s src dst).Usable q →
      OptP ((transferEff s src dst).A[x]?) (fun y => y.active = true → y.holder = .place q →
        EffAnchorOK (transferEff s src dst) x ((transferEff s src dst).pframe q)) True

/-- Decidability of `MovedHeldOrder` (§63.7). -/
instance (s : S3) (src dst : Nat) : Decidable (MovedHeldOrder s src dst) := by
  unfold MovedHeldOrder; infer_instance

/-- §70.3, last sentence: no authority that the effect of `free(p)` makes inactive has an active
descendant that the effect does not make inactive; the field `keptDesc` of `FreePre`. -/
def FreeKeptDesc (s : S3) (p : Nat) : Prop :=
  ∀ a ∈ List.range s.A.length, ∀ j ∈ List.range s.A.length, s.Active a →
    ¬ (freeEff s p).Active a → a ∈ s.ancs j → ¬ (freeEff s p).Active j

/-- Decidability of `FreeKeptDesc` (§70.3). -/
instance (s : S3) (p : Nat) : Decidable (FreeKeptDesc s p) := by
  unfold FreeKeptDesc; infer_instance

/-! ## A2. Arenas (classes `Lib`) -/

/-- Run of T2 and F01 before the final read (§72, §67, §71, §76, §77, §62, §78): frame 1 with the
arena value 0, the provider 1, `d1` (2) and `d2` (3); `sto` (4, leaf `r` = 5) allocated for 0, its
root authority 4 the `internal` of the arena `A`; `issue(A, [5], d1)` gives the block `b1` (5);
`write3(b1, [5])`; `release(b1)`; `reset(A)` (the released derivation 6); `issue(A, [5], d2)`
gives the block `b2` (7). -/
def t2p : List Op := [.enter [] [lf, lf, lf, lf], .write 1 [1], .alloc 1 0 [lf, pt 4],
  .write 0 [0], .newArena 4 4, .issue 0 [5] 2, .write 5 [5], .release 5, .reset 0, .issue 0 [5] 3]

/-- State reached by `t2p` (§57). -/
def t2 : LState := final K0 [] t2p

/-- **T2, F01** (class Lib). `issue(A, R, d1)` gives `b1`, `write3(b1, R)`, `release(b1)`,
`reset(A)`, `issue(A, R, d2)` gives `b2`, `read3(b2, R)`. Expected (task material, §66, §77, §78,
§86): every step `ok`, the final read included, subject to §66.3. Obtained: every step `ok`
(`RunsTo`), and the read through `b2` is `ok` (§66). `b1` (5) is the released block of `d1`, `b2`
(7) the active block of `d2`, and the leaf 5 is `Init` since the write through `b1` (§86). `Read3Pre` does not represent the type
and storage contract of §66.3, so the reserve "subject to §66.3" is not checked by this case. No
rejection, no twin. -/
theorem T2 : RunsTo K0 [] t2p t2 ∧ Read3Step 7 [5] t2.kern (.ok t2.kern) ∧
    t2.kern.A[5]? = some ⟨.modify, some 4, [5], .place 2, false⟩ ∧
    t2.kern.A[7]? = some ⟨.modify, some 4, [5], .place 3, true⟩ ∧ t2.kern.I 5 = .init :=
  ⟨runsTo (by decide), .ok (by decide), by decide, by decide, by decide⟩

/-- Run of F02 before the read (§72, §67, §71, §76, §77): as `t2p`, but the leaf 5 of `sto` is
written through its root authority 4 before `newArena`; then `issue(A, [5], d1)` gives `b1` (5). -/
def f02p : List Op := [.enter [] [lf, lf, lf, lf], .write 1 [1], .alloc 1 0 [lf, pt 4],
  .write 4 [5], .write 0 [0], .newArena 4 4, .issue 0 [5] 2]

/-- State reached by `f02p` (§57). -/
def f02 : LState := final K0 [] f02p

/-- **F02** (class Lib). The leaves of `sto` are written before `newArena`; `issue(A, R, d1)`,
then `read3` through the block. Expected (task material, §76.1, §77, §66): every step `ok`.
Obtained: every step `ok` (`RunsTo`), and the read through the block 5 is `ok` (§66). `Read3Pre`
does not represent the contract of §66.3. No rejection, no twin. -/
theorem F02 : RunsTo K0 [] f02p f02 ∧ Read3Step 5 [5] f02.kern (.ok f02.kern) :=
  ⟨runsTo (by decide), .ok (by decide)⟩

/-- Prefix of T3, F03, F04 and F05 (§72, §67, §71, §76, §77, §60, §65): frame 1 with the arena
value 0, the provider 1, `d1` (2), `d2` (3) and `buf` (4); `sto` (5, leaf `r` = 6) allocated for
0, its root authority 5 the `internal` of `A`; `issue(A, [6], d1)` gives `b1` (6); `x` (7),
`Modify` on `buf` derived from `root(buf)` (4); `store(x, r)`. -/
def t3p : List Op := [.enter [] [lf, lf, lf, lf, lf], .write 1 [1], .alloc 1 0 [lf, pt 5],
  .write 0 [0], .newArena 5 5, .issue 0 [6] 2, .derive 4 [4] .modify, .store 7 6]

/-- Run of T3 through `reset(A)` (§62, §78): `release(b1)`, `reset(A)` (the released derivation
8). -/
def t3r : List Op := t3p ++ [.release 6, .reset 0]

/-- State reached by `t3r` (§57). -/
def t3a : LState := final K0 [] t3r

/-- Run of T3 before `endUse(r)` (§77): `issue(A, [6], d2)` gives `b2` (9). -/
def t3o : List Op := t3r ++ [.issue 0 [6] 3]

/-- State reached by `t3o` (§57). -/
def t3 : LState := final K0 [] t3o

/-- **T3, F03, F04** (class Lib; one trace: the kernel has no notion of external use, so it does
not distinguish an ordinary reference, F03, from a submission still active, F04). `issue(A, R, d1)`
gives `b1`; `derive` from `root(buf)` gives `x`, `Modify`; `store(x, r)`; `release(b1)`;
`reset(A)`; `issue(A, R, d2)` gives `b2`; `endUse(r)`. Expected (task material, §78.2, §65, §69,
§43): every step `ok`; after `reset`, `x` still active and held by `r`; after `endUse(r)`, `x`
inactive and `root(buf)` again of effective mode `Modify` on `buf`. Obtained: the same. Every step
through `issue(A, R, d2)` is `ok` (`RunsTo`); after `reset`, `x` (7) is active and held by `r` (6),
and `root(buf)` (4) has no effective mode on `buf` (§43); `endUse(r)` is `ok` (§69); afterwards `x`
is inactive (§69 effect) and `root(buf)` has effective `Modify` on `buf` again (§43). `buf`
is a local leaf of the frame (the task material leaves its kind of storage open). No rejection, no
twin. -/
theorem T3 : RunsTo K0 [] t3r t3a ∧
    t3a.kern.A[7]? = some ⟨.modify, some 4, [4], .place 6, true⟩ ∧
    effective t3a.kern 4 4 = none ∧
    RunsTo K0 [] t3o t3 ∧ EndUseStep K0 6 t3.kern (.ok (endUseEff t3.kern 6)) ∧
    (endUseEff t3.kern 6).A[7]? = some ⟨.modify, some 4, [4], .place 6, false⟩ ∧
    effective (endUseEff t3.kern 6) 4 4 = some .modify :=
  ⟨runsTo (by decide), by decide, by decide, runsTo (by decide), .ok (by decide), by decide,
    by decide⟩

/-- Run of F05 before the final `issue` (§62, §78): from `t3p`, `release(x)`, `release(b1)`,
`reset(A)`. -/
def f05p : List Op := t3p ++ [.release 7, .release 6, .reset 0]

/-- State reached by `f05p` (§57). -/
def f05 : LState := final K0 [] f05p

/-- **F05** (class Lib). As T3 through `store(x, r)`; then `release(x)`, `release(b1)`, `reset(A)`,
`issue(A, R, d2)`. Expected (task material, §62, §78): every step `ok`. Obtained: every step `ok`
(`RunsTo`), `x` (7) is inactive after its `release` (§62), and the final `issue` is `ok` (§77). No rejection, no
twin. -/
theorem F05 : RunsTo K0 [] f05p f05 ∧
    IssueD K0 0 [6] 3 f05 (.ok (next K0 f05 (.issue 0 [6] 3))) ∧
    f05.kern.A[7]? = some ⟨.modify, some 4, [4], .place 6, false⟩ :=
  ⟨runsTo (by decide), oks (k := K0) (o := .issue 0 [6] 3) (by decide), by decide⟩

/-! ## A2. Kernel (classes `N3`) -/

/-- Run of T4, F06 and F11 before the exit (§72, §60, §65): frame 1 with `buf` (0); `p` (1),
`Modify` on `buf` from `root(buf)` (0); `enterFrame([p], [sub])`: frame 2 with `sub` (1), its root
authority 2; `x` (3), `Modify` on `buf` derived from `p`; `store(x, sub)`. -/
def t4p : List Op := [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [lf],
  .derive 1 [0] .modify, .store 3 1]

/-- State reached by `t4p` (§57). -/
def t4 : LState := final K0 [] t4p

/-- **T4, F06, F11** (class N3; one trace: the kernel has no notion of early exit, so F11 is the
trace of F06). `buf` belongs to the caller; `derive` from `root(buf)` gives `p`, `Modify`;
`enterFrame([p], [sub])`; in the callee `derive` from `p` gives `x`, `Modify`, then
`store(x, sub)`; `exitFrame`. Expected (task material, §72, §73, §45): every step `ok`; after the
exit, `p` and `x` inactive and `root(buf)` again of effective mode `Modify` on `buf`. Obtained: the
same. Every step through `store(x, sub)` is `ok` (`RunsTo`), `root(buf)` (0) then has no effective
mode on `buf` (§43); `exitFrame` is `ok` (§73); afterwards `p` (1) and `x` (3) are inactive (§73
effect, §45), and `root(buf)` has effective `Modify` on `buf` (§43). No
rejection, no twin. -/
theorem T4 : RunsTo K0 [] t4p t4 ∧ effective t4.kern 0 0 = none ∧
    ExitStep K0 t4.kern (.ok (exitEff t4.kern)) ∧
    ¬ (exitEff t4.kern).Active 1 ∧ ¬ (exitEff t4.kern).Active 3 ∧
    effective (exitEff t4.kern) 0 0 = some .modify :=
  ⟨runsTo (by decide), by decide, .ok (by decide), by decide, by decide, by decide⟩

/-- Prefix of F07a and F07b (§72, §60, §65, §67): frame 1 with `buf` (0), `s1` (1), `s2` (2) and
`s3` (3); `x` (4), `Modify` on `buf` from `root(buf)`; `store(x, s1)`, so `s1` is `Init`; `s2`
written, so `Init`. -/
def f07p : List Op := [.enter [] [lf, lf, lf, lf], .derive 0 [0] .modify, .store 4 1, .write 2 [2]]

/-- State reached by `f07p` (§57). -/
def f07 : LState := final K0 [] f07p

/-- **F07a** (class N3). `s1` holds by `store` the active `x`, derived from `root(buf)` in
`Modify`, so it is `Init`; `s2` is `Init`; `transfer(s2, s1)`. Expected (task material, §63.3):
`reject`, a destination leaf is `Init`. Obtained: `reject`, by the field `dstNotInit` (§63.3) alone:
it fails, and every other field of `TransferPre` holds. Twin, `transfer(s2, s3)` with `s3` not
`Init`: `ok`. -/
theorem F07a : RunsTo K0 [] f07p f07 ∧ f07.kern.I 1 = .init ∧
    TransferStep K0 2 1 f07.kern .reject ∧
    ¬ (∀ l ∈ footprint f07.kern.P 1, f07.kern.I l ≠ .init) ∧
    ((∀ l ∈ footprint f07.kern.P 1, f07.kern.I l ≠ .init) → TransferPre K0 f07.kern 2 1) ∧
    Runs K0 [] (f07p ++ [.transfer 2 3]) :=
  ⟨runsTo (by decide), by decide, .reject (by decide), by decide,
    fun h => by constructor <;> first | exact h | decide, runsTo (by decide)⟩

/-- **F07b** (class N3). The state of F07a; `write3` of `s1` through its root (1). Expected (task
material, §67): `ok`, the authority held by `s1` stays active and held by `s1`. Obtained: `ok`
(§67); afterwards `x` (4) is active and held by `s1`. No
rejection, no twin. -/
theorem F07b : RunsTo K0 [] f07p f07 ∧ Write3Step 1 [1] f07.kern (.ok (write3Eff f07.kern [1])) ∧
    (write3Eff f07.kern [1]).A[4]? = some ⟨.modify, some 0, [0], .place 1, true⟩ :=
  ⟨runsTo (by decide), .ok (by decide), by decide⟩

/-- Run of F08 before the transfer (§72, §60, §65): frame 1 with `buf` (0), `s1` (1) and `q` (2);
`x` (3), `Modify` on `buf` from `root(buf)`; `store(x, s1)`. -/
def f08p : List Op := [.enter [] [lf, lf, lf], .derive 0 [0] .modify, .store 3 1]

/-- State reached by `f08p` (§57). -/
def f08 : LState := final K0 [] f08p

/-- **F08** (class N3). `s1` holds `x`, derived from `root(buf)` in `Modify`, in the frame of
`buf`; `transfer(s1, q)`, `q` not `Init`, same frame. Expected (task material, §63): `ok`;
afterwards `x` held by `q`, `s1` `Moved`. Obtained: the same (§63 effect). No
rejection, no twin. -/
theorem F08 : RunsTo K0 [] f08p f08 ∧ TransferStep K0 1 2 f08.kern (.ok (transferEff f08.kern 1 2)) ∧
    (transferEff f08.kern 1 2).A[3]? = some ⟨.modify, some 0, [0], .place 2, true⟩ ∧
    (transferEff f08.kern 1 2).I 1 = .moved :=
  ⟨runsTo (by decide), .ok (by decide), by decide, by decide⟩

/-- Prefix of F09 (§72, §60, §65): frame 1 with `q` (0); the parameter 1, `Modify` on `q`;
`enterFrame([1], [lbuf, s1, t])`: frame 2 with `lbuf` (1), `s1` (2) and `t` (3), root authorities
2, 3, 4; `x` (5), `Modify` on `lbuf` from `root(lbuf)` (2); `store(x, s1)`. -/
def f09p : List Op := [.enter [] [lf], .derive 0 [0] .modify, .enter [1] [lf, lf, lf],
  .derive 2 [1] .modify, .store 5 2]

/-- State reached by `f09p` (§57). -/
def f09 : LState := final K0 [] f09p

/-- **F09** (class N3). `q` is a local of the caller passed as a `Modify` parameter; in the callee,
`lbuf` and `s1` are locals, `x` is derived from `root(lbuf)` in `Modify`, `store(x, s1)`, then
`transfer(s1, q)`. Expected (task material, §63.6, §63.7): `reject` by §63.7. Obtained: `reject`,
by the field `anchorOrderHeld` (§63.7) and, at the same time, the field `anchorOrder` (§63.6):
`store(x, s1)` made `s1` the holder of `x` and also put `x` into `D(s1)`, so the transfer moves `x`
both as a held authority (§63.7) and as an anchor (§63.6), and both checks fail in the resulting
state. Every other field of `TransferPre` holds. The scenario is kept as written, so §63.7 is
not isolated. Twin, `transfer(s1, t)` into a local of the callee: `ok`. -/
theorem F09 : RunsTo K0 [] f09p f09 ∧ f09.kern.D 2 = [5] ∧
    TransferStep K0 2 0 f09.kern .reject ∧
    ¬ AnchorOrder (transferEff f09.kern 2 0) ∧ ¬ MovedHeldOrder f09.kern 2 0 ∧
    (AnchorOrder (transferEff f09.kern 2 0) → MovedHeldOrder f09.kern 2 0 →
      TransferPre K0 f09.kern 2 0) ∧
    Runs K0 [] (f09p ++ [.transfer 2 3]) :=
  ⟨runsTo (by decide), by decide, .reject (by decide), by decide, by decide,
    fun h1 h2 => by constructor <;> first | exact h1 | exact h2 | decide, runsTo (by decide)⟩

/-! ## A3. Audit witnesses (class `N3`) -/

/-- Run of Q1 before the transfer (§72, §67, §60, §64, §71): frame 1 with `dst` (0), `src` (1),
the provider 2 and `w` (3); the provider and `src` written; `y` (4) and `z` (5), `Observe` on `w`
from its root; `depend(dst, y)`; `S0` (4) allocated from 2 for `dst`, its root authority 6;
`depend(src, z)`. -/
def q1p : List Op := [.enter [] [lf, lf, lf, lf], .write 2 [2], .write 1 [1],
  .derive 3 [3] .observe, .derive 3 [3] .observe, .depend 0 4, .alloc 2 0 [lf], .depend 1 5]

/-- State reached by `q1p` (§57). -/
def q1 : LState := final K0 [] q1p

/-- **Q1** (class N3). `dst` not `Init`; `depend(dst, y)`; `alloc` gives `dst` an owned storage
`S0`; `src` `Init` with its own anchor; `transfer(src, dst)`. Expected (task material, §63 effect,
preamble of Part IX, §64, §71): `ok`; afterwards `D(dst)` contains `y` and the anchor from `src`,
`S0` is usable and owned by `dst`, and its root is active and held by `dst`. Obtained: the same:
`D(dst) = [y, z]`, `S0` (4) usable and owned by `dst` (0), its root authority (6) active and held
by `dst` (§63 effect, preamble of Part IX). The anchors `y` and `z` are `Observe` derivations of the root of a
local `w` (the task material leaves their mode and origin open). No rejection, no twin. -/
theorem Q1 : RunsTo K0 [] q1p q1 ∧ TransferStep K0 1 0 q1.kern (.ok (transferEff q1.kern 1 0)) ∧
    (transferEff q1.kern 1 0).D 0 = [4, 5] ∧ (transferEff q1.kern 1 0).Usable 4 ∧
    ((transferEff q1.kern 1 0).P[4]?).map (·.owner) = some (.place 0) ∧
    (transferEff q1.kern 1 0).A[6]? = some ⟨.modify, none, [4], .place 0, true⟩ :=
  ⟨runsTo (by decide), .ok (by decide), by decide, by decide, by decide, by decide⟩

/-- Run of Q2 before `endUse` (§72, §67, §71, §60, §65): frame 1 with the aggregate `p` (0, fields
`f1` = 1 and `f2` = 2), the provider 3 and `w` (4), root authorities 0, 1, 2; the provider written;
`S` (5) allocated from 3 for `f1`, its root authority 3 held by `f1`; `x` (4), `Observe` on `w`,
stored into `f2`; `u` (5), `Observe` on `w`, stored into the leaf of `S`. -/
def q2p : List Op := [.enter [] [lf, pt 0, pt 0, lf, lf], .write 1 [3], .alloc 3 1 [lf],
  .derive 2 [4] .observe, .store 4 2, .derive 2 [4] .observe, .store 5 5]

/-- State reached by `q2p` (§57). -/
def q2 : LState := final K0 [] q2p

/-- **Q2** (class N3). `p` an aggregate of fields `f1` and `f2`; `f2` holds `x` by `store`; `f1`
owns a storage `S`, a leaf of which holds `u`; `endUse(p)`. Expected (task material, §69 effect):
`ok`; afterwards `x`, `u` and `root(S)` inactive, `S` dead, the leaves of `p` `Uninit`, `p`
usable. Obtained: the same: `x` (4), `u` (5) and `root(S)` (3) inactive, `S` (5) dead, `f1` and
`f2` `Uninit`, `p` usable (§69 effect). `x` and `u` are `Observe` derivations of the root of a
local `w` (the task material leaves their mode and origin open). No rejection, no twin. -/
theorem Q2 : RunsTo K0 [] q2p q2 ∧ EndUseStep K0 0 q2.kern (.ok (endUseEff q2.kern 0)) ∧
    ¬ (endUseEff q2.kern 0).Active 4 ∧ ¬ (endUseEff q2.kern 0).Active 5 ∧
    ¬ (endUseEff q2.kern 0).Active 3 ∧ (endUseEff q2.kern 0).dead 5 = true ∧
    (endUseEff q2.kern 0).I 1 = .uninit ∧ (endUseEff q2.kern 0).I 2 = .uninit ∧
    (endUseEff q2.kern 0).Usable 0 :=
  ⟨runsTo (by decide), .ok (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Prefix of Q3 and Q3r (§72, §67, §71, §60, §65): frame 1 with the owner 0, the provider 1 and
`w` (2); the provider written; `S` (3) allocated from 1 for 0, its root authority 3; `u` (4),
`Observe` on `w`, stored into the leaf of `S`. -/
def q3p : List Op := [.enter [] [lf, lf, lf], .write 1 [1], .alloc 1 0 [lf],
  .derive 2 [2] .observe, .store 4 3]

/-- State reached by `q3p` (§57). -/
def q3 : LState := final KF [] q3p

/-- **Q3** (class N3). `S` an owned storage, a leaf of which holds `u`; `free(S)`. Expected (task
material, §70 effect): `ok`; afterwards `S` dead, `root(S)` and `u` inactive. Obtained: the same:
`S` (3) dead, `root(S)` (3) and `u` (4) inactive (§70 effect). `u` is an `Observe` derivation of the root of a
local `w` (the task material leaves its mode and origin open). No rejection, no twin. -/
theorem Q3 : RunsTo KF [] q3p q3 ∧ FreeStep KF 3 7 q3.kern (.ok (freeEff q3.kern 3)) ∧
    (freeEff q3.kern 3).dead 3 = true ∧ ¬ (freeEff q3.kern 3).Active 3 ∧
    ¬ (freeEff q3.kern 3).Active 4 :=
  ⟨runsTo (by decide), .ok (by decide), by decide, by decide, by decide⟩

/-- Run of Q3r (§60): the state of Q3 and the derivation 5 of `root(S)` on the empty region, held
by the frame. -/
def q3rp : List Op := q3p ++ [.derive 3 [] .observe]

/-- State reached by `q3rp` (§57). -/
def q3r : LState := final KF [] q3rp

/-- **Q3r** (class N3). The state of Q3 with, in addition, an active derivation of `root(S)` with
an empty footprint, held by the current frame; `free(S)`. Expected (task material, §70.3):
`reject`, by the last sentence of §70.3 alone. Obtained: `reject`, by the field `keptDesc`
(§70.3, last sentence) alone: `root(S)` (3), active and made inactive by the effect, is an
ancestor of the derivation 5, which stays active after the effect; every other field of `FreePre`
holds. The derivation is in mode `Observe` (the
task material leaves its mode open). Twin, after `release` of the derivation: `free(S)` `ok`. -/
theorem Q3r : RunsTo KF [] q3rp q3r ∧
    q3r.kern.A[5]? = some ⟨.observe, some 3, [], .frame 1, true⟩ ∧
    q3r.kern.Active 3 ∧ ¬ (freeEff q3r.kern 3).Active 3 ∧ 3 ∈ q3r.kern.ancs 5 ∧
    (freeEff q3r.kern 3).Active 5 ∧
    FreeStep KF 3 7 q3r.kern .reject ∧ ¬ FreeKeptDesc q3r.kern 3 ∧
    (FreeKeptDesc q3r.kern 3 → FreePre KF q3r.kern 3 7) ∧
    Runs KF [] (q3rp ++ [.release 5, .free 3 7]) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, by decide, .reject (by decide),
    by decide, fun h => by constructor <;> first | exact h | decide, runsTo (by decide)⟩

end Ern.Corpus.DN001Kernel
