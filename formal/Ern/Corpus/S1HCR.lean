import Ern.Corpus.MM23H
import Ern.Corpus.S1HC

/-!
# Corpus S1-HC: refinement targets of S1-HC-02 and S1-HC-12 (test module)

Adversarial cases of `specs/ERN_Memory_Model_Specification_v0.1.md` whose verdict is a statement on
the representation relation (§82): S1-HC-02 (§71, §82.4), S1-HC-12a (§76–§78, §82.1–§82.3, §82.7)
and S1-HC-12b (§66, §78, §82, §86). The kernel and arena verdicts of S1-HC-02, S1-HC-07 and
S1-HC-08 are in `Ern.Corpus.S1HC`. This is a test module: no model module imports it.

Every expected verdict is fixed by the spec clause its docstring cites. Each conclusion holds for
the runs, layouts and obligations its statement names, and for no others.

* Reachability: `Ran k π ops` and `LRan k π lops` state that the translated run of the exact list
  succeeds under the parameters `π`, and that its final states satisfy `Sim`, `LSim`
  (`Ern.Corpus.MM23H`). The success is stated because `kfin` and `lfin` return the initial states
  when a step is not `ok`.
* Placement, sizes and provenance are fixed once per run by `piOf P z`
  (`Refinement.Runs.piOf`): the final places `P` of the run, the roots `z` of physical size zero;
  each root in its own allocation, with the token `100 + r` for the root `r`; every other leaf 8
  bytes, at 8 times its rank in its root; references on 8 bytes, each with the provenance of the
  allocation referred to. The bytes written are `wv`, without provenance; the obligations of the
  raw accesses are `obR` and `obW` (`Refinement.Runs`).

Twins that are not the same sequence without the faulty element: HC02R (the first request, before
saturation), HC12a_covering (the empty block, HC12a), HC12b (the read by the new block),
HC12b_unwritten (the run with the write, HC12b). The derivation refused in HC12a has its twin in
the kernel, `S1HC.HC07_derive`.
-/

namespace Ern.Corpus.S1HCR

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.MemoryModel.Refinement
open Ern.MemoryModel.RefinementArena Ern.Corpus
open Ern.MemoryModel.Refinement.Runs (piOf piOf_ok obR obW wv decodedAt sinit)
open Ern.Corpus.MM23H
open Ern.Corpus.S1HC (Kcap contracts_ddSound DeriveDiag ReadDiag ResetDiag)

/-! ## Reached states -/

section Reached

variable (k : K) [∀ r r', Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [∀ p a, Decidable (k.FreeCompat p a)] [∀ p ls s, Decidable (k.Satisfiable p ls s)]

/-- The translated kernel run of `ops` from the initial state (§47) succeeds under `π`, and its
final states satisfy `Sim` (§82 preamble). -/
def Ran (π : Params Unit) (ops : List KOp) : Prop :=
  (srun k (· = ·) obR obW π (sinit [] π) ops).isSome = true ∧ Sim k [] π (kfin k [] π ops)

/-- The translated library run of `lops` from the initial state (§47) succeeds under `π`, and its
final states satisfy `LSim` (§82.7). -/
def LRan (π : Params Unit) (lops : List LOp) : Prop :=
  (lsrun k π (linit [] π) lops).isSome = true ∧ LSim k [] π (lfin k [] π lops)

variable {k}

/-- A successful translated kernel run under test parameters is a `Ran` (§82 preamble, §80). -/
theorem ran {P : List Place} {z : List Nat} {ops : List KOp} (hdd : DDSound k)
    (hi : InitOK [] (piOf P z))
    (h : (srun k (· = ·) obR obW (piOf P z) (sinit [] (piOf P z)) ops).isSome = true) :
    Ran k (piOf P z) ops :=
  ⟨h, sim hdd hi h⟩

/-- A successful translated library run under test parameters is a `LRan` (§82.7, §80). -/
theorem lran {P : List Place} {z : List Nat} {lops : List LOp} (hdd : DDSound k)
    (hi : InitOK [] (piOf P z))
    (h : (lsrun k (piOf P z) (linit [] (piOf P z)) lops).isSome = true) :
    LRan k (piOf P z) lops :=
  ⟨h, lsimOf hdd hi h⟩

end Reached

/-! ## S1-HC-02: capacity and zero physical size -/

/-- States of the run `r7` of `Ern.Corpus.MM23H` after its first `n` steps, under the contract
`Kcap` of S1-HC-02 and the parameters `π7`: provider 0 and owner 1, initialized, 8 bytes each;
fourth step, the allocation of the root leaf 2, laid out with physical size zero. -/
def st2 (n : Nat) : S3 × Machine.State := kfin Kcap [] π7 (r7.take n)

/-- **S1-HC-02**, refinement target (§58, §71, §82.4). Two successive one-leaf requests under one
contract and one representation. Expected: the first is `ok` and realized by one raw creation of
size 0 (§71.1, §82.4); the second, after saturation, is `fail`, without raw operation and with the
memory state still related (§58). Obtained: these. The run stops before the second request, which
is a step of `AllocStep` and not a step of the runner: no `ok` step of this request exists. -/
theorem HC02R :
    Ran Kcap π7 (r7.take 3) ∧ Ran Kcap π7 (r7.take 4) ∧ (π7.L 2).len = 0 ∧
    (opsOf π7 (.alloc 0 1 [lf]) (st2 3).1 (st2 3).2).map opSize = [some 0] ∧
    Machine.Exec (· = ·) obR obW (opsOf π7 (.alloc 0 1 [lf]) (st2 3).1 (st2 3).2) (st2 3).2
      (st2 4).2 ∧
    ((st2 4).2.allocs (π7.L 2).alloc).map (fun a => (a.live, a.size)) = some (true, 0) ∧
    AllocStatic Kcap (st2 4).1 0 1 [lf] ∧ ¬ Kcap.Satisfiable 0 [lf] (st2 4).1 ∧
    AllocStep Kcap 0 1 [lf] (st2 4).1 .fail ∧
    (∀ s', ¬ AllocStep Kcap 0 1 [lf] (st2 4).1 (.ok s')) ∧
    Machine.Exec (· = ·) obR obW ([] : List (Machine.Op Unit)) (st2 4).2 (st2 4).2 ∧
    Refinement.Repr π7.L π7.rtok (st2 4).1 (st2 4).2 :=
  have h3 : Ran Kcap π7 (r7.take 3) := ran contracts_ddSound.1 (by decide) (by decide)
  have h4 : Ran Kcap π7 (r7.take 4) := ran contracts_ddSound.1 (by decide) (by decide)
  have hn : ¬ Kcap.Satisfiable 0 [lf] (st2 4).1 := by decide
  have hf : AllocStep Kcap 0 1 [lf] (st2 4).1 .fail := .fail (by decide) hn
  have hr := r6_alloc_fail h4.2.2.2.1 hf
  ⟨h3, h4, by decide, by decide,
    kexec contracts_ddSound.1 (piOf_ok _ _) h3.2.1 (by decide), by decide, by decide, hn, hf,
    fun _ h => by cases h; exact hn ‹_›, hr.1, hr.2⟩

/-! ## S1-HC-12a: empty reference across O19 -/

/-- The run of S1-HC-07 with the empty block, on the first six steps of `l5` of
`Ern.Corpus.MM23H`, then O19: arena value 0, provider 1, destination 2 of the block; storage 5 with
the leaf 6, internal authority 5, empty block 6. The two last steps of `l5`, on another root, are
left out. -/
def l12 : List LOp := l5.take 6 ++ [.reset 0]

/-- State of `l12` after its first `n` steps, under `K5` and the parameters `π5`, fixed once from
the places of `l5`, which are those of `l12`: every leaf and every reference 8 bytes. -/
def t12 (n : Nat) : LState × Machine.State := lfin K5 [] π5 (l12.take n)

/-- **S1-HC-12a** (empty reference across O19; §78, §82.1–§82.3, §82.7). Expected: O19 is `ok` with
the empty block active and realized by no raw operation; before and after it the reference stored
in 2 has a positive length, decodes to the base of the live allocation of the effective anchor of
the block, and each of its bytes has that allocation as provenance (§82.2); O19 creates no right on
the leaf. Obtained: these; the block 6 stays active, held by 2, with the effective anchor 5, and
O1 from it on the leaf 6 is `reject` (`within` and `modeOK` fail). `reset_no_access` concludes on
authorities covering a leaf of the storage, hence nothing on this block. Twin of the refused O19:
this run (`HC12a_covering`). -/
theorem HC12a :
    LRan K5 π5 (l12.take 6) ∧ LRan K5 π5 (l12.take 7) ∧ placesOf [] l12 = placesOf [] l5 ∧
    ResetD 0 (t12 6).1 (.ok (t12 7).1) ∧ lopsOf π5 (.reset 0) (t12 6).1 (t12 6).2 = [] ∧
    (t12 7).2 = (t12 6).2 ∧ (t12 7).1.arenas = [⟨5, 5, [6], []⟩] ∧ (π5.L 2).len = 8 ∧
    (∀ n ∈ [6, 7], (t12 n).1.kern.A[6]? = some ⟨.modify, some 5, [], .place 2, true⟩ ∧
      (t12 n).1.kern.effAnchor 6 = 5 ∧
      anchorAlloc π5.L (t12 n).1.kern 6 = (π5.L 5).alloc ∧
      liveOf (t12 n).2 (π5.L 5).alloc = some true ∧
      decodedAt π5 (t12 n).2 2 = baseOf (t12 n).2 (π5.L 5).alloc ∧
      ∀ i < 8, (bytesOf (t12 n).2 π5.L 2 i).2 = some (π5.L 5).alloc) ∧
    DeriveStep 6 [6] .observe (t12 7).1.kern .reject ∧
    DeriveDiag (t12 7).1.kern 6 [6] .observe (within := false) (modeOK := false) :=
  ⟨lran (KT.ddSound _ _ _) (by decide) (by decide), lran (KT.ddSound _ _ _) (by decide) (by decide),
    by decide, oks (k := K5) (L := (t12 6).1) (o := .reset 0) (by decide), reset_ops, rfl,
    by decide, by decide, by decide, .reject (by decide), by decide⟩

/-- The run of `l12` with a covering block: O18 of the leaf 6 instead of the empty region. -/
def l12c : List LOp := l5.take 5 ++ [.issue 0 [6] 2]

/-- **S1-HC-12a**, refusal of O19 with an active covering block (§78.2, §78.3). Expected and
obtained: `reject`; `noCover` and `noDeps` fail. A refused step has no resulting state (§58):
nothing is stated on the memory machine after it. Twin: `HC12a`. -/
theorem HC12a_covering :
    LRan K5 π5 l12c ∧ (lfin K5 [] π5 l12c).1.arenas[0]? = some ⟨5, 5, [], [([6], 6)]⟩ ∧
    ResetD 0 (lfin K5 [] π5 l12c).1 .reject ∧
    ResetDiag (lfin K5 [] π5 l12c).1.kern ⟨5, 5, [], [([6], 6)]⟩ (noCover := false)
      (noDeps := false) :=
  ⟨lran (KT.ddSound _ _ _) (by decide) (by decide), by decide,
    rejects (k := K5) (o := .reset 0) (by decide), by decide⟩

/-! ## S1-HC-12b: reissue and bytes -/

/-- The run of S1-HC-08 (`S1HC.b7i`, `S1HC.e8`), translated: arena value 0, provider 1, block
destinations 2 and 3; storage 4 with the leaf 5, internal authority 4; first block 5 on the leaf,
which writes it when `w` is `true`; then `os`. -/
def l8 (w : Bool) (os : List LOp) : List LOp :=
  [.kernel (.enter [] [lf, lf, lf, lf]), .kernel (.write 1 [1] wv),
    .kernel (.alloc 1 0 [lf, pt 4]), .kernel (.write 0 [0] wv), .newArena [] 4 4,
    .issue 0 [5] 2] ++ (if w then [.kernel (.write 5 [5] wv)] else []) ++ os

/-- End of the first use: O12 of the value of the first block (§69). -/
def u1 : List LOp := [.kernel (.endUse 2)]

/-- `u1`, then O19 (§78); the reset record is the authority 6. -/
def u2 : List LOp := u1 ++ [.reset 0]

/-- `u2`, then O18 of the same leaf to the destination 3 (§77); the new block is the
authority 7. -/
def u3 : List LOp := u2 ++ [.issue 0 [5] 3]

/-- Parameters of the two variants, fixed once from their common final places (§82): every leaf 8
bytes, the storage in an allocation distinct from those of the four locals. -/
def π8 : Params Unit := piOf (placesOf [] (l8 false u3)) []

/-- State of `l8 w os` under `K5` and `π8`. -/
def t8 (w : Bool) (os : List LOp) : LState × Machine.State := lfin K5 [] π8 (l8 w os)

/-- Abstract bytes, with their provenance, of the range of the leaf 5 in `t8 w os` (§10, §82.1). -/
def leaf5 (w : Bool) (os : List LOp) : List Machine.AByte :=
  readVal (t8 w os).2 (leafAcc (t8 w os).2 π8.L .read 5)

/-- **S1-HC-12b**, layout `π8` (§82.1): both variants end with the same places; the storage leaf 5
has 8 bytes, in an allocation distinct from those of the metadata 0 and 1 and of the destinations 2
and 3. -/
theorem HC12b_layout :
    placesOf [] (l8 true u3) = placesOf [] (l8 false u3) ∧ (π8.L 5).len = 8 ∧
    ∀ q ∈ [0, 1, 2, 3], (π8.L q).alloc ≠ (π8.L 5).alloc := by decide

/-- **S1-HC-12b**, reissue (§86, `issue_keeps_bytes`). In both variants, O18 of the leaf after O19
is `ok` and keeps every byte, with its provenance, of the range of the leaf, which has a positive
length. -/
theorem HC12b_keeps (w : Bool) :
    LRan K5 π8 (l8 w u2) ∧ LRan K5 π8 (l8 w u3) ∧
    IssueD K5 0 [5] 3 (t8 w u2).1 (.ok (t8 w u3).1) ∧ 0 < (π8.L 5).len ∧
    ∀ n < (π8.L 5).len, bytesOf (t8 w u3).2 π8.L 5 n = bytesOf (t8 w u2).2 π8.L 5 n := by
  have h2 : LRan K5 π8 (l8 w u2) := by
    cases w <;> exact lran (KT.ddSound _ _ _) (by decide) (by decide)
  have h3 : LRan K5 π8 (l8 w u3) := by
    cases w <;> exact lran (KT.ddSound _ _ _) (by decide) (by decide)
  have hi : IssueD K5 0 [5] 3 (t8 w u2).1 (.ok (t8 w u3).1) := by
    cases w <;> exact oks (k := K5) (L := (t8 _ u2).1) (o := .issue 0 [5] 3) (by decide)
  refine ⟨h2, h3, hi, by decide, fun n hn => ?_⟩
  have h := issue_keeps_bytes h2.2.2.2.1 hi 5 (List.mem_singleton.2 rfl) n hn
  cases w <;> exact h

/-- **S1-HC-12b**, variant where the first block writes the leaf (§66, §78, §82.2, §82.3, §86).
Expected: the leaf stays `Init` and its range keeps the written representation `wv 5`, bytes
`50 + i` without provenance, at the end of the first use, after O19 and after the reissue; the new
block 7 may read it, and the realized raw read is `ok` with these bytes under the obligations
`obR`; the old block 5 may not (§66.2). Obtained: these; for the old block `init` holds,
`exercisable` and `effectivePresent` fail. Twin: the read by the new block. -/
theorem HC12b :
    LRan K5 π8 (l8 true u1) ∧ LRan K5 π8 (l8 true u2) ∧ LRan K5 π8 (l8 true u3) ∧
    (∀ os ∈ [u1, u2, u3], (t8 true os).1.kern.I 5 = .init ∧
      initOf (t8 true os).2 π8.L 5 = some true ∧
      leaf5 true os = (List.range 8).map fun i => .init (wv 5 i).1 none) ∧
    Read3Step 7 [5] (t8 true u3).1.kern (.ok (t8 true u3).1.kern) ∧
    lopsOf π8 (.kernel (.read 7 [5])) (t8 true u3).1 (t8 true u3).2 =
      [.read (leafAcc (t8 true u3).2 π8.L .read 5) ()] ∧
    Machine.ReadStep obR (leafAcc (t8 true u3).2 π8.L .read 5) () (t8 true u3).2
      (.ok (leaf5 true u3)) ∧
    Read3Step 5 [5] (t8 true u3).1.kern .reject ∧
    ReadDiag (t8 true u3).1.kern 5 [5] (exercisable := false) (effectivePresent := false) :=
  ⟨lran (KT.ddSound _ _ _) (by decide) (by decide), lran (KT.ddSound _ _ _) (by decide) (by decide),
    lran (KT.ddSound _ _ _) (by decide) (by decide), by decide, .ok (by decide), rfl,
    readStep_of (by decide), .reject (by decide), by decide⟩

/-- **S1-HC-12b**, variant without write (§66.1, §78 `ok` effect, §86). Expected: at the same three
points the leaf is `Uninit` and none of the 8 bytes of its range is initialized; the read by the
new block 7 is `reject`. Obtained: these; `init` alone fails. This is a verdict of the kernel; no
verdict of a raw read is deduced from it. Twin: `HC12b`. -/
theorem HC12b_unwritten :
    LRan K5 π8 (l8 false u1) ∧ LRan K5 π8 (l8 false u2) ∧ LRan K5 π8 (l8 false u3) ∧
    (∀ os ∈ [u1, u2, u3], (t8 false os).1.kern.I 5 = .uninit ∧
      initOf (t8 false os).2 π8.L 5 = some false ∧
      leaf5 false os = List.replicate 8 .uninit) ∧
    Read3Step 7 [5] (t8 false u3).1.kern .reject ∧
    ReadDiag (t8 false u3).1.kern 7 [5] (init := false) :=
  ⟨lran (KT.ddSound _ _ _) (by decide) (by decide), lran (KT.ddSound _ _ _) (by decide) (by decide),
    lran (KT.ddSound _ _ _) (by decide) (by decide), by decide, .reject (by decide), by decide⟩

end Ern.Corpus.S1HCR
