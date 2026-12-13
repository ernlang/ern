import Ern.Corpus.DN001Machine
import Ern.Corpus.DN001Refinement
import Ern.MemoryModel.PlacementIndep

/-!
# Corpus DN001: independence from the placement (test module)

Witnesses of `Ern.MemoryModel.PlacementIndep` (§9 ¶11, §20.3, §82 preamble, §82.4) on two kernel
traces translated under two placements: `topPlacement` and `pl3`, which puts every new allocation
three alignments higher. This is a test module: no model module imports it.

A kernel trace is computed from a list of library operations by `ktOf`: the kernel steps `kexp`
of each library operation, along the `ok` library steps `lnext` of `Ern.Corpus.MM23H` (as in its
runner `lsrun`); `ktOf_sound` gives the `KPath` hypothesis of G2. Every fact on the computed
states is decided by `decide`.

* W1: the trace of T2-R (`Ern.Corpus.DN001Refinement.lr`, contract `KR`, parameters `πr`) under
  `topPlacement` and `pl3`.
* W2: the case T1 (`Ern.Corpus.DN001Machine`) at the translated level: a storage with one 4-byte
  leaf and alignment 1, a write, a read under the read obligation `ob4` of T1.
-/

namespace Ern.Corpus.DN001Placement

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.MemoryModel.Refinement
  Ern.MemoryModel.RefinementArena Ern.MemoryModel.PlacementIndep Ern.Corpus Ern.Corpus.MM23H
  Ern.Corpus.DN001Refinement
open Ern.MemoryModel.Refinement.Runs (piOf piOf_ok autoG_ok pe8 wv kernelRun)
open Ern.Corpus.DN001Machine (ob4)

/-! ## Kernel traces of library runs (§57, §58, §82.7) -/

/-- Two sequences of `ok` kernel steps in a row form one (§57, §58). -/
theorem kpath_append {k : K} {s s' s'' : S3} {t u : List (KOp × S3)} (h : KPath k s t s')
    (h' : KPath k s' u s'') : KPath k s (t ++ u) s'' := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

section Runner

variable (k : K) [∀ r r', Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [∀ p a, Decidable (k.FreeCompat p a)] [∀ p ls s, Decidable (k.Satisfiable p ls s)]

/-- The kernel trace of a list of library operations from `L` and the final library state
(§82.7): the kernel steps `kexp` of each `ok` library step `lnext`; `none` when a library step is
not `ok`. -/
def ktOf : LState → List LOp → Option (List (KOp × S3) × LState)
  | L, [] => some ([], L)
  | L, lop :: lops => match lnext k L lop with
    | some L' => (ktOf L' lops).map fun r => (kexp lop L ++ r.1, r.2)
    | none => none

end Runner

/-- A computed kernel trace is a sequence of `ok` kernel steps (§57, §58, §82.7). -/
theorem ktOf_sound {k : K} [∀ r r', Decidable (k.DeclaredDisjoint r r')]
    [DecidablePred k.SharedMutable] [DecidablePred k.Pinned] [DecidablePred k.ExternalDone]
    [DecidablePred k.Deallocable] [∀ p a, Decidable (k.FreeCompat p a)]
    [∀ p ls s, Decidable (k.Satisfiable p ls s)] :
    ∀ (lops : List LOp) (L : LState) (t : List (KOp × S3)) (L' : LState),
      ktOf k L lops = some (t, L') → KPath k L.kern t L'.kern
  | [], L, t, L', h => by
    simp only [ktOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _
  | lop :: lops, L, t, L', h => by
    simp only [ktOf] at h
    split at h
    · next L₁ hn =>
      cases hr : ktOf k L₁ lops with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        exact kpath_append (kexp_path (lnext_sound hn)) (ktOf_sound lops L₁ r.1 r.2 hr)
    · cases h

/-- Decidability of the trivial obligations (§20.3 ¶3). -/
instance : ∀ s o, Decidable (Obl (trueR Unit) (trueW Unit) s o) := fun _ o => by
  cases o <;> unfold Obl <;> infer_instance

/-- Decidability of the obligations of W2: `ob4` for reads, trivial for writes (§20.3 ¶3). -/
instance : ∀ s o, Decidable (Obl ob4.toSpec (trueW Unit) s o)
  | _, .read ac _ => inferInstanceAs (Decidable (ac.addr % 4 = 0 ∧ True))
  | _, .write .. => inferInstanceAs (Decidable (True ∧ True))
  | _, .dealloc .. => inferInstanceAs (Decidable True)
  | _, .alloc .. => inferInstanceAs (Decidable True)

/-! ## The second placement -/

/-- A second placement (§9 ¶11, §82.4): `topPlacement` raised by three alignments. -/
def pl3 : Placement := fun s g => topPlacement s g + 3 * g.align

/-- `pl3` satisfies its obligation (§9 ¶11, §82.4). -/
theorem pl3_ok : PlacementOK pl3 := by
  intro s g hwf h0 h2
  refine ⟨hwf _ (Nat.le_refl _), h0, h2, ?_, fun i a ha _ _ => ?_⟩
  · show (g.align * (maxEnd s s.next / g.align + 1) + 3 * g.align) % g.align = 0
    rw [Nat.mul_comm 3, ← Nat.mul_add, Nat.mul_mod_right]
  · have hi : i < s.next := Nat.lt_of_not_le fun hle => by rw [hwf i hle] at ha; cases ha
    have he : a.base + a.size ≤ maxEnd s s.next := by
      have := le_maxEnd s s.next i hi; simpa [allocEnd, ha] using this
    have hb := Nat.lt_mul_div_succ (maxEnd s s.next) h0
    exact Machine.rangeDisjoint_iff.2 (.inl (by simp only [pl3, topPlacement]; omega))

/-! ## W1 — the trace of T2-R under two placements -/

/-- The parameters of T2-R with the placement `pl3` (§82). -/
def πq : Params Unit := { πr with pl := pl3 }

/-- The kernel trace of the library run of T2-R from the initial state, and its final library
state (§82.7). -/
def kr : List (KOp × S3) × LState := (ktOf KR (LState.init []) lr).getD ([], LState.init [])

/-- **W1** (§9 ¶11, §20.3, §82). G2 on the kernel trace of T2-R, with `πr` (`topPlacement`) and
`πq` (`pl3`). Expected (task): the final states related by `AddrEquiv`; the bytes of leaf `r` (5)
equal; the bytes of `d1` (leaf 2) different, so the relation is not equality. Obtained: the same.
`pl3` satisfies `PlacementOK`; the trace has 13 kernel steps and satisfies the hypotheses of G2;
the storage (allocation 4) has base 72 under `topPlacement` and 192 under `pl3`; `d1` holds the
reference stored by `issue`, whose bytes encode the address of leaf 5. -/
theorem W1 : PlacementOK pl3 ∧ ParamsOK (· = ·) πq ∧ kr.1.length = 13 ∧
    KPath KR (S3.init []) kr.1 kr.2.kern ∧
    KObl KR (· = ·) (trueR Unit) (trueW Unit) πr kr.1 (minit πr []) ∧
    (AddrEquiv πr.pe (mfin πr [] kr.1) (mfin πq [] kr.1) ∧
      Along2 (fun s o s' o' =>
          OkAt (· = ·) (trueR Unit) (trueW Unit) s o ↔ OkAt (· = ·) (trueR Unit) (trueW Unit) s' o')
        (minit πr []) (ktrace πr kr.1 (minit πr [])) (minit πq []) (ktrace πq kr.1 (minit πq []))) ∧
    baseOf (mfin πr [] kr.1) 4 = 72 ∧ baseOf (mfin πq [] kr.1) 4 = 192 ∧
    readVal (mfin πr [] kr.1) (leafAcc (mfin πr [] kr.1) πr.L .read 5) =
      readVal (mfin πq [] kr.1) (leafAcc (mfin πq [] kr.1) πr.L .read 5) ∧
    readVal (mfin πr [] kr.1) (leafAcc (mfin πr [] kr.1) πr.L .read 2) ≠
      readVal (mfin πq [] kr.1) (leafAcc (mfin πq [] kr.1) πr.L .read 2) := by
  have hq : ParamsOK (· = ·) πq := ⟨pl3_ok, autoG_ok _ _, fun _ => rfl⟩
  have hp : KPath KR (S3.init []) kr.1 kr.2.kern :=
    ktOf_sound lr _ _ _
      (some_getD (o := ktOf KR (LState.init []) lr) ([], LState.init []) (by decide))
  have hob : KObl KR (· = ·) (trueR Unit) (trueW Unit) πr kr.1 (minit πr []) := by decide
  exact ⟨pl3_ok, hq, by decide, hp, hob,
    twoPlacementsFree KR (· = ·) [] πr pl3 kr.1 kr.2.kern (KT.ddSound _ _ _) (by decide)
      (piOf_ok _ _) hq (by decide) hp hob,
    by decide, by decide, by decide, by decide⟩

/-! ## W2 — T1 at the translated level -/

/-- Contract of W2 (§48): nothing shared, pinned, externally done or deallocable; nothing declared
disjoint; every allocation request satisfiable. -/
abbrev KW : K := KT {} false true

/-- The kernel run of W2 (§72, §67, §71, §66): a frame of two leaves (0, the provider, and 1, the
owner); a write of the provider; `alloc` of a storage of one leaf (place 2, authority 2); a write
of that leaf; a read of it. -/
def kw : List KOp :=
  [.enter [] [lf, lf], .write 0 [0] wv, .alloc 0 1 [lf], .write 2 [2] wv, .read 2 [2]]

/-- Layout of W2 (§82.1): each place is the root of its own allocation, at offset 0; the storage
leaf (2) has 4 bytes, the others 8. -/
def LW : Layout := fun q => if q = 2 then ⟨2, 0, 4⟩ else ⟨q, 0, 8⟩

/-- Geometry of W2 (§9 ¶1, ¶4): the storage (root 2) has size 4 and alignment 1, the others size 8
and alignment 8. -/
def gW : Nat → Geom := fun r => if r = 2 then ⟨0, 4, 1⟩ else ⟨0, 8, 8⟩

/-- Parameters of W2 under `topPlacement` (§82): layout `LW`, tokens `100 + r`, geometry `gW`, unit
types, the encoding `pe8`, no static. -/
def πw : Params Unit :=
  ⟨LW, fun r => 100 + r, topPlacement, gW, fun _ => (), pe8, fun _ _ => (0, none)⟩

/-- Parameters of W2 under `pl3` (§82). -/
def πw' : Params Unit := { πw with pl := pl3 }

/-- The kernel trace of W2 from the initial state, and its final library state (§82 preamble). -/
def tw : List (KOp × S3) × LState :=
  (ktOf KW (LState.init []) (kw.map .kernel)).getD ([], LState.init [])

/-- The read step of W2: the last step of its trace, with the kernel state it starts from (§66). -/
def rdW : KOp × S3 := tw.1.getD 4 (.exit, S3.init [])

/-- The geometry of W2 has valid alignments (§9 ¶4). -/
theorem gW_ok : GeomOK gW := fun r => by
  simp only [gW]; split
  · exact ⟨Nat.one_pos, 0, rfl⟩
  · exact ⟨Nat.succ_pos 7, 3, rfl⟩

/-- **W2** (§9 ¶11, §15.6, §20.3, §82.2, §82.4). T1 at the translated level, with `πw`
(`topPlacement`) and `πw'` (`pl3`), the read obligation `ob4` of T1 ("the address is a multiple
of 4") and trivial write obligations. Expected (task): the `StepObl` of the read step holds under
one placement and fails under the other; G2 applies to the pair, so only the parametric obligation
separates the verdicts. Obtained: the same. The read is the fifth and last step of the trace; the
storage leaf has address 33 under `topPlacement` (the obligation fails) and 84 under `pl3` (it
holds); the hypotheses of G2 hold and its conclusions follow. -/
theorem W2 : ParamsOK (· = ·) πw ∧ ParamsOK (· = ·) πw' ∧ tw.1.length = 5 ∧
    KPath KW (S3.init []) tw.1 tw.2.kern ∧ rdW.1 = .read 2 [2] ∧
    (leafAcc (mfin πw [] (tw.1.take 4)) LW .read 2).addr = 33 ∧
    (leafAcc (mfin πw' [] (tw.1.take 4)) LW .read 2).addr = 84 ∧
    ¬ StepObl KW (· = ·) ob4.toSpec (trueW Unit) πw rdW.1 rdW.2 (mfin πw [] (tw.1.take 4)) ∧
    StepObl KW (· = ·) ob4.toSpec (trueW Unit) πw' rdW.1 rdW.2 (mfin πw' [] (tw.1.take 4)) ∧
    KObl KW (· = ·) (trueR Unit) (trueW Unit) πw tw.1 (minit πw []) ∧
    (AddrEquiv πw.pe (mfin πw [] tw.1) (mfin πw' [] tw.1) ∧
      Along2 (fun s o s' o' =>
          OkAt (· = ·) (trueR Unit) (trueW Unit) s o ↔ OkAt (· = ·) (trueR Unit) (trueW Unit) s' o')
        (minit πw []) (ktrace πw tw.1 (minit πw []))
        (minit πw' []) (ktrace πw' tw.1 (minit πw' []))) := by
  have hw : ParamsOK (· = ·) πw := ⟨topPlacement_ok, gW_ok, fun _ => rfl⟩
  have hw' : ParamsOK (· = ·) πw' := ⟨pl3_ok, gW_ok, fun _ => rfl⟩
  have hp : KPath KW (S3.init []) tw.1 tw.2.kern :=
    ktOf_sound _ _ _ _
      (some_getD (o := ktOf KW (LState.init []) (kw.map .kernel)) ([], LState.init []) (by decide))
  have hob : KObl KW (· = ·) (trueR Unit) (trueW Unit) πw tw.1 (minit πw []) := by decide
  exact ⟨hw, hw', by decide, hp, rfl, by decide, by decide, by decide, by decide, hob,
    twoPlacementsFree KW (· = ·) [] πw pl3 tw.1 tw.2.kern (KT.ddSound _ _ _) (by decide) hw hw'
      (by decide) hp hob⟩

end Ern.Corpus.DN001Placement
