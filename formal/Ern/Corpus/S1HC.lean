import Ern.Corpus.MM2H
import Ern.Corpus.MM3H

/-!
# Corpus S1-HC: adversarial cases S1-HC-01 to S1-HC-11 and S1-HC-13 (test module)

Adversarial cases on `specs/ERN_Memory_Model_Specification_v0.1.md`: the elementary memory machine
(§9–§17) for S1-HC-01, the access kernel (§60–§75) and the reference arena (§76–§78) for the
others. The refinement targets (§82) of S1-HC-02 and S1-HC-12 are in `Ern.Corpus.S1HCR`. This is a
test module: no model module imports it.

Every expected verdict is fixed by the spec clause its docstring cites; a docstring gives the
clauses, the expected verdict, the obtained verdict and the twin. Each conclusion holds for the
states and arguments its statement names, and for no others.

* Reachability: `Run` (`Ern.Corpus.MM2H`) for S1-HC-01; `RunsTo k [] os L` (`Ern.Corpus.Runner`)
  for the others: every step of `os` is `ok` from the initial state (§47) and ends in `L`. Every
  theorem that reads a state carries the reachability of that state by the script it names.
* Cause of a refusal: the propositions `…Diag` below restate, one by one and without assuming the
  refused precondition, the fields of the precondition structure of each operation; the flags set
  to `false` are exactly the fields that fail.
* Place and authority identities are list indices (§38), as in `Ern.Corpus.MM3H`: `enterFrame`
  appends the locals and one root authority per root local, `alloc` the shape and one root
  authority, `derive` and `split` the derived authorities, `issue` one block authority, `reset` one
  (released) authority. Frame 1 is the frame entered first.

Twins that are not the same sequence without the faulty element:
* another argument of the tested step, from the same state: HC01 (provenance 1), HC02 (the one-leaf
  shape), HC06 (the read of the field b), HC07_derive (the empty region), HC08, second refusal (the
  new block), HC11 (the other region lists), HC11_write (the leaf b), HC13 (the destination 2);
* further steps that lift the blocking before the tested step: HC03 and HC03_covering (`release` of
  the derivative; `HC03_twins` also has the literal twin), HC04 and HC04_one (the remaining
  `unpin`), HC05 (`endUse` of the value 3, then `release`), HC06, transfer (the moved field written
  again), HC07 (`endUse` of the block value), HC07_endUse (`endUse` of the holder of the empty
  block), HC08, first refusal (the write by the first block), HC09_return (`transfer` back to the
  caller; HC09 also has the literal twin), HC10_covering (`release` by the holder), HC11_write and
  HC11_release (`release` of the child);
* the tested step before the step that makes it refused: HC03_after (O13 before O12).

Clauses that the model does not represent and that no case here tests: the reality of a declared
dependency (§64.2, note of `DependPre`), the abstraction contracts of §62.5 (note of `ReleasePre`),
the result clause of §73.2 (note of `ExitPre`), the type, storage and abstraction contracts of
§66.3 and §67.3 (notes of `Read3Pre` and `Write3Pre`), all in `Ern.MemoryModel.Access.Ops`, and the
abstraction clauses of §78.1 and §78.3 (note of `ResetPre`, `Ern.MemoryModel.Arena`).
-/

namespace Ern.Corpus.S1HC

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus
open Ern.Corpus.MM3H (K0 lf pt TransferPre637 EndUseKeptDesc)

/-! ## Diagnosis of the preconditions (§58)

One proposition per precondition structure. `XDiag … (f := false)` states that every field of the
structure holds except `f`, which fails; `xPre_iff_diag` states that the structure is the
conjunction of the fields so restated. -/

section Diag
variable (k : K) (s : S3)

/-- The fields of `DerivePre` (§60.1–§60.4), in order: each holds iff its flag is `true`. -/
abbrev DeriveDiag (src : Nat) (region : List Nat) (m : Mode)
    (active exercisable chainActive leaves within modeOK exclusive frameLive : Bool := true) :
    Prop :=
  (s.Active src ↔ active = true) ∧ (s.ExercisableAt src m ↔ exercisable = true) ∧
  ((∀ x ∈ s.ancs src, s.Active x) ↔ chainActive = true) ∧
  ((∀ l ∈ region, l < s.P.length ∧ isLeaf s.P l) ↔ leaves = true) ∧
  ((∀ l ∈ region, l ∈ s.afp src) ↔ within = true) ∧
  ((∀ l ∈ region, Allows (effective s src l) m) ↔ modeOK = true) ∧
  ((∀ b ∈ List.range s.A.length, OptP (s.A[b]?) (fun y => y.active = true →
    b ∉ src :: s.ancs src → (∃ l ∈ region, l ∈ y.footprint) → y.mode = .observe ∧ m = .observe)
    True) ↔ exclusive = true) ∧
  (s.top ∈ s.F ↔ frameLive = true)

set_option synthInstance.maxSize 512 in
/-- Decidability of `DeriveDiag` (§60). -/
instance (src : Nat) (region : List Nat) (m : Mode) (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : Bool) :
    Decidable (DeriveDiag s src region m f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈) :=
  inferInstance

/-- The fields of `SplitPre` (§61.1–§61.3), in order: each holds iff its flag is `true`. -/
abbrev SplitDiag (src : Nat) (rs : List (List Nat))
    (active exercisable modifyOn within disjoint notDistributed : Bool := true) : Prop :=
  (s.Active src ↔ active = true) ∧ (s.ExercisableAt src .modify ↔ exercisable = true) ∧
  ((∀ r ∈ rs, ∀ p ∈ r, effective s src p = some .modify) ↔ modifyOn = true) ∧
  ((∀ r ∈ rs, ∀ p ∈ r, p ∈ s.afp src ∧ effective s src p ≠ none) ↔ within = true) ∧
  (rs.Pairwise (fun r r' => (∀ l ∈ r, l ∉ r') ∨ k.DeclaredDisjoint r r') ↔ disjoint = true) ∧
  ((∀ r ∈ rs, ∀ p ∈ r, ∀ j ∈ List.range s.A.length, ¬ DistribExcl s src j p) ↔
    notDistributed = true)

/-- The fields of `ReleasePre` (§62.1–§62.4), in order: each holds iff its flag is `true`. -/
abbrev ReleaseDiag (a : Nat)
    (active derived holderRight noActiveDesc anchors : Bool := true) : Prop :=
  (s.Active a ↔ active = true) ∧
  (OptP (s.A[a]?) (fun y => y.origin ≠ none) False ↔ derived = true) ∧
  (OptP (s.A[a]?) (fun y => HolderRight s y.holder) False ↔ holderRight = true) ∧
  ((∀ j ∈ List.range s.A.length, a ∈ s.ancs j → ¬ s.Active j) ↔ noActiveDesc = true) ∧
  ((∀ q ∈ List.range s.P.length, s.Usable q → a ∈ s.D q →
    (s.A[a]?).map (·.holder) = some (.place q)) ↔ anchors = true)

/-- The fields of `TransferPre` (§63.1–§63.9), in order: each holds iff its flag is `true`. -/
abbrev TransferDiag (src dst : Nat)
    (srcUsable dstUsable srcRight dstRight sameShape srcInit dstNotInit disjoint noOutsideDerived
      notPinned depsValid anchorOrder anchorOrderHeld noSelfLock dstUsableAfter : Bool := true) :
    Prop :=
  (s.Usable src ↔ srcUsable = true) ∧ (s.Usable dst ↔ dstUsable = true) ∧
  (HasRight s .modify src ↔ srcRight = true) ∧ (HasRight s .modify dst ↔ dstRight = true) ∧
  (SameShape s.P src dst ↔ sameShape = true) ∧
  ((∀ l ∈ footprint s.P src, s.I l = .init) ↔ srcInit = true) ∧
  ((∀ l ∈ footprint s.P dst, s.I l ≠ .init) ↔ dstNotInit = true) ∧
  (¬ overlap s.P src dst ↔ disjoint = true) ∧
  ((∃ g ∈ List.range s.A.length, Grounds s .modify src g ∧
    ∀ j ∈ List.range s.A.length, ActiveDerivedOutside s src j → RightChain s g j) ↔
    noOutsideDerived = true) ∧
  ((∀ l ∈ footprint s.P src, ¬ k.Pinned l ∧ s.pin l = false) ↔ notPinned = true) ∧
  ((∀ x ∈ movedDeps s src, s.Active x) ↔ depsValid = true) ∧
  (AnchorOrder (transferEff s src dst) ↔ anchorOrder = true) ∧
  ((∀ x ∈ List.range s.A.length, AnchorMoves s src x →
    ∀ q ∈ List.range s.P.length, (transferEff s src dst).Usable q →
      OptP ((transferEff s src dst).A[x]?) (fun y => y.active = true → y.holder = .place q →
        EffAnchorOK (transferEff s src dst) x ((transferEff s src dst).pframe q)) True) ↔
    anchorOrderHeld = true) ∧
  (NoLocalSelfLock s src dst ↔ noSelfLock = true) ∧
  ((transferEff s src dst).Usable dst ↔ dstUsableAfter = true)

set_option synthInstance.maxSize 512 in
/-- Decidability of `TransferDiag` (§63). -/
instance [DecidablePred k.Pinned] (src dst : Nat)
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ f₁₃ f₁₄ f₁₅ : Bool) :
    Decidable (TransferDiag k s src dst f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ f₁₃ f₁₄ f₁₅) :=
  inferInstance

/-- The fields of `Read3Pre` (§66.1–§66.3), in order: each holds iff its flag is `true`. -/
abbrev ReadDiag (a : Nat) (ls : List Nat)
    (usable init exercisable effectivePresent anchorsValid : Bool := true) : Prop :=
  ((∀ l ∈ ls, LeafOfUsable s l) ↔ usable = true) ∧ ((∀ l ∈ ls, s.I l = .init) ↔ init = true) ∧
  (s.ExercisableAt a .observe ↔ exercisable = true) ∧
  ((∀ l ∈ ls, effective s a l ≠ none) ↔ effectivePresent = true) ∧
  ((∀ l ∈ ls, DepsValid s l) ↔ anchorsValid = true)

/-- The fields of `Write3Pre` (§67.1–§67.3), in order: each holds iff its flag is `true`. -/
abbrev WriteDiag (a : Nat) (ls : List Nat)
    (usable exercisable effectiveModify exclusive anchorsValid : Bool := true) : Prop :=
  ((∀ l ∈ ls, LeafOfUsable s l) ↔ usable = true) ∧
  (s.ExercisableAt a .modify ↔ exercisable = true) ∧
  ((∀ l ∈ ls, effective s a l = some .modify) ↔ effectiveModify = true) ∧
  ((∀ l ∈ ls, ∀ b ∈ List.range s.A.length, b ≠ a → effective s b l = none) ↔
    exclusive = true) ∧
  ((∀ l ∈ ls, DepsValid s l) ↔ anchorsValid = true)

/-- The fields of `EndUsePre` (§69.1–§69.4), in order: each holds iff its flag is `true`. -/
abbrev EndUseDiag (p : Nat)
    (usable right access keptDesc anchors notPinned : Bool := true) : Prop :=
  (s.Usable p ↔ usable = true) ∧ (HasRight s .modify p ↔ right = true) ∧
  ((∃ g ∈ List.range s.A.length, Grounds s .modify p g ∧
    ∀ j ∈ List.range s.A.length, RightChain s g j ∨ EndUseAccessOK s p j) ↔ access = true) ∧
  (EndUseKeptDesc s p ↔ keptDesc = true) ∧
  ((∀ q ∈ List.range s.P.length, (endUseS s p).Usable q →
    ∀ x ∈ (endUseS s p).D q, EndUseAnchorOK s p x) ↔ anchors = true) ∧
  ((∀ l ∈ List.range s.P.length, EndingLeaf s p l → s.pin l = false ∧ ¬ k.Pinned l) ↔
    notPinned = true)

/-- The fields of `FreePre` (§70.1–§70.4), in order: each holds iff its flag is `true`. -/
abbrev FreeDiag (p auth : Nat)
    (ownedRoot deallocable freeCompat right access keptDesc anchors notPinned : Bool := true) :
    Prop :=
  (OwnedRoot s p ↔ ownedRoot = true) ∧ (k.Deallocable p ↔ deallocable = true) ∧
  (k.FreeCompat p auth ↔ freeCompat = true) ∧ (HasRight s .modify p ↔ right = true) ∧
  ((∃ g ∈ List.range s.A.length, Grounds s .modify p g ∧
    ∀ j ∈ List.range s.A.length, RightChain s g j ∨ FreeAccessOK s p j) ↔ access = true) ∧
  ((∀ a ∈ List.range s.A.length, ∀ j ∈ List.range s.A.length, s.Active a →
    ¬ (freeEff s p).Active a → a ∈ s.ancs j → ¬ (freeEff s p).Active j) ↔ keptDesc = true) ∧
  ((∀ q ∈ List.range s.P.length, (freeS s p).Usable q → ∀ x ∈ s.D q, FreeAnchorOK s p x) ↔
    anchors = true) ∧
  ((∀ l ∈ List.range s.P.length, FreedLeaf s p l → s.pin l = false ∧ ¬ k.Pinned l) ↔
    notPinned = true)

/-- The fields of `AllocStatic` (§71.1–§71.3), in order: each holds iff its flag is `true`. -/
abbrev AllocDiag (provider owner : Nat) (ls : LocalShape)
    (nonempty shapeOK oneRoot providerUsable providerInit providerRight ownerRight
      ownerUsable : Bool := true) : Prop :=
  (ls ≠ [] ↔ nonempty = true) ∧ (ShapeOK s.P.length ls.toShape ↔ shapeOK = true) ∧
  ((rootIdx ls.toShape).length = 1 ↔ oneRoot = true) ∧
  (s.Usable provider ↔ providerUsable = true) ∧
  ((∀ l ∈ footprint s.P provider, s.I l = .init) ↔ providerInit = true) ∧
  ((HasRight s .modify provider ∨ ∃ via ∈ List.range s.A.length,
    WriteSharedPre k s via (footprint s.P provider)) ↔ providerRight = true) ∧
  (HasRight s .modify owner ↔ ownerRight = true) ∧ (s.Usable owner ↔ ownerUsable = true)

/-- The fields of `ExitPre` (§73.1–§73.5), in order: each holds iff its flag is `true`. -/
abbrev ExitDiag (hasCaller anchors origins notPinned anchorOrderHeld : Bool := true) : Prop :=
  (s.F.tail ≠ [] ↔ hasCaller = true) ∧
  ((∀ q ∈ List.range s.P.length, ({ s with F := s.F.tail } : S3).Usable q →
    ∀ x ∈ s.D q, firstSurv s s.F.tail (x :: s.ancs x) ≠ none) ↔ anchors = true) ∧
  ((∀ a ∈ List.range s.A.length, Survives s s.F.tail a → s.org a ≠ none →
    firstSurv s s.F.tail (s.ancs a) ≠ none) ↔ origins = true) ∧
  ((∀ q ∈ List.range s.P.length, s.Usable q → ¬ ({ s with F := s.F.tail } : S3).Usable q →
    ∀ l ∈ footprint s.P q, s.pin l = false ∧ ¬ k.Pinned l) ↔ notPinned = true) ∧
  (AnchorOrderHeld (exitEff s) ↔ anchorOrderHeld = true)

/-- The fields of `UnpinPre` (§75), in order: each holds iff its flag is `true`. -/
abbrev UnpinDiag (o : Nat) (active usable right externalDone : Bool := true) : Prop :=
  (OptP (s.pins[o]?) (fun ob => ob.active = true) False ↔ active = true) ∧
  (OptP (s.pins[o]?) (fun ob => s.Usable ob.place) False ↔ usable = true) ∧
  (OptP (s.pins[o]?) (fun ob => HasRight s .modify ob.place) False ↔ right = true) ∧
  (k.ExternalDone o ↔ externalDone = true)

/-- The fields of `ResetPre` (§78.1–§78.3), in order: each holds iff its flag is `true`. -/
abbrev ResetDiag (E : ArenaEntry) (live metaRight noCover noDeps : Bool := true) : Prop :=
  (s.Active E.internal ↔ live = true) ∧ (MetaRight s E ↔ metaRight = true) ∧
  ((∀ j ∈ List.range s.A.length, E.internal ∈ s.ancs j → s.Active j →
    ∀ l ∈ s.afp j, l ∉ footprint s.P E.storage) ↔ noCover = true) ∧
  (ResetNoDeps s E ↔ noDeps = true)

variable {k s}

/-- `DerivePre` is the conjunction of the fields of `DeriveDiag` (§60). -/
theorem derivePre_iff_diag {src : Nat} {r : List Nat} {m : Mode} :
    DerivePre s src r m ↔ DeriveDiag s src r m :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => by simp only [DeriveDiag, iff_true]; exact
    ⟨a, b, c, d, e, f, g, h⟩,
   fun ⟨a, b, c, d, e, f, g, h⟩ =>
    ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl, g.2 rfl, h.2 rfl⟩⟩

/-- `SplitPre` is the conjunction of the fields of `SplitDiag` (§61). -/
theorem splitPre_iff_diag {src : Nat} {rs : List (List Nat)} :
    SplitPre k s src rs ↔ SplitDiag k s src rs :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => by simp only [SplitDiag, iff_true]; exact ⟨a, b, c, d, e, f⟩,
   fun ⟨a, b, c, d, e, f⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl⟩⟩

/-- `ReleasePre` is the conjunction of the fields of `ReleaseDiag` (§62). -/
theorem releasePre_iff_diag {a : Nat} : ReleasePre s a ↔ ReleaseDiag s a :=
  ⟨fun ⟨a, b, c, d, e⟩ => by simp only [ReleaseDiag, iff_true]; exact ⟨a, b, c, d, e⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `TransferPre` is the conjunction of the fields of `TransferDiag` (§63). -/
theorem transferPre_iff_diag {src dst : Nat} :
    TransferPre k s src dst ↔ TransferDiag k s src dst :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p⟩ => by
    simp only [TransferDiag, iff_true]; exact ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p⟩ =>
    ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl, g.2 rfl, h.2 rfl, i.2 rfl, j.2 rfl,
      l.2 rfl, m.2 rfl, n.2 rfl, o.2 rfl, p.2 rfl⟩⟩

/-- `Read3Pre` is the conjunction of the fields of `ReadDiag` (§66). -/
theorem read3Pre_iff_diag {a : Nat} {ls : List Nat} : Read3Pre s a ls ↔ ReadDiag s a ls :=
  ⟨fun ⟨a, b, c, d, e⟩ => by simp only [ReadDiag, iff_true]; exact ⟨a, b, c, d, e⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `Write3Pre` is the conjunction of the fields of `WriteDiag` (§67). -/
theorem write3Pre_iff_diag {a : Nat} {ls : List Nat} : Write3Pre s a ls ↔ WriteDiag s a ls :=
  ⟨fun ⟨a, b, c, d, e⟩ => by simp only [WriteDiag, iff_true]; exact ⟨a, b, c, d, e⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `EndUsePre` is the conjunction of the fields of `EndUseDiag` (§69). -/
theorem endUsePre_iff_diag {p : Nat} : EndUsePre k s p ↔ EndUseDiag k s p :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => by simp only [EndUseDiag, iff_true]; exact ⟨a, b, c, d, e, f⟩,
   fun ⟨a, b, c, d, e, f⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl⟩⟩

/-- `FreePre` is the conjunction of the fields of `FreeDiag` (§70). -/
theorem freePre_iff_diag {p auth : Nat} : FreePre k s p auth ↔ FreeDiag k s p auth :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => by simp only [FreeDiag, iff_true]; exact
    ⟨a, b, c, d, e, f, g, h⟩,
   fun ⟨a, b, c, d, e, f, g, h⟩ =>
    ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl, g.2 rfl, h.2 rfl⟩⟩

/-- `AllocStatic` is the conjunction of the fields of `AllocDiag` (§71). -/
theorem allocStatic_iff_diag {pr ow : Nat} {ls : LocalShape} :
    AllocStatic k s pr ow ls ↔ AllocDiag k s pr ow ls :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => by simp only [AllocDiag, iff_true]; exact
    ⟨a, b, c, d, e, f, g, h⟩,
   fun ⟨a, b, c, d, e, f, g, h⟩ =>
    ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl, g.2 rfl, h.2 rfl⟩⟩

/-- `ExitPre` is the conjunction of the fields of `ExitDiag` (§73). -/
theorem exitPre_iff_diag : ExitPre k s ↔ ExitDiag k s :=
  ⟨fun ⟨a, b, c, d, e⟩ => by simp only [ExitDiag, iff_true]; exact ⟨a, b, c, d, e⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `UnpinPre` is the conjunction of the fields of `UnpinDiag` (§75). -/
theorem unpinPre_iff_diag {o : Nat} : UnpinPre k s o ↔ UnpinDiag k s o :=
  ⟨fun ⟨a, b, c, d⟩ => by simp only [UnpinDiag, iff_true]; exact ⟨a, b, c, d⟩,
   fun ⟨a, b, c, d⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl⟩⟩

/-- `ResetPre` is the conjunction of the fields of `ResetDiag` (§78). -/
theorem resetPre_iff_diag {E : ArenaEntry} : ResetPre s E ↔ ResetDiag s E :=
  ⟨fun ⟨a, b, c, d⟩ => by simp only [ResetDiag, iff_true]; exact ⟨a, b, c, d⟩,
   fun ⟨a, b, c, d⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl⟩⟩

end Diag

/-! ## Test contracts (§48, §80)

A test contract grants what the tested step needs: `Satisfiable` (§71), `Deallocable` and
`FreeCompat` (§70.2), `ExternalDone` (§75). Its justification by an implementation (§82.4, §82.6)
is outside these tests. `K0` (`Ern.Corpus.MM3H`) is the empty contract, under which every
allocation request is satisfiable. -/

/-- Contract of S1-HC-02, shared with `Ern.Corpus.S1HCR` (§48): `Satisfiable` (§71) holds for every
request while the state has fewer than three places; nothing else is granted. -/
def Kcap : K :=
  ⟨fun _ _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ _ => False, fun _ _ s => s.P.length < 3⟩

/-- Decidability of `DeclaredDisjoint` for `Kcap` (§48). -/
instance : ∀ r r', Decidable (Kcap.DeclaredDisjoint r r') := fun _ _ => .isFalse id
/-- Decidability of `SharedMutable` for `Kcap` (§48). -/
instance : DecidablePred Kcap.SharedMutable := fun _ => .isFalse id
/-- Decidability of `Pinned` for `Kcap` (§48). -/
instance : DecidablePred Kcap.Pinned := fun _ => .isFalse id
/-- Decidability of `ExternalDone` for `Kcap` (§48). -/
instance : DecidablePred Kcap.ExternalDone := fun _ => .isFalse id
/-- Decidability of `Deallocable` for `Kcap` (§48). -/
instance : DecidablePred Kcap.Deallocable := fun _ => .isFalse id
/-- Decidability of `FreeCompat` for `Kcap` (§48). -/
instance : ∀ p a, Decidable (Kcap.FreeCompat p a) := fun _ _ => .isFalse id
/-- Decidability of `Satisfiable` for `Kcap` (§48, §71). -/
instance : ∀ p ls s, Decidable (Kcap.Satisfiable p ls s) :=
  fun _ _ s => inferInstanceAs (Decidable (s.P.length < 3))

/-- Contract of S1-HC-03 (§48): place 2 is deallocatable by the authority 7 (§70.2). -/
abbrev K3 : K := KD.toK { dealloc := [2], compat := [(2, 7)] }

/-- Contract of S1-HC-04 (§48): the pinning obligations 0 and 1 are externally done (§75); place 3
is deallocatable by the authority 7 (§70.2). -/
abbrev K4 : K := KD.toK { done := [0, 1], dealloc := [3], compat := [(3, 7)] }

/-- The test contracts of this module satisfy `DDSound` (§61, §80): none declares a
disjointness. -/
theorem contracts_ddSound : DDSound Kcap ∧ DDSound K0 ∧ DDSound K3 ∧ DDSound K4 :=
  ⟨fun _ _ h => h.elim, KD.ddSound _, KD.ddSound _, KD.ddSound _⟩

/-! ## Elementary memory machine -/

section Machine
open Ern.Corpus.MM2H (Run run_alloc run_dealloc readStep_of ctxR)

/-- Setup of S1-HC-01 (§9, §13): two allocations of size 0 at base 96, identities 0 (deallocation
token 7) and 1. -/
def m1 : Machine.State := (Machine.State.empty.alloc 0 96 0 8 (some 7)).alloc 0 96 0 8 none

/-- `m1` after the deallocation of allocation 0 (§17). -/
def m1d : Machine.State := m1.dealloc 0

/-- The zero-length read at address 96 with provenance `i` (§12, §15). -/
def rd (i : Nat) : Machine.Access := ⟨96, i, 0, .read⟩

/-- The two states of S1-HC-01 are reached from the empty state (§9, §17). -/
theorem HC01_run : Run [.alloc 0 96 0 8 (some 7), .alloc 0 96 0 8 none] m1 ∧
    Run [.alloc 0 96 0 8 (some 7), .alloc 0 96 0 8 none, .dealloc 0 7] m1d :=
  have h := run_alloc (run_alloc (.nil _) (by decide)) (by decide)
  ⟨h, run_dealloc h (by decide)⟩

/-- The byte condition of a read (§15.3) is vacuous at length zero, for every allocation and
offset. -/
theorem HC01_noBytes (a : Machine.Alloc) (off : Nat) : a.InitRange off 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- **S1-HC-01** (selective death at a common base; §9, §13, §15.1, §17). Three zero-length reads
at address 96, same length and same obligations. Expected: with provenance 0, `ok` without bytes
before the deallocation of 0 and `ub` after it (§15.1, §17); with provenance 1, `ok` without bytes
after it (§13). Obtained: these. Allocation 1 is still live at base 96 with size 0; allocation 0 is
dead. Twin: the read with provenance 1 in the same state. -/
theorem HC01 : Run [.alloc 0 96 0 8 (some 7), .alloc 0 96 0 8 none] m1 ∧
    Run [.alloc 0 96 0 8 (some 7), .alloc 0 96 0 8 none, .dealloc 0 7] m1d ∧
    Machine.ReadStep ctxR (rd 0) () m1 (.ok []) ∧ Machine.ReadStep ctxR (rd 0) () m1d .ub ∧
    Machine.ReadStep ctxR (rd 1) () m1d (.ok []) ∧
    (m1d.allocs 0).map (fun a => (a.live, a.base, a.size)) = some (false, 96, 0) ∧
    (m1d.allocs 1).map (fun a => (a.live, a.base, a.size)) = some (true, 96, 0) :=
  ⟨HC01_run.1, HC01_run.2, readStep_of (by decide), readStep_of (by decide),
    readStep_of (by decide), by decide, by decide⟩

/-- **S1-HC-01**, cause of the `ub` (§15.1). In the reached state `m1d`, the allocation 0 designated
by the read is dead; its spatial condition (§15.2), its byte condition (§15.3), its authority
(§15.5) and the obligations of the context hold; `CanRead` fails, hence by §15.1 alone. The same
conditions and liveness hold for provenance 1. -/
theorem HC01_cause :
    Run [.alloc 0 96 0 8 (some 7), .alloc 0 96 0 8 none, .dealloc 0 7] m1d ∧
    (∃ a, m1d.allocs 0 = some a ∧ a.live = false ∧ Machine.Spatial a (rd 0) ∧
      a.InitRange ((rd 0).addr - a.base) (rd 0).len ∧ Machine.Auth.read ≤ (rd 0).auth) ∧
    ¬ Machine.CanRead m1d (rd 0) ∧ ctxR.dec m1d (rd 0) () ∧ ctxR.stat m1d (rd 0) () ∧
    (∃ a, m1d.allocs 1 = some a ∧ a.live = true ∧ Machine.Spatial a (rd 1) ∧
      a.InitRange ((rd 1).addr - a.base) (rd 1).len ∧ Machine.Auth.read ≤ (rd 1).auth) ∧
    Machine.CanRead m1d (rd 1) :=
  ⟨HC01_run.2, ⟨_, rfl, rfl, by decide, HC01_noBytes _ _, by decide⟩, by decide, trivial, trivial,
    ⟨_, rfl, rfl, by decide, HC01_noBytes _ _, by decide⟩, by decide⟩

end Machine

/-! ## Kernel -/

/-- Setup of S1-HC-02 (§72, §67): provider 0 and owner 1, two initialized locals. -/
def p2 : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1]]

/-- State of `p2` under `Kcap`: two places, a request is satisfiable. -/
def s2 : LState := final Kcap [] p2

/-- State of `p2` then the allocation of the leaf 2, owned by 1, under `Kcap`: three places, no
request is satisfiable. -/
def s2f : LState := final Kcap [] (p2 ++ [.alloc 0 1 [lf]])

/-- **S1-HC-02** (empty shape and capacity under one contract; §58, §71). The empty shape,
requested before and after saturation of `Kcap`. Expected: `reject` in both states, by §71.1, a
static precondition checked before satisfiability (§58). Obtained: `reject` in both, whether
`Satisfiable` holds or not; `nonempty` and `oneRoot` fail, the other fields of `AllocStatic`,
`shapeOK` included, hold. Twin: the one-leaf shape from the same states (`HC02_leaf`,
`HC02_fail`). -/
theorem HC02 :
    RunsTo Kcap [] p2 s2 ∧ AllocStep Kcap 0 1 [] s2.kern .reject ∧
    AllocDiag Kcap s2.kern 0 1 [] (nonempty := false) (oneRoot := false) ∧
    Kcap.Satisfiable 0 [] s2.kern ∧
    RunsTo Kcap [] (p2 ++ [.alloc 0 1 [lf]]) s2f ∧ AllocStep Kcap 0 1 [] s2f.kern .reject ∧
    AllocDiag Kcap s2f.kern 0 1 [] (nonempty := false) (oneRoot := false) ∧
    ¬ Kcap.Satisfiable 0 [] s2f.kern :=
  ⟨runsTo (by decide), .reject (by decide), by decide, by decide, runsTo (by decide),
    .reject (by decide), by decide, by decide⟩

/-- **S1-HC-02**, one leaf with available capacity (§71). Expected: `ok`. Obtained: `ok`; the new
leaf 2 is `Uninit`, its root authority 2 is `Modify`, without origin, held by the owner 1. -/
theorem HC02_leaf :
    RunsTo Kcap [] p2 s2 ∧ AllocStep Kcap 0 1 [lf] s2.kern (.ok s2f.kern) ∧
    RunsTo Kcap [] (p2 ++ [.alloc 0 1 [lf]]) s2f ∧ s2f.kern.I 2 = .uninit ∧
    s2f.kern.A[2]? = some ⟨.modify, none, [2], .place 1, true⟩ :=
  ⟨runsTo (by decide), (oks (k := Kcap) (L := s2) (o := .alloc 0 1 [lf]) (by decide)).1,
    runsTo (by decide), by decide, by decide⟩

/-- **S1-HC-02**, one leaf after saturation (§58, §71). Expected: `fail`, the static preconditions
hold and `Satisfiable` does not. Obtained: `fail`; no step of the same request is `ok`. -/
theorem HC02_fail :
    RunsTo Kcap [] (p2 ++ [.alloc 0 1 [lf]]) s2f ∧ AllocStatic Kcap s2f.kern 0 1 [lf] ∧
    ¬ Kcap.Satisfiable 0 [lf] s2f.kern ∧ AllocStep Kcap 0 1 [lf] s2f.kern .fail ∧
    ∀ s', ¬ AllocStep Kcap 0 1 [lf] s2f.kern (.ok s') :=
  have hn : ¬ Kcap.Satisfiable 0 [lf] s2f.kern := by decide
  ⟨runsTo (by decide), by decide, hn, .fail (by decide) hn, fun _ h => by cases h; exact hn ‹_›⟩

/-- Setup of S1-HC-03 (§72, §71): provider 0, P = 1, both initialized locals; Q = 2, an
initialized leaf owned by P, with root authority 2 held by P. -/
def p3 : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1], .alloc 0 1 [lf], .write 2 [2]]

/-- `p3`, then the authority 3: an `Observe` derivative of the root of Q over the region `r`, held
by the frame (§60). -/
def d3 (r : List Nat) : List Op := p3 ++ [.derive 2 r .observe]

/-- State of `d3 r`. -/
def s3 (r : List Nat) : LState := final K3 [] (d3 r)

/-- **S1-HC-03** (surviving empty descendant; §69.2 and §70.3, last sentences). O12(P) and O13(Q),
each from the state where the derivative 3 has an empty footprint. Expected: `reject` for both: the
step makes the root of Q inactive and leaves its descendant 3 active. Obtained: `reject` for both;
`keptDesc` alone fails, in `EndUsePre` and in `FreePre`. Twins: `HC03_twins`. -/
theorem HC03 :
    RunsTo K3 [] (d3 []) (s3 []) ∧
    ((s3 []).kern.P[2]?).map (·.owner) = some (.place 1) ∧
    (s3 []).kern.A[3]? = some ⟨.observe, some 2, [], .frame 1, true⟩ ∧
    EndUseStep K3 1 (s3 []).kern .reject ∧ EndUseDiag K3 (s3 []).kern 1 (keptDesc := false) ∧
    FreeStep K3 2 7 (s3 []).kern .reject ∧ FreeDiag K3 (s3 []).kern 2 7 (keptDesc := false) :=
  ⟨runsTo (by decide), by decide, by decide, .reject (by decide), by decide, .reject (by decide),
    by decide⟩

/-- **S1-HC-03**, twins (§62, §69, §70). Expected and obtained: `ok` for O12(P) and for O13(Q),
after O3 of the empty derivative, and when it was never created. -/
theorem HC03_twins :
    Runs K3 [] (d3 [] ++ [.release 3, .endUse 1]) ∧ Runs K3 [] (d3 [] ++ [.release 3, .free 2 7]) ∧
    Runs K3 [] (p3 ++ [.endUse 1]) ∧ Runs K3 [] (p3 ++ [.free 2 7]) :=
  ⟨runsTo (by decide), runsTo (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- **S1-HC-03**, variant where the derivative 3 covers the leaf of Q (§69.2, §70.3). Expected:
`reject` for both steps. Obtained: `reject` for both. O12(P): `access` and `keptDesc` fail. O13(Q):
`right` and `access` fail, and `keptDesc` holds, because `freeS` also deactivates the covering
derivative 3, whereas the effect of O12(P) leaves it active. Twins: after O3 of the derivative,
both steps are `ok`. -/
theorem HC03_covering :
    RunsTo K3 [] (d3 [2]) (s3 [2]) ∧
    (s3 [2]).kern.A[3]? = some ⟨.observe, some 2, [2], .frame 1, true⟩ ∧
    EndUseStep K3 1 (s3 [2]).kern .reject ∧
    EndUseDiag K3 (s3 [2]).kern 1 (access := false) (keptDesc := false) ∧
    (endUseEff (s3 [2]).kern 1).Active 3 ∧
    FreeStep K3 2 7 (s3 [2]).kern .reject ∧
    FreeDiag K3 (s3 [2]).kern 2 7 (right := false) (access := false) ∧
    ¬ (freeS (s3 [2]).kern 2).Active 3 ∧
    Runs K3 [] (d3 [2] ++ [.release 3, .endUse 1]) ∧
    Runs K3 [] (d3 [2] ++ [.release 3, .free 2 7]) :=
  ⟨runsTo (by decide), by decide, .reject (by decide), by decide, by decide, .reject (by decide),
    by decide, by decide, runsTo (by decide), runsTo (by decide)⟩

/-- State of `p3` then O12(P). -/
def s3u : LState := final K3 [] (p3 ++ [.endUse 1])

/-- **S1-HC-03**, O13(Q) after O12(P), without derivative (§69 `ok` effect, §70.3). Expected: P
stays usable with an `Uninit` leaf, Q is unusable and its root inactive, O13(Q) is `reject` in this
state. Obtained: these; `right` and `access` fail. Twin: O13(Q) before O12(P) (`HC03_twins`). -/
theorem HC03_after :
    RunsTo K3 [] (p3 ++ [.endUse 1]) s3u ∧ s3u.kern.Usable 1 ∧ s3u.kern.I 1 = .uninit ∧
    ¬ s3u.kern.Usable 2 ∧ ¬ s3u.kern.Active 2 ∧ FreeStep K3 2 7 s3u.kern .reject ∧
    FreeDiag K3 s3u.kern 2 7 (right := false) (access := false) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, .reject (by decide), by decide⟩

/-- Setup of S1-HC-04 (§72, §71, §74): provider 0 and X = 1, initialized; Y = 2; Q = 3 owned by X,
with its initialized leaf f = 4; obligation 0 pins Q, obligation 1 pins f. -/
def p4 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .write 1 [1], .alloc 0 1 [lf, pt 3],
  .write 3 [4], .pin 3, .pin 4]

/-- `p4`, then O4 of X to Y (§63). -/
def t4 : List Op := p4 ++ [.transfer 1 2]

/-- State of `t4` followed by `os`. -/
def s4 (os : List Op) : LState := final K4 [] (t4 ++ os)

/-- **S1-HC-04** (double pin and transfer of the owner; §63.5, §70.4, §74). Expected: O4 of X to Y
is `ok`, the pinned storage being only owned by X (§63.5); O13(Q) is then `reject` (§70.4).
Obtained: `ok`; Q belongs to Y, its active root is held by Y, f is still pinned; O13(Q) is `reject`
and `notPinned` alone fails. Twins: `HC04_twins`. -/
theorem HC04 :
    RunsTo K4 [] t4 (s4 []) ∧ ((s4 []).kern.P[3]?).map (·.owner) = some (.place 2) ∧
    (s4 []).kern.A[3]? = some ⟨.modify, none, [4], .place 2, true⟩ ∧
    (s4 []).kern.pin 4 = true ∧ FreeStep K4 3 7 (s4 []).kern .reject ∧
    FreeDiag K4 (s4 []).kern 3 7 (notPinned := false) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, .reject (by decide), by decide⟩

/-- **S1-HC-04**, the tested O4 (§63): X to Y from the state of `p4`, where both obligations are
active, is `ok` and gives the state of `HC04`. -/
theorem HC04_step :
    RunsTo K4 [] p4 (final K4 [] p4) ∧
    TransferStep K4 1 2 (final K4 [] p4).kern (.ok (s4 []).kern) :=
  ⟨runsTo (by decide), (oks (k := K4) (L := final K4 [] p4) (o := .transfer 1 2) (by decide)).1⟩

/-- **S1-HC-04**, one obligation left (§74, §75: `unpin` ends the designated obligation only).
Expected: O13(Q) is `reject` with obligation 0 alone and with obligation 1 alone. Obtained:
`reject` in both; `notPinned` alone fails. -/
theorem HC04_one :
    RunsTo K4 [] (t4 ++ [.unpin 1]) (s4 [.unpin 1]) ∧
    (s4 [.unpin 1]).kern.pins.map (·.active) = [true, false] ∧
    FreeStep K4 3 7 (s4 [.unpin 1]).kern .reject ∧
    FreeDiag K4 (s4 [.unpin 1]).kern 3 7 (notPinned := false) ∧
    RunsTo K4 [] (t4 ++ [.unpin 0]) (s4 [.unpin 0]) ∧
    (s4 [.unpin 0]).kern.pins.map (·.active) = [false, true] ∧
    FreeStep K4 3 7 (s4 [.unpin 0]).kern .reject ∧
    FreeDiag K4 (s4 [.unpin 0]).kern 3 7 (notPinned := false) :=
  ⟨runsTo (by decide), by decide, .reject (by decide), by decide, runsTo (by decide), by decide,
    .reject (by decide), by decide⟩

/-- **S1-HC-04**, twins (§70, §75). Expected and obtained: O13(Q) is `ok` after the two O16, in
either order. -/
theorem HC04_twins :
    Runs K4 [] (t4 ++ [.unpin 0, .unpin 1, .free 3 7]) ∧
    Runs K4 [] (t4 ++ [.unpin 1, .unpin 0, .free 3 7]) :=
  ⟨runsTo (by decide), runsTo (by decide)⟩

/-- **S1-HC-04**, second O16 of the same obligation (§75: one **active** obligation). Expected: the
first O16 of obligation 0 is `ok`, the second is `reject`. Obtained: these; `active` alone
fails. -/
theorem HC04_unpin :
    RunsTo K4 [] t4 (s4 []) ∧ UnpinStep K4 0 (s4 []).kern (.ok (s4 [.unpin 0]).kern) ∧
    RunsTo K4 [] (t4 ++ [.unpin 0]) (s4 [.unpin 0]) ∧
    UnpinStep K4 0 (s4 [.unpin 0]).kern .reject ∧
    UnpinDiag K4 (s4 [.unpin 0]).kern 0 (active := false) :=
  ⟨runsTo (by decide), (oks (k := K4) (L := s4 []) (o := .unpin 0) (by decide)).1,
    runsTo (by decide), .reject (by decide), by decide⟩

/-- State of `p4` then a pin of X itself (obligation 2). -/
def s4x : LState := final K4 [] (p4 ++ [.pin 1])

/-- **S1-HC-04**, variant where the leaf of X is pinned (§63.5). Expected: O4 of X to Y is
`reject`. Obtained: `reject`; `notPinned` alone fails. Twin: the same script without this pin,
`t4` (`HC04`). -/
theorem HC04_pinned :
    RunsTo K4 [] (p4 ++ [.pin 1]) s4x ∧ s4x.kern.pin 1 = true ∧
    TransferStep K4 1 2 s4x.kern .reject ∧ TransferDiag K4 s4x.kern 1 2 (notPinned := false) ∧
    Runs K4 [] (p4 ++ [.transfer 1 2]) :=
  ⟨runsTo (by decide), by decide, .reject (by decide), by decide, runsTo (by decide)⟩

/-- Setup of S1-HC-05 (§72, §60, §64, §65): X = 0 initialized; h = 4, an `Observe` derivative of
the root of X; D = 1 written, then anchored on h by O5; h stored in H = 2 by O8; E = 3 virgin. -/
def p5 : List Op := [.enter [] [lf, lf, lf, lf], .write 0 [0], .derive 0 [0] .observe,
  .write 1 [1], .depend 1 4, .store 4 2]

/-- State of `p5` followed by `os`. -/
def s5 (os : List Op) : LState := final K0 [] (p5 ++ os)

/-- **S1-HC-05** (dependency carried before restitution; §62.3, §62.4, §63, §64, §65, §67). O4 of D
to E moves the anchor h. Expected: h is in `D(E)`, no longer in `D(D)`, and still held by H; O3(h)
is `reject`, the exemption of §62.4 covering H only; the write of X is `reject` while h observes it
(§67.1, §67.2). Obtained: these; `anchors` alone fails for O3; `effectiveModify` and `exclusive`
fail for the write. The dependency is declared by O5, whose model does not represent its reality
(note of `DependPre`); O3 does not represent §62.5 (note of `ReleasePre`): nothing here states that
the dependency is needed. Twin: `HC05_after`. -/
theorem HC05 :
    RunsTo K0 [] p5 (s5 []) ∧ (s5 []).kern.D 1 = [4] ∧
    RunsTo K0 [] (p5 ++ [.transfer 1 3]) (s5 [.transfer 1 3]) ∧
    (s5 [.transfer 1 3]).kern.D 3 = [4] ∧ (s5 [.transfer 1 3]).kern.D 1 = [] ∧
    (s5 [.transfer 1 3]).kern.D 2 = [4] ∧
    (s5 [.transfer 1 3]).kern.A[4]? = some ⟨.observe, some 0, [0], .place 2, true⟩ ∧
    ReleaseStep 4 (s5 [.transfer 1 3]).kern .reject ∧
    ReleaseDiag (s5 [.transfer 1 3]).kern 4 (anchors := false) ∧
    Write3Step 0 [0] (s5 [.transfer 1 3]).kern .reject ∧
    WriteDiag (s5 [.transfer 1 3]).kern 0 [0] (effectiveModify := false) (exclusive := false) :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), by decide, by decide, by decide, by decide,
    .reject (by decide), by decide, .reject (by decide), by decide⟩

/-- **S1-HC-05**, the tested O4 (§63): D to E from the state of `p5` is `ok` and gives the state of
`HC05`. -/
theorem HC05_step :
    RunsTo K0 [] p5 (s5 []) ∧ TransferStep K0 1 3 (s5 []).kern (.ok (s5 [.transfer 1 3]).kern) :=
  ⟨runsTo (by decide), (oks (k := K0) (L := s5 []) (o := .transfer 1 3) (by decide)).1⟩

/-- **S1-HC-05**, twin: O12(E), then O3(h) by its holder (§69, §62). Expected: both `ok`; h is
inactive and no longer in `D(H)`, H is still `Init`, and the write of X is `ok` (§67). Obtained:
these. -/
theorem HC05_after :
    RunsTo K0 [] (p5 ++ [.transfer 1 3, .endUse 3, .release 4])
      (s5 [.transfer 1 3, .endUse 3, .release 4]) ∧
    ¬ (s5 [.transfer 1 3, .endUse 3, .release 4]).kern.Active 4 ∧
    4 ∉ (s5 [.transfer 1 3, .endUse 3, .release 4]).kern.D 2 ∧
    (s5 [.transfer 1 3, .endUse 3, .release 4]).kern.I 2 = .init ∧
    Runs K0 [] (p5 ++ [.transfer 1 3, .endUse 3, .release 4, .write 0 [0]]) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, runsTo (by decide)⟩

/-- Setup of S1-HC-06 (§72, §71): provider 0 initialized; U = 1 with the fields a = 2, b = 3, and
V = 4 with the fields 5, 6; only a is written; Q = 7 allocated, owned by U, root authority 3; then
O4 of a to b. -/
def p6 : List Op := [.enter [] [lf, lf, pt 1, pt 1, lf, pt 4, pt 4], .write 0 [0], .write 1 [2],
  .alloc 0 1 [lf], .transfer 2 3]

/-- State of `p6` followed by `os`. -/
def s6 (os : List Op) : LState := final K0 [] (p6 ++ os)

/-- **S1-HC-06** (move between two fields; §63.2, §63.3, §63 `ok` effect, §66.1). Expected: O4 of a
to b is `ok`; a is `Moved`, b is `Init`, Q stays owned by U, the storage of the container; the read
of b is `ok`, that of a `reject` (§66.1); O4 of U to V is `reject` (§63.3). Obtained: these; `init`
alone fails for the read, `srcInit` alone for the transfer. Twin: `HC06_twin`. -/
theorem HC06 :
    RunsTo K0 [] p6 (s6 []) ∧ (s6 []).kern.I 2 = .moved ∧ (s6 []).kern.I 3 = .init ∧
    ((s6 []).kern.P[7]?).map (·.owner) = some (.place 1) ∧
    Read3Step 1 [3] (s6 []).kern (.ok (s6 []).kern) ∧ Read3Step 1 [2] (s6 []).kern .reject ∧
    ReadDiag (s6 []).kern 1 [2] (init := false) ∧ TransferStep K0 1 4 (s6 []).kern .reject ∧
    TransferDiag K0 (s6 []).kern 1 4 (srcInit := false) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, .ok (by decide), .reject (by decide),
    by decide, .reject (by decide), by decide⟩

/-- **S1-HC-06**, twin: a is written again, then O4 of U to V (§67, §63). Expected: `ok`; Q belongs
to V, which holds its root. Obtained: this. -/
theorem HC06_twin :
    RunsTo K0 [] (p6 ++ [.write 1 [2], .transfer 1 4]) (s6 [.write 1 [2], .transfer 1 4]) ∧
    ((s6 [.write 1 [2], .transfer 1 4]).kern.P[7]?).map (·.owner) = some (.place 4) ∧
    (s6 [.write 1 [2], .transfer 1 4]).kern.A[3]? = some ⟨.modify, none, [7], .place 4, true⟩ :=
  ⟨runsTo (by decide), by decide, by decide⟩

/-- **S1-HC-06**, the tested O4 (§63): a to b from the first four steps of `p6` is `ok` and gives
the state of `HC06`; U to V, once a is written again, is `ok` and gives the state of `HC06_twin`. -/
theorem HC06_step :
    RunsTo K0 [] (p6.take 4) (final K0 [] (p6.take 4)) ∧
    TransferStep K0 2 3 (final K0 [] (p6.take 4)).kern (.ok (s6 []).kern) ∧
    RunsTo K0 [] (p6 ++ [.write 1 [2]]) (s6 [.write 1 [2]]) ∧
    TransferStep K0 1 4 (s6 [.write 1 [2]]).kern (.ok (s6 [.write 1 [2], .transfer 1 4]).kern) :=
  ⟨runsTo (by decide),
    (oks (k := K0) (L := final K0 [] (p6.take 4)) (o := .transfer 2 3) (by decide)).1,
    runsTo (by decide), (oks (k := K0) (L := s6 [.write 1 [2]]) (o := .transfer 1 4) (by decide)).1⟩

/-- `p6`, a written again, then the authority 4, an `Observe` derivative over the disjoint place 0,
stored in b (§60, §65). -/
def q6 : List Op := [.write 1 [2], .derive 0 [0] .observe, .store 4 3]

/-- **S1-HC-06**, variant with an authority stored in the second field before O4 of U to V (§63.2,
§63 `ok` effect: `corr` is positional). Expected: after the transfer the authority 4 is held by the
second field 6 of V, is an anchor of 6 and not of the first field 5. Obtained: this. -/
theorem HC06_stored :
    RunsTo K0 [] (p6 ++ q6) (s6 q6) ∧
    (s6 q6).kern.A[4]? = some ⟨.observe, some 0, [0], .place 3, true⟩ ∧
    RunsTo K0 [] (p6 ++ (q6 ++ [.transfer 1 4])) (s6 (q6 ++ [.transfer 1 4])) ∧
    (s6 (q6 ++ [.transfer 1 4])).kern.A[4]? = some ⟨.observe, some 0, [0], .place 6, true⟩ ∧
    4 ∈ (s6 (q6 ++ [.transfer 1 4])).kern.D 6 ∧ 4 ∉ (s6 (q6 ++ [.transfer 1 4])).kern.D 5 :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), by decide, by decide, by decide⟩

/-- Setup of S1-HC-13 (§72, §71): provider 0 and X = 1, initialized; Z = 2 virgin; Q = 3 owned by
X, initialized; Q2 = 4 owned by Q, `Uninit`. -/
def p13 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .write 1 [1], .alloc 0 1 [lf],
  .write 3 [3], .alloc 0 3 [lf]]

/-- State of `p13`. -/
def s13 : LState := final K0 [] p13

/-- **S1-HC-13** (indirect ownership cycle; §63.8, §63.9). O4 of X to Q2, storage owned by storage
that X owns. Expected: `reject`, by §63.9 alone: Q would belong to Q2, itself owned by Q. Obtained:
`reject`; §63.1–§63.7 and §63.8 hold, Q2 is usable before the step and not in the state that
`transferEff` computes, which serves the check of §63.9 and is not a state of this run. Twin: O4 of
X to Z from the same state, `ok`. The direct cycle is `MM3H.H13`. -/
theorem HC13 :
    RunsTo K0 [] p13 s13 ∧ (s13.kern.P[3]?).map (·.owner) = some (.place 1) ∧
    (s13.kern.P[4]?).map (·.owner) = some (.place 3) ∧ s13.kern.Usable 4 ∧
    TransferStep K0 1 4 s13.kern .reject ∧ TransferPre637 K0 s13.kern 1 4 ∧
    NoLocalSelfLock s13.kern 1 4 ∧ ¬ (transferEff s13.kern 1 4).Usable 4 ∧
    TransferStep K0 1 2 s13.kern (.ok (transferEff s13.kern 1 2)) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, .reject (by decide), by decide, by decide,
    by decide, .ok (by decide)⟩

/-! ## Arena -/

/-- Setup of S1-HC-07 and S1-HC-08 (§72, §71, §76): arena value 0 and provider 1, initialized;
block destinations 2 and 3; storage 4 with the leaf 5, owned by the arena value; the arena entry 0
administers it with the internal authority 4, held by 0. -/
def b7 : List Op := [.enter [] [lf, lf, lf, lf], .write 1 [1], .alloc 1 0 [lf, pt 4],
  .write 0 [0], .newArena 4 4]

/-- `b7`, then O18 of the region `r` to the destination 2: the block authority 5. -/
def b7i (r : List Nat) : List Op := b7 ++ [.issue 0 r 2]

/-- State of `b7i r` followed by `os`. -/
def s7 (r : List Nat) (os : List Op) : LState := final K0 [] (b7i r ++ os)

/-- The arena entry 0 after O18 of the leaf 5. -/
def E7 : ArenaEntry := ⟨4, 4, [], [([5], 5)]⟩

/-- **S1-HC-07** (empty active block during O19; §78.1–§78.3). O19 with the covering block active,
and with the empty block active. Expected: `reject` with the covering block, whose usable
destination 2 keeps its anchor (§78.2, §78.3); `ok` with the empty block (§78.2). Obtained: these;
`noCover` and `noDeps` fail together in the contract `ResetPre`; after the `ok`, `issued` is empty,
the leaf is available and the empty authority 5 is still active, held by 2. Twin of the refusal:
`HC07_twin`. -/
theorem HC07 :
    RunsTo K0 [] (b7i [5]) (s7 [5] []) ∧ (s7 [5] []).arenas[0]? = some E7 ∧
    ResetD 0 (s7 [5] []) .reject ∧
    ResetDiag (s7 [5] []).kern E7 (noCover := false) (noDeps := false) ∧
    (s7 [5] []).kern.Usable 2 ∧ (s7 [5] []).kern.D 2 = [5] ∧
    RunsTo K0 [] (b7i []) (s7 [] []) ∧ ResetD 0 (s7 [] []) (.ok (s7 [] [.reset 0])) ∧
    RunsTo K0 [] (b7i [] ++ [.reset 0]) (s7 [] [.reset 0]) ∧
    (s7 [] [.reset 0]).arenas[0]? = some ⟨4, 4, [5], []⟩ ∧
    (s7 [] [.reset 0]).kern.A[5]? = some ⟨.modify, some 4, [], .place 2, true⟩ :=
  ⟨runsTo (by decide), by decide, rejects (k := K0) (o := .reset 0) (by decide), by decide,
    by decide, by decide, runsTo (by decide), oks (k := K0) (L := s7 [] []) (o := .reset 0)
    (by decide), runsTo (by decide), by decide, by decide⟩

/-- **S1-HC-07**, first refusal of the derived computation `ResetD` with the covering block active
(Part XIV, §60). Its first step, O1 of `internal` in `Modify` over the storage, is already
`reject`: `modeOK` (§60.2) and `exclusive` (§60.3) fail; the check of §78.3 is not reached. This is
the computation; the contract is diagnosed in `HC07`. -/
theorem HC07_first :
    RunsTo K0 [] (b7i [5]) (s7 [5] []) ∧ footprint (s7 [5] []).kern.P 4 = [5] ∧
    DeriveStep E7.internal [5] .modify (s7 [5] []).kern .reject ∧
    DeriveDiag (s7 [5] []).kern E7.internal [5] .modify (modeOK := false) (exclusive := false) ∧
    ResetD 0 (s7 [5] []) .reject :=
  have h : DeriveStep E7.internal [5] .modify (s7 [5] []).kern .reject := .reject (by decide)
  ⟨runsTo (by decide), by decide, h, by decide, .derive (E := E7) (by decide) h⟩

/-- **S1-HC-07**, twin (§69, §78): after O12 of the value of the covering block, O19 is `ok`.
Expected and obtained: `ok`. -/
theorem HC07_twin : Runs K0 [] (b7i [5] ++ [.endUse 2, .reset 0]) := runsTo (by decide)

/-- **S1-HC-07**, first continuation of the `ok` O19 with the empty block active: O18 of the leaf
to the destination 3 (§77). Expected and obtained: `ok`. -/
theorem HC07_issue :
    RunsTo K0 [] (b7i [] ++ [.reset 0]) (s7 [] [.reset 0]) ∧
    IssueD K0 0 [5] 3 (s7 [] [.reset 0]) (.ok (s7 [] [.reset 0, .issue 0 [5] 3])) :=
  ⟨runsTo (by decide), oks (k := K0) (L := s7 [] [.reset 0]) (o := .issue 0 [5] 3) (by decide)⟩

/-- **S1-HC-07**, second continuation: O1 in `Observe` from the empty block 5 (§60.2). Expected:
`reject` on the leaf 5, `ok` on the empty region. Obtained: these; `within` and `modeOK` fail. -/
theorem HC07_derive :
    RunsTo K0 [] (b7i [] ++ [.reset 0]) (s7 [] [.reset 0]) ∧
    DeriveStep 5 [5] .observe (s7 [] [.reset 0]).kern .reject ∧
    DeriveDiag (s7 [] [.reset 0]).kern 5 [5] .observe (within := false) (modeOK := false) ∧
    Runs K0 [] (b7i [] ++ [.reset 0, .derive 5 [] .observe]) :=
  ⟨runsTo (by decide), .reject (by decide), by decide, runsTo (by decide)⟩

/-- **S1-HC-07**, third continuation: O12 of the arena value 0 (§69.2, last sentence). Expected:
`reject`, the step makes `internal` inactive and leaves the empty block active. Obtained:
`reject`; `keptDesc` alone fails. Twin: O12 of the holder 2 of the empty block, then O12 of 0,
`ok`. -/
theorem HC07_endUse :
    RunsTo K0 [] (b7i [] ++ [.reset 0]) (s7 [] [.reset 0]) ∧
    EndUseStep K0 0 (s7 [] [.reset 0]).kern .reject ∧
    EndUseDiag K0 (s7 [] [.reset 0]).kern 0 (keptDesc := false) ∧
    Runs K0 [] (b7i [] ++ [.reset 0, .endUse 2, .endUse 0]) :=
  ⟨runsTo (by decide), .reject (by decide), by decide, runsTo (by decide)⟩

/-- End of the first use of S1-HC-08 and reissue (§69, §78, §77): O12 of the block value 2, O19,
O18 of the same leaf 5 to the destination 3; the new block is the authority 7. -/
def e8 : List Op := [.endUse 2, .reset 0, .issue 0 [5] 3]

/-- **S1-HC-08** (reissue after an optional write; §66.1, §66.2, §78 `ok` effect, §86). Expected:
without a write by the first block the leaf is `Uninit` and its read by the new block is `reject`
(§66.1); with the write it is `Init`, its read by the new block is `ok` and its read by the old
block is `reject` (§66.2). Obtained: these; `init` alone fails in the first refusal; in the second
`init` holds, and `exercisable` and `effectivePresent` fail. Twin: the read by the new block 7
after the write. -/
theorem HC08 :
    RunsTo K0 [] (b7i [5] ++ e8) (s7 [5] e8) ∧ (s7 [5] e8).kern.I 5 = .uninit ∧
    (s7 [5] e8).kern.A[7]? = some ⟨.modify, some 4, [5], .place 3, true⟩ ∧
    Read3Step 7 [5] (s7 [5] e8).kern .reject ∧ ReadDiag (s7 [5] e8).kern 7 [5] (init := false) ∧
    RunsTo K0 [] (b7i [5] ++ .write 5 [5] :: e8) (s7 [5] (.write 5 [5] :: e8)) ∧
    (s7 [5] (.write 5 [5] :: e8)).kern.I 5 = .init ∧
    Read3Step 7 [5] (s7 [5] (.write 5 [5] :: e8)).kern (.ok (s7 [5] (.write 5 [5] :: e8)).kern) ∧
    ¬ (s7 [5] (.write 5 [5] :: e8)).kern.Active 5 ∧
    Read3Step 5 [5] (s7 [5] (.write 5 [5] :: e8)).kern .reject ∧
    ReadDiag (s7 [5] (.write 5 [5] :: e8)).kern 5 [5] (exercisable := false)
      (effectivePresent := false) :=
  ⟨runsTo (by decide), by decide, by decide, .reject (by decide), by decide, runsTo (by decide),
    by decide, .ok (by decide), by decide, .reject (by decide), by decide⟩

/-! ## Frames -/

/-- Setup of S1-HC-09 (§72, §63): `p3` (P = 1 owns Q = 2), then the derivatives `d` made by the
caller, a `Modify` derivative of the root of P passed as the parameter `a` to a callee with the
local 3, and O4 of P to this local. -/
def p9 (d : List Op) (a : Nat) : List Op :=
  p3 ++ d ++ [.derive 1 [1] .modify, .enter [a] [lf], .transfer 1 3]

/-- State of `p9` when the caller keeps the authority 3, an `Observe` derivative of the root of Q
over `r`, followed by `os`. -/
def s9 (r : List Nat) (os : List Op) : LState := final K0 [] (p9 [.derive 2 r .observe] 4 ++ os)

/-- **S1-HC-09** (owner moved to a shorter frame; §63, §72, §73.4). The callee moves P, which owns
Q, into its local; the caller keeps a derivative of the root of Q, empty or covering, in its frame,
an anchor of no place. Expected: O4 is `ok`, O7 is `reject`: the kept derivative has no surviving
active origin. Obtained: these; `origins` alone fails; the derivative 3 survives, its only origin 2
does not and `firstSurv` finds none. Twin: the same script without derivative, `ok`. -/
theorem HC09 :
    RunsTo K0 [] (p9 [.derive 2 [] .observe] 4) (s9 [] []) ∧
    (∀ q ∈ List.range (s9 [] []).kern.P.length, 3 ∉ (s9 [] []).kern.D q) ∧
    ExitStep K0 (s9 [] []).kern .reject ∧ ExitDiag K0 (s9 [] []).kern (origins := false) ∧
    Survives (s9 [] []).kern (s9 [] []).kern.F.tail 3 ∧ (s9 [] []).kern.ancs 3 = [2] ∧
    firstSurv (s9 [] []).kern (s9 [] []).kern.F.tail ((s9 [] []).kern.ancs 3) = none ∧
    RunsTo K0 [] (p9 [.derive 2 [2] .observe] 4) (s9 [2] []) ∧
    (∀ q ∈ List.range (s9 [2] []).kern.P.length, 3 ∉ (s9 [2] []).kern.D q) ∧
    ExitStep K0 (s9 [2] []).kern .reject ∧ ExitDiag K0 (s9 [2] []).kern (origins := false) ∧
    Survives (s9 [2] []).kern (s9 [2] []).kern.F.tail 3 ∧ (s9 [2] []).kern.ancs 3 = [2] ∧
    firstSurv (s9 [2] []).kern (s9 [2] []).kern.F.tail ((s9 [2] []).kern.ancs 3) = none ∧
    Runs K0 [] (p9 [] 3 ++ [.exit]) :=
  ⟨runsTo (by decide), by decide, .reject (by decide), by decide, by decide, by decide, by decide,
    runsTo (by decide), by decide, .reject (by decide), by decide, by decide, by decide,
    by decide, runsTo (by decide)⟩

/-- **S1-HC-09**, twin: from the state before O7, O4 of the local back to P, then O7 (§63, §73).
Expected: `ok` for the empty and for the covering derivative; the root of Q is held by P again, P
is `Init`, the derivative 3 is still active with its origin 2. Obtained: these. -/
theorem HC09_return :
    RunsTo K0 [] (p9 [.derive 2 [] .observe] 4 ++ [.transfer 3 1, .exit])
      (s9 [] [.transfer 3 1, .exit]) ∧
    (s9 [] [.transfer 3 1, .exit]).kern.A[2]? = some ⟨.modify, none, [2], .place 1, true⟩ ∧
    (s9 [] [.transfer 3 1, .exit]).kern.I 1 = .init ∧
    (s9 [] [.transfer 3 1, .exit]).kern.A[3]? = some ⟨.observe, some 2, [], .frame 1, true⟩ ∧
    RunsTo K0 [] (p9 [.derive 2 [2] .observe] 4 ++ [.transfer 3 1, .exit])
      (s9 [2] [.transfer 3 1, .exit]) ∧
    (s9 [2] [.transfer 3 1, .exit]).kern.A[2]? = some ⟨.modify, none, [2], .place 1, true⟩ ∧
    (s9 [2] [.transfer 3 1, .exit]).kern.I 1 = .init ∧
    (s9 [2] [.transfer 3 1, .exit]).kern.A[3]? = some ⟨.observe, some 2, [2], .frame 1, true⟩ :=
  ⟨runsTo (by decide), by decide, by decide, by decide, runsTo (by decide), by decide, by decide,
    by decide⟩

/-- State of `p9 d a` without its last step, O4 of P to the local 3. -/
def s9p (d : List Op) (a : Nat) : LState := final K0 [] (p9 d a).dropLast

/-- **S1-HC-09**, the tested `ok` steps (§63, §73). O4 of P to the local 3 of the callee is `ok`
with the empty derivative, with the covering one and without any; O7 is `ok` without derivative,
and, for both derivatives, after O4 back to P. -/
theorem HC09_step :
    (∀ c ∈ [([.derive 2 [] .observe], 4), ([.derive 2 [2] .observe], 4), ([], 3)],
      RunsTo K0 [] (p9 c.1 c.2).dropLast (s9p c.1 c.2) ∧
      p9 c.1 c.2 = (p9 c.1 c.2).dropLast ++ [.transfer 1 3] ∧
      TransferStep K0 1 3 (s9p c.1 c.2).kern (.ok (final K0 [] (p9 c.1 c.2)).kern)) ∧
    RunsTo K0 [] (p9 [] 3) (final K0 [] (p9 [] 3)) ∧
    ExitStep K0 (final K0 [] (p9 [] 3)).kern (.ok (final K0 [] (p9 [] 3 ++ [.exit])).kern) ∧
    ∀ r ∈ [[], [2]],
      RunsTo K0 [] (p9 [.derive 2 r .observe] 4 ++ [.transfer 3 1]) (s9 r [.transfer 3 1]) ∧
      ExitStep K0 (s9 r [.transfer 3 1]).kern (.ok (s9 r [.transfer 3 1, .exit]).kern) := by
  refine ⟨?_, runsTo (by decide),
    (oks (k := K0) (L := final K0 [] (p9 [] 3)) (o := .exit) (by decide)).1, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨runsTo (by decide), rfl, (oks (k := K0) (L := s9p _ _) (o := .transfer 1 3)
        (by decide)).1⟩, ⟨runsTo (by decide), rfl, (oks (k := K0) (L := s9p _ _)
        (o := .transfer 1 3) (by decide)).1⟩, runsTo (by decide), rfl,
      (oks (k := K0) (L := s9p _ _) (o := .transfer 1 3) (by decide)).1⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨runsTo (by decide), (oks (k := K0) (L := s9 [] _) (o := .exit) (by decide)).1⟩,
      runsTo (by decide), (oks (k := K0) (L := s9 [2] _) (o := .exit) (by decide)).1⟩

/-- Setup of S1-HC-10 (§72, §60): X = 0 initialized, destination 1; the callee receives the
parameters 2 (`Modify` on X) and 3 (`Modify` on 1) and derives from 2 the authority 4, `Observe`
over `r`. -/
def p10 (r : List Nat) : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .modify,
  .derive 1 [1] .modify, .enter [2, 3] [], .derive 2 r .observe]

/-- State of `p10 r` followed by `os`. -/
def s10 (r : List Nat) (os : List Op) : LState := final K0 [] (p10 r ++ os)

/-- **S1-HC-10** (surviving authority and mode of its origin; §43, §65, §67, §73.4). The callee
stores the empty observation 4 in the destination 1 of the caller, then returns. Expected: the
origin 2 of 4 dies with the frame and 4 is reanchored to the first surviving active origin of its
chain, here 0; an empty footprint leaves the effective mode of 0 unchanged (§43), and the write of
X by 0 is `ok`. Obtained: 2 is inactive; 4 is active, `Observe`, of empty footprint and origin 0,
held by 1 and an anchor of 1; 0 is effectively `Modify` on X; the write is `ok`. The conclusion
bears on the first surviving origin of this chain only. Twin: `HC10_unstored`. -/
theorem HC10 :
    RunsTo K0 [] (p10 [] ++ [.store 4 1]) (s10 [] [.store 4 1]) ∧
    (s10 [] [.store 4 1]).kern.ancs 4 = [2, 0] ∧
    RunsTo K0 [] (p10 [] ++ [.store 4 1, .exit]) (s10 [] [.store 4 1, .exit]) ∧
    ¬ (s10 [] [.store 4 1, .exit]).kern.Active 2 ∧
    (s10 [] [.store 4 1, .exit]).kern.A[4]? = some ⟨.observe, some 0, [], .place 1, true⟩ ∧
    (s10 [] [.store 4 1, .exit]).kern.D 1 = [4] ∧
    effective (s10 [] [.store 4 1, .exit]).kern 0 0 = some .modify ∧
    Runs K0 [] (p10 [] ++ [.store 4 1, .exit, .write 0 [0]]) :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), by decide, by decide, by decide, by decide,
    runsTo (by decide)⟩

/-- **S1-HC-10**, variant where the observation 4 covers X (§43, §66, §67). Expected: same
components with the footprint of X; 0 is effectively `Observe` on X, its read is `ok` and its write
`reject`. Obtained: these; `effectiveModify` and `exclusive` fail. Twin: O3 of 4 through its holder
1 (§62), after which 0 is effectively `Modify` and the write is `ok`. -/
theorem HC10_covering :
    RunsTo K0 [] (p10 [0] ++ [.store 4 1, .exit]) (s10 [0] [.store 4 1, .exit]) ∧
    ¬ (s10 [0] [.store 4 1, .exit]).kern.Active 2 ∧
    (s10 [0] [.store 4 1, .exit]).kern.A[4]? = some ⟨.observe, some 0, [0], .place 1, true⟩ ∧
    (s10 [0] [.store 4 1, .exit]).kern.D 1 = [4] ∧
    effective (s10 [0] [.store 4 1, .exit]).kern 0 0 = some .observe ∧
    Read3Step 0 [0] (s10 [0] [.store 4 1, .exit]).kern (.ok (s10 [0] [.store 4 1, .exit]).kern) ∧
    Write3Step 0 [0] (s10 [0] [.store 4 1, .exit]).kern .reject ∧
    WriteDiag (s10 [0] [.store 4 1, .exit]).kern 0 [0] (effectiveModify := false)
      (exclusive := false) ∧
    RunsTo K0 [] (p10 [0] ++ [.store 4 1, .exit, .release 4])
      (s10 [0] [.store 4 1, .exit, .release 4]) ∧
    effective (s10 [0] [.store 4 1, .exit, .release 4]).kern 0 0 = some .modify ∧
    Runs K0 [] (p10 [0] ++ [.store 4 1, .exit, .release 4, .write 0 [0]]) :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, .ok (by decide),
    .reject (by decide), by decide, runsTo (by decide), by decide, runsTo (by decide)⟩

/-- **S1-HC-10**, twin without O8 (§73 `ok` effect): the authority 4, still held by the frame that
exits, is released. Expected and obtained, for the empty and for the covering observation: 4 is
inactive and the write of X by 0 is `ok`. -/
theorem HC10_unstored :
    RunsTo K0 [] (p10 [] ++ [.exit]) (s10 [] [.exit]) ∧ ¬ (s10 [] [.exit]).kern.Active 4 ∧
    Runs K0 [] (p10 [] ++ [.exit, .write 0 [0]]) ∧
    RunsTo K0 [] (p10 [0] ++ [.exit]) (s10 [0] [.exit]) ∧ ¬ (s10 [0] [.exit]).kern.Active 4 ∧
    Runs K0 [] (p10 [0] ++ [.exit, .write 0 [0]]) :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), runsTo (by decide), by decide,
    runsTo (by decide)⟩

/-- **S1-HC-10**, the tested `ok` steps (§73, §67): O7 from the state where 1 stores the observation
4, empty or covering; then the write of X by 0 when 4 is empty. -/
theorem HC10_step :
    RunsTo K0 [] (p10 [] ++ [.store 4 1]) (s10 [] [.store 4 1]) ∧
    ExitStep K0 (s10 [] [.store 4 1]).kern (.ok (s10 [] [.store 4 1, .exit]).kern) ∧
    Write3Step 0 [0] (s10 [] [.store 4 1, .exit]).kern
      (.ok (s10 [] [.store 4 1, .exit, .write 0 [0]]).kern) ∧
    RunsTo K0 [] (p10 [0] ++ [.store 4 1]) (s10 [0] [.store 4 1]) ∧
    ExitStep K0 (s10 [0] [.store 4 1]).kern (.ok (s10 [0] [.store 4 1, .exit]).kern) :=
  ⟨runsTo (by decide), (oks (k := K0) (L := s10 [] [.store 4 1]) (o := .exit) (by decide)).1,
    (oks (k := K0) (L := s10 [] [.store 4 1, .exit]) (o := .write 0 [0]) (by decide)).1,
    runsTo (by decide), (oks (k := K0) (L := s10 [0] [.store 4 1]) (o := .exit) (by decide)).1⟩

/-! ## Splitting -/

/-- Setup of S1-HC-11 (§72, §60): structure 0 with the leaves a = 1 and b = 2; the parent p = 1, a
`Modify` derivative of the root over both. The state has the authorities 0 and 1 only. -/
def p11 : List Op := [.enter [] [lf, pt 0, pt 0], .derive 0 [1, 2] .modify]

/-- State of `p11` followed by `os`. -/
def s11 (os : List Op) : LState := final K0 [] (p11 ++ os)

/-- **S1-HC-11** (empty regions and overlap; §61.3, §61 `ok` effect). O2 of p from one state, under
the contract `K0`, which declares no disjointness. Expected: `ok` for `[[], [a]]`, `[[], [], [a]]`
and `[[a], [b]]`, with one fresh authority per region, the empty ones included; `reject` for
`[[a], [a]]`. Obtained: these; each region has its own new identity (2, 3 and, for three regions,
4), its footprint and the origin 1; `disjoint` alone fails in the refusal. -/
theorem HC11 :
    RunsTo K0 [] p11 (s11 []) ∧ (s11 []).kern.A.length = 2 ∧
    RunsTo K0 [] (p11 ++ [.split 1 [[], [1]]]) (s11 [.split 1 [[], [1]]]) ∧
    (s11 [.split 1 [[], [1]]]).kern.A.drop 2 =
      [⟨.modify, some 1, [], .frame 1, true⟩, ⟨.modify, some 1, [1], .frame 1, true⟩] ∧
    RunsTo K0 [] (p11 ++ [.split 1 [[], [], [1]]]) (s11 [.split 1 [[], [], [1]]]) ∧
    (s11 [.split 1 [[], [], [1]]]).kern.A.drop 2 =
      [⟨.modify, some 1, [], .frame 1, true⟩, ⟨.modify, some 1, [], .frame 1, true⟩,
        ⟨.modify, some 1, [1], .frame 1, true⟩] ∧
    RunsTo K0 [] (p11 ++ [.split 1 [[1], [2]]]) (s11 [.split 1 [[1], [2]]]) ∧
    (s11 [.split 1 [[1], [2]]]).kern.A.drop 2 =
      [⟨.modify, some 1, [1], .frame 1, true⟩, ⟨.modify, some 1, [2], .frame 1, true⟩] ∧
    SplitStep K0 1 [[1], [1]] (s11 []).kern .reject ∧
    SplitDiag K0 (s11 []).kern 1 [[1], [1]] (disjoint := false) :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), by decide, runsTo (by decide), by decide,
    runsTo (by decide), by decide, .reject (by decide), by decide⟩

/-- **S1-HC-11**, the tested `ok` steps (§61, §67): the three O2 from the state of `HC11`, and the
write of b by p after `[[], [a]]`. -/
theorem HC11_step :
    RunsTo K0 [] p11 (s11 []) ∧
    SplitStep K0 1 [[], [1]] (s11 []).kern (.ok (s11 [.split 1 [[], [1]]]).kern) ∧
    SplitStep K0 1 [[], [], [1]] (s11 []).kern (.ok (s11 [.split 1 [[], [], [1]]]).kern) ∧
    SplitStep K0 1 [[1], [2]] (s11 []).kern (.ok (s11 [.split 1 [[1], [2]]]).kern) ∧
    Write3Step 1 [2] (s11 [.split 1 [[], [1]]]).kern
      (.ok (s11 [.split 1 [[], [1]], .write 1 [2]]).kern) :=
  ⟨runsTo (by decide), (oks (k := K0) (L := s11 []) (o := .split 1 [[], [1]]) (by decide)).1,
    (oks (k := K0) (L := s11 []) (o := .split 1 [[], [], [1]]) (by decide)).1,
    (oks (k := K0) (L := s11 []) (o := .split 1 [[1], [2]]) (by decide)).1,
    (oks (k := K0) (L := s11 [.split 1 [[], [1]]]) (o := .write 1 [2]) (by decide)).1⟩

/-- **S1-HC-11**, writes by the parent after `[[], [a]]` (§43, §67). Expected: the write of b is
`ok`, that of a `reject`. Obtained: these; `effectiveModify` and `exclusive` fail. Twin: both writes
after O3 of the child 3, which covers a (`HC11_release`). -/
theorem HC11_write :
    RunsTo K0 [] (p11 ++ [.split 1 [[], [1]]]) (s11 [.split 1 [[], [1]]]) ∧
    Runs K0 [] (p11 ++ [.split 1 [[], [1]], .write 1 [2]]) ∧
    Write3Step 1 [1] (s11 [.split 1 [[], [1]]]).kern .reject ∧
    WriteDiag (s11 [.split 1 [[], [1]]]).kern 1 [1] (effectiveModify := false)
      (exclusive := false) :=
  ⟨runsTo (by decide), runsTo (by decide), .reject (by decide), by decide⟩

/-- `[[], [a]]`, O3 of the child 3, which covers a, then the writes of a and b by p. -/
def r11 : List Op := [.split 1 [[], [1]], .release 3, .write 1 [1], .write 1 [2]]

/-- **S1-HC-11**, O3 of the parent with the empty child 2 alone active (§62.3). Expected: both
writes of `r11` are `ok` (§67); O3(p) is `reject`; it is `ok` after O3 of the empty child.
Obtained: these; `noActiveDesc` alone fails. -/
theorem HC11_release :
    RunsTo K0 [] (p11 ++ r11) (s11 r11) ∧
    (s11 r11).kern.A[2]? = some ⟨.modify, some 1, [], .frame 1, true⟩ ∧
    ¬ (s11 r11).kern.Active 3 ∧ ReleaseStep 1 (s11 r11).kern .reject ∧
    ReleaseDiag (s11 r11).kern 1 (noActiveDesc := false) ∧
    Runs K0 [] (p11 ++ (r11 ++ [.release 2, .release 1])) :=
  ⟨runsTo (by decide), by decide, by decide, .reject (by decide), by decide, runsTo (by decide)⟩

end Ern.Corpus.S1HC
