import Ern.ConcurrencyModel.WitnessCapacity
import Ern.ConcurrencyModel.WitnessFrames
import Ern.ConcurrencyModel.WitnessSafeExec
import Ern.Corpus.ConcurrencyMutex
import Ern.Corpus.MM3H

/-!
# Corpus S2-HC: adversarial cases S2-HC-01 to S2-HC-10, S2-HC-16, S2-HC-17 (test module)

Machine and interface targets of the adversarial cases on
`specs/ERN_Concurrency_Model_Specification_v0.1.md` (clauses `C…`), with the clauses of
`specs/ERN_Memory_Model_Specification_v0.1.md` (`Spec 1 §…`) that they inherit. The event-graph
targets are in `Ern.Corpus.S2HCE`. This is a test module: no model module imports it.

Every expected verdict is fixed by the clause its docstring cites; a docstring gives the clauses,
the expected and the obtained verdicts, and the twin. Each statement is about the states it names.

* Reach: an `EncapsulatedTrace` from the named initial state (Spec 1 §47), or an `EncapRun` with its
  initial state and its last state. The refused probes extend no trace. The states between the
  phases of a by-value `spawn` (C5) and the prospective state of C17.4 are states of a computation:
  no reach is claimed for them.
* Verdict of a step: an outcome of the relation of the step. For a legal request that is not
  enabled, no outcome and no labelled step (C8, C16.2). "Admitted" means that the step also
  satisfies `EncapStep` (C22) with the same end states; "excluded", that it is `ok` and that a
  component of `EncapStep` fails, the three being evaluated.
* Cause of a refusal: the propositions `…Diag` below restate the fields of the precondition
  structures one by one, without assuming the refused precondition; the flags set to `false` are
  exactly the fields that fail, and the refusal is deduced from one of them.
* Contexts: P is the context 0. The identities of places, authorities, frames and contexts are list
  indices. "Authority that comes from an acquisition" is an authority created by `acquire`; the
  registry records at most one grant per entry (C14.2).

Twins that are not the same sequence without the faulty element:
* another argument of the same step, from the same state: `HC01_probes` (the authority 1), `HC03`
  (the grant), `HC07_ordered` (the order of the transfers), `HC08_twins`, third contrast (no
  parameter);
* another earlier derivation: `HC01T_guarded` (`slot` also observed), `HC08_twins`, first and second
  contrasts, `HC10` (one `Modify` derivation), `HC16_covering` (the block on a leaf), `witness_4c`
  and `R22` (a covering footprint);
* further steps before the tested step: `HC01_ends` (O3 of the grant), `HC02_join`, `HC09_twin`,
  `HC16_join`, `HC04_rederived`, `HC17_branches` (O3 of the grant);
* another step at the same position: `HC01_unlock` (`unlock` instead of the recovery),
  `HC01_abandoned` (O3 of the grant before the recovery), `HC05_twin` (the recovery before the
  acquisition).

Test contracts: `kMutex` and `kFrames` are those of the witnesses; `kTwoPos` and `kConf` are local.
Each keeps the other choices of `testKS`: nothing declared disjoint, nothing pinned, every
allocation satisfiable. A contract grants the classes it names; that an implementation deserves them
is outside these tests. Spec 1 §62.5 is not represented by `ReleasePre` and is not tested by any O3
below.
-/

namespace Ern.Corpus.S2HC

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.Corpus.Concurrency
open Ern.Corpus.MM3H (EndUseKeptDesc)

variable {pm : ProviderMeta}

/-! ## Diagnosis of the preconditions

One proposition per precondition structure. `XDiag … (f := false)` states that every field of the
structure holds except `f`, which fails; `…_iff_diag` states that the structure is the
conjunction of the fields so restated. A refusal is deduced from a field whose flag is `false`. -/

section Diag
variable (k : K) (s : S3) (t : SC) (c : Nat)

/-- The fields of `DerivePre` (Spec 1 §60.1–§60.4), in order: each holds iff its flag is `true`. -/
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
/-- Decidability of `DeriveDiag` (Spec 1 §60). -/
instance (src : Nat) (region : List Nat) (m : Mode) (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : Bool) :
    Decidable (DeriveDiag s src region m f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈) :=
  inferInstance

/-- The fields of `ReleasePre` (Spec 1 §62.1–§62.4), in order: each holds iff its flag is
`true`. -/
abbrev ReleaseDiag (a : Nat)
    (active derived holderRight noActiveDesc anchors : Bool := true) : Prop :=
  (s.Active a ↔ active = true) ∧
  (OptP (s.A[a]?) (fun y => y.origin ≠ none) False ↔ derived = true) ∧
  (OptP (s.A[a]?) (fun y => HolderRight s y.holder) False ↔ holderRight = true) ∧
  ((∀ j ∈ List.range s.A.length, a ∈ s.ancs j → ¬ s.Active j) ↔ noActiveDesc = true) ∧
  ((∀ q ∈ List.range s.P.length, s.Usable q → a ∈ s.D q →
    (s.A[a]?).map (·.holder) = some (.place q)) ↔ anchors = true)

/-- The fields of `Read3Pre` (Spec 1 §66.1–§66.3), in order: each holds iff its flag is `true`. -/
abbrev ReadDiag (a : Nat) (ls : List Nat)
    (usable init exercisable effectivePresent anchorsValid : Bool := true) : Prop :=
  ((∀ l ∈ ls, LeafOfUsable s l) ↔ usable = true) ∧ ((∀ l ∈ ls, s.I l = .init) ↔ init = true) ∧
  (s.ExercisableAt a .observe ↔ exercisable = true) ∧
  ((∀ l ∈ ls, effective s a l ≠ none) ↔ effectivePresent = true) ∧
  ((∀ l ∈ ls, DepsValid s l) ↔ anchorsValid = true)

/-- The fields of `Write3Pre` (Spec 1 §67.1–§67.3), in order: each holds iff its flag is
`true`. -/
abbrev WriteDiag (a : Nat) (ls : List Nat)
    (usable exercisable effectiveModify exclusive anchorsValid : Bool := true) : Prop :=
  ((∀ l ∈ ls, LeafOfUsable s l) ↔ usable = true) ∧
  (s.ExercisableAt a .modify ↔ exercisable = true) ∧
  ((∀ l ∈ ls, effective s a l = some .modify) ↔ effectiveModify = true) ∧
  ((∀ l ∈ ls, ∀ b ∈ List.range s.A.length, b ≠ a → effective s b l = none) ↔
    exclusive = true) ∧
  ((∀ l ∈ ls, DepsValid s l) ↔ anchorsValid = true)

/-- The fields of `EndUsePre` (Spec 1 §69.1–§69.4), in order: each holds iff its flag is
`true`. -/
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

/-- The fields of `Arena.ResetPre` (Spec 1 §78.1–§78.3), in order: each holds iff its flag is
`true`. -/
abbrev ResetDiag (E : Arena.ArenaEntry) (live metaRight noCover noDeps : Bool := true) : Prop :=
  (s.Active E.internal ↔ live = true) ∧ (Arena.MetaRight s E ↔ metaRight = true) ∧
  ((∀ j ∈ List.range s.A.length, E.internal ∈ s.ancs j → s.Active j →
    ∀ l ∈ s.afp j, l ∉ footprint s.P E.storage) ↔ noCover = true) ∧
  (Arena.ResetNoDeps s E ↔ noDeps = true)

/-- C18.1–C18.4 for the entry `e` and the acting context `c`, in order (`ResetLockPre`): each holds
iff its flag is `true`. -/
abbrev ResetLockDiag (e : SyncEntry) (guardedRight noCovering control ctrlRight : Bool := true) :
    Prop :=
  ((t.view c).ExercisableAt e.guarded .modify ↔ guardedRight = true) ∧
  (NoCoveringDesc t e.guarded ↔ noCovering = true) ∧
  (OptP (ControlOf mutexLayout t e) (fun ctl => t.flat.Usable ctl ∧ isLeaf t.P ctl) False ↔
    control = true) ∧
  (CtrlRight mutexLayout t e (t.view c).top ↔ ctrlRight = true)

/-- The fields of `ExitPreC` (C6; Spec 1 §73.1–§73.5), in order: each holds iff its flag is
`true`. -/
abbrev ExitDiag (hasCaller anchors origins notPinned anchorOrderHeld : Bool := true) : Prop :=
  ((t.stk c).tail ≠ [] ↔ hasCaller = true) ∧
  ((∀ q ∈ List.range t.P.length, ({ t.view c with F := (t.view c).F.tail } : S3).Usable q →
    ∀ x ∈ t.D q, firstSurv (t.view c) (t.view c).F.tail (x :: (t.view c).ancs x) ≠ none) ↔
    anchors = true) ∧
  ((∀ a ∈ List.range t.A.length, Survives (t.view c) (t.view c).F.tail a →
    (t.view c).org a ≠ none → firstSurv (t.view c) (t.view c).F.tail ((t.view c).ancs a) ≠ none) ↔
    origins = true) ∧
  ((∀ q ∈ List.range t.P.length, (t.view c).Usable q →
    ¬ ({ t.view c with F := (t.view c).F.tail } : S3).Usable q →
    ∀ l ∈ footprint t.P q, (t.view c).pin l = false ∧ ¬ k.Pinned l) ↔ notPinned = true) ∧
  (AnchorOrderHeldC (exitEffC t c) ↔ anchorOrderHeld = true)

/-- The fields of `TermPre` (C7; Spec 1 §73.1–§73.5), in order: each holds iff its flag is
`true`. -/
abbrev TermDiag (nonInitial initialOnly hasParent anchors origins notPinned anchorOrderHeld :
    Bool := true) : Prop :=
  (c ≠ 0 ↔ nonInitial = true) ∧ ((t.stk c).length = 1 ↔ initialOnly = true) ∧
  (OptP (t.ctxParent c) (fun p => p ∈ t.frames ∧ p ∉ t.stk c) False ↔ hasParent = true) ∧
  ((∀ q ∈ List.range t.P.length, ({ t.view c with F := (t.view c).F.tail } : S3).Usable q →
    ∀ x ∈ t.D q, firstSurv (t.view c) (t.view c).F.tail (x :: (t.view c).ancs x) ≠ none) ↔
    anchors = true) ∧
  ((∀ a ∈ List.range t.A.length, Survives (t.view c) (t.view c).F.tail a →
    (t.view c).org a ≠ none → firstSurv (t.view c) (t.view c).F.tail ((t.view c).ancs a) ≠ none) ↔
    origins = true) ∧
  ((∀ q ∈ List.range t.P.length, (t.view c).Usable q →
    ¬ ({ t.view c with F := (t.view c).F.tail } : S3).Usable q →
    ∀ l ∈ footprint t.P q, (t.view c).pin l = false ∧ ¬ k.Pinned l) ↔ notPinned = true) ∧
  (AnchorOrderHeldC (termEffC t c) ↔ anchorOrderHeld = true)

/-- The fields of `ValTransferPre` (C5.2, C5 items 1–4; Spec 1 §63.1–§63.6, §63.8), in order: each
holds iff its flag is `true`. -/
abbrev ValTransferDiag (fin : S3) (src dst : Nat)
    (srcUsable dstUsable srcRight sameShape srcInit dstUninit disjoint noOutsideDerived notPinned
      depsValid noSelfLock : Bool := true) : Prop :=
  ((t.view c).Usable src ↔ srcUsable = true) ∧ ((t.view c).Usable dst ↔ dstUsable = true) ∧
  (HasRight (t.view c) .modify src ↔ srcRight = true) ∧
  (SameShape (t.view c).P src dst ↔ sameShape = true) ∧
  ((∀ l ∈ footprint (t.view c).P src, (t.view c).I l = .init) ↔ srcInit = true) ∧
  ((∀ l ∈ footprint (t.view c).P dst, (t.view c).I l = .uninit) ↔ dstUninit = true) ∧
  (¬ overlap (t.view c).P src dst ↔ disjoint = true) ∧
  ((∃ g ∈ List.range (t.view c).A.length, Grounds (t.view c) .modify src g ∧
    ∀ j ∈ List.range (t.view c).A.length, ActiveDerivedOutside (t.view c) src j →
      RightChain (t.view c) g j) ↔ noOutsideDerived = true) ∧
  ((∀ l ∈ footprint (t.view c).P src, ¬ k.Pinned l ∧ (t.view c).pin l = false) ↔
    notPinned = true) ∧
  ((∀ x ∈ movedDeps (t.view c) src, (t.view c).Active x) ↔ depsValid = true) ∧
  ((∀ j ∈ List.range (t.view c).A.length,
    OptP ((t.view c).A[j]?) (fun y => heldIn (t.view c).P src y.holder) False → ¬ SelfLock fin j) ↔
    noSelfLock = true)

set_option synthInstance.maxSize 1024 in
/-- Decidability of `ValTransferDiag` (C5). -/
instance [DecidablePred k.Pinned] (fin : S3) (src dst : Nat)
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ : Bool) :
    Decidable (ValTransferDiag k t c fin src dst f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁) :=
  inferInstance

/-- The fields of `SpawnValPre` (C4.1, C4.3, C4.5, C5.1–C5.4, C5 items 1–5), in order: each holds
iff its flag is `true`. -/
abbrev SpawnValDiag (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat))
    (creatorLive params localsOK freshDst transfers paramsApart paramsAtYield anchorOrder
      dstUsableAfter originHidden anchorOrderHeld : Bool := true) : Prop :=
  (t.stk c ≠ [] ↔ creatorLive = true) ∧
  ((∀ a ∈ ps, OptP ((t.view c).A[a]?) (fun y => y.active = true ∧
    y.holder = .frame (t.view c).top ∧ y.origin ≠ none) False) ↔ params = true) ∧
  (ShapeOK t.P.length ls.toShape ↔ localsOK = true) ∧
  ((∀ v ∈ vs, FreshRootLocal t ls v.2) ↔ freshDst = true) ∧
  (ValTransfersPre k (spawnValEff t c ps ls vs).flat c (spawnCreate t c ls) vs ↔
    transfers = true) ∧
  ((∀ a ∈ ps, ∀ v ∈ vs, ∀ l ∈ (t.view c).afp a, l ∉ footprint t.P v.1) ↔ paramsApart = true) ∧
  ((∀ a ∈ ps, OptP (((transfersEff c (spawnCreate t c ls) vs).view c).A[a]?) (fun y =>
    y.active = true ∧ y.holder = .frame ((transfersEff c (spawnCreate t c ls) vs).view c).top ∧
      y.origin ≠ none) False) ↔ paramsAtYield = true) ∧
  (AnchorOrderC (spawnValEff t c ps ls vs) ↔ anchorOrder = true) ∧
  ((∀ v ∈ vs, (spawnValEff t c ps ls vs).flat.Usable v.2) ↔ dstUsableAfter = true) ∧
  ((∀ p ∈ ps, ParamOriginHidden ((spawnValEff t c ps ls vs).view t.C.length) p) ↔
    originHidden = true) ∧
  (AnchorOrderHeldC (spawnValEff t c ps ls vs) ↔ anchorOrderHeld = true)

set_option synthInstance.maxSize 1024 in
/-- Decidability of `SpawnValDiag` (C4, C5). -/
instance [DecidablePred k.Pinned] (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat))
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ : Bool) :
    Decidable (SpawnValDiag k t c ps ls vs f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁) :=
  inferInstance

variable {k s t c}

/-- `DerivePre` is the conjunction of the fields of `DeriveDiag` (Spec 1 §60). -/
theorem derivePre_iff_diag {src : Nat} {r : List Nat} {m : Mode} :
    DerivePre s src r m ↔ DeriveDiag s src r m :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl, iff_of_true f rfl, iff_of_true g rfl, iff_of_true h rfl⟩,
   fun ⟨a, b, c, d, e, f, g, h⟩ =>
    ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl, g.2 rfl, h.2 rfl⟩⟩

/-- `ReleasePre` is the conjunction of the fields of `ReleaseDiag` (Spec 1 §62). -/
theorem releasePre_iff_diag {a : Nat} : ReleasePre s a ↔ ReleaseDiag s a :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `Read3Pre` is the conjunction of the fields of `ReadDiag` (Spec 1 §66). -/
theorem read3Pre_iff_diag {a : Nat} {ls : List Nat} : Read3Pre s a ls ↔ ReadDiag s a ls :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `Write3Pre` is the conjunction of the fields of `WriteDiag` (Spec 1 §67). -/
theorem write3Pre_iff_diag {a : Nat} {ls : List Nat} : Write3Pre s a ls ↔ WriteDiag s a ls :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `EndUsePre` is the conjunction of the fields of `EndUseDiag` (Spec 1 §69). -/
theorem endUsePre_iff_diag {p : Nat} : EndUsePre k s p ↔ EndUseDiag k s p :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl, iff_of_true f rfl⟩,
   fun ⟨a, b, c, d, e, f⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl⟩⟩

/-- `Arena.ResetPre` is the conjunction of the fields of `ResetDiag` (Spec 1 §78). -/
theorem resetPre_iff_diag {E : Arena.ArenaEntry} : Arena.ResetPre s E ↔ ResetDiag s E :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl⟩,
   fun ⟨a, b, c, d⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl⟩⟩

/-- For a registered entry, `ResetLockPre` is the conjunction of the fields of `ResetLockDiag`
(C18). -/
theorem resetLockPre_iff_diag {reg : SyncReg} {i : Nat} {e : SyncEntry} (hi : reg[i]? = some e) :
    ResetLockPre mutexLayout t reg c i ↔ ResetLockDiag t c e :=
  ⟨fun ⟨e', hi', a, b, c, d⟩ => by
    cases hi.symm.trans hi'
    exact ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl, iff_of_true d rfl⟩,
   fun ⟨a, b, c, d⟩ => ⟨e, hi, a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl⟩⟩

/-- `ExitPreC` is the conjunction of the fields of `ExitDiag` (C6; Spec 1 §73). -/
theorem exitPre_iff_diag : ExitPreC k t c ↔ ExitDiag k t c :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl⟩⟩

/-- `TermPre` is the conjunction of the fields of `TermDiag` (C7; Spec 1 §73). -/
theorem termPre_iff_diag : TermPre k t c ↔ TermDiag k t c :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl, iff_of_true c rfl,
    iff_of_true d rfl, iff_of_true e rfl, iff_of_true f rfl, iff_of_true g rfl⟩,
   fun ⟨a, b, c, d, e, f, g⟩ =>
    ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl, f.2 rfl, g.2 rfl⟩⟩

/-- `ValTransferPre` is the conjunction of the fields of `ValTransferDiag` (C5). -/
theorem valTransferPre_iff_diag {fin : S3} {src dst : Nat} :
    ValTransferPre k fin t c src dst ↔ ValTransferDiag k t c fin src dst :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, l⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl,
    iff_of_true c rfl, iff_of_true d rfl, iff_of_true e rfl, iff_of_true f rfl, iff_of_true g rfl,
    iff_of_true h rfl, iff_of_true i rfl, iff_of_true j rfl, iff_of_true l rfl⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, l⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl,
    f.2 rfl, g.2 rfl, h.2 rfl, i.2 rfl, j.2 rfl, l.2 rfl⟩⟩

/-- `SpawnValPre` is the conjunction of the fields of `SpawnValDiag` (C4, C5). -/
theorem spawnValPre_iff_diag {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} :
    SpawnValPre k t c ps ls vs ↔ SpawnValDiag k t c ps ls vs :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, l⟩ => ⟨iff_of_true a rfl, iff_of_true b rfl,
    iff_of_true c rfl, iff_of_true d rfl, iff_of_true e rfl, iff_of_true f rfl, iff_of_true g rfl,
    iff_of_true h rfl, iff_of_true i rfl, iff_of_true j rfl, iff_of_true l rfl⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, l⟩ => ⟨a.2 rfl, b.2 rfl, c.2 rfl, d.2 rfl, e.2 rfl,
    f.2 rfl, g.2 rfl, h.2 rfl, i.2 rfl, j.2 rfl, l.2 rfl⟩⟩

end Diag

/-! ## Tools -/

/-- The contract of the reference mutex (`kMutex`), as a contract of Spec 1 §48. -/
abbrev km : K := kMutex.toK

/-- The registry with the only entry `⟨2, some g⟩`. -/
abbrev regG2 (g : Nat) : SyncReg := [⟨2, some g⟩]

/-- Proves `EncapStep` on concrete states (C22): the three components are decided. -/
macro "decide_encap" : tactic =>
  `(tactic| exact ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩)

/-- A legal and not enabled `acquire` has no outcome and no labelled step (C8, C16.2). -/
theorem acquire_blocked {ks : KShared} {s : SC} {reg : SyncReg} {ar : ArenaReg} {c i : Nat}
    (h : AcquireNotEnabled mutexLayout s reg c i) :
    (∀ o, ¬ AcquireOutcome ks mutexLayout s reg c i o) ∧
      ∀ st', ¬ LStep ks mutexLayout (.acquire c i) (s, reg, ar) st' := by
  obtain ⟨⟨e, hi, hl, hc, ha, -⟩, e', hi', hg⟩ := h
  cases hi.symm.trans hi'
  have hok : ∀ st', ¬ AcquireOk ks mutexLayout s reg c i st' := fun st' ⟨x, hx, hs, _⟩ => by
    cases hi.symm.trans hx; exact hg hs.2.1
  refine ⟨fun o ho => ?_, fun st' hs => by cases hs with | acquire hs => exact hok _ hs⟩
  cases ho with
  | ok h => exact hok _ h
  | reject h =>
    rcases h with h | ⟨x, hx, h⟩
    · cases hi.symm.trans h
    · cases hi.symm.trans hx
      rcases h with h | h | h | h
      · exact h hl
      · exact h hc
      · exact h ha
      · exact hg h.1

/-- A field whose flag is `false` fails. -/
theorem no {p : Prop} (h : p ↔ false = true) (hp : p) : False := nomatch h.1 hp

/-- The contract of the frame witnesses (`kFrames`), as a contract of Spec 1 §48. -/
abbrev kf : K := kFrames.toK

/-- A refused by-value composite publishes nothing: no `ok` outcome and no labelled step (C5). -/
theorem spawnVal_blocked {ks : KShared} {L : MutexLayout} {s : SC} {reg : SyncReg} {ar : ArenaReg}
    {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)}
    (hn : ¬ SpawnValPre ks.toK s c ps ls vs) :
    (∀ s', ¬ SpawnValStep ks.toK s c ps ls vs (.ok s')) ∧
      ∀ st', ¬ LStep ks L (.spawnVal c ps ls vs) (s, reg, ar) st' :=
  ⟨fun _ h => hn (Guarded.ok_iff.1 h).1, fun _ h => by
    cases h with | spawnVal h => exact hn (Guarded.ok_iff.1 h).1⟩

/-- The active authorities of direct origin `g` (Spec 1 §42). In `HC01` and `HC01T` every authority
of origin `guarded` is created by an `acquire` (C15, C16). -/
def activeFrom (s : SC) (g : Nat) : List Nat :=
  (List.range s.A.length).filter fun j => decide (s.flat.Active j ∧ s.flat.org j = some g)

/-! ## S2-HC-01 -/

/-- Step 1: `guarded := derive(root_T, Modify, ∅)`, authority 2 (O1). -/
def e1 : SC := m0.set (deriveEff (m0.view 0) 1 [] .modify)
/-- Step 2: `store(guarded, slot)` (O8). -/
def e2 : SC := storeEffC e1 0 2 1
/-- Step 4: `acquire(e)`: the grant 3 (C16). -/
def e3 : SC := deriveSyncEff e2 0 2
/-- Step 6: `acquire(e)` after the recovery: the grant 4 (C16). -/
def e4 : SC := deriveSyncEff e3 0 2
/-- Step 7: `unlock(e)` of the grant 4 (C17). -/
def e5 : SC := prospectiveUnlock e4 0 4
/-- `release` of the grant 3 from the state of step 4 or 5 (O3). -/
def e3r : SC := e3.set (releaseEff (e3.view 0) 3)

/-- Steps 1–4 of `HC01`. -/
def hc01L4 : List Label :=
  [.kernel 0 (.derive 1 [] .modify), .kernel 0 (.store 2 1), .newMutex 0 2, .acquire 0 0]

/-- **S2-HC-01**, reach: steps 1–4 (O1, O8, C13, C16), each `ok` and satisfying `EncapStep`
(C22). -/
theorem HC01_trace4 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc01L4
    (e3, regG2 3, []) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (e2, regFree)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap)
    (.acquire (st' := (e3, regG2 3)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) .nil

/-- **S2-HC-01**, reach: steps 1–5, the fifth being the recovery (C18). -/
theorem HC01_trace5 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc01L4 ++ [.resetLock 0 0]) (e3, regFree, []) :=
  HC01_trace4.snoc (by decide_encap) (.resetLock (st' := (e3, regFree))
    ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩)

/-- **S2-HC-01**, reach: steps 1–6, the sixth being the reacquisition (C16). -/
theorem HC01_trace6 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc01L4 ++ [.resetLock 0 0] ++ [.acquire 0 0]) (e4, regG2 4, []) :=
  HC01_trace5.snoc (by decide_encap)
    (.acquire (st' := (e4, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)

/-- **S2-HC-01**, reach: steps 1–7, the seventh being the release of the grant 4 (C17). -/
theorem HC01_trace7 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc01L4 ++ [.resetLock 0 0] ++ [.acquire 0 0] ++ [.unlock 0 0]) (e5, regFree, []) :=
  HC01_trace6.snoc (by decide_encap) (.unlock (st' := (e5, regFree))
    ⟨⟨2, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩)

/-- **S2-HC-01**, states (C12, C14–C18, C22). The reference mutex with `guarded` derived on ∅:
`derive`, `store`, `newMutex`, `acquire`, `resetLock`, `acquire`, `unlock`, all by context 0.
Expected: the seven steps `ok` and admitted; after steps 4, 5, 6 and 7 the recorded grant is `some
3`, `none`, `some 4`, `none`, and the active authorities that come from acquisitions are 3; 3; 3 and
4; 3. At step 5 the four conditions of C18 hold while the recorded grant 3 is active, its footprint
being empty: C18.2 is about covering, not about activity. Obtained: as expected. After step 6 there
are two active authorities that come from acquisitions and one recorded grant. Twins: `witness_4c`
(`guarded` covering `T`, the grant active: `resetLock` is `reject`, C18.2 alone failing),
`HC01_abandoned`, `HC01_unlock`. -/
theorem HC01 :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc01L4 ++ [.resetLock 0 0] ++ [.acquire 0 0] ++ [.unlock 0 0]) (e5, regFree, []) ∧
    opStepC km (.derive 1 [] .modify) 0 m0 (.ok e1) ∧ opStepC km (.store 2 1) 0 e1 (.ok e2) ∧
    NewMutexOutcome km mutexLayout [] e2 [] 0 2 (.ok (e2, regFree)) ∧
    AcquireOutcome kMutex mutexLayout e2 regFree 0 0 (.ok (e3, regG2 3)) ∧
    ResetLockOutcome mutexLayout e3 (regG2 3) 0 0 (.ok (e3, regFree)) ∧
    AcquireOutcome kMutex mutexLayout e3 regFree 0 0 (.ok (e4, regG2 4)) ∧
    UnlockOutcome mutexLayout e4 (regG2 4) 0 0 (.ok (e5, regFree)) ∧
    activeFrom e3 2 = [3] ∧ activeFrom e4 2 = [3, 4] ∧ activeFrom e5 2 = [3] ∧
    e3.flat.afp 2 = [] ∧ e3.flat.afp 3 = [] ∧ ResetLockDiag e3 0 ⟨2, some 3⟩ :=
  ⟨HC01_trace7, ⟨_, .ok (by decide), rfl⟩, .ok (by decide), .ok ⟨by decide, rfl⟩,
    .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **S2-HC-01**, probes in the state after step 5 (`HC01_trace5`; C17.1; Spec 1 §43, §60.2, §62.3,
§66.2, §67.1, §67.2, §69.2). Expected and obtained: through the grant 3 on the leaf of `T`, O1 in
`Observe` is `reject`, `within` and `modeOK` failing; O9 is `reject`, `effectivePresent` alone
failing; O10 is `reject`, `effectiveModify` and `exclusive` failing; O1 through 3 on ∅ is `ok`. O9
and O10 of `T` through the root authority 1 are `ok` and admitted, two branches of the same state.
`unlock` is `reject`: the entry is live and records no grant (C17.1). O3 of `guarded` is `reject`,
`noActiveDesc` alone failing; O12 of `slot` and O12 of `M` are `reject`, `keptDesc` alone failing.
Twin of the refused accesses: the same accesses through the authority 1. -/
theorem HC01_probes :
    opStepC km (.derive 3 [3] .observe) 0 e3 .reject ∧
    DeriveDiag (e3.view 0) 3 [3] .observe (within := false) (modeOK := false) ∧
    opStepC km (.read 3 [3]) 0 e3 .reject ∧
    ReadDiag (e3.view 0) 3 [3] (effectivePresent := false) ∧
    opStepC km (.write 3 [3]) 0 e3 .reject ∧
    WriteDiag (e3.view 0) 3 [3] (effectiveModify := false) (exclusive := false) ∧
    opStepC km (.derive 3 [] .observe) 0 e3
      (.ok (e3.set (deriveEff (e3.view 0) 3 [] .observe))) ∧
    EncapStep pm kMutex mutexLayout (e3, regFree, []) (.kernel 0 (.derive 3 [] .observe))
      (e3.set (deriveEff (e3.view 0) 3 [] .observe), regFree, []) ∧
    opStepC km (.read 1 [3]) 0 e3 (.ok e3) ∧
    EncapStep pm kMutex mutexLayout (e3, regFree, []) (.kernel 0 (.read 1 [3])) (e3, regFree, []) ∧
    opStepC km (.write 1 [3]) 0 e3 (.ok (e3.set (write3Eff (e3.view 0) [3]))) ∧
    EncapStep pm kMutex mutexLayout (e3, regFree, []) (.kernel 0 (.write 1 [3]))
      (e3.set (write3Eff (e3.view 0) [3]), regFree, []) ∧
    UnlockOutcome mutexLayout e3 regFree 0 0 .reject ∧ regFree[0]? = some ⟨2, none⟩ ∧
    (⟨2, none⟩ : SyncEntry).Live e3 ∧
    opStepC km (.release 2) 0 e3 .reject ∧ ReleaseDiag (e3.view 0) 2 (noActiveDesc := false) ∧
    opStepC km (.endUse 1) 0 e3 .reject ∧ EndUseDiag km (e3.view 0) 1 (keptDesc := false) ∧
    opStepC km (.endUse 0) 0 e3 .reject ∧ EndUseDiag km (e3.view 0) 0 (keptDesc := false) := by
  have d1 : DeriveDiag (e3.view 0) 3 [3] .observe (within := false) (modeOK := false) := by decide
  have d2 : ReadDiag (e3.view 0) 3 [3] (effectivePresent := false) := by decide
  have d3 : WriteDiag (e3.view 0) 3 [3] (effectiveModify := false) (exclusive := false) := by
    decide
  have d4 : ReleaseDiag (e3.view 0) 2 (noActiveDesc := false) := by decide
  have d5 : EndUseDiag km (e3.view 0) 1 (keptDesc := false) := by decide
  have d6 : EndUseDiag km (e3.view 0) 0 (keptDesc := false) := by decide
  exact ⟨⟨_, .reject fun h => no d1.2.2.2.2.1 h.within, rfl⟩, d1,
    ⟨_, .reject fun h => no d2.2.2.2.1 h.effectivePresent, rfl⟩, d2,
    ⟨_, .reject fun h => no d3.2.2.1 h.effectiveModify, rfl⟩, d3,
    ⟨_, .ok (by decide), rfl⟩, by decide_encap, ⟨_, .ok (by decide), rfl⟩, by decide_encap,
    ⟨_, .ok (by decide), rfl⟩, by decide_encap,
    .reject (fun ⟨e, g, he, _, hg, _⟩ => by cases he; cases hg), rfl, by decide,
    ⟨_, .reject fun h => no d4.2.2.2.1 h.noActiveDesc, rfl⟩, d4,
    ⟨_, .reject fun h => no d5.2.2.2.1 h.keptDesc, rfl⟩, d5,
    ⟨_, .reject fun h => no d6.2.2.2.1 h.keptDesc, rfl⟩, d6⟩

/-- **S2-HC-01**, ends (C12; Spec 1 §62, §69.2). Expected and obtained: O12 of `slot` and O12 of `M`
are `reject`, `keptDesc` alone failing, after step 6 and after step 7 (`HC01_trace6`,
`HC01_trace7`). Twin: from the state after step 5, O3 of the grant 3 is `ok` and admitted; then O12
of `slot` is `ok` and, in another branch of the same state, O12 of `M` is `ok`, both admitted; after
each of them the entry is not live. Spec 1 §62.5 is not represented by the model and is not tested
by this O3. -/
theorem HC01_ends :
    opStepC km (.endUse 1) 0 e4 .reject ∧ EndUseDiag km (e4.view 0) 1 (keptDesc := false) ∧
    opStepC km (.endUse 0) 0 e4 .reject ∧ EndUseDiag km (e4.view 0) 0 (keptDesc := false) ∧
    opStepC km (.endUse 1) 0 e5 .reject ∧ EndUseDiag km (e5.view 0) 1 (keptDesc := false) ∧
    opStepC km (.endUse 0) 0 e5 .reject ∧ EndUseDiag km (e5.view 0) 0 (keptDesc := false) ∧
    opStepC km (.release 3) 0 e3 (.ok e3r) ∧
    EncapStep pm kMutex mutexLayout (e3, regFree, []) (.kernel 0 (.release 3)) (e3r, regFree, []) ∧
    opStepC km (.endUse 1) 0 e3r (.ok (e3r.set (endUseEff (e3r.view 0) 1))) ∧
    EncapStep pm kMutex mutexLayout (e3r, regFree, []) (.kernel 0 (.endUse 1))
      (e3r.set (endUseEff (e3r.view 0) 1), regFree, []) ∧
    ¬ (⟨2, none⟩ : SyncEntry).Live (e3r.set (endUseEff (e3r.view 0) 1)) ∧
    opStepC km (.endUse 0) 0 e3r (.ok (e3r.set (endUseEff (e3r.view 0) 0))) ∧
    EncapStep pm kMutex mutexLayout (e3r, regFree, []) (.kernel 0 (.endUse 0))
      (e3r.set (endUseEff (e3r.view 0) 0), regFree, []) ∧
    ¬ (⟨2, none⟩ : SyncEntry).Live (e3r.set (endUseEff (e3r.view 0) 0)) := by
  have d1 : EndUseDiag km (e4.view 0) 1 (keptDesc := false) := by decide
  have d2 : EndUseDiag km (e4.view 0) 0 (keptDesc := false) := by decide
  have d3 : EndUseDiag km (e5.view 0) 1 (keptDesc := false) := by decide
  have d4 : EndUseDiag km (e5.view 0) 0 (keptDesc := false) := by decide
  exact ⟨⟨_, .reject fun h => no d1.2.2.2.1 h.keptDesc, rfl⟩, d1,
    ⟨_, .reject fun h => no d2.2.2.2.1 h.keptDesc, rfl⟩, d2,
    ⟨_, .reject fun h => no d3.2.2.2.1 h.keptDesc, rfl⟩, d3,
    ⟨_, .reject fun h => no d4.2.2.2.1 h.keptDesc, rfl⟩, d4,
    ⟨_, .ok (by decide), rfl⟩, by decide_encap, ⟨_, .ok (by decide), rfl⟩, by decide_encap,
    by decide,
    ⟨_, .ok (by decide), rfl⟩, by decide_encap, by decide⟩

/-- **S2-HC-01**, invariants (C14.2, C21; `synchronization_reached`). Expected and obtained:
`SyncInv` and `GrantDiscipline` hold at the ends of the prefixes of lengths 5, 6 and 7, the orphan
authority 3 being active in the three states. -/
theorem HC01_invariants :
    (SyncInv mutexLayout e3 regFree [] ∧ GrantDiscipline e3 regFree) ∧
    (SyncInv mutexLayout e4 (regG2 4) [] ∧ GrantDiscipline e4 (regG2 4)) ∧
    (SyncInv mutexLayout e5 regFree [] ∧ GrantDiscipline e5 regFree) :=
  have h {lbls : List Label} {s : SC} {reg : SyncReg}
      (t : EncapsulatedTrace (fun _ _ _ _ _ _ => false) kMutex mutexLayout (m0, [], []) lbls
        (s, reg, [])) : SyncInv mutexLayout s reg [] ∧ GrantDiscipline s reg :=
    have r := synchronization_reached (testKS_dd _ _ _) mutexStatics_ok t.restricted
    ⟨r.1, r.2.1⟩
  ⟨h HC01_trace5, h HC01_trace6, h HC01_trace7⟩

/-- **S2-HC-01**, twin: a legal abandonment (C16.2, C17.2, C18). O3 of the grant 3 after step 4,
before the recovery. Expected and obtained: the registry still records `some 3`, inactive; `acquire`
is legal and has no outcome and no labelled step; `unlock` is `reject`, `active` alone failing in O3
of the recorded grant; `resetLock` is `ok` and admitted. -/
theorem HC01_abandoned :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (hc01L4 ++ [.kernel 0 (.release 3)])
      (e3r, regG2 3, []) ∧ ¬ e3r.flat.Active 3 ∧
    AcquireNotEnabled mutexLayout e3r (regG2 3) 0 0 ∧
    (∀ o, ¬ AcquireOutcome kMutex mutexLayout e3r (regG2 3) 0 0 o) ∧
    (∀ st', ¬ LStep kMutex mutexLayout (.acquire 0 0) (e3r, regG2 3, []) st') ∧
    UnlockOutcome mutexLayout e3r (regG2 3) 0 0 .reject ∧
    ReleaseDiag (e3r.view 0) 3 (active := false) ∧
    ResetLockOutcome mutexLayout e3r (regG2 3) 0 0 (.ok (e3r, regFree)) ∧
    EncapStep pm kMutex mutexLayout (e3r, regG2 3, []) (.resetLock 0 0) (e3r, regFree, []) := by
  have hn : AcquireNotEnabled mutexLayout e3r (regG2 3) 0 0 :=
    ⟨⟨⟨2, some 3⟩, rfl, by decide, by decide, by unfold AcquireIndependent; decide,
      fun h => by cases h⟩, ⟨2, some 3⟩, rfl, by decide⟩
  have d : ReleaseDiag (e3r.view 0) 3 (active := false) := by decide
  exact ⟨HC01_trace4.snoc (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩), by decide, hn,
    (acquire_blocked (ar := []) hn).1, (acquire_blocked hn).2,
    .reject fun ⟨e, g, he, _, hg, h, _⟩ => by cases he; cases hg; exact no d.1 h.active,
    d, .ok ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩, by decide_encap⟩

/-- **S2-HC-01**, twin: `unlock` instead of the recovery, from the state after step 4
(`HC01_trace4`; C17). Expected and obtained: `ok` and admitted; no active authority of origin
`guarded` remains, and O12 of `slot` is `ok`. -/
theorem HC01_unlock :
    UnlockOutcome mutexLayout e3 (regG2 3) 0 0 (.ok (e3r, regFree)) ∧
    EncapStep pm kMutex mutexLayout (e3, regG2 3, []) (.unlock 0 0) (e3r, regFree, []) ∧
    activeFrom e3r 2 = [] ∧
    opStepC km (.endUse 1) 0 e3r (.ok (e3r.set (endUseEff (e3r.view 0) 1))) :=
  ⟨.ok ⟨⟨2, some 3⟩, 3, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩, by decide_encap,
    by decide, ⟨_, .ok (by decide), rfl⟩⟩

/-! ## S2-HC-01, two contexts -/

/-- `o := derive(root_M, Observe, {lock})`, authority 3 (O1). -/
def t3 : SC := e2.set (deriveEff (e2.view 0) 0 [2] .observe)
/-- `spawn` of Q (context 1, frame 1) yielding `o` (C4). -/
def t4 : SC := spawnEff t3 0 [3] []
/-- `acquire` by Q: the grant 4 (C16). -/
def t5 : SC := deriveSyncEff t4 1 2
/-- `acquire` by P after its recovery: the grant 5 (C16). -/
def t6 : SC := deriveSyncEff t5 0 2

/-- The steps of `HC01T` up to the `spawn` of Q. -/
def hc01TL : List Label :=
  [.kernel 0 (.derive 1 [] .modify), .kernel 0 (.store 2 1), .newMutex 0 2,
    .kernel 0 (.derive 0 [2] .observe), .spawn 0 [3] []]

/-- **S2-HC-01**, two contexts, reach: the construction, the `spawn` of Q, `acquire` by Q,
`resetLock` by P, `acquire` by P (C4, C16, C18, C22). -/
theorem HC01T_trace : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc01TL ++ [.acquire 1 0, .resetLock 0 0, .acquire 0 0]) (t6, regG2 5, []) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (e2, regFree)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.spawn (.ok (by decide))) <|
  .cons (by decide_encap)
    (.acquire (st' := (t5, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) <|
  .cons (by decide_encap) (.resetLock (st' := (t5, regFree))
    ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩) <|
  .cons (by decide_encap)
    (.acquire (st' := (t6, regG2 5)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) .nil

/-- **S2-HC-01**, variant with two contexts (C14.2, C16–C18). P (context 0) keeps `M` and yields to
Q (context 1) only `Observe` on the controller; `guarded` is derived on ∅. Expected: the four
conditions of C18 hold for P before and after the acquisition by Q; Q acquires, P recovers, P
acquires, three steps `ok` and admitted; then the authorities 4 (frame of Q) and 5 (frame of P) are
active and empty: two active authorities that come from acquisitions, one recorded grant, 5;
`unlock` by Q is `reject` (C17.2), `holderRight` alone failing in O3 of the recorded grant.
Obtained: as expected. Twin: `HC01T_guarded`; with a covering footprint, `HC05`. -/
theorem HC01T :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc01TL ++ [.acquire 1 0, .resetLock 0 0, .acquire 0 0]) (t6, regG2 5, []) ∧
    ResetLockDiag t4 0 ⟨2, none⟩ ∧ ResetLockDiag t5 0 ⟨2, some 4⟩ ∧
    AcquireOutcome kMutex mutexLayout t4 regFree 1 0 (.ok (t5, regG2 4)) ∧
    ResetLockOutcome mutexLayout t5 (regG2 4) 0 0 (.ok (t5, regFree)) ∧
    AcquireOutcome kMutex mutexLayout t5 regFree 0 0 (.ok (t6, regG2 5)) ∧
    activeFrom t6 2 = [4, 5] ∧ t6.flat.afp 4 = [] ∧ t6.flat.afp 5 = [] ∧
    (t6.A[4]?).map (·.holder) = some (.frame 1) ∧ (t6.A[5]?).map (·.holder) = some (.frame 0) ∧
    t6.stk 1 = [1] ∧ t6.stk 0 = [0] ∧
    UnlockOutcome mutexLayout t6 (regG2 5) 1 0 .reject ∧
    ReleaseDiag (t6.view 1) 5 (holderRight := false) := by
  have d : ReleaseDiag (t6.view 1) 5 (holderRight := false) := by decide
  exact ⟨HC01T_trace, by decide, by decide,
    .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    .reject (fun ⟨e, g, he, _, hg, h, _⟩ => by cases he; cases hg; exact no d.2.2.1 h.holderRight),
    d⟩

/-- `o := derive(root_M, Observe, {slot, lock})`, authority 3 (O1). -/
def tw3 : SC := e2.set (deriveEff (e2.view 0) 0 [1, 2] .observe)
/-- `spawn` of Q (context 1) yielding `o` (C4). -/
def tw4 : SC := spawnEff tw3 0 [3] []

/-- **S2-HC-01**, two contexts, twin (C18.1; Spec 1 §43). `guarded` stays empty and Q receives
`Observe` on `slot` and on the controller. Expected and obtained: `resetLock` by P is `reject`,
C18.1 alone failing. -/
theorem HC01T_guarded :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      [.kernel 0 (.derive 1 [] .modify), .kernel 0 (.store 2 1), .newMutex 0 2,
        .kernel 0 (.derive 0 [1, 2] .observe), .spawn 0 [3] []] (tw4, regFree, []) ∧
    tw4.flat.afp 2 = [] ∧ ResetLockOutcome mutexLayout tw4 regFree 0 0 .reject ∧
    ResetLockDiag tw4 0 ⟨2, none⟩ (guardedRight := false) := by
  have d : ResetLockDiag tw4 0 ⟨2, none⟩ (guardedRight := false) := by decide
  exact ⟨.cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
    .cons (by decide_encap) (.kernel (.ok (by decide))) <|
    .cons (by decide_encap) (.newMutex (st' := (e2, regFree)) ⟨by decide, rfl⟩) <|
    .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
    .cons (by decide_encap) (.spawn (.ok (by decide))) .nil, by decide,
    .reject (fun h => no d.1 ((resetLockPre_iff_diag rfl).1 h |>.1.2 rfl)), d⟩

/-! ## S2-HC-02 -/

/-- Context 0 enters `f` (frame 1) yielding the observation 3 of the controller (O6). -/
def b2 : SC := enterEffC n3 0 [3] []
/-- `acquire` in `f`: the grant 4 (C16). -/
def b3 : SC := deriveSyncEff b2 0 2
/-- `x := derive(4, Modify, ∅)`, authority 5 (O1). -/
def b4 : SC := b3.set (deriveEff (b3.view 0) 4 [] .modify)
/-- `spawn` of B (context 1, frame 2) yielding `x` (C4). -/
def b5 : SC := spawnEff b4 0 [5] []
/-- Context 0 exits `f` (C6). -/
def b6 : SC := exitEffC b5 0
/-- `acquire` by context 0 after the recovery: the grant 6 (C16). -/
def b7 : SC := deriveSyncEff b6 0 2
/-- `unlock` of the grant 6 (C17). -/
def b8 : SC := prospectiveUnlock b7 0 6
/-- O3 of `x` by B, from the state after the exit. -/
def b9 : SC := b6.set (releaseEff (b6.view 1) 5)
/-- `terminate` of B (C7). -/
def b10 : SC := termEffC b9 1

/-- The steps of `HC02` up to the exit of `f`. -/
def hc02L : List Label :=
  refMutexL ++ [.kernel 0 (.derive 0 [2] .observe), .kernel 0 (.enter [3] []), .acquire 0 0,
    .kernel 0 (.derive 4 [] .modify), .spawn 0 [5] []]

/-- **S2-HC-02**, reach: the reference mutex, O1 of the controller observation, entry into `f`,
`acquire` in `f`, O1 of `x` on ∅ through the grant, `spawn` of B yielding `x`. -/
theorem HC02_trace5 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc02L
    (b5, regG2 4, []) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap)
    (.acquire (st' := (b3, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.spawn (.ok (by decide))) .nil

/-- **S2-HC-02**, reach: the prefix of `HC02_trace5`, then the exit of `f` (C6). -/
theorem HC02_trace6 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc02L ++ [.kernel 0 .exit]) (b6, regG2 4, []) :=
  HC02_trace5.snoc (by decide_encap) (.kernel (.ok (by decide)))

/-- **S2-HC-02**, reach: the prefix of `HC02_trace6`, then the recovery and a new `acquire`. -/
theorem HC02_trace7 : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc02L ++ [.kernel 0 .exit] ++ [.resetLock 0 0] ++ [.acquire 0 0]) (b7, regG2 6, []) :=
  (HC02_trace6.snoc (by decide_encap) (.resetLock (st' := (b6, regFree))
    ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩)).snoc (by decide_encap)
    (.acquire (st' := (b7, regG2 6)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)

/-- **S2-HC-02**, before the exit of `f` (C17, C18; Spec 1 §43, §62.3). Expected and obtained: O3 of
the grant 4 is `reject`, `noActiveDesc` alone failing, hence `unlock` is `reject` (C17.2, C17.3);
`resetLock` in `f` is `reject`, C18.1 and C18.2 failing, C18.3 and C18.4 holding; B exercises `x`
and not the grant. -/
theorem HC02_before :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc02L (b5, regG2 4, []) ∧
    opStepC km (.release 4) 0 b5 .reject ∧ ReleaseDiag (b5.view 0) 4 (noActiveDesc := false) ∧
    UnlockOutcome mutexLayout b5 (regG2 4) 0 0 .reject ∧
    ResetLockOutcome mutexLayout b5 (regG2 4) 0 0 .reject ∧
    ResetLockDiag b5 0 ⟨2, some 4⟩ (guardedRight := false) (noCovering := false) ∧
    ¬ (b5.view 1).ExercisableAt 4 .observe ∧ ¬ (b5.view 1).ExercisableAt 4 .modify ∧
    (b5.view 1).ExercisableAt 5 .modify := by
  have d1 : ReleaseDiag (b5.view 0) 4 (noActiveDesc := false) := by decide
  have d2 : ResetLockDiag b5 0 ⟨2, some 4⟩ (guardedRight := false) (noCovering := false) := by
    decide
  exact ⟨HC02_trace5, ⟨_, .reject fun h => no d1.2.2.2.1 h.noActiveDesc, rfl⟩, d1,
    .reject (fun ⟨e, g, he, _, hg, h, _⟩ => by
      cases he; cases hg; exact no d1.2.2.2.1 h.noActiveDesc),
    .reject (fun ⟨_, he, h, _⟩ => by cases he; exact no d2.1 h), d2,
    by decide, by decide, by decide⟩

/-- **S2-HC-02**, the exit of `f` and its consequences (C6, C16.2, C17.2, C18, C22; Spec 1 §66.2,
§73.4). Expected: the exit is `ok`; the grant 4 and the observation 3 become inactive; `x` stays
active, its origin becoming `guarded`; the registry still records 4. Then a legal `acquire` has no
outcome and no labelled step; `unlock` is `reject`, the recorded grant being inactive; `resetLock`
by context 0 is `ok` and admitted, the four conditions of C18 holding; O9 of `T`, initialized, by B
through `x` is `reject`, `effectivePresent` alone failing. Obtained: as expected; O3 of the recorded
grant fails on `active` and also on `holderRight`, the holder frame `f` being dead. Twins: `R22`
(the derivative covers `T`; its `resetLock` is refused in `r22s7`, after the write by the
descendant), `HC02_join`. -/
theorem HC02 :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (hc02L ++ [.kernel 0 .exit])
      (b6, regG2 4, []) ∧
    opStepC km .exit 0 b5 (.ok b6) ∧ ¬ b6.flat.Active 4 ∧ ¬ b6.flat.Active 3 ∧
    b6.flat.Active 5 ∧ b5.flat.org 5 = some 4 ∧ b6.flat.org 5 = some 2 ∧
    AcquireNotEnabled mutexLayout b6 (regG2 4) 0 0 ∧
    (∀ o, ¬ AcquireOutcome kMutex mutexLayout b6 (regG2 4) 0 0 o) ∧
    (∀ st', ¬ LStep kMutex mutexLayout (.acquire 0 0) (b6, regG2 4, []) st') ∧
    UnlockOutcome mutexLayout b6 (regG2 4) 0 0 .reject ∧
    ReleaseDiag (b6.view 0) 4 (active := false) (holderRight := false) ∧
    ResetLockOutcome mutexLayout b6 (regG2 4) 0 0 (.ok (b6, regFree)) ∧
    ResetLockDiag b6 0 ⟨2, some 4⟩ ∧
    EncapStep pm kMutex mutexLayout (b6, regG2 4, []) (.resetLock 0 0) (b6, regFree, []) ∧
    (b6.view 1).I 3 = .init ∧ opStepC km (.read 5 [3]) 1 b6 .reject ∧
    ReadDiag (b6.view 1) 5 [3] (effectivePresent := false) := by
  have hn : AcquireNotEnabled mutexLayout b6 (regG2 4) 0 0 :=
    ⟨⟨⟨2, some 4⟩, rfl, by decide, by decide, by unfold AcquireIndependent; decide,
      fun h => by cases h⟩, ⟨2, some 4⟩, rfl, by decide⟩
  have d1 : ReleaseDiag (b6.view 0) 4 (active := false) (holderRight := false) := by decide
  have d2 : ReadDiag (b6.view 1) 5 [3] (effectivePresent := false) := by decide
  exact ⟨HC02_trace6, .ok (by decide), by decide, by decide, by decide, by decide, by decide, hn,
    (acquire_blocked (ar := []) hn).1, (acquire_blocked hn).2,
    .reject (fun ⟨e, g, he, _, hg, h, _⟩ => by cases he; cases hg; exact no d1.1 h.active),
    d1, .ok ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩,
    by decide, by decide_encap, by decide,
    ⟨_, .reject fun h => no d2.2.2.2.1 h.effectivePresent, rfl⟩, d2⟩

/-- **S2-HC-02**, the new grant (C16, C17, C21.2, C21.5; Spec 1 §69.2). Expected and obtained: after
the recovery, `acquire` creates the grant 6 covering `T`, of which `x` is not a descendant;
`SyncInv` holds; `unlock` of 6 is `ok` and admitted; then O12 of `slot` is `reject`, `keptDesc`
alone failing, `x` being still active. -/
theorem HC02_newGrant :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc02L ++ [.kernel 0 .exit] ++ [.resetLock 0 0] ++ [.acquire 0 0]) (b7, regG2 6, []) ∧
    b7.flat.afp 6 = [3] ∧ b7.flat.Active 6 ∧ b7.flat.Active 5 ∧ 6 ∉ b7.flat.ancs 5 ∧
    SyncInv mutexLayout b7 (regG2 6) [] ∧
    UnlockOutcome mutexLayout b7 (regG2 6) 0 0 (.ok (b8, regFree)) ∧
    EncapStep pm kMutex mutexLayout (b7, regG2 6, []) (.unlock 0 0) (b8, regFree, []) ∧
    opStepC km (.endUse 1) 0 b8 .reject ∧ EndUseDiag km (b8.view 0) 1 (keptDesc := false) := by
  have d : EndUseDiag km (b8.view 0) 1 (keptDesc := false) := by decide
  exact ⟨HC02_trace7, by decide, by decide, by decide, by decide,
    (synchronization_reached (testKS_dd _ _ _) mutexStatics_ok
      (HC02_trace7 (pm := fun _ _ _ _ _ _ => false)).restricted).1,
    .ok ⟨⟨2, some 6⟩, 6, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩,
    by decide_encap, ⟨_, .reject fun h => no d.2.2.2.1 h.keptDesc, rfl⟩, d⟩

/-- **S2-HC-02**, positive twin (C7, C8, C18; Spec 1 §62, §69.2). From the state after the exit, the
recorded grant being inactive and before any recovery: B returns `x` by O3, terminates, context 0
joins it. Expected and obtained: `resetLock`, then O12 of `slot`, are `ok`, every step being
admitted. -/
theorem HC02_join :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc02L ++ [.kernel 0 .exit] ++ [.kernel 1 (.release 5)] ++ [.terminate 1] ++ [.join 0 1] ++
        [.resetLock 0 0] ++ [.kernel 0 (.endUse 1)])
      (b10.set (endUseEff (b10.view 0) 1), regFree, []) ∧
    opStepC km (.release 5) 1 b6 (.ok b9) ∧ TermStep km b9 1 (.ok b10) ∧
    JoinStep b10 0 1 (.ok b10) ∧
    ResetLockOutcome mutexLayout b10 (regG2 4) 0 0 (.ok (b10, regFree)) ∧
    opStepC km (.endUse 1) 0 b10 (.ok (b10.set (endUseEff (b10.view 0) 1))) :=
  ⟨((((HC02_trace6.snoc (lbl := .kernel 1 (.release 5)) (by decide_encap)
      (.kernel ⟨_, .ok (by decide), rfl⟩)).snoc (by decide_encap)
      (.terminate (.ok (by decide)))).snoc (by decide_encap)
      (.join (.ok (by decide) (by decide)))).snoc
      (by decide_encap) (.resetLock (st' := (b10, regFree))
        ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩)).snoc
      (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩),
    ⟨_, .ok (by decide), rfl⟩, .ok (by decide), .ok (by decide) (by decide),
    .ok ⟨⟨2, some 4⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨_, .ok (by decide), rfl⟩⟩

/-! ## S2-HC-05 -/

/-- The steps of `HC05` up to the `spawn` of B. -/
def hc05L : List Label := refMutexL ++ [.kernel 0 (.derive 0 [2] .observe), .spawn 0 [3] []]

/-- **S2-HC-05**, reach: the reference mutex, O1 of the controller observation, `spawn` of B
yielding it (`n4`). -/
theorem HC05_trace : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc05L
    (n4, regFree, []) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.spawn (.ok (by decide))) .nil

/-- **S2-HC-05** (C16, C18, C48; machine only), `guarded` covering `T`. Expected: the four
conditions of C18 hold for context 0 in `n4`; after the acquisition by B (`n5`), C18.2 alone fails
and `resetLock` is `reject`. Obtained: as expected. Twin: `HC05_twin`. Scope: the control phase of a
pending recovery has no public label, and no success of a recovery after the acquisition by B is
stated. The case of an empty footprint is `HC01T`. -/
theorem HC05 :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (hc05L ++ [.acquire 1 0])
      (n5, regG2 4, []) ∧
    ResetLockDiag n4 0 ⟨2, none⟩ ∧ ResetLockDiag n5 0 ⟨2, some 4⟩ (noCovering := false) ∧
    ResetLockOutcome mutexLayout n5 (regG2 4) 0 0 .reject := by
  have d : ResetLockDiag n5 0 ⟨2, some 4⟩ (noCovering := false) := by decide
  exact ⟨HC05_trace.snoc (by decide_encap)
      (.acquire (st' := (n5, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩),
    by decide, d, .reject (fun ⟨_, he, _, h, _⟩ => by cases he; exact no d.2.1 h)⟩

/-- **S2-HC-05**, twin (C16, C18). From `n4`: `resetLock` by context 0, then `acquire` by B.
Expected and obtained: both `ok` and admitted. B can already act in `n4`: this abstract order does
not establish the environment condition of C48 for a store without a read. -/
theorem HC05_twin :
    ResetLockOutcome mutexLayout n4 regFree 0 0 (.ok (n4, regFree)) ∧
    AcquireOutcome kMutex mutexLayout n4 regFree 1 0 (.ok (n5, regG2 4)) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc05L ++ [.resetLock 0 0] ++ [.acquire 1 0]) (n5, regG2 4, []) :=
  ⟨.ok ⟨⟨2, none⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩,
    (HC05_trace.snoc (by decide_encap) (.resetLock (st' := (n4, regFree))
      ⟨⟨2, none⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩)).snoc (by decide_encap)
      (.acquire (st' := (n5, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)⟩

/-! ## S2-HC-16 -/

/-- `issue` of a block on ∅ into the local 8 of B, by B: `split` of `internal` (the block 9), then
`store` (Spec 1 §77). -/
def a1 : SC := storeEffC (r21s7.set (splitEff (r21s7.view 1) 4 [[]])) 1 9 8
/-- The arena registry after the issue on ∅ (Spec 1 §77). -/
def a1ar : ArenaReg :=
  r21ar.set 0 (Arena.issueMeta r21s7.flat ⟨4, 4, footprint r21s2.P 4, []⟩ [])
/-- `unlock` by B (C17). -/
def a2 : SC := prospectiveUnlock a1 1 8
/-- `acquire` by P: the grant 10 (C16). -/
def a3 : SC := deriveSyncEff a2 0 5
/-- The registry recording the grant 10. -/
def reg10 : SyncReg := [⟨5, some 10⟩]
/-- `reset` of the arena by P: `derive` of `internal` on the whole storage (the authority 11), then
its `release` (Spec 1 §78). -/
def a4 : SC := a3.set (releaseEff (deriveEff (a3.view 0) 4 (footprint a3.P 4) .modify) 11)
/-- The arena registry after the reset (Spec 1 §78). -/
def a4ar : ArenaReg :=
  a1ar.set 0 (Arena.resetMeta a3.flat
    (Arena.issueMeta r21s7.flat ⟨4, 4, footprint r21s2.P 4, []⟩ []))
/-- `endUse` of the local 8 by B (O12). -/
def a5 : SC := a4.set (endUseEff (a4.view 1) 8)
/-- `terminate` of B (C7). -/
def a6 : SC := termEffC a5 1

/-- The construction of the arena under the mutex, the grant 8 of B and the issue on ∅. -/
def hc16L : List Label := r21L ++ [.acquire 1 0]

/-- **S2-HC-16**, reach: the construction of the arena administered under a mutex (`r21L`, C13.7,
C19, Spec 1 §76), then `acquire` by B. `R21` gives this prefix as an `LRun`; here every step also
satisfies `EncapStep` (C22). -/
theorem HC16_trace7 : EncapsulatedTrace pm kMutex mutexLayout (r21s0, [], []) hc16L
    (r21s7, r21reg8, r21ar) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newArena (st' := (r21s2, r21ar)) (.ok (by decide))) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (r21s4, r21reg)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.spawn (.ok (by decide))) <|
  .cons (by decide_encap)
    (.acquire (st' := (r21s7, r21reg8)) ⟨⟨5, none⟩, rfl, by decide, by decide, rfl⟩) .nil

/-- **S2-HC-16**, the issue by B of a block on ∅ (C19; Spec 1 §77): `ok`. -/
theorem HC16_issue : IssueStepC km r21s7 r21ar 1 0 [] 8 (.ok (a1, a1ar)) :=
  .ok rfl (by decide) (by decide) ⟨_, .ok (by decide), rfl⟩ (.ok (by decide))

/-- **S2-HC-16**, `unlock` by B, the block being active (C17): `ok`. -/
theorem HC16_unlock : UnlockOk mutexLayout a1 r21reg8 1 0 (a2, r21reg) :=
  ⟨⟨5, some 8⟩, 8, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩

/-- **S2-HC-16**, `acquire` by P: the grant 10 (C16). -/
theorem HC16_acquire : AcquireOk kMutex mutexLayout a2 r21reg 0 0 (a3, reg10) :=
  ⟨⟨5, none⟩, rfl, by decide, by decide, rfl⟩

/-- **S2-HC-16**, `reset` of the arena by P, the empty block being active (C19; Spec 1 §78):
`ok`. -/
theorem HC16_reset : ResetStepC a3 a1ar 0 0 (.ok (a4, a4ar)) :=
  ⟨_, .ok rfl (.ok (by decide)) (.ok (by decide)) (by decide), rfl⟩

/-- **S2-HC-16**, reach: the prefix of `HC16_trace7`, the issue on ∅, `unlock` by B, `acquire` by P,
the reset of the arena by P, each `ok` and admitted. -/
theorem HC16_trace11 : EncapsulatedTrace pm kMutex mutexLayout (r21s0, [], [])
    (hc16L ++ [.issue 1 0 [] 8] ++ [.unlock 1 0] ++ [.acquire 0 0] ++ [.reset 0 0])
    (a4, reg10, a4ar) :=
  (((HC16_trace7.snoc (st₂ := (a1, r21reg8, a1ar)) (by decide_encap)
    (.issue (st' := (a1, a1ar)) HC16_issue)).snoc
    (st₂ := (a2, r21reg, a1ar)) (by decide_encap) (.unlock HC16_unlock)).snoc
    (st₂ := (a3, reg10, a1ar)) (by decide_encap) (.acquire HC16_acquire)).snoc
    (by decide_encap) (.reset (st' := (a4, a4ar)) HC16_reset)

/-- **S2-HC-16**, states (C13.7, C16–C19, C22; Spec 1 §36, §76–§78). B holds the grant 8 on the
arena value `AV` and issues a block on ∅ into its local (place 8). Expected: the origin of the block
9 is the authority 4 of administration, held by `AV`, not the grant 8; the arena registry gains the
issuance (∅, 9), the mutex registry being another registry; `unlock` by B is `ok` with the block
active; P acquires the grant 10; the reset of the arena by P is `ok`: the block 9 stays active, the
issuances are cleared, and the authority 11 created and released by the operation is inactive.
Obtained: as expected. Twins: `HC16_covering`, `HC16_join`. -/
theorem HC16 :
    EncapsulatedTrace pm kMutex mutexLayout (r21s0, [], [])
      (hc16L ++ [.issue 1 0 [] 8] ++ [.unlock 1 0] ++ [.acquire 0 0] ++ [.reset 0 0])
      (a4, reg10, a4ar) ∧
    IssueStepC km r21s7 r21ar 1 0 [] 8 (.ok (a1, a1ar)) ∧
    a1.flat.org 9 = some 4 ∧ (a1.A[4]?).map (·.holder) = some (.place 3) ∧
    8 ∉ a1.flat.ancs 9 ∧ a1.flat.afp 9 = [] ∧ (a1.A[9]?).map (·.holder) = some (.place 8) ∧
    (r21ar[0]?).map (·.issued) = some [] ∧ (a1ar[0]?).map (·.issued) = some [([], 9)] ∧
    a1.flat.Active 9 ∧ UnlockOutcome mutexLayout a1 r21reg8 1 0 (.ok (a2, r21reg)) ∧
    AcquireOutcome kMutex mutexLayout a2 r21reg 0 0 (.ok (a3, reg10)) ∧
    ResetDiag (a3.view 0) ⟨4, 4, [5, 6], [([], 9)]⟩ ∧ a1ar = [⟨4, 4, [5, 6], [([], 9)]⟩] ∧
    ResetStepC a3 a1ar 0 0 (.ok (a4, a4ar)) ∧ a4.flat.Active 9 ∧
    (a4ar[0]?).map (·.issued) = some [] ∧ a4.A.length = 12 ∧ a4.flat.org 11 = some 4 ∧
    ¬ a4.flat.Active 11 :=
  ⟨HC16_trace11, HC16_issue, by decide, by decide, by decide, by decide, by decide, rfl,
    by decide, by decide, .ok HC16_unlock, .ok HC16_acquire, by decide, by decide, HC16_reset,
    by decide, by decide, by decide, by decide, by decide⟩

/-- **S2-HC-16**, probes, P holding the grant 10 (C18; Spec 1 §69.2). Expected and obtained:
`resetLock` by P is `reject`, C18.1 and C18.2 failing, C18.3 and C18.4 holding; O12 of `AV` by P is
`reject`, `keptDesc` alone failing, before and after the reset of the arena. -/
theorem HC16_probes :
    a4.flat.Active 10 ∧
    ResetLockOutcome mutexLayout a4 reg10 0 0 .reject ∧
    ResetLockDiag a4 0 ⟨5, some 10⟩ (guardedRight := false) (noCovering := false) ∧
    opStepC km (.endUse 3) 0 a3 .reject ∧ EndUseDiag km (a3.view 0) 3 (keptDesc := false) ∧
    opStepC km (.endUse 3) 0 a4 .reject ∧ EndUseDiag km (a4.view 0) 3 (keptDesc := false) := by
  have d1 : ResetLockDiag a4 0 ⟨5, some 10⟩ (guardedRight := false) (noCovering := false) := by
    decide
  have d2 : EndUseDiag km (a3.view 0) 3 (keptDesc := false) := by decide
  have d3 : EndUseDiag km (a4.view 0) 3 (keptDesc := false) := by decide
  exact ⟨by decide, .reject (fun ⟨_, he, h, _⟩ => by cases he; exact no d1.1 h), d1,
    ⟨_, .reject fun h => no d2.2.2.2.1 h.keptDesc, rfl⟩, d2,
    ⟨_, .reject fun h => no d3.2.2.2.1 h.keptDesc, rfl⟩, d3⟩

/-- **S2-HC-16**, covering twin (Spec 1 §60, §78). The block is on the leaf 5, active and anchored
in the usable local of B; the states are those of `R21` up to `r21s10`. Expected and obtained: the
reset of the arena by P is `reject`, diagnosed at two levels. Contract of §78 (`Arena.ResetPre`):
`noCover` and `noDeps` fail, `live` and `metaRight` hold. Execution (`ResetStepC`, `Arena.ResetD`):
the internal O1 on the whole storage already meets the block, `modeOK` and `exclusive` failing, the
other fields holding; the control of the dependencies is not executed after this first failure. -/
theorem HC16_covering :
    EncapsulatedTrace pm kMutex mutexLayout (r21s0, [], [])
      (hc16L ++ [.issue 1 0 [5] 8] ++ [.unlock 1 0] ++ [.acquire 0 0]) (r21s10, reg10, r21ar3) ∧
    r21s10.flat.Active 9 ∧ r21s10.flat.afp 9 = [5] ∧ r21s10.flat.Usable 8 ∧ 9 ∈ r21s10.D 8 ∧
    r21ar3 = [⟨4, 4, [6], [([5], 9)]⟩] ∧
    ResetDiag (r21s10.view 0) ⟨4, 4, [6], [([5], 9)]⟩ (noCover := false) (noDeps := false) ∧
    ¬ Arena.ResetPre (r21s10.view 0) ⟨4, 4, [6], [([5], 9)]⟩ ∧
    footprint r21s10.P 4 = [5, 6] ∧
    DeriveDiag (r21s10.view 0) 4 [5, 6] .modify (modeOK := false) (exclusive := false) ∧
    ResetStepC r21s10 r21ar3 0 0 .reject := by
  have d1 : ResetDiag (r21s10.view 0) ⟨4, 4, [6], [([5], 9)]⟩ (noCover := false)
      (noDeps := false) := by decide
  have d2 : DeriveDiag (r21s10.view 0) 4 [5, 6] .modify (modeOK := false)
      (exclusive := false) := by decide
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, d1,
    fun h => no d1.2.2.1 h.noCover, by decide, d2,
    ⟨.reject, .derive rfl (.reject fun h => no d2.2.2.2.2.2.1 h.modeOK), rfl⟩⟩
  exact ((HC16_trace7.snoc (st₂ := (r21s8, r21reg8, r21ar3)) (by decide_encap)
    (.issue (st' := (r21s8, r21ar3))
      (.ok rfl (by decide) (by decide) ⟨_, .ok (by decide), rfl⟩ (.ok (by decide))))).snoc
    (st₂ := (r21s9, r21reg, r21ar3)) (by decide_encap) (.unlock (st' := (r21s9, r21reg))
      ⟨⟨5, some 8⟩, 8, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩)).snoc
    (by decide_encap)
    (.acquire (st' := (r21s10, reg10)) ⟨⟨5, none⟩, rfl, by decide, by decide, rfl⟩)

/-- **S2-HC-16**, positive twin (C7, C8; Spec 1 §69). After the reset: B ends the use of its local,
terminates, P joins it. Expected and obtained: O12 of `AV` by P is `ok`, every step being admitted.
The `join` belongs to this witness; it is not a general precondition of O12. -/
theorem HC16_join :
    opStepC km (.endUse 8) 1 a4 (.ok a5) ∧ TermStep km a5 1 (.ok a6) ∧ JoinStep a6 0 1 (.ok a6) ∧
    opStepC km (.endUse 3) 0 a6 (.ok (a6.set (endUseEff (a6.view 0) 3))) ∧
    EncapsulatedTrace pm kMutex mutexLayout (r21s0, [], [])
      (hc16L ++ [.issue 1 0 [] 8] ++ [.unlock 1 0] ++ [.acquire 0 0] ++ [.reset 0 0] ++
        [.kernel 1 (.endUse 8)] ++ [.terminate 1] ++ [.join 0 1] ++ [.kernel 0 (.endUse 3)])
      (a6.set (endUseEff (a6.view 0) 3), reg10, a4ar) := by
  have h1 : opStepC km (.endUse 8) 1 a4 (.ok a5) := ⟨_, .ok (by decide), rfl⟩
  have h2 : TermStep km a5 1 (.ok a6) := .ok (by decide)
  have h3 : JoinStep a6 0 1 (.ok a6) := .ok (by decide) (by decide)
  have h4 : opStepC km (.endUse 3) 0 a6 (.ok (a6.set (endUseEff (a6.view 0) 3))) :=
    ⟨_, .ok (by decide), rfl⟩
  exact ⟨h1, h2, h3, h4, (((HC16_trace11.snoc (by decide_encap) (.kernel h1)).snoc
    (by decide_encap) (.terminate h2)).snoc (by decide_encap) (.join h3)).snoc
    (by decide_encap) (.kernel h4)⟩

/-! ## S2-HC-17 -/

/-- `acquire` by P in the reference mutex, `guarded` covering `T`: the grant 3 (C16). -/
def d3 : SC := deriveSyncEff m2 0 2
/-- The shape of the reference mutex value, for the new local `M′` of Q: places 4, 5, 6. -/
def lsM : LocalShape := [(none, 0), (some 4, 0), (some 4, 0)]
/-- `spawn` of Q (context 1, frame 1) with the whole value `M` moved into `M′` (C5). -/
def w1 : SC := spawnValEff d3 0 [] lsM [(0, 4)]
/-- O10 of `T` through the grant 3, from `w1`. -/
def w1w : SC := w1.set (write3Eff (w1.view 0) [3])
/-- O3 of the grant 3 by P, from `w1`. -/
def w2 : SC := w1.set (releaseEff (w1.view 0) 3)
/-- The same `spawn` from the free mutex. -/
def w0 : SC := spawnValEff m2 0 [] lsM [(0, 4)]

/-- The steps of `HC17` up to the `spawn` by value. -/
def hc17L : List Label := refMutexL ++ [.acquire 0 0, .spawnVal 0 [] lsM [(0, 4)]]

/-- The two-position contract: `kMutex` with the places 2 and 6 `SharedMutable` of discipline
`Atomic(4, 4)`. -/
abbrev kTwoPos : KShared :=
  testKS [2, 6] (fun l => if l = 2 ∨ l = 6 then some (.atomic 4 4) else none) (fun _ => none)

/-- **S2-HC-17**, reach under `kMutex`: the reference mutex, `acquire` by P, `spawn` by value of `M`
into the local `M′` of Q (C5). -/
theorem HC17_trace : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc17L
    (w1, regG2 3, []) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap)
    (.acquire (st' := (d3, regG2 3)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) <|
  .cons (by decide_encap) (.spawnVal (.ok (by decide))) .nil

/-- **S2-HC-17**, the occupied mutex moved by value (C5, C12, C22.3; Spec 1 §63). `guarded` covers
`T`; P (context 0) holds the grant 3 and creates Q (context 1), without parameter, moving the whole
`M` into the new local `M′` (places 4 to 6) of the same shape. Expected: the `spawn` is `ok` and
admitted; `T` is owned by `M′`; the controller of the entry becomes the place 6; the grant 3 stays
active in the frame of P. Obtained: as expected. Limit of the test contract: under `kMutex` the
place 6 is not `SharedMutable` and has no discipline; `HC17_twoPositions` uses a contract that
classifies it. Twin: `HC17_free`. -/
theorem HC17 :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc17L (w1, regG2 3, []) ∧
    SpawnValStep km d3 0 [] lsM [(0, 4)] (.ok w1) ∧
    (d3.P[3]?).map (·.owner) = some (.place 0) ∧ (w1.P[3]?).map (·.owner) = some (.place 4) ∧
    ControlOf mutexLayout d3 ⟨2, some 3⟩ = some 2 ∧
    ControlOf mutexLayout w1 ⟨2, some 3⟩ = some 6 ∧
    ¬ kMutex.toK.SharedMutable 6 ∧ kMutex.SharedDiscipline 6 = none ∧
    w1.flat.Active 3 ∧ (w1.A[3]?).map (·.holder) = some (.frame 0) :=
  ⟨HC17_trace, .ok (by decide), by decide, by decide, by decide, by decide, by decide, rfl,
    by decide, by decide⟩

/-- **S2-HC-17**, probes in the state `w1` after the `spawn` (C17, C18, C7; Spec 1 §67, §73.4).
Expected and obtained: O10 of `T` by P through the grant is `ok` and admitted; `unlock` by P is
`reject` by C17.4, C17.1–C17.3 holding, the controller right failing both before O3 and in the
prospective state; `unlock` by Q is `reject` by C17.2, `holderRight` alone failing; `resetLock` by Q
is `reject`, C18.2 alone failing; `terminate` of Q is `reject`, `origins` alone failing. -/
theorem HC17_probes :
    opStepC km (.write 3 [3]) 0 w1 (.ok w1w) ∧
    EncapStep pm kMutex mutexLayout (w1, regG2 3, []) (.kernel 0 (.write 3 [3]))
      (w1w, regG2 3, []) ∧
    UnlockOutcome mutexLayout w1 (regG2 3) 0 0 .reject ∧ (⟨2, some 3⟩ : SyncEntry).Live w1 ∧
    ReleaseDiag (w1.view 0) 3 ∧ ¬ CtrlRight mutexLayout w1 ⟨2, some 3⟩ (w1.view 0).top ∧
    ¬ CtrlRight mutexLayout (prospectiveUnlock w1 0 3) ⟨2, some 3⟩ (w1.view 0).top ∧
    UnlockOutcome mutexLayout w1 (regG2 3) 1 0 .reject ∧
    ReleaseDiag (w1.view 1) 3 (holderRight := false) ∧
    ResetLockOutcome mutexLayout w1 (regG2 3) 1 0 .reject ∧
    ResetLockDiag w1 1 ⟨2, some 3⟩ (noCovering := false) ∧
    TermStep km w1 1 .reject ∧ TermDiag km w1 1 (origins := false) := by
  have h0 : ¬ CtrlRight mutexLayout w1 ⟨2, some 3⟩ (w1.view 0).top := by decide
  have d1 : ReleaseDiag (w1.view 1) 3 (holderRight := false) := by decide
  have d2 : ResetLockDiag w1 1 ⟨2, some 3⟩ (noCovering := false) := by decide
  have d3 : TermDiag km w1 1 (origins := false) := by decide
  exact ⟨⟨_, .ok (by decide), rfl⟩, by decide_encap,
    .reject (fun ⟨e, g, he, _, hg, _, h, _⟩ => by cases he; cases hg; exact h0 h),
    by decide, by decide, h0, by decide,
    .reject (fun ⟨e, g, he, _, hg, h, _⟩ => by cases he; cases hg; exact no d1.2.2.1 h.holderRight),
    d1, .reject (fun ⟨_, he, _, h, _⟩ => by cases he; exact no d2.2.1 h), d2,
    .reject (fun h => no d3.2.2.2.2.1 h.origins), d3⟩

/-- **S2-HC-17**, reach: the prefix of `HC17_trace`, then O3 of the grant by P (`w2`). -/
theorem HC17_release : EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
    (hc17L ++ [.kernel 0 (.release 3)]) (w2, regG2 3, []) :=
  HC17_trace.snoc (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩)

/-- **S2-HC-17**, branches (C7, C16, C18; Spec 1 §62). From `w1`, O3 of the grant by P is `ok`,
giving `w2`; it is another branch than the write of `HC17_probes`. From `w2`, two branches:
`terminate` of Q is `ok`; `resetLock` by Q, then `acquire` by Q, are `ok`. Expected and obtained,
every step being admitted. -/
theorem HC17_branches :
    opStepC km (.release 3) 0 w1 (.ok w2) ∧ TermStep km w2 1 (.ok (termEffC w2 1)) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc17L ++ [.kernel 0 (.release 3)] ++ [.terminate 1]) (termEffC w2 1, regG2 3, []) ∧
    ResetLockOutcome mutexLayout w2 (regG2 3) 1 0 (.ok (w2, regFree)) ∧
    AcquireOutcome kMutex mutexLayout w2 regFree 1 0 (.ok (deriveSyncEff w2 1 2, regG2 5)) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc17L ++ [.kernel 0 (.release 3)] ++ [.resetLock 1 0] ++ [.acquire 1 0])
      (deriveSyncEff w2 1 2, regG2 5, []) :=
  ⟨⟨_, .ok (by decide), rfl⟩, .ok (by decide),
    HC17_release.snoc (by decide_encap) (.terminate (.ok (by decide))),
    .ok ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩,
    .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩,
    (HC17_release.snoc (by decide_encap) (.resetLock (st' := (w2, regFree))
      ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩)).snoc (by decide_encap)
      (.acquire (st' := (deriveSyncEff w2 1 2, regG2 5))
        ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)⟩

/-- The steps of the twin of `HC17`: the free mutex moved, then acquired by Q. -/
def hc17FreeL : List Label := refMutexL ++ [.spawnVal 0 [] lsM [(0, 4)], .acquire 1 0]

/-- **S2-HC-17**, twin: the same `spawn` from the free mutex, then `acquire` by Q (C5, C16).
Expected and obtained: both `ok` and admitted. -/
theorem HC17_free :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc17FreeL
      (deriveSyncEff w0 1 2, regG2 4, []) ∧
    SpawnValStep km m2 0 [] lsM [(0, 4)] (.ok w0) ∧
    AcquireOutcome kMutex mutexLayout w0 regFree 1 0 (.ok (deriveSyncEff w0 1 2, regG2 4)) :=
  ⟨.cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
    .cons (by decide_encap) (.kernel (.ok (by decide))) <|
    .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
    .cons (by decide_encap) (.spawnVal (.ok (by decide))) <|
    .cons (by decide_encap) (.acquire (st' := (deriveSyncEff w0 1 2, regG2 4))
      ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) .nil,
    .ok (by decide), .ok ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩⟩

/-- `DDSound` of the two-position contract (Spec 1 §80). -/
theorem kTwoPos_dd : DDSound kTwoPos.toK := testKS_dd _ _ _

/-- **S2-HC-17**, under the two-position contract (C5, C12, C16, C18, C22). Expected and obtained:
the place 6 is `SharedMutable` of discipline `Atomic(4, 4)`; the prefix of `HC17` followed by O3 of
the grant, `resetLock` by Q and `acquire` by Q, and the twin from the free mutex, are
`EncapsulatedTrace` with the same states as under `kMutex`. Scope: this establishes neither the
physical move of an occupied controller nor the preservation of its publications. -/
theorem HC17_twoPositions :
    kTwoPos.toK.SharedMutable 6 ∧ kTwoPos.SharedDiscipline 6 = some (.atomic 4 4) ∧
    EncapsulatedTrace pm kTwoPos mutexLayout (m0, [], [])
      (hc17L ++ [.kernel 0 (.release 3), .resetLock 1 0, .acquire 1 0])
      (deriveSyncEff w2 1 2, regG2 5, []) ∧
    EncapsulatedTrace pm kTwoPos mutexLayout (m0, [], []) hc17FreeL
      (deriveSyncEff w0 1 2, regG2 4, []) :=
  ⟨by decide, rfl,
    .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
    .cons (by decide_encap) (.kernel (.ok (by decide))) <|
    .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
    .cons (by decide_encap)
      (.acquire (st' := (d3, regG2 3)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) <|
    .cons (by decide_encap) (.spawnVal (s' := w1) (.ok (by decide))) <|
    .cons (by decide_encap) (.kernel (s' := w2) ⟨_, .ok (by decide), rfl⟩) <|
    .cons (by decide_encap) (.resetLock (st' := (w2, regFree))
      ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩) <|
    .cons (by decide_encap) (.acquire (st' := (deriveSyncEff w2 1 2, regG2 5))
      ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) .nil,
    .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
    .cons (by decide_encap) (.kernel (.ok (by decide))) <|
    .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
    .cons (by decide_encap) (.spawnVal (s' := w0) (.ok (by decide))) <|
    .cons (by decide_encap) (.acquire (st' := (deriveSyncEff w0 1 2, regG2 4))
      ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) .nil⟩

/-! ## S2-HC-03 -/

/-- **S2-HC-03** (C22.6, C39; Spec 1 §68). The reference mutex, the grant 3 held: `writeShared` of
kind `store`, without annotation, on ∅, through `guarded` and through the grant, both exercisable.
Expected: `ok` through each. Through `guarded` it is excluded: `RightsReadFree` fails,
`RestrictedStep` and `ControllerRestriction` hold; the empty region does not lift the exclusion of
the subject `guarded`. Through the grant it is admitted. Obtained: as expected. Twin: the step
through the grant. Neighbors: `R40` (a nonempty region), `witness_d7` (the empty region alone). -/
theorem HC03 :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) (refMutexL ++ [.acquire 0 0])
      (d3, regG2 3, []) ∧
    WriteSharedCStep kMutex d3 0 2 [] none .store (.ok (writeSharedCEff d3 0 [])) ∧
    LStep kMutex mutexLayout (.writeShared 0 2 [] none .store) (d3, regG2 3, [])
      (writeSharedCEff d3 0 [], regG2 3, []) ∧
    RestrictedStep mutexLayout (d3, regG2 3, []) (.writeShared 0 2 [] none .store) ∧
    ControllerRestriction pm mutexLayout (d3, regG2 3, []) (.writeShared 0 2 [] none .store)
      (writeSharedCEff d3 0 [], regG2 3, []) ∧
    ¬ RightsReadFree kMutex mutexLayout (d3, regG2 3, []) (.writeShared 0 2 [] none .store) ∧
    WriteSharedCStep kMutex d3 0 3 [] none .store (.ok (writeSharedCEff d3 0 [])) ∧
    EncapStep pm kMutex mutexLayout (d3, regG2 3, []) (.writeShared 0 3 [] none .store)
      (writeSharedCEff d3 0 [], regG2 3, []) :=
  have h2 : WriteSharedCStep kMutex d3 0 2 [] none .store (.ok (writeSharedCEff d3 0 [])) :=
    .ok ⟨by decide, by decide, fun h => absurd rfl h⟩
  ⟨refMutex_encap.snoc (by decide_encap)
      (.acquire (st' := (d3, regG2 3)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩),
    h2, .writeShared h2, by unfold RestrictedStep; decide, by decide_ctl, by decide,
    .ok ⟨by decide, by decide, fun h => absurd rfl h⟩, by decide_encap⟩

/-! ## S2-HC-04 -/

/-- `o_c := derive(root_M, Observe, {lock})`, authority 3 (O1). -/
def c3 : SC := m2.set (deriveEff (m2.view 0) 0 [2] .observe)
/-- `o_s := derive(root_M, Observe, {slot})`, authority 4 (O1). -/
def c4 : SC := c3.set (deriveEff (c3.view 0) 0 [1] .observe)
/-- `spawn` of B (context 1, frame 1) yielding `o_c` and `o_s` (C4). -/
def c5 : SC := spawnEff c4 0 [3, 4] []
/-- `acquire` by B: the grant 5 (C16). -/
def c6 : SC := deriveSyncEff c5 1 2
/-- `store(o_c, T)` by B, through the grant (O8). -/
def c7 : SC := storeEffC c6 1 3 3
/-- `derive(o_c, Observe, {lock})` by B, authority 6, held by its frame (O1). -/
def c8 : SC := c7.set (deriveEff (c7.view 1) 3 [2] .observe)

/-- The steps of `HC04` up to the O8 of `o_c` into `T`. -/
def hc04L : List Label :=
  refMutexL ++ [.kernel 0 (.derive 0 [2] .observe), .kernel 0 (.derive 0 [1] .observe),
    .spawn 0 [3, 4] [], .acquire 1 0, .kernel 1 (.store 3 3)]

/-- **S2-HC-04**, reach: the reference mutex, two O1 (controller, `slot`), `spawn` of B yielding
both, `acquire` by B, O8 of the controller observation into `T`. -/
theorem HC04_trace : EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc04L
    (c7, regG2 5, []) :=
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.spawn (.ok (by decide))) <|
  .cons (by decide_encap)
    (.acquire (st' := (c6, regG2 5)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩) <|
  .cons (by decide_encap) (.kernel (.ok (by decide))) .nil

/-- **S2-HC-04** (C17.4, C22.6; Spec 1 §43, §62, §65). B holds the grant 5 and `o_s`; `o_c` is
stored in `T`. Expected: `unlock` by B satisfies C17.1–C17.4, the prospective control included, and
is `ok`; it is excluded, `RightsReadFree` alone failing: the controller right has a guard-free
justification before O3 and none in the prospective state. Obtained: as expected. Twins:
`HC04_noSlot`, `HC04_rederived`. -/
theorem HC04 :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], []) hc04L (c7, regG2 5, []) ∧
    UnlockOutcome mutexLayout c7 (regG2 5) 1 0 (.ok (prospectiveUnlock c7 1 5, regFree)) ∧
    (⟨2, some 5⟩ : SyncEntry).Live c7 ∧ ReleaseDiag (c7.view 1) 5 ∧
    CtrlRight mutexLayout c7 ⟨2, some 5⟩ (c7.view 1).top ∧
    CtrlRight mutexLayout (prospectiveUnlock c7 1 5) ⟨2, some 5⟩ (c7.view 1).top ∧
    RestrictedStep mutexLayout (c7, regG2 5, []) (.unlock 1 0) ∧
    ControllerRestriction pm mutexLayout (c7, regG2 5, []) (.unlock 1 0)
      (prospectiveUnlock c7 1 5, regFree, []) ∧
    ¬ RightsReadFree kMutex mutexLayout (c7, regG2 5, []) (.unlock 1 0) ∧
    HasRightFree (c7, regG2 5) 1 .observe 2 ∧
    ¬ HasRightFree (prospectiveUnlock c7 1 5, regG2 5) 1 .observe 2 :=
  ⟨HC04_trace, .ok ⟨⟨2, some 5⟩, 5, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩,
    by decide, by decide, by decide, by decide, by unfold RestrictedStep; decide, by decide_ctl,
    by decide, by decide, by decide⟩

/-- **S2-HC-04**, first twin (C17.4): without `o_s` (the states of `witness_3c`). Expected and
obtained: `unlock` is `reject`; C17.1–C17.3 and the right before O3 hold, the prospective right of
C17.4 fails. -/
theorem HC04_noSlot :
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc05L ++ [.acquire 1 0] ++ [.kernel 1 (.store 3 3)]) (n6, regG2 4, []) ∧
    UnlockOutcome mutexLayout n6 (regG2 4) 1 0 .reject ∧
    (⟨2, some 4⟩ : SyncEntry).Live n6 ∧ ReleaseDiag (n6.view 1) 4 ∧
    CtrlRight mutexLayout n6 ⟨2, some 4⟩ (n6.view 1).top ∧
    ¬ CtrlRight mutexLayout (prospectiveUnlock n6 1 4) ⟨2, some 4⟩ (n6.view 1).top :=
  ⟨(HC05_trace.snoc (by decide_encap)
      (.acquire (st' := (n5, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩)).snoc
      (by decide_encap) (.kernel (.ok (by decide))),
    witness_3c.2.2.2.2.2.2.2.2, by decide, by decide, by decide, by decide⟩

/-- **S2-HC-04**, second twin (C17.4, C22.6; Spec 1 §60). After the O8, B derives from `o_c`, stored
in `T` and reached through the grant, an observation of the controller held by its frame. Expected
and obtained: the derivation is `ok` and admitted; `unlock` is then `ok` and admitted, this route
surviving in the prospective state. `witness_3d` has the form of this step, with one observation. -/
theorem HC04_rederived :
    opStepC km (.derive 3 [2] .observe) 1 c7 (.ok c8) ∧
    (c8.A[6]?).map (·.holder) = some (.frame 1) ∧
    UnlockOutcome mutexLayout c8 (regG2 5) 1 0 (.ok (prospectiveUnlock c8 1 5, regFree)) ∧
    EncapsulatedTrace pm kMutex mutexLayout (m0, [], [])
      (hc04L ++ [.kernel 1 (.derive 3 [2] .observe)] ++ [.unlock 1 0])
      (prospectiveUnlock c8 1 5, regFree, []) ∧
    HasRightFree (prospectiveUnlock c8 1 5, regG2 5) 1 .observe 2 :=
  ⟨⟨_, .ok (by decide), rfl⟩, by decide,
    .ok ⟨⟨2, some 5⟩, 5, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩,
    (HC04_trace.snoc (lbl := .kernel 1 (.derive 3 [2] .observe)) (by decide_encap)
      (.kernel ⟨_, .ok (by decide), rfl⟩)).snoc (by decide_encap)
      (.unlock (st' := (prospectiveUnlock c8 1 5, regFree))
        ⟨⟨2, some 5⟩, 5, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩),
    by decide⟩

/-! ## S2-HC-07 -/

/-- `write3(H)` through its root authority (O10). -/
def g4 : SC := f4.set (write3Eff (f4.view 0) [3])
/-- The two root locals of the child: places 4 and 5. -/
def ls2 : LocalShape := [(none, 0), (none, 0)]

/-- The construction of `v` (place 1) and of `H` (place 3), owned by `v`. -/
def framesL : List Label :=
  [.kernel 0 (.enter [] [(none, 0), (none, 0)]), .kernel 0 (.write 1 [1]),
    .kernel 0 (.write 2 [2]), .kernel 0 (.alloc 2 1 [(none, 0)])]

/-- **S2-HC-07**, **S2-HC-08**, reach: the frame of context 0 with `v` (place 1) and the provider
(place 2), and `H` (place 3) allocated under the owner `v` (O6, O10, O14). -/
theorem frames_encap : EncapsulatedTrace pm kFrames mutexLayout (f0, [], []) framesL
    (f4, [], []) :=
  .cons (by decide_encap) (.kernel (.ok (by decide))) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons ⟨by unfold RestrictedStep; decide, (fun _ h => absurd h List.not_mem_nil), by decide⟩
    (.kernel ⟨_, .ok (by decide) trivial, rfl⟩) .nil

/-- **S2-HC-07**, reach: the prefix of `frames_encap`, then O10 of `H` through its root
authority. -/
theorem HC07_trace : EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
    (framesL ++ [.kernel 0 (.write 3 [3])]) (g4, [], []) :=
  frames_encap.snoc (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩)

/-- **S2-HC-07** (C5.2, C5 items 1 and 3; Spec 1 §63.1, §63.3, §63.4). `spawn` by value of `v`, then
of `H`, owned by `v`, into two new locals. Expected: `reject`, `transfers` alone failing: the first
transfer satisfies all its preconditions; at the second, `H` has moved with `v`, `srcRight` fails
and, for the same reason, `noOutsideDerived` has no ground, the other fields holding. No `ok`
outcome, no labelled step, no child. The state between the two transfers is a state of the
computation, not a public one. Obtained: as expected. Twin: `HC07_ordered`. -/
theorem HC07 :
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], []) (framesL ++ [.kernel 0 (.write 3 [3])])
      (g4, [], []) ∧
    SpawnValStep kf g4 0 [] ls2 [(1, 4), (3, 5)] .reject ∧
    SpawnValDiag kf g4 0 [] ls2 [(1, 4), (3, 5)] (transfers := false) ∧
    ValTransferDiag kf (spawnCreate g4 0 ls2) 0
      (spawnValEff g4 0 [] ls2 [(1, 4), (3, 5)]).flat 1 4 ∧
    ValTransferDiag kf (transferEffC (spawnCreate g4 0 ls2) 0 1 4) 0
      (spawnValEff g4 0 [] ls2 [(1, 4), (3, 5)]).flat 3 5
      (srcRight := false) (noOutsideDerived := false) ∧
    (∀ s', ¬ SpawnValStep kf g4 0 [] ls2 [(1, 4), (3, 5)] (.ok s')) ∧
    ∀ st', ¬ LStep kFrames mutexLayout (.spawnVal 0 [] ls2 [(1, 4), (3, 5)]) (g4, [], []) st' := by
  have d : SpawnValDiag kf g4 0 [] ls2 [(1, 4), (3, 5)] (transfers := false) := by decide
  have hn : ¬ SpawnValPre kf g4 0 [] ls2 [(1, 4), (3, 5)] := fun h => no d.2.2.2.2.1 h.transfers
  exact ⟨HC07_trace, .reject hn, d, by decide, by decide,
    (spawnVal_blocked (L := mutexLayout) (reg := []) (ar := []) hn).1, (spawnVal_blocked hn).2⟩

/-- `spawn` by value of `H`, then of `v` (C5). -/
def g5 : SC := spawnValEff g4 0 [] ls2 [(3, 5), (1, 4)]

/-- **S2-HC-07**, twin: `H`, then `v` (C5; Spec 1 §63). Expected and obtained: `ok` and admitted;
`v` and `H` are `Moved`, both destinations are `Init`, and the owner of the root `H` becomes the
destination of `v`. -/
theorem HC07_ordered :
    SpawnValStep kf g4 0 [] ls2 [(3, 5), (1, 4)] (.ok g5) ∧
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
      (framesL ++ [.kernel 0 (.write 3 [3])] ++ [.spawnVal 0 [] ls2 [(3, 5), (1, 4)]])
      (g5, [], []) ∧
    g5.flat.I 1 = .moved ∧ g5.flat.I 3 = .moved ∧ g5.flat.I 4 = .init ∧ g5.flat.I 5 = .init ∧
    (g4.P[3]?).map (·.owner) = some (.place 1) ∧ (g5.P[3]?).map (·.owner) = some (.place 4) :=
  ⟨.ok (by decide), HC07_trace.snoc (by decide_encap) (.spawnVal (.ok (by decide))),
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## S2-HC-08 -/

/-- `a := derive(root_H, Modify, ∅)`, authority 4 (O1). -/
def h5 : SC := f4.set (deriveEff (f4.view 0) 3 [] .modify)
/-- `a := derive(root_H, Observe, ∅)`, authority 4 (O1). -/
def h5o : SC := f4.set (deriveEff (f4.view 0) 3 [] .observe)
/-- `a := derive(root_p, Modify, ∅)`, authority 4, `p` being the provider (O1). -/
def h5p : SC := f4.set (deriveEff (f4.view 0) 2 [] .modify)

/-- **S2-HC-08** (C4.5, C5.4; Spec 1 §72.3). `a` is derived from the root authority of `H` in
`Modify` on ∅; `spawn` by value of `v`, which owns `H`, yielding `a`. Expected: `reject`,
`originHidden` alone failing: the origin of `a` moves with `v` into the child. Obtained: as
expected. Twins: `HC08_twins`. -/
theorem HC08 :
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
      (framesL ++ [.kernel 0 (.derive 3 [] .modify)]) (h5, [], []) ∧
    SpawnValStep kf h5 0 [4] [(none, 0)] [(1, 4)] .reject ∧
    SpawnValDiag kf h5 0 [4] [(none, 0)] [(1, 4)] (originHidden := false) := by
  have d : SpawnValDiag kf h5 0 [4] [(none, 0)] [(1, 4)] (originHidden := false) := by decide
  exact ⟨frames_encap.snoc (by decide_encap) (.kernel ⟨_, .ok (by decide), rfl⟩),
    .reject (fun h => no d.2.2.2.2.2.2.2.2.2.1 h.originHidden), d⟩

/-- **S2-HC-08**, three contrasts (C5; Spec 1 §72.3): `a` in `Observe` on ∅; `a` derived in `Modify`
on ∅ from the root authority of the provider; `a` kept by the creator, no parameter, the transfer
maintained. Expected and obtained: the three composites are `ok` and admitted. The verdict is that
of the `spawn`; a later termination would be another probe. -/
theorem HC08_twins :
    (SpawnValStep kf h5o 0 [4] [(none, 0)] [(1, 4)]
        (.ok (spawnValEff h5o 0 [4] [(none, 0)] [(1, 4)])) ∧
      EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
        (framesL ++ [.kernel 0 (.derive 3 [] .observe)] ++ [.spawnVal 0 [4] [(none, 0)] [(1, 4)]])
        (spawnValEff h5o 0 [4] [(none, 0)] [(1, 4)], [], [])) ∧
    (SpawnValStep kf h5p 0 [4] [(none, 0)] [(1, 4)]
        (.ok (spawnValEff h5p 0 [4] [(none, 0)] [(1, 4)])) ∧
      EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
        (framesL ++ [.kernel 0 (.derive 2 [] .modify)] ++ [.spawnVal 0 [4] [(none, 0)] [(1, 4)]])
        (spawnValEff h5p 0 [4] [(none, 0)] [(1, 4)], [], [])) ∧
    (SpawnValStep kf h5 0 [] [(none, 0)] [(1, 4)]
        (.ok (spawnValEff h5 0 [] [(none, 0)] [(1, 4)])) ∧
      EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
        (framesL ++ [.kernel 0 (.derive 3 [] .modify)] ++ [.spawnVal 0 [] [(none, 0)] [(1, 4)]])
        (spawnValEff h5 0 [] [(none, 0)] [(1, 4)], [], [])) :=
  ⟨⟨.ok (by decide), (frames_encap.snoc (lbl := .kernel 0 (.derive 3 [] .observe)) (by decide_encap)
      (.kernel ⟨_, .ok (by decide), rfl⟩)).snoc (by decide_encap) (.spawnVal (.ok (by decide)))⟩,
    ⟨.ok (by decide), (frames_encap.snoc (lbl := .kernel 0 (.derive 2 [] .modify)) (by decide_encap)
      (.kernel ⟨_, .ok (by decide), rfl⟩)).snoc (by decide_encap) (.spawnVal (.ok (by decide)))⟩,
    ⟨.ok (by decide), (frames_encap.snoc (lbl := .kernel 0 (.derive 3 [] .modify)) (by decide_encap)
      (.kernel ⟨_, .ok (by decide), rfl⟩)).snoc (by decide_encap) (.spawnVal (.ok (by decide)))⟩⟩

/-! ## S2-HC-09 -/

/-- P enters `f` (frame 1) with a local `X` (place 1, root authority 1) (O6). -/
def q1 : SC := enterEffC f0 0 [] [(none, 0)]
/-- `write3(X)` through its root authority (O10). -/
def q2 : SC := q1.set (write3Eff (q1.view 0) [1])
/-- `derive(root_X, Observe, {X})` by P, authority 2 (O1). -/
def q3 : SC := q2.set (deriveEff (q2.view 0) 1 [1] .observe)
/-- `spawn` of A (context 1, frame 2) yielding the authority 2 (C4). -/
def q4 : SC := spawnEff q3 0 [2] []
/-- `b := derive(2, Observe, {X})` by A, authority 3 (O1). -/
def q5 : SC := q4.set (deriveEff (q4.view 1) 2 [1] .observe)
/-- `spawn` of B (context 2, frame 3) by A yielding `b` (C4). -/
def q6 : SC := spawnEff q5 1 [3] []
/-- `terminate` of A (C7). -/
def q7 : SC := termEffC q6 1
/-- O3 of `b` by B. -/
def q10 : SC := q7.set (releaseEff (q7.view 2) 3)
/-- Exit of `f` by P while B lives (C6). -/
def q11 : SC := exitEffC q10 0
/-- `terminate` of B after the exit of `f` (C7). -/
def q12 : SC := termEffC q11 2
/-- `terminate` of B before the exit of `f` (C7). -/
def q11' : SC := termEffC q10 2
/-- Exit of `f` by P after `join(B)` (C6). -/
def q12' : SC := exitEffC q11' 0

/-- `HC09`: only `join(A)`, twice, precedes the exit of `f`. -/
def hc09L : List Label :=
  [.kernel 0 (.enter [] [(none, 0)]), .kernel 0 (.write 1 [1]), .kernel 0 (.derive 1 [1] .observe),
    .spawn 0 [2] [], .kernel 1 (.derive 2 [1] .observe), .spawn 1 [3] [], .terminate 1, .join 0 1,
    .join 0 1, .kernel 2 (.read 3 [1]), .kernel 2 (.release 3), .kernel 0 .exit, .terminate 2]
/-- The states of `HC09`. -/
def hc09σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (f0, [], []) | 1 => (q1, [], []) | 2 => (q2, [], []) | 3 => (q3, [], [])
  | 4 => (q4, [], []) | 5 => (q5, [], []) | 6 => (q6, [], []) | 7 | 8 | 9 | 10 => (q7, [], [])
  | 11 => (q10, [], []) | 12 => (q11, [], []) | _ => (q12, [], [])

/-- `HC09`, twin: B terminates and P observes it before the exit of `f`. -/
def hc09L' : List Label :=
  [.kernel 0 (.enter [] [(none, 0)]), .kernel 0 (.write 1 [1]), .kernel 0 (.derive 1 [1] .observe),
    .spawn 0 [2] [], .kernel 1 (.derive 2 [1] .observe), .spawn 1 [3] [], .terminate 1, .join 0 1,
    .join 0 1, .kernel 2 (.read 3 [1]), .kernel 2 (.release 3), .terminate 2, .join 0 2,
    .kernel 0 .exit]
/-- The states of the twin of `HC09`. -/
def hc09σ' : Nat → SC × SyncReg × ArenaReg
  | 0 => (f0, [], []) | 1 => (q1, [], []) | 2 => (q2, [], []) | 3 => (q3, [], [])
  | 4 => (q4, [], []) | 5 => (q5, [], []) | 6 => (q6, [], []) | 7 | 8 | 9 | 10 => (q7, [], [])
  | 11 => (q10, [], []) | 12 | 13 => (q11', [], []) | _ => (q12', [], [])

/-- **S2-HC-09**, reach: the thirteen steps of `hc09L`, each `ok` and admitted. -/
theorem HC09_run : EncapRun pm kFrames mutexLayout hc09σ hc09L := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 6, _ => cases hl; exact ⟨by decide_encap, .terminate (.ok (by decide))⟩
  | 7, _ => cases hl; exact ⟨by decide_encap, .join (.ok (by decide) (by decide))⟩
  | 8, _ => cases hl; exact ⟨by decide_encap, .join (.ok (by decide) (by decide))⟩
  | 9, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 10, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 11, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 12, _ => cases hl; exact ⟨by decide_encap, .terminate (.ok (by decide))⟩

/-- **S2-HC-09**, twin, reach: the fourteen steps of `hc09L'`, each `ok` and admitted. -/
theorem HC09_run' : EncapRun pm kFrames mutexLayout hc09σ' hc09L' := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 6, _ => cases hl; exact ⟨by decide_encap, .terminate (.ok (by decide))⟩
  | 7, _ => cases hl; exact ⟨by decide_encap, .join (.ok (by decide) (by decide))⟩
  | 8, _ => cases hl; exact ⟨by decide_encap, .join (.ok (by decide) (by decide))⟩
  | 9, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 10, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 11, _ => cases hl; exact ⟨by decide_encap, .terminate (.ok (by decide))⟩
  | 12, _ => cases hl; exact ⟨by decide_encap, .join (.ok (by decide) (by decide))⟩
  | 13, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩

/-- **S2-HC-09** (C6–C8; Spec 1 §66, §73.4). P (context 0) enters `f` with a local `X`, writes it,
yields an observation to A (context 1); A derives `b`, yields it to B (context 2) and terminates.
Expected: `b` is active, its origin becoming the root authority of `X`, and the parent frame of B
becomes `f`; `join` of A by P is `ok`, twice, with two labels and an unchanged state; `join` of B,
live, by P has no outcome and no labelled step; `join` of B, live and known, by A, terminated, is
`reject`; O9 of `X` by B through `b` is `ok`; the exit of `f` before the return of `b` is `reject`,
`origins` alone failing; after O3 of `b` the exit is `ok`, the parent frame of B becomes the frame
0, and B terminates. Obtained: as expected. Twin: `HC09_twin`. -/
theorem HC09 :
    hc09σ 0 = (SC.ofS3 (S3.init frameStatics), [], []) ∧
    EncapRun pm kFrames mutexLayout hc09σ hc09L ∧ hc09σ hc09L.length = (q12, [], []) ∧
    q7.flat.Active 3 ∧ q6.flat.org 3 = some 2 ∧ q7.flat.org 3 = some 1 ∧
    q6.ctxParent 2 = some 2 ∧ q7.ctxParent 2 = some 1 ∧
    JoinStep q7 0 1 (.ok q7) ∧ hc09L[7]? = some (.join 0 1) ∧ hc09L[8]? = some (.join 0 1) ∧
    JoinNotEnabled q7 0 2 ∧ (∀ o, ¬ JoinStep q7 0 2 o) ∧
    (∀ st', ¬ LStep kFrames mutexLayout (.join 0 2) (q7, [], []) st') ∧
    q7.Live 2 ∧ ¬ q7.Live 1 ∧ JoinStep q7 1 2 .reject ∧
    opStepC kf (.read 3 [1]) 2 q7 (.ok q7) ∧
    opStepC kf .exit 0 q7 .reject ∧ ExitDiag kf q7 0 (origins := false) ∧
    opStepC kf (.release 3) 2 q7 (.ok q10) ∧ opStepC kf .exit 0 q10 (.ok q11) ∧
    q11.ctxParent 2 = some 0 ∧ TermStep kf q11 2 (.ok q12) := by
  have hn : JoinNotEnabled q7 0 2 := by unfold JoinNotEnabled; decide
  have hj := (join_classes (s := q7) (c := 0) (d := 2)).2.2.2.1 hn
  have d : ExitDiag kf q7 0 (origins := false) := by decide
  exact ⟨rfl, HC09_run, rfl, by decide, by decide, by decide, by decide, by decide,
    .ok (by decide) (by decide), rfl, rfl, hn, hj,
    fun st' h => by cases h with | join h => exact hj _ h, by decide, by decide,
    .deadRequester (by decide), ⟨_, .ok (by decide), rfl⟩,
    .reject (fun h => no d.2.2.1 h.origins), d, ⟨_, .ok (by decide), rfl⟩, .ok (by decide),
    by decide, .ok (by decide)⟩

/-- **S2-HC-09**, twin (C7, C8, C6): after its read and its O3, B terminates before the exit and P
joins it. Expected and obtained: every step `ok` and admitted, the exit included. -/
theorem HC09_twin :
    hc09σ' 0 = (SC.ofS3 (S3.init frameStatics), [], []) ∧
    EncapRun pm kFrames mutexLayout hc09σ' hc09L' ∧ hc09σ' hc09L'.length = (q12', [], []) ∧
    hc09L'[9]? = some (.kernel 2 (.read 3 [1])) ∧ TermStep kf q10 2 (.ok q11') ∧
    JoinStep q11' 0 2 (.ok q11') ∧ opStepC kf .exit 0 q11' (.ok q12') :=
  ⟨rfl, HC09_run', rfl, rfl, .ok (by decide), .ok (by decide) (by decide), .ok (by decide)⟩

/-! ## S2-HC-10 -/

/-- The local contract of `HC10`: only `X` (place 0) is `SharedMutable`, of discipline
`Confined`. -/
abbrev kConf : KShared :=
  testKS [0] (fun l => if l = 0 then some .confined else none) (fun _ => none)

/-- `DDSound` of `kConf` (Spec 1 §80). -/
theorem kConf_dd : DDSound kConf.toK := testKS_dd _ _ _

/-- The only `Confined` leaf of `kConf` is `X` (C35). -/
theorem kConf_conf : ∀ l, ConfinedLeaf kConf l → l ∈ [0] := fun l h => by
  unfold ConfinedLeaf at h; simp only [testKS] at h
  by_cases hl : l = 0
  · exact hl ▸ List.mem_singleton.2 rfl
  · simp [hl] at h

/-- P enters `f` yielding the observation 4 of `p` (O6). -/
def k1 : SC := enterEffC w13s4 0 [4] []
/-- `spawn` of A (context 1) yielding the authority 4 (C4). -/
def k2 : SC := spawnEff k1 0 [4] []
/-- `derive(root_p, Modify, {p})` by P, authority 3 (O1). -/
def u1 : SC := w13s2.set (deriveEff (w13s2.view 0) 1 [1] .modify)
/-- P enters `f` yielding the authority 3 (O6). -/
def u2 : SC := enterEffC u1 0 [3] []
/-- `spawn` of A (context 1) yielding the authority 3 (C4). -/
def u3 : SC := spawnEff u2 0 [3] []

/-- The steps of `HC10`. -/
def hc10L : List Label :=
  [.kernel 0 (.derive 0 [0] .modify), .kernel 0 (.store 2 1), .kernel 0 (.derive 1 [1] .observe),
    .kernel 0 (.derive 1 [1] .observe), .kernel 0 (.enter [4] []), .spawn 0 [4] []]
/-- The states of `HC10`. -/
def hc10σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (w13s0, [], []) | 1 => (w13s1, [], []) | 2 => (w13s2, [], []) | 3 => (w13s3, [], [])
  | 4 => (w13s4, [], []) | 5 => (k1, [], []) | _ => (k2, [], [])
/-- The steps of the twin of `HC10`. -/
def hc10L' : List Label :=
  [.kernel 0 (.derive 0 [0] .modify), .kernel 0 (.store 2 1), .kernel 0 (.derive 1 [1] .modify),
    .kernel 0 (.enter [3] []), .spawn 0 [3] []]
/-- The states of the twin of `HC10`. -/
def hc10σ' : Nat → SC × SyncReg × ArenaReg
  | 0 => (w13s0, [], []) | 1 => (w13s1, [], []) | 2 => (w13s2, [], []) | 3 => (u1, [], [])
  | 4 => (u2, [], []) | _ => (u3, [], [])

/-- **S2-HC-10**, reach under `kConf`: the O8 and the two observations of `p` of W13, the entry into
`f` yielding one of them, the `spawn` of A yielding it. -/
theorem HC10_run : EncapRun pm kConf mutexLayout hc10σ hc10L := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩

/-- **S2-HC-10**, twin, reach under `kConf`. -/
theorem HC10_run' : EncapRun pm kConf mutexLayout hc10σ' hc10L' := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩

set_option synthInstance.maxSize 1024 in
/-- **S2-HC-10** (C35, C43, C45, C51 item 2(c)). The `Modify` authority 2 on `X` is stored in `p`; P
(context 0) keeps an observation of `p` in its base frame, enters `f` yielding the other one, then
yields it to A (context 1). Expected: the authority 2 is not exercisable from the top frame of P,
and yet `cap` is `Observe` for P and for A, the frames below the top being counted (C43):
`ConfinedExcl` fails, no step having accessed `X`. Obtained: as expected. Twin, in the same
statement: a single `Modify` derivation of `p` yielded to `f`, then to A: `cap` is `none` for P and
`Modify` for A, and `ConfinedExcl` holds along the trace. `kConf` grants the class of `X`; that an
implementation confines it is outside this test. -/
theorem HC10 :
    (hc10σ 0 = (SC.ofS3 (S3.init w13Statics), [], []) ∧
      EncapRun pm kConf mutexLayout hc10σ hc10L ∧ hc10σ hc10L.length = (k2, [], []) ∧
      (k2.A[2]?).map (·.holder) = some (.place 1) ∧
      ¬ (k2.view 0).ExercisableAt 2 .observe ∧ ¬ (k2.view 0).ExercisableAt 2 .modify ∧
      cap k2 [] 0 0 = some .observe ∧ cap k2 [] 1 0 = some .observe ∧
      ¬ ConfinedExcl kConf hc10σ hc10L) ∧
    hc10σ' 0 = (SC.ofS3 (S3.init w13Statics), [], []) ∧
      EncapRun pm kConf mutexLayout hc10σ' hc10L' ∧ hc10σ' hc10L'.length = (u3, [], []) ∧
      cap u3 [] 0 0 = none ∧ cap u3 [] 1 0 = some .modify ∧ ConfinedExcl kConf hc10σ' hc10L' :=
  ⟨⟨rfl, HC10_run, rfl, by decide, by decide, by decide, by decide, by decide,
    fun h => absurd (h 6 (by decide) 0 rfl 0 1 (by decide) (by decide)) (by decide)⟩,
    rfl, HC10_run', rfl, by decide, by decide,
    confinedExcl_of_check [0] 2 kConf_conf (by decide) (by decide +kernel)⟩

/-! ## S2-HC-06 -/

/-- `unlock` of the grant 4 (C17). -/
def z5 : SC := prospectiveUnlock p3g 0 4
/-- `transfer(M, M′)` (O4). -/
def z6 : SC := transferEffC z5 0 0 4
/-- `transfer(M′, M)` (O4). -/
def z7 : SC := transferEffC z6 0 4 0
/-- `acquire`: the grant 5 (C16). -/
def z8 : SC := deriveSyncEff z7 0 3

/-- The steps of `HC06`. -/
def hc06L : List Label :=
  pL ++ [.acquire 0 0, .unlock 0 0, .kernel 0 (.transfer 0 4), .kernel 0 (.transfer 4 0),
    .acquire 0 0]
/-- The states of `HC06`. -/
def hc06σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (p0, [], []) | 1 => (p1, [], []) | 2 => (p2, [], []) | 3 => (p2, pReg, [])
  | 4 => (p3g, [⟨3, some 4⟩], []) | 5 => (z5, pReg, []) | 6 => (z6, pReg, [])
  | 7 => (z7, pReg, []) | _ => (z8, [⟨3, some 5⟩], [])

/-- **S2-HC-06**, reach under `kTwoPos`: the reference mutex beside `M′`, `acquire`, `unlock`, two
O4 of the whole value, `acquire`. -/
theorem HC06_run : EncapRun pm kTwoPos mutexLayout hc06σ hc06L := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .newMutex (st' := (p2, pReg)) ⟨by decide, rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .acquire (st' := (p3g, [⟨3, some 4⟩]))
      ⟨⟨3, none⟩, rfl, by decide, by decide, rfl⟩⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .unlock (st' := (z5, pReg))
      ⟨⟨3, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 6, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 7, _ => cases hl; exact ⟨by decide_encap, .acquire (st' := (z8, [⟨3, some 5⟩]))
      ⟨⟨3, none⟩, rfl, by decide, by decide, rfl⟩⟩

/-- **S2-HC-06** (C12, C16, C17, C22.3, C22.4, C49; Spec 1 §63), under the two-position contract.
`acquire`, `unlock` (step 4), O4 of `M` into `M′`, O4 of `M′` into `M`, `acquire` (step 7), no
protocol step lying between the two transfers. Expected: every step `ok` and admitted; `ctlOf` is 2,
then 6, then 2; the stability hypothesis of `lock_order` holds between the steps 4 and 7, although
the controller was elsewhere in between. Obtained: as expected. Twin: the direct sequence without
transfer, graph `hc06Direct` of `Ern.Corpus.S2HCE`. Scope: the event side is `HC06G`; `lock_order`
is not applied there to the graph with the copy write. -/
theorem HC06 :
    hc06σ 0 = (SC.ofS3 (S3.init mutexPrimeStatics), [], []) ∧
    EncapRun pm kTwoPos mutexLayout hc06σ hc06L ∧
    hc06σ hc06L.length = (z8, [⟨3, some 5⟩], []) ∧
    AcquireOutcome kTwoPos mutexLayout p2 pReg 0 0 (.ok (p3g, [⟨3, some 4⟩])) ∧
    UnlockOutcome mutexLayout p3g [⟨3, some 4⟩] 0 0 (.ok (z5, pReg)) ∧
    opStepC kTwoPos.toK (.transfer 0 4) 0 z5 (.ok z6) ∧
    opStepC kTwoPos.toK (.transfer 4 0) 0 z6 (.ok z7) ∧
    AcquireOutcome kTwoPos mutexLayout z7 pReg 0 0 (.ok (z8, [⟨3, some 5⟩])) ∧
    ctlOf mutexLayout (hc06σ 5) 0 = some 2 ∧ ctlOf mutexLayout (hc06σ 6) 0 = some 6 ∧
    ctlOf mutexLayout (hc06σ 7) 0 = some 2 ∧
    hc06L[4]? = some (.unlock 0 0) ∧ hc06L[7]? = some (.acquire 0 0) ∧
    ¬ ProtoOn hc06L 0 5 ∧ ¬ ProtoOn hc06L 0 6 ∧
    (∀ k, 4 ≤ k → k ≤ 7 → ProtoOn hc06L 0 k → ctlOf mutexLayout (hc06σ k) 0 = some 2) :=
  ⟨rfl, HC06_run, rfl, .ok ⟨⟨3, none⟩, rfl, by decide, by decide, rfl⟩,
    .ok ⟨⟨3, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩,
    .ok (by decide), .ok (by decide), .ok ⟨⟨3, none⟩, rfl, by decide, by decide, rfl⟩,
    by decide, by decide, by decide, rfl, rfl, by decide, by decide,
    fun k _ _ => stab_of_check (by decide) k⟩

end Ern.Corpus.S2HC
