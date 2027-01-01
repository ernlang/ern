import Ern.ControlFlow.HeadLink
import Ern.Corpus.ControlFlowMoves

/-!
# Control flow corpus: the scripts of requests (test module)

A script gives the operations of several contexts, in order, from the initialization, without any plan: it shows what the memory and the concurrency models allow, and nothing about the formation of a program or its acceptance (B7.31–32). `play` computes it if each request is legal, enabled and has its observation; `played` gives the actual steps and their encapsulated trace (S2 C22).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles

/-- A context, its request and the observation. -/
abbrev Move := Nat × Demand Θf × Obs

/-- The initialization without statics (S1 §47; S2 C2). -/
def start : Shared := ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩

/-- The request is legal, enabled, has the observation and does not fail (B1.2). -/
def Able (x : Move) (st : Shared) : Prop := st.L.reg.isEmpty = true ∧ st.L.ar.isEmpty = true ∧ (Check x.1 x.2.1 st.S st.V ∧ EndsMet x.1 x.2.1 st) ∧ Enabled x.2.1 st ∧ AdmCheck .typed x.2.1 st.S st.V x.2.2 ∧ Provided x.1 x.2.1 st.S

instance decAble (x : Move) (st : Shared) : Decidable (Able x st) := by unfold Able; infer_instance

theorem Able.legal {x : Move} {st : Shared} (h : Able x st) : Legal x.1 x.2.1 st := by
  obtain ⟨h₁, h₂, hc, -⟩ := h
  refine legal_of_checks ?_ hc.1 hc.2
  rw [show st.L = ⟨st.L.reg, st.L.ar⟩ from rfl, List.isEmpty_iff.1 h₁, List.isEmpty_iff.1 h₂]

theorem Able.succ {x : Move} {st : Shared} (h : Able x st) : Succ x.1 x.2.1 st x.2.2 (result st.S x.2.1 x.2.2) (effect x.1 x.2.1 x.2.2 st) := by
  have hl := h.legal
  obtain ⟨-, -, -, he, ho, hp⟩ := h
  have ho := adm_of_check ho
  exact ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hp.not_fails _).2 rfl, rfl, rfl, rfl⟩

/-- The steps of a script (B1.1.7), from `st`. -/
inductive Steps : Shared → List Move → Shared → Prop where
  | nil {st : Shared} : Steps st [] st
  | cons {st st₁ st₂ : Shared} {x : Move} {l : List Move} {w : Edge × Option LVal} : Succ x.1 x.2.1 st x.2.2 w st₁ → Steps st₁ l st₂ → Steps st (x :: l) st₂

/-- Every step is one of the encapsulated concurrency model (S2 C22). -/
theorem Steps.trace {st st' : Shared} {l : List Move} (h : Steps st l st') : ∃ lbls, EncapsulatedTrace Θf.pm Θf.ks Θf.L st.kern lbls st'.kern := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons hs _ ih => obtain ⟨lbls, h⟩ := ih; exact ⟨_, encapTrace_append (succ_trace hs) h⟩

/-- The state after a script, if each of its requests can be done. -/
def play : List Move → Shared → Option Shared
  | [], st => some st
  | x :: l, st => if Able x st then force (effect x.1 x.2.1 x.2.2 st) (play l) else none

theorem play_steps : ∀ {l : List Move} {st st' : Shared}, play l st = some st' → Steps st l st'
  | [], _, _, h => by cases h; exact .nil
  | x :: l, st, st', h => by
    unfold play at h
    split at h
    · rename_i hx; rw [Force.eq] at h; exact .cons hx.succ (play_steps h)
    · cases h

/-- **An encapsulated execution from the initialization**, whose operations are those of the script, and whose last state satisfies `φ`. -/
def Played (l : List Move) (φ : Shared → Prop) : Prop := ∃ st, Steps start l st ∧ (∃ lbls, EncapsulatedTrace Θf.pm Θf.ks Θf.L start.kern lbls st.kern) ∧ φ st

theorem played {l : List Move} {φ : Shared → Prop} [DecidablePred φ] (h : (play l start).map (fun st => decide (φ st)) = some true) : Played l φ := by
  obtain ⟨st, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨st, play_steps h₁, (play_steps h₁).trace, of_decide_eq_true h₂⟩

/-! ## The two verdicts of a creation -/

/-- The kernel verdict on a creation (S2 C4, C5). -/
def Creates (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Prop := LaunchPre Θf.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs)

instance decCreates (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Decidable (Creates c ps s vs st) := by unfold Creates; infer_instance

/-- The verdict of R1-M on a creation (B7.33), apart from that of the kernel: at the start of each transfer for the other contexts, and after the yields for the creator. -/
def Unkept (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Prop :=
  (∀ x ∈ transferPoints c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs), Unlent x.1 c x.2.1) ∧
    ∀ v ∈ boards st.S vs, ∀ x ∈ List.range (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).A.length,
      Withheld (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) (st.S.stk c) x → ¬ Trailed (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) v.2 x

instance decUnkept (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Decidable (Unkept c ps s vs st) := by unfold Unkept; infer_instance

/-- The discipline of a creation asks for it, whatever the contracts are. -/
theorem lending_unkept {X : Type} {W : Crew Θf X} {c : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {st : Shared} (h : W.Lending c ps s vs st) : Unkept c ps s vs st := ⟨h.clear, h.given⟩

/-- The capability that a creation gives to the created context on the leaf `l` (B7.2.2, R1-A.1). -/
def granted (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) (l : Nat) : Option Mode := cap (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) st.L.reg st.S.C.length l

/-- The current frame of `c` exercises `m` on the place `q`, which is of the frame `f`; and `f` is neither this current frame nor one of its ancestors (B7.31–32; S1 §39, §43; S2 C3). -/
def Outside (c : Nat) (m : Mode) (q f : Nat) (st : Shared) : Prop := HasRight (st.S.view c) m q ∧ st.S.flat.pframe q = some f ∧ ¬ st.S.ancestorC f (st.S.view c).top

instance decOutside (c : Nat) (m : Mode) (q f : Nat) (st : Shared) : Decidable (Outside c m q f st) := by unfold Outside; infer_instance

/-! ## `movedOwner` and `movedByCall` (B7.31) -/

/-- One local: a unit without parent. -/
abbrev cell : Option Nat × Nat := (none, 0)

/-- X is the place 0, a local of the creator; it owns H, the place 1. The context W, of frame 2, has received `Modify` on H, the authority 2. -/
def lentOwned : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .derive 1 1 .modify, .none), (0, .launch [2] [] [], .none)]

/-- **`movedOwner`** (B7.31): the creator moves X to A by a C5; the kernel admits it, W still writes H, which is of the frame 3 now, and R1-M refuses this creation. -/
theorem movedOwner : Played lentOwned (fun st => Creates 0 [] [cell] [(0, 0, 0)] st ∧ ¬ Unkept 0 [] [cell] [(0, 0, 0)] st) ∧
    Played (lentOwned ++ [(0, .launch [] [cell] [(0, 0, 0)], .none)]) (Outside 1 .modify 1 3) ∧ Played (lentOwned ++ [(0, .launch [] [cell] [(0, 0, 0)], .none), (1, .write 2 1 [7], .none)]) (fun st => st.V 1 = some 7) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- The creator enters a frame with `Modify` on X. -/
def called : List Move := lentOwned ++ [(0, .derive 0 0 .modify, .none), (0, .enter [3] [cell], .none)]

/-- **`movedByCall`** (B7.31): the same by an O4 to a local of the called frame, without a second creation; R1-M refuses this O4, and the called frame cannot end in the state after it. -/
theorem movedByCall : Played called (fun st => TransferPreC Θf.ks.toK st.S 0 0 2 ∧ ¬ (Homeward st.S 0 2 ∨ Unlent st.S 0 0)) ∧
    Played (called ++ [(0, .transfer 3 0 4 2, .none)]) (fun st => Outside 1 .modify 1 3 st ∧ ¬ ExitPreC Θf.ks.toK st.S 0) ∧ Played (called ++ [(0, .transfer 3 0 4 2, .none), (1, .write 2 1 [7], .none)]) (fun st => st.V 1 = some 7) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-! ## `posted`, `retained`, `carried` and `storedC5` (B7.32) -/

/-- X owns H, the place 1, which owns B, the place 2. The creator has `Modify` on B, the authority 3, and W has received `Modify` on H, the authority 4. -/
def nested : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .alloc 0 1 [cell], .none), (0, .derive 2 2 .modify, .none), (0, .derive 1 1 .modify, .none), (0, .launch [4] [] [], .none)]

/-- A receives X and `Modify` on B, stores an observation of its own local in B, and ends its right on B. -/
def posting : List Move := [(0, .launch [3] [cell, cell] [(0, 0, 0)], .none), (2, .write 6 4 [9], .none), (2, .derive 6 4 .observe, .none), (2, .install 7 3 2, .none), (2, .release 3, .none)]

/-- **`posted`** (B7.32): W reads the local of a frame that has been entered after its own creation, through H and B. R1-M refuses the creation of A. Once W has ended its right, the same creation is refused by the kernel, since the origin of the yielded right on B can be exercised by A through X and H (S1 §72.3); without this yield, X moves alone, and R1-M admits it. -/
theorem posted : Played nested (fun st => Creates 0 [3] [cell, cell] [(0, 0, 0)] st ∧ ¬ Unkept 0 [3] [cell, cell] [(0, 0, 0)] st) ∧ Played (nested ++ posting) (Outside 1 .observe 4 3) ∧ Played (nested ++ posting ++ [(1, .readV 7 4, .content [9])]) (fun _ => True) ∧
    Played (nested ++ [(1, .release 4, .none), (1, .finish, .none), (0, .join 1, .none)]) (fun st => ¬ Creates 0 [3] [cell, cell] [(0, 0, 0)] st ∧ ¬ ParamOriginHidden ((launchEff st.S 0 [3] (UnitShape.at [cell, cell] st.S.P.length) (boards st.S [(0, 0, 0)])).view 2) 3) ∧
    Played (nested ++ [(1, .release 4, .none), (1, .finish, .none), (0, .join 1, .none)]) (fun st => Creates 0 [] [cell, cell] [(0, 0, 0)] st ∧ ¬ Unkept 0 [] [cell, cell] [(0, 0, 0)] st) ∧
    Played (nested ++ [(1, .release 4, .none), (1, .finish, .none), (0, .join 1, .none), (0, .release 3, .none)]) (fun st => Creates 0 [] [cell, cell] [(0, 0, 0)] st ∧ Unkept 0 [] [cell, cell] [(0, 0, 0)] st) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- X owns H; the creator keeps `Modify` on H, the authority 2. -/
def keeping : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .derive 1 1 .modify, .none)]

/-- **`retained`** (B7.32): the creator keeps its right on the storage that the created context owns, writes it after the publication, and this context cannot end before the end of this right. R1-M refuses the creation; it admits it after the end of the right. -/
theorem retained : Played keeping (fun st => Creates 0 [] [cell] [(0, 0, 0)] st ∧ ¬ Unkept 0 [] [cell] [(0, 0, 0)] st) ∧
    Played (keeping ++ [(0, .launch [] [cell] [(0, 0, 0)], .none), (0, .write 2 1 [7], .none)]) (fun st => Outside 0 .modify 1 2 st ∧ ¬ TermPre Θf.ks.toK st.S 1) ∧
    Played (keeping ++ [(0, .launch [] [cell] [(0, 0, 0)], .none), (0, .write 2 1 [7], .none), (0, .release 2, .none), (1, .finish, .none), (0, .join 1, .none)]) (fun _ => True) ∧
    Played (keeping ++ [(0, .release 2, .none)]) (fun st => Creates 0 [] [cell] [(0, 0, 0)] st ∧ Unkept 0 [] [cell] [(0, 0, 0)] st) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- **`carried`** (B7.32): the creator yields a reborrow of its right, whose suspended origin it keeps, and moves the owner. The created context has its capability (R1-A.1), writes, but cannot end, even after the end of the reborrow. R1-M refuses the creation. -/
theorem carried : Played (keeping ++ [(0, .derive 2 1 .modify, .none)]) (fun st => Creates 0 [3] [cell] [(0, 0, 0)] st ∧ granted 0 [3] [cell] [(0, 0, 0)] st 1 = some .modify ∧ ¬ Unkept 0 [3] [cell] [(0, 0, 0)] st) ∧
    Played (keeping ++ [(0, .derive 2 1 .modify, .none), (0, .launch [3] [cell] [(0, 0, 0)], .none), (1, .write 3 1 [7], .none), (1, .release 3, .none)]) (fun st => ¬ TermPre Θf.ks.toK st.S 1) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- X, P and Z are the places 0, 1 and 2, locals of the creator; X owns H, the place 3. The right on H, the authority 4, is stored in P, and the creator has `Modify` on X, the authority 5. -/
def storing : List Move := [(0, .bootEnter [] [cell, cell, cell], .none), (0, .write 2 2 [5], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .derive 3 3 .modify, .none), (0, .install 4 1 1, .none), (0, .derive 0 0 .modify, .none)]

/-- **`storedC5`** (B7.32): only the independent value of Z moves, while the right on X is yielded. R1-M admits it; but the created context has no capability on H, so an entry need on it is refused (R1-A.1). It has one if the stored right has ended before. -/
theorem storedC5 : Played storing (fun st => Creates 0 [5] [cell] [(2, 2, 0)] st ∧ Unkept 0 [5] [cell] [(2, 2, 0)] st ∧ granted 0 [5] [cell] [(2, 2, 0)] st 3 = none) ∧
    Played (storing ++ [(0, .launch [5] [cell] [(2, 2, 0)], .none)]) (fun st => ¬ Write3Pre (st.S.view 1) 3 [3]) ∧
    Played (storing ++ [(0, .release 4, .none)]) (fun st => Creates 0 [5] [cell] [(2, 2, 0)] st ∧ Unkept 0 [5] [cell] [(2, 2, 0)] st ∧ granted 0 [5] [cell] [(2, 2, 0)] st 3 = some .modify) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-! ## Three configurations (B7.34) -/

/-- The context W exists since before the call; the called frame has `Modify` on B, the place 0 of the entry, and an observation of its own local, the place 1. -/
def late : List Move := [(0, .bootEnter [] [cell], .none), (0, .launch [] [] [], .none), (0, .derive 0 0 .modify, .none), (0, .enter [1] [cell], .none), (0, .write 2 1 [9], .none), (0, .derive 2 1 .observe, .none)]

/-- **An older context, by the direct way** (B7.34, first configuration): an observation of a local of a later frame is not stored in a place of an older frame, which another context could reach; its anchor would be too low (S1 §65.4). -/
theorem direct_refused : Played late (fun st => ¬ StorePreC st.S 0 3 0 ∧ ¬ EffAnchorOKC st.S 3 (st.S.flat.pframe 0)) := played (by decide +kernel)

/-- X and Y are the places 0 and 1; X owns H, the place 2, which owns B, the place 3. W has received `Modify` on H, the authority 5; A has received `Modify` on B, the authority 4, and an observation of Y, the authority 6. -/
def boxed : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .alloc 0 0 [cell], .none), (0, .alloc 0 2 [cell], .none), (0, .derive 3 3 .modify, .none), (0, .derive 2 2 .modify, .none), (0, .derive 1 1 .observe, .none),
  (0, .launch [5] [] [], .none), (0, .launch [4, 6] [] [], .none)]

/-- **An older context, by a box** (B7.34, first configuration): W has been created before A, and reads through H and B a place that A has put there. The place is of an ancestor of both: the exercise is valid, no owner has moved, and the age of W decides nothing. `posted` is the same way to a place that is not of its ancestry. The order between the write of the box by A and its read by W is
another matter: the end of the right of A gives none by itself (B7.0.2). -/
theorem mailed : Played (boxed ++ [(2, .derive 6 1 .observe, .none), (2, .install 7 4 3, .none), (2, .release 4, .none)]) (fun st => HasRight (st.S.view 1) .observe 1 ∧ ¬ Outside 1 .observe 1 1 st) ∧
    Played (boxed ++ [(2, .derive 6 1 .observe, .none), (2, .install 7 4 3, .none), (2, .release 4, .none), (2, .finish, .none), (1, .readV 7 1, .content [6])]) (fun _ => True) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- A first occurrence on Y, the place 0, with the right 1. -/
def occurrence : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .launch [1] [] [], .none), (1, .write 1 0 [6], .none)]

/-- **Contexts that the scope creates, with a restitution for each occurrence** (B7.34, second configuration): before the end of the first one, the scope has no `Modify` to yield again; after it, a new right goes to a new context. The scheme is that of temporary contexts on a persistent worker too (third configuration): the second execution has another semantic identity, and no
right comes from the first one, which has no frame again. Which physical worker executes each of them is an obligation on the realization. -/
theorem batched : Played occurrence (fun st => ¬ HasRight (st.S.view 0) .modify 0 ∧ ¬ DerivePre (st.S.view 0) 0 [0] .modify) ∧
    Played (occurrence ++ [(1, .finish, .none), (0, .join 1, .none)]) (fun st => HasRight (st.S.view 0) .modify 0 ∧ st.S.stk 1 = [] ∧ ¬ st.S.flat.Active 1) ∧
    Played (occurrence ++ [(1, .finish, .none), (0, .join 1, .none), (0, .derive 0 0 .modify, .none), (0, .launch [2] [] [], .none), (2, .write 2 0 [7], .none), (2, .finish, .none), (0, .join 2, .none), (0, .readV 0 0, .content [7])]) (fun st => st.S.stk 1 = []) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- **From a relevant descendant of the frame of the storage** (B7.34, second configuration): the called frame yields what it has received; the frame of Y is an ancestor of the new one through the call. -/
theorem descended : Played [(0, .bootEnter [] [cell], .none), (0, .derive 0 0 .modify, .none), (0, .enter [1] [], .none), (0, .launch [1] [] [], .none), (1, .write 1 0 [6], .none)] (fun st => st.S.ancestorC 1 3 ∧ ¬ Outside 1 .modify 0 1 st) ∧
    Played [(0, .bootEnter [] [cell], .none), (0, .derive 0 0 .modify, .none), (0, .enter [1] [], .none), (0, .launch [1] [] [], .none), (1, .write 1 0 [6], .none), (1, .finish, .none), (0, .join 1, .none), (0, .exit, .none), (0, .readV 0 0, .content [6])] (fun _ => True) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Scripts
