import Ern.ConcurrencyModel.WitnessFrames
import Ern.ConcurrencyModel.WitnessMutex
import Ern.Corpus.ControlFlowRegistered
import Ern.Corpus.ControlFlowTransmitted

/-!
# Control flow corpus: the external declarations T06 to T15 (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, D.8.5. The external declarations T06 to T15, with all their conjuncts, on reference definitions. They are stated on scripts of operations of the kernel (S2 C2, C4–C8), and read two things: how many operations are accepted, with the reason of the stop, and the state that is reached. Here a script is a list of labels of S2, and both come from the relations of S2 and from nothing else. The numbers of the places and of the authorities are those of the external files: the place 0 is a static one, and the frame 1 is entered by the script. The names of the sections are those of the external files.

* `Admissible`, `Reached`, `Waits`: the precondition, the effect and the wait of a label; `step_iff`: a label has a step from a state with empty registries exactly where it is admissible, and this step gives this state;
* `obs`, `finS`: the count, the reason and the last state; `obs_spec`: the accepted part is an encapsulated trace of S2 (C22, C51.1) that leads to this state, and the operation that stops it has no step there: it is refused, or it waits for a live context (C8);
* `HC02` (T06, T07), `HC04` (T08, T09), `Passe2` (T10 to T15): the declarations. They are verdicts of the kernel, and none is an acceptance of a program;
* `Passe2.earlierR1M`: the former rule on the owners that move, under which T11 is stated; `Passe2.empty_derivative_refused_now`: the rule of B7.33 refuses the creation that T11 lets pass;
* `scripts_usual`: the scripts have only operations that `obs_spec` speaks of.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.External

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The precondition of an operation of S1 that the context `c` makes (S2 C2; S1 §60–§75), for the operations of the scripts. -/
def Fits (s : SC) (c : Nat) : KernelOp → Prop
  | .derive a ls m => DerivePre (s.view c) a ls m
  | .release a => ReleasePre (s.view c) a
  | .read a ls => Read3Pre (s.view c) a ls
  | .write a ls => Write3Pre (s.view c) a ls
  | .pin p => PinPre (s.view c) p
  | .alloc pr ow ls => AllocStatic kFrames.toK (s.view c) pr ow ls
  | .transfer src dst => TransferPreC kFrames.toK s c src dst
  | .depend q x => DependPreC s c q x
  | .store a p => StorePreC s c a p
  | .enter ps ls => EnterPreC s c ps ls
  | .exit => ExitPreC kFrames.toK s c
  | _ => False

/-- Its effect. -/
def made (s : SC) (c : Nat) : KernelOp → SC
  | .derive a ls m => s.set (deriveEff (s.view c) a ls m)
  | .release a => s.set (releaseEff (s.view c) a)
  | .read _ _ => s.set (s.view c)
  | .write _ ls => s.set (write3Eff (s.view c) ls)
  | .pin p => s.set (pinEff (s.view c) p)
  | .alloc _ ow ls => s.set (allocEff (s.view c) ow ls)
  | .transfer src dst => transferEffC s c src dst
  | .depend q x => dependEffC s c q x
  | .store a p => storeEffC s c a p
  | .enter ps ls => enterEffC s c ps ls
  | .exit => exitEffC s c
  | _ => s

/-- The operations of S1 that the scripts have. -/
def Plain : KernelOp → Prop
  | .split _ _ | .writeShared _ _ | .unpin _ | .endUse _ | .free _ _ => False
  | _ => True

theorem fits_iff {s s' : SC} {c : Nat} {op : KernelOp} (hp : Plain op) : opStepC kFrames.toK op c s (.ok s') ↔ Fits s c op ∧ s' = made s c op := by
  have view : ∀ {Pre : Prop} {e : S3} {R : S3 → Outcome3 S3 → Prop}, (∀ o, R (s.view c) o ↔ Guarded Pre e o) → (ViewStep R c s (.ok s') ↔ Pre ∧ s' = s.set e) := fun h => by
    constructor
    · rintro ⟨o, ho, e⟩
      rcases (h o).1 ho with ⟨hp⟩ | ⟨hp⟩
      · cases e; exact ⟨hp, rfl⟩
      · cases e
    · rintro ⟨hp, rfl⟩; exact ⟨_, (h _).2 (.ok hp), rfl⟩
  cases op with
  | derive | release | read | write | pin => exact view fun _ => Iff.rfl
  | alloc pr ow ls =>
    refine view fun o => ⟨fun h => ?_, fun h => ?_⟩
    · have h : AllocStep kFrames.toK pr ow ls (s.view c) o := h
      cases h with
      | ok h₁ => exact .ok h₁
      | fail _ h₂ => exact absurd trivial h₂
      | reject h₁ => exact .reject h₁
    · rcases h with ⟨h⟩ | ⟨h⟩
      · exact .ok h trivial
      · exact .reject h
  | transfer | depend | store | enter | exit => exact Guarded.ok_iff
  | split | writeShared | unpin | endUse | free => exact hp.elim

/-- The labels of the scripts. -/
def Usual : Label → Prop
  | .kernel _ op => Plain op
  | .spawn _ _ _ | .spawnVal _ _ _ _ | .terminate _ | .join _ _ => True
  | _ => False

/-- The precondition of a label (S2 C2, C4–C8). -/
def Admissible (s : SC) : Label → Prop
  | .kernel c op => Fits s c op
  | .spawn c ps ls => SpawnPre s c ps ls
  | .spawnVal c ps ls vs => SpawnValPre kFrames.toK s c ps ls vs
  | .terminate c => TermPre kFrames.toK s c
  | .join c d => s.Live c ∧ OptP (s.C[d]?) (fun x => x.life = .done) False
  | _ => False

/-- Its effect. -/
def Reached (s : SC) : Label → SC
  | .kernel c op => made s c op
  | .spawn c ps ls => spawnEff s c ps ls
  | .spawnVal c ps ls vs => spawnValEff s c ps ls vs
  | .terminate c => termEffC s c
  | _ => s

/-- The operation awaits a live context (S2 C8): it has no step, and it is not refused. -/
def Waits (s : SC) : Label → Prop
  | .join c d => s.Live c ∧ OptP (s.C[d]?) (fun x => x.life ≠ .done) False
  | _ => False

/-- **A label has a step exactly where it is admissible, and this one** (S2 C2, C4–C8, C22). -/
theorem step_iff {s : SC} {l : Label} (hu : Usual l) {st : SC × SyncReg × ArenaReg} : LStep kFrames mutexLayout l (s, [], []) st ↔ Admissible s l ∧ st = (Reached s l, [], []) := by
  constructor
  · intro h
    cases h with
    | kernel h => obtain ⟨h₁, rfl⟩ := (fits_iff hu).1 h; exact ⟨h₁, rfl⟩
    | spawn h | spawnVal h | terminate h => obtain ⟨h₁, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨h₁, rfl⟩
    | join h => cases h with | ok h₁ h₂ => exact ⟨⟨h₁, h₂⟩, rfl⟩
    | _ => exact hu.elim
  · rintro ⟨h, rfl⟩
    cases l with
    | kernel c op => exact .kernel ((fits_iff hu).2 ⟨h, rfl⟩)
    | spawn => exact .spawn (.ok h)
    | spawnVal => exact .spawnVal (.ok h)
    | terminate => exact .terminate (.ok h)
    | join => exact .join (.ok h.1 h.2)
    | _ => exact hu.elim

instance (s : SC) (c : Nat) (op : KernelOp) : Decidable (Fits s c op) := by cases op <;> unfold Fits <;> infer_instance
instance (s : SC) (l : Label) : Decidable (Admissible s l) := by cases l <;> unfold Admissible <;> infer_instance
instance (s : SC) (l : Label) : Decidable (Waits s l) := by cases l <;> unfold Waits <;> infer_instance
instance (op : KernelOp) : Decidable (Plain op) := by cases op <;> unfold Plain <;> infer_instance
instance (l : Label) : Decidable (Usual l) := by cases l <;> unfold Usual <;> infer_instance

/-- Why a script stops. -/
inductive Stop where
  | done
  | refused
  | wait
  /-- An operation of S2 that breaks a requirement of its encapsulation (C22). -/
  | outside
deriving DecidableEq, Repr

/-- The requirements of S2 C22 on a step from empty registries: that on the controllers has nothing to say. -/
def Sealed (s : SC) (l : Label) : Prop := RestrictedStep mutexLayout (s, [], []) l ∧ RightsReadFree kFrames mutexLayout (s, [], []) l

instance (s : SC) (l : Label) : Decidable (Sealed s l) := by unfold Sealed; infer_instance

/-- The run of a script: the accepted operations, the reason of the stop, and the last state. -/
def replay : List Label → SC → Nat → Nat × Stop × SC
  | [], s, n => (n, .done, s)
  | l :: ls, s, n => if Usual l ∧ Admissible s l then if Sealed s l then replay ls (Reached s l) (n + 1) else (n, .outside, s) else if Waits s l then (n, .wait, s) else (n, .refused, s)

/-- The number of the operations that S2 accepts, from the state `f0`, and the reason of the stop. -/
def obs (l : List Label) : Nat × Stop := let r := replay l f0 0; (r.1, r.2.1)

/-- The state that is reached. -/
def finS (l : List Label) : SC := (replay l f0 0).2.2

/-- What the run of a script says, in terms of the relations of S2 only. -/
def Replayed (pm : ProviderMeta) (l : List Label) (s : SC) (k : Nat) (v : Stop) (s' : SC) : Prop := k ≤ l.length ∧ EncapsulatedTrace pm kFrames mutexLayout (s, [], []) (l.take k) (s', [], []) ∧ match v with
  | .done => k = l.length
  | .refused => ∃ x, l[k]? = some x ∧ (∀ st, ¬ LStep kFrames mutexLayout x (s', [], []) st) ∧ ¬ Waits s' x
  | .wait => ∃ c d, l[k]? = some (.join c d) ∧ s'.Live c ∧ OptP (s'.C[d]?) (fun x => x.life ≠ .done) False ∧ ∀ st, ¬ LStep kFrames mutexLayout (.join c d) (s', [], []) st
  | .outside => ∃ x, l[k]? = some x ∧ ¬ Sealed s' x

theorem replay_spec (pm : ProviderMeta) : ∀ {l : List Label} {s : SC} {n : Nat}, (∀ x ∈ l, Usual x) → ∃ k, (replay l s n).1 = n + k ∧ Replayed pm l s k (replay l s n).2.1 (replay l s n).2.2
  | [], s, n, _ => ⟨0, rfl, Nat.le_refl _, .nil, rfl⟩
  | x :: l, s, n, hu => by
    have hx := hu x (.head _)
    have stuck : ¬ Admissible s x → ∀ st, ¬ LStep kFrames mutexLayout x (s, [], []) st := fun h st hs => h ((step_iff hx).1 hs).1
    unfold replay
    by_cases ha : Admissible s x
    · rw [ite_eq_left ⟨hx, ha⟩]
      by_cases he : Sealed s x
      · rw [ite_eq_left he]
        obtain ⟨k, h₁, h₂, h₃, h₄⟩ := replay_spec pm (l := l) (s := Reached s x) (n := n + 1) fun y hy => hu y (.tail _ hy)
        refine ⟨k + 1, by rw [h₁]; omega, Nat.succ_le_succ h₂, .cons ⟨he.1, fun i hi => absurd hi (by simp), he.2⟩ ((step_iff hx).2 ⟨ha, rfl⟩) h₃, ?_⟩
        cases hv : (replay l (Reached s x) (n + 1)).2.1 with
        | done => rw [hv] at h₄; exact congrArg (· + 1) h₄
        | refused | wait | outside => rw [hv] at h₄; exact h₄
      · rw [ite_eq_right he]; exact ⟨0, rfl, Nat.zero_le _, .nil, x, rfl, he⟩
    · rw [ite_eq_right fun h => ha h.2]
      by_cases hw : Waits s x
      · rw [ite_eq_left hw]
        cases x with
        | join c d => exact ⟨0, rfl, Nat.zero_le _, .nil, c, d, rfl, hw.1, hw.2, stuck ha⟩
        | _ => exact hw.elim
      · rw [ite_eq_right hw]; exact ⟨0, rfl, Nat.zero_le _, .nil, x, rfl, stuck ha, hw⟩

/-- **The count and the state are those of S2** (D.8.5; S2 C2, C4–C8, C22, C51.1): the first `k` operations of the script are an encapsulated trace from `f0` to the state `finS`, and the next one has no step there, for the reason that is given. -/
theorem obs_spec (pm : ProviderMeta) {l : List Label} (hu : ∀ x ∈ l, Usual x) {k : Nat} {v : Stop} (h : obs l = (k, v)) : Replayed pm l f0 k v (finS l) := by
  obtain ⟨k', h₁, h₂⟩ := replay_spec pm (n := 0) (s := f0) hu
  obtain rfl : k' = k := by have := congrArg Prod.fst h; rw [show (obs l).1 = 0 + k' from h₁] at this; omega
  rw [show (replay l f0 0).2.1 = v from congrArg Prod.snd h] at h₂
  exact h₂

/-! ## T06, T07 (HC-02) -/

namespace HC02

/-- Frame 1 with two one-leaf locals: `S` (place 1), written, and `D` (place 2), `Uninit`. -/
def two : List Label := [.kernel 0 (.enter [] [(none, 0), (none, 0)]), .kernel 0 (.write 1 [1])]

/-- `D` is pinned, then receives the value of `S`. -/
def pinnedDst : List Label := two ++ [.kernel 0 (.pin 2), .kernel 0 (.transfer 1 2)]

/-- Twin: the source `S` is pinned (Spec 1 §63.5). -/
def pinnedSrc : List Label := two ++ [.kernel 0 (.pin 1), .kernel 0 (.transfer 1 2)]

/-- The call of HC-02: the caller pins `D` (place 1, `Uninit`), derives `r` (authority 2) and
yields it alone; the callee builds `P` (place 2) and delivers it into `D` by O4, then exits. -/
def delivery : List Label :=
  [.kernel 0 (.enter [] [(none, 0)]), .kernel 0 (.pin 1), .kernel 0 (.derive 1 [1] .modify),
   .kernel 0 (.enter [2] [(none, 0)]), .kernel 0 (.write 3 [2]), .kernel 0 (.transfer 2 1), .kernel 0 .exit]

/-- **The model accepts the transfer into the pinned destination and refuses the transfer out of
the pinned source.** After the accepted transfer the destination is `Init`, still pinned, and can
be written; the frame that owns it cannot exit while the obligation is active (Spec 1 §73.3). -/
theorem transfer_into_pinned_destination :
    obs pinnedDst = (4, .done) ∧ obs pinnedSrc = (3, .refused) ∧
    (finS pinnedDst).flat.pin 2 = true ∧ (finS pinnedDst).flat.I 2 = .init ∧
    (finS pinnedDst).flat.I 1 = .moved ∧
    obs (pinnedDst ++ [.kernel 0 (.write 2 [2])]) = (5, .done) ∧
    obs (pinnedDst ++ [.kernel 0 .exit]) = (4, .refused) := by
  decide +kernel

/-- **The delivery of a result by the callee into a destination pinned by the caller runs to the
exit of the callee.** The destination is then `Init` and still pinned; the caller reads it; the
caller cannot exit its own frame while the obligation is active. -/
theorem delivery_into_pinned_destination :
    obs delivery = (7, .done) ∧ (finS delivery).flat.pin 1 = true ∧
    (finS delivery).flat.I 1 = .init ∧
    obs (delivery ++ [.kernel 0 (.read 1 [1])]) = (8, .done) ∧
    obs (delivery ++ [.kernel 0 .exit]) = (7, .refused) := by
  decide +kernel

end HC02

/-! ## T08, T09 (HC-04) -/

namespace HC04

/-- Frame 1 with three one-leaf locals: `S` (place 1), written; `D` (place 2), `Uninit`; `Z`
(place 3), written, whose observation `a` (authority 4) is the anchor. -/
def pre : List Label :=
  [.kernel 0 (.enter [] [(none, 0), (none, 0), (none, 0)]), .kernel 0 (.write 1 [1]), .kernel 0 (.write 3 [3]),
   .kernel 0 (.derive 3 [3] .observe)]

/-- The anchor is attached to `D` before `D` is initialised, then `S` is transferred into `D`. -/
def before : List Label := pre ++ [.kernel 0 (.depend 2 4), .kernel 0 (.transfer 1 2)]

/-- Twin: the transfer first, the attachment afterwards. -/
def after : List Label := pre ++ [.kernel 0 (.transfer 1 2), .kernel 0 (.depend 2 4)]

/-- **Both orders are accepted by the kernel and reach the same dependency list on `D`.** The
attachment needs no initialised leaf; the transfer keeps the dependency already on the
destination; the destination is then `Init` and readable. -/
theorem both_orders_accepted :
    obs (pre ++ [.kernel 0 (.depend 2 4)]) = (5, .done) ∧
    (finS (pre ++ [.kernel 0 (.depend 2 4)])).flat.I 2 ≠ .init ∧
    obs before = (6, .done) ∧ obs after = (6, .done) ∧
    (finS before).flat.D 2 = [4] ∧ (finS after).flat.D 2 = [4] ∧
    (finS before).flat.I 2 = .init ∧
    obs (before ++ [.kernel 0 (.read 2 [2])]) = (7, .done) := by
  decide +kernel

/-- While the dependency is on `D`, the anchor cannot be released (Spec 1 §62): the dependency is
real for the kernel in both orders. -/
theorem anchor_is_held :
    obs (before ++ [.kernel 0 (.release 4)]) = (6, .refused) ∧
    obs (after ++ [.kernel 0 (.release 4)]) = (6, .refused) ∧
    obs (pre ++ [.kernel 0 (.release 4)]) = (5, .done) := by
  decide +kernel

end HC04

/-! ## T10 to T15 (B-01, A-3 and B-05, B-02, B-03, and a batch of two tasks) -/

namespace Passe2

/-! ## The former rule on the owners that move

This is the rule that B7.33 has corrected. It reads the footprints of the derivatives, and an empty one escapes it. It is kept for T11 only. -/

/-- The place `q` is owned by a part of `src`, within `k` links. -/
def ownedIn (P : List Place) (src : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, q => decide (partOf P q src) || match P[q]? with
    | some pl => match pl.owner with
      | .place o => ownedIn P src k o
      | .frame _ => false
    | none => false

/-- The leaves of the storage that `src` owns, but its own ones. -/
def carriedLeaves (s : S3) (src : Nat) : List Nat := (List.range s.P.length).filter fun l => decide (isLeaf s.P l) && ownedIn s.P src (s.P.length + 1) l && !decide (partOf s.P l src)

def frameOf? (y : Authority) : Option Nat := match y.holder with
  | .frame f => some f
  | .place _ => none

/-- An active derivative that a frame of the given kind holds covers one of these leaves. -/
def Covers (s : SC) (φ : Nat → Prop) (ls : List Nat) : Prop := ∃ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ OptP (frameOf? y) φ False ∧ ∃ l ∈ y.footprint, l ∈ ls) False

instance (s : SC) (φ : Nat → Prop) [DecidablePred φ] (ls : List Nat) : Decidable (Covers s φ ls) := by unfold Covers; infer_instance

/-- At one transfer: towards an ancestor of the frame of the source, or no other context covers what moves. -/
def earlierAt (s : SC) (c src fd : Nat) : Prop := OptP (s.flat.pframe src) (fun fs => s.ancestorC fd fs) False ∨ ¬ Covers s (fun f => f ∈ s.frames ∧ f ∉ s.stk c) (carriedLeaves s.flat src)

instance (s : SC) (c src fd : Nat) : Decidable (earlierAt s c src fd) := by unfold earlierAt; infer_instance

/-- At each transfer of a creation, on the state where it starts. -/
def earlierPhases (c fd : Nat) : SC → List (Nat × Nat) → Bool
  | _, [] => true
  | t, v :: vs => decide (earlierAt t c v.1 fd) && earlierPhases c fd (transferEffC t c v.1 v.2) vs

/-- **The former R1-M on a creation**: its transfers, then the frames of the creator after the yields. -/
def earlierR1M (l : List Label) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Bool :=
  let s := finS l
  let t := spawnValEff s 0 ps ls vs
  earlierPhases 0 s.nF (spawnCreate s 0 ls) vs && vs.all fun v => !decide (Covers t (fun f => f ∈ t.stk 0) (carriedLeaves t.flat v.2))

/-- The owner of the scripts: the frame 1 has X, the place 1, and a provider, the place 2; H, the place 3, is a unit of X, whose root authority 3 X holds; the three are written. -/
def ownerP : List Label := [.kernel 0 (.enter [] [(none, 0), (none, 0)]), .kernel 0 (.write 1 [1]), .kernel 0 (.write 2 [2]), .kernel 0 (.alloc 2 1 [(none, 0)]), .kernel 0 (.write 3 [3])]

/-! ## B-01: reentrancy with a `Modify` receiver -/

/-- Frame 1 owns `E` (place 1) and yields a `Modify` derivative (authority 2) to a callee, which
keeps an `Observe` derivative `q` (authority 4) on the leaf of `E`. -/
def reent : List Label := [.kernel 0 (.enter [] [(none, 0)]), .kernel 0 (.write 1 [1]),
  .kernel 0 (.derive 1 [1] .modify), .kernel 0 (.enter [2] [(none, 0)]), .kernel 0 (.derive 2 [1] .observe)]

/-- The twin: `q` released, a fresh `Modify` derivative (authority 5) yielded to the recursive
call, which writes `E` and returns. -/
def reentTwin : List Label := reent ++ [.kernel 0 (.release 4), .kernel 0 (.derive 2 [1] .modify),
  .kernel 0 (.enter [5] [(none, 0)]), .kernel 0 (.write 5 [1]), .kernel 0 .exit]

/-- While `q` is active, an `Observe` reservation coexists with it and the `Modify` replacement is
refused, with or without that reservation. Once `q` is released the replacement is accepted and
the recursive call writes `E`. After its return the yielded authority is dead and the parameter is
exercisable again; after the outer return the owner writes `E`. With an `Observe` receiver the
same shape passes with `q` kept and read after the return. -/
theorem reentrant_modify_receiver :
    obs (reent ++ [.kernel 0 (.derive 2 [1] .observe)]) = (6, .done) ∧
    obs (reent ++ [.kernel 0 (.derive 2 [1] .observe), .kernel 0 (.release 5), .kernel 0 (.derive 2 [1] .modify)])
      = (7, .refused) ∧
    obs (reent ++ [.kernel 0 (.derive 2 [1] .modify)]) = (5, .refused) ∧
    obs reentTwin = (10, .done) ∧ obs (reentTwin ++ [.kernel 0 (.write 5 [1])]) = (10, .refused) ∧
    obs (reentTwin ++ [.kernel 0 (.write 2 [1])]) = (11, .done) ∧
    obs (reentTwin ++ [.kernel 0 .exit, .kernel 0 (.write 1 [1])]) = (12, .done) ∧
    obs (reent ++ [.kernel 0 (.read 4 [1]), .kernel 0 (.derive 2 [1] .observe), .kernel 0 (.enter [5] [(none, 0)]),
      .kernel 0 (.read 5 [1]), .kernel 0 .exit, .kernel 0 (.read 4 [1])]) = (11, .done) := by
  decide +kernel

/-! ## B-05: a derivative of the moved storage kept by the creator -/

/-- By-value creation (C5) moving the owner `X` (place 1, which owns `H`, place 3) into the local
of the new child. -/
def move : Label := (.spawnVal 0 [] [(none, 0)] [(1, 4)])

/-- The creator keeps an `Observe` derivative of the root of `H` over its leaf (authority 4). -/
def keptCovering : List Label := ownerP ++ [.kernel 0 (.derive 3 [3] .observe)]

/-- The creator keeps an `Observe` derivative of the root of `H` over the empty region. -/
def keptEmpty : List Label := ownerP ++ [.kernel 0 (.derive 3 [] .observe)]

/-- **The former R1-M refuses the creation when the kept derivative covers a leaf of the carried
storage, and accepts it when the kept derivative has an empty footprint.** The kernel accepts both
creations. In both, the child cannot terminate (C7) while the creator holds the derivative, and
terminates once it is released. Without any kept derivative the child terminates. -/
theorem empty_derivative_passes_r1m_and_blocks_c7 :
    earlierR1M keptCovering [] [(none, 0)] [(1, 4)] = false ∧
    earlierR1M keptEmpty [] [(none, 0)] [(1, 4)] = true ∧
    earlierR1M ownerP [] [(none, 0)] [(1, 4)] = true ∧
    obs (keptCovering ++ [move]) = (7, .done) ∧ obs (keptEmpty ++ [move]) = (7, .done) ∧
    obs (keptEmpty ++ [move, .terminate 1]) = (7, .refused) ∧
    obs (keptEmpty ++ [move, .kernel 0 (.release 4), .terminate 1]) = (9, .done) ∧
    obs (keptCovering ++ [move, .terminate 1]) = (7, .refused) ∧
    obs (ownerP ++ [move, .terminate 1]) = (7, .done) ∧
    obs (keptEmpty ++ [move, .kernel 1 (.write 3 [3])]) = (8, .done) := by
  decide +kernel

/-- **The rule of B7.33 refuses this creation** (D.8.5): it follows the chains of the origins, and not the footprints. The creator keeps a derivative whose origin chain reaches the root of H, and H moves with X; without this derivative the rule has nothing to say. This is the result for the reference, beside the one of T11. -/
theorem empty_derivative_refused_now : ¬ Scripts.Unkept 0 [] [Scripts.cell] [(1, 1, 0)] ⟨finS keptEmpty, fun _ => none, ⟨[], []⟩⟩ ∧ ¬ Scripts.Unkept 0 [] [Scripts.cell] [(1, 1, 0)] ⟨finS keptCovering, fun _ => none, ⟨[], []⟩⟩ ∧ Scripts.Unkept 0 [] [Scripts.cell] [(1, 1, 0)] ⟨finS ownerP, fun _ => none, ⟨[], []⟩⟩ := by
  decide +kernel

/-! ## B-02: a result holding a borrow, delivered from the exiting frame -/

/-- Caller: `D` (place 1, `Uninit`) and `Xc` (place 2). It yields `r` (authority 3, `Modify` over
`D`) and `p` (authority 4, `Observe` over `Xc`). Callee: `P` (place 3) and a local `Lc`
(place 4, root 6). -/
def call : List Label :=
  [.kernel 0 (.enter [] [(none, 0), (none, 0)]), .kernel 0 (.write 2 [2]), .kernel 0 (.derive 1 [1] .modify),
   .kernel 0 (.derive 2 [2] .observe), .kernel 0 (.enter [3, 4] [(none, 0), (none, 0)]), .kernel 0 (.write 6 [4])]

/-- The borrow stored in `P` is derived from the root of the callee's own local. -/
def fromLocal : List Label := call ++ [.kernel 0 (.derive 6 [4] .observe), .kernel 0 (.store 7 3)]

/-- Twin: the borrow stored in `P` is derived from the parameter `p`. -/
def fromParam : List Label := call ++ [.kernel 0 (.derive 4 [2] .observe), .kernel 0 (.store 7 3)]

/-- **The delivery by O4 is refused when the stored borrow comes from a callee local, and accepted
when it comes from the parameter.** In the twin the callee exits, the caller reads `Xc` through
the stored borrow, cannot write `Xc` while it is active, and can after releasing it; `D` depends on
the stored borrow. -/
theorem delivery_of_a_stored_borrow :
    obs fromLocal = (8, .done) ∧ obs (fromLocal ++ [.kernel 0 (.transfer 3 1)]) = (8, .refused) ∧
    obs (fromParam ++ [.kernel 0 (.transfer 3 1), .kernel 0 .exit]) = (10, .done) ∧
    obs (fromParam ++ [.kernel 0 (.transfer 3 1), .kernel 0 .exit, .kernel 0 (.read 7 [2])]) = (11, .done) ∧
    obs (fromParam ++ [.kernel 0 (.transfer 3 1), .kernel 0 .exit, .kernel 0 (.write 2 [2])]) = (10, .refused) ∧
    obs (fromParam ++ [.kernel 0 (.transfer 3 1), .kernel 0 .exit, .kernel 0 (.release 7), .kernel 0 (.write 2 [2])])
      = (12, .done) ∧
    (finS (fromParam ++ [.kernel 0 (.transfer 3 1), .kernel 0 .exit])).flat.D 1 = [7] := by
  decide +kernel

/-! ## B-03: the holder of a borrow moves while a view derived from it survives -/

/-- `E` (place 1), `F` (place 2), `X` (place 3), `D` (place 4). `h` (authority 5, `Observe` over
`X`) is stored in `E`; the view `v` (authority 6), derived from `h`, is stored in `D`. -/
def held : List Label :=
  [.kernel 0 (.enter [] [(none, 0), (none, 0), (none, 0), (none, 0)]), .kernel 0 (.write 3 [3]),
   .kernel 0 (.derive 3 [3] .observe), .kernel 0 (.store 5 1), .kernel 0 (.derive 5 [3] .observe), .kernel 0 (.store 6 4)]

/-- **Moving `E` into `F` moves the holder of `h` without moving `X`; `h` cannot be released
while `v` is active, and can once `v` is released.** A frame-held derivative covering the leaf of
`E` makes the same move refused (Spec 1 §63.4). -/
theorem moved_holder_and_surviving_view :
    obs (held ++ [.kernel 0 (.transfer 1 2)]) = (7, .done) ∧
    obs (held ++ [.kernel 0 (.transfer 1 2), .kernel 0 (.read 6 [3])]) = (8, .done) ∧
    obs (held ++ [.kernel 0 (.transfer 1 2), .kernel 0 (.release 5)]) = (7, .refused) ∧
    obs (held ++ [.kernel 0 (.transfer 1 2), .kernel 0 (.release 6), .kernel 0 (.release 5)]) = (9, .done) ∧
    obs (held ++ [.kernel 0 (.derive 1 [1] .observe), .kernel 0 (.transfer 1 2)]) = (7, .refused) := by
  decide +kernel

/-! ## NNE: a batch of two tasks -/

/-- Creator frame: `X` (place 1, input), `Y0`, `Y1` (places 2, 3, outputs), `R0`, `R1` (places 4,
5, result cells). `d0`, `d1` (authorities 6, 7) are `Modify` over `Y0`, `Y1` and stay with the
creator. -/
def split : List Label :=
  [.kernel 0 (.enter [] [(none, 0), (none, 0), (none, 0), (none, 0), (none, 0)]), .kernel 0 (.write 1 [1]),
   .kernel 0 (.write 2 [2]), .kernel 0 (.write 3 [3]), .kernel 0 (.write 4 [4]), .kernel 0 (.write 5 [5]),
   .kernel 0 (.derive 2 [2] .modify), .kernel 0 (.derive 3 [3] .modify)]

/-- First launch: `Observe` over `X` (8), `Modify` over `Y0` derived from `d0` (9), `Modify` over
`R0` (10), yielded to the child 1. -/
def launch0 : List Label :=
  split ++ [.kernel 0 (.derive 1 [1] .observe), .kernel 0 (.derive 6 [2] .modify), .kernel 0 (.derive 4 [4] .modify),
    (.spawn 0 [8, 9, 10] [(none, 0)])]

/-- Second launch: authorities 12, 13 (from `d1`), 14, yielded to the child 2. -/
def launch1 : List Label :=
  launch0 ++ [.kernel 0 (.derive 1 [1] .observe), .kernel 0 (.derive 7 [3] .modify),
    .kernel 0 (.derive 5 [5] .modify), (.spawn 0 [12, 13, 14] [(none, 0)])]

/-- Both bodies: read `X`, write the output interval, write the result cell. -/
def ran : List Label :=
  launch1 ++ [.kernel 1 (.read 8 [1]), .kernel 1 (.write 9 [2]), .kernel 1 (.write 10 [4]), .kernel 2 (.read 12 [1]),
    .kernel 2 (.write 13 [3]), .kernel 2 (.write 14 [5])]

/-- **While a child is alive the creator cannot read or write its output interval, release `d0`,
derive a second `Modify` or exit; it can still read the input.** A child cannot write the input,
use the other child's authority or the creator's. -/
theorem batch_isolation :
    obs launch1 = (16, .done) ∧ obs ran = (22, .done) ∧
    obs (launch0 ++ [.kernel 0 (.write 2 [2])]) = (12, .refused) ∧
    obs (launch0 ++ [.kernel 0 (.read 2 [2])]) = (12, .refused) ∧
    obs (launch0 ++ [.kernel 0 (.release 6)]) = (12, .refused) ∧
    obs (launch0 ++ [.kernel 0 (.derive 6 [2] .modify)]) = (12, .refused) ∧
    obs (launch0 ++ [.kernel 0 .exit]) = (12, .refused) ∧
    obs (launch0 ++ [.kernel 0 (.read 1 [1])]) = (13, .done) ∧
    obs (launch0 ++ [.kernel 1 (.write 8 [1])]) = (12, .refused) ∧
    obs (launch1 ++ [.kernel 2 (.write 9 [2])]) = (16, .refused) ∧
    obs (launch0 ++ [.kernel 1 (.read 6 [2])]) = (12, .refused) := by
  decide +kernel

/-- **Termination returns the right without any observation; observation of completion waits on a
live child, succeeds repeatedly on a terminated one and is refused on an unknown identity.** After
both terminations the creator can exit its frame without observing either child. The complete
batch runs to the exit of the creator. -/
theorem batch_return :
    obs (ran ++ [.terminate 1, .kernel 0 (.write 6 [2])]) = (24, .done) ∧
    obs (ran ++ [.join 0 1]) = (22, .wait) ∧
    obs (ran ++ [.terminate 1, .join 0 1, .join 0 1]) = (25, .done) ∧
    obs (ran ++ [.terminate 1, .join 0 7]) = (23, .refused) ∧
    obs (ran ++ [.terminate 1, .kernel 0 .exit]) = (23, .refused) ∧
    obs (ran ++ [.terminate 1, .terminate 2, .kernel 0 .exit]) = (25, .done) ∧
    obs (ran ++ [.terminate 1, .terminate 2, .join 0 1, .join 0 2, .kernel 0 (.release 6),
      .kernel 0 (.release 7), .kernel 0 (.read 2 [2]), .kernel 0 (.read 3 [3]), .kernel 0 (.read 4 [4]), .kernel 0 (.read 5 [5]),
      .kernel 0 (.write 1 [1]), .kernel 0 .exit]) = (34, .done) := by
  decide +kernel

end Passe2

/-- The scripts have only operations of the usual kinds, so `obs_spec` says of each count above what it is for S2. -/
theorem scripts_usual : ∀ l ∈ [HC02.pinnedDst, HC02.pinnedSrc, HC02.delivery, HC04.before, HC04.after, Passe2.reentTwin, Passe2.keptEmpty ++ [Passe2.move], Passe2.keptCovering ++ [Passe2.move], Passe2.fromLocal, Passe2.fromParam, Passe2.held, Passe2.ran], ∀ x ∈ l, Usual x := by decide +kernel

end Ern.Corpus.ControlFlow.External
