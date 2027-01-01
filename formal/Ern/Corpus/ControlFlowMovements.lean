import Ern.Corpus.ControlFlowEnvironments
import Ern.ControlFlow.Movement

/-!
# Control flow corpus: the movement of an environment (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.5.1–4, on both machines: the O4 of values that hold authorities, own storage and have dependences, and the condition of S1 §63 that fails first in each other case.

* `carried_runs`, `carriedPart_runs`, `laden_runs`, `laden_after`: the O4 of values that hold a capture, have a dependence and own a storage; `laden_moves`: the conditions of `Movement` hold there;
* `viewed_refused`, `viewing_*`: a view of the environment prevents its O4, a view of the external place only prevents the end of the capture (B-03);
* `serving_runs`, `selfish_*`, `pinned_refused`, `locking_*`: the derivative that the O4 uses, a reference of the environment to itself, a pin, and an authority on the future holder;
* `cycling_loses`: a legal O4 after which the frame exercises neither authority.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Movements

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## An environment that holds, owns and depends -/

/-- The place 3 is external, the environment 4 has the elements 5 and 6, and 7 is a place of the same shape, with 8 and 9. The first element holds a `Modify` on the place 3. -/
def carrying (rest : List PlanK) : Program Θk Empty := scene [leaf, pair, pair, leaf] [] (steps ([once (.write (.var 3) (datum 5)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 5)), once (.write (.var 6) (datum 7))] ++ rest))

/-- The O4 of the environment, then a write through the capture at its new place. -/
def carried : Program Θk Empty := carrying [once (.transfer (.var 4) (.var 7)), once (.follow (.var 8) leaf) (some 45), once (.write (.var 45) (datum 6))]

/-- The O4 of its first element alone, to a place of the same shape. -/
def carriedPart : Program Θk Empty := carrying [once (.transfer (.var 5) (.var 10)), once (.follow (.var 10) leaf) (some 45), once (.write (.var 45) (datum 6)), once (.readV (.var 6)) (some 46)]

/-- The first element depends on the external place 3 by an O5, and it is moved with the environment. -/
def depending : Program Θk Empty := scene [leaf, pair, pair] [] (steps [once (.write (.var 3) (datum 5)), once (.derive (.var 3) .observe) (some 50), once (.depend (.var 5) (.var 50)), once (.write (.var 5) (datum 6)), once (.write (.var 6) (datum 7)), once (.transfer (.var 4) (.var 7))])

/-- An environment with all of them: the first element holds a `Modify` on the place 3 and depends on the place 10; the second one owns a storage. -/
def laden : Program Θk Empty := scene [leaf, pair, pair, leaf] [] (steps [once (.write (.var 3) (datum 5)), once (.write (.var 10) (datum 8)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 5)), once (.derive (.var 10) .observe) (some 51),
  once (.depend (.var 5) (.var 51)),
  .scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 4 6), pair, [(70, 0), (71, 1), (72, 2)]⟩ } (steps [once (.write (.var 71) (datum 1)), once (.write (.var 6) (datum 7)), once (.transfer (.var 4) (.var 7)), once (.follow (.var 8) leaf) (some 45), once (.write (.var 45) (datum 6)),
    once (.readV (.var 71)) (some 46)])])

/-! ## The obstacles (B6.5.1–3; S1 §63) -/

/-- A reference to the first element, held outside the environment. -/
def viewed : Program Θk Empty := carrying [once (.derive (.var 6) .observe) (some 51), once (.transfer (.var 4) (.var 7))]

/-- **B-03**: a view `51` derived from the capture, on the external place 3. The environment is moved; the O3 of its capture is then asked for through the new place, with the view or after its end. -/
def viewing (ended : Bool) : Program Θk Empty := carrying [once (.follow (.var 5) leaf) (some 45), once (.derive (.var 45) .observe) (some 51), once (.transfer (.var 4) (.var 7)), if ended then once (.release (.var 51)) else .skip,
  once (.follow (.var 8) leaf) (some 46), once (.release (.var 46))]

/-- The derived `Modify` that the O4 itself uses, and its origin. -/
def serving : Program Θk Empty := carrying [once (.derive (.var 4) .modify) (some 51), once (.transfer (.var 51) (.var 7)), once (.release (.var 51))]

/-- An observation of the first element stored in the second one: a reference of the environment to itself (B6.5.3). -/
def selfish (ended : Bool) : Program Θk Empty := scene [pair, pair] [] (steps [once (.write (.var 4) (datum 5)), once (.derive (.var 4) .observe) (some 50), once (.install (.var 50) (.var 5)),
  if ended then .seq (once (.follow (.var 5) leaf) (some 45)) (once (.release (.var 45))) else .skip, once (.transfer (.var 3) (.var 6))])

/-- A pin on the second element (S1 §74). -/
def pinned : Program Θk Empty := carrying [once (.pin (.var 6)) (some 51), once (.transfer (.var 4) (.var 7))]

/-- The place 3 holds a `Modify` on the place 4, and goes to this place, through this authority, or to the place 5. -/
def locking (own : Bool) : Program Θk Empty := scene [leaf, leaf, leaf] [] (steps [once (.derive (.var 4) .modify) (some 50), once (.install (.var 50) (.var 3)), once (.follow (.var 3) leaf) (some 45),
  once (.transfer (.var 3) (if own then .var 45 else .var 5)), once (.follow (.var 5) leaf) (some 46), once (.write (.var 46) (datum 6))])

/-- The place 3 holds a `Modify` on the place 4, which holds a `Modify` on the place 5: the frame reaches 5 through 4, and 4 through 3. The O4 of 3 to 5 makes a cycle of holders. -/
def cycling : Program Θk Empty := scene [leaf, leaf, leaf] [] (steps [once (.derive (.var 5) .modify) (some 49), once (.install (.var 49) (.var 4)), once (.derive (.var 4) .modify) (some 50), once (.install (.var 50) (.var 3)),
  once (.follow (.var 3) leaf) (some 45), once (.follow (.var 45) leaf) (some 46), once (.transfer (.var 3) (.var 46)), once (.readV (.var 45)) (some 47)])

/-! ## The runs -/

/-- The start of `carrying`. -/
def loading : List Event := [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .modify, .install 7 5, .write 4 6 [7]]

/-- The capture is at the corresponding element, and the frame exercises it there (B6.5.1; B3.2.3). -/
theorem carried_runs (m : Mach) : Walked carried m (loading ++ [.move 4 4 5 7, .read 5 8, .write 7 3 [6], .exit]) fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 45 = some (.desig 7 3) := by
  refine walked 28 [] ?_
  decide +kernel

/-- One field alone, which its owner still reads apart from the other one. -/
theorem carriedPart_runs (m : Mach) : Walked carriedPart m (loading ++ [.move 4 5 6 10, .read 6 10, .write 7 3 [6], .read 4 6, .exit]) fun σ => standing σ = some (.completed, [0], 0) ∧ [45, 46].map (seenAt σ) = [some (.desig 7 3), some (.data [7])] := by
  refine walked 31 [] ?_
  decide +kernel

/-- **All that a value can carry** (S1 §63, effect): the capture is read at its new place, and the storage 11 is read by the same designation as before: it has not moved. -/
theorem laden_runs (m : Mach) : Walked laden m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 6 10 [8], .derive 3 3 .modify, .install 7 5, .derive 6 10 .observe, .depend 5 8, .open 3, .write 9 12 [1], .write 4 6 [7], .move 4 4 5 7,
    .read 5 8, .write 7 3 [6], .read 9 12, .free 11, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ [45, 46].map (seenAt σ) = [some (.desig 7 3), some (.data [1])] := by
  refine walked 48 [] ?_
  decide +kernel

/-- What the O4 of `laden` leaves: the authority 7 is held by 8, the storage 11 is owned by 9 and its root authority 9 is held by it, the dependences of 5 are those of 8, and the contents have moved. -/
theorem laden_after (m : Mach) : ∃ l, Walked laden m l fun σ => (σ.st.S.A[7]?).map (·.holder) = some (.place 8) ∧ (σ.st.S.P[11]?).map (·.owner) = some (.place 9) ∧ (σ.st.S.A[9]?).map (·.holder) = some (.place 9) ∧
    (σ.st.S.D 5 = [] ∧ 8 ∈ σ.st.S.D 8) ∧ (σ.st.V 9 = some 7 ∧ σ.st.S.I 6 = .moved ∧ σ.st.S.I 9 = .init) := by
  have h : ((walk laden .typed 35 [] laden.init []).map fun t => decide ((t.2.st.S.A[7]?).map (·.holder) = some (.place 8) ∧ (t.2.st.S.P[11]?).map (·.owner) = some (.place 9) ∧ (t.2.st.S.A[9]?).map (·.holder) = some (.place 9) ∧
    (t.2.st.S.D 5 = [] ∧ 8 ∈ t.2.st.S.D 8) ∧ (t.2.st.V 9 = some 7 ∧ t.2.st.S.I 6 = .moved ∧ t.2.st.S.I 9 = .init))) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t.1.reverse, walked 35 [] (by rw [h₁, Option.map_some, h₂])⟩

/-- A computed form of the conditions of `Movement.within`: the two places, then what the value carries. -/
def placesB (S : SC) (c src dst : Nat) : Prop := (S.flat.Usable src ∧ S.flat.Usable dst) ∧ S.flat.pframe src = S.flat.pframe dst ∧ (∃ g ∈ List.range S.A.length, Grounds (S.view c) .modify src g) ∧ HasRight (S.view c) .modify dst ∧ SameShape S.P src dst

def valueB (S : SC) (src dst : Nat) : Prop := (∀ l ∈ region S src, S.I l = .init) ∧ (∀ l ∈ region S dst, S.I l ≠ .init) ∧ (∀ l ∈ region S src, S.flat.pin l = false) ∧ ¬ OwnedIn S.P src dst ∧
  ∀ y ∈ S.A, y.active = true → ∀ r ∈ List.range S.P.length, y.holder = .place r → partOf S.P r src → ∀ r' ∈ corr S.P src dst r, ∀ l ∈ y.footprint, ¬ partOf S.P l r'

instance (s : S3) (m : Mode) (q g : Nat) : Decidable (Grounds s m q g) := by unfold Grounds; infer_instance
instance (S : SC) (c src dst : Nat) : Decidable (placesB S c src dst) := by unfold placesB; infer_instance
instance (S : SC) (src dst : Nat) : Decidable (valueB S src dst) := by unfold valueB; infer_instance

theorem movement_of {S : SC} (hk : KInvCA S) {c src dst : Nat} (h : placesB S c src dst) (h' : valueB S src dst) : Movement Θk.ks.toK S c src dst := by
  obtain ⟨h₁, h₂, ⟨g, -, h₃⟩, h₄, h₅⟩ := h
  obtain ⟨h₆, h₇, h₈, h₉, h₁₀⟩ := h'
  exact .within hk h₁ h₂ ⟨g, h₃⟩ h₄ h₅ h₆ h₇ (fun l hl => ⟨id, h₈ l hl⟩) h₉ fun j r r' y hy ya yh hr hc => h₁₀ y (List.mem_of_getElem? hy) ya r (List.mem_range.2 hr.1) yh hr r' hc

/-- **The conditions of the movement hold on this execution** (B6.5.1), at the request of the O4, for a value that holds an authority, owns a storage and has a dependence. -/
theorem laden_moves (m : Mach) : ∃ h σ, Run (Step laden (Ext.empty Θk) m) (.running laden.init) h (.running σ) ∧ (Paths.pending laden σ).map (eventOf · .none) = some (.move 4 4 5 7) ∧ Movement Θk.ks.toK σ.st.S 0 4 7 ∧
    (HeldBy σ.st.S 7 5 ∧ OwnedIn σ.st.S.P 4 11 ∧ 8 ∈ σ.st.S.D 5) := by
  have h : ((walk laden .typed 34 [] laden.init []).map fun t => decide ((Paths.pending laden t.2).map (eventOf · .none) = some (.move 4 4 5 7) ∧ placesB t.2.st.S 0 4 7 ∧ valueB t.2.st.S 4 7 ∧
      ((t.2.st.S.A[7]?).map (fun y => (y.active, y.origin.isSome, y.holder)) = some (true, true, .place 5) ∧ OwnedIn t.2.st.S.P 4 11 ∧ 8 ∈ t.2.st.S.D 5))) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hs, σ, hr, -, hp, hb, hb', hy, ho, hd⟩ : Walked laden m t.1.reverse fun σ => (Paths.pending laden σ).map (eventOf · .none) = some (.move 4 4 5 7) ∧ placesB σ.st.S 0 4 7 ∧ valueB σ.st.S 4 7 ∧
      ((σ.st.S.A[7]?).map (fun y => (y.active, y.origin.isSome, y.holder)) = some (true, true, .place 5) ∧ OwnedIn σ.st.S.P 4 11 ∧ 8 ∈ σ.st.S.D 5) := walked 34 [] (by rw [h₁, Option.map_some, h₂])
  have hP : InitContract laden := init_of rfl fun _ => rfl
  have hk : KInvCA σ.st.S := run_kInvCA (Ext.empty_lawful m) hP.disjoint hr (init_contentInv hP).1.kernel
  refine ⟨hs, σ, hr, hp, movement_of hk hb hb', ?_, ho, hd⟩
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hy
  simp only [Prod.mk.injEq] at e
  exact ⟨y, hy, e.1, by rw [← Option.isSome_iff_ne_none]; exact e.2.1, e.2.2⟩

/-- A dependence attached by an O5 goes with its value, and its anchor is still valid. -/
theorem depending_runs (m : Mach) : Walked depending m [.enter [] 10, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .depend 5 6, .write 4 5 [6], .write 4 6 [7], .move 4 4 5 7, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 25 [] ?_
  decide +kernel

/-! ## The first condition that fails -/

/-- An external reference to an element of the environment is refused at S1 §63.1, before §63.4: it has taken the effective mode of the owner on this leaf (`outside_subsumed`). -/
theorem viewed_refused (m : Mach) : Walked viewed m (loading ++ [.derive 4 6 .observe]) (Refuses viewed (.move 4 4 5 7) (63, 1, 3)) := by
  refine walked 22 [] ?_
  decide +kernel

/-- **B-03**: a view of the external place only does not prevent the O4 of the environment. The O3 of the capture, through its new place, is refused at S1 §62.3 as long as the view is there. -/
theorem viewing_refused (m : Mach) : Walked (viewing false) m (loading ++ [.read 4 5, .derive 7 3 .observe, .move 4 4 5 7, .read 5 8]) (Refuses (viewing false) (.release 7) (62, 3, 1)) := by
  refine walked 33 [] ?_
  decide +kernel

/-- The view is ended, then the capture. -/
theorem viewing_ended (m : Mach) : Walked (viewing true) m (loading ++ [.read 4 5, .derive 7 3 .observe, .move 4 4 5 7, .release 8, .read 5 8, .release 7, .exit]) fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 37 [] ?_
  decide +kernel

/-- The derivative through which the O4 is exercised, and its origin, are no obstacle (S1 §63.4). -/
theorem serving_runs (m : Mach) : Walked serving m (loading ++ [.derive 4 4 .modify, .move 8 4 5 7, .release 8, .exit]) fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 28 [] ?_
  decide +kernel

/-- **A reference of the environment to itself** (B6.5.3): stored without obstacle, it prevents the O4 at S1 §63.1. After its end, the O4 is accepted. -/
theorem selfish_refused (m : Mach) : Walked (selfish false) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [5], .derive 3 4 .observe, .install 5 5] (Refuses (selfish false) (.move 3 3 4 6) (63, 1, 3)) := by
  refine walked 18 [] ?_
  decide +kernel

theorem selfish_ended (m : Mach) : Walked (selfish true) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [5], .derive 3 4 .observe, .install 5 5, .read 3 5, .release 5, .move 3 3 4 6, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 25 [] ?_
  decide +kernel

/-- A pin on a leaf that moves (S1 §63.5). -/
theorem pinned_refused (m : Mach) : Walked pinned m (loading ++ [.pin 6]) (Refuses pinned (.move 4 4 5 7) (63, 5, 1)) := by
  refine walked 22 [] ?_
  decide +kernel

/-- **The future holder** (S1 §63.8): the authority would be held by the place that it covers. The other conditions hold, the right on the destination included, which is this authority. -/
theorem locking_refused (m : Mach) : Walked (locking true) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 4 4 .modify, .install 6 3, .read 3 3] (Refuses (locking true) (.move 3 3 6 4) (63, 8, 1)) := by
  refine walked 17 [] ?_
  decide +kernel

/-- The same holder goes to a place that its authority does not cover, and the frame exercises it there. -/
theorem locking_free (m : Mach) : Walked (locking false) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 4 4 .modify, .install 6 3, .read 3 3, .move 3 3 5 5, .read 5 5, .write 6 4 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 25 [] ?_
  decide +kernel

/-- **A legal O4 can lose the exercise** (B6.5.1; S1 §65, last paragraph): 3 has gone to 5, the authority on 4 is now held by 5, and the one on 5 is held by 4. Each condition of S1 §63 has held, the local one included; no route of the frame goes to either, and the next read is refused at S1 §66.2. The kernel asks for no general freedom from such cycles. -/
theorem cycling_loses (m : Mach) : Walked cycling m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 5 5 .modify, .install 6 4, .derive 4 4 .modify, .install 7 3, .read 3 3, .read 7 4, .move 3 3 6 5]
    (fun σ => Refuses cycling (.read 7 4) (66, 2, 1) σ ∧ ¬ (σ.st.S.view 0).ExercisableAt 6 .observe ∧ ¬ (σ.st.S.view 0).ExercisableAt 7 .observe) := by
  refine walked 28 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Movements
