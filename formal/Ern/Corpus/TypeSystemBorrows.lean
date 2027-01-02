import Ern.Corpus.ControlFlowSalvaged
import Ern.Corpus.TypeSystemScenes
import Ern.TypeSystem.Restitution
import Ern.TypeSystem.Uses

/-!
# Type system corpus: the reborrow of a stored access, and the guard (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-039 and TS-041, on both machines.

* `reborrowed`: `let n = e.name`, by an O1 from the stored access and an O8 into the place of `n`: the field keeps its own access, and the end of the new one before the origin lets `e` end;
* `origin_first`, `whole_first`: with the descendant alive, the O3 of the origin fails at S1 §62.3, and the O12 of `e` at S1 §69.2;
* `extracted`, `observation_enough`: an O4 takes the access out of the field, and an observation of `e` is enough for the reborrow and not for the O4 (S1 §63.1);
* `guard_abandoned`, `neutral_ends`: a guard whose phase is another leaf than its pointer. Neither an O3 of the pointer nor an O12 of the guard settles the phase, with an empty protected footprint too; once the phase is neutral, the end of the guard is no longer refused. There is no lock in these programs, so they show no restitution;
* `restitution`, `hollow_restitution`: **the restitution of a grant is the C17 of its entry in the history** (`Ern.TypeSystem.Restored`): a lock whose grant was never acquired has none, and neither has one whose grant has ended by an O3; a performed unlock is one. The same for a grant without any leaf.

The permission of the pointer of a guard is `Ern.Corpus.TypeSystem.EndClasses.guard_class`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Borrows

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

/-! ## The reborrow (TS-039) -/

/-- The value `e` is the place 3, with `name` in 4, which stores an observation of the place 6, and the number 5. The place 7 is `n`, and 8 is another holder. -/
def entry (l : List PlanK) : Program Θk Empty := scene [pair, leaf, leaf, leaf] [] (steps ([sets 6 1, takes 6 .observe 20, stores 20 4, sets 5 2] ++ l))

/-- `let n = e.name`: the designation that the field holds, an O1 `Observe` from it, and its O8 into `n`. -/
def reborrow : List PlanK := [follows 4 leaf 21, takes 21 .observe 22, stores 22 7, follows 7 leaf 23]

/-- **The reborrow** (TS-039): the field and `n` each hold an active access, and the second one comes from the first one; `n` is read; once the access of `n` has ended, the O12 of `e` is legal. -/
theorem reborrowed (m : Mach) : Walked (entry (reborrow ++ [reads 23 24])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7] (fun σ => stored σ.st.S 4 = some 7 ∧ stored σ.st.S 7 = some 8 ∧ σ.st.S.flat.org 8 = some 7 ∧ σ.st.S.D 7 = [8]) ∧ Walked (entry (reborrow ++ [reads 23 24, drops 23, ends 3])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7, .read 8 6, .release 8, .endV 3, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 40 [] (by decide +kernel)⟩

/-- **An early O3 of the origin** fails at S1 §62.3, for the descendant alone: once the descendant has ended, the same O3 is legal. -/
theorem origin_first (m : Mach) : Walked (entry (reborrow ++ [drops 21])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7] (Refuses (entry (reborrow ++ [drops 21])) (.release 7) (62, 3, 1)) ∧ Walked (entry (reborrow ++ [drops 23, drops 21])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7, .release 8, .release 7, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 37 [] (by decide +kernel)⟩

/-- **The O12 of `e` while the descendant survives** fails at S1 §69.2. Without a reborrow it is legal. -/
theorem whole_first (m : Mach) : Walked (entry (reborrow ++ [ends 3])) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .read 3 4, .derive 7 6 .observe, .install 8 7, .read 5 7] (Refuses (entry (reborrow ++ [ends 3])) (.endV 3) (69, 2, 2)) ∧ Walked (entry [ends 3]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .endV 3, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 22 [] (by decide +kernel)⟩

/-- **The explicit extraction** (TS-039): the O4 of the field to another place moves its access, its code and its anchor, and leaves the field `Moved`. -/
theorem extracted (m : Mach) : Walked (entry [moves 4 8, follows 8 leaf 25, reads 25 26]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .move 3 4 6 8] (fun σ => σ.st.S.I 4 = .moved ∧ stored σ.st.S 4 = none ∧ stored σ.st.S 8 = some 7 ∧ σ.st.V 8 = some (Θk.repr 7) ∧ σ.st.S.D 8 = [7] ∧ σ.st.S.D 4 = []) ∧ Walked (entry [moves 4 8, follows 8 leaf 25, reads 25 26]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .move 3 4 6 8, .read 6 8, .read 7 6, .exit] Done := ⟨walked 23 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-- **Through an observation of `e`**, the reborrow is legal, and the extraction fails at S1 §63.1: the source has no exercisable `Modify`. -/
theorem observation_enough (m : Mach) : Walked (entry [takes 3 .observe 30, part 30 1 31, follows 31 leaf 21, takes 21 .observe 22, reads 22 24]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .derive 3 3 .observe, .read 8 4, .derive 7 6 .observe, .read 9 6, .exit] Done ∧ Walked (entry [takes 3 .observe 30, part 30 1 31, once (.transfer (.var 31) (.var 8))]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .derive 4 6 .observe, .install 7 4, .write 3 5 [2], .derive 3 3 .observe] (Refuses (entry [takes 3 .observe 30, part 30 1 31, once (.transfer (.var 31) (.var 8))]) (.move 8 4 6 8) (63, 1, 3)) := ⟨walked 34 [] (by decide +kernel), walked 25 [] (by decide +kernel)⟩

/-! ## The guard (TS-041) -/

/-- The guard is the place 3: its pointer is the leaf 4, which protects the place 6, or nothing (`hollow`), and its phase is the leaf 5, which is due after the acquisition. -/
def guarding (hollow : Bool) (l : List PlanK) : Program Θk Empty := scene [pair, leaf] []
  (steps ([sets 6 1, once (.split (.var 6) [if hollow then [] else [.var 6]]) (some 20), once (.install (.nth 20 0) (.var 4)), sets 5 99] ++ l))

/-- **An attempted abandonment** (TS-041: "Contrast actual restitution with attempted abandonment by O3 or O12, including a protected empty footprint"): the kernel admits each request, and the termination contract refuses the end of the guard, directly, or after an O3 of the pointer, which has changed neither the phase nor the code of the pointer. -/
theorem guard_abandoned (m : Mach) : Walked (guarding false [ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99]] (Owes (guarding false [ends 3]) (.endV 3)) ∧ Walked (guarding true [ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99]] (Owes (guarding true [ends 3]) (.endV 3)) ∧
    Walked (guarding false [once (.release (.nth 20 0)), ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5] (fun σ => (Owes (guarding false [once (.release (.nth 20 0)), ends 3]) (.endV 3)) σ ∧ (σ.st.V 4 = some (Θk.repr 5) ∧ ¬ σ.st.S.flat.Active 5)) ∧ Walked (guarding true [once (.release (.nth 20 0)), ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5] (Owes (guarding true [once (.release (.nth 20 0)), ends 3]) (.endV 3)) := ⟨walked 19 [] (by decide +kernel), walked 19 [] (by decide +kernel), walked 22 [] (by decide +kernel), walked 22 [] (by decide +kernel)⟩

/-- **The end of the guard is no longer refused once its phase is neutral**, with an empty footprint too. This is the test of the termination contract on the phase, and nothing else: the program has no lock and no unlock, so it proves no restitution, and the write of the neutral code is not justified by one. -/
theorem neutral_ends (m : Mach) : Walked (guarding false [once (.release (.nth 20 0)), sets 5 0, ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5, .write 3 5 [0], .endV 3, .exit] Done ∧ Walked (guarding true [once (.release (.nth 20 0)), sets 5 0, ends 3]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .other, .install 5 4, .write 3 5 [99], .release 5, .write 3 5 [0], .endV 3, .exit] Done := ⟨walked 28 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-! ## The restitution of a grant (TS-041; S2 C17) -/

section
open Roles Events Ern.Corpus.ControlFlow.Scripted

/-- The labels of the steps of a script, in order (S2 C51): an operation that waits has none. -/
def logged : List Act₂ → Shared → List Label
  | [], _ => []
  | x :: l, st => (if Enabled x.2.1 st then labels st x.1 x.2.1 x.2.2 else []) ++ logged l (move x st)

/-- The history of a script that can be done is one of the safe abstraction (S2 C22, C51.1). -/
theorem logged_trace : ∀ {l : List Act₂} {st : Shared}, (∀ i x, l[i]? = some x → Goes x (stateAt l st i) (stateAt l st (i + 1))) → EncapsulatedTrace Θm.pm Θm.ks Θm.L st.kern (logged l st) (stateAt l st l.length).kern
  | [], _, _ => .nil
  | x :: l, st, h => by
    have ih := logged_trace (l := l) (st := move x st) fun i y hy => h (i + 1) y hy
    have h₀ : Goes x st (move x st) := h 0 x rfl
    refine encapTrace_append ?_ ih
    obtain ⟨-, ⟨he, w, hs⟩ | ⟨he, -, hs⟩⟩ := h₀
    · rw [ite_eq_left he]; exact succ_trace hs
    · rw [ite_eq_right he, show move x st = st from hs]; exact .nil

/-- The history of a script with one more operation. -/
theorem logged_last {x : Act₂} : ∀ {l : List Act₂} {st : Shared}, logged (l ++ [x]) st = logged l st ++ (if Enabled x.2.1 (stateAt l st l.length) then labels (stateAt l st l.length) x.1 x.2.1 x.2.2 else [])
  | [], st => by simp [logged]; rfl
  | y :: l, st => by
    show _ ++ logged (l ++ [x]) (move y st) = _
    rw [logged_last (l := l) (st := move y st)]
    exact (List.append_assoc _ _ _).symm

/-- The start of the scripts. -/
abbrev start : Shared := origin [] blank
/-- The history of a script from this start, and its last state. -/
abbrev story (l : List Act₂) : List Label := logged l start
abbrev after (l : List Act₂) : Shared := stateAt l start l.length

/-- No step of the history is a C17 of the entry 0. -/
def Unreturned (l : List Label) : Prop := ∀ x ∈ l, match x with | .unlock _ e => e ≠ 0 | _ => True

instance (l : List Label) : Decidable (Unreturned l) := by
  unfold Unreturned
  exact @List.decidableBAll _ _ (fun x => by split <;> infer_instance) l

theorem Unreturned.none {l : List Label} (h : Unreturned l) {g : Nat} : ¬ Restored Θm.pm Θm.ks Θm.L start.kern l 0 g := not_restored fun c hc => h (.unlock c 0) hc rfl

/-- The history of a script that can be done, with what its last state satisfies. -/
theorem told {l : List Act₂} {φ : Shared → Prop} (h : Did l φ) : EncapsulatedTrace Θm.pm Θm.ks Θm.L start.kern (story l) (after l).kern ∧ φ (after l) := ⟨logged_trace h.1, h.2⟩

/-- **Only the performed unlock returns the grant** (TS-041; S2 C17). Each line is a history of the safe abstraction. The lock is built and its grant 5 was never acquired: no restitution, though no entry records it. The context 1 holds the grant: none. It has ended the grant by an O3: none, and the entry still records it. It has performed the C17: the grant
has been returned, and the entry is free. -/
theorem restitution : (EncapsulatedTrace Θm.pm Θm.ks Θm.L start.kern (story building) (after building).kern ∧ (after building).L.reg.map (·.grant) = [none] ∧ ¬ Restored Θm.pm Θm.ks Θm.L start.kern (story building) 0 5) ∧
    (EncapsulatedTrace Θm.pm Θm.ks Θm.L start.kern (story sharing) (after sharing).kern ∧ (after sharing).S.flat.Active 5 ∧ ¬ Restored Θm.pm Θm.ks Θm.L start.kern (story sharing) 0 5) ∧
    (EncapsulatedTrace Θm.pm Θm.ks Θm.L start.kern (story (sharing ++ [(1, .release 5, .none)])) (after (sharing ++ [(1, .release 5, .none)])).kern ∧ (¬ (after (sharing ++ [(1, .release 5, .none)])).S.flat.Active 5 ∧ (after (sharing ++ [(1, .release 5, .none)])).L.reg.map (·.grant) = [some 5]) ∧
      ¬ Restored Θm.pm Θm.ks Θm.L start.kern (story (sharing ++ [(1, .release 5, .none)])) 0 5) ∧
    Did (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none)]) (fun st => st.L.reg.map (·.grant) = [none]) ∧ Restored Θm.pm Θm.ks Θm.L start.kern (story (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none)])) 0 5 := by
  have h₁ := told (l := building) (φ := fun st => st.L.reg.map (·.grant) = [none]) (did (by decide +kernel))
  have h₂ := told (l := sharing) (φ := fun st => st.S.flat.Active 5) (did (by decide +kernel))
  have h₃ := told (l := sharing ++ [(1, .release 5, .none)]) (φ := fun st => ¬ st.S.flat.Active 5 ∧ st.L.reg.map (·.grant) = [some 5]) (did (by decide +kernel))
  have h₄ : Did (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none)]) (fun st => st.L.reg.map (·.grant) = [none]) := did (by decide +kernel)
  refine ⟨⟨h₁.1, h₁.2, Unreturned.none (by decide +kernel)⟩, ⟨h₂.1, h₂.2, Unreturned.none (by decide +kernel)⟩, ⟨h₃.1, h₃.2, Unreturned.none (by decide +kernel)⟩, h₄, ?_⟩
  -- the last step is the C17, from the state where the entry records 5
  have hs := h₄.1 sharing.length _ rfl
  have hst : stateAt (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none)]) start sharing.length = after sharing := rfl
  have hen : Enabled (.mutex (.unlock (3, 0) (5, 3)) : Demand Θm) (after sharing) := trivial
  obtain ⟨-, ⟨-, w, hs⟩ | ⟨hn, -⟩⟩ := hs
  · have hl : labels (after sharing) 1 (.mutex (.unlock (3, 0) (5, 3)) : Demand Θm) .none = [.unlock 1 0] := by
      show (lockAt Θm.L (after sharing).S (after sharing).L.reg 0).toList.map _ = _
      rw [show lockAt Θm.L (after sharing).S (after sharing).L.reg 0 = some 0 by decide +kernel]; rfl
    have ht := succ_trace hs
    rw [hst] at ht
    rw [show labels (after sharing) _ _ _ = _ from hl] at ht
    have := restored_last h₂.1 ht (show (((after sharing).L.reg)[0]?).bind (·.grant) = some 5 by decide +kernel)
    rw [show story (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none)]) = _ from logged_last, ite_eq_left hen, hl]; exact this
  · exact absurd hen (by rw [hst] at hn; exact hn)

/-- The step of the kernel by which the context 1 acquires the lock whose authority covers no leaf. No request of the machine makes it, since there is no protected place to designate (S3 B7.20): the history is that of the synchronization library (S2 C16). -/
def taking : Demand Θm := .mutex (.acquire (4, 0) [Scripts.cell])
abbrev taken : Shared := effect 1 taking .none (after hollow)

/-- **The same three cases for a grant without any leaf** (TS-041: "including a protected empty footprint"). Before the acquisition there is no restitution; the grant 5 covers nothing, and its O3 is none either; the C17 is one. The steps after the acquisition are requests that the machine admits in this state. -/
theorem hollow_restitution : (EncapsulatedTrace Θm.pm Θm.ks Θm.L start.kern (story hollow) (after hollow).kern ∧ (after hollow).L.reg.map (·.grant) = [none] ∧ ¬ Restored Θm.pm Θm.ks Θm.L start.kern (story hollow) 0 5) ∧
    (taken.L.reg.map (·.grant) = [some 5] ∧ taken.S.flat.Active 5 ∧ taken.S.flat.afp 5 = []) ∧
    (∃ st w, Succ 1 (.release 5 : Demand Θm) taken .none w st ∧ EncapsulatedTrace Θm.pm Θm.ks Θm.L start.kern (story hollow ++ [.acquire 1 0, .kernel 1 (.release 5)]) st.kern ∧ (¬ st.S.flat.Active 5 ∧ st.L.reg.map (·.grant) = [some 5]) ∧
      ¬ Restored Θm.pm Θm.ks Θm.L start.kern (story hollow ++ [.acquire 1 0, .kernel 1 (.release 5)]) 0 5) ∧
    ∃ st w, Succ 1 (.mutex (.unlock (4, 0) (5, 3)) : Demand Θm) taken .none w st ∧ st.L.reg.map (·.grant) = [none] ∧ Restored Θm.pm Θm.ks Θm.L start.kern (story hollow ++ [.acquire 1 0, .unlock 1 0]) 0 5 := by
  have h₁ := told (l := hollow) (φ := fun st => (st.L.reg.map (·.grant) = [none] ∧ (Gains st ∧ Enabled taking st ∧ Fenced (at4 := [2, 6]) (sat := every) (ends := dueF) 1 taking st)) ∧ lockAt mutexLayout st.S st.L.reg 0 = some 0 ∧
    ((effect 1 taking .none st).L.reg.map (·.grant) = [some 5] ∧ (effect 1 taking .none st).S.flat.Active 5 ∧ (effect 1 taking .none st).S.flat.afp 5 = []) ∧ lockAt mutexLayout (effect 1 taking .none st).S (effect 1 taking .none st).L.reg 0 = some 0 ∧
    Doable ((1, .release 5, .none) : Act₂) (effect 1 taking .none st) ∧ Doable ((1, .mutex (.unlock (4, 0) (5, 3)), .none) : Act₂) (effect 1 taking .none st) ∧
    (¬ (effect 1 (.release 5 : Demand Θm) .none (effect 1 taking .none st)).S.flat.Active 5 ∧ (effect 1 (.release 5 : Demand Θm) .none (effect 1 taking .none st)).L.reg.map (·.grant) = [some 5]) ∧
    (effect 1 (.mutex (.unlock (4, 0) (5, 3)) : Demand Θm) .none (effect 1 taking .none st)).L.reg.map (·.grant) = [none]) (did (by decide +kernel))
  obtain ⟨hT, ⟨hnone, hg, he, hf⟩, hlock, htaken, hlock', hd₁, hd₂, h₅, h₆⟩ := h₁
  have hfresh : Unreturned (story hollow) := by decide +kernel
  -- the acquisition is a step of the library
  have hacq : EncapsulatedTrace Θm.pm Θm.ks Θm.L (after hollow).kern [.acquire 1 0] taken.kern := by
    have hpre : KPre 1 taking (after hollow) := by
      show OptP (lockAt Θm.L (after hollow).S (after hollow).L.reg 0) (fun i => AcquireLegal Θm.L (after hollow).S (after hollow).L.reg 1 i) False
      unfold Scripted.Gains at hg
      rw [hlock] at hg
      rw [show lockAt Θm.L (after hollow).S (after hollow).L.reg 0 = some 0 from hlock]
      cases hr : (after hollow).L.reg[0]? with
      | none => rw [Option.bind_some, hr] at hg; exact hg.elim
      | some e => rw [Option.bind_some, hr] at hg; exact ⟨e, hr, hg⟩
    obtain ⟨lbl, hl, hs⟩ := mutex_step (ob := .none) hpre he
    have hl' : labels (after hollow) 1 taking .none = [.acquire 1 0] := by
      show (lockAt mutexLayout (after hollow).S (after hollow).L.reg 0).toList.map _ = _
      rw [hlock]; rfl
    obtain rfl : lbl = .acquire 1 0 := List.head_eq_of_cons_eq (hl.symm.trans hl')
    exact .cons (fenced_encap (d := taking) trivial hf he .none (by simp [taking, Shape]) _ (by rw [hl']; exact .head _)) hs .nil
  have hpast := encapTrace_append hT hacq
  refine ⟨⟨hT, hnone, hfresh.none⟩, htaken, ⟨_, _, hd₁.succ, ?_, h₅, not_restored fun c hc => ?_⟩, _, _, hd₂.succ, h₆, ?_⟩
  · have := encapTrace_append hpast (succ_trace hd₁.succ)
    rwa [List.append_assoc] at this
  · rcases List.mem_append.1 hc with h | h
    · exact hfresh _ h rfl
    · simp at h
  · have hl : labels taken 1 (.mutex (.unlock (4, 0) (5, 3)) : Demand Θm) .none = [.unlock 1 0] := by
      show (lockAt mutexLayout taken.S taken.L.reg 0).toList.map _ = _
      rw [hlock']; rfl
    have ht := succ_trace hd₂.succ
    rw [show labels _ _ _ _ = _ from hl] at ht
    have hrec : ((taken.L.reg)[0]?).bind (·.grant) = some 5 := by
      have := htaken.1
      cases hr : taken.L.reg with
      | nil => rw [hr] at this; cases this
      | cons e l => rw [hr] at this; exact (List.cons.inj this).1
    have := restored_last hpast ht hrec
    rwa [List.append_assoc] at this

end

end Ern.Corpus.TypeSystem.Borrows
