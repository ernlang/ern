import Ern.Corpus.TypeSystemScenes
import Ern.Corpus.TypeSystemContracts
import Ern.Corpus.ControlFlowTransmitted
import Ern.TypeSystem.Writes

/-!
# Type system corpus: the transfers, the writes and the replacement (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-011 and TS-027 to TS-029.

* `carried`: the O4 of a value with a stored derivative and a second field: the derivative, its code and its anchor follow;
* `hole_refused`, `full_refused`, `observed_refused`, `shape_refused`, `permuted_refused`, `pin_refused`: one cause of refusal is changed at a time, with the first condition that fails, and the twins;
* `class_apart`, `type_apart`: two corresponding leaves of distinct observation classes, or of distinct types: the contract refuses the O4;
* `called_lent`, `suspended_lent`, `empty_lent`: the discipline of S3 B7.33 on the storage that follows a value, on scripts of requests: the frame of another context is active, suspended, or keeps a derivative without any leaf;
* `second_file`, `closed_first`, `hidden_payload`, `counted`: the kinds of writes of TS-029, with the O10 of the kernel legal in each case;
* `replaced`, `interrupted`: a replacement whose preparation fails keeps the old content; one that is interrupted after the end keeps the remainder in its temporary.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Transfers

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

/-! ## An O4 with a stored derivative (TS-027) -/

/-- The source is the place 3, with the pointer 4, which stores an access to the place 6, and the data 5; the destination is the place 7, with 8 and 9; 10 is a leaf. -/
def carrying (l : List PlanK) : Program Θk Empty := scene [pair, leaf, pair, leaf] [] (steps ([sets 6 1, sets 5 2, takes 6 .modify 20, stores 20 4] ++ l))

/-- **The derivative, its code and its anchor follow the value** (TS-027): after the O4 the authority 7 is stored in the corresponding leaf, whose content is its code and which is anchored to it; the source is `Moved`, without anchor; the second field has moved too; and the access is used through its new holder. -/
theorem carried (m : Mach) : Walked (carrying [moves 3 7, follows 8 leaf 21, sets 21 7, reads 9 22]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .move 3 3 5 7] (fun σ => stored σ.st.S 8 = some 7 ∧ stored σ.st.S 4 = none ∧ σ.st.V 8 = some (Θk.repr 7) ∧ σ.st.S.D 8 = [7] ∧ σ.st.S.D 4 = [] ∧ (σ.st.S.I 4, σ.st.S.I 5) = (.moved, .moved) ∧ σ.st.V 9 = some 2) ∧
    Walked (carrying [moves 3 7, follows 8 leaf 21, sets 21 7, reads 9 22]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .move 3 3 5 7, .read 5 8, .write 7 6 [7], .read 5 9, .exit] Done := ⟨walked 23 [] (by decide +kernel), walked 31 [] (by decide +kernel)⟩

/-- **A hole in the source** fails the whole O4 at S1 §63.3; **a complete field still moves** with its access. -/
theorem hole_refused (m : Mach) : Walked (carrying [ends 5, moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .endV 5] (Refuses (carrying [ends 5, moves 3 7]) (.move 3 3 5 7) (63, 3, 1)) ∧ Walked (carrying [ends 5, moves 4 8, follows 8 leaf 21, sets 21 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .endV 5, .move 3 4 5 8, .read 5 8, .write 7 6 [7], .exit] Done := ⟨walked 22 [] (by decide +kernel), walked 31 [] (by decide +kernel)⟩

/-- **A destination leaf that is `Init`**: S1 §63.3, second condition. -/
theorem full_refused (m : Mach) : Walked (carrying [sets 9 1, moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .write 5 9 [1]] (Refuses (carrying [sets 9 1, moves 3 7]) (.move 3 3 5 7) (63, 3, 2)) := walked 22 [] (by decide +kernel)

/-- **An external derivative** over a leaf of the source, or over one of the destination, which takes the effective `Modify` away: S1 §63.1. -/
theorem observed_refused (m : Mach) : Walked (carrying [takes 5 .observe 25, moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .derive 3 5 .observe] (Refuses (carrying [takes 5 .observe 25, moves 3 7]) (.move 3 3 5 7) (63, 1, 3)) ∧ Walked (carrying [takes 9 .observe 25, moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .derive 5 9 .observe] (Refuses (carrying [takes 9 .observe 25, moves 3 7]) (.move 3 3 5 7) (63, 1, 4)) ∧ Walked (carrying [takes 5 .observe 25, drops 25, moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .derive 3 5 .observe, .release 8, .move 3 3 5 7, .exit] Done := ⟨walked 22 [] (by decide +kernel), walked 22 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-- **Another ordered shape**: S1 §63.2. -/
theorem shape_refused (m : Mach) : Walked (carrying [moves 3 10]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4] (Refuses (carrying [moves 3 10]) (.move 3 3 6 10) (63, 2, 1)) := walked 19 [] (by decide +kernel)

/-- A value with a leaf, then a part that contains one; a place with the same two parts in the other order; and a place of the same shape as the value. -/
def permuting (l : List PlanK) : Program Θk Empty := scene [[(none, 0), (some 0, 0), (some 0, 0), (some 2, 0)], [(none, 0), (some 0, 0), (some 1, 0), (some 0, 0)], [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0)]] [] (steps ([sets 4 1, sets 6 2] ++ l))

/-- **A representation that permutes unequal subtrees** (TS-002, TS-027): as many places and as many leaves, in another order, and the O4 fails at S1 §63.2. To the place with the same ordered subtrees it is legal. -/
theorem permuted_refused (m : Mach) : Walked (permuting [moves 3 7]) m [.enter [] 15, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 6 [2]] (Refuses (permuting [moves 3 7]) (.move 3 3 4 7) (63, 2, 1)) ∧ Walked (permuting [moves 3 11]) m [.enter [] 15, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 6 [2], .move 3 3 5 11, .exit] Done :=
  ⟨walked 13 [] (by decide +kernel), walked 16 [] (by decide +kernel)⟩

/-- **A dynamic pin on a source leaf**: S1 §63.5. After the O16 the same O4 is legal. -/
theorem pin_refused (m : Mach) : Walked (carrying [once (.pin (.var 5)) (some 25), moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .pin 5] (Refuses (carrying [once (.pin (.var 5)) (some 25), moves 3 7]) (.move 3 3 5 7) (63, 5, 1)) ∧ Walked (carrying [once (.pin (.var 5)) (some 25), once (.unpin (.var 5) (.var 25)), moves 3 7]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .pin 5, .unpin 5, .move 3 3 5 7, .exit] Done := ⟨walked 22 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

/-- **Another observation class** (TS-027: "Changing just the corresponding type or observation class invalidates the correspondence"): the leaf 2 is a shared cell. All the conditions of S1 §63 hold for the O4 from the ordinary leaf 5, and `HXfer` does not. -/
theorem class_apart (m : Mach) : Walked (carrying [ends 2, moves 5 2]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .endV 2] (fun σ => TransferPreC Θk.ks.toK σ.st.S 0 5 2 ∧ ¬ HXfer Θk σ.st.S.P 5 2) ∧ Walked (carrying [ends 2, moves 5 10]) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [2], .derive 4 6 .modify, .install 7 4, .endV 2] (fun σ => TransferPreC Θk.ks.toK σ.st.S 0 5 10 ∧ HXfer Θk σ.st.S.P 5 10) := ⟨walked 22 [] (by decide +kernel), walked 22 [] (by decide +kernel)⟩

/-- **Another type at a corresponding leaf** (TS-027), on the typed contracts of both flavors: three leaves of one shape and of one observation class, with the types 0, 0 and 1. -/
theorem type_apart : ∀ m, let Θ := Θt m [0, 0, 1] [] fun _ _ _ => True
    let P : List Place := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
    (SameShape P 0 1 ∧ HXfer Θ P 0 1) ∧ SameShape P 0 2 ∧ ¬ HXfer Θ P 0 2 := by decide +kernel

/-! ## The storage that follows a value (TS-028; S3 B7.33) -/

open Scripts Roles in
/-- **A derivative that a frame of another context holds** on the storage that the value owns: the kernel admits the O4 to a local of the called frame, and the discipline refuses it. -/
theorem called_lent : Played called (fun st => TransferPreC Θf.ks.toK st.S 0 0 2 ∧ ¬ (Homeward st.S 0 2 ∨ Unlent st.S 0 0)) := movedByCall.1

open Scripts Roles in
/-- The context 1 enters another frame, and the frame that holds the derivative is suspended; then it comes back, and gives the derivative back. -/
def suspending : List Move := lentOwned ++ [(1, .enter [] [cell], .none), (0, .derive 0 0 .modify, .none), (0, .enter [4] [cell], .none)]

open Scripts Roles in
/-- **A suspended frame counts** (TS-028: "Include suspended frames and derivatives of empty footprint meeting the origin test"): the current frame of the context 1 holds nothing, and the discipline refuses the O4 all the same. Once this frame is over and the context has ended its derivative, the obstacle is gone. -/
theorem suspended_lent : Played suspending (fun st => (st.S.view 1).top = 3 ∧ ¬ Withheld st.S [3] 2 ∧ TransferPreC Θf.ks.toK st.S 0 0 3 ∧ ¬ (Homeward st.S 0 3 ∨ Unlent st.S 0 0)) ∧
    Played (suspending ++ [(1, .exit, .none), (1, .release 2, .none)]) (fun st => TransferPreC Θf.ks.toK st.S 0 0 3 ∧ Unlent st.S 0 0) := ⟨Scripts.played (by decide +kernel), Scripts.played (by decide +kernel)⟩

open Scripts Roles in
/-- **A derivative without any leaf, by its chain of origins** (TS-028). -/
theorem empty_lent : Played farther (fun st => (st.S.flat.afp 4 = [] ∧ st.S.flat.ancs 4 = [3, 1]) ∧ ¬ Unlent st.S 0 0) ∧ Played (farther ++ [(1, .finish, .none), (0, .join 1, .none)]) (fun st => Unlent st.S 0 0) :=
  ⟨Scripts.played (by decide +kernel), Scripts.played (by decide +kernel)⟩

/-! ## The writes (TS-029) -/

/-- The resources of these programs: a content `n ≥ 60` of the place 3 is the open file `n`; in a pair, the content of the place 5 is one as long as the discriminant 4 is 1. -/
def files (single : Bool) (st : Shared) (l : Nat) : Option Nat :=
  if single then (if l = 3 then (st.V 3).bind fun n => if 60 ≤ n then some n else none else none)
  else if l = 5 ∧ st.V 4 = some 1 then (st.V 5).bind fun n => if 60 ≤ n then some n else none else none

/-- An O10 of `v` at the place `p` through the authority `a` has the conditions of S1 §67, and the two states, before it and after it, satisfy `φ`. -/
abbrev Writing (a p v : Nat) (φ : Shared → Shared → Prop) (σ : Config (Ctl Θk Empty)) : Prop := Write3Pre (σ.st.S.view 0) a (region σ.st.S p) ∧ φ σ.st (effect 0 (.write a p [v] : Demand Θk) .none σ.st)

theorem Writing.walked {P : Program Θk Empty} {m : Mach} {l : List Event} {a p v : Nat} {φ ψ : Shared → Shared → Prop} (h : Walked P m l (Writing a p v φ)) (hi : ∀ st st', φ st st' → ψ st st') : Walked P m l (Writing a p v ψ) :=
  h.elim fun h h' => h'.elim fun σ h' => ⟨h, σ, h'.1, h'.2.1, h'.2.2.1, hi _ _ h'.2.2.2⟩

/-- **Overwriting one open file with another** (TS-029): the O10 is legal, and it takes the first file away from its leaf, though the leaf bears a file before and after it. -/
theorem second_file (m : Mach) : Walked (scene [leaf] [] (steps [sets 3 61, sets 3 62])) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [61]] (Writing 3 3 62 fun st st' => writeKind (files true) st st' 3 = .loses ∧ files true st' 3 = some 62) :=
  Writing.walked (φ := fun st st' => files true st 3 = some 61 ∧ files true st' 3 = some 62) (walked 10 [] (by decide +kernel)) fun _ _ h => ⟨overwrites h.1 (by rw [h.2]; decide), h.2⟩

/-- **After the protocol of the first file, the same write establishes the second one**: no leaf bears a resource before it. -/
theorem closed_first (m : Mach) : Walked (scene [leaf] [] (steps [sets 3 61, sets 3 0, sets 3 62])) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [61], .write 3 3 [0]] (Writing 3 3 62 fun st st' => writeKind (files true) st st' 3 = .establishes) :=
  Writing.walked (φ := fun st st' => files true st 3 = none ∧ files true st' 3 = some 62) (walked 13 [] (by decide +kernel)) fun _ _ h => established
    (fun l r hl => by by_cases e : l = 3
                      · subst e; rw [h.1] at hl; cases hl
                      · simp [files, e] at hl) (.inr ⟨3, by rw [h.1, h.2]; nofun⟩)

/-- **A write of the discriminant only** (TS-029: "Establish preservation even for a write of only the discriminant"): it touches the leaf 4, its O10 is legal, and it takes the file away from the leaf 5, whose content has not changed. -/
theorem hidden_payload (m : Mach) : Walked (scene [pair] [] (steps [sets 4 1, sets 5 61, sets 4 0])) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [61]] (Writing 3 4 0 fun st st' => writeKind (files false) st st' 4 = .loses ∧ st'.V 5 = st.V 5) :=
  Writing.walked (φ := fun st st' => files false st 5 = some 61 ∧ files false st' 5 = none ∧ st'.V 5 = st.V 5) (walked 13 [] (by decide +kernel)) fun _ _ h => ⟨overwrites h.1 (by rw [h.2.1]; nofun), h.2.2⟩

/-- **An ordinary increment** preserves the resources of an initialized leaf. -/
theorem counted (m : Mach) : Walked (scene [leaf] [] (steps [sets 3 1, sets 3 2])) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1]] (Writing 3 3 2 fun st st' => writeKind (files true) st st' 3 = .preserves) :=
  Writing.walked (φ := fun st st' => (3 ∈ region st.S 3 ∧ st.S.I 3 = .init) ∧ files true st 3 = none ∧ files true st' 3 = none) (walked 10 [] (by decide +kernel)) fun _ _ h => preserved h.1.1 h.1.2
    fun l => by by_cases e : l = 3
                · subst e; rw [h.2.1, h.2.2]
                · simp [files, e]

/-! ## The replacement and its interruptions (TS-029) -/

/-- The place 3 has the old content 5. The new one is prepared in the temporary 30, where it has a duty; a fallible request of the device comes before the end of the old one, or after it (`late`). Its failure settles the temporary and leaves. -/
def replacing (late : Bool) : Program Θk Empty := scene [leaf] [] (steps [sets 3 5, .block 50 none (inUnit leaf [(30, 0)]
  ([sets 30 99] ++ (if late then [ends 3] else []) ++ [exchange 2 (datum 0) (steps [sets 30 0, .exit 50 none])] ++ (if late then [] else [ends 3]) ++ [moves 30 3, sets 3 0]))])

/-- **If the preparation stops before the end, the old content stays**; if it succeeds, the value is replaced, and the temporary is `Moved`, so that nothing is ended twice. -/
theorem replaced (m : Mach) : Walked (replacing false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .swap 2 false] (fun σ => σ.st.V 3 = some 5 ∧ σ.st.V 4 = some 99) ∧ Walked (replacing false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .swap 2 false, .write 4 4 [0], .free 4, .exit] Done ∧ Walked (replacing false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .swap 2 true, .endV 3, .move 4 4 3 3] (fun σ => σ.st.V 3 = some 99 ∧ σ.st.S.I 4 = .moved) ∧ Walked (replacing false) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .swap 2 true, .endV 3, .move 4 4 3 3, .write 3 3 [0], .free 4, .exit] Done := ⟨walked 19 [false] (by decide +kernel), walked 29 [false] (by decide +kernel), walked 25 [true] (by decide +kernel), walked 32 [true] (by decide +kernel)⟩

/-- **If it is interrupted after the end, no rollback is implied**: the place is `Uninit`, the new content is still in the temporary with its duty, and the exit that does not settle it is refused. -/
theorem interrupted (m : Mach) : Walked (replacing true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .endV 3, .swap 2 false] (fun σ => σ.st.S.I 3 = .uninit ∧ σ.st.V 4 = some 99) ∧ Walked (replacing true) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .endV 3, .swap 2 false, .write 4 4 [0], .free 4, .exit] Done ∧
    Walked (scene [leaf] [] (steps [sets 3 5, .block 50 none (inUnit leaf [(30, 0)] [sets 30 99, ends 3, exchange 2 (datum 0) (.exit 50 none), moves 30 3, sets 3 0])])) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .open 1, .write 4 4 [99], .endV 3, .swap 2 false] (Owes (scene [leaf] [] (steps [sets 3 5, .block 50 none (inUnit leaf [(30, 0)] [sets 30 99, ends 3, exchange 2 (datum 0) (.exit 50 none), moves 30 3, sets 3 0])])) (.free 4)) := ⟨walked 22 [false] (by decide +kernel), walked 32 [false] (by decide +kernel), walked 24 [false] (by decide +kernel)⟩

end Ern.Corpus.TypeSystem.Transfers
