import Ern.Corpus.ControlFlowScripted
import Ern.Corpus.ControlFlowTransmitted

/-!
# Control flow corpus: the order of losses, uses and lives between contexts (test module)

Pairs of scripts with their graphs (B7.23–29; S2 C27–C33, C44–C47): on one side the kernel allows the script and two of its accesses are a data race; on the other side the same accesses are in order. The verdicts of the kernel and of the discipline, where they are at stake, are given apart.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripted

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events
open Ern.Corpus.ControlFlow.Scripts (Told told Played played Creates Unkept Outside)

abbrev Act₁ := Deed [] (fun _ _ _ => True) dueF

/-! ## A loss, and its order (CF-T24, CF-T25, CF-T27) -/

/-- The context 1 has received X; it writes 7, and ends its right. -/
def lost : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .launch [1] [] [], .none), (1, .write 1 0 [7], .none), (1, .release 1, .none)]

/-- **CF-T24** (B7.27; S2 C45–C46): the O3 of the task gives the right back to the creator, whose read is legal; but nothing orders the loss before it: it is a data race with the write. With the C7 and its observation, the loss comes before the completion, and the read after the C8. -/
theorem loss_order : Races (reference Θf) (lost ++ [(0, .readV 0 0, .content [7])]) 4 6 ∧ Orders (reference Θf) (lost ++ [(1, .finish, .none), (0, .join 1, .none), (0, .readV 0 0, .content [7])]) fun _ => True :=
  ⟨races (by decide +kernel), orders (by decide +kernel)⟩

/-- The context 1 lends again what it has received to the context 2, which writes 7 and ends; `b` says if 1 observes this end before its own. -/
def relayed₂ (b : Bool) : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .launch [1] [] [], .none), (1, .derive 1 0 .modify, .none), (1, .launch [2] [] [], .none), (2, .write 2 0 [7], .none), (2, .finish, .none)] ++
  (if b then [(1, .join 2, .none)] else []) ++ [(1, .finish, .none), (0, .join 1, .none), (0, .readV 0 0, .content [7])]

/-- **CF-T25** (B7.10; B7.27): the creator observes the intermediate task only. If this one has not observed its delegate, the read is a data race with the write of the delegate, although all the rights are back; if it has, they are in order. -/
theorem delegate_order : Races (reference Θf) (relayed₂ false) 6 10 ∧ Clears (reference Θf) (relayed₂ true) 6 11 :=
  ⟨races (by decide +kernel), clears [(1, 8)] 2 0 10 (by decide) (by decide +kernel)⟩

/-- X owns the box B, the place 1. The creator has a right on B, the authority 3, and yields one on X, the authority 2. -/
def boxing : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [Scripts.cell], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .modify, .none), (0, .derive 1 1 .modify, .none)]

/-- **CF-T27** (B7.5; B7.26): the content of the box is constructed after the publication of the task that reads it, through the right of X: a data race. Constructed before the creation, it comes before the read. -/
theorem construction_order : Races (reference Θf) (boxing ++ [(0, .launch [2] [] [], .none), (0, .write 3 1 [8], .none), (0, .release 3, .none), (1, .readV 1 1, .content [8])]) 7 9 ∧
    Orders (reference Θf) (boxing ++ [(0, .write 3 1 [8], .none), (0, .release 3, .none), (0, .launch [2] [] [], .none), (1, .readV 1 1, .content [8])]) fun _ => True :=
  ⟨races (by decide +kernel), orders (by decide +kernel)⟩

/-! ## The same bytes, another identity (CF-T26, CF-T53, B-14) -/

/-- A realization where the storages 2 and 3 have the same byte. -/
def recycling : Realization Θf := { reference Θf with bytes := fun l => if l = 3 then ⟨2, 1⟩ else ⟨l, 1⟩ }

/-- The context 1 allocates the storage 2, and writes 7 in it. -/
def filling : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .launch [] [Scripts.cell] [], .none), (1, .write 1 1 [1], .none), (1, .alloc 1 1 [Scripts.cell], .none), (1, .write 2 2 [7], .none)]

/-- The creator allocates the storage 3, and writes 8 in it. -/
def refilling : List Act₁ := [(0, .alloc 0 0 [Scripts.cell], .none), (0, .write 3 3 [8], .none)]

/-- **CF-T53** (S1 §17, §19): the two storages are usable at the same time; a realization that gives them the same byte makes a data race of two writes that have separate bytes in the reference one. The end of the first one is that of the kind of storage that has been allocated, an O13. -/
theorem overlaid : Did (filling ++ refilling) (fun st => st.S.flat.Usable 2 ∧ st.S.flat.Usable 3) ∧ Races recycling (filling ++ refilling) 5 7 ∧ Orders (reference Θf) (filling ++ refilling) (fun _ => True) :=
  ⟨did (by decide +kernel), races (by decide +kernel), orders (by decide +kernel)⟩

/-- **CF-T26, B-14** (S1 §83; S2 C27, C50; B7.29): the first storage has ended by an O13, and the second one is a fresh identity on the same byte: their lives are disjoint in the state, and the writes are a data race all the same. If the end comes before the completion of the first context, and the creator observes it before the new birth, they are in order. -/
theorem reused_bytes : Did (filling ++ [(1, .free 2 2, .none)]) (fun st => ¬ st.S.flat.Usable 2 ∧ st.S.P.length = 3) ∧ Races recycling (filling ++ [(1, .free 2 2, .none)] ++ refilling) 5 8 ∧
    Clears recycling (filling ++ [(1, .free 2 2, .none), (1, .finish, .none), (0, .join 1, .none)] ++ refilling) 5 10 :=
  ⟨did (by decide +kernel), races (by decide +kernel), clears [] 1 0 8 (by decide) (by decide +kernel)⟩

/-! ## The relay of `posted` (B7.32, B7-T97) -/

/-- `posted`: X owns H, which owns B; W, the context 1, has a right on H. A, the context 2, has received X and a right on B; it writes 9 in its own local, stores a right on it in B, and ends its right on B. -/
def postedRun : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [Scripts.cell], .none), (0, .alloc 0 1 [Scripts.cell], .none), (0, .derive 2 2 .modify, .none), (0, .derive 1 1 .modify, .none), (0, .launch [4] [] [], .none), (0, .launch [3] [Scripts.cell, Scripts.cell] [(0, 0, 0)], .none),
  (2, .write 6 4 [9], .none), (2, .derive 6 4 .observe, .none), (2, .install 7 3 2, .none), (2, .release 3, .none)]

/-- **B7-T97** (B7.32; B8.3): W reads the local of A, a data race with the write of A. If A creates a third task, which ends, and if W observes this end, the write comes before the read: the C8 asks for no parenthood. R1-M refuses the creation of A in both scripts: an order repairs nothing of it. -/
theorem relay_order : Played Scripts.nested (fun st => ¬ Unkept 0 [3] [Scripts.cell, Scripts.cell] [(0, 0, 0)] st) ∧ Races (reference Θf) (postedRun ++ [(1, .readV 7 4, .content [9])]) 8 12 ∧
    Clears (reference Θf) (postedRun ++ [(2, .launch [] [] [], .none), (3, .finish, .none), (1, .join 3, .none), (1, .readV 7 4, .content [9])]) 8 15 :=
  ⟨played (by decide +kernel), races (by decide +kernel), clears_through 2 3 13 1 ⟨.inl rfl, .inl rfl⟩ (by decide +kernel)⟩

/-! ## No attempt after the end (B7.23–25; B8.3, R7-04) -/

/-- **A context that has ended attempts nothing** (S2 C28; B7.11; B8.3): in each history of actual operations, an attempt of `c` comes before its C7. The attempts of `attempts` are such ones. -/
theorem no_late_attempt {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} (h : Unfolding H s) {i j c v : Nat} {o : Obs} {d : Demand Θ} {st : Shared} (hi : H i = some (.done c .finish o (s i) (s (i + 1)))) (hj : H j = some (.tried c d v st)) : j < i := by
  obtain ⟨-, -, hl, w, hs⟩ := h.done _ _ _ _ _ _ hi
  obtain ⟨hst, he, hl'⟩ := h.tried _ _ _ _ _ hj
  rcases Nat.lt_trichotomy j i with hlt | rfl | hlt
  · exact hlt
  · rw [hi] at hj; cases hj
  · have hd := (h.lives hlt).2 c (finish_effect (h.kernels i) hs).2.2.1
    rw [hst] at hl'
    rw [live_iff_life.1 hl'] at hd; cases hd

/-! ## A task that survives the call that has launched it (CF-T23, CF-T40, B4-T24; B7.9–10) -/

/-- The called frame yields a right on its own local, the place 1. -/
def dying : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .enter [] [Scripts.cell], .none), (0, .write 1 1 [6], .none), (0, .derive 1 1 .modify, .none), (0, .launch [2] [] [], .none)]

/-- **CF-T23** (B7.9): the O7 is refused as long as a task has a right on a local that would die. Once it has ended, and has been observed, the frame ends, and the last access of the task comes before the end of the local. -/
theorem dying_local : Did dying (fun st => ¬ ExitPreC Θf.ks.toK st.S 0) ∧ Orders (reference Θf) (dying ++ [(1, .write 2 1 [7], .none), (1, .finish, .none), (0, .join 1, .none), (0, .exit, .none)]) (fun st => ¬ st.S.flat.Usable 1) :=
  ⟨did (by decide +kernel), orders (by decide +kernel)⟩

/-- The called frame has received `Modify` on X, the authority 1; it lends it again to a task, as 2, and returns. -/
def lending₂ : List Scripts.Move := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .enter [1] [], .none), (0, .derive 1 0 .modify, .none), (0, .launch [2] [] [], .none), (0, .exit, .none)]

/-- A task that the operations of a call have created, that lives after it, and that has a right, is covered by no bound that does not declare it. -/
theorem undeclared {B : Allowance} {st st' : Shared} {h : Past Θf Empty} {d a : Nat} (hd : st'.S.Live d ∧ ¬ st.S.Live d) (hc : ∃ y ∈ h, y.Creates d) (ha : Actual Θf st' (.context d) (.holds a)) (hb : ¬ B (.context d) (.holds a)) : ¬ CoversOwn Θf B st h st' := fun hC => hb (hC.context d _ hd hc ha)

/-- **CF-T40, B4-T24** (B7.10; B4.7.2): the kernel admits the O7, since the right of the task goes back to the owner of X, which survives. But the call has left a task that lives with a right on X, and an empty bound does not cover it: a signature that declares nothing is refused. The caller has no right on X then, and it reads X, in order, once the task has ended and has been observed. The signature of
`start` declares such a task, and the end of its caller awaits it (`start_verified`, `finish_verified`). -/
theorem hidden_task : Told lending₂ fun h st => OptP (h[3]?) (fun y => ¬ CoversOwn Θf (fun _ _ => False) y.pre (h.drop 3) st) False ∧ ¬ HasRight (st.S.view 0) .observe 0 := by
  have H : Told lending₂ fun h st => (OptP (h[3]?) (fun y => st.S.Live 1 ∧ ¬ y.pre.S.Live 1) False ∧ (∃ y ∈ h.drop 3, (match y.act with | .op _ _ _ _ n => n | _ => none) = some 1) ∧ OptP (st.S.A[2]?) (fun y => y.active = true ∧ ∃ f ∈ st.S.stk 1, y.holder = .frame f) False) ∧ ¬ HasRight (st.S.view 0) .observe 0 := told (by decide +kernel)
  obtain ⟨h, st, h₁, h₂, h₃, ⟨g₁, ⟨y, hy, hc⟩, g₃⟩, g₄⟩ := H
  refine ⟨h, st, h₁, h₂, h₃, ?_, g₄⟩
  cases hz : h[3]? with
  | none => rw [hz] at g₁; exact g₁.elim
  | some z =>
    rw [hz] at g₁
    cases ha : st.S.A[2]? with
    | none => rw [ha] at g₃; exact g₃.elim
    | some a =>
      rw [ha] at g₃
      obtain ⟨g₅, f, hf, e⟩ := g₃
      exact undeclared (d := 1) (a := 2) g₁ ⟨y, hy, by obtain ⟨act, pre, post⟩ := y; cases act <;> first | exact hc | cases hc⟩ ⟨a, f, ha, g₅, e, hf⟩ id

end Ern.Corpus.ControlFlow.Scripted
