import Ern.Corpus.ControlFlowInstalled

/-!
# Control flow corpus: the evaluation of the operands (test module)

The cases of B4.4 on programs with functions, on both machines. A refusal names the first condition that fails (`Stuck`), so all the previous ones hold:

* `push_len`, `push_pop`: `list.push(list.len())` and `v.push(v.pop())`;
* `part_observed`, `part_moved`, `part_copied`: `f(mut x, x.part)` for the three modes of the second parameter. The text of the operand gives none by default;
* `read_bump`, `copy_bump` (B4-T05): `f(i, bump(mut i))` with a reserved and with a copied first operand;
* `early_read` (B4-T03): an exclusive access taken before a nested read;
* `designation_lost`, `designation_kept` (B4-T04): a designated element whose storage has ended, and one whose index has changed;
* `stop_direct`, `stop_nested` (CF-T15): a stop in the second operand, before and after the consumption of the first one;
* `nested_blocks`, `disjoint_writes` (CF-T07): a write under a nested active derivative, and on the other leaf.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The programs -/

/-- A list with one leaf: a function that adds an element, and one that gives the length. -/
def push : FuncC where
  name := 1
  sig := { params := [⟨.modify, leaf1⟩, ⟨.copy, leaf1⟩] }
  schema := { params := [10, 11] }
  body := .seq (op1 (.readV (.var 11)) (some 20)) (op1 (.write (.var 10) (.var 20)))

def len : FuncC where
  name := 2
  sig := { params := [⟨.observe, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11 }
  body := .seq (op1 (.readV (.var 10)) (some 20)) (op1 (.write (.var 11) (.var 20)))

def pop : FuncC where
  name := 3
  sig := { params := [⟨.modify, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11 }
  body := .seq (op1 (.readV (.var 10)) (some 20)) (.seq (op1 (.write (.var 10) (num 9))) (op1 (.write (.var 11) (.var 20))))

/-- `f(p0)`, for the function `f`, to the place 1. -/
def part1 (f : Nat) : SiteC where
  site := 1
  fn := f
  args := [{ param := 0, opd := .var 0, held := 50, taken := 51 }]
  dest := some ⟨.var 1, 52⟩

/-- `push(mut p0, e)`, where `e` leaves its content in the place 1. -/
def pushes (e : PlanC) : SiteC where
  fn := 1
  args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }, { param := 1, eval := .seq e (op1 (.readV (.var 1)) (some 30)), opd := .var 30, held := 62, taken := 63 }]

def pushLen : Program Θc Empty := calling 2 [push, len] <| seqs [op1 (.write (.var 0) (num 3)), (pushes ((part1 2).plan len.sig)).plan push.sig]
def pushPop : Program Θc Empty := calling 2 [push, pop] <| seqs [op1 (.write (.var 0) (num 3)), (pushes ((part1 3).plan pop.sig)).plan push.sig]

/-- `f(i, e)`, where the first operand is observed or copied. -/
def both (m : Passing) : FuncC where
  name := 4
  sig := { params := [⟨m, leaf1⟩, ⟨.copy, leaf1⟩] }
  schema := { params := [10, 11] }
  body := .seq (op1 (.readV (.var 10)) (some 20)) (op1 (.readV (.var 11)) (some 21))

def reads (m : Passing) : SiteC where
  fn := 4
  args := [match m with
      | .copy => { param := 0, eval := op1 (.readV (.var 0)) (some 31), opd := .var 31, held := 60, taken := 61 }
      | _ => { param := 0, opd := .var 0, held := 60, taken := 61 },
    { param := 1, eval := .seq ((part1 3).plan pop.sig) (op1 (.readV (.var 1)) (some 30)), opd := .var 30, held := 62, taken := 63 }]

def readBump (m : Passing) : Program Θc Empty := calling 2 [both m, pop] <| seqs [op1 (.write (.var 0) (num 3)), (reads m).plan (both m).sig]
/-- `f(mut x, x.part)`, for the three modes of the second parameter. -/
def onPart (m : Passing) : FuncC where
  name := 5
  sig := { params := [⟨.modify, pair1⟩, ⟨m, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.readV (.var 11)) (some 20)

def partSite (m : Passing) : SiteC where
  fn := 5
  args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }, match m with
      | .copy => { param := 1, eval := op1 (.readV (.var 1)) (some 31), opd := .var 31, held := 62, taken := 63 }
      | _ => { param := 1, opd := .var 1, held := 62, taken := 63 }]

def partCall (m : Passing) : Program Θc Empty :=
  callingIn [(none, 0), (some 0, 0), (some 0, 0)] [(0, 0), (0, 1), (0, 2)] [onPart m] <| seqs [op1 (.write (.var 1) (num 3)), op1 (.write (.var 2) (num 4)), (partSite m).plan (onPart m).sig]

/-- The exclusive access is taken before the nested read. -/
def early : Program Θc Empty := calling 2 [push, len] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 40), (part1 2).plan len.sig]

/-- Delivers its copied operand. -/
def echo : FuncC where
  name := 6
  sig := { params := [⟨.copy, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11 }
  body := .seq (op1 (.readV (.var 10)) (some 20)) (op1 (.write (.var 11) (.var 20)))

/-- An array of two elements, which the place 1 owns; the element of the index that place 2 contains is designated first, then the operand is evaluated by `e`. -/
def indexed (e : PlanC) : Program Θc Empty := calling 3 [echo, eat1] <| .seq (op1 (.write (.var 0) (num 0))) <| .seq (op1 (.write (.var 1) (num 3))) <| .seq (op1 (.write (.var 2) (num 0))) <|
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := pair1, parts := [(30, 0), (31, 1), (32, 2)] } } <| seqs
    [op1 (.readV (.var 2)) (some 33), op1 (.pure (.at 2) [.var 30, .var 33]) (some 34),
     ({ fn := 6, args := [{ param := 0, eval := .seq e (op1 (.readV (.var 2)) (some 35)), opd := .var 35, held := 60, taken := 61 }], dest := some ⟨.var 34, 62⟩ } : SiteC).plan echo.sig]

def moved : Program Θc Empty := indexed ((eats 20 (.var 1)).plan eat1.sig)
def stable : Program Θc Empty := indexed (op1 (.write (.var 2) (num 1)))

/-- Delivers what it consumes. -/
def hand : FuncC where
  name := 7
  sig := { params := [⟨.move, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11 }
  body := .seq (op1 (.readV (.var 10)) (some 20)) (op1 (.write (.var 11) (.var 20)))

/-- `f(x', trap)`, where `x'` is evaluated by `e` and moved from the place `x`. -/
def stopping (e : PlanC) (x : Opd) : Program Θc Empty := calling 2 [both .move, pop, hand] <| seqs [op1 (.write (.var 0) (num 3)),
  ({ fn := 4, args := [{ param := 0, eval := e, opd := x, held := 60, taken := 61 }, { param := 1, eval := .trap, opd := num 1, held := 62, taken := 63 }] } : SiteC).plan (both .move).sig]

def stopDirect : Program Θc Empty := stopping .skip (.var 0)
def stopNested : Program Θc Empty := stopping (((part1 7)).plan hand.sig) (.var 1)

/-- Observes the first leaf of what it modifies, twice, one from the other, then writes the leaf `k`. -/
def under (k : Nat) : FuncC where
  name := 8
  sig := { params := [⟨.modify, pair1⟩] }
  schema := { params := [10] }
  body := seqs [op1 (.pure (.field 1) [.var 10]) (some 20), op1 (.pure (.field k) [.var 10]) (some 21), op1 (.derive (.var 20) .observe) (some 22), op1 (.derive (.var 22) .observe) (some 23),
    op1 (.write (.var 21) (num 5))]

def underCall (k : Nat) : Program Θc Empty := callingIn [(none, 0), (some 0, 0), (some 0, 0)] [(0, 0), (0, 1), (0, 2)] [under k] <| seqs [op1 (.write (.var 1) (num 3)),
  ({ fn := 8, args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }] } : SiteC).plan (under k).sig, op1 (.readV (.var k)) (some 40)]

/-! ## Operands that use the reserved place -/

/-- `list.push(list.len())` (B4.4.4): the reservation 2 of the list stays active during the nested read, which leaves no obstacle; the exclusive access, 7, is taken after both. -/
theorem push_len (m : Mach) : Shown pushLen m 64 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 0 0 .observe, .derive 1 1 .modify, .enter [3, 4] 2, .write 5 2 [0], .read 3 0,
      .write 6 3 [3], .move 6 3 4 1, .exit, .read 1 1, .release 2, .derive 0 0 .modify, .enter [7] 2, .write 8 4 [0], .write 9 5 [3], .read 9 5, .write 7 0 [3]]
    fun σ => place0 σ = some (.entry, [3, 1, 0], 1) ∧ σ.st.V 0 = some 3 := by
  cases m <;> exact shown (by decide +kernel)

/-- `v.push(v.pop())` (B4.4.4): the site of `pop` ends its own reservation, 3, and its exclusive access is refused by the mode that the reservation 2 of the outer site leaves (S1 §60.2). -/
theorem push_pop (m : Mach) : Stuck pushPop m 22 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 0 0 .observe, .release 3] (.derive 0 0 .modify) (60, 2, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- `f(mut x, x.part)`, the part being observed (B4.4.1): the authority 2, which observes the leaf 1, stays for the callee, and the exclusive access on `x` is refused at S1 §60.2. -/
theorem part_observed (m : Mach) : Stuck (partCall .observe) m 23 [.enter [] 3, .write 0 1 [3], .write 0 2 [4], .derive 0 0 .observe, .derive 0 1 .observe, .release 1]
    (.derive 0 0 .modify) (60, 2, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- `f(mut x, x.part)`, the part being moved: both reservations end, the access on `x` is taken first, and the one on its part, by the declared route, is refused at S1 §60.2. -/
theorem part_moved (m : Mach) : Stuck (partCall .move) m 29 [.enter [] 3, .write 0 1 [3], .write 0 2 [4], .derive 0 0 .observe, .derive 0 1 .observe, .release 1, .release 2,
      .derive 0 0 .modify] (.derive 0 1 .modify) (60, 2, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- `f(mut x, x.part)`, the part being copied: its content is read at its position, under the reservation of `x`, and no reservation of the part remains. The callee has 3 in its local. -/
theorem part_copied (m : Mach) : Shown (partCall .copy) m 36 [.enter [] 3, .write 0 1 [3], .write 0 2 [4], .derive 0 0 .observe, .read 0 1, .release 1, .derive 0 0 .modify, .enter [2] 2,
      .write 3 3 [0], .write 4 4 [3], .read 4 4] fun σ => place0 σ = some (.entry, [2, 1, 0], 1) ∧ σ.st.V 4 = some 3 := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T05, `f(i, bump(mut i))` with an observed first operand: the exclusive access of the nested call conflicts with the reservation 2 (S1 §60.2). -/
theorem read_bump (m : Mach) : Stuck (readBump .observe) m 22 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 0 0 .observe, .release 3] (.derive 0 0 .modify) (60, 2, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T05, the twin: the first operand is copied at its position. The nested call then writes 9 in `i`, and the callee receives in its local, the place 5, the content 3 that `i` had before. -/
theorem copy_bump (m : Mach) : Shown (readBump .copy) m 64 [.enter [] 2, .write 0 0 [3], .read 0 0, .derive 0 0 .observe, .release 2, .derive 0 0 .modify, .derive 1 1 .modify,
      .enter [3, 4] 2, .write 5 2 [0], .read 3 0, .write 3 0 [9], .write 6 3 [3], .move 6 3 4 1, .exit, .read 1 1, .enter [] 3, .write 7 4 [0], .write 8 5 [3], .write 9 6 [3], .read 8 5]
    fun σ => place0 σ = some (.entry, [3, 1, 0], 1) ∧ σ.st.V 0 = some 9 ∧ σ.st.V 5 = some 3 ∧ seen σ 20 = some (.data [3]) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T03: the exclusive access 2 is taken before the nested read, which goes through the initial provider, the authority 0, and is refused at S1 §60.2. The derivation from the exclusive access
itself satisfies every condition: it is another route, and does not repair the declared one. The twin is `push_len`, which reserves before it reads. -/
theorem early_read (m : Mach) : Shown early m 10 [.enter [] 2, .write 0 0 [3], .derive 0 0 .modify]
    fun σ => Refuses early (.derive 0 0 .observe) (60, 2, 3) σ ∧ firstOf (clauses σ.st.S 0 (.derive 2 0 .observe)) = none := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A designation that is fixed before the operand -/

/-- B4-T04: the destination, the element 4 of an array, is designated first; the operand then consumes the owner of the array, whose storage dies with the frame of the callee. At its use the designation
is checked again, and its O1 is refused at S1 §60.1: the authority 3 of the storage is no longer active. -/
theorem designation_lost (m : Mach) : Stuck moved m 52 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .write 2 2 [0], .other, .read 2 2, .other, .derive 1 1 .observe, .release 4,
      .derive 1 1 .modify, .enter [5] 2, .write 6 6 [0], .move 5 1 7 7, .read 7 7, .exit, .read 2 2] (.derive 3 4 .modify) (60, 1, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T04, the twin: the operand changes the index from 0 to 1. The designation is not evaluated again: the result goes to the element 4, and the element 5 has no content. -/
theorem designation_kept (m : Mach) : Shown stable m 45 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .write 2 2 [0], .other, .read 2 2, .other, .write 2 2 [1], .read 2 2,
      .derive 3 4 .modify, .enter [4] 3, .write 5 6 [0], .write 6 7 [1], .read 6 7, .write 7 8 [1], .move 7 8 4 4]
    fun σ => σ.st.V 2 = some 1 ∧ σ.st.V 4 = some 1 ∧ σ.st.S.I 5 = .uninit := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A stop in an operand (B4.4.3, CF-T15) -/

/-- The control of context 0 is at a `trap` of the entry. -/
def AtTrap (σ : Config (Ctl Θc Empty)) : Prop := OptP (σ.Q 0) (fun q => q.phase = .entry ∧ (match q.cur with | .run .trap => True | _ => False)) False

instance (σ : Config (Ctl Θc Empty)) : Decidable (AtTrap σ) := by
  unfold AtTrap
  cases σ.Q 0 with
  | none => exact isFalse id
  | some q => exact (by unfold OptP; exact instDecidableAnd (dq := by split <;> infer_instance))

/-- After `n` transitions, whose operations are `l`, the execution stops by `trap`, and the state that it leaves satisfies `φ` (B1-D01, B1.6). -/
def Traps (P : Program Θc Empty) (m : Mach) (n : Nat) (l : List Mark) (φ : Shared → Prop) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty Θc) m) (.running P.init) h (.stopped σ) ∧ marks h = l ++ [.stop] ∧ h.length = n + 1 ∧ φ σ.st

theorem alone_length (P : Program Θc Empty) : ∀ (n : Nat) (σ : Config (Ctl Θc Empty)), (trace P σ (alone P n σ)).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg Nat.succ (alone_length P n _)

theorem traps {P : Program Θc Empty} {m : Mach} {n : Nat} {l : List Mark} {φ : Shared → Prop} (h : Shown P m n l fun σ => AtTrap σ ∧ φ σ.st) : Traps P m n l φ := by
  obtain ⟨hr, hl, ht, hφ⟩ := h
  unfold AtTrap at ht
  cases hq : (reach P n).Q 0 with
  | none => rw [hq] at ht; exact ht.elim
  | some q =>
    rw [hq] at ht
    obtain ⟨hp, hc⟩ := ht
    have hc : q.cur = .run .trap := by
      split at hc
      · assumption
      · exact hc.elim
    refine ⟨_, _, (runs_run hr).append (.cons (.trap hq (by rw [hp]; trivial) hc) (.nil _)), ?_, by rw [List.length_append, alone_length]; rfl, hφ⟩
    show marks (trace P P.init (alone P n P.init) ++ _) = _
    rw [marks, List.filterMap_append]
    exact congrArg (· ++ _) hl

/-- CF-T15, `f(move x, trap)`: the invocation has reserved `x` and performed no O4 on it (B4.4.4). The stop finds `x` `Init` with its content, and does not end the reservation: a stop cleans up nothing. -/
theorem stop_direct (m : Mach) : Traps stopDirect m 10 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe] fun st => st.S.I 0 = .init ∧ st.V 0 = some 3 ∧ st.S.flat.Active 2 := by
  refine traps ?_
  cases m <;> exact shown (by decide +kernel)

/-- CF-T15, `f(transform(move x), trap)`: the nested call has consumed `x` before the stop, and nothing restores it (B4.4.4, "Retain consumption already performed by `transform`"). -/
theorem stop_nested (m : Mach) : Traps stopNested m 43 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .release 2, .derive 0 0 .modify, .derive 1 1 .modify, .enter [3, 4] 3,
      .write 5 2 [0], .move 3 0 6 3, .read 6 3, .write 7 4 [3], .move 7 4 4 1, .exit, .derive 1 1 .observe] fun st => st.S.I 0 = .moved ∧ st.S.I 1 = .init ∧ st.V 1 = some 3 := by
  refine traps ?_
  cases m <;> exact shown (by decide +kernel)

/-! ## A nested derivative (CF-T07) -/

/-- CF-T07: the callee observes the leaf 1 by the authority 4, and again by 5, derived from 4. The write of this leaf through its parameter is refused at S1 §67.1, on the effective mode. -/
theorem nested_blocks (m : Mach) : Stuck (underCall 1) m 39 [.enter [] 3, .write 0 1 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 1, .write 3 3 [0], .other,
      .other, .derive 2 1 .observe, .derive 4 1 .observe] (.write 2 1 [5]) (67, 1, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T07, the twin: with the same derivatives, the write of the leaf 2 through the same parameter is legal, and the leaf 1 keeps its content. -/
theorem disjoint_writes (m : Mach) : Shown (underCall 2) m 40 [.enter [] 3, .write 0 1 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 1, .write 3 3 [0], .other,
      .other, .derive 2 1 .observe, .derive 4 1 .observe, .write 2 2 [5]] fun σ => σ.st.V 1 = some 3 ∧ σ.st.V 2 = some 5 ∧ Alive σ 4 ∧ Alive σ 5 := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
