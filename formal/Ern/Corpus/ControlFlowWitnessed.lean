import Ern.Corpus.ControlFlowLaunched
import Ern.Corpus.ControlFlowSequenced

/-!
# Control flow corpus: witnesses on the terms of a composition, and on what a loan and a destination rely on (test module)

* `false_invariant`, `narrow_tolerance`: the terms of an accepted program, with a common invariant that does not hold at the start, or with a contract that tolerates none of the steps of the others (B7.1);
* `copy_formed`, `copy_runs`: an operand by copy (B7.3);
* `freed_loan`: a borrower that ends the storage of a loan (S1 §70; B7.1);
* `usable_leaf`, `fields_apart`: a place has a leaf; the anchors of a value and those of its parts (S1 §42, §44);
* `interposed_origin`, `deliveries`: the owner of the origin of a yielded right moves; the destination of a call (B8.2.2).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Launched

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The terms of a composition (B7.1) -/

/-- **A common invariant that is false at the start** (B7.1): the program of `launch_accepted` is accepted with no such invariant, whatever the derivations are: the terms are not taken for granted, the start has to establish them. -/
theorem false_invariant (m : Mach) (D : Roster → Dom Θf Empty) : ¬ SafeConcurrent { concert (Φ := []) terms with inv := fun _ _ => False } D (Ext.empty Θf) m program := fun hS => by
  have H : Strolled program m [(0, .did (.enter [] 2))] fun σ => OptP (σ.Q 0) (fun q => q.phase = .entry) False := roamed [(0, 1, 0)] (by decide +kernel)
  obtain ⟨h, σ, hr, -, hq⟩ := H
  cases e : σ.Q 0 with
  | none => rw [e] at hq; exact hq
  | some q => rw [e] at hq; obtain ⟨_, hJ⟩ := concurrent_common hS hr e (by rw [show q.phase = _ from hq]; trivial); exact hJ

/-- The transition of a context is one of this context. -/
theorem acts_as (P : Program Θf Empty) (c : Nat) (o : Obs) (σ : Config (Ctl Θf Empty)) : (advance P c o σ).1.ctx = c := by
  unfold advance
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact (by assumption : Empty).elim
      · split
        · rename_i h; exact h.1.symm
        · rfl

/-- The same terms, where the contract of the task tolerates no change. -/
def strict : Concert Θf Empty := { concert (Φ := []) terms with tasks := fun f => ((concert (Φ := []) terms).tasks f).map fun K => { K with takes := fun _ _ _ _ s s' => s' = s } }

/-- **A guarantee that the other contract does not tolerate** (B7.1): the entry writes its own place while the task lives. The contract that tolerates the steps of the entry is accepted (`launch_accepted`); the strict one is not, with any derivations: the inclusion of each guarantee in the tolerance of the others is an obligation. -/
theorem narrow_tolerance (m : Mach) (D : Roster → Dom Θf Empty) : ¬ SafeConcurrent strict D (Ext.empty Θf) m program := fun hS => by
  have H : Strolled program m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [3] [])]
      fun σ => Ready program .typed 0 .none σ ∧ σ.st.S.Live 1 ∧ (advance program 0 .none σ).2.st.V 1 ≠ σ.st.V 1 := by
    refine roamed [(0, 23, 0)] ?_
    decide +kernel
  obtain ⟨h, σ, hr, -, h₁, h₂, h₃⟩ := H
  have hs := advance_step (ready_any h₁ m)
  obtain ⟨ρ, -, hst, ht⟩ := concurrent_tolerated hS hr hs
  rcases ht 1 (by rw [acts_as]; decide) h₂ with e | ⟨-, -, -, -, ht, -⟩
  · exact h₃ (by rw [e])
  · obtain ⟨u, K, hu, -, hK, -⟩ := hst 1 (by decide) (by rw [live_iff_life.1 h₂]; nofun)
    unfold Concert.Takes at ht
    rw [ite_eq_right (by decide)] at ht
    have ht := ht u K hu hK.task
    obtain ⟨K₀, -, rfl⟩ := Option.map_eq_some_iff.1 hK.task
    have e : (advance program 0 .none σ).2.st = σ.st := ht
    exact h₃ (by rw [e])

end Ern.Corpus.ControlFlow.Launched

namespace Ern.Corpus.ControlFlow.Copied

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## An operand passed by copy (B7.3, row `CopyValue`) -/

/-- `keep(copy v)`: `let z = v`. -/
def keep : Func Θf Empty where
  name := 25
  sig := { params := [⟨.copy, leaf⟩] }
  schema := { params := [11], locals := [(12, leaf)] }
  body := .seq (once (.readV (.var 11)) (some 31)) (once (.write (.var 12) (.var 31)))

/-- The launch of `keep(x)`: the evaluation of the operand reads `x` and prepares the copy in the place 1. -/
def launching : Launch Θf Empty where
  site := { fn := .code 25, site := 1, args := [{ param := 0, eval := .seq (once (.readV (.var 1)) (some 30)) (once (.write (.var 2) (.var 30))), opd := .var 2, held := 20, taken := 21 }] }
  task := 22

/-- `let mut x = 5; let k = launch keep(x); x = 6; join k; x`. -/
def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0), (2, .desig 1 1)]
  entry := chained [once (.write (.var 1) (datum 5)), launching.plan keep.sig, once (.write (.var 1) (datum 6)), once (.join (.var 22)), once (.readV (.var 1)) (some 41)]
  funs := [keep]

/-- The launch is formed, and an operand by copy takes no reservation: there is nothing to replace. -/
theorem copy_formed : launching.Formed keep.sig ∧ launching.site.replaced keep.sig = [] := by decide

/-- **An operand by copy** (B7.3, row `CopyValue`; B7.5): the evaluation of the operand reads `x` and writes what it has read in a place of its own; the C5 moves this prepared value, so that no right is duplicated. The creator writes 6 in `x` while the task lives; the task keeps the 5 that it has received, and `x` is read again. The graph is in order. -/
theorem copy_runs (m : Mach) : Realized (reference _) program m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.read 0 0)), (0, .did (.write 1 1 [5])), (0, .launch 1 [] [(1, 1)]), (0, .did (.write 0 0 [6])), (1, .did (.write 2 2 [0])), (1, .did (.read 3 3)), (1, .did (.write 4 4 [5])), (1, .finish),
      (0, .join 1), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [6]) ∧ σ.st.V 4 = none := by
  refine charted (init_of rfl fun _ => rfl) [(0, 21, 0), (1, 12, 0), (0, 5, 0)] ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Copied

namespace Ern.Corpus.ControlFlow.Scripts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles

/-! ## A place and its leaves -/

/-- **A usable place has a leaf** (S1 §12, §42), in each state that satisfies the inherited invariants: there is no usable holder without any leaf, so that a covering of a holder is never empty (B7.2.1). A derivative can cover no leaf: that is another matter (`empty_kept`). -/
theorem usable_leaf {S : SC} (hk : KInvCA S) {q : Nat} (hq : S.flat.Usable q) : ∃ l, l ∈ region S q := exists_mem_footprint hk.1.1.2 _ q (Nat.lt_succ_self _) hq.lt

/-- V is the place 0, with the fields `f` and `g`, the places 1 and 2; Y is the place 3. The creator keeps `Modify` on `f`, the authority 2; the context 1 has `Modify` on `g`, the authority 3, and an observation of Y, the authority 4, to which it attaches `g`. -/
def fielded : List Move := [(0, .bootEnter [] [cell, (some 0, 0), (some 0, 0), cell], .none), (0, .write 0 0 [5, 6], .none), (0, .write 1 3 [8], .none), (0, .derive 0 1 .modify, .none), (0, .derive 0 2 .modify, .none), (0, .derive 1 3 .observe, .none), (0, .launch [3, 4] [] [], .none), (1, .depend 3 2 4, .none)]

/-- **Two fields of one value** (S1 §42, §44; B7.2.5): the anchor that the other context has attached is in `D` at `g` only. The field `f`, on which the creator has kept its right, has none, and can be written; but the anchors of the value V are those of its parts, and those of `g` are among them, although `D` is empty at V. -/
theorem fields_apart : Told fielded (fun h st => (st.S.D 0 = [] ∧ st.S.D 1 = [] ∧ st.S.D 2 = [4]) ∧ (depsOf st.S.flat 0 = [4] ∧ depsOf st.S.flat 1 = []) ∧ HasRight (st.S.view 0) .modify 1 ∧ ¬ HasRight (st.S.view 0) .modify 0 ∧ Available 1 h st 4) :=
  told (by decide +kernel)

/-! ## A borrower that ends the storage (S1 §70; B7.1) -/

/-- The creator owns H, the place 1, by its local; it keeps the derivative 2 on it, and yields 3, which comes from 2. -/
def freeing : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .write 1 1 [6], .none), (0, .derive 1 1 .modify, .none), (0, .derive 2 1 .modify, .none), (0, .launch [3] [] [], .none)]

/-- What a creator can rely on, if the contract of the task gives it: its derivative 2 stays active, and H usable. -/
def Preserves (s s' : Shared) : Prop := (s.S.flat.Active 2 → s'.S.flat.Active 2) ∧ (s.S.flat.Usable 1 → s'.S.flat.Usable 1)

instance (s s' : Shared) : Decidable (Preserves s s') := by unfold Preserves; infer_instance

/-- **An O13 by the borrower** (S1 §70; B7.1; B7.2.5): the kernel admits it, by the right that has been yielded; it ends H, and with it the derivative that the creator has kept: no O3 of it is legal any more. A task whose guarantee is `Preserves` cannot make it; a contract that permits it has to declare it, and its creator cannot plan any end nor any use of H then. The task that writes and
ends keeps `Preserves` at each step, and the creator ends its derivative. -/
theorem freed_loan : Told (freeing ++ [(1, .free 1 3, .none)]) (fun h st => OptP h.getLast? (fun y => y.pre.S.flat.Active 2 ∧ ¬ Preserves y.pre y.post) False ∧ ¬ ReleasePre (st.S.view 0) 2 ∧ ¬ HasRight (st.S.view 0) .observe 1) ∧
    Told (freeing ++ [(1, .write 3 1 [7], .none), (1, .finish, .none), (0, .join 1, .none)]) (fun h st => (∀ y ∈ h.drop 7, Preserves y.pre y.post) ∧ ReleasePre (st.S.view 0) 2 ∧ HasRight (st.S.view 0) .modify 1) :=
  ⟨told (by decide +kernel), told (by decide +kernel)⟩

/-! ## The origin and the owner; the destination (B8.2.2) -/

/-- X owns H: the places 0 and 1. The caller keeps `u`, the authority 2, on H, and yields `r`, the authority 3, which comes from it, and `m`, the authority 4, on X. The local of the called frame is the place 2. -/
def between₂ (l : List Move) : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .write 1 1 [6], .none), (0, .derive 1 1 .modify, .none), (0, .derive 2 1 .modify, .none), (0, .derive 0 0 .modify, .none), (0, .enter [3, 4] [cell], .none)] ++ l

/-- **An interposed origin** (B8.2.2): the called frame moves X, the owner of H, in its own local. No other context lives, so that R1-M has nothing to say, and the O4 is legal; but the O7 is refused: the right `u` of the caller would have no storage any more. If X comes back before the exit, or if it has not moved, the exit is legal, and what has been written through `r` is read again. -/
theorem interposed_origin : Played (between₂ []) (fun st => ExitPreC Θf.ks.toK st.S 0 ∧ Unlent st.S 0 0) ∧ Played (between₂ [(0, .transfer 4 0 5 2, .none)]) (fun st => st.S.flat.Active 2 ∧ ¬ ExitPreC Θf.ks.toK st.S 0) ∧
    Played (between₂ [(0, .transfer 4 0 5 2, .none), (0, .transfer 5 2 4 0, .none), (0, .exit, .none)]) (fun st => HasRight (st.S.view 0) .modify 1) ∧ Played (between₂ [(0, .write 3 1 [7], .none), (0, .exit, .none), (0, .readV 2 1, .content [7])]) (fun _ => True) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- D and Y are the places 0 and 1; D has no content. The called frame has `r`, the authority 2, on D, an observation of Y, the authority 3, and a prepared value 9 in its local, the place 2. -/
def answering (l : List Move) : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .modify, .none), (0, .derive 1 1 .observe, .none), (0, .enter [2, 3] [cell], .none), (0, .write 4 2 [9], .none)] ++ l

/-- The operation exercises the authority `r`, or designates it. -/
def usesR : Demand Θf → Bool
  | .depend a _ x => a == 2 || x == 2
  | .transfer a _ b _ => a == 2 || b == 2
  | .write a _ _ | .readV a _ => a == 2
  | _ => false

/-- **The delivery of a result** (B4.6.2; B8.2.2): `r` is the provider of the destination of the last O4, and of nothing else; the frame ends, and the caller reads 9. An O5 on D before the delivery is legal too, although D has no content yet, and its anchor goes to the owner of Y at the exit; but it exercises `r` before the delivery: that is what the discipline of the destination refuses, and not the
kernel. -/
theorem deliveries : Played (answering [(0, .transfer 4 2 2 0, .none), (0, .exit, .none), (0, .readV 0 0, .content [9])]) (fun _ => True) ∧ ((answering [(0, .transfer 4 2 2 0, .none), (0, .exit, .none), (0, .readV 0 0, .content [9])]).filter fun x => usesR x.2.1).length = 1 ∧
    Played (answering [(0, .depend 2 0 3, .none), (0, .transfer 4 2 2 0, .none), (0, .exit, .none), (0, .readV 0 0, .content [9])]) (fun st => st.S.D 0 = [1]) ∧ ((answering [(0, .depend 2 0 3, .none), (0, .transfer 4 2 2 0, .none), (0, .exit, .none), (0, .readV 0 0, .content [9])]).filter fun x => usesR x.2.1).length = 2 :=
  ⟨played (by decide +kernel), by decide, played (by decide +kernel), by decide⟩

end Ern.Corpus.ControlFlow.Scripts
