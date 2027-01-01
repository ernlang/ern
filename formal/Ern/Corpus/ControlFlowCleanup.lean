import Ern.Corpus.ControlFlowKernelRows
import Ern.Corpus.ControlFlowUnordered

/-!
# Control flow corpus: the actions of an error and those of each end, beside a reader (test module)

The row HC-09 of C.1 (S1 §43, §62, §66, §67; S2 C7, C8, C44–C47; B3.5.5; B5.6.1; B7.11–12). A scope has an observation `e` of `x`; a task `d` reads `x`. An action of the error reads through `e`, and an action of each end modifies `x`.

* `refused_ordinary`, `refused_error`: the modification is registered last, so it runs first. On the normal end, `e` has ended before the closing, and the reader alone prevents the modification; on the error, `e` prevents it too, since its selected use comes later, even once the reader has given its right back;
* `unordered_return`: the reader gives its right back and is not observed: the modification is legal, and nothing orders the read of the task before it;
* `awaited`: with the modification registered first, then the read of the error, then the observation of the task, the closing starts with this observation. While the task lives it is a legal request that waits, for as long as the task takes; the supports are still there;
* `settled_ordinary`, `settled_error`: then both ends run, with every pair in order. On the normal end the action of the error is skipped, and its body makes no request.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Cleanup

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-- `look(p)`: `read *p`; then `end p`, if `b`. -/
def looks (b : Bool) : Func Θf Empty where
  name := 41
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := series ([once (.readV (.var 10)) (some 12)] ++ if b then [once (.release (.var 10))] else [])

/-- The launch of the reader on `x`, whose identity is bound to 22. -/
def reading₄₁ : Launch Θf Empty := { site := { fn := .code 41, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }] }, task := 22 }

/-- The modification of `x`, the read of `x` through `e` on an error, and the observation of the reader. -/
def modifies : Plan Θf Empty := .register { site := 1, region := { id := 11 } } (once (.write (.var 1) (datum 9)))
def reports : Plan Θf Empty := .register { site := 2, errOnly := true, region := { id := 12 } } (series [once (.readV (.var 30)) (some 31), once (.release (.var 30))])
def awaits₄₁ : Plan Θf Empty := .register { site := 3, region := { id := 13 } } (once (.join (.var 22)))

/-- The scope: `e` observes `x`; then the actions, and the edge: an error, or the normal end, where `e` ends first. -/
def around (l : List (Plan Θf Empty)) (err : Bool) : Plan Θf Empty := .block 7 none (.scope { id := 1, names := [30] } (series ([once (.derive (.var 1) .observe) (some 30)] ++ l ++ [if err then .exit ⟨7, .error, 0⟩ none else once (.release (.var 30))])))

def cleaning (b : Bool) (l : List (Plan Θf Empty)) (err : Bool) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0)]
  entry := series [once (.write (.var 1) (datum 5)), reading₄₁.plan (looks b).sig, around l err]
  funs := [looks b]

def bad (b err : Bool) := cleaning b [reports, modifies] err
def good (err : Bool) := cleaning false [modifies, reports, awaits₄₁] err

/-- The write that the entry asks for, if any. -/
def writing? (P : Program Θf Empty) (σ : Config (Ctl Θf Empty)) : Option (Nat × Nat × List Nat) := match (σ.Q 0).bind (request P) with
  | some (.core (.write a p vs)) => some (a, p, vs)
  | _ => none

/-- The entry asks to observe the end of this context. -/
def joining? (P : Program Θf Empty) (σ : Config (Ctl Θf Empty)) : Option Nat := match (σ.Q 0).bind (request P) with
  | some (.core (.join d)) => some d
  | _ => none

theorem writing_asked {P : Program Θf Empty} {σ : Config (Ctl Θf Empty)} {a p : Nat} {vs : List Nat} (h : writing? P σ = some (a, p, vs)) (hn : ¬ Write3Pre (σ.st.S.view 0) a (region σ.st.S p)) : ∃ q, σ.Q 0 = some q ∧ request P q = some (.core (.write a p vs)) ∧ ¬ Legal 0 (.write a p vs : Demand Θf) σ.st := by
  unfold writing? at h
  split at h
  · rename_i e
    cases h
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨q, hq, hr, fun hl => hn hl.1⟩
  · cases h

/-- What the entry has done up to the actions. -/
def opening₄₁ : List (Nat × Stride) := [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [1] [])]

/-- **HC-09, on the normal end** (S1 §43, §67; S2 C45): `e` has ended, and the entry asks for the modification while the reader has its observation: the request is illegal, and `e` has no part in it. -/
theorem refused_ordinary (m : Mach) : ∃ h σ, Run (Step (bad false false) (Ext.empty Θf) m) (.running (bad false false).init) h (.running σ) ∧ (¬ σ.st.S.flat.Active 3 ∧ cap σ.st.S σ.st.L.reg 1 0 = some .observe) ∧ ∃ q, σ.Q 0 = some q ∧ request (bad false false) q = some (.core (.write 0 0 [9])) ∧ ¬ Legal 0 (.write 0 0 [9] : Demand Θf) σ.st := by
  have H : Strolled (bad false false) m (opening₄₁ ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.release 3))]) fun σ => (¬ σ.st.S.flat.Active 3 ∧ cap σ.st.S σ.st.L.reg 1 0 = some .observe) ∧ writing? (bad false false) σ = some (0, 0, [9]) ∧ ¬ Write3Pre (σ.st.S.view 0) 0 (region σ.st.S 0) := roamed [(0, 33, 0)] (by decide +kernel)
  obtain ⟨h, σ, hr, -, h₁, h₂, h₃⟩ := H
  exact ⟨h, σ, hr, h₁, writing_asked h₂ h₃⟩

/-- **HC-09, on the error** (B5.6.1): the reader has given its right back, and `e` is still active, since the action of the error reads through it later. The modification that comes first is illegal for this reason alone. -/
theorem refused_error (m : Mach) : ∃ h σ, Run (Step (bad true true) (Ext.empty Θf) m) (.running (bad true true).init) h (.running σ) ∧ (σ.st.S.flat.Active 3 ∧ cap σ.st.S σ.st.L.reg 1 0 = none) ∧ ∃ q, σ.Q 0 = some q ∧ request (bad true true) q = some (.core (.write 0 0 [9])) ∧ ¬ Legal 0 (.write 0 0 [9] : Demand Θf) σ.st := by
  have H : Strolled (bad true true) m (opening₄₁ ++ [(0, .did (.derive 0 0 .observe)), (1, .did (.write 2 1 [0])), (1, .did (.read 1 0)), (1, .did (.release 1))]) fun σ => (σ.st.S.flat.Active 3 ∧ cap σ.st.S σ.st.L.reg 1 0 = none) ∧ writing? (bad true true) σ = some (0, 0, [9]) ∧ ¬ Write3Pre (σ.st.S.view 0) 0 (region σ.st.S 0) := roamed [(0, 33, 0), (1, 11, 0)] (by decide +kernel)
  obtain ⟨h, σ, hr, -, h₁, h₂, h₃⟩ := H
  exact ⟨h, σ, hr, h₁, writing_asked h₂ h₃⟩

/-- What the reader does, up to its end. -/
def read₄₁ : List (Nat × Stride) := [(1, .did (.write 2 1 [0])), (1, .did (.read 1 0))]

/-- **HC-09, a right that comes back without an order** (S1 §62; S2 C33, C44–C46): the reader ends its right by O3, and the modification is legal. Nothing orders the read of the task, nor the end of its right, before this write: the pair is a race. -/
theorem unordered_return (m : Mach) : Wandered (reference _) (bad true false) m (opening₄₁ ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.release 3))] ++ read₄₁ ++ [(1, .did (.release 1)), (0, .did (.write 0 0 [9])), (0, .did .exit)]) 40 43 true := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 33, 0), (1, 10, 0), (0, 8, 0)] ?_ ?_ <;> decide +kernel

/-- **HC-09, the observation first** (S2 C8; B7.11–12; B1.3): with the three actions in the other order, the closing starts by asking for the end of the reader, on both edges. This is legal and waits while it lives; on the error `e` is still there for its action. No step of the reader is needed for the state to stay so. -/
theorem awaited (m : Mach) (err : Bool) : Strolled (good err) m (opening₄₁ ++ [(0, .did (.derive 0 0 .observe))] ++ if err then [] else [(0, .did (.release 3))]) fun σ => joining? (good err) σ = some 1 ∧ (JoinLegal σ.st.S 0 1 ∧ ¬ JoinEnabled σ.st.S 1) ∧ (σ.st.S.flat.Active 3 ↔ err = true) := by
  cases err <;> exact roamed [(0, 36, 0)] (by decide +kernel)

/-- **HC-09, the normal end** (B5.6.1; S2 C46): `e` has ended, the reader is observed, the action of the error is skipped, and `x` is modified. Each loss and each pair in conflict is in order. -/
theorem settled_ordinary (m : Mach) : Realized (reference _) (good false) m (opening₄₁ ++ [(0, .did (.derive 0 0 .observe)), (0, .did (.release 3))] ++ read₄₁ ++ [(1, .finish), (0, .join 1), (0, .did (.write 0 0 [9])), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 36, 0), (1, 9, 0), (0, 15, 0)] ?_ ?_ <;> decide +kernel

/-- **HC-09, the error**: the reader is observed; the action of the error reads through `e`, and ends it; then `x` is modified. -/
theorem settled_error (m : Mach) : Realized (reference _) (good true) m (opening₄₁ ++ [(0, .did (.derive 0 0 .observe))] ++ read₄₁ ++ [(1, .finish), (0, .join 1), (0, .did (.read 3 0)), (0, .did (.release 3)), (0, .did (.write 0 0 [9])), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 36, 0), (1, 9, 0), (0, 25, 0)] ?_ ?_ <;> decide +kernel

/-! ## A unit without a value (B5-T11) -/

/-- A scope with a unit, the place 2, that an error leaves; the unit is written before, if `b`. -/
def blank (b : Bool) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0), (2, .desig 1 1)]
  entry := series [once (.write (.var 1) (datum 0)), .block 9 none (.scope { id := 1, unit := some ⟨.var 1, .var 2, leaf, [(60, 0)]⟩ } (series [if b then once (.write (.var 60) (datum 4)) else .skip, .exit ⟨9, .error, 0⟩ none])), once (.readV (.var 1)) (some 40)]
  funs := []

/-- **B5-T11** (B5.6.2; S1 §70): the O13 of a unit does not ask for a value: the unit that the error leaves before any write ends as the other one does. A unit of size zero has no representation: each unit here has a leaf. -/
theorem blank_unit (m : Mach) : Strolled (blank false) m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [0])), (0, .did (.open 1)), (0, .did (.free 2)), (0, .did (.read 0 0)), (0, .did .exit)] (fun σ => standing σ = some (.completed, [0], 0)) ∧
    Strolled (blank true) m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [0])), (0, .did (.open 1)), (0, .did (.write 2 2 [4])), (0, .did (.free 2)), (0, .did (.read 0 0)), (0, .did .exit)] (fun σ => standing σ = some (.completed, [0], 0)) := by
  constructor
  · exact roamed [(0, 19, 0)] (by decide +kernel)
  · exact roamed [(0, 20, 0)] (by decide +kernel)

end Ern.Corpus.ControlFlow.Cleanup
