import Ern.Corpus.ControlFlowSource

/-!
# Control flow corpus: structured constructions (test module)

Witnesses of B2.2.1 and B2.4–B2.6 (`specs/ERN_Control_Flow_Specification_v0.1.md`) on elaborated source
constructions, with their positive twins and the refused forms.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

set_option maxRecDepth 20000

/-! ## Loops (B2.5.1) -/

/-- A loop with a test on the place 2, first set to `v`, a progression that sets it to 0, and an iteration scope
with a unit and an action. The body leaves by `break` if `b`, by `continue` if `k`, and otherwise ends normally
after one more write. -/
def outcomes (v b k : Nat) : Stmt Θ₂ :=
  .block { id := 9 } <| .seq (.decl 20 (ev (sc b))) <| .seq (.decl 21 (ev (sc k))) <| .seq (ev (wr 1 v)) <|
    .loop 0 false { id := 0 } (room 1 1 30) (.test (ev (rd 1))) .nop (ev (wr 1 0)) <|
      .seq (.defer 0 false [] (ev (wr 2 9))) <| .seq (.placeInit 31 30 { id := 5 } (sc 7)) <|
      .seq (.ite 5 (.test (ev (.name 20))) (brk 0) .nop) <|
      .seq (.ite 6 (.test (ev (.name 21))) (cont 0) .nop) (ev (wr 31 8))

/-- The four outcomes of one loop, read in its requests: a false test at once activates no iteration; the normal
end of the body and `continue` run the action, the O13 of the iteration, the progression, then the test;
`break` runs the action and the O13 without progression nor test. -/
theorem four_outcomes :
    Shows (outcomes 0 0 0) [write 2 [0], read 2 [0], exit] ∧
    Shows (outcomes 1 0 0) [write 2 [1], read 2 [1], alloc 5, write 5 [7], write 5 [8], write 4 [9], free 5,
      write 2 [0], read 2 [0], exit] ∧
    Shows (outcomes 1 0 1) [write 2 [1], read 2 [1], alloc 5, write 5 [7], write 4 [9], free 5,
      write 2 [0], read 2 [0], exit] ∧
    Shows (outcomes 1 1 0) [write 2 [1], read 2 [1], alloc 5, write 5 [7], write 4 [9], free 5, exit] := by
  decide +kernel

/-- A loop in the body of another one, each with a progression; the inner body leaves by `t`, from an iteration
with a unit. A write follows the inner loop. -/
def targets (t : Jump) : Stmt Θ₂ :=
  .seq (ev (wr 1 1)) <| .loop 1 false { id := 0 } { id := 1 } (.test (ev (rd 1))) .nop (ev (wr 1 0)) <|
    .seq (.loop 0 false { id := 2 } (room 3 1 30) .always .trap (ev (wr 2 8)) (.jump t)) (ev (wr 2 5))

/-- A `break` of the nearest loop resumes after it; a `continue` or a `break` of the outer one closes the inner
iteration and the inner loop without the inner progression nor what follows the inner loop. The outer
progression runs for the outer `continue` only. -/
theorem outer_targets :
    Shows (targets { brk := true, loop := 0 }) [write 2 [1], read 2 [1], alloc 5, free 5, write 4 [5],
      write 2 [0], read 2 [0], exit] ∧
    Shows (targets { brk := false, loop := 1 }) [write 2 [1], read 2 [1], alloc 5, free 5,
      write 2 [0], read 2 [0], exit] ∧
    Shows (targets { brk := true, loop := 1 }) [write 2 [1], read 2 [1], alloc 5, free 5, exit] := by
  decide +kernel

/-- A loop whose iteration registers the action `a`. -/
def acting (a : Stmt Θ₂) : Stmt Θ₂ :=
  .seq (ev (wr 1 1)) <| .loop 0 false { id := 0 } (room 1 1 30) (.test (ev (rd 1))) .nop (ev (wr 1 0)) <|
    .defer 0 false [] a

/-- An action that interrupts the path stops it before the O13 and the progression: a defined stop, or a rejected
request, here a read of the place 4, which is `Uninit`. With an action that completes, they follow it. -/
theorem interrupted_before_progression :
    Shows (acting (.seq (ev (wr 2 9)) .trap)) [write 2 [1], read 2 [1], alloc 5, write 4 [9]] ∧
    (∀ m, Step (progOf (acting (.seq (ev (wr 2 9)) .trap))) wExt m
      (last (acting (.seq (ev (wr 2 9)) .trap))) (.trap 0)
      (.stopped (last (acting (.seq (ev (wr 2 9)) .trap))))) ∧
    Shows (acting (ev (rd 2))) [write 2 [1], read 2 [1], alloc 5] ∧ Unread (acting (ev (rd 2))) 4 4 ∧
    Shows (acting (ev (wr 2 9))) [write 2 [1], read 2 [1], alloc 5, write 4 [9], free 5, write 2 [0],
      read 2 [0], exit] := by
  refine ⟨by decide +kernel, fun m => .trap (c := 0) (q := _) rfl trivial rfl, by decide +kernel,
    unread_of (by unfold Heads; rfl) rfl (by decide +kernel), by decide +kernel⟩

/-- A loop whose condition copies the place 2 into a unit of its own region and tests the copy. Its body reads the
copy, directly and in an action. -/
def whileHeld : Stmt Θ₂ :=
  .seq (ev (wr 1 1)) <| .loop 0 false { id := 0 } { id := 1 }
    (.held (room 2 1 50) (.bind none (wrS 50 (rd 1)) (rd 50))) .nop (ev (wr 1 0))
      (.seq (.defer 0 false [] (ev (rd 50))) (ev (wr 2 3)))

/-- The region that a condition retains for the body is closed after the last use that depends on it, an action of
the iteration here, and before the progression and the next cycle, which has its own unit; the false test
closes its own region, and activates no body (B2.4.3, B2.5.1). -/
theorem retained_region :
    Shows whileHeld [write 2 [1], alloc 5, read 2 [1], write 5 [1], read 5 [1], write 4 [3], read 5 [1],
      free 5, write 2 [0], alloc 6, read 2 [0], write 6 [0], read 6 [0], free 6, exit] := by
  decide +kernel

/-! ## Conditions (B2.4.2–3) -/

/-- A condition on the places 2 and 4, set to `v` and `w`, which selects the write of 9 in the place 2. -/
def choice (c : Test Θ₂) (v w : Nat) : Stmt Θ₂ :=
  .seq (ev (wr 1 v)) <| .seq (ev (wr 2 w)) <| .ite 3 c (ev (wr 1 9)) .nop

abbrev bothOf : Test Θ₂ := .and (.test (ev (rd 1))) (.test (ev (rd 2)))
abbrev oneOf : Test Θ₂ := .or 4 (.test (ev (rd 1))) (.test (ev (rd 2)))

/-- `&&` evaluates its second operand after a true first one only, and `||` after a false first one only
(B2.4.2). -/
theorem short_circuit :
    Shows (choice bothOf 0 1) [write 2 [0], write 4 [1], read 2 [0], exit] ∧
    Shows (choice bothOf 1 0) [write 2 [1], write 4 [0], read 2 [1], read 4 [0], exit] ∧
    Shows (choice bothOf 1 1) [write 2 [1], write 4 [1], read 2 [1], read 4 [1], write 2 [9], exit] ∧
    Shows (choice oneOf 1 0) [write 2 [1], write 4 [0], read 2 [1], write 2 [9], exit] ∧
    Shows (choice oneOf 0 1) [write 2 [0], write 4 [1], read 2 [0], read 4 [1], write 2 [9], exit] ∧
    Shows (choice oneOf 0 0) [write 2 [0], write 4 [0], read 2 [0], read 4 [0], exit] := by
  decide +kernel

/-- The evaluation of a condition that needs storage, in its region; the selected body reads through `x`. -/
def stored : Src Θ₂ := .bind none (wr 50 1) (rd 50)
def selects (c : Test Θ₂) (body : Stmt Θ₂) : Stmt Θ₂ := .ite 3 c body .nop

/-- A binding condition keeps its region during the body, whose uses, deferred ones included, need it; a
condition that is a decision only closes its region before the body, which has no name for this storage
(B2.4.3). -/
theorem binding_or_decision :
    Shows (selects (.held (room 2 1 50) stored) (use 50))
      [alloc 5, write 5 [1], read 5 [1], read 5 [1], free 5, exit] ∧
    Shows (selects (.held (room 2 1 50) stored)
      (.block { id := 6 } (.seq (.defer 0 false [] (ev (rd 50))) (ev (wr 1 3)))))
      [alloc 5, write 5 [1], read 5 [1], write 2 [3], read 5 [1], free 5, exit] ∧
    Shows (selects (.test (.leaf (room 2 1 50) stored)) (ev (wr 1 3)))
      [alloc 5, write 5 [1], read 5 [1], free 5, write 2 [3], exit] ∧
    accepted (selects (.test (.leaf (room 2 1 50) stored)) (use 50)) = false := by
  decide +kernel

/-- A binding of the place 2, then a test of this binding, in one conjunction. -/
abbrev bound (x p : Nat) : Test Θ₂ := .and (.bind { id := 6 } x (ev (rd p))) (.test (ev (.name x)))

/-- A binding is available after a disjunction only if every path that reaches it establishes it under the common
contract; the binding of one operand is not (B2.4.2). -/
theorem disjunction_binding :
    (∀ z ∈ [(1, 0, 1), (0, 6, 6)], Shows (.seq (ev (wr 1 z.1)) <| .seq (ev (wr 2 z.2.1)) <|
        .ite 3 (.orBind 4 { id := 7 } 62 60 61 (bound 60 1) (bound 61 2)) (ev (wrS 1 (.name 62))) .nop)
      ([write 2 [z.1], write 4 [z.2.1], read 2 [z.1]] ++ (if z.1 = 0 then [read 4 [z.2.1]] else []) ++
        [write 2 [z.2.2], exit])) ∧
    accepted (.ite 3 (.orBind 4 { id := 7 } 62 60 61 (bound 60 1) (.test (ev (rd 2))))
      (ev (wrS 1 (.name 62))) .nop) = false ∧
    accepted (.ite 3 (.or 4 (bound 60 1) (.test (ev (rd 2)))) (ev (wrS 1 (.name 60))) .nop) = false ∧
    accepted (.ite 3 (.or 4 (bound 60 1) (.test (ev (rd 2)))) (ev (wr 1 3)) .nop) = true := by
  decide +kernel

/-! ## Selections (B2.4.3) -/

/-- A `match` on the content of the place 2, first set to `v`: a test, then an alternative whose guard writes the
place 4 and has the value `g`, then the rest. -/
def matching (v g : Nat) : Stmt Θ₂ :=
  .block { id := 9 } <| .seq (.decl 20 (ev (sc g))) <| .seq (ev (wr 1 v)) <|
    .sel 3 { id := 2 } (.bind (some 50) (rd 1) (.name 50)) <|
      .cons (.test (ev (zero (.name 50)))) (ev (wr 2 10)) <|
      .cons (.test (ev (.bind none (wr 2 6) (.name 20)))) (ev (wrS 2 (.name 50))) <| .last (ev (wr 2 30))

/-- The discriminant is read once for all the tests, guards and bodies; the tests and guards run in order, the
effect of a guard that fails is kept, and one body runs. -/
theorem one_discriminant :
    Shows (matching 0 1) [write 2 [0], read 2 [0], write 4 [10], exit] ∧
    Shows (matching 1 1) [write 2 [1], read 2 [1], write 4 [6], write 4 [1], exit] ∧
    Shows (matching 1 0) [write 2 [1], read 2 [1], write 4 [6], write 4 [30], exit] := by
  decide +kernel

/-! ## Declarations and results (B2.2.1, B2.4.2, B2.6.2) -/

/-- A loop whose body declares the name 40, with an initializer that writes the place 2 then ends by `c`; the rest
of the body writes the place 4 and leaves. -/
def declares (c : Stmt Θ₂) : Stmt Θ₂ :=
  .loop 0 false { id := 0 } { id := 1 } .always .trap .nop <|
    .seq (.decl 40 (.seq (ev (wr 1 5)) c)) <| .seq (ev (wrS 2 (.name 40))) (brk 0)

/-- An initializer that escapes introduces no binding and keeps its earlier effect; the one that completes
introduces it (B2.2.1). -/
theorem escaping_initializer :
    Shows (declares (brk 0)) [write 2 [5], exit] ∧ everBound (past (declares (brk 0))) 40 = false ∧
    Shows (declares (ev (sc 3))) [write 2 [5], write 4 [3], exit] ∧
    everBound (past (declares (ev (sc 3)))) 40 = true := by
  decide +kernel

/-- A declaration whose initializer is a conditional, with the second alternative `e`, in a loop. -/
def valued (e : Stmt Θ₂) : Stmt Θ₂ :=
  .seq (ev (wr 1 0)) <| .loop 0 false { id := 0 } { id := 1 } .always .trap .nop <|
    .seq (.decl 40 (.ite 3 (.test (ev (rd 1))) (ev (sc 7)) e)) <| .seq (ev (wrS 2 (.name 40))) (brk 0)

/-- Every normal alternative supplies the required result; one that always leaves elsewhere owes none (B2.4.2,
B2.6.2). -/
theorem alternative_results :
    accepted (valued .nop) = false ∧
    Shows (valued (ev (sc 8))) [write 2 [0], read 2 [0], write 4 [8], exit] ∧
    Shows (valued (brk 0)) [write 2 [0], read 2 [0], exit] := by
  decide +kernel

/-- The declaration of the result of a loop with a test on the place 2, set to `v`, whose false test evaluates `e`
and whose body leaves by `t`. -/
def loopResult (v : Nat) (e t : Stmt Θ₂) : Stmt Θ₂ :=
  .block { id := 9 } <| .seq (ev (wr 1 v)) <|
    .seq (.decl 40 (.loop 0 true { id := 0 } { id := 1 } (.test (ev (rd 1))) e .nop t))
      (ev (wrS 2 (.name 40)))

/-- The false test of a loop with a result supplies it, as each `break` does; a `continue` supplies none
(B2.5.1, B2.6.2). -/
theorem loop_results :
    Shows (loopResult 1 (ev (sc 8)) (.jumpWith { brk := true, loop := 0 } (ev (sc 7))))
      [write 2 [1], read 2 [1], write 4 [7], exit] ∧
    Shows (loopResult 0 (ev (sc 8)) (.jumpWith { brk := true, loop := 0 } (ev (sc 7))))
      [write 2 [0], read 2 [0], write 4 [8], exit] ∧
    accepted (loopResult 1 .nop (.jumpWith { brk := true, loop := 0 } (ev (sc 7)))) = false ∧
    accepted (loopResult 1 (ev (sc 8)) (brk 0)) = false ∧
    accepted (loopResult 1 (ev (sc 8)) (.jumpWith { brk := false, loop := 0 } (ev (sc 7)))) = false := by
  decide +kernel

/-! ## Targets (B2.6.1; B2.7.3) -/

/-- In the loop 1, a loop 0 whose condition, or whose progression, writes the place 2 then leaves by `t`. -/
def fromTest (t : Jump) : Stmt Θ₂ :=
  .loop 1 false { id := 0 } { id := 1 } .always .trap .nop <|
    .loop 0 false { id := 2 } { id := 3 } (.test (.seq (ev (wr 1 5)) (.jump t))) .nop .nop .nop
def fromStep (t : Jump) : Stmt Θ₂ :=
  .loop 1 false { id := 0 } { id := 1 } .always .trap .nop <|
    .loop 0 false { id := 2 } { id := 3 } .always .trap (.seq (ev (wr 1 5)) (.jump t)) .nop

/-- The condition and the progression of a loop are outside its body: a transfer from them to this loop is
refused, and one to an outer loop is accepted. An absent target, or a target outside the invocation or the
deferred body, is refused; a loop of the deferred body is a target for it. -/
theorem refused_targets :
    (∀ b ∈ [true, false], accepted (fromTest { brk := b, loop := 0 }) = false ∧
      accepted (fromStep { brk := b, loop := 0 }) = false) ∧
    Shows (fromTest { brk := true, loop := 1 }) [write 2 [5], exit] ∧
    Shows (fromStep { brk := true, loop := 1 }) [write 2 [5], exit] ∧
    accepted (brk 0) = false ∧
    accepted (.loop 0 false { id := 0 } { id := 1 } .always .trap .nop
      (.seq (.defer 0 false [] (brk 0)) (brk 0))) = false ∧
    Shows (.loop 0 false { id := 0 } { id := 1 } .always .trap .nop
      (.seq (.defer 0 false [] (.loop 2 false { id := 2 } { id := 3 } .always .trap .nop
        (.seq (ev (wr 1 5)) (brk 2)))) (brk 0))) [write 2 [5], exit] := by
  decide +kernel

end Ern.Corpus.ControlFlow
