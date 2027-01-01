import Ern.ControlFlow.Defer
import Ern.Corpus.ControlFlowExit

/-!
# Control flow corpus: deferred actions (test module)

Witnesses of B2.7 and B5.6.1–3 (`specs/ERN_Control_Flow_Specification_v0.1.md`), with their positive twins.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Registration, order and filters (B2.7.1–2) -/

/-- The registration of the site `s` with the body `p` and the prepared values `prep`. -/
def later (s : Nat) (p : Plan Θ₂ WX) (errOnly : Bool := false) (prep : List (Nat × Opd) := []) :
    Plan Θ₂ WX :=
  .register { site := s, errOnly := errOnly, prep := prep, region := { id := 100 + s, region := false } } p

/-- The read of a leaf through a name. -/
abbrev look (d : Nat) (x : Option Nat := none) : Plan Θ₂ WX := act (.readV (.var d)) x

/-- `x = 1; defer read x; x = 2`, with `x` the leaf 1. -/
def lazyRead : Plan Θ₂ WX := .scope { id := 0 } <| .seq (put 1 1) <| .seq (later 0 (look 1)) (put 1 2)

/-- A deferred reference designates the binding of its site and reads its content at the use: 2, not 1
(B2.7.1). -/
theorem read_at_use :
    lazyRead.Formed [] false ∧
    (∀ m, Runs (frame 2 lazyRead) m (start 2 lazyRead) (path 2 lazyRead 60 [.none, .none, .content [2], .none, .none])) ∧
    tags (hist 2 lazyRead (path 2 lazyRead 60 [.none, .none, .content [2], .none, .none])) =
      [.write 1 [1], .write 1 [2], .read 1 [2], .exit] := by
  refine ⟨by decide, fun m => by cases m <;> decide, by decide⟩

/-- Two `defer` and one `errdefer` registered between them, in a scope with a unit left by the reason `r`. -/
def three (r : Reason) : Plan Θ₂ WX :=
  .block 9 none <| .scope (cell 0 1 10) <| .seq (later 0 (put 10 1)) <| .seq (later 1 (put 10 2) true) <|
    .seq (later 2 (put 10 3)) (.exit ⟨9, r, 0⟩ none)

/-- The registered actions run in reverse order, the `errdefer` for the reason `Error` only, in its place in the
same order; the O13 of the unit follows all of them (B2.7.2; B5.6.1–2). -/
theorem filters :
    (∀ r, (three r).Formed [] false) ∧
    (∀ m, Runs (frame 2 (three .ordinary)) m (start 2 (three .ordinary)) (whole 2 (three .ordinary) 6)) ∧
    tags (hist 2 (three .ordinary) (whole 2 (three .ordinary) 6)) =
      [.alloc 2, .write 2 [3], .write 2 [1], .free 2, .exit] ∧
    (∀ m, Runs (frame 2 (three .error)) m (start 2 (three .error)) (whole 2 (three .error) 7)) ∧
    tags (hist 2 (three .error) (whole 2 (three .error) 7)) =
      [.alloc 2, .write 2 [3], .write 2 [2], .write 2 [1], .free 2, .exit] := by
  refine ⟨fun r => by cases r <;> decide, fun m => by cases m <;> decide, by decide,
    fun m => by cases m <;> decide, by decide⟩

/-- Two sites, the first one behind a test. -/
def skipSite (b : Nat) : Plan Θ₂ WX :=
  .scope { id := 0 } <| .seq (val b 20) <|
    .seq (.cond (.var 20) (later 0 (put 1 1)) .skip) (later 1 (put 1 2))

/-- A site that is not reached registers nothing: its body never runs. In the twin it is reached (B2.7.1). -/
theorem skipped_site :
    (∀ b ∈ [0, 1], (skipSite b).Formed [] false) ∧
    (∀ m, Runs (frame 2 (skipSite 0)) m (start 2 (skipSite 0)) (whole 2 (skipSite 0) 4)) ∧
    events (hist 2 (skipSite 0) (whole 2 (skipSite 0) 4)) = [.enter 0 0, .enroll 0 1, .close 0, .start 0 1,
      .enter 1 101, .close 1, .retire 1, .finish 0 1, .retire 0] ∧
    (∀ m, Runs (frame 2 (skipSite 1)) m (start 2 (skipSite 1)) (whole 2 (skipSite 1) 5)) ∧
    tags (hist 2 (skipSite 1) (whole 2 (skipSite 1) 5)) = [.write 1 [2], .write 1 [1], .exit] := by
  refine ⟨by decide, fun m => by cases m <;> decide, by decide, fun m => by cases m <;> decide, by decide⟩

/-! ## Interruptions of an action (B2.7.2–3, B5.6.2) -/

/-- An action that joins a child, registered after another one, in a scope with a unit. -/
def waits : Plan Θ₂ WX :=
  .seq (act (.ext .spawn []) (some 21)) <| .scope (cell 0 1 10) <|
    .seq (later 0 (put 10 1)) (later 1 (act (.join (.var 21))))

/-- The schedule up to the wait, the termination of the child, and the rest. -/
def toWait : List (Nat × Obs) := path 2 waits 60 (quiet 2)
def afterChild : Config (Ctl Θ₂ WX) := reached 2 waits (toWait ++ [(1, .none)])
def resumed : List (Nat × Obs) := solo (frame 2 waits) 0 60 afterChild (quiet 5)

/-- While its child is alive, the selected action waits: the request is legal and not enabled, no action
completes and the unit is not freed. The step of the child keeps the control of the closing. Then the
join succeeds and the closing goes on from the same point: the action completes, the next one runs, the unit
is freed (B2.7.2, B5.6.2). -/
theorem waiting_action :
    (∀ m, Runs (frame 2 waits) m (start 2 waits) toWait) ∧
    events (hist 2 waits toWait) = [.enter 0 0, .create 0 3, .enroll 0 0, .enroll 0 1, .close 0,
      .start 0 1, .enter 1 101] ∧
    Pending (frame 2 waits) wExt (reached 2 waits toWait) 0 .waiting ∧
    afterChild.Q 0 = (reached 2 waits toWait).Q 0 ∧
    (∀ m, Runs (frame 2 waits) m (start 2 waits) (toWait ++ [(1, .none)] ++ resumed)) ∧
    events (hist 2 waits (toWait ++ [(1, .none)] ++ resumed)) = events (hist 2 waits toWait) ++
      [.close 1, .retire 1, .finish 0 1, .start 0 0, .enter 2 100, .close 2, .retire 2, .finish 0 0,
        .free 0 3, .retire 0] := by
  refine ⟨fun m => by cases m <;> decide, by decide, ⟨_, .core (.join 1), rfl, rfl,
    legal_of_check rfl (by decide), ?_⟩, rfl, fun m => by cases m <;> decide, by decide⟩
  show ¬ Enabled (.join 1 : Demand Θ₂) (reached 2 waits toWait).st
  decide

/-- An action that stops the program, registered after another one. -/
def stops : Plan Θ₂ WX :=
  .scope (cell 0 1 10) <| .seq (later 0 (put 10 1)) (later 1 .trap)

/-- The schedule up to the stop. -/
def toStop : List (Nat × Obs) := path 2 stops 60 (quiet 1)

/-- A defined stop in an action stops everything: the action is not complete, the other registered action does
not run, and there is no O13, although the unit is still live (B1-D01, B2.7.2, B2.8.2). -/
theorem trap_in_action (m : Mach) :
    Runs (frame 2 stops) m (start 2 stops) toStop ∧
    Step (frame 2 stops) wExt m (reached 2 stops toStop) (.trap 0) (.stopped (reached 2 stops toStop)) ∧
    events (hist 2 stops toStop) = [.enter 0 0, .create 0 2, .enroll 0 0, .enroll 0 1, .close 0, .start 0 1,
      .enter 1 101] ∧
    (reached 2 stops toStop).st.S.dead 2 = false ∧
    ∀ h s, Run (Step (frame 2 stops) wExt m) (.stopped (reached 2 stops toStop)) h s → trail 0 h = [] := by
  refine ⟨by cases m <;> decide, .trap (c := 0) (q := _) rfl trivial rfl, by decide, by decide,
    fun h s hr => stopped_trail hr⟩

/-- An action that leaves the enclosing loop, and one with its own loop. -/
def escaping : Plan Θ₂ WX :=
  .block 9 none <| .loop <| .scope { id := 0 } <| .seq (later 0 (.exit 9 none)) (.exit 9 none)
def inner : Plan Θ₂ WX :=
  .block 9 none <| .loop <| .scope { id := 0 } <|
    .seq (later 0 (.block 8 none <| .loop <| .seq (put 1 1) (.exit 8 none))) (.exit 9 none)

/-- A transfer out of a deferred body is refused by the formation; the transfer to a loop of the body itself is
formed and runs (B2.7.3; B5.6.3). The two plans differ only by the deferred body. -/
theorem no_escape :
    ¬ escaping.Formed [] false ∧ inner.Formed [] false ∧
    (∀ m, Runs (frame 2 inner) m (start 2 inner) (whole 2 inner 3)) ∧
    tags (hist 2 inner (whole 2 inner 3)) = [.write 1 [1], .exit] := by
  refine ⟨by decide, by decide, fun m => by cases m <;> decide, by decide⟩

/-! ## The immediate preparation (B2.7.1) -/

/-- `x = 1`, then the registration of an action that receives a copy of `x` and reads `x`, then `x = 2`. The
action writes the copy in the leaf 2. -/
def copied : Plan Θ₂ WX := .scope { id := 0 } <| .seq (put 1 1) <| .seq (look 1 (some 40)) <|
  .seq (later 0 (.seq (act (.write (.var 2) (.var 41))) (look 1)) false [(41, .var 40)]) (put 1 2)

/-- The prepared copy keeps the value 1 of the registration, and the deferred read gives the value 2 of the
closing (B2.7.1; B5.6.1). -/
theorem copy_and_read :
    copied.Formed [] false ∧
    (∀ m, Runs (frame 3 copied) m (start 3 copied)
      (path 3 copied 60 [.none, .content [1], .none, .none, .content [2], .none, .none])) ∧
    tags (hist 3 copied (path 3 copied 60 [.none, .content [1], .none, .none, .content [2], .none, .none])) =
      [.write 1 [1], .read 1 [1], .write 1 [2], .write 2 [1], .read 1 [2], .exit] := by
  refine ⟨by decide, fun m => by cases m <;> decide, by decide⟩

/-- A registered action, then a preparation in two steps, whose first one writes the leaf 2 and which a
transfer leaves before its end if `b` is not zero, then the registration that needs it. -/
def prepared (b : Nat) : Plan Θ₂ WX :=
  .block 9 none <| .scope { id := 0 } <| .seq (later 0 (put 1 5)) <| .seq (put 2 7) <| .seq (val b 20) <|
    .seq (.cond (.var 20) (.exit 9 none) .skip) <| .seq (val 6 40) <|
      later 1 (act (.write (.var 1) (.var 41))) false [(41, .var 40)]

/-- A preparation that escapes registers nothing for its occurrence; its first effect and the earlier
registration are kept. In the twin it completes, and the action is registered with its value (B2.7.1;
B5.6.1). -/
theorem interrupted_preparation :
    (∀ b ∈ [0, 1], (prepared b).Formed [] false) ∧
    (∀ m, Runs (frame 3 (prepared 1)) m (start 3 (prepared 1)) (whole 3 (prepared 1) 5)) ∧
    events (hist 3 (prepared 1) (whole 3 (prepared 1) 5)) = [.enter 0 0, .enroll 0 0, .close 0, .start 0 0,
      .enter 1 100, .close 1, .retire 1, .finish 0 0, .retire 0] ∧
    tags (hist 3 (prepared 1) (whole 3 (prepared 1) 5)) = [.write 2 [7], .write 1 [5], .exit] ∧
    (∀ m, Runs (frame 3 (prepared 0)) m (start 3 (prepared 0)) (whole 3 (prepared 0) 7)) ∧
    tags (hist 3 (prepared 0) (whole 3 (prepared 0) 7)) =
      [.write 2 [7], .write 1 [6], .write 1 [5], .exit] := by
  refine ⟨by decide, fun m => by cases m <;> decide, by decide, by decide,
    fun m => by cases m <;> decide, by decide⟩

/-- An `errdefer` whose preparation derives an `Observe` right on the leaf 1, then an unconditional action that
writes this leaf, in a scope left by the reason `r`. The plan designates the end of the prepared right on the
ordinary edge, before the first action (B5.6.1; B2.8.1, step 3). -/
def readied (r : Reason) : Plan Θ₂ WX :=
  .block 9 none <| .scope { id := 0, ends := [((some 9, .start), .release (.var 40))] } <|
    .seq (put 1 1) <| .seq (act (.derive (.var 1) .observe) (some 40)) <|
      .seq (later 0 (look 41) true [(41, .var 40)]) <| .seq (later 1 (put 1 2)) (.exit ⟨9, r, 0⟩ none)


/-- On the ordinary edge the completed preparation is kept in the history, its right is released as soon as the
selection rules the body out, the body never runs, and the write of the other action is legal. On the error
edge the body still needs the prepared right, no end is due before it, and the write is illegal at the
effective `Modify` right, the earlier conditions of O10 being met (S1 §67.1): it is rejected and pending,
and nothing is reordered (B2.7.1–2, B5.6.1). -/
theorem skipped_preparation :
    (∀ r, (readied r).Formed [] false) ∧
    (∀ m, Runs (frame 2 (readied .ordinary)) m (start 2 (readied .ordinary)) (whole 2 (readied .ordinary) 6)) ∧
    tags (hist 2 (readied .ordinary) (whole 2 (readied .ordinary) 6)) =
      [.write 1 [1], .derive 1, .release 2, .write 1 [2], .exit] ∧
    (∀ m, Runs (frame 2 (readied .error)) m (start 2 (readied .error)) (whole 2 (readied .error) 2)) ∧
    Heads (frame 2 (readied .error)) (stuck 2 (readied .error) 2) (.write 1 1 [2]) ∧
    (∀ l ∈ region (stuck 2 (readied .error) 2).st.S 1,
      LeafOfUsable ((stuck 2 (readied .error) 2).st.S.view 0) l) ∧
    ((stuck 2 (readied .error) 2).st.S.view 0).ExercisableAt 1 .modify ∧
    ¬ (∀ l ∈ region (stuck 2 (readied .error) 2).st.S 1,
      effective ((stuck 2 (readied .error) 2).st.S.view 0) 1 l = some .modify) ∧
    Pending (frame 2 (readied .error)) wExt (stuck 2 (readied .error) 2) 0 .reject := by
  have hn : ¬ (∀ l ∈ region (stuck 2 (readied .error) 2).st.S 1,
      effective ((stuck 2 (readied .error) 2).st.S.view 0) 1 l = some .modify) := by decide
  have hh : Heads (frame 2 (readied .error)) (stuck 2 (readied .error) 2) (.write 1 1 [2]) := by
    unfold Heads; rfl
  exact ⟨fun r => by cases r <;> decide, fun m => by cases m <;> decide, by decide,
    fun m => by cases m <;> decide, hh, by decide, by decide, hn,
    reject_of hh fun h => hn h.effectiveModify⟩

end Ern.Corpus.ControlFlow
