import Ern.Corpus.ControlFlowSource

/-!
# Control flow corpus: cases of part X on structured constructions (test module)

The parts of CF-T05, CF-T06, CF-T48, B-06 and B-07 (`specs/ERN_Control_Flow_Specification_v0.1.md`, part X) that the
represented constructions express, each with its positive twin, on the programs of
`ControlFlowSource`. The acceptance verdicts of these cases belong to the judgment of B3 and are not
stated here.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

set_option maxRecDepth 20000

/-! ## CF-T05: `continue` skips a reinitialization -/

/-- A place of the block around a loop, `x`, is read by the test and ended by O12 in each cycle. The body leaves by
`continue`, after `c`, before the reinitialization. -/
def skips (c : Stmt Θ₂) : Stmt Θ₂ :=
  .block (room 9 1 45) <| .seq (.placeInit 46 45 { id := 8 } (sc 1)) <|
    .loop 0 false { id := 0 } { id := 1 } (.test (ev (rd 46))) .nop .nop <|
      .seq (ev (fin 46)) <| .seq (.ite 5 (.test (ev (sc 1))) (.seq c (cont 0)) .nop) (ev (wr 46 0))

/-- The test of the next cycle reads the place that `continue` has left `Uninit`: this is the first condition that
fails. With a reinitialization on this path, the cycle completes. -/
theorem t05 :
    Shows (skips .nop) [alloc 5, write 5 [1], read 5 [1], endV 5] ∧ Unread (skips .nop) 5 5 ∧
    Shows (skips (ev (wr 46 0))) [alloc 5, write 5 [1], read 5 [1], endV 5, write 5 [0], read 5 [0], free 5,
      exit] := by
  exact ⟨by decide +kernel, unread_of (by unfold Heads; rfl) rfl (by decide +kernel), by decide +kernel⟩

/-- The order theorem applies to the rejected prefix, with its premises proved: the pending read is, after the O12,
an occurrence of the source, and an earlier request has the same kind. -/
theorem t05_order (m : Mach) :
    pendingItem 0 (.running (last (skips .nop))) = [.head (some 70) (.readV (.var (nameVar 46)))] ∧
    ∃ ds A o, Does [0, 1, 2] (skips .nop) ds A o ∧
      Reads (emitted 0 (past (skips .nop)) ++ pendingItem 0 (.running (last (skips .nop)))) ds := by
  obtain ⟨t, ht⟩ : ∃ t, (skips .nop).elab (X := WX) [] none [0, 1, 2] = some t :=
    Option.isSome_iff_exists.1 (by decide +kernel)
  have hp : planOfStmt (skips .nop) = t.1 := by rw [planOfStmt, ht]; rfl
  have hr : Runs (progOf (skips .nop)) m (startOf (skips .nop)) (sched (skips .nop)) :=
    t05.1.2.1 m (by cases m <;> simp)
  obtain ⟨hl, -⟩ := start_inv 5 (by decide) (planOfStmt (skips .nop)) m
  exact ⟨rfl, (structured_order (wExt_lawful m) ht (runs_run hr) hl
    (frame_start _ m 5 (by decide)).2 trivial (by rw [hp]) rfl).2⟩

/-! ## CF-T06: an O12 before a selected deferred read -/

/-- A unit part, initialized, read by a deferred action, and ended either by the body, or by the plan after this
action. -/
def endsEarly (early : Bool) : Stmt Θ₂ :=
  .block (room 9 1 45 (if early then [] else [((.fall, .after 0), .endV (.var (nameVar 46)))])) <|
    .seq (.placeInit 46 45 { id := 8 } (sc 7)) <| .seq (.defer 0 false [] (ev (rd 46))) <|
      if early then ev (fin 46) else .nop

/-- The O12 of an apparent last use leaves the place `Uninit` for the selected action, whose read is rejected;
designated after the action, it is legal and the closing completes. -/
theorem t06 :
    Shows (endsEarly true) [alloc 5, write 5 [7], endV 5] ∧ Unread (endsEarly true) 5 5 ∧
    events (past (endsEarly true)) = [.enter 0 9, .create 0 5, .enter 1 8, .close 1, .retire 1, .enroll 0 0,
      .enter 2 70, .close 2, .retire 2, .close 0, .start 0 0, .enter 3 0, .enter 4 70] ∧
    Shows (endsEarly false) [alloc 5, write 5 [7], read 5 [7], endV 5, free 5, exit] := by
  exact ⟨by decide +kernel, unread_of (by unfold Heads; rfl) rfl (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

/-! ## CF-T48: a frame place reused in a loop -/

/-- Two cycles that write the place 4 of the frame, derive an `Observe` right on it, and end it by O12 at the end
of the iteration, after the ends `es`. The unit part 46 and the place 2 count the cycles. -/
def reuses (es : List EndOp) : Stmt Θ₂ :=
  .block (room 9 1 45) <| .seq (.placeInit 46 45 { id := 8 } (sc 1)) <| .seq (ev (wr 1 1)) <|
    .loop 0 false { id := 0 }
      { id := 1, ends := (es ++ [EndOp.endV (.var (nameVar 2))]).map fun e => ((.fall, .last), e) }
      (.test (ev (rd 1))) .nop (.seq (ev (wrS 1 (rd 46))) (ev (wr 46 0))) <|
      .seq (ev (wr 2 7)) (.decl 40 (ev (.op (.derive .observe) (.cons 0 (.name 2) .nil))))

/-- The active derived right blocks the O12, at its first condition that fails, the exercisable `Modify` right
(S1 §69.1): nothing resets the place, and the next cycle is not reached. With an O3 before it, the O12 resets
the place, and the next cycle writes it again. -/
theorem t48 :
    Shows (reuses []) [alloc 5, write 5 [1], write 2 [1], read 2 [1], write 4 [7], derive 4] ∧
    Heads (progOf (reuses [])) (last (reuses [])) (.endV 4) ∧
    (last (reuses [])).st.S.flat.Usable 4 ∧ ¬ HasRight ((last (reuses [])).st.S.view 0) .modify 4 ∧
    Pending (progOf (reuses [])) wExt (last (reuses [])) 0 .reject ∧ (last (reuses [])).st.S.I 4 = .init ∧
    Shows (reuses [.release (.var (nameVar 40))]) [alloc 5, write 5 [1], write 2 [1], read 2 [1], write 4 [7],
      derive 4, release 6, endV 4, read 5 [1], write 2 [1], write 5 [0], read 2 [1], write 4 [7], derive 4,
      release 7, endV 4, read 5 [0], write 2 [0], write 5 [0], read 2 [0], free 5, exit] := by
  have hn : ¬ HasRight ((last (reuses [])).st.S.view 0) .modify 4 := by decide +kernel
  have hh : Heads (progOf (reuses [])) (last (reuses [])) (.endV 4) := by unfold Heads; rfl
  exact ⟨by decide +kernel, hh, by decide +kernel, hn, reject_of hh fun h => hn h.right, by decide +kernel,
    by decide +kernel⟩

/-! ## B-06: the paths of a pre-test loop -/

/-- A value with the parts `a` and `b`, of which only `a` is initialized before a loop with a test on the place 2, set
to `v`, an iteration unit and a progression. The body leaves by `break` once `b` is written, if `k`, and by
`continue` otherwise. A false test evaluates `e`. The part `b` is read after the loop. -/
def twoParts (v k : Nat) (e : Stmt Θ₂) : Stmt Θ₂ :=
  .block { id := 9, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), [(none, 0), (some 0, 0), (some 0, 0)],
      [(45, 1), (47, 2)]⟩ } <|
    .seq (.placeInit 46 45 { id := 8 } (sc 3)) <| .seq (.place 48 47) <| .seq (ev (wr 1 v)) <|
    .seq (.loop 0 false { id := 0 } (room 1 3 30) (.test (ev (rd 1))) e (ev (wr 1 0)) <|
      .ite 5 (.test (ev (sc k))) (.seq (ev (wr 48 5)) (brk 0)) (cont 0)) (use 48)

/-- A false test at once, and a `continue` followed by a false test, leave `b` uninitialized, and its read is
rejected; `break` after the write of `b` gives it its content, whatever the other paths do. The iteration
is closed before the progression on `continue`, and there is no progression on `break`. A write of `b` on the
false test makes both incomplete exits complete. -/
theorem b06 :
    Shows (twoParts 0 0 .nop) [alloc 5, write 6 [3], write 2 [0], read 2 [0]] ∧
    Unread (twoParts 0 0 .nop) 5 7 ∧
    Shows (twoParts 1 0 .nop) [alloc 5, write 6 [3], write 2 [1], read 2 [1], alloc 8, free 8, write 2 [0],
      read 2 [0]] ∧
    Unread (twoParts 1 0 .nop) 5 7 ∧
    Shows (twoParts 1 1 .nop) [alloc 5, write 6 [3], write 2 [1], read 2 [1], alloc 8, write 7 [5], free 8,
      read 7 [5], free 5, exit] ∧
    Shows (twoParts 0 0 (ev (wr 48 6))) [alloc 5, write 6 [3], write 2 [0], read 2 [0], write 7 [6],
      read 7 [6], free 5, exit] ∧
    Shows (twoParts 1 0 (ev (wr 48 6))) [alloc 5, write 6 [3], write 2 [1], read 2 [1], alloc 8, free 8,
      write 2 [0], read 2 [0], write 7 [6], read 7 [6], free 5, exit] := by
  exact ⟨by decide +kernel, unread_of (by unfold Heads; rfl) rfl (by decide +kernel), by decide +kernel,
    unread_of (by unfold Heads; rfl) rfl (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## B-07: reads before a divergence, and stops before a join point -/

/-- The place 4, initialized on one alternative of a test on the place 2, set to `v`; the other alternative is
`c`. It is read after the join point. -/
def joins (v : Nat) (c : Stmt Θ₂) : Stmt Θ₂ :=
  .seq (ev (wr 1 v)) <| .seq (.ite 3 (.test (ev (rd 1))) (ev (wr 2 5)) c) (use 2)

/-- An alternative that resumes at the join point without initialization makes the read rejected; one that stops the
program before it does not reach the read, and nothing follows the stop. -/
theorem b07_join :
    Shows (joins 1 .nop) [write 2 [1], read 2 [1], write 4 [5], read 4 [5], exit] ∧
    Shows (joins 0 .nop) [write 2 [0], read 2 [0]] ∧ Unread (joins 0 .nop) 4 4 ∧
    Shows (joins 0 .trap) [write 2 [0], read 2 [0]] ∧
    (∀ m, Step (progOf (joins 0 .trap)) wExt m (last (joins 0 .trap)) (.trap 0)
      (.stopped (last (joins 0 .trap)))) ∧
    ∀ m h s, Run (Step (progOf (joins 0 .trap)) wExt m) (.stopped (last (joins 0 .trap))) h s →
      trail 0 h = [] := by
  exact ⟨by decide +kernel, by decide +kernel, unread_of (by unfold Heads; rfl) rfl (by decide +kernel),
    by decide +kernel, fun m => .trap (c := 0) (q := _) rfl trivial rfl, fun m h s hr => stopped_trail hr⟩

/-- The local steps of a control. -/
def tauIter : Nat → Ctl Θ₂ WX → Option (Ctl Θ₂ WX)
  | 0, q => some q
  | n + 1, q => (tauIter n q).bind tauStep

/-- A control whose local steps come back, after `k + 1` steps, to a control of the family `B`, for each control of
this family, makes its context diverge without any request (B1.2; B2.5.1). -/
theorem diverges_of {P : Program Θ₂ WX} {m : Mach} {B : Ctl Θ₂ WX → Prop} {k : Nat}
    (hB : ∀ q, B q → ∃ q', tauIter (k + 1) q = some q' ∧ B q') {σ₀ : Config (Ctl Θ₂ WX)} {q₀ : Ctl Θ₂ WX}
    (h₀ : σ₀.Q 0 = some q₀) (hq₀ : B q₀) :
    ∃ σ a, (sem P wExt m).Diverges σ a ∧ σ 0 = σ₀ ∧ ∀ n, a n = .tau 0 := by
  let next : Config (Ctl Θ₂ WX) → Config (Ctl Θ₂ WX) := fun σ =>
    σ.next 0 ⟨(σ.Q 0).bind tauStep, none⟩ σ.st
  let σ : Nat → Config (Ctl Θ₂ WX) := fun n => Nat.rec σ₀ (fun _ => next) n
  have some_of : ∀ {i j : Nat} {q q' : Ctl Θ₂ WX}, tauIter j q = some q' → i ≤ j →
      ∃ r, tauIter i q = some r := by
    intro i j
    induction j with
    | zero => intro q q' h hi; cases Nat.le_zero.1 hi; exact ⟨_, h⟩
    | succ j ih =>
      intro q q' h hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 h
        exact ih hr (Nat.le_of_lt_succ hi)
      · exact ⟨_, h⟩
  have hq : ∀ n, ∃ q, (σ n).Q 0 = some q ∧ ∃ b j, B b ∧ j ≤ k ∧ tauIter j b = some q := by
    intro n
    induction n with
    | zero => exact ⟨q₀, h₀, q₀, 0, hq₀, Nat.zero_le _, rfl⟩
    | succ n ih =>
      obtain ⟨q, h, b, j, hb, hj, ht⟩ := ih
      obtain ⟨b', hb', hB'⟩ := hB b hb
      obtain ⟨r, hr⟩ := some_of hb' (Nat.succ_le_succ hj)
      have hs : tauStep q = some r := by
        have : (tauIter j b).bind tauStep = some r := hr
        rwa [ht] at this
      refine ⟨r, ?_, ?_⟩
      · show (next (σ n)).Q 0 = some r
        simp [next, h, hs, Config.next, CtlChange.apply, setAt]
      · rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact ⟨b, j + 1, hb, hj, hr⟩
        · rw [hb'] at hr; cases hr
          exact ⟨b', 0, hB', Nat.zero_le _, rfl⟩
  refine ⟨σ, fun _ => .tau 0, fun n => ?_, rfl, fun _ => rfl⟩
  obtain ⟨q, h, b, j, hb, hj, ht⟩ := hq n
  obtain ⟨b', hb', -⟩ := hB b hb
  obtain ⟨r, hr⟩ := some_of hb' (Nat.succ_le_succ hj)
  have hs : tauStep q = some r := by
    have : (tauIter j b).bind tauStep = some r := hr
    rwa [ht] at this
  have : σ (n + 1) = (σ n).next 0 ⟨some r, none⟩ (σ n).st := by
    show next (σ n) = _
    simp [next, h, hs]
  rw [this]
  exact .tau h hs

/-- A read of the place 4, then a loop that does nothing and has no end. -/
def idle : Stmt Θ₂ := .seq (use 2) (.loop 0 false { id := 0 } { id := 1 } .always .trap .nop .nop)

/-- One cycle of its plan. -/
def idleCycle : Plan Θ₂ WX :=
  .seq (.block (continueAt 0) none (.seq (.scope ((⟨1, none, []⟩ : Layout).decl (continueAt 0) false [])
    (.seq .skip (.exit (fallTo (continueAt 0)) none)))
      (.seq .trap (.exit (fallTo (breakAt 0)) (some (.var res)))))) .skip

/-- The read before the infinite loop is rejected if the place is `Uninit`: the loop is not reached. In the twin the
read is performed, and from the first cycle the context runs without end and without any request: only
these prefixes count, and nothing after the loop is reached. -/
theorem b07_divergence :
    Shows idle [] ∧ Unread idle 4 4 ∧
    accepted (.seq (ev (wr 2 5)) idle) = true ∧
    ∀ m, Runs (progOf (.seq (ev (wr 2 5)) idle)) m (startOf (.seq (ev (wr 2 5)) idle))
        (sched (.seq (ev (wr 2 5)) idle) 37) ∧
      tags (trace (progOf (.seq (ev (wr 2 5)) idle)) (startOf (.seq (ev (wr 2 5)) idle))
        (sched (.seq (ev (wr 2 5)) idle) 37)) = [write 4 [5], read 4 [5]] ∧
      ∃ σ a, (sem (progOf (.seq (ev (wr 2 5)) idle)) wExt m).Diverges σ a ∧
        σ 0 = after (progOf (.seq (ev (wr 2 5)) idle)) (startOf (.seq (ev (wr 2 5)) idle))
          (sched (.seq (ev (wr 2 5)) idle) 37) ∧ ∀ n, a n = .tau 0 := by
  refine ⟨by decide +kernel, unread_of (by unfold Heads; rfl) rfl (by decide +kernel), by decide +kernel,
    fun m => ⟨by cases m <;> decide +kernel, by decide +kernel, ?_⟩⟩
  refine diverges_of (k := 13) (B := fun q => ∃ env pay K n, q = ⟨.entry, env, pay, .run idleCycle,
    .loop idleCycle :: K, n⟩) ?_ (q₀ := _) rfl ⟨_, _, _, _, rfl⟩
  rintro _ ⟨env, pay, K, n, rfl⟩
  exact ⟨_, rfl, _, _, K, n + 1, rfl⟩

end Ern.Corpus.ControlFlow
