import Ern.ControlFlow.EvalMachine
import Ern.ControlFlow.Exec
import Ern.ControlFlow.Status

/-!
# Ordered evaluation

Exploratory formalization of the design text of the evaluation model, section B1.5 (P23, P24).
The design text is not normative; the frozen specifications prevail.

* `seqList`: the composition of a list of programs from left to right; `nary`: an n-ary
  operation, its operands then its request.
* `track`, `attrib`: the attribution of the steps of a context to the operands of one activation
  of a list. It reads the depth of the continuation of the context and counts the operands
  completed; it does not decode the operand from the control state, which an enclosing loop may
  bring back.
* `attrib_order`: in a trace, every step attributed to an operand precedes every step attributed
  to a later operand; `opAttrib_order`: the same among the operation steps.
* `attributed_run`: the attribution is that of the program: before a step attributed to the
  operand `i`, the context is about to run the operands from the `i`-th, or its continuation is
  that of the operand `i` above the rest of the list.
* `exit_step`: the activation ends by a trap, by a transfer of control that leaves the list, or
  by the completion of the list; the step that ends it is not an operation step and keeps the
  state; `attrib_none`: no later step is attributed to an operand.
* `erun_det`: at a fixed schedule and fixed observations, the trace and the configuration
  reached are determined.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Lists of operands (B1.5, P23) -/

/-- **Ordered evaluation** (B1.5, P23): the composition of a list of programs from left to
right. -/
def seqList : List (Prog I) → Prog I
  | [] => .skip
  | p :: ps => .seq p (seqList ps)

/-- An n-ary operation (B1.5, P23): its operands from left to right, then its request. -/
def nary (ps : List (Prog I)) (req : Env → ReqOf I .plain) (w : Env → Nat) (x : Option Nat)
    (h : Handler I) : Prog I :=
  .seq (seqList ps) (.op req w x h)

/-! ## The continuation of a context across one step (B1.3.8) -/

/-- A control step keeps the trap flag; it keeps the continuation, pushes one element on it or
pops one. -/
theorem ctlStep_kont (th : Thread I) :
    th.ctlStep.trapped = th.trapped ∧
      (th.ctlStep.kont = th.kont ∨ (∃ f, th.ctlStep.kont = f :: th.kont) ∨
        ∃ f, th.kont = f :: th.ctlStep.kont) := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> simp [Thread.ctlStep]
  | ret =>
    cases k with
    | nil => simp [Thread.ctlStep]
    | cons x k => cases x <;> simp [Thread.ctlStep]
  | xfer t =>
    cases k with
    | nil => simp [Thread.ctlStep]
    | cons x k =>
      cases x with
      | loop b => cases t <;> simp [Thread.ctlStep]
      | block n => simp only [Thread.ctlStep]; split <;> simp
      | _ => simp [Thread.ctlStep]

/-- A control step under the continuation of a sequence: the continuation is kept or grows, or
the completion of the first part starts the second, or a transfer of control leaves the
sequence. -/
theorem ctlStep_seq_top {th : Thread I} {q : Prog I} {k : List (Kont I)}
    (h : th.kont = .seq q :: k) :
    th.ctlStep.kont = th.kont ∨ (∃ f, th.ctlStep.kont = f :: th.kont) ∨
      (th.focus = .ret ∧ th.ctlStep = ⟨.run q, k, th.env, th.trapped⟩) ∨
      ∃ t, th.focus = .xfer t ∧ th.ctlStep = ⟨.xfer t, k, th.env, th.trapped⟩ := by
  obtain ⟨f, k', env, tr⟩ := th
  obtain rfl : k' = .seq q :: k := h
  cases f with
  | run p => cases p <;> simp [Thread.ctlStep]
  | ret => simp [Thread.ctlStep]
  | xfer t => simp [Thread.ctlStep]

/-- A successful step keeps the trap flag; it keeps the continuation, pushes one element on it or
pops one. -/
theorem resStep_kont (th : Thread I) (res : Res) :
    (th.resStep res).trapped = th.trapped ∧
      ((th.resStep res).kont = th.kont ∨ (∃ f, (th.resStep res).kont = f :: th.kont) ∨
        ∃ f, th.kont = f :: (th.resStep res).kont) := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> simp [Thread.resStep]
  | ret =>
    cases k with
    | nil => simp [Thread.resStep]
    | cons x k => cases x <;> simp [Thread.resStep]
  | xfer t =>
    cases k with
    | nil => simp [Thread.resStep]
    | cons x k => cases x <;> simp [Thread.resStep]

/-- A successful step under the continuation of a sequence keeps the continuation or pushes one
element on it. -/
theorem resStep_seq_top {th : Thread I} {q : Prog I} {k : List (Kont I)} (res : Res)
    (h : th.kont = .seq q :: k) :
    (th.resStep res).kont = th.kont ∨ ∃ f, (th.resStep res).kont = f :: th.kont := by
  obtain ⟨f, k', env, tr⟩ := th
  obtain rfl : k' = .seq q :: k := h
  cases f with
  | run p => cases p <;> simp [Thread.resStep]
  | ret => simp [Thread.resStep]
  | xfer t => simp [Thread.resStep]

variable {P : RealParams I} {R : ResultFn I}

/-- The control state of the stepping context after a step, when the step gives its identity to
no created context: a control step, a successful step or a failure step of its control state. A
step that is not an operation step keeps the state of the interface. -/
theorem estep_own {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I}
    (hst : EStep P R cfg l cfg') (hth : cfg.thr l.ctx = some th)
    (hfresh : ∀ (r : I.Req) (o : I.Obs r) (w : Nat), l = .op l.ctx r o w →
      I.kind r = .create → I.newCtx cfg.st ≠ l.ctx) :
    (th.head = .ctl ∧ ¬ l.IsOp ∧ cfg'.thr l.ctx = some th.ctlStep) ∨
      ((∃ r h, th.head = .req r h) ∧ l.IsOp ∧ ∃ res, cfg'.thr l.ctx = some (th.resStep res)) ∨
      ((∃ r h, th.head = .req r h) ∧ ¬ l.IsOp ∧ ∃ h, cfg'.thr l.ctx = some (th.failStep h)) := by
  cases hst with
  | @ctl _ c th₁ hth₁ hh e =>
    obtain rfl := Option.some.inj (hth₁.symm.trans hth)
    subst e
    exact .inl ⟨hh, fun h => h, getT_setT_self hth⟩
  | @op _ c th₁ r h o st' w hth₁ hh hs hav hw e =>
    obtain rfl := Option.some.inj (hth₁.symm.trans hth)
    subst e
    refine .inr (.inl ⟨⟨r, h, hh⟩, trivial, R r c o cfg.st st', ?_⟩)
    show getT c ((th₁.child.map fun u => (I.newCtx cfg.st, u)).toList ++
      setT c (th₁.resStep (R r c o cfg.st st')) cfg.threads) = _
    cases hc : th₁.child with
    | none => exact getT_setT_self hth
    | some u =>
      have hne : I.newCtx cfg.st ≠ c :=
        hfresh r o w rfl (child_kind hh (by rw [hc]; exact fun h => by cases h))
      simp only [Option.map_some, Option.toList_some, List.singleton_append, getT, hne,
        ↓reduceIte]
      exact getT_setT_self hth
  | @fail _ c th₁ r h o hth₁ hh hf e =>
    obtain rfl := Option.some.inj (hth₁.symm.trans hth)
    subst e
    exact .inr (.inr ⟨⟨r, some h, hh⟩, fun h => h, h, getT_setT_self hth⟩)

/-! ## Attribution of the steps to the operands (B1.5, P23) -/

/-- The position of a context after one of its steps, in an activation of a list entered with a
continuation of length `n`, when it was at the operand `i`:

* it has trapped: the activation has ended;
* its continuation is longer than `n`: it is still at the operand `i`;
* its continuation has the length `n` and it runs a program: the operand `i` has completed, and
  it is at the operand `i + 1`;
* otherwise the activation has ended: the list has completed, or a transfer of control has left
  it. -/
def track (n i : Nat) (th : Thread I) : Option Nat :=
  if th.trapped = true then none
  else if n < th.kont.length then some i
  else if th.kont.length = n then
    match th.focus with
    | .run _ => some (i + 1)
    | _ => none
  else none

/-- The position of the context `c` after the step `x` of a trace, from the position `m`: a
step of another context keeps it. -/
def nextPos (c n : Nat) (m : Option Nat) (x : StepLabel I × Config I) : Option Nat :=
  if x.1.ctx = c then m.bind fun i => (x.2.thr c).bind (track n i) else m

/-- **The attribution of the steps of a trace to the operands of one activation** (B1.5, P23),
for the context `c`, a continuation on entry of length `n` and the position `m` before the
trace: `some i` for a step of `c` at the operand `i`, `none` for a step of another context or a
step of `c` after the end of the activation. -/
def attrib (c n : Nat) : Option Nat → List (StepLabel I × Config I) → List (Option Nat)
  | _, [] => []
  | m, x :: tr => (if x.1.ctx = c then m else none) :: attrib c n (nextPos c n m x) tr

theorem track_ge {n i j : Nat} {th : Thread I} (h : track n i th = some j) : i ≤ j := by
  unfold track at h
  split at h
  · cases h
  · split at h
    · cases h
      exact Nat.le_refl _
    · split at h
      · split at h
        · cases h
          exact Nat.le_succ _
        · cases h
      · cases h

/-- A position is reached from a position that is not later; the end of the activation is
final. -/
theorem nextPos_some {c n j : Nat} {m : Option Nat} {x : StepLabel I × Config I}
    (h : nextPos c n m x = some j) : ∃ i, m = some i ∧ i ≤ j := by
  unfold nextPos at h
  split at h
  · cases m with
    | none => cases h
    | some i =>
      cases ht : x.2.thr c with
      | none => simp [ht] at h
      | some th =>
        simp only [Option.bind_some, ht] at h
        exact ⟨i, rfl, track_ge h⟩
  · exact ⟨j, h, Nat.le_refl _⟩

/-- A step attributed to an operand is attributed to an operand that is not before the
position. -/
theorem attrib_ge {c n : Nat} : ∀ (tr : List (StepLabel I × Config I)) (m : Option Nat)
    (a : Option Nat), a ∈ attrib c n m tr → ∀ j, a = some j → ∃ i, m = some i ∧ i ≤ j
  | [], _, _, h, _, _ => by cases h
  | x :: tr, m, a, h, j, e => by
    rcases List.mem_cons.1 h with h | h
    · subst e
      split at h
      · exact ⟨j, h.symm, Nat.le_refl _⟩
      · cases h
    · obtain ⟨i', hi', hle⟩ := attrib_ge tr _ a h j e
      obtain ⟨i, hi, hle'⟩ := nextPos_some hi'
      exact ⟨i, hi, Nat.le_trans hle' hle⟩

/-- **B1.5, P24**: after the end of the activation, no step is attributed to an operand. -/
theorem attrib_none {c n : Nat} (tr : List (StepLabel I × Config I)) :
    ∀ a ∈ attrib c n none tr, a = none := by
  intro a ha
  cases a with
  | none => rfl
  | some j =>
    obtain ⟨i, hi, -⟩ := attrib_ge tr none (some j) ha j rfl
    cases hi

/-- The attribution of a trace is ordered: the operand of a step is not after the operand of a
later step. -/
theorem attrib_sorted {c n : Nat} : ∀ (tr : List (StepLabel I × Config I)) (m : Option Nat),
    (attrib c n m tr).Pairwise fun a b => ∀ i j, a = some i → b = some j → i ≤ j
  | [], _ => List.Pairwise.nil
  | x :: tr, m => by
    refine List.Pairwise.cons (fun b hb i j hi hj => ?_) (attrib_sorted tr _)
    obtain ⟨i', hi', hle⟩ := attrib_ge tr _ b hb j hj
    obtain ⟨i'', hi'', hle'⟩ := nextPos_some hi'
    split at hi
    · rw [hi''] at hi
      cases hi
      exact Nat.le_trans hle' hle
    · cases hi

/-- In an ordered list of attributions, an earlier operand has an earlier index. -/
theorem order_of_sorted {l : List (Option Nat)}
    (h : l.Pairwise fun a b => ∀ i j, a = some i → b = some j → i ≤ j) {a b i j : Nat}
    (ha : l[a]? = some (some i)) (hb : l[b]? = some (some j)) (hij : i < j) : a < b := by
  refine Nat.lt_of_not_le fun hba => ?_
  rcases Nat.lt_or_eq_of_le hba with hlt | rfl
  · obtain ⟨hb', eb⟩ := List.getElem?_eq_some_iff.1 hb
    obtain ⟨ha', ea⟩ := List.getElem?_eq_some_iff.1 ha
    have := List.pairwise_iff_getElem.1 h b a hb' ha' hlt j i eb ea
    exact absurd (Nat.lt_of_lt_of_le hij this) (Nat.lt_irrefl _)
  · rw [ha] at hb
    cases hb
    exact Nat.lt_irrefl _ hij

/-- **Order of the operands in the trace** (B1.5, P23). In the trace of an activation of a list,
every step attributed to an operand precedes every step attributed to a later operand. -/
theorem attrib_order {c n a b i j : Nat} {m : Option Nat} {tr : List (StepLabel I × Config I)}
    (ha : (attrib c n m tr)[a]? = some (some i)) (hb : (attrib c n m tr)[b]? = some (some j))
    (hij : i < j) : a < b :=
  order_of_sorted (attrib_sorted tr m) ha hb hij

/-- The attribution of the operation steps of a trace, in their order: the attribution `attrib`
without the entries of the steps that are not operation steps. -/
def opAttrib (c n : Nat) : Option Nat → List (StepLabel I × Config I) → List (Option Nat)
  | _, [] => []
  | m, x :: tr =>
    match x.1 with
    | .op _ _ _ _ => (if x.1.ctx = c then m else none) :: opAttrib c n (nextPos c n m x) tr
    | _ => opAttrib c n (nextPos c n m x) tr

theorem opAttrib_sublist {c n : Nat} : ∀ (tr : List (StepLabel I × Config I))
    (m : Option Nat), (opAttrib c n m tr).Sublist (attrib c n m tr)
  | [], _ => List.Sublist.slnil
  | (.op _ _ _ _, _) :: tr, _ => (opAttrib_sublist tr _).cons_cons _
  | (.ctl _, _) :: tr, _ => (opAttrib_sublist tr _).cons _
  | (.fail _ _ _, _) :: tr, _ => (opAttrib_sublist tr _).cons _

/-- **Order of the operands among the operation steps** (B1.5, P23): every operation step
attributed to an operand precedes every operation step attributed to a later operand. -/
theorem opAttrib_order {c n a b i j : Nat} {m : Option Nat}
    {tr : List (StepLabel I × Config I)} (ha : (opAttrib c n m tr)[a]? = some (some i))
    (hb : (opAttrib c n m tr)[b]? = some (some j)) (hij : i < j) : a < b :=
  order_of_sorted ((attrib_sorted tr m).sublist (opAttrib_sublist tr m)) ha hb hij

/-! ## The attribution is that of the program (B1.5, P23, P24) -/

/-- What the position `i` says of the control state of the context, in the activation of
`seqList ps` entered with the continuation `k₀`: it is about to run the operands from the
`i`-th, or it has not trapped and its continuation is a continuation of the operand `i` above
the rest of the list and `k₀`. -/
def AtPos (ps : List (Prog I)) (k₀ : List (Kont I)) (i : Nat) (th : Thread I) : Prop :=
  (∃ env, th = ⟨.run (seqList (ps.drop i)), k₀, env, false⟩) ∨
    (i < ps.length ∧ th.trapped = false ∧
      ∃ k, th.kont = k ++ .seq (seqList (ps.drop (i + 1))) :: k₀)

/-- How an activation ends at the operand `i`: the context has trapped, a transfer of control
has left the list, or the list has completed. -/
def Exit (ps : List (Prog I)) (k₀ : List (Kont I)) (i : Nat) (th : Thread I) : Prop :=
  th.trapped = true ∨ (∃ t env, th = ⟨.xfer t, k₀, env, false⟩) ∨
    ∃ env, th = ⟨.ret, k₀, env, false⟩ ∧ ps.length ≤ i

/-- The context on entry is at the position 0. -/
theorem atPos_entry (ps : List (Prog I)) (k₀ : List (Kont I)) (env : Env) :
    AtPos ps k₀ 0 ⟨.run (seqList ps), k₀, env, false⟩ :=
  .inl ⟨env, rfl⟩

theorem track_above {n i : Nat} {th : Thread I} (ht : th.trapped = false)
    (hl : n < th.kont.length) : track n i th = some i := by
  simp [track, ht, hl]

/-- The control state stays above the rest of the list. -/
theorem atPos_above {ps : List (Prog I)} {k₀ : List (Kont I)} {i : Nat} {th : Thread I}
    (hi : i < ps.length) (ht : th.trapped = false) {k : List (Kont I)}
    (hk : th.kont = k ++ .seq (seqList (ps.drop (i + 1))) :: k₀) :
    track k₀.length i th = some i ∧ AtPos ps k₀ i th :=
  ⟨track_above ht (by rw [hk]; simp; omega), .inr ⟨hi, ht, k, hk⟩⟩

/-- A control step from the position `i` leads to the position `i`, to the position `i + 1`, or
ends the activation. -/
theorem atPos_ctl {ps : List (Prog I)} {k₀ : List (Kont I)} {i : Nat} {th : Thread I}
    (hat : AtPos ps k₀ i th) :
    (∃ j, track k₀.length i th.ctlStep = some j ∧ AtPos ps k₀ j th.ctlStep) ∨
      (track k₀.length i th.ctlStep = none ∧ Exit ps k₀ i th.ctlStep) := by
  rcases hat with ⟨env, rfl⟩ | ⟨hi, ht, k, hk⟩
  · cases hd : ps.drop i with
    | nil =>
      refine .inr ⟨by simp [seqList, Thread.ctlStep, track], .inr (.inr ⟨env, ?_, ?_⟩)⟩
      · simp [seqList, Thread.ctlStep]
      · exact List.drop_eq_nil_iff.1 hd
    | cons p rest =>
      have hlt : i < ps.length := by
        refine Nat.lt_of_not_le fun h => ?_
        rw [List.drop_eq_nil_iff.2 h] at hd
        cases hd
      have hrest : ps.drop (i + 1) = rest := by
        have := congrArg (List.drop 1) hd
        simpa using this
      refine .inl ⟨i, ?_⟩
      exact atPos_above (k := []) hlt (by simp [seqList, Thread.ctlStep])
        (by simp [seqList, Thread.ctlStep, hrest])
  · have htr : th.ctlStep.trapped = false := (ctlStep_kont th).1.trans ht
    cases k with
    | nil =>
      rcases ctlStep_seq_top hk with h | ⟨f, h⟩ | ⟨-, h⟩ | ⟨t, -, h⟩
      · exact .inl ⟨i, atPos_above (k := []) hi htr (h.trans hk)⟩
      · exact .inl ⟨i, atPos_above (k := [f]) hi htr (by rw [h, hk]; rfl)⟩
      · refine .inl ⟨i + 1, ?_, .inl ⟨th.env, by rw [h, ht]⟩⟩
        rw [h, ht]
        simp [track]
      · refine .inr ⟨?_, .inr (.inl ⟨t, th.env, by rw [h, ht]⟩)⟩
        rw [h, ht]
        simp [track]
    | cons f k₁ =>
      rcases (ctlStep_kont th).2 with h | ⟨g, h⟩ | ⟨g, h⟩
      · exact .inl ⟨i, atPos_above (k := f :: k₁) hi htr (h.trans hk)⟩
      · exact .inl ⟨i, atPos_above (k := g :: f :: k₁) hi htr (by rw [h, hk]; rfl)⟩
      · refine .inl ⟨i, atPos_above (k := k₁) hi htr ?_⟩
        rw [hk] at h
        exact (List.cons.inj h).2.symm

/-- The head of a context about to run a list of operands is a control step. -/
theorem head_seqList (qs : List (Prog I)) (k : List (Kont I)) (env : Env) :
    (⟨.run (seqList qs), k, env, false⟩ : Thread I).head = .ctl := by
  cases qs <;> rfl

/-- A successful step from the position `i` stays at the position `i`. -/
theorem atPos_res {ps : List (Prog I)} {k₀ : List (Kont I)} {i : Nat} {th : Thread I}
    (hat : AtPos ps k₀ i th) {r : I.Req} {h : Option (Handler I)} (hh : th.head = .req r h)
    (res : Res) :
    track k₀.length i (th.resStep res) = some i ∧ AtPos ps k₀ i (th.resStep res) := by
  rcases hat with ⟨env, rfl⟩ | ⟨hi, ht, k, hk⟩
  · rw [head_seqList] at hh
    cases hh
  · have htr : (th.resStep res).trapped = false := (resStep_kont th res).1.trans ht
    cases k with
    | nil =>
      rcases resStep_seq_top res hk with h | ⟨f, h⟩
      · exact atPos_above (k := []) hi htr (h.trans hk)
      · exact atPos_above (k := [f]) hi htr (by rw [h, hk]; rfl)
    | cons f k₁ =>
      rcases (resStep_kont th res).2 with h | ⟨g, h⟩ | ⟨g, h⟩
      · exact atPos_above (k := f :: k₁) hi htr (h.trans hk)
      · exact atPos_above (k := g :: f :: k₁) hi htr (by rw [h, hk]; rfl)
      · refine atPos_above (k := k₁) hi htr ?_
        rw [hk] at h
        exact (List.cons.inj h).2.symm

/-- A failure step from the position `i` stays at the position `i`, or the context traps. -/
theorem atPos_fail {ps : List (Prog I)} {k₀ : List (Kont I)} {i : Nat} {th : Thread I}
    (hat : AtPos ps k₀ i th) {r : I.Req} {h' : Option (Handler I)} (hh : th.head = .req r h')
    (h : Handler I) :
    (track k₀.length i (th.failStep h) = some i ∧ AtPos ps k₀ i (th.failStep h)) ∨
      (track k₀.length i (th.failStep h) = none ∧ (th.failStep h).trapped = true) := by
  rcases hat with ⟨env, rfl⟩ | ⟨hi, ht, k, hk⟩
  · rw [head_seqList] at hh
    cases hh
  · cases h with
    | cont p => exact .inl (atPos_above (k := k) hi ht hk)
    | trap => exact .inr ⟨by simp [track, Thread.failStep], rfl⟩

/-- **A step of the context from the position `i`** (B1.5, P23, P24), when the step gives its
identity to no created context: the context is then at the position `i` or `i + 1`, or the
activation has ended, by a step that is not an operation step. -/
theorem pos_step {ps : List (Prog I)} {k₀ : List (Kont I)} {i : Nat} {cfg cfg' : Config I}
    {l : StepLabel I} {th : Thread I} (hst : EStep P R cfg l cfg')
    (hth : cfg.thr l.ctx = some th) (hat : AtPos ps k₀ i th)
    (hfresh : ∀ (r : I.Req) (o : I.Obs r) (w : Nat), l = .op l.ctx r o w →
      I.kind r = .create → I.newCtx cfg.st ≠ l.ctx) :
    ∃ th', cfg'.thr l.ctx = some th' ∧
      ((∃ j, track k₀.length i th' = some j ∧ AtPos ps k₀ j th') ∨
        (track k₀.length i th' = none ∧ ¬ l.IsOp ∧ Exit ps k₀ i th')) := by
  rcases estep_own hst hth hfresh with ⟨-, hno, h⟩ | ⟨⟨r, hd, hh⟩, -, res, h⟩ |
    ⟨⟨r, hd, hh⟩, hno, hf, h⟩
  · refine ⟨_, h, ?_⟩
    rcases atPos_ctl hat with hj | ⟨hn, he⟩
    · exact .inl hj
    · exact .inr ⟨hn, hno, he⟩
  · exact ⟨_, h, .inl ⟨i, atPos_res hat hh res⟩⟩
  · refine ⟨_, h, ?_⟩
    rcases atPos_fail hat hh hf with hj | ⟨hn, ht⟩
    · exact .inl ⟨i, hj⟩
    · exact .inr ⟨hn, hno, .inl ht⟩

/-- No operation step of kind `create` of a run from the state `s` gives the identity `c` to
the context it creates. -/
def NoReuse (c : Nat) : I.State → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | s, x :: tr =>
    (∀ (d : Nat) (r : I.Req) (o : I.Obs r) (w : Nat), x.1 = .op d r o w → I.kind r = .create →
      I.newCtx s ≠ c) ∧ NoReuse c x.2.st tr

/-- **The attribution is that of the program** (B1.5, P23, P24), along a trace from the
configuration `cfg` and the position `m`. For each step of the context `c` attributed to the
operand `i`: before the step the context is at the position `i` (`AtPos`); and if the step ends
the activation, it is not an operation step, it keeps the state of the interface, hence the
effects of the earlier steps, and the context has trapped, has left the list by a transfer of
control, or has completed the list (`Exit`). -/
def Attributed (ps : List (Prog I)) (k₀ : List (Kont I)) (c : Nat) :
    Option Nat → Config I → List (StepLabel I × Config I) → Prop
  | _, _, [] => True
  | m, cfg, x :: tr =>
    (x.1.ctx = c → ∀ i, m = some i →
      (∃ th, cfg.thr c = some th ∧ AtPos ps k₀ i th) ∧
      (nextPos c k₀.length m x = none →
        ¬ x.1.IsOp ∧ x.2.st = cfg.st ∧ ∃ th', x.2.thr c = some th' ∧ Exit ps k₀ i th')) ∧
      Attributed ps k₀ c (nextPos c k₀.length m x) x.2 tr

/-- **Correction of the attribution** (B1.5, P23, P24). Along every run in which no created
context takes the identity of `c`, from a configuration where `c` is at the position `m`, the
attribution is that of the program. -/
theorem attributed_run {ps : List (Prog I)} {k₀ : List (Kont I)} {c : Nat} {pol : TrapPolicy}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)}
    (hrun : ERun P R pol cfg tr cfg') :
    ∀ {m : Option Nat}, (∀ i, m = some i → ∃ th, cfg.thr c = some th ∧ AtPos ps k₀ i th) →
      NoReuse c cfg.st tr → Attributed ps k₀ c m cfg tr := by
  induction hrun with
  | nil => exact fun _ _ => trivial
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    intro m hm hnr
    by_cases hl : l.ctx = c
    · subst hl
      refine ⟨fun _ i hi => ?_, ih (fun j hj => ?_) hnr.2⟩
      · obtain ⟨th, hth, hat⟩ := hm i hi
        refine ⟨⟨th, hth, hat⟩, fun hnone => ?_⟩
        obtain ⟨th', hth', hj | ⟨-, hno, hex⟩⟩ :=
          pos_step hst.2 hth hat fun r o w e => hnr.1 _ r o w e
        · obtain ⟨j, hj, -⟩ := hj
          simp [nextPos, hi, hth', hj] at hnone
        · exact ⟨hno, estep_ctl_state hst.2 hno, th', hth', hex⟩
      · obtain ⟨i, hi, -⟩ := nextPos_some hj
        obtain ⟨th, hth, hat⟩ := hm i hi
        obtain ⟨th', hth', h | ⟨hn, -, -⟩⟩ :=
          pos_step hst.2 hth hat fun r o w e => hnr.1 _ r o w e
        · obtain ⟨j', hj', hat'⟩ := h
          have : nextPos l.ctx k₀.length m (l, cfg₁) = some j' := by
            simp [nextPos, hi, hth', hj']
          rw [this] at hj
          cases hj
          exact ⟨th', hth', hat'⟩
        · simp [nextPos, hi, hth', hn] at hj
    · refine ⟨fun h => absurd h hl, ih (fun j hj => ?_) hnr.2⟩
      have hm' : nextPos c k₀.length m (l, cfg₁) = m := by simp [nextPos, hl]
      rw [hm'] at hj
      obtain ⟨th, hth, hat⟩ := hm j hj
      exact ⟨th, (estep_other hst.2 (fun h => hl h.symm)
        fun d r o w e hk => hnr.1 d r o w e hk).trans hth, hat⟩

/-! ## Determinism at a fixed schedule and fixed observations (B1.1.7) -/

/-- A trace follows a list of moves: each step is a step of the context of its move, and the
observation of the step, if it concerns a request, is the one the move supplies for this
request. The request is not fixed by the moves. -/
def Follows : List (Move I) → List (StepLabel I × Config I) → Prop
  | [], [] => True
  | m :: ms, x :: tr =>
    x.1.ctx = m.ctx ∧ (∀ (r : I.Req) (o : I.Obs r), x.1.reqObs = some ⟨r, o⟩ → o = m.pick r) ∧
      Follows ms tr
  | _, _ => False

/-- **B1.1.7; B1.5, P23**: at a fixed schedule and fixed observations, the trace and the
configuration reached are determined, when the successful step of the interface is functional.
It rests on `estep_same_req` and `estep_det`. -/
theorem erun_det (hf : I.StepFunctional) {pol : TrapPolicy} {cfg cfg₁ : Config I}
    {tr₁ : List (StepLabel I × Config I)} (h₁ : ERun P R pol cfg tr₁ cfg₁) :
    ∀ {ms : List (Move I)} {tr₂ : List (StepLabel I × Config I)} {cfg₂ : Config I},
      ERun P R pol cfg tr₂ cfg₂ → Follows ms tr₁ → Follows ms tr₂ → tr₁ = tr₂ ∧ cfg₁ = cfg₂ := by
  induction h₁ with
  | nil =>
    intro ms tr₂ cfg₂ h₂ f₁ f₂
    cases ms with
    | cons m ms => exact f₁.elim
    | nil =>
      cases h₂ with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => exact f₂.elim
  | @cons cfg cfgₐ cfg₁ l₁ t₁ hs _ ih =>
    intro ms tr₂ cfg₂ h₂ f₁ f₂
    cases ms with
    | nil => exact f₁.elim
    | cons m ms =>
      cases h₂ with
      | nil => exact f₂.elim
      | @cons _ cfg_b _ l₂ t₂ hs' hr' =>
        have hc : l₁.ctx = l₂.ctx := f₁.1.trans f₂.1.symm
        have hreq := estep_same_req hs.2 hs'.2 hc
        have ho : l₁.reqObs = l₂.reqObs := by
          cases e₁ : l₁.reqObs with
          | none =>
            cases e₂ : l₂.reqObs with
            | none => rfl
            | some y => rw [e₁, e₂] at hreq; cases hreq
          | some x =>
            cases e₂ : l₂.reqObs with
            | none => rw [e₁, e₂] at hreq; cases hreq
            | some y =>
              obtain ⟨r, o⟩ := x
              obtain ⟨r', o'⟩ := y
              rw [e₁, e₂] at hreq
              obtain rfl : r = r' := Option.some.inj hreq
              rw [f₁.2.1 r o e₁, f₂.2.1 r o' e₂]
        obtain ⟨rfl, rfl⟩ := estep_det hf hs.2 hs'.2 hc ho
        obtain ⟨rfl, rfl⟩ := ih hr' f₁.2.2 f₂.2.2
        exact ⟨rfl, rfl⟩

end Ern.ControlFlow
