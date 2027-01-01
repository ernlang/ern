import Ern.ControlFlow.Boot
import Ern.Corpus.ControlFlowBase

/-!
# Control flow corpus: boot, completion and global stop (test module)

Witnesses of B1.6 and B1-D01 (`specs/ERN_Control_Flow_Specification_v0.1.md`) on executions from the
initial configuration of a program:

* `wExt`: an extension with two forms, the kernel creation C4 without parameter and the kernel
  termination C7. It is an adapter of the inherited transitions, not the protocol of launch (B7):
  it checks no admission, no result region and no publication. Its laws are proved
  (`wExt_lawful`, `wExt_keepsBoot`), so the premises of the theorems on lawful extensions are
  realizable with a creation and a termination;
* CF-T61: an entry that returns while its child lives (`t61_child_lives`, `t61_child_ends`), and the
  absence of other contexts before completion (`t61_not_completed`);
* B1-D01: an effect then a stop, the guard that avoids it, and an illegal request that no later stop
  justifies.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The adapter of C4 and C7 -/

/-- The two forms of the adapter. -/
inductive WX where
  | spawn
  | term
deriving DecidableEq, Repr

section
variable {at4 : List Nat}

/-- The body of a child: its termination C7. -/
def childCtl : Ctl (wΘ at4) WX :=
  { phase := .body, env := fun _ => none, cur := .run (.op (.ext .term []) none .skip .skip) }

variable (at4) in
/-- The preconditions of the two kernel transitions, without library entries. -/
def wChk (c : Nat) (x : WX) (args : List LVal) (st : Shared) : Prop :=
  args.isEmpty = true ∧ st.L.reg.isEmpty = true ∧ st.L.ar.isEmpty = true ∧ match x with
    | .spawn => SpawnPre st.S c [] [(none, 0)]
    | .term => TermPre (wK at4).toK st.S c

instance (c : Nat) (x : WX) (args : List LVal) (st : Shared) : Decidable (wChk at4 c x args st) := by
  unfold wChk; cases x <;> infer_instance

/-- The effect of the two kernel transitions: C4 installs the control of the child and yields its
identity; C7 removes the control of the acting context and the contents that die with it. -/
def wOut (c : Nat) (x : WX) (_ : List LVal) (st : Shared) : Out (wΘ at4) WX :=
  match x with
  | .spawn => ⟨.done .normal (some (.data [st.S.C.length])), [.spawn c [] [(none, 0)]],
      some (st.S.C.length, childCtl), false, ⟨spawnEff st.S c [] [(none, 0)], st.V, st.L⟩⟩
  | .term => ⟨.done .normal none, [.terminate c], none, true,
      ⟨termEffC st.S c, dropContents st.S (termEffC st.S c) [] st.V, st.L⟩⟩

/-- The adapter as an extension (B1.7, last row): no form waits, fails or observes. -/
def wExt : Ext (wΘ at4) WX where
  Legal := wChk at4
  Enabled _ _ _ _ := True
  Fails _ _ _ _ := False
  Adm _ _ _ _ _ o := o = .none
  Succ c x args st o out := wChk at4 c x args st ∧ o = .none ∧ out = wOut c x args st
  FailTo _ _ _ _ _ _ := False

instance : Adapter at4 WX where
  ext := wExt
  chk := wChk at4
  dec := fun _ _ _ _ => inferInstance
  out := wOut
  sound h := ⟨rfl, h, rfl, rfl⟩

/-- Without library entries, a creation C4 or a termination C7 is a step of the safe abstraction (S2 C22,
C51). -/
theorem wExt_trace {c : Nat} {x : WX} {args : List LVal} {st : Shared} (h : wChk at4 c x args st) :
    EncapsulatedTrace (wΘ at4).pm (wΘ at4).ks (wΘ at4).L st.kern
      (wOut (at4 := at4) c x args st).lbls
      (wOut (at4 := at4) c x args st).st.kern := by
  obtain ⟨S, V, reg, ar⟩ := st
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  have hr : reg = [] := List.isEmpty_iff.1 h₁
  have ha : ar = [] := List.isEmpty_iff.1 h₂
  subst hr; subst ha
  cases x with
  | spawn =>
    exact .cons (st₁ := (spawnEff S c [] [(none, 0)], [], []))
      ⟨trivial, (fun _ hi => absurd (List.mem_range.1 hi) (Nat.not_lt_zero _)), trivial⟩ (.spawn (.ok h₃)) .nil
  | term =>
    exact .cons (st₁ := (termEffC S c, [], []))
      ⟨trivial, (fun _ hi => absurd (List.mem_range.1 hi) (Nat.not_lt_zero _)), trivial⟩ (.terminate (.ok h₃)) .nil

/-- The adapter satisfies the obligations of its provider (B1.1.6; B1.7, last row). -/
theorem wExt_lawful (m : Mach) : (wExt (at4 := at4)).Lawful m where
  sound _ _ _ _ _ _ h := ⟨h.1, trivial, id⟩
  if02 _ _ _ _ _ hl _ _ ho := ⟨_, hl, ho, rfl⟩
  if05 _ _ _ _ _ := ⟨.none, rfl⟩
  failSound _ _ _ _ _ _ h := h.elim
  failTotal _ _ _ _ _ _ h := h.elim
  more _ x _ _ _ _ _ h hw := by
    obtain ⟨-, -, rfl⟩ := h
    cases x <;> cases hw
  trace _ _ _ _ _ _ h := by obtain ⟨h, -, rfl⟩ := h; exact wExt_trace h
  failTrace _ _ _ _ _ _ h := h.elim
  fresh _ x _ st _ _ _ _ h hf := by
    obtain ⟨-, -, rfl⟩ := h
    cases x with
    | spawn =>
      cases hf
      exact Decidable.byContradiction fun h => absurd (lifeOf_ne_none.1 h) (Nat.lt_irrefl _)
    | term => cases hf
  control c x args st _ _ h d := by
    obtain ⟨h, -, rfl⟩ := h
    have hrun := (wExt_trace h).restricted.run
    obtain ⟨-, -, -, h₃⟩ := h
    cases x with
    | spawn =>
      have hc : st.S.Live c := SC.live_of_stk h₃.creatorLive
      obtain ⟨hnew, hlive, -, hold⟩ := creation_life (ks := wK at4) (L := mutexLayout)
        (st := st.kern) (st' := (spawnEff st.S c [] [(none, 0)], st.L.reg, st.L.ar))
        (.spawn (.ok h₃)) (.inl ⟨_, _, _, rfl⟩)
      show (spawnEff st.S c [] [(none, 0)]).Live d ↔
        some st.S.C.length = some d ∨ if d = c then false = false else st.S.Live d
      by_cases hd : d = st.S.C.length
      · subst hd; exact ⟨fun _ => .inl rfl, fun _ => live_iff_life.2 hlive⟩
      · have hsame : (spawnEff st.S c [] [(none, 0)]).Live d ↔ st.S.Live d := by
          by_cases hr : lifeOf st.S d = none
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · have hlt : d < (spawnEff st.S c [] [(none, 0)]).C.length :=
                lifeOf_ne_none.1 (by rw [live_iff_life.1 h]; simp)
              have : (spawnEff st.S c [] [(none, 0)]).C.length = st.S.C.length + 1 := by
                simp [spawnEff]
              have hge : ¬ d < st.S.C.length := fun h => lifeOf_ne_none.2 h hr
              omega
            · rw [live_iff_life, hr] at h; cases h
          · rw [live_iff_life, live_iff_life, show lifeOf (spawnEff st.S c [] [(none, 0)]) d = _
              from (hold d hr).2]; rfl
        rw [hsame]
        by_cases hdc : d = c
        · subst hdc; simp [hc]
        · simp [hdc, Ne.symm hd]
    | term =>
      show (termEffC st.S c).Live d ↔ none = some d ∨ if d = c then true = false else st.S.Live d
      by_cases hdc : d = c
      · subst hdc; simp [termEffC_not_live]
      · simp only [hdc, ite_false, reduceCtorEq, false_or]
        obtain ⟨-, hlt, hge⟩ := lstep_life (ks := wK at4) (L := mutexLayout) (st := st.kern)
          (st' := (termEffC st.S c, st.L.reg, st.L.ar)) (.terminate (.ok h₃)) d
        by_cases hd : d < st.S.C.length
        · rcases hlt hd with h | ⟨h, -⟩
          · rw [live_iff_life, live_iff_life]; exact h ▸ Iff.rfl
          · cases h; exact absurd rfl hdc
        · have : (termEffC st.S c).C.length = st.S.C.length := by
            simp [termEffC, reparent]
          exact ⟨fun h => absurd h (not_live_of_ge (by omega)),
            fun h => absurd h (not_live_of_ge (by omega))⟩
  failControl _ _ _ _ _ _ h := h.elim

/-- The adapter keeps the stack of the initial context and installs the control of a body (B1.6). -/
theorem wExt_keepsBoot : (wExt (at4 := at4)).KeepsBoot where
  body _ x _ _ _ _ _ _ h hf := by
    obtain ⟨-, -, rfl⟩ := h
    cases x with
    | spawn => cases hf; rfl
    | term => cases hf
  stack c x args st _ _ h := by
    obtain ⟨⟨-, -, -, h⟩, -, rfl⟩ := h
    cases x with
    | spawn =>
      show (spawnEff st.S c [] [(none, 0)]).stk 0 = st.S.stk 0
      have hc := SC.live_of_stk h.creatorLive
      have h0 : 0 < st.S.C.length := Nat.lt_of_le_of_lt (Nat.zero_le c)
        (Nat.lt_of_not_le fun hge => not_live_of_ge hge hc)
      have h0' : (spawnEff st.S c [] [(none, 0)]).C[0]? = st.S.C[0]? := List.getElem?_append_left h0
      unfold SC.stk
      rw [h0']
    | term =>
      show (termEffC st.S c).stk 0 = st.S.stk 0
      have hc0 : c ≠ 0 := h.nonInitial
      unfold SC.stk
      rw [termEffC_C_get]
      cases st.S.C[0]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some, hc0, ite_false]
        split <;> rfl
  failStack _ _ _ _ _ _ h := h.elim

end

/-! ## A closed program -/

/-- The contracts of this module: no Atomic leaf. -/
abbrev Θ₂ : Contracts := wΘ []

/-- A closed program with two static leaves, the first one initialized with 5. The boot control derives a
right on each and yields both to the entry, which receives their designations under the names 0
and 1, and the scalar `k` under the name 2. -/
def closed (k : Nat) (p : Plan Θ₂ WX) : Program Θ₂ WX where
  statics := [((none, none, 0), true), ((none, none, 0), false)]
  initV := fun l => if l = 0 then some 5 else none
  prep := [(0, [0], .modify), (1, [1], .modify)]
  params := [2, 3]
  entryEnv := fun n => match n with
    | 0 => some (.desig 2 0) | 1 => some (.desig 3 1) | 2 => some (.data [k]) | _ => none
  entry := p

/-- Premises: the static, library and host contracts of B1.6 hold for `closed`. -/
theorem closed_init (k : Nat) (p : Plan Θ₂ WX) : InitContract (closed k p) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK [((none, none, 0), true), ((none, none, 0), false)]; decide
  sources l := by
    match l with
    | 0 => exact ⟨fun _ => (by decide : ContentLeaf Θ₂ (SC.ofS3 (S3.init
        [((none, none, 0), true), ((none, none, 0), false)])) 0), fun _ => by simp [closed]⟩
    | 1 => exact ⟨fun h => absurd rfl h, fun h => absurd h (by
        show ¬ ContentLeaf Θ₂ (SC.ofS3 (S3.init
          [((none, none, 0), true), ((none, none, 0), false)])) 1; decide)⟩
    | n + 2 => exact ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (by
        show 2 ≤ n + 2; omega))⟩
  valid l v h := by
    simp only [closed] at h
    split at h
    · cases h; show 5 < 100; decide
    · cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl _ => (by decide : ∀ l < 2, Ordinary Θ₂ l) l hl)
  typed := And.right (plain_start (fun _ => rfl) fun l hl _ => (by decide : ∀ l < 2, Ordinary Θ₂ l) l hl)
  holders a q h := absurd h (init_no_holder _ a q)

/-- The observations of a schedule in which the contexts `cs` act in turn without observation. -/
def silent (cs : List Nat) : List (Nat × Obs) := cs.map fun c => (c, .none)

/-- The configuration of `P` after a schedule from its initial configuration. -/
def from₀ (P : Program Θ₂ WX) (ts : List (Nat × Obs)) : Config (Ctl Θ₂ WX) := after P P.init ts

/-- The phase of the initial control decides `BootCompleted` (B1.6). -/
theorem completed_of_phase {σ : Config (Ctl Θ₂ WX)} {ph : Phase}
    (h : (σ.Q 0).map (·.phase) = some ph) : BootCompleted σ ↔ ph = .completed := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨fun ⟨q', hq', hp⟩ => by rw [hq] at hq'; cases hq'; exact hp, fun hp => ⟨q, hq, hp⟩⟩

/-! ## CF-T61: return of the entry while a child lives (B1.6) -/

/-- The entry creates an independent child (C4) and completes. It delivers no result. -/
def t61 : Program Θ₂ WX := closed 0 (.op (.ext .spawn []) (some 3) .skip .skip)

/-- The two preparations, the entry O6 and the creation of the child. -/
def t61Open : List (Nat × Obs) := silent [0, 0, 0, 0]
/-- The same, then the epilogue O7. -/
def t61Back : List (Nat × Obs) := silent [0, 0, 0, 0, 0]

/-- **CF-T61**: after the entry O6, the creation C4 of context 1 from frame 1 and the return
O7/C6, the boot control has resumed in the live base frame 0, and the child was reparented from
frame 1 to frame 0. The return is not an exit of the base, and it is no normal end while the
child lives, even once the boot control has recorded completion. -/
theorem t61_child_lives :
    Runs t61 .typed t61.init (t61Back ++ silent [0]) ∧
    ((from₀ t61 t61Open).st.S.stk 0 = [1, 0] ∧ (from₀ t61 t61Open).st.S.ctxParent 1 = some 1) ∧
    ((from₀ t61 t61Back).Q 0).map (·.phase) = some .returned ∧
    (from₀ t61 t61Back).st.S.stk 0 = [0] ∧ (from₀ t61 t61Back).st.S.Live 0 ∧
    (from₀ t61 t61Back).st.S.ctxParent 1 = some 0 ∧ (from₀ t61 t61Back).st.S.Live 1 ∧
    ¬ NormalTerminal (from₀ t61 t61Back) ∧
    BootCompleted (from₀ t61 (t61Back ++ silent [0])) ∧
    ¬ NormalTerminal (from₀ t61 (t61Back ++ silent [0])) := by
  refine ⟨by decide, ⟨by decide, by decide⟩, rfl, by decide, by decide, by decide, by decide,
    fun h => ?_, (completed_of_phase (ph := .completed) rfl).2 rfl,
    fun h => h.2 1 (by decide) (by decide)⟩
  exact absurd ((completed_of_phase (ph := .returned) rfl).1 h.1) (by simp)

/-- **CF-T61**, twin: once the child really ends (C7) and completion is recorded, in either order, the
configuration is a normal terminal one and the execution ends normally. The identity of the child
keeps its record. -/
theorem t61_child_ends :
    ∀ ts ∈ [t61Back ++ silent [0, 1], t61Back ++ silent [1, 0]],
      Runs t61 .typed t61.init ts ∧ NormalTerminal (from₀ t61 ts) ∧
      (sem t61 wExt .typed).NormalEnd (.running (from₀ t61 ts)) ∧
      lifeOf (from₀ t61 ts).st.S 1 = some .done := by
  intro ts hts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
  have last : ∀ {σ : Config (Ctl Θ₂ WX)}, σ.st.S.C.length = 2 → ¬ σ.st.S.Live 1 →
      ∀ c, c ≠ 0 → ¬ σ.st.S.Live c := by
    intro σ hl h1 c hc
    match c with
    | 1 => exact h1
    | n + 2 => exact not_live_of_ge (by omega)
  rcases hts with rfl | rfl
  · have hn : NormalTerminal (from₀ t61 (t61Back ++ silent [0, 1])) :=
      ⟨(completed_of_phase (ph := .completed) rfl).2 rfl, last rfl (by decide)⟩
    exact ⟨by decide, hn, ⟨_, rfl, hn⟩, by decide⟩
  · have hn : NormalTerminal (from₀ t61 (t61Back ++ silent [1, 0])) :=
      ⟨(completed_of_phase (ph := .completed) rfl).2 rfl, last rfl (by decide)⟩
    exact ⟨by decide, hn, ⟨_, rfl, hn⟩, by decide⟩

/-- **CF-T61**, second twin: before `BootCompleted`, the absence of any other live context is not a normal
end. It holds at the start, before the creation, and after the end of the child. -/
theorem t61_not_completed :
    ∀ ts ∈ [[], silent [0, 0, 0], t61Back ++ silent [1]],
      Runs t61 .typed t61.init ts ∧ (∀ c ∈ List.range 3, c ≠ 0 → ¬ (from₀ t61 ts).st.S.Live c) ∧
      ¬ NormalTerminal (from₀ t61 ts) := by
  intro ts hts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl
  · exact ⟨by decide, by decide, fun h =>
      absurd ((completed_of_phase (ph := .prep 0) rfl).1 h.1) (by simp)⟩
  · exact ⟨by decide, by decide, fun h =>
      absurd ((completed_of_phase (ph := .entry) rfl).1 h.1) (by simp)⟩
  · exact ⟨by decide, by decide, fun h =>
      absurd ((completed_of_phase (ph := .returned) rfl).1 h.1) (by simp)⟩

/-- The general theorems apply to this program and this extension; none of their premises is
empty. -/
theorem t61_boot {ts : List (Nat × Obs)} (h : Runs t61 .typed t61.init ts) :
    BootInv (from₀ t61 ts) (trace t61 t61.init ts) ∧
    (NormalTerminal (from₀ t61 ts) ↔ Has Act.IsComplete (trace t61 t61.init ts) ∧
      ∀ c, c ≠ 0 → lifeOf (from₀ t61 ts).st.S c ≠ none →
        .terminate c ∈ publicHistory ((trace t61 t61.init ts).map Prod.snd)) :=
  ⟨run_bootInv (closed_init _ _) (wExt_lawful _) wExt_keepsBoot (runs_run h) _ (.inl rfl),
    normalTerminal_iff (closed_init _ _) (wExt_lawful _) wExt_keepsBoot (runs_run h)⟩

/-! ## The global stop (B1-D01) -/

/-- `leaf0 := 7`, then a construct whose guard on the scalar 2 selects a defined stop when it is zero, and
otherwise `leaf0 := 8`. -/
def guarded (k : Nat) : Program Θ₂ WX := closed k
  (.seq (.op (.write (.var 0) (.lit (.data [7]))) none .skip .skip)
    (.cond (.var 2) (.op (.write (.var 0) (.lit (.data [8]))) none .skip .skip) .trap))

/-- The boot transitions, the first write and the test. -/
def toGuard : List (Nat × Obs) := silent [0, 0, 0, 0, 0, 0, 0]

/-- With a zero guard the program stops after its first write. The effect is kept, the frame of the
entry is not exited, nothing follows, and the stop is no normal end. With another guard, the same
program continues to its second write and to a normal end. -/
theorem stop_after_effect :
    Runs (guarded 0) .typed (guarded 0).init toGuard ∧
    Step (guarded 0) wExt .typed (from₀ (guarded 0) toGuard) (.trap 0)
      (.stopped (from₀ (guarded 0) toGuard)) ∧
    (from₀ (guarded 0) toGuard).st.V 0 = some 7 ∧ (from₀ (guarded 0) toGuard).st.S.stk 0 = [1, 0] ∧
    (∀ h s, Run (Step (guarded 0) wExt .typed) (.stopped (from₀ (guarded 0) toGuard)) h s →
      h = [] ∧ s = .stopped (from₀ (guarded 0) toGuard)) ∧
    ¬ (sem (guarded 0) wExt .typed).NormalEnd (.stopped (from₀ (guarded 0) toGuard)) ∧
    Runs (guarded 1) .typed (guarded 1).init (toGuard ++ silent [0, 0, 0]) ∧
    (from₀ (guarded 1) (toGuard ++ silent [0, 0, 0])).st.V 0 = some 8 ∧
    NormalTerminal (from₀ (guarded 1) (toGuard ++ silent [0, 0, 0])) := by
  have hstep : Step (guarded 0) wExt .typed (from₀ (guarded 0) toGuard) (.trap 0)
      (.stopped (from₀ (guarded 0) toGuard)) := .trap (c := 0) (q := _) rfl trivial rfl
  refine ⟨by decide, hstep, by decide, by decide, (trap_ends hstep).2.2.2, ?_, by decide, by decide,
    (completed_of_phase (ph := .completed) rfl).2 rfl, fun c hc => not_live_of_ge ?_⟩
  · rintro ⟨_, h, -⟩; cases h
  · show 1 ≤ c; omega

/-- A program whose only control has an illegal or a waiting request at its head has no transition
(B1.2). -/
theorem stuck_alone {P : Program Θ₂ WX} {m : Mach} {σ : Config (Ctl Θ₂ WX)}
    (hone : ∀ {c : Nat}, c ≠ 0 → σ.Q c = none)
    (h : Pending P wExt σ 0 .reject ∨ Pending P wExt σ 0 .waiting) (a : Act Θ₂ WX)
    (s : RunState (Ctl Θ₂ WX)) : ¬ Step P wExt m σ a s := by
  intro hs
  have hne := pending_no_step (wExt_lawful m) h hs
  have no : ∀ {c : Nat} {q : Ctl Θ₂ WX}, c ≠ 0 → σ.Q c = some q → False := fun hc hq => by
    rw [hone hc] at hq; cases hq
  cases hs with
  | tau hq => exact no hne hq
  | op hq => exact no hne hq
  | failed hq => exact no hne hq
  | complete => exact hne rfl
  | trap hq => exact no hne hq
  | exhausted hq => exact no hne hq

/-- A read of the second static leaf, which is `Uninit`, then a defined stop. -/
def readThenStop : Program Θ₂ WX := closed 0
  (.seq (.op (.readV (.var 1)) none .skip .skip) .trap)

/-- B1-D01, last sentence: the prefix exposes the illegal read, for lack of `Init` only. The stop that the continuation
contains is not reachable from it and justifies nothing: the program has no transition, and the
absence of transition is neither a stop, nor a normal end, nor a blocking. -/
theorem illegal_before_stop :
    Runs readThenStop .typed readThenStop.init (silent [0, 0, 0, 0]) ∧
    OnlyInitFails (Θ := Θ₂) 0 3 1 (from₀ readThenStop (silent [0, 0, 0, 0])).st ∧
    Pending readThenStop wExt (from₀ readThenStop (silent [0, 0, 0, 0])) 0 .reject ∧
    (∀ a s, ¬ Step readThenStop wExt .typed (from₀ readThenStop (silent [0, 0, 0, 0])) a s) ∧
    ¬ (sem readThenStop wExt .typed).NormalEnd
      (.running (from₀ readThenStop (silent [0, 0, 0, 0]))) ∧
    ¬ (sem readThenStop wExt .typed).Blocked
      (.running (from₀ readThenStop (silent [0, 0, 0, 0]))) := by
  have hrun : Runs readThenStop .typed readThenStop.init (silent [0, 0, 0, 0]) := by decide
  have hu : OnlyInitFails (Θ := Θ₂) 0 3 1 (from₀ readThenStop (silent [0, 0, 0, 0])).st :=
    onlyInit_of_check rfl (by decide)
  have hrej : Pending readThenStop wExt (from₀ readThenStop (silent [0, 0, 0, 0])) 0 .reject :=
    ⟨_, .core (.readV 3 1), rfl, rfl, hu.illegal⟩
  have hi := run_bootInv (closed_init _ _) (wExt_lawful .typed) wExt_keepsBoot (runs_run hrun) _
    (.inl rfl)
  have hone : ∀ {c : Nat}, c ≠ 0 → (from₀ readThenStop (silent [0, 0, 0, 0])).Q c = none := by
    intro c hc
    refine Classical.byContradiction fun h => not_live_of_ge ?_ ((hi.live c).1 h)
    show 1 ≤ c; omega
  refine ⟨hrun, hu, hrej, fun a s h => ?_, ?_, ?_⟩
  · exact stuck_alone hone (.inl hrej) a s h
  · rintro ⟨_, h, hf⟩; cases h
    exact absurd ((completed_of_phase (ph := .entry) rfl).1 hf.1) (by simp)
  · rintro ⟨_, h, -, ⟨c, q, r, hq, hr, hl, -⟩, -⟩; cases h
    by_cases hc : c = 0
    · subst hc
      obtain ⟨q', r', hq', hr', hnl⟩ := hrej
      rw [hq] at hq'; cases hq'; rw [hr] at hr'; cases hr'
      exact hnl hl
    · rw [hone hc] at hq; cases hq

/-- The initial context observes its own end (C8). -/
def selfJoin : Program Θ₂ WX := closed 0 (.op (.join (.lit (.data [0]))) none .skip .skip)

/-- B1.2: a blocked execution. The request is legal and waits; no transition exists, and this is
neither a stop nor a normal end. -/
theorem blocked_self_join :
    Runs selfJoin .typed selfJoin.init (silent [0, 0, 0]) ∧
    (sem selfJoin wExt .typed).Blocked (.running (from₀ selfJoin (silent [0, 0, 0]))) := by
  have hrun : Runs selfJoin .typed selfJoin.init (silent [0, 0, 0]) := by decide
  have hwait : Pending selfJoin wExt (from₀ selfJoin (silent [0, 0, 0])) 0 .waiting :=
    ⟨_, .core (.join 0), rfl, rfl, legal_of_check rfl (by decide), by
      show ¬ Enabled (.join 0 : Demand Θ₂) (from₀ selfJoin (silent [0, 0, 0])).st; decide⟩
  have hi := run_bootInv (closed_init _ _) (wExt_lawful .typed) wExt_keepsBoot (runs_run hrun) _
    (.inl rfl)
  have hone : ∀ {c : Nat}, c ≠ 0 → (from₀ selfJoin (silent [0, 0, 0])).Q c = none := by
    intro c hc
    refine Classical.byContradiction fun h => not_live_of_ge ?_ ((hi.live c).1 h)
    show 1 ≤ c; omega
  refine ⟨hrun, _, rfl, fun hf => ?_, ⟨0, hwait⟩, fun a s h => ?_⟩
  · exact absurd ((completed_of_phase (ph := .entry) rfl).1 hf.1) (by simp)
  · exact stuck_alone hone (.inr hwait) a s h

/-- An entry that repeats without end and without request. -/
def spin : Program Θ₂ WX := closed 0 (.loop .skip)

/-- B1.2: a divergent execution. Each of its cuts is a finite prefix, and none is blocked. -/
theorem spin_diverges : ∃ σ a, (sem spin wExt .typed).Diverges σ a ∧ σ 0 = from₀ spin (silent [0, 0, 0]) ∧
    Runs spin .typed spin.init (silent [0, 0, 0]) ∧
    ∀ n, Run (Step spin wExt .typed) (.running (σ 0)) (Sem.cutHistory σ a n) (.running (σ n)) ∧
      ¬ (sem spin wExt .typed).Blocked (.running (σ n)) := by
  let next : Config (Ctl Θ₂ WX) → Config (Ctl Θ₂ WX) := fun σ => (advance spin 0 .none σ).2
  let σ : Nat → Config (Ctl Θ₂ WX) := fun n => Nat.rec (from₀ spin (silent [0, 0, 0])) (fun _ => next) n
  have hq : ∀ n, ∃ q, (σ n).Q 0 = some q ∧ q.phase = .entry ∧
      (q.cur = .run (.loop .skip) ∧ q.kont = [] ∨ q.cur = .run .skip ∧ q.kont = [.loop .skip]) := by
    intro n
    induction n with
    | zero => exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    | succ n ih =>
      obtain ⟨⟨ph, env, pay, cur, k, nx⟩, h, hp, hc⟩ := ih
      simp only at hp hc
      subst hp
      have : σ (n + 1) = next (σ n) := rfl
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨⟨.entry, env, pay, .run .skip, [.loop .skip], nx⟩, ?_, rfl, .inr ⟨rfl, rfl⟩⟩
        rw [this]
        simp [next, advance, h, tauStep, tauCur, Phase.User, Config.next, CtlChange.apply, setAt]
      · refine ⟨⟨.entry, env, pay, .run .skip, [.loop .skip], nx⟩, ?_, rfl, .inr ⟨rfl, rfl⟩⟩
        rw [this]
        simp [next, advance, h, tauStep, tauCur, Phase.User, Config.next, CtlChange.apply, setAt]
  have hd : (sem spin wExt .typed).Diverges σ (fun n => (advance spin 0 .none (σ n)).1) := by
    intro n
    refine advance_step (A := inferInstance) ?_
    obtain ⟨⟨ph, env, pay, cur, k⟩, h, hp, hc⟩ := hq n
    simp only at hp hc
    subst hp
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Ready, h, tauStep, tauCur, Phase.User]
  exact ⟨σ, _, hd, rfl, by decide, fun n => ⟨hd.cut n, hd.not_blocked n⟩⟩

end Ern.Corpus.ControlFlow
