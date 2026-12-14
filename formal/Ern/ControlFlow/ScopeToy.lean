import Ern.ControlFlow.ScopeExit

/-!
# Structured control: a toy interface and an executor of the structured machine

A test module for the witnesses of the structured machine of block B2 of the control flow design
text (B2.4 to B2.8). The toy interface has a counter of roots, a list of live roots and a log of
events; an allocation creates the next root, the terminal request of a live root removes it, an
action is logged, a blocked request is legal and not enabled, a failing request is of class
`fail`, and an unknown root is rejected.

* `TI`, `TS`: the toy interface (B1.1.5) and its states; `tops`: its scope operations.
* `sstepC`: the step of a context computed from the classes of the toy interface; `sstepC_sound`:
  a computed step is a step of `SStep`; `srunC`, `srunC_sound`: runs along a schedule of
  contexts.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.Toy

/-- An event of the toy interface. -/
inductive TEv where
  | alloc (r : Nat)
  | free (r : Nat)
  | act (n : Nat)
deriving DecidableEq, Repr

/-- A state of the toy interface: the next root, the live roots, the log. -/
structure TS where
  next : Nat
  live : List Nat
  log : List TEv
deriving DecidableEq, Repr

/-- A request of the toy interface. -/
inductive TReq where
  | alloc
  | free (r : Nat)
  | act (n : Nat)
  | blocked (n : Nat)
  | failing (n : Nat)
  | ex
  | fin
deriving DecidableEq, Repr

/-- The outcome of a request from a state. -/
inductive TOut where
  | ok (st : TS)
  | fail
  | reject
  | notEnabled

/-- The outcome of a toy request (B1.2.4). -/
def tres : TReq → TS → TOut
  | .alloc, st => .ok ⟨st.next + 1, st.next :: st.live, st.log ++ [.alloc st.next]⟩
  | .free r, st => if r ∈ st.live then .ok ⟨st.next, st.live.erase r, st.log ++ [.free r]⟩
      else .reject
  | .act n, st => .ok { st with log := st.log ++ [.act n] }
  | .blocked _, _ => .notEnabled
  | .failing _, _ => .fail
  | .ex, _ => .reject
  | .fin, _ => .reject

/-- The kind of a toy request: frame exit and context end are only there for the interface. -/
def tkind : TReq → ReqKind
  | .ex => .exit
  | .fin => .finish
  | _ => .plain

/-- The toy interface (B1.1.5). -/
def TI : OpInterface where
  State := TS
  Req := TReq
  Obs _ := Unit
  step r _ _ st st' := ∃ st'', tres r st = .ok st'' ∧ st' = st''
  fail r _ _ st := ∃ h : tres r st = .fail, True
  reject r _ _ st := ∃ h : tres r st = .reject, True
  notEnabled r _ _ st := ∃ h : tres r st = .notEnabled, True
  kind := tkind
  exitReq := .ex
  finishReq := .fin
  newCtx _ := 0
  obsVal _ _ := 0
  classes r _ _ st := by
    cases h : tres r st with
    | ok st'' =>
      exact .inl ⟨⟨st'', st'', rfl, rfl⟩, fun ⟨e, _⟩ => (by cases e),
        fun ⟨e, _⟩ => (by cases e), fun ⟨e, _⟩ => (by cases e)⟩
    | fail =>
      exact .inr (.inl ⟨fun ⟨_, _, e, _⟩ => (by cases e), ⟨rfl, trivial⟩,
        fun ⟨e, _⟩ => (by cases e), fun ⟨e, _⟩ => (by cases e)⟩)
    | reject =>
      exact .inr (.inr (.inl ⟨fun ⟨_, _, e, _⟩ => (by cases e),
        fun ⟨e, _⟩ => (by cases e), ⟨rfl, trivial⟩,
        fun ⟨e, _⟩ => (by cases e)⟩))
    | notEnabled =>
      exact .inr (.inr (.inr ⟨fun ⟨_, _, e, _⟩ => (by cases e),
        fun ⟨e, _⟩ => (by cases e), fun ⟨e, _⟩ => (by cases e),
        ⟨rfl, trivial⟩⟩))
  exit_kind := rfl
  finish_kind := rfl

/-- A plain toy request. -/
def pr (r : TReq) (h : tkind r = .plain := by rfl) : ReqOf TI .plain := ⟨r, h⟩

/-- The scope operations of the toy interface (B2.8.1 step 4): the terminal request of the root
`r` is `free r`; an allocation creates the next root. -/
def tops : ScopeOps TI where
  freeReq r := pr (.free r)
  newRoot _ st := st.next

/-! ## The executor -/

/-- No control state of the table has trapped. -/
def noTrap (l : List (Nat × SThread TI)) : Bool := l.all fun e => !e.2.trapped

/-- The step of a control state `th` of context `c`, computed from the classes of the toy
interface. -/
def sstepTh (cfg : SConfig TI) (c : Nat) (th : SThread TI) : Option (StepLabel TI × SConfig TI) :=
  match th.head tops with
  | .ctl => th.ctlStep.map fun th' => (.ctl c, ⟨cfg.st, sset c th' cfg.threads⟩)
  | .req r h =>
    match tres r cfg.st, h with
    | .ok st', _ => some (.op c r () th.wval,
        ⟨st', sset c (th.okStep tops (TI.obsVal r ()) cfg.st) cfg.threads⟩)
    | .fail, some h => some (.fail c r (), ⟨cfg.st, sset c (th.failStep h) cfg.threads⟩)
    | _, _ => none
  | _ => none

/-- The step of context `c`, computed from the classes of the toy interface. -/
def sstepC (cfg : SConfig TI) (c : Nat) : Option (StepLabel TI × SConfig TI) :=
  if noTrap cfg.threads then (cfg.thr c).bind (sstepTh cfg c) else none

/-- A control state of the table belongs to it. -/
theorem sget_mem {c : Nat} {th : SThread TI} :
    ∀ {l : List (Nat × SThread TI)}, sget c l = some th → (c, th) ∈ l
  | [], h => by cases h
  | (d, u) :: l, h => by
    simp only [sget] at h
    by_cases hd : d = c
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst hd; subst h; exact .head _
    · simp only [hd, ↓reduceIte] at h
      exact .tail _ (sget_mem h)

/-- A table with no trapped control state has no trapped context. -/
theorem noTrap_sound {cfg : SConfig TI} (h : noTrap cfg.threads = true) : ¬ cfg.SomeTrapped := by
  rintro ⟨c, th, hth, ht⟩
  have hm := sget_mem hth
  unfold noTrap at h
  have := List.all_eq_true.1 h _ hm
  simp only [ht, Bool.not_true, Bool.false_eq_true] at this

/-- **A computed step is a step** of the structured machine on the toy interface. -/
theorem sstepC_sound {cfg cfg' : SConfig TI} {c : Nat} {l : StepLabel TI}
    (h : sstepC cfg c = some (l, cfg')) : SStep tops cfg l cfg' := by
  unfold sstepC at h
  cases hnt : noTrap cfg.threads with
  | false => simp only [hnt, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | true =>
  simp only [hnt, ↓reduceIte] at h
  have hn := noTrap_sound hnt
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
  rw [hth, Option.bind_some] at h
  unfold sstepTh at h
  cases hhd : th.head tops with
  | ctl =>
    simp only [hhd] at h
    cases hc : th.ctlStep with
    | none => rw [hc] at h; cases h
    | some th' =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .ctl hn hth hhd hc rfl
  | req r hh =>
    simp only [hhd] at h
    cases hr : tres r cfg.st with
    | ok st' =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .op (o := ()) hn hth hhd ⟨st', hr, rfl⟩ rfl rfl
    | fail =>
      cases hh with
      | none => simp only [hr] at h; cases h
      | some h0 =>
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .fail (o := ()) hn hth hhd ⟨hr, trivial⟩ rfl
    | reject => simp only [hr] at h; cases h
    | notEnabled => simp only [hr] at h; cases h
  | finished => simp only [hhd] at h; cases h
  | trapped => simp only [hhd] at h; cases h
  | unresolved => simp only [hhd] at h; cases h

/-- The run along a schedule of contexts; `none` as soon as the scheduled context has no step. -/
def srunC : SConfig TI → List Nat → Option (List (StepLabel TI × SConfig TI) × SConfig TI)
  | cfg, [] => some ([], cfg)
  | cfg, c :: cs =>
    match sstepC cfg c with
    | none => none
    | some (l, cfg₁) => (srunC cfg₁ cs).map fun (tr, cfg₂) => ((l, cfg₁) :: tr, cfg₂)

/-- **A computed run is a run** of the structured machine on the toy interface. -/
theorem srunC_sound : ∀ {cfg : SConfig TI} {cs : List Nat}
    {tr : List (StepLabel TI × SConfig TI)} {cfg' : SConfig TI},
    srunC cfg cs = some (tr, cfg') → SRun tops cfg tr cfg'
  | cfg, [], tr, cfg', h => by
    simp only [srunC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .nil
  | cfg, c :: cs, tr, cfg', h => by
    simp only [srunC] at h
    split at h
    · cases h
    · rename_i l cfg₁ hs
      cases hr : srunC cfg₁ cs with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        obtain ⟨tr', cfg₂⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons (sstepC_sound hs) (srunC_sound hr)

/-- The run of context `c` alone for `n` steps. -/
def solo (c n : Nat) : List Nat := List.replicate n c

/-- The single-context configuration of a program from a toy state. -/
def cfg1 (st : TS) (p : SProg TI) : SConfig TI := ⟨st, [(0, SThread.start p)]⟩

/-- The empty toy state. -/
def ts0 : TS := ⟨0, [], []⟩

end Ern.ControlFlow.Toy
