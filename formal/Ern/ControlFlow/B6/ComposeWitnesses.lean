import Ern.ControlFlow.B6.DutyWitnesses
import Ern.ControlFlow.B6.Compose

/-!
# B6 — instances of the conditional composition (B6.17.5; DS-B6-10)

The executor of the corpus read as runs of block B5 (`lrun_orun`), raw prefixes built from an
interleaving (`orun_raw`), and three uses of the general statements of `Compose`: the construction,
consuming invocation and closing of a closure under an interfering read; a corpus plan that is
rejected, for which no invariant satisfies the premises; `StorageEnded` at the landing after the
`free` of a unit.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe)
open Ern.ControlFlow.B5 (ORun)
open Ern.ControlFlow.B5.W (uu)

deriving instance DecidableEq for KernelOp

/-- The kernel operation of a library operation; none for the arena operations. -/
def kOf : Op → Option KernelOp
  | .derive s r m => some (.derive s r m)
  | .split s rs => some (.split s rs)
  | .release a => some (.release a)
  | .transfer a b => some (.transfer a b)
  | .depend q x => some (.depend q x)
  | .enter ps ls => some (.enter ps ls)
  | .exit => some .exit
  | .read a ls => some (.read a ls)
  | .write a ls => some (.write a ls)
  | .writeShared a ls => some (.writeShared a ls)
  | .pin p => some (.pin p)
  | .unpin o => some (.unpin o)
  | .endUse p => some (.endUse p)
  | .free p a => some (.free p a)
  | .alloc pr ow ls => some (.alloc pr ow ls)
  | .store a p => some (.store a p)
  | _ => none

/-- An `ok` computed step of a kernel operation is its `ok` kernel step (Part XIV, §58). -/
theorem kstep_of {L L' : LState} {o : Op} {ko : KernelOp} (hk : kOf o = some ko)
    (h : lstep kB L o = .ok L') : ko.Step kB L.kern (.ok L'.kern) := by
  have hs := lstep_sound (k := kB) L o
  rw [h] at hs
  cases o <;> simp only [kOf, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> exact hs.1

/-- A computed `reject` of a kernel operation is its `reject` kernel step (§58). -/
theorem kreject_of {L : LState} {o : Op} {ko : KernelOp} (hk : kOf o = some ko)
    (h : verdictOf (lstep kB L o) = .reject) : ko.Step kB L.kern .reject := by
  have hs := rejects (k := kB) h
  cases o <;> simp only [kOf, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> exact hs

/-- **The executor's runs are runs of block B5** (Part XIV, §58). -/
theorem lrun_orun : ∀ {L L' : LState} {os : List Op} {kos : List KernelOp},
    lrun kB L os = some L' → os.mapM kOf = some kos → ORun kB L.kern kos L'.kern
  | L, L', [], kos, h, hm => by
    simp only [lrun, Option.some.injEq] at h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst h; subst hm; exact .nil _
  | L, L', o :: os, kos, h, hm => by
    unfold lrun at h
    rw [List.mapM_cons] at hm
    cases hk : kOf o with
    | none => rw [hk] at hm; cases hm
    | some ko =>
      cases hr : os.mapM kOf with
      | none => rw [hk, hr] at hm; cases hm
      | some r =>
        rw [hk, hr] at hm
        cases hm
        cases hs : lstep kB L o with
        | ok L₁ => rw [hs] at h; exact .cons (kstep_of hk hs) (lrun_orun h hr)
        | reject => rw [hs] at h; cases h
        | fail => rw [hs] at h; cases h

/-- The kernel operations of a list of library operations. -/
def kp (os : List Op) : List KernelOp := (os.mapM kOf).getD []

/-- The state the executor reaches. -/
def fin (L : LState) (os : List Op) : LState := (lrun kB L os).getD L

/-- A computed run as a run of block B5. -/
theorem run_of {L : LState} {os : List Op} (h₁ : (lrun kB L os).isSome = true)
    (h₂ : (os.mapM kOf).isSome = true) : ORun kB L.kern (kp os) (fin L os).kern := by
  obtain ⟨L', hL⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨ks, hk⟩ := Option.isSome_iff_exists.1 h₂
  simp only [kp, fin, hL, hk, Option.getD_some]
  exact lrun_orun hL hk

/-- The operations of an interleaving of the requests of `plan` from position `i` with operations
of another context. -/
def evOps (plan : List KernelOp) : Nat → List Ev → Option (List KernelOp)
  | _, [] => some []
  | i, .req :: evs =>
    match plan[i]?, evOps plan (i + 1) evs with
    | some o, some r => some (o :: r)
    | _, _ => none
  | i, .intf op :: evs => (evOps plan i evs).map (op :: ·)

/-- **An accepted interleaving is a raw prefix** (B6.17.5; B1 P35). -/
theorem orun_raw {k : K} {plan : List KernelOp} {Indep : KernelOp → Prop} :
    ∀ {i : Nat} {s t : S3} {evs : List Ev} {ops : List KernelOp}, evOps plan i evs = some ops →
      ORun k s ops t → (∀ op, Ev.intf op ∈ evs → Indep op) → ∃ j, Raw k plan Indep i s evs j t
  | i, s, _, [], _, h, hr, _ => by
    simp only [evOps, Option.some.injEq] at h; subst h; cases hr; exact ⟨i, .nil i s⟩
  | i, s, t, .req :: evs, ops, h, hr, hI => by
    simp only [evOps] at h
    cases ho : plan[i]? with
    | none => rw [ho] at h; cases h
    | some o =>
      cases hn : evOps plan (i + 1) evs with
      | none => rw [ho, hn] at h; cases h
      | some r =>
        rw [ho, hn] at h
        cases h
        cases hr with
        | cons hs hr' =>
          obtain ⟨j, hj⟩ := orun_raw hn hr' fun op hm => hI op (List.mem_cons_of_mem _ hm)
          exact ⟨j, .req ho hs hj⟩
  | i, s, t, .intf op :: evs, ops, h, hr, hI => by
    simp only [evOps] at h
    cases hn : evOps plan i evs with
    | none => rw [hn] at h; cases h
    | some r =>
      rw [hn] at h
      cases h
      cases hr with
      | cons hs hr' =>
        obtain ⟨j, hj⟩ := orun_raw hn hr' fun op hm => hI op (List.mem_cons_of_mem _ hm)
        exact ⟨j, .intf (hI op (List.mem_cons_self ..)) hs hj⟩

/-- The number of requests of an interleaving. -/
def nreq : List Ev → Nat
  | [] => 0
  | .req :: l => nreq l + 1
  | .intf _ :: l => nreq l

/-- A raw prefix advances the position by its requests. -/
theorem raw_nreq {k : K} {plan : List KernelOp} {Indep : KernelOp → Prop} {i j : Nat} {s t : S3}
    {evs : List Ev} (h : Raw k plan Indep i s evs j t) : j = i + nreq evs := by
  induction h with
  | nil => simp [nreq]
  | req _ _ _ ih => simp only [nreq, ih]; omega
  | intf _ _ _ ih => simp only [nreq, ih]

/-! ## A closure built, invoked by a consuming invocation and closed, under an interfering read -/

/-- The interleaving: the two first requests, a read of another context, the eleven others. -/
def evsX : List Ev := [.req, .req, .intf (.read 0 [0])] ++ List.replicate 11 .req

/-- The same interleaving as library operations. -/
def osX : List Op := a1.take 2 ++ [.read 0 [0]] ++ a1.drop 2

/-- **The composition on an instance** (B6.17.5; DS-B6-10). The plan is that of the literal
`envMut` followed by the consuming invocation of `InvokeWitnesses`, closed by its `O7`. The premises hold with
the invariant "reached by the first `i` requests" and the independent class of reads (`run_prem`):
on every raw prefix, the next request is not rejected. A raw prefix with an interfering read is
inhabited and reaches the landing. -/
theorem composition_instance :
    (kp a1).length = 13 ∧ (kp a1).getLast? = some .exit ∧
    (∀ (evs : List Ev) (i : Nat) (s : S3), Raw kB (kp a1) isRead 0 L0.kern evs i s →
      ∀ o, (kp a1)[i]? = some o → ¬ o.Step kB s .reject) ∧
    ∃ j t, Raw kB (kp a1) isRead 0 L0.kern evsX j t ∧ j = 13 := by
  have h₁ : (lrun kB L0 a1).isSome = true := by decide +kernel
  have h₂ : (a1.mapM kOf).isSome = true := by decide +kernel
  have hprem := run_prem (run_of h₁ h₂)
  have hx₁ : (lrun kB L0 osX).isSome = true := by decide +kernel
  have hx₂ : (osX.mapM kOf).isSome = true := by decide +kernel
  have he : evOps (kp a1) 0 evsX = some (kp osX) := by decide +kernel
  obtain ⟨j, hj⟩ := orun_raw (Indep := isRead) he (run_of hx₁ hx₂) fun op hm => by
    simp only [evsX, List.mem_append, List.mem_cons, List.mem_replicate, reduceCtorEq,
      List.not_mem_nil, or_false, false_or, and_false, Ev.intf.injEq] at hm
    subst hm; trivial
  refine ⟨by decide +kernel, by decide +kernel, fun evs i s hr o ho => f1_no_reject hprem hr ho,
    j, _, hj, ?_⟩
  rw [raw_nreq hj]
  decide +kernel

/-! ## A plan of the corpus that is rejected -/

/-- The plan of row 1 of the table of B6.9.2, whose delivery is rejected. -/
def bad : List Op := cat preM f1

/-- **A rejected plan satisfies the premises under no invariant** (B6.17.5): the program verified
by the composition is distinguished from the deliberately incorrect plans of the corpus; for the
plan of row 1 of B6.9.2, the raw prefix of its seven first requests reaches a state where the eighth,
`transfer 3 0`, is rejected, so no invariant satisfies the premises. -/
theorem rejected_plan_has_no_premises :
    ¬ ∃ Inv : Nat → S3 → Prop, F1Prem kB (kp bad) isRead Inv L0.kern := by
  rintro ⟨Inv, h⟩
  have h₁ : (lrun kB L0 (bad.take 7)).isSome = true := by decide +kernel
  have h₂ : ((bad.take 7).mapM kOf).isSome = true := by decide +kernel
  have he : evOps (kp bad) 0 (List.replicate 7 .req) = some (kp (bad.take 7)) := by decide +kernel
  obtain ⟨j, hj⟩ := orun_raw (Indep := isRead) he (run_of h₁ h₂) fun op hm => by
    simp at hm
  have hj7 : j = 7 := by rw [raw_nreq hj]; decide +kernel
  subst hj7
  have ho : (kp bad)[7]? = some (.transfer 3 0) := by decide +kernel
  have hrej : (KernelOp.transfer 3 0).Step kB (fin L0 (bad.take 7)).kern .reject :=
    kreject_of (o := .transfer 3 0) rfl (by decide +kernel)
  exact f1_no_reject h hj ho hrej

/-! ## `StorageEnded` at a landing -/

/-- The unit `3` of `uu`, then its `free`. -/
def uF : List Op := uu ++ [.free 3 7]

/-- A read of another context after the landing. -/
def evsU : List Ev := List.replicate 4 Ev.req ++ [Ev.intf (KernelOp.read 0 [0])]

/-- **`StorageEnded` at the landing after a `free`** (B6.17.5; S1 §70): from the plan (its request
`3` is `free 3 7`), the kernel effect of `free` and the persistence of death by reads, every raw
prefix past the `free` ends with the unit dead; one such prefix, with a read of another context
after the landing, is inhabited. -/
theorem storage_ended_instance :
    obs uF = .accepted 4 ∧
    (∀ (evs : List Ev) (n : Nat) (t : S3), Raw kB (kp uF) isRead 0 L0.kern evs n t → 3 < n →
      StorageEnded [3] t) ∧
    ∃ n t, Raw kB (kp uF) isRead 0 L0.kern evsU n t ∧ 3 < n := by
  have hj : (kp uF)[3]? = some (.free 3 7) := by decide +kernel
  have hlen : (kp uF).length = 4 := by decide +kernel
  have hlater : ∀ i o, 3 < i → (kp uF)[i]? = some o → DeadPres kB o := fun i o hi ho => by
    have h := (List.getElem?_eq_some_iff.1 ho).1
    rw [hlen] at h
    exact absurd h (Nat.not_lt.2 hi)
  have hind : ∀ op, isRead op → DeadPres kB op := fun op hI s s' q hs hd => by
    cases op with
    | read a ls => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact hd
    | _ => exact hI.elim
  refine ⟨by decide +kernel, fun evs n t hr hn => storage_ended hj hlater hind hr (.inl (by omega)) hn,
    ?_⟩
  have h₁ : (lrun kB L0 (uF ++ [Op.read 0 [0]])).isSome = true := by decide +kernel
  have h₂ : ((uF ++ [Op.read 0 [0]]).mapM kOf).isSome = true := by decide +kernel
  have he : evOps (kp uF) 0 evsU = some (kp (uF ++ [Op.read 0 [0]])) := by decide +kernel
  obtain ⟨n, hn⟩ := orun_raw (Indep := isRead) he (run_of h₁ h₂) fun op hm => by
    simp only [evsU, List.mem_append, List.mem_replicate, reduceCtorEq, and_false, List.mem_cons,
      Ev.intf.injEq, List.not_mem_nil, or_false, false_or] at hm
    subst hm; trivial
  exact ⟨n, _, hn, by rw [raw_nreq hn]; decide +kernel⟩

/-! ## Integrity along the body of a real run (B6.7.1) -/

/-- The construction of `envD1` and the normal return of its invocation `nOk`. -/
def fullD : List Op := cat envD1 nOk

/-- The position after the `O6` of the invocation. -/
def p6 : Nat := envD1.length + 4

/-- The use contract of the instance: the capture `4` stays active. -/
def U4 (s : S3) : Prop := (s.A[4]?).map (·.active) = some true

/-- The basic operations keep the authorities that exist (S1 §60, §64, §66, §67). -/
theorem basic_keeps_auth {op : KernelOp} {s s' : S3} (hb : basicOp op = true)
    (hs : op.Step kB s (.ok s')) : ∀ a, a < s.A.length → s'.A[a]? = s.A[a]? := by
  intro a ha
  cases op with
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; rfl
  | write => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; rfl
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact List.getElem?_append_left ha
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; rfl
  | _ => simp [basicOp] at hb

/-- The state after the body. -/
def afterBody : LState := fin (fin L0 (fullD.take p6)) ((fullD.drop p6).take 2)

/-- **`whole_run` applied to the body of an elaborated invocation** (B6.7.1): from the state after
`O6`, the run of the body (two writes) keeps `Whole` and the use contract "the capture `4` stays
active", from the general preservation of `basicOp`. -/
theorem whole_along_a_body :
    (kp ((fullD.drop p6).take 2)) = [.write 4 [0], .write 6 [3]] ∧
    Whole schD afterBody.kern = true ∧ U4 afterBody.kern := by
  have h₁ : (lrun kB (fin L0 (fullD.take p6)) ((fullD.drop p6).take 2)).isSome = true := by
    decide +kernel
  have h₂ : (((fullD.drop p6).take 2).mapM kOf).isSome = true := by decide +kernel
  have hr := run_of h₁ h₂
  have hall : (kp ((fullD.drop p6).take 2)).all basicOp = true := by decide +kernel
  have hW : Whole schD (fin L0 (fullD.take p6)).kern = true := by decide +kernel
  have hU0 : U4 (fin L0 (fullD.take p6)).kern := by unfold U4; decide +kernel
  have hU : ∀ op s s', basicOp op = true → op.Step kB s (.ok s') → U4 s → U4 s' := by
    intro op s s' hb hs hu
    unfold U4 at hu ⊢
    have hlt : 4 < s.A.length := by
      cases e : s.A[4]? with
      | none => rw [e] at hu; cases hu
      | some _ => exact (List.getElem?_eq_some_iff.1 e).1
    rw [basic_keeps_auth hb hs 4 hlt]; exact hu
  obtain ⟨hw, hu⟩ := whole_run (wholePres_basic kB schD) hU hr hall hW hU0
  exact ⟨by decide +kernel, hw, hu⟩

end Ern.ControlFlow.B6.W
