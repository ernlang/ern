import Ern.ControlFlow.B5.Discipline
import Ern.ControlFlow.B5.Persist

/-!
# B5 — from the designation discipline to the persistence of a reservation (B5.5.1–B5.5.3)

General statements linking an annotated plan (`Ern.ControlFlow.B5.Discipline`) and the kernel
(`Ern.ControlFlow.B5.Persist`), for one context and sequential execution. No witness base and no
corpus executor are imported.

* `toMode`, `kop`: the kernel operation a plan operation denotes (S1 §60–§75).
* `breaks_desig`: a kernel operation that breaks a reservation designates it in the plan.
* `depth_kop_cons`, `depth_append`: the frame depth of a rendered plan.
* `dueOK_pre`, `desigFrom_at`, `dueOK_end`: what the discipline gives on a prefix of the interval
  of a reservation and at its own end.
* `plan_persist`: on every accepted prefix of the interval of a reservation of a plan that
  satisfies the discipline, from a state satisfying the inherited invariants, the reservation is
  `Due` for its creating frame, the stack is the creating stack with the nested frames of the
  prefix on top.
* `plan_release_at_end`: at an own end in the owner frame the creating frame is current again and
  the reservation satisfies the five components of `ReleasePre`; `plan_release_list` applies the
  list theorem to the due reservations of one owner frame.

Premises: the plan satisfies the discipline (callee bodies reached included, since the plan is
flat); the plan's fresh identity of the reservation is the kernel's (`r.ident = s.A.length`); the
inherited invariants at acquisition (`KInv`, `HeldAnchored`) and `AnchorsExist`; `DDSound k`; the
run consists of the steps of the plan only (no other context). The correspondence of declared and
real witnesses (`witMatchAll`) is not needed: the discipline reads the real authority operands.
Not represented: interference (B7), S1 §62.5, events.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.MemoryModel.Access Ern.ControlFlow.B4

/-- The kernel mode of a requested mode (S1 §42). -/
def toMode : KMode → Mode
  | .observe => .observe
  | .modify => .modify

/-- The kernel operation a plan operation denotes (S1 §60–§75). -/
def kop : KOp Nat → KernelOp
  | .derive s r m => .derive s r (toMode m)
  | .split s rs => .split s rs
  | .release a => .release a
  | .transfer s d => .transfer s d
  | .depend q x => .depend q x
  | .enter ps ls => .enter ps ls
  | .exit => .exit
  | .read a ls => .read a ls
  | .write a ls => .write a ls
  | .writeShared a ls => .writeShared a ls
  | .pin p => .pin p
  | .unpin o => .unpin o
  | .endUse p => .endUse p
  | .free p a => .free p a
  | .alloc pr ow ls => .alloc pr ow ls
  | .store a p => .store a p

/-- The kernel operations of an annotated plan. -/
def kops (l : List AStep) : List KernelOp := l.map fun x => kop x.st.op

/-- **A kernel operation that breaks a reservation designates it** (B5.5.2): its identity is an
authority operand of the plan operation. -/
theorem breaks_desig {a : Nat} {o : KOp Nat} (h : Breaks a (kop o)) : a ∈ o.auths := by
  cases o <;> simp_all [kop, Breaks, KOp.auths]

/-- A step that does not designate `a` does not break it. -/
theorem not_breaks {a : Nat} {s : PStep Nat} (h : stepDesig a s = false) : ¬ Breaks a (kop s.op) := by
  intro hb
  have hm := breaks_desig hb
  simp only [stepDesig, Bool.or_eq_false_iff] at h
  have hc : s.op.auths.contains a = true := List.contains_iff_mem.2 hm
  rw [hc] at h
  cases h.1

/-- The frame depth of a rendered operation (S1 §72, §73). -/
theorem depth_kop_cons (o : KOp Nat) (l : List KernelOp) (d : Nat) :
    Depth d (kop o :: l) = match depthStep o d with
      | some d' => Depth d' l
      | none => none := by
  cases o <;> cases d <;> rfl

/-- The frame depth of a concatenation. -/
theorem depth_append : ∀ (l₁ l₂ : List KernelOp) (d : Nat),
    Depth d (l₁ ++ l₂) = (Depth d l₁).bind fun e => Depth e l₂
  | [], _, _ => rfl
  | o :: l, l₂, d => by
    cases o with
    | enter ps ls => exact depth_append l l₂ (d + 1)
    | exit => cases d with
      | zero => rfl
      | succ d => exact depth_append l l₂ d
    | _ => cases d <;> exact depth_append l l₂ _

/-- **The discipline on a prefix of the interval** (B5.5.2): before the own end, no step
designates the reservation and the frame depth stays defined; the rest of the interval satisfies
the check at the reached depth. -/
theorem dueOK_pre {r : RKey} : ∀ (pre more : List AStep) (d : Nat),
    dueOK r d (pre ++ more) = true → (∀ x ∈ pre, x.endsR r = false) →
    (∀ x ∈ pre, stepDesig r.ident x.st = false) ∧
      ∃ e, Depth d (kops pre) = some e ∧ dueOK r e more = true
  | [], _, d, h, _ => ⟨(fun _ hx => nomatch hx), d, rfl, h⟩
  | x :: pre, more, d, h, hn => by
    have hx := hn x List.mem_cons_self
    simp only [List.cons_append, dueOK, hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨hd, h⟩ := h
    have hk : Depth d (kops (x :: pre)) =
        match depthStep x.st.op d with
        | some d' => Depth d' (kops pre)
        | none => none := depth_kop_cons x.st.op (kops pre) d
    cases hs : depthStep x.st.op d with
    | none => rw [hs] at h; cases h
    | some d' =>
      rw [hs] at h hk
      obtain ⟨h1, e, he, h2⟩ := dueOK_pre pre more d' h fun y hy => hn y (List.mem_cons_of_mem _ hy)
      refine ⟨fun y hy => ?_, e, hk.trans he, h2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hd
      · exact h1 y hy

/-- **At the own end** (B5.5.1, B5.5.2): the discipline places it in the owner frame and gives it
its shape. -/
theorem dueOK_end {r : RKey} {d : Nat} {x : AStep} {more : List AStep}
    (h : dueOK r d (x :: more) = true) (hx : x.endsR r = true) : d = 0 ∧ x.endShape r = true := by
  simp only [dueOK, hx, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- **At an acquisition** (B5.5.2): a plan satisfying `desigFrom` acquires the reservation by an
`O1 Observe` from another identity, and its interval satisfies `dueOK` from depth `0`. -/
theorem desigFrom_at {r : RKey} {x : AStep} : ∀ (pre rest : List AStep),
    desigFrom (pre ++ x :: rest) = true → x.role = .acquire r →
    (∃ src fp, x.st.op = .derive src fp .observe ∧ src ≠ r.ident) ∧ dueOK r 0 rest = true
  | [], rest, h, hr => by
    simp only [List.nil_append, desigFrom, Bool.and_eq_true] at h
    obtain ⟨h, -⟩ := h
    rw [hr] at h
    revert h
    cases hop : x.st.op with
    | derive src fp m =>
      cases m with
      | observe =>
        intro h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        exact ⟨⟨src, fp, rfl, h.1⟩, h.2⟩
      | modify => intro h; cases h
    | _ => intro h; cases h
  | y :: pre, rest, h, hr => by
    simp only [List.cons_append, desigFrom, Bool.and_eq_true] at h
    exact desigFrom_at pre rest h.2 hr

/-- **Persistence of a reservation of a disciplined plan** (B5.5.1, B5.5.2, B5.5.3; S1
§57–§75). Premises: the inherited invariants at the state `s` of acquisition (`KInv`, preserved
by `op_preserves`; `HeldAnchored`, preserved by `op_preserves_heldAnchored`), `AnchorsExist`
(preserved by `anchorsExist_step`), `DDSound k`; the plan's fresh identity of the reservation is
the kernel's; the plan satisfies the discipline after its acquisition (`dueOK r 0`); the run
consists of the acquisition, then of the steps of a prefix of the interval before the own end.
Conclusion: the reservation is `Due` for the frame current at acquisition, and the stack is the
stack after acquisition with the nested frames of the prefix on top. No premise states its
activity, holder, descendants or anchors. -/
theorem plan_persist {k : K} (hdd : DDSound k) {s s₁ t : S3} {r : RKey} {src : Nat}
    {fp : List Nat} (hinv : KInv s) (hh : HeldAnchored s) (he : AnchorsExist s)
    (hid : r.ident = s.A.length)
    (h₁ : (KernelOp.derive src fp .observe).Step k s (.ok s₁))
    {pre more : List AStep} (hdue : dueOK r 0 (pre ++ more) = true)
    (hpre : ∀ x ∈ pre, x.endsR r = false) (hrun : ORun k s₁ (kops pre) t) :
    Due t r.ident s.top ∧ ∃ e fs, t.F = fs ++ s₁.F ∧ fs.length = e ∧ dueOK r e more = true := by
  obtain ⟨hdp, rfl⟩ := Guarded.ok_iff.1 h₁
  obtain ⟨hnd, e, hD, hmore⟩ := dueOK_pre pre more 0 hdue hpre
  have hd0 : Due (deriveEff s src fp .observe) r.ident s.top := hid ▸ due_acquire hinv.1 he hdp
  have hinv₁ := op_preserves hdd hinv hh h₁
  have hh₁ := op_preserves_heldAnchored hinv.1 hh h₁
  have hG : (deriveEff s src fp .observe).F.head? = some s.top := by
    show s.F.head? = some (s.F.headD 0)
    obtain ⟨hne, -, -⟩ := hinv.1.frames
    cases hF : s.F with
    | nil => exact absurd hF hne
    | cons x l => rfl
  have hbr : ∀ op ∈ kops pre, ¬ Breaks r.ident op := by
    intro op hop
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hop
    exact not_breaks (hnd x hx)
  obtain ⟨-, -, hdue', fs, hfs, hfl⟩ :=
    due_run hdd hG hrun hinv₁ hh₁ hd0 ⟨[], rfl, rfl⟩ hbr hD
  exact ⟨hdue', e, fs, hfs, hfl, hmore⟩

/-- **At an own end the owner frame is current and the reservation is releasable** (B5.5.1,
B5.5.3; S1 §62.1–§62.4): under the premises of `plan_persist`, when the next step of the plan is
the own end of the reservation, the frame current at acquisition is current again and the five
components of `ReleasePre` hold. Neither `ReleasePre` nor the success of an `O3` is a premise. -/
theorem plan_release_at_end {k : K} (hdd : DDSound k) {s s₁ t : S3} {r : RKey} {src : Nat}
    {fp : List Nat} (hinv : KInv s) (hh : HeldAnchored s) (he : AnchorsExist s)
    (hid : r.ident = s.A.length)
    (h₁ : (KernelOp.derive src fp .observe).Step k s (.ok s₁))
    {pre more : List AStep} {x : AStep} (hdue : dueOK r 0 (pre ++ x :: more) = true)
    (hpre : ∀ y ∈ pre, y.endsR r = false) (hx : x.endsR r = true)
    (hrun : ORun k s₁ (kops pre) t) :
    Due t r.ident s.top ∧ t.top = s.top ∧ ReleasePre t r.ident ∧ x.endShape r = true := by
  obtain ⟨hd, e, fs, hfs, hfl, hm⟩ := plan_persist hdd hinv hh he hid h₁ hdue hpre hrun
  obtain ⟨he0, hsh⟩ := dueOK_end hm hx
  subst he0
  have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero hfl
  subst hfs0
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h₁
  have ht : t.top = s.top := by
    show t.F.headD 0 = s.F.headD 0
    rw [hfs]; rfl
  exact ⟨hd, ht, due_releasePre hd ht, hsh⟩

/-- **The due reservations of one owner frame at an interrupted edge** (B5.5.3, B5.5.4): if each
of a list of distinct reservations is `Due` with the owner frame current, the list is releasable:
`release_list_reverse` gives the run of the withdrawals in reverse order of acquisition. -/
theorem plan_release_list {t : S3} {f : Nat} {l : List Nat} (hn : l.Nodup)
    (h : ∀ a ∈ l, Due t a f) (ht : t.top = f) :
    ReleaseRun t l.reverse (releaseAll t l.reverse) :=
  release_list_reverse (due_release_list hn h ht)

end Ern.ControlFlow.B5
