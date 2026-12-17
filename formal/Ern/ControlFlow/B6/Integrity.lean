import Ern.ControlFlow.B5.Persist

/-!
# B6 — integrity of an environment on the returns of a non-consuming invocation (B6.7.1, B6.4.3)

* `WField`, `Whole`: the schema of an environment as its represented leaves, and the integrity of
  the environment at its current place (B6.7.1, B6.4.3): every required leaf is `Init`, and each
  pointer leaf holds an active authority of the own mode and target the instantiated schema gives,
  anchored in that leaf. The identity of the authority is not fixed, so a legal replacement keeps
  `Whole`; exclusivity over the environment is not required.
* `WholePres`: the named condition of preservation by one kernel operation of a class.
* `whole_run`: along an accepted run of operations of the class, `Whole` and a use contract `U`,
  given as an explicitly instantiated hypothesis with its own preservation condition, hold at the
  end if they hold at the start.
* `basicOp`, `wholePres_basic`: the condition is inhabited by `read`, `write`, `derive` and
  `depend`, for every schema and every kernel.

Not represented: contents and types of the values (`ContractUse` is the parameter `U`), owned
resources and nested parts other than as their listed leaves, the frame operations `O6`, `O7` and
the other operations (they are checked on instances only), deferred actions, the relation between
predicted and real states of the exits, and every invocation: `Whole` mentions none and does not
suffice to invoke again (B6.7.3).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.MemoryModel.Access
open Ern.ControlFlow.B5 (ORun)

/-- A represented field of an environment schema, at the current place of the environment
(B6.7.1, B6.4.3): value leaves, or a pointer leaf with the own mode and the target footprint of the
instantiated schema. -/
inductive WField where
  | val (leaves : List Nat)
  | ptr (leaf : Nat) (m : Mode) (fp : List Nat)
deriving DecidableEq, Repr

/-- The authority `a` is held by the leaf `l`, active, of mode `m` and footprint `fp`, and anchored
in `l` (S1 §43, §65). -/
def holdsAt (s : S3) (l : Nat) (m : Mode) (fp : List Nat) (a : Nat) : Bool :=
  match s.A[a]? with
  | some y => y.active && y.holder == .place l && y.mode == m && y.footprint == fp &&
      (s.D l).contains a
  | none => false

/-- One field holds in `s`. -/
def WField.ok (s : S3) : WField → Bool
  | .val ls => ls.all fun l => s.I l == .init
  | .ptr l m fp => s.I l == .init && (List.range s.A.length).any (holdsAt s l m fp)

/-- **`Whole`** (B6.7.1, B6.4.3): every field of the schema holds at the current place. -/
def Whole (sch : List WField) (s : S3) : Bool := sch.all (·.ok s)

/-- **`WholePres`**, the named condition of preservation (B6.7.1): every accepted operation of the
class `ok` keeps `Whole`. -/
def WholePres (k : K) (sch : List WField) (ok : KernelOp → Bool) : Prop :=
  ∀ op s s', ok op = true → op.Step k s (.ok s') → Whole sch s = true → Whole sch s' = true

/-- **Integrity along a run** (B6.7.1): under `WholePres` for the class and the preservation of the
use contract `U` by the class, an accepted run of operations of the class keeps `Whole ∧ U`. -/
theorem whole_run {k : K} {sch : List WField} {ok : KernelOp → Bool} {U : S3 → Prop}
    (hW : WholePres k sch ok)
    (hU : ∀ op s s', ok op = true → op.Step k s (.ok s') → U s → U s') :
    ∀ {s t : S3} {ops : List KernelOp}, ORun k s ops t → ops.all ok = true →
      Whole sch s = true → U s → Whole sch t = true ∧ U t := by
  intro s t ops h
  induction h with
  | nil => exact fun _ h1 h2 => ⟨h1, h2⟩
  | cons hs _ ih =>
    intro hall h1 h2
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact ih hall.2 (hW _ _ _ hall.1 hs h1) (hU _ _ _ hall.1 hs h2)

/-- The class of `read`, `write`, `derive` and `depend` (S1 §60, §64, §66, §67). -/
def basicOp : KernelOp → Bool
  | .read .. | .write .. | .derive .. | .depend .. => true
  | _ => false

/-- A field is kept when `I` keeps `Init`, the authorities keep their prefix and the anchors keep
their members. -/
theorem WField.ok_mono {s s' : S3} (f : WField)
    (hI : ∀ l, s.I l = .init → s'.I l = .init)
    (hA : ∀ a, a < s.A.length → a < s'.A.length ∧ s'.A[a]? = s.A[a]?)
    (hD : ∀ l a, a ∈ s.D l → a ∈ s'.D l) (h : f.ok s = true) : f.ok s' = true := by
  cases f with
  | val ls =>
    simp only [WField.ok, List.all_eq_true, beq_iff_eq] at h ⊢
    exact fun l hl => hI l (h l hl)
  | ptr l m fp =>
    simp only [WField.ok, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h ⊢
    obtain ⟨hi, a, ha, hh⟩ := h
    refine ⟨hI l hi, a, (hA a ha).1, ?_⟩
    unfold holdsAt at hh ⊢
    rw [(hA a ha).2]
    revert hh
    cases s.A[a]? with
    | none => simp
    | some y =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
      exact fun ⟨h1, h2⟩ => ⟨h1, hD l a h2⟩

/-- `Whole` is kept under the same conditions. -/
theorem whole_mono {s s' : S3} (sch : List WField)
    (hI : ∀ l, s.I l = .init → s'.I l = .init)
    (hA : ∀ a, a < s.A.length → a < s'.A.length ∧ s'.A[a]? = s.A[a]?)
    (hD : ∀ l a, a ∈ s.D l → a ∈ s'.D l) (h : Whole sch s = true) : Whole sch s' = true := by
  simp only [Whole, List.all_eq_true] at h ⊢
  exact fun f hf => f.ok_mono hI hA hD (h f hf)

/-- **`WholePres` is inhabited** (B6.7.1; S1 §60, §64, §66, §67): `read` leaves the state,
`write` only makes leaves `Init`, `derive` appends an authority and `depend` appends an anchor. -/
theorem wholePres_basic (k : K) (sch : List WField) : WholePres k sch basicOp := by
  intro op s s' hok hstep hw
  cases op with
  | read a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hstep
    exact hw
  | write a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hstep
    refine whole_mono (s := s) sch (fun l hl => ?_) (fun a ha => ⟨ha, rfl⟩) (fun _ _ h => h) hw
    simp only [write3Eff]
    split <;> simp_all
  | derive src r m =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hstep
    refine whole_mono (s := s) sch (fun _ h => h) (fun a ha => ⟨?_, ?_⟩) (fun _ _ h => h) hw
    · simp [deriveEff, S3.addAuth]; omega
    · simp only [deriveEff, S3.addAuth]
      exact List.getElem?_append_left ha
  | depend q x =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hstep
    refine whole_mono (s := s) sch (fun _ h => h) (fun a ha => ⟨ha, rfl⟩) (fun l a h => ?_) hw
    simp only [dependEff]
    split <;> simp_all
  | _ => simp [basicOp] at hok

end Ern.ControlFlow.B6
