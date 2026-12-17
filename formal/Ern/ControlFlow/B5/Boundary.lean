import Ern.ControlFlow.B5.EdgePlan

/-!
# B5 — no observation point in the entry interval nor before the return; composite creation (B5.5.3, B5.8.1, B5.8.2)

* `installs_phase`: in the B4 elaboration of a call, the steps that follow `O6` up to the callee
  plan are installations only: no step of another phase, so no recoverable outcome and no user
  observation point, between the boundary and the end of the installation.
* `elabEdge_tail`: the delivered-error edge ends with its delivery `O4` then `O7`: no step lies
  between them.
* `CEv`, `CPh`, `ccStep`, `ccRun`: the reference candidate of composite creation (B5.8.2) as an
  automaton over abstract events; `cc_failure_exposes_nothing`: a run that ends in a failure has
  only argument, admission and cancellation events: no construction, consumption of a source,
  yield, publication or start.

Not represented by the automaton: C5 and its checks, the destination exception, publication and
the order of events of S2 (B5.8.2 [O]; owned by block B7); the effects of the argument events are
the operations of the kernel and are not modeled here.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.ControlFlow.B4

/-- **After `O6`, only installations** (B5.5.3, B5.8.1; B4.4.2): every step `installs` produces
has an installation phase. -/
theorem installs_phase {ls : List (Option Nat × Nat)} {p0 : Nat} {roots offs : List (Option Nat)}
    {mods : List (Nat × Nat)} :
    ∀ {infos : List OInfo} {ins : List (PStep Nat)}, installs ls p0 roots offs mods infos = some ins →
      ∀ s ∈ ins, ∃ i, s.phase = .install i
  | [], ins, h, s, hs => by
    simp only [installs, Option.some.injEq] at h
    subst h; cases hs
  | o :: l, ins, h, s, hs => by
    cases hr : installs ls p0 roots offs mods l with
    | none => simp only [installs, hr, Option.bind_eq_bind, Option.bind_none] at h; cases h
    | some rest =>
      have ih := installs_phase hr
      have hcons : ∀ x, ins = x :: rest → x.phase = .install o.idx → ∃ i, s.phase = .install i :=
        fun x hx hp => by
          subst hx
          rcases List.mem_cons.1 hs with rfl | hs
          · exact ⟨_, hp⟩
          · exact ih s hs
      simp only [installs, hr, Option.bind_eq_bind, Option.bind_some] at h
      cases hb : o.mode.byValue with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq] at h
        subst h; exact ih s hs
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases ho : offs[o.param]? with
        | none => simp only [ho, Option.bind_none] at h; cases h
        | some x =>
          cases x with
          | none => simp only [ho, Option.bind_none] at h; cases h
          | some j =>
            simp only [ho] at h
            cases hrt : roots[j]? with
            | none => simp only [hrt, Option.bind_none] at h; cases h
            | some y =>
              cases y with
              | none => simp only [hrt, Option.bind_none] at h; cases h
              | some rt =>
                simp only [hrt] at h
                by_cases hm : o.mode = .moveValue
                · simp only [hm, ↓reduceIte] at h
                  cases hal : alook o.idx mods with
                  | none => simp only [hal, Option.bind_none] at h; cases h
                  | some m =>
                    simp only [hal, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                    exact hcons _ h.symm rfl
                · simp only [hm, ↓reduceIte, Option.pure_def, Option.some.injEq] at h
                  exact hcons _ h.symm rfl

/-- **No step between the final `O4` and `O7`** (B5.8.1, B5.3.3): the delivered-error edge ends
with its delivery then its exit. -/
theorem elabEdge_tail (e : IEdge) :
    ∃ p, elabEdge e = p ++ [tagged .deliver .deliver e.deliver, tagged .exit .plain .exit] :=
  ⟨acqAll e.act e.next e.protos ++ e.sub.map (fun s => ⟨s, .other, .plain⟩) ++
    [tagged .recover .discr e.discr] ++ e.extract.map (tagged .recover .extract) ++
    e.prepare.map (tagged .recover .prepare) ++ withdrawals (keysAll e.act e.next e.protos) ++
    e.close.map (tagged .close .close), rfl⟩

/-! ## Composite creation (B5.8.2) -/

/-- An abstract event of a composite creation (B5.8.2). -/
inductive CEv where
  | arg (n : Nat)
  | admitOk
  | admitFail
  | cancel
  | construct
  | consume (src : Nat)
  | yield_
  | publish
  | start
  | trap
deriving DecidableEq, Repr

/-- The phase of the reference candidate (B5.8.2): reversible preparation, admitted, building the
private destinations, yielded, failed, trapped, succeeded. -/
inductive CPh where
  | prep
  | admitted
  | building
  | yielded
  | failed
  | trapped
  | done
deriving DecidableEq, Repr

/-- **The reference candidate** (B5.8.2): arguments first; an admission failure or a selected
cancellation only in the reversible preparation, before the construction of the destinations;
then construction and consumption of the sources, the yield, publication and the start, with no
internal cancellation-handling point; a `trap` cuts anywhere; nothing follows an end. -/
def ccStep : CPh → CEv → Option CPh
  | .prep, .arg _ => some .prep
  | .prep, .admitOk => some .admitted
  | .prep, .admitFail => some .failed
  | .prep, .cancel => some .failed
  | .admitted, .cancel => some .failed
  | .admitted, .construct => some .building
  | .building, .construct => some .building
  | .building, .consume _ => some .building
  | .building, .yield_ => some .yielded
  | .yielded, .publish => some .yielded
  | .yielded, .start => some .done
  | .prep, .trap => some .trapped
  | .admitted, .trap => some .trapped
  | .building, .trap => some .trapped
  | .yielded, .trap => some .trapped
  | _, _ => none

/-- The run of the candidate on a trace of events. -/
def ccRun : CPh → List CEv → Option CPh
  | p, [] => some p
  | p, x :: l => (ccStep p x).bind fun q => ccRun q l

/-- The events of the reversible preparation. -/
def prepEv : CEv → Bool
  | .arg _ => true
  | .admitOk => true
  | .admitFail => true
  | .cancel => true
  | _ => false

theorem cc_late : ∀ (tr : List CEv) (p : CPh), p ≠ .prep → p ≠ .admitted →
    ccRun p tr = some .failed → p = .failed ∧ tr = []
  | [], p, _, _, h => by simp only [ccRun, Option.some.injEq] at h; exact ⟨h, rfl⟩
  | x :: l, p, h1, h2, h => by
    simp only [ccRun] at h
    cases hs : ccStep p x with
    | none => rw [hs] at h; cases h
    | some q =>
      rw [hs, Option.bind_some] at h
      cases p <;> cases x <;> simp only [ccStep, reduceCtorEq] at hs <;>
        first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (cases hs; exact absurd (cc_late l _ (by decide) (by decide) h).1 (by decide))

theorem cc_step_prep {p q : CPh} {x : CEv} (hp : p = .prep ∨ p = .admitted)
    (hs : ccStep p x = some q) :
    (prepEv x = true ∧ (q = .prep ∨ q = .admitted ∨ q = .failed)) ∨
      (q ≠ .prep ∧ q ≠ .admitted ∧ q ≠ .failed) := by
  rcases hp with rfl | rfl <;> cases x <;> simp only [ccStep, reduceCtorEq, Option.some.injEq] at hs <;>
    subst hs <;> simp only [prepEv, ne_eq, reduceCtorEq, not_false_eq_true, and_self, or_true,
      true_or, and_true, or_false, true_and]

/-- **A failure exposes nothing** (B5.8.2; CF-T31, CF-T32, CF-T38, CF-T60): a run of the candidate
from the preparation that ends in a failure has only events of the reversible preparation: no
construction, no consumption of a source, no yield, publication or start. -/
theorem cc_failure_exposes_nothing : ∀ (tr : List CEv) (p : CPh), (p = .prep ∨ p = .admitted) →
    ccRun p tr = some .failed → tr.all prepEv = true
  | [], _, _, _ => rfl
  | x :: l, p, hp, h => by
    simp only [ccRun] at h
    cases hs : ccStep p x with
    | none => rw [hs] at h; cases h
    | some q =>
      rw [hs, Option.bind_some] at h
      rcases cc_step_prep hp hs with ⟨hx, hq | hq | hq⟩ | ⟨h1, h2, h3⟩
      · rw [List.all_cons, hx, Bool.true_and]
        exact cc_failure_exposes_nothing l q (.inl hq) h
      · rw [List.all_cons, hx, Bool.true_and]
        exact cc_failure_exposes_nothing l q (.inr hq) h
      · subst hq
        rw [(cc_late l .failed (by decide) (by decide) h).2, List.all_cons, hx]; rfl
      · exact absurd (cc_late l q h1 h2 h).1 h3

end Ern.ControlFlow.B5
