import Ern.ControlFlow.B6.Adapter
import Ern.ControlFlow.B5.PlanKernel

/-!
# B6 — own storage on the kernel: persistence until the `O8`, and its effect (B6.3.3, B6.3.4, B6.17.4; S1 §65)

Level 3 of block B6 of the control flow design text: kernel statements on the reservation of an
observation field that its own `O8` stores.

* `srun_orun`: a run of a symbolic plan is a run `ORun` of block B5 over the instantiated kernel
  operations.
* `own_persist`: the reservation stays `Due` (active, observation, derived, held by its creating
  frame, without descendant, anchoring nothing) on every accepted prefix of the segment after its
  `O1` and strictly before its own `O8`, under the exact premises of `plan_persist` of block B5
  with an empty suffix. The own storage is a `Breaks` of block B5, so the persistence stops at the
  step before the `O8`.
* `own_store_held`: when the owner frame is current again at the `O8`, the component §65.1 of
  `StorePre` holds; it is the only component of S1 §65 that follows from `Due`.
* `store_effect`: the effect of an accepted `O8` on the stored authority (the only statement that
  assumes the transition succeeded): unchanged activity, mode, origin and footprint, held by the
  target leaf, anchored there, the leaf initialized, no identity created.

Not derived here: `dueOK` on the segment of an elaborated plan (computed on instances), the
components §65.2–§65.5 of `StorePre` (usable leaf, `Modify` right on it, no other active authority
held by it, no cover of the target, anchor order, target kept), which stay premises or are read on
the execution.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.MemoryModel.Access
open Ern.ControlFlow.B4 (PStep)
open Ern.ControlFlow.B5 (kop kops RKey AStep dueOK ORun Due AnchorsExist plan_persist)

variable {k : K}

/-- **A run of a symbolic plan is a run of block B5** over the kernel operations it instantiates
(B6.3.4; B5.5.3). -/
theorem srun_orun {t t' : Tbl} {s s' : S3} {xs : List SStep} (h : SRun k t s xs t' s') :
    ∃ sts : List (PStep Nat), sts.length = xs.length ∧ ORun k s (sts.map (kop ·.op)) s' := by
  induction h with
  | nil => exact ⟨[], rfl, .nil _⟩
  | cons st _ hs _ ih =>
    obtain ⟨sts, hl, hr⟩ := ih
    exact ⟨st :: sts, by simp [hl], .cons hs hr⟩

/-- **Persistence of the reservation of an observation field until its own `O8`** (B6.3.3,
B6.3.4, B6.17.4; B5.5.1–B5.5.3). Premises, those of `plan_persist` with an empty suffix: `DDSound`,
`KInv`, `HeldAnchored` and `AnchorsExist` at the state of acquisition; the key's identity is the
fresh identity of the `O1`; the segment `seg`, the steps after the `O1` and strictly before the own
`O8`, satisfies `dueOK` and contains no own end; the run of `seg` is accepted. Conclusion: the
reservation is `Due` for the frame current at acquisition, and the frames opened by the segment
sit on top of the stack after acquisition. Neither the success nor the legality of the `O8` is a
premise. -/
theorem own_persist (hdd : DDSound k) {s s₁ t : S3} {r : RKey} {src : Nat} {fp : List Nat}
    (hinv : KInv s) (hh : HeldAnchored s) (he : AnchorsExist s) (hid : r.ident = s.A.length)
    (h₁ : (KernelOp.derive src fp .observe).Step k s (.ok s₁)) {seg : List AStep}
    (hdue : dueOK r 0 seg = true) (hseg : ∀ x ∈ seg, x.endsR r = false)
    (hrun : ORun k s₁ (kops seg) t) :
    Due t r.ident s.top ∧ ∃ fs, t.F = fs ++ s₁.F := by
  obtain ⟨hD, e, fs, hF, -, -⟩ :=
    plan_persist (more := []) hdd hinv hh he hid h₁ (by simpa using hdue) hseg hrun
  exact ⟨hD, fs, hF⟩

/-- **At its own `O8`, a due reservation whose owner frame is current satisfies §65.1** (S1 §65.1;
B6.3.4): active, derived, held by the current frame. -/
theorem own_store_held {t : S3} {a f : Nat} (hD : Due t a f) (htop : t.top = f) :
    OptP (t.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame t.top) False := by
  obtain ⟨y, hy, hact, -, horg, hhold⟩ := hD.entry
  simp only [OptP, hy]
  exact ⟨hact, horg, htop ▸ hhold⟩

/-- **The effect of an accepted own `O8`** (S1 §65, `ok` effect; B6.3.4): the stored authority
keeps its activity, mode, origin and footprint, is held by the target, is anchored at the target
after its former anchors, the target is initialized, and no identity is created. -/
theorem store_effect {s s' : S3} {a p : Nat} (h : (KernelOp.store a p).Step k s (.ok s')) :
    ∃ y, s.A[a]? = some y ∧ s'.A[a]? = some { y with holder := .place p } ∧
      s'.D p = s.D p ++ [a] ∧ s'.I p = .init ∧ s'.A.length = s.A.length ∧
      s'.P.length = s.P.length := by
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  have hd := hpre.derivedHeld
  cases hy : s.A[a]? with
  | none => simp [OptP, hy] at hd
  | some y =>
    have ha : a < s.A.length := (List.getElem?_eq_some_iff.1 hy).1
    have hya : s.A[a] = y := (List.getElem?_eq_some_iff.1 hy).2
    refine ⟨y, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [storeEff, ha, hya]

end Ern.ControlFlow.B6
