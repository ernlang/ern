import Ern.ControlFlow.B5.PlanKernel

/-!
# B5 — the reservation property of block B4 derived on the interval (B5.5.1; B4.4)

`Ern.ControlFlow.B4.ResvRun.preserve` takes as premise a run along which the reservation stays an
active `Observe` cover after every step (`ResvRun`). Under the premises of persistence, B5
derives that cover instead of assuming it, then applies the theorem of B4 with its exact premises.

* `due_resvRun`: on every run of accepted steps that does not break the reservation, does not
  close its owner frame and contains no shared write of the leaf `l` of its footprint, the run is
  a `ResvRun` of the reservation on `l`.
* `plan_resv`: under the premises of `plan_persist`, on every prefix of the interval of a
  reservation containing no shared write of `l`, `l` stays usable, its initialization state is
  unchanged and no authority has effective `Modify` on it (B4.4, `ResvRun.preserve`).

Not represented: S1 §62.5, interference (B7), the content of `l`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.MemoryModel.Access Ern.ControlFlow.B4

/-- **The run is a `ResvRun`** (B5.5.1; B4.4): under the premises of `due_run`, for a leaf `l` of
the footprint of the reservation and a run with no shared write of `l`, the reservation is an
active `Observe` cover of `l` after every step. -/
theorem due_resvRun {k : K} {a f l : Nat} (hdd : DDSound k) {G : List Nat}
    (hG : G.head? = some f) :
    ∀ {s s' : S3} {ops : List KernelOp} {d e : Nat}, ORun k s ops s' → KInv s →
      HeldAnchored s → Due s a f → (∃ fs, s.F = fs ++ G ∧ fs.length = d) →
      (∀ op ∈ ops, ¬ Breaks a op) → Depth d ops = some e →
      (∀ op ∈ ops, ∀ a' ls, op = .writeShared a' ls → l ∉ ls) → l ∈ s.afp a →
      ResvRun k a l s ops s' := by
  intro s s' ops d e hrun
  induction hrun generalizing d with
  | nil s => intros; exact .nil s
  | @cons s t u op ops hop hrest ih =>
    intro hinv hh hd hF hn hD hw hl
    have hD' : Depth d ([op] ++ ops) = some e := hD
    rw [depth_append] at hD'
    cases h1 : Depth d [op] with
    | none => rw [h1] at hD'; cases hD'
    | some d' =>
      rw [h1] at hD'
      obtain ⟨hinv', hh', hd', hF'⟩ := due_run hdd hG (.cons hop (.nil t)) hinv hh hd hF
        (fun o ho => hn o (by simp only [List.mem_singleton] at ho; subst ho; exact List.mem_cons_self)) h1
      obtain ⟨y, hy, -⟩ := hd.entry
      have hl' : l ∈ y.footprint := by simpa [S3.afp, hy] using hl
      obtain ⟨y', hy', ya', ym', -, -⟩ := hd'.entry
      obtain ⟨z, hz, -, hfz, -⟩ := step_old hop hy' (lt_of_getElem? hy)
      rw [hy] at hz; cases hz
      have hlt : l ∈ y'.footprint := hfz ▸ hl'
      refine .cons hop (hw op List.mem_cons_self) ⟨y', hy', ya', ym', hlt⟩ ?_
      exact ih hinv' hh' hd' hF' (fun o ho => hn o (List.mem_cons_of_mem _ ho)) hD'
        (fun o ho => hw o (List.mem_cons_of_mem _ ho)) (by simp [S3.afp, hy', hlt])

/-- **The reservation property on the interval of a disciplined plan** (B5.5.1; B4.4,
`ResvRun.preserve`): under the premises of `plan_persist`, for a leaf `l` of the footprint of the
acquisition and a prefix of the interval with no shared write of `l`, at the end of the prefix `l`
is usable, its initialization state is that after the acquisition, and no authority has effective
`Modify` on it. -/
theorem plan_resv {k : K} (hdd : DDSound k) {s s₁ t : S3} {r : RKey} {src l : Nat}
    {fp : List Nat} (hinv : KInv s) (hh : HeldAnchored s) (he : AnchorsExist s)
    (hid : r.ident = s.A.length)
    (h₁ : (KernelOp.derive src fp .observe).Step k s (.ok s₁))
    {pre more : List AStep} (hdue : dueOK r 0 (pre ++ more) = true)
    (hpre : ∀ x ∈ pre, x.endsR r = false) (hrun : ORun k s₁ (kops pre) t) (hl : l ∈ fp)
    (hw : ∀ op ∈ kops pre, ∀ a' ls, op = .writeShared a' ls → l ∉ ls) :
    t.Usable l ∧ t.I l = s₁.I l ∧ ∀ b, effective t b l ≠ some .modify := by
  obtain ⟨hdp, rfl⟩ := Guarded.ok_iff.1 h₁
  obtain ⟨hnd, e, hD, -⟩ := dueOK_pre pre more 0 hdue hpre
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
  have hafp : l ∈ (deriveEff s src fp .observe).afp r.ident := by
    rw [hid]; simp [S3.afp, deriveEff, S3.addAuth, hl]
  have hR := due_resvRun hdd hG hrun hinv₁ hh₁ hd0 ⟨[], rfl, rfl⟩ hbr hD hw hafp
  obtain ⟨y, hy, ya, ym, -, -⟩ := hd0.entry
  have hc : ObsCover (deriveEff s src fp .observe) r.ident l := by
    refine ⟨y, hy, ya, ym, ?_⟩
    simpa [S3.afp, hy] using hafp
  obtain ⟨-, hu, hI, hE, -⟩ := ResvRun.preserve hdd hR hinv₁ hh₁ hc
  exact ⟨hu, hI, hE⟩

end Ern.ControlFlow.B5
