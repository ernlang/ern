import Ern.ControlFlow.B4.Isolation

/-!
# B4 — the reservation property on the frozen kernel

Level 3 of block B4 (control flow design text, B4.4, B4-O05): what an `Observe` reservation
guarantees on the kernel, by general statements over `KernelOp.Step` on `S3`.

* `step_old`: every accepted step keeps the own mode and the footprint of every existing
  authority, and an authority active after it was active before (S1 §42, §60–§75).
* `no_effective_modify`: under `I1` and `I2`, an active `Observe` authority covering `l` leaves
  no authority with effective `Modify` on `l`, ancestors included (S1 §43, §50, §51).
* `resv_step` (one step): an accepted step that is not a shared write of `l` keeps the
  initialization state of `l` and creates or activates no `Modify` authority covering `l`; a `Modify` authority
  active after the step covering `l` was so before (the own mode of an already active ancestor is
  unchanged; its effective mode is not `Modify`).
* `resv_after`: if the reservation is still active after the step, `l` is usable and no authority
  has effective `Modify` on it. The form without that premise is refuted on the kernel (a witness
  module gives the run: the `O7` of the holding frame ends the reservation and the local).
* `ResvRun.preserve` (interval): on every run of accepted steps, none a shared write of `l`, along
  which the reservation stays active, including nested frames where its holder is live but not
  current, `l` stays usable, its initialization state is unchanged and no authority has effective
  `Modify` on it.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

open Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames

/-! ## Existing authorities across a step -/

/-- **An accepted step keeps the own mode and the footprint of every existing authority, and an
authority active after it was active before** (S1 §42; §60–§75 `ok` effects). -/
theorem step_old {k : K} {s s' : S3} {op : KernelOp} (hop : op.Step k s (.ok s')) {b : Nat}
    {z' : Authority} (hz : s'.A[b]? = some z') (hb : b < s.A.length) :
    ∃ z, s.A[b]? = some z ∧ z'.mode = z.mode ∧ z'.footprint = z.footprint ∧
      (z'.active = true → z.active = true) := by
  have shr : ∀ {t : S3}, Shrink s t → t.A[b]? = some z' → ∃ z, s.A[b]? = some z ∧
      z'.mode = z.mode ∧ z'.footprint = z.footprint ∧ (z'.active = true → z.active = true) :=
    fun h hz => by
      obtain ⟨z, h0, m, f, -, a⟩ := h.2 b z' hz
      exact ⟨z, h0, m, f, a⟩
  have app : ∀ {B : List Authority}, s'.A = s.A ++ B → ∃ z, s.A[b]? = some z ∧
      z'.mode = z.mode ∧ z'.footprint = z.footprint ∧ (z'.active = true → z.active = true) :=
    fun hA => ⟨z', by rw [hA, List.getElem?_append_left hb] at hz; exact hz, rfl, rfl, id⟩
  cases op with
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact app rfl
  | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact app rfl
  | release a =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨x, hx, -⟩ := hpre.active
    rw [releaseEff_eq hx] at hz
    simp only [List.getElem?_set] at hz
    split at hz
    · rename_i hj; subst hj
      split at hz
      · cases hz; exact ⟨x, hx, rfl, rfl, by simp⟩
      · rename_i hn; exact absurd hb hn
    · exact ⟨z', hz, rfl, rfl, id⟩
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact shr (shrink_map _ rfl fun z => by
      split <;> simp) hz
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact shr (shrink_rfl rfl) hz
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    rw [enter_lt hb] at hz
    obtain ⟨z, h0, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact ⟨z, h0, by split <;> rfl, by split <;> rfl, by split <;> exact id⟩
  | exit =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨z0, h0, rfl⟩ := exit_get hz
    obtain ⟨m, f, -⟩ := exitG_same s s.F.tail b z0
    exact ⟨z0, h0, m, f, exitG_active' h0⟩
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact ⟨z', hz, rfl, rfl, id⟩
  | write => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact shr (shrink_rfl rfl) hz
  | writeShared => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact shr (shrink_rfl rfl) hz
  | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact shr (shrink_rfl rfl) hz
  | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact shr (shrink_rfl rfl) hz
  | endUse =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact shr ((shrink_map _ rfl fun z => by split <;> simp).trans
      (shrink_map _ rfl fun z => by split <;> simp)) hz
  | free =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact shr ((shrink_map _ rfl fun z => by split <;> simp).trans
      (shrink_map _ rfl fun z => by split <;> simp)) hz
  | alloc => cases hop with | ok => exact app rfl
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    unfold storeEff at hz
    split at hz
    · rename_i x hx
      simp only [List.getElem?_set] at hz
      split at hz
      · rename_i hj; subst hj
        split at hz
        · cases hz; exact ⟨x, hx, rfl, rfl, id⟩
        · rename_i hn; exact absurd hb hn
      · exact ⟨z', hz, rfl, rfl, id⟩
    · exact ⟨z', hz, rfl, rfl, id⟩

/-! ## No effective `Modify` under an `Observe` cover -/

/-- An active `Observe` authority covering `l` (B4.4: the reservation, held by `f`). -/
def ObsCover (s : S3) (o l : Nat) : Prop :=
  ∃ y, s.A[o]? = some y ∧ y.active = true ∧ y.mode = .observe ∧ l ∈ y.footprint

/-- Under `I2`, the own mode of a descendant does not exceed the own mode of its ancestors
(S1 §51). -/
theorem mode_le_ancs {s : S3} (h2 : I2 s) : ∀ n j, j < n → ∀ {z : Authority} {o : Nat}
    {y : Authority}, s.A[j]? = some z → o ∈ s.ancs j → s.A[o]? = some y → z.mode.le y.mode
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, hj, z, o, y, hz, ho, hy => by
    obtain ⟨o', ho', hlt, ho''⟩ := mem_chain ho
    have hzo : z.origin = some o' := by simpa [S3.org, hz] using ho'
    obtain ⟨x', hx', hm, -, -⟩ := h2 j z o' hz hzo
    rcases ho'' with rfl | ho''
    · rw [hx'] at hy; cases hy; exact hm
    · exact Mode.le_trans hm (mode_le_ancs h2 n o' (by omega) hx' ho'' hy)

/-- **Under an active `Observe` cover of `l`, no authority has effective `Modify` on `l`**
(S1 §43, §50, §51; B4.4): not the cover (own mode `Observe`), not another authority (by `I1` the
cover would then have no effective mode, so it would have an active `Modify` descendant, which
`I2` excludes). -/
theorem no_effective_modify {s : S3} {o l : Nat} (h1 : I1 s) (h2 : I2 s) (hc : ObsCover s o l)
    (b : Nat) : effective s b l ≠ some .modify := by
  obtain ⟨y, hy, ya, ym, yl⟩ := hc
  intro hb
  by_cases hbo : b = o
  · subst hbo
    have := effective_le hy hb; rw [ym] at this; simp [Mode.le] at this
  · have hn := effective_exclusive h1 hbo hb
    rw [effective_eq hy ya yl, ym] at hn
    unfold effOf at hn
    split at hn
    · cases hn
    · split at hn
      · rename_i _ hd
        obtain ⟨j, z, hz, za, zl, zo, zm⟩ := mem_descModes.1 hd
        have := mode_le_ancs h2 (j + 1) j (Nat.lt_succ_self j) hz zo hy
        rw [zm, ym] at this; simp [Mode.le] at this
      · cases hn

/-- No `Modify` right over a place covering `l` under an active `Observe` cover (S1 §43). -/
theorem no_modify_right {s : S3} {o l : Nat} (h1 : I1 s) (h2 : I2 s) (hc : ObsCover s o l)
    {q : Nat} (hq : l ∈ footprint s.P q) : ¬ HasRight s .modify q := by
  rintro ⟨a, -, -, ha⟩
  have := ha l hq
  unfold Allows OptP at this
  split at this
  · rename_i m hm
    have : m = .modify := by cases m <;> simp_all [Mode.le]
    subst this; exact no_effective_modify h1 h2 hc a hm
  · exact this

/-! ## One step (B4.4, B4-O05) -/

/-- **One accepted step under a reservation** (B4.4, B4-O05): every accepted step keeps the
initialization state of `l` unless it is a shared write of `l` (S1 §68: a `SharedMutable` leaf
written through an authority exercisable in `Observe`, which sets it `Init`; the premise `hw`
protects only this projection), and every `Modify` authority active after the step and covering
`l` was an active `Modify` authority covering `l` before it: no `Modify` authority covering `l` is
created or activated.

Not represented: the content of `l`, other leaves, storage owned by `l`'s unit. -/
theorem resv_step {k : K} {s s' : S3} {op : KernelOp} {o l : Nat} (hinv : KInv s)
    (hc : ObsCover s o l) (hop : op.Step k s (.ok s'))
    (hw : ∀ a ls, op = .writeShared a ls → l ∉ ls) :
    s'.I l = s.I l ∧ ∀ (b : Nat) (z' : Authority), s'.A[b]? = some z' → z'.active = true → z'.mode = .modify →
      l ∈ z'.footprint → ∃ z : Authority, s.A[b]? = some z ∧ z.active = true ∧ z.mode = .modify ∧
        l ∈ z.footprint := by
  have h1 : I1 s := hinv.2.1.1.1
  have h2 : I2 s := hinv.2.1.1.2.1
  obtain ⟨y, hy, -, -, hl⟩ := id hc
  obtain ⟨hlt, hleaf⟩ := hinv.1.footprints o y hy l hl
  have hll : l ∈ footprint s.P l := by
    simp only [footprint, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hlt, hleaf, hlt, .inl rfl⟩
  have nr := fun {q : Nat} (hq : l ∈ footprint s.P q) => no_modify_right h1 h2 hc hq
  have ne := no_effective_modify h1 h2 hc
  -- the new authorities
  have hnew : ∀ (b : Nat) (z' : Authority), s'.A[b]? = some z' → z'.active = true → z'.mode = .modify →
      l ∈ z'.footprint → s.A.length ≤ b → False := by
    intro b z' hz za zm zl hb
    cases op with
    | derive src region m =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      rcases addAuth_get hz with ⟨hb', -⟩ | ⟨-, rfl⟩
      · omega
      · have := hpre.modeOK l zl
        simp only at zm; subst zm
        unfold Allows OptP at this
        split at this
        · rename_i m hm
          have : m = .modify := by cases m <;> simp_all [Mode.le]
          subst this; exact ne src hm
        · exact this
    | split src rs =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      have hz' : (s.A ++ rs.map fun r => (⟨.modify, some src, r, .frame s.top, true⟩ : Authority))[b]? =
        some z' := hz
      rw [List.getElem?_append_right hb] at hz'
      obtain ⟨rr, hrr, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hz')
      exact ne src (hpre.modifyOn rr hrr l zl)
    | enter ps ls =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      rcases enter_get hz with ⟨hb', -⟩ | ⟨-, i, -, rfl⟩
      · omega
      · have := enter_root_fp_ge zl; omega
    | alloc pr ow ls =>
      cases hop with
      | ok hst _ =>
        rcases Alloc.allocA_get hst hz with ⟨hb', -⟩ | ⟨-, rfl⟩
        · omega
        · have := Alloc.fp_new_ge zl; omega
    | release a =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      obtain ⟨x, hx, -⟩ := hpre.active
      rw [releaseEff_eq hx] at hz
      have := lt_of_getElem? hz; simp at this; omega
    | transfer =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [transferEff] at this; omega
    | depend =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [dependEff] at this; omega
    | exit =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [exitEff, length_mapI] at this; omega
    | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; have := lt_of_getElem? hz; omega
    | write =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [write3Eff] at this; omega
    | writeShared =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [write3Eff] at this; omega
    | pin =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [pinEff] at this; omega
    | unpin =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [unpinEff] at this; omega
    | endUse =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [endUseEff, cleanup, endUseS] at this; omega
    | free =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz; simp [freeEff, cleanup, freeS] at this; omega
    | store a p =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      have := lt_of_getElem? hz
      unfold storeEff at this; split at this
      · simp at this; omega
      · omega
  refine ⟨?_, fun b z' hz za zm zl => ?_⟩
  · cases op with
    | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | release a =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      unfold releaseEff; split <;> rfl
    | transfer src dst =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      have h₁ : l ∉ footprint s.P src := fun h' => nr h' hpre.srcRight
      have h₂ : l ∉ footprint s.P dst := fun h' => nr h' hpre.dstRight
      simp [transferEff, h₁, h₂]
    | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | enter ps ls =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      simp [enterEff, Nat.not_le.2 hlt]
    | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | write a ls =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      simp only [write3Eff]
      split
      · rename_i hl'; exact absurd (hpre.effectiveModify l hl') (ne a)
      · rfl
    | writeShared a ls =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      simp [write3Eff, hw a ls rfl]
    | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | endUse p =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      have : l ∉ footprint s.P p := fun h' => nr h' hpre.right
      simp [endUseEff, cleanup, endUseS, this]
    | free => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
    | alloc =>
      cases hop with
      | ok => simp [allocEff, Nat.not_le.2 hlt]
    | store a p =>
      obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
      unfold storeEff; split
      · have : l ≠ p := fun h' => nr (h' ▸ hll) hpre.right
        simp [this]
      · rfl
  · by_cases hb : b < s.A.length
    · obtain ⟨z, h0, m, f, a⟩ := step_old hop hz hb
      exact ⟨z, h0, a za, m ▸ zm, f ▸ zl⟩
    · exact (hnew b z' hz za zm zl (by omega)).elim

/-! ## After the step, and on an interval (B4.4, B4-O05) -/

/-- **If the reservation is still active after the step, `l` is usable and no authority has
effective `Modify` on it** (S1 §54 `NoDangling`, §43, §50, §51; B4.4). The premise is a fact
about the state after the step: without it the statement is refuted (the `O7` of the holding
frame ends the reservation and the local; see the witness module). -/
theorem resv_after {s : S3} {o l : Nat} (hinv : KInv s) (hc : ObsCover s o l) :
    s.Usable l ∧ ∀ b, effective s b l ≠ some .modify := by
  refine ⟨?_, no_effective_modify hinv.2.1.1.1 hinv.2.1.1.2.1 hc⟩
  obtain ⟨y, hy, ya, -, hl⟩ := hc
  obtain ⟨hlt, hleaf⟩ := hinv.1.footprints o y hy l hl
  by_cases hu : s.Usable l
  · exact hu
  · refine absurd hl (hinv.2.1.2.2 o y hy ya l hu l ?_)
    simp only [footprint, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hlt, hleaf, hlt, .inl rfl⟩

/-- A run of accepted steps, none a shared write of `l`, along which `o` stays an active `Observe` cover
of `l` (B4.4, `Flow0`: the reservation interval). The holder of `o` need not be the current frame:
nested frames are included. -/
inductive ResvRun (k : K) (o l : Nat) : S3 → List KernelOp → S3 → Prop where
  | nil (s : S3) : ResvRun k o l s [] s
  | cons {s t u : S3} {op : KernelOp} {ops : List KernelOp} : op.Step k s (.ok t) →
      (∀ a ls, op = .writeShared a ls → l ∉ ls) → ObsCover t o l → ResvRun k o l t ops u →
      ResvRun k o l s (op :: ops) u

/-- **The reservation property on its interval** (B4.4, B4-O05): from a state satisfying the
inherited invariants (`KInv`, `HeldAnchored`) where `o` is an active `Observe` cover of `l`, along
every run of accepted steps, none a shared write of `l` (S1 §68), during which `o` stays active (its holder
may be a frame that is live but not current), `l` stays usable, its initialization state is
unchanged, no authority has effective `Modify` on it, and every active `Modify` authority covering
`l` at the end was one at the start. -/
theorem ResvRun.preserve {k : K} {o l : Nat} {s s' : S3} {ops : List KernelOp}
    (hdd : DDSound k) (hrun : ResvRun k o l s ops s') (hinv : KInv s) (hh : HeldAnchored s)
    (hc : ObsCover s o l) :
    KInv s' ∧ s'.Usable l ∧ s'.I l = s.I l ∧ (∀ b, effective s' b l ≠ some .modify) ∧
      ∀ (b : Nat) (z' : Authority), s'.A[b]? = some z' → z'.active = true → z'.mode = .modify → l ∈ z'.footprint →
        ∃ z : Authority, s.A[b]? = some z ∧ z.active = true ∧ z.mode = .modify ∧ l ∈ z.footprint := by
  induction hrun with
  | nil =>
    obtain ⟨hu, he⟩ := resv_after hinv hc
    exact ⟨hinv, hu, rfl, he, fun b z' hz za zm zl => ⟨z', hz, za, zm, zl⟩⟩
  | cons hop hw hc' _ ih =>
    have hinv' := op_preserves hdd hinv hh hop
    have hh' := op_preserves_heldAnchored hinv.1 hh hop
    obtain ⟨hI, hM⟩ := resv_step hinv hc hop hw
    obtain ⟨a, b, c, d, e⟩ := ih hinv' hh' hc'
    refine ⟨a, b, c.trans hI, d, fun j z' hz za zm zl => ?_⟩
    obtain ⟨z, hz0, za0, zm0, zl0⟩ := e j z' hz za zm zl
    exact hM j z hz0 za0 zm0 zl0

end Ern.ControlFlow.B4
