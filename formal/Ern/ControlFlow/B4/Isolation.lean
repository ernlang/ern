import Ern.MemoryModel.Access.Main

/-!
# B4 — isolation of the result destination, per-leaf protection

Level 3 of block B4 (control flow design text, B4.5 and B4.6, `Isolation de D`): what the frozen
kernel guarantees, by general statements over `KernelOp.Step` on `S3`.

* `effective_none_of_modify_desc` (B4.5, C3): while an active `Modify` derivative covers a leaf
  and descends from an authority, the effective mode of that authority on that leaf is absent.
* `RInv` (B4.6, D3 step 1): the result authority `r` is active, of own mode `Modify`, derived,
  covers the leaf `l`, is held by the frame `f` of the stack, and no active descendant of `r`
  covers `l`.
* `rinv_effective`, `rinv_exclusive`, `rinv_grounds` (D3 step 2): under `I1`, `r` has effective
  `Modify` on `l`, every other authority has no effective mode there, and every right over a place
  covering `l`, in either mode, is grounded by `r`.
* `endUse_chain`, `free_chain` (D3 step 3): an accepted `endUse` or `free` that ends `l` has an
  authority grounding its right whose exercise chain contains `r` (S1 §69.2, §70.3).
* `rinv_step`, `init_step`, `usable_of_rinv`, `NoUseRun.preserve` (D3 steps 1 and 4): an accepted
  step that does not use `r` keeps the invariant, the initialization state of `l` and its
  usability; on every run of such steps they are kept.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

open Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames

/-! ## Per-leaf protection (B4.5, C3) -/

/-- **Per-leaf protection** (S1 §43; B4.5, B4-O07): while an active `Modify` authority `j`
covers the leaf `p` and descends from `a`, the effective mode of `a` on `p` is absent, whatever
the own mode of `a`. -/
theorem effective_none_of_modify_desc {s : S3} {a j p : Nat} {y : Authority}
    (hj : s.A[j]? = some y) (hy : y.active = true) (hm : y.mode = .modify) (hp : p ∈ y.footprint)
    (ha : a ∈ s.ancs j) : effective s a p = none := by
  have hd : Mode.modify ∈ descModes s a p := mem_descModes.2 ⟨j, y, hj, hy, hp, ha, hm⟩
  unfold effective
  split
  · split
    · simp [effOf, hd, List.ne_nil_of_mem hd]
    · rfl
  · rfl

/-! ## The invariant of the result authority (B4.6, D3 step 1) -/

/-- The invariant of the result authority `r` on the leaf `l` of the destination, held by the
frame `f` (B4.6, `Isolation de D`): `r` is active, of own mode `Modify`, derived, covers `l`, is
held by `f`, `f` is on the stack, and no active descendant of `r` covers `l`.

Not represented: the content of `l` (B1 content model), the anchors `D` of the destination, its
ownership and its pins. -/
structure RInv (s : S3) (r l f : Nat) : Prop where
  auth : ∃ y, s.A[r]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.origin ≠ none ∧
    l ∈ y.footprint ∧ y.holder = .frame f
  noDesc : ∀ j z, s.A[j]? = some z → z.active = true → l ∈ z.footprint → r ∈ s.ancs j → False
  live : f ∈ s.F

/-- **`r` has effective `Modify` on `l`** (S1 §43, case 2; B4.6). -/
theorem rinv_effective {s : S3} {r l f : Nat} (h : RInv s r l f) :
    effective s r l = some .modify := by
  obtain ⟨y, hy, ha, hm, -, hl, -⟩ := h.auth
  rw [effective_eq hy ha hl, hm]
  have : descModes s r l = [] := by
    apply nil_of_forall_not_mem; intro m hm'
    obtain ⟨j, z, hz, za, zl, zr, -⟩ := mem_descModes.1 hm'
    exact h.noDesc j z hz za zl zr
  simp [effOf, this]

/-- **Exclusivity on the leaf** (S1 §50 `I1`, §43; B4.6, D3 step 2): every other authority has no
effective mode on `l`. -/
theorem rinv_exclusive {s : S3} {r l f b : Nat} (h1 : I1 s) (h : RInv s r l f) (hb : b ≠ r) :
    effective s b l = none :=
  effective_exclusive h1 (Ne.symm hb) (rinv_effective h)

/-- **Unique means of exercise** (S1 §43, §50; B4.6, D3 step 2): every authority grounding a
right, in either mode, over a place covering `l` is `r`. -/
theorem rinv_grounds {s : S3} {r l f : Nat} (h1 : I1 s) (h : RInv s r l f) {m : Mode} {q g : Nat}
    (hg : Grounds s m q g) (hl : l ∈ footprint s.P q) : g = r := by
  by_cases hne : g = r
  · exact hne
  · have := hg.2.2 l hl
    rw [rinv_exclusive h1 h hne] at this
    exact this.elim

/-- The holder of `r` survives the ends of `endUse` and `free`: it is a frame of the stack. -/
theorem rinv_holder {s : S3} {r l f : Nat} (h : RInv s r l f) :
    ∃ y, s.A[r]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ l ∈ y.footprint ∧
      y.holder = .frame f := by
  obtain ⟨y, hy, ha, -, ho, hl, hh⟩ := h.auth
  exact ⟨y, hy, ha, ho, hl, hh⟩

/-- **An accepted `endUse` that ends `l` exercises `r` through its chain** (S1 §69.2; B4.6, D3
step 3): some authority grounding its `Modify` right over the place has `r` in its exercise chain
(`r` itself or one of its origins). -/
theorem endUse_chain {k : K} {s : S3} {r l f p : Nat} (h : RInv s r l f) (hpre : EndUsePre k s p)
    (hl : EndingLeaf s p l) : ∃ g, Grounds s .modify p g ∧ RightChain s g r := by
  obtain ⟨g, -, hg, hall⟩ := hpre.access
  obtain ⟨y, hy, ha, ho, hly, hh⟩ := rinv_holder h
  refine ⟨g, hg, ?_⟩
  have hr : r ∈ List.range s.A.length := List.mem_range.2 (lt_of_getElem? hy)
  rcases hall r hr with hc | hok
  · exact hc
  · exfalso
    unfold EndUseAccessOK at hok; rw [hy] at hok
    rcases hok ha ho ⟨l, hly, hl⟩ with hin | hlive
    · rw [hh] at hin; exact hin
    · rw [hh] at hlive; exact hlive h.live

/-- **An accepted `free` that ends `l` exercises `r` through its chain** (S1 §70.3; B4.6, D3 step
3). -/
theorem free_chain {k : K} {s : S3} {r l f p a : Nat} (h : RInv s r l f) (hpre : FreePre k s p a)
    (hl : FreedLeaf s p l) : ∃ g, Grounds s .modify p g ∧ RightChain s g r := by
  obtain ⟨g, -, hg, hall⟩ := hpre.access
  obtain ⟨y, hy, ha, ho, hly, hh⟩ := rinv_holder h
  refine ⟨g, hg, ?_⟩
  have hr : r ∈ List.range s.A.length := List.mem_range.2 (lt_of_getElem? hy)
  rcases hall r hr with hc | hok
  · exact hc
  · exfalso
    unfold FreeAccessOK at hok; rw [hy] at hok
    rcases hok ha ho ⟨l, hly, hl⟩ with hin | hlive
    · rw [hh] at hin; exact hin
    · rw [hh] at hlive; exact hlive h.live

/-! ## Effects of a step on the authorities -/

/-- Each authority after the step comes from the authority of the same identity before it, with
the same own mode, footprint and origin, and is active only if it was (S1 §42). -/
def Shrink (s s' : S3) : Prop :=
  s'.A.length = s.A.length ∧ ∀ (j : Nat) (z' : Authority), s'.A[j]? = some z' →
    ∃ z : Authority, s.A[j]? = some z ∧
    z'.mode = z.mode ∧ z'.footprint = z.footprint ∧ z'.origin = z.origin ∧
    (z'.active = true → z.active = true)

/-- Origins are unchanged under `Shrink`. -/
theorem Shrink.org {s s' : S3} (h : Shrink s s') : s'.org = s.org := by
  funext j
  unfold S3.org
  cases hz : s'.A[j]? with
  | none =>
    have : s.A[j]? = none := by
      rw [List.getElem?_eq_none_iff] at hz ⊢; rw [h.1] at hz; exact hz
    rw [this]
  | some z' =>
    obtain ⟨z, hz0, -, -, ho, -⟩ := h.2 j z' hz
    rw [hz0]; simp [ho]

/-- Origin chains are unchanged under `Shrink`. -/
theorem Shrink.ancs {s s' : S3} (h : Shrink s s') : s'.ancs = s.ancs := by
  funext j; unfold S3.ancs; rw [h.org]

/-- A map of the authorities keeping mode, footprint and origin, and active only if active
before, is a `Shrink`. -/
theorem shrink_map {s s' : S3} (g : Authority → Authority) (hA : s'.A = s.A.map g)
    (hg : ∀ z, (g z).mode = z.mode ∧ (g z).footprint = z.footprint ∧ (g z).origin = z.origin ∧
      ((g z).active = true → z.active = true)) : Shrink s s' := by
  refine ⟨by rw [hA, List.length_map], fun j z' hz => ?_⟩
  rw [hA, List.getElem?_map] at hz
  obtain ⟨z, hz0, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact ⟨z, hz0, hg z⟩

/-- The identity is a `Shrink`. -/
theorem shrink_rfl {s s' : S3} (hA : s'.A = s.A) : Shrink s s' :=
  shrink_map id (by rw [hA, List.map_id]) fun _ => ⟨rfl, rfl, rfl, id⟩

/-- `Shrink` composes. -/
theorem Shrink.trans {s t u : S3} (h₁ : Shrink s t) (h₂ : Shrink t u) : Shrink s u := by
  refine ⟨h₂.1.trans h₁.1, fun j z'' hz => ?_⟩
  obtain ⟨z', hz', m₂, f₂, o₂, a₂⟩ := h₂.2 j z'' hz
  obtain ⟨z, hz0, m₁, f₁, o₁, a₁⟩ := h₁.2 j z' hz'
  exact ⟨z, hz0, m₂.trans m₁, f₂.trans f₁, o₂.trans o₁, fun h => a₁ (a₂ h)⟩

/-- The invariant of `r` is kept by a `Shrink` that keeps `r` active and held by `f`, with `f` on
the stack. -/
theorem rinv_shrink {s s' : S3} {r l f : Nat} (h : RInv s r l f) (hs : Shrink s s')
    (hr : ∃ y', s'.A[r]? = some y' ∧ y'.active = true ∧ y'.holder = .frame f) (hF : f ∈ s'.F) :
    RInv s' r l f := by
  obtain ⟨y', hy', ya', yh'⟩ := hr
  obtain ⟨y, hy, -, hm, ho, hl, -⟩ := h.auth
  obtain ⟨z, hz, m, fp, o, -⟩ := hs.2 r y' hy'
  rw [hy] at hz; cases hz
  refine ⟨⟨y', hy', ya', m.trans hm, by rw [o]; exact ho, by rw [fp]; exact hl, yh'⟩, ?_, hF⟩
  intro j z' hz' za zl zr
  obtain ⟨z0, hz0, -, fp0, -, a0⟩ := hs.2 j z' hz'
  rw [hs.ancs] at zr
  exact h.noDesc j z0 hz0 (a0 za) (fp0 ▸ zl) zr

/-- After the exit, the origin chains only lose elements (S1 §73.4: reanchoring picks an element
of the existing chain). -/
theorem exit_ancs_sub {s : S3} (hw : WF3 s) :
    ∀ n x, x < n → ∀ w ∈ (exitEff s).ancs x, w ∈ s.ancs x
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, hx, w, hw' => by
    have hlt : ∀ i o, s.org i = some o → o < i := fun _ _ h => org_lt hw h
    obtain ⟨o, ho, hox, hwo⟩ := mem_chain hw'
    have hoa : o ∈ s.ancs x := by
      simp only [S3.org, exit_A_get] at ho
      cases hy : s.A[x]? with
      | none => rw [hy] at ho; cases ho
      | some y =>
        rw [hy] at ho
        simp only [Option.map_some, Option.bind_some] at ho
        rcases exitG_origin (s := s) (F₀ := s.F.tail) (a := x) (y := y) with he | ⟨-, -, he⟩
        · rw [he] at ho
          have hso : s.org x = some o := by simp [S3.org, hy, ho]
          unfold S3.ancs; rw [chain_cons hso (hlt x o hso)]; exact List.mem_cons_self
        · rw [he] at ho; exact (firstSurv_some ho).1
    rcases hwo with rfl | hwo
    · exact hoa
    · exact chain_trans hlt (x + 1) x (Nat.lt_succ_self x) o hoa w
        (exit_ancs_sub hw n o (by omega) w hwo)

/-! ## The steps that use `r` -/

/-- A kernel operation that uses the result authority `r`, held by `f`, for its invariant
(B4.6, D2 and D3 step 1): a derivation or a split from `r`, its release, its yield to a nested
frame, the exit of `f` (the `O7` of the activation), a `free` ending a leaf of `r`, a store of
`r`.

Not represented: uses that keep the invariant (reads and writes through `r`, the final `O4`,
dependencies citing `r` as anchor). -/
def KUseR (s : S3) (r f : Nat) : KernelOp → Prop
  | .derive src _ _ => src = r
  | .split src _ => src = r
  | .release a => a = r
  | .enter ps _ => r ∈ ps
  | .exit => f = s.top
  | .free p _ => ∃ l' ∈ s.afp r, FreedPlace s.P p l'
  | .store a _ => a = r
  | _ => False

/-- The uses of `r` on `l` beyond `KUseR` (B4.6, D3 step 4): an access through `r`, a transfer
whose source or destination covers `l`, a store into `l`, an `endUse` or a `free` ending `l`. -/
def KUseL (s : S3) (r l : Nat) : KernelOp → Prop
  | .read a _ => a = r
  | .write a _ => a = r
  | .writeShared a _ => a = r
  | .transfer src dst => l ∈ footprint s.P src ∨ l ∈ footprint s.P dst
  | .store _ p => p = l
  | .endUse p => EndingLeaf s p l
  | .free p _ => FreedLeaf s p l
  | _ => False

/-- A kernel operation that uses `r` on the leaf `l` (B4.6, D3 step 4): `KUseR` or `KUseL`. By
`rinv_grounds`, `endUse_chain` and `free_chain`, a transfer, a store, an `endUse` or a `free` of
`KUseL` can only be accepted through `r`.

Not represented: dependencies `O5` citing `r` as anchor, pins over `l`. -/
def KUse (s : S3) (r l f : Nat) (op : KernelOp) : Prop := KUseR s r f op ∨ KUseL s r l op

/-! ## One step (B4.6, D3 steps 1 and 4) -/

/-- The prefix of an extended list of authorities keeps its origin chains. -/
theorem ancs_append_lt {s s' : S3} {B : List Authority} (hA : s'.A = s.A ++ B) {j : Nat}
    (hj : j < s.A.length) : s'.ancs j = s.ancs j := by
  unfold S3.ancs
  apply chain_congr
  intro i hi
  simp only [S3.org, hA, List.getElem?_append_left (Nat.lt_of_le_of_lt hi hj)]

/-- The invariant after an extension of the authorities by new authorities that are roots, or
derived from a source that is not `r` and, if they cover `l`, covers `l` and is active. -/
theorem rinv_extend {s s' : S3} {r l f : Nat} (h : RInv s r l f) {B : List Authority}
    (hA : s'.A = s.A ++ B) (hF : f ∈ s'.F)
    (hB : ∀ z ∈ B, z.origin = none ∨ ∃ src y, z.origin = some src ∧ src ≠ r ∧
      s.A[src]? = some y ∧ y.active = true ∧ (l ∈ z.footprint → l ∈ y.footprint)) :
    RInv s' r l f := by
  obtain ⟨y, hy, ha, hm, ho, hl, hh⟩ := h.auth
  have hr : r < s.A.length := lt_of_getElem? hy
  refine ⟨⟨y, by rw [hA, List.getElem?_append_left hr]; exact hy, ha, hm, ho, hl, hh⟩, ?_, hF⟩
  intro j z hz za zl zr
  by_cases hj : j < s.A.length
  · rw [hA, List.getElem?_append_left hj] at hz
    rw [ancs_append_lt hA hj] at zr
    exact h.noDesc j z hz za zl zr
  · have hzB : z ∈ B := by
      rw [hA, List.getElem?_append_right (by omega)] at hz
      exact List.mem_of_getElem? hz
    have hz' : s'.A[j]? = some z := hz
    rcases hB z hzB with hn | ⟨src, ys, hs, hne, hys, ysa, ysl⟩
    · have : s'.org j = none := by simp [S3.org, hz', hn]
      unfold S3.ancs at zr; rw [chain_none this] at zr; cases zr
    · have hsrc : src < s.A.length := lt_of_getElem? hys
      have horg : s'.org j = some src := by simp [S3.org, hz', hs]
      unfold S3.ancs at zr
      rw [chain_cons horg (by omega)] at zr
      rcases List.mem_cons.1 zr with rfl | zr
      · exact hne rfl
      · have : chain s'.org src = s.ancs src := ancs_append_lt hA hsrc
        rw [this] at zr
        exact h.noDesc src ys hys ysa (ysl zl) zr

/-- **One accepted step that does not use `r` keeps its invariant** (B4.6, D3 step 1): the
holder, mode, footprint and activity of `r` and the absence of an active descendant covering `l`,
including the reanchorings of a nested `O7` and the transfers of holders. -/
theorem rinv_step {k : K} {s s' : S3} {op : KernelOp} {r l f : Nat} (hw : WF3 s)
    (h : RInv s r l f) (hop : op.Step k s (.ok s')) (hn : ¬ KUseR s r f op) : RInv s' r l f := by
  obtain ⟨y, hy, ha, hm, ho, hl, hh⟩ := h.auth
  have hr : r < s.A.length := lt_of_getElem? hy
  cases op with
  | derive src region m =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    refine rinv_extend h (B := [⟨m, some src, region, .frame s.top, true⟩]) rfl h.live ?_
    intro z hz; simp only [List.mem_singleton] at hz; subst hz
    obtain ⟨ys, hys, ysa⟩ := hpre.active
    refine .inr ⟨src, ys, rfl, hn, hys, ysa, fun hl' => ?_⟩
    have := hpre.within l hl'; simp only [S3.afp, hys] at this; exact this
  | split src rs =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    refine rinv_extend h rfl h.live ?_
    intro z hz
    obtain ⟨rr, hrr, rfl⟩ := List.mem_map.1 hz
    obtain ⟨ys, hys, ysa⟩ := hpre.active
    refine .inr ⟨src, ys, rfl, hn, hys, ysa, fun hl' => ?_⟩
    have := (hpre.within rr hrr l hl').1; simp only [S3.afp, hys] at this; exact this
  | release a =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : a ≠ r := hn
    obtain ⟨x, hx, -⟩ := hpre.active
    rw [releaseEff_eq hx]
    refine rinv_shrink h ⟨by simp, fun j z' hz => ?_⟩ ⟨y, ?_, ha, hh⟩ h.live
    · simp only [List.getElem?_set] at hz
      split at hz
      · rename_i hj; subst hj
        split at hz
        · cases hz; exact ⟨x, hx, rfl, rfl, rfl, by simp⟩
        · cases hz
      · exact ⟨z', hz, rfl, rfl, rfl, id⟩
    · simp only [List.getElem?_set, hne, ↓reduceIte, hy]
  | transfer src dst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    refine rinv_shrink h (shrink_map _ rfl fun z => ?_) ⟨y, ?_, ha, hh⟩ h.live
    · split <;> simp
    · simp only [transferEff, List.getElem?_map, hy, Option.map_some, hh, heldIn]; simp
  | depend q x =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact rinv_shrink h (shrink_rfl rfl) ⟨y, hy, ha, hh⟩ h.live
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : r ∉ ps := hn
    obtain ⟨y0, hy0, ya0, hm0, ho0, hl0, hh0⟩ := h.auth
    refine ⟨⟨y, ?_, ha, hm, ho, hl, hh⟩, ?_, List.mem_cons_of_mem _ h.live⟩
    · rw [enter_lt hr, hy]; simp [hne]
    · intro j z hz za zl zr
      rcases enter_get hz with ⟨hj, z0, hz0, rfl⟩ | ⟨-, i, -, rfl⟩
      · rw [enter_ancs_lt hj] at zr
        by_cases hjp : j ∈ ps
        · simp only [hjp, ↓reduceIte] at za zl; exact h.noDesc j z0 hz0 za zl zr
        · simp only [hjp, ↓reduceIte] at za zl; exact h.noDesc j z0 hz0 za zl zr
      · have : (enterEff s ps ls).org j = none := by simp [S3.org, hz]
        unfold S3.ancs at zr; rw [chain_none this] at zr; cases zr
  | exit =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : f ≠ s.top := hn
    have hft : f ∈ s.F.tail := by
      have hf := h.live
      unfold S3.top at hne
      cases hF : s.F with
      | nil => rw [hF] at hf; cases hf
      | cons a t =>
        rw [hF] at hf hne; simp only [List.headD_cons] at hne
        rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd rfl hne
        · exact hf
    have hsv : Survives s s.F.tail r := by
      unfold Survives; rw [hy]; exact ⟨ha, by rw [hh]; exact hft⟩
    obtain ⟨m0, f0, h0⟩ := exitG_same s s.F.tail r y
    refine ⟨⟨exitG s s.F.tail r y, by rw [exit_A_get, hy]; rfl, exitG_surv hy hsv, m0.trans hm,
      ?_, f0 ▸ hl, h0.trans hh⟩, ?_, hft⟩
    · rcases exitG_origin (s := s) (F₀ := s.F.tail) (a := r) (y := y) with he | ⟨-, -, he⟩
      · rw [he]; exact ho
      · rw [he]
        exact hpre.origins r (List.mem_range.2 hr) hsv (by simp [S3.org, hy, ho])
    · intro j z hz za zl zr
      obtain ⟨z0, hz0, rfl⟩ := exit_get hz
      obtain ⟨-, fz, -⟩ := exitG_same s s.F.tail j z0
      exact h.noDesc j z0 hz0 (exitG_active' hz0 za) (fz ▸ zl)
        (exit_ancs_sub hw (j + 1) j (Nat.lt_succ_self j) r zr)
  | read a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact h
  | write a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact rinv_shrink h (shrink_rfl rfl) ⟨y, hy, ha, hh⟩ h.live
  | writeShared a ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact rinv_shrink h (shrink_rfl rfl) ⟨y, hy, ha, hh⟩ h.live
  | pin p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact rinv_shrink h (shrink_rfl rfl) ⟨y, hy, ha, hh⟩ h.live
  | unpin o =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact rinv_shrink h (shrink_rfl rfl) ⟨y, hy, ha, hh⟩ h.live
  | endUse p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    refine rinv_shrink h ((shrink_map _ rfl fun z => ?_).trans (shrink_map _ rfl fun z => ?_))
      ⟨y, ?_, ha, hh⟩ h.live
    · split <;> simp
    · split <;> simp
    · simp [endUseEff, cleanup, endUseS, hy, hh, heldIn, HolderLive, h.live]
  | free p a =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : ¬ ∃ l' ∈ s.afp r, FreedPlace s.P p l' := hn
    simp only [S3.afp, hy] at hne
    refine rinv_shrink h ((shrink_map _ rfl fun z => ?_).trans (shrink_map _ rfl fun z => ?_))
      ⟨y, ?_, ha, hh⟩ h.live
    · split <;> simp
    · split <;> simp
    · simp [freeEff, cleanup, freeS, hy, hh, heldIn, HolderLive, h.live, hne]
  | alloc pr ow ls =>
    cases hop with
    | ok =>
      refine rinv_extend h rfl h.live ?_
      intro z hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      exact .inl rfl
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : a ≠ r := hn
    unfold storeEff
    split
    · rename_i x hx
      refine rinv_shrink h ⟨by simp, fun j z' hz => ?_⟩ ⟨y, ?_, ha, hh⟩ h.live
      · simp only [List.getElem?_set] at hz
        split at hz
        · rename_i hj; subst hj
          split at hz
          · cases hz; exact ⟨x, hx, rfl, rfl, rfl, id⟩
          · cases hz
        · exact ⟨z', hz, rfl, rfl, rfl, id⟩
      · simp only [List.getElem?_set, hne, ↓reduceIte, hy]
    · exact h

/-- `l` is a leaf of its own footprint under `WF3` (S1 §40, §49.4). -/
theorem rinv_leaf {s : S3} {r l f : Nat} (hw : WF3 s) (h : RInv s r l f) :
    l < s.P.length ∧ l ∈ footprint s.P l := by
  obtain ⟨y, hy, -, -, -, hl, -⟩ := h.auth
  obtain ⟨hlt, hleaf⟩ := hw.footprints r y hy l hl
  refine ⟨hlt, ?_⟩
  simp only [footprint, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hlt, hleaf, hlt, .inl rfl⟩

/-- **While the invariant holds, `l` is usable** (S1 §54 `NoDangling`; B4.6, D3 step 4). -/
theorem usable_of_rinv {s : S3} {r l f : Nat} (hinv : KInv s) (h : RInv s r l f) :
    s.Usable l := by
  obtain ⟨y, hy, ha, -, -, hl, -⟩ := h.auth
  by_cases hu : s.Usable l
  · exact hu
  · exact absurd hl (hinv.2.1.2.2 r y hy ha l hu l (rinv_leaf hinv.1 h).2)

/-- **One accepted step that does not use `r` on `l` keeps the initialization state of `l`**
(S1 §59, §67, §68, §63, §65, §69; B4.6, D3 step 4): a write or a shared write through another
authority is rejected by exclusivity; the other operations do not touch `l`. -/
theorem init_step {k : K} {s s' : S3} {op : KernelOp} {r l f : Nat} (hinv : KInv s)
    (h : RInv s r l f) (hop : op.Step k s (.ok s')) (hn : ¬ KUse s r l f op) :
    s'.I l = s.I l := by
  have h1 : I1 s := hinv.2.1.1.1
  have hlt := (rinv_leaf hinv.1 h).1
  have hnr : ¬ KUseR s r f op := fun h' => hn (.inl h')
  have hn2 : ¬ KUseL s r l op := fun h' => hn (.inr h')
  cases op with
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | release a =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    unfold releaseEff; split <;> rfl
  | transfer src dst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hn3 : ¬ (l ∈ footprint s.P src ∨ l ∈ footprint s.P dst) := hn2
    simp only [not_or] at hn3
    simp [transferEff, hn3.1, hn3.2]
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    simp [enterEff, Nat.not_le.2 hlt]
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | write a ls =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : a ≠ r := hn2
    simp only [write3Eff]
    split
    · rename_i hl
      have := hpre.effectiveModify l hl
      rw [rinv_exclusive h1 h hne] at this; cases this
    · rfl
  | writeShared a ls =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : a ≠ r := hn2
    simp only [write3Eff]
    split
    · rename_i hl
      exact absurd (rinv_exclusive h1 h hne) (hpre.effectivePresent l hl)
    · rfl
  | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | endUse p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have : l ∉ footprint s.P p := fun h' => hn2 (.inl h')
    simp [endUseEff, cleanup, endUseS, this]
  | free p a => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | alloc pr ow ls =>
    cases hop with
    | ok => simp [allocEff, Nat.not_le.2 hlt]
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : p ≠ l := hn2
    unfold storeEff; split
    · simp [Ne.symm hne]
    · rfl

/-- A run of accepted kernel steps none of which uses `r` on `l` (B4.6, D3 step 4). -/
inductive NoUseRun (k : K) (r l f : Nat) : S3 → List KernelOp → S3 → Prop where
  | nil (s : S3) : NoUseRun k r l f s [] s
  | cons {s t u : S3} {op : KernelOp} {ops : List KernelOp} : op.Step k s (.ok t) →
      ¬ KUse s r l f op → NoUseRun k r l f t ops u → NoUseRun k r l f s (op :: ops) u

/-- **Isolation of the destination on every prefix that does not use `r`** (B4.6, D3 step 4,
B4-O10): from a state satisfying the inherited invariants (`KInv`, `HeldAnchored`) and the
invariant of `r` on `l`, every run of accepted steps none of which uses `r` on `l` keeps the
invariants, the invariant of `r`, the initialization state of `l`, and the usability of `l`.

The projections proved are usability, initialization and rights (the invariant of `r`, hence
`rinv_exclusive`). Not proved: content (B1 content model), anchors of the destination, ownership
(a transfer of a container owning the unit of the destination changes its owner and is not a use
of `r` on `l`), pins. Remote steps are not represented (B7). -/
theorem NoUseRun.preserve {k : K} {r l f : Nat} {s s' : S3} {ops : List KernelOp}
    (hdd : DDSound k) (hrun : NoUseRun k r l f s ops s') (hinv : KInv s) (hh : HeldAnchored s)
    (h : RInv s r l f) :
    KInv s' ∧ HeldAnchored s' ∧ RInv s' r l f ∧ s'.I l = s.I l ∧ s'.Usable l := by
  induction hrun with
  | nil => exact ⟨hinv, hh, h, rfl, usable_of_rinv hinv h⟩
  | cons hop hn _ ih =>
    have hinv' := op_preserves hdd hinv hh hop
    have hh' := op_preserves_heldAnchored hinv.1 hh hop
    have h' := rinv_step hinv.1 h hop (fun h' => hn (.inl h'))
    obtain ⟨a, b, c, d, e⟩ := ih hinv' hh' h'
    exact ⟨a, b, c, d.trans (init_step hinv h hop hn), e⟩

/-- **The state between the final `O4` and `O7`** (B4.6, D3 step 4): the final transfer to a
destination covering `l` keeps the invariant of `r` and makes `l` `Init`. -/
theorem deliver_step {k : K} {s s' : S3} {r l f src dst : Nat} (hw : WF3 s) (h : RInv s r l f)
    (hop : (KernelOp.transfer src dst).Step k s (.ok s')) (hl : l ∈ footprint s.P dst) :
    RInv s' r l f ∧ s'.I l = .init := by
  refine ⟨rinv_step hw h hop (fun h' => h'), ?_⟩
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
  simp [transferEff, hl]

end Ern.ControlFlow.B4
