import Ern.ControlFlow.B4.Reservation
import Ern.ControlFlow.B5.Release

/-!
# B5 — persistence of a reservation on the frozen kernel (B5.5.1, B5.5.3)

General statements over `KernelOp.Step` on `S3` (S1 §57–§75), for one context and sequential
execution: what remains true of an `Observe` reservation created by an `O1`, along every run of
accepted steps none of which designates it and none of which exits its owner frame.

* `AnchorsExist`, `anchorsExist_init`, `anchorsExist_step`: an auxiliary invariant of reachable
  states, not a clause of S1 §57: every anchor of every place is an existing authority. It holds
  initially and is kept by every accepted step.
* `Due`: the conclusions of B5.5.1 on one state: the reservation is active, of own mode
  `Observe`, derived, held by its creating frame `f`, `f` is on the stack, no authority has it in
  its origin chain (no descendant, active or not) and no place has it among its anchors.
* `Breaks`: the kernel operations that name the reservation as an authority operand in a way the
  invariant does not survive: a derivation or a split from it, its release, an `O5` anchoring on
  it, its yield to a nested frame, its storage by `O8`.
* `due_acquire`: the `O1` creating the reservation establishes `Due`.
* `due_step`: an accepted step that does not break the reservation and is not the exit of its
  owner frame keeps `Due`, including the exits of nested frames (S1 §73.4 reanchoring onto the
  first surviving origin never yields the reservation) and the `free` of a unit it covers, which
  the kernel rejects.
* `ORun`, `Depth`, `due_run`: on every run of accepted steps with no breaking step and no exit
  below the owner frame, `Due` holds at the end and the stack is the owner's stack with as many
  nested frames on top as the frame depth of the run; at depth `0` the owner frame is current.
* `due_releasePre`, `due_release_list`: when the owner frame is current, the five components of
  `ReleasePre` (S1 §62.1–§62.4) follow, and a list of distinct due reservations of one owner frame
  is a `ReleasableList`: its reverse order is a run of accepted releases (B5.5.3).
* `due_not_anchor`: no anchor of any place is a due reservation, in particular after a completed
  sub-call (B5.5.3, consequence on the value it delivers).

Premises are the inherited invariants (`KInv`, preserved by `op_preserves`; `HeldAnchored`,
preserved by `op_preserves_heldAnchored`), `AnchorsExist`, `DDSound k`, and a run that consists
of the steps of one context only. Not represented: S1 §62.5, interference by other contexts
(B7), events.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames
open Ern.ControlFlow.B4 (Shrink shrink_map shrink_rfl ancs_append_lt exit_ancs_sub resv_after)

/-! ## Anchors are existing authorities -/

/-- Every anchor of every place is an existing authority. Auxiliary invariant of reachable states,
not a clause of S1 §57 (`I3` constrains usable places only). -/
def AnchorsExist (s : S3) : Prop := ∀ q, ∀ x ∈ s.D q, x < s.A.length

/-- The initial state has no anchors (S1 §47). -/
theorem anchorsExist_init (st : Statics) : AnchorsExist (S3.init st) := by
  intro q x hx
  simp [S3.init] at hx

theorem length_le_of_append {s s' : S3} {B : List Authority} (hA : s'.A = s.A ++ B) :
    s.A.length ≤ s'.A.length := by rw [hA, List.length_append]; omega

/-- **Every accepted step keeps `AnchorsExist`** (S1 §60–§75 `ok` effects; §73.4: a reanchored
anchor is an element of the origin chain of the old one). -/
theorem anchorsExist_step {k : K} {s s' : S3} {op : KernelOp} (h : AnchorsExist s)
    (hop : op.Step k s (.ok s')) : AnchorsExist s' := by
  cases op with
  | derive src region m =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx; have := h q x hx; simp [deriveEff, S3.addAuth]; omega
  | split src rs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx; have := h q x hx; simp [splitEff]; omega
  | release a =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨y, hy, -⟩ := hpre.active
    rw [releaseEff_eq hy]
    intro q x hx
    dsimp only at hx ⊢
    rw [List.length_set]
    split at hx
    · exact h q x (List.mem_filter.1 hx).1
    · exact h q x hx
  | transfer src dst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx
    simp only [transferEff, List.length_map] at hx ⊢
    split at hx
    · cases hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact h q x hx
      · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hx
        exact h r x hr
  | depend q x =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    intro r z hz
    simp only [dependEff] at hz ⊢
    split at hz
    · rcases List.mem_append.1 hz with hz | hz
      · subst_vars; exact h _ z hz
      · rw [List.mem_singleton.1 hz]
        obtain ⟨w, hw, -⟩ := hpre.anchorActive
        exact lt_of_getElem? hw
    · exact h r z hz
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx
    simp only [enterEff] at hx ⊢
    split at hx
    · cases hx
    · have := h q x hx; rw [List.length_append, length_mapI]; omega
  | exit =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx
    simp only [exitEff, List.mem_map] at hx ⊢
    rw [length_mapI]
    obtain ⟨w, hw, rfl⟩ := hx
    have hwl := h q w hw
    cases hf : firstSurv s s.F.tail (w :: s.ancs w) with
    | none => simpa using hwl
    | some z =>
      simp only [Option.getD_some]
      rcases List.mem_cons.1 (firstSurv_some hf).1 with rfl | hz
      · exact hwl
      · exact Nat.lt_trans (chain_lt hz) hwl
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact h
  | write => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact h
  | writeShared => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact h
  | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact h
  | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact h
  | endUse p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx
    simp only [endUseEff, cleanup, endUseS, List.length_map] at hx ⊢
    split at hx
    · cases hx
    · exact h q x hx
  | free p g =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    intro q x hx
    simp only [freeEff, cleanup, freeS, List.length_map] at hx ⊢
    exact h q x hx
  | alloc pr ow ls =>
    cases hop with
    | ok =>
      intro q x hx
      simp only [allocEff] at hx ⊢
      split at hx
      · cases hx
      · have := h q x hx; rw [List.length_append]; omega
  | store b p =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hb := hpre.derivedHeld
    unfold storeEff
    split
    · rename_i yb hyb
      intro q x hx
      simp only [List.length_set] at hx ⊢
      split at hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact h _ x hx
        · rw [List.mem_singleton.1 hx]; exact lt_of_getElem? hyb
      · exact h q x hx
    · exact h

/-! ## The invariant of a due reservation (B5.5.1) -/

/-- The conclusions of B5.5.1 on one state for the reservation `a` created by the frame `f`: `a`
is active, of own mode `Observe`, derived and held by `f`; `f` is on the stack; no authority has
`a` in its origin chain; no place has `a` among its anchors. -/
structure Due (s : S3) (a f : Nat) : Prop where
  entry : ∃ y, s.A[a]? = some y ∧ y.active = true ∧ y.mode = .observe ∧ y.origin ≠ none ∧
    y.holder = .frame f
  live : f ∈ s.F
  noDesc : ∀ j, a ∉ s.ancs j
  noAnchor : ∀ q, a ∉ s.D q

/-- The kernel operations that name `a` as an authority operand and do not keep `Due`: a
derivation or a split from `a` (S1 §60, §61), its release (§62), an `O5` anchoring on it (§64),
its yield to a nested frame (§72), its storage (§65). Not listed: accesses through `a` (O9–O11),
the authority operand of `free` (§70), which keep `Due`. -/
def Breaks (a : Nat) : KernelOp → Prop
  | .derive src _ _ => src = a
  | .split src _ => src = a
  | .release b => b = a
  | .depend _ x => x = a
  | .enter ps _ => a ∈ ps
  | .store b _ => b = a
  | _ => False

/-- `Due` from an unchanged entry, a live owner frame, unchanged origin chains and anchors taken
from old anchors. -/
theorem due_of_same {s s' : S3} {a f : Nat} (h : Due s a f) (hA : s'.A[a]? = s.A[a]?)
    (hF : f ∈ s'.F) (hanc : s'.ancs = s.ancs) (hD : ∀ q, a ∈ s'.D q → ∃ q', a ∈ s.D q') :
    Due s' a f := by
  obtain ⟨y, hy, ya, ym, yo, yh⟩ := h.entry
  refine ⟨⟨y, hA.trans hy, ya, ym, yo, yh⟩, hF, fun j => hanc ▸ h.noDesc j, fun q hq => ?_⟩
  obtain ⟨q', hq'⟩ := hD q hq
  exact h.noAnchor q' hq'

/-- Origin chains after appending authorities that are roots or derived from an existing
authority other than `a` never contain `a`. -/
theorem noDesc_extend {s s' : S3} {a : Nat} {B : List Authority} (hA : s'.A = s.A ++ B)
    (h : ∀ j, a ∉ s.ancs j)
    (hB : ∀ z ∈ B, z.origin = none ∨ ∃ src, z.origin = some src ∧ src ≠ a ∧ src < s.A.length) :
    ∀ j, a ∉ s'.ancs j := by
  intro j hj
  by_cases hjl : j < s.A.length
  · rw [ancs_append_lt hA hjl] at hj; exact h j hj
  · cases hz : s'.A[j]? with
    | none =>
      have : s'.org j = none := by simp [S3.org, hz]
      unfold S3.ancs at hj; rw [chain_none this] at hj; cases hj
    | some z =>
      have hzB : z ∈ B := by
        rw [hA, List.getElem?_append_right (by omega)] at hz
        exact List.mem_of_getElem? hz
      rcases hB z hzB with hn | ⟨src, hs, hne, hsl⟩
      · have : s'.org j = none := by simp [S3.org, hz, hn]
        unfold S3.ancs at hj; rw [chain_none this] at hj; cases hj
      · have horg : s'.org j = some src := by simp [S3.org, hz, hs]
        unfold S3.ancs at hj
        rw [chain_cons horg (by omega)] at hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hne rfl
        · have : chain s'.org src = s.ancs src := ancs_append_lt hA hsl
          rw [this] at hj; exact h src hj

/-- **The `O1` creating a reservation establishes `Due`** (B5.5.1; S1 §60): the new authority
`s.A.length`, of own mode `Observe`, derived from `src` and held by the current frame. -/
theorem due_acquire {s : S3} {src : Nat} {region : List Nat} (hw : WF3 s) (he : AnchorsExist s)
    (hpre : DerivePre s src region .observe) :
    Due (deriveEff s src region .observe) s.A.length s.top := by
  obtain ⟨ys, hys, -⟩ := hpre.active
  have hsl : src < s.A.length := lt_of_getElem? hys
  refine ⟨⟨⟨.observe, some src, region, .frame s.top, true⟩, by simp [deriveEff, S3.addAuth], rfl,
    rfl, by simp, rfl⟩, ?_, ?_, ?_⟩
  · show s.F.headD 0 ∈ s.F
    obtain ⟨hne, -, -⟩ := hw.frames
    cases hF : s.F with
    | nil => exact absurd hF hne
    | cons x t => simp
  · refine noDesc_extend (B := [⟨.observe, some src, region, .frame s.top, true⟩]) rfl ?_ ?_
    · intro j hj
      have := chain_lt hj
      cases Nat.lt_or_ge j s.A.length with
      | inl hl => omega
      | inr hl =>
        have : s.org j = none := by
          simp [S3.org, List.getElem?_eq_none hl]
        unfold S3.ancs at hj; rw [chain_none this] at hj; cases hj
    · intro z hz
      simp only [List.mem_singleton] at hz; subst hz
      exact .inr ⟨src, rfl, by omega, hsl⟩
  · intro q hq
    have := he q _ hq
    omega

/-- Under `KInv`, a due reservation is not deactivated by an accepted `free` (S1 §70.3): a leaf
it covers in the released unit would make it a blocking active derivative held by a live frame,
or put it on the right chain of an authority grounding `Modify`, which an `Observe` authority
with no descendant cannot be. -/
theorem due_not_freed {k : K} {s : S3} {a f p g : Nat} (hinv : KInv s) (h : Due s a f)
    (hpre : FreePre k s p g) {y : Authority} (hy : s.A[a]? = some y) :
    ¬ ∃ l ∈ y.footprint, FreedPlace s.P p l := by
  rintro ⟨l, hl, hfp⟩
  obtain ⟨y0, hy0, ya, ym, yo, yh⟩ := h.entry
  rw [hy] at hy0; cases hy0
  have hal : a < s.A.length := lt_of_getElem? hy
  obtain ⟨g', -, hgr, hall⟩ := hpre.access
  rcases hall a (List.mem_range.2 hal) with hrc | hok
  · rcases hrc with rfl | hanc
    · obtain ⟨-, hex, -⟩ := hgr
      cases hex with
      | base hy' _ hm _ => rw [hy] at hy'; cases hy'; rw [ym] at hm; simp [Mode.le] at hm
      | held hy' _ hm _ _ _ => rw [hy] at hy'; cases hy'; rw [ym] at hm; simp [Mode.le] at hm
    · exact h.noDesc g' hanc
  · unfold FreeAccessOK OptP at hok
    rw [hy] at hok
    have hfl : FreedLeaf s p l := by
      obtain ⟨hlt, hleaf⟩ := hinv.1.footprints a y hy l hl
      rcases hfp with hpo | hown
      · left
        simp only [footprint, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hlt, hleaf, hpo⟩
      · right
        refine ⟨hleaf, (resv_after hinv ⟨y, hy, ya, ym, hl⟩).1, fun hu => ?_⟩
        have hd : (freeS s p).dead l = true := by
          simp [freeS, FreedPlace, hown]
        cases hu with
        | frame _ hd' _ _ => rw [hd] at hd'; cases hd'
        | place _ hd' _ _ => rw [hd] at hd'; cases hd'
    rcases hok ya yo ⟨l, hl, hfl⟩ with hin | hdead
    · rw [yh] at hin; exact hin
    · rw [yh] at hdead; exact hdead h.live

/-- **One accepted step keeps `Due`** (B5.5.1; S1 §60–§75): a step that does not break the
reservation and is not the exit of its owner frame. -/
theorem due_step {k : K} {s s' : S3} {op : KernelOp} {a f : Nat} (hinv : KInv s)
    (h : Due s a f) (hop : op.Step k s (.ok s')) (hn : ¬ Breaks a op)
    (hx : op = .exit → f ≠ s.top) : Due s' a f := by
  obtain ⟨y, hy, ya, ym, yo, yh⟩ := h.entry
  have hal : a < s.A.length := lt_of_getElem? hy
  cases op with
  | derive src region m =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨ys, hys, -⟩ := hpre.active
    refine ⟨⟨y, by simp [deriveEff, S3.addAuth, List.getElem?_append_left hal, hy], ya, ym, yo, yh⟩,
      h.live, noDesc_extend (B := [⟨m, some src, region, .frame s.top, true⟩]) rfl h.noDesc ?_,
      h.noAnchor⟩
    intro z hz; simp only [List.mem_singleton] at hz; subst hz
    exact .inr ⟨src, rfl, hn, lt_of_getElem? hys⟩
  | split src rs =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨ys, hys, -⟩ := hpre.active
    refine ⟨⟨y, by simp [splitEff, List.getElem?_append_left hal, hy], ya, ym, yo, yh⟩,
      h.live, noDesc_extend rfl h.noDesc ?_, h.noAnchor⟩
    intro z hz
    obtain ⟨rr, -, rfl⟩ := List.mem_map.1 hz
    exact .inr ⟨src, rfl, hn, lt_of_getElem? hys⟩
  | release b =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : b ≠ a := hn
    obtain ⟨x, hx, -⟩ := hpre.active
    have hsh : Shrink s (releaseEff s b) := by
      rw [releaseEff_eq hx]
      refine ⟨by simp, fun j z' hz => ?_⟩
      simp only [List.getElem?_set] at hz
      split at hz
      · rename_i hj; subst hj
        split at hz
        · cases hz; exact ⟨x, hx, rfl, rfl, rfl, by simp⟩
        · cases hz
      · exact ⟨z', hz, rfl, rfl, rfl, id⟩
    refine due_of_same h ?_ ?_ hsh.ancs ?_
    · rw [releaseEff_eq hx]; simp only [List.getElem?_set, hne, ↓reduceIte]
    · rw [releaseEff_eq hx]; exact h.live
    · intro q hq
      rw [releaseEff_eq hx] at hq
      simp only at hq
      split at hq
      · exact ⟨q, (List.mem_filter.1 hq).1⟩
      · exact ⟨q, hq⟩
  | transfer src dst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    refine due_of_same h ?_ h.live (shrink_map _ rfl fun z => ?_).ancs ?_
    · simp [transferEff, List.getElem?_map, hy, yh, heldIn]
    · split <;> simp
    · intro q hq
      simp only [transferEff] at hq
      split at hq
      · cases hq
      · rcases List.mem_append.1 hq with hq | hq
        · exact ⟨q, hq⟩
        · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hq
          exact ⟨r, hr⟩
  | depend q x =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : x ≠ a := hn
    refine due_of_same h rfl h.live rfl fun r hr => ?_
    simp only [dependEff] at hr
    split at hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact ⟨q, hr⟩
      · exact absurd (List.mem_singleton.1 hr).symm hne
    · exact ⟨r, hr⟩
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : a ∉ ps := hn
    refine ⟨⟨y, ?_, ya, ym, yo, yh⟩, List.mem_cons_of_mem _ h.live, ?_, ?_⟩
    · rw [enter_lt hal, hy]; simp [hne]
    · intro j hj
      cases hz : (enterEff s ps ls).A[j]? with
      | none =>
        have : (enterEff s ps ls).org j = none := by simp [S3.org, hz]
        unfold S3.ancs at hj; rw [chain_none this] at hj; cases hj
      | some z =>
        rcases enter_get hz with ⟨hjl, -⟩ | ⟨-, i, -, rfl⟩
        · rw [enter_ancs_lt hjl] at hj; exact h.noDesc j hj
        · have : (enterEff s ps ls).org j = none := by simp [S3.org, hz]
          unfold S3.ancs at hj; rw [chain_none this] at hj; cases hj
    · intro q hq
      simp only [enterEff] at hq
      split at hq
      · cases hq
      · exact h.noAnchor q hq
  | exit =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : f ≠ s.top := hx rfl
    have hft : f ∈ s.F.tail := by
      have hf := h.live
      unfold S3.top at hne
      cases hF : s.F with
      | nil => rw [hF] at hf; cases hf
      | cons b t =>
        rw [hF] at hf hne; simp only [List.headD_cons] at hne
        rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd rfl hne
        · exact hf
    have hsv : Survives s s.F.tail a := by
      unfold Survives; rw [hy]; exact ⟨ya, by rw [yh]; exact hft⟩
    obtain ⟨m0, -, h0⟩ := exitG_same s s.F.tail a y
    refine ⟨⟨exitG s s.F.tail a y, by rw [exit_A_get, hy]; rfl, exitG_surv hy hsv, m0.trans ym,
      ?_, h0.trans yh⟩, hft, ?_, ?_⟩
    · rcases exitG_origin (s := s) (F₀ := s.F.tail) (a := a) (y := y) with he | ⟨-, -, he⟩
      · rw [he]; exact yo
      · rw [he]
        exact hpre.origins a (List.mem_range.2 hal) hsv (by simp [S3.org, hy, yo])
    · intro j hj
      exact h.noDesc j (exit_ancs_sub hinv.1 (j + 1) j (Nat.lt_succ_self j) a hj)
    · intro q hq
      simp only [exitEff, List.mem_map] at hq
      obtain ⟨w, hw, hwa⟩ := hq
      cases hf : firstSurv s s.F.tail (w :: s.ancs w) with
      | none => rw [hf] at hwa; simp only [Option.getD_none] at hwa; subst hwa; exact h.noAnchor q hw
      | some z =>
        rw [hf] at hwa; simp only [Option.getD_some] at hwa; subst hwa
        rcases List.mem_cons.1 (firstSurv_some hf).1 with rfl | hz
        · exact h.noAnchor q hw
        · exact h.noDesc w hz
  | read a' ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact h
  | write a' ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact due_of_same h rfl h.live rfl fun q hq => ⟨q, hq⟩
  | writeShared a' ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact due_of_same h rfl h.live rfl fun q hq => ⟨q, hq⟩
  | pin p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact due_of_same h rfl h.live rfl fun q hq => ⟨q, hq⟩
  | unpin o =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    exact due_of_same h rfl h.live rfl fun q hq => ⟨q, hq⟩
  | endUse p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    refine due_of_same h ?_ h.live
      ((shrink_map _ rfl fun z => ?_).trans (shrink_map _ rfl fun z => ?_)).ancs ?_
    · simp [endUseEff, cleanup, endUseS, hy, yh, heldIn, HolderLive, h.live]
    · split <;> simp
    · split <;> simp
    · intro q hq
      simp only [endUseEff, cleanup, endUseS] at hq
      split at hq
      · cases hq
      · exact ⟨q, hq⟩
  | free p g =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    have hnf := due_not_freed hinv h hpre hy
    refine due_of_same h ?_ h.live
      ((shrink_map _ rfl fun z => ?_).trans (shrink_map _ rfl fun z => ?_)).ancs
      fun q hq => ⟨q, hq⟩
    · simp [freeEff, cleanup, freeS, hy, yh, heldIn, HolderLive, h.live, hnf]
    · split <;> simp
    · split <;> simp
  | alloc pr ow ls =>
    cases hop with
    | ok =>
      refine ⟨⟨y, by simp [allocEff, List.getElem?_append_left hal, hy], ya, ym, yo, yh⟩, h.live,
        noDesc_extend rfl h.noDesc ?_, ?_⟩
      · intro z hz
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
        exact .inl rfl
      · intro q hq
        simp only [allocEff] at hq
        split at hq
        · cases hq
        · exact h.noAnchor q hq
  | store b p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    have hne : b ≠ a := hn
    unfold storeEff
    split
    · rename_i yb hyb
      refine due_of_same h ?_ h.live (Ern.ControlFlow.B4.Shrink.ancs (s := s)
        ⟨by simp, fun j z' hz => ?_⟩) ?_
      · simp only [List.getElem?_set, hne, ↓reduceIte]
      · simp only [List.getElem?_set] at hz
        split at hz
        · rename_i hj; subst hj
          split at hz
          · cases hz; exact ⟨yb, hyb, rfl, rfl, rfl, id⟩
          · cases hz
        · exact ⟨z', hz, rfl, rfl, rfl, id⟩
      · intro q hq
        simp only at hq
        split at hq
        · rcases List.mem_append.1 hq with hq | hq
          · exact ⟨p, hq⟩
          · exact absurd (List.mem_singleton.1 hq).symm hne
        · exact ⟨q, hq⟩
    · exact h

/-! ## Runs and frame depth (B5.5.1, B5.5.2) -/

/-- A run of accepted steps (S1 §58: every step `ok`). -/
inductive ORun (k : K) : S3 → List KernelOp → S3 → Prop where
  | nil (s : S3) : ORun k s [] s
  | cons {s t u : S3} {op : KernelOp} {ops : List KernelOp} : op.Step k s (.ok t) →
      ORun k t ops u → ORun k s (op :: ops) u

/-- Frame depth of a run above its first frame (S1 §72, §73): `O6` opens a frame, `O7` closes
one; `none` when an `O7` would close the frame current at the start of the run. -/
def Depth : Nat → List KernelOp → Option Nat
  | d, [] => some d
  | d, .enter _ _ :: l => Depth (d + 1) l
  | 0, .exit :: _ => none
  | d + 1, .exit :: l => Depth d l
  | d, _ :: l => Depth d l

/-- The stack after an accepted step other than `O6` and `O7` is unchanged (S1 §60–§75). -/
theorem step_F {k : K} {s s' : S3} {op : KernelOp} (hop : op.Step k s (.ok s'))
    (he : ∀ ps ls, op ≠ .enter ps ls) (hx : op ≠ .exit) : s'.F = s.F := by
  cases op with
  | enter ps ls => exact absurd rfl (he ps ls)
  | exit => exact absurd rfl hx
  | release b =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨x, hx', -⟩ := hpre.active
    rw [releaseEff_eq hx']
  | alloc => cases hop with | ok => rfl
  | store b p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
    unfold storeEff; split <;> rfl
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | write => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | writeShared => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | endUse => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl
  | free => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; rfl

/-- **Persistence of a due reservation on a run** (B5.5.1, B5.5.2; S1 §57–§75): from a state
satisfying the inherited invariants where `a` is `Due` for the frame `f`, current at the start
with `d` nested frames above the owner stack `G`, along every run of accepted steps none of which
breaks `a` and whose frame depth never closes the owner frame, `a` stays `Due`, and the stack
is `G` with as many nested frames on top as the final depth. -/
theorem due_run {k : K} {a f : Nat} (hdd : DDSound k) {G : List Nat} (hG : G.head? = some f) :
    ∀ {s s' : S3} {ops : List KernelOp} {d e : Nat}, ORun k s ops s' → KInv s →
      HeldAnchored s → Due s a f → (∃ fs, s.F = fs ++ G ∧ fs.length = d) →
      (∀ op ∈ ops, ¬ Breaks a op) → Depth d ops = some e →
      KInv s' ∧ HeldAnchored s' ∧ Due s' a f ∧ ∃ fs, s'.F = fs ++ G ∧ fs.length = e := by
  intro s s' ops d e hrun
  induction hrun generalizing d with
  | nil s =>
    intro hinv hh hd hF _ hD
    simp only [Depth, Option.some.injEq] at hD; subst hD
    exact ⟨hinv, hh, hd, hF⟩
  | @cons s t u op ops hop _ ih =>
    intro hinv hh hd hF hn hD
    obtain ⟨fs, hfs, hfl⟩ := hF
    have hinv' := op_preserves hdd hinv hh hop
    have hh' := op_preserves_heldAnchored hinv.1 hh hop
    have hn0 := hn op List.mem_cons_self
    have hnr : ∀ o ∈ ops, ¬ Breaks a o := fun o ho => hn o (List.mem_cons_of_mem _ ho)
    have other : (∀ ps ls, op ≠ .enter ps ls) → op ≠ .exit → Depth d ops = some e →
        KInv u ∧ HeldAnchored u ∧ Due u a f ∧ ∃ fs, u.F = fs ++ G ∧ fs.length = e :=
      fun he hx hD' => ih hinv' hh' (due_step hinv hd hop hn0 (fun h => absurd h hx))
        ⟨fs, by rw [step_F hop he hx, hfs], hfl⟩ hnr hD'
    cases op with
    | enter ps ls =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      exact ih hinv' hh' (due_step hinv hd hop hn0 (by intro h; cases h))
        ⟨s.nF :: fs, by rw [show (enterEff s ps ls).F = s.nF :: s.F from rfl, hfs]; rfl,
          by rw [List.length_cons, hfl]⟩ hnr hD
    | exit =>
      cases d with
      | zero => cases hD
      | succ d =>
        cases fs with
        | nil => cases hfl
        | cons g fs =>
          have hwf := hinv.1.frames
          have hgf : f ≠ s.top := by
            intro hft
            have hnd := hwf.2.1
            rw [hfs] at hnd
            unfold S3.top at hft; rw [hfs] at hft
            simp only [List.cons_append, List.headD_cons] at hft
            have hfG : f ∈ G := List.mem_of_head? hG
            simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
            exact hnd.1 (.inr (hft ▸ hfG))
          obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
          refine ih hinv' hh' (due_step hinv hd hop hn0 fun _ => hgf) ⟨fs, ?_, Nat.succ.inj hfl⟩ hnr hD
          show s.F.tail = fs ++ G; rw [hfs]; rfl
    | derive => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | split => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | release => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | transfer => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | depend => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | read => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | write => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | writeShared =>
      exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | pin => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | unpin => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | endUse => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | free => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | alloc => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)
    | store => exact other (fun _ _ h => by cases h) (fun h => by cases h) (by cases d <;> exact hD)

/-! ## Release at the due point (B5.5.3, B5.5.4) -/

/-- **The five components of `ReleasePre`** (S1 §62.1–§62.4; B5.5.3): a due reservation whose
owner frame is current is active, derived, held by the current frame, has no active descendant
and anchors no usable place. -/
theorem due_releasePre {s : S3} {a f : Nat} (h : Due s a f) (ht : s.top = f) :
    ReleasePre s a := by
  obtain ⟨y, hy, ya, -, yo, yh⟩ := h.entry
  refine ⟨⟨y, hy, ya⟩, ?_, ?_, fun j _ hj => absurd hj (h.noDesc j), fun q _ _ hq =>
    absurd hq (h.noAnchor q)⟩
  · rw [hy]; exact yo
  · rw [hy]; show HolderRight s y.holder; rw [yh]; exact ht.symm

/-- **A list of distinct due reservations of one owner frame, current, is releasable**
(B5.5.3, B5.5.4): `release_list_reverse` and `release_list_perm` apply. -/
theorem due_release_list {s : S3} {f : Nat} {l : List Nat} (hn : l.Nodup)
    (h : ∀ a ∈ l, Due s a f) (ht : s.top = f) : ReleasableList s l := by
  refine ⟨hn, fun a ha => ?_, fun a ha => due_releasePre (h a ha) ht⟩
  obtain ⟨y, hy, -, -, -, yh⟩ := (h a ha).entry
  exact ⟨y, f, hy, yh⟩

/-- **No anchor is a due reservation** (B5.5.3): in particular, after a completed sub-call, no
anchor of the place receiving the delivered value is a due reservation. -/
theorem due_not_anchor {s : S3} {a f : Nat} (h : Due s a f) (q : Nat) : a ∉ s.D q :=
  h.noAnchor q

end Ern.ControlFlow.B5
