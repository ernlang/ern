import Ern.ControlFlow.B4.Reservation

/-!
# B4 — contracts and the frame property

Level 4 of block B4 (control flow design text, B4.3, B4.8): what the caller may conclude without
opening the body.

* `Contract`, `Satisfies`, `Progress` (B4.3): a precondition on the entry state of the body, a
  relation on the effects of every prefix, a relation for an execution stopped by a step that is
  not accepted, an entry–exit relation per issue; an implementation satisfies the contract over
  all its executions from the installed state, unfinished prefixes and rejected steps included;
  progress is a separate predicate.
* `NoLent`, `nolent_no_use`, `FrameRun.preserve` (B4.8, by case): an existing authority of a caller
  frame that is neither yielded nor lent (no active descendant covering any of its leaves) stays
  so, with the same footprint, through every run during which its frame is not the current one;
  its leaves stay usable with the same initialization state; every operation of the sixteen that
  would use it is rejected.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

open Ern.MemoryModel.Access

/-! ## Contracts (B4.3) -/

/-- A run of accepted kernel steps (S1 §58). -/
inductive ORun (k : K) : S3 → List KernelOp → S3 → Prop where
  | nil (s : S3) : ORun k s [] s
  | cons {s t u : S3} {op : KernelOp} {ops : List KernelOp} : op.Step k s (.ok t) →
      ORun k t ops u → ORun k s (op :: ops) u

/-- **A semantic contract** (B4.3, [P]): a precondition on the entry state of the body, a relation
on the effects of every prefix (entry state, current state), a relation for an execution stopped
by a step that is not accepted (entry state, state before that step, outcome `reject` or `fail`),
and an entry–exit relation per issue (`true`: delivering edge; `false`: edge without delivery).

Not represented: parameter resource relations, global and implicit requirements, eligibility,
which a concrete contract encodes in these relations. -/
structure Contract where
  pre : S3 → Prop
  prefixRel : S3 → S3 → Prop
  stopRel : S3 → S3 → Outcome3 S3 → Prop
  post : Bool → S3 → S3 → Prop

/-- **An implementation satisfies a contract** (B4.3): from every installed state satisfying
the precondition, over every execution of the body, every prefix runs to a state in the prefix
relation, an execution stopped by a step that is not accepted is in the stop relation, and the
complete run ends in the relation of its issue. Unfinished prefixes and rejected steps are among
the executions; progress (no step rejected) is the separate predicate `Progress`. -/
def Satisfies (k : K) (c : Contract) (body : List KernelOp) (issue : Bool) : Prop :=
  ∀ s, c.pre s → (∀ n s', ORun k s (body.take n) s' → c.prefixRel s s') ∧
    (∀ n s' op o, ORun k s (body.take n) s' → body[n]? = some op → op.Step k s' o →
      (∀ t, o ≠ .ok t) → c.stopRel s s' o) ∧
    ∀ s', ORun k s body s' → c.post issue s s'

/-- **Progress of an implementation** (B4.3): from every installed state satisfying the
precondition, the step after every prefix of the body is accepted. -/
def Progress (k : K) (c : Contract) (body : List KernelOp) : Prop :=
  ∀ s, c.pre s → ∀ n s' op, ORun k s (body.take n) s' → body[n]? = some op →
    ∃ s'', op.Step k s' (.ok s'')

/-! ## Frame property by case (B4.8) -/

/-- An authority of a caller frame that is neither yielded nor lent (B4.8, B4-O19): on every leaf
of its footprint it satisfies the invariant of `RInv` for the frame `f` (active, own mode
`Modify`, derived, held by `f`, no active descendant covering the leaf, `f` live).

Not represented (uncovered by this case): root authorities of the caller's locals (`origin =
none`), `Observe` authorities, authorities held by places, resources reached through dependencies
`O5`, ownership, pins, administration rights and implicit effects. -/
def NoLent (s : S3) (g f : Nat) : Prop := ∀ l ∈ s.afp g, RInv s g l f

/-- An authority held by a frame that is not the current one is exercisable in no mode (S1
§43). -/
theorem not_exercisable_of_frame {s : S3} {g f : Nat} {y : Authority} (hy : s.A[g]? = some y)
    (hh : y.holder = .frame f) (hf : f ≠ s.top) {m : Mode} : ¬ s.ExercisableAt g m := by
  intro he
  cases he with
  | base hy' _ _ hh' => rw [hy] at hy'; cases hy'; rw [hh] at hh'; cases hh'; exact hf rfl
  | held hy' _ _ hh' _ _ => rw [hy] at hy'; cases hy'; rw [hh] at hh'; cases hh'

/-- Under `I2`, the footprint of a descendant is included in the footprint of each of its
ancestors (S1 §51). -/
theorem fp_sub_ancs {s : S3} (h2 : I2 s) : ∀ n j, j < n → ∀ {z : Authority} {o : Nat}
    {y : Authority}, s.A[j]? = some z → o ∈ s.ancs j → s.A[o]? = some y →
      ∀ l ∈ z.footprint, l ∈ y.footprint
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, hj, z, o, y, hz, ho, hy => by
    obtain ⟨o', ho', hlt, ho''⟩ := mem_chain ho
    have hzo : z.origin = some o' := by simpa [S3.org, hz] using ho'
    obtain ⟨x', hx', -, hfp, -⟩ := h2 j z o' hz hzo
    rcases ho'' with rfl | ho''
    · rw [hx'] at hy; cases hy; exact hfp
    · exact fun l hl => fp_sub_ancs h2 n o' (by omega) hx' ho'' hy l (hfp l hl)

/-- No `Modify` grounding of a nonempty place descends from an unlent authority of a frame that is
not current (S1 §43, §51, §63.4, §69.2, §70.3; B4.8). -/
theorem nolent_no_chain {s : S3} {g f l : Nat} (hinv : KInv s) (h : RInv s g l f)
    (hn : NoLent s g f) (hf : f ≠ s.top) {p g' : Nat} (hg : Grounds s .modify p g')
    (hp : p < s.P.length) (hc : RightChain s g' g) : False := by
  obtain ⟨y, hy, -, -, -, -, hh⟩ := h.auth
  rcases hc with rfl | hc
  · exact not_exercisable_of_frame hy hh hf hg.2.1
  · obtain ⟨l', hl'⟩ := exists_mem_footprint hinv.1 (s.P.length - p + 1) p (by omega) hp
    have ha := hg.2.2 l' hl'
    unfold Allows OptP at ha
    split at ha
    · rename_i m hm
      obtain ⟨x, hx, xa, xl, -⟩ := effective_some hm
      have hly : l' ∈ y.footprint :=
        fp_sub_ancs hinv.2.1.1.2.1 (g' + 1) g' (Nat.lt_succ_self _) hx hc hy l' xl
      exact (hn l' (by simp [S3.afp, hy, hly])).noDesc g' x hx xa xl hc
    · exact ha

/-- **Every operation using an unlent authority of a caller frame is rejected while that frame is
not current** (S1 §43, §60–§75; B4.8): no accepted step uses it on any of its leaves. -/
theorem nolent_no_use {k : K} {s s' : S3} {op : KernelOp} {g f : Nat} (hinv : KInv s)
    (hn : NoLent s g f) (hf : f ≠ s.top) (hop : op.Step k s (.ok s')) :
    ∀ l ∈ s.afp g, ¬ KUse s g l f op := by
  intro l hl hu
  have h := hn l hl
  have h1 : I1 s := hinv.2.1.1.1
  obtain ⟨y, hy, -, -, -, -, hh⟩ := h.auth
  have nex := fun {m : Mode} => not_exercisable_of_frame (m := m) hy hh hf
  have ngr : ∀ {m : Mode} {q g' : Nat}, Grounds s m q g' → l ∈ footprint s.P q → False :=
    fun hg hq => by
      have := rinv_grounds h1 h hg hq; subst this; exact nex hg.2.1
  have nhr : ∀ {q : Nat}, HasRight s .modify q → l ∈ footprint s.P q → False :=
    fun ⟨_, ha, he, hal⟩ hq => ngr ⟨ha, he, hal⟩ hq
  have hll : ∀ {l'}, l' ∈ s.afp g → l' ∈ footprint s.P l' := fun {l'} hl' => by
    obtain ⟨hlt, hleaf⟩ := hinv.1.footprints g y hy l' (by simpa [S3.afp, hy] using hl')
    exact mem_footprint.2 ⟨hlt, hleaf, hlt, .inl rfl⟩
  rcases hu with hr | hl'
  · cases op with
    | derive src _ _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : src = g := hr; subst this; exact nex hpre.exercisable
    | split src _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : src = g := hr; subst this; exact nex hpre.exercisable
    | release a =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : a = g := hr; subst this
      have := hpre.holderRight; unfold OptP at this; rw [hy] at this
      simp only [hh, HolderRight] at this; exact hf this
    | enter ps _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have := hpre.params g hr; unfold OptP at this; rw [hy] at this
      have h' := this.2.1; rw [hh] at h'; cases h'; exact hf rfl
    | exit => exact hf hr
    | free p a =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      obtain ⟨l', hl'g, hfp⟩ := (hr : ∃ l' ∈ s.afp g, FreedPlace s.P p l')
      have hfl : FreedLeaf s p l' := by
        obtain ⟨hlt, hleaf, -⟩ := mem_footprint.1 (hll hl'g)
        rcases hfp with hpo | how
        · exact .inl (mem_footprint.2 ⟨hlt, hleaf, hpo⟩)
        · refine .inr ⟨hleaf, usable_of_rinv hinv (hn l' hl'g), fun hu => ?_⟩
          have hd : (freeS s p).dead l' = true := by simp [freeS, FreedPlace, how]
          cases hu with
          | frame _ hd' => rw [hd] at hd'; cases hd'
          | place _ hd' => rw [hd] at hd'; cases hd'
      obtain ⟨g', hg, hc⟩ := free_chain (hn l' hl'g) hpre hfl
      have hp : p < s.P.length := by
        have := hpre.ownedRoot; unfold OwnedRoot OptP at this
        split at this
        · exact lt_of_getElem? ‹_›
        · exact this.elim
      exact nolent_no_chain hinv h hn hf hg hp hc
    | store a _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : a = g := hr; subst this
      have := hpre.derivedHeld; unfold OptP at this; rw [hy] at this
      have h' := this.2.2; rw [hh] at h'; cases h'; exact hf rfl
    | _ => exact hr.elim
  · cases op with
    | read a _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : a = g := hl'; subst this; exact nex hpre.exercisable
    | write a _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : a = g := hl'; subst this; exact nex hpre.exercisable
    | writeShared a _ =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : a = g := hl'; subst this; exact nex hpre.exercisable
    | transfer src dst =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      rcases (hl' : l ∈ footprint s.P src ∨ l ∈ footprint s.P dst) with h' | h'
      · exact nhr hpre.srcRight h'
      · exact nhr hpre.dstRight h'
    | store _ p =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      have : p = l := hl'; subst this
      exact nhr hpre.right (hll hl)
    | endUse p =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      obtain ⟨g', hg, hc⟩ := endUse_chain h hpre hl'
      exact nolent_no_chain hinv h hn hf hg hpre.usable.lt hc
    | free p a =>
      obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 hop
      obtain ⟨g', hg, hc⟩ := free_chain h hpre hl'
      have hp : p < s.P.length := by
        have := hpre.ownedRoot; unfold OwnedRoot OptP at this
        split at this
        · exact lt_of_getElem? ‹_›
        · exact this.elim
      exact nolent_no_chain hinv h hn hf hg hp hc
    | _ => exact hl'.elim

/-- An accepted step does not shrink the list of authorities (S1 §42: identities are never
reused). -/
theorem step_len {k : K} {s s' : S3} {op : KernelOp} (hop : op.Step k s (.ok s')) :
    s.A.length ≤ s'.A.length := by
  cases op with
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [deriveEff, S3.addAuth]
  | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [splitEff]
  | release a =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hop
    obtain ⟨x, hx, -⟩ := hpre.active
    rw [releaseEff_eq hx]; simp
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [transferEff]
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact Nat.le_refl _
  | enter => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [enterEff, length_mapI]
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [exitEff, length_mapI]
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact Nat.le_refl _
  | write => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact Nat.le_refl _
  | writeShared => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact Nat.le_refl _
  | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact Nat.le_refl _
  | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; exact Nat.le_refl _
  | endUse => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [endUseEff, cleanup, endUseS]
  | free => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; simp [freeEff, cleanup, freeS]
  | alloc => cases hop with | ok hst _ => rw [Alloc.allocEff_A hst]; simp
  | store => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop; unfold storeEff; split <;> simp

/-- **One step of the callee keeps an unlent authority of a caller frame unlent, with the same
footprint** (S1 §42, §43; B4.8). -/
theorem nolent_step {k : K} {s s' : S3} {op : KernelOp} {g f : Nat} (hinv : KInv s)
    (hn : NoLent s g f) (hg : g < s.A.length) (hf : f ≠ s.top) (hop : op.Step k s (.ok s')) :
    NoLent s' g f ∧ s'.afp g = s.afp g ∧ g < s'.A.length ∧ ∀ l ∈ s.afp g, s'.I l = s.I l := by
  have hnu := nolent_no_use hinv hn hf hop
  have hg' : g < s'.A.length := Nat.lt_of_lt_of_le hg (step_len hop)
  have hafp : s'.afp g = s.afp g := by
    obtain ⟨z, hz, -, hfp, -⟩ := step_old hop (List.getElem?_eq_getElem hg') hg
    simp [S3.afp, hz, List.getElem?_eq_getElem hg', hfp]
  refine ⟨fun l hl => ?_, hafp, hg', fun l hl => init_step hinv (hn l hl) hop (hnu l hl)⟩
  rw [hafp] at hl
  exact rinv_step hinv.1 (hn l hl) hop fun h => hnu l hl (.inl h)

/-- A run of accepted steps of a callee during which the frame `f` is never the current one
(B4.8: the frames of the callers while the body runs). -/
inductive FrameRun (k : K) (f : Nat) : S3 → List KernelOp → S3 → Prop where
  | nil (s : S3) : FrameRun k f s [] s
  | cons {s t u : S3} {op : KernelOp} {ops : List KernelOp} : op.Step k s (.ok t) →
      f ≠ s.top → FrameRun k f t ops u → FrameRun k f s (op :: ops) u

/-- **Frame property, by case** (B4.8, B4-O19): from a state satisfying the inherited
invariants (`KInv`, `HeldAnchored`), an existing authority of a caller frame `f` that is neither
yielded nor lent stays unlent, with the same footprint, through every run during which `f` is not
the current frame; every leaf of its footprint stays usable with the same initialization state.

Not represented: the content of the leaves, anchors, ownership, pins, resources not covered by a
frame-held authority. -/
theorem FrameRun.preserve {k : K} {f g : Nat} {s s' : S3} {ops : List KernelOp}
    (hdd : DDSound k) (hrun : FrameRun k f s ops s') (hinv : KInv s) (hh : HeldAnchored s)
    (hn : NoLent s g f) (hg : g < s.A.length) :
    KInv s' ∧ HeldAnchored s' ∧ NoLent s' g f ∧ s'.afp g = s.afp g ∧
      ∀ l ∈ s.afp g, s'.I l = s.I l ∧ s'.Usable l := by
  induction hrun with
  | nil => exact ⟨hinv, hh, hn, rfl, fun l hl => ⟨rfl, usable_of_rinv hinv (hn l hl)⟩⟩
  | cons hop hf _ ih =>
    have hinv' := op_preserves hdd hinv hh hop
    have hh' := op_preserves_heldAnchored hinv.1 hh hop
    obtain ⟨hn', hafp, hg', hI⟩ := nolent_step hinv hn hg hf hop
    obtain ⟨a, b, c, d, e⟩ := ih hinv' hh' hn' hg'
    refine ⟨a, b, c, d.trans hafp, fun l hl => ?_⟩
    obtain ⟨e1, e2⟩ := e l (hafp ▸ hl)
    exact ⟨e1.trans (hI l hl), e2⟩

end Ern.ControlFlow.B4
