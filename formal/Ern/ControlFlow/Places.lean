import Ern.ControlFlow.Machine

/-!
# The places along an execution (B2.1.4, B2.2.2, B2.8.5; S1 §40, §46, §57)

* no transition removes a place, changes its structural parent or revives it (`Grow`, `run_grow`): the
  index of a place is its abstract identity, never taken twice;
* two distinct structural roots share no place (`root_unique`).

These are facts of the inherited transitions, for every demand, extension and interleaving. They say
nothing of the physical storage (B2.8.5).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The places of a state are those of an earlier one, with the same structural parents, followed by new
ones, and the dead ones stay dead (S1 §40, §57). -/
structure Grow (P : List Place) (d : Nat → Bool) (P' : List Place) (d' : Nat → Bool) : Prop where
  len : P.length ≤ P'.length
  parent : ∀ q < P.length, parentOf P' q = parentOf P q
  dead : ∀ q < P.length, d q = true → d' q = true

theorem Grow.refl (P : List Place) (d : Nat → Bool) : Grow P d P d :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h⟩

theorem Grow.trans {P P' P'' : List Place} {d d' d'' : Nat → Bool} (h : Grow P d P' d')
    (h' : Grow P' d' P'' d'') : Grow P d P'' d'' :=
  ⟨Nat.le_trans h.len h'.len,
    fun q hq => (h'.parent q (Nat.lt_of_lt_of_le hq h.len)).trans (h.parent q hq),
    fun q hq hd => h'.dead q (Nat.lt_of_lt_of_le hq h.len) (h.dead q hq hd)⟩

/-- The growth of the places between two shared states. -/
def GrowS (S S' : SC) : Prop := Grow S.P S.dead S'.P S'.dead

theorem GrowS.refl (S : SC) : GrowS S S := Grow.refl _ _

theorem GrowS.trans {S S' S'' : SC} (h : GrowS S S') (h' : GrowS S' S'') : GrowS S S'' := Grow.trans h h'

private theorem GrowS.same {S S' : SC} (hP : S'.P = S.P) (hd : S'.dead = S.dead) : GrowS S S' := by
  unfold GrowS; rw [hP, hd]; exact Grow.refl _ _

private theorem grow_shape {s : S3} {h : Holder} {ls : LocalShape} :
    Grow s.P s.dead (shapeP s.P h ls.toShape) fun q => if s.P.length ≤ q then false else s.dead q := by
  refine ⟨by simp [shapeP], fun q hq => ?_, fun q hq hd => ?_⟩
  · simp only [parentOf, shapeP, List.getElem?_append_left hq]
  · simp [Nat.not_le.2 hq, hd]

private theorem grow_transfer (s : S3) (src dst : Nat) :
    Grow s.P s.dead (transferEff s src dst).P (transferEff s src dst).dead :=
  ⟨by simp [transferEff], fun q _ => transfer_parentOf s src dst ▸ rfl, fun _ _ h => h⟩

/-- An inherited kernel operation keeps the places, their parents and the dead ones (S1 §§60–75). -/
theorem opStepC_grow {k : K} {op : KernelOp} {c : Nat} {s s' : SC} (h : opStepC k op c s (.ok s')) :
    GrowS s s' := by
  cases op with
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact grow_transfer (s.view c) _ _
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact .same rfl rfl
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold storeEffC storeEff; split <;> exact .same rfl rfl
  | enter => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact grow_shape (s := s.view c)
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact .same rfl rfl
  | _ =>
    obtain ⟨o, hR, ho⟩ := h
    cases o with
    | reject => cases ho
    | fail => cases ho
    | ok t =>
      cases ho
      first
        | (cases hR; first
            | exact grow_shape (s := s.view c)
            | exact .same rfl rfl)
        | (obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
           first
            | exact .same rfl rfl
            | exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ hd => by
                simp only [SC.set, freeEff, freeS, endUseEff, endUseS, cleanup, Bool.or_eq_true]
                exact .inl hd⟩
            | (unfold releaseEff; split <;> exact .same rfl rfl))

/-- Every inherited transition keeps the places, their parents and the dead ones (S1 §§60–78; S2 C2, C4–C8,
C13–C19, C23, C39). -/
theorem lstep_grow {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : SC × SyncReg × ArenaReg}
    (h : LStep ks L lbl st st') : GrowS st.1 st'.1 := by
  have transfers : ∀ (c : Nat) (vs : List (Nat × Nat)) (t : SC), GrowS t (transfersEff c t vs) := by
    intro c vs
    induction vs with
    | nil => exact fun t => .refl t
    | cons v vs ih => exact fun t => GrowS.trans (S' := transferEffC t c v.1 v.2) (grow_transfer (t.view c) _ _) (ih _)
  cases h with
  | kernel hop => exact opStepC_grow hop
  | @spawn s _ _ _ c _ _ hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact grow_shape (s := s.view c)
  | terminate ht => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht; exact .same rfl rfl
  | join hj => cases hj; exact .refl _
  | deriveSync hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact .same rfl rfl
  | newMutex hn => obtain ⟨-, rfl⟩ := hn; exact .same rfl rfl
  | acquire ha => obtain ⟨_, _, _, _, rfl⟩ := ha; exact .same rfl rfl
  | unlock hu =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu
    show GrowS _ (prospectiveUnlock _ _ _)
    unfold prospectiveUnlock releaseEff
    dsimp only
    split <;> exact .same rfl rfl
  | resetLock hr => obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; exact .same rfl rfl
  | @spawnVal s s' reg ar c ps ls vs hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    exact GrowS.trans (S' := spawnCreate s c ls) (grow_shape (s := s.view c)) (transfers c vs _)
  | newArena hn => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hn; exact .refl _
  | issue hi => cases hi with
    | ok _ _ _ h₁ h₂ => exact (opStepC_grow h₁).trans (opStepC_grow h₂)
  | reset hr =>
    obtain ⟨_, _, -, h₁, h₂, -⟩ := resetStepC_ok (k := ks.toK) hr
    exact (opStepC_grow h₁).trans (opStepC_grow h₂)
  | readShared => exact .refl _
  | writeShared hw => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hw; exact .same rfl rfl
  | cas hc =>
    rcases cas_ok_cases hc with hk | rfl
    · exact opStepC_grow hk
    · exact .refl _

theorem lrun_grow {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {ls : List Label}
    (h : LRun ks L st ls st') : GrowS st.1 st'.1 := by
  induction h with
  | nil => exact .refl _
  | cons hs _ ih => exact (lstep_grow hs).trans ih

/-- The state of the storage at the end of a prefix; a stop keeps it (B1-D01). -/
def stateAt : RunState (Ctl Θ X) → SC
  | .running σ | .stopped σ => σ.st.S

/-- On every prefix of every execution, the places keep their index and their structural parent, and a dead
place stays dead (S1 §40, §57; B2.2.2: a new unit takes new identities). -/
theorem run_grow {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) s h s') : GrowS (stateAt s) (stateAt s') := by
  induction hr with
  | nil => exact .refl _
  | @cons σ a s₁ s₂ h hs _ ih =>
    refine GrowS.trans ?_ ih
    cases s₁ with
    | running σ₁ => exact lrun_grow (step_trace hE hs).restricted.run
    | stopped σ₁ => cases hs; exact .refl _

/-! ## Distinct roots share no place -/

/-- The place reached by the parents from `p` that has no parent is unique (S1 §40). -/
private theorem chainF_root {org : Nat → Option Nat} {q r : Nat} (hq : org q = none) (hr : org r = none) :
    ∀ {n p : Nat}, q ∈ chainF org n p → r ∈ chainF org n p → q = r
  | 0, _, h, _ => by simp [chainF] at h
  | n + 1, p, h, h' => by
    unfold chainF at h h'
    cases ho : org p with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h h'
      split at h
      · rename_i hlt
        simp only [hlt, ite_true, List.mem_cons] at h h'
        have top : ∀ x, org o = none → x ∉ chainF org n o := by
          intro x hn; cases n <;> simp [chainF, hn]
        rcases h with rfl | h <;> rcases h' with rfl | h'
        · rfl
        · exact absurd h' (top _ hq)
        · exact absurd h (top _ hr)
        · exact chainF_root hq hr h h'
      · cases h

/-- Two structural roots that share a place are the same (S1 §40). -/
theorem root_unique {P : List Place} {q r r' : Nat} (hr : RootPlace P r) (hr' : RootPlace P r')
    (h : partOf P q r) (h' : partOf P q r') : r = r' := by
  obtain ⟨-, rfl | hc⟩ := h
  · exact EndFree.eq_of_partOf_root hr h'
  · obtain ⟨-, rfl | hc'⟩ := h'
    · rw [chain_none hr'.2] at hc; cases hc
    · exact chainF_root hr.2 hr'.2 hc hc'

end Ern.ControlFlow
