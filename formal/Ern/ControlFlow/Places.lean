import Ern.ControlFlow.Machine

/-!
# The places along an execution (B2.1.4, B2.2.2, B2.8.5; S1 §40, §46, §57)

* no transition removes a place, changes its structural parent or revives it (`Grow`, `run_grow`): the
  index of a place is its abstract identity, never taken twice;
* a place that no transition ends or moves keeps its owner and its death marker (`Spares`, `lstep_stays`);
* no transition pins a dead leaf (`lstep_unpinned`);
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

theorem grow_shape {s : S3} {h : Holder} {ls : LocalShape} :
    Grow s.P s.dead (shapeP s.P h ls.toShape) fun q => if s.P.length ≤ q then false else s.dead q := by
  refine ⟨by simp [shapeP], fun q hq => ?_, fun q hq hd => ?_⟩
  · simp only [parentOf, shapeP, List.getElem?_append_left hq]
  · simp [Nat.not_le.2 hq, hd]

theorem grow_transfer (s : S3) (src dst : Nat) :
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
    | stopped σ₁ => cases hs <;> exact .refl _

/-! ## Places that a transition spares -/

/-- The inherited transition `lbl` neither ends the place `q` nor changes its owner, read on its operands and
the places before it (S1 §69, §70: storage owned by an ended place; S1 §63, S2 C5: storage owned by a
transferred one). -/
def Spares (P : List Place) (q : Nat) : Label → Prop
  | .kernel _ (.endUse p) => ¬ OwnedIn P p q
  | .kernel _ (.free p _) => ¬ FreedPlace P p q
  | .kernel _ (.transfer src _) => ∀ pl, P[q]? = some pl → ¬ heldIn P src pl.owner
  | .spawnVal _ _ _ vs => ∀ v ∈ vs, ∀ pl, P[q]? = some pl → ¬ heldIn P v.1 pl.owner
  | _ => True

/-- The place `q` has the same parent, owner and death marker in two states (S1 §40). -/
structure Stays (S S' : SC) (q : Nat) : Prop where
  place : S'.P[q]? = S.P[q]?
  dead : S'.dead q = S.dead q

theorem Stays.refl (S : SC) (q : Nat) : Stays S S q := ⟨rfl, rfl⟩
theorem Stays.trans {S S' S'' : SC} {q : Nat} (h : Stays S S' q) (h' : Stays S' S'' q) : Stays S S'' q :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem stays_shape {s : S3} {h : Holder} {ls : LocalShape} {q : Nat} (hq : q < s.P.length) :
    (shapeP s.P h ls.toShape)[q]? = s.P[q]? ∧ (if s.P.length ≤ q then false else s.dead q) = s.dead q :=
  ⟨by simp only [shapeP, List.getElem?_append_left hq], by simp [Nat.not_le.2 hq]⟩

private theorem stays_transfer {s : S3} {src dst q : Nat}
    (h : ∀ pl, s.P[q]? = some pl → ¬ heldIn s.P src pl.owner) :
    (transferEff s src dst).P[q]? = s.P[q]? := by
  simp only [transferEff, List.getElem?_map]
  cases hp : s.P[q]? with
  | none => rfl
  | some pl => simp [h pl hp]

/-- An inherited kernel operation that spares a place keeps it (S1 §§60–75). -/
theorem opStepC_stays {k : K} {op : KernelOp} {c q : Nat} {s s' : SC} (h : opStepC k op c s (.ok s'))
    (hq : q < s.P.length) (hs : Spares s.P q (.kernel c op)) : Stays s s' q := by
  cases op with
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨stays_transfer (s := s.view c) hs, rfl⟩
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨rfl, rfl⟩
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold storeEffC storeEff; split <;> exact ⟨rfl, rfl⟩
  | enter =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨(stays_shape (s := s.view c) hq).1, (stays_shape (s := s.view c) (h := .frame 0) (ls := []) hq).2⟩
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact ⟨rfl, rfl⟩
  | endUse p =>
    obtain ⟨_, hR, rfl⟩ := SyncPreserveAux.viewStep_ok h
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
    exact ⟨rfl, by simp [SC.set, endUseEff, endUseS, cleanup, show ¬ OwnedIn (s.view c).P p q from hs]; rfl⟩
  | free p a =>
    obtain ⟨_, hR, rfl⟩ := SyncPreserveAux.viewStep_ok h
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
    exact ⟨rfl, by simp [SC.set, freeEff, freeS, cleanup, show ¬ FreedPlace (s.view c).P p q from hs]; rfl⟩
  | _ =>
    obtain ⟨t, hR, rfl⟩ := SyncPreserveAux.viewStep_ok h
    first
      | (cases hR; first
          | exact ⟨(stays_shape (s := s.view c) hq).1,
              (stays_shape (s := s.view c) (h := .frame 0) (ls := []) hq).2⟩
          | exact ⟨rfl, rfl⟩)
      | (obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
         first
          | exact ⟨rfl, rfl⟩
          | (unfold releaseEff; split <;> exact ⟨rfl, rfl⟩))

private theorem heldIn_grow {S S' : SC} (g : GrowS S S') {src : Nat} {h : Holder}
    (hh : ∀ o, h = .place o → o < S.P.length)
    (h' : heldIn S'.P src h) : heldIn S.P src h := by
  cases h with
  | frame => exact h'
  | place o =>
    have ho := hh o rfl
    refine ⟨ho, h'.2.imp_right fun hc => ?_⟩
    rwa [chain_congr (org' := parentOf S.P) fun j hj => g.parent j (Nat.lt_of_le_of_lt hj ho)] at hc

/-- Every inherited transition that spares a place keeps it (S1 §§60–78; S2 C2, C4–C8, C13–C19, C39). -/
theorem lstep_stays {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : SC × SyncReg × ArenaReg} {q : Nat}
    (hw : WF3 st.1.flat) (h : LStep ks L lbl st st') (hq : q < st.1.P.length) (hs : Spares st.1.P q lbl) :
    Stays st.1 st'.1 q := by
  have same : ∀ {S S' : SC}, S'.P = S.P → S'.dead = S.dead → Stays S S' q := fun hP hd =>
    ⟨by rw [hP], by rw [hd]⟩
  cases h with
  | kernel hop => exact opStepC_stays hop hq hs
  | @spawn s _ _ _ c _ _ hst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hst
    exact ⟨(stays_shape (s := s.view c) hq).1, (stays_shape (s := s.view c) (h := .frame 0) (ls := []) hq).2⟩
  | terminate ht => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht; exact same rfl rfl
  | join hj => cases hj; exact .refl _ _
  | deriveSync hd => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hd; exact same rfl rfl
  | newMutex hn => obtain ⟨-, rfl⟩ := hn; exact same rfl rfl
  | acquire ha => obtain ⟨_, _, _, _, rfl⟩ := ha; exact same rfl rfl
  | unlock hu =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu
    show Stays _ (prospectiveUnlock _ _ _) q
    unfold prospectiveUnlock releaseEff
    dsimp only
    split <;> exact same rfl rfl
  | resetLock hr => obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; exact same rfl rfl
  | @spawnVal s s' reg ar c ps ls vs hst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hst
    obtain ⟨pl, hpl⟩ : ∃ pl, s.P[q]? = some pl := ⟨_, List.getElem?_eq_some_iff.2 ⟨hq, rfl⟩⟩
    have key : ∀ (vs : List (Nat × Nat)) (t : SC), GrowS s t → Stays s t q →
        (∀ v ∈ vs, ¬ heldIn s.P v.1 pl.owner) → Stays s (transfersEff c t vs) q := by
      intro vs
      induction vs with
      | nil => exact fun t _ h _ => h
      | cons v vs ih =>
        intro t g h hv
        refine ih (transferEffC t c v.1 v.2) (g.trans (grow_transfer (t.view c) _ _)) ?_
          fun w hw => hv w (List.mem_cons_of_mem _ hw)
        refine h.trans ⟨stays_transfer (s := t.view c) fun pl' hp hh => ?_, rfl⟩
        have : pl' = pl := by
          have := h.place; rw [show t.P[q]? = some pl' from hp, hpl] at this; cases this; rfl
        subst this
        exact hv v (List.mem_cons_self ..) (heldIn_grow g (fun o ho => hw.owners.2.1 q _ o hpl ho) hh)
    show Stays s (yieldEff (transfersEff c (spawnCreate s c ls) vs) ps s.nF) q
    refine Stays.trans (S' := transfersEff c (spawnCreate s c ls) vs) ?_ ⟨rfl, rfl⟩
    exact key vs (spawnCreate s c ls) (grow_shape (s := s.view c))
      ⟨(stays_shape (s := s.view c) hq).1, (stays_shape (s := s.view c) (h := .frame 0) (ls := []) hq).2⟩
      fun v hv => hs v hv pl hpl
  | newArena hn => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hn; exact .refl _ _
  | issue hi => cases hi with
    | ok _ _ _ h₁ h₂ =>
      exact (opStepC_stays h₁ hq trivial).trans
        (opStepC_stays h₂ (Nat.lt_of_lt_of_le hq (opStepC_grow h₁).len) trivial)
  | reset hr =>
    obtain ⟨_, _, -, h₁, h₂, -⟩ := resetStepC_ok (k := ks.toK) hr
    exact (opStepC_stays h₁ hq trivial).trans
      (opStepC_stays h₂ (Nat.lt_of_lt_of_le hq (opStepC_grow h₁).len) trivial)
  | readShared => exact .refl _ _
  | writeShared ha => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ha; exact same rfl rfl
  | cas hc =>
    rcases cas_ok_cases hc with hk | rfl
    · exact opStepC_stays hk hq trivial
    · exact .refl _ _

/-! ## Dead leaves and pins -/

/-- An inherited kernel operation pins no dead leaf (S1 §74: `pin` requires a usable place). -/
theorem opStepC_unpinned {k : K} {op : KernelOp} {c l : Nat} {s s' : SC} (hw : WF3 s.flat)
    (h : opStepC k op c s (.ok s')) (hd : s.dead l = true) (hp : s.flat.pin l = false) :
    s'.flat.pin l = false := by
  have same : ∀ {t : SC}, t.pins = s.pins → t.flat.pin l = false := fun e =>
    (congrFun (S3.pin_congr (s := s.flat) e) l).trans hp
  cases op with
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same rfl
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same rfl
  | store a p => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same (pins_storeEff _ a p)
  | enter => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same rfl
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same (pins_exitEff _)
  | pin p =>
    obtain ⟨_, hR, rfl⟩ := SyncPreserveAux.viewStep_ok h
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 hR
    cases hn : ((s.set (pinEff (s.view c) p)).flat).pin l with
    | false => rfl
    | true =>
      obtain ⟨i, ob, hi, ha, hl⟩ := S3.pin_iff.1 hn
      rcases List.mem_append.1 (List.mem_of_getElem? hi) with hm | hm
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
        rw [show s.flat.pin l = true from S3.pin_iff.2 ⟨i, ob, hi, ha, hl⟩] at hp; cases hp
      · cases List.mem_singleton.1 hm
        have h₁ := (hw.deadOf (mem_footprint.1 hl).2.2).symm.trans hd
        have h₂ : s.dead p = false := EndFree.dead_false hpre.usable
        rw [show s.flat.dead p = s.dead p from rfl, h₂] at h₁; cases h₁
  | unpin o =>
    obtain ⟨_, hR, rfl⟩ := SyncPreserveAux.viewStep_ok h
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
    cases hn : ((s.set (unpinEff (s.view c) o)).flat).pin l with
    | false => rfl
    | true => rw [show s.flat.pin l = true from pin_of_pin_unpinEff (s := s.view c) (o := o) hn] at hp; cases hp
  | _ =>
    obtain ⟨t, hR, rfl⟩ := SyncPreserveAux.viewStep_ok h
    first
      | (cases hR; exact same rfl)
      | (obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
         first
          | exact same rfl
          | exact same (pins_releaseEff _ _)
          | exact same (pins_splitEff _ _ _)
          | exact same (pins_deriveEff _ _ _ _))

/-- No inherited transition pins a dead leaf (S1 §74; S2 C2). -/
theorem lstep_unpinned {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : SC × SyncReg × ArenaReg}
    {l : Nat} (hdd : DDSound ks.toK) (hk : KInvCA st.1) (h : LStep ks L lbl st st')
    (hl : l < st.1.P.length) (hd : st.1.dead l = true) (hp : st.1.flat.pin l = false) : st'.1.flat.pin l = false := by
  have hw := hk.1.1.2
  have same : ∀ {t : SC}, t.pins = st.1.pins → t.flat.pin l = false := fun e =>
    (congrFun (S3.pin_congr (s := st.1.flat) e) l).trans hp
  have two : ∀ {op op' : KernelOp} {c : Nat} {s₁ s₂ : SC}, op ≠ .exit →
      opStepC ks.toK op c st.1 (.ok s₁) → opStepC ks.toK op' c s₁ (.ok s₂) → s₂.flat.pin l = false :=
    fun he h₁ h₂ => opStepC_unpinned (opStepC_preservesC hdd hk he h₁).1.1.2 h₂
      ((opStepC_grow h₁).dead l hl hd) (opStepC_unpinned hw h₁ hd hp)
  cases h with
  | kernel hop => exact opStepC_unpinned hw hop hd hp
  | spawn hst => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hst; exact same rfl
  | terminate ht => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht; exact same rfl
  | join hj => cases hj; exact hp
  | deriveSync h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; exact same rfl
  | newMutex hn => obtain ⟨-, rfl⟩ := hn; exact same rfl
  | acquire ha => obtain ⟨_, _, _, _, rfl⟩ := ha; exact same rfl
  | unlock hu =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu
    refine same ?_
    unfold prospectiveUnlock releaseEff
    dsimp only
    split <;> rfl
  | resetLock hr => obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; exact same rfl
  | @spawnVal s s' reg ar c ps ls vs hst =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hst
    have key : ∀ (vs : List (Nat × Nat)) (t : SC), t.pins = s.pins → (transfersEff c t vs).pins = s.pins := by
      intro vs
      induction vs with
      | nil => exact fun t h => h
      | cons v vs ih => exact fun t h => ih _ h
    exact same (key vs (spawnCreate s c ls) rfl)
  | newArena hn => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hn; exact hp
  | issue hi => cases hi with
    | ok _ _ _ h₁ h₂ => exact two (fun e => by cases e) h₁ h₂
  | reset hr =>
    obtain ⟨_, _, -, h₁, h₂, -⟩ := resetStepC_ok (k := ks.toK) hr
    exact two (fun e => by cases e) h₁ h₂
  | readShared => exact hp
  | writeShared ha => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ha; exact same rfl
  | cas hc =>
    rcases cas_ok_cases hc with hk | rfl
    · exact opStepC_unpinned hw hk hd hp
    · exact hp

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
