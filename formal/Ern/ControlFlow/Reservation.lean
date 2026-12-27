import Ern.ControlFlow.Invocations

/-!
# What a reservation keeps (B4.4.4)

`specs/ERN_Control_Flow_Specification_v0.md`, B4.4.4. An authority of own mode `Observe` that is active at both ends of an interval of an
execution, whatever the contexts that act, was active in between, with the same footprint (`reservation_active`): no transition
reactivates it, the O6 and the O8 only change its holder, and its end by an O3, by the O7 of its frame or by the death of its
holder is final. On each leaf that it covers, during this interval:

* the leaf is usable, and no authority has the effective mode `Modify` (`reservation_guards`);
* its initialization is kept, unless an O11 has written it (`reservation_keeps`);
* its content in `V`, if it is an ordinary leaf, is kept under the same exception. An O11 needs `Observe` only, and a leaf of
  the `Confined` discipline is ordinary, so the exception is necessary; a leaf without shared discipline receives no O11
  (`reservation_content`).

Nothing is said of a storage that the leaf owns, of the content of an Atomic leaf, or beyond the end of the reservation.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## At a state -/

/-- `a` is an active authority of own mode `Observe` that covers the leaf `l` (B4.4.1, B4.4.4). -/
def Reserves (S : SC) (a l : Nat) : Prop := ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = .observe ∧ l ∈ y.footprint

/-- An authority derived from one of own mode `Observe` has own mode `Observe` (S1 §51). -/
theorem ancs_observe {s : S3} (h2 : I2 s) {a : Nat} {y : Authority} (hy : s.A[a]? = some y) (hm : y.mode = .observe) :
    ∀ n j z, j < n → s.A[j]? = some z → a ∈ s.ancs j → z.mode = .observe
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, z, hj, hz, ha => by
    obtain ⟨o, ho, hlt, ha⟩ := mem_chain ha
    have ho : z.origin = some o := by simpa [S3.org, hz] using ho
    obtain ⟨x, hx, hle, -, -⟩ := h2 j z o hz ho
    have hxm : x.mode = .observe := by
      rcases ha with rfl | ha
      · exact (Option.some.inj (hy.symm.trans hx)) ▸ hm
      · exact ancs_observe h2 hy hm n o x (by omega) hx ha
    rw [hxm] at hle; cases hz' : z.mode <;> simp_all [Mode.le]

/-- **A reserved leaf is usable, and no authority has the effective mode `Modify` on it** (B4.4.4; S1 §43, §50, §51, §57). -/
theorem reserved_guards {S : SC} (hk : KInvCA S) {a l : Nat} (h : Reserves S a l) :
    S.flat.Usable l ∧ ∀ b, effective S.flat b l ≠ some .modify := by
  obtain ⟨y, hy, ya, ym, yl⟩ := h
  obtain ⟨⟨⟨-, hw⟩, ⟨⟨h1, h2, -⟩, -, hnd⟩, -⟩, -⟩ := hk
  refine ⟨Decidable.byContradiction fun hu => ?_, fun b hb => ?_⟩
  · obtain ⟨hl, hlf⟩ := hw.footprints a y hy l yl
    exact hnd a y hy ya l hu l (mem_footprint.2 ⟨hl, hlf, hl, .inl rfl⟩) yl
  · obtain ⟨z, hz, za, zl, zm, h0⟩ := eff_modify hb
    by_cases hab : a = b
    · subst hab; cases Option.some.inj (hy.symm.trans hz); rw [ym] at zm; cases zm
    by_cases hba : b ∈ S.flat.ancs a
    · have := mem_descModes hy ya yl hba
      rw [h0] at this; cases this
    by_cases hba' : a ∈ S.flat.ancs b
    · rw [ancs_observe h2 hy ym _ b z (Nat.lt_succ_self b) hz hba'] at zm; cases zm
    · rw [(h1 a b y z l hab hy hz ya za yl zl hba' hba).2] at zm; cases zm

/-- A reserved leaf is outside every place on which a context has an exercisable right to modify (S1 §43). -/
theorem Reserves.not_modified {S : SC} (hk : KInvCA S) {a l c p : Nat} (h : Reserves S a l) (hp : HasRight (S.view c) .modify p) :
    l ∉ region S p := fun hl => by
  obtain ⟨b, -, -, hb⟩ := hp
  have hb : Ern.MemoryModel.Access.Allows (effective S.flat b l) .modify := hb l hl
  exact (reserved_guards hk h).2 b (by
    unfold Ern.MemoryModel.Access.Allows OptP at hb; split at hb
    · rename_i e he; rw [he]; cases e
      · exact absurd hb (by decide)
      · rfl
    · exact hb.elim)

/-! ## Along a step -/

/-- The step writes the leaf `l` by an O11 (S1 §68; S2 C39): a shared store, an RMW, or the success of a CAS. -/
def SharedWrite (S : SC) : Demand Θ → Obs → Nat → Prop
  | .store _ p _ _, _, l | .rmw _ p _ _ _, _, l | .cas _ p _ _ _ _ _, .cas _ true, l => l ∈ region S p
  | _, _, _ => False

/-- An O11 writes no leaf without a shared discipline (S2 C35, C39). -/
theorem Succ.shared_discipline {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (h : Succ c r st o w st')
    {l : Nat} (hl : SharedWrite st.S r o l) : Θ.ks.SharedDiscipline l ≠ none := by
  have hpre := (kout_ok h.1 h.2.2.1).1
  cases r with
  | store a p ord vs => exact hpre.discipline.1 l hl
  | rmw a p ord f args =>
    obtain ⟨l', sz, al, hr, hd, -⟩ := (hpre 0).discipline
    have hl : l ∈ region st.S p := hl
    rw [hr, List.mem_singleton] at hl; rw [hl, hd]; nofun
  | cas a p sc fl f e n =>
    cases o with
    | cas v b => cases b with
      | false => exact hl.elim
      | true =>
        have hp := hpre.2
        cases hu : unitOf (region st.S p) with
        | none => rw [hu] at hp; exact hp.elim
        | some l' =>
          rw [hu] at hp
          have hl : l ∈ region st.S p := hl
          rw [unitOf_eq hu, List.mem_singleton] at hl
          obtain ⟨sz, al, hd⟩ := hp.atomic
          rw [hl, hd]; nofun
    | _ => exact hl.elim
  | _ => exact hl.elim

/-- **One step keeps what a reservation covers** (B4.4.4), whatever its context: the initialization of the leaf, unless the step is an O11 on
it, and its content, under the same exception, if the reservation is still active after the step. -/
theorem reserved_step {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S)
    (hk' : KInvCA st'.S) (h : Succ c r st o w st') {a l : Nat} (ha : Reserves st.S a l) (ha' : Reserves st'.S a l)
    (hn : ¬ SharedWrite st.S r o l) : st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok h.1 h.2.2.1
  have hV := h.2.2.2.1
  have hu := (reserved_guards hk ha).1
  have hlt := hu.lt
  have out : ∀ {p}, HasRight (st.S.view c) .modify p → l ∉ region st.S p := fun hp => ha.not_modified hk hp
  have written : ∀ {ls vs : List Nat}, l ∉ ls → setContents Θ st.V ls vs l = st.V l := fun hl => by
    unfold setContents; rw [assoc_none hl]; split <;> rfl
  -- the storage that ends with the step is not that of the leaf
  have dropped : ∀ {e : List Nat}, l ∉ e → dropContents st.S (effS st.S c r o) e st.V l = st.V l := fun he => by
    unfold dropContents
    refine ite_eq_right fun h => h.elim he fun hd => hd.2.2 ?_
    rw [← hS]; exact (reserved_guards hk' ha').1
  cases r with
  | value | pure | readV | observe | join => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl⟩
  | derive | split | depend | pin | unpin | bootDerive => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl⟩
  | release b =>
    refine ⟨by rw [hS]; show (releaseEff (st.S.view c) b).I l = _; unfold releaseEff; split <;> rfl, fun _ => by rw [hV]; rfl⟩
  | write b p vs =>
    have hl : l ∉ region st.S p := fun hl => (reserved_guards hk ha).2 b (hpre.effectiveModify l hl)
    exact ⟨by rw [hS]; exact ite_eq_right hl, fun _ => by rw [hV]; exact written hl⟩
  | store b p ord vs => exact ⟨by rw [hS]; exact ite_eq_right hn, fun _ => by rw [hV]; exact written hn⟩
  | rmw b p ord f args => exact ⟨by rw [hS]; exact ite_eq_right hn, fun _ => by rw [hV]; rfl⟩
  | cas b p sc fl f e n =>
    refine ⟨?_, fun _ => by rw [hV]; rfl⟩
    rw [hS]
    cases o with
    | cas v b => cases b with
      | false => rfl
      | true => exact ite_eq_right hn
    | _ => exact h.1.elim
  | transfer b src b' dst =>
    have h₁ := out hpre.srcRight; have h₂ := out hpre.dstRight
    refine ⟨by rw [hS]; exact (ite_eq_right h₂).trans (ite_eq_right h₁), fun _ => ?_⟩
    rw [hV]; show moveContents st.S src dst st.V l = _
    unfold moveContents
    cases e : sourceOf st.S src dst l with
    | none => exact ite_eq_right h₁
    | some l₀ =>
      exact absurd (mem_footprint.2 ⟨hlt, ((hk.1.1.2).footprints a _ ha.choose_spec.1 l ha.choose_spec.2.2.2).2,
        corr_partOf (s := st.S.flat) hk.1.1.2 hpre.dstUsable.lt _ _ _ (Nat.lt_succ_self _) (sourceOf_some e).2⟩) h₂
  | install x b p =>
    have hl : l ≠ p := fun e => out hpre.right (by
      rw [e]; exact mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩)
    refine ⟨?_, fun _ => by rw [hV]; exact written (by simpa using hl)⟩
    rw [hS]; show (storeEff (st.S.view c) x p).I l = _
    unfold storeEff; split
    · exact ite_eq_right hl
    · rfl
  | endV p =>
    have hl := out hpre.right
    exact ⟨by rw [hS]; exact ite_eq_right hl, fun _ => by rw [hV]; exact dropped hl⟩
  | free p b => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; exact dropped List.not_mem_nil⟩
  | bootExit | exit => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; exact dropped List.not_mem_nil⟩
  | alloc | bootEnter | enter => exact ⟨by rw [hS]; exact ite_eq_right (Nat.not_le.2 hlt), fun _ => by rw [hV]; rfl⟩

/-! ## Along an execution -/

/-- The transition writes the leaf `l` by an O11. -/
def Act.SharedWrite (S : SC) (l : Nat) : Act Θ X → Prop
  | .op _ (.core d) o _ _ => ControlFlow.SharedWrite S d o l
  | _ => False

section
variable {P : Program Θ Empty} {m : Mach}

/-- **An authority that is active at both ends of an interval was active in between** (B4.4.4; S1 §42, §58), with the same mode
and the same footprint, whatever this footprint is, the empty one included: the identity is enough. -/
theorem reservation_active {s s₁ s' : RunState (Ctl Θ Empty)} {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr₁ : Run (Step P (Ext.empty Θ) m) s h₁ s₁) (hr₂ : Run (Step P (Ext.empty Θ) m) s₁ h₂ s') {a : Nat} {y : Authority}
    (hy : (stateAt s).A[a]? = some y) (ha' : (stateAt s').flat.Active a) :
    ∃ z, (stateAt s₁).A[a]? = some z ∧ z.active = true ∧ z.mode = y.mode ∧ z.footprint = y.footprint := by
  obtain ⟨z, hz, hm, hf, -⟩ := (run_counted (Ext.empty_lawful m) hr₁).2 a y hy
  obtain ⟨z', hz', za⟩ := (run_counted (Ext.empty_lawful m) hr₂).2.active_back ha' (lt_of_getElem? hz)
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  exact ⟨z, hz, za, hm, hf⟩

/-- **What a reservation guarantees during its interval** (B4.4.4): at each state between two ends where `a` is active, `a` still
covers the leaf with its own mode `Observe`, the leaf is usable, and no authority has the effective mode `Modify` on it. -/
theorem reservation_guards (hdd : DDSound Θ.ks.toK) {s s₁ s' : RunState (Ctl Θ Empty)}
    {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s))
    (hr₁ : Run (Step P (Ext.empty Θ) m) s h₁ s₁) (hr₂ : Run (Step P (Ext.empty Θ) m) s₁ h₂ s') {a l : Nat}
    (ha : Reserves (stateAt s) a l) (ha' : (stateAt s').flat.Active a) :
    Reserves (stateAt s₁) a l ∧ (stateAt s₁).flat.Usable l ∧ ∀ b, effective (stateAt s₁).flat b l ≠ some .modify := by
  obtain ⟨y, hy, -, ym, yl⟩ := ha
  obtain ⟨z, hz, za, zm, zf⟩ := reservation_active hr₁ hr₂ hy ha'
  have h : Reserves (stateAt s₁) a l := ⟨z, hz, za, zm.trans ym, zf ▸ yl⟩
  exact ⟨h, reserved_guards (run_kInvCA (Ext.empty_lawful m) hdd hr₁ hk) h⟩

/-- **What a reservation keeps** (B4.4.4): over an interval at both ends of which `a` is active, the initialization of a leaf that `a`
covers is the same at both ends, and so is its content in `V` if the leaf is ordinary, unless the history has an O11 on this
leaf. The contexts that act are arbitrary; the steps may be entries, installations, nested exits and the ends of other
storage. The interval can be cut at any state (`reservation_guards`), so this holds at each state of it. -/
theorem reservation_keeps (hdd : DDSound Θ.ks.toK) {s s' : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s)) (hr : Run (Step P (Ext.empty Θ) m) s h s') {a l : Nat}
    (ha : Reserves (stateAt s) a l) (ha' : (stateAt s').flat.Active a) :
    ((stateAt s').I l = (stateAt s).I l ∧ (Ordinary Θ l → (sharedAt s').V l = (sharedAt s).V l)) ∨
      ∃ x ∈ h, x.2.SharedWrite x.1.st.S l := by
  have e : ∀ s : RunState (Ctl Θ Empty), (sharedAt s).S = stateAt s := fun s => by cases s <;> rfl
  induction hr with
  | nil => exact .inl ⟨rfl, fun _ => rfl⟩
  | @cons σ a₀ s₁ s₂ h hs hr ih =>
    have hr₁ : Run (Step P (Ext.empty Θ) m) (.running σ) [(σ, a₀)] s₁ := .cons hs (.nil _)
    have hk₁ := run_kInvCA (Ext.empty_lawful m) hdd hr₁ hk
    have h₁ := (reservation_guards hdd hk hr₁ hr ha ha').1
    rcases ih hk₁ h₁ ha' with ⟨h₂, h₃⟩ | ⟨x, hx, hw⟩
    · by_cases hw : a₀.SharedWrite σ.st.S l
      · exact .inr ⟨_, List.mem_cons_self, hw⟩
      · left
        have : (stateAt s₁).I l = σ.st.S.I l ∧ (Ordinary Θ l → (sharedAt s₁).V l = σ.st.V l) := by
          cases hs with
          | tau | complete | trap => exact ⟨rfl, fun _ => rfl⟩
          | failed => exact (by assumption : Empty).elim
          | @op c q r o out _ _ _ hout =>
            cases r with
            | ext x => exact x.elim
            | core d =>
              obtain ⟨res, hs, -⟩ := hout
              exact reserved_step hk hk₁ hs ha h₁ hw
        exact ⟨h₂.trans this.1, fun ho => (h₃ ho).trans (this.2 ho)⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hw⟩

/-- **The content of a leaf without shared discipline is kept**, without exception (B4.4.4; S2 C35, C39): no O11 writes it. -/
theorem reservation_content (hdd : DDSound Θ.ks.toK) {s s' : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s)) (hr : Run (Step P (Ext.empty Θ) m) s h s') {a l : Nat}
    (ha : Reserves (stateAt s) a l) (ha' : (stateAt s').flat.Active a) (hl : Θ.ks.SharedDiscipline l = none) :
    (stateAt s').I l = (stateAt s).I l ∧ (sharedAt s').V l = (sharedAt s).V l := by
  have ho : Ordinary Θ l := by unfold Ordinary AtomicLeaf; rw [hl]; exact ⟨by simp, by simp⟩
  rcases reservation_keeps hdd hk hr ha ha' with h | ⟨x, hx, hw⟩
  · exact ⟨h.1, h.2 ho⟩
  · exfalso
    obtain ⟨σ, a₀⟩ := x
    obtain ⟨s₁, hs⟩ : ∃ s₁, Step P (Ext.empty Θ) m σ a₀ s₁ := by
      clear ha ha' hk
      induction hr with
      | nil => cases hx
      | cons hs _ ih =>
        rcases List.mem_cons.1 hx with e | hx
        · cases e; exact ⟨_, hs⟩
        · exact ih hx
    cases hs with
    | tau | complete | trap | failed => exact hw
    | @op c q r o out _ _ _ hout =>
      cases r with
      | ext x => exact x.elim
      | core d => obtain ⟨res, hs, -⟩ := hout; exact hs.shared_discipline hw hl

end

end Ern.ControlFlow
