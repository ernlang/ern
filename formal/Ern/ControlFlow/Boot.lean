import Ern.ControlFlow.EvalOrderObs
import Ern.ConcurrencyModel.SafeTrace

/-!
# Initial state, entry and termination

Exploratory formalization of the design text of the evaluation model, section B1.6 (P27 to P30).
The design text is not normative; the frozen specifications prevail.

* `bootState`: the initial state of the reference for declared statics, empty registers, and
  the logical store that gives the content `init0` to the leaves of the domain (Spec 1 §47;
  C3). `boot_vinvO`, `boot_vvalid`, `boot_storedRepr`, `boot_uninit`: the invariants of the
  store hold in it, and an `Uninit` static leaf has no content.
* `entryProg`: the entry protocol (B1.6, P28): in frame 0, the derivation of the required
  authorities (Spec 1 §60); the entry of a child frame that receives them as parameters (Spec 1
  §72); the body; the exit (Spec 1 §73). `exit_released`: an authority that does not survive
  the exit is not active after it.
* `NormalTerminal` (B1.6, P30), `normalTerminal_noStep`, `deadlock_not_normalTerminal`, under
  the named premise `EndedCoherent`.
* `InitFirst` (B1.6, P29), `LinkedTo`, `init_mo_first`: under `EventConsistent`, a
  correspondence, `InitFirst` and the creation obligations that link a context to the initial
  context, an initial write of a unit is before, for `mo`, every modification of the unit by a
  step of the context (C31, C32 item 2, C34).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## The initial state (B1.6, P27; Spec 1 §47; C3) -/

section Init

variable (ks : KShared) (init0 : Nat → Nat) (statics : Statics)

/-- The initial concurrent state (Spec 1 §47; C3): the initial state of the kernel for the
declared statics, with the initial context alone. -/
def bootSC : SC := SC.ofS3 (S3.init statics)

/-- The initial logical store (B1.6, P27): the content `init0` for the leaves of the domain of
the initial state, and no content elsewhere. -/
def bootV : VStore := fun l => if VDomO ks (bootSC statics) l then some (init0 l) else none

/-- The initial state of the instance (B1.6, P27; Spec 1 §47): the initial concurrent state,
empty registers, the initial logical store. -/
def bootState : EState := ((bootSC statics, [], []), bootV ks init0 statics)

/-- B1.6, P27: the invariant of the domain holds in the initial state. -/
theorem boot_vinvO : VInvO ks (bootSC statics) (bootV ks init0 statics) := by
  intro l
  unfold bootV
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun e => (by cases e), fun e => absurd e h⟩

/-- B1.6, P27: if `init0` is a valid content for the declared type of every leaf of the domain
of the initial state, the initial logical store is valid. -/
theorem boot_vvalid {K : TyContract}
    (h : ∀ l, VDomO ks (bootSC statics) l → K.Valid (K.tyOf l) (init0 l)) :
    VValid K (bootV ks init0 statics) := by
  intro l v hv
  unfold bootV at hv
  split at hv
  · next hd => cases hv; exact h l hd
  · cases hv

/-- Spec 1 §47: the initial state has no derived authority. -/
theorem boot_no_derived {a : Nat} {y : Authority} (h : (bootSC statics).A[a]? = some y) :
    y.origin = none := by
  simp only [bootSC, SC.ofS3, S3.init, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨i, -, rfl⟩ := h
  rfl

/-- B1.6, P27; Spec 1 §47: the initial state stores no authority, hence the passive
representation of the stored authorities holds in it, whatever the representation. -/
theorem boot_storedRepr (rep : Nat → Nat) :
    StoredRepr rep ks (bootSC statics) (bootV ks init0 statics) := by
  intro l a hs _
  unfold StoredBy at hs
  cases hy : (bootSC statics).A[a]? with
  | none => rw [hy] at hs; exact hs.elim
  | some y =>
    rw [hy] at hs
    exact absurd (boot_no_derived statics hy) hs.2.1

/-- B1.6, P27; Spec 1 §47: a static leaf declared `Uninit` has no content in the initial logical
store. -/
theorem boot_uninit {l : Nat} (h : ((statics[l]?).map (·.2)).getD false = false) :
    bootV ks init0 statics l = none := by
  unfold bootV
  split
  · next hd =>
    have hI : (bootSC statics).I l = .init := hd.2.2.1
    simp only [bootSC, SC.ofS3, S3.init, h] at hI
    cases hI
  · rfl

end Init

/-! ## The entry protocol (B1.6, P28; Spec 1 §45, §72, §73) -/

section Entry

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- The entry protocol (B1.6, P28). In frame 0, the derivation of each required authority, of
source, region and mode `ds`, bound in order (Spec 1 §60); the entry of a child frame of locals
`ls` that receives the derived authorities as parameters (Spec 1 §72); the body. The control
then issues the exit of the frame (Spec 1 §73) and is back in frame 0, where the program has no
other step. -/
def entryProg (ds : List (Nat × List Nat × Mode)) (ls : LocalShape)
    (body : Prog (safeInterface pm ks L K T D)) : Prog (safeInterface pm ks L K T D) :=
  .seq (seqList (((List.range ds.length).zip ds).map fun d =>
      .op (fun _ => ⟨.kernel (.derive d.2.1 d.2.2.1 d.2.2.2) (), rfl⟩) (fun _ => 0) (some d.1)
        .trap))
    (.frame (fun e => ⟨.kernel (.enter ((List.range ds.length).map e) ls) (), rfl⟩) .trap body)

/-- Spec 1 §73, `ok` effect: an authority that does not survive the exit of the current frame
of `c` is not active after it. An authority held by the exiting frame does not survive. -/
theorem exit_released {k : Access.K} {s s' : SC} {c a : Nat} (h : opStepC k .exit c s (.ok s'))
    (hs : ¬ Survives (s.view c) (s.view c).F.tail a) {y : Authority} (hy : s'.A[a]? = some y) :
    y.active = false := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  have hA : (exitEffC s c).A[a]? = (s.A[a]?).map (exitG (s.view c) (s.view c).F.tail (0 + a)) :=
    getElem?_mapI _ 0 s.A a
  rw [hA] at hy
  cases hz : s.A[a]? with
  | none => rw [hz] at hy; cases hy
  | some z =>
    rw [hz] at hy
    simp only [Option.map_some, Option.some.injEq, Nat.zero_add] at hy
    subst hy
    simp only [exitG, hs, ↓reduceIte]

/-- Spec 1 §73, `ok` effect: an authority held by a frame that is not a frame of the stack after
the exit does not survive it. -/
theorem not_survives_of_frame {s : S3} {F₀ : Frames} {a f : Nat} {z : Authority}
    (hz : s.A[a]? = some z) (hh : z.holder = .frame f) (hf : f ∉ F₀) : ¬ Survives s F₀ a := by
  unfold Survives
  rw [hz]
  rintro ⟨-, hl⟩
  rw [hh] at hl
  exact hf hl

/-! ## Normal termination (B1.6, P30; C7, C8) -/

/-- **Normal termination** (B1.6, P30): the initial context has completed the entry protocol,
and no other context is live. -/
def NormalTerminal (cfg : Config (safeInterface pm ks L K T D)) : Prop :=
  cfg.Finished 0 ∧ ∀ c, c ≠ 0 → ¬ cfg.st.1.1.Live c

/-- Named premise: a context that has a control state and is not live has finished (C7: the
end of a context is its last step). -/
def EndedCoherent (cfg : Config (safeInterface pm ks L K T D)) : Prop :=
  ∀ c th, cfg.thr c = some th → ¬ cfg.st.1.1.Live c → th.head = .finished

/-- Every control state of a `NormalTerminal` configuration is finished. -/
theorem normalTerminal_finished {cfg : Config (safeInterface pm ks L K T D)}
    (hn : NormalTerminal cfg) (hc : EndedCoherent cfg) {c : Nat}
    {th : Thread (safeInterface pm ks L K T D)} (hth : cfg.thr c = some th) :
    th.head = .finished := by
  by_cases h0 : c = 0
  · subst h0
    obtain ⟨th', hth', hh⟩ := hn.1
    rw [hth] at hth'
    cases hth'
    exact hh
  · exact hc c th hth (hn.2 c h0)

/-- **B1.6, P30**: in a `NormalTerminal` configuration no step is possible and no context waits
legally. -/
theorem normalTerminal_noStep {P : RealParams (safeInterface pm ks L K T D)} {pol : TrapPolicy}
    {cfg : Config (safeInterface pm ks L K T D)} (hn : NormalTerminal cfg)
    (hc : EndedCoherent cfg) : cfg.NoStep P pol ∧ ∀ c, ¬ cfg.LegalWait c := by
  refine ⟨fun l cfg' hst => ?_, ?_⟩
  · have hk := hst.kstep
    have hth : ∃ th, cfg.thr l.ctx = some th := by
      cases hk with
      | ctl hth _ _ => exact ⟨_, hth⟩
      | op hth _ _ _ _ _ => exact ⟨_, hth⟩
      | fail hth _ _ _ => exact ⟨_, hth⟩
    obtain ⟨th, hth⟩ := hth
    exact finished_no_step hk ⟨th, hth, normalTerminal_finished hn hc hth⟩
  · rintro c ⟨r, ⟨th, hd, hth, hh⟩, -⟩
    rw [normalTerminal_finished hn hc hth] at hh
    cases hh

/-- **B1.6, P30; C8**: a deadlock is not a normal termination: a context waits legally in
it. -/
theorem deadlock_not_normalTerminal {P : RealParams (safeInterface pm ks L K T D)}
    {pol : TrapPolicy} {cfg : Config (safeInterface pm ks L K T D)} (hc : EndedCoherent cfg)
    (hd : cfg.Deadlock P pol) : ¬ NormalTerminal cfg := by
  intro hn
  obtain ⟨c, hw⟩ := hd.2.2.2
  exact (normalTerminal_noStep (P := P) (pol := pol) hn hc).2 c hw

end Entry

/-! ## Initial writes (B1.6, P29; C31, C32, C34) -/

section InitWrites

variable {E U V S : Type} {G : Events.Graph E Nat U V S} {σ : Nat → SC × SyncReg × ArenaReg}
  {lbls : List Label} {ρ : StepEvents E}

/-- **`InitFirst`** (B1.6, P29): every initial write is an event of the initial context `c₀`,
before, for `po`, every step event of that context. -/
def InitFirst (G : Events.Graph E Nat U V S) (lbls : List Label) (ρ : StepEvents E)
    (init : E → Bool) (c₀ : Nat) : Prop :=
  ∀ w, init w = true → G.ctx w = c₀ ∧
    ∀ j (h : j < lbls.length) d, lbls[j].requester = c₀ → ρ.ev j = some d → G.po w d

/-- The creation obligations that link a context to the initial context `c₀` (C28; C32 item 2):
the context is `c₀`, or a step of a linked context creates it, that step has an event, and the
context has a marker `start`. A correspondence gives neither the event nor the marker. -/
inductive LinkedTo (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) (ρ : StepEvents E)
    (c₀ : Nat) : Nat → Prop where
  | init : LinkedTo σ lbls ρ c₀ c₀
  | child {p c s : Nat} {e x : E} : LinkedTo σ lbls ρ c₀ p → Creates σ lbls s c →
      (∃ h : s < lbls.length, lbls[s].requester = p) → ρ.ev s = some e → ρ.start c = some x →
      LinkedTo σ lbls ρ c₀ c

/-- C28; C32 item 2: under a correspondence, every step event of a context linked to the initial
context, other than it, is after, for `hb`, a step event of the initial context: the event of
the creating step is before the marker `start` for `sw`, and the marker is before the step
events of the created context for `po`. -/
theorem linked_hb (hcor : Corresponds G σ lbls ρ) {c₀ c : Nat} (hl : LinkedTo σ lbls ρ c₀ c) :
    c ≠ c₀ → ∀ j (h : j < lbls.length) m, lbls[j].requester = c → ρ.ev j = some m →
      ∃ i, ∃ hi : i < lbls.length, ∃ d, lbls[i].requester = c₀ ∧ ρ.ev i = some d ∧ G.HB d m := by
  induction hl with
  | init => exact fun h => absurd rfl h
  | @child p c s e x _ hc hs he hx ih =>
    intro _ j hj m hreq hm
    obtain ⟨hs', hsp⟩ := hs
    have hsw : G.SW e x :=
      .inr (.inl ⟨c, hcor.spawnRole s c hc e he, (hcor.start c x hx).2.1⟩)
    have hpo : G.po x m := (hcor.start c x hx).2.2 j hj m hreq hm
    have hb : G.HB e m := .tail (.single (.inr hsw)) (.inl hpo)
    by_cases hp : p = c₀
    · exact ⟨s, hs', e, hsp.trans hp, he, hb⟩
    · obtain ⟨i, hi, d, hreq', hd, hbd⟩ := ih hp s hs' e hsp he
      exact ⟨i, hi, d, hreq', hd, G.hb_trans hbd hb⟩

/-- **An initial write is first for `mo`** (B1.6, P29; C31, C32 item 2, C34). Under
`EventConsistent`, a correspondence, `InitFirst` and the creation obligations that link the
context `c` to the initial context, an initial write of the unit `u` is before, for `mo`, every
modification of `u` by a step of `c`: the initial write is before the modification for `hb`, and
the coherence excludes the other order of `mo`. From the correspondence alone come the roles of
the events of the creating steps and of the markers, and `po` inside a context; `InitFirst` and
the presence of the events of the creation are premises. -/
theorem init_mo_first (hec : G.EventConsistent) (hcor : Corresponds G σ lbls ρ) {init : E → Bool}
    {c₀ c j : Nat} (hif : InitFirst G lbls ρ init c₀) {w m : E} {u : U} (hw : init w = true)
    (hwu : G.ModOn w u) (hl : LinkedTo σ lbls ρ c₀ c) (hj : j < lbls.length)
    (hc : lbls[j].requester = c) (hm : ρ.ev j = some m) (hmu : G.ModOn m u) : G.mo w m := by
  have hb : G.HB w m := by
    by_cases h : c = c₀
    · exact .single (.inl ((hif w hw).2 j hj m (hc.trans h) hm))
    · obtain ⟨i, hi, d, hreq, hd, hbd⟩ := linked_hb hcor hl h j hj m hc hm
      exact G.hb_trans (.single (.inl ((hif w hw).2 i hi d hreq hd))) hbd
  have hne : w ≠ m := fun e => hec.2.2.2.2.1 m (e ▸ hb)
  rcases (hec.2.1.2 u).2.2 w m hwu hmu hne with h | h
  · exact h
  · exact absurd (.inr (.single (.inr (.inl h)))) (hec.2.2.2.1 w m hb)

end InitWrites

end Ern.ControlFlow
