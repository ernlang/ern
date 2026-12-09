import Ern.ControlFlow.StoreEffect

/-!
# Evaluation model: the domain of the logical store, operation by operation

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.5. The design text is not normative; the frozen specifications prevail.

For the steps of the reference machine, this module states what a step does to the four
ingredients of the domain `VDom`: the places, the usability, the initialization states and the
stored authorities. The domain invariant `VInv` follows, family by family, from the two
reductions of `StoreEffect` (`vinv_of_writeAcc`, `vinv_iff_entryCovered`).

The families treated here are those whose step keeps the places: the frame entry, the
allocation, the context creations and the transfers are not treated in this module.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}

/-! ## Stored authorities (Spec 1 §65; B1.4.1.4) -/

/-- Unfolding of `StoredBy`. -/
theorem storedBy_iff {s : SC} {l a : Nat} : StoredBy s l a ↔
    ∃ y : Authority, s.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧
      y.holder = .place l := by
  unfold StoredBy
  cases s.A[a]? with
  | none => exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => by cases h⟩
  | some y => exact ⟨fun h => ⟨y, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩

/-- Unfolding of `StoredAccess`. -/
theorem storedAccess_iff {s : SC} {l : Nat} : StoredAccess s l ↔
    ∃ (a : Nat) (y : Authority), s.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧
      y.holder = .place l :=
  ⟨fun ⟨a, _, h⟩ => let ⟨y, hy, h⟩ := storedBy_iff.1 h; ⟨a, y, hy, h⟩,
   fun ⟨a, y, hy, h⟩ =>
    ⟨a, List.mem_range.2 (lt_of_getElem? hy), storedBy_iff.2 ⟨y, hy, h⟩⟩⟩

/-- Uniqueness of the stored authority of a leaf (Spec 1 §65.2; B1.4.1.4): at most one active
derived authority has a given leaf for holder. -/
def StoredUnique (s : SC) : Prop := ∀ l a b, StoredBy s l a → StoredBy s l b → a = b

/-- Stored authorities are read on the list of authorities only. -/
theorem storedAccess_of_A {s s' : SC} (h : s'.A = s.A) (l : Nat) :
    StoredAccess s' l ↔ StoredAccess s l := by
  rw [storedAccess_iff, storedAccess_iff, h]

/-- Authorities appended with a frame for holder change no stored authority (Spec 1 §60, §61:
a derived authority is held by the current frame). -/
theorem storedAccess_append {s s' : SC} {news : List Authority} (h : s'.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) (l : Nat) :
    StoredAccess s' l ↔ StoredAccess s l := by
  rw [storedAccess_iff, storedAccess_iff, h]
  constructor
  · rintro ⟨a, y, hy, hr⟩
    by_cases ha : a < s.A.length
    · rw [List.getElem?_append_left ha] at hy
      exact ⟨a, y, hy, hr⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt ha)] at hy
      exact absurd hr.2.2 (hn y (List.mem_of_getElem? hy) l)
  · rintro ⟨a, y, hy, hr⟩
    exact ⟨a, y, by rw [List.getElem?_append_left (lt_of_getElem? hy)]; exact hy, hr⟩

/-- Uniqueness is read on the list of authorities only. -/
theorem storedUnique_of_A {s s' : SC} (h : s'.A = s.A) (hu : StoredUnique s) : StoredUnique s' := by
  intro l a b ha hb
  unfold StoredBy at ha hb
  rw [h] at ha hb
  exact hu l a b ha hb

/-- Authorities appended with a frame for holder keep the uniqueness. -/
theorem storedUnique_append {s s' : SC} {news : List Authority} (h : s'.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) (hu : StoredUnique s) :
    StoredUnique s' := by
  have key : ∀ l a, StoredBy s' l a → StoredBy s l a := by
    intro l a ha
    obtain ⟨y, hy, hr⟩ := storedBy_iff.1 ha
    rw [h] at hy
    by_cases hlt : a < s.A.length
    · rw [List.getElem?_append_left hlt] at hy
      exact storedBy_iff.2 ⟨y, hy, hr⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hy
      exact absurd hr.2.2 (hn y (List.mem_of_getElem? hy) l)
  exact fun l a b ha hb => hu l a b (key l a ha) (key l b hb)

/-! ## Usability (Spec 1 §40) and the ground of the domain -/

/-- Usability reads the places, the death markers and the membership of the live frames
(Spec 1 §40): it is kept from a state to one with the same places, at least its living places
and at least its frames. -/
theorem usable_anti {t t' : S3} (hP : t'.P = t.P)
    (hd : ∀ q, t'.dead q = false → t.dead q = false)
    (hF : ∀ f, f ∈ t'.F → f ∈ t.F) {q : Nat} (h : t'.Usable q) : t.Usable q := by
  induction h with
  | frame hp hdq ho hf => exact .frame (hP ▸ hp) (hd _ hdq) ho (hF _ hf)
  | place hp hdq ho _ ih => exact .place (hP ▸ hp) (hd _ hdq) ho ih

/-- `Ground s s'`: the state `s'` has the places of `s`, no living place and no live frame that
`s` has not (Spec 1 §40). -/
structure Ground (s s' : SC) : Prop where
  P : s'.P = s.P
  dead : ∀ q, s'.dead q = false → s.dead q = false
  frames : ∀ f, f ∈ s'.frames → f ∈ s.frames

/-- A place usable after is usable before (Spec 1 §40). -/
theorem Ground.usable {s s' : SC} (h : Ground s s') {q : Nat} (hu : s'.flat.Usable q) :
    s.flat.Usable q :=
  usable_anti (t := s.flat) (t' := s'.flat) h.P h.dead h.frames hu

/-- A state is on its own ground. -/
theorem Ground.refl (s : SC) : Ground s s := ⟨rfl, fun _ h => h, fun _ h => h⟩

/-- Writing back, into `s`, kernel components with the places and the death markers of `s` keeps
the ground both ways (C2: the contexts are not written back). -/
theorem ground_set {s : SC} {t : S3} (hP : t.P = s.P) (hd : t.dead = s.dead) :
    Ground s (s.set t) ∧ Ground (s.set t) s :=
  ⟨⟨hP, fun q h => by rw [← hd]; exact h, fun _ h => h⟩,
   ⟨hP.symm, fun q h => by show t.dead q = false; rw [hd]; exact h, fun _ h => h⟩⟩

/-- Writing back kernel components with the places of `s` and no living place that `s` has not
keeps the ground (C2). -/
theorem ground_set_anti {s : SC} {t : S3} (hP : t.P = s.P)
    (hd : ∀ q, t.dead q = false → s.dead q = false) : Ground s (s.set t) :=
  ⟨hP, hd, fun _ h => h⟩

/-- Grounds compose. -/
theorem Ground.trans {s s₁ s₂ : SC} (h : Ground s s₁) (h' : Ground s₁ s₂) :
    Ground s s₂ :=
  ⟨h'.P.trans h.P, fun q x => h.dead q (h'.dead q x), fun f x => h.frames f (h'.frames f x)⟩

/-- On a ground kept both ways, a leaf with the same initialization state and the same stored
authorities is in the domain after exactly when it is before (B1.4.1.4). -/
theorem vdom_iff_of {s s' : SC} {l : Nat} (h : Ground s s') (h' : Ground s' s)
    (hI : s'.I l = s.I l) (hA : StoredAccess s' l ↔ StoredAccess s l) :
    VDom ks s' l ↔ VDom ks s l :=
  ⟨fun hd => ⟨h.P ▸ hd.1, h.usable hd.2.1, hI ▸ hd.2.2.1, hd.2.2.2.1,
      fun x => hd.2.2.2.2 (hA.2 x)⟩,
   fun hd => ⟨h'.P ▸ hd.1, h'.usable hd.2.1, hI.symm ▸ hd.2.2.1, hd.2.2.2.1,
      fun x => hd.2.2.2.2 (hA.1 x)⟩⟩

/-- A step on a kept ground that makes `Init` no leaf other than leaves holding a stored
authority brings no leaf into the domain through the places, the usability or the initialization
(Spec 1 §59; B1.4.5). -/
theorem noGain_of_ground {s s' : SC} (h : Ground s s')
    (hI : ∀ l, s'.I l = .init → ¬ StoredAccess s' l → s.I l = .init) : NoGain ks s s' :=
  fun l hd => ⟨h.P ▸ hd.1, h.usable hd.2.1, hI l hd.2.2.1 hd.2.2.2.2⟩

/-! ## The two reductions, on the families -/

/-- A request that is not deferred, writes no leaf and whose step keeps the domain preserves the
domain invariant (B1.4.1.4). -/
theorem vinv_of_same_dom {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hw : ∀ l, r.written o l = none)
    (hd : ∀ l, VDom ks st'.1.1 l ↔ VDom ks st.1.1 l) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
  vinv_of_writeAcc h hr ⟨fun l w h' => (by rw [hw l] at h'; cases h'), fun l _ => hd l⟩ hv

/-- A deferred request whose step brings no leaf into the domain through the places, the
usability or the initialization preserves the domain invariant under the deferred effect of the
fragment (B1.4.5). -/
theorem vinv_of_noGain {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st')
    (hr : r.Deferred = true) (hg : NoGain ks st.1.1 st'.1.1) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
  (vinv_iff_entryCovered h hr hv).2 (entryCovered_of_noGain hg)

/-! ## Inversions (C2) -/

/-- An `ok` operation run on the view of `c` writes back its `ok` result (C2). -/
theorem viewStep_ok {R : S3 → Outcome3 S3 → Prop} {c : Nat} {s s' : SC}
    (h : ViewStep R c s (.ok s')) : ∃ t, R (s.view c) (.ok t) ∧ s' = s.set t := by
  obtain ⟨o₃, hR, ho⟩ := h
  cases o₃ with
  | ok t => exact ⟨t, hR, Outcome3.ok.inj ho⟩
  | reject => cases ho
  | fail => cases ho

/-! ## Deactivation (Spec 1 §62, §69, §70, §73) -/

/-- `Deact A A'`: the list `A'` has, at each identity, an authority of the list `A` with the same
holder, active only if it was, derived only if it was (Spec 1 §62, §69, §70, §73: the effects
that release authorities). -/
def Deact (A A' : List Authority) : Prop :=
  ∀ (b : Nat) (y' : Authority), A'[b]? = some y' → ∃ y : Authority, A[b]? = some y ∧
    y.holder = y'.holder ∧
    (y'.active = true → y.active = true) ∧ (y'.origin ≠ none → y.origin ≠ none)

/-- A list is a deactivation of itself. -/
theorem Deact.refl (A : List Authority) : Deact A A :=
  fun _ y' h => ⟨y', h, rfl, fun h => h, fun h => h⟩

/-- Deactivations compose. -/
theorem Deact.trans {A A' A'' : List Authority} (h : Deact A A') (h' : Deact A' A'') :
    Deact A A'' := fun b y'' hy => by
  obtain ⟨y', hy', e1, e2, e3⟩ := h' b y'' hy
  obtain ⟨y, hy0, f1, f2, f3⟩ := h b y' hy'
  exact ⟨y, hy0, f1.trans e1, fun x => f2 (e2 x), fun x => f3 (e3 x)⟩

/-- Mapping a function that keeps the holder and neither activates nor makes derived is a
deactivation. -/
theorem deact_map {A : List Authority} {f : Authority → Authority}
    (hf : ∀ y, (f y).holder = y.holder ∧ ((f y).active = true → y.active = true) ∧
      ((f y).origin ≠ none → y.origin ≠ none)) : Deact A (A.map f) := by
  intro b y' hy'
  rw [List.getElem?_map] at hy'
  cases hA : A[b]? with
  | none => rw [hA] at hy'; cases hy'
  | some y =>
    rw [hA] at hy'
    have e : f y = y' := Option.some.inj hy'
    subst e
    exact ⟨y, rfl, (hf y).1.symm, (hf y).2.1, (hf y).2.2⟩

/-- Releasing one authority is a deactivation (Spec 1 §62 `ok` effect). -/
theorem deact_release (t : S3) (a : Nat) : Deact t.A (releaseEff t a).A := by
  unfold releaseEff
  split
  · rename_i x hx
    intro b y' hy'
    by_cases hab : a = b
    · subst hab
      rw [List.getElem?_set_self (lt_of_getElem? hx)] at hy'
      have e := Option.some.inj hy'
      subst e
      exact ⟨x, hx, rfl, fun h => (by cases h), fun h => h⟩
    · rw [List.getElem?_set_ne hab] at hy'
      exact ⟨y', hy', rfl, fun h => h, fun h => h⟩
  · exact Deact.refl _

/-- `release` keeps the places, the death markers and the initialization states (Spec 1 §62). -/
theorem releaseEff_ground (t : S3) (a : Nat) :
    (releaseEff t a).P = t.P ∧ (releaseEff t a).dead = t.dead ∧ (releaseEff t a).I = t.I := by
  unfold releaseEff
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A stored authority after a deactivation was stored before. -/
theorem storedBy_of_deact {s s' : SC} (h : Deact s.A s'.A) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b := by
  obtain ⟨y', hy', hact, ho, hh⟩ := storedBy_iff.1 hb
  obtain ⟨y, hy, e1, e2, e3⟩ := h b y' hy'
  exact storedBy_iff.2 ⟨y, hy, e2 hact, e3 ho, e1.trans hh⟩

/-- A deactivation keeps the uniqueness. -/
theorem storedUnique_of_deact {s s' : SC} (h : Deact s.A s'.A) (hu : StoredUnique s) :
    StoredUnique s' :=
  fun l a b ha hb => hu l a b (storedBy_of_deact h ha) (storedBy_of_deact h hb)

/-! ## What a step does to the ingredients of the domain (B1.4.1.4, B1.4.5) -/

/-- `Keeps s s'`: the step keeps the ground both ways, the initialization states, the stored
authorities of every leaf and the uniqueness. -/
structure Keeps (s s' : SC) : Prop where
  fwd : Ground s s'
  bwd : Ground s' s
  init : s'.I = s.I
  stored : ∀ l, StoredAccess s' l ↔ StoredAccess s l
  unique : StoredUnique s → StoredUnique s'

/-- `Loses s s'`: the step keeps the ground, makes `Init` no leaf other than leaves holding a
stored authority, and keeps the uniqueness. -/
structure Loses (s s' : SC) : Prop where
  ground : Ground s s'
  init : ∀ l, s'.I l = .init → ¬ StoredAccess s' l → s.I l = .init
  unique : StoredUnique s → StoredUnique s'

/-- A state keeps itself. -/
theorem Keeps.refl (s : SC) : Keeps s s :=
  ⟨Ground.refl s, Ground.refl s, rfl, fun _ => Iff.rfl, fun h => h⟩

/-- A step that keeps the ingredients keeps the domain (B1.4.1.4). -/
theorem Keeps.vdom {s s' : SC} (h : Keeps s s') (l : Nat) : VDom ks s' l ↔ VDom ks s l :=
  vdom_iff_of h.fwd h.bwd (congrFun h.init l) (h.stored l)

/-- A step that keeps the ingredients loses at most. -/
theorem Keeps.loses {s s' : SC} (h : Keeps s s') : Loses s s' :=
  ⟨h.fwd, fun l x _ => by rw [← congrFun h.init l]; exact x, h.unique⟩

/-- A step that loses at most brings no leaf into the domain through the places, the usability
or the initialization (Spec 1 §59; B1.4.5). -/
theorem Loses.noGain {s s' : SC} (h : Loses s s') : NoGain ks s s' :=
  noGain_of_ground h.ground h.init

/-- Keeping then losing is losing. -/
theorem Keeps.then {s s₁ s₂ : SC} (h : Keeps s s₁) (h' : Loses s₁ s₂) : Loses s s₂ :=
  ⟨h.fwd.trans h'.ground, fun l x y => by rw [← congrFun h.init l]; exact h'.init l x y,
    fun u => h'.unique (h.unique u)⟩

/-! ## Results written back from the view of the executing context (C2) -/

/-- Kernel components with the places, the death markers, the initialization states and the
authorities of `s`, written back. -/
theorem set_same {s : SC} {t : S3} (hP : t.P = s.P) (hd : t.dead = s.dead) (hI : t.I = s.I)
    (hA : t.A = s.A) : Keeps s (s.set t) :=
  have hg := ground_set (s := s) hP hd
  ⟨hg.1, hg.2, hI, storedAccess_of_A (s' := s.set t) hA, storedUnique_of_A (s' := s.set t) hA⟩

/-- The same with authorities appended that are held by frames (Spec 1 §60, §61). -/
theorem set_append {s : SC} {t : S3} {news : List Authority} (hP : t.P = s.P)
    (hd : t.dead = s.dead) (hI : t.I = s.I) (hA : t.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) : Keeps s (s.set t) :=
  have hg := ground_set (s := s) hP hd
  ⟨hg.1, hg.2, hI, storedAccess_append (s' := s.set t) hA hn,
    storedUnique_append (s' := s.set t) hA hn⟩

/-- Kernel components with the places of `s`, no living place that `s` has not, no leaf `Init`
that is not in `s`, and a deactivation of its authorities, written back. -/
theorem set_deact {s : SC} {t : S3} (hP : t.P = s.P)
    (hd : ∀ q, t.dead q = false → s.dead q = false)
    (hI : ∀ l, t.I l = .init → s.I l = .init) (hA : Deact s.A t.A) : Loses s (s.set t) :=
  ⟨ground_set_anti hP hd, fun l h _ => hI l h, storedUnique_of_deact (s' := s.set t) hA⟩

/-! ## Kernel operations (Spec 1 §60–§62, §64–§70, §73–§75; C2, C6) -/

section Kernel

variable {c : Nat} {s s' : SC}

/-- `derive` (Spec 1 §60): the created authority is held by a frame. -/
theorem derive_keeps {src : Nat} {region : List Nat} {m : Mode}
    (h : opStepC ks.toK (.derive src region m) c s (.ok s')) : Keeps s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (DerivePre (s.view c) src region m) (deriveEff (s.view c) src region m)
      (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  exact set_append (news := [⟨m, some src, region, .frame (s.view c).top, true⟩])
    rfl rfl rfl rfl
    fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e

/-- `split` (Spec 1 §61): the created authorities are held by a frame. -/
theorem split_keeps {src : Nat} {rs : List (List Nat)}
    (h : opStepC ks.toK (.split src rs) c s (.ok s')) : Keeps s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (SplitPre ks.toK (s.view c) src rs) (splitEff (s.view c) src rs) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  refine set_append
    (news := rs.map fun r => ⟨.modify, some src, r, .frame (s.view c).top, true⟩)
    rfl rfl rfl rfl fun y hy p => ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hy
  exact fun e => by cases e

/-- `read` (Spec 1 §66): the state is kept. -/
theorem read_keeps {a : Nat} {ls : List Nat} (h : opStepC ks.toK (.read a ls) c s (.ok s')) :
    Keeps s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (Read3Pre (s.view c) a ls) (s.view c) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  exact set_same rfl rfl rfl rfl

/-- `pin` (Spec 1 §74): only the pinning obligations change. -/
theorem pin_keeps {p : Nat} (h : opStepC ks.toK (.pin p) c s (.ok s')) : Keeps s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (PinPre (s.view c) p) (pinEff (s.view c) p) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  exact set_same rfl rfl rfl rfl

/-- `unpin` (Spec 1 §75): only the pinning obligations change. -/
theorem unpin_keeps {o : Nat} (h : opStepC ks.toK (.unpin o) c s (.ok s')) : Keeps s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (UnpinPre ks.toK (s.view c) o) (unpinEff (s.view c) o) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  exact set_same rfl rfl rfl rfl

/-- `depend` (Spec 1 §64): only the anchors change. -/
theorem depend_keeps {q x : Nat} (h : opStepC ks.toK (.depend q x) c s (.ok s')) :
    Keeps s s' := by
  have h' : Guarded (DependPreC s c q x) (dependEffC s c q x) (.ok s') := h
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h'
  exact set_same rfl rfl rfl rfl

/-- `release` (Spec 1 §62): a deactivation; the places, the death markers and the initialization
states are kept. -/
theorem release_loses {a : Nat} (h : opStepC ks.toK (.release a) c s (.ok s')) : Loses s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (ReleasePre (s.view c) a) (releaseEff (s.view c) a) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  have hg := releaseEff_ground (s.view c) a
  exact set_deact hg.1 (fun q x => (congrFun hg.2.1 q).symm.trans x)
    (fun l x => (congrFun hg.2.2 l).symm.trans x) (deact_release (s.view c) a)

/-- Unfolding of the effect of `store` on a known authority (Spec 1 §65 `ok` effect). -/
theorem storeEff_facts {t : S3} {a p : Nat} {y : Authority} (hy : t.A[a]? = some y) :
    (storeEff t a p).P = t.P ∧ (storeEff t a p).dead = t.dead ∧
    (storeEff t a p).I = (fun l => if l = p then .init else t.I l) ∧
    (storeEff t a p).A = t.A.set a { y with holder := .place p } := by
  unfold storeEff
  rw [hy]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `store` (Spec 1 §65): the target becomes `Init` and holds the stored authority, the only
stored authority of the target (§65.2); no other leaf becomes `Init`. -/
theorem store_loses {a p : Nat} (h : opStepC ks.toK (.store a p) c s (.ok s')) :
    Loses s s' ∧ StoredBy s' p a := by
  have h' : Guarded (StorePreC s c a p) (storeEffC s c a p) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  have hd := hp.derivedHeld
  cases hy : (s.view c).A[a]? with
  | none => rw [hy] at hd; exact False.elim hd
  | some y =>
    rw [hy] at hd
    have hy' : s.A[a]? = some y := hy
    obtain ⟨eP, ed, eI, eA⟩ := storeEff_facts (p := p) hy
    have hA : (storeEffC s c a p).A = s.A.set a { y with holder := .place p } := eA
    have hst : StoredBy (storeEffC s c a p) p a :=
      storedBy_iff.2 ⟨{ y with holder := .place p },
        by rw [hA]; exact List.getElem?_set_self (lt_of_getElem? hy'), hd.1, hd.2.1, rfl⟩
    have hne : ∀ l b, b ≠ a → (StoredBy (storeEffC s c a p) l b ↔ StoredBy s l b) := by
      intro l b hb
      unfold StoredBy
      rw [hA, List.getElem?_set_ne (Ne.symm hb)]
    have hfree : ∀ b, b ≠ a → ¬ StoredBy (storeEffC s c a p) p b := by
      intro b hb hsb
      obtain ⟨z, hz, hact, _, hh⟩ := storedBy_iff.1 ((hne p b hb).1 hsb)
      have hf := hp.free b (List.mem_range.2 (lt_of_getElem? hz))
      rw [show (s.view c).A[b]? = some z from hz] at hf
      exact hf hact hh
    have hl_of : ∀ l, StoredBy (storeEffC s c a p) l a → l = p := by
      intro l hsa
      obtain ⟨z, hz, _, _, hh⟩ := storedBy_iff.1 hsa
      rw [hA, List.getElem?_set_self (lt_of_getElem? hy')] at hz
      have e := Option.some.inj hz
      subst e
      exact (Holder.place.inj hh).symm
    refine ⟨⟨(ground_set (s := s) eP ed).1, fun l hi hns => ?_, fun hu l b b' hb hb' => ?_⟩,
      hst⟩
    · by_cases hl : l = p
      · subst hl
        exact absurd ⟨a, List.mem_range.2 (by rw [hA, List.length_set]; exact lt_of_getElem? hy'),
          hst⟩ hns
      · have e : (storeEffC s c a p).I l = s.I l := by
          show (storeEff (s.view c) a p).I l = _
          rw [eI]
          exact ite_eq_right hl
        rw [← e]
        exact hi
    · by_cases hba : b = a
      · by_cases hba' : b' = a
        · rw [hba, hba']
        · subst hba
          have e := hl_of l hb
          subst e
          exact absurd hb' (hfree b' hba')
      · by_cases hba' : b' = a
        · subst hba'
          have e := hl_of l hb'
          subst e
          exact absurd hb (hfree b hba)
        · exact hu l b b' ((hne l b hba).1 hb) ((hne l b' hba').1 hb')

/-- The release of the authorities whose holder died is a deactivation (Spec 1 §69, §70). -/
theorem deact_cleanup (t : S3) : Deact t.A (cleanup t).A :=
  deact_map fun y => by
    split
    · exact ⟨rfl, fun h => h, fun h => h⟩
    · exact ⟨rfl, fun h => (by cases h), fun h => h⟩

/-- `endUse` (Spec 1 §69): leaves become `Uninit`, storage dies, authorities are released. -/
theorem endUse_loses {p : Nat} (h : opStepC ks.toK (.endUse p) c s (.ok s')) : Loses s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (EndUsePre ks.toK (s.view c) p) (endUseEff (s.view c) p) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  refine set_deact rfl (fun q x => ?_) (fun l x => ?_) (Deact.trans ?_ (deact_cleanup _))
  · have x' : ((s.view c).dead q || decide (OwnedIn (s.view c).P p q)) = false := x
    exact (Bool.or_eq_false_iff.1 x').1
  · have x' : (if l ∈ footprint (s.view c).P p then InitSt.uninit else (s.view c).I l) =
        .init := x
    split at x'
    · cases x'
    · exact x'
  · exact deact_map fun y => by
      split
      · exact ⟨rfl, fun h => (by cases h), fun h => h⟩
      · exact ⟨rfl, fun h => h, fun h => h⟩

/-- `free` (Spec 1 §70): storage dies, authorities are released. -/
theorem free_loses {p auth : Nat} (h : opStepC ks.toK (.free p auth) c s (.ok s')) :
    Loses s s' := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (FreePre ks.toK (s.view c) p auth) (freeEff (s.view c) p) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  refine set_deact rfl (fun q x => ?_) (fun l x => x) (Deact.trans ?_ (deact_cleanup _))
  · have x' : ((s.view c).dead q || decide (FreedPlace (s.view c).P p q)) = false := x
    exact (Bool.or_eq_false_iff.1 x').1
  · exact deact_map fun y => by
      split
      · exact ⟨rfl, fun h => (by cases h), fun h => h⟩
      · exact ⟨rfl, fun h => h, fun h => h⟩

/-- An authority after a frame exit (Spec 1 §73 `ok` effect): the same holder, active only if it
was, derived only if it was. -/
theorem exitG_facts (v : S3) (F₀ : Frames) (a : Nat) (y : Authority) :
    (exitG v F₀ a y).holder = y.holder ∧
      ((exitG v F₀ a y).active = true → y.active = true) ∧
      ((exitG v F₀ a y).origin ≠ none → y.origin ≠ none) := by
  unfold exitG
  split
  · split
    · exact ⟨rfl, fun h => h, fun h => h⟩
    · rename_i o ho
      exact ⟨rfl, fun h => h, fun _ => by rw [ho]; exact fun e => by cases e⟩
  · exact ⟨rfl, fun h => (by cases h), fun h => h⟩

/-- The authorities after a frame exit are a deactivation (Spec 1 §73 `ok` effect). -/
theorem deact_exit (v : S3) (F₀ : Frames) : Deact v.A (mapI (exitG v F₀) 0 v.A) := by
  intro b y' hy'
  rw [getElem?_mapI] at hy'
  cases hA : v.A[b]? with
  | none => rw [hA] at hy'; cases hy'
  | some y =>
    rw [hA] at hy'
    have e : exitG v F₀ (0 + b) y = y' := Option.some.inj hy'
    subst e
    have hf := exitG_facts v F₀ (0 + b) y
    exact ⟨y, rfl, hf.1.symm, hf.2.1, hf.2.2⟩

/-- `exitFrame` (Spec 1 §73; C6): the frame is popped, authorities are released or reanchored;
the places, the death markers and the initialization states are kept. The frames are globally
unique (C3). -/
theorem exit_loses (hnd : s.frames.Nodup) (h : opStepC ks.toK .exit c s (.ok s')) :
    Loses s s' := by
  have h' : Guarded (ExitPreC ks.toK s c) (exitEffC s c) (.ok s') := h
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 h'
  have hpop := exitEffC_pop hnd hp.hasCaller
  exact ⟨⟨rfl, fun _ x => x, fun f x => ((ReparentAux.Pop.mem_frames hnd hpop).1 x).1⟩,
    fun l x _ => x,
    storedUnique_of_deact (s' := exitEffC s c) (deact_exit (s.view c) (s.view c).F.tail)⟩

end Kernel

/-! ## Writes (Spec 1 §67, §68; C39) -/

/-- A leaf of a usable place is a usable leaf, on well-formed states (Spec 1 §40, §49.2; C2). -/
theorem leaf_usable_of {s : SC} {c l : Nat} (hwf : WF3 s.flat) (hcl : s.Live c)
    (h : LeafOfUsable (s.view c) l) : isLeaf s.P l ∧ s.flat.Usable l := by
  obtain ⟨q, _, hq, hl⟩ := h
  obtain ⟨_, hleaf, hpart⟩ := mem_footprint.1 hl
  exact ⟨hleaf, usable_of_partOf hwf (l + 1) l q (Nat.lt_succ_self l) hpart
    (PreservationAux.view_usable_flat hcl hq)⟩

/-- The effect of a write, written back, is the condition `WriteAcc`, for a request that writes
the leaves of the region, when these are usable leaves and those that are not `Atomic` hold no
stored authority (Spec 1 §67, §68 `ok` effects; B1.4.1.4). -/
theorem writeAcc_write {r : EReq} {o : EObs ks K r} {s : SC} {c : Nat} {ls : List Nat}
    (hw : ∀ l, r.written o l ≠ none ↔ l ∈ ls)
    (hu : ∀ l ∈ ls, isLeaf s.P l ∧ s.flat.Usable l)
    (hs : ∀ l ∈ ls, ¬ AtomicLeaf ks l → ¬ StoredAccess s l) :
    WriteAcc ks r o s (s.set (write3Eff (s.view c) ls)) := by
  have hg := ground_set (s := s) (t := write3Eff (s.view c) ls) rfl rfl
  have hA : ∀ l, StoredAccess (s.set (write3Eff (s.view c) ls)) l ↔ StoredAccess s l :=
    storedAccess_of_A rfl
  refine ⟨fun l w hl ha => ?_, fun l hl => ?_⟩
  · have hm : l ∈ ls := (hw l).1 (by rw [hl]; exact fun e => by cases e)
    exact ⟨(hu l hm).1, hg.2.usable (hu l hm).2, ite_eq_left hm, ha,
      fun x => hs l hm ha ((hA l).1 x)⟩
  · rcases hl with hl | hl
    · have hm : l ∉ ls := fun hm => (hw l).2 hm hl
      exact vdom_iff_of hg.1 hg.2 (ite_eq_right hm) (hA l)
    · exact ⟨fun hd => absurd hl hd.2.2.2.1, fun hd => absurd hl hd.2.2.2.1⟩

/-- A write keeps the uniqueness: the authorities are unchanged. -/
theorem write_unique {s : SC} {c : Nat} {ls : List Nat} (hu : StoredUnique s) :
    StoredUnique (s.set (write3Eff (s.view c) ls)) :=
  storedUnique_of_A (s' := s.set (write3Eff (s.view c) ls)) rfl hu

section WriteOps

variable {c : Nat} {s s' : SC}

/-- The arrival state of an `ok` ordinary write (Spec 1 §67). -/
theorem write_set {a : Nat} {ls : List Nat} (h : opStepC ks.toK (.write a ls) c s (.ok s')) :
    s' = s.set (write3Eff (s.view c) ls) ∧ ∀ l ∈ ls, LeafOfUsable (s.view c) l := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (Write3Pre (s.view c) a ls) (write3Eff (s.view c) ls) (.ok t) := hR
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hR'
  exact ⟨rfl, hp.usable⟩

/-- The arrival state of an `ok` `writeShared` (Spec 1 §68). -/
theorem writeShared_set {a : Nat} {ls : List Nat}
    (h : opStepC ks.toK (.writeShared a ls) c s (.ok s')) :
    s' = s.set (write3Eff (s.view c) ls) ∧ ∀ l ∈ ls, LeafOfUsable (s.view c) l := by
  obtain ⟨t, hR, rfl⟩ := viewStep_ok h
  have hR' : Guarded (WriteSharedPre ks.toK (s.view c) a ls) (write3Eff (s.view c) ls)
      (.ok t) := hR
  obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hR'
  exact ⟨rfl, hp.usable⟩

end WriteOps

/-! ## Library operations (C7, C8, C13–C18; Spec 1 §76–§78; C37, C39) -/

/-- The effect of `release` on the view of a context, written back, loses at most (Spec 1 §62;
C17 effect). -/
theorem releaseEff_loses (s : SC) (c a : Nat) : Loses s (s.set (releaseEff (s.view c) a)) :=
  have hg := releaseEff_ground (s.view c) a
  set_deact hg.1 (fun q x => (congrFun hg.2.1 q).symm.trans x)
    (fun l x => (congrFun hg.2.2 l).symm.trans x) (deact_release (s.view c) a)

/-- The effect of `deriveSync` keeps the ingredients of the domain: the created authority is held
by a frame (C15 effect). -/
theorem deriveSyncEff_keeps (s : SC) (c g : Nat) : Keeps s (deriveSyncEff s c g) :=
  set_append (news := [⟨.modify, some g, (s.view c).afp g, .frame (s.view c).top, true⟩])
    rfl rfl rfl rfl fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e

section Library

variable {st st' : RefState}

/-- The inherited operation of a kernel step (C2). -/
theorem lstep_kernel {c : Nat} {op : KernelOp} (h : LStep ks L (.kernel c op) st st') :
    opStepC ks.toK op c st.1 (.ok st'.1) := by
  cases h with
  | kernel hk => exact hk

/-- A concurrent `writeShared` step is an O11 step of the same context (C39). -/
theorem lstep_writeShared {c a : Nat} {region : List Nat} {ord : Option MemOrder}
    {kind : WriteKind} (h : LStep ks L (.writeShared c a region ord kind) st st') :
    opStepC ks.toK (.writeShared a region) c st.1 (.ok st'.1) := by
  cases h with
  | writeShared hk => exact writeSharedC_ok_kernel hk

/-- `join` keeps the state (C8). -/
theorem join_keeps {c d : Nat} (h : LStep ks L (.join c d) st st') : Keeps st.1 st'.1 := by
  cases h with
  | join hk => cases hk with
    | ok _ _ => exact Keeps.refl _

/-- `readShared` keeps the state (C37). -/
theorem readShared_keeps {c a l v : Nat} {ord : MemOrder}
    (h : LStep ks L (.readShared c a l ord v) st st') : Keeps st.1 st'.1 := by
  cases h with
  | readShared _ => exact Keeps.refl _

/-- `terminate` (C7; Spec 1 §73 effect): the initial frame is popped, authorities are released
or reanchored. The frames are globally unique (C3). -/
theorem terminate_loses {c : Nat} (hnd : st.1.frames.Nodup)
    (h : LStep ks L (.terminate c) st st') : Loses st.1 st'.1 := by
  cases h with
  | @terminate s s' reg ar c hk =>
    have hk' : Guarded (TermPre ks.toK s c) (termEffC s c) (.ok s') := hk
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hk'
    have hpar : s.ctxParent c ≠ none := fun e => by
      have := hp.hasParent
      rw [e] at this
      exact this
    have hpop := termEffC_pop hnd hp.initialOnly hpar
    exact ⟨⟨rfl, fun _ x => x, fun f x => ((ReparentAux.Pop.mem_frames hnd hpop).1 x).1⟩,
      fun l x _ => x,
      storedUnique_of_deact (s' := termEffC s c) (deact_exit (s.view c) (s.view c).F.tail)⟩

/-- `deriveSync` (C15). -/
theorem deriveSync_keeps {c g : Nat} (h : LStep ks L (.deriveSync c g) st st') :
    Keeps st.1 st'.1 := by
  cases h with
  | @deriveSync s s' reg ar c g hk =>
    have hk' : Guarded (DeriveSyncPre (libKC ks L) reg s c g) (deriveSyncEff s c g) (.ok s') := hk
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
    exact deriveSyncEff_keeps s c g

/-- `newMutex` keeps the kernel state (C13 effect). -/
theorem newMutex_keeps {c g : Nat} (h : LStep ks L (.newMutex c g) st st') :
    Keeps st.1 st'.1 := by
  cases h with
  | @newMutex s reg ar c g st' hk =>
    obtain ⟨_, rfl⟩ := hk
    exact Keeps.refl s

/-- `acquire` (C16): the effect of `deriveSync`. -/
theorem acquire_keeps {c i : Nat} (h : LStep ks L (.acquire c i) st st') : Keeps st.1 st'.1 := by
  cases h with
  | @acquire s reg ar c i st' hk =>
    obtain ⟨e, _, _, _, rfl⟩ := hk
    exact deriveSyncEff_keeps s c e.guarded

/-- `unlock` (C17): the effect of `release` on the recorded grant. -/
theorem unlock_loses {c i : Nat} (h : LStep ks L (.unlock c i) st st') : Loses st.1 st'.1 := by
  cases h with
  | @unlock s reg ar c i st' hk =>
    obtain ⟨e, g, _, _, _, _, _, _, rfl⟩ := hk
    exact releaseEff_loses s c g

/-- `resetLock` keeps the kernel state (C18 effect). -/
theorem resetLock_keeps {c i : Nat} (h : LStep ks L (.resetLock c i) st st') :
    Keeps st.1 st'.1 := by
  cases h with
  | @resetLock s reg ar c i st' hk =>
    obtain ⟨e, _, _, _, _, _, rfl⟩ := hk
    exact Keeps.refl s

/-- `newArena` keeps the kernel state (Spec 1 §76 `ok` effect). -/
theorem newArena_keeps {c sto i : Nat} (h : LStep ks L (.newArena c sto i) st st') :
    Keeps st.1 st'.1 := by
  cases h with
  | @newArena s reg ar c sto i st' hk =>
    have hk' : Guarded (NewArenaPreC s reg ar c sto i)
      (s, ar ++ [⟨sto, i, footprint s.P sto, []⟩]) (.ok st') := hk
    obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hk'
    exact Keeps.refl s

/-- `issue` (Spec 1 §77): `split` of the internal authority, then `store` of the block into the
destination, which becomes `Init` and holds the block. -/
theorem issue_loses {c i dst : Nat} {region : List Nat}
    (h : LStep ks L (.issue c i region dst) st st') : Loses st.1 st'.1 := by
  cases h with
  | @issue s reg ar c i region dst st' hk =>
    cases hk with
    | ok _ _ _ hsplit hstore => exact (split_keeps hsplit).then (store_loses hstore).1

/-- `reset` (Spec 1 §78): `derive` of the internal authority, then `release` of the derived
authority. -/
theorem reset_loses {c i : Nat} (h : LStep ks L (.reset c i) st st') : Loses st.1 st'.1 := by
  cases h with
  | @reset s reg ar c i st' hk =>
    obtain ⟨o₃, hD, ho⟩ := hk
    cases hD with
    | noEntry _ => cases ho
    | derive _ _ => cases ho
    | release _ _ _ => cases ho
    | contract _ _ _ _ => cases ho
    | @ok E s₁ s₂ _ hder hrel _ =>
      have e : st' = (s.set s₂, ar.set i (Arena.resetMeta (s.view c) E)) := Outcome3.ok.inj ho
      subst e
      obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hder
      obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hrel
      have hk1 : Keeps s (s.set (deriveEff (s.view c) E.internal
          (footprint (s.view c).P E.storage) .modify)) :=
        set_append (news := [⟨.modify, some E.internal, footprint (s.view c).P E.storage,
          .frame (s.view c).top, true⟩]) rfl rfl rfl rfl
          fun y hy p => by rw [List.mem_singleton.1 hy]; exact fun e => by cases e
      have hg := releaseEff_ground (deriveEff (s.view c) E.internal
        (footprint (s.view c).P E.storage) .modify) (s.view c).A.length
      exact hk1.then (set_deact (s := s.set (deriveEff (s.view c) E.internal
        (footprint (s.view c).P E.storage) .modify)) hg.1
        (fun q x => (congrFun hg.2.1 q).symm.trans x)
        (fun l x => (congrFun hg.2.2 l).symm.trans x) (deact_release _ _))

end Library

/-! ## The families of the steps of the reference machine (B1.4.1.4, B1.4.5) -/

/-- The treatment of a label by this module: its step keeps the ingredients of the domain; it
loses at most; it is a write; it is not treated here (frame entry, allocation, context creations,
transfers). -/
inductive DomFam where
  | keeps
  | loses
  | writes
  | other
  deriving DecidableEq

/-- The family of a label. The families `loses` are those of the deferred requests
(`EReq.Deferred`) treated here; the families `keeps` those of the requests that are neither
deferred nor writes. -/
def domFam : Label → DomFam
  | .kernel _ (.derive ..) => .keeps
  | .kernel _ (.split ..) => .keeps
  | .kernel _ (.read ..) => .keeps
  | .kernel _ (.pin _) => .keeps
  | .kernel _ (.unpin _) => .keeps
  | .kernel _ (.depend ..) => .keeps
  | .join .. => .keeps
  | .readShared .. => .keeps
  | .kernel _ (.release _) => .loses
  | .kernel _ (.store ..) => .loses
  | .kernel _ .exit => .loses
  | .kernel _ (.endUse _) => .loses
  | .kernel _ (.free ..) => .loses
  | .terminate _ => .loses
  | .issue .. => .loses
  | .reset .. => .loses
  | .deriveSync .. => .loses
  | .newMutex .. => .loses
  | .acquire .. => .loses
  | .unlock .. => .loses
  | .resetLock .. => .loses
  | .newArena .. => .loses
  | .kernel _ (.write ..) => .writes
  | .kernel _ (.writeShared ..) => .writes
  | .writeShared .. => .writes
  | .cas .. => .writes
  | _ => .other

section Families

variable {st st' : RefState}

/-- A step of a family `keeps` keeps the ingredients of the domain. -/
theorem lstep_keeps {lbl : Label} (h : LStep ks L lbl st st') (hf : domFam lbl = .keeps) :
    Keeps st.1 st'.1 := by
  cases lbl with
  | kernel c op =>
    have hk := lstep_kernel h
    cases op with
    | derive src region m => exact derive_keeps hk
    | split src rs => exact split_keeps hk
    | read a ls => exact read_keeps hk
    | pin p => exact pin_keeps hk
    | unpin o => exact unpin_keeps hk
    | depend q x => exact depend_keeps hk
    | _ => cases hf
  | join c d => exact join_keeps h
  | readShared c a l ord v => exact readShared_keeps h
  | _ => cases hf

/-- A step of a family `loses` loses at most, on states whose frames are globally unique (C3). -/
theorem lstep_loses {lbl : Label} (hnd : st.1.frames.Nodup) (h : LStep ks L lbl st st')
    (hf : domFam lbl = .loses) : Loses st.1 st'.1 := by
  cases lbl with
  | kernel c op =>
    have hk := lstep_kernel h
    cases op with
    | release a => exact release_loses hk
    | store a p => exact (store_loses hk).1
    | exit => exact exit_loses hnd hk
    | endUse p => exact endUse_loses hk
    | free p auth => exact free_loses hk
    | _ => cases hf
  | terminate c => exact terminate_loses hnd h
  | issue c a region dst => exact issue_loses h
  | reset c a => exact reset_loses h
  | deriveSync c g => exact (deriveSync_keeps h).loses
  | newMutex c g => exact (newMutex_keeps h).loses
  | acquire c i => exact (acquire_keeps h).loses
  | unlock c i => exact unlock_loses h
  | resetLock c i => exact (resetLock_keeps h).loses
  | newArena c sto i => exact (newArena_keeps h).loses
  | _ => cases hf

/-- A step of the family `writes` keeps the state or is the O11 effect on a region of leaves of
usable places, written back (Spec 1 §67, §68; C39). -/
theorem lstep_writes {lbl : Label} (h : LStep ks L lbl st st') (hf : domFam lbl = .writes) :
    st'.1 = st.1 ∨ ∃ c ls, st.1.Live c ∧ st'.1 = st.1.set (write3Eff (st.1.view c) ls) ∧
      ∀ l ∈ ls, LeafOfUsable (st.1.view c) l := by
  cases lbl with
  | kernel c op =>
    have hk := lstep_kernel h
    cases op with
    | write a ls => exact .inr ⟨c, ls, opStepC_live hk, write_set hk⟩
    | writeShared a ls => exact .inr ⟨c, ls, opStepC_live hk, writeShared_set hk⟩
    | _ => cases hf
  | writeShared c a region ord kind =>
    have hk := lstep_writeShared h
    exact .inr ⟨c, region, opStepC_live hk, writeShared_set hk⟩
  | cas c a l succ fail br =>
    cases h with
    | cas hk =>
      rcases cas_ok_cases hk with hk | e
      · exact .inr ⟨c, [l], opStepC_live hk, writeShared_set hk⟩
      · exact .inl e
  | _ => cases hf

/-- **Spec 1 §65.2; B1.4.1.4**: every step of the reference machine of a treated family keeps the
uniqueness of the stored authority of a leaf. Fragment: every label but those of the frame entry,
the allocation, the context creations and the transfers; states whose frames are globally
unique (C3). -/
theorem lstep_unique {lbl : Label} (hnd : st.1.frames.Nodup) (h : LStep ks L lbl st st')
    (hf : domFam lbl ≠ .other) (hu : StoredUnique st.1) : StoredUnique st'.1 := by
  cases hd : domFam lbl with
  | keeps => exact (lstep_keeps h hd).unique hu
  | loses => exact (lstep_loses hnd h hd).unique hu
  | writes =>
    rcases lstep_writes h hd with e | ⟨c, ls, _, e, _⟩
    · rw [e]; exact hu
    · rw [e]; exact write_unique hu
  | other => exact absurd hd hf

end Families

/-! ## The domain invariant, family by family (B1.4.1.4, B1.4.5) -/

/-- A conditional with a content is not `none` exactly on its condition. -/
theorem ite_some_ne_none {p : Prop} [Decidable p] {x : Nat} :
    (if p then some x else none) ≠ none ↔ p := by
  split <;> simp [*]

/-- **Named premise of the shared writes** (Spec 1 §68.3; B1.4.3): no leaf that the request
writes, other than an `Atomic` leaf, holds a stored authority. The contracts of
`TypeContracts` read O9 and O10 only and cannot carry it for O11 and the concurrent writes. -/
def SharedWriteFree (ks : KShared) (r : EReq) (o : EObs ks K r) (s : SC) : Prop :=
  ∀ l, r.written o l ≠ none → ¬ AtomicLeaf ks l → ¬ StoredAccess s l

/-- A write that is not deferred preserves the domain invariant, when its step is the O11 effect
on the region it writes, the leaves of the region belong to usable places of a well-formed state,
and those that are not `Atomic` hold no stored authority. -/
theorem vinv_of_write {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    {ls : List Nat} (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hs : st'.1.1 = st.1.1.set (write3Eff (st.1.1.view c) ls))
    (hl : ∀ l ∈ ls, LeafOfUsable (st.1.1.view c) l) (hcl : st.1.1.Live c)
    (hw : ∀ l, r.written o l ≠ none ↔ l ∈ ls) (hwf : WF3 st.1.1.flat)
    (hfree : ∀ l ∈ ls, ¬ AtomicLeaf ks l → ¬ StoredAccess st.1.1 l) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 := by
  refine vinv_of_writeAcc h hr ?_ hv
  rw [hs]
  exact writeAcc_write hw (fun l hm => leaf_usable_of hwf hcl (hl l hm)) hfree

/-- The inherited step of the failure branch of a compare-and-exchange keeps the state (C39). -/
theorem lstep_cas_failure {c a l v : Nat} {succ fail : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l succ fail (.failure v)) st st') : st'.1 = st.1 := by
  cases h with
  | cas hk =>
    obtain (⟨-, h⟩ | ⟨-, h⟩) := hk
    · cases h
    · exact readShared_ok_eq h

/-- The inherited step of the success branch of a compare-and-exchange is an O11 step on the
leaf (C39). -/
theorem lstep_cas_success {c a l v : Nat} {succ fail : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l succ fail (.success v)) st st') :
    opStepC ks.toK (.writeShared a [l]) c st.1 (.ok st'.1) := by
  cases h with
  | cas hk =>
    obtain (⟨-, h⟩ | ⟨-, h⟩) := hk
    · cases h
    · exact writeSharedC_ok_kernel h

/-- **B1.4.1.4, B1.4.5**: a step of the enriched instance of a treated family preserves the
domain invariant, under the type contracts and the deferred effect of the fragment. The ordinary
write is guarded by its contract; the other writes need the premise `SharedWriteFree`. Fragment:
every request but the frame entry, the allocation, the context creations and the transfers;
well-formed states (C20). -/
theorem step_vinv {K' : TyContract} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o st st')
    (hfam : domFam (eLabel r c o) ≠ .other) (hwf : ConcurrentWF st.1.1)
    (hfree : SharedWriteFree ks r o st.1.1) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 := by
  have hnd := hwf.1.nodup
  have keeps : ∀ {r : EReq} {o : EObs ks K r} {st' : EState},
      EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o st st' →
      r.Deferred = false → (∀ l, r.written o l = none) → domFam (eLabel r c o) = .keeps →
      VInv ks st'.1.1 st'.2 :=
    fun h hr hw hf => vinv_of_same_dom h hr hw (lstep_keeps h.2.1 hf).vdom hv
  have loses : ∀ {r : EReq} {o : EObs ks K r} {st' : EState},
      EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o st st' →
      r.Deferred = true → domFam (eLabel r c o) = .loses → VInv ks st'.1.1 st'.2 :=
    fun h hr hf => vinv_of_noGain h hr (lstep_loses hnd h.2.1 hf).noGain hv
  cases r with
  | kernel op w =>
    cases op with
    | derive src region m => exact keeps h rfl (fun _ => rfl) rfl
    | split src rs => exact keeps h rfl (fun _ => rfl) rfl
    | read a ls => exact keeps h rfl (fun _ => rfl) rfl
    | pin p => exact keeps h rfl (fun _ => rfl) rfl
    | unpin o => exact keeps h rfl (fun _ => rfl) rfl
    | depend q x => exact keeps h rfl (fun _ => rfl) rfl
    | release a => exact loses h rfl rfl
    | store a p => exact loses h rfl rfl
    | exit => exact loses h rfl rfl
    | endUse p => exact loses h rfl rfl
    | free p auth => exact loses h rfl rfl
    | write a ls =>
      have hk := lstep_kernel h.2.1
      obtain ⟨hs, hl⟩ := write_set hk
      have hp : (∀ l ∈ ls, K'.Valid (K'.tyOf l) (w l)) ∧
          ∀ l ∈ ls, ¬ StoredAccess st.1.1 l := h.1
      exact vinv_of_write h rfl hs hl (opStepC_live hk) (fun _ => ite_some_ne_none) hwf.2
        (fun l hm _ => hp.2 l hm) hv
    | writeShared a ls =>
      have hk := lstep_kernel h.2.1
      obtain ⟨hs, hl⟩ := writeShared_set hk
      exact vinv_of_write h rfl hs hl (opStepC_live hk) (fun _ => ite_some_ne_none) hwf.2
        (fun l hm => hfree l (ite_some_ne_none.2 hm)) hv
    | transfer src dst => exact absurd rfl hfam
    | enter ps ls => exact absurd rfl hfam
    | alloc pr ow ls => exact absurd rfl hfam
  | spawn ps ls => exact absurd rfl hfam
  | spawnVal ps ls vs => exact absurd rfl hfam
  | terminate => exact loses h rfl rfl
  | join d => exact keeps h rfl (fun _ => rfl) rfl
  | deriveSync g => exact loses h rfl rfl
  | newMutex g => exact loses h rfl rfl
  | acquire i => exact loses h rfl rfl
  | unlock i => exact loses h rfl rfl
  | resetLock i => exact loses h rfl rfl
  | newArena sto i => exact loses h rfl rfl
  | issue a region dst => exact loses h rfl rfl
  | reset a => exact loses h rfl rfl
  | readShared a l ord => exact keeps h rfl (fun _ => rfl) rfl
  | store a region ord w =>
    have hk := lstep_writeShared h.2.1
    obtain ⟨hs, hl⟩ := writeShared_set hk
    exact vinv_of_write h rfl hs hl (opStepC_live hk) (fun _ => ite_some_ne_none) hwf.2
      (fun l hm => hfree l (ite_some_ne_none.2 hm)) hv
  | rmw a l ord f =>
    have hk := lstep_writeShared h.2.1
    obtain ⟨hs, hl⟩ := writeShared_set hk
    exact vinv_of_write h rfl hs hl (opStepC_live hk)
      (fun _ => ite_some_ne_none.trans List.mem_singleton.symm) hwf.2
      (fun l' hm => hfree l' (ite_some_ne_none.2 (List.mem_singleton.1 hm))) hv
  | cas a l succ fail e rep =>
    obtain ⟨⟨v, b⟩, ho⟩ := o
    cases b with
    | false =>
      have e' : st'.1.1 = st.1.1 := lstep_cas_failure h.2.1
      refine vinv_of_same_dom h rfl (fun l' => ?_) (fun l' => by rw [e']) hv
      show (if l' = l ∧ false = true then some rep else none) = none
      simp
    | true =>
      have hk := lstep_cas_success h.2.1
      obtain ⟨hs, hl⟩ := writeShared_set hk
      have hw : ∀ l', (if l' = l ∧ true = true then some rep else none) ≠ none ↔ l' ∈ [l] :=
        fun l' => ite_some_ne_none.trans
          ⟨fun x => List.mem_singleton.2 x.1, fun x => ⟨List.mem_singleton.1 x, rfl⟩⟩
      exact vinv_of_write h rfl hs hl (opStepC_live hk) hw hwf.2
        (fun l' hm => hfree l' ((hw l').2 hm)) hv

/-! ## Along a run (B1.4.1.4) -/

/-- The steps of a run, each with the configuration it starts from. -/
def StepsAll {I : OpInterface} (G : Config I → StepLabel I → Prop) :
    Config I → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | cfg, (l, cfg₁) :: tr => G cfg l ∧ StepsAll G cfg₁ tr

/-- A property of the state of the interface that every step of a class keeps holds at the end of
a run whose steps are in the class. Fragment: every interface, every result function, both
readings of the scope of a trap. -/
theorem erun_inv {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {Inv : I.State → Prop} {G : Config I → StepLabel I → Prop}
    (hstep : ∀ cfg l cfg', EStep P R cfg l cfg' → G cfg l → Inv cfg.st → Inv cfg'.st)
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg')
    (hg : StepsAll G cfg tr) (h0 : Inv cfg.st) : Inv cfg'.st := by
  induction h with
  | nil => exact h0
  | cons hs _ ih => exact ih hg.2 (hstep _ _ _ hs.2 hg.1 h0)

/-- The condition on a step of a run for the domain invariant: an operation step is of a treated
family and satisfies `SharedWriteFree` in the configuration it starts from. -/
def DomStep (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (cfg : Config (evalInterface ks L K T D)) :
    StepLabel (evalInterface ks L K T D) → Prop
  | .op c r o _ => domFam (eLabel r c o) ≠ .other ∧ SharedWriteFree ks r o cfg.st.1.1
  | _ => True

/-- **B1.4.1.4**: along a run of the enriched instance whose operation steps are of the treated
families and satisfy `SharedWriteFree`, from a state that satisfies the kernel invariant of the
reference (C20), the domain invariant and the uniqueness, the three hold at the last
configuration. The kernel invariant is that of `lstep_kInvCA`, under its hypothesis on
`DeclaredDisjoint`. Fragment: the type contracts and the deferred effect of the fragment, every
result function, both readings of the scope of a trap; no frame entry, allocation, context
creation or transfer. -/
theorem erun_vinv {K' : TyContract} {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
    {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K (domContracts ks K') (storeD ks resid)) ×
      Config (evalInterface ks L K (domContracts ks K') (storeD ks resid)))}
    (hdd : DDSound ks.toK) (h : ERun P R pol cfg tr cfg')
    (hg : StepsAll (DomStep ks L K (domContracts ks K') (storeD ks resid)) cfg tr)
    (hk : KInvCA cfg.st.1.1) (hv : VInv ks cfg.st.1.1 cfg.st.2)
    (hu : StoredUnique cfg.st.1.1) :
    KInvCA cfg'.st.1.1 ∧ VInv ks cfg'.st.1.1 cfg'.st.2 ∧ StoredUnique cfg'.st.1.1 := by
  refine erun_inv
    (Inv := fun (st : EState) => KInvCA st.1.1 ∧ VInv ks st.1.1 st.2 ∧ StoredUnique st.1.1)
    (fun cfg l cfg' hs hgl hi => ?_) h hg ⟨hk, hv, hu⟩
  cases l with
  | ctl c => rw [estep_ctl_state hs id]; exact hi
  | fail c r o => rw [estep_ctl_state hs id]; exact hi
  | op c r o w =>
    have he : EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o cfg.st cfg'.st :=
      hs.op_state
    exact ⟨lstep_kInvCA hdd he.2.1 hi.1, step_vinv he hgl.1 hi.1.1.1 hgl.2 hi.2.1,
      lstep_unique hi.1.1.1.1.nodup he.2.1 hgl.1 hi.2.2⟩

end Ern.ControlFlow
