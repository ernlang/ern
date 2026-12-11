import Ern.ControlFlow.AcceptSafe
import Ern.ConcurrencyModel.LocalLoss

/-!
# Analysis facts on the state of the reference, guarantee and rely of a context

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33).
The design text is not normative; the frozen specifications prevail.

* `RFact`, `SFact`, `SState`: a finite vocabulary of facts on the state of the reference, beside
  the facts `Fact`, which it leaves as they are; each fact has a denotation that is decided on a
  given state.
* `GuarOf d`: what a step of the context `d` may change in the state, read from its rights.
  `RelyOf c`: what the context `c` supposes of the other contexts, the guarantee of one of them.
  Neither reads a graph, a schedule or a property of a trace.
* `SState.inv_rely`: an analysis state whose facts bear on what the context holds
  (`SFact.Supported`) is kept by the rely of the context, from the states that satisfy the kernel
  invariant (C20).
* `leafOfUsable_of_eff`, `depsValid_of_usable`: under the kernel invariant, the usability of a
  leaf and the validity of its anchors follow from a present effective mode on the leaf.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Facts on the state of the reference (B1.7, P31, P33) -/

/-- A fact on the state of the reference (B1.7, P31, P33):

* `held a c`: the authority `a` is active and held by the current frame of the context `c`
  (Spec 1 §43, base case; C2);
* `exer a m l`: the effective mode of `a` on the leaf `l` permits `m` (Spec 1 §43);
* `anchors l`: the anchors of every place that contains `l` are valid (Spec 1 §44, §66.3);
* `init l`: the leaf `l` is `Init` (Spec 1 §66.1);
* `usable l`: the leaf `l` belongs to a usable place (Spec 1 §66.1);
* `quiet`: the registry of synchronization entries is empty (C12), so that no authority is the
  `guarded` authority of a live entry (C22.6) and no leaf is a controller (C22.4). -/
inductive RFact where
  | held (a c : Nat)
  | exer (a : Nat) (m : Mode) (l : Nat)
  | anchors (l : Nat)
  | init (l : Nat)
  | usable (l : Nat)
  | quiet

/-- The authority `a` is active and held by the current frame of the context `c`, which has one
(Spec 1 §43, base case; C2). -/
def Held (s : SC) (a c : Nat) : Prop :=
  s.stk c ≠ [] ∧
    OptP (s.A[a]?) (fun y => y.active = true ∧ y.holder = .frame ((s.stk c).headD 0)) False

instance (s : SC) (a c : Nat) : Decidable (Held s a c) := by unfold Held; infer_instance

/-- What a fact on the state of the reference denotes (B1.7, P31). -/
def RFact.den : RFact → RefState → Prop
  | .held a c, s => Held s.1 a c
  | .exer a m l, s => Allows (effective s.1.flat a l) m
  | .anchors l, s => DepsValid s.1.flat l
  | .init l, s => s.1.I l = .init
  | .usable l, s => LeafOfUsable s.1.flat l
  | .quiet, s => s.2.1 = []

/-- A fact on the state of the reference is decided on a given state (B1.7, P31, P34). -/
instance (f : RFact) (s : RefState) : Decidable (f.den s) := by
  cases f with
  | quiet => exact decidable_of_iff (s.2.1.length = 0) List.length_eq_zero_iff
  | _ => unfold RFact.den; infer_instance

/-- The facts of an analysis state (B1.7, P31): a fact of `Fact`, or a fact on the state of the
reference. -/
inductive SFact (K : TyContract) where
  | base (f : Fact K)
  | ref (r : RFact)

variable {K : TyContract}

/-- What a fact denotes: a predicate on the environment and the state. -/
def SFact.den : SFact K → Env → EState → Prop
  | .base f, e, s => f.den e s
  | .ref r, _, s => r.den s.1

/-- A finite analysis state: a list of facts. -/
abbrev SState (K : TyContract) : Type := List (SFact K)

/-- What a finite analysis state denotes: every fact holds. -/
def SState.den (A : SState K) : Env → EState → Prop := fun e s => ∀ f ∈ A, f.den e s

/-- What a finite analysis state denotes on the states of the kernel invariant (C20): every fact
holds and the state satisfies the invariant. The invariant is not a fact of the vocabulary: it is
not decided on a state. -/
def SState.inv (A : SState K) : Env → EState → Prop := fun e s => KInvCA s.1.1 ∧ A.den e s

/-- The denotation of an analysis state with one more fact. -/
theorem SState.den_cons {f : SFact K} {A : SState K} {e : Env} {s : EState} :
    SState.den (f :: A) e s ↔ f.den e s ∧ A.den e s := by
  simp [SState.den]

/-! ## Guarantee and rely (B1.7, P33) -/

/-- **The guarantee of the context `d`** (B1.7, P33): what a step of `d` may change in the state,
read from its rights.

* `wf`: it keeps the kernel invariant (C20);
* `reg`: it leaves the registries as they are;
* `stacks`: it leaves the local stack of every other context as it is (C2, C3);
* `auth`: it neither ends nor changes the own mode, the holder or the footprint of an authority
  held by a frame that is not one of its own (Spec 1 §42, §43);
* `eff`: it does not lower the effective mode of such an authority (Spec 1 §43; C45);
* `init`: a leaf that is `Init` stays so, unless an authority attributable to `d` has the
  effective mode `Modify` on it (Spec 1 §43; C43).

It reads neither a graph, nor a schedule, nor a property of a trace. -/
structure GuarOf (d : Nat) (s s' : EState) : Prop where
  wf : KInvCA s.1.1 → KInvCA s'.1.1
  reg : s'.1.2 = s.1.2
  stacks : ∀ c, c ≠ d → s'.1.1.stk c = s.1.1.stk c
  auth : ∀ (u : Nat) (y : Authority) (g : Nat), s.1.1.A[u]? = some y → y.holder = .frame g →
    g ∉ s.1.1.stk d → ∃ y', s'.1.1.A[u]? = some y' ∧ y'.active = y.active ∧ y'.mode = y.mode ∧
      y'.holder = y.holder ∧ y'.footprint = y.footprint
  eff : ∀ (u : Nat) (y : Authority) (g : Nat) (m : Mode) (l : Nat), s.1.1.A[u]? = some y →
    y.holder = .frame g → g ∉ s.1.1.stk d → Allows (effective s.1.1.flat u l) m →
    Allows (effective s'.1.1.flat u l) m
  init : ∀ l, s.1.1.I l = .init → s'.1.1.I l = .init ∨
    ∃ a, UnrestrictedAttr s.1.1 d a .modify ∧ effective s.1.1.flat a l = some .modify

/-- **The rely of the context `c`** (B1.7, P33): what `c` supposes of the other contexts, the
guarantee of one of them. -/
def RelyOf (c : Nat) (s s' : EState) : Prop := ∃ d, d ≠ c ∧ GuarOf d s s'

/-- The rely of a context contains the guarantee of every other context. -/
theorem RelyOf.of_guar {c d : Nat} {s s' : EState} (hdc : d ≠ c) (h : GuarOf d s s') :
    RelyOf c s s' :=
  ⟨d, hdc, h⟩

/-- A step that changes neither the contexts nor the authorities nor the registries, that keeps
the kernel invariant and that leaves `Init` every leaf that is, is within the guarantee of every
context. -/
theorem GuarOf.of_same {d : Nat} {s s' : EState} (hwf : KInvCA s.1.1 → KInvCA s'.1.1)
    (hreg : s'.1.2 = s.1.2) (hC : s'.1.1.C = s.1.1.C) (hA : s'.1.1.A = s.1.1.A)
    (hI : ∀ l, s.1.1.I l = .init → s'.1.1.I l = .init) : GuarOf d s s' where
  wf := hwf
  reg := hreg
  stacks := fun c _ => by unfold SC.stk; rw [hC]
  auth := fun u y _ hy _ _ => ⟨y, by rw [hA]; exact hy, rfl, rfl, rfl, rfl⟩
  eff := fun u _ _ m l _ _ _ he => by
    rw [effective_of_A (t := s'.1.1.flat) (t' := s.1.1.flat) hA]; exact he
  init := fun l hl => .inl (hI l hl)

/-- A step that leaves the state of the reference as it is is within the guarantee of every
context. -/
theorem GuarOf.of_eq {d : Nat} {s s' : EState} (h : s'.1 = s.1) : GuarOf d s s' := by
  obtain ⟨st, V⟩ := s
  obtain ⟨st', V'⟩ := s'
  obtain rfl : st' = st := h
  exact GuarOf.of_same (fun hk => hk) rfl rfl rfl fun _ hl => hl

/-! ## What the kernel invariant gives (Spec 1 §49, §52, §54) -/

/-- A leaf on which an authority has a present effective mode is a usable place, under
`NoDangling` (Spec 1 §49.4, §54). -/
theorem usable_of_eff {t : S3} (hw : WF3 t) (hnd : NoDangling t) {a l : Nat}
    (h : effective t a l ≠ none) : t.Usable l ∧ l ∈ footprint t.P l := by
  obtain ⟨z, hz, hza, hzl, -⟩ := eff_present h
  obtain ⟨hlt, hleaf⟩ := hw.footprints a z hz l hzl
  have hmem : l ∈ footprint t.P l := mem_footprint.2 ⟨hlt, hleaf, hlt, .inl rfl⟩
  exact ⟨Decidable.byContradiction fun hu => hnd a z hz hza l hu l hmem hzl, hmem⟩

/-- A leaf on which an authority has a present effective mode belongs to a usable place, under
`NoDangling` (Spec 1 §54, §66.1). -/
theorem leafOfUsable_of_eff {t : S3} (hw : WF3 t) (hnd : NoDangling t) {a l : Nat}
    (h : effective t a l ≠ none) : LeafOfUsable t l :=
  have hu := usable_of_eff hw hnd h
  ⟨l, List.mem_range.2 (mem_footprint.1 hu.2).1, hu.1, hu.2⟩

/-- The anchors of the places that contain a usable leaf are valid, under `I3` (Spec 1 §52,
§66.3). -/
theorem depsValid_of_usable {t : S3} (hw : WF3 t) (h3 : I3 t) {l : Nat} (hu : t.Usable l) :
    DepsValid t l :=
  fun q _ hp x hx => h3 q (usable_of_part hw hp hu) x hx

/-- An effective mode that permits `m` rests on an own mode that permits `m` (Spec 1 §43). -/
theorem allows_eff_le {t : S3} {a l : Nat} {m : Mode} {y : Authority} (hy : t.A[a]? = some y)
    (h : Allows (effective t a l) m) : m.le y.mode := by
  cases e : effective t a l with
  | none => rw [e] at h; exact h.elim
  | some m' => rw [e] at h; exact Mode.le_trans h (effective_le hy e)

/-! ## Stability of the facts under the rely (B1.7, P33) -/

/-- The parts of `Held`. -/
theorem Held.get {s : SC} {a c : Nat} (h : Held s a c) :
    ∃ y f r, s.stk c = f :: r ∧ s.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f := by
  obtain ⟨hne, ho⟩ := h
  obtain ⟨f, r, hfr⟩ := List.exists_cons_of_ne_nil hne
  cases hy : s.A[a]? with
  | none => rw [hy] at ho; exact ho.elim
  | some y =>
    rw [hy, hfr] at ho
    exact ⟨y, f, r, hfr, rfl, ho.1, ho.2⟩

/-- `Held` from its parts. -/
theorem Held.intro {s : SC} {a c f : Nat} {r : List Nat} {y : Authority} (hs : s.stk c = f :: r)
    (hy : s.A[a]? = some y) (ha : y.active = true) (hh : y.holder = .frame f) : Held s a c := by
  refine ⟨by rw [hs]; exact List.cons_ne_nil _ _, ?_⟩
  rw [hy, hs]; exact ⟨ha, hh⟩

/-- What a context holds by its current frame is exercisable from that frame, when no authority
is the `guarded` authority of a live entry (Spec 1 §43, base case; C22.6). -/
theorem Held.exerFree {s : SC} {reg : SyncReg} {a c : Nat} {m : Mode} {l : Nat} (h : Held s a c)
    (hreg : reg = []) (he : Allows (effective s.flat a l) m) : ExerFree s reg c a m := by
  obtain ⟨y, f, r, hs, hy, ha, hh⟩ := h.get
  refine .base (fun e he' => by rw [hreg] at he'; cases he') hy ha (allows_eff_le hy he) ?_
  rw [SC.view_top hs]; exact hh

/-- The frame by which a context holds an authority is no frame of another context, under the
kernel invariant (C3: frame identities are globally unique). -/
theorem Held.outside {s : SC} {a c d : Nat} (hk : KInvCA s) (hdc : d ≠ c) (h : Held s a c) :
    ∃ y f r, s.stk c = f :: r ∧ s.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧
      f ∉ s.stk d := by
  obtain ⟨y, f, r, hs, hy, ha, hh⟩ := h.get
  exact ⟨y, f, r, hs, hy, ha, hh, fun hfd =>
    hdc (ReparentAux.stk_unique hk.parts.1.nodup hfd (by rw [hs]; exact List.mem_cons_self ..))⟩

/-- **Stability of `held`** (B1.7, P33): a step within the guarantee of another context keeps
what the context holds, from a state of the kernel invariant. -/
theorem Held.guar {s s' : EState} {a c d : Nat} (hk : KInvCA s.1.1) (hg : GuarOf d s s')
    (hdc : d ≠ c) (h : Held s.1.1 a c) : Held s'.1.1 a c := by
  obtain ⟨y, f, r, hs, hy, ha, hh, hf⟩ := h.outside hk hdc
  obtain ⟨y', hy', ha', -, hh', -⟩ := hg.auth a y f hy hh hf
  exact Held.intro (by rw [hg.stacks c (Ne.symm hdc)]; exact hs) hy' (ha'.trans ha)
    (hh'.trans hh)

/-- **Stability of `exer`** (B1.7, P33): a step within the guarantee of another context does not
lower the effective mode of an authority that the context holds. -/
theorem exer_guar {s s' : EState} {a c d : Nat} {m : Mode} {l : Nat} (hk : KInvCA s.1.1)
    (hg : GuarOf d s s') (hdc : d ≠ c) (h : Held s.1.1 a c)
    (he : Allows (effective s.1.1.flat a l) m) : Allows (effective s'.1.1.flat a l) m := by
  obtain ⟨y, f, r, -, hy, -, hh, hf⟩ := h.outside hk hdc
  exact hg.eff a y f m l hy hh hf he

/-- **Stability of `init`** (B1.7, P33; C45, L2): a leaf on which an authority held by the
context has a present effective mode is not de-initialized by a step within the guarantee of
another context: no authority attributable to that other context has the effective mode `Modify`
on it (`attr_compat`). -/
theorem init_guar {s s' : EState} {a c d : Nat} {m : Mode} {l : Nat} (hk : KInvCA s.1.1)
    (hg : GuarOf d s s') (hdc : d ≠ c) (h : Held s.1.1 a c)
    (he : Allows (effective s.1.1.flat a l) m) (hi : s.1.1.I l = .init) :
    s'.1.1.I l = .init := by
  rcases hg.init l hi with h' | ⟨a', hattr, heff⟩
  · exact h'
  · obtain ⟨y, f, r, hs, hy, ha, hh⟩ := h.get
    obtain ⟨hF, hw, hI⟩ := hk.parts
    exact (attr_compat hF.nodup hI hw hdc hattr rfl a l m heff
      (.base hy ha (allows_eff_le hy he) hh (by rw [hs]; exact List.mem_cons_self ..)) he).elim

/-- A fact bears on what the context `c` holds (B1.7, P33): the exact condition under which it is
kept by the rely of `c`.

* a fact of `Fact` reads the environment only;
* `held a c'` is a fact of the context itself;
* `exer a m l` is on an authority that the analysis state says `c` holds;
* `init l`, `usable l` and `anchors l` are on a leaf on which such an authority has a present
  effective mode, by a fact of the analysis state;
* `quiet` has no condition. -/
def SFact.Supported (c : Nat) (A : SState K) : SFact K → Prop
  | .base f => f.isLocal = true
  | .ref (.held _ c') => c' = c
  | .ref (.exer a _ _) => .ref (.held a c) ∈ A
  | .ref (.anchors l) | .ref (.init l) | .ref (.usable l) =>
    ∃ a m, .ref (.held a c) ∈ A ∧ .ref (.exer a m l) ∈ A
  | .ref .quiet => True

/-- **Stability under the rely** (B1.7, P33): an analysis state whose facts bear on what the
context `c` holds, read on the states of the kernel invariant, is kept by every transition of the
rely of `c`. The usability of a leaf and the validity of its anchors are not transported: they
follow from the invariant in the successor (`leafOfUsable_of_eff`, `depsValid_of_usable`). -/
theorem SState.inv_rely {c : Nat} {A : SState K} (hsup : ∀ f ∈ A, f.Supported c A) {e : Env}
    {s s' : EState} (h : A.inv e s) (hr : RelyOf c s s') : A.inv e s' := by
  obtain ⟨hk, hA⟩ := h
  obtain ⟨d, hdc, hg⟩ := hr
  have hk' := hg.wf hk
  have hheld : ∀ a, SFact.ref (.held a c) ∈ A → Held s.1.1 a c := fun a ha => hA _ ha
  have hex : ∀ a m l, SFact.ref (.held a c) ∈ A → SFact.ref (.exer a m l) ∈ A →
      effective s'.1.1.flat a l ≠ none := fun a m l ha he =>
    allows_present (exer_guar hk hg hdc (hheld a ha) (hA _ he))
  refine ⟨hk', fun f hf => ?_⟩
  have hs := hsup f hf
  have hd := hA f hf
  cases f with
  | base f => exact Fact.den_local hs e s s' hd
  | ref r =>
    cases r with
    | held a c' =>
      obtain rfl : c' = c := hs
      exact Held.guar hk hg hdc hd
    | exer a m l => exact exer_guar hk hg hdc (hheld a hs) hd
    | init l =>
      obtain ⟨a, m, ha, he⟩ := hs
      exact init_guar hk hg hdc (hheld a ha) (hA _ he) hd
    | usable l =>
      obtain ⟨a, m, ha, he⟩ := hs
      exact leafOfUsable_of_eff hk'.parts.2.1 hk'.1.2.1.2.2 (hex a m l ha he)
    | anchors l =>
      obtain ⟨a, m, ha, he⟩ := hs
      exact depsValid_of_usable hk'.parts.2.1 hk'.1.2.1.1.2.2.1
        (usable_of_eff hk'.parts.2.1 hk'.1.2.1.2.2 (hex a m l ha he)).1
    | quiet =>
      show s'.1.2.1 = []
      rw [hg.reg]; exact hd

/-- **Stability on the instance with observed leaves** (B1.7, P33). The type contract of the
facts need not be that of the instance. -/
theorem SState.stable_obs {ks : KShared} {L : MutexLayout} {K' : TyContract} {T : TypeContracts}
    {D : DeferredV} {Φ : Nat → Nat → Prop} {guar : EState → EState → Prop}
    {dom : (r : EReq) → OObs ks K' r → EState → Prop} {c : Nat} {A : SState K}
    (hsup : ∀ f ∈ A, f.Supported c A) :
    Stable (obsJudg ks L K' T D Φ (RelyOf c) guar dom) A.inv :=
  fun _ _ _ h hr => SState.inv_rely hsup h hr

/-- The facts on the state of the reference: they read no environment. -/
def SFact.isRef : SFact K → Bool
  | .ref _ => true
  | .base _ => false

/-- An analysis state made of facts on the state of the reference holds in every environment as
soon as it holds in one. -/
theorem SState.den_env {A : SState K} (h : ∀ f ∈ A, f.isRef = true) {e e' : Env} {s : EState}
    (hA : A.den e s) : A.den e' s := fun f hf => by
  have hr := h f hf
  cases f with
  | base f => cases hr
  | ref r => exact hA _ hf

/-- A fact that bears on what the context holds still does in a larger analysis state. -/
theorem SFact.Supported.mono {c : Nat} {A A' : SState K} (hsub : ∀ f ∈ A, f ∈ A') {f : SFact K}
    (h : f.Supported c A) : f.Supported c A' := by
  cases f with
  | base f => exact h
  | ref r =>
    cases r with
    | held a c' => exact h
    | exer a m l => exact hsub _ h
    | init l => obtain ⟨a, m, h₁, h₂⟩ := h; exact ⟨a, m, hsub _ h₁, hsub _ h₂⟩
    | usable l => obtain ⟨a, m, h₁, h₂⟩ := h; exact ⟨a, m, hsub _ h₁, hsub _ h₂⟩
    | anchors l => obtain ⟨a, m, h₁, h₂⟩ := h; exact ⟨a, m, hsub _ h₁, hsub _ h₂⟩
    | quiet => trivial

end Ern.ControlFlow
