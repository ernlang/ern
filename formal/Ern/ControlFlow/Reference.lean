import Ern.ConcurrencyModel.Outcomes
import Ern.ConcurrencyModel.AtomicCases
import Ern.ControlFlow.Interface

/-!
# Control flow: the reference instance of the operation interface

The operation interface of B1.1.5 instantiated on the reference machine of the Concurrency Model
Specification v0 (`LStep`, with the libraries of C12–C19 and Spec 1 §76–§78), without changing a
reference module.

* `RefReq`, `RefObs`, `refLabel`: a request and the observation supplied to its step are what,
  with the requesting context, determines a `Label`. The observation is the observed value of a
  `readShared` (C37) and the branch of a compare-and-exchange (C39); the other requests have the
  trivial one.
* `refFail`, `refReject`, `refNotEnabled`: the classes, each taken from its own clause (Spec 1
  §58, §71, §77.4; C8, C16; the `reject` outcome of the relation of each operation). None is
  defined as the complement of the others.
* `refClasses` (B1.2.4): exactly one class applies, for every label. This is the non-vacuity of
  the interface.
* `lstep_det`: the successful step is functional at a fixed label (B1.1.7).

The lemmas on reference definitions that the reference modules do not state are proved here.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Requests, observations, labels -/

/-- A request of the reference machine: a `Label` without its requesting context and without the
observation supplied to its step (C1, C37, C39). -/
inductive RefReq where
  | kernel (op : KernelOp)
  | spawn (ps : List Nat) (ls : LocalShape)
  | terminate
  | join (d : Nat)
  | deriveSync (g : Nat)
  | newMutex (g : Nat)
  | acquire (i : Nat)
  | unlock (i : Nat)
  | resetLock (i : Nat)
  | spawnVal (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat))
  | newArena (storage internal : Nat)
  | issue (arena : Nat) (region : List Nat) (dst : Nat)
  | reset (arena : Nat)
  | readShared (access leaf : Nat) (order : MemOrder)
  | writeShared (access : Nat) (region : List Nat) (order : Option MemOrder) (kind : WriteKind)
  | cas (access leaf : Nat) (succ fail : MemOrder)

/-- The observation supplied to the step of a request: the observed value of a `readShared` (C37),
the branch of a compare-and-exchange (C39); the other requests have none. -/
def RefObs : RefReq → Type
  | .readShared .. => Nat
  | .cas .. => CasBranch
  | _ => Unit

/-- The label of a request of context `c` with its observation. -/
def refLabel : (r : RefReq) → Nat → RefObs r → Label
  | .kernel op, c, _ => .kernel c op
  | .spawn ps ls, c, _ => .spawn c ps ls
  | .terminate, c, _ => .terminate c
  | .join d, c, _ => .join c d
  | .deriveSync g, c, _ => .deriveSync c g
  | .newMutex g, c, _ => .newMutex c g
  | .acquire i, c, _ => .acquire c i
  | .unlock i, c, _ => .unlock c i
  | .resetLock i, c, _ => .resetLock c i
  | .spawnVal ps ls vs, c, _ => .spawnVal c ps ls vs
  | .newArena sto i, c, _ => .newArena c sto i
  | .issue a region dst, c, _ => .issue c a region dst
  | .reset a, c, _ => .reset c a
  | .readShared a l ord, c, v => .readShared c a l ord v
  | .writeShared a region ord kind, c, _ => .writeShared c a region ord kind
  | .cas a l succ fail, c, br => .cas c a l succ fail br

/-- The requester of the label of a request is the requesting context (C1). -/
theorem refLabel_requester (r : RefReq) (c : Nat) (o : RefObs r) :
    (refLabel r c o).requester = c := by
  cases r <;> rfl

/-- The structural requests of the reference machine: `enterFrame` (Spec 1 §72), `exitFrame`
(Spec 1 §73; C6), `spawn` and by-value `spawn` (C4, C5), `terminate` (C7). -/
def refKind : RefReq → ReqKind
  | .kernel (.enter _ _) => .enter
  | .kernel .exit => .exit
  | .spawn .. => .create
  | .spawnVal .. => .create
  | .terminate => .finish
  | _ => .plain

/-- The resource-free value of an observation (C37, C39): the observed value. -/
def refObsVal : (r : RefReq) → RefObs r → Nat
  | .readShared .., v => v
  | .cas .., .success v => v
  | .cas .., .failure v => v
  | _, _ => 0

/-- The state of the reference machine with its libraries (C2, C12; Spec 1 §46). -/
abbrev RefState := SC × SyncReg × ArenaReg

/-! ## Classes (Spec 1 §58; C8, C16) -/

/-- Class `fail` (Spec 1 §58): the `fail` outcome of the relation of the operation, which only
`alloc` (Spec 1 §71) and `issue` (Spec 1 §77.4) have (`refFail_iff`). -/
def refFail (ks : KShared) : RefReq → Nat → RefState → Prop
  | .kernel op, c, st => opStepC ks.toK op c st.1 .fail
  | .issue i region dst, c, st => IssueStepC ks.toK st.1 st.2.2 c i region dst .fail
  | _, _, _ => False

/-- Class `reject` (Spec 1 §58): the `reject` outcome of the relation of each operation; for
`join` and `acquire`, the classes of C8 and C16.1. -/
def refReject (ks : KShared) (L : MutexLayout) : (r : RefReq) → Nat → RefObs r → RefState → Prop
  | .kernel op, c, _, st => opStepC ks.toK op c st.1 .reject
  | .spawn ps ls, c, _, st => SpawnStep st.1 c ps ls .reject
  | .terminate, c, _, st => TermStep ks.toK st.1 c .reject
  | .join d, c, _, st => JoinReject st.1 c d
  | .deriveSync g, c, _, st => DeriveSyncStep (libKC ks L) st.2.1 st.1 c g .reject
  | .newMutex g, c, _, st => NewMutexOutcome ks.toK L st.2.2 st.1 st.2.1 c g .reject
  | .acquire i, c, _, st => AcquireReject L st.1 st.2.1 c i
  | .unlock i, c, _, st => UnlockOutcome L st.1 st.2.1 c i .reject
  | .resetLock i, c, _, st => ResetLockOutcome L st.1 st.2.1 c i .reject
  | .spawnVal ps ls vs, c, _, st => SpawnValStep ks.toK st.1 c ps ls vs .reject
  | .newArena sto i, c, _, st => NewArenaStepC st.1 st.2.1 st.2.2 c sto i .reject
  | .issue i region dst, c, _, st => IssueStepC ks.toK st.1 st.2.2 c i region dst .reject
  | .reset i, c, _, st => ResetStepC st.1 st.2.2 c i .reject
  | .readShared a l ord, c, _, st => ReadSharedStep ks st.1 c a l ord .reject
  | .writeShared a region ord kind, c, _, st =>
    WriteSharedCStep ks st.1 c a region ord kind .reject
  | .cas a l succ fail, c, br, st => CasStep ks st.1 c a l succ fail br .reject

/-- Class "legal and not enabled": `join` on a live target (C8) and `acquire` on a recorded grant
(C16.2); no other request has it. -/
def refNotEnabled (L : MutexLayout) : RefReq → Nat → RefState → Prop
  | .join d, c, st => JoinNotEnabled st.1 c d
  | .acquire i, c, st => AcquireNotEnabled L st.1 st.2.1 c i
  | _, _, _ => False

/-! ## Exclusion of outcomes (Spec 1 §58) -/

/-- Exactly one class from an outcome relation that has an outcome and whose outcomes exclude one
another (Spec 1 §58). -/
theorem exactlyOne_of_outcome {σ : Type} {R : Outcome3 σ → Prop} {A F J : Prop}
    (hex : ∃ o, R o) (hA : A ↔ ∃ s', R (.ok s')) (hF : F ↔ R .fail) (hJ : J ↔ R .reject)
    (h1 : ∀ s', R (.ok s') → ¬ R .reject) (h2 : ∀ s', R (.ok s') → ¬ R .fail)
    (h3 : R .reject → ¬ R .fail) : ExactlyOne4 A F J False := by
  obtain ⟨o, ho⟩ := hex
  cases o with
  | ok s' =>
    exact .inl ⟨hA.2 ⟨s', ho⟩, fun h => h2 s' ho (hF.1 h), fun h => h1 s' ho (hJ.1 h), id⟩
  | reject =>
    refine .inr (.inr (.inl ⟨fun h => ?_, fun h => h3 ho (hF.1 h), hJ.2 ho, id⟩))
    obtain ⟨s', hs⟩ := hA.1 h
    exact h1 s' hs ho
  | fail =>
    refine .inr (.inl ⟨fun h => ?_, hF.2 ho, fun h => h3 (hJ.1 h) ho, id⟩)
    obtain ⟨s', hs⟩ := hA.1 h
    exact h2 s' hs ho

/-- Exactly one class for a request that is `ok` under a precondition and `reject` otherwise
(Spec 1 §58). -/
theorem exactlyOne_of_pre {A J Pre : Prop} (hA : A ↔ Pre) (hJ : J ↔ ¬ Pre) (hor : Pre ∨ J) :
    ExactlyOne4 A False J False := by
  rcases hor with h | h
  · exact .inl ⟨hA.2 h, id, fun hj => hJ.1 hj h, id⟩
  · exact .inr (.inr (.inl ⟨fun ha => hJ.1 h (hA.1 ha), id, h, id⟩))

/-- An outcome of a guarded transition is `ok` under its precondition or `reject` (Spec 1 §58). -/
theorem guarded_pre_or {σ : Type} {Pre : Prop} {eff : σ} (h : ∃ o, Guarded Pre eff o) :
    Pre ∨ Guarded Pre eff .reject := by
  obtain ⟨o, ho⟩ := h
  cases ho with
  | ok hp => exact .inl hp
  | reject hn => exact .inr (.reject hn)

/-- Exactly one class for a guarded transition (Spec 1 §58). -/
theorem exactlyOne_of_guarded {σ : Type} {Pre : Prop} {eff : σ} {A : Prop}
    (hex : ∃ o, Guarded Pre eff o) (hA : A ↔ ∃ s', Guarded Pre eff (.ok s')) :
    ExactlyOne4 A False (Guarded Pre eff .reject) False :=
  exactlyOne_of_pre (hA.trans ⟨fun ⟨_, h⟩ => (Guarded.ok_iff.1 h).1, fun h => ⟨_, .ok h⟩⟩)
    Guarded.reject_iff (guarded_pre_or hex)

/-- The outcomes of a guarded transition exclude one another and its `ok` state is unique (Spec 1
§58). -/
theorem guarded_excl {σ : Type} {Pre : Prop} {eff : σ} :
    (∀ s', Guarded Pre eff (.ok s') → ¬ Guarded Pre eff .reject) ∧
    (∀ s', Guarded Pre eff (.ok s') → ¬ Guarded Pre eff .fail) ∧
    (Guarded Pre eff .reject → ¬ Guarded Pre eff .fail) ∧
    (∀ s₁ s₂, Guarded Pre eff (.ok s₁) → Guarded Pre eff (.ok s₂) → s₁ = s₂) := by
  refine ⟨fun _ h h' => Guarded.reject_iff.1 h' (Guarded.ok_iff.1 h).1, fun _ _ h' => ?_,
    fun _ h' => ?_, fun _ _ h₁ h₂ => (Guarded.ok_iff.1 h₁).2.trans (Guarded.ok_iff.1 h₂).2.symm⟩
  · cases h'
  · cases h'

/-- The outcomes of an operation O1–O16 exclude one another and its `ok` state is unique (Spec 1
§58, §71). -/
theorem kernelStep_excl (k : K) (op : KernelOp) (t : S3) :
    (∀ t', op.Step k t (.ok t') → ¬ op.Step k t .reject) ∧
    (∀ t', op.Step k t (.ok t') → ¬ op.Step k t .fail) ∧
    (op.Step k t .reject → ¬ op.Step k t .fail) ∧
    (∀ t₁ t₂, op.Step k t (.ok t₁) → op.Step k t (.ok t₂) → t₁ = t₂) := by
  cases op with
  | alloc pr ow ls =>
    refine ⟨fun t' h h' => ?_, fun t' h h' => ?_, fun h h' => ?_, fun t₁ t₂ h₁ h₂ => ?_⟩
    · change AllocStep k pr ow ls t _ at h h'
      cases h with | ok hst _ => cases h' with | reject hn => exact hn hst
    · change AllocStep k pr ow ls t _ at h h'
      cases h with | ok _ hs => cases h' with | fail _ hn => exact hn hs
    · change AllocStep k pr ow ls t _ at h h'
      cases h with | reject hn => cases h' with | fail hst _ => exact hn hst
    · change AllocStep k pr ow ls t _ at h₁ h₂
      cases h₁; cases h₂; rfl
  | _ => exact guarded_excl

/-- The outcomes of a view step (C2). -/
theorem viewStep_iff {R : S3 → Outcome3 S3 → Prop} {c : Nat} {s : SC} :
    (∀ s', ViewStep R c s (.ok s') ↔ ∃ t, R (s.view c) (.ok t) ∧ s' = s.set t) ∧
    (ViewStep R c s .reject ↔ R (s.view c) .reject) ∧
    (ViewStep R c s .fail ↔ R (s.view c) .fail) := by
  refine ⟨fun s' => ⟨?_, fun ⟨t, h, e⟩ => ⟨.ok t, h, e ▸ rfl⟩⟩, ⟨?_, fun h => ⟨.reject, h, rfl⟩⟩,
    ⟨?_, fun h => ⟨.fail, h, rfl⟩⟩⟩
  · rintro ⟨o, h, e⟩
    cases o with
    | ok t => exact ⟨t, h, by cases e; rfl⟩
    | reject => cases e
    | fail => cases e
  · rintro ⟨o, h, e⟩
    cases o with
    | ok t => cases e
    | reject => exact h
    | fail => cases e
  · rintro ⟨o, h, e⟩
    cases o with
    | ok t => cases e
    | reject => cases e
    | fail => exact h

/-- The outcomes of an inherited operation executed by a context exclude one another and its `ok`
state is unique (Spec 1 §58; C2). -/
theorem opStepC_excl (k : K) (op : KernelOp) (c : Nat) (s : SC) :
    (∀ s', opStepC k op c s (.ok s') → ¬ opStepC k op c s .reject) ∧
    (∀ s', opStepC k op c s (.ok s') → ¬ opStepC k op c s .fail) ∧
    (opStepC k op c s .reject → ¬ opStepC k op c s .fail) ∧
    (∀ s₁ s₂, opStepC k op c s (.ok s₁) → opStepC k op c s (.ok s₂) → s₁ = s₂) := by
  have view : ∀ op' : KernelOp,
      (∀ s', ViewStep (op'.Step k) c s (.ok s') → ¬ ViewStep (op'.Step k) c s .reject) ∧
      (∀ s', ViewStep (op'.Step k) c s (.ok s') → ¬ ViewStep (op'.Step k) c s .fail) ∧
      (ViewStep (op'.Step k) c s .reject → ¬ ViewStep (op'.Step k) c s .fail) ∧
      (∀ s₁ s₂, ViewStep (op'.Step k) c s (.ok s₁) → ViewStep (op'.Step k) c s (.ok s₂) →
        s₁ = s₂) := by
    intro op'
    obtain ⟨hok, hrej, hfail⟩ := viewStep_iff (R := op'.Step k) (c := c) (s := s)
    obtain ⟨e1, e2, e3, e4⟩ := kernelStep_excl k op' (s.view c)
    refine ⟨fun s' h h' => ?_, fun s' h h' => ?_, fun h h' => e3 (hrej.1 h) (hfail.1 h'),
      fun s₁ s₂ h₁ h₂ => ?_⟩
    · obtain ⟨t, ht, -⟩ := (hok s').1 h
      exact e1 t ht (hrej.1 h')
    · obtain ⟨t, ht, -⟩ := (hok s').1 h
      exact e2 t ht (hfail.1 h')
    · obtain ⟨t₁, ht₁, rfl⟩ := (hok s₁).1 h₁
      obtain ⟨t₂, ht₂, rfl⟩ := (hok s₂).1 h₂
      rw [e4 t₁ t₂ ht₁ ht₂]
  cases op with
  | transfer => exact guarded_excl
  | depend => exact guarded_excl
  | store => exact guarded_excl
  | enter => exact guarded_excl
  | exit => exact guarded_excl
  | derive src region m => exact view (.derive src region m)
  | split src rs => exact view (.split src rs)
  | release a => exact view (.release a)
  | read a ls => exact view (.read a ls)
  | write a ls => exact view (.write a ls)
  | writeShared a ls => exact view (.writeShared a ls)
  | pin p => exact view (.pin p)
  | unpin o => exact view (.unpin o)
  | endUse p => exact view (.endUse p)
  | free p auth => exact view (.free p auth)
  | alloc pr ow ls => exact view (.alloc pr ow ls)

/-- Spec 1 §58: among the inherited operations, only `alloc` has a `fail` outcome. -/
theorem opStepC_fail_alloc {k : K} {op : KernelOp} {c : Nat} {s : SC}
    (h : opStepC k op c s .fail) : ∃ pr ow ls, op = .alloc pr ow ls := by
  cases op with
  | alloc pr ow ls => exact ⟨pr, ow, ls, rfl⟩
  | transfer => cases h
  | depend => cases h
  | store => cases h
  | enter => cases h
  | exit => cases h
  | _ =>
    obtain ⟨o, hR, ho⟩ := h
    cases o with
    | ok t => cases ho
    | reject => cases ho
    | fail => cases hR

/-- The outcomes of `issue` executed by a context exclude one another and its `ok` state is unique
(Spec 1 §77, §58). -/
theorem issueStepC_excl {k : K} {s : SC} {ar : ArenaReg} {c i : Nat} {region : List Nat}
    {dst : Nat} :
    (∀ st', IssueStepC k s ar c i region dst (.ok st') →
      ¬ IssueStepC k s ar c i region dst .reject) ∧
    (∀ st', IssueStepC k s ar c i region dst (.ok st') →
      ¬ IssueStepC k s ar c i region dst .fail) ∧
    (IssueStepC k s ar c i region dst .reject → ¬ IssueStepC k s ar c i region dst .fail) ∧
    (∀ st₁ st₂, IssueStepC k s ar c i region dst (.ok st₁) →
      IssueStepC k s ar c i region dst (.ok st₂) → st₁ = st₂) := by
  refine ⟨fun st' h h' => ?_, fun st' h h' => ?_, fun h h' => ?_, fun st₁ st₂ h₁ h₂ => ?_⟩
  · obtain ⟨E, s₁, hE, hst, hav, hsp, hsto, -⟩ := issueStepC_ok h
    cases h' with
    | noEntry hn => rw [hn] at hE; cases hE
    | static hE' hns => rw [hE] at hE'; cases hE'; exact hns hst
    | split hE' _ _ hrej =>
      rw [hE] at hE'; cases hE'
      exact (opStepC_excl k _ c s).1 _ hsp hrej
    | store hE' _ _ hsp' hrej =>
      rw [hE] at hE'; cases hE'
      have e := (opStepC_excl k _ c s).2.2.2 _ _ hsp hsp'
      subst e
      exact (opStepC_excl k _ c _).1 _ hsto hrej
  · obtain ⟨E, s₁, hE, hst, hav, -⟩ := issueStepC_ok h
    cases h' with
    | fail hE' _ hna => rw [hE] at hE'; cases hE'; exact hna hav
  · cases h' with
    | fail hE hst hna =>
      cases h with
      | noEntry hn => rw [hn] at hE; cases hE
      | static hE' hns => rw [hE] at hE'; cases hE'; exact hns hst
      | split hE' _ hav _ => rw [hE] at hE'; cases hE'; exact hna hav
      | store hE' _ hav _ _ => rw [hE] at hE'; cases hE'; exact hna hav
  · obtain ⟨E₁, s₁, hE₁, -, -, hsp₁, hsto₁, hm₁⟩ := issueStepC_ok h₁
    obtain ⟨E₂, s₂, hE₂, -, -, hsp₂, hsto₂, hm₂⟩ := issueStepC_ok h₂
    rw [hE₁] at hE₂; cases hE₂
    have e := (opStepC_excl k _ c s).2.2.2 _ _ hsp₁ hsp₂
    subst e
    have e' := (opStepC_excl k _ c _).2.2.2 _ _ hsto₁ hsto₂
    exact Prod.ext e' (hm₁.trans hm₂.symm)

/-- The outcomes of `reset` executed by a context exclude one another, it has no `fail`, and its
`ok` state is unique (Spec 1 §78, §58). -/
theorem resetStepC_excl {s : SC} {ar : ArenaReg} {c i : Nat} :
    (∀ st', ResetStepC s ar c i (.ok st') → ¬ ResetStepC s ar c i .reject) ∧
    ¬ ResetStepC s ar c i .fail ∧
    (∀ st₁ st₂, ResetStepC s ar c i (.ok st₁) → ResetStepC s ar c i (.ok st₂) → st₁ = st₂) := by
  have inv : ∀ st', ResetStepC s ar c i (.ok st') → ∃ E t₁ t₂, ar[i]? = some E ∧
      DeriveStep E.internal (footprint (s.view c).P E.storage) .modify (s.view c) (.ok t₁) ∧
      ReleaseStep (s.view c).A.length t₁ (.ok t₂) ∧ Arena.ResetNoDeps (s.view c) E ∧
      st' = (s.set t₂, ar.set i (Arena.resetMeta (s.view c) E)) := by
    rintro st' ⟨o, hr, ho⟩
    cases hr with
    | noEntry => cases ho
    | derive => cases ho
    | release => cases ho
    | contract => cases ho
    | @ok E t₁ t₂ hE hd hrl hnd => cases ho; exact ⟨E, t₁, t₂, hE, hd, hrl, hnd, rfl⟩
  refine ⟨fun st' h h' => ?_, ?_, fun st₁ st₂ h₁ h₂ => ?_⟩
  · obtain ⟨E, t₁, t₂, hE, hd, hrl, hnd, -⟩ := inv st' h
    obtain ⟨o, hr, ho⟩ := h'
    cases hr with
    | noEntry hn => exact absurd (hn ▸ hE : (none : Option Arena.ArenaEntry) = some E) (by simp)
    | derive hE' hrej =>
      have hE'' : ar[i]? = some _ := hE'
      rw [hE] at hE''; cases hE''
      exact guarded_excl.1 _ hd hrej
    | release hE' hd' hrej =>
      have hE'' : ar[i]? = some _ := hE'
      rw [hE] at hE''; cases hE''
      have e := guarded_excl.2.2.2 _ _ hd hd'
      subst e
      exact guarded_excl.1 _ hrl hrej
    | contract hE' _ _ hn =>
      have hE'' : ar[i]? = some _ := hE'
      rw [hE] at hE''; cases hE''
      exact hn hnd
    | ok => cases ho
  · rintro ⟨o, hr, ho⟩
    cases hr <;> cases ho
  · obtain ⟨E₁, t₁, u₁, hE₁, hd₁, hr₁, -, rfl⟩ := inv st₁ h₁
    obtain ⟨E₂, t₂, u₂, hE₂, hd₂, hr₂, -, rfl⟩ := inv st₂ h₂
    rw [hE₁] at hE₂; cases hE₂
    have e := guarded_excl.2.2.2 _ _ hd₁ hd₂
    subst e
    rw [guarded_excl.2.2.2 _ _ hr₁ hr₂]

/-- The outcomes of a compare-and-exchange exclude one another, it has no `fail`, and its `ok`
state is unique (C39, C40). -/
theorem casStep_excl {ks : KShared} {s : SC} {c a l : Nat} {succ fail : MemOrder}
    {br : CasBranch} :
    (∀ s', CasStep ks s c a l succ fail br (.ok s') → ¬ CasStep ks s c a l succ fail br .reject) ∧
    ¬ CasStep ks s c a l succ fail br .fail ∧
    (∀ s₁ s₂, CasStep ks s c a l succ fail br (.ok s₁) → CasStep ks s c a l succ fail br (.ok s₂) →
      s₁ = s₂) := by
  refine ⟨fun s' h h' => ?_, fun h => ?_, fun s₁ s₂ h₁ h₂ => ?_⟩
  · rcases h with ⟨-, e⟩ | ⟨ho, h⟩
    · cases e
    · rcases h' with ⟨hn, -⟩ | ⟨-, h'⟩
      · exact hn ho
      · cases br with
        | success v => exact guarded_excl.1 _ h h'
        | failure v => exact guarded_excl.1 _ h h'
  · rcases h with ⟨-, e⟩ | ⟨-, h⟩
    · cases e
    · cases br with
      | success v => cases h
      | failure v => cases h
  · rcases h₁ with ⟨-, e⟩ | ⟨-, h₁⟩
    · cases e
    · rcases h₂ with ⟨-, e⟩ | ⟨-, h₂⟩
      · cases e
      · cases br with
        | success v => exact guarded_excl.2.2.2 _ _ h₁ h₂
        | failure v => exact guarded_excl.2.2.2 _ _ h₁ h₂

/-- C39, C40: the `reject` class of a compare-and-exchange does not depend on the branch nor on
the observed value: under legal orders, the preconditions of the success branch (the concurrent
`writeShared` RMW on the leaf) and of the failure branch (the `readShared` observation) hold
together. Fragment: every state, every contract `K_C`. -/
theorem casStep_reject_branch {ks : KShared} {s : SC} {c a l : Nat} {succ fail : MemOrder}
    (br br' : CasBranch) :
    CasStep ks s c a l succ fail br .reject → CasStep ks s c a l succ fail br' .reject := by
  have key : ∀ v v' : Nat, CasOrdersOK succ fail →
      (WriteSharedCPre ks s c a [l] (some succ) (.rmw v) ↔ ReadSharedPre ks s c a l fail) := by
    intro v v' ho
    constructor
    · intro h
      obtain ⟨l', sz, al, hl, hd, hsz, -⟩ := h.discipline
      cases hl
      refine ⟨⟨h.o11.usable, h.rmwInit (by simp), h.o11.exercisable, h.o11.effectivePresent,
        h.o11.depsValid⟩, h.o11.shared l (List.mem_singleton_self _), ⟨sz, al, hd⟩, ?_, ?_⟩
      · rintro ⟨al', hd'⟩
        rw [hd] at hd'
        cases hd'
        exact hsz rfl
      · cases fail <;> first | trivial | exact ho.2
    · intro h
      obtain ⟨sz, al, hd⟩ := h.atomic
      refine ⟨⟨h.read.usable, fun l' hl' => by rw [List.mem_singleton.1 hl']; exact h.shared,
        h.read.exercisable, h.read.effectivePresent, h.read.anchorsValid⟩,
        ⟨l, sz, al, rfl, hd, fun e => h.nonzero ⟨al, by rw [hd, e]⟩, ho.1⟩,
        fun _ => h.read.init⟩
  rintro (⟨hn, -⟩ | ⟨ho, h⟩)
  · exact .inl ⟨hn, rfl⟩
  · refine .inr ⟨ho, ?_⟩
    cases br with
    | success v =>
      have hnp := Guarded.reject_iff.1 h
      cases br' with
      | success v' =>
        exact .reject fun hp => hnp ((key v v' ho).2 ((key v' v ho).1 hp))
      | failure v' => exact .reject fun hp => hnp ((key v v' ho).2 hp)
    | failure v =>
      have hnp := Guarded.reject_iff.1 h
      cases br' with
      | success v' => exact .reject fun hp => hnp ((key v' v ho).1 hp)
      | failure v' => exact .reject hnp

/-! ## The partition (B1.2.4) -/

/-- **B1.2.4 on the reference machine**: for every request, requesting context, observation and
state, exactly one of the four classes applies: a successful step exists (`LStep`), `fail`,
`reject`, legal and not enabled. Existence comes from `requests_have_outcome`, `join_classes` and
`acquire_classes`; the exclusions are those of this module. Fragment: every state, every registry,
every contract `K_C`. -/
theorem refClasses (ks : KShared) (L : MutexLayout) (r : RefReq) (c : Nat) (o : RefObs r)
    (st : RefState) :
    ExactlyOne4 (∃ st', LStep ks L (refLabel r c o) st st') (refFail ks r c st)
      (refReject ks L r c o st) (refNotEnabled L r c st) := by
  obtain ⟨s, reg, ar⟩ := st
  obtain ⟨hk, hsp, hsv, htm, hds, hnm, hul, hrl, hna, his, hrs, hrd, hws, hcas⟩ :=
    requests_have_outcome (ks := ks) (L := L) (s := s) (reg := reg) (ar := ar) (c := c)
  cases r with
  | kernel op =>
    obtain ⟨e1, e2, e3, -⟩ := opStepC_excl ks.toK op c s
    exact exactlyOne_of_outcome (R := opStepC ks.toK op c s) (hk op)
      ⟨fun ⟨_, h⟩ => by cases h with | kernel h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .kernel h⟩⟩
      Iff.rfl Iff.rfl e1 e2 e3
  | spawn ps ls =>
    exact exactlyOne_of_guarded (hsp ps ls)
      ⟨fun ⟨_, h⟩ => by cases h with | spawn h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .spawn h⟩⟩
  | terminate =>
    exact exactlyOne_of_guarded htm
      ⟨fun ⟨_, h⟩ => by cases h with | terminate h => exact ⟨_, h⟩,
       fun ⟨_, h⟩ => ⟨_, .terminate h⟩⟩
  | join d =>
    obtain ⟨hcl, -, hok, -, -, -⟩ := join_classes (s := s) (c := c) (d := d)
    have hA : (∃ st', LStep ks L (.join c d) (s, reg, ar) st') ↔ JoinOkClass s c d :=
      ⟨fun ⟨_, h⟩ => by
        cases h with
        | join h => cases h with | ok hl hd => exact ⟨hl, hd⟩,
       fun h => ⟨_, .join (hok h)⟩⟩
    rcases hcl with ⟨hr, hn, ho⟩ | ⟨hr, hn, ho⟩ | ⟨hr, hn, ho⟩
    · exact .inr (.inr (.inl ⟨fun h => ho (hA.1 h), id, hr, hn⟩))
    · exact .inr (.inr (.inr ⟨fun h => ho (hA.1 h), id, hr, hn⟩))
    · exact .inl ⟨hA.2 ho, id, hr, hn⟩
  | deriveSync g =>
    exact exactlyOne_of_guarded (hds _ (libKC ks L) reg g)
      ⟨fun ⟨_, h⟩ => by cases h with | deriveSync h => exact ⟨_, h⟩,
       fun ⟨_, h⟩ => ⟨_, .deriveSync h⟩⟩
  | newMutex g =>
    obtain ⟨hiff, -, hor⟩ := newMutex_outcomes (k := ks.toK) (L := L) (ar := ar) (s := s)
      (reg := reg) (c := c) (g := g)
    refine exactlyOne_of_pre (Pre := NewMutexPre ks.toK L ar s reg c g) ⟨fun ⟨_, h⟩ => ?_,
      fun h => ?_⟩ ⟨fun h => by cases h with | reject hn => exact hn, fun h => .reject h⟩ hor
    · cases h with | newMutex h => exact hiff.2 ⟨_, h⟩
    · obtain ⟨st', h'⟩ := hiff.1 h
      exact ⟨_, .newMutex h'⟩
  | acquire i =>
    obtain ⟨hcl, hok, -, -⟩ := acquire_classes (ks := ks) (L := L) (s := s) (reg := reg)
      (ar := ar) (c := c) (i := i)
    have hA : (∃ st', LStep ks L (.acquire c i) (s, reg, ar) st') ↔ AcquireOkClass L s reg c i :=
      ⟨fun ⟨_, h⟩ => by cases h with | acquire h => exact hok.2 ⟨_, h⟩,
       fun h => by obtain ⟨st', h'⟩ := hok.1 h; exact ⟨_, .acquire h'⟩⟩
    rcases hcl with ⟨hr, hn, ho⟩ | ⟨hr, hn, ho⟩ | ⟨hr, hn, ho⟩
    · exact .inr (.inr (.inl ⟨fun h => ho (hA.1 h), id, hr, hn⟩))
    · exact .inr (.inr (.inr ⟨fun h => ho (hA.1 h), id, hr, hn⟩))
    · exact .inl ⟨hA.2 ho, id, hr, hn⟩
  | unlock i =>
    obtain ⟨hiff, -, hor⟩ := unlock_outcomes (L := L) (s := s) (reg := reg) (c := c) (i := i)
    refine exactlyOne_of_pre (Pre := UnlockPre L s reg c i) ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
      ⟨fun h => by cases h with | reject hn => exact hn, fun h => .reject h⟩ hor
    · cases h with | unlock h => exact hiff.2 ⟨_, h⟩
    · obtain ⟨st', h'⟩ := hiff.1 h
      exact ⟨_, .unlock h'⟩
  | resetLock i =>
    obtain ⟨hiff, -, hor⟩ := resetLock_outcomes (L := L) (s := s) (reg := reg) (c := c) (i := i)
    refine exactlyOne_of_pre (Pre := ResetLockPre L s reg c i) ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
      ⟨fun h => by cases h with | reject hn => exact hn, fun h => .reject h⟩ hor
    · cases h with | resetLock h => exact hiff.2 ⟨_, h⟩
    · obtain ⟨st', h'⟩ := hiff.1 h
      exact ⟨_, .resetLock h'⟩
  | spawnVal ps ls vs =>
    exact exactlyOne_of_guarded (hsv ps ls vs)
      ⟨fun ⟨_, h⟩ => by cases h with | spawnVal h => exact ⟨_, h⟩,
       fun ⟨_, h⟩ => ⟨_, .spawnVal h⟩⟩
  | newArena sto i =>
    exact exactlyOne_of_guarded (hna sto i)
      ⟨fun ⟨_, h⟩ => by cases h with | newArena h => exact ⟨_, h⟩,
       fun ⟨_, h⟩ => ⟨_, .newArena h⟩⟩
  | issue i region dst =>
    obtain ⟨e1, e2, e3, -⟩ := issueStepC_excl (k := ks.toK) (s := s) (ar := ar) (c := c)
      (i := i) (region := region) (dst := dst)
    exact exactlyOne_of_outcome (R := IssueStepC ks.toK s ar c i region dst) (his i region dst)
      ⟨fun ⟨_, h⟩ => by cases h with | issue h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .issue h⟩⟩
      Iff.rfl Iff.rfl e1 e2 e3
  | reset i =>
    obtain ⟨e1, e2, -⟩ := resetStepC_excl (s := s) (ar := ar) (c := c) (i := i)
    exact exactlyOne_of_outcome (R := ResetStepC s ar c i) (F := False) (hrs i)
      ⟨fun ⟨_, h⟩ => by cases h with | reset h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .reset h⟩⟩
      ⟨False.elim, e2⟩ Iff.rfl e1 (fun _ _ => e2) (fun _ => e2)
  | readShared a l ord =>
    exact exactlyOne_of_guarded (hrd a l ord)
      ⟨fun ⟨_, h⟩ => by cases h with | readShared h => exact ⟨_, h⟩,
       fun ⟨_, h⟩ => by
        have e := readShared_ok_eq h
        subst e
        exact ⟨_, .readShared h⟩⟩
  | writeShared a region ord kind =>
    exact exactlyOne_of_guarded (hws a region ord kind)
      ⟨fun ⟨_, h⟩ => by cases h with | writeShared h => exact ⟨_, h⟩,
       fun ⟨_, h⟩ => ⟨_, .writeShared h⟩⟩
  | cas a l succ fail =>
    obtain ⟨e1, e2, -⟩ := casStep_excl (ks := ks) (s := s) (c := c) (a := a) (l := l)
      (succ := succ) (fail := fail) (br := o)
    exact exactlyOne_of_outcome (R := CasStep ks s c a l succ fail o) (F := False)
      (hcas a l succ fail o)
      ⟨fun ⟨_, h⟩ => by cases h with | cas h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .cas h⟩⟩
      ⟨False.elim, e2⟩ Iff.rfl e1 (fun _ _ => e2) (fun _ => e2)

/-- B1.2.4 on the reference machine: the class `reject` of a request does not depend on the
observation supplied to its step: the observed value of a `readShared` is not read by its
preconditions (C37), and the two branches of a compare-and-exchange are rejected together
(`casStep_reject_branch`, C39). Fragment: every state, every registry. -/
theorem refReject_obs {ks : KShared} {L : MutexLayout} {r : RefReq} {c : Nat} (o o' : RefObs r)
    {st : RefState} (h : refReject ks L r c o st) : refReject ks L r c o' st := by
  cases r with
  | cas a l succ fail => exact casStep_reject_branch o o' h
  | _ => exact h

/-! ## The successful step is functional (B1.1.7) -/

/-- B1.1.7 on the reference machine: at a fixed label, hence at a fixed requesting context and a
fixed observation (C37, C39), a successful step has one resulting state; fresh identities are
determined by the state (C4; Spec 1 §42). Fragment: every state, every registry. -/
theorem lstep_det {ks : KShared} {L : MutexLayout} {lbl : Label} {st st₁ st₂ : RefState}
    (h₁ : LStep ks L lbl st st₁) (h₂ : LStep ks L lbl st st₂) : st₁ = st₂ := by
  cases h₁ with
  | kernel h₁ => cases h₂ with | kernel h₂ => rw [(opStepC_excl _ _ _ _).2.2.2 _ _ h₁ h₂]
  | spawn h₁ => cases h₂ with | spawn h₂ => rw [guarded_excl.2.2.2 _ _ h₁ h₂]
  | terminate h₁ => cases h₂ with | terminate h₂ => rw [guarded_excl.2.2.2 _ _ h₁ h₂]
  | join h₁ => cases h₂ with | join h₂ => cases h₁; cases h₂; rfl
  | deriveSync h₁ => cases h₂ with | deriveSync h₂ => rw [guarded_excl.2.2.2 _ _ h₁ h₂]
  | newMutex h₁ =>
    cases h₂ with
    | newMutex h₂ => rw [h₁.2, h₂.2]
  | acquire h₁ =>
    cases h₂ with
    | acquire h₂ =>
      obtain ⟨e₁, hi₁, -, -, rfl⟩ := h₁
      obtain ⟨e₂, hi₂, -, -, rfl⟩ := h₂
      rw [hi₁] at hi₂; cases hi₂; rfl
  | unlock h₁ =>
    cases h₂ with
    | unlock h₂ =>
      obtain ⟨e₁, g₁, hi₁, -, hg₁, -, -, -, rfl⟩ := h₁
      obtain ⟨e₂, g₂, hi₂, -, hg₂, -, -, -, rfl⟩ := h₂
      rw [hi₁] at hi₂; cases hi₂
      rw [hg₁] at hg₂; cases hg₂; rfl
  | resetLock h₁ =>
    cases h₂ with
    | resetLock h₂ =>
      obtain ⟨e₁, hi₁, -, -, -, -, rfl⟩ := h₁
      obtain ⟨e₂, hi₂, -, -, -, -, rfl⟩ := h₂
      rw [hi₁] at hi₂; cases hi₂; rfl
  | spawnVal h₁ => cases h₂ with | spawnVal h₂ => rw [guarded_excl.2.2.2 _ _ h₁ h₂]
  | newArena h₁ => cases h₂ with | newArena h₂ => rw [guarded_excl.2.2.2 _ _ h₁ h₂]
  | issue h₁ => cases h₂ with | issue h₂ => rw [issueStepC_excl.2.2.2 _ _ h₁ h₂]
  | reset h₁ => cases h₂ with | reset h₂ => rw [resetStepC_excl.2.2 _ _ h₁ h₂]
  | readShared h₁ => cases h₂ with | readShared h₂ => rfl
  | writeShared h₁ => cases h₂ with | writeShared h₂ => rw [guarded_excl.2.2.2 _ _ h₁ h₂]
  | cas h₁ => cases h₂ with | cas h₂ => rw [casStep_excl.2.2 _ _ h₁ h₂]

/-! ## The instance -/

/-- **The reference instance** of the operation interface (B1.1.5): states `SC × SyncReg ×
ArenaReg`, successful step `LStep ks L`, classes `refFail`, `refReject`, `refNotEnabled`; the
identity of a created context is the one the machine gives it, the length of its context list
(C4). -/
abbrev refInterface (ks : KShared) (L : MutexLayout) : OpInterface where
  State := RefState
  Req := RefReq
  Obs := RefObs
  step r c o st st' := LStep ks L (refLabel r c o) st st'
  fail r c _ st := refFail ks r c st
  reject r c o st := refReject ks L r c o st
  notEnabled r c _ st := refNotEnabled L r c st
  kind := refKind
  exitReq := .kernel .exit
  finishReq := .terminate
  newCtx st := st.1.C.length
  obsVal := refObsVal
  classes := refClasses ks L
  exit_kind := rfl
  finish_kind := rfl

/-- Every request of the reference machine has an observation (C37, C39). -/
def refObs0 : (r : RefReq) → RefObs r
  | .readShared .. => (0 : Nat)
  | .cas .. => CasBranch.failure 0
  | .kernel _ => ()
  | .spawn .. => ()
  | .terminate => ()
  | .join _ => ()
  | .deriveSync _ => ()
  | .newMutex _ => ()
  | .acquire _ => ()
  | .unlock _ => ()
  | .resetLock _ => ()
  | .spawnVal .. => ()
  | .newArena .. => ()
  | .issue .. => ()
  | .reset _ => ()
  | .writeShared .. => ()

/-- The reference instance satisfies the further conditions `OpInterface.Regular`: enabledness
does not read the observation (C8, C16), and `exitFrame` and `terminate` have no `fail` (Spec 1
§58, §73; C7). -/
theorem refInterface_regular (ks : KShared) (L : MutexLayout) : (refInterface ks L).Regular where
  obsInhabited r := ⟨refObs0 r⟩
  notEnabled_obs _ _ _ _ _ h := h
  exit_noFail c _ st h := by
    obtain ⟨_, _, _, e⟩ := opStepC_fail_alloc (k := ks.toK) (op := .exit) (c := c) (s := st.1) h
    cases e
  finish_noFail _ _ _ h := h

/-- Spec 1 §58, §71, §77.4 (B1.3.4): the class `fail` of the reference instance is the `fail` of
`alloc` or of `issue`, and of no other request. -/
theorem refFail_iff {ks : KShared} {r : RefReq} {c : Nat} {st : RefState} :
    refFail ks r c st ↔
      (∃ pr ow ls, r = .kernel (.alloc pr ow ls) ∧
        opStepC ks.toK (.alloc pr ow ls) c st.1 .fail) ∨
      (∃ i region dst, r = .issue i region dst ∧
        IssueStepC ks.toK st.1 st.2.2 c i region dst .fail) := by
  constructor
  · intro h
    cases r with
    | kernel op =>
      obtain ⟨pr, ow, ls, rfl⟩ := opStepC_fail_alloc (k := ks.toK) (c := c) (s := st.1) h
      exact .inl ⟨pr, ow, ls, rfl, h⟩
    | issue i region dst => exact .inr ⟨i, region, dst, rfl, h⟩
    | _ => exact h.elim
  · rintro (⟨pr, ow, ls, rfl, h⟩ | ⟨i, region, dst, rfl, h⟩)
    · exact h
    · exact h

end Ern.ControlFlow
