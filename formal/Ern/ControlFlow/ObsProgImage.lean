import Ern.ControlFlow.ProgImage
import Ern.ControlFlow.ObsImage

/-!
# The image of the programs of the raw instance in the typed instance

Exploratory formalization of the design text of the evaluation model, sections B1.1.9, B1.4.7 and
B1.8 (P35, P36). The design text is not normative; the frozen specifications prevail.

The raw instance `obsInterface ks L (rawK K) T D` and the typed instance `obsInterface ks L K T D`
index two types of programs. `typedMap` transports the programs of the first to the second; the
requests and the states are the same, the observations are related by `TypedRel`.

* `OObs.raw`, `typed_raw`, `oclasses_raw`: an observation of the typed instance is an observation
  of the raw instance, with the same classes.
* `typed_sim`: the conditions of `IfaceMap.Sim` hold, for every realization parameters.
* `opreExec_typed`: a pre-execution of the raw instance whose operation steps have typed
  observations is the image of a pre-execution of the typed instance, for the image of the
  program. Every construct of `Prog` is covered.
* `pending_typed`: the pending requests are the same; the classes `reject` and "legal and not
  enabled" of a pending request pass to the image with no premise, and come back from it when the
  observation domain of the request is inhabited.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## A typed observation is a raw observation (B1.4.7; B1.8, P35) -/

/-- The `Atomic` components of a typed observation, as components of the raw domain. -/
def EObs.raw (r : EReq) (o : EObs ks K r) : EObs ks (rawK K) r := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact fun l hl hat => ⟨(o l hl hat).1, trivial⟩
    | _ => exact ()
  | readShared a l ord => exact ⟨o.1, trivial⟩
  | rmw a l ord f => exact ⟨o.1, trivial⟩
  | cas a l su fa e rep => exact ⟨o.1, trivial, o.2.2.1, o.2.2.2⟩
  | _ => exact ()

/-- The `Synchronized` components of a typed observation, as components of the raw domain. -/
def SyncObs.raw (r : EReq) (o : SyncObs ks K r) : SyncObs ks (rawK K) r := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact fun l hl hs => ⟨(o l hl hs).1, trivial⟩
    | _ => exact ()
  | _ => exact ()

/-- An observation of the typed instance, as an observation of the raw instance (B1.4.7). -/
def OObs.raw (r : EReq) (o : OObs ks K r) : OObs ks (rawK K) r :=
  (EObs.raw r o.1, SyncObs.raw r o.2)

/-- The raw observation has the same components. -/
theorem obsAtO_raw {r : EReq} {o : OObs ks K r} (l : Nat) :
    r.obsAtO (OObs.raw r o) l = r.obsAtO o l := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- B1.4.7: an `Atomic` component of an observation of the typed instance is valid. -/
theorem obsAt_valid {r : EReq} {o : EObs ks K r} {l v : Nat} (h : r.obsAt o l = some v) :
    K.Valid (K.tyOf l) v := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      simp only [EReq.obsAt] at h
      split at h
      · next hc => cases h; exact (o l hc.1 hc.2).2
      · cases h
    | _ => cases h
  | readShared a l' ord =>
    simp only [EReq.obsAt] at h
    split at h
    · next e => cases h; subst e; exact o.2
    · cases h
  | rmw a l' ord f =>
    simp only [EReq.obsAt] at h
    split at h
    · next e => cases h; subst e; exact o.2
    · cases h
  | cas a l' su fa e rep =>
    simp only [EReq.obsAt] at h
    split at h
    · next e => cases h; subst e; exact o.2.1
    · cases h
  | _ => cases h

/-- B1.4.7: a `Synchronized` component of an observation of the typed instance is valid. -/
theorem syncAt_valid {r : EReq} {o : SyncObs ks K r} {l v : Nat} (h : r.syncAt o l = some v) :
    K.Valid (K.tyOf l) v := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      simp only [EReq.syncAt] at h
      split at h
      · next hc => cases h; exact (o l hc.1 hc.2).2
      · cases h
    | _ => cases h
  | _ => cases h

/-- **B1.4.7**: every component of an observation of the typed instance is valid for the
contract. -/
theorem obsAtO_valid {r : EReq} {o : OObs ks K r} {l v : Nat} (h : r.obsAtO o l = some v) :
    K.Valid (K.tyOf l) v := by
  unfold EReq.obsAtO at h
  cases ha : r.obsAt o.1 l with
  | some w =>
    rw [ha] at h
    cases h
    exact obsAt_valid ha
  | none =>
    rw [ha] at h
    exact syncAt_valid h

/-- The components of the raw image of a typed observation are valid. -/
theorem raw_valid {r : EReq} (o : OObs ks K r) :
    ∀ l v, r.obsAtO (OObs.raw r o) l = some v → K.Valid (K.tyOf l) v :=
  fun l v h => obsAtO_valid (o := o) (by rw [← obsAtO_raw]; exact h)

/-- The typed observation of the raw image of a typed observation is that observation. -/
theorem typed_raw {r : EReq} (o : OObs ks K r) : OObs.typed r (OObs.raw r o) (raw_valid o) = o := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- **B1.4.7; B1.2.4**: an observation of the typed instance and its raw image have the same
four classes, with the same request, context and state. -/
theorem oclasses_raw {r : EReq} {c : Nat} (o : OObs ks K r) {st : EState} :
    ((∃ st', (obsInterface ks L (rawK K) T D).step r c (OObs.raw r o) st st') ↔
      ∃ st', (obsInterface ks L K T D).step r c o st st') ∧
    ((obsInterface ks L (rawK K) T D).fail r c (OObs.raw r o) st ↔
      (obsInterface ks L K T D).fail r c o st) ∧
    ((obsInterface ks L (rawK K) T D).reject r c (OObs.raw r o) st ↔
      (obsInterface ks L K T D).reject r c o st) ∧
    ((obsInterface ks L (rawK K) T D).notEnabled r c (OObs.raw r o) st ↔
      (obsInterface ks L K T D).notEnabled r c o st) := by
  have h := oclasses_typed (L := L) (T := T) (D := D) (c := c) (st := st) (raw_valid o)
  rwa [typed_raw] at h

/-! ## The transport (B1.8, P36) -/

/-- The map of the raw interface to the typed interface (B1.8, P36): the requests and the states
are the same. -/
def typedMap (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : IfaceMap (obsInterface ks L (rawK K) T D) (obsInterface ks L K T D) where
  req r := r
  st s := s
  kind _ := rfl
  exit := rfl
  finish := rfl
  newCtx _ := rfl

/-- The realization parameters of the typed instance that are those of the raw instance
(B1.3.5): they are functions of the request, the context and the state. -/
def RealParams.typed (P : RealParams (obsInterface ks L (rawK K) T D)) :
    RealParams (obsInterface ks L K T D) :=
  ⟨P.fallible, P.avail, P.fallible_kind⟩

/-- The relation between an observation of the raw instance and one of the typed instance
(B1.4.7): the components of the first are valid and the second is its typed observation. -/
def TypedRel (ks : KShared) (K : TyContract) (r : EReq) (o : OObs ks (rawK K) r)
    (o' : OObs ks K r) : Prop :=
  ∃ h, o' = OObs.typed r o h

/-- The result of a step is the same under the typed observation (B1.4.1.3). -/
theorem resultOfO_typed {r : EReq} {o : OObs ks (rawK K) r}
    {h : ∀ l v, r.obsAtO o l = some v → K.Valid (K.tyOf l) v} (s : RefState) (V : VStore) :
    resultOfO ks K r (OObs.typed r o h) s V = resultOfO ks (rawK K) r o s V := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-- **B1.8, P36**: the raw instance and the typed instance satisfy the conditions under which a
step has an image, for every realization parameters of the raw instance and their transport, and
for the result functions of the two instances. -/
theorem typed_sim (P : RealParams (obsInterface ks L (rawK K) T D)) :
    (typedMap ks L K T D).Sim P P.typed (obsResult ks L (rawK K) T D) (obsResult ks L K T D)
      (TypedRel ks K) where
  step := by
    rintro r c o o' s s' ⟨h, rfl⟩ hst
    exact (obsStep_typed h).1 hst
  avail := id
  fail := by
    rintro r c o o' s ⟨h, rfl⟩ hf
    exact (oreal_typed (P := P) (P' := P.typed) Iff.rfl Iff.rfl h).2.1 hf
  result := by
    rintro r c o o' s s' ⟨h, rfl⟩ -
    exact resultOfO_typed s.1 s.2

/-! ## Valid observations (B1.8, P35) -/

/-- The observation of a step is valid for `K` (B1.8, P35): every component of the observation
of an operation step or of a failure step is valid. A control step has no observation. -/
def ValidLabel (K : TyContract) : StepLabel (obsInterface ks L (rawK K) T D) → Prop
  | .ctl _ => True
  | .op _ r o _ => ∀ l v, EReq.obsAtO (ks := ks) (K := rawK K) r o l = some v → K.Valid (K.tyOf l) v
  | .fail _ r o => ∀ l v, EReq.obsAtO (ks := ks) (K := rawK K) r o l = some v → K.Valid (K.tyOf l) v

/-- A label has an image exactly when its observation is valid. -/
theorem labelImage_iff (l : StepLabel (obsInterface ks L (rawK K) T D)) :
    (∃ l', LabelImage (typedMap ks L K T D) (TypedRel ks K) l l') ↔ ValidLabel K l := by
  constructor
  · rintro ⟨l', h⟩
    cases h with
    | ctl c => trivial
    | op w hr => exact hr.1
    | fail hr => exact hr.1
  · intro h
    cases l with
    | ctl c => exact ⟨_, .ctl c⟩
    | op c r o w => exact ⟨.op c r (OObs.typed r o h) w, .op w ⟨h, rfl⟩⟩
    | fail c r o => exact ⟨.fail c r (OObs.typed r o h), .fail ⟨h, rfl⟩⟩

/-- **B1.3.4**: a request of class `fail` in the control layer observes no component: the `fail`
of the interface is that of `alloc` or of `issue` (`refFail_iff`), and a realization-fallible
request is an entry or a creation (B1.3.5). Fragment: every contract, every parameters. -/
theorem ofail_noObs {K' : TyContract} {P : RealParams (obsInterface ks L K' T D)} {r : EReq}
    {c : Nat} {o : OObs ks K' r} {st : EState} (h : P.Fail r c o st) (l : Nat) :
    r.obsAtO o l = none := by
  have hk : eKind r = .plain → ¬ ((∃ st', (obsInterface ks L K' T D).step r c o st st') ∧
      P.fallible r ∧ ¬ P.avail r c st) := fun hk hc => by
    rcases P.fallible_kind r hc.2.1 with hk' | hk' <;>
      exact absurd (hk.symm.trans hk') (by decide)
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      rcases h with hf | hf
      · rcases refFail_iff.1 hf.2 with ⟨_, _, _, he, _⟩ | ⟨_, _, _, he, _⟩ <;> cases he
      · exact absurd hf (hk rfl)
    | _ => rfl
  | readShared a l' ord =>
    rcases h with hf | hf
    · exact hf.2.elim
    · exact absurd hf (hk rfl)
  | rmw a l' ord f =>
    rcases h with hf | hf
    · exact hf.2.elim
    · exact absurd hf (hk rfl)
  | cas a l' su fa e rep =>
    rcases h with hf | hf
    · exact hf.2.elim
    · exact absurd hf (hk rfl)
  | _ => rfl

/-- **B1.8, P35**: in a run of the raw instance, the observations of the steps are valid as soon
as those of the operation steps are (`TypedObs`): a failure step observes no component. -/
theorem validLabels_of_typedObs {P : RealParams (obsInterface ks L (rawK K) T D)}
    {R : ResultFn (obsInterface ks L (rawK K) T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L (rawK K) T D)}
    {tr : List (StepLabel (obsInterface ks L (rawK K) T D) ×
      Config (obsInterface ks L (rawK K) T D))}
    (h : ERun P R pol cfg tr cfg') (hv : TypedObs K (obsRecs cfg.st tr)) :
    ∀ x ∈ tr, ValidLabel K x.1 := by
  induction h with
  | nil => intro x hx; cases hx
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    cases l with
    | ctl c =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · trivial
      · exact ih hv x hx
    | op c r o w =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hv ⟨c, r, o, cfg.st, cfg₁.st⟩ List.mem_cons_self
      · exact ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)) x hx
    | fail c r o =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hst.2 with
        | fail _ _ hf _ =>
          intro l v hlv
          rw [ofail_noObs hf l] at hlv
          cases hlv
      · exact ih hv x hx

/-! ## The image of a pre-execution (B1.8, P35, P36; B1.1.9) -/

/-- **B1.8, P36; B1.1.9**: a pre-execution of the raw instance whose observations are valid is
the image of a pre-execution of the typed instance, for the image of the program: the same
schedule and kinds of steps, the same requests, the typed observations, the same results bound
(the environments of the image are those of the configuration), the images of the continuations.
Prefixes and configurations with a pending request are included. Fragment: every construct of
`Prog`, every realization parameters, policy, contracts and deferred effect. No inhabitation of
the contract enters: the typed observation of a step is built from the valid raw one. -/
theorem opreExec_typed {P : RealParams (obsInterface ks L (rawK K) T D)} {pol : TrapPolicy}
    {statics : Statics} {V₀ : VStore} {p : Prog (obsInterface ks L (rawK K) T D)}
    {tr : List (StepLabel (obsInterface ks L (rawK K) T D) ×
      Config (obsInterface ks L (rawK K) T D))}
    {cfg : Config (obsInterface ks L (rawK K) T D)}
    (h : OPreExec P (obsResult ks L (rawK K) T D) pol statics V₀ p tr cfg)
    (hv : ∀ x ∈ tr, ValidLabel K x.1) :
    ∃ tr', OPreExec P.typed (obsResult ks L K T D) pol statics V₀
        (p.image (typedMap ks L K T D)) tr' (cfg.image (typedMap ks L K T D)) ∧
      TraceImage (typedMap ks L K T D) (TypedRel ks K) tr tr' :=
  erun_image (typed_sim P) h fun x hx => (labelImage_iff x.1).2 (hv x hx)

/-- **B1.8, P35, P36**: the same for a pre-execution whose operation steps have typed
observations (`TypedObs`). -/
theorem opreExec_typed_of_typedObs {P : RealParams (obsInterface ks L (rawK K) T D)}
    {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
    {p : Prog (obsInterface ks L (rawK K) T D)}
    {tr : List (StepLabel (obsInterface ks L (rawK K) T D) ×
      Config (obsInterface ks L (rawK K) T D))}
    {cfg : Config (obsInterface ks L (rawK K) T D)}
    (h : OPreExec P (obsResult ks L (rawK K) T D) pol statics V₀ p tr cfg)
    (hv : TypedObs K (obsRecs (obsInit ks L (rawK K) T D statics V₀ p).st tr)) :
    ∃ tr', OPreExec P.typed (obsResult ks L K T D) pol statics V₀
        (p.image (typedMap ks L K T D)) tr' (cfg.image (typedMap ks L K T D)) ∧
      TraceImage (typedMap ks L K T D) (TypedRel ks K) tr tr' :=
  opreExec_typed h (validLabels_of_typedObs h hv)

/-! ## Pending requests (B1.2.5, B1.3.1; B1.8, P36) -/

/-- **B1.8, P36; B1.2.5, B1.3.1**: the pending requests of a configuration of the raw instance
and of its image.

* The pending requests are the same, and so are the finished and the trapped contexts.
* A pending request of class `reject`, or legal and not enabled, for every raw observation is so
  for every typed observation: a typed observation is a raw one (`OObs.raw`). No premise.
* The converse needs the observation domain of the pending request to be inhabited in the typed
  instance (`EReq.WFO`), and uses that the class does not depend on the observation
  (`oclass_obs`). Without the inhabitation the two classes of the typed instance hold vacuously
  for the request. -/
theorem pending_typed (cfg : Config (obsInterface ks L (rawK K) T D)) (c : Nat) :
    (∀ r, (cfg.image (typedMap ks L K T D)).Fronts c r ↔ cfg.Fronts c r) ∧
    ((cfg.image (typedMap ks L K T D)).Finished c ↔ cfg.Finished c) ∧
    ((cfg.image (typedMap ks L K T D)).Trapped c ↔ cfg.Trapped c) ∧
    (cfg.PendingReject c → (cfg.image (typedMap ks L K T D)).PendingReject c) ∧
    (cfg.LegalWait c → (cfg.image (typedMap ks L K T D)).LegalWait c) ∧
    ((∀ r, cfg.Fronts c r → r.WFO ks K) →
      ((cfg.image (typedMap ks L K T D)).PendingReject c → cfg.PendingReject c) ∧
      ((cfg.image (typedMap ks L K T D)).LegalWait c → cfg.LegalWait c)) := by
  refine ⟨fun r => ⟨fun h => ?_, fun h => fronts_image h⟩, finished_image, trapped_image,
    pendingReject_image fun r hr o' => (oclasses_raw o').2.2.1.1 (hr (OObs.raw r o')),
    legalWait_image fun r hr o' => (oclasses_raw o').2.2.2.1 (hr (OObs.raw r o')),
    fun hwf => ⟨pendingReject_of_image fun r hf hr o => ?_,
      legalWait_of_image fun r hf hr o => ?_⟩⟩
  · obtain ⟨r₀, rfl, hf⟩ := fronts_of_image h
    exact hf
  · obtain ⟨o'⟩ := (wfO_iff_obs r).1 (hwf r hf)
    exact (oclass_obs r c (OObs.raw r o') o cfg.st).2.2.1 ((oclasses_raw o').2.2.1.2 (hr o'))
  · obtain ⟨o'⟩ := (wfO_iff_obs r).1 (hwf r hf)
    exact (oclass_obs r c (OObs.raw r o') o cfg.st).2.2.2 ((oclasses_raw o').2.2.2.2 (hr o'))

end Ern.ControlFlow
