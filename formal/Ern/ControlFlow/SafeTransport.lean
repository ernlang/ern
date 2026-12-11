import Ern.ControlFlow.AcceptSafe
import Ern.ControlFlow.SafeCompose
import Ern.ControlFlow.ObsProgImage

/-!
# From an accepted configuration to the safe instance

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37),
section B1.7 (P31, P33) and section B1.4.1.2. The design text is not normative; the frozen
specifications prevail.

* `safeMap`, `RealParams.safe`, `safeLabel`, `safeTrace`: the instance with observed leaves and
  the safe instance have the same requests, states and observations; a trace of the first is
  read as a trace of the second.
* `estep_safe`: a step of the instance whose inherited transition satisfies `SafeRestr` is a
  step of the safe instance.
* `EndsSafe`: the named premise on the context ends, which the judgment does not derive.
* `live_front`, `live_transport`, `accepted_transport`: from an accepted configuration, every
  run of the instance is a run of the safe instance, with the same labels, and its operation
  steps satisfy the hypothesis of composition. No restriction is supposed of the steps of the
  bodies: a step that `SafeRestr` refuses would be of class `reject` in the safe instance.
* `pending_safe`, `accepted_pending`, `accepted_safe_sound`: the pending requests of the two
  configurations.
* `raw_accepted_transport`: the same from a run of the raw instance with valid observations.
* `erun_split`, `obsRecs_append`, `accepted_safeSteps`, `accepted_safeConcurrentTrace`: on an
  execution that reaches an accepted configuration after a prefix whose steps satisfy the
  hypothesis of composition, the composition gives `SafeConcurrentTrace` under its nine named
  premises.

Nothing here uses the coherence of the logical store or the renaming of identities.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## A context of a configuration whose contexts are inside accepted bodies (B1.7, P31) -/

section Front

variable {I : OpInterface} {Ob : Type} {Js : Nat → Judgment I Ob} {R : ResultFn I} {rdy : Prop}
  {S : Nat → Prop} {k₀ : Nat → List (Kont I)} {Posts : Nat → APred I}

/-- The request a context is in front of, in a configuration whose contexts are trapped, inside
their accepted bodies or ended (B1.7, P31, P33): either it is of kind `plain` and, when the
judgment asks for `Ready`, of class `reject` for no admissible observation; or it is the context
end, which the judgment does not derive. -/
theorem live_front {cfg : Config I} (hl : Live Js R rdy S k₀ Posts cfg) {c : Nat}
    {th : Thread I} {r : I.Req} {hd : Option (Handler I)} (hth : cfg.thr c = some th)
    (hh : th.head = .req r hd) :
    (I.kind r = .plain ∧ (rdy → ∀ o, (Js c).dom r o cfg.st → ¬ I.reject r c o cfg.st)) ∨
      r = I.finishReq := by
  rcases (hl c th hth).2 with htr | hin | ⟨env, rfl | rfl⟩
  · exact absurd (head_trapped_iff.2 htr) (by rw [hh]; exact fun h => by cases h)
  · exact .inl ⟨(hin.front hh).2.1, fun hr => ((hin.front hh).2.2 hr).2⟩
  · simp only [Thread.head, Bool.false_eq_true, ↓reduceIte, Head.req.injEq] at hh
    exact .inr hh.1.symm
  · simp [Thread.head] at hh

end Front

section Transport

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The two instances (B1.4.1.2; B1.8, P36) -/

/-- The map of the instance with observed leaves to the safe instance (B1.4.1.2; B1.8, P36):
the requests and the states are the same. -/
def safeMap (pm : ProviderMeta) (ks : KShared) [DecidablePred ks.toK.SharedMutable]
    (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV) :
    IfaceMap (obsInterface ks L K T D) (safeInterface pm ks L K T D) where
  req r := r
  st s := s
  kind _ := rfl
  exit := rfl
  finish := rfl
  newCtx _ := rfl

/-- The realization parameters of the safe instance that are those of the instance (B1.3.5):
they are functions of the request, the context and the state. -/
def RealParams.safe (pm : ProviderMeta) (P : RealParams (obsInterface ks L K T D)) :
    RealParams (safeInterface pm ks L K T D) :=
  ⟨P.fallible, P.avail, P.fallible_kind⟩

/-- The label of the safe instance of a label of the instance: the same step, request,
observation and written value. -/
def safeLabel (pm : ProviderMeta) :
    StepLabel (obsInterface ks L K T D) → StepLabel (safeInterface pm ks L K T D)
  | .ctl c => .ctl c
  | .op c r o w => .op c r o w
  | .fail c r o => .fail c r o

/-- The trace of the safe instance of a trace of the instance: the same labels and the images
of the configurations. -/
def safeTrace (pm : ProviderMeta)
    (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))) :
    List (StepLabel (safeInterface pm ks L K T D) × Config (safeInterface pm ks L K T D)) :=
  tr.map fun x => (safeLabel pm x.1, x.2.image (safeMap pm ks L K T D))

/-- **B1.4.1.2; B1.8, P36**: a step of the instance is a step of the safe instance between the
images of the configurations, with the same label, when the inherited transition of an
operation step satisfies `SafeRestr` and a failure step is a failure of the safe instance. -/
theorem estep_safe {P : RealParams (obsInterface ks L K T D)}
    {cfg cfg' : Config (obsInterface ks L K T D)} {l : StepLabel (obsInterface ks L K T D)}
    (h : EStep P (obsResult ks L K T D) cfg l cfg')
    (hs : ∀ (c : Nat) (r : EReq) (o : OObs ks K r) (w : Nat), l = .op c r o w →
      SafeRestr pm ks L cfg.st.1 (eLabel r c o.1) cfg'.st.1)
    (hf : ∀ (c : Nat) (r : EReq) (o : OObs ks K r), l = .fail c r o →
      (RealParams.safe pm P).Fail r c o cfg.st) :
    EStep (RealParams.safe pm P) (safeResult pm ks L K T D)
      (cfg.image (safeMap pm ks L K T D)) (safeLabel pm l)
      (cfg'.image (safeMap pm ks L K T D)) := by
  cases h with
  | @ctl _ c th hth hh hc =>
    refine .ctl (cfg := cfg.image (safeMap pm ks L K T D))
      (th := th.image (safeMap pm ks L K T D)) (by rw [thr_image, hth]; rfl)
      (by rw [head_image, hh]; rfl) ?_
    rw [hc, ← setThr_image, ctlStep_image]
  | @op _ c th r h o st' w hth hh hst hav hw hc =>
    have hr : SafeRestr pm ks L cfg.st.1 (eLabel r c o.1) st'.1 := by
      have h' := hs c r o w rfl
      rw [hc] at h'
      exact h'
    have hstS : SafeObsStep pm ks L K T D r c o cfg.st st' := ⟨hst, hr⟩
    refine .op (cfg := cfg.image (safeMap pm ks L K T D))
      (th := th.image (safeMap pm ks L K T D))
      (h := h.map (Handler.image (safeMap pm ks L K T D))) (st' := st')
      (by rw [thr_image, hth]; rfl) (by rw [head_image, hh]; rfl) hstS hav
      (by rw [wval_image, hw]) ?_
    rw [hc, ← afterRes_image]
    rfl
  | @fail _ c th r h o hth hh hfl hc =>
    refine .fail (cfg := cfg.image (safeMap pm ks L K T D))
      (th := th.image (safeMap pm ks L K T D)) (h := h.image (safeMap pm ks L K T D))
      (by rw [thr_image, hth]; rfl) (by rw [head_image, hh]; rfl) (hf c r o rfl) ?_
    rw [hc, ← setThr_image, failStep_image]

/-! ## The context ends (B1.2.1; C22) -/

/-- **Named premise: the context ends satisfy the restrictions of the safe instance**
(B1.4.1.2; C22). The inherited transition of each context end of the list satisfies
`SafeRestr`. The acceptance judgment derives no context end (B1.7, P31): for these steps the
restrictions are supposed, not deduced. -/
def EndsSafe (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) {K : TyContract}
    (steps : List (ObsRec ks K)) : Prop :=
  ∀ x ∈ steps, x.req = .terminate →
    SafeRestr pm ks L x.pre.1 (eLabel x.req x.ctx x.obs.1) x.post.1

/-! ## The first deviation (B1.8, P36; B1.7, P33) -/

variable {Ob : Type} {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop}
  {S : Nat → Prop} {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))}
  {Posts : Nat → APred (safeInterface pm ks L K T D)}

/-- **A run of the instance from a configuration whose contexts are inside accepted bodies is a
run of the safe instance** (B1.8, P36; B1.7, P31, P33; B1.4.1.2). The judgment asks for `Ready`,
the observations of the run are admissible and its context ends satisfy `EndsSafe`. By induction
on the run: the contexts of the image of each configuration are trapped, inside their bodies or
ended; a step of a context inside its body whose inherited transition `SafeRestr` refuses would
be of class `reject` in the safe instance for an admissible observation, which `Ready`
excludes. Hence the run is a run of the safe instance with the same labels, and its operation
steps satisfy the hypothesis of composition. Nothing is supposed of the steps of the bodies. -/
theorem live_transport (hr : rdy) (hk : ∀ c, k₀ c = [] ∨ k₀ c = [.finish])
    (hcompat : ∀ c d, S c → S d → d ≠ c → ∀ s s', (Js d).guar s s' → (Js c).rely s s')
    (hends : ∀ c d, S c → S d → d ≠ c →
      ∀ (o : (safeInterface pm ks L K T D).Obs (safeInterface pm ks L K T D).finishReq) s s',
      (safeInterface pm ks L K T D).step (safeInterface pm ks L K T D).finishReq d o s s' →
        (Js c).rely s s')
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg') :
    Live Js (safeResult pm ks L K T D) rdy S k₀ Posts (cfg.image (safeMap pm ks L K T D)) →
    DomHyp Js cfg.st (safeTrace pm tr) → EndsSafe pm ks L (obsRecs cfg.st tr) →
    ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol
        (cfg.image (safeMap pm ks L K T D)) (safeTrace pm tr)
        (cfg'.image (safeMap pm ks L K T D)) ∧
      SafeSteps pm ks L (obsRecs cfg.st tr) ∧
      Live Js (safeResult pm ks L K T D) rdy S k₀ Posts
        (cfg'.image (safeMap pm ks L K T D)) := by
  induction hrun with
  | nil => exact fun hl _ _ => ⟨.nil, fun _ hx => (by cases hx), hl⟩
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    intro hl hdom hend
    -- the request of the stepping context, in the image of the configuration
    have hfront : ∀ {c : Nat} {th : Thread (obsInterface ks L K T D)} {r : EReq}
        {hd : Option (Handler (obsInterface ks L K T D))}, cfg.thr c = some th →
        th.head = .req r hd →
        (eKind r = .plain ∧ ∀ o : OObs ks K r, (Js c).dom r o cfg.st →
          ¬ SafeReject pm ks L K T D r c o cfg.st) ∨ r = .terminate := by
      intro c th r hd hth hh
      have h := live_front hl (c := c) (th := th.image (safeMap pm ks L K T D)) (r := r)
        (hd := hd.map (Handler.image _)) (by rw [thr_image, hth]; rfl)
        (by rw [head_image, hh]; rfl)
      rcases h with ⟨hkd, hn⟩ | h
      · exact .inl ⟨hkd, hn hr⟩
      · exact .inr h
    have hs : ∀ (c : Nat) (r : EReq) (o : OObs ks K r) (w : Nat), l = .op c r o w →
        SafeRestr pm ks L cfg.st.1 (eLabel r c o.1) cfg₁.st.1 := by
      intro c r o w e
      subst e
      have hst' := hst.2
      cases hst' with
      | @op _ _ th _ h _ st' _ hth hh hstep hav hw hc =>
        rw [hc]
        rcases hfront hth hh with ⟨hkd, hn⟩ | hfin
        · exact Decidable.byContradiction fun hno =>
            hn o (hdom.1 c r o w rfl hkd) (.inr ⟨st', hstep, hno⟩)
        · exact hend ⟨c, r, o, cfg.st, st'⟩ (by rw [hc]; exact List.mem_cons_self) hfin
    have hf : ∀ (c : Nat) (r : EReq) (o : OObs ks K r), l = .fail c r o →
        (RealParams.safe pm P).Fail r c o cfg.st := by
      intro c r o e
      subst e
      have hst' := hst.2
      cases hst' with
      | @fail _ _ th _ h _ hth hh hfl hc =>
        rcases hfl with hfl | ⟨-, hfa, -⟩
        · exact .inl hfl
        · have hkd : eKind r = .enter ∨ eKind r = .create := P.fallible_kind r hfa
          rcases hfront hth hh with ⟨hp, -⟩ | hfin
          · rw [hp] at hkd
            rcases hkd with h | h <;> cases h
          · subst hfin
            rcases hkd with h | h <;> cases h
    have hstS := estep_safe hst.2 hs hf
    have hl₁ := live_step hk hcompat hends hl hstS (fun d r o w e hkd => by
      cases l with
      | op c' r' o' w' =>
        cases e
        exact hdom.1 d r o w rfl hkd
      | ctl _ => cases e
      | fail _ _ _ => cases e)
    have hend₁ : EndsSafe pm ks L (obsRecs cfg₁.st tr) := by
      intro x hx
      cases l with
      | op c r o w => exact hend x (List.mem_cons_of_mem _ hx)
      | ctl c => exact hend x hx
      | fail c r o => exact hend x hx
    obtain ⟨hrunS, hsafe, hlive⟩ := ih hl₁ hdom.2 hend₁
    refine ⟨.cons ⟨fun hh => hst.1 ((halts_image _ pol cfg).1 hh), hstS⟩ hrunS, ?_, hlive⟩
    cases l with
    | op c r o w =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hs c r o w rfl
      · exact hsafe x hx
    | ctl c => exact hsafe
    | fail c r o => exact hsafe

/-- **From an accepted configuration, a run of the instance is a run of the safe instance**
(B1.8, P36; B1.7, P31, P33). The image of the configuration is accepted with `Ready`; the
observations of the run are admissible; its context ends satisfy `EndsSafe`. Then the run is a
run of the safe instance with the same labels; its operation steps satisfy the hypothesis of
composition; and no context of the last configuration is in front of a request of class
`reject` for every observation of the safe instance, except possibly a context that has
completed its body and is in front of its context end. -/
theorem accepted_transport {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
      (cfg.image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hdom : DomHyp Js cfg.st (safeTrace pm tr)) (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol
        (cfg.image (safeMap pm ks L K T D)) (safeTrace pm tr)
        (cfg'.image (safeMap pm ks L K T D)) ∧
      SafeSteps pm ks L (obsRecs cfg.st tr) ∧
      ∀ c, (cfg'.image (safeMap pm ks L K T D)).PendingReject c →
        ∃ th, (cfg'.image (safeMap pm ks L K T D)).thr c = some th ∧ Ended th := by
  have hl : Live Js (safeResult pm ks L K T D) rdy S k₀ Posts
      (cfg.image (safeMap pm ks L K T D)) :=
    accepted_live (P := RealParams.safe pm P) (pol := pol) hacc .nil trivial
  obtain ⟨hrunS, hsafe, -⟩ := live_transport hr hacc.cont hacc.compat hacc.ends hrun hl hdom hend
  exact ⟨hrunS, hsafe, fun c hrej => accepted_sound hr hacc hrunS hdom c hrej⟩

/-! ## Pending requests (B1.2.5, B1.3.1; B1.4.1.2) -/

/-- **B1.4.1.2; B1.2.5, B1.3.1**: the pending requests of a configuration of the instance and
of its image in the safe instance. The pending requests are the same, and so are the finished
and the trapped contexts and the legal waits. A pending request of class `reject` in the
instance is of class `reject` in the safe instance; the converse does not hold: the class
`reject` of the safe instance also contains the requests that `SafeRestr` refuses. -/
theorem pending_safe (cfg : Config (obsInterface ks L K T D)) (c : Nat) :
    (∀ r, (cfg.image (safeMap pm ks L K T D)).Fronts c r ↔ cfg.Fronts c r) ∧
    ((cfg.image (safeMap pm ks L K T D)).Finished c ↔ cfg.Finished c) ∧
    ((cfg.image (safeMap pm ks L K T D)).Trapped c ↔ cfg.Trapped c) ∧
    (cfg.PendingReject c → (cfg.image (safeMap pm ks L K T D)).PendingReject c) ∧
    ((cfg.image (safeMap pm ks L K T D)).LegalWait c ↔ cfg.LegalWait c) := by
  refine ⟨fun r => ⟨fun h => ?_, fun h => fronts_image h⟩, finished_image, trapped_image,
    pendingReject_image fun r hr o' => .inl (hr o'),
    ⟨legalWait_of_image fun r _ hr o => hr o, legalWait_image fun r hr o' => hr o'⟩⟩
  obtain ⟨r₀, rfl, hf⟩ := fronts_of_image h
  exact hf

/-- **The pending requests at the end of a run from an accepted configuration** (B1.8, P36;
B1.7, P31, P33). Under the hypotheses of `accepted_transport`, a context of the last
configuration of the run of the instance that is in front of a request of class `reject` for
every observation has completed its body and is in front of its context end. -/
theorem accepted_pending {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
      (cfg.image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hdom : DomHyp Js cfg.st (safeTrace pm tr)) (hend : EndsSafe pm ks L (obsRecs cfg.st tr))
    (c : Nat) (hrej : cfg'.PendingReject c) :
    ∃ th, (cfg'.image (safeMap pm ks L K T D)).thr c = some th ∧ Ended th :=
  (accepted_transport hr hacc hrun hdom hend).2.2 c ((pending_safe cfg' c).2.2.2.1 hrej)

/-- **No context of a run of the safe instance from an accepted configuration is in front of a
request of class `reject`** (B1.7, P31, P33; B1.4.1.2): `accepted_sound` on the safe instance.
The exception is a context that has completed its body and is in front of its context end. -/
theorem accepted_safe_sound {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (safeInterface pm ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (safeInterface pm ks L K T D)}
    {tr : List (StepLabel (safeInterface pm ks L K T D) × Config (safeInterface pm ks L K T D))}
    (hacc : Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts cfg)
    (hrun : ERun P (safeResult pm ks L K T D) pol cfg tr cfg') (hdom : DomHyp Js cfg.st tr)
    (c : Nat) (hrej : cfg'.PendingReject c) : ∃ th, cfg'.thr c = some th ∧ Ended th :=
  accepted_sound hr hacc hrun hdom c hrej

/-! ## From the raw instance (B1.8, P35, P36) -/

/-- **From a run of the raw instance whose observations are valid** (B1.8, P35, P36). The run is
the image of a run of the typed instance (`erun_image`, `typed_sim`), which is a run of the safe
instance when the image of the configuration is accepted with `Ready` and the typed run
satisfies the two hypotheses of `accepted_transport`. The validity of the observations of the
raw run is a hypothesis. -/
theorem raw_accepted_transport {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L (rawK K) T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L (rawK K) T D)}
    {tr : List (StepLabel (obsInterface ks L (rawK K) T D) ×
      Config (obsInterface ks L (rawK K) T D))}
    (hacc : Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
      ((cfg.image (typedMap ks L K T D)).image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L (rawK K) T D) pol cfg tr cfg')
    (hv : ∀ x ∈ tr, ValidLabel K x.1)
    (hprem : ∀ tr', TraceImage (typedMap ks L K T D) (TypedRel ks K) tr tr' →
      DomHyp Js cfg.st (safeTrace pm tr') ∧ EndsSafe pm ks L (obsRecs cfg.st tr')) :
    ∃ tr', TraceImage (typedMap ks L K T D) (TypedRel ks K) tr tr' ∧
      ERun (RealParams.safe pm P.typed) (safeResult pm ks L K T D) pol
        ((cfg.image (typedMap ks L K T D)).image (safeMap pm ks L K T D)) (safeTrace pm tr')
        ((cfg'.image (typedMap ks L K T D)).image (safeMap pm ks L K T D)) ∧
      SafeSteps pm ks L (obsRecs cfg.st tr') := by
  obtain ⟨tr', hrun', him⟩ := erun_image (typed_sim P) hrun fun x hx =>
    (labelImage_iff x.1).2 (hv x hx)
  obtain ⟨hd, he⟩ := hprem tr' him
  obtain ⟨h₁, h₂, -⟩ := accepted_transport hr hacc hrun' hd he
  exact ⟨tr', him, h₁, h₂⟩

/-! ## The composition from an accepted configuration (B1.8, P37; C51) -/

/-- A run over a concatenation of traces is a run over the first followed by a run over the
second. -/
theorem erun_split {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} :
    ∀ {tr₁ tr₂ : List (StepLabel I × Config I)} {cfg cfg' : Config I},
      ERun P R pol cfg (tr₁ ++ tr₂) cfg' →
      ∃ m, ERun P R pol cfg tr₁ m ∧ ERun P R pol m tr₂ cfg'
  | [], _, _, _, h => ⟨_, .nil, h⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | cons hs h' =>
      obtain ⟨m, h₁, h₂⟩ := erun_split h'
      exact ⟨m, .cons hs h₁, h₂⟩

omit [DecidablePred ks.toK.SharedMutable] in
/-- The operation steps of a concatenation of traces. -/
theorem obsRecs_append {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg m : Config (obsInterface ks L K T D)}
    {tr₁ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (h : ERun P R pol cfg tr₁ m)
    (tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))) :
    obsRecs cfg.st (tr₁ ++ tr₂) = obsRecs cfg.st tr₁ ++ obsRecs m.st tr₂ := by
  induction h with
  | nil => rfl
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    cases l with
    | op c r o w => simp only [List.cons_append, obsRecs]; rw [ih]
    | ctl c => simp only [List.cons_append, obsRecs]; exact ih
    | fail c r o => simp only [List.cons_append, obsRecs]; exact ih

/-- **The hypothesis of composition from an accepted configuration** (B1.8, P36, P37). A run
reaches, after a prefix whose operation steps satisfy the hypothesis of composition, a
configuration whose image is accepted with `Ready`; the rest of the run satisfies the two
hypotheses of `accepted_transport`. Then the operation steps of the whole run satisfy the
hypothesis of composition. The prefix is empty when the first configuration is accepted; the
judgment derives no context creation (B1.7, P31), hence the steps of a prefix that creates the
contexts are supposed to satisfy the hypothesis. -/
theorem accepted_safeSteps {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hrun : ERun P (obsResult ks L K T D) pol cfg (tr₁ ++ tr₂) cfg')
    (hpre : SafeSteps pm ks L (obsRecs cfg.st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol cfg tr₁ m →
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) :
    SafeSteps pm ks L (obsRecs cfg.st (tr₁ ++ tr₂)) := by
  obtain ⟨m, h₁, h₂⟩ := erun_split hrun
  obtain ⟨hacc, hdom, hend⟩ := hmid m h₁
  rw [obsRecs_append h₁]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hpre x hx
  · exact (accepted_transport hr hacc h₂ hdom hend).2.1 x hx

/-- **Composition from an accepted configuration** (B1.8, P36, P37; C51). An execution of the
instance that reaches, after a prefix whose operation steps satisfy the hypothesis of
composition, a configuration accepted with `Ready`, and whose rest satisfies the two hypotheses
of `accepted_transport`, is a `SafeConcurrentTrace` under the nine named premises of
`safeConcurrentTrace_of_chain`. No premise mentions the justification of the contents read. The
nine premises are those of the execution, with its event graph: the acceptance gives none of
them. -/
theorem accepted_safeConcurrentTrace {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop}
    (hr : rdy) {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat W} {ρ : StepEvents E}
    (hx : OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ)
    (htr : tr = tr₁ ++ tr₂)
    (hpre : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂))
    {A : AccessData G (oprojLabels tr) ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hConfinedExcl : ConfinedExcl ks
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr))
    (hConfinedHandoff : ConfinedHandoff ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hSynchronized : SyncOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hHandoff : HandoffOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G (oprojLabels tr) ρ) :
    SafeConcurrentTrace pm ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ A := by
  refine safeConcurrentTrace_of_exec hx ?_ hOrderLegal hStepOrders hUnitLeaf hConfinedExcl
    hConfinedHandoff hSynchronized hHandoff hLifetime hLockOrder
  subst htr
  exact accepted_safeSteps hr hx.pre hpre hmid

end Transport

end Ern.ControlFlow
