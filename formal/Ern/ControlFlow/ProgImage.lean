import Ern.ControlFlow.EvalMachine
import Ern.ControlFlow.Status

/-!
# The image of a program under a map of interfaces

Exploratory formalization of the design text of the evaluation model, sections B1.1.9 and B1.8
(P35, P36). The design text is not normative; the frozen specifications prevail.

Two instances of `OpInterface` index two types of programs: a program of one is not a program of
the other. This module defines the transport, with no equality between the two types.

* `IfaceMap`: a map of requests and states that keeps the kinds, the exit and context-end
  requests and the identity of a created context.
* `Prog.image`, `Handler.image`, `Kont.image`, `Thread.image`, `Config.image`: the transport of
  programs, request functions, continuations, control states and configurations.
* `IfaceMap.Sim`: the conditions on the steps, the realization parameters and the results under
  which a step has an image, for a relation between the observations.
* `estep_image`, `erun_image`: a run whose labels have an image is the image of a run of the
  transported program, with the same schedule, requests, bound results and continuations.
* `fronts_image`, `pendingReject_image`, `legalWait_image` and their converses: the pending
  requests and their classes, the quantification on the observations being a hypothesis apart.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I J : OpInterface}

/-! ## The transport (B1.8, P36) -/

/-- A map of interfaces (B1.8, P36): a map of requests and a map of states that keep the kind of
a request (B1.2.4), the exit request of a `frame` (B1.2.3), the context-end request (C7) and the
identity of a created context (C4). The observations are not mapped: they are related apart. -/
structure IfaceMap (I J : OpInterface) where
  req : I.Req → J.Req
  st : I.State → J.State
  kind : ∀ r, J.kind (req r) = I.kind r
  exit : req I.exitReq = J.exitReq
  finish : req I.finishReq = J.finishReq
  newCtx : ∀ s, J.newCtx (st s) = I.newCtx s

/-- The image of a request of a given kind. -/
def IfaceMap.reqOf (m : IfaceMap I J) {k : ReqKind} (r : ReqOf I k) : ReqOf J k :=
  ⟨m.req r.1, (m.kind r.1).trans r.2⟩

mutual

/-- The image of a program (B1.2.2; B1.8, P36): the same constructs, conditions, written values
and bindings; each request function is composed with the map of requests. -/
def Prog.image (m : IfaceMap I J) : Prog I → Prog J
  | .skip => .skip
  | .seq p q => .seq (p.image m) (q.image m)
  | .op req w x h => .op (fun e => m.reqOf (req e)) w x (h.image m)
  | .ite b p q => .ite b (p.image m) (q.image m)
  | .loop b => .loop (b.image m)
  | .xfer t => .xfer t
  | .block n b => .block n (b.image m)
  | .frame req h b => .frame (fun e => m.reqOf (req e)) (h.image m) (b.image m)
  | .spawn req h b x => .spawn (fun e => m.reqOf (req e)) (h.image m) (b.image m) x

/-- The image of a failure handling (B1.3.4). -/
def Handler.image (m : IfaceMap I J) : Handler I → Handler J
  | .cont p => .cont (p.image m)
  | .trap => .trap

end

/-- The image of an item of a continuation (B1.1.3). -/
def Kont.image (m : IfaceMap I J) : Kont I → Kont J
  | .seq q => .seq (q.image m)
  | .loop b => .loop (b.image m)
  | .block n => .block n
  | .frame => .frame
  | .finish => .finish

/-- The image of what a context is running (B1.1.3). -/
def Focus.image (m : IfaceMap I J) : Focus I → Focus J
  | .run p => .run (p.image m)
  | .ret => .ret
  | .xfer t => .xfer t

/-- The image of a control state (B1.1.3): the same environment, hence the same bound results,
and the same trap status. -/
def Thread.image (m : IfaceMap I J) (th : Thread I) : Thread J :=
  ⟨th.focus.image m, th.kont.map (Kont.image m), th.env, th.trapped⟩

/-- The image of what a control state is in front of (B1.2.5). -/
def Head.image (m : IfaceMap I J) : Head I → Head J
  | .ctl => .ctl
  | .req r h => .req (m.req r) (h.map (Handler.image m))
  | .finished => .finished
  | .trapped => .trapped
  | .unresolved => .unresolved

/-- The image of a table of control states. -/
def imageT (m : IfaceMap I J) (ths : List (Nat × Thread I)) : List (Nat × Thread J) :=
  ths.map fun x => (x.1, x.2.image m)

/-- The image of a configuration (B1.1.3). -/
def Config.image (m : IfaceMap I J) (cfg : Config I) : Config J :=
  ⟨m.st cfg.st, imageT m cfg.threads⟩

/-- The initial configuration of the image of a program is the image of its initial
configuration. -/
theorem init_image (m : IfaceMap I J) (st : I.State) (c₀ : Nat) (p : Prog I) :
    (Config.init st c₀ p).image m = Config.init (m.st st) c₀ (p.image m) := rfl

/-! ## The control functions commute with the transport (B1.3.8) -/

/-- The image of a control state is in front of the image of what the state is in front of. -/
theorem head_image (m : IfaceMap I J) (th : Thread I) :
    (th.image m).head = th.head.image m := by
  obtain ⟨f, k, env, tr⟩ := th
  cases tr with
  | true => rfl
  | false =>
    cases f with
    | run p => cases p <;> rfl
    | ret =>
      cases k with
      | nil => rfl
      | cons a k =>
        cases a <;>
          simp [Thread.head, Thread.image, Focus.image, Kont.image, Head.image, m.exit, m.finish]
    | xfer t =>
      cases k with
      | nil => rfl
      | cons a k =>
        cases a <;> simp [Thread.head, Thread.image, Focus.image, Kont.image, Head.image, m.exit]

/-- The control step commutes with the transport. -/
theorem ctlStep_image (m : IfaceMap I J) (th : Thread I) :
    (th.image m).ctlStep = th.ctlStep.image m := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p =>
    cases p with
    | ite b p q =>
      cases hb : b env <;>
        simp [Thread.ctlStep, Thread.image, Focus.image, Prog.image, hb]
    | _ => rfl
  | ret =>
    cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl
  | xfer t =>
    cases k with
    | nil => rfl
    | cons a k =>
      cases a with
      | loop b => cases t <;> rfl
      | block n =>
        simp only [Thread.ctlStep, Thread.image, Focus.image, Kont.image, List.map_cons]
        split <;> rfl
      | _ => rfl

/-- The successful step of a request commutes with the transport: the same result is bound. -/
theorem resStep_image (m : IfaceMap I J) (th : Thread I) (res : Res) :
    (th.image m).resStep res = (th.resStep res).image m := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> rfl
  | ret =>
    cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl
  | xfer t =>
    cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl

/-- The control state of a created context commutes with the transport. -/
theorem child_image (m : IfaceMap I J) (th : Thread I) :
    (th.image m).child = th.child.map (Thread.image m) := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> rfl
  | ret => rfl
  | xfer t => rfl

/-- The failure handling commutes with the transport. -/
theorem failStep_image (m : IfaceMap I J) (th : Thread I) (h : Handler I) :
    (th.image m).failStep (h.image m) = (th.failStep h).image m := by
  cases h <;> rfl

/-- The written value kept beside a step is that of the image. -/
theorem wval_image (m : IfaceMap I J) (th : Thread I) : (th.image m).wval = th.wval := by
  obtain ⟨f, k, env, tr⟩ := th
  cases f with
  | run p => cases p <;> rfl
  | ret => rfl
  | xfer t => rfl

/-- The control state of a context in the image of a table. -/
theorem getT_image (m : IfaceMap I J) (c : Nat) : ∀ ths : List (Nat × Thread I),
    getT c (imageT m ths) = (getT c ths).map (Thread.image m)
  | [] => rfl
  | (d, u) :: l => by
    have ih := getT_image m c l
    by_cases h : d = c
    · simp [imageT, getT, h]
    · simpa [imageT, getT, h] using ih

/-- The replacement of a control state commutes with the transport. -/
theorem setT_image (m : IfaceMap I J) (c : Nat) (t : Thread I) :
    ∀ ths : List (Nat × Thread I), setT c (t.image m) (imageT m ths) = imageT m (setT c t ths)
  | [] => rfl
  | (d, u) :: l => by
    have ih := setT_image m c t l
    by_cases h : d = c
    · simp [imageT, setT, h]
    · simpa [imageT, setT, h] using ih

/-- The control state of a context in the image of a configuration. -/
theorem thr_image (m : IfaceMap I J) (cfg : Config I) (c : Nat) :
    (cfg.image m).thr c = (cfg.thr c).map (Thread.image m) := getT_image m c cfg.threads

/-- The image of a configuration with a control state replaced. -/
theorem setThr_image (m : IfaceMap I J) (cfg : Config I) (c : Nat) (t : Thread I) :
    (cfg.image m).setThr c (t.image m) = (cfg.setThr c t).image m := by
  show Config.mk (m.st cfg.st) (setT c (t.image m) (imageT m cfg.threads)) =
    Config.mk (m.st cfg.st) (imageT m (setT c t cfg.threads))
  rw [setT_image]

/-- The image of the configuration after a successful step. -/
theorem afterRes_image (m : IfaceMap I J) (cfg : Config I) (c : Nat) (th : Thread I)
    (st' : I.State) (res : Res) :
    (cfg.image m).afterRes c (th.image m) (m.st st') res =
      (cfg.afterRes c th st' res).image m := by
  show Config.mk (m.st st') (((th.image m).child.map fun u => (J.newCtx (m.st cfg.st), u)).toList ++
      setT c ((th.image m).resStep res) (imageT m cfg.threads)) =
    Config.mk (m.st st') (imageT m ((th.child.map fun u => (I.newCtx cfg.st, u)).toList ++
      setT c (th.resStep res) cfg.threads))
  rw [child_image, resStep_image, setT_image, m.newCtx]
  cases th.child <;> simp [imageT]

/-- Some context of the image has trapped exactly when some context has. -/
theorem someTrapped_image (m : IfaceMap I J) (cfg : Config I) :
    (cfg.image m).SomeTrapped ↔ cfg.SomeTrapped := by
  constructor
  · rintro ⟨c, th', hth, ht⟩
    rw [thr_image] at hth
    cases hc : cfg.thr c with
    | none => rw [hc] at hth; cases hth
    | some th =>
      rw [hc] at hth
      cases hth
      exact ⟨c, th, hc, ht⟩
  · rintro ⟨c, th, hth, ht⟩
    exact ⟨c, th.image m, by rw [thr_image, hth]; rfl, ht⟩

/-- A policy stops the image exactly when it stops the configuration (B1.2.8). -/
theorem halts_image (m : IfaceMap I J) (pol : TrapPolicy) (cfg : Config I) :
    pol.Halts (cfg.image m) ↔ pol.Halts cfg :=
  and_congr Iff.rfl (someTrapped_image m cfg)

/-! ## The image of a step and of a run (B1.8, P36) -/

/-- The conditions under which a step has an image (B1.8, P36), for a relation `Rel` between the
observations of a request and those of its image: a successful step is a successful step between
the images of the states; the condition of realization of class `ok` (B1.3.5) is kept; the class
`fail` is kept; the results are the same (B1.4.1.3). -/
structure IfaceMap.Sim (m : IfaceMap I J) (P : RealParams I) (P' : RealParams J)
    (R : ResultFn I) (R' : ResultFn J)
    (Rel : (r : I.Req) → I.Obs r → J.Obs (m.req r) → Prop) : Prop where
  step : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {o' : J.Obs (m.req r)} {s s' : I.State},
    Rel r o o' → I.step r c o s s' → J.step (m.req r) c o' (m.st s) (m.st s')
  avail : ∀ {r : I.Req} {c : Nat} {s : I.State}, (¬ P.fallible r ∨ P.avail r c s) →
    (¬ P'.fallible (m.req r) ∨ P'.avail (m.req r) c (m.st s))
  fail : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {o' : J.Obs (m.req r)} {s : I.State},
    Rel r o o' → P.Fail r c o s → P'.Fail (m.req r) c o' (m.st s)
  result : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {o' : J.Obs (m.req r)} {s s' : I.State},
    Rel r o o' → I.step r c o s s' → R' (m.req r) c o' (m.st s) (m.st s') = R r c o s s'

/-- The label `l'` is the image of the label `l` (B1.8, P36): the same kind of step and the same
context; for an operation step or a failure step, the image of the request and a related
observation; the same written value kept beside an operation step. -/
inductive LabelImage (m : IfaceMap I J) (Rel : (r : I.Req) → I.Obs r → J.Obs (m.req r) → Prop) :
    StepLabel I → StepLabel J → Prop where
  | ctl (c : Nat) : LabelImage m Rel (.ctl c) (.ctl c)
  | op {c : Nat} {r : I.Req} {o : I.Obs r} {o' : J.Obs (m.req r)} (w : Nat) :
      Rel r o o' → LabelImage m Rel (.op c r o w) (.op c (m.req r) o' w)
  | fail {c : Nat} {r : I.Req} {o : I.Obs r} {o' : J.Obs (m.req r)} :
      Rel r o o' → LabelImage m Rel (.fail c r o) (.fail c (m.req r) o')

/-- The trace `tr'` is the image of the trace `tr` (B1.8, P36): step by step, the label is the
image of the label and the configuration reached is the image of the configuration reached. -/
inductive TraceImage (m : IfaceMap I J) (Rel : (r : I.Req) → I.Obs r → J.Obs (m.req r) → Prop) :
    List (StepLabel I × Config I) → List (StepLabel J × Config J) → Prop where
  | nil : TraceImage m Rel [] []
  | cons {l : StepLabel I} {l' : StepLabel J} {cfg : Config I}
      {tr : List (StepLabel I × Config I)} {tr' : List (StepLabel J × Config J)} :
      LabelImage m Rel l l' → TraceImage m Rel tr tr' →
      TraceImage m Rel ((l, cfg) :: tr) ((l', cfg.image m) :: tr')

section Sim

variable {m : IfaceMap I J} {P : RealParams I} {P' : RealParams J} {R : ResultFn I}
  {R' : ResultFn J} {Rel : (r : I.Req) → I.Obs r → J.Obs (m.req r) → Prop}

/-- **B1.8, P36**: a step whose label has an image is the image of a step of the images of the
configurations: the same context, the image of the request, the same result bound, the image of
the continuation. Every construct of `Prog` is covered. -/
theorem estep_image (hs : m.Sim P P' R R' Rel) {cfg cfg' : Config I} {l : StepLabel I}
    {l' : StepLabel J} (h : EStep P R cfg l cfg') (hl : LabelImage m Rel l l') :
    EStep P' R' (cfg.image m) l' (cfg'.image m) := by
  cases h with
  | @ctl _ c th hth hh hc =>
    cases hl
    refine .ctl (th := th.image m) (by rw [thr_image, hth]; rfl) (by rw [head_image, hh]; rfl) ?_
    rw [hc, ← setThr_image, ctlStep_image]
  | @op _ c th r h o st' w hth hh hst hav hw hc =>
    cases hl with
    | op _ hrel =>
      refine .op (th := th.image m) (h := h.map (Handler.image m)) (st' := m.st st')
        (by rw [thr_image, hth]; rfl) (by rw [head_image, hh]; rfl) (hs.step hrel hst)
        (hs.avail hav) (by rw [wval_image, hw]) ?_
      rw [hc, ← afterRes_image]
      show _ = Config.afterRes _ _ _ _ (R' _ _ _ (m.st cfg.st) _)
      rw [hs.result hrel hst]
  | @fail _ c th r h o hth hh hf hc =>
    cases hl with
    | fail hrel =>
      refine .fail (th := th.image m) (h := h.image m) (by rw [thr_image, hth]; rfl)
        (by rw [head_image, hh]; rfl) (hs.fail hrel hf) ?_
      rw [hc, ← setThr_image, failStep_image]

/-- **B1.8, P36**: a run every label of which has an image is the image of a run of the images
of the configurations, under the same policy: the same schedule, the images of the requests, the
same results bound, the images of the continuations. Every construct of `Prog` is covered. -/
theorem erun_image (hs : m.Sim P P' R R' Rel) {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg')
    (hl : ∀ x ∈ tr, ∃ l', LabelImage m Rel x.1 l') :
    ∃ tr', ERun P' R' pol (cfg.image m) tr' (cfg'.image m) ∧ TraceImage m Rel tr tr' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    obtain ⟨tr', hrun, him⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨l', hl'⟩ := hl (l, cfg₁) List.mem_cons_self
    exact ⟨(l', cfg₁.image m) :: tr',
      .cons ⟨fun hh => hst.1 ((halts_image m pol cfg).1 hh), estep_image hs hst.2 hl'⟩ hrun,
      .cons hl' him⟩

end Sim

/-! ## Pending requests (B1.2.5, B1.3.1; B1.8, P36) -/

section Pending

variable {m : IfaceMap I J} {cfg : Config I} {c : Nat}

/-- The image of a configuration is in front of the image of the pending request. -/
theorem fronts_image {r : I.Req} (h : cfg.Fronts c r) : (cfg.image m).Fronts c (m.req r) := by
  obtain ⟨th, hd, hth, hh⟩ := h
  exact ⟨th.image m, hd.map (Handler.image m), by rw [thr_image, hth]; rfl,
    by rw [head_image, hh]; rfl⟩

/-- A pending request of the image is the image of a pending request. -/
theorem fronts_of_image {r' : J.Req} (h : (cfg.image m).Fronts c r') :
    ∃ r, r' = m.req r ∧ cfg.Fronts c r := by
  obtain ⟨th', hd', hth, hh⟩ := h
  rw [thr_image] at hth
  cases hc : cfg.thr c with
  | none => rw [hc] at hth; cases hth
  | some th =>
    rw [hc] at hth
    cases hth
    rw [head_image] at hh
    cases hd : th.head with
    | req r hd0 =>
      rw [hd] at hh
      cases hh
      exact ⟨r, rfl, th, hd0, hc, hd⟩
    | _ => rw [hd] at hh; cases hh

/-- A context has finished in the image exactly when it has finished (B1.2.1). -/
theorem finished_image : (cfg.image m).Finished c ↔ cfg.Finished c := by
  constructor
  · rintro ⟨th', hth, hh⟩
    rw [thr_image] at hth
    cases hc : cfg.thr c with
    | none => rw [hc] at hth; cases hth
    | some th =>
      rw [hc] at hth
      cases hth
      rw [head_image] at hh
      refine ⟨th, hc, ?_⟩
      cases hd : th.head <;> rw [hd] at hh <;> first | rfl | cases hh
  · rintro ⟨th, hth, hh⟩
    exact ⟨th.image m, by rw [thr_image, hth]; rfl, by rw [head_image, hh]; rfl⟩

/-- A context has trapped in the image exactly when it has trapped (B1.2.8). -/
theorem trapped_image : (cfg.image m).Trapped c ↔ cfg.Trapped c := by
  constructor
  · rintro ⟨th', hth, hh⟩
    rw [thr_image] at hth
    cases hc : cfg.thr c with
    | none => rw [hc] at hth; cases hth
    | some th =>
      rw [hc] at hth
      cases hth
      rw [head_image] at hh
      refine ⟨th, hc, ?_⟩
      cases hd : th.head <;> rw [hd] at hh <;> first | rfl | cases hh
  · rintro ⟨th, hth, hh⟩
    exact ⟨th.image m, by rw [thr_image, hth]; rfl, by rw [head_image, hh]; rfl⟩

/-- **B1.2.5; B1.8, P36**: a pending request of class `reject` has an image of class `reject`,
when the class `reject` for every observation of the request gives it for every observation of
its image. The quantification on the observations is this hypothesis alone. -/
theorem pendingReject_image
    (hrej : ∀ r, (∀ o, I.reject r c o cfg.st) → ∀ o', J.reject (m.req r) c o' (m.st cfg.st))
    (h : cfg.PendingReject c) : (cfg.image m).PendingReject c := by
  obtain ⟨r, hf, hr⟩ := h
  exact ⟨m.req r, fronts_image hf, hrej r hr⟩

/-- **B1.2.5; B1.8, P36**: the converse, under the converse hypothesis on the observations. -/
theorem pendingReject_of_image
    (hrej : ∀ r, cfg.Fronts c r → (∀ o', J.reject (m.req r) c o' (m.st cfg.st)) →
      ∀ o, I.reject r c o cfg.st)
    (h : (cfg.image m).PendingReject c) : cfg.PendingReject c := by
  obtain ⟨r', hf, hr⟩ := h
  obtain ⟨r, rfl, hf'⟩ := fronts_of_image hf
  exact ⟨r, hf', hrej r hf' hr⟩

/-- **B1.3.1; B1.8, P36**: a legal wait has a legal wait for image, under the same form of
hypothesis on the observations. -/
theorem legalWait_image
    (hne : ∀ r, (∀ o, I.notEnabled r c o cfg.st) →
      ∀ o', J.notEnabled (m.req r) c o' (m.st cfg.st))
    (h : cfg.LegalWait c) : (cfg.image m).LegalWait c := by
  obtain ⟨r, hf, hr⟩ := h
  exact ⟨m.req r, fronts_image hf, hne r hr⟩

/-- **B1.3.1; B1.8, P36**: the converse, under the converse hypothesis on the observations. -/
theorem legalWait_of_image
    (hne : ∀ r, cfg.Fronts c r → (∀ o', J.notEnabled (m.req r) c o' (m.st cfg.st)) →
      ∀ o, I.notEnabled r c o cfg.st)
    (h : (cfg.image m).LegalWait c) : cfg.LegalWait c := by
  obtain ⟨r', hf, hr⟩ := h
  obtain ⟨r, rfl, hf'⟩ := fronts_of_image hf
  exact ⟨r, hf', hne r hf' hr⟩

end Pending

end Ern.ControlFlow
