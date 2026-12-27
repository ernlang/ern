import Ern.ControlFlow.Modular

/-!
# Correctness of the modular judgment on the executions (B1.7, B4.3, B4.8)

* `Turned`, `Tracked`: the open invocations along the records of a history, each with its actual operations since its O6 (`Tracked.actual`);
* `Holding`: the invariant of a context on a configuration: its user code stands on its open invocations;
* `modular_step`, `modular_run`: it is kept by each transition of each context, on every prefix of every execution, those of a divergence included. The kernel invariant is
  that of the machine; the interference is that of the table;
* `modular_safe`, `modular_prefix`, `modular_stop`, `modular_resumes`: the four conclusions, on the actual requests, prefixes, stops and resumptions.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The actual histories -/

/-- The record is a represented operation of the context `c`. -/
def Rec.ownOp (c : Nat) (r : Rec Θ Empty) : Bool := match r.act with
  | .op d (.core _) _ _ _ => decide (d = c)
  | _ => false

/-- What a transition of the machine does to the open invocations of `c` (B4.6.1): an operation of `c`, see `Turns`; nothing otherwise. -/
inductive Turned (c : Nat) (r : Rec Θ Empty) (os : List (OpenCall Θ)) : List (OpenCall Θ) → Prop where
  | own {d : Demand Θ} {o : Obs} {os' : List (OpenCall Θ)} : r = Rec.of c d o r.pre r.post → Turns c d r r.pre r.post os os' → Turned c r os os'
  | other : r.ownOp c = false → Turned c r os os

/-- `Tracked c rs os`: from a state of `c` without open invocation, the records `rs` lead to the open invocations `os`. -/
inductive Tracked (c : Nat) : List (Rec Θ Empty) → List (OpenCall Θ) → Prop where
  | nil : Tracked c [] []
  | snoc {rs : List (Rec Θ Empty)} {r : Rec Θ Empty} {os os' : List (OpenCall Θ)} : Tracked c rs os → Turned c r os os' → Tracked c (rs ++ [r]) os'

theorem Rec.of_own {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} : (Rec.of c d o st st' : Rec Θ Empty).ownOp c = true := by simp [Rec.of, Rec.ownOp]

/-- **The history of an open invocation is the actual one** (B4.3, "Prefix effects"): the operations of its context since its O6, whose state before is the one that its contract reads, in
their order, those of its nested calls included, open or not. -/
theorem Tracked.actual {c : Nat} {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)} (h : Tracked c rs os) : ∀ x ∈ os, ∃ rs₁ r₀ rs₂, rs = rs₁ ++ r₀ :: rs₂ ∧
    (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧ x.2 = (r₀ :: rs₂).filter (·.ownOp c) := by
  induction h with
  | nil => exact nofun
  | @snoc rs r os os' _ ht ih =>
    have grow : r.ownOp c = true → ∀ x ∈ os, ∃ rs₁ r₀ rs₂, rs ++ [r] = rs₁ ++ r₀ :: rs₂ ∧
        (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧ x.2 ++ [r] = (r₀ :: rs₂).filter (·.ownOp c) := by
      intro hr x hx
      obtain ⟨rs₁, r₀, rs₂, rfl, h₀, hc, h₁⟩ := ih x hx
      refine ⟨rs₁, r₀, rs₂ ++ [r], by simp, h₀, hc, ?_⟩
      rw [← List.cons_append, List.filter_append, h₁]; simp [hr]
    have log : r.ownOp c = true → ∀ os₁ : List (OpenCall Θ), (∀ x ∈ os₁, x ∈ os) → ∀ x ∈ logged r os₁, ∃ rs₁ r₀ rs₂, rs ++ [r] = rs₁ ++ r₀ :: rs₂ ∧
        (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧ x.2 = (r₀ :: rs₂).filter (·.ownOp c) := by
      intro hr os₁ hsub x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact grow hr y (hsub y hy)
    cases ht with
    | other hr =>
      intro x hx
      obtain ⟨rs₁, r₀, rs₂, rfl, h₀, hc, h₁⟩ := ih x hx
      refine ⟨rs₁, r₀, rs₂ ++ [r], by simp, h₀, hc, ?_⟩
      rw [← List.cons_append, List.filter_append, h₁]; simp [hr]
    | @own d o _ hrec hturn =>
      have hr : r.ownOp c = true := by rw [hrec]; exact Rec.of_own
      cases hturn with
      | stays => exact log hr os fun _ h => h
      | @opens e F hc hst hd =>
        refine List.forall_mem_cons.2 ⟨⟨rs, r, [], rfl, ⟨F, o, ?_⟩, hc, by simp [hr]⟩, log hr os fun _ h => h⟩
        rw [hst, ← hd]; exact hrec
      | @closes e h os₁ hos => exact log hr os₁ fun x hx => by rw [hos]; exact .tail _ hx

/-! ## The invariant of a context -/

section
variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty}

variable (T m c D₀ Out₀) in
/-- The user code of `c` stands on its open invocations `os` (B1.7, B4.6.1); after the epilogue of the entry there is none. -/
structure Holding (σ : Config (Ctl Θ Empty)) (os : List (OpenCall Θ)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  registered : lifeOf σ.st.S c ≠ none
  stands : ∀ q, σ.Q c = some q → (q.phase.User ∧ Stands T m c D₀ Out₀ os q σ.st) ∨ ((q.phase = .returned ∨ q.phase = .completed) ∧ os = [])

/-- Without open invocation, the end of the plan of the entry is that of the whole control. -/
theorem stands_boot {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ os q st) (hk : q.kont = []) : os = [] := by
  cases h with
  | entry => rfl
  | body _ _ h₃ => rw [hk] at h₃; cases h₃
  | sent _ _ _ h₄ => rw [hk] at h₄; cases h₄

/-- **A transition of any context keeps the invariant** (B1.7, B4.3): that of `c`, or one of another context that the table permits. -/
theorem modular_step (hdd : DDSound Θ.ks.toK) (hT : D₀.table = T) (hv : TableOK T m P) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os : List (OpenCall Θ)}
    (hi : Holding T m c D₀ Out₀ σ os) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hR : a.ctx ≠ c → T.rely c σ.st σ'.st) :
    ∃ os', Holding T m c D₀ Out₀ σ' os' ∧ Turned c ⟨a, σ.st, σ'.st⟩ os os' := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have hl' := controlLive_step hE hi.live h
  have hk' : KInvCA σ'.st.S := run_kInvCA hE hdd (.cons h (.nil _)) hi.kernel
  have hreg' := step_registered hE h hi.registered
  subst hT
  by_cases hc : a.ctx = c
  · subst hc
    cases h with
    | @tau d q q₁ hq ht =>
      refine ⟨os, ⟨hl', hk', hreg', fun q' hq' => ?_⟩, .other rfl⟩
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
      subst this
      rcases hi.stands q hq with ⟨hu, hg⟩ | ⟨h | h, -⟩
      · exact .inl ⟨by rw [tauStep_phase ht]; exact hu, stands_tau hg ht⟩
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
    | @complete q hq hph =>
      refine ⟨os, ⟨hl', hk', hreg', fun q' hq' => ?_⟩, .other rfl⟩
      have : q' = { q with phase := .completed } := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
      subst this
      rcases hi.stands q hq with ⟨hu, -⟩ | ⟨-, h⟩
      · rw [hph] at hu; exact hu.elim
      · exact .inr ⟨.inr rfl, h⟩
    | failed => exact (by assumption : Empty).elim
    | @op d q r o out hq hr ho hout =>
      cases r with
      | ext x => exact x.elim
      | core dm =>
        obtain ⟨w, hs, hw, hlb, hf, hrt⟩ := id hout
        have hself : ∀ q', (σ.next d ⟨if out.retire then none else some (resume P q out.w), out.fresh⟩ out.st).Q d = some q' → q' = resumeDone P q w.1 w.2 := by
          intro q' hq'
          rw [hf, hrt, hw] at hq'
          simpa [Config.next, CtlChange.apply, setAt, resume] using hq'.symm
        have hrec : (⟨.op d (.core dm) o out.lbls (out.fresh.map Prod.fst), σ.st, out.st⟩ : Rec Θ Empty) = Rec.of d dm o σ.st out.st := by
          rw [hlb, hf]; rfl
        rcases hi.stands q hq with ⟨hu, hg⟩ | ⟨h | h, -⟩
        · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
          · have hos := stands_boot hg hx.2.2
            subst hos
            obtain ⟨h₁, h₂, h₃⟩ := hx
            have hdm : dm = .bootExit := by
              obtain ⟨ph, env, pay, cur, k, nx⟩ := q
              simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; rfl
            subst hdm
            refine ⟨[], ⟨hl', hk', hreg', fun q' hq' => .inr ⟨.inl ?_, rfl⟩⟩, .own hrec (.stays nofun nofun)⟩
            rw [hself q' hq']; simp [resumeDone, h₁, h₂, h₃]
          · obtain ⟨os', ht, hst⟩ := stands_op rfl hv hi.kernel hg hu hr hx ho hs
            refine ⟨os', ⟨hl', hk', hreg', fun q' hq' => .inl ?_⟩, .own hrec (by have := hrec ▸ ht; exact this)⟩
            rw [hself q' hq']
            have hph := (resume_phase (P := P) hu (request_skip hr hx) (.done w.1 w.2)).1
            exact ⟨by rw [show resumeDone P q w.1 w.2 = resume P q (.done w.1 w.2) from rfl, hph]; exact hu, hst⟩
        · simp [request, h] at hr
        · simp [request, h] at hr
  · refine ⟨os, ⟨hl', hk', hreg', fun q' hq' => ?_⟩, .other ?_⟩
    · rw [step_keeps hE h hc hi.registered] at hq'
      rcases hi.stands q' hq' with ⟨hu, hg⟩ | h
      · exact .inl ⟨hu, stands_rely (fun _ _ h => h) hg (hR hc)⟩
      · exact .inr h
    · unfold Rec.ownOp
      cases a with
      | op d r => cases r with
        | core => exact decide_eq_false hc
        | ext => rfl
      | _ => rfl

/-- **On every prefix of every execution** (B1.7, B4.3, B4.8): from a configuration where `c` stands without open invocation, in which the other contexts respect the
interference of the table, `c` stands on its open invocations, whose histories are the actual ones. The proof follows the transitions one by one: it supposes neither the
termination nor the success of a call. -/
theorem modular_run (hdd : DDSound Θ.ks.toK) (hv : TableOK D₀.table m P) {σ₀ : Config (Ctl Θ Empty)} (h₀ : Holding D₀.table m c D₀ Out₀ σ₀ [])
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ))
    (hR : Respects (D₀.at []) c h (.running σ)) : ∃ os, Holding D₀.table m c D₀ Out₀ σ os ∧ Tracked c (records h σ.st) os := by
  have key : ∀ {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h s' → ∀ {σ₁ σ : Config (Ctl Θ Empty)}
      {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)}, s = .running σ₁ → s' = .running σ → Holding D₀.table m c D₀ Out₀ σ₁ os → Tracked c rs os →
      Respects (D₀.at []) c h s' → ∃ os', Holding D₀.table m c D₀ Out₀ σ os' ∧ Tracked c (rs ++ records h σ.st) os' := by
    intro s s' h hr
    induction hr with
    | nil => intro σ₁ σ rs os e e' hi ht _; cases e; cases e'; exact ⟨os, hi, by simpa [records] using ht⟩
    | @cons σ₂ a s₁ s₂ h hst hr ih =>
      intro σ₁ σ rs os e e' hi ht hR
      cases e
      cases s₁ with
      | stopped σ₃ => obtain ⟨-, rfl⟩ := hr.stopped; cases e'
      | running σ₃ =>
        have hrel : (a.ctx ≠ c → D₀.rely c σ₂.st σ₃.st) ∧ Respects (D₀.at []) c h s₂ := by
          cases hr with
          | nil => exact ⟨fun hc => hR hc _ rfl, trivial⟩
          | cons _ _ => exact hR
        obtain ⟨os₁, hi₁, ht₁⟩ := modular_step hdd rfl hv hi hst hrel.1
        obtain ⟨os', hi', ht'⟩ := ih rfl e' hi₁ (.snoc ht ht₁) hrel.2
        refine ⟨os', hi', ?_⟩
        subst e'
        have := records_cons (σ := σ₂) (a := a) hr
        rw [show sharedAt (RunState.running σ) = σ.st from rfl] at this
        rw [this]
        rwa [List.append_assoc] at ht'
  exact (key hr rfl rfl h₀ .nil hR).imp fun os h => ⟨h.1, by simpa using h.2⟩

/-! ## The conclusions on an execution -/

variable (P) in
/-- The premises at the start of a plan that is judged with a table (B1.7, B4.3): those of `derive_run`, the verification of each contract of the table, and the kernel
invariant, which every configuration that the machine reaches from the initial one satisfies. -/
structure Launched (m : Mach) (c : Nat) (D₀ : Dom Θ Empty) (Out₀ : Outs D₀) (A : D₀.Fact) (p : Plan Θ Empty) (σ₀ : Config (Ctl Θ Empty)) : Prop where
  backed : TableOK D₀.table m P
  starts : Starts D₀ (Ext.empty Θ) m c A p Out₀ σ₀
  kernel : KInvCA σ₀.st.S

theorem Launched.holding {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ : Config (Ctl Θ Empty)} (h : Launched P m c D₀ Out₀ A p σ₀) : Holding D₀.table m c D₀ Out₀ σ₀ [] := by
  obtain ⟨⟨O, hj, hd⟩, hl, q₀, hq₀, hu, hc, hk, hp⟩ := id h.starts
  refine ⟨hl, h.kernel, h.starts.registered, fun q hq => .inl ?_⟩
  cases Option.some.inj (hq₀.symm.trans hq)
  refine ⟨hu, .entry (by rw [hk]; rfl) ?_⟩
  unfold HoldsAt; rw [hc]
  exact ⟨A, Out₀, O, hj, hd, by rw [hk]; exact hp, by rw [hk]; exact .refl _⟩

/-- What the modular judgment establishes at a configuration, for the control `q` of `c` and the records `rs` since the start (B1.2, B2.1.4, B4.3, B4.6). -/
structure Modular (P : Program Θ Empty) (c : Nat) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) (q : Ctl Θ Empty) (os : List (OpenCall Θ)) : Prop where
  /-- Each request is legal, but that of the epilogue of the entry: the operations of the plans, the O6 of the calls, the final O4, the O7 of the invocations. -/
  legal : ∀ d, request P q = some (.core d) → ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) → Legal c d σ.st
  /-- No O14 fails. -/
  noFail : ∀ d, request P q = some (.core d) → ¬ Fails c d σ.st
  /-- No rejected request is pending, unless it is that of the epilogue. -/
  noReject : Pending P (Ext.empty Θ) σ c .reject → q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
  /-- The open invocations are those of the control, the most recent first, by the frame of each. -/
  frames : os.map (·.1.frame) = q.calls
  /-- The history of each one is the actual one since its O6. -/
  actual : ∀ x ∈ os, ∃ rs₁ r₀ rs₂, rs = rs₁ ++ r₀ :: rs₂ ∧ (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧
    x.2 = (r₀ :: rs₂).filter (·.ownOp c)
  /-- Each one satisfies the relation of its contract on this history. -/
  during : ∀ x ∈ os, x.1.During x.2

theorem waits_frames {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} {os : List (OpenCall Θ)} (hw : Waits T m c D₀ Out₀ e I k h os) :
    os.map (·.1.frame) = (framesOf k).map (·.frame) := by
  have skip : ∀ k : List (Kont Θ Empty), framesOf k = framesOf (callersOf k) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => cases a <;> first | rfl | exact ih
  induction hw with
  | entry h₁ => rw [skip, h₁]; rfl
  | nested _ _ h₃ h₄ _ _ _ _ _ _ _ _ ih => rw [skip, h₃]; simp only [framesOf, List.map_cons, ih, h₄.1]

theorem stands_frames {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ os q st) : os.map (·.1.frame) = q.calls := by
  have skip : ∀ k : List (Kont Θ Empty), framesOf k = framesOf (callersOf k) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => cases a <;> first | rfl | exact ih
  unfold Ctl.calls
  cases h with
  | entry h₁ => rw [skip, h₁]; rfl
  | body _ _ h₃ h₄ _ _ h₇ => rw [skip, h₃]; simp only [framesOf, List.map_cons, waits_frames h₇, h₄.1]
  | sent _ _ _ h₄ h₅ _ _ _ _ h₁₀ => rw [h₄]; simp only [framesOf, List.map_cons, waits_frames h₁₀, h₅.1]

theorem holding_modular (hv : TableOK D₀.table m P) {σ : Config (Ctl Θ Empty)} {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)} (hi : Holding D₀.table m c D₀ Out₀ σ os)
    (ht : Tracked c rs os) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) : Modular P c rs σ q os := by
  rcases hi.stands q hq with ⟨-, hg⟩ | ⟨h | h, -⟩
  · refine ⟨fun d hr hx => (stands_request rfl hv hi.kernel hg hu hr hx).1, fun d hr => ?_, ?_, stands_frames hg, ht.actual, stands_during hg⟩
    · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
      · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        obtain ⟨h₁, h₂, h₃⟩ := hx
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; exact id
      · exact (stands_request rfl hv hi.kernel hg hu hr hx).2 d rfl
    · rintro ⟨q', r, hq', hr, hrej⟩
      rw [hq] at hq'; cases hq'
      exact Classical.byContradiction fun hx => hrej (stands_request rfl hv hi.kernel hg hu hr hx).1
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim

/-- **Modular correctness on every finite prefix** (B1.7, B4.3, B4.8; B4-O13, O20). For a plan judged against a table whose contracts are those of verified functions,
recursion included: on every prefix of every execution in which the other contexts respect the interference of the table, each request of the context is legal, no O14 fails,
no rejected request is pending, and each open invocation satisfies the relation of its contract on its actual history. Nothing is concluded on progress. -/
theorem modular_safe (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ))
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) : ∃ os, Modular P c (records h σ.st) σ q os := by
  obtain ⟨os, hi, ht⟩ := modular_run hdd h₀.backed h₀.holding hr hR
  exact ⟨os, holding_modular h₀.backed hi ht hq hu⟩

end

end Ern.ControlFlow
