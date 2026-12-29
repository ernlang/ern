import Ern.ControlFlow.Modular
import Ern.ControlFlow.Lineage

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

/-- What a transition of the machine does to the open invocations of `c` (B4.6.1): an operation of `c`, see `Turns`; nothing otherwise. -/
inductive Turned (W : Crew Θ Empty) (c : Nat) (r : Rec Θ Empty) (os : List (OpenCall Θ)) : List (OpenCall Θ) → Prop where
  | own {d : Demand Θ} {o : Obs} {os' : List (OpenCall Θ)} : r = Rec.of c d o r.pre r.post → Turns W c d r r.pre r.post os os' → Turned W c r os os'
  | other : r.ownOp c = false → Turned W c r os os

/-- `Tracked W c rs os`: from a state of `c` without open invocation, the records `rs` lead to the open invocations `os`. -/
inductive Tracked (W : Crew Θ Empty) (c : Nat) : List (Rec Θ Empty) → List (OpenCall Θ) → Prop where
  | nil : Tracked W c [] []
  | snoc {rs : List (Rec Θ Empty)} {r : Rec Θ Empty} {os os' : List (OpenCall Θ)} : Tracked W c rs os → Turned W c r os os' → Tracked W c (rs ++ [r]) os'

/-- **The history of an open invocation is the actual one** (B4.3, "Prefix effects"): the operations of its context since its O6, whose state before is the one that its contract reads, in
their order, those of its nested calls included, open or not. Its operands satisfied the public condition of this O6. -/
theorem Tracked.actual {W : Crew Θ Empty} {c : Nat} {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)} (h : Tracked W c rs os) : ∀ x ∈ os, ∃ rs₁ r₀ rs₂, rs = rs₁ ++ r₀ :: rs₂ ∧
    (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧ Admits (Θ := Θ) x.1.pact.sig c x.1.args x.1.st ∧ x.2 = (r₀ :: rs₂).filter (·.ownOp c) := by
  induction h with
  | nil => exact nofun
  | @snoc rs r os os' _ ht ih =>
    have grow : r.ownOp c = true → ∀ x ∈ os, ∃ rs₁ r₀ rs₂, rs ++ [r] = rs₁ ++ r₀ :: rs₂ ∧
        (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧ Admits (Θ := Θ) x.1.pact.sig c x.1.args x.1.st ∧ x.2 ++ [r] = (r₀ :: rs₂).filter (·.ownOp c) := by
      intro hr x hx
      obtain ⟨rs₁, r₀, rs₂, rfl, h₀, hc, ha, h₁⟩ := ih x hx
      refine ⟨rs₁, r₀, rs₂ ++ [r], by simp, h₀, hc, ha, ?_⟩
      rw [← List.cons_append, List.filter_append, h₁]; simp [hr]
    have log : r.ownOp c = true → ∀ os₁ : List (OpenCall Θ), (∀ x ∈ os₁, x ∈ os) → ∀ x ∈ logged r os₁, ∃ rs₁ r₀ rs₂, rs ++ [r] = rs₁ ++ r₀ :: rs₂ ∧
        (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧ Admits (Θ := Θ) x.1.pact.sig c x.1.args x.1.st ∧ x.2 = (r₀ :: rs₂).filter (·.ownOp c) := by
      intro hr os₁ hsub x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact grow hr y (hsub y hy)
    cases ht with
    | other hr =>
      intro x hx
      obtain ⟨rs₁, r₀, rs₂, rfl, h₀, hc, ha, h₁⟩ := ih x hx
      refine ⟨rs₁, r₀, rs₂ ++ [r], by simp, h₀, hc, ha, ?_⟩
      rw [← List.cons_append, List.filter_append, h₁]; simp [hr]
    | @own d o _ hrec hturn =>
      have hr : r.ownOp c = true := by rw [hrec]; exact Rec.of_own
      cases hturn with
      | stays => exact log hr os fun _ h => h
      | @opens e F hc hst hd hadm =>
        refine List.forall_mem_cons.2 ⟨⟨rs, r, [], rfl, ⟨F, o, ?_⟩, hc, hst ▸ hadm, by simp [hr]⟩, log hr os fun _ h => h⟩
        rw [hst, ← hd]; exact hrec
      | @closes e h os₁ _ hos => exact log hr os₁ fun x hx => by rw [hos]; exact .tail _ hx

/-! ## The contexts that a history creates (B7.1; B7.3) -/

/-- The uses `ρ` are those of the contexts that `c` creates along the history (B7.1): each creation gives its function, its operands and the state before it. It is read on the actual creations; nothing is
supposed of what the created context does. -/
def Enrolled (ρ : Nat → Option TaskUse) (P : Program Θ Empty) (c : Nat) (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) : Prop := ∀ x ∈ h, x.2.ctx = c → x.2.Launches → ∀ q cl y F t, x.1.Q c = some q → q.cur = .run (.launch cl y) →
  P.launching q.env cl = some (F, t) → ρ x.1.st.S.C.length = some ⟨F.name, c, t, x.1.st⟩

theorem Enrolled.left {ρ : Nat → Option TaskUse} {P : Program Θ Empty} {c : Nat} {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} (h : Enrolled ρ P c (h₁ ++ h₂)) : Enrolled ρ P c h₁ :=
  fun x hx => h x (List.mem_append_left _ hx)
theorem Enrolled.right {ρ : Nat → Option TaskUse} {P : Program Θ Empty} {c : Nat} {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} (h : Enrolled ρ P c (h₁ ++ h₂)) : Enrolled ρ P c h₂ :=
  fun x hx => h x (List.mem_append_right _ hx)

/-- A context at a prepared launch does nothing but its creation (B7.3, step 4). -/
theorem launches_only {P : Program Θ Empty} {m : Mach} {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q)
    (hu : q.phase.User) {cl : Call} {y : Option Nat} (hc : q.cur = .run (.launch cl y)) : a.Launches := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hc hu; subst hc
  cases h with
  | tau hq₀ ht => cases Option.some.inj (hq₀.symm.trans hq); cases ph <;> first | exact hu.elim | cases ht
  | failed => exact (by assumption : Empty).elim
  | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); simp only at hp; subst hp; exact hu.elim
  | trap hq₀ _ hc => cases Option.some.inj (hq₀.symm.trans hq); cases hc
  | exhausted hq₀ hr => cases Option.some.inj (hq₀.symm.trans hq); obtain ⟨-, cl, F, t, hc, -⟩ := enter_call hr; cases hc
  | op hq₀ hr =>
    cases Option.some.inj (hq₀.symm.trans hq)
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -, rfl⟩ | ⟨-, h, -⟩ <;> cases h
    trivial

/-- **On a history that creates no context, every family of uses is that of the created contexts** (B1.6, B7.1): there is none. -/
theorem Unlaunched.enrolled {P : Program Θ Empty} {ρ : Nat → Option TaskUse} {c : Nat} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hn : Unlaunched h) : Enrolled ρ P c h :=
  fun x hx _ hl => absurd hl (hn x hx)

/-- A history in which `c` acts alone respects every interference. -/
theorem respects_alone {F : FactDom Θ Empty} {c : Nat} : ∀ {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)}, (∀ x ∈ h, x.2.ctx = c) → Respects F c h s
  | [], _, _ => trivial
  | [_], _, hh => fun hne => absurd (hh _ (.head _)) hne
  | _ :: _ :: _, _, hh => ⟨fun hne => absurd (hh _ (.head _)) hne, respects_alone fun z hz => hh z (.tail _ hz)⟩

/-! ## The invariant of a context -/

section
variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty} {b : List (Layer Θ Empty)}

/-- The layers of the base activation after a transition (B4.3; B7.1): an operation of `c` goes to its history. -/
def based (c : Nat) (r : Rec Θ Empty) (b : List (Layer Θ Empty)) : List (Layer Θ Empty) := if r.ownOp c then extend [r] b else b

theorem based_nil {c : Nat} {r : Rec Θ Empty} : based c r [] = [] := by unfold based; split <;> rfl

theorem Grounded.based {b : List (Layer Θ Empty)} (h : Grounded b) {c : Nat} {r : Rec Θ Empty} : Grounded (based c r b) := by
  unfold ControlFlow.based; split
  · exact h.extend _
  · exact h

variable (T m c D₀ Out₀ b) in
/-- The user code of `c` stands on its open invocations `os`, above the layers `b` of its base activation (B1.7, B4.6.1); after the epilogue of the entry, the delivery of its status included (B5.9.1), there is none. -/
structure Holding (σ : Config (Ctl Θ Empty)) (os : List (OpenCall Θ)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  registered : lifeOf σ.st.S c ≠ none
  stands : ∀ q, σ.Q c = some q → (q.phase.User ∧ Stands T m c D₀ Out₀ b os q σ.st) ∨ ((q.phase = .returned ∨ q.phase = .completed ∨ q.phase = .delivered) ∧ os = [])

/-- Without open invocation, the end of the plan of the entry is that of the whole control. -/
theorem stands_boot {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ b os q st) (hk : q.kont = []) : os = [] := by
  cases h with
  | entry => rfl
  | body _ _ h₃ => rw [hk] at h₃; cases h₃
  | sent _ _ _ h₄ => rw [hk] at h₄; cases h₄

/-- **A transition of any context keeps the invariant** (B1.7, B4.3): that of `c`, or one of another context that the table permits. -/
theorem modular_step_at (hdd : DDSound Θ.ks.toK) (hT : D₀.Follows T) (hrel : ∀ s s', T.rely c s s' → D₀.rely c s s') (hv : TableOK T m P) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os : List (OpenCall Θ)}
    (hb : Grounded b) (hi : Holding T m c D₀ Out₀ b σ os) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hR : a.ctx ≠ c → T.rely c σ.st σ'.st) (hρ : Enrolled T.cast P c [(σ, a)]) :
    ∃ os', Holding T m c D₀ Out₀ (based c ⟨a, σ.st, σ'.st⟩ b) σ' os' ∧ Turned T.crew c ⟨a, σ.st, σ'.st⟩ os os' := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have hl' := controlLive_step hE hi.live h
  have hk' : KInvCA σ'.st.S := run_kInvCA hE hdd (.cons h (.nil _)) hi.kernel
  have hreg' := step_registered hE h hi.registered
  by_cases hc : a.ctx = c
  · subst hc
    cases h with
    | @tau d q q₁ hq ht =>
      refine ⟨os, ⟨hl', hk', hreg', fun q' hq' => ?_⟩, .other rfl⟩
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
      subst this
      rcases hi.stands q hq with ⟨hu, hg⟩ | ⟨h | h | h, -⟩
      · exact .inl ⟨by rw [tauStep_phase ht]; exact hu, stands_tau hb hg ht⟩
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
    | @complete q hq hph =>
      refine ⟨os, ⟨hl', hk', hreg', fun q' hq' => ?_⟩, .other rfl⟩
      have : q' = { q with phase := .completed } := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
      subst this
      rcases hi.stands q hq with ⟨hu, -⟩ | ⟨-, h⟩
      · rw [hph] at hu; exact hu.elim
      · exact .inr ⟨.inr (.inl rfl), h⟩
    | failed => exact (by assumption : Empty).elim
    | @op d q r o out hq hr ho hout =>
      cases r with
      | ext x => exact x.elim
      | core dm =>
        obtain ⟨w, hs, hw, hlb, hf, hrt⟩ := id hout
        have hself : ∀ q', (σ.next d ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q d = some q' → dm ≠ .finish ∧ q' = resumeDone P q w.1 w.2 := by
          intro q' hq'
          have hq' := (next_core hr hout (st := out.st)).symm.trans hq'
          split at hq'
          · cases hq'
          · rename_i hn
            exact ⟨fun h => hn (by rw [h]; rfl), by rw [hs.2.2.2.2.2]; exact (Option.some.inj hq').symm⟩
        have hrec : (⟨.op d (.core dm) o out.lbls ((P.brings q σ.st.S out).map Prod.fst), σ.st, out.st⟩ : Rec Θ Empty) = Rec.of d dm o σ.st out.st := by
          rw [hlb, brings_recorded hr hf]; rfl
        have hown : based d (⟨.op d (.core dm) o out.lbls ((P.brings q σ.st.S out).map Prod.fst), σ.st, out.st⟩ : Rec Θ Empty) b = extend [Rec.of d dm o σ.st out.st] b := by
          rw [hrec]; exact ite_eq_left Rec.of_own
        rcases hi.stands q hq with ⟨hu, hg⟩ | ⟨h | h | h, hos⟩
        · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
          · have hos := stands_boot hg hx.2.2
            subst hos
            have hdm : dm = P.epilogue := by
              obtain ⟨h₁, h₂, h₃⟩ := hx
              obtain ⟨ph, env, pay, cur, k, nx⟩ := q
              simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; rfl
            subst hdm
            have hnc := epilogue_not_call P
            refine ⟨[], ⟨hl', hk', hreg', fun q' hq' => .inr ⟨?_, rfl⟩⟩, .own hrec (.stays hnc.1 hnc.2)⟩
            rw [(hself q' hq').2, resume_epilogue hx]
            cases P.status
            · exact .inl rfl
            · exact .inr (.inr rfl)
          · by_cases hfin : dm = .finish
            · -- the C7 of the context
              subst hfin
              exact ⟨logged _ os, ⟨hl', hk', hreg', fun q' hq' => absurd rfl (hself q' hq').1⟩, .own hrec (.stays nofun nofun)⟩
            obtain ⟨os', ht, hst⟩ := stands_op hT hrel hv hi.kernel hg hu hr hx hfin (fun cl x F t hc hen => hρ _ (.head _) rfl (launches_only (.op hq hr ho hout) hq hu hc) q cl x F t hq hc hen) ho hs
            refine ⟨os', ⟨hl', hk', hreg', fun q' hq' => .inl ?_⟩, .own hrec (by have := hrec ▸ ht; exact this)⟩
            rw [(hself q' hq').2]
            have hph := (resume_phase (P := P) hu (request_skip hr hx) (.done w.1 w.2)).1
            exact ⟨by rw [show resumeDone P q w.1 w.2 = resume P q (.done w.1 w.2) from rfl, hph]; exact hu, Eq.mpr (congrArg (fun b => Stands T m d D₀ Out₀ b os' (resumeDone P q w.1 w.2) out.st) hown) hst⟩
        · simp [request, h] at hr
        · simp [request, h] at hr
        · subst hos
          have hdm := Req.core.inj (delivered_ask h hr).2.2
          subst hdm
          refine ⟨[], ⟨hl', hk', hreg', fun q' hq' => .inr ⟨.inl ?_, rfl⟩⟩, .own hrec (.stays nofun nofun)⟩
          rw [(hself q' hq').2, resume_delivered h]
  · have hbase : based c (⟨a, σ.st, σ'.st⟩ : Rec Θ Empty) b = b := by
      unfold based Rec.ownOp
      cases a with
      | op d r => cases r with
        | core => exact ite_eq_right (by simpa [Act.ctx] using hc)
        | ext => rfl
      | _ => rfl
    rw [hbase]
    refine ⟨os, ⟨hl', hk', hreg', fun q' hq' => ?_⟩, .other ?_⟩
    · rw [step_keeps hE h hc hi.registered] at hq'
      rcases hi.stands q' hq' with ⟨hu, hg⟩ | h
      · exact .inl ⟨hu, stands_rely hrel hg (hR hc)⟩
      · exact .inr h
    · unfold Rec.ownOp
      cases a with
      | op d r => cases r with
        | core => exact decide_eq_false hc
        | ext => rfl
      | _ => rfl

/-- The same without a history of the base activation: the entry of a program in which no other context is judged. -/
theorem modular_step (hdd : DDSound Θ.ks.toK) (hT : D₀.table = T) (hv : TableOK T m P) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os : List (OpenCall Θ)}
    (hi : Holding T m c D₀ Out₀ [] σ os) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hR : a.ctx ≠ c → T.rely c σ.st σ'.st) (hρ : Enrolled T.cast P c [(σ, a)]) :
    ∃ os', Holding T m c D₀ Out₀ [] σ' os' ∧ Turned T.crew c ⟨a, σ.st, σ'.st⟩ os os' := by
  have := modular_step_at hdd (hT ▸ D₀.follows) (by subst hT; exact fun _ _ h => h) hv (.inl rfl) hi h hR hρ
  rwa [based_nil] at this

/-- **On every prefix of every execution** (B1.7, B4.3, B4.8): from a configuration where `c` stands without open invocation, in which the other contexts respect the
interference of the table, `c` stands on its open invocations, whose histories are the actual ones. The proof follows the transitions one by one: it supposes neither the
termination nor the success of a call. -/
theorem modular_run (hdd : DDSound Θ.ks.toK) (hv : TableOK D₀.table m P) {σ₀ : Config (Ctl Θ Empty)} (h₀ : Holding D₀.table m c D₀ Out₀ [] σ₀ [])
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ))
    (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h) : ∃ os, Holding D₀.table m c D₀ Out₀ [] σ os ∧ Tracked D₀.crew c (records h σ.st) os := by
  have key : ∀ {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h s' → ∀ {σ₁ σ : Config (Ctl Θ Empty)}
      {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)}, s = .running σ₁ → s' = .running σ → Holding D₀.table m c D₀ Out₀ [] σ₁ os → Tracked D₀.crew c rs os →
      Respects (D₀.at []) c h s' → Enrolled D₀.cast P c h → ∃ os', Holding D₀.table m c D₀ Out₀ [] σ os' ∧ Tracked D₀.crew c (rs ++ records h σ.st) os' := by
    intro s s' h hr
    induction hr with
    | nil => intro σ₁ σ rs os e e' hi ht _ _; cases e; cases e'; exact ⟨os, hi, by simpa [records] using ht⟩
    | @cons σ₂ a s₁ s₂ h hst hr ih =>
      intro σ₁ σ rs os e e' hi ht hR hρ
      cases e
      cases s₁ with
      | stopped σ₃ => obtain ⟨-, rfl⟩ := hr.stopped; cases e'
      | running σ₃ =>
        have hrel : (a.ctx ≠ c → D₀.rely c σ₂.st σ₃.st) ∧ Respects (D₀.at []) c h s₂ := by
          cases hr with
          | nil => exact ⟨fun hc => hR hc _ rfl, trivial⟩
          | cons _ _ => exact hR
        obtain ⟨os₁, hi₁, ht₁⟩ := modular_step hdd rfl hv hi hst hrel.1 (Enrolled.left (h₁ := [(σ₂, a)]) (h₂ := h) hρ)
        obtain ⟨os', hi', ht'⟩ := ih rfl e' hi₁ (.snoc ht ht₁) hrel.2 (Enrolled.right (h₁ := [(σ₂, a)]) (h₂ := h) hρ)
        refine ⟨os', hi', ?_⟩
        subst e'
        have := records_cons (σ := σ₂) (a := a) hr
        rw [show sharedAt (RunState.running σ) = σ.st from rfl] at this
        rw [this]
        rwa [List.append_assoc] at ht'
  exact (key hr rfl rfl h₀ .nil hR hρ).imp fun os h => ⟨h.1, by simpa using h.2⟩

/-! ## The conclusions on an execution -/

variable (P) in
/-- The premises at the start of a plan that is judged with a table (B1.7, B4.3): those of `derive_run`, the verification of each contract of the table, and the kernel
invariant, which every configuration that the machine reaches from the initial one satisfies. -/
structure Launched (m : Mach) (c : Nat) (D₀ : Dom Θ Empty) (Out₀ : Outs D₀) (A : D₀.Fact) (p : Plan Θ Empty) (σ₀ : Config (Ctl Θ Empty)) : Prop where
  backed : TableOK D₀.table m P
  starts : Starts D₀ (Ext.empty Θ) m c A p Out₀ σ₀
  kernel : KInvCA σ₀.st.S
  /-- The identities that the state names exist (B1.4.2–5), which every configuration that the machine reaches from the initial one satisfies too. -/
  ids : IdsBound σ₀.st.S

theorem Launched.holding {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ : Config (Ctl Θ Empty)} (h : Launched P m c D₀ Out₀ A p σ₀) : Holding D₀.table m c D₀ Out₀ [] σ₀ [] := by
  obtain ⟨⟨O, hj, hd⟩, hl, q₀, hq₀, hu, hc, hk, hp⟩ := id h.starts
  refine ⟨hl, h.kernel, h.starts.registered, fun q hq => .inl ?_⟩
  cases Option.some.inj (hq₀.symm.trans hq)
  refine ⟨hu, .entry (by rw [hk]; rfl) ?_⟩
  unfold HoldsAt; rw [hc]
  exact ⟨A, Out₀, O, hj, hd, by rw [hk]; exact hp, by rw [hk]; exact .refl _⟩

/-- What the modular judgment establishes at a configuration, for the control `q` of `c` and the records `rs` since the start (B1.2, B2.1.4, B4.3, B4.6). -/
structure Modular (T : Table Θ Empty) (P : Program Θ Empty) (c : Nat) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) (q : Ctl Θ Empty) (os : List (OpenCall Θ)) : Prop where
  /-- Each request is legal, but that of the epilogue of the entry and the C7 of a created context (B7.11), which come after the base activation: the operations of the plans, the creations, the O6 of the calls, the final O4, the O7 of the invocations. -/
  legal : ∀ d, request P q = some (.core d) → ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) → d ≠ .finish → Legal c d σ.st
  /-- No O14 fails. -/
  noFail : ∀ d, request P q = some (.core d) → ¬ Fails c d σ.st
  /-- No rejected request is pending, unless it is that of the epilogue, or the C7 of a created context. -/
  noReject : Pending P (Ext.empty Θ) σ c .reject → (q.phase = .entry ∨ q.phase = .body) ∧ q.cur = .run .skip ∧ q.kont = []
  /-- The open invocations are those of the control, the most recent first, by the frame of each. -/
  frames : os.map (·.1.frame) = q.calls
  /-- Each one has the contract that the table gives to the function of its delimiter. -/
  contracts : Named T os (framesOf q.kont)
  /-- The history of each one is the actual one since its O6, whose public condition its operands satisfied. -/
  actual : ∀ x ∈ os, ∃ rs₁ r₀ rs₂, rs = rs₁ ++ r₀ :: rs₂ ∧ (∃ F : Func Θ Empty, ∃ o, r₀ = Rec.of c (x.1.enter F) o x.1.st r₀.post) ∧ x.1.ctx = c ∧
    Admits (Θ := Θ) x.1.pact.sig c x.1.args x.1.st ∧ x.2 = (r₀ :: rs₂).filter (·.ownOp c)
  /-- Each one satisfies the relation of its contract on this history. -/
  during : ∀ x ∈ os, x.1.During x.2
  /-- Two operations of each one are separated by the interference of the table only (B7.1). -/
  paced : ∀ x ∈ os, Paced (T.rely c) x.1.st x.2 σ.st
  /-- The control is not stuck on a local head: without a local step it issues a request, is at a stop, or is at an exit of the whole plan. No transfer leaves an
  invocation. -/
  local_ : tauStep q = none → (∃ r, request P q = some r) ∨ q.cur = .run .trap ∨ (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w))

/-- The user code of a judged control is not stuck on a local head (B1.7, B4.3). -/
theorem stands_local (hb : Grounded b) (hT : D₀.Follows T) (hv : TableOK T m P) {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ b os q st) (hu : q.phase.User)
    (ht : tauStep q = none) : (∃ r, request P q = some r) ∨ q.cur = .run .trap ∨ (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w)) := by
  have call : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} {cl : Call}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st →
      q.cur = .run (.call cl) → ∃ r, request P q = some r := by
    intro D fr Out b cl hT h hc
    obtain ⟨K, F, t, lam, B, O₁, -, -, hV, hen, -⟩ := call_point hT hv h hc
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc hen; subst hc
    cases ph <;> first | exact hu.elim | exact ⟨_, by simp only [request, hen]; rfl⟩
  have launch : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} {cl : Call} {x : Option Nat}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st →
      q.cur = .run (.launch cl x) → ∃ r, request P q = some r := by
    intro D fr Out b cl x hT h hc
    obtain ⟨K, F, t, B, O₁, -, -, hV, hen, -⟩ := launch_point hT hv h hc
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc hen; subst hc
    cases ph <;> first | exact hu.elim | exact ⟨_, by simp only [request, hen]; rfl⟩
  cases h with
  | entry h₁ h₂ =>
    rcases holdsAt_local (P := P) hb h₂ hu ht with h | h | ⟨cl, K, h, -⟩ | ⟨cl, x, K, h, -⟩ | h | ⟨_, _, _, -, -, h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl (call hT h₂ h)
    · exact .inl (launch hT h₂ h)
    · exact .inr (.inr h)
    · exact h.elim
  | body h₁ h₂ h₃ h₄ h₅ h₆ _ h₇ =>
    rcases holdsAt_local (P := P) (.inr ⟨_, rfl⟩) h₆ hu ht with h | h | ⟨cl, K, h, -⟩ | ⟨cl, x, K, h, -⟩ | h | ⟨w, _, _, -, -, -, B, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl (call h₁.pacts h₆ h)
    · exact .inl (launch h₁.pacts h₆ h)
    · exact .inr (.inr h)
    · rw [h₁.closed w] at h; cases h
  | sent _ _ h₃ h₄ =>
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at h₃ h₄; subst h₃; subst h₄
    cases ph <;> first | exact hu.elim | exact .inl ⟨_, rfl⟩

theorem waits_frames {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} {os : List (OpenCall Θ)} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    os.map (·.1.frame) = (framesOf k).map (·.frame) := by
  have skip : ∀ k : List (Kont Θ Empty), framesOf k = framesOf (callersOf k) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => cases a <;> first | rfl | exact ih
  induction hw with
  | entry _ h₁ => rw [skip, h₁]; rfl
  | nested _ _ h₃ h₄ _ _ _ _ _ _ _ _ _ ih => rw [skip, h₃]; simp only [framesOf, List.map_cons, ih, h₄.1]

theorem stands_frames {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ b os q st) : os.map (·.1.frame) = q.calls := by
  have skip : ∀ k : List (Kont Θ Empty), framesOf k = framesOf (callersOf k) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => cases a <;> first | rfl | exact ih
  unfold Ctl.calls
  cases h with
  | entry h₁ => rw [skip, h₁]; rfl
  | body _ _ h₃ h₄ _ _ _ h₇ => rw [skip, h₃]; simp only [framesOf, List.map_cons, waits_frames h₇, h₄.1]
  | sent _ _ _ h₄ h₅ _ _ _ _ _ h₁₀ => rw [h₄]; simp only [framesOf, List.map_cons, waits_frames h₁₀, h₅.1]

theorem waits_named {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} {os : List (OpenCall Θ)} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    Named T os (framesOf k) := by
  have skip : ∀ k : List (Kont Θ Empty), framesOf k = framesOf (callersOf k) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => cases a <;> first | rfl | exact ih
  induction hw with
  | entry _ h₁ => rw [skip, h₁]; trivial
  | nested _ _ h₃ h₄ _ _ _ _ _ _ _ _ _ ih => rw [skip, h₃]; exact ⟨⟨h₄.1, h₄.2.2⟩, ih⟩

theorem stands_named {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ b os q st) : Named T os (framesOf q.kont) := by
  have skip : ∀ k : List (Kont Θ Empty), framesOf k = framesOf (callersOf k) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => cases a <;> first | rfl | exact ih
  cases h with
  | entry h₁ => rw [skip, h₁]; trivial
  | body _ _ h₃ h₄ _ _ _ h₇ => rw [skip, h₃]; exact ⟨⟨h₄.1, h₄.2.2⟩, waits_named h₇⟩
  | sent _ _ _ h₄ h₅ _ _ _ _ _ h₁₀ => rw [h₄]; exact ⟨⟨h₅.1, h₅.2.2⟩, waits_named h₁₀⟩

theorem holding_modular (hT : D₀.Follows T) (hv : TableOK T m P) (hb : Grounded b) {σ : Config (Ctl Θ Empty)} {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)} (hi : Holding T m c D₀ Out₀ b σ os)
    (ht : Tracked T.crew c rs os) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) : Modular T P c rs σ q os := by
  rcases hi.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
  · refine ⟨fun d hr hx hf => (stands_request hT hv hi.kernel hg hu hr hx fun h => hf (Req.core.inj h)).1, fun d hr => ?_, ?_, stands_frames hg, stands_named hg, ht.actual, stands_during hg, stands_paced hg, stands_local hb hT hv hg hu⟩
    · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
      · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        obtain ⟨h₁, h₂, h₃⟩ := hx
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; exact epilogue_not_fails P c σ.st
      · by_cases hf : d = .finish
        · subst hf; exact id
        · exact (stands_request hT hv hi.kernel hg hu hr hx fun h => hf (Req.core.inj h)).2 d rfl
    · rintro ⟨q', r, hq', hr, hrej⟩
      rw [hq] at hq'; cases hq'
      by_cases hf : r = .core .finish
      · subst hf; exact ⟨.inr (finish_end hr).1, (finish_end hr).2⟩
      · have := Classical.byContradiction fun hx => hrej (stands_request hT hv hi.kernel hg hu hr hx hf).1
        exact ⟨.inl this.1, this.2⟩
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim

/-- **Modular correctness on every finite prefix** (B1.7, B4.3, B4.8; B4-O13, O20). For a plan judged against a table whose contracts are those of verified functions,
recursion included: on every prefix of every execution in which the other contexts respect the interference of the table, each request of the context is legal, no O14 fails,
no rejected request is pending, and each open invocation satisfies the relation of its contract on its actual history. Nothing is concluded on progress. -/
theorem modular_safe (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) : ∃ os, Modular D₀.table P c (records h σ.st) σ q os := by
  obtain ⟨os, hi, ht⟩ := modular_run hdd h₀.backed h₀.holding hr hR hρ
  exact ⟨os, holding_modular D₀.follows h₀.backed (.inl rfl) hi ht hq hu⟩

/-- Inside a divergent execution (B1.7, row Repetition; B4.8): the conclusions hold at each of its configurations, without any termination or fairness. -/
theorem modular_diverges (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ : Nat → Config (Ctl Θ Empty)} {a : Nat → Act Θ Empty}
    (hd : (sem P (Ext.empty Θ) m).Diverges σ a) (h₀ : Launched P m c D₀ Out₀ A p (σ 0)) (hR : ∀ n, (a n).ctx ≠ c → D₀.rely c (σ n).st (σ (n + 1)).st) (hρ : ∀ n, Enrolled D₀.cast P c [(σ n, a n)]) (n : Nat) :
    ∃ os rs, Tracked D₀.crew c rs os ∧ ∀ q, (σ n).Q c = some q → q.phase.User → Modular D₀.table P c rs (σ n) q os := by
  have key : ∀ n, ∃ os rs, Holding D₀.table m c D₀ Out₀ [] (σ n) os ∧ Tracked D₀.crew c rs os := by
    intro n
    induction n with
    | zero => exact ⟨[], [], h₀.holding, .nil⟩
    | succ n ih =>
      obtain ⟨os, rs, hi, ht⟩ := ih
      obtain ⟨os', hi', ht'⟩ := modular_step hdd rfl h₀.backed hi (hd n) (hR n) (hρ n)
      exact ⟨os', _, hi', .snoc ht ht'⟩
  obtain ⟨os, rs, hi, ht⟩ := key n
  exact ⟨os, rs, ht, fun q hq hu => holding_modular D₀.follows h₀.backed (.inl rfl) hi ht hq hu⟩

/-- **A stop is one that each open contract permits, on its actual history** (B4.3, "a classification of stops"; B1-D01; B4-O13), and that the entry permits. A rejection is not a
stop, and a prefix that is cut has none: the premise is the transition of the `trap`. -/
theorem modular_stop (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    (hs : Step P (Ext.empty Θ) m σ (.trap c) (.stopped σ')) : ∃ q os, σ.Q c = some q ∧ q.cur = .run .trap ∧ Modular D₀.table P c (records h σ.st) σ q os ∧
      (∀ x ∈ os, x.1.Halts x.2 .trap) ∧ ∃ L, D₀.stops L .trap := by
  obtain ⟨os, hi, ht⟩ := modular_run hdd h₀.backed h₀.holding hr hR hρ
  cases hs with
  | @trap _ q hq hu hc =>
    rcases hi.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
    · exact ⟨q, os, hq, hc, holding_modular D₀.follows h₀.backed (.inl rfl) hi ht hq hu, (stands_halts hg hc).1, (stands_halts hg hc).2.imp fun _ h => h.2⟩
    · rw [h] at hu; exact hu.elim
    · rw [h] at hu; exact hu.elim
    · rw [h] at hu; exact hu.elim

/-- **The exhaustion of the stack in a judged program** (B4.3; B5.7.1): it happens at a call, before its O6, which is legal; the configuration is kept, with the open invocations as they are, and
none of them is that of the function that was to be entered. The entry and each open contract permit it, and no contract is asked for it. -/
theorem modular_exhausted (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    (hs : Step P (Ext.empty Θ) m σ (.exhausted c) (.stopped σ')) : σ' = σ ∧ ∃ q os cl F t, σ.Q c = some q ∧ q.cur = .run (.call cl) ∧ P.entering q.env cl = some (F, t) ∧
      Legal c (.enter (t.ceded F.sig) F.frame : Demand Θ) σ.st ∧ Modular D₀.table P c (records h σ.st) σ q os ∧
      (∀ x ∈ os, x.1.Halts x.2 .exhausted) ∧ os.map (·.1.frame) = q.calls ∧ σ.st.S.nF ∉ q.calls := by
  obtain ⟨os, hi, ht⟩ := modular_run hdd h₀.backed h₀.holding hr hR hρ
  cases hs with
  | @exhausted _ q ps s hq hreq hl =>
    obtain ⟨hu, cl, F, t, hc, hen, rfl, rfl⟩ := enter_call hreq
    have hm := holding_modular D₀.follows h₀.backed (.inl rfl) hi ht hq hu
    refine ⟨rfl, q, os, cl, F, t, hq, hc, hen, hl, hm, exhaustion_permitted os, hm.frames, fun hn => ?_⟩
    -- the frames of the open calls exist
    obtain ⟨-, hl₀, q₀, hq₀, hu₀, -, hk₀, -⟩ := h₀.starts
    have hstk := (run_stack (Ext.empty_lawful m) hdd Ext.empty_keepsFrames hr hl₀ h₀.kernel hq₀ hu₀.begun (base := σ₀.st.S.stk c) (by unfold Ctl.calls; rw [hk₀]; rfl) q hq hu).2
    have hstk : σ.st.S.stk c = q.calls ++ σ₀.st.S.stk c := hstk
    exact Nat.lt_irrefl _ (hi.kernel.1.1.1.bound _ (SC.mem_frames_of (c := c) (by rw [hstk]; exact List.mem_append_left _ hn)))

/-- **Each resumption has the relation of its outcome** (B4.3, "Outcome relations"; B4.6.1, step 5; B5.1.1; B4-O13, O14). When the O7 of an invocation succeeds, the state after it gives an
outcome, the return or the alternative that the destination carries, and the relation of its
contract for this outcome holds between the state before its O6 and the state after this O7, on its actual history; the caller has its suspended bindings, payload and continuations, and the
rest of its plan is derived again from the fact that this relation gives (`Holding`). -/
theorem modular_resumes (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) :
    ∃ (e : Engaged Θ Empty) (h' : Past Θ Empty) (os : List (OpenCall Θ)) (q q' : Ctl Θ Empty) (I : Invocation) (k : List (Kont Θ Empty)), σ.Q c = some q ∧ σ'.Q c = some q' ∧
      Modular D₀.table P c (records h σ.st) σ q ((e, h') :: os) ∧ q.kont = .frame I :: k ∧ I.frame = e.frame ∧ D₀.pacts I.fn = some e.pact ∧
      q' = { q with env := I.env, pay := I.pay, kont := k } ∧ (∃ i, e.Gives σ'.st i ∧ e.Post D₀.crew i (h' ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st) ∧
      Holding D₀.table m c D₀ Out₀ [] σ' (logged (Rec.of c .exit o σ.st σ'.st) os) := by
  obtain ⟨os, hi, ht⟩ := modular_run hdd h₀.backed h₀.holding hr hR hρ
  obtain ⟨os', hi', ht'⟩ := modular_step hdd rfl h₀.backed hi hs (fun h => absurd rfl h) (List.forall_mem_cons.2 ⟨fun _ hl => hl.elim, nofun⟩)
  cases hs with
  | @op _ q _ _ out hq hreq ho hout =>
    obtain ⟨w, hsu, hw, hlb, hf, hrt⟩ := id hout
    rcases hi.stands q hq with ⟨hu, hg⟩ | ⟨h | h | h, -⟩
    · have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := by
        rintro ⟨h₁, h₂, h₃⟩
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
        exact (epilogue_not_call P).2 (Req.core.inj (Option.some.inj hreq))
      obtain ⟨I, k, hcur, hk, -, hb⟩ := (resume_frames hu hreq hx).1 _ rfl σ.st.S o
      have hres : (σ.next c ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q c = some { q with env := I.env, pay := I.pay, kont := k } := by
        rw [← hb]; exact next_core hreq hout
      cases ht' with
      | other h => simp [Rec.ownOp] at h
      | @own d' o' _ hrec hturn =>
        have hac := congrArg Rec.act hrec
        injection hac with h₁ h₂ h₃
        injection h₂ with h₂
        subst h₂; subst h₃
        have hrec' : (⟨.op c (.core .exit) o out.lbls ((P.brings q σ.st.S out).map Prod.fst), σ.st, out.st⟩ : Rec Θ Empty) = Rec.of c .exit o σ.st out.st := hrec
        cases hturn with
        | stays _ h => exact absurd rfl h
        | opens _ _ h => cases h
        | @closes e h' os₁ i hos _ hgives hpost =>
          subst hos
          have hfr := stands_frames hg
          unfold Ctl.calls at hfr
          rw [hk] at hfr
          refine ⟨e, h', os₁, q, _, I, k, hq, hres, holding_modular D₀.follows h₀.backed (.inl rfl) hi ht hq hu, hk, (List.cons.inj hfr).1.symm, (by have := stands_named hg; rw [hk] at this; exact this.1.2.1), rfl, ?_, ?_⟩
          · have := hrec' ▸ hpost; exact ⟨i, hgives, this⟩
          · have := hrec' ▸ hi'; exact this
    · simp [request, h] at hreq
    · simp [request, h] at hreq
    · cases (delivered_ask h hreq).2.2

/-- The same relation when no contract has a channel (B4.3): the only outcome is the return. -/
theorem modular_resumes_plain (hdd : DDSound Θ.ks.toK) (hch : ∀ f K, D₀.pacts f = some K → K.sig.channel = none) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ σ' : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h)
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ')) :
    ∃ (e : Engaged Θ Empty) (h' : Past Θ Empty) (os : List (OpenCall Θ)) (q q' : Ctl Θ Empty) (I : Invocation) (k : List (Kont Θ Empty)), σ.Q c = some q ∧ σ'.Q c = some q' ∧
      Modular D₀.table P c (records h σ.st) σ q ((e, h') :: os) ∧ q.kont = .frame I :: k ∧ I.frame = e.frame ∧ D₀.pacts I.fn = some e.pact ∧
      q' = { q with env := I.env, pay := I.pay, kont := k } ∧ e.Post D₀.crew .returned (h' ++ [Rec.of c .exit o σ.st σ'.st]) σ'.st ∧
      Holding D₀.table m c D₀ Out₀ [] σ' (logged (Rec.of c .exit o σ.st σ'.st) os) := by
  obtain ⟨e, h', os, q, q', I, k, g₁, g₂, g₃, g₄, g₅, g₆, g₇, ⟨i, hi, hp⟩, g₈⟩ := modular_resumes hdd h₀ hr hR hρ hs
  cases (Sig.gives_plain (hch _ _ g₆)).1 hi
  exact ⟨e, h', os, q, q', I, k, g₁, g₂, g₃, g₄, g₅, g₆, g₇, hp, g₈⟩

end

end Ern.ControlFlow
