import Ern.ControlFlow.Outcomes
import Ern.ControlFlow.Located
import Ern.ControlFlow.Capacity
import Ern.ControlFlow.Reasons

/-!
# The programs without status, without channel and without exhaustion (B1.6; B4.3; B5.7.1; B5.9.1)

An entry that declares no status and a contract without a channel keep the statements that they had before these forms, and so does a stop that is an executed `trap`. Each theorem of this module is the special case of the one that it names, with the text of this domain.
`modular_resumes_plain`, `modular_covered_plain` and `located_plain` are next to theirs. The theorems `*_unread` keep the statements that the transitions had before the read of a pointer field,
and the theorems `*_named` those of a call that names its function, under a table without private association.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## An entry without status (B1.6) -/

/-- `request_position` (B1.6), for a control that has no status to deliver. -/
theorem request_position_absent {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hst : P.status = none) (hd : q.phase ≠ .delivered) (h : request P q = some r) :
    (∃ n, q.phase = .prep n ∧ (n < P.prep.length ∧ (∃ s g m, r = .core (.bootDerive s g m)) ∨ P.prep.length ≤ n ∧ r = .core (.bootEnter P.params P.locals))) ∨
    (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
    (q.phase.User ∧ (q.cur = .run .skip → q.Ending) ∧ ¬ r.IsBoot) := by
  rcases request_position h with h | h | h | h
  · exact .inl h
  · rw [epilogue_none hst] at h; exact .inr (.inl h)
  · exact absurd h.1 hd
  · exact .inr (.inr h)

/-- The control asks neither for the creation nor for the end of a context (B7.3, B7.11): the domain of the statements on one context. -/
def Ctl.Resident (q : Ctl Θ X) : Prop := (∀ c x, q.cur ≠ .run (.launch c x)) ∧ ¬ (q.phase = .body ∧ q.cur = .run .skip ∧ q.kont = [])

/-- `request_position_plain` (B1.6), likewise. -/
theorem request_position_plain_absent {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hst : P.status = none) (hs : q.Resident) (hd : q.phase ≠ .delivered)
    (ho : ∀ A p, q.cur ≠ .opening A p) (hc : ∀ w A t, q.cur ≠ .close w A t) (h : request P q = some r) :
    (∃ n, q.phase = .prep n ∧ (n < P.prep.length ∧ (∃ s g m, r = .core (.bootDerive s g m)) ∨ P.prep.length ≤ n ∧ r = .core (.bootEnter P.params P.locals))) ∨
    (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
    (q.phase.User ∧ ((∃ hd x a f, q.cur = .run (.op hd x a f)) ∨ (∃ c, q.cur = .run (.call c)) ∨ q.cur = .run .skip ∧ q.Ending) ∧ ¬ r.IsBoot) := by
  rcases request_position_plain ho hc h with h | h | h | h
  · exact .inl h
  · rw [epilogue_none hst] at h; exact .inr (.inl h)
  · exact absurd h.1 hd
  · obtain ⟨h₁, h₂, h₃⟩ := h
    refine .inr (.inr ⟨h₁, h₂.imp_right (Or.imp_right ?_), h₃⟩)
    rintro (h | ⟨c, x, h⟩)
    · exact h
    · exact absurd h (hs.1 c x)

/-- `request_user` (B1.6), likewise. -/
theorem request_user_absent {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hst : P.status = none) (hs : q.Resident) (hu : q.phase.User) (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
      (∃ A p u d, q.cur = .opening A p ∧ A.decl.unit = some u ∧ u.request q.env = some d ∧ r = .core d) ∨
      (∃ w A e t d, q.cur = .close w A (.fin e :: t) ∧ e.request q.env = some d ∧ r = .core d) ∨
      (∃ w A u, q.cur = .close w A [] ∧ A.unit = some u ∧ r = .core (.free u.root u.auth)) ∨
      (∃ c t, q.cur = .run (.call c) ∧ P.entering q.env c = some t ∧ r = .core (.enter (t.2.ceded t.1.sig) t.1.frame)) ∨
      ∃ I k, q.cur = .run .skip ∧ q.kont = .frame I :: k ∧ r = .core I.request := by
  have := request_user hu h; rw [epilogue_none hst] at this
  rcases this with h | h | h | h | h | h | h | ⟨c, x, _, h, -⟩ | ⟨h₁, h₂, h₃, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  · exact absurd h (hs.1 c x)
  · exact absurd ⟨h₁, h₂, h₃⟩ hs.2

/-- `request_plain` (B1.6), likewise. -/
theorem request_plain_absent {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hst : P.status = none) (hs : q.Resident) (hu : q.phase.User)
    (ho : ∀ A p, q.cur ≠ .opening A p) (hc : ∀ w A t, q.cur ≠ .close w A t) (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
      (∃ c t, q.cur = .run (.call c) ∧ P.entering q.env c = some t ∧ r = .core (.enter (t.2.ceded t.1.sig) t.1.frame)) ∨
      ∃ I k, q.cur = .run .skip ∧ q.kont = .frame I :: k ∧ r = .core I.request := by
  have := request_plain hu ho hc h; rw [epilogue_none hst] at this
  rcases this with h | h | h | h | ⟨c, x, _, h, -⟩ | ⟨h₁, h₂, h₃, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact absurd h (hs.1 c x)
  · exact absurd ⟨h₁, h₂, h₃⟩ hs.2

/-- `Ctl.Tidy.request` (B2.1.4), likewise: its premise on the end of the entry holds. -/
theorem tidy_request_absent {R : Reserve} {P : Program Θ X} {q : Ctl Θ X} (hst : P.status = none) (hq : q.Tidy R) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r) :
    ∃ d, r = .core d ∧ d.Within R ∧ ∀ pr ow s, d = .alloc pr ow s → ∃ A p u, q.cur = .opening A p ∧ A.decl.unit = some u ∧ u.shape = s := hq.request hu hr fun _ => hst

/-- `At.done` (B3.6.4), likewise. -/
theorem done_absent {D : Plan Θ X} {P : Program Θ X} {n : Node} {q : Ctl Θ X} {d : Demand Θ} {S : SC} {o : Obs} (hst : P.status = none) (hs : d ≠ .finish) (h : At D n q)
    (hf : ∀ i, n.cur = .run i → D.skel.sub i ≠ some .call) (hu : q.phase.User) (hr : request P q = some (.core d)) :
    (q.phase = .entry ∧ d = .bootExit ∧ n = ⟨.done, []⟩ ∧ (resumeDone P q (result S d o).1 (result S d o).2).phase = .returned) ∨
    ∃ e ∈ D.skel.succ n, At D e.2 (resumeDone P q (result S d o).1 (result S d o).2) ∧ (resumeDone P q (result S d o).1 (result S d o).2).phase = q.phase ∧
      e.1 = match (result S d o).1 with | .normal => .ok | .casFailure => .alt := by
  have := At.done (S := S) (o := o) h hf hu hr
  rw [epilogue_none hst, hst] at this
  rcases this with h | ⟨-, h, -⟩ | h
  · exact .inl h
  · exact absurd h hs
  · exact .inr h

/-- `designated_located` (B3.6.4), likewise. -/
theorem designated_located_absent {P : Program Θ Empty} {m : Mach} {c : Nat} {Γ : Decls} {b D : Plan Θ Empty} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    {q : Ctl Θ Empty} (hst : P.status = none) (hd : Designated Γ b D) (hb : b.Formed [] false) (hr : Run (Step P (.empty Θ) m) (.running σ) h (.running σ')) (hσ : ControlLive σ) (hq : σ.Q c = some q)
    (hu : q.phase.User) (hp : q.phase ≠ .body) (hc : q.cur = .run D) (hk : q.kont = []) :
    ∃ q', σ'.Q c = some q' ∧ ((q'.phase.User ∧ ∃ n, D.Reaches n ∧ At D n q') ∨ q'.phase = .returned ∨ q'.phase = .completed) :=
  (located_plain hst hr hσ hq hu hc hk (designated_formed hd hb) (designated_callFree hd).2).resolve_left fun h => hp h.1

/-- `localRun_good` (B1.7), likewise. -/
theorem localRun_good_absent {D : FactDom Θ X} {E : Ext Θ X} {m : Mach} {c : Nat} {P : Program Θ X} (hst : P.status = none) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ₀ σ : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀) (hr : LocalRun D E m c P σ₀ σ) :
    ControlLive σ ∧ ∀ q, σ.Q c = some q → (q.phase.User ∧ Good D E m c Out q σ.st) ∨ q.phase = .returned ∨ q.phase = .completed :=
  ⟨(localRun_good hE h₀ hr).1, fun q hq => ((localRun_good hE h₀ hr).2 q hq).imp_right fun h => h.imp_right fun h => h.resolve_right fun h => h.2 hst⟩

/-- `localRun_holds` (B1.7), likewise. -/
theorem localRun_holds_absent {D : Dom Θ X} {E : Ext Θ X} {m : Mach} {c : Nat} {P : Program Θ X} (hst : P.status = none) (hN : Unbound D P) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Outs D} {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) (hr : LocalRun (D.at []) E m c P σ₀ σ) :
    ControlLive σ ∧ ∀ q, σ.Q c = some q → (q.phase.User ∧ Holds D E m c Out q σ.st) ∨ q.phase = .returned ∨ q.phase = .completed :=
  ⟨(localRun_holds hN hE h₀ hr).1, fun q hq => ((localRun_holds hN hE h₀ hr).2 q hq).imp_right fun h => h.imp_right fun h => h.resolve_right fun h => h.2 hst⟩

/-- `Ctl.Inside.request` (B2.1.4; B4.1), for an activation that owns no operand and an entry without status. -/
theorem inside_request_absent {R : IdSet} {O : Own} {P : Program Θ X} {K : List (Kont Θ X)} {q : Ctl Θ X} (hst : P.status = none) (ho : ∀ o, ¬ O.op o) (hq : q.Inside R O K)
    (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r) :
    (∃ d, r = .core d ∧ (d.Inside R ∨ q.OwnUnit O d)) ∨ Crosses K q ∧ ∃ I k, q.kont = .frame I :: k ∧ r = .core I.request := by
  rcases hq.request hu hr with ⟨d, h, h' | h' | h'⟩ | h | ⟨t, h, -⟩
  · exact .inl ⟨d, h, .inl h'⟩
  · exact .inl ⟨d, h, .inr h'⟩
  · exact (h'.none ho).elim
  · exact .inr h
  · exact absurd h.1 (by rw [hst]; nofun)

/-! ## A step that is no exhaustion (B1-D01; B5.7.1) -/

/-- `trap_ends` (B1-D01), for a stop that is not the exhaustion of the stack: it is an executed `trap`. -/
theorem trap_ends_explicit {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} (hx : ∀ c, a ≠ .exhausted c) (h : Step P E m σ a (.stopped σ')) :
    (∃ c, a = .trap c) ∧ σ' = σ ∧ a.labels = [] ∧ ∀ hist s, Run (Step P E m) (.stopped σ') hist s → hist = [] ∧ s = .stopped σ' :=
  have ⟨⟨c, hc⟩, h⟩ := trap_ends h
  ⟨⟨c, hc.resolve_right (hx c)⟩, h⟩

/-- `step_of_pending` (B1.2), for a step that is not the exhaustion of the stack. -/
theorem step_of_pending_explicit {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat} {q : Ctl Θ X} {r : Req Θ X} (hq : σ.Q c = some q) (hr : request P q = some r)
    {a : Act Θ X} (hx : a ≠ .exhausted c) {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) (hc : a.ctx = c) : (∃ o lbls new, a = .op c r o lbls new) ∨ ∃ lbls, a = .failed c r lbls :=
  (step_of_pending hq hr h hc).imp_right fun h => h.resolve_right fun h => hx h.1

/-! ## A contract without channel (B4.3; B5.1.1) -/

section

variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty} {os : List (OpenCall Θ)} {q q' : Ctl Θ Empty} {st st' : Shared}

/-- `call_point` (B4.3), for a contract without a channel: the only outcome is the return. -/
theorem call_point_returned {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} (hT : D.Follows T) (hv : TableOK T m P)
    (h : HoldsAt D (Ext.empty Θ) m c fr Out b q st) {cl : Call} (hc : q.cur = .run (.call cl)) (hch : ∀ f K, cl.fn.target q.env = some f → T.pacts f = some K → K.sig.channel = none) :
    ∃ (K : Pact Θ Empty) (F : Func Θ Empty) (t : Entering) (lam : K.Param) (B : D.Fact) (O₁ : Outs D), T.pacts F.name = some K ∧ T.assoc F.name c t st ∧ Verified T (Ext.empty Θ) m K F ∧ P.entering q.env cl = some (F, t) ∧
      Admits (Θ := Θ) K.sig c t st ∧ K.pre lam c t st ∧ (∀ h s, Paced (D.rely c) st h s → K.during lam c t st h → D.due (extend h (layersAt b q.kont))) ∧
      (∀ h, K.halts lam c t st h .trap → D.stops (extend h (layersAt b q.kont)) .trap) ∧
      (∀ h st', K.post lam c t st .returned h st' → K.Settles T.crew lam c t st .returned h st' → Paced (D.rely c) st h st' → D.γ B c (extend h (layersAt b q.kont)) ⟨q.env, q.pay, st'⟩) ∧ Kept D c B ∧ O₁ none = some B ∧
      AcceptsAt D (Ext.empty Θ) m c fr Out O₁ q.kont :=
  have ⟨K, F, t, lam, B, O₁, h₁, h₀, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := call_point hT hv h hc
  ⟨K, F, t, lam, B, O₁, h₁, h₀, h₂, h₃, h₄, h₅, h₆, h₇, fun h st' => h₈ _ h st' ((Sig.gives_plain (hch _ K (select_some.1 (entering_some.1 h₃).1).1 h₁)).2 rfl), h₉⟩

/-- `entering_some` (B4.4.1–2), for a call that names its function. -/
theorem entering_some_named {env : Env} {cl : Call} {f : Nat} (hf : cl.fn = .code f) {x : Func Θ X × Entering} {P : Program Θ X} :
    P.entering env cl = some x ↔ P.resolve f = some x.1 ∧ cl.bound env = some x.2 ∧ x.2.Fits x.1.sig := by rw [entering_some, hf, select_code]

/-- `CallOK` (B4.3, DS-B4-1), for a call that names its function: without a private association, the premise is the one on the operands, on the public condition and on the outcomes. -/
theorem callOK_named {D : Dom Θ X} {A B : D.Fact} {cl : Call} {f : Nat} (hf : cl.fn = .code f) {K : Pact Θ X} (hK : D.pacts f = some K) (ha : ∀ g c t st, D.assoc g c t st) :
    CallOK D c A cl K B ↔ ∀ L pt, D.γ A c L pt → ∃ t, cl.bound pt.env = some t ∧ Admits (Θ := Θ) K.sig c t pt.st ∧ ∃ lam, K.pre lam c t pt.st ∧
      (∀ h s, Paced (D.rely c) pt.st h s → K.during lam c t pt.st h → D.due (extend h L)) ∧ (∀ h, K.halts lam c t pt.st h .trap → D.stops (extend h L) .trap) ∧
      ∀ i h st', K.sig.Gives t st' i → K.post lam c t pt.st i h st' → K.Settles D.crew lam c t pt.st i h st' → Paced (D.rely c) pt.st h st' → D.γ B c (extend h L) ⟨pt.env, pt.pay, st'⟩ :=
  forall₃_congr fun L pt _ => exists_congr fun t => and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨⟨f, by rw [hf]; rfl, hK, ha ..⟩, h⟩⟩

/-- `call_point` (B4.3; B4.4.2, phase 6), for a call that names its function: the contract is the one of this name. -/
theorem call_point_named {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} (hT : D.pacts = T.pacts) (ha : D.assoc = T.assoc) (ht : D.tasks = T.tasks) (hρ : D.cast = T.cast) (hv : TableOK T m P)
    (h : HoldsAt D (Ext.empty Θ) m c fr Out b q st) {cl : Call} (hc : q.cur = .run (.call cl)) {f : Nat} (hf : cl.fn = .code f) :
    ∃ (K : Pact Θ Empty) (F : Func Θ Empty) (t : Entering) (lam : K.Param) (B : D.Fact) (O₁ : Outs D), T.pacts f = some K ∧ Verified T (Ext.empty Θ) m K F ∧ P.entering q.env cl = some (F, t) ∧
      Admits (Θ := Θ) K.sig c t st ∧ K.pre lam c t st ∧ (∀ h s, Paced (D.rely c) st h s → K.during lam c t st h → D.due (extend h (layersAt b q.kont))) ∧
      (∀ h, K.halts lam c t st h .trap → D.stops (extend h (layersAt b q.kont)) .trap) ∧
      (∀ i h st', K.sig.Gives t st' i → K.post lam c t st i h st' → K.Settles T.crew lam c t st i h st' → Paced (D.rely c) st h st' → D.γ B c (extend h (layersAt b q.kont)) ⟨q.env, q.pay, st'⟩) ∧ Kept D c B ∧ O₁ none = some B ∧
      AcceptsAt D (Ext.empty Θ) m c fr Out O₁ q.kont :=
  have ⟨K, F, t, lam, B, O₁, h₁, _, h₂, h₃, h₄⟩ := call_point ⟨hT, ha, ht, hρ⟩ hv h hc
  ⟨K, F, t, lam, B, O₁, by have h := ((entering_some_named hf).1 h₃).1; rwa [show F.name = f from (resolve_some h).2.1] at h₁, h₂, h₃, h₄⟩

/-! The other statements on the calls of a plan (B4.3; B4.6), for a call that names its function, and for a table without private association: `trivial` is then the association of every entry. -/

/-- `holdsAt_call` (B4.3), for a call that names its function. -/
theorem holdsAt_call_named {D : Dom Θ X} {E : Ext Θ X} {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {cl : Call} {f : Nat} (hf : cl.fn = .code f) (h : HoldsAt D E m c fr Out b q st) (hc : q.cur = .run (.call cl)) :
    ∃ (K : Pact Θ X) (A B : D.Fact) (O₁ : Outs D), D.pacts f = some K ∧ D.γ A c (layersAt b q.kont) ⟨q.env, q.pay, st⟩ ∧ CallOK D c A cl K B ∧ (∀ s, Watched D c A (.call cl K.sig s)) ∧ Kept D c B ∧ O₁ none = some B ∧ AcceptsAt D E m c fr Out O₁ q.kont := by
  obtain ⟨K, A, B, O₁, h₁, h₂⟩ := holdsAt_call h hc
  rw [hf] at h₁
  exact ⟨K, A, B, O₁, h₁, h₂⟩

/-- `holdsAt_local` (B1.7; B4.3), for a call that names its function. -/
theorem holdsAt_local_named {D : Dom Θ X} {E : Ext Θ X} {P : Program Θ X} {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} (hb : Grounded b) {q : Ctl Θ X} (hg : HoldsAt D E m c fr Out b q st) (hu : q.phase.User) (ht : tauStep q = none)
    (hn : ∀ cl, q.cur = .run (.call cl) → ∃ f, cl.fn = .code f) (hs : q.Resident) : (∃ r, request P q = some r) ∨ q.cur = .run .trap ∨ (∃ cl f K, q.cur = .run (.call cl) ∧ cl.fn = .code f ∧ D.pacts f = some K) ∨
      (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w)) ∨ ∃ w I k, q.cur = .leave w ∧ q.kont = .frame I :: k ∧ fr ∧ ∃ B, Out (some w) = some B := by
  refine (holdsAt_local (P := P) hb hg hu ht).imp_right (Or.imp_right (Or.imp ?_ fun h => h.resolve_left fun ⟨cl, x, _, h, _⟩ => hs.1 cl x h))
  rintro ⟨cl, K, h₁, f, h₂, h₃⟩
  obtain ⟨g, hg⟩ := hn cl h₁
  rw [hg] at h₂; cases h₂
  exact ⟨cl, f, K, h₁, hg, h₃⟩

/-- What a plan asks at a call that names its function does not depend on the bindings (B4.4.1). -/
theorem ask_named {P : Program Θ X} {cur : Cur Θ X} (hn : ∀ cl, cur = .run (.call cl) → ∃ f, cl.fn = .code f) (hl : ∀ cl x, cur ≠ .run (.launch cl x)) (env env' : Env) : cur.ask P env = cur.ask P env' := by
  cases cur with
  | run p =>
    cases p with
    | call cl =>
      obtain ⟨f, hf⟩ := hn cl rfl
      show (P.select env cl.fn).map _ = (P.select env' cl.fn).map _
      rw [hf, select_code, select_code]
    | launch cl x => exact absurd rfl (hl cl x)
    | _ => rfl
  | close w A t => cases t with
    | nil => rfl
    | cons x t => cases x <;> rfl
  | _ => rfl

/-- `stands_local` (B1.7; B4.3), for tables with the same associations. -/
theorem stands_local_named (hT : D₀.pacts = T.pacts) (ha : D₀.assoc = T.assoc) (ht : D₀.tasks = T.tasks) (hρ : D₀.cast = T.cast) (hv : TableOK T m P) (h : Stands T m c D₀ Out₀ [] os q st) (hu : q.phase.User) (hloc : tauStep q = none) :
    (∃ r, request P q = some r) ∨ q.cur = .run .trap ∨ (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w)) := stands_local (.inl rfl) ⟨hT, ha, ht, hρ⟩ hv h hu hloc

/-- `stands_request` (B4.3; B4.6), likewise. -/
theorem stands_request_named (hT : D₀.pacts = T.pacts) (ha : D₀.assoc = T.assoc) (ht : D₀.tasks = T.tasks) (hρ : D₀.cast = T.cast) (hv : TableOK T m P) (hk : KInvCA st.S) (h : Stands T m c D₀ Out₀ [] os q st) (hu : q.phase.User) {r : Req Θ Empty} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hfin : r ≠ .core .finish) : (reqIface (Ext.empty Θ)).Legal c r st ∧ ∀ d, r = .core d → ¬ Fails c d st := stands_request ⟨hT, ha, ht, hρ⟩ hv hk h hu hr hx hfin

/-- `stands_op` (B4.3; B4.6), likewise. -/
theorem stands_op_named (hrel : ∀ s s', T.rely c s s' → D₀.rely c s s') (hT : D₀.pacts = T.pacts) (ha : D₀.assoc = T.assoc) (ht : D₀.tasks = T.tasks) (hρ : D₀.cast = T.cast) (hv : TableOK T m P) (hk : KInvCA st.S) (h : Stands T m c D₀ Out₀ [] os q st) (hu : q.phase.User) {d : Demand Θ} (hr : request P q = some (.core d))
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hs₀ : q.Resident) {o : Obs} {w : Edge × Option LVal} (ho : Adm m d st o) (hs : Succ c d st o w st') :
    ∃ os', Turns T.crew c d (Rec.of c d o st st') st st' os os' ∧ Stands T m c D₀ Out₀ [] os' (resumeDone P q w.1 w.2) st' := 
  stands_op ⟨hT, ha, ht, hρ⟩ hrel hv hk h hu hr hx (fun e => hs₀.2 (finish_end (e ▸ hr))) (fun cl x _ _ h => absurd h (hs₀.1 cl x)) ho hs

/-- `enters_stands` (B4.3; B4.5.1), without private association. -/
theorem enters_stands_named {K : Pact Θ Empty} {F : Func Θ Empty} {t : Entering} {lam : K.Param} {I : Invocation} {k : List (Kont Θ Empty)} {o : Obs} {w : Edge × Option LVal} (ha : ∀ f c t st, T.assoc f c t st)
    (hk : KInvCA st.S) (hV : Verified T (Ext.empty Θ) m K F) (had : Admits (Θ := Θ) K.sig c t st) (hpre : K.pre lam c t st) (ho : Adm m (.enter (t.ceded F.sig) F.frame : Demand Θ) st o) (hs : Succ c (.enter (t.ceded F.sig) F.frame : Demand Θ) st o w st')
    (hq : q'.cur = .run (F.code st.S.A.length st.S.P.length t)) (he : q'.env = F.env st.S.A.length st.S.P.length t) (hy : q'.pay = none) (hkont : q'.kont = .frame I :: k) (hI : Delimits T F ⟨K, lam, c, t, st⟩ I) (hsent : I.sent = false)
    (hw : Waits T m c D₀ Out₀ [] ⟨K, lam, c, t, st⟩ I k [Rec.of c (.enter (t.ceded F.sig) F.frame) o st st'] os) :
    Stands T m c D₀ Out₀ [] ((⟨K, lam, c, t, st⟩, [Rec.of c (.enter (t.ceded F.sig) F.frame) o st st']) :: os) q' st' := enters_stands hk hV had hpre (ha ..) ho hs hq he hy hkont hI hsent hw

/-- `call_renders` (B5.6.1), for a call that names its function: the name that the frame records is this one. The invocation of `renders_start` is the same. -/
theorem entered_named {cl : Call} {f : Nat} (hf : cl.fn = .code f) {env : Env} {g : Func Θ Empty} {t : Entering} (hent : P.entering env cl = some (g, t)) : g.name = f :=
  (resolve_some ((entering_some_named hf).1 hent).1).2.1

/-- `waits_resume` (B4.3; B4.6.1), likewise. -/
theorem waits_resume_returned {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hch : e.pact.sig.channel = none) (hw : Waits T m c D₀ Out₀ [] e I k h os)
    (hp : e.Post T.crew .returned h st') (hpc : Paced (T.rely c) e.st h st') (hq : q'.cur = .run .skip) (he : q'.env = I.env) (hy : q'.pay = I.pay) (hk : q'.kont = k) : Stands T m c D₀ Out₀ [] os q' st' :=
  waits_resume hw ((Sig.gives_plain hch).2 rfl) hp hpc hq he hy hk

end

/-! ## The transitions that read no pointer field (B2.1.4; B4.5.1; B6.3.5) -/

section
variable {P : Program Θ Empty} {m : Mach} {HA HP : Nat → Prop} {O : Own} {K : List (Kont Θ Empty)} {c : Nat}

/-- `result_in` (S1 §60, §61, §71, §72), for a request that is not the read of a pointer field: its result designates what it names, what it creates, and what its pure value designates. -/
theorem result_in_unread {R : IdSet} {c : Nat} {st : Shared} {d : Demand Θ} (hn : ∀ a p s, d ≠ .follow a p s) (hq : ∀ v s, d ≠ .mutex (.acquire v s)) (hf : ∀ f vs, d = .pure f vs → (Θ.pureFn f vs).Inside R) (hd : d.Inside R ∨ ∃ pr ow s, d = .alloc pr ow s) (hk : KPre c d st) (o : Obs)
    (ha : ∀ a, st.S.A.length ≤ a → a < (effS st.S c d o).A.length → R.auth a) (hp : ∀ p, st.S.P.length ≤ p → p < (effS st.S c d o).P.length → R.place p) : PayIn R (result st.S d o).2 :=
  result_in hd hk o ha hp (fun h => h.elim (fun ⟨_, _, _, e⟩ => absurd e (hn _ _ _)) fun ⟨_, _, e⟩ => absurd e (hq _ _)) hf

/-- `ctl_step`, likewise. -/
theorem ctl_step_unread (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hn : ¬ a.Follows) (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) {q q' : Ctl Θ Empty} (hq : σ.Q a.ctx = some q)
    (hq' : σ'.Q a.ctx = some q') (hb : q.phase.Begun) (hu : q.phase.User) (hi : q.Inside (shown σ.st.S HA HP) O K) :
    (q'.phase.Begun ∧ q'.Inside (shown σ'.st.S HA HP) O K) ∨ Crosses K q := ctl_step hP h hA hPl hq hq' hb hu (fun h => absurd h hn) hi

/-- `ctl_next`, likewise. -/
theorem ctl_next_unread (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hn : ¬ a.Follows) (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q)
    (hi : q.phase.Begun ∧ (q.phase.User → q.Inside (shown σ.st.S HA HP) O K)) :
    (∀ q', σ'.Q a.ctx = some q' → q'.phase.Begun ∧ (q'.phase.User → q'.Inside (shown σ'.st.S HA HP) O K)) ∨ Crosses K q := ctl_next hP h hA hPl (fun h => absurd h hn) hq hi

/-- `others_step`, likewise. -/
theorem others_step_unread (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hn : ¬ a.Follows) (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) (hl : ¬ a.Launches) (hi : OthersIn (shown σ.st.S HA HP) c σ) :
    OthersIn (shown σ'.st.S HA HP) c σ' := others_step hP h hA hPl (fun h => absurd h hn) hi fun h => absurd h hl

/-- `allIn_step` (B2.1.4; B4.5.1), likewise. -/
theorem allIn_step_unread (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hn : ¬ a.Follows) (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hA : ∀ h, HA h → h < σ.st.S.A.length) (hPl : ∀ p, HP p → p < σ.st.S.P.length) (hk : lifeOf σ.st.S c ≠ none) (hi : AllIn (shown σ.st.S HA HP) c O K σ) :
    AllIn (shown σ'.st.S HA HP) c O K σ' ∨ a.ctx = c ∧ ∃ q, σ.Q c = some q ∧ Crosses K q := allIn_step hP h hA hPl (fun h => absurd h hn) hi hk

end

end Ern.ControlFlow
