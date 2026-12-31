import Ern.Corpus.ControlFlowAdmitted

/-!
# Control flow corpus: the depth of a recursion (test module)

The executions of `asking probe`, whose callee observes a shared leaf at each depth (B2.9.1, B4.5.1). An observation of 1 opens one more invocation, and one of 0 starts the
returns. Both values are admitted by the two machines (B1.4.6–8): the existence of these executions says nothing of their physical realization, nor of a termination.

* `depth_unbounded`: for every `n`, an execution has more than `n` open invocations;
* `depth_returns`: for every `n`, an execution opens `n + 1` invocations, each one by the previous one, and comes back to the entry with none.

The legality of each request comes from the acceptance of the program (`accepted_run`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Recursive

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

abbrev PR : Program Θa Empty := asking probe
abbrev CtlA := Ctl Θa Empty

theorem probe_resolved : PR.resolve 1 = some probe := by
  unfold Program.resolve
  have hf : (PR.funs.filter fun g => decide (g.name = 1)) = [probe] := by simp [asking, probe]
  rw [hf]; exact ite_eq_left (by decide)

/-- From every reached configuration whose control of context 0 is `q`, an execution leads to a control that satisfies `Φ`. -/
def Leads (m : Mach) (q : CtlA) (Φ : CtlA → Prop) : Prop :=
  ∀ h σ, Run (Step PR (Ext.empty Θa) m) (.running PR.init) h (.running σ) → σ.Q 0 = some q →
    ∃ h' σ' q', Run (Step PR (Ext.empty Θa) m) (.running σ) h' (.running σ') ∧ σ'.Q 0 = some q' ∧ Φ q'

section
variable {m : Mach} {q q' : CtlA} {Φ Ψ : CtlA → Prop}

theorem Leads.here (h : Φ q) : Leads m q Φ := fun _ σ _ hq => ⟨[], σ, q, .nil _, hq, h⟩

theorem Leads.trans (h : Leads m q Φ) (h' : ∀ q', Φ q' → Leads m q' Ψ) : Leads m q Ψ := fun k σ hr hq => by
  obtain ⟨h₁, σ₁, q₁, hr₁, hq₁, hΦ⟩ := h k σ hr hq
  obtain ⟨h₂, σ₂, q₂, hr₂, hq₂, hΨ⟩ := h' q₁ hΦ _ σ₁ (hr.append hr₁) hq₁
  exact ⟨_, σ₂, q₂, hr₁.append hr₂, hq₂, hΨ⟩

theorem Leads.tau (ht : tauStep q = some q') (h : Leads m q' Φ) : Leads m q Φ := fun k σ hr hq => by
  have hs : Step PR (Ext.empty Θa) m σ (.tau 0) (.running (σ.next 0 ⟨some q', none⟩ σ.st)) := .tau hq ht
  obtain ⟨h₂, σ₂, q₂, hr₂, hq₂, hΦ⟩ := h _ _ (hr.append (.cons hs (.nil _))) (by simp [Config.next, CtlChange.apply, setAt])
  exact ⟨_, σ₂, q₂, .cons hs hr₂, hq₂, hΦ⟩

/-- An operation with an admissible observation goes on: the program is accepted, so the request is legal. -/
theorem Leads.op {d : Demand Θa} {o : Obs} (hreq : request PR q = some (.core d)) (he : ∀ st, Enabled d st) (ho : ∀ st, Adm m d st o)
    (h : ∀ S, Leads m (resumeDone PR q (result S d o).1 (result S d o).2) Φ) (hstay : d.Stays := by trivial) : Leads m q Φ := fun k σ hr hq => by
  obtain ⟨hl, hf⟩ := (accepted_run (probe_accepted m) hr (accepted_unlaunched (probe_accepted m) (fun _ => rfl) hr)).2 q d hq hreq
  have hs := step_core (E := Ext.empty Θa) hstay hq hreq hl (he σ.st) hf (ho σ.st)
  obtain ⟨h₂, σ₂, q₂, hr₂, hq₂, hΦ⟩ := h σ.st.S _ _ (hr.append (.cons hs (.nil _))) (by simp [Config.next, CtlChange.apply, setAt])
  exact ⟨_, σ₂, q₂, .cons hs hr₂, hq₂, hΦ⟩

/-- A transfer goes on, whatever the values that it conveys (B8.3): the control receives none of them. -/
theorem Leads.transfers {a p r d : Nat} (hreq : request PR q = some (.core (.transfer a p r d)))
    (h : ∀ S, Leads m (resumeDone PR q (result S (.transfer a p r d : Demand Θa) .none).1 (result S (.transfer a p r d : Demand Θa) .none).2) Φ) : Leads m q Φ := fun k σ hr hq => by
  obtain ⟨hl, hf⟩ := (accepted_run (probe_accepted m) hr (accepted_unlaunched (probe_accepted m) (fun _ => rfl) hr)).2 q _ hq hreq
  obtain ⟨o, ho⟩ := relays_inhabited (Demand.relayed σ.st.S (.transfer a p r d : Demand Θa))
  have hs := step_core (m := m) (E := Ext.empty Θa) (show Demand.Stays (.transfer a p r d : Demand Θa) from trivial) hq hreq hl (show Enabled (.transfer a p r d : Demand Θa) σ.st from trivial) hf ⟨ho, trivial⟩
  obtain ⟨h₂, σ₂, q₂, hr₂, hq₂, hΦ⟩ := h σ.st.S _ _ (hr.append (.cons hs (.nil _))) (by simp [Config.next, CtlChange.apply, setAt]; rfl)
  exact ⟨_, σ₂, q₂, .cons hs hr₂, hq₂, hΦ⟩

end

theorem call_request {env : Env} {k : List (Kont Θa Empty)} {nx : Nat} {cl : Call} {t : Func Θa Empty × Entering} (h : PR.entering env cl = some t) :
    request PR ⟨.entry, env, none, .run (.call cl), k, nx⟩ = some (.core (.enter (t.2.ceded t.1.sig) t.1.frame)) := by
  simp only [request, h]; rfl

/-- `n + 1` open invocations of `probe`, each one opened by the previous one, above the continuations `K` of the entry. -/
inductive Pile (K : List (Kont Θa Empty)) : Nat → List (Kont Θa Empty) → Prop where
  | one {I : Invocation} {v : Delivery} : I.due = some v → I.sent = false → Pile K 0 (.frame I :: K)
  | more {n : Nat} {I : Invocation} {v : Delivery} {k : List (Kont Θa Empty)} : I.due = some v → I.sent = false → Pile K n k → Pile K (n + 1) (.frame I :: .block 9 none :: k)

theorem Pile.depth {K : List (Kont Θa Empty)} {n : Nat} {k : List (Kont Θa Empty)} (h : Pile K n k) : (framesOf k).length = n + 1 + (framesOf K).length := by
  induction h with
  | one => simp [framesOf]; omega
  | more _ _ _ ih => simp only [framesOf, List.length_cons, ih]; omega

/-- The control starts an activation of `probe`, or has completed its plan, above the continuations `k`. -/
def Opens (k : List (Kont Θa Empty)) (q : CtlA) : Prop := ∃ (a p b x r D nx : Nat) (t : Entering), t = ⟨[(0, .desig b x)], [], some (r, D)⟩ ∧
  q = ⟨.entry, probe.env a p t, none, .run (probe.code a p t), k, nx⟩
def Ends (k : List (Kont Θa Empty)) (q : CtlA) : Prop := ∃ (env : Env) (pay : Option LVal) (nx : Nat), q = ⟨.entry, env, pay, .run .skip, k, nx⟩

section
variable {m : Mach} {k K' : List (Kont Θa Empty)} {Φ : CtlA → Prop}

theorem adm_none {d : Demand Θa} (h : ∀ S, Shape S d .none) (h' : ∀ st, Shape st.S d .none → Adm m d st .none) (st : Shared) : Adm m d st .none := h' st (h st.S)

theorem leaf_dom (v l : Nat) (hv : v < 100) : LeafDom Θa m l v := by cases m <;> first | exact hv | trivial

/-- The start of an activation, until the observation. -/
theorem opens_observed {q : CtlA} (hq : Opens k q) {v : Nat} (hv : v < 100)
    (h : ∀ a p b x nx (env : Env), env 10 = some (.desig b x) → env 11 = some (.desig (a + 1) (p + 1)) → env 12 = some (.data [v]) →
      Leads m ⟨.entry, env, none, .run (.cond (.var 12) ((again 10 11).plan asks) (op1 (.write (.var 11) (num 7)))), .block 9 none :: k, nx⟩ Φ) : Leads m q Φ := by
  obtain ⟨a, p, b, x, r, D, nx, t, rfl, rfl⟩ := hq
  refine .tau rfl (.tau rfl (.op (o := .none) rfl (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S => ?_))
  refine .tau rfl (.tau rfl (.tau rfl (.tau rfl (.tau rfl (.tau rfl (.op (o := .val v) rfl (fun _ => trivial) (fun _ => ⟨trivial, fun l _ => leaf_dom v l hv⟩) fun S => ?_))))))
  exact .tau rfl (h a p b x nx _ rfl rfl rfl)

/-- With an observation of 0 the activation writes its result and completes its plan. -/
theorem opens_ends {q : CtlA} {I : Invocation} (hk : k = .frame I :: K') (hq : Opens k q) : Leads m q (Ends k) := by
  subst hk
  refine opens_observed hq (v := 0) (by decide) fun a p b x nx env h10 h11 h12 => ?_
  refine .tau (q' := ⟨.entry, env, none, .run (op1 (.write (.var 11) (num 7))), .block 9 none :: .frame I :: K', nx⟩) (by simp [tauStep, Phase.User, tauCur, testOf, Opd.eval, h12, LVal.one?]) ?_
  refine .op (d := .write (a + 1) (p + 1) [7]) (o := .none) (by simp [request, Head.request, Opd.eval, h11, LVal.desig?, LVal.data?]) (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S => ?_
  exact .tau rfl (.here ⟨_, _, _, rfl⟩)

/-- With an observation of 1 the activation reborrows the leaf and its own place, and calls itself: one more invocation is open. -/
theorem opens_more {q : CtlA} (hq : Opens k q) : Leads m q fun q' => ∃ I v, I.due = some v ∧ I.sent = false ∧ Opens (.frame I :: .block 9 none :: k) q' := by
  refine opens_observed hq (v := 1) (by decide) fun a p b x nx env h10 h11 h12 => ?_
  refine .tau (q' := ⟨.entry, env, none, .run ((again 10 11).plan asks), .block 9 none :: k, nx⟩) (by simp [tauStep, Phase.User, tauCur, testOf, Opd.eval, h12, LVal.one?]) ?_
  refine .tau rfl (.tau rfl (.tau rfl ?_))
  refine .op (d := .derive b x .observe) (o := .none) (by simp [request, Head.request, Opd.eval, h10, LVal.desig?]) (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₁ => ?_
  refine .tau rfl (.tau rfl (.tau rfl (.tau rfl ?_)))
  refine .op (d := .derive (a + 1) (p + 1) .modify) (o := .none) (by
    show (Head.derive (.var 11) .modify : Head Θa Empty).request _ = _
    simp [Head.request, Opd.eval, ControlFlow.bind, resumeDone, result, h11, LVal.desig?]) (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₂ => ?_
  refine .tau rfl ?_
  -- the O6 of the nested call
  have hen : ∀ env' : Env, env' 13 = some (.desig S₁.A.length x) → env' 15 = some (.desig S₂.A.length (p + 1)) →
      PR.entering env' ((again 10 11).call asks) = some (probe, ⟨[(0, .desig S₁.A.length x)], [], some (S₂.A.length, p + 1)⟩) := fun env' h13 h15 =>
    entering_some.2 ⟨select_code.trans probe_resolved, by simp [Call.bound, Site.call, again, Site.yielded, Site.modeOf, asks, capture, desigsOf, Opd.eval, h13, h15, LVal.desig?],
      ⟨show [0].Perm [0] from .refl _, fun v hv => by rw [List.mem_singleton.1 hv]; exact rfl, rfl, rfl⟩⟩
  have hent := hen (ControlFlow.bind (ControlFlow.bind env (some 13) (some (.desig S₁.A.length x))) (some 15) (some (.desig S₂.A.length (p + 1)))) rfl rfl
  show Leads m ⟨.entry, ControlFlow.bind (ControlFlow.bind env (some 13) (some (.desig S₁.A.length x))) (some 15) (some (.desig S₂.A.length (p + 1))), none,
    .run (.call ((again 10 11).call asks)), .block 9 none :: k, nx⟩ _
  refine .op (d := .enter [S₁.A.length, S₂.A.length] probe.frame) (o := .none) (call_request hent) (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₃ => ?_
  rw [ctl_call (P := PR) (by trivial) rfl hent]
  exact .here ⟨_, _, rfl, rfl, _, _, _, _, _, _, _, _, rfl, rfl⟩

/-- A completed invocation delivers its result and leaves its frame: its caller goes on after the call. -/
theorem ends_back {q : CtlA} {I : Invocation} {v : Delivery} (hI : I.due = some v) (hs : I.sent = false) (hk : k = .frame I :: K') (hq : Ends k q) : Leads m q (Ends K') := by
  subst hk
  obtain ⟨env, pay, nx, rfl⟩ := hq
  obtain ⟨f, site, fn, ceded, env', pay', due, sent⟩ := I
  simp only at hI hs; subst hI; subst hs
  refine .transfers (a := v.a) (p := v.p) (r := v.r) (d := v.d) rfl fun S₁ => ?_
  refine .op (d := .exit) (o := .none) rfl (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₂ => ?_
  exact .here ⟨_, _, _, rfl⟩

end

section
variable {m : Mach} {K : List (Kont Θa Empty)}

/-- From an activation at the depth `n`, `j` more ones. -/
theorem deepens {n : Nat} : ∀ (j : Nat) {q : CtlA} {k : List (Kont Θa Empty)}, Pile K n k → Opens k q → Leads m q fun q' => ∃ k', Pile K (n + j) k' ∧ Opens k' q'
  | 0, _, k, hp, hq => .here ⟨k, hp, hq⟩
  | j + 1, _, _, hp, hq => (deepens j hp hq).trans fun _ ⟨_, hp', hq'⟩ => (opens_more hq').trans fun _ ⟨_, _, h₁, h₂, hq''⟩ => .here ⟨_, .more h₁ h₂ hp', hq''⟩

/-- From the end of an activation at the depth `n`, the returns to the entry. -/
theorem unwinds : ∀ {n : Nat} {q : CtlA} {k : List (Kont Θa Empty)}, Pile K n k → Ends k q → Leads m q (Ends K) := by
  intro n q k hp
  induction hp generalizing q with
  | one h₁ h₂ => exact fun hq => ends_back h₁ h₂ rfl hq
  | more h₁ h₂ _ ih => exact fun hq => (ends_back h₁ h₂ rfl hq).trans fun q' ⟨env, pay, nx, e⟩ => by subst e; exact .tau rfl (ih ⟨_, _, _, rfl⟩)

end

/-- What the entry does after its call. -/
def rest : List (Kont Θa Empty) :=
  [.seq (.seq (op1 (.readV (.var 11)) (some 16)) (.seq (op1 (.pure (.below 7) [.var 16]) (some 17)) (.cond (.var 17) .trap .skip)))]

/-- The boot, the site of the entry and its O6. -/
theorem starts_deep {m : Mach} : Leads m bootCtl fun q => ∃ k, Pile rest 0 k ∧ Opens k q := by
  refine .op (d := .bootDerive 0 [0] .observe) (o := .none) rfl (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₀ => ?_
  refine .op (d := .bootEnter [1] [(none, 0)]) (o := .none) rfl (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₀' => ?_
  refine .tau rfl (.tau rfl (.tau rfl (.tau rfl ?_)))
  refine .op (d := .derive 1 0 .observe) (o := .none) rfl (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₁ => ?_
  refine .tau rfl (.tau rfl (.tau rfl (.tau rfl ?_)))
  refine .op (d := .derive 2 1 .modify) (o := .none) rfl (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₂ => ?_
  refine .tau rfl ?_
  have hen : ∀ env' : Env, env' 13 = some (.desig S₁.A.length 0) → env' 15 = some (.desig S₂.A.length 1) →
      PR.entering env' ((again 10 11).call asks) = some (probe, ⟨[(0, .desig S₁.A.length 0)], [], some (S₂.A.length, 1)⟩) := fun env' h13 h15 =>
    entering_some.2 ⟨select_code.trans probe_resolved, by simp [Call.bound, Site.call, again, Site.yielded, Site.modeOf, asks, capture, desigsOf, Opd.eval, h13, h15, LVal.desig?],
      ⟨show [0].Perm [0] from .refl _, fun v hv => by rw [List.mem_singleton.1 hv]; exact rfl, rfl, rfl⟩⟩
  have hent := hen (ControlFlow.bind (ControlFlow.bind PR.entryEnv (some 13) (some (.desig S₁.A.length 0))) (some 15) (some (.desig S₂.A.length 1))) rfl rfl
  show Leads m ⟨.entry, ControlFlow.bind (ControlFlow.bind PR.entryEnv (some 13) (some (.desig S₁.A.length 0))) (some 15) (some (.desig S₂.A.length 1)), none,
    .run (.call ((again 10 11).call asks)), rest, 0⟩ _
  refine .op (d := .enter [S₁.A.length, S₂.A.length] probe.frame) (o := .none) (call_request hent) (fun _ => trivial) (fun _ => ⟨rfl, trivial⟩) fun S₃ => ?_
  rw [ctl_call (P := PR) (by trivial) rfl hent]
  exact .here ⟨_, .one (v := ⟨S₃.A.length + 1, S₃.P.length + 1, S₂.A.length, 1⟩) rfl rfl, _, _, _, _, _, _, _, _, rfl, rfl⟩

theorem Opens.kont {k : List (Kont Θa Empty)} {q : CtlA} (h : Opens k q) : q.kont = k := by obtain ⟨_, _, _, _, _, _, _, _, -, rfl⟩ := h; rfl

/-- **The depth has no bound** (B4.5.1; B2.9.1): for every `n`, an execution of the accepted program has at least `n` open invocations, on both machines. -/
theorem depth_unbounded (m : Mach) (n : Nat) : ∃ h σ q, Run (Step PR (Ext.empty Θa) m) (.running PR.init) h (.running σ) ∧ σ.Q 0 = some q ∧ n ≤ q.depth := by
  obtain ⟨h, σ, q, hr, hq, k, hp, ho⟩ := (starts_deep.trans fun q ⟨k, hp, hq⟩ => deepens (m := m) n hp hq) [] PR.init (.nil _) rfl
  refine ⟨h, σ, q, hr, hq, ?_⟩
  unfold Ctl.depth
  rw [ho.kont, hp.depth]; omega

/-- **And it comes back** (B4.6.1): for every `n`, an execution opens `n + 1` invocations, each one by the previous one, and then returns from all of them; the entry goes on after its call,
with no open invocation. -/
theorem depth_returns (m : Mach) (n : Nat) : ∃ h₁ σ₁ q₁ h₂ σ₂ q₂, Run (Step PR (Ext.empty Θa) m) (.running PR.init) h₁ (.running σ₁) ∧ σ₁.Q 0 = some q₁ ∧ q₁.depth = n + 1 ∧
    Run (Step PR (Ext.empty Θa) m) (.running σ₁) h₂ (.running σ₂) ∧ σ₂.Q 0 = some q₂ ∧ q₂.cur = .run .skip ∧ q₂.kont = rest ∧ q₂.depth = 0 := by
  obtain ⟨h, σ, q, hr, hq, k, hp, ho⟩ := (starts_deep.trans fun q ⟨k, hp, hq⟩ => deepens (m := m) n hp hq) [] PR.init (.nil _) rfl
  have hk : ∃ I K', k = .frame I :: K' := by
    generalize 0 + n = N at hp
    cases hp <;> exact ⟨_, _, rfl⟩
  obtain ⟨I, K', hk⟩ := hk
  obtain ⟨h₂, σ₂, q₂, hr₂, hq₂, env, pay, nx, rfl⟩ := ((opens_ends hk ho).trans fun q' hq' => unwinds hp hq') h σ hr hq
  refine ⟨h, σ, q, h₂, σ₂, _, hr, hq, ?_, hr₂, hq₂, rfl, rfl, rfl⟩
  unfold Ctl.depth
  rw [ho.kont, hp.depth]; simp [rest, framesOf]

end Ern.Corpus.ControlFlow.Recursive
