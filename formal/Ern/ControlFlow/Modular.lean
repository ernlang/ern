import Ern.ControlFlow.Verify

/-!
# Correctness of the modular judgment on the stack of the open invocations (B1.7, B4.3, B4.6.1, B4.8)

* `OpenCall`: an open invocation, by the use of its contract, with the operations that it has done since its O6, those of its nested calls included;
* `Waits`: a suspended caller and what it relies on: the contract of the callee only. Each prefix of the callee gives one of the caller, each stop a permitted one, and each
  outcome the fact of the continuation, for its own caller in turn;
* `Stands`: the relation between a control and the open invocations. The current activation has a derivation of its rest, above the suspended ones;
* `stands_rely`, `stands_tau`, `stands_op`: it is kept by the permitted interference, by a local step and by a successful request. There is no induction on the
  termination of a call: a nested execution is followed step by step;
* `stands_request`, `stands_during`, `stands_halts`, `stands_heeds`: each request is legal, each open invocation satisfies its relation on the prefixes, each stop is
  permitted, and each request respects the result authority.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The continuations of the callers -/

/-- The continuations from the delimiter of the current invocation on (B4.6.1): none without open invocation. -/
def callersOf {X : Type} : List (Kont Θ X) → List (Kont Θ X)
  | [] => []
  | .frame I :: k => .frame I :: k
  | _ :: k => callersOf k

theorem onLexical_callers {X : Type} {f : Activation Θ X → Activation Θ X} : ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → callersOf k' = callersOf k
  | .scope A :: k, k', h => by
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h; have := onLexical_callers h'; exact this
    · cases h; rfl
  | .seq _ :: k, k', h | .loop _ :: k, k', h | .block _ _ :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h; have := onLexical_callers h'; exact this
  | .closing _ _ _ _ _ :: _, _, h | .frame _ :: _, _, h | [], _, h => by cases h

/-- A local step stays in its invocation (B2.6.1, B4.6.1). -/
theorem tauStep_callers {X : Type} {q q' : Ctl Θ X} (h : tauStep q = some q') : callersOf q'.kont = callersOf q.kont := by
  obtain ⟨-, ⟨d, p, -, rfl⟩ | ⟨env', pay', cur', k', ht, rfl⟩⟩ := tauStep_iff.1 h
  · rfl
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    show callersOf k' = callersOf k
    replace ht : tauCur env pay cur k = some (env', pay', cur', k') := ht
    unfold tauCur at ht
    split at ht
    all_goals first
      | (cases ht; done)
      | (cases ht; rfl)
      | (obtain ⟨_, -, ht⟩ := Option.map_eq_some_iff.1 ht; cases ht; rfl)
      | (split at ht <;> cases ht <;> rfl)
      | (obtain ⟨_, -, ht⟩ := Option.bind_eq_some_iff.1 ht
         obtain ⟨k₁, hk, ht⟩ := Option.map_eq_some_iff.1 ht
         cases ht; exact onLexical_callers hk)

/-- A request that neither opens nor ends an invocation stays in it. -/
theorem resumeDone_callers {X : Type} {P : Program Θ X} {q : Ctl Θ X} {e : Edge} {res : Option LVal} (hnc : ∀ cl, q.cur ≠ .run (.call cl))
    (hne : q.cur = .run .skip → ¬ q.Ending) (hu : q.phase.User) : callersOf (resumeDone P q e res).kont = callersOf q.kont := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  cases ph <;> first | exact hu.elim | skip
  all_goals
    cases cur with
    | run p =>
      cases p with
      | call cl => exact absurd rfl (hnc cl)
      | skip =>
        cases k with
        | nil => rfl
        | cons f k => cases f with
          | frame I => exact absurd (.inl ⟨I, k, rfl⟩) (hne rfl)
          | _ => rfl
      | _ => rfl
    | leave w => rfl
    | opening A p => simp only [resumeDone]; split <;> rfl
    | close w A t => cases t with
      | nil => rfl
      | cons a t => cases a <;> rfl

theorem mem_layersAt {X : Type} {l : Layer Θ X} {b : List (Layer Θ X)} (h : l ∈ b) : ∀ k : List (Kont Θ X), l ∈ layersAt b k
  | [] => h
  | .scope _ :: k | .closing _ _ _ _ _ :: k => .tail _ (mem_layersAt h k)
  | .seq _ :: k | .loop _ :: k | .block _ _ :: k => mem_layersAt h k
  | .frame _ :: _ => h

/-! ## The relation -/

variable (Θ) in
/-- An open invocation (B4.3, B4.6.1): the use of its contract, and the operations that its activation has done since its O6, those of its nested calls included. -/
abbrev OpenCall := Engaged Θ Empty × Past Θ Empty

/-- The operation `r` is added to each open history: a nested operation is one of each suspended activation too (B4.3). -/
def logged (r : Rec Θ Empty) (os : List (OpenCall Θ)) : List (OpenCall Θ) := os.map fun x => (x.1, x.2 ++ [r])

/-- The delimiter `I` is that of the use `e` by the function `F` (B4.5.1, B4.6.1): the frame that its O6 has created, the delivery that it owes, the contract that the table gives to the
function that it names, and the authorities that it has yielded. -/
def Delimits (T : Table Θ Empty) (F : Func Θ Empty) (e : Engaged Θ Empty) (I : Invocation) : Prop :=
  I.frame = e.frame ∧ I.due = F.delivery e.auth e.place e.args ∧ T.pacts I.fn = some e.pact ∧ I.ceded = e.args.ceded e.pact.sig

/-- The open invocations are those of the delimiters `Is`, the most recent first: each one has the frame, the yielded authorities and, by the table, the contract of its delimiter. -/
def Named (T : Table Θ Empty) : List (OpenCall Θ) → List Invocation → Prop
  | [], [] => True
  | x :: os, I :: Is => (I.frame = x.1.frame ∧ T.pacts I.fn = some x.1.pact ∧ I.ceded = x.1.args.ceded x.1.pact.sig) ∧ Named T os Is
  | _, _ => False

section
variable (T : Table Θ Empty) (m : Mach) (c : Nat) (D₀ : Dom Θ Empty) (Out₀ : Outs D₀)

/-- `Waits b e I k h os`: the caller suspended under the delimiter `I`, with the continuations `k`, relies on the use `e` of the contract of its callee, which has done the
operations `h`; `os` are the open invocations below (B4.3, B4.6.1). What separates two operations of an invocation is the interference of the table (`Paced`). The interface of the callee gives everything: its relation on the prefixes, its stops and its
outcomes. The caller is the base activation of the context, the entry of the program or the function that a launch has started, whose layers are `b` now, or an invocation that implements its own contract. -/
inductive Waits : List (Layer Θ Empty) → Engaged Θ Empty → Invocation → List (Kont Θ Empty) → Past Θ Empty → List (OpenCall Θ) → Prop where
  | entry {b b₀ : List (Layer Θ Empty)} {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} {B : D₀.Fact} {O₁ : Outs D₀} : b = extend h b₀ → callersOf k = [] → Kept D₀ c B →
      O₁ none = some B → Accepts D₀ (Ext.empty Θ) m c Out₀ O₁ k → (∀ h s, Paced (T.rely c) e.st h s → e.During h → D₀.due (extend h (layersAt b₀ k))) →
      (∀ h, e.Halts h .trap → D₀.stops (extend h (layersAt b₀ k)) .trap) →
      (∀ i h st', e.Gives st' i → e.Post T.crew i h st' → Paced (T.rely c) e.st h st' → D₀.γ B c (extend h (layersAt b₀ k)) ⟨I.env, I.pay, st'⟩) → Waits b e I k h []
  | nested {b : List (Layer Θ Empty)} {e e' : Engaged Θ Empty} {I I' : Invocation} {k k' : List (Kont Θ Empty)} {h h' : Past Θ Empty} {F : Func Θ Empty} {D : Dom Θ Empty} {A B : D.Fact}
      {Out O₁ : Outs D} {O : List D.Ob} {os : List (OpenCall Θ)} : Implements T (Ext.empty Θ) m F e' D A Out O → e'.ctx = c → callersOf k = .frame I' :: k' →
      Delimits T F e' I' → I'.sent = false → Kept D c B → O₁ none = some B → AcceptsAt D (Ext.empty Θ) m c True Out O₁ k →
      (∀ h s, Paced (T.rely c) e.st h s → e.During h → D.due (extend h (layersAt [.entered h'] k))) → (∀ h, e.Halts h .trap → D.stops (extend h (layersAt [.entered h'] k)) .trap) →
      (∀ i h st', e.Gives st' i → e.Post T.crew i h st' → Paced (T.rely c) e.st h st' → D.γ B c (extend h (layersAt [.entered h'] k)) ⟨I.env, I.pay, st'⟩) → Paced (T.rely c) e'.st h' e.st → Waits b e' I' k' (h' ++ h) os →
      Waits b e I k h ((e', h' ++ h) :: os)

/-- `Stands b os q st`: the control `q` of context `c` evaluates its base activation, above the layers `b` (B4.3, B7.1): none for an entry without history, or the history of its operations; or it serves the first invocation of `os`, whose activation has a derivation of its rest, and the
other ones are its suspended callers (B4.3, B4.6.1). After the delivery, only the O7 remains. -/
inductive Stands : List (Layer Θ Empty) → List (OpenCall Θ) → Ctl Θ Empty → Shared → Prop where
  | entry {b : List (Layer Θ Empty)} {q : Ctl Θ Empty} {st : Shared} : callersOf q.kont = [] → HoldsAt D₀ (Ext.empty Θ) m c False Out₀ b q st → Stands b [] q st
  | body {b : List (Layer Θ Empty)} {e : Engaged Θ Empty} {h : Past Θ Empty} {F : Func Θ Empty} {D : Dom Θ Empty} {A : D.Fact} {Out : Outs D} {O : List D.Ob} {I : Invocation}
      {k : List (Kont Θ Empty)} {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} : Implements T (Ext.empty Θ) m F e D A Out O → e.ctx = c →
      callersOf q.kont = .frame I :: k → Delimits T F e I → I.sent = false → HoldsAt D (Ext.empty Θ) m c True Out [.entered h] q st → Paced (T.rely c) e.st h st → Waits T m c D₀ Out₀ b e I k h os →
      Stands b ((e, h) :: os) q st
  | sent {b : List (Layer Θ Empty)} {e : Engaged Θ Empty} {h : Past Θ Empty} {F : Func Θ Empty} {D : Dom Θ Empty} {A M : D.Fact} {Out : Outs D} {O : List D.Ob} {I : Invocation}
      {k : List (Kont Θ Empty)} {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} : Implements T (Ext.empty Θ) m F e D A Out O → e.ctx = c → q.cur = .run .skip →
      q.kont = .frame I :: k → Delimits T F e I → I.sent = true → Kept D c M → D.γ M c [.entered h] ⟨q.env, q.pay, st⟩ →
      (∀ h' pt, D.γ M c [.entered h'] pt → Paced (T.rely c) e.st h' pt.st → e.Leaves T.crew h' pt.st) → Paced (T.rely c) e.st h st → Waits T m c D₀ Out₀ b e I k h os → Stands b ((e, h) :: os) q st

end

section
variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty} {b : List (Layer Θ Empty)} {os : List (OpenCall Θ)} {q q' : Ctl Θ Empty} {st st' : Shared}

theorem extend_extend {X : Type} (h₁ h₂ : Past Θ X) : ∀ L : List (Layer Θ X), extend h₂ (extend h₁ L) = extend (h₁ ++ h₂) L
  | [] => rfl
  | .entered h :: L => by simp only [extend, List.append_assoc]
  | .opened _ :: L | .shut _ _ _ :: L => congrArg _ (extend_extend h₁ h₂ L)

/-- The operations of a callee are those of its suspended callers too. -/
theorem waits_log {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) (r : Rec Θ Empty) :
    Waits T m c D₀ Out₀ (extend [r] b) e I k (h ++ [r]) (logged r os) := by
  induction hw with
  | entry h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact .entry (by rw [h₀, extend_extend]) h₁ h₂ h₃ h₄ h₅ h₆ h₇
  | nested h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ _ ih =>
    unfold logged
    rw [List.map_cons, List.append_assoc]
    exact .nested h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ (by rw [← List.append_assoc]; exact ih)

/-- **The permitted interference keeps the relation** (B1.7, B4.6.1), between the delivery and the O7 too: a suspended caller relies on the outcome of its callee, not on
the current state. -/
theorem stands_rely (hrel : ∀ s s', T.rely c s s' → D₀.rely c s s') (h : Stands T m c D₀ Out₀ b os q st) (hr : T.rely c st st') : Stands T m c D₀ Out₀ b os q st' := by
  cases h with
  | entry h₁ h₂ => exact .entry h₁ (holdsAt_rely h₂ (hrel _ _ hr))
  | body h₁ h₂ h₃ h₄ h₅ h₆ hp h₇ => subst h₂; exact .body h₁ rfl h₃ h₄ h₅ (holdsAt_rely h₆ (h₁.rely _ _ hr)) (.wait hp hr) h₇
  | sent h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hp h₁₀ => subst h₂; exact .sent h₁ rfl h₃ h₄ h₅ h₆ h₇ (h₇ _ _ _ h₈ (h₁.rely _ _ hr)) h₉ (.wait hp hr) h₁₀

/-- A local step keeps the relation. -/
theorem stands_tau (hb : Grounded b) (h : Stands T m c D₀ Out₀ b os q st) (ht : tauStep q = some q') : Stands T m c D₀ Out₀ b os q' st := by
  cases h with
  | entry h₁ h₂ => exact .entry ((tauStep_callers ht).trans h₁) (holdsAt_tau hb h₂ ht)
  | body h₁ h₂ h₃ h₄ h₅ h₆ hp h₇ => exact .body h₁ h₂ ((tauStep_callers ht).trans h₃) h₄ h₅ (holdsAt_tau (.inr ⟨_, rfl⟩) h₆ ht) hp h₇
  | sent h₁ h₂ h₃ h₄ =>
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at h₃ h₄; subst h₃; subst h₄
    cases ph <;> cases ht

/-! ## The requests -/

/-- Each contract of the table is that of a verified function of the program (B4.3), those of the functions that a launch starts included (B7.1). -/
def TableOK (T : Table Θ Empty) (m : Mach) (P : Program Θ Empty) : Prop := (∀ f K, T.pacts f = some K → ∃ F, P.resolve f = some F ∧ Verified T (Ext.empty Θ) m K F) ∧
  ∀ f K, T.tasks f = some K → ∃ F, P.resolve f = some F ∧ Undertaken T (Ext.empty Θ) m K F

/-- **The O6 of a call is legal on the actual private frame** (B4.3, `EntryLocalSchemaIndependence`; B4.4.2, phase 6; S1 §72), from its public check. -/
theorem admits_legal {K : Pact Θ Empty} {F : Func Θ Empty} {t : Entering} (hk : KInvCA st.S) (hs : F.sig = K.sig) (hF : F.Formed) (h : Admits (Θ := Θ) K.sig c t st) :
    Legal c (.enter (t.ceded F.sig) F.frame : Demand Θ) st := by
  rw [hs]
  have hp : KPre c (.enter (t.ceded K.sig) F.frame : Demand Θ) st := (enter_checks hk (hF.frame_shape _)).2 h.check
  exact ⟨hp, h.encap _ hp, trivial⟩

/-- What a derived control gives at a prepared call (B4.3, B4.4.2; B6.12.4): the function that the machine enters, named or selected, is the verified one of the contract, its private association holds, for the same operands, and the
premise of the rule holds in the current state. -/
theorem call_point {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} (hT : D.Follows T) (hv : TableOK T m P)
    (h : HoldsAt D (Ext.empty Θ) m c fr Out b q st) {cl : Call} (hc : q.cur = .run (.call cl)) :
    ∃ (K : Pact Θ Empty) (F : Func Θ Empty) (t : Entering) (lam : K.Param) (B : D.Fact) (O₁ : Outs D), T.pacts F.name = some K ∧ T.assoc F.name c t st ∧ Verified T (Ext.empty Θ) m K F ∧ P.entering q.env cl = some (F, t) ∧
      Admits (Θ := Θ) K.sig c t st ∧ K.pre lam c t st ∧ (∀ h s, Paced (D.rely c) st h s → K.during lam c t st h → D.due (extend h (layersAt b q.kont))) ∧
      (∀ h, K.halts lam c t st h .trap → D.stops (extend h (layersAt b q.kont)) .trap) ∧
      (∀ i h st', K.sig.Gives t st' i → K.post lam c t st i h st' → K.Settles T.crew lam c t st i h st' → Paced (D.rely c) st h st' → D.γ B c (extend h (layersAt b q.kont)) ⟨q.env, q.pay, st'⟩) ∧ Kept D c B ∧ O₁ none = some B ∧
      AcceptsAt D (Ext.empty Θ) m c fr Out O₁ q.kont := by
  obtain ⟨K, A, B, O₁, hK, hp, hok, -, hB, hO, hk⟩ := holdsAt_call h hc
  obtain ⟨t, ht, ⟨f, hf, hKf, has⟩, had, lam, hpre, h₁, h₂, h₃⟩ := hok _ _ hp
  obtain ⟨F, hF, hV⟩ := hv.1 _ _ (hT.1 ▸ hKf)
  obtain rfl := (resolve_some hF).2.1
  have hcw : D.crew = T.crew := by unfold Dom.crew Table.crew; rw [hT.2.2.1, hT.2.2.2]
  rw [hcw] at h₃
  have hs : cl.fn.presents F.sig := by
    cases hfn : cl.fn with
    | code => trivial
    | held d s => rw [hfn] at hK; exact hV.sig.trans hK
  exact ⟨K, F, t, lam, B, O₁, hT.1 ▸ hKf, hT.2.1 ▸ has, hV, entering_some.2 ⟨select_some.2 ⟨hf, hF, hs⟩, ht, by rw [hV.sig]; exact had.fits⟩, had, hpre, h₁, h₂, h₃, hB, hO, hk⟩

/-- What a derived control gives at a prepared launch (B7.3; B7.1): the function that the machine starts, named or selected, is the verified one of the contract, for the same operands, its precondition and its private
association hold, the C4 or the C5 is legal on its actual frame, and each success gives the fact of the continuation, once the created context is this use. -/
theorem launch_point {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} (hT : D.Follows T) (hv : TableOK T m P)
    (h : HoldsAt D (Ext.empty Θ) m c fr Out b q st) {cl : Call} {x : Option Nat} (hc : q.cur = .run (.launch cl x)) :
    ∃ (K : Task Θ Empty) (F : Func Θ Empty) (t : Entering) (B : D.Fact) (O₁ : Outs D), T.tasks F.name = some K ∧ T.assoc F.name c t st ∧ Undertaken T (Ext.empty Θ) m K F ∧ P.launching q.env cl = some (F, t) ∧
      t.Boards K.pact.sig ∧ K.pact.pre (K.param c t st) c t st ∧ Legal c (F.departs t) st ∧
      (∀ o w st', Adm m (F.departs t) st o → Succ c (F.departs t) st o w st' → T.cast st.S.C.length = some ⟨F.name, c, t, st⟩ →
        D.γ B c (extend [Rec.of c (F.departs t) o st st'] (layersAt b q.kont)) ⟨bind q.env x w.2, q.pay, st'⟩) ∧ Kept D c B ∧ O₁ none = some B ∧
      AcceptsAt D (Ext.empty Θ) m c fr Out O₁ q.kont := by
  obtain ⟨K, A, B, O₁, hK, hp, hok, -, hB, hO, hk⟩ := holdsAt_launch h hc
  obtain ⟨t, f, ht, hf, hKf, has, hbd, hpre, h₁⟩ := hok _ _ hp
  obtain ⟨F, hF, hV⟩ := hv.2 _ _ (hT.2.2.1 ▸ hKf)
  obtain rfl := (resolve_some hF).2.1
  have hs : cl.fn.presents F.sig := by
    cases hfn : cl.fn with
    | code => trivial
    | held d s => rw [hfn] at hK; exact hV.sig.trans hK
  obtain ⟨h₂, h₃⟩ := h₁ F hV.sig hV.formed
  exact ⟨K, F, t, B, O₁, hT.2.2.1 ▸ hKf, hT.2.1 ▸ has, hV, launching_some.2 ⟨select_some.2 ⟨hf, hF, hs⟩, ht, by rw [hV.sig]; exact hbd⟩, hbd, hpre, h₂,
    fun o w st' ho hs hc => h₃ o w st' ho hs (hT.2.2.2 ▸ hc), hB, hO, hk⟩

/-- Against a table without contract of task, no derived control reaches a launch (B7.1; B7.3): the rule of a launch needs one. -/
theorem stands_unlaunched (hT : D₀.Follows T) (hN : ∀ f, T.tasks f = none) (h : Stands T m c D₀ Out₀ b os q st) (cl : Call) (x : Option Nat) : q.cur ≠ .run (.launch cl x) := by
  intro hc
  have key : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st → False := by
    intro D fr Out b hT h
    obtain ⟨K, A, B, O₁, -, hp, hok, -⟩ := holdsAt_launch h hc
    obtain ⟨_, f, -, -, hK, -⟩ := hok _ _ hp
    rw [hT.2.2.1, hN f] at hK; cases hK
  cases h with
  | entry _ h => exact key hT h
  | body h₁ h₂ _ _ _ h₆ _ _ => subst h₂; exact key h₁.pacts h₆
  | sent _ _ h => rw [h] at hc; cases hc

theorem callersOf_frame {X : Type} {I : Invocation} {k : List (Kont Θ X)} : callersOf (.frame I :: k) = .frame I :: k := rfl

/-- **Each request is legal, and no represented one fails** (B1.2, B2.1.4, B4.3, B4.6.1): the operations of the plans, the O6 of the calls with the actual private frame, the final O4
and the O7 of the invocations. Only the O7 of the epilogue of the program is apart. The request is examined whether it can be followed by a step or not. -/
theorem stands_request (hT : D₀.Follows T) (hv : TableOK T m P) (hk : KInvCA st.S) (h : Stands T m c D₀ Out₀ b os q st) (hu : q.phase.User) {r : Req Θ Empty}
    (hr : request P q = some r) (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hfin : r ≠ .core .finish) :
    (reqIface (Ext.empty Θ)).Legal c r st ∧ ∀ d, r = .core d → ¬ Fails c d st := by
  have call : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} {cl : Call}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st →
      q.cur = .run (.call cl) → (reqIface (Ext.empty Θ)).Legal c r st ∧ ∀ d, r = .core d → ¬ Fails c d st := by
    intro D fr Out b cl hT h hc
    obtain ⟨K, F, t, lam, B, O₁, -, -, hV, hen, had, -⟩ := call_point hT hv h hc
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, he, rfl⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;>
      rw [hc] at h <;> cases h
    rw [hen] at he; cases he
    exact ⟨admits_legal hk hV.sig hV.formed had, fun d hd => by cases hd; exact id⟩
  have launch : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} {cl : Call} {x : Option Nat}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st →
      q.cur = .run (.launch cl x) → (reqIface (Ext.empty Θ)).Legal c r st ∧ ∀ d, r = .core d → ¬ Fails c d st := by
    intro D fr Out b cl x hT h hc
    obtain ⟨K, F, t, B, O₁, -, -, hV, hen, -, -, hl, -⟩ := launch_point hT hv h hc
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨cl', x', t', h, he, rfl⟩ | ⟨-, h, -⟩ <;>
      rw [hc] at h <;> cases h
    rw [hen] at he; cases he
    exact ⟨hl, fun d hd => by cases hd; exact id⟩
  have alone : ∀ {b os}, Stands T m c D₀ Out₀ b os q st → q.cur = .run .skip → q.Ending → ∃ I k, q.kont = .frame I :: k := fun _ hs he =>
    he.resolve_right fun ⟨h₁, h₂⟩ => hfin (by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at h₁ h₂ hs; subst h₁; subst h₂; subst hs
      cases hr; rfl)
  cases h with
  | entry h₁ h₂ =>
    by_cases hc : ∃ cl, q.cur = .run (.call cl)
    · obtain ⟨cl, hc⟩ := hc; exact call hT h₂ hc
    · by_cases hl : ∃ cl x, q.cur = .run (.launch cl x)
      · obtain ⟨cl, x, hl⟩ := hl; exact launch hT h₂ hl
      · exact holdsAt_request h₂ (fun cl h => hc ⟨cl, h⟩) (fun cl x h => hl ⟨cl, x, h⟩) (fun hs he => by obtain ⟨I, k, h⟩ := alone (.entry h₁ h₂) hs he; rw [h] at h₁; cases h₁) hu hr hx
  | @body e h F D A Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ hpc h₇ =>
    subst h₂
    by_cases hc : ∃ cl, q.cur = .run (.call cl)
    · obtain ⟨cl, hc⟩ := hc; exact call h₁.pacts h₆ hc
    · by_cases hl : ∃ cl x, q.cur = .run (.launch cl x)
      · obtain ⟨cl, x, hl⟩ := hl; exact launch h₁.pacts h₆ hl
      by_cases he : q.cur = .run .skip ∧ q.Ending
      · obtain ⟨hs, he⟩ := he
        obtain ⟨I', k', hk'⟩ := alone (.body h₁ rfl h₃ h₄ h₅ h₆ hpc h₇) hs he
        rw [hk', callersOf_frame] at h₃; cases h₃
        obtain ⟨-, B, hB, hp⟩ := holdsAt_ending h₆ hs hk'
        have hend := h₁.ends B hB _ _ hp hpc
        rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨I', k', -, h, rfl⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
        all_goals first
          | (rw [hs] at h; cases h; done)
          | (rw [hk'] at h; cases h; done)
          | skip
        rw [hk'] at h; cases h
        unfold Invocation.request
        rw [h₄.2.1, h₅]
        cases hd : F.delivery e.auth e.place e.args with
        | none => rw [hd] at hend; exact ⟨hend.1, fun d hd => by cases hd; exact id⟩
        | some v => rw [hd] at hend; exact ⟨hend.1, fun d hd => by cases hd; exact id⟩
      · exact holdsAt_request h₆ (fun cl h => hc ⟨cl, h⟩) (fun cl x h => hl ⟨cl, x, h⟩) (fun h h' => he ⟨h, h'⟩) hu hr hx
  | @sent e h F D A M Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hpc h₁₀ =>
    subst h₂
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨I', k', -, h, rfl⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
    all_goals first
      | (rw [h₃] at h; cases h; done)
      | (rw [h₄] at h; cases h; done)
      | skip
    rw [h₄] at h; cases h
    have : (I.request : Demand Θ) = .exit := by unfold Invocation.request; rw [h₆]; cases I.due <;> rfl
    rw [this]
    exact ⟨(h₉ _ _ h₈ hpc).1, fun d hd => by cases hd; exact id⟩

/-! ## The successful requests -/

/-- What a request does to the open invocations (B4.3, B4.6.1), with its record `r`: it is one more operation of each one; an O6 opens one, whose history is this O6; the O7 of the
current one closes it, once the relation of its outcome holds. -/
inductive Turns (W : Crew Θ Empty) (c : Nat) (d : Demand Θ) (r : Rec Θ Empty) (st st' : Shared) (os : List (OpenCall Θ)) : List (OpenCall Θ) → Prop where
  | stays : (∀ ps s, d ≠ .enter ps s) → d ≠ .exit → Turns W c d r st st' os (logged r os)
  | opens {e : Engaged Θ Empty} {F : Func Θ Empty} : e.ctx = c → e.st = st → d = e.enter F → Admits (Θ := Θ) e.pact.sig c e.args st → e.pact.pre e.lam c e.args st →
      Turns W c d r st st' os ((e, [r]) :: logged r os)
  | closes {e : Engaged Θ Empty} {h : Past Θ Empty} {os' : List (OpenCall Θ)} {i : Reply} : os = (e, h) :: os' → d = .exit → e.Gives st' i → e.Post W i (h ++ [r]) st' →
      Turns W c d r st st' os (logged r os')

/-- The O7 of a callee gives the control back to the caller (B4.6.1, step 5): its bindings, its payload and its layers are those that it has suspended, and the fact of
its continuation comes from the relation of the outcome. -/
theorem waits_resume {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os)
    {i : Reply} (hg : e.Gives st' i) (hp : e.Post T.crew i h st') (hpc : Paced (T.rely c) e.st h st') (hq : q'.cur = .run .skip) (he : q'.env = I.env) (hy : q'.pay = I.pay) (hk : q'.kont = k) : Stands T m c D₀ Out₀ b os q' st' := by
  cases hw with
  | @entry b₀ _ _ _ _ B O₁ h₀ h₁ h₂ h₃ h₄ _ h₅ h₆ =>
    refine .entry (hk ▸ h₁) ?_
    unfold HoldsAt; rw [hq, hk, he, hy]
    exact ⟨B, O₁, [], .skip h₂ h₃, (fun _ h => by cases h), by rw [h₀, ← extend_layersAt]; exact h₆ _ _ _ hg hp hpc, h₄⟩
  | @nested _ e' _ I' _ k' _ h' F D A B Out O₁ O os h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ hp₀ h₁₂ =>
    refine .body h₁ h₂ (hk ▸ h₃) h₄ h₅ ?_ (hp₀.append hpc) h₁₂
    unfold HoldsAt; rw [hq, hk, he, hy]
    exact ⟨B, O₁, [], .skip h₆ h₇, (fun _ h => by cases h), by have := h₁₁ _ _ _ hg hp hpc; rwa [extend_layersAt] at this, h₈⟩

/-- The delivery changes nothing for the caller but the state of its delimiter. -/
theorem waits_sent {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    Waits T m c D₀ Out₀ b e { I with sent := true } k h os := by
  cases hw with
  | entry a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ => exact .entry a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
  | nested a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ => exact .nested a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃

/-- An entry of a callee starts its activation above the caller, which waits (B4.4.2, phase 6; B4.5.1). -/
theorem enters_stands {K : Pact Θ Empty} {F : Func Θ Empty} {t : Entering} {lam : K.Param} {I : Invocation} {k : List (Kont Θ Empty)} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (hV : Verified T (Ext.empty Θ) m K F) (had : Admits (Θ := Θ) K.sig c t st) (hpre : K.pre lam c t st) (has : T.assoc F.name c t st)
    (ho : Adm m (.enter (t.ceded F.sig) F.frame : Demand Θ) st o) (hs : Succ c (.enter (t.ceded F.sig) F.frame : Demand Θ) st o w st')
    (hq : q'.cur = .run (F.code st.S.A.length st.S.P.length t)) (he : q'.env = F.env st.S.A.length st.S.P.length t) (hy : q'.pay = none) (hkont : q'.kont = .frame I :: k)
    (hI : Delimits T F ⟨K, lam, c, t, st⟩ I) (hsent : I.sent = false)
    (hw : Waits T m c D₀ Out₀ b ⟨K, lam, c, t, st⟩ I k [Rec.of c (.enter (t.ceded F.sig) F.frame) o st st'] os) :
    Stands T m c D₀ Out₀ b ((⟨K, lam, c, t, st⟩, [Rec.of c (.enter (t.ceded F.sig) F.frame) o st st']) :: os) q' st' := by
  obtain ⟨D, A, Out, O, hi⟩ := hV.implements c lam t st had hpre has hk
  refine .body hi rfl (by rw [hkont]; rfl) hI hsent ?_ (.op (h := []) .start hs) hw
  unfold HoldsAt; rw [hq, he, hy, hkont]
  exact ⟨A, Out, O, hi.derived, hi.settled, hi.arrives o w st' ho hs, trivial, .refl _⟩

/-- **A successful request keeps the relation** (B1.7, B4.3, B4.6.1), with its operation in each open history: that of a plan, the O6 of a call, the delivery, or the O7 of an
invocation, after which the caller resumes with the relation of the outcome. -/
theorem stands_op (hT : D₀.Follows T) (hrel : ∀ s s', T.rely c s s' → D₀.rely c s s') (hv : TableOK T m P) (hk : KInvCA st.S) (h : Stands T m c D₀ Out₀ b os q st) (hu : q.phase.User) {d : Demand Θ}
    (hr : request P q = some (.core d)) (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hfin : d ≠ .finish)
    (hρ : ∀ cl x F t, q.cur = .run (.launch cl x) → P.launching q.env cl = some (F, t) → T.cast st.S.C.length = some ⟨F.name, c, t, st⟩) {o : Obs} {w : Edge × Option LVal} (ho : Adm m d st o)
    (hs : Succ c d st o w st') :
    ∃ os', Turns T.crew c d (Rec.of c d o st st') st st' os os' ∧ Stands T m c D₀ Out₀ (extend [Rec.of c d o st st'] b) os' (resumeDone P q w.1 w.2) st' := by
  have hrt : (d : Demand Θ).retires = false := by cases d <;> first | rfl | exact absurd rfl hfin
  have hout : OutRel (Ext.empty Θ) c (.core d : Req Θ Empty) st o ⟨.done w.1 w.2, labels st c d o, none, false, st'⟩ := ⟨w, hs, rfl, rfl, rfl, hrt.symm⟩
  have hw : w = result st.S d o := (succ_effect hs).2.2.1
  generalize hbase : b = base at h ⊢
  -- a request of the plan
  have plain : (∀ cl, q.cur ≠ .run (.call cl)) → (q.cur = .run .skip → ¬ q.Ending) → (∀ ps s, d ≠ .enter ps s) ∧ d ≠ .exit := by
    intro h₁ h₂
    rcases request_user hu hr with ⟨hd, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, hau, h, h'⟩ | ⟨_, _, e, _, _, _, h, h'⟩ | ⟨_, _, _, _, _, h⟩ | ⟨cl, _, h, -⟩ | ⟨I, k, h, h', -⟩ | ⟨_, _, _, _, _, h⟩ | ⟨-, -, -, h⟩
    · exact head_not_call h
    · cases h; exact epilogue_not_call P
    · cases h'
      obtain ⟨_, _, rfl, -⟩ := Activation.created_eq (S := st.S) (o := o) hau h
      exact ⟨nofun, nofun⟩
    · cases h'; exact head_not_call (X := Empty) (hd := .fin e) (env := q.env) (congrArg (Option.map Req.core) h)
    · cases h; exact ⟨nofun, nofun⟩
    · exact absurd h (h₁ cl)
    · exact absurd (.inl ⟨I, k, h'⟩) (h₂ h)
    · cases h; exact ⟨nofun, nofun⟩
    · cases h; exact ⟨nofun, nofun⟩
  -- a call
  have call : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} {cl : Call}, D.Follows T → (∀ s s', T.rely c s s' → D.rely c s s') → HoldsAt D (Ext.empty Θ) m c fr Out b q st →
      q.cur = .run (.call cl) → (∀ {e : Engaged Θ Empty} {B : D.Fact} {O₁ : Outs D} {I : Invocation}, I.env = q.env → I.pay = q.pay → e.st = st →
        (∀ h s, Paced (T.rely c) e.st h s → e.During h → D.due (extend h (layersAt b q.kont))) → (∀ h, e.Halts h .trap → D.stops (extend h (layersAt b q.kont)) .trap) →
        (∀ i h st', e.Gives st' i → e.Post T.crew i h st' → Paced (T.rely c) e.st h st' → D.γ B c (extend h (layersAt b q.kont)) ⟨q.env, q.pay, st'⟩) → Kept D c B → O₁ none = some B →
        AcceptsAt D (Ext.empty Θ) m c fr Out O₁ q.kont → Waits T m c D₀ Out₀ (extend [Rec.of c d o st st'] base) e I q.kont [Rec.of c d o st st'] (logged (Rec.of c d o st st') os)) →
      ∃ os', Turns T.crew c d (Rec.of c d o st st') st st' os os' ∧ Stands T m c D₀ Out₀ (extend [Rec.of c d o st st'] base) os' (resumeDone P q w.1 w.2) st' := by
    intro D fr Out b cl hT hrel h hc hwait
    obtain ⟨K, F, t, lam, B, O₁, hK, has, hV, hen, had, hpre, h₁, h₂, h₃, hB, hO, hacc⟩ := call_point hT hv h hc
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, he, hd⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;>
      rw [hc] at h <;> cases h
    rw [hen] at he; cases he; cases hd
    refine ⟨_, .opens (e := ⟨K, lam, c, t, st⟩) (F := F) rfl rfl rfl had hpre, ?_⟩
    have hres : resumeDone P q w.1 w.2 = q.call cl (F, t) st.S.nF st.S.A.length st.S.P.length := by rw [hw]; exact ctl_call hu hc hen
    rw [hres]
    exact enters_stands (I := ⟨st.S.nF, cl.site, F.name, t.ceded F.sig, q.env, q.pay, F.delivery st.S.A.length st.S.P.length t, false⟩) (k := q.kont) hk hV had hpre has ho hs rfl rfl rfl
      rfl ⟨rfl, rfl, hK, by rw [hV.sig]⟩ rfl (hwait rfl rfl rfl (fun h s hpc => h₁ h s (hpc.mono hrel)) h₂ (fun i h st' hg hp hpc => h₃ i h st' hg hp.1 hp.2 (hpc.mono hrel)) hB hO hacc)
  -- a launch
  have launch : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} {cl : Call} {x : Option Nat}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st →
      q.cur = .run (.launch cl x) → HoldsAt D (Ext.empty Θ) m c fr Out (extend [Rec.of c d o st st'] b) (resumeDone P q w.1 w.2) st' ∧ (∀ ps s, d ≠ .enter ps s) ∧ d ≠ .exit ∧
        (resumeDone P q w.1 w.2).kont = q.kont := by
    intro D fr Out b cl x hT h hc
    obtain ⟨K, F, t, B, O₁, -, -, hV, hen, -, -, -, h₁, hB, hO, hk⟩ := launch_point hT hv h hc
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨cl', x', t', h, he, hd⟩ | ⟨-, h, -⟩ <;>
      rw [hc] at h <;> cases h
    rw [hen] at he; cases he; cases hd
    have hp := h₁ o w st' ho hs (hρ _ _ _ _ hc hen)
    rw [ctl_launch hu hc]
    refine ⟨?_, nofun, nofun, rfl⟩
    unfold HoldsAt
    exact ⟨B, O₁, [], .skip hB hO, (fun _ h => by cases h), by rw [← extend_layersAt]; exact hp, hk⟩
  have alone : q.cur = .run .skip → q.Ending → ∃ I k, q.kont = .frame I :: k := fun hs he =>
    he.resolve_right fun ⟨h₁, h₂⟩ => hfin (by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at h₁ h₂ hs; subst h₁; subst h₂; subst hs
      cases hr; rfl)
  cases h with
  | entry h₁ h₂ =>
    have hne : q.cur = .run .skip → ¬ q.Ending := fun hs he => by obtain ⟨I, k, h⟩ := alone hs he; rw [h] at h₁; cases h₁
    by_cases hc : ∃ cl, q.cur = .run (.call cl)
    · obtain ⟨cl, hc⟩ := hc
      exact call hT hrel h₂ hc fun {e B O₁ I} he hy _ b₁ b₂ b₃ b₄ b₅ b₆ => .entry rfl h₁ b₄ b₅ b₆ b₁ b₂ fun i h st' hg hh hpc => by rw [he, hy]; exact b₃ i h st' hg hh hpc
    · by_cases hl : ∃ cl x, q.cur = .run (.launch cl x)
      · obtain ⟨cl, x, hl⟩ := hl
        obtain ⟨g₁, g₂, g₃, g₄⟩ := launch hT h₂ hl
        exact ⟨_, .stays g₂ g₃, .entry (by rw [g₄]; exact h₁) g₁⟩
      have hnc := fun cl h => hc ⟨cl, h⟩
      have := ((holdsAt_op h₂ hnc (fun cl x h => hl ⟨cl, x, h⟩) hne hu hr hx).1 o _ ho hout).2 rfl
      exact ⟨_, .stays (plain hnc hne).1 (plain hnc hne).2, .entry ((resumeDone_callers hnc hne hu).trans h₁) this⟩
  | @body e h F D A Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ hpc h₇ =>
    by_cases hc : ∃ cl, q.cur = .run (.call cl)
    · obtain ⟨cl, hc⟩ := hc
      refine call h₁.pacts (by subst h₂; exact h₁.rely) h₆ hc fun {e' B O₁ I'} he hy hst b₁ b₂ b₃ b₄ b₅ b₆ => ?_
      exact .nested h₁ h₂ h₃ h₄ h₅ b₄ b₅ b₆ b₁ b₂ (fun i h st' hg hh hpc => by rw [he, hy]; exact b₃ i h st' hg hh hpc) (hst ▸ hpc) (waits_log h₇ _)
    · have hnc := fun cl h => hc ⟨cl, h⟩
      by_cases hl : ∃ cl x, q.cur = .run (.launch cl x)
      · obtain ⟨cl, x, hl⟩ := hl
        obtain ⟨g₁, g₂, g₃, g₄⟩ := launch h₁.pacts h₆ hl
        exact ⟨_, .stays g₂ g₃, .body h₁ h₂ (by rw [g₄]; exact h₃) h₄ h₅ g₁ (hpc.op hs) (waits_log h₇ _)⟩
      by_cases hend : q.cur = .run .skip ∧ q.Ending
      · obtain ⟨hcur, hend⟩ := hend
        obtain ⟨I', k', hk'⟩ := alone hcur hend
        rw [hk', callersOf_frame] at h₃; cases h₃
        obtain ⟨-, B, hB, hp⟩ := holdsAt_ending h₆ hcur hk'
        subst h₂
        have hends := h₁.ends B hB _ _ hp hpc
        have hreq : (d : Demand Θ) = I.request := by
          rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨I', k', -, h, hd⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
          all_goals first
            | (rw [hcur] at h; cases h; done)
            | (rw [hk'] at h; cases h; done)
            | skip
          rw [hk'] at h; cases h; cases hd; rfl
        have hres : resumeDone P q w.1 w.2 = q.back I k := ctl_back hu hcur hk'
        rw [hres]
        unfold Invocation.request at hreq
        unfold Ctl.back
        rw [h₄.2.1, h₅] at hreq
        cases hd : F.delivery e.auth e.place e.args with
        | none =>
          rw [hd] at hends hreq
          subst hreq
          have hdue : ¬ (I.due.isSome ∧ I.sent = false) := by rw [h₄.2.1, hd]; simp
          rw [ite_eq_right hdue]
          obtain ⟨i, hg, hp⟩ := hends.2 o w st' hs
          exact ⟨_, .closes rfl rfl hg hp, waits_resume (waits_log h₇ _) hg hp (hpc.op hs) hcur rfl rfl rfl⟩
        | some v =>
          rw [hd] at hends hreq
          subst hreq
          have hdue : I.due.isSome ∧ I.sent = false := by rw [h₄.2.1, hd]; exact ⟨rfl, h₅⟩
          rw [ite_eq_left hdue]
          obtain ⟨-, M, hM, hM₁, hM₂⟩ := hends
          exact ⟨_, .stays nofun nofun, .sent h₁ rfl hcur rfl h₄ rfl hM (hM₁ o w st' ho hs) hM₂ (hpc.op hs) (waits_sent (waits_log h₇ _))⟩
      · have hne := fun h h' => hend ⟨h, h'⟩
        have := ((holdsAt_op h₆ hnc (fun cl x h => hl ⟨cl, x, h⟩) hne hu hr hx).1 o _ ho hout).2 rfl
        exact ⟨_, .stays (plain hnc hne).1 (plain hnc hne).2, .body h₁ h₂ ((resumeDone_callers hnc hne hu).trans h₃) h₄ h₅ this (hpc.op hs) (waits_log h₇ _)⟩
  | @sent e h F D A M Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hpc h₁₀ =>
    subst h₂
    have hreq : d = .exit := by
      rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨I', k', -, h, hd⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
      all_goals first
        | (rw [h₃] at h; cases h; done)
        | (rw [h₄] at h; cases h; done)
        | skip
      rw [h₄] at h; cases h; cases hd
      unfold Invocation.request; rw [h₆]; cases I.due <;> rfl
    subst hreq
    have hres : resumeDone P q w.1 w.2 = q.back I k := ctl_back hu h₃ h₄
    rw [hres]; unfold Ctl.back
    have hdue : ¬ (I.due.isSome ∧ I.sent = false) := by rw [h₆]; simp
    rw [ite_eq_right hdue]
    obtain ⟨i, hg, hp⟩ := (h₉ _ _ h₈ hpc).2 o w st' hs
    exact ⟨_, .closes rfl rfl hg hp, waits_resume (waits_log h₁₀ _) hg hp (hpc.op hs) h₃ rfl rfl rfl⟩

/-! ## The relation on the prefixes, the stops and the discipline -/

/-- The current fact of a control speaks of its layers, the history of its invocation included. -/
theorem holdsAt_point {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)} (h : HoldsAt D (Ext.empty Θ) m c fr Out b q st) :
    ∃ (A : D.Fact) (L : List (Layer Θ Empty)) (pt : Point), D.γ A c L pt ∧ ∀ l ∈ b, l ∈ L := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  cases cur with
  | run p => obtain ⟨A, _, _, -, -, hp, -⟩ := h; exact ⟨A, _, _, hp, fun l hl => mem_layersAt hl k⟩
  | leave w => obtain ⟨_, A, _, -, hp, -⟩ := h; exact ⟨A, _, _, hp, fun l hl => mem_layersAt hl k⟩
  | opening A p => obtain ⟨-, F, _, _, -, -, hp, -⟩ := h; exact ⟨F, _, _, hp, fun l hl => mem_layersAt hl k⟩
  | close w A t =>
    obtain ⟨_, -, ⟨F, _, -, -, hp⟩ | ⟨-, -, M, _, -, -, -, -, hp⟩⟩ := h
    · exact ⟨F, _, _, hp, fun l hl => .tail _ (mem_layersAt hl k)⟩
    · exact ⟨M, _, _, hp, fun l hl => .tail _ (mem_layersAt hl k)⟩

/-- A prefix of the callee gives one of each suspended caller (B4.3, "Prefix effects"), by the contracts alone. -/
theorem waits_during {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    Paced (T.rely c) e.st h st → e.During h → ∀ x ∈ os, x.1.During x.2 := by
  induction hw with
  | entry => exact fun _ _ => nofun
  | @nested e e' I I' k k' h h' F D A B Out O₁ O os h₁ _ _ _ _ _ _ _ h₉ _ _ hp₀ _ ih =>
    intro hpc hd
    have : e'.During (h' ++ h) := by
      refine h₁.during _ _ ?_ (h₉ h st hpc hd)
      rw [extend_layersAt]; exact mem_layersAt (.head _) k
    exact List.forall_mem_cons.2 ⟨this, ih (hp₀.append hpc) this⟩

/-- **Each open invocation satisfies the relation of its contract on the prefix that it has executed** (B4.3; B4-O13), the operations of its nested calls included, whether it
returns or not. -/
theorem stands_during (h : Stands T m c D₀ Out₀ b os q st) : ∀ x ∈ os, x.1.During x.2 := by
  cases h with
  | entry => exact nofun
  | @body e h F D A Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ hpc h₇ =>
    subst h₂
    obtain ⟨B, L, pt, hp, hL⟩ := holdsAt_point h₆
    have : e.During h := h₁.during L h (hL _ (.head _)) (h₁.owes B L pt hp)
    exact List.forall_mem_cons.2 ⟨this, waits_during h₇ hpc this⟩
  | @sent e h F D A M Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hpc h₁₀ =>
    subst h₂
    have : e.During h := h₁.during _ h (.head _) (h₁.owes M _ _ h₈)
    exact List.forall_mem_cons.2 ⟨this, waits_during h₁₀ hpc this⟩

/-- What separates the operations of each open invocation is the interference of the table (B4.3; B7.1), its state before the O6 and the current one included. -/
theorem waits_paced {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) : Paced (T.rely c) e.st h st → ∀ x ∈ os, Paced (T.rely c) x.1.st x.2 st := by
  induction hw with
  | entry => exact fun _ => nofun
  | nested _ _ _ _ _ _ _ _ _ _ _ hp₀ _ ih => exact fun hpc => List.forall_mem_cons.2 ⟨hp₀.append hpc, ih (hp₀.append hpc)⟩

theorem stands_paced (h : Stands T m c D₀ Out₀ b os q st) : ∀ x ∈ os, Paced (T.rely c) x.1.st x.2 st := by
  cases h with
  | entry => exact nofun
  | body _ _ _ _ _ _ hpc h₇ => exact List.forall_mem_cons.2 ⟨hpc, waits_paced h₇ hpc⟩
  | sent _ _ _ _ _ _ _ _ _ hpc h₁₀ => exact List.forall_mem_cons.2 ⟨hpc, waits_paced h₁₀ hpc⟩

theorem waits_halts {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    e.Halts h .trap → (∀ x ∈ os, x.1.Halts x.2 .trap) ∧ ∃ L, (∀ l ∈ b, l ∈ L) ∧ D₀.stops L .trap := by
  induction hw with
  | entry h₀ _ _ _ _ _ h₅ => exact fun hd => ⟨nofun, _, fun l hl => by rw [extend_layersAt, ← h₀]; exact mem_layersAt hl _, h₅ _ hd⟩
  | @nested e e' I I' k k' h h' F D A B Out O₁ O os h₁ _ _ _ _ _ _ _ _ h₁₀ _ _ _ ih =>
    intro hd
    have : e'.Halts (h' ++ h) .trap := by
      refine h₁.halts _ _ ?_ (h₁₀ h hd)
      rw [extend_layersAt]; exact mem_layersAt (.head _) k
    exact ⟨List.forall_mem_cons.2 ⟨this, (ih this).1⟩, (ih this).2⟩

theorem waits_due {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    Paced (T.rely c) e.st h st → e.During h → ∃ L, (∀ l ∈ b, l ∈ L) ∧ D₀.due L := by
  induction hw with
  | entry h₀ _ _ _ _ h₅ => exact fun hpc hd => ⟨_, fun l hl => by rw [extend_layersAt, ← h₀]; exact mem_layersAt hl _, h₅ _ _ hpc hd⟩
  | @nested e e' I I' k k' h h' F D A B Out O₁ O os h₁ _ _ _ _ _ _ _ h₉ _ _ hp₀ _ ih =>
    intro hpc hd
    refine ih (hp₀.append hpc) (h₁.during _ _ ?_ (h₉ h st hpc hd))
    rw [extend_layersAt]; exact mem_layersAt (.head _) k

/-- **The base activation of a context owes what its domain asks on the prefix that the context has executed** (B4.3; B7.1), during the calls that it makes too, by the contracts of these calls alone. -/
theorem stands_due (howes : ∀ B L pt, D₀.γ B c L pt → D₀.due L) (h : Stands T m c D₀ Out₀ b os q st) : ∃ L, (∀ l ∈ b, l ∈ L) ∧ D₀.due L := by
  cases h with
  | entry h₁ h₂ => obtain ⟨B, L, pt, hp, hL⟩ := holdsAt_point h₂; exact ⟨L, hL, howes B L pt hp⟩
  | @body e h F D A Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ hpc h₇ =>
    subst h₂
    obtain ⟨B, L, pt, hp, hL⟩ := holdsAt_point h₆
    exact waits_due h₇ hpc (h₁.during L h (hL _ (.head _)) (h₁.owes B L pt hp))
  | @sent e h F D A M Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hpc h₁₀ =>
    subst h₂
    exact waits_due h₁₀ hpc (h₁.during _ h (.head _) (h₁.owes M _ _ h₈))

/-- The exhaustion of the stack is permitted to each open invocation (B5.7.1), by the meaning of its contract: no field declares it, and none refuses it. -/
theorem exhaustion_permitted (os : List (OpenCall Θ)) : ∀ x ∈ os, x.1.Halts x.2 .exhausted := fun _ _ => trivial

/-- **A stop of the control is one that each open contract permits** (B4.3, "a classification of stops"; B1-D01), and that the entry permits. -/
theorem stands_halts (h : Stands T m c D₀ Out₀ b os q st) (ht : q.cur = .run .trap) : (∀ x ∈ os, x.1.Halts x.2 .trap) ∧ ∃ L, (∀ l ∈ b, l ∈ L) ∧ D₀.stops L .trap := by
  have stop : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)}, HoldsAt D (Ext.empty Θ) m c fr Out b q st → D.stops (layersAt b q.kont) .trap := by
    intro D fr Out b h
    unfold HoldsAt at h; rw [ht] at h
    obtain ⟨_, _, _, hj, -, hp, -⟩ := h
    obtain ⟨_, _, _, e, -, -, -, -, hl⟩ := hj.inv
    exact hl _ _ (e _ _ hp)
  cases h with
  | entry h₁ h₂ => exact ⟨nofun, _, fun l hl => mem_layersAt hl _, stop h₂⟩
  | @body e h F D A Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ _ h₇ =>
    have : e.Halts h .trap := h₁.halts _ _ (mem_layersAt (.head _) _) (stop h₆)
    exact ⟨List.forall_mem_cons.2 ⟨this, (waits_halts h₇ this).1⟩, (waits_halts h₇ this).2⟩
  | sent _ _ h₃ => rw [ht] at h₃; cases h₃

/-- **What the plan of the current invocation asks is disciplined for its result authority** (B4.6.2), with declared routes, before the request is known to be legal: the operations, the
units, their ends, those of the deferred actions, and the calls. -/
theorem stands_heeds {e : Engaged Θ Empty} {h : Past Θ Empty} (hv : TableOK T m P) (hs : Stands T m c D₀ Out₀ b ((e, h) :: os) q st) {k : Ask Θ Empty}
    (hk : q.cur.ask P q.env = some k) {d : Nat × Nat} (hd : d ∈ e.args.dest) : ∃ Rs, Disciplined d.1 (st.S.view c) q.env k Rs := by
  cases hs with
  | @body _ _ F D A Out O I K _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ _ h₇ =>
    subst h₂
    suffices ∃ Rs, D.guard k Rs e.ctx ⟨q.env, q.pay, st⟩ by obtain ⟨Rs, h⟩ := this; exact ⟨Rs, h₁.guard d hd _ _ _ h⟩
    obtain ⟨ph, env, pay, cur, K', nx⟩ := q
    cases cur with
    | run p =>
      obtain ⟨A₀, O₀, o₀, hj, hdis, hp, -⟩ := h₆
      obtain ⟨A₁, O₁, o, en, -, -, hd', -, hl⟩ := hj.inv
      have hp := en _ _ hp
      cases p with
      | op hh x alt fail =>
        cases hk
        rcases hl with ⟨post, o₁, o₂, g₁, -, -, hdd⟩ | ⟨z, args, _, _, _, _, _, _, rfl, -⟩
        · obtain ⟨-, -, Rs, hg⟩ := g₁ (hdd (hd' hdis)).1
          exact ⟨Rs, hg _ _ hp⟩
        · exact z.elim
      | call cl =>
        obtain ⟨K₁, B, -, -, -, hcl⟩ := hl
        obtain ⟨_, -, ⟨f, hf, hK, -⟩, -⟩ := (hcl (hd' hdis)).1 _ _ hp
        obtain ⟨F₁, hF₁, hV⟩ := hv.1 _ _ (h₁.pacts.1 ▸ hK)
        obtain ⟨F₂, hF₂, rfl⟩ := Option.map_eq_some_iff.1 (show (P.select env cl.fn).map _ = some k from hk)
        obtain ⟨g₁, g₂, -⟩ := select_some.1 hF₂
        cases hf.symm.trans g₁
        cases hF₁.symm.trans g₂
        obtain ⟨Rs, hg⟩ := (hcl (hd' hdis)).2 F₁.frame
        exact ⟨Rs, by rw [hV.sig]; exact hg _ _ hp⟩
      | launch cl x =>
        obtain ⟨K₁, B, -, -, -, hcl⟩ := hl
        obtain ⟨_, f, -, hf, hK, -⟩ := (hcl (hd' hdis)).1 _ _ hp
        obtain ⟨F₁, hF₁, hV⟩ := hv.2 _ _ (h₁.pacts.2.2.1 ▸ hK)
        obtain ⟨F₂, hF₂, rfl⟩ := Option.map_eq_some_iff.1 (show (P.select env cl.fn).map _ = some k from hk)
        obtain ⟨g₁, g₂, -⟩ := select_some.1 hF₂
        cases hf.symm.trans g₁
        cases hF₁.symm.trans g₂
        obtain ⟨Rs, hg⟩ := (hcl (hd' hdis)).2 F₁ hV.sig
        exact ⟨Rs, hg _ _ hp⟩
      | _ => cases hk
    | leave w => cases hk
    | opening A' p =>
      obtain ⟨-, F₀, O₀, o₀, hj, hdis, hp, -⟩ := h₆
      obtain ⟨F', O₂, o', en, -, -, hd', -, B, O₃, G, o₁, o₂, o₃, g₁, -, -, -, hdd⟩ := hj.inv
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 (show A'.decl.unit.map _ = some k from hk)
      obtain ⟨Rs, hg⟩ := (g₁ (hdd (hd' hdis)).1).1 u hu
      exact ⟨Rs, hg _ _ (en _ _ hp)⟩
    | close w A' t =>
      obtain ⟨O₁, -, ⟨F₀, o, hj, hdis, hp⟩ | ⟨rfl, hn, -⟩⟩ := h₆
      · cases t with
        | nil =>
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 (show A'.unit.map _ = some k from hk)
          obtain ⟨F', O₂, o', en, -, -, hd', -, M, B, -, -, -, g₁, -, -⟩ := hj.inv
          obtain ⟨Rs, hg⟩ := (g₁ (hd' hdis)).1
          exact ⟨Rs, hg _ _ _ _ rfl hu (en _ _ hp)⟩
        | cons a t => cases a with
          | act a => cases hk
          | fin ee =>
            cases hk
            obtain ⟨F', O₂, o', en, -, -, hd', -, B, o₁, o₂, g₁, -, hdd⟩ := hj.inv
            obtain ⟨Rs, hg⟩ := (g₁ (hdd (hd' hdis)).1).1
            exact ⟨Rs, hg _ _ (en _ _ hp)⟩
      · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 (show A'.unit.map _ = some k from hk)
        rw [hn] at hu; cases hu
  | sent _ _ h₃ => rw [h₃] at hk; cases hk

end

end Ern.ControlFlow
