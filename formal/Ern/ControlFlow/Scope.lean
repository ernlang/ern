import Ern.ControlFlow.Order
import Ern.ControlFlow.Places

/-!
# Scope activations and automatic storage units (B2.1–B2.3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B2.1.3–4, B2.2.2, B2.3.1:

* the live activations of a control with their phase (`Ctl.live`, `Stage`), read on its active evaluation
  and its continuations;
* the events of the activations along a history (`Ev`, `trail`), read on each control and on the element
  that it performs;
* the steps of a control (`Move`), and their projection from every execution of the machine
  (`run_moves`), whatever the interleaving;
* the identities of the activations: consecutive numbers, never taken twice, never live again once retired
  (`Ledger`);
* an identity is entered once and never comes back after its removal (`activations_fresh`);
* the creation of a unit by its own O14: fresh root, `Uninit` leaves (`create_step`), distinct from every
  place that existed before and from every other unit (`unit_new`, `units_distinct`).

The identities are those of the control and are unique in their context; a context qualifies them for a
comparison with another one. They identify no physical storage (B2.8.5, `Obligations`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable (Θ : Contracts) (X : Type)

/-- The phase of a live activation (B2.2.2, `closingPhase`; B5.6.2): entered, its unit not created yet;
running its body; closing by `w` with the rest `t` to do; or running the selected action `a`, with the rest
`t` to do once it completes. -/
inductive Stage where
  | opening
  | body
  | closing (w : Option Way) (t : List (Todo Θ X))
  | acting (w : Option Way) (a : Action Θ X) (t : List (Todo Θ X))

/-- The events of the activations (B2.2.2, B2.7, B2.8): the entry of the scope or region `d` with a fresh
identity, the creation of its unit, the registration of an action, the start of its closing, the start and
the completion of a selected action, the O13 of its unit, and its removal. -/
inductive Ev where
  | enter (i : Nat) (d : ScopeDecl)
  | create (i : Nat) (u : UnitRef)
  | enroll (i : Nat) (a : Action Θ X)
  | close (i : Nat) (w : Option Way)
  | start (i : Nat) (a : Action Θ X)
  | finish (i : Nat) (a : Action Θ X)
  | free (i : Nat) (u : UnitRef)
  | retire (i : Nat)

end

variable {Θ : Contracts} {X : Type}

/-- The activation that an event concerns. -/
def Ev.id : Ev Θ X → Nat
  | .enter i _ | .create i _ | .enroll i _ | .close i _ | .start i _ | .finish i _ | .free i _
  | .retire i => i

/-! ## The live activations of a control -/

/-- The activation held by an active evaluation, if any. -/
def Cur.live : Cur Θ X → List (Activation Θ X × Stage Θ X)
  | .opening A _ => [(A, .opening)]
  | .close w A t => [(A, .closing w t)]
  | _ => []

/-- The activations held by the continuations, the innermost first. -/
def liveK : List (Kont Θ X) → List (Activation Θ X × Stage Θ X)
  | .scope A :: k => (A, .body) :: liveK k
  | .closing w _ A a t :: k => (A, .acting w a t) :: liveK k
  | _ :: k => liveK k
  | [] => []

/-- The live activations of a control with their phase, the innermost first (B2.2.2). -/
def Ctl.live (q : Ctl Θ X) : List (Activation Θ X × Stage Θ X) := q.cur.live ++ liveK q.kont

/-- The enclosing lexical activation, to which the introductions and the registrations belong (B2.2.2,
B2.7.1). -/
def lexical : List (Kont Θ X) → Option (Activation Θ X)
  | .scope A :: k => if A.decl.region then lexical k else some A
  | .seq _ :: k | .loop _ :: k | .block _ _ :: k => lexical k
  | _ => none

/-- An update of the enclosing lexical activation changes this activation and nothing else: those inside it
are regions that run their body. -/
theorem onLexical_live {f : Activation Θ X → Activation Θ X} : ∀ {k k' : List (Kont Θ X)},
    onLexical f k = some k' → ∃ R A L, lexical k = some A ∧ A.decl.region = false ∧
      (∀ p ∈ R, p.2 = .body ∧ p.1.decl.region = true) ∧ liveK k = R ++ (A, .body) :: L ∧
      liveK k' = R ++ (f A, .body) :: L
  | .scope A :: k, k', h => by
    unfold onLexical at h
    split at h
    · rename_i hA
      obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨R, B, L, h₁, h₂, h₃, h₄, h₅⟩ := onLexical_live h'
      refine ⟨(A, .body) :: R, B, L, by simp [lexical, hA, h₁], h₂, ?_, by simp [liveK, h₄],
        by simp [liveK, h₅]⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨rfl, hA⟩
      · exact h₃ p hp
    · rename_i hA
      cases h
      exact ⟨[], A, liveK k, by simp [lexical, hA], by simpa using hA, by simp, rfl, rfl⟩
  | .seq q :: k, k', h | .loop q :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨R, A, L, h₁, h₂, h₃, h₄, h₅⟩ := onLexical_live h'
    exact ⟨R, A, L, h₁, h₂, h₃, h₄, h₅⟩
  | .block ℓ x :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨R, A, L, h₁, h₂, h₃, h₄, h₅⟩ := onLexical_live h'
    exact ⟨R, A, L, h₁, h₂, h₃, h₄, h₅⟩
  | .closing _ _ _ _ _ :: _, _, h => by cases h
  | [], _, h => by cases h

/-! ## The events of a history -/

/-- The event of a local step (B2.2.2, B2.7.1, B2.8.1), read on the control before it. -/
def tauEvent (q : Ctl Θ X) : Option (Ev Θ X) :=
  match q.cur, q.kont with
  | .run (.scope d _), _ => some (.enter q.next d)
  | .run (.register a p), k => (capture q.env a.prep).bind fun vs =>
      (lexical k).map fun A => .enroll A.id ⟨a, vs, p⟩
  | .run .skip, .scope A :: _ => some (.close A.id none)
  | .leave w, .scope A :: _ => some (.close A.id (some w))
  | .close _ A (.act a :: _), _ => some (.start A.id a)
  | .run .skip, .closing _ _ A a _ :: _ => some (.finish A.id a)
  | .close _ A [], _ => some (.retire A.id)
  | _, _ => none

/-- The event of an operation (B2.1.4–5): the creation of the unit of an entered activation, or the O13 of
a due unit. -/
def opEvent (q : Ctl Θ X) (S : SC) (o : Obs) : Req Θ X → Option (Ev Θ X)
  | .core d => match q.cur with
    | .opening A _ => (A.created q.env (result S d o).2).map fun t => .create A.id t.2
    | .close _ A [] => A.unit.map (.free A.id)
    | _ => none
  | .ext _ _ => none

/-- The event of one element of the history, performed by the control `q` in the state `S`. -/
def eventOf (q : Ctl Θ X) (S : SC) : Act Θ X → Option (Ev Θ X)
  | .tau _ => tauEvent q
  | .op _ r o _ _ => opEvent q S o r
  | _ => none

/-- The event of context `c` in one element of the history. -/
def eventAt (c : Nat) (p : Config (Ctl Θ X) × Act Θ X) : List (Ev Θ X) :=
  if p.2.ctx = c then ((p.1.Q c).bind fun q => eventOf q p.1.st.S p.2).toList else []

/-- The events of the activations of context `c` along a history (B2.2.2). -/
def trail (c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List (Ev Θ X) := h.flatMap (eventAt c)

/-! ## The steps of a control -/

variable (Θ X) in
/-- The steps of a control once its user code has begun, with their event, abstracted from the shared
components (B1.2, B1.6, B2.2–B2.8, B4.4.2, B4.6.1). `call`, `deliver` and `back` are the O6 of a call, the O4 of its
delivery and the O7 of its invocation; they concern no activation. The last two are the epilogue of the entry and the record of
completion. A step of an operation head may be a success, one phase of a compound form, or a declared
failure. -/
inductive Move : Ctl Θ X → Option (Ev Θ X) → Ctl Θ X → Prop where
  | next {ph env pay q k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run .skip, .seq q :: k, n⟩ none ⟨ph, env, pay, .run q, k, n⟩
  | again {ph env pay p k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run .skip, .loop p :: k, n⟩ none ⟨ph, env, pay, .run p, .loop p :: k, n⟩
  | blockEnd {ph env pay ℓ x k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run .skip, .block ℓ x :: k, n⟩ none ⟨ph, env, pay, .run .skip, k, n⟩
  | seq {ph env pay p q k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run (.seq p q), k, n⟩ none ⟨ph, env, pay, .run p, .seq q :: k, n⟩
  | cond {ph env pay t p q k n} {b : Bool} : Phase.User ph → testOf env t = some b →
      Move ⟨ph, env, pay, .run (.cond t p q), k, n⟩ none ⟨ph, env, pay, .run (if b then p else q), k, n⟩
  | edge {ph env pay w p q k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run (.edge w p q), k, n⟩ none ⟨ph, env, pay, .run q, k, n⟩
  | loop {ph env pay p k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run (.loop p), k, n⟩ none ⟨ph, env, pay, .run p, .loop p :: k, n⟩
  | block {ph env pay ℓ x p k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run (.block ℓ x p), k, n⟩ none ⟨ph, env, pay, .run p, .block ℓ x :: k, n⟩
  | exit {ph env pay w o v k n} : Phase.User ph → (∀ e, o = some e → e.eval env = v ∧ v ≠ none) →
      (o = none → v = none) →
      Move ⟨ph, env, pay, .run (.exit w o), k, n⟩ none ⟨ph, env, v, .leave w, k, n⟩
  | passSeq {ph env pay w q k n} : Phase.User ph →
      Move ⟨ph, env, pay, .leave w, .seq q :: k, n⟩ none ⟨ph, env, pay, .leave w, k, n⟩
  | passLoop {ph env pay w p k n} : Phase.User ph →
      Move ⟨ph, env, pay, .leave w, .loop p :: k, n⟩ none ⟨ph, env, pay, .leave w, k, n⟩
  | passBlock {ph env pay w ℓ x k n} : Phase.User ph → w.target ≠ ℓ →
      Move ⟨ph, env, pay, .leave w, .block ℓ x :: k, n⟩ none ⟨ph, env, pay, .leave w, k, n⟩
  | land {ph env pay w ℓ x k n} : Phase.User ph → w.target = ℓ →
      Move ⟨ph, env, pay, .leave w, .block ℓ x :: k, n⟩ none ⟨ph, bind env x pay, none, .run .skip, k, n⟩
  | intro {ph env pay x o v k k' n} : Phase.User ph → o.eval env = some v →
      onLexical (·.introduce x) k = some k' →
      Move ⟨ph, env, pay, .run (.intro x o), k, n⟩ none ⟨ph, bind env (some x) (some v), pay, .run .skip, k', n⟩
  | register {ph env pay a p vs A k k' n} : Phase.User ph → capture env a.prep = some vs →
      lexical k = some A → onLexical (·.enroll ⟨a, vs, p⟩) k = some k' →
      Move ⟨ph, env, pay, .run (.register a p), k, n⟩ (some (.enroll A.id ⟨a, vs, p⟩))
        ⟨ph, env, pay, .run .skip, k', n⟩
  | enter {ph env pay d p k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run (.scope d p), k, n⟩ (some (.enter n d))
        ⟨ph, env, pay, .opening ⟨n, d, none, [], []⟩ p, k, n + 1⟩
  | opened {ph env pay A p k n} : Phase.User ph → A.decl.unit = none →
      Move ⟨ph, env, pay, .opening A p, k, n⟩ none ⟨ph, env, pay, .run p, .scope A :: k, n⟩
  | created {ph env env' pay A p u d k n} : Phase.User ph → A.decl.unit = some d →
      Move ⟨ph, env, pay, .opening A p, k, n⟩ (some (.create A.id u))
        ⟨ph, env', pay, .run p, .scope { A with unit := some u } :: k, n⟩
  | bodyEnd {ph env pay A k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run .skip, .scope A :: k, n⟩ (some (.close A.id none))
        ⟨ph, env, pay, .close none A (A.agenda none), k, n⟩
  | bodyLeft {ph env pay w A k n} : Phase.User ph →
      Move ⟨ph, env, pay, .leave w, .scope A :: k, n⟩ (some (.close A.id (some w)))
        ⟨ph, env, pay, .close (some w) A (A.agenda (some w)), k, n⟩
  | fin {ph env pay w A e t k n} : Phase.User ph →
      Move ⟨ph, env, pay, .close w A (.fin e :: t), k, n⟩ none ⟨ph, env, pay, .close w A t, k, n⟩
  | start {ph env pay w A a t k n} : Phase.User ph →
      Move ⟨ph, env, pay, .close w A (.act a :: t), k, n⟩ (some (.start A.id a))
        ⟨ph, install env a.vals, none, .run (.scope a.decl.region (a.body.atEdge w)),
          .closing w pay A a t :: k, n⟩
  | finish {ph env pay w v A a t k n} : Phase.User ph →
      Move ⟨ph, env, pay, .run .skip, .closing w v A a t :: k, n⟩ (some (.finish A.id a))
        ⟨ph, env, v, .close w A t, k, n⟩
  | free {ph env pay w A u k n} : Phase.User ph → A.unit = some u →
      Move ⟨ph, env, pay, .close w A [], k, n⟩ (some (.free A.id u))
        ⟨ph, env, pay, .close w { A with unit := none } [], k, n⟩
  | retire {ph env pay w A k n} : Phase.User ph → A.unit = none →
      Move ⟨ph, env, pay, .close w A [], k, n⟩ (some (.retire A.id))
        ⟨ph, unbind env (A.binds ++ A.decl.names), pay, afterClose w, k, n⟩
  | op {ph env env' pay h x alt fail p k n} : Phase.User ph → (∀ y, some y ≠ x → env' y = env y) →
      (p = .skip ∨ p = alt ∨ p = fail ∨ ∃ z y a b, h = .ext z b ∧ p = .op (.ext y a) x alt fail) →
      Move ⟨ph, env, pay, .run (.op h x alt fail), k, n⟩ none ⟨ph, env', pay, .run p, k, n⟩
  | call {ph env pay c k n} {t : Func Θ X × Entering} {f a p : Nat} : Phase.User ph → t.1.Formed → c.bound env = some t.2 →
      t.2.Fits t.1.sig → Move ⟨ph, env, pay, .run (.call c), k, n⟩ none
        ((⟨ph, env, pay, .run (.call c), k, n⟩ : Ctl Θ X).call c t f a p)
  | deliver {ph env pay I k n} : Phase.User ph → I.due.isSome → I.sent = false →
      Move ⟨ph, env, pay, .run .skip, .frame I :: k, n⟩ none ⟨ph, env, pay, .run .skip, .frame { I with sent := true } :: k, n⟩
  | back {ph env pay I k n} : Phase.User ph → (I.due = none ∨ I.sent = true) →
      Move ⟨ph, env, pay, .run .skip, .frame I :: k, n⟩ none ⟨ph, I.env, I.pay, .run .skip, k, n⟩
  | launch {ph env pay c x v k n} : Phase.User ph → Move ⟨ph, env, pay, .run (.launch c x), k, n⟩ none ⟨ph, bind env x v, pay, .run .skip, k, n⟩
  | ended {env pay n} : Move ⟨.body, env, pay, .run .skip, [], n⟩ none ⟨.body, env, pay, .run .skip, [], n⟩
  | epilogue {env pay n} :
      Move ⟨.entry, env, pay, .run .skip, [], n⟩ none ⟨.returned, env, pay, .run .skip, [], n⟩
  | status {env pay n} :
      Move ⟨.entry, env, pay, .run .skip, [], n⟩ none ⟨.delivered, env, pay, .run .skip, [], n⟩
  | quit {env pay n} :
      Move ⟨.delivered, env, pay, .run .skip, [], n⟩ none ⟨.returned, env, pay, .run .skip, [], n⟩
  | complete {env pay cur k n} :
      Move ⟨.returned, env, pay, cur, k, n⟩ none ⟨.completed, env, pay, cur, k, n⟩

/-- The user code of a control has begun (B1.6): it is not in a preparation of the boot control. -/
def Phase.Begun (ph : Phase) : Prop := ∀ n, ph ≠ .prep n

theorem Phase.User.begun {ph : Phase} (h : ph.User) : ph.Begun := by
  intro n hn; subst hn; exact h

theorem Move.begun {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') :
    q'.phase.Begun := by
  cases h <;> first | (rename_i hu _ _ _; exact hu.begun) | (rename_i hu _ _; exact hu.begun) |
    (rename_i hu _; exact hu.begun) | (rename_i hu; exact hu.begun) | (intro n h; cases h)

/-- A local step of the machine is a step of the control, with its event. -/
theorem tau_move {q q' : Ctl Θ X} (h : tauStep q = some q') : Move Θ X q (tauEvent q) q' := by
  obtain ⟨hu, ⟨d, p, hc, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hu; subst hc
    exact .enter hu
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    clear h
    have h : tauCur env pay cur k = some (env', pay', cur', k') := h'
    clear h'
    simp only at hu ⊢
    unfold tauCur at h
    split at h
    case h_1 => cases h; exact .next hu
    case h_2 => cases h; exact .again hu
    case h_3 => cases h; exact .blockEnd hu
    case h_4 => cases h; exact .seq hu
    case h_5 =>
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
      cases h; exact .cond hu hb
    case h_6 => cases h; exact .edge hu
    case h_7 => cases h; exact .loop hu
    case h_8 => cases h; exact .block hu
    case h_9 => cases h; exact .exit hu (by simp) (by simp)
    case h_10 =>
      obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
      cases h; exact .exit hu (by simp [hv]) (by simp)
    case h_11 => cases h; exact .passSeq hu
    case h_12 => cases h; exact .passLoop hu
    case h_13 =>
      split at h
      · cases h; exact .land hu ‹_›
      · cases h; exact .passBlock hu ‹_›
    case h_14 =>
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k₁, hk, h⟩ := Option.map_eq_some_iff.1 h
      cases h; exact .intro hu hv hk
    case h_15 =>
      obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k₁, hk, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨-, A, -, hA, -⟩ := onLexical_live hk
      simp only [tauEvent, hv, hA, Option.bind_some, Option.map_some]
      exact .register hu hv hA hk
    case h_16 =>
      split at h
      · rename_i hn; cases h; exact .opened hu (by simpa using hn)
      · cases h
    case h_17 => cases h; exact .bodyEnd hu
    case h_18 => cases h; exact .bodyLeft hu
    case h_19 => cases h; exact .start hu
    case h_20 => cases h; exact .finish hu
    case h_21 =>
      split at h
      · rename_i hn; cases h; exact .retire hu (by simpa using hn)
      · cases h
    case h_22 => cases h

/-- A successful operation of the machine is a step of the control, with its event. -/
theorem op_move {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {q : Ctl Θ X} {c : Nat}
    {r : Req Θ X} {st : Shared} {o : Obs} {out : Out Θ X} (hb : q.phase.Begun)
    (hr : request P q = some r) (hout : OutRel E c r st o out) :
    Move Θ X q (opEvent q st.S o r) (resume P q out.w) := by
  by_cases hu : q.phase.User
  · rcases request_user hu hr with ⟨hd, x, alt, fail, hcur, hreq⟩ | ⟨h1, h2, h3, rfl⟩ |
      ⟨A, p, u, d, hcur, hau, hreq, rfl⟩ | ⟨w, A, e, t, d, hcur, hreq, rfl⟩ | ⟨w, A, u, hcur, hau, rfl⟩ |
      ⟨c, t, hcur, ht, rfl⟩ | ⟨I, k, hcur, hk, rfl⟩ | ⟨c, x, t, hcur, ht, rfl⟩ | ⟨hph, hcur, hk, rfl⟩
    · have he : opEvent q st.S o r = none := by cases r <;> simp [opEvent, hcur]
      rw [he]
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur hu; subst hcur
      cases hw : out.w with
      | done e res =>
        have : resume P ⟨ph, env, pay, .run (.op hd x alt fail), k, n⟩ (.done e res) =
            ⟨ph, bind env x res, pay, .run (match e with | .normal => .skip | .casFailure => alt), k, n⟩ := by
          cases ph with
          | entry | body => cases e <;> rfl
          | _ => exact False.elim hu
        rw [this]
        refine .op hu (fun y hy => ?_) (by cases e <;> simp)
        unfold bind
        split
        · rename_i y' _; have : y ≠ y' := fun h => hy (by rw [h])
          simp [this]
        · rfl
      | more r' =>
        obtain ⟨y, z, args, b, rfl, rfl⟩ : ∃ y z args b, hd = .ext y b ∧ r' = .ext z args := by
          cases r with
          | core d => obtain ⟨_, _, hw', _⟩ := hout; rw [hw] at hw'; cases hw'
          | ext y b =>
            obtain ⟨z, args, rfl⟩ := hE.more _ _ _ _ _ _ _ hout hw
            cases hd with
            | ext y' b' => exact ⟨y', z, args, b', rfl, rfl⟩
            | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hreq
        exact .op hu (fun _ _ => rfl) (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl⟩)))
    · rw [outRel_core hout]
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at h1 h2 h3; subst h1; subst h2; subst h3
      have he : ∀ e res, resume P (⟨.entry, env, pay, .run .skip, [], n⟩ : Ctl Θ X) (.done e res) =
          ⟨if P.status.isSome then .delivered else .returned, env, pay, .run .skip, [], n⟩ := fun _ _ => rfl
      rw [he]
      cases P.status
      · exact .epilogue
      · exact .status
    · rw [outRel_core hout]
      obtain ⟨pr, ow, -, hc⟩ := A.created_eq (S := st.S) (o := o) hau hreq
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur hu hc; subst hcur
      have : resume P ⟨ph, env, pay, .opening A p, k, n⟩ (.done (result st.S d o).1 (result st.S d o).2) =
          ⟨ph, u.designate env st.S.A.length st.S.P.length, pay, .run p,
            .scope { A with unit := some ⟨st.S.P.length, st.S.A.length, ow⟩ } :: k, n⟩ := by
        show resumeDone P _ _ _ = _
        cases ph with
        | entry | body => simp only [resumeDone, hc]
        | _ => exact False.elim hu
      rw [this]
      simp only [opEvent, hc, Option.map_some]
      exact .created hu hau
    · rw [outRel_core hout]
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur hu; subst hcur
      cases ph <;> first | exact hu.elim | exact .fin hu
    · rw [outRel_core hout]
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur hu; subst hcur
      simp only [opEvent, hau, Option.map_some]
      cases ph <;> first | exact hu.elim | exact .free hu hau
    · rw [outRel_core hout, show opEvent q st.S o _ = none by simp [opEvent, hcur]]
      refine Eq.subst (motive := fun x => Move Θ X q none x) (ctl_call hu hcur ht).symm ?_
      obtain ⟨hg, hbd, hft⟩ := entering_some.1 ht
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur; subst hcur
      exact .call hu (resolve_some (select_some.1 hg).2.1).2.2.1 hbd hft
    · rw [outRel_core hout, show opEvent q st.S o _ = none by simp [opEvent, hcur]]
      refine Eq.subst (motive := fun x => Move Θ X q none x) (ctl_back hu hcur hk).symm ?_
      obtain ⟨ph, env, pay, cur, k', n⟩ := q
      simp only at hcur hk; subst hcur; subst hk
      rcases back_cases (Θ := Θ) (⟨ph, env, pay, .run .skip, .frame I :: k, n⟩ : Ctl Θ X) I k with ⟨t, h₁, h₂, -, h⟩ | ⟨h₁, -, h⟩ <;> rw [h]
      · exact .deliver hu (by rw [h₁]; rfl) h₂
      · exact .back hu h₁
    · rw [outRel_core hout, show opEvent q st.S o _ = none by simp [opEvent, hcur]]
      refine Eq.subst (motive := fun x => Move Θ X q none x) (ctl_launch (P := P) (e := (result st.S (t.1.departs t.2 : Demand Θ) o).1) (res := (result st.S (t.1.departs t.2 : Demand Θ) o).2) hu hcur).symm ?_
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur; subst hcur
      exact .launch hu
    · rw [outRel_core hout, show opEvent q st.S o _ = none by simp [opEvent, hcur]]
      refine Eq.subst (motive := fun x => Move Θ X q none x) (ctl_finish (P := P) (e := (result st.S (.finish : Demand Θ) o).1) (res := (result st.S (.finish : Demand Θ) o).2) hph hcur hk).symm ?_
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hph hcur hk; subst hph; subst hcur; subst hk
      exact .ended
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | prep n => exact absurd rfl (hb n)
    | returned => simp [request] at hr
    | completed => simp [request] at hr
    | delivered =>
      cases cur with
      | run p => cases p <;> cases k <;> cases hr; rw [outRel_core hout]; exact .quit
      | _ => cases hr
    | entry => exact absurd trivial hu
    | body => exact absurd trivial hu

/-- A declared failure is a step of the control without event (B1.2, row `fail`). -/
theorem fail_move {P : Program Θ X} {q : Ctl Θ X} {x : X} {args : List LVal} (hb : q.phase.Begun)
    (hr : request P q = some (.ext x args)) : Move Θ X q none (resumeFail q) := by
  by_cases hu : q.phase.User
  · rcases request_user hu hr with ⟨hd, y, alt, fail, hcur, -⟩ | ⟨-, -, -, h⟩ |
      ⟨_, _, _, _, -, -, -, h⟩ | ⟨_, _, _, _, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨-, -, -, h⟩
    · obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hcur hu; subst hcur
      exact .op hu (fun _ _ => rfl) (.inr (.inr (.inl rfl)))
    all_goals cases h
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | prep n => exact absurd rfl (hb n)
    | returned => simp [request] at hr
    | completed => simp [request] at hr
    | delivered =>
      cases cur with
      | run p => cases p <;> cases k <;> cases hr
      | _ => cases hr
    | entry => exact absurd trivial hu
    | body => exact absurd trivial hu

/-! ## The projection of an execution -/

/-- One transition of the machine as seen by context `c`: its control is kept, or makes one step with its
event, or is removed at its own termination. -/
theorem step_move {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {c : Nat} {q : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q c = some q) (hb : q.phase.Begun) :
    (a.ctx ≠ c ∧ σ'.Q c = some q) ∨ (a.ctx = c ∧ ∃ q', Move Θ X q (eventOf q σ.st.S a) q' ∧
      ∀ q₁, σ'.Q c = some q₁ → q₁ = q') := by
  by_cases hdc : a.ctx = c
  · refine .inr ⟨hdc, ?_⟩
    subst hdc
    cases h with
    | @tau d q₀ q₁ hd ht =>
      rw [show σ.Q d = some q from hq] at hd; cases hd
      exact ⟨q₁, tau_move ht, fun q' h => by simpa [Config.next, CtlChange.apply, Act.ctx] using h.symm⟩
    | @complete q₀ hd hph =>
      rw [show σ.Q 0 = some q from hq] at hd; cases hd
      refine ⟨{ q with phase := .completed }, ?_,
        fun q' h => by simpa [Config.next, CtlChange.apply, Act.ctx] using h.symm⟩
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hph; subst hph; exact .complete
    | @failed d q₀ x args lbls st' hd hr hf =>
      rw [show σ.Q d = some q from hq] at hd; cases hd
      exact ⟨_, fail_move hb hr, fun q' h => by simpa [Config.next, CtlChange.apply, Act.ctx] using h.symm⟩
    | @op d q₀ r o out hd hr ho hout =>
      rw [show σ.Q d = some q from hq] at hd; cases hd
      refine ⟨_, op_move hE hb hr hout, fun q' h => ?_⟩
      have hnew : ∀ e q', P.brings q σ.st.S out = some (e, q') → e ≠ d := by
        intro e q' hf he
        subst he
        exact not_live_of_ge (Decidable.byContradiction fun hlt =>
          lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) (brings_fresh hE hr hout hf)) ((hσ e).1 (by
            rw [show σ.Q e = some q from hq]; simp))
      have hself : (σ.next d ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩
          out.st).Q d = if out.retire then none else some (resume P q out.w) := by
        unfold Config.next CtlChange.apply
        cases hf : P.brings q σ.st.S out with
        | none => simp
        | some eq => obtain ⟨e, q'⟩ := eq; simp [Ne.symm (hnew e q' hf)]
      rw [show (Act.op d r o out.lbls ((P.brings q σ.st.S out).map Prod.fst)).ctx = d from rfl, hself] at h
      cases hret : out.retire with
      | false => simpa [hret] using h.symm
      | true => simp [hret] at h
  · refine .inl ⟨hdc, ?_⟩
    rw [step_keeps hE h hdc (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp)]
    exact hq

variable (Θ X) in
/-- The successive steps of a control, with their events in order. -/
inductive Moves : Ctl Θ X → List (Ev Θ X) → Ctl Θ X → Prop where
  | refl (q : Ctl Θ X) : Moves q [] q
  | step {q q₁ q' : Ctl Θ X} {es : List (Ev Θ X)} {e : Option (Ev Θ X)} : Moves q es q₁ →
      Move Θ X q₁ e q' → Moves q (es ++ e.toList) q'

/-- The control of `c` at the end of a prefix; a stop keeps it (B1-D01). -/
def ctlAt (c : Nat) : RunState (Ctl Θ X) → Option (Ctl Θ X)
  | .running σ | .stopped σ => σ.Q c

theorem trail_append (c : Nat) (h h' : List (Config (Ctl Θ X) × Act Θ X)) :
    trail c (h ++ h') = trail c h ++ trail c h' := List.flatMap_append

/-- On every prefix of every execution of the machine, the control of `c` makes the steps whose events are
those of its history (B2.2.2), whatever the interleaving with the other contexts. If the control has been
removed at the termination of its context, they are those up to this termination. -/
theorem run_moves {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hb : q.phase.Begun) :
    ∃ q', Moves Θ X q (trail c h) q' ∧ ∀ q₁, ctlAt c s = some q₁ → q₁ = q' := by
  -- the property at the end of a prefix, with the liveness needed to go on
  let I : List (Config (Ctl Θ X) × Act Θ X) → RunState (Ctl Θ X) → Prop := fun h s =>
    ∃ q', Moves Θ X q (trail c h) q' ∧ q'.phase.Begun ∧ (∀ q₁, ctlAt c s = some q₁ → q₁ = q') ∧
      ∀ σ₁, s = .running σ₁ → ControlLive σ₁ ∧ lifeOf σ₁.st.S c ≠ none
  have key : ∀ {s₁ : RunState (Ctl Θ X)} {h₂ : List (Config (Ctl Θ X) × Act Θ X)} {s₂ : RunState (Ctl Θ X)},
      Run (Step P E m) s₁ h₂ s₂ → ∀ h₁, I h₁ s₁ → I (h₁ ++ h₂) s₂ := by
    intro s₁ h₂ s₂ hr
    induction hr with
    | nil => intro h₁ hi; simpa using hi
    | @cons σ₁ a s₂ s₃ h hs _ ih =>
      intro h₁ ⟨q', hm, hb', hc, hl⟩
      obtain ⟨hσ₁, hreg⟩ := hl σ₁ rfl
      rw [show h₁ ++ (σ₁, a) :: h = (h₁ ++ [(σ₁, a)]) ++ h by simp]
      refine ih _ ?_
      have htr : trail c (h₁ ++ [(σ₁, a)]) = trail c h₁ ++ eventAt c (σ₁, a) := by
        rw [trail_append]; simp [trail]
      show ∃ q', _
      rw [htr]
      cases s₂ with
      | stopped σ₂ =>
        have he : eventAt c (σ₁, a) = [] := by
          cases hs with
          | trap | exhausted => simp only [eventAt, eventOf]; split <;> simp
        have hsame : σ₂ = σ₁ := by cases hs <;> rfl
        subst hsame
        exact ⟨q', by rw [he, List.append_nil]; exact hm, hb', hc, fun _ h => by cases h⟩
      | running σ₂ =>
        have hnext := (⟨controlLive_step hE hσ₁ hs, step_registered hE hs hreg⟩ :
          ControlLive σ₂ ∧ lifeOf σ₂.st.S c ≠ none)
        have hrest : ∀ σ', RunState.running σ₂ = .running σ' → ControlLive σ' ∧ lifeOf σ'.st.S c ≠ none :=
          fun σ' h => by cases h; exact hnext
        cases hq₁ : σ₁.Q c with
        | none =>
          have he : eventAt c (σ₁, a) = [] := by simp only [eventAt, hq₁]; split <;> rfl
          refine ⟨q', by rw [he, List.append_nil]; exact hm, hb', fun q₁ h => ?_, hrest⟩
          exfalso
          have hdone : lifeOf σ₁.st.S c = some .done := by
            cases hl : lifeOf σ₁.st.S c with
            | none => exact absurd hl hreg
            | some x => cases x with
              | done => rfl
              | live => exact absurd hq₁ ((hσ₁ c).2 (live_iff_life.2 hl))
          have := live_iff_life.1 ((hnext.1 c).1 (by rw [show σ₂.Q c = some q₁ from h]; simp))
          rw [step_dead hE hs hdone] at this; cases this
        | some q₁ =>
          obtain rfl := hc q₁ hq₁
          rcases step_move hE hσ₁ hs hq₁ hb' with ⟨hn, hk⟩ | ⟨hd, q₂, hmv, hk⟩
          · have he : eventAt c (σ₁, a) = [] := by simp [eventAt, hn]
            refine ⟨q₁, by rw [he, List.append_nil]; exact hm, hb', fun q₂ h => ?_, hrest⟩
            rw [show σ₂.Q c = some q₂ from h] at hk; exact Option.some.inj hk
          · have he : eventAt c (σ₁, a) = (eventOf q₁ σ₁.st.S a).toList := by simp [eventAt, hd, hq₁]
            exact ⟨q₂, by rw [he]; exact .step hm hmv, hmv.begun, hk, hrest⟩
  obtain ⟨q', h₁, -, h₂, -⟩ := key hr [] ⟨q, .refl q, hb, fun q₁ h => by
    rw [show σ.Q c = some q₁ from h] at hq; exact Option.some.inj hq, fun σ₁ h => by
      cases h; exact ⟨hσ, by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp⟩⟩
  exact ⟨q', h₁, h₂⟩

/-! ## The steps of the live activations -/

variable (Θ X) in
/-- The steps of the live activations, with the next identity of the control (B2.2.2, B2.8.1). A new
activation is the innermost one and takes the next identity; an introduction or a registration changes the
enclosing lexical activation; every other step concerns the innermost activation, and only this one is
removed. -/
inductive Shift : Nat → List (Activation Θ X × Stage Θ X) → Option (Ev Θ X) → Nat →
    List (Activation Θ X × Stage Θ X) → Prop where
  | stay {n L} : Shift n L none n L
  | enter {n L} (d : ScopeDecl) :
      Shift n L (some (.enter n d)) (n + 1) ((⟨n, d, none, [], []⟩, .opening) :: L)
  | opened {n A L} : A.decl.unit = none → Shift n ((A, .opening) :: L) none n ((A, .body) :: L)
  | create {n A L d} (u : UnitRef) : A.decl.unit = some d →
      Shift n ((A, .opening) :: L) (some (.create A.id u)) n (({ A with unit := some u }, .body) :: L)
  | intro {n R A L} (x : Nat) : (∀ p ∈ R, p.2 = .body ∧ p.1.decl.region = true) → A.decl.region = false →
      Shift n (R ++ (A, .body) :: L) none n (R ++ (A.introduce x, .body) :: L)
  | enroll {n R A L} (a : Action Θ X) : (∀ p ∈ R, p.2 = .body ∧ p.1.decl.region = true) →
      A.decl.region = false →
      Shift n (R ++ (A, .body) :: L) (some (.enroll A.id a)) n (R ++ (A.enroll a, .body) :: L)
  | close {n A L} (w : Option Way) :
      Shift n ((A, .body) :: L) (some (.close A.id w)) n ((A, .closing w (A.agenda w)) :: L)
  | fin {n A L w e t} : Shift n ((A, .closing w (.fin e :: t)) :: L) none n ((A, .closing w t) :: L)
  | start {n A L w a t} :
      Shift n ((A, .closing w (.act a :: t)) :: L) (some (.start A.id a)) n ((A, .acting w a t) :: L)
  | finish {n A L w a t} :
      Shift n ((A, .acting w a t) :: L) (some (.finish A.id a)) n ((A, .closing w t) :: L)
  | free {n A L w u} : A.unit = some u →
      Shift n ((A, .closing w []) :: L) (some (.free A.id u)) n (({ A with unit := none }, .closing w []) :: L)
  | retire {n A L w} : A.unit = none →
      Shift n ((A, .closing w []) :: L) (some (.retire A.id)) n L

/-- Every step of a control is a step of its live activations. -/
theorem move_shift {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') :
    Shift Θ X q.next q.live e q'.next q'.live := by
  cases h with
  | intro _ _ hk =>
    obtain ⟨R, A, L, -, h₂, h₃, h₄, h₅⟩ := onLexical_live hk
    simp only [Ctl.live, Cur.live, List.nil_append, h₄, h₅]
    exact .intro _ h₃ h₂
  | register _ _ hl hk =>
    obtain ⟨R, A, L, h₁, h₂, h₃, h₄, h₅⟩ := onLexical_live hk
    rw [hl] at h₁; cases h₁
    simp only [Ctl.live, Cur.live, List.nil_append, h₄, h₅]
    exact .enroll _ h₃ h₂
  | enter => exact .enter _
  | opened _ h => exact .opened h
  | created _ h => exact .create _ h
  | bodyEnd => exact .close _
  | bodyLeft => exact .close _
  | fin => exact .fin
  | start => exact .start
  | finish => exact .finish
  | free _ h => exact .free h
  | @retire _ _ _ w _ _ _ _ h =>
    show Shift Θ X _ _ _ _ ((afterClose w).live ++ _)
    cases w <;> exact .retire h
  | _ => exact .stay

/-! ## The history of one activation -/

variable (Θ X) in
/-- The history of the activation `i` (B2.2.2, B2.7.1–2, B2.8.1; B5.6.1–2): its events in order, with the
state it has reached, `none` once it is removed. An activation is entered, creates its unit if it
declares one, runs its body, which can introduce bindings and register actions, and is closed once by a
fixed edge: the agenda of this edge is performed in order, the unit is freed if there is one, then the
activation is removed. -/
inductive Story (i : Nat) : List (Ev Θ X) → Option (Activation Θ X × Stage Θ X) → Prop where
  | enter (d : ScopeDecl) : Story i [.enter i d] (some (⟨i, d, none, [], []⟩, .opening))
  | opened {E A} : Story i E (some (A, .opening)) → A.decl.unit = none → Story i E (some (A, .body))
  | create {E A d} (u : UnitRef) : Story i E (some (A, .opening)) → A.decl.unit = some d →
      Story i (E ++ [.create i u]) (some ({ A with unit := some u }, .body))
  | intro {E A} (x : Nat) : Story i E (some (A, .body)) → Story i E (some (A.introduce x, .body))
  | enroll {E A} (a : Action Θ X) : Story i E (some (A, .body)) →
      Story i (E ++ [.enroll i a]) (some (A.enroll a, .body))
  | close {E A} (w : Option Way) : Story i E (some (A, .body)) →
      Story i (E ++ [.close i w]) (some (A, .closing w (A.agenda w)))
  | fin {E A w e t} : Story i E (some (A, .closing w (.fin e :: t))) →
      Story i E (some (A, .closing w t))
  | start {E A w a t} : Story i E (some (A, .closing w (.act a :: t))) →
      Story i (E ++ [.start i a]) (some (A, .acting w a t))
  | finish {E A w a t} : Story i E (some (A, .acting w a t)) →
      Story i (E ++ [.finish i a]) (some (A, .closing w t))
  | free {E A w u} : Story i E (some (A, .closing w [])) → A.unit = some u →
      Story i (E ++ [.free i u]) (some ({ A with unit := none }, .closing w []))
  | retire {E A w} : Story i E (some (A, .closing w [])) → A.unit = none →
      Story i (E ++ [.retire i]) none

/-- The events of the activation `i`. -/
def eventsOf (i : Nat) (es : List (Ev Θ X)) : List (Ev Θ X) := es.filter fun e => decide (e.id = i)

theorem eventsOf_append (i : Nat) (es es' : List (Ev Θ X)) :
    eventsOf i (es ++ es') = eventsOf i es ++ eventsOf i es' := List.filter_append ..

/-- The identity taken by the entry of an activation. -/
def Ev.entered? : Ev Θ X → Option Nat
  | .enter i _ => some i
  | _ => none

variable (Θ X) in
/-- The identities and histories of the activations of a control (B2.2.2), after the events `es` of a
control whose next identity was `n₀` when it had no live activation: the entered identities are the
consecutive numbers from `n₀`; the live ones decrease strictly from the innermost activation; each entered
identity has one history, live or removed; no event concerns another identity. -/
structure Ledger (n₀ : Nat) (es : List (Ev Θ X)) (n : Nat) (L : List (Activation Θ X × Stage Θ X)) :
    Prop where
  le : n₀ ≤ n
  entered : es.filterMap Ev.entered? = List.range' n₀ (n - n₀)
  sorted : (L.map (·.1.id)).Pairwise (· > ·)
  bound : ∀ p ∈ L, n₀ ≤ p.1.id ∧ p.1.id < n
  live : ∀ p ∈ L, Story Θ X p.1.id (eventsOf p.1.id es) (some p)
  gone : ∀ i, n₀ ≤ i → i < n → i ∉ L.map (·.1.id) → Story Θ X i (eventsOf i es) none
  other : ∀ i, i < n₀ ∨ n ≤ i → eventsOf i es = []

theorem Ledger.start (n : Nat) : Ledger Θ X n [] n [] :=
  ⟨Nat.le_refl _, by simp, .nil, by simp, by simp, fun i h h' => by omega, fun _ _ => rfl⟩

/-- A step of one live activation keeps the ledger. -/
theorem Ledger.update {n₀ n : Nat} {es : List (Ev Θ X)} {R L : List (Activation Θ X × Stage Θ X)}
    {p p' : Activation Θ X × Stage Θ X} {e : Option (Ev Θ X)} (h : Ledger Θ X n₀ es n (R ++ p :: L))
    (hid : p'.1.id = p.1.id) (he : ∀ x, e = some x → x.id = p.1.id ∧ x.entered? = none)
    (hs : Story Θ X p.1.id (eventsOf p.1.id es) (some p) →
      Story Θ X p.1.id (eventsOf p.1.id es ++ e.toList) (some p')) :
    Ledger Θ X n₀ (es ++ e.toList) n (R ++ p' :: L) := by
  have hids : (R ++ p' :: L).map (·.1.id) = (R ++ p :: L).map (·.1.id) := by simp [hid]
  have hown : eventsOf p.1.id (es ++ e.toList) = eventsOf p.1.id es ++ e.toList := by
    rw [eventsOf_append]
    cases e with
    | none => rfl
    | some x => simp [eventsOf, (he x rfl).1]
  have hoth : ∀ i, i ≠ p.1.id → eventsOf i (es ++ e.toList) = eventsOf i es := by
    intro i hi
    rw [eventsOf_append]
    cases e with
    | none => simp [eventsOf]
    | some x => simp [eventsOf, (he x rfl).1, Ne.symm hi]
  have hp : p ∈ R ++ p :: L := by simp
  have hne : ∀ r ∈ R ++ L, r.1.id ≠ p.1.id := by
    intro r hr heq
    have := h.sorted
    rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at this
    obtain ⟨-, ⟨h₂, -⟩, h₃⟩ := this
    rcases List.mem_append.1 hr with hr | hr
    · have := h₃ _ (List.mem_map_of_mem hr) _ List.mem_cons_self; omega
    · have := h₂ _ (List.mem_map_of_mem hr); omega
  refine ⟨h.le, ?_, by rw [hids]; exact h.sorted, ?_, ?_, ?_, ?_⟩
  · rw [List.filterMap_append, h.entered]
    cases e with
    | none => simp
    | some x => simp [(he x rfl).2]
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.bound r (by simp [hr])
    · rcases List.mem_cons.1 hr with rfl | hr
      · rw [hid]; exact h.bound p hp
      · exact h.bound r (by simp [hr])
  · intro r hr
    by_cases hrp : r = p'
    · subst hrp; rw [hid, hown]; exact hs (h.live p hp)
    · have hr' : r ∈ R ++ L := by
        rcases List.mem_append.1 hr with hr | hr
        · simp [hr]
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact absurd rfl hrp
          · simp [hr]
      rw [hoth _ (hne r hr')]
      exact h.live r (by rcases List.mem_append.1 hr' with h | h <;> simp [h])
  · intro i h₁ h₂ h₃
    rw [hids] at h₃
    rw [hoth i (fun heq => h₃ (heq ▸ List.mem_map_of_mem hp))]
    exact h.gone i h₁ h₂ h₃
  · intro i hi
    have := h.bound p hp
    rw [hoth i (by omega)]; exact h.other i hi

/-- Every step of the live activations keeps the ledger (B2.2.2). -/
theorem Ledger.step {n₀ n n' : Nat} {es : List (Ev Θ X)} {L L' : List (Activation Θ X × Stage Θ X)}
    {e : Option (Ev Θ X)} (h : Ledger Θ X n₀ es n L) (hs : Shift Θ X n L e n' L') :
    Ledger Θ X n₀ (es ++ e.toList) n' L' := by
  cases hs with
  | stay => simpa using h
  | enter d =>
    have hoth : ∀ i, i ≠ n → eventsOf i (es ++ [.enter n d]) = eventsOf i es := by
      intro i hi; rw [eventsOf_append]; simp [eventsOf, Ev.id, Ne.symm hi]
    have hle := h.le
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show n + 1 - n₀ = (n - n₀) + 1 by omega, List.range'_concat]
      simp [h.entered, Ev.entered?]; omega
    · refine List.pairwise_cons.2 ⟨fun i hi => ?_, h.sorted⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact (h.bound p hp).2
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hle, by simp⟩
      · have := h.bound p hp; omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · show Story Θ X n (eventsOf n (es ++ [.enter n d])) _
        rw [eventsOf_append, h.other n (.inr (Nat.le_refl _))]
        simp only [eventsOf, Ev.id, List.nil_append, decide_true, List.filter_cons_of_pos, List.filter_nil]
        exact .enter d
      · have := (h.bound p hp).2
        show Story Θ X _ (eventsOf _ (es ++ [.enter n d])) _
        rw [hoth _ (by omega)]; exact h.live p hp
    · intro i h₁ h₂ h₃
      have hi : i ≠ n := fun heq => h₃ (by simp [heq])
      show Story Θ X _ (eventsOf _ (es ++ [.enter n d])) _
      rw [hoth i hi]
      exact h.gone i h₁ (by omega) fun hm => h₃ (List.mem_cons_of_mem _ hm)
    · intro i hi
      show eventsOf i (es ++ [.enter n d]) = []
      rw [hoth i (by omega)]; exact h.other i (by omega)
  | opened hu => exact h.update (R := []) rfl (by simp) fun hs => by simpa using hs.opened hu
  | create u hu =>
    exact h.update (R := []) rfl (by simp [Ev.id, Ev.entered?]) fun hs => hs.create u hu
  | intro x => exact h.update rfl (by simp) fun hs => by simpa using hs.intro x
  | enroll a => exact h.update rfl (by simp [Ev.id, Ev.entered?]) fun hs => hs.enroll a
  | close w => exact h.update (R := []) rfl (by simp [Ev.id, Ev.entered?]) fun hs => hs.close w
  | fin => exact h.update (R := []) rfl (by simp) fun hs => by simpa using hs.fin
  | start => exact h.update (R := []) rfl (by simp [Ev.id, Ev.entered?]) fun hs => hs.start
  | finish => exact h.update (R := []) rfl (by simp [Ev.id, Ev.entered?]) fun hs => hs.finish
  | free hu => exact h.update (R := []) rfl (by simp [Ev.id, Ev.entered?]) fun hs => hs.free hu
  | @retire A _ w hu =>
    have hb := h.bound _ List.mem_cons_self
    have hoth : ∀ i, i ≠ A.id → eventsOf i (es ++ [.retire A.id]) = eventsOf i es := by
      intro i hi; rw [eventsOf_append]; simp [eventsOf, Ev.id, Ne.symm hi]
    have hsrt := List.pairwise_cons.1 h.sorted
    have hne : ∀ p ∈ L', p.1.id ≠ A.id := fun p hp heq => by
      have := hsrt.1 _ (List.mem_map_of_mem hp); simp only at this; omega
    refine ⟨h.le, by simp [h.entered, Ev.entered?], hsrt.2, fun p hp => h.bound p (.tail _ hp), ?_, ?_, ?_⟩
    · intro p hp
      show Story Θ X _ (eventsOf _ (es ++ [.retire A.id])) _
      rw [hoth _ (hne p hp)]; exact h.live p (.tail _ hp)
    · intro i h₁ h₂ h₃
      show Story Θ X _ (eventsOf _ (es ++ [.retire A.id])) _
      by_cases hi : i = A.id
      · subst hi
        rw [eventsOf_append]
        simp only [eventsOf, Ev.id, decide_true, List.filter_cons_of_pos, List.filter_nil]
        exact (h.live _ List.mem_cons_self).retire hu
      · rw [hoth i hi]
        refine h.gone i h₁ h₂ fun hm => ?_
        rcases List.mem_cons.1 hm with h' | h'
        · exact hi h'
        · exact h₃ h'
    · intro i hi
      show eventsOf i (es ++ [.retire A.id]) = []
      rw [hoth i (by simp only at hb; omega)]; exact h.other i hi

/-- Every sequence of steps from a control without live activation has its ledger (B2.2.2). -/
theorem moves_ledger {q q' : Ctl Θ X} {es : List (Ev Θ X)} (h : Moves Θ X q es q') (hq : q.live = []) :
    Ledger Θ X q.next es q'.next q'.live := by
  induction h with
  | refl => rw [hq]; exact .start _
  | step _ hm ih => exact ih.step (move_shift hm)

/-- A live activation is not removed (B2.2.2). -/
theorem Story.live {i : Nat} {E : List (Ev Θ X)} {x : Option (Activation Θ X × Stage Θ X)}
    (h : Story Θ X i E x) (hx : x ≠ none) : .retire i ∉ E := by
  induction h with
  | retire => exact absurd rfl hx
  | enter => simp
  | opened _ _ ih | intro _ _ ih | fin _ ih => exact ih (by simp)
  | _ => rename_i ih; simp [ih (by simp)]

/-- The removal of an activation is its last event (B2.2.2, B2.8.1). -/
theorem Story.last {i : Nat} {E E₁ E₂ : List (Ev Θ X)} {x : Option (Activation Θ X × Stage Θ X)}
    (h : Story Θ X i E x) (hE : E = E₁ ++ .retire i :: E₂) : E₂ = [] ∧ x = none := by
  cases x with
  | some p => exact absurd (hE ▸ by simp) (h.live (by simp))
  | none =>
    refine ⟨?_, rfl⟩
    cases h with
    | @retire E₀ _ _ h' _ =>
      have hn := h'.live (by simp)
      rcases List.eq_nil_or_concat E₂ with rfl | ⟨E₃, e, rfl⟩
      · rfl
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hE
        exact absurd ((List.append_inj' hE rfl).1 ▸ by simp) hn

/-- The ledger of the activations of a context at the end of every prefix, from a control without live
activation whose user code has begun: that of the entry, or that of a new context (B1.6, B2.2.2). -/
theorem run_ledger {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hb : q.phase.Begun) (h0 : q.live = []) :
    ∃ q', Moves Θ X q (trail c h) q' ∧ Ledger Θ X q.next (trail c h) q'.next q'.live ∧
      ∀ q₁, ctlAt c s = some q₁ → q₁ = q' := by
  obtain ⟨q', hm, hc⟩ := run_moves hE hr hσ hq hb
  exact ⟨q', hm, moves_ledger hm h0, hc⟩

/-- B2.2.2, B2.3.1, on every prefix of every execution: the activations that a context enters, those of an
iteration included, take the consecutive identities from the initial one, each of them once; an identity
removed in a prefix `h₁` has no later event and is not live at the end of any longer prefix. -/
theorem activations_fresh {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₁ h₂ : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) (h₁ ++ h₂) s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hb : q.phase.Begun) (h0 : q.live = []) :
    (∃ n, (trail c (h₁ ++ h₂)).filterMap Ev.entered? = List.range' q.next n) ∧
      ((trail c (h₁ ++ h₂)).filterMap Ev.entered?).Nodup ∧
      ∀ i, .retire i ∈ trail c h₁ → (∀ e ∈ trail c h₂, e.id ≠ i) ∧
        ∀ q', ctlAt c s = some q' → ∀ p ∈ q'.live, p.1.id ≠ i := by
  obtain ⟨q', -, hL, hc⟩ := run_ledger hE hr hσ hq hb h0
  refine ⟨⟨_, hL.entered⟩, by rw [hL.entered]; exact List.nodup_range', fun i hi => ?_⟩
  obtain ⟨E₁, E₂, hE₁⟩ := List.append_of_mem
    (show .retire i ∈ eventsOf i (trail c h₁) from List.mem_filter.2 ⟨hi, by simp [Ev.id]⟩)
  have hsplit : eventsOf i (trail c (h₁ ++ h₂)) = E₁ ++ .retire i :: (E₂ ++ eventsOf i (trail c h₂)) := by
    rw [trail_append, eventsOf_append, hE₁]; simp
  have hrange : q.next ≤ i ∧ i < q'.next := by
    refine Decidable.byContradiction fun hn => ?_
    rw [hL.other i (by omega)] at hsplit
    simp at hsplit
  constructor
  · intro e he heq
    have hmem : e ∈ eventsOf i (trail c h₂) := List.mem_filter.2 ⟨he, by simp [heq]⟩
    have hnil : E₂ ++ eventsOf i (trail c h₂) = [] := by
      by_cases hl : i ∈ q'.live.map (·.1.id)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
        exact ((hL.live p hp).last hsplit).1
      · exact ((hL.gone i hrange.1 hrange.2 hl).last hsplit).1
    rw [(List.append_eq_nil_iff.1 hnil).2] at hmem; cases hmem
  · intro q₁ hq₁ p hp heq
    obtain rfl := hc q₁ hq₁
    subst heq
    exact absurd ((hL.live p hp).last hsplit).2 (by simp)

/-! ## The units -/

/-- An operation of a control creates or frees an automatic unit exactly when it is its O14 or its O13
(B2.1.4–5; B2.8.1, step 4): only an entered activation issues the first, for its own unit, and only a
closing whose rest is done issues the second, for the unit it has created. -/
theorem unit_event {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} {S : SC} {o : Obs}
    (hb : q.phase.Begun) (hr : request P q = some r) :
    (∀ i u, opEvent q S o r = some (.create i u) ↔ ∃ A p d pr, q.cur = .opening A p ∧ A.id = i ∧
      A.decl.unit = some d ∧ r = .core (.alloc pr u.owner d.shape) ∧ u.root = S.P.length ∧
      u.auth = S.A.length) ∧
    (∀ i u, opEvent q S o r = some (.free i u) ↔ ∃ w A, q.cur = .close w A [] ∧ A.id = i ∧
      A.unit = some u ∧ r = .core (.free u.root u.auth)) ∧
    (∀ pr ow s, r = .core (.alloc pr ow s) → ∃ i u, opEvent q S o r = some (.create i u)) ∧
    (∀ p a, r = .core (.free p a) → ∃ i u, opEvent q S o r = some (.free i u)) := by
  have hhead : ∀ {env : Env} {h : Head Θ X}, h.request env = some r →
      (∀ pr ow s, r ≠ .core (.alloc pr ow s)) ∧ ∀ p a, r ≠ .core (.free p a) := by
    intro env h h'
    constructor <;> intros <;> rintro rfl <;> cases h <;>
      simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h' <;>
      rename_i e <;> cases e <;>
      simp [EndOp.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h'
  by_cases hu : q.phase.User
  · rcases request_user hu hr with ⟨hd, x, alt, fail, hcur, hreq⟩ | ⟨h1, h2, h3, rfl⟩ |
      ⟨A, p, d, d', hcur, hau, hreq, rfl⟩ | ⟨w, A, e, t, d, hcur, hreq, rfl⟩ | ⟨w, A, u, hcur, hau, rfl⟩ |
      ⟨c, t, hcur, -, rfl⟩ | ⟨I, k, hcur, -, rfl⟩ | ⟨c, x, t, hcur, -, rfl⟩ | ⟨-, hcur, -, rfl⟩
    · obtain ⟨h₁, h₂⟩ := hhead hreq
      have he : opEvent q S o r = none := by cases r <;> simp [opEvent, hcur]
      rw [he, hcur]
      exact ⟨by simp, by simp, fun _ _ _ h => absurd h (h₁ _ _ _), fun _ _ h => absurd h (h₂ _ _)⟩
    · unfold Program.epilogue; split <;> simp [opEvent, h2]
    · obtain ⟨pr, ow, rfl, hc⟩ := A.created_eq (S := S) (o := o) hau hreq
      have he : opEvent q S o (.core (.alloc pr ow d.shape) : Req Θ X) =
          some (.create A.id ⟨S.P.length, S.A.length, ow⟩) := by simp [opEvent, hcur, hc]
      rw [he, hcur]
      refine ⟨fun i u => ⟨fun h => ?_, ?_⟩, by simp, fun _ _ _ _ => ⟨_, _, rfl⟩, by simp⟩
      · cases h; exact ⟨A, p, d, pr, rfl, rfl, hau, rfl, rfl, rfl⟩
      · rintro ⟨A', p', d₁, pr', h, rfl, -, h', h₁, h₂⟩
        cases h
        simp only [Req.core.injEq, Demand.alloc.injEq] at h'
        obtain ⟨r, a, ow⟩ := u
        obtain ⟨-, rfl, -⟩ := h'
        simp only at h₁ h₂; subst h₁; subst h₂; rfl
    · have he : opEvent q S o (.core d : Req Θ X) = none := by simp [opEvent, hcur]
      rw [he, hcur]
      cases e <;> simp only [EndOp.request, Option.map_eq_some_iff] at hreq <;>
        obtain ⟨_, -, rfl⟩ := hreq <;> simp
    · have he : opEvent q S o (.core (.free u.root u.auth) : Req Θ X) = some (.free A.id u) := by
        simp [opEvent, hcur, hau]
      rw [he, hcur]
      refine ⟨by simp, fun i u' => ⟨fun h => ?_, ?_⟩, by simp, fun _ _ _ => ⟨_, _, rfl⟩⟩
      · cases h; exact ⟨w, A, rfl, rfl, hau, rfl⟩
      · rintro ⟨w', A', h, rfl, h', -⟩
        cases h; rw [hau] at h'; cases h'; rfl
    · simp [opEvent, hcur]
    · rcases back_cases (Θ := Θ) q I k with ⟨t, -, -, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp [opEvent, hcur]
    · simp [opEvent, hcur, Func.departs]
    · simp [opEvent, hcur]
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | prep n => exact absurd rfl (hb n)
    | returned => simp [request] at hr
    | completed => simp [request] at hr
    | delivered =>
      cases cur with
      | run p => cases p <;> cases k <;> cases hr; simp [opEvent]
      | _ => cases hr
    | entry => exact absurd trivial hu
    | body => exact absurd trivial hu

/-- The places that O14 creates are the parts of their root (S1 §71: a new storage root). -/
theorem alloc_unit {k : K} {s : S3} {pr ow : Nat} {ls : LocalShape} (hst : AllocStatic k s pr ow ls) :
    ∀ l, s.P.length ≤ l → l < (allocP s ow ls).length → partOf (allocP s ow ls) l s.P.length := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hl hlt
    cases hp : parentOf (allocP s ow ls) l with
    | none => rw [Alloc.root_unique_new hst hl ⟨hlt, hp⟩]; exact ⟨(Alloc.root_new hst).1, .inl rfl⟩
    | some r =>
      obtain ⟨h₁, h₂⟩ := Alloc.parentOf_ge hst.shapeOK hl hp
      have hr := Nat.lt_trans h₂ hlt
      exact (EndFree.partOf_parent hp h₂ hr (Alloc.root_new hst).2).2 (ih r h₂ h₁ hr)

/-- B2.1.4, B2.2.2: the unit of an activation is created by the success of its own O14, whose state then has
the new unit: its root is the first new place, a structural root; its places are the new ones; its leaves are
`Uninit`; none of them is dead. -/
theorem create_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {s : RunState (Ctl Θ X)} {q : Ctl Θ X} {i : Nat} {u : UnitRef} (h : Step P E m σ a s)
    (hq : σ.Q a.ctx = some q) (hb : q.phase.Begun) (he : eventOf q σ.st.S a = some (.create i u)) :
    ∃ A p d pr o ls, q.cur = .opening A p ∧ A.id = i ∧ A.decl.unit = some d ∧
      a = .op a.ctx (.core (.alloc pr u.owner d.shape)) o ls none ∧
      Legal a.ctx (.alloc pr u.owner d.shape : Demand Θ) σ.st ∧
      ¬ Fails a.ctx (.alloc pr u.owner d.shape : Demand Θ) σ.st ∧
      u.root = σ.st.S.P.length ∧ u.auth = σ.st.S.A.length ∧ RootPlace (stateAt s).P u.root ∧
      ∀ l, u.root ≤ l → l < (stateAt s).P.length →
        partOf (stateAt s).P l u.root ∧ (stateAt s).I l = .uninit ∧ (stateAt s).dead l = false := by
  cases h with
  | tau hq' ht =>
    simp only [eventOf, tauEvent] at he
    split at he <;> first | (cases he; done) | (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he)
  | complete => cases he
  | failed => cases he
  | trap | exhausted => cases he
  | @op c q₀ r o out hq' hr ho hout =>
    rw [show σ.Q c = some q from hq] at hq'; cases hq'
    obtain ⟨A, p, d, pr, hcur, hid, hd, rfl, hroot, hauth⟩ := ((unit_event hb hr).1 i u).1 he
    have hw := outRel_core hout
    obtain ⟨res, hs, -, -, hf, -⟩ := hout
    obtain ⟨hk, -, hnf, hS⟩ := kout_ok hs.1 hs.2.2.1
    refine ⟨A, p, d, pr, o, out.lbls, hcur, hid, hd, by rw [brings_core hr trivial hf]; rfl, ⟨hk, hs.2.1⟩, hnf, hroot, hauth, ?_⟩
    have hS' : stateAt (.running (σ.next c ⟨if out.retire then none else some (resume P q out.w),
        P.brings q σ.st.S out⟩ out.st)) = σ.st.S.set (allocEff (σ.st.S.view c) u.owner (d.shape.at σ.st.S.P.length)) := hS
    rw [hS', hroot]
    refine ⟨Alloc.root_new hk, fun l hl hlt => ⟨alloc_unit hk l hl hlt, ?_, ?_⟩⟩
    · show (if σ.st.S.P.length ≤ l then InitSt.uninit else _) = _
      simp [hl]
    · show (if σ.st.S.P.length ≤ l then false else _) = _
      simp [hl]

/-- B2.1.4, B2.2.2: a place that existed before the O14 of a unit is never a part of this unit, in any
later state and whatever the interleaving. A passive designation kept from before, in particular one
of a unit of a former activation of the same declaration, does not designate the new unit. -/
theorem unit_new {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {s : RunState (Ctl Θ X)} {q : Ctl Θ X} {i : Nat} {u : UnitRef} (h : Step P E m σ a s)
    (hq : σ.Q a.ctx = some q) (hb : q.phase.Begun) (he : eventOf q σ.st.S a = some (.create i u))
    {S : SC} {p : Nat} (hp : p < σ.st.S.P.length) : ¬ partOf S.P p u.root := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, hr, -⟩ := create_step h hq hb he
  intro hpt
  have := Frames.partOf_le hpt
  omega

/-- B2.1.4, B2.2.2: two units created at two points of an execution, in one or two contexts, for the same
declaration or not, have distinct roots and share no place in any later state. -/
theorem units_distinct {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ₁ σ₂ : Config (Ctl Θ X)} {a₁ a₂ : Act Θ X} {s₁ s₂ s : RunState (Ctl Θ X)}
    {h h' : List (Config (Ctl Θ X) × Act Θ X)} {q₁ q₂ : Ctl Θ X} {i j : Nat} {u v : UnitRef}
    (hs₁ : Step P E m σ₁ a₁ s₁) (hr : Run (Step P E m) s₁ h (.running σ₂))
    (hs₂ : Step P E m σ₂ a₂ s₂) (hr' : Run (Step P E m) s₂ h' s)
    (hq₁ : σ₁.Q a₁.ctx = some q₁) (hb₁ : q₁.phase.Begun)
    (he₁ : eventOf q₁ σ₁.st.S a₁ = some (.create i u))
    (hq₂ : σ₂.Q a₂.ctx = some q₂) (hb₂ : q₂.phase.Begun)
    (he₂ : eventOf q₂ σ₂.st.S a₂ = some (.create j v)) :
    u.root < v.root ∧ RootPlace (stateAt s).P u.root ∧ RootPlace (stateAt s).P v.root ∧
      ∀ p, partOf (stateAt s).P p u.root → ¬ partOf (stateAt s).P p v.root := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, h₁, -, hu, -⟩ := create_step hs₁ hq₁ hb₁ he₁
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, h₂, -, hv, -⟩ := create_step hs₂ hq₂ hb₂ he₂
  have g₁ : GrowS (stateAt s₁) σ₂.st.S := run_grow hE hr
  have g₂ : GrowS σ₂.st.S (stateAt s₂) := run_grow hE (.cons hs₂ (.nil _))
  have g₃ : GrowS (stateAt s₂) (stateAt s) := run_grow hE hr'
  have keep : ∀ {S S' : SC} {r : Nat}, GrowS S S' → RootPlace S.P r → RootPlace S'.P r :=
    fun g hr => ⟨Nat.lt_of_lt_of_le hr.1 g.len, (g.parent _ hr.1).trans hr.2⟩
  have hu' := keep (g₁.trans (g₂.trans g₃)) hu
  have hv' := keep g₃ hv
  have hlt : u.root < v.root := by rw [h₂]; exact Nat.lt_of_lt_of_le hu.1 g₁.len
  exact ⟨hlt, hu', hv', fun p h h' => Nat.ne_of_lt hlt (root_unique hu' hv' h h')⟩

end Ern.ControlFlow
