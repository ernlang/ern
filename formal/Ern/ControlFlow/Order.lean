import Ern.ControlFlow.Machine

/-!
# Local evaluation order (B1.5, P23)

**E5**. Two objects are kept apart:

* the order that elaboration fixes (B1.7, first judgment). An operand is an elaborated subevaluation
  with the operand that carries its result and the slot it is associated with, by position or by
  name (`Operand`). `operands` evaluates them in presentation order; `arrange` associates the results
  with the slots and orders no evaluation;
* the sequences of operation heads that a plan allows (`Path`), a specification independent of the
  machine: it reads neither a state, nor a machine, nor a continuation.

`run_order` states that on every prefix of an execution the heads issued by a context form an allowed
sequence of its plan, whatever the interleaving; `operands_order` reads the allowed sequences of a
construction: the heads of an operand come after those of the operands presented before it, and only
if these completed normally.

Dependencies, transformations of the order and the transport of fresh names (B1.5, second and third
paragraphs) are recorded in `Obligations`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The sequences allowed by a plan -/

/-- How a plan is left (B1.2): not yet (a cut, a wait or a stop), by its normal edge, or by a transfer to
a target. -/
inductive Leave where
  | cut
  | normal
  | transfer (ℓ : Nat)
deriving DecidableEq

/-- `Path p hs e`: the plan `p` can issue exactly the heads `hs`, in this order, and be left by `e`
(B1.5). The second part of a sequence follows a normal completion of the first; one alternative of a
conditional issues its heads and the other none; each iteration follows a normal completion of the
previous one. -/
inductive Path : Plan Θ X → List (Head Θ X) → Leave → Prop where
  | cut (p : Plan Θ X) : Path p [] .cut
  | skip : Path .skip [] .normal
  | op {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} : Path (.op h x alt fail) [h] .normal
  | opAlt {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} :
      Path alt hs e → Path (.op h x alt fail) (h :: hs) e
  | opFail {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} :
      Path fail hs e → Path (.op h x alt fail) (h :: hs) e
  | opMore {z y : X} {a b : List Opd} {x : Option Nat} {alt fail : Plan Θ X} {hs : List (Head Θ X)}
      {e : Leave} : Path (.op (.ext y b) x alt fail) hs e →
      Path (.op (.ext z a) x alt fail) (.ext z a :: hs) e
  | seqLeft {p q : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} : e ≠ .normal → Path p hs e →
      Path (.seq p q) hs e
  | seqRight {p q : Plan Θ X} {hs hs' : List (Head Θ X)} {e : Leave} : Path p hs .normal →
      Path q hs' e → Path (.seq p q) (hs ++ hs') e
  | condTrue {t : Opd} {p q : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} : Path p hs e →
      Path (.cond t p q) hs e
  | condFalse {t : Opd} {p q : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} : Path q hs e →
      Path (.cond t p q) hs e
  | loopLeave {p : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} : e ≠ .normal → Path p hs e →
      Path (.loop p) hs e
  | loopNext {p : Plan Θ X} {hs hs' : List (Head Θ X)} {e : Leave} : Path p hs .normal →
      Path (.loop p) hs' e → Path (.loop p) (hs ++ hs') e
  | block {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {hs : List (Head Θ X)} {e : Leave} :
      Path p hs e → e ≠ .transfer ℓ → Path (.block ℓ x p) hs e
  | blockTarget {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {hs : List (Head Θ X)} :
      Path p hs (.transfer ℓ) → Path (.block ℓ x p) hs .normal
  | exit {ℓ : Nat} {o : Option Opd} : Path (.exit ℓ o) [] (.transfer ℓ)

/-- The heads allowed by the continuations `k` after a plan left by `e` (B1.2, B1.5). -/
def KPath : List (Kont Θ X) → Leave → List (Head Θ X) → Prop
  | _, .cut, hs => hs = []
  | [], _, hs => hs = []
  | .seq q :: k, .normal, hs => ∃ h₁ h₂ e, Path q h₁ e ∧ hs = h₁ ++ h₂ ∧ KPath k e h₂
  | .loop p :: k, .normal, hs => ∃ h₁ h₂ e, Path (.loop p) h₁ e ∧ hs = h₁ ++ h₂ ∧ KPath k e h₂
  | .block _ _ :: k, .normal, hs => KPath k .normal hs
  | .seq _ :: k, .transfer ℓ, hs | .loop _ :: k, .transfer ℓ, hs => KPath k (.transfer ℓ) hs
  | .block ℓ' _ :: k, .transfer ℓ, hs =>
      if ℓ = ℓ' then KPath k .normal hs else KPath k (.transfer ℓ) hs

/-- The heads allowed by an active evaluation with its continuations (B1.5). -/
def CurPath : Cur Θ X → List (Kont Θ X) → List (Head Θ X) → Prop
  | .run p, k, hs => ∃ h₁ h₂ e, Path p h₁ e ∧ hs = h₁ ++ h₂ ∧ KPath k e h₂
  | .leave ℓ, k, hs => KPath k (.transfer ℓ) hs

theorem KPath.nil_cut (k : List (Kont Θ X)) : KPath k .cut [] := by cases k <;> simp [KPath]

theorem KPath.empty : ∀ (k : List (Kont Θ X)) (e : Leave), KPath k e []
  | k, .cut => KPath.nil_cut k
  | [], .normal => rfl
  | [], .transfer _ => rfl
  | .seq q :: k, .normal => ⟨[], [], .cut, .cut q, rfl, KPath.nil_cut k⟩
  | .loop p :: k, .normal => ⟨[], [], .cut, .cut _, rfl, KPath.nil_cut k⟩
  | .block _ _ :: k, .normal => KPath.empty k .normal
  | .seq _ :: k, .transfer ℓ => KPath.empty k (.transfer ℓ)
  | .loop _ :: k, .transfer ℓ => KPath.empty k (.transfer ℓ)
  | .block ℓ' _ :: k, .transfer ℓ => by
      unfold KPath; split
      · exact KPath.empty k .normal
      · exact KPath.empty k (.transfer ℓ)

theorem CurPath.empty (cur : Cur Θ X) (k : List (Kont Θ X)) : CurPath cur k [] := by
  cases cur with
  | run p => exact ⟨[], [], .cut, .cut p, rfl, KPath.nil_cut k⟩
  | leave ℓ => exact KPath.empty k _

/-- A local step issues no head and keeps the allowed sequences (B1.5). -/
theorem tauCur_path {env env' : Env} {pay pay' : Option LVal} {cur cur' : Cur Θ X}
    {k k' : List (Kont Θ X)} {hs : List (Head Θ X)}
    (h : tauCur env pay cur k = some (env', pay', cur', k')) (hp : CurPath cur' k' hs) :
    CurPath cur k hs := by
  cases cur with
  | leave ℓ =>
    cases k with
    | nil => simp [tauCur] at h
    | cons f k =>
      cases f with
      | seq q => simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
                 obtain ⟨-, -, rfl, rfl⟩ := h; exact hp
      | loop p => simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, -, rfl, rfl⟩ := h; exact hp
      | block ℓ' x =>
        simp only [tauCur] at h
        show KPath (.block ℓ' x :: k) (.transfer ℓ) hs
        unfold KPath
        split at h
        · rename_i he
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl⟩ := h
          simp only [he, ite_true]
          obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
          cases hp with
          | cut => cases h₂ with
            | nil => exact KPath.empty _ _
            | cons a l => cases k with
              | nil => simp [KPath] at hk
              | cons b k => simp [KPath] at hk
          | skip => exact hk
        · rename_i he
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl⟩ := h
          simp only [he, ite_false]; exact hp
  | run p =>
    cases p with
    | skip =>
      cases k with
      | nil => simp [tauCur] at h
      | cons f k =>
        cases f with
        | seq q => simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
                   obtain ⟨-, -, rfl, rfl⟩ := h
                   exact ⟨[], hs, .normal, .skip, rfl, hp⟩
        | loop p =>
          simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl⟩ := h
          refine ⟨[], hs, .normal, .skip, rfl, ?_⟩
          obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
          cases e with
          | normal =>
            obtain ⟨h₃, h₄, e', hp', rfl, hk'⟩ := hk
            exact ⟨h₁ ++ h₃, h₄, e', .loopNext hp hp', by simp, hk'⟩
          | cut => exact ⟨h₁, h₂, .cut, .loopLeave (by simp) hp, rfl, by cases k <;> simpa [KPath] using hk⟩
          | transfer ℓ => exact ⟨h₁, h₂, .transfer ℓ, .loopLeave (by simp) hp, rfl, hk⟩
        | block ℓ x =>
          simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl⟩ := h
          obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
          cases hp with
          | cut => exact ⟨[], h₂, .cut, .cut _, rfl, by cases k <;> simpa [KPath] using hk⟩
          | skip => exact ⟨[], h₂, .normal, .skip, rfl, hk⟩
    | op h' x a f => simp [tauCur] at h
    | seq p q =>
      simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl⟩ := h
      obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
      cases e with
      | normal =>
        obtain ⟨h₃, h₄, e', hp', rfl, hk'⟩ := hk
        exact ⟨h₁ ++ h₃, h₄, e', .seqRight hp hp', by simp, hk'⟩
      | cut => exact ⟨h₁, h₂, .cut, .seqLeft (by simp) hp, rfl, by cases k <;> simpa [KPath] using hk⟩
      | transfer ℓ => exact ⟨h₁, h₂, .transfer ℓ, .seqLeft (by simp) hp, rfl, hk⟩
    | cond t p q =>
      simp only [tauCur, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨b, -, -, -, rfl, rfl⟩ := h
      obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
      cases b with
      | true => exact ⟨h₁, h₂, e, .condTrue hp, rfl, hk⟩
      | false => exact ⟨h₁, h₂, e, .condFalse hp, rfl, hk⟩
    | loop p =>
      simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl⟩ := h
      obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
      cases e with
      | normal =>
        obtain ⟨h₃, h₄, e', hp', rfl, hk'⟩ := hk
        exact ⟨h₁ ++ h₃, h₄, e', .loopNext hp hp', by simp, hk'⟩
      | cut => exact ⟨h₁, h₂, .cut, .loopLeave (by simp) hp, rfl, by cases k <;> simpa [KPath] using hk⟩
      | transfer ℓ => exact ⟨h₁, h₂, .transfer ℓ, .loopLeave (by simp) hp, rfl, hk⟩
    | block ℓ x p =>
      simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl⟩ := h
      obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := hp
      cases e with
      | normal => exact ⟨h₁, h₂, .normal, .block hp (by simp), rfl, hk⟩
      | cut => exact ⟨h₁, h₂, .cut, .block hp (by simp), rfl, by cases k <;> simpa [KPath] using hk⟩
      | transfer ℓ' =>
        unfold KPath at hk
        split at hk
        · rename_i he; subst he; exact ⟨h₁, h₂, .normal, .blockTarget hp, rfl, hk⟩
        · rename_i he
          exact ⟨h₁, h₂, .transfer ℓ', .block hp (by simpa using he), rfl, hk⟩
    | exit ℓ o =>
      cases o with
      | none =>
        simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, rfl⟩ := h
        exact ⟨[], hs, .transfer ℓ, .exit, rfl, hp⟩
      | some o =>
        simp only [tauCur, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨v, -, -, -, rfl, rfl⟩ := h
        exact ⟨[], hs, .transfer ℓ, .exit, rfl, hp⟩
    | trap => simp [tauCur] at h

/-! ## The heads issued along an execution -/

/-- The operation head of a control in user code (B1.1.7). -/
def headOf (q : Ctl Θ X) : Option (Head Θ X) :=
  if q.phase.User then match q.cur with
    | .run (.op h _ _ _) => some h
    | _ => none
  else none

/-- The head issued by context `c` in one element of the history, with the configuration before it: the
head whose request the element performs or declares failed. -/
def issuedAt (c : Nat) (p : Config (Ctl Θ X) × Act Θ X) : List (Head Θ X) :=
  match p.2 with
  | .op d _ _ _ _ | .failed d _ _ => if d = c then ((p.1.Q c).bind headOf).toList else []
  | _ => []

/-- The heads issued by context `c` along a history (B1.5). -/
def issued (c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List (Head Θ X) :=
  h.flatMap (issuedAt c)

/-- The heads allowed from a control (B1.5, B1.6): those of its active evaluation and continuations in
user code, those of the declared user code before the entry, none after its epilogue. -/
def CtlPath (P : Program Θ X) (q : Ctl Θ X) (hs : List (Head Θ X)) : Prop :=
  match q.phase with
  | .entry | .body => CurPath q.cur q.kont hs
  | .prep _ => ∃ e, Path P.entry hs e
  | .returned | .completed => hs = []

theorem CtlPath.empty (P : Program Θ X) (q : Ctl Θ X) : CtlPath P q [] := by
  unfold CtlPath
  split
  · exact CurPath.empty _ _
  · exact CurPath.empty _ _
  · exact ⟨.cut, .cut _⟩
  · rfl
  · rfl

theorem curPath_nil_kont {p : Plan Θ X} {hs : List (Head Θ X)} (h : CurPath (.run p) [] hs) :
    ∃ e, Path p hs e := by
  obtain ⟨h₁, h₂, e, hp, rfl, hk⟩ := h
  have : h₂ = [] := by cases e <;> exact hk
  subst this; exact ⟨e, by simpa using hp⟩

/-- The request of a user control is that of its head (B1.1.7), except the O7 of the entry epilogue
(B1.6). -/
theorem request_user {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User)
    (h : request P q = some r) :
    (∃ hd x alt fail, q.cur = .run (.op hd x alt fail) ∧ hd.request q.env = some r) ∨
      (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  have hop : ∀ {hd : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X}, cur = .run (.op hd x alt fail) →
      hd.request env = some r → ∃ hd x alt fail, cur = .run (.op hd x alt fail) ∧
        hd.request env = some r := fun hc hr => ⟨_, _, _, _, hc, hr⟩
  cases ph
  case entry =>
    cases cur with
    | leave ℓ => cases h
    | run p => cases p with
      | skip => cases k with
        | nil => cases h; exact .inr ⟨rfl, rfl, rfl, rfl⟩
        | cons => cases h
      | op hd x alt fail => exact .inl (hop rfl h)
      | _ => cases h
  case body =>
    cases cur with
    | leave ℓ => cases h
    | run p => cases p with
      | op hd x alt fail => exact .inl (hop rfl h)
      | _ => cases h
  all_goals exact False.elim hu

/-- After an operation, the allowed sequences are those that follow its head (B1.2, B1.5). -/
theorem resume_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {q : Ctl Θ X}
    {c : Nat} {r : Req Θ X} {st : Shared} {o : Obs} {out : Out Θ X} {hs : List (Head Θ X)}
    (hr : request P q = some r) (hout : OutRel E c r st o out) (hp : CtlPath P (resume P q out.w) hs) :
    CtlPath P q ((headOf q).toList ++ hs) := by
  by_cases hu : q.phase.User
  · rcases request_user hu hr with ⟨hd, x, alt, fail, hcur, hreq⟩ | ⟨h1, h2, h3, rfl⟩
    · have hh : headOf q = some hd := by simp [headOf, hu, hcur]
      have hph : (resume P q out.w).phase = q.phase := by
        cases hw : out.w with
        | done e res =>
          show (resumeDone P q e res).phase = _
          unfold resumeDone; rw [hcur]
          obtain ⟨ph, env, pay, cur, k⟩ := q
          cases ph <;> first | rfl | exact False.elim hu
        | more r' =>
          show (resumeMore q r').phase = _
          unfold resumeMore; rw [hcur]; cases r' <;> rfl
      have goal : CurPath (resume P q out.w).cur (resume P q out.w).kont hs →
          CurPath q.cur q.kont (hd :: hs) := by
        cases hw : out.w with
        | done e res =>
          have hq : (resumeDone P q e res).kont = q.kont ∧ (resumeDone P q e res).cur =
              .run (match e with | .normal => .skip | .casFailure => alt) := by
            unfold resumeDone; rw [hcur]
            obtain ⟨ph, env, pay, cur, k⟩ := q
            cases ph
            case entry => cases e <;> exact ⟨rfl, rfl⟩
            case body => cases e <;> exact ⟨rfl, rfl⟩
            all_goals exact False.elim hu
          show CurPath (resumeDone P q e res).cur (resumeDone P q e res).kont hs → _
          rw [hq.1, hq.2, hcur]
          rintro ⟨h₁, h₂, e', hp', rfl, hk⟩
          cases e with
          | normal =>
            cases hp' with
            | cut =>
              have : h₂ = [] := by cases hk' : q.kont <;> simpa [hk', KPath] using hk
              subst this
              exact ⟨[hd], [], .normal, .op, rfl, KPath.empty _ _⟩
            | skip => exact ⟨[hd], h₂, .normal, .op, rfl, hk⟩
          | casFailure => exact ⟨hd :: h₁, h₂, e', .opAlt hp', rfl, hk⟩
        | more r' =>
          obtain ⟨y, z, args, b, rfl, rfl⟩ : ∃ y z args b, hd = .ext y b ∧ r' = .ext z args := by
            cases r with
            | core d => obtain ⟨_, _, hw', _⟩ := hout; rw [hw] at hw'; cases hw'
            | ext y b =>
              obtain ⟨z, args, rfl⟩ := hE.more _ _ _ _ _ _ _ hout hw
              cases hd with
              | ext y' b' => exact ⟨y', z, args, b', rfl, rfl⟩
              | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hreq
          show CurPath (resumeMore q _).cur (resumeMore q _).kont hs → _
          unfold resumeMore; rw [hcur]
          rintro ⟨h₁, h₂, e', hp', rfl, hk⟩
          exact ⟨.ext y b :: h₁, h₂, e', .opMore hp', rfl, hk⟩
      rw [hh]
      show CtlPath P q (hd :: hs)
      unfold CtlPath at hp ⊢
      rw [hph] at hp
      obtain ⟨ph, env, pay, cur, k⟩ := q
      cases ph
      case entry => exact goal hp
      case body => exact goal hp
      all_goals exact False.elim hu
    · have hh : headOf q = none := by simp [headOf, h2]
      obtain ⟨res, -, hw, -⟩ := hout
      rw [hw] at hp
      have : hs = [] := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at h1 h2 h3; subst h1; subst h2
        exact hp
      rw [hh, this]; exact CtlPath.empty P q
  · have hh : headOf q = none := by simp [headOf, hu]
    rw [hh]
    show CtlPath P q hs
    obtain ⟨ph, env, pay, cur, k⟩ := q
    cases ph with
    | prep n =>
      obtain ⟨res, hw⟩ : ∃ res : Edge × Option LVal, out.w = .done res.1 res.2 := by
        cases r with
        | core d => obtain ⟨res, -, hw, -⟩ := hout; exact ⟨res, hw⟩
        | ext x args =>
          simp only [request] at hr
          split at hr <;> cases hr
      rw [hw] at hp
      simp only [resume, resumeDone] at hp
      split at hp
      · exact hp
      · exact curPath_nil_kont hp
    | returned => simp [request] at hr
    | completed => simp [request] at hr
    | entry => exact absurd trivial hu
    | body => exact absurd trivial hu

/-- One element of the history of an execution (B1.5): the allowed sequences of the next control of `c`
follow the head that `c` issues in it, if any. -/
theorem step_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {c : Nat} {q : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q c = some q) :
    (∀ q', σ'.Q c = some q' → ∀ hs, CtlPath P q' hs → CtlPath P q (issuedAt c (σ, a) ++ hs)) ∧
      (σ'.Q c = none → CtlPath P q (issuedAt c (σ, a))) := by
  have other : ∀ {d : Nat}, issuedAt c (σ, a) = [] → σ'.Q c = σ.Q c → d ≠ c →
      (∀ q', σ'.Q c = some q' → ∀ hs, CtlPath P q' hs → CtlPath P q (issuedAt c (σ, a) ++ hs)) ∧
        (σ'.Q c = none → CtlPath P q (issuedAt c (σ, a))) := by
    intro d hi he _
    rw [hi, he, hq]
    exact ⟨fun q' hq' hs hp => by cases hq'; exact hp, fun h => by cases h⟩
  cases h with
  | @tau d q₀ q₁ hd ht =>
    by_cases hdc : d = c
    · subst hdc
      rw [hq] at hd; cases hd
      refine ⟨fun q' hq' hs hp => ?_, fun hn => by simp [Config.next, CtlChange.apply] at hn⟩
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply] using hq'.symm
      subst this
      show CtlPath P q hs
      unfold tauStep at ht
      split at ht
      · rename_i hu
        obtain ⟨⟨env', pay', cur', k'⟩, ht', rfl⟩ := Option.map_eq_some_iff.1 ht
        obtain ⟨ph, env, pay, cur, k⟩ := q
        cases ph
        case entry => exact tauCur_path ht' hp
        case body => exact tauCur_path ht' hp
        all_goals exact False.elim hu
      · cases ht
    · exact other (d := d) rfl (next_other (Ne.symm hdc) (by simp)) hdc
  | @complete q₀ hd hph =>
    by_cases hdc : (0 : Nat) = c
    · subst hdc
      rw [hq] at hd; cases hd
      refine ⟨fun q' hq' hs hp => ?_, fun hn => by simp [Config.next, CtlChange.apply] at hn⟩
      have : q' = { q with phase := .completed } := by
        simpa [Config.next, CtlChange.apply] using hq'.symm
      subst this
      have : hs = [] := hp
      subst this; exact CtlPath.empty P q
    · exact other (d := 0) rfl (next_other (Ne.symm hdc) (by simp)) hdc
  | @failed d q₀ x args lbls st' hd hr hf =>
    by_cases hdc : d = c
    · subst hdc
      rw [hq] at hd; cases hd
      refine ⟨fun q' hq' hs hp => ?_, fun hn => by simp [Config.next, CtlChange.apply] at hn⟩
      have : q' = resumeFail q := by simpa [Config.next, CtlChange.apply] using hq'.symm
      subst this
      have hu : q.phase.User := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        cases ph with
        | prep n => simp only [request] at hr; split at hr <;> cases hr
        | returned => simp [request] at hr
        | completed => simp [request] at hr
        | entry => trivial
        | body => trivial
      rcases request_user hu hr with ⟨hd, y, alt, fail, hcur, -⟩ | ⟨-, -, -, h⟩
      · have hi : issuedAt d (σ, Act.failed d (.ext x args) lbls) = [hd] := by
          simp [issuedAt, hq, headOf, hu, hcur]
        rw [hi]
        have hq' : resumeFail q = { q with cur := .run fail } := by unfold resumeFail; rw [hcur]
        rw [hq'] at hp
        have goal : CurPath (.run fail) q.kont hs → CurPath q.cur q.kont (hd :: hs) := by
          rw [hcur]
          rintro ⟨h₁, h₂, e', hp', rfl, hk⟩
          exact ⟨hd :: h₁, h₂, e', .opFail hp', rfl, hk⟩
        obtain ⟨ph, env, pay, cur, k⟩ := q
        cases ph <;> first | exact goal hp | exact False.elim hu
      · cases h
    · refine other (d := d) (by simp [issuedAt, hdc]) (next_other (Ne.symm hdc) (by simp)) hdc
  | @op d q₀ r o out hd hr ho hout =>
    by_cases hdc : d = c
    · subst hdc
      rw [hq] at hd; cases hd
      have hi : issuedAt d (σ, Act.op d r o out.lbls (out.fresh.map Prod.fst)) =
          (headOf q).toList := by simp [issuedAt, hq]
      rw [hi]
      have hnew : ∀ e q', out.fresh = some (e, q') → e ≠ d := by
        intro e q' hf he
        subst he
        cases r with
        | core d' => obtain ⟨-, -, -, -, hn, -⟩ := hout; simp [hn] at hf
        | ext x args =>
          have := hE.fresh _ x args σ.st o out e q' hout hf
          exact not_live_of_ge (Decidable.byContradiction fun hlt =>
            lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) this) ((hσ e).1 (by simp [hq]))
      have hself : (σ.next d ⟨if out.retire then none else some (resume P q out.w), out.fresh⟩
          out.st).Q d = if out.retire then none else some (resume P q out.w) := by
        unfold Config.next CtlChange.apply
        cases hf : out.fresh with
        | none => simp
        | some eq => obtain ⟨e, q'⟩ := eq; simp [Ne.symm (hnew e q' hf)]
      rw [hself]
      cases hret : out.retire with
      | false =>
        refine ⟨fun q' hq' hs hp => ?_, fun hn => by simp at hn⟩
        have : q' = resume P q out.w := by simpa using hq'.symm
        subst this; exact resume_path hE hr hout hp
      | true =>
        refine ⟨fun q' hq' => by simp at hq', fun _ => ?_⟩
        have := resume_path hE hr hout (CtlPath.empty P (resume P q out.w))
        simpa using this
    · refine other (d := d) (by simp [issuedAt, hdc]) (next_other (Ne.symm hdc) fun e q' hf he => ?_) hdc
      subst he
      cases r with
      | core d' => obtain ⟨-, -, -, -, hn, -⟩ := hout; simp [hn] at hf
      | ext x args =>
        have := hE.fresh d x args σ.st o out e q' hout hf
        exact not_live_of_ge (Decidable.byContradiction fun hlt =>
          lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) this) ((hσ e).1 (by simp [hq]))

/-- A registered context without a live record is never live again (S2 C1, C4, C5, C7). -/
theorem step_dead {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} (h : Step P E m σ a (.running σ')) {d : Nat}
    (hd : lifeOf σ.st.S d = some .done) : lifeOf σ'.st.S d = some .done := by
  have key : ∀ {st st' : SC × SyncReg × ArenaReg} {ls : List Label}, LRun Θ.ks Θ.L st ls st' →
      lifeOf st.1 d = some .done → lifeOf st'.1 d = some .done := by
    intro st st' ls hr
    induction hr with
    | nil => exact id
    | cons hs _ ih =>
      intro hd
      refine ih ?_
      rcases (lstep_life hs d).2.1 (lifeOf_ne_none.1 (by simp [hd])) with h' | ⟨-, h'⟩
      · rw [h', hd]
      · exact h'
  exact key (step_trace hE h).restricted.run hd

/-- **E5** (B1.5), on every prefix of every execution: the heads that a context issues form a sequence
allowed by its control at the start of the prefix. The interleaving with the other contexts, the
observations and the end of the prefix are arbitrary; a prefix that waits, is illegal, stops or
diverges later is included. -/
theorem run_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat} :
    ∀ {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
      {q : Ctl Θ X}, Run (Step P E m) (.running σ) h s → ControlLive σ → σ.Q c = some q →
      CtlPath P q (issued c h)
  | [], σ, s, q, _, _, _ => CtlPath.empty P q
  | (σ₀, a) :: h, σ, s, q, hr, hσ, hq => by
    cases hr with
    | @cons _ _ s₁ _ _ hs hr =>
      show CtlPath P q (issuedAt c (σ₀, a) ++ issued c h)
      cases s₁ with
      | stopped σ₁ =>
        obtain ⟨rfl, -⟩ := hr.stopped
        cases hs with
        | trap => exact CtlPath.empty P q
      | running σ₁ =>
        have hσ₁ := controlLive_step hE hσ hs
        obtain ⟨h₁, h₂⟩ := step_path hE hσ hs hq
        cases hq₁ : σ₁.Q c with
        | some q₁ => exact h₁ q₁ hq₁ _ (run_order hE hr hσ₁ hq₁)
        | none =>
          have hnil : issued c h = [] := by
            have hdone : lifeOf σ₁.st.S c = some .done := by
              have hreg := step_registered hE hs (d := c)
                (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp)
              cases hl : lifeOf σ₁.st.S c with
              | none => exact absurd hl hreg
              | some x => cases x with
                | done => rfl
                | live => exact absurd hq₁ ((hσ₁ c).2 (live_iff_life.2 hl))
            clear h₁ h₂ hs hq₁
            induction h generalizing σ₁ with
            | nil => rfl
            | cons x h ih =>
              cases hr with
              | @cons _ b s₂ _ _ hs' hr' =>
                have hn : σ₁.Q c = none := by
                  cases hc : σ₁.Q c with
                  | none => rfl
                  | some q' =>
                    have := live_iff_life.1 ((hσ₁ c).1 (by simp [hc]))
                    rw [hdone] at this; cases this
                have h0 : issuedAt c (σ₁, b) = [] := by
                  cases b <;> simp only [issuedAt] <;> try rfl
                  all_goals split
                  all_goals first | rfl | (rename_i he; subst he; simp [hn])
                show issuedAt c (σ₁, b) ++ issued c h = []
                rw [h0]
                cases s₂ with
                | stopped σ₂ => obtain ⟨rfl, -⟩ := hr'.stopped; rfl
                | running σ₂ =>
                  exact ih σ₂ hr' (controlLive_step hE hσ₁ hs') (step_dead hE hs' hdone)
          rw [hnil, List.append_nil]; exact h₂ hq₁

/-! ## The order fixed by elaboration -/

/-- An elaborated operand (B1.4.2–5, B1.5): the slot it is associated with, its subevaluation and the
operand that carries its result. -/
structure Operand (Θ : Contracts) (X : Type) where
  slot : Nat
  plan : Plan Θ X
  opd : Opd

/-- The operands evaluated in presentation order, before `p` (B1.5). -/
def present (ops : List (Operand Θ X)) (p : Plan Θ X) : Plan Θ X :=
  ops.foldr (fun o q => .seq o.plan q) p

/-- The association of the operands with the slots of the declared layout (B1.5), by name. It returns
operands, not evaluations. It is absent when a slot has no operand (B1.7: unresolved forms are
rejected). -/
def arrange (slots : List Nat) (ops : List (Operand Θ X)) : Option (List Opd) :=
  slots.mapM fun n => (ops.find? fun o => o.slot = n).map (·.opd)

/-- The heads allowed for operands in presentation order, up to the first one that does not complete
normally (B1.5; B1.4.2–5: a failed, stopped or pending subevaluation supplies no normal input). -/
inductive OpsPath : List (Operand Θ X) → List (Head Θ X) → Leave → Prop where
  | nil : OpsPath [] [] .normal
  | stop {o : Operand Θ X} {ops : List (Operand Θ X)} {hs : List (Head Θ X)} {e : Leave} :
      Path o.plan hs e → e ≠ .normal → OpsPath (o :: ops) hs e
  | next {o : Operand Θ X} {ops : List (Operand Θ X)} {hs hs' : List (Head Θ X)} {e : Leave} :
      Path o.plan hs .normal → OpsPath ops hs' e → OpsPath (o :: ops) (hs ++ hs') e

/-- B1.5: the heads allowed by a construction are those of its operands in presentation order, then, once
all have completed normally, those of what follows them. -/
theorem operands_order {ops : List (Operand Θ X)} {p : Plan Θ X} {hs : List (Head Θ X)} {e : Leave}
    (h : Path (present ops p) hs e) : (e ≠ .normal ∧ OpsPath ops hs e) ∨
      ∃ h₁ h₂, OpsPath ops h₁ .normal ∧ Path p h₂ e ∧ hs = h₁ ++ h₂ := by
  induction ops generalizing hs with
  | nil => exact .inr ⟨[], hs, .nil, h, rfl⟩
  | cons o ops ih =>
    cases h with
    | cut => exact .inl ⟨by simp, .stop (.cut _) (by simp)⟩
    | seqLeft he hp => exact .inl ⟨he, .stop hp he⟩
    | seqRight hp hq =>
      rcases ih hq with ⟨he, hq'⟩ | ⟨h₁, h₂, hq', hp', rfl⟩
      · exact .inl ⟨he, .next hp hq'⟩
      · exact .inr ⟨_, h₂, .next hp hq', hp', by simp⟩

/-! ## Source constructions and their elaboration (B1.5; B1.7, first judgment) -/

variable (Θ) in
/-- The represented source operations with a fixed operand order (B1.4.2–8, B1.5): the designation of the
accessed place, then the content or the other operands. -/
inductive Form where
  | readV
  | write
  | endV
  | observe (ord : MemOrder)
  | store (ord : Option MemOrder)
  | rmw (ord : MemOrder) (f : Θ.ModOp)
  | join

/-- The head of a source operation from its operands in the order of B1.5. -/
def Form.head : Form Θ → List Opd → Option (Head Θ X)
  | .readV, [d] => some (.readV d)
  | .write, [d, e] => some (.write d e)
  | .endV, [d] => some (.endV d)
  | .observe ord, [d] => some (.observe d ord)
  | .store ord, [d, e] => some (.store d ord e)
  | .rmw ord f, d :: args => some (.rmw d ord f args)
  | .join, [t] => some (.join t)
  | _, _ => none

/-- Whether a source operation completes with a value (B1.1.4). -/
def Form.valued : Form Θ → Bool
  | .readV | .observe _ | .rmw _ _ => true
  | _ => false

mutual

/-- The represented source constructions (B1.4, B1.5): a literal and a bound local name; a pure operation
with its declared slots and its arguments in presentation order; an operation of fixed operand
order; a CAS that binds the observed value and evaluates one of two continuations by its actual
branch (B1.2); a conditional evaluation; and the evaluation of a construction whose result is bound
to a name, or discarded, before another one. This abstract syntax fixes no spelling. -/
inductive Src (Θ : Contracts) where
  | value (τ : Θ.LTy) (v : LVal)
  | name (x : Nat)
  | pure (f : Θ.PureOp) (slots : List Nat) (args : Args Θ)
  | op (h : Form Θ) (args : Args Θ)
  | cas (x : Nat) (succ fail : MemOrder) (q : Θ.CmpOp) (args : Args Θ) (a b : Src Θ)
  | select (t a b : Src Θ)
  | bind (x : Option Nat) (a b : Src Θ)

/-- Arguments in presentation order, each with the slot it is associated with, by position or by name
(B1.5). -/
inductive Args (Θ : Contracts) where
  | nil
  | cons (slot : Nat) (s : Src Θ) (rest : Args Θ)

end

/-- The binding of a source name; disjoint from those of the temporaries. -/
def nameVar (x : Nat) : Nat := 2 * x

/-- The binding of a temporary (B1.4.2–5: a storage-free intermediate result). -/
def tempVar (n : Nat) : Nat := 2 * n + 1

/-- Two alternatives with the same kind of result, each delivered to the target `n` (B1.2). -/
def deliver (n : Nat) (p : Plan Θ X) (o : Option Opd) : Plan Θ X := .seq p (.exit n o)

mutual

/-- Elaboration (B1.7, first judgment; B1.5): the plan of a construction, the operand that carries its
result, if any, and the next temporary. It is a function, so the semantic graph and the local order
are fixed; it reads neither a state nor an observation. It is absent for an unresolved form. -/
def Src.elab : Src Θ → Nat → Option (Plan Θ X × Option Opd × Nat)
  | .value τ v, n =>
      some (.op (.value τ v) (some (tempVar n)) .skip .skip, some (.var (tempVar n)), n + 1)
  | .name x, n => some (.skip, some (.var (nameVar x)), n)
  | .pure f slots args, n => (args.elab n).bind fun t => (arrange slots t.1).map fun os =>
      (present t.1 (.op (.pure f os) (some (tempVar t.2)) .skip .skip), some (.var (tempVar t.2)),
        t.2 + 1)
  | .op h args, n => (args.elab n).bind fun t => (h.head (t.1.map (·.opd))).map fun hd =>
      (present t.1 (.op hd (if h.valued then some (tempVar t.2) else none) .skip .skip),
        if h.valued then some (.var (tempVar t.2)) else none, t.2 + 1)
  | .cas x sc fl q args a b, n => (args.elab n).bind fun t => match t.1.map (·.opd) with
    | [d, e, r] => (a.elab (t.2 + 1)).bind fun pa => (b.elab pa.2.2).bind fun pb =>
        if pa.2.1.isSome = pb.2.1.isSome then
          some (present t.1 (.block t.2 (pa.2.1.map fun _ => tempVar t.2)
            (.seq (.op (.cas d sc fl q e r) (some (nameVar x)) (deliver t.2 pb.1 pb.2.1) .skip)
              (deliver t.2 pa.1 pa.2.1))), pa.2.1.map fun _ => .var (tempVar t.2), pb.2.2)
        else none
    | _ => none
  | .select t a b, n => (t.elab n).bind fun pt => pt.2.1.bind fun ot =>
      (a.elab (pt.2.2 + 1)).bind fun pa => (b.elab pa.2.2).bind fun pb =>
        if pa.2.1.isSome = pb.2.1.isSome then
          some (.seq pt.1 (.block pt.2.2 (pa.2.1.map fun _ => tempVar pt.2.2)
            (.cond ot (deliver pt.2.2 pa.1 pa.2.1) (deliver pt.2.2 pb.1 pb.2.1))),
            pa.2.1.map fun _ => .var (tempVar pt.2.2), pb.2.2)
        else none
  | .bind x a b, n => (a.elab (n + 1)).bind fun pa => (b.elab pa.2.2).bind fun pb =>
      if x.isSome = true ∧ pa.2.1 = none then none
      else some (.seq (.block n (x.map nameVar) (deliver n pa.1 pa.2.1)) pb.1, pb.2.1, pb.2.2)

/-- Elaboration of arguments: each must supply a value (B1.4.2–5). -/
def Args.elab : Args Θ → Nat → Option (List (Operand Θ X) × Nat)
  | .nil, n => some ([], n)
  | .cons slot s rest, n => (s.elab n).bind fun t => t.2.1.bind fun o =>
      (rest.elab t.2.2).map fun r => (⟨slot, t.1, o⟩ :: r.1, r.2)

end

variable (Θ) in
/-- The kinds of the operations issued by source constructions, without their operands. -/
inductive Kind where
  | value (τ : Θ.LTy) (v : LVal)
  | pure (f : Θ.PureOp)
  | op (h : Form Θ)
  | cas (q : Θ.CmpOp)
  | other

/-- The kind of a head. -/
def Head.kind : Head Θ X → Kind Θ
  | .value τ v => .value τ v
  | .pure f _ => .pure f
  | .readV _ => .op .readV
  | .write _ _ => .op .write
  | .endV _ => .op .endV
  | .observe _ ord => .op (.observe ord)
  | .store _ ord _ => .op (.store ord)
  | .rmw _ ord f _ => .op (.rmw ord f)
  | .cas _ _ _ q _ _ => .cas q
  | .join _ => .op .join
  | .ext _ _ => .other

mutual

/-- The order of B1.5 stated on source constructions, independently of elaboration: `Evals s ks done`
when the evaluation of `s` can have issued exactly the operations `ks`, in this order, and, if `done`,
can have completed with them. The arguments come first, in presentation order, whatever the slots and the
declared layout; the designation of a destination comes before the content; an operation follows its
operands; only the selected alternative issues operations. -/
inductive Evals : Src Θ → List (Kind Θ) → Bool → Prop where
  | cut (s : Src Θ) : Evals s [] false
  | before {s : Src Θ} {ks : List (Kind Θ)} : Evals s ks true → Evals s ks false
  | value {τ : Θ.LTy} {v : LVal} : Evals (.value τ v) [.value τ v] true
  | name {x : Nat} : Evals (.name x) [] true
  | pureArgs {f : Θ.PureOp} {slots : List Nat} {args : Args Θ} {ks : List (Kind Θ)} {b : Bool} :
      ArgsEvals args ks b → Evals (.pure f slots args) ks false
  | pure {f : Θ.PureOp} {slots : List Nat} {args : Args Θ} {ks : List (Kind Θ)} :
      ArgsEvals args ks true → Evals (.pure f slots args) (ks ++ [.pure f]) true
  | opArgs {h : Form Θ} {args : Args Θ} {ks : List (Kind Θ)} {b : Bool} :
      ArgsEvals args ks b → Evals (.op h args) ks false
  | op {h : Form Θ} {args : Args Θ} {ks : List (Kind Θ)} :
      ArgsEvals args ks true → Evals (.op h args) (ks ++ [.op h]) true
  | casArgs {x : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {args : Args Θ} {a b : Src Θ}
      {ks : List (Kind Θ)} {d : Bool} : ArgsEvals args ks d → Evals (.cas x sc fl q args a b) ks false
  | casLeft {x : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {args : Args Θ} {a b : Src Θ}
      {ks ks' : List (Kind Θ)} {d : Bool} : ArgsEvals args ks true → Evals a ks' d →
      Evals (.cas x sc fl q args a b) (ks ++ .cas q :: ks') d
  | casRight {x : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {args : Args Θ} {a b : Src Θ}
      {ks ks' : List (Kind Θ)} {d : Bool} : ArgsEvals args ks true → Evals b ks' d →
      Evals (.cas x sc fl q args a b) (ks ++ .cas q :: ks') d
  | selectTest {t a b : Src Θ} {ks : List (Kind Θ)} {d : Bool} : Evals t ks d →
      Evals (.select t a b) ks false
  | selectLeft {t a b : Src Θ} {ks ks' : List (Kind Θ)} {d : Bool} : Evals t ks true →
      Evals a ks' d → Evals (.select t a b) (ks ++ ks') d
  | selectRight {t a b : Src Θ} {ks ks' : List (Kind Θ)} {d : Bool} : Evals t ks true →
      Evals b ks' d → Evals (.select t a b) (ks ++ ks') d
  | bindFirst {x : Option Nat} {a b : Src Θ} {ks : List (Kind Θ)} {d : Bool} : Evals a ks d →
      Evals (.bind x a b) ks false
  | bind {x : Option Nat} {a b : Src Θ} {ks ks' : List (Kind Θ)} {d : Bool} : Evals a ks true →
      Evals b ks' d → Evals (.bind x a b) (ks ++ ks') d

/-- The arguments in presentation order (B1.5). -/
inductive ArgsEvals : Args Θ → List (Kind Θ) → Bool → Prop where
  | nil : ArgsEvals .nil [] true
  | stop {n : Nat} {s : Src Θ} {rest : Args Θ} {ks : List (Kind Θ)} : Evals s ks false →
      ArgsEvals (.cons n s rest) ks false
  | next {n : Nat} {s : Src Θ} {rest : Args Θ} {ks ks' : List (Kind Θ)} {b : Bool} :
      Evals s ks true → ArgsEvals rest ks' b → ArgsEvals (.cons n s rest) (ks ++ ks') b

end

/-- The leaves of a plan as completion of a source construction. -/
def Leave.done : Leave → Bool
  | .normal => true
  | _ => false

@[simp] theorem Leave.done_normal : Leave.normal.done = true := rfl
@[simp] theorem Leave.done_cut : Leave.cut.done = false := rfl

theorem Evals.weaken {s : Src Θ} {ks : List (Kind Θ)} {d : Bool} (h : Evals s ks d) :
    Evals s ks false := by
  cases d with
  | false => exact h
  | true => exact .before h

/-- The heads of an operation without a continuation of its own (B1.2). -/
theorem op_path {hd : Head Θ X} (hn : ∀ x args, hd ≠ .ext x args) {x : Option Nat}
    {hs : List (Head Θ X)} {e : Leave} (h : Path (.op hd x .skip .skip) hs e) :
    (hs = [] ∧ e = .cut) ∨ (hs = [hd] ∧ (e = .cut ∨ e = .normal)) := by
  cases h with
  | cut => exact .inl ⟨rfl, rfl⟩
  | op => exact .inr ⟨rfl, .inr rfl⟩
  | opAlt h => cases h with
    | cut => exact .inr ⟨rfl, .inl rfl⟩
    | skip => exact .inr ⟨rfl, .inr rfl⟩
  | opFail h => cases h with
    | cut => exact .inr ⟨rfl, .inl rfl⟩
    | skip => exact .inr ⟨rfl, .inr rfl⟩
  | opMore => exact absurd rfl (hn _ _)

/-- The heads of a delivered alternative (B1.2): those of the alternative, which leaves by the transfer
to its target once completed. -/
theorem deliver_path {n : Nat} {p : Plan Θ X} {o : Option Opd} {hs : List (Head Θ X)} {e : Leave}
    (h : Path (deliver n p o) hs e) :
    (e ≠ .normal ∧ Path p hs e) ∨ (Path p hs .normal ∧ (e = .transfer n ∨ e = .cut)) := by
  cases h with
  | cut => exact .inl ⟨by simp, .cut _⟩
  | seqLeft he hp => exact .inl ⟨he, hp⟩
  | seqRight hp hq =>
    cases hq with
    | cut => exact .inr ⟨by simpa using hp, .inr rfl⟩
    | exit => exact .inr ⟨by simpa using hp, .inl rfl⟩

/-- What a plan allows, compared with what B1.5 allows for a construction. -/
def Conforms (s : Src Θ) (p : Plan Θ X) : Prop := ∀ hs e, Path p hs e →
  Evals s (hs.map Head.kind) e.done ∧ ∀ ℓ, e ≠ .transfer ℓ

/-- An alternative delivered to `n` (B1.2): its operations, and how it leaves. -/
theorem deliver_conforms {n : Nat} {s : Src Θ} {p : Plan Θ X} (hp : Conforms s p) {o : Option Opd}
    {hs : List (Head Θ X)} {e : Leave} (h : Path (deliver n p o) hs e) :
    (e = .cut ∧ Evals s (hs.map Head.kind) false) ∨
      (e = .transfer n ∧ Evals s (hs.map Head.kind) true) := by
  rcases deliver_path h with ⟨he, h'⟩ | ⟨h', rfl | rfl⟩
  · obtain ⟨h₁, h₂⟩ := hp _ _ h'
    cases e with
    | cut => exact .inl ⟨rfl, h₁⟩
    | normal => exact absurd rfl he
    | transfer ℓ => exact absurd rfl (h₂ ℓ)
  · exact .inr ⟨rfl, (hp _ _ h').1⟩
  · exact .inl ⟨rfl, (hp _ _ h').1.weaken⟩

theorem Form.head_kind {h : Form Θ} {os : List Opd} {hd : Head Θ X} (e : h.head os = some hd) :
    hd.kind = .op h ∧ ∀ x args, hd ≠ .ext x args := by
  unfold Form.head at e
  split at e <;> first | cases e; exact ⟨rfl, by simp⟩ | cases e

mutual

/-- **E5** (B1.5; B1.7, first judgment): the heads allowed by the plan that elaboration gives to a
construction are, in kind and in order, those that B1.5 allows for the construction, and the plan
is left by no transfer. -/
theorem Src.elab_order : ∀ (s : Src Θ) (n : Nat) {t : Plan Θ X × Option Opd × Nat},
    s.elab n = some t → Conforms s t.1
  | .value τ v, n, t, h => by
    simp only [Src.elab, Option.some.injEq] at h
    subst h; intro hs e hp
    rcases op_path (by simp) hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨.cut _, by simp⟩
    · exact ⟨.before .value, by simp⟩
    · exact ⟨.value, by simp⟩
  | .name x, n, t, h => by
    simp only [Src.elab, Option.some.injEq] at h
    subst h; intro hs e hp
    cases hp with
    | cut => exact ⟨.cut _, by simp⟩
    | skip => exact ⟨.name, by simp⟩
  | .pure f slots args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨ops, k⟩, ha, os, -, rfl⟩ := h
    intro hs e hp
    rcases operands_order hp with ⟨he, h₁⟩ | ⟨h₁, h₂, hp₁, hp₂, rfl⟩
    · obtain ⟨h', ht⟩ := args.elab_order n ha _ _ h₁
      cases e with
      | normal => exact absurd rfl he
      | _ => exact ⟨.pureArgs h', ht⟩
    · obtain ⟨h', -⟩ := args.elab_order n ha _ _ hp₁
      rcases op_path (by simp) hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact ⟨by simpa using Evals.pureArgs h', by simp⟩
      · exact ⟨by simpa [Head.kind] using Evals.before (.pure h'), by simp⟩
      · exact ⟨by simpa [Head.kind] using Evals.pure h', by simp⟩
  | .op h' args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨ops, k⟩, ha, hd, hh, rfl⟩ := h
    obtain ⟨hk, hx⟩ := Form.head_kind hh
    intro hs e hp
    rcases operands_order hp with ⟨he, h₁⟩ | ⟨h₁, h₂, hp₁, hp₂, rfl⟩
    · obtain ⟨h', ht⟩ := args.elab_order n ha _ _ h₁
      cases e with
      | normal => exact absurd rfl he
      | _ => exact ⟨.opArgs h', ht⟩
    · obtain ⟨h', -⟩ := args.elab_order n ha _ _ hp₁
      rcases op_path hx hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact ⟨by simpa using Evals.opArgs h', by simp⟩
      · exact ⟨by simpa [hk] using Evals.before (.op h'), by simp⟩
      · exact ⟨by simpa [hk] using Evals.op h', by simp⟩
  | .cas x sc fl q args a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ops, k⟩, ha, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨pa, hpa, pb, hpb, h⟩ := h
      split at h
      · cases h
        have ca := a.elab_order _ hpa
        have cb := b.elab_order _ hpb
        intro hs e hp
        rcases operands_order hp with ⟨he, h₁⟩ | ⟨h₁, h₂, hp₁, hp₂, rfl⟩
        · obtain ⟨h', ht⟩ := args.elab_order n ha _ _ h₁
          cases e with
          | normal => exact absurd rfl he
          | _ => exact ⟨.casArgs h', ht⟩
        · obtain ⟨h', -⟩ := args.elab_order n ha _ _ hp₁
          -- the sequences of the protected part, before its target
          have inner : ∀ {d r u hs e}, Path (.seq (.op (.cas d sc fl q r u) (some (nameVar x))
              (deliver k pb.1 pb.2.1) .skip) (deliver k pa.1 pa.2.1)) hs e →
              (e = .cut ∧ Evals (.cas x sc fl q args a b) (h₁.map Head.kind ++ hs.map Head.kind) false) ∨
              (e = .transfer k ∧
                Evals (.cas x sc fl q args a b) (h₁.map Head.kind ++ hs.map Head.kind) true) := by
            intro d r u hs e hp
            have cut : Evals (.cas x sc fl q args a b) (h₁.map Head.kind ++ []) false := by
              simpa using Evals.casArgs h'
            have onlyCas : Evals (.cas x sc fl q args a b) (h₁.map Head.kind ++ [.cas q]) false :=
              .casLeft h' (.cut a)
            cases hp with
            | cut => exact .inl ⟨rfl, cut⟩
            | seqLeft he hp =>
              cases hp with
              | cut => exact .inl ⟨rfl, cut⟩
              | op => exact absurd rfl he
              | opAlt hp =>
                rcases deliver_conforms cb hp with ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩
                · exact .inl ⟨rfl, .casRight h' h₃⟩
                · exact .inr ⟨rfl, .casRight h' h₃⟩
              | opFail hp => cases hp with
                | cut => exact .inl ⟨rfl, onlyCas⟩
                | skip => exact absurd rfl he
            | seqRight hp hq =>
              have hone : ∀ {hs₁}, Path (.op (.cas d sc fl q r u) (some (nameVar x))
                  (deliver k pb.1 pb.2.1) .skip) hs₁ .normal → hs₁.map Head.kind = [.cas q] := by
                intro hs₁ hp
                cases hp with
                | op => rfl
                | opAlt hp => rcases deliver_conforms cb hp with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                | opFail hp => cases hp with
                  | skip => rfl
              rw [List.map_append, hone hp]
              rcases deliver_conforms ca hq with ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩
              · exact .inl ⟨rfl, .casLeft h' h₃⟩
              · exact .inr ⟨rfl, .casLeft h' h₃⟩
          rw [List.map_append]
          cases hp₂ with
          | cut => exact ⟨by simpa using Evals.casArgs h', by simp⟩
          | block hp₃ he =>
            rcases inner hp₃ with ⟨rfl, h₃⟩ | ⟨rfl, -⟩
            · exact ⟨h₃, by simp⟩
            · exact absurd rfl he
          | blockTarget hp₃ =>
            rcases inner hp₃ with ⟨h, -⟩ | ⟨-, h₃⟩
            · cases h
            · exact ⟨h₃, by simp⟩
      · cases h
    · cases h
  | .select t' a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pt, hpt, ot, -, pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
      have ct := t'.elab_order _ hpt
      have ca := a.elab_order _ hpa
      have cb := b.elab_order _ hpb
      have inner : ∀ {hs e}, Path (.cond ot (deliver pt.2.2 pa.1 pa.2.1)
          (deliver pt.2.2 pb.1 pb.2.1)) hs e → ∀ {ks}, Evals t' ks true →
          (e = .cut ∧ Evals (.select t' a b) (ks ++ hs.map Head.kind) false) ∨
          (e = .transfer pt.2.2 ∧ Evals (.select t' a b) (ks ++ hs.map Head.kind) true) := by
        intro hs e hp ks hk
        cases hp with
        | cut => exact .inl ⟨rfl, by simpa using Evals.selectTest hk⟩
        | condTrue hp =>
          rcases deliver_conforms ca hp with ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩
          · exact .inl ⟨rfl, .selectLeft hk h₃⟩
          · exact .inr ⟨rfl, .selectLeft hk h₃⟩
        | condFalse hp =>
          rcases deliver_conforms cb hp with ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩
          · exact .inl ⟨rfl, .selectRight hk h₃⟩
          · exact .inr ⟨rfl, .selectRight hk h₃⟩
      intro hs e hp
      cases hp with
      | cut => exact ⟨.cut _, by simp⟩
      | seqLeft he hp =>
        obtain ⟨h₁, h₂⟩ := ct _ _ hp
        cases e with
        | normal => exact absurd rfl he
        | cut => exact ⟨.selectTest h₁, h₂⟩
        | transfer ℓ => exact absurd rfl (h₂ ℓ)
      | seqRight hp hq =>
        have hk := (ct _ _ hp).1
        rw [List.map_append]
        cases hq with
        | cut => exact ⟨by simpa using Evals.selectTest hk, by simp⟩
        | block hq he =>
          rcases inner hq hk with ⟨rfl, h₃⟩ | ⟨rfl, -⟩
          · exact ⟨h₃, by simp⟩
          · exact absurd rfl he
        | blockTarget hq =>
          rcases inner hq hk with ⟨h, -⟩ | ⟨-, h₃⟩
          · cases h
          · exact ⟨h₃, by simp⟩
    · cases h
  | .bind x a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
    · cases h
      have ca := a.elab_order _ hpa
      have cb := b.elab_order _ hpb
      intro hs e hp
      cases hp with
      | cut => exact ⟨.cut _, by simp⟩
      | seqLeft he hp =>
        cases hp with
        | cut => exact ⟨.cut _, by simp⟩
        | block hp hn =>
          rcases deliver_conforms ca hp with ⟨rfl, h₃⟩ | ⟨rfl, -⟩
          · exact ⟨.bindFirst h₃, by simp⟩
          · exact absurd rfl hn
        | blockTarget => exact absurd rfl he
      | seqRight hp hq =>
        obtain ⟨h₁, h₂⟩ := cb _ _ hq
        rw [List.map_append]
        cases hp with
        | block hp _ => rcases deliver_conforms ca hp with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
        | blockTarget hp =>
          rcases deliver_conforms ca hp with ⟨h, -⟩ | ⟨-, h₃⟩
          · cases h
          · exact ⟨.bind h₃ h₁, h₂⟩

/-- **E5** for arguments: in presentation order. -/
theorem Args.elab_order : ∀ (args : Args Θ) (n : Nat) {t : List (Operand Θ X) × Nat},
    args.elab n = some t → ∀ hs e, OpsPath t.1 hs e →
      ArgsEvals args (hs.map Head.kind) e.done ∧ ∀ ℓ, e ≠ .transfer ℓ
  | .nil, n, t, h => by
    simp only [Args.elab, Option.some.injEq] at h
    subst h; intro hs e hp; cases hp; exact ⟨.nil, by simp⟩
  | .cons slot s rest, n, t, h => by
    simp only [Args.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ps, hps, o, -, r, hr, rfl⟩ := h
    have cs := s.elab_order _ hps
    intro hs e hp
    cases hp with
    | stop hp he =>
      obtain ⟨h₁, h₂⟩ := cs _ _ hp
      cases e with
      | normal => exact absurd rfl he
      | cut => exact ⟨.stop h₁, h₂⟩
      | transfer ℓ => exact absurd rfl (h₂ ℓ)
    | next hp hq =>
      obtain ⟨h₁, h₂⟩ := rest.elab_order _ hr _ _ hq
      rw [List.map_append]
      exact ⟨.next (cs _ _ hp).1 h₁, h₂⟩

end

/-- **E5** (B1.5; P23): along every execution that starts with the plan of a source construction, with
nothing after it, the operations that the context issues are, on every prefix, those that B1.5
allows for the construction, in this order. -/
theorem elab_run_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat}
    {src : Src Θ} {t : Plan Θ X × Option Opd × Nat} (ht : src.elab n = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    ∃ d, Evals src ((issued c h).map Head.kind) d := by
  have := run_order hE hr hσ hq
  have hp : CurPath q.cur q.kont (issued c h) := by
    obtain ⟨ph, env, pay, cur, k⟩ := q
    cases ph
    case entry => exact this
    case body => exact this
    all_goals exact False.elim hu
  rw [hcur, hk] at hp
  obtain ⟨e, hp⟩ := curPath_nil_kont hp
  exact ⟨_, (src.elab_order n ht _ _ hp).1⟩

/-- B1.5: the declared layout and the association with its slots determine which operand each slot
receives, never the evaluations: two elaborations of the same arguments for different layouts have
the same evaluations before their operation. -/
theorem layout_irrelevant {f : Θ.PureOp} {slots slots' : List Nat} {args : Args Θ} {n : Nat}
    {t t' : Plan Θ X × Option Opd × Nat} (h : (Src.pure f slots args).elab n = some t)
    (h' : (Src.pure f slots' args).elab n = some t') :
    ∃ (ops : List (Operand Θ X)) (os os' : List Opd) (x : Option Nat),
      t.1 = present ops (.op (.pure f os) x .skip .skip) ∧
      t'.1 = present ops (.op (.pure f os') x .skip .skip) := by
  simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h h'
  obtain ⟨u, hu, os, -, rfl⟩ := h
  obtain ⟨u', hu', os', -, rfl⟩ := h'
  rw [hu] at hu'; cases hu'
  exact ⟨_, os, os', _, rfl, rfl⟩

/-- B1.4.6–8, B1.5: once the test is decided, the control retains the selected alternative and its
continuations only: a skipped alternative issues no request on any later prefix. -/
theorem skipped_silent {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {σ σ' : Config (Ctl Θ X)} {q : Ctl Θ X} {t : Opd} {a b : Plan Θ X} {d : Bool}
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hcur : q.cur = .run (.cond t a b))
    (ht : testOf q.env t = some d) (hs : Step P E m σ (.tau c) (.running σ'))
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.running σ') h s) :
    CurPath (.run (if d then a else b)) q.kont (issued c h) := by
  have hσ' := controlLive_step hE hσ hs
  cases hs with
  | @tau _ q₀ q₁ hq₀ hq₁ =>
    rw [hq] at hq₀; cases hq₀
    have hu : q.phase.User := by
      apply Decidable.byContradiction; intro hu; simp [tauStep, hu] at hq₁
    have he : q₁ = { q with cur := .run (if d then a else b) } := by
      simp only [tauStep, hu, ite_true, hcur, tauCur, ht, Option.map_some, Option.some.injEq] at hq₁
      exact hq₁.symm
    have := run_order hE hr hσ' (c := c) (q := q₁) (by simp [Config.next, CtlChange.apply])
    rw [he] at this
    obtain ⟨ph, env, pay, cur, k⟩ := q
    cases ph
    case entry => exact this
    case body => exact this
    all_goals exact False.elim hu

end Ern.ControlFlow
