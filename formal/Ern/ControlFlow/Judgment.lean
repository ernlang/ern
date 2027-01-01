import Ern.ControlFlow.Boot
import Ern.ControlFlow.Channel

/-!
# The three judgments and the local correctness of the introduction rules (B1.7)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.7:

* the first judgment, `construction ⇝ plan : mode/result, contract`, is `Order.Src.elab` for the
  represented source constructions;
* the second one, `Γ; A ⊢ plan ⇒ exits, obligations`, is `Judge`: an inductive relation whose rules are
  the rows of the table of B1.7, and the consequence that weakens facts. It is relative to a fact
  domain (`FactDom`), a parameter that B3 instantiates;
* the third one, `SafeAccepted`, is a separate predicate on programs: formation, the requests of the
  boot control (`BootOK`), and the discharge of the obligations that the second judgment leaves outstanding.
  It is stated with the second judgment on all the forms of a plan (`Derive`).

The interpretation of a fact contains every configuration consistent with it, one whose next request is
illegal included: no premise of a rule and no clause of `FactDom` removes such a configuration. Each
rule for an operation therefore proves the legality of its request on the whole interpretation, from
the conditions of the interface and never from the existence of a successor.

The local correctness is `judge_sound` with its forms on executions (`judge_run`, `judge_diverges`). It is relative to
the premises of the rules and to a rely that the other contexts respect. It says nothing of the
acceptance of a whole program, and the guarantees that establish the rely (B7) are those
of the public terms (`Concert.rely`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Facts and their interpretation -/

/-- What the facts of a point describe (B1.7): the bindings of the acting control, the payload of a
transfer in progress, and the shared components. The position in the plan is given by the judgment,
not by the fact. -/
structure Point where
  env : Env
  pay : Option LVal
  st : Shared

/-- A fact domain with its interpretation (B1.7). It is a parameter: B3 owes the reference domain, its
queries and its transfer rules (B3.2–B3.9). -/
structure FactDom (Θ : Contracts) (X : Type) where
  Fact : Type
  /-- `γ(A)` at a point of context `c`. No condition restricts it to legal requests. -/
  γ : Fact → Nat → Point → Prop
  /-- The interference that the other contexts are allowed around `c` (B1.7; B7 owes its
  justification). -/
  rely : Nat → Shared → Shared → Prop
  /-- The outstanding obligations, as claims to verify, and their truth, established independently
  (B1.7: an annotation is a claim requiring verification). -/
  Ob : Type
  Holds : Ob → Prop
  /-- The obligation of an installation, an end, a withdrawal or a surviving duty at the position of
  a phase of a compound form (B1.7, last row). -/
  Duty : Nat → X → List LVal → Shared → Out Θ X → Prop

/-- The labels of the exits of a plan (B1.2): the normal continuation, or a transfer to a target. -/
inductive Exit where
  | normal
  | transfer (ℓ : Nat)
deriving DecidableEq

section
variable (D : FactDom Θ X) (E : Ext Θ X) (m : Mach) (c : Nat)

/-- The facts of the represented exits, `Out` in B1.7. Its domain is the set of the exits with a fact. -/
abbrev Exits := Exit → Option D.Fact

/-- `A` implies `B` on their interpretations (B1.7: weaken facts). -/
def Entails (A B : D.Fact) : Prop := ∀ pt, D.γ A c pt → D.γ B c pt

/-- A fact kept by the permitted interference (B1.7: establish stability or weaken). -/
def Stable (A : D.Fact) : Prop :=
  ∀ pt st', D.γ A c pt → D.rely c pt.st st' → D.γ A c { pt with st := st' }

/-- Each exit of `O₁` is an exit of `O₂` with a weaker fact. -/
def ExitsLe (O₁ O₂ : Exits D) : Prop := ∀ k B, O₁ k = some B → ∃ B', O₂ k = some B' ∧ Entails D c B B'

/-- The same for the transfers only (B1.7, rows Sequence and Repetition: carry all other exits). -/
def Carries (O₁ O₂ : Exits D) : Prop :=
  ∀ ℓ B, O₁ (.transfer ℓ) = some B → ∃ B', O₂ (.transfer ℓ) = some B' ∧ Entails D c B B'

/-- All the obligations of a list are discharged. -/
def Discharged (O : List D.Ob) : Prop := ∀ o ∈ O, D.Holds o

/-! ## The premises of the operation rules -/

/-- The premise of the rows `value`/`local`, `readV`/`observe`, `write`/`sharedStore`, `rmw`/`cas` of B1.7,
and of the observation C8. On the whole interpretation of `A`: the request is formed and legal, and
for every admissible observation, every success has an edge with a fact that holds after it, the
edge and the result coming from this observation. The legality is a separate conjunct, so the
condition on the successes is not vacuous on a rejection. -/
def CoreOK (A : D.Fact) (h : Head Θ X) (x : Option Nat) (post : Edge → Option D.Fact) : Prop :=
  ∀ pt, D.γ A c pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal c d pt.st ∧
    ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' →
      ∃ B, post w.1 = some B ∧ D.γ B c ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- The fact after a successful phase of a compound form (B1.7, last row): that of the edge it takes, or
that of the phase it requests next. -/
def PhaseOK (J : X → List LVal → Option D.Fact) (x : Option Nat) (post : Edge → Option D.Fact)
    (pt : Point) (st' : Shared) : Yield (Req Θ X) → Prop
  | .done e res => ∃ B, post e = some B ∧ D.γ B c ⟨bind pt.env x res, pt.pay, st'⟩
  | .more (.ext z vs) => ∃ B, J z vs = some B ∧ D.γ B c ⟨pt.env, pt.pay, st'⟩
  | .more (.core _) => False

/-- The premise of the row "Calls, actions and creation" (B1.7), relative to the declared relations of the
extension: the operands are bound; a fact `J` is given at each phase; on its whole interpretation
the phase is legal, each success satisfies its duty and leads to the fact of its position, and each
declared failure leads to the fact of the failure continuation. -/
structure ExtOK (A : D.Fact) (z : X) (args : List Opd) (x : Option Nat)
    (J : X → List LVal → Option D.Fact) (post : Edge → Option D.Fact) (G : Option D.Fact) : Prop where
  entry : ∀ pt, D.γ A c pt → ∃ vs B, evalAll pt.env args = some vs ∧ J z vs = some B ∧ D.γ B c pt
  legal : ∀ y vs B pt, J y vs = some B → D.γ B c pt → E.Legal c y vs pt.st
  success : ∀ y vs B pt o out, J y vs = some B → D.γ B c pt → E.Adm m c y vs pt.st o →
    E.Succ c y vs pt.st o out → D.Duty c y vs pt.st out ∧
      (out.retire = false → PhaseOK D c J x post pt out.st out.w)
  failure : ∀ y vs B pt lbls st', J y vs = some B → D.γ B c pt → E.FailTo c y vs pt.st lbls st' →
    ∃ B', G = some B' ∧ D.γ B' c { pt with st := st' }

/-! ## The second judgment -/

/-- `Γ; A ⊢ plan ⇒ exits, obligations` (B1.7), in context `c`, for the observations of the machine `m`, with the
rule `core` for the heads `H`; `Judge` is the instance of the reference. The rules are the rows of the table
of B1.7:

* `core`: rows `value`/`local`, `readV`/`observe`, `write`/`sharedStore`, `rmw`/`cas`, and the
  observation C8 (B1.3);
* `ext`: row "Calls, actions and creation", relative to the declared relations;
* `seq`, `cond`, `loop`: rows Sequence, Conditional and Repetition;
* `skip`, `block`, `exit`: the normal continuation and the structured transfer of B1.2;
* `trap`: a stop has no exit;
* `conseq`: the weakening of facts.

The scopes, the deferred actions, the closings, the ends with a reason and the calls have no rule here: they wait for
B3.6, B4.3 and B5.6 (`Obligations`), and a plan with such a form is not derivable (`Judge.ruled`).

The semantic premises of an operation or of a refinement may use the obligations it leaves outstanding.
Every fact at which a control can be interrupted is stable. -/
inductive JudgeFor (H : Head Θ X → Prop) : D.Fact → Plan Θ X → Exits D → List D.Ob → Prop where
  | skip {A : D.Fact} {Out : Exits D} : Stable D c A → Out .normal = some A → JudgeFor H A .skip Out []
  | core {A : D.Fact} {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} {Out : Exits D}
      {post : Edge → Option D.Fact} {O O' : List D.Ob} : Stable D c A → H h →
      (Discharged D O → CoreOK D m c A h x post) →
      (∀ B, post .normal = some B → Stable D c B ∧ Out .normal = some B) →
      (∀ B, post .casFailure = some B → JudgeFor H B alt Out O') →
      JudgeFor H A (.op h x alt fail) Out (O ++ O')
  | ext {A : D.Fact} {z : X} {args : List Opd} {x : Option Nat} {alt fail : Plan Θ X}
      {Out : Exits D} {J : X → List LVal → Option D.Fact} {post : Edge → Option D.Fact}
      {G : Option D.Fact} {O O₁ O₂ : List D.Ob} : Stable D c A →
      (∀ y vs B, J y vs = some B → Stable D c B) →
      (Discharged D O → ExtOK D E m c A z args x J post G) →
      (∀ B, post .normal = some B → Stable D c B ∧ Out .normal = some B) →
      (∀ B, post .casFailure = some B → JudgeFor H B alt Out O₁) →
      (∀ B, G = some B → JudgeFor H B fail Out O₂) →
      JudgeFor H A (.op (.ext z args) x alt fail) Out (O ++ (O₁ ++ O₂))
  | seq {A : D.Fact} {p q : Plan Θ X} {O₁ Out : Exits D} {o₁ o₂ : List D.Ob} : Stable D c A →
      JudgeFor H A p O₁ o₁ → (∀ B, O₁ .normal = some B → JudgeFor H B q Out o₂) → Carries D c O₁ Out →
      JudgeFor H A (.seq p q) Out (o₁ ++ o₂)
  /-- `side b` is the refined fact of the alternative `b`; its absence claims this edge impossible, which
  the premise justifies. -/
  | cond {A : D.Fact} {t : Opd} {p q : Plan Θ X} {Out : Exits D} {side : Bool → Option D.Fact}
      {O o₁ o₂ : List D.Ob} : Stable D c A →
      (Discharged D O → ∀ pt, D.γ A c pt → ∃ b B, testOf pt.env t = some b ∧ side b = some B ∧
        D.γ B c pt) →
      (∀ B, side true = some B → JudgeFor H B p Out o₁) → (∀ B, side false = some B → JudgeFor H B q Out o₂) →
      JudgeFor H A (.cond t p q) Out (O ++ (o₁ ++ o₂))
  /-- The fact `A` is inductive: it holds at the entry and at every backedge. -/
  | loop {A : D.Fact} {p : Plan Θ X} {O₁ Out : Exits D} {o : List D.Ob} : Stable D c A →
      JudgeFor H A p O₁ o → (∀ B, O₁ .normal = some B → Entails D c B A) → Carries D c O₁ Out →
      JudgeFor H A (.loop p) Out o
  /-- The matching target binds the payload; the other transfers pass. -/
  | block {A : D.Fact} {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {O₁ Out : Exits D}
      {o : List D.Ob} : Stable D c A → JudgeFor H A p O₁ o →
      (∀ B, O₁ .normal = some B → ∃ B', Out .normal = some B' ∧ Stable D c B' ∧ Entails D c B B') →
      (∀ B, O₁ (.transfer ℓ) = some B → ∃ B', Out .normal = some B' ∧ Stable D c B' ∧
        ∀ pt, D.γ B c pt → D.γ B' c ⟨bind pt.env x pt.pay, none, pt.st⟩) →
      (∀ ℓ' B, ℓ' ≠ ℓ → O₁ (.transfer ℓ') = some B →
        ∃ B', Out (.transfer ℓ') = some B' ∧ Entails D c B B') →
      JudgeFor H A (.block ℓ x p) Out o
  | exit {A B : D.Fact} {ℓ : Nat} {e : Option Opd} {Out : Exits D} : Stable D c A → Stable D c B →
      Out (.transfer ℓ) = some B →
      (∀ pt, D.γ A c pt → ∃ v, (∀ o, e = some o → o.eval pt.env = v ∧ v ≠ none) ∧
        (e = none → v = none) ∧ D.γ B c ⟨pt.env, v, pt.st⟩) →
      JudgeFor H A (.exit ℓ e) Out []
  | trap {A : D.Fact} {Out : Exits D} : Stable D c A → JudgeFor H A .trap Out []
  | conseq {A A' : D.Fact} {p : Plan Θ X} {O₁ Out : Exits D} {o o' : List D.Ob} : Entails D c A A' →
      JudgeFor H A' p O₁ o → ExitsLe D c O₁ Out → (∀ x ∈ o, x ∈ o') → JudgeFor H A p Out o'

/-- The second judgment (B1.7): its rule for the represented operations covers the heads of B1.4 and B1.7. -/
abbrev Judge : D.Fact → Plan Θ X → Exits D → List D.Ob → Prop := JudgeFor D E m c Head.Basic

end

section
variable {D : FactDom Θ X} {E : Ext Θ X} {m : Mach} {c : Nat}

theorem Entails.refl (A : D.Fact) : Entails D c A A := fun _ h => h

theorem ExitsLe.refl (O : Exits D) : ExitsLe D c O O := fun _ B h => ⟨B, h, .refl B⟩

theorem ExitsLe.trans {O₁ O₂ O₃ : Exits D} (h : ExitsLe D c O₁ O₂) (h' : ExitsLe D c O₂ O₃) :
    ExitsLe D c O₁ O₃ := fun k B hB =>
  let ⟨B', hB', e⟩ := h k B hB
  let ⟨B'', hB'', e'⟩ := h' k B' hB'
  ⟨B'', hB'', fun pt hp => e' pt (e pt hp)⟩

theorem ExitsLe.carries {O₁ O₂ : Exits D} (h : ExitsLe D c O₁ O₂) : Carries D c O₁ O₂ :=
  fun ℓ B hB => h (.transfer ℓ) B hB

theorem Carries.trans {O₁ O₂ O₃ : Exits D} (h : Carries D c O₁ O₂) (h' : Carries D c O₂ O₃) :
    Carries D c O₁ O₃ := fun ℓ B hB =>
  let ⟨B', hB', e⟩ := h ℓ B hB
  let ⟨B'', hB'', e'⟩ := h' ℓ B' hB'
  ⟨B'', hB'', fun pt hp => e' pt (e pt hp)⟩

theorem discharged_append {O O' : List D.Ob} :
    Discharged D (O ++ O') ↔ Discharged D O ∧ Discharged D O' := by
  simp [Discharged, or_imp, forall_and]

/-- The premises of a derivation at its last structural rule, for each construct; none for a construct
without a rule. -/
def Struct (D : FactDom Θ X) (E : Ext Θ X) (m : Mach) (c : Nat) (A : D.Fact) (Out : Exits D)
    (O : List D.Ob) : Plan Θ X → Prop
  | .skip => Out .normal = some A
  | .op h x alt fail =>
      (h.Basic ∧ ∃ post O₁ O₂, (Discharged D O₁ → CoreOK D m c A h x post) ∧
        (∀ B, post .normal = some B → Stable D c B ∧ Out .normal = some B) ∧
        (∀ B, post .casFailure = some B → Judge D E m c B alt Out O₂) ∧
        (Discharged D O → Discharged D O₁ ∧ Discharged D O₂)) ∨
      ∃ z args J post G O₁ O₂ O₃, h = .ext z args ∧ (∀ y vs B, J y vs = some B → Stable D c B) ∧
        (Discharged D O₁ → ExtOK D E m c A z args x J post G) ∧
        (∀ B, post .normal = some B → Stable D c B ∧ Out .normal = some B) ∧
        (∀ B, post .casFailure = some B → Judge D E m c B alt Out O₂) ∧
        (∀ B, G = some B → Judge D E m c B fail Out O₃) ∧
        (Discharged D O → Discharged D O₁ ∧ Discharged D O₂ ∧ Discharged D O₃)
  | .seq p q => ∃ O₁ o₁ o₂, Judge D E m c A p O₁ o₁ ∧
      (∀ B, O₁ .normal = some B → Judge D E m c B q Out o₂) ∧ Carries D c O₁ Out ∧
      (Discharged D O → Discharged D o₁ ∧ Discharged D o₂)
  | .cond t p q => ∃ (side : Bool → Option D.Fact) (O₁ o₁ o₂ : List D.Ob),
      (Discharged D O₁ → ∀ pt, D.γ A c pt → ∃ b B, testOf pt.env t = some b ∧ side b = some B ∧
        D.γ B c pt) ∧
      (∀ B, side true = some B → Judge D E m c B p Out o₁) ∧
      (∀ B, side false = some B → Judge D E m c B q Out o₂) ∧
      (Discharged D O → Discharged D O₁ ∧ Discharged D o₁ ∧ Discharged D o₂)
  | .loop p => ∃ O₁, Judge D E m c A p O₁ O ∧ (∀ B, O₁ .normal = some B → Entails D c B A) ∧
      Carries D c O₁ Out
  | .block ℓ x p => ∃ O₁, Judge D E m c A p O₁ O ∧
      (∀ B, O₁ .normal = some B → ∃ B', Out .normal = some B' ∧ Stable D c B' ∧ Entails D c B B') ∧
      (∀ B, O₁ (.transfer ℓ) = some B → ∃ B', Out .normal = some B' ∧ Stable D c B' ∧
        ∀ pt, D.γ B c pt → D.γ B' c ⟨bind pt.env x pt.pay, none, pt.st⟩) ∧
      ∀ ℓ' B, ℓ' ≠ ℓ → O₁ (.transfer ℓ') = some B →
        ∃ B', Out (.transfer ℓ') = some B' ∧ Entails D c B B'
  | .exit w e => w = (w.target : Way) ∧ ∃ B, Stable D c B ∧ Out (.transfer w.target) = some B ∧
      ∀ pt, D.γ A c pt → ∃ v, (∀ o, e = some o → o.eval pt.env = v ∧ v ≠ none) ∧
        (e = none → v = none) ∧ D.γ B c ⟨pt.env, v, pt.st⟩
  | .trap => True
  | .edge _ _ _ | .scope _ _ | .intro _ _ | .register _ _ | .call _ | .launch _ _ => False

/-- Inversion of the second judgment: up to the consequence rule, a derivation ends with the rule of the
construct, at a stable fact. No other rule can be the last one. -/
theorem Judge.inv {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {O : List D.Ob}
    (h : Judge D E m c A p Out O) : ∃ A' Out' O', Entails D c A A' ∧ Stable D c A' ∧
      ExitsLe D c Out' Out ∧ (Discharged D O → Discharged D O') ∧ Judge D E m c A' p Out' O' ∧
      Struct D E m c A' Out' O' p := by
  have base : ∀ {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {O : List D.Ob}, Stable D c A →
      Judge D E m c A p Out O → Struct D E m c A Out O p → ∃ A' Out' O', Entails D c A A' ∧
        Stable D c A' ∧ ExitsLe D c Out' Out ∧ (Discharged D O → Discharged D O') ∧
        Judge D E m c A' p Out' O' ∧ Struct D E m c A' Out' O' p :=
    fun hs hj hst => ⟨_, _, _, .refl _, hs, .refl _, id, hj, hst⟩
  induction h with
  | skip hA hO => exact base hA (.skip hA hO) hO
  | core hA hb h₁ h₂ h₃ => exact base hA (.core hA hb h₁ h₂ h₃) (.inl ⟨hb, _, _, _, h₁, h₂, h₃,
      discharged_append.1⟩)
  | ext hA hJ h₁ h₂ h₃ h₄ => exact base hA (.ext hA hJ h₁ h₂ h₃ h₄) (.inr ⟨_, _, _, _, _, _, _, _,
      rfl, hJ, h₁, h₂, h₃, h₄, fun h => by simpa only [discharged_append] using h⟩)
  | seq hA h₁ h₂ h₃ => exact base hA (.seq hA h₁ h₂ h₃) ⟨_, _, _, h₁, h₂, h₃, discharged_append.1⟩
  | cond hA h₁ h₂ h₃ => exact base hA (.cond hA h₁ h₂ h₃) ⟨_, _, _, _, h₁, h₂, h₃, fun h => by
      simpa only [discharged_append] using h⟩
  | loop hA h₁ h₂ h₃ => exact base hA (.loop hA h₁ h₂ h₃) ⟨_, h₁, h₂, h₃⟩
  | block hA h₁ h₂ h₃ h₄ => exact base hA (.block hA h₁ h₂ h₃ h₄) ⟨_, h₁, h₂, h₃, h₄⟩
  | exit hA hB hO h => exact base hA (.exit hA hB hO h) ⟨rfl, _, hB, hO, h⟩
  | trap hA => exact base hA (.trap hA) trivial
  | conseq he _ hle hsub ih =>
    obtain ⟨A', Out', O', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    exact ⟨A', Out', O', fun pt hp => h₁ pt (he pt hp), h₂, h₃.trans hle,
      fun hd => h₄ fun x hx => hd x (hsub x hx), h₅, h₆⟩

/-- The constructs with a rule of the second judgment (B1.7): all those of B1.2 and B1.7, with the heads of
`Head.Basic` and the ordinary transfers. -/
def Plan.Ruled : Plan Θ X → Prop
  | .op h _ _ _ => h.Basic
  | .exit w _ => w = (w.target : Way)
  | .edge _ _ _ | .scope _ _ | .intro _ _ | .register _ _ | .call _ | .launch _ _ => False
  | _ => True

/-- A construct without a rule has no derivation, whatever the facts and the obligations (B1.7): a scope, an
introduction, the registration of an action, a call, O1, O3, and a transfer with a reason or an edge of its own. -/
theorem Judge.ruled {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {O : List D.Ob}
    (h : Judge D E m c A p Out O) : p.Ruled := by
  obtain ⟨_, _, _, -, -, -, -, -, hst⟩ := h.inv
  cases p with
  | op h =>
    rcases hst with ⟨hb, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩
    · exact hb
    · trivial
  | exit => exact hst.1
  | edge | scope | intro | register | call => exact hst.elim
  | _ => trivial

/-- The restriction of the rule `core` removes no derivation of the forms of B1.2 and B1.7: on a plan made of
them alone, a derivation with the rule open to every head is a derivation of `Judge`. -/
theorem JudgeFor.judge {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {O : List D.Ob}
    (h : JudgeFor D E m c (fun _ => True) A p Out O) (hp : p.Basic) : Judge D E m c A p Out O := by
  induction h with
  | skip hA hO => exact .skip hA hO
  | core hA _ h₁ h₂ _ ih => exact .core hA hp.1 h₁ h₂ fun B hB => ih B hB hp.2.1
  | ext hA hJ h₁ h₂ _ _ ih ih' =>
    exact .ext hA hJ h₁ h₂ (fun B hB => ih B hB hp.2.1) fun B hB => ih' B hB hp.2.2
  | seq hA _ _ h₃ ih ih' => exact .seq hA (ih hp.1) (fun B hB => ih' B hB hp.2) h₃
  | cond hA h₁ _ _ ih ih' =>
    exact .cond hA h₁ (fun B hB => ih B hB hp.1) fun B hB => ih' B hB hp.2
  | loop hA _ h₂ h₃ ih => exact .loop hA (ih hp) h₂ h₃
  | block hA _ h₂ h₃ h₄ ih => exact .block hA (ih hp) h₂ h₃ h₄
  | exit hA hB hO h => exact .exit hA hB hO h
  | trap hA => exact .trap hA
  | conseq he _ hle hsub ih => exact .conseq he (ih hp) hle hsub

/-! ## The facts along the control -/

variable (D E m c) in
/-- The continuations `k` accept the exits `O₁` of the active plan and lead to the exits `Out` of the whole
one (B1.2, B1.7). -/
def KontOK (Out : Exits D) : Exits D → List (Kont Θ X) → Prop
  | O₁, [] => ExitsLe D c O₁ Out
  | O₁, .seq q :: k => ∃ O₂ o, Discharged D o ∧
      (∀ B, O₁ .normal = some B → Judge D E m c B q O₂ o) ∧ Carries D c O₁ O₂ ∧ KontOK Out O₂ k
  | O₁, .loop p :: k => ∃ O₂ o, Discharged D o ∧
      (∀ B, O₁ .normal = some B → Judge D E m c B (.loop p) O₂ o) ∧ Carries D c O₁ O₂ ∧ KontOK Out O₂ k
  | O₁, .block ℓ x :: k => ∃ O₂,
      (∀ B, O₁ .normal = some B → ∃ B', O₂ .normal = some B' ∧ Stable D c B' ∧ Entails D c B B') ∧
      (∀ B, O₁ (.transfer ℓ) = some B → ∃ B', O₂ .normal = some B' ∧ Stable D c B' ∧
        ∀ pt, D.γ B c pt → D.γ B' c ⟨bind pt.env x pt.pay, none, pt.st⟩) ∧
      (∀ ℓ' B, ℓ' ≠ ℓ → O₁ (.transfer ℓ') = some B →
        ∃ B', O₂ (.transfer ℓ') = some B' ∧ Entails D c B B') ∧ KontOK Out O₂ k
  | _, .scope _ :: _ | _, .closing _ _ _ _ _ :: _ | _, .frame _ :: _ => False

theorem KontOK.mono {Out O₁ O₂ : Exits D} {k : List (Kont Θ X)} (hle : ExitsLe D c O₁ O₂)
    (h : KontOK D E m c Out O₂ k) : KontOK D E m c Out O₁ k := by
  cases k with
  | nil => exact hle.trans h
  | cons f k =>
    cases f with
    | seq q =>
      obtain ⟨O₃, o, hd, hn, hc, hk⟩ := h
      refine ⟨O₃, o, hd, fun B hB => ?_, hle.carries.trans hc, hk⟩
      obtain ⟨B', hB', e⟩ := hle _ B hB
      exact .conseq e (hn B' hB') (.refl _) fun _ h => h
    | loop p =>
      obtain ⟨O₃, o, hd, hn, hc, hk⟩ := h
      refine ⟨O₃, o, hd, fun B hB => ?_, hle.carries.trans hc, hk⟩
      obtain ⟨B', hB', e⟩ := hle _ B hB
      exact .conseq e (hn B' hB') (.refl _) fun _ h => h
    | block ℓ x =>
      obtain ⟨O₃, hn, ht, ho, hk⟩ := h
      refine ⟨O₃, fun B hB => ?_, fun B hB => ?_, fun ℓ' B hℓ hB => ?_, hk⟩
      · obtain ⟨B', hB', e⟩ := hle _ B hB
        obtain ⟨B'', h₁, h₂, h₃⟩ := hn B' hB'
        exact ⟨B'', h₁, h₂, fun pt hp => h₃ pt (e pt hp)⟩
      · obtain ⟨B', hB', e⟩ := hle _ B hB
        obtain ⟨B'', h₁, h₂, h₃⟩ := ht B' hB'
        exact ⟨B'', h₁, h₂, fun pt hp => h₃ pt (e pt hp)⟩
      · obtain ⟨B', hB', e⟩ := hle _ B hB
        obtain ⟨B'', h₁, h₂⟩ := ho ℓ' B' hℓ hB'
        exact ⟨B'', h₁, fun pt hp => h₂ pt (e pt hp)⟩
    | scope | closing | frame => exact h.elim

variable (D E m c) in
/-- The facts of the current point hold for the control `q` in the shared state `st`, and the rest of its
evaluation is derived (B1.7): the invariant of `judge_sound`. No activation is open: a derived plan has
none. -/
def Good (Out : Exits D) (q : Ctl Θ X) (st : Shared) : Prop :=
  match q.cur with
  | .run p => ∃ A O₁ o, Judge D E m c A p O₁ o ∧ Discharged D o ∧ D.γ A c ⟨q.env, q.pay, st⟩ ∧
      KontOK D E m c Out O₁ q.kont
  | .leave w => ∃ O₁ A B, Stable D c A ∧ D.γ A c ⟨q.env, q.pay, st⟩ ∧ Entails D c A B ∧
      O₁ (.transfer w.target) = some B ∧ KontOK D E m c Out O₁ q.kont
  | .opening _ _ | .close _ _ _ => False

/-- The permitted interference keeps the invariant (B1.7: stability after every permitted
interference). -/
theorem good_rely {Out : Exits D} {q : Ctl Θ X} {st st' : Shared} (h : Good D E m c Out q st)
    (hr : D.rely c st st') : Good D E m c Out q st' := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  cases cur with
  | opening | close => exact h.elim
  | run p =>
    obtain ⟨A, O₁, o, hj, hd, hp, hk⟩ := h
    obtain ⟨A', O₂, o', e, hs, hle, hd', hj', -⟩ := hj.inv
    exact ⟨A', O₂, o', hj', hd' hd, hs _ st' (e _ hp) hr, hk.mono hle⟩
  | leave ℓ =>
    obtain ⟨O₁, A, B, hs, hp, e, hB, hk⟩ := h
    exact ⟨O₁, A, B, hs, hs _ st' hp hr, e, hB, hk⟩

/-- A local step keeps the invariant (B1.7, rows Sequence, Conditional and Repetition; B1.2 for the
transfers). -/
theorem good_tau {Out : Exits D} {q q' : Ctl Θ X} {st : Shared} (h : Good D E m c Out q st)
    (ht : tauStep q = some q') : Good D E m c Out q' st := by
  obtain ⟨-, ⟨d, p, hc, -⟩ | ⟨env', pay', cur', k', ht', rfl⟩⟩ := tauStep_iff.1 ht
  · unfold Good at h
    rw [hc] at h
    obtain ⟨_, _, _, hj, -⟩ := h
    obtain ⟨_, _, _, -, -, -, -, -, hst⟩ := hj.inv
    exact hst.elim
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  have ht : tauCur env pay cur k = some (env', pay', cur', k') := ht'
  show Good D E m c Out { phase := ph, env := env', pay := pay', cur := cur', kont := k', next := nx } st
  cases cur with
  | opening | close => exact h.elim
  | leave w =>
    obtain ⟨O₁, A, B, hs, hp, e, hB, hk⟩ := h
    cases k with
    | nil => cases ht
    | cons f k =>
      cases f with
      | seq q =>
        cases ht
        obtain ⟨O₂, o, hd, hn, hc, hk⟩ := hk
        obtain ⟨B', hB', e'⟩ := hc w.target B hB
        exact ⟨O₂, A, B', hs, hp, fun pt h => e' pt (e pt h), hB', hk⟩
      | loop p =>
        cases ht
        obtain ⟨O₂, o, hd, hn, hc, hk⟩ := hk
        obtain ⟨B', hB', e'⟩ := hc w.target B hB
        exact ⟨O₂, A, B', hs, hp, fun pt h => e' pt (e pt h), hB', hk⟩
      | block ℓ' x =>
        obtain ⟨O₂, hn, hm, ho, hk⟩ := hk
        by_cases hℓ : w.target = ℓ'
        · subst hℓ
          simp only [tauCur, ite_true, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
          obtain ⟨B', hB', hs', e'⟩ := hm B hB
          exact ⟨B', O₂, [], .skip hs' hB', (fun _ h => by cases h), e' _ (e _ hp), hk⟩
        · simp only [tauCur, hℓ, ite_false, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
          obtain ⟨B', hB', e'⟩ := ho w.target B hℓ hB
          exact ⟨O₂, A, B', hs, hp, fun pt h => e' pt (e pt h), hB', hk⟩
      | scope | closing | frame => exact hk.elim
  | run p =>
    obtain ⟨A₀, O₀, o₀, hj, hd, hp, hk⟩ := h
    obtain ⟨A, O₁, o, e, hs, hle, hd', hj', hst⟩ := hj.inv
    have hp := e _ hp
    have hk := hk.mono hle
    have hd := hd' hd
    cases p with
    | op => cases ht
    | trap => cases ht
    | edge | scope | intro | register | call | launch => exact hst.elim
    | skip =>
      cases k with
      | nil => cases ht
      | cons f k =>
        cases f with
        | seq q =>
          cases ht
          obtain ⟨O₂, o₂, hd₂, hn, hc, hk⟩ := hk
          exact ⟨A, O₂, o₂, hn A hst, hd₂, hp, hk⟩
        | loop p =>
          cases ht
          obtain ⟨O₂, o₂, hd₂, hn, hc, hk⟩ := hk
          obtain ⟨A', O₃, o₃, e', hs', hle', hd₃, hj₃, O₄, hj₄, hb, hc₄⟩ := (hn A hst).inv
          exact ⟨A', O₄, o₃, hj₄, hd₃ hd₂, e' _ hp, O₃, o₃, hd₃ hd₂,
            fun B hB => .conseq (hb B hB) hj₃ (.refl _) fun _ h => h, hc₄, hk.mono hle'⟩
        | block ℓ x =>
          cases ht
          obtain ⟨O₂, hn, -, -, hk⟩ := hk
          obtain ⟨B', hB', hs', e'⟩ := hn A hst
          exact ⟨B', O₂, [], .skip hs' hB', (fun _ h => by cases h), e' _ hp, hk⟩
        | scope | closing | frame => exact hk.elim
    | seq p q =>
      cases ht
      obtain ⟨O₂, o₁, o₂, h₁, h₂, h₃, hdd⟩ := hst
      exact ⟨A, O₂, o₁, h₁, (hdd hd).1, hp, O₁, o₂, (hdd hd).2, h₂, h₃, hk⟩
    | cond t p q =>
      obtain ⟨side, o₁, o₂, o₃, h₁, h₂, h₃, hdd⟩ := hst
      obtain ⟨hd₁, hd₂, hd₃⟩ := hdd hd
      obtain ⟨b, B, hb, hB, hpB⟩ := h₁ hd₁ _ hp
      simp only at hb
      simp only [tauCur, hb, Option.map_some] at ht
      cases ht
      cases b with
      | true => exact ⟨B, O₁, o₂, h₂ B hB, hd₂, hpB, hk⟩
      | false => exact ⟨B, O₁, o₃, h₃ B hB, hd₃, hpB, hk⟩
    | loop p =>
      cases ht
      obtain ⟨O₂, h₁, h₂, h₃⟩ := hst
      exact ⟨A, O₂, o, h₁, hd, hp, O₁, o, hd,
        fun B hB => .conseq (h₂ B hB) hj' (.refl _) fun _ h => h, h₃, hk⟩
    | block ℓ x p =>
      cases ht
      obtain ⟨O₂, h₁, h₂, h₃, h₄⟩ := hst
      exact ⟨A, O₂, o, h₁, hd, hp, O₁, h₂, h₃, h₄, hk⟩
    | exit w eo =>
      obtain ⟨-, B, hsB, hB, h₁⟩ := hst
      obtain ⟨v, hv, hn, hpB⟩ := h₁ _ hp
      cases eo with
      | none =>
        cases ht
        rw [hn rfl] at hpB
        exact ⟨O₁, B, B, hsB, hpB, .refl _, hB, hk⟩
      | some oo =>
        have ht : (oo.eval env).map (fun v => (env, some v, Cur.leave w, k)) =
          some (env', pay', cur', k') := ht
        obtain ⟨v', hw, ht⟩ := Option.map_eq_some_iff.1 ht
        cases ht
        have := (hv oo rfl).1
        simp only at this
        rw [hw] at this; subst this
        exact ⟨O₁, B, B, hsB, hpB, .refl _, hB, hk⟩

/-- A derived plan issues the requests of its operation heads only (B1.7): no form without a rule is
reached. -/
theorem good_head {P : Program Θ X} {Out : Exits D} {q : Ctl Θ X} {st : Shared}
    (h : Good D E m c Out q st) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hc : q.cur ≠ .run .skip) : ∃ hd x a f, q.cur = .run (.op hd x a f) := by
  unfold Good at h
  rcases request_user hu hr with ⟨hd, x, a, f, h', -⟩ | ⟨-, h', -⟩ | ⟨_, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, h', -⟩ | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, _, h', -⟩ | ⟨-, h', -⟩
  · exact ⟨hd, x, a, f, h'⟩
  · exact absurd h' hc
  iterate 3 rw [h'] at h; exact h.elim
  · rw [h'] at h
    obtain ⟨_, _, _, hj, -⟩ := h
    obtain ⟨_, _, _, -, -, -, -, -, hst⟩ := hj.inv
    exact hst.elim
  · exact absurd h' hc
  · rw [h'] at h
    obtain ⟨_, _, _, hj, -⟩ := h
    obtain ⟨_, _, _, -, -, -, -, -, hst⟩ := hj.inv
    exact hst.elim
  · exact absurd h' hc

/-- A derived plan has no open invocation, since a call has no rule here: its control is at the end of none (B4.6.1), and it is complete only where the C7 of a created context comes (B7.11). -/
theorem good_running {Out : Exits D} {q : Ctl Θ X} {st : Shared} (h : Good D E m c Out q st)
    (hc : q.cur = .run .skip → q.Ending) (hn : ¬ (q.phase = .body ∧ q.cur = .run .skip ∧ q.kont = [])) : q.cur ≠ .run .skip := by
  intro h'
  obtain ⟨I, k, hk⟩ := (hc h').resolve_right fun h => hn ⟨h.1, h', h.2⟩
  unfold Good at h; rw [h'] at h
  obtain ⟨_, _, _, -, -, -, h⟩ := h
  rw [hk] at h; exact h.elim

/-- What the invariant gives at an operation head (B1.7): its request is formed and legal in the current
state, before any observation. -/
theorem good_request {Out : Exits D} {q : Ctl Θ X} {st : Shared} (h : Good D E m c Out q st)
    {hd : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} (hc : q.cur = .run (.op hd x alt fail)) :
    ∃ r, hd.request q.env = some r ∧ (reqIface E).Legal c r st := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  simp only at hc; subst hc
  obtain ⟨A₀, O₀, o₀, hj, hdis, hp, -⟩ := h
  obtain ⟨A, O₁, o, e, -, -, hd', -, hst⟩ := hj.inv
  have hp := e _ hp
  rcases hst with ⟨-, post, o₁, o₂, h₁, -, -, hdd⟩ | ⟨z, args, J, post, G, o₁, o₂, o₃, rfl, -, h₁, -, -, -, hdd⟩
  · obtain ⟨d, hr, hl, -⟩ := h₁ (hdd (hd' hdis)).1 _ hp
    exact ⟨_, hr, hl⟩
  · have hx := h₁ (hdd (hd' hdis)).1
    obtain ⟨vs, B, hv, hB, hpB⟩ := hx.entry _ hp
    exact ⟨.ext z vs, by simp only at hv; simp [Head.request, hv], hx.legal _ _ _ _ hB hpB⟩

theorem evalAll_lit (env : Env) (vs : List LVal) : evalAll env (vs.map .lit) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [evalAll, ih, Opd.eval]

/-- A successful transition of the acting context keeps the invariant and satisfies the duty of its
position (B1.7: the transfer condition, for every admissible observation). The label of the edge
taken is in the domain of the exits. -/
theorem good_op {P : Program Θ X} {Out : Exits D} {q : Ctl Θ X} {st : Shared}
    (h : Good D E m c Out q st) {hd : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X}
    (hu : q.phase.User) (hc : q.cur = .run (.op hd x alt fail)) {r : Req Θ X}
    (hr : hd.request q.env = some r) :
    (∀ o out, (reqIface E).Adm m c r st o → OutRel E c r st o out →
      (∀ y vs, r = .ext y vs → D.Duty c y vs st out) ∧
      (out.retire = false → Good D E m c Out (resume P q out.w) out.st)) ∧
    ∀ y vs lbls st', r = .ext y vs → E.FailTo c y vs st lbls st' →
      Good D E m c Out (resumeFail q) st' := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hc hr hu; subst hc
  obtain ⟨A₀, O₀, o₀, hj, hdis, hp, hk⟩ := h
  obtain ⟨A, O₁, o, e, -, hle, hd', -, hst⟩ := hj.inv
  have hp := e _ hp
  have hk := hk.mono hle
  have hdis := hd' hdis
  have hres : ∀ e' res, resume P ⟨ph, env, pay, .run (.op hd x alt fail), k, nx⟩ (.done e' res) =
      ⟨ph, bind env x res, pay, .run (match e' with | .normal => .skip | .casFailure => alt), k, nx⟩ := by
    intro e' res
    cases ph <;> first | exact hu.elim | rfl
  rcases hst with ⟨-, post, o₁, o₂, h₁, h₂, h₃, hdd⟩ |
    ⟨z, args, J, post, G, o₁, o₂, o₃, rfl, hJ, h₁, h₂, h₃, h₄, hdd⟩
  · obtain ⟨hd₁, hd₂⟩ := hdd hdis
    obtain ⟨d, hr', hl, ht⟩ := h₁ hd₁ _ hp
    simp only at hr'
    rw [hr] at hr'; cases hr'
    refine ⟨fun ob out ho hout => ⟨fun _ _ h => (by cases h), fun _ => ?_⟩, fun _ _ _ _ h => by cases h⟩
    obtain ⟨res, hs, hw, -⟩ := hout
    obtain ⟨B, hB, hpB⟩ := ht ob res out.st ho hs
    rw [hw, hres]
    cases hres1 : res.1 with
    | normal =>
      rw [hres1] at hB
      obtain ⟨hsB, hO⟩ := h₂ B hB
      exact ⟨B, O₁, [], .skip hsB hO, (fun _ h => by cases h), hpB, hk⟩
    | casFailure =>
      rw [hres1] at hB
      exact ⟨B, O₁, o₂, h₃ B hB, hd₂, hpB, hk⟩
  · obtain ⟨hd₁, hd₂, hd₃⟩ := hdd hdis
    have hx := h₁ hd₁
    obtain ⟨vs, B, hv, hB, hpB⟩ := hx.entry _ hp
    have hr' : r = .ext z vs := by
      simp only at hv; simp only [Head.request, hv, Option.map_some, Option.some.injEq] at hr
      exact hr.symm
    subst hr'
    refine ⟨fun ob out ho hout => ?_, fun y vs' lbls st' h hf => ?_⟩
    · obtain ⟨hduty, hph⟩ := hx.success z vs B _ ob out hB hpB ho hout
      refine ⟨fun y vs' h => by cases h; exact hduty, fun hret => ?_⟩
      have hph := hph hret
      cases hw : out.w with
      | done e' res =>
        rw [hw] at hph
        obtain ⟨B', hB', hpB'⟩ := hph
        rw [hres]
        cases e' with
        | normal =>
          obtain ⟨hsB, hO⟩ := h₂ B' hB'
          exact ⟨B', O₁, [], .skip hsB hO, (fun _ h => by cases h), hpB', hk⟩
        | casFailure => exact ⟨B', O₁, o₂, h₃ B' hB', hd₂, hpB', hk⟩
      | more r' =>
        rw [hw] at hph
        cases r' with
        | core d => exact hph.elim
        | ext y vs' =>
          obtain ⟨B', hB', hpB'⟩ := hph
          refine ⟨B', O₁, o₁ ++ (o₂ ++ o₃), .ext (hJ y vs' B' hB') hJ (fun hd => ?_) h₂ h₃ h₄,
            by simp only [discharged_append]; exact ⟨hd₁, hd₂, hd₃⟩, hpB', hk⟩
          have hx' := h₁ hd
          exact ⟨fun pt hpt => ⟨vs', B', evalAll_lit _ _, hB', hpt⟩, hx'.legal, hx'.success, hx'.failure⟩
    · cases h
      obtain ⟨B', hB', hpB'⟩ := hx.failure z vs B _ lbls st' hB hpB hf
      exact ⟨B', O₁, o₃, h₄ B' hB', hd₃, hpB', hk⟩

/-- The state after a success is the declared effect for the actual observation (B1.1.6). -/
theorem succ_effect {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hs : Succ c d st o w st') : Enabled d st ∧ ¬ Fails c d st ∧ w = result st.S d o ∧
      st' = effect c d o st := by
  obtain ⟨hsh, -, hk, hV, hL, rfl⟩ := hs
  obtain ⟨-, he, hf, hS⟩ := kout_ok hsh hk
  refine ⟨he, hf, rfl, ?_⟩
  obtain ⟨S', V', L'⟩ := st'
  simp only at hS hV hL
  rw [hS, hV, hL]; rfl

/-- The premise `CoreOK`, read on observations (B1.7): for every admissible observation of the request when
it is enabled, the edge, the result and the effect that this observation determines lead to a fact
of the exits. For a CAS, the branch and the bound value come from the same observation; for a request
without observation there is one case; for C8, the condition concerns the states where the target
has terminated, and the legality concerns the others as well. -/
theorem coreOK_iff {A : D.Fact} {h : Head Θ X} {x : Option Nat} {post : Edge → Option D.Fact} :
    CoreOK D m c A h x post ↔ ∀ pt, D.γ A c pt → ∃ d, h.request pt.env = some (.core d) ∧
      Legal c d pt.st ∧ ∀ o, Adm m d pt.st o → Enabled d pt.st → ∃ B, post (result pt.st.S d o).1 = some B ∧
        D.γ B c ⟨bind pt.env x (result pt.st.S d o).2, pt.pay, effect c d o pt.st⟩ := by
  refine forall_congr' fun pt => imp_congr_right fun _ => exists_congr fun d => and_congr_right
    fun hr => and_congr_right fun hl => ⟨fun h o ho he => ?_, fun h o w st' ho hs => ?_⟩
  · exact h o (result pt.st.S d o) (effect c d o pt.st) ho
      ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 (head_not_fails hr c pt.st) _).2 rfl, rfl, rfl, rfl⟩
  · obtain ⟨he, -, rfl, rfl⟩ := succ_effect hs
    exact h o ho he

/-! ## Local correctness -/

variable (D E m c) in
/-- The prefixes of context `c` (B1.7; B1.3 for the waits): its own transitions, interleaved with permitted
interference on the shared components, which keeps its control. A wait is the absence of own
transitions: it is no element of the prefix. A stop has no successor configuration. -/
inductive LocalRun (P : Program Θ X) (σ₀ : Config (Ctl Θ X)) : Config (Ctl Θ X) → Prop where
  | refl : LocalRun P σ₀ σ₀
  | own {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} : LocalRun P σ₀ σ →
      Step P E m σ a (.running σ') → a.ctx = c → LocalRun P σ₀ σ'
  | env {σ σ' : Config (Ctl Θ X)} : LocalRun P σ₀ σ → σ'.Q c = σ.Q c → D.rely c σ.st σ'.st →
      ControlLive σ' → LocalRun P σ₀ σ'

variable (D E m c) in
/-- The premises of `judge_sound` at the start of a plan: a derivation whose obligations are discharged, and a
live user control about to evaluate the plan at a point of the interpretation of its fact. -/
structure Entry (A : D.Fact) (p : Plan Θ X) (Out : Exits D) (σ₀ : Config (Ctl Θ X)) : Prop where
  derived : ∃ O, Judge D E m c A p Out O ∧ Discharged D O
  live : ControlLive σ₀
  control : ∃ q₀, σ₀.Q c = some q₀ ∧ q₀.phase.User ∧ q₀.cur = .run p ∧ q₀.kont = [] ∧
    D.γ A c ⟨q₀.env, q₀.pay, σ₀.st⟩

/-- The invariant of `judge_sound` along the prefixes of context `c`. After the epilogue of the entry, or the delivery of its status
(B5.9.1), the control is the boot control again, of which the plan says nothing. -/
theorem localRun_good {P : Program Θ X} (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ₀ σ : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀)
    (hr : LocalRun D E m c P σ₀ σ) : ControlLive σ ∧ ∀ q, σ.Q c = some q →
      (q.phase.User ∧ Good D E m c Out q σ.st) ∨ q.phase = .returned ∨ q.phase = .completed ∨ (q.phase = .delivered ∧ P.status ≠ none) := by
  induction hr with
  | refl =>
    obtain ⟨⟨O, hj, hd⟩, hl, q₀, hq₀, hu, hc, hk, hp⟩ := h₀
    refine ⟨hl, fun q hq => .inl ?_⟩
    rw [hq₀] at hq; cases hq
    refine ⟨hu, ?_⟩
    unfold Good; rw [hc]
    exact ⟨A, Out, O, hj, hd, hp, by rw [hk]; exact .refl _⟩
  | env _ hq hrel hl ih =>
    refine ⟨hl, fun q hq' => ?_⟩
    rw [hq] at hq'
    rcases ih.2 q hq' with ⟨hu, hg⟩ | h
    · exact .inl ⟨hu, good_rely hg hrel⟩
    · exact .inr h
  | @own σ₁ σ₂ a _ hst hctx ih =>
    obtain ⟨hl, ih⟩ := ih
    refine ⟨controlLive_step hE hl hst, fun q' hq' => ?_⟩
    cases hst with
    | @tau d q q₁ hq ht =>
      cases hctx
      simp only [Act.ctx] at hq hq' ih ⊢
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this
      rcases ih q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
      · exact .inl ⟨by rw [tauStep_phase ht]; exact hu, good_tau hg ht⟩
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
    | @complete q hq _ =>
      cases hctx
      simp only [Act.ctx] at hq'
      have : q' = { q with phase := .completed } := by
        simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this; exact .inr (.inr (.inl rfl))
    | @failed d q x args lbls st' hq hr hf =>
      cases hctx
      simp only [Act.ctx] at hq hq' ih ⊢
      have : q' = resumeFail q := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this
      rcases ih q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
      · rcases request_position hr with ⟨n, hn, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, hc, -⟩
        · rw [hn] at hu; exact hu.elim
        · cases h
        · cases h
        · obtain ⟨hd, x', alt, fail, hc⟩ := good_head hg hu hr (good_running hg hc fun ⟨h₁, h₂, h₃⟩ => by
            obtain ⟨ph, env, pay, cur, k⟩ := q
            simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr)
          have hr' : hd.request q.env = some (.ext x args) := by
            obtain ⟨ph, env, pay, cur, k⟩ := q
            simp only at hc; subst hc
            cases ph <;> first | exact hu.elim | exact hr
          exact .inl ⟨by rw [(resume_phase (P := P) hu (by rw [hc]; simp) (.more (.ext x args))).2]; exact hu,
            (good_op (P := P) hg hu hc hr').2 _ _ _ _ rfl hf⟩
      · simp [request, h] at hr
      · simp [request, h] at hr
      · rcases request_position hr with ⟨n, hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, -, h'⟩ | ⟨hu, -⟩
        · rw [hn] at h; cases h
        · rw [hn] at h; cases h
        · cases h'
        · rw [h] at hu; exact hu.elim
    | @op d q r o out hq hr ho hout =>
      cases hctx
      have hself : out.retire = false ∧ q' = resume P q out.w := by
        have h' := (next_self hE hl hq hr hout (st := out.st)).symm.trans hq'
        cases hrt : out.retire with
        | false => rw [hrt] at h'; exact ⟨rfl, (Option.some.inj h').symm⟩
        | true => rw [hrt] at h'; cases h'
      obtain ⟨hnr, rfl⟩ := hself
      rcases ih q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
      · rcases request_position hr with ⟨n, hn, -⟩ | ⟨hpe, hc, hk, rfl⟩ | ⟨hn, -⟩ |
          ⟨-, hc, -⟩
        · rw [hn] at hu; exact hu.elim
        · obtain ⟨res, -, hw, -⟩ := hout
          cases hs : P.status with
          | none => exact .inr (.inl (by rw [hw]; simp [resume, resumeDone, hpe, hc, hk, hs]))
          | some t => exact .inr (.inr (.inr ⟨by rw [hw]; simp [resume, resumeDone, hpe, hc, hk, hs], nofun⟩))
        · rw [hn] at hu; exact hu.elim
        · obtain ⟨hd, x', alt, fail, hc⟩ := good_head hg hu hr (good_running hg hc fun ⟨h₁, h₂, h₃⟩ => by
            have : r = .core .finish := by
              obtain ⟨ph, env, pay, cur, k⟩ := q
              simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; rfl
            subst this
            obtain ⟨-, -, -, -, -, hrt⟩ := hout
            rw [hrt] at hnr; cases hnr)
          have hr' : hd.request q.env = some r := by
            obtain ⟨ph, env, pay, cur, k⟩ := q
            simp only at hc; subst hc
            cases ph <;> first | exact hu.elim | exact hr
          exact .inl ⟨by rw [(resume_phase hu (by rw [hc]; simp) out.w).1]; exact hu,
            ((good_op hg hu hc hr').1 o out ho hout).2 hnr⟩
      · simp [request, h] at hr
      · simp [request, h] at hr
      · rcases request_position hr with ⟨n, hn, -⟩ | ⟨hn, -⟩ | ⟨-, hc, -, rfl⟩ | ⟨hu, -⟩
        · rw [hn] at h; cases h
        · rw [hn] at h; cases h
        · obtain ⟨res, -, hw, -⟩ := hout
          exact .inr (.inl (by rw [hw]; simp [resume, resumeDone, h, hc]))
        · rw [h] at hu; exact hu.elim

/-- What `judge_sound` establishes for a control `q` of context `c` that evaluates a derived plan (B1.7). -/
structure Secured (D : FactDom Θ X) (E : Ext Θ X) (P : Program Θ X) (c : Nat) (Out : Exits D)
    (σ : Config (Ctl Θ X)) (q : Ctl Θ X) : Prop where
  /-- An operation head forms its request. -/
  formed : ∀ h x alt fail, q.cur = .run (.op h x alt fail) → ∃ r, request P q = some r ∧
    (reqIface E).Legal c r σ.st
  /-- No illegal request is pending, unless it is that of the epilogue of the entry, which the boot
  control issues after the plan, or the C7 of a created context after its plan (B7.11). -/
  noReject : Pending P E σ c .reject → (q.phase = .entry ∨ q.phase = .body) ∧ q.cur = .run .skip ∧ q.kont = []
  /-- The control is not stuck on a local head: without a local step it is at an operation, at a stop,
  or at an exit of the whole plan. -/
  local_ : tauStep q = none → (∃ h x alt fail, q.cur = .run (.op h x alt fail)) ∨ q.cur = .run .trap ∨
    (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w))
  /-- The normal exit has a fact, which holds. -/
  normal : q.cur = .run .skip → q.kont = [] →
    ∃ B, Out .normal = some B ∧ D.γ B c ⟨q.env, q.pay, σ.st⟩
  /-- Each transfer that leaves the plan has a fact, which holds with its payload. -/
  transfer : ∀ w, q.cur = .leave w → q.kont = [] →
    ∃ B, Out (.transfer w.target) = some B ∧ D.γ B c ⟨q.env, q.pay, σ.st⟩

theorem good_secured {P : Program Θ X} {Out : Exits D} {σ : Config (Ctl Θ X)} {q : Ctl Θ X}
    (hq : σ.Q c = some q) (hu : q.phase.User) (hg : Good D E m c Out q σ.st) :
    Secured D E P c Out σ q := by
  have hreq : ∀ {h x alt fail}, q.cur = .run (.op h x alt fail) →
      request P q = h.request q.env := by
    intro h x alt fail hc
    obtain ⟨ph, env, pay, cur, k⟩ := q
    simp only at hc; subst hc
    cases ph <;> first | exact hu.elim | rfl
  have hform : ∀ h x alt fail, q.cur = .run (.op h x alt fail) → ∃ r, request P q = some r ∧
      (reqIface E).Legal c r σ.st := fun h x alt fail hc => by
    rw [hreq hc]; exact good_request hg hc
  refine ⟨hform, ?_, fun ht => ?_, fun hc hk => ?_, fun ℓ hc hk => ?_⟩
  · rintro ⟨q', r, hq', hr, hrej⟩
    rw [hq] at hq'; cases hq'
    rcases request_position hr with ⟨n, hn, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨hn, -⟩ | ⟨-, hc, -⟩
    · rw [hn] at hu; exact hu.elim
    · exact ⟨.inl h₁, h₂, h₃⟩
    · rw [hn] at hu; exact hu.elim
    · refine Classical.byContradiction fun hx => ?_
      obtain ⟨hd, x, alt, fail, hc⟩ := good_head hg hu hr (good_running hg hc fun h => hx ⟨.inr h.1, h.2⟩)
      obtain ⟨r', hr', hl⟩ := hform _ _ _ _ hc
      rw [hr] at hr'; cases hr'; exact absurd hl hrej
  · obtain ⟨ph, env, pay, cur, k⟩ := q
    have ht : tauCur env pay cur k = none := tauCur_none hu ht
    cases cur with
    | opening | close => exact hg.elim
    | leave ℓ =>
      cases k with
      | nil => exact .inr (.inr ⟨rfl, .inr ⟨ℓ, rfl⟩⟩)
      | cons f k =>
        cases f with
        | seq q => cases ht
        | loop p => cases ht
        | block ℓ' x =>
          by_cases hℓ : ℓ.target = ℓ' <;> simp [tauCur, hℓ] at ht
        | scope | closing | frame =>
          obtain ⟨_, _, _, _, _, _, _, hk⟩ := hg
          exact hk.elim
    | run p =>
      cases p with
      | op h x alt fail => exact .inl ⟨h, x, alt, fail, rfl⟩
      | trap => exact .inr (.inl rfl)
      | edge | scope | intro | register | call | launch =>
        obtain ⟨_, _, _, hj, -⟩ := hg
        obtain ⟨_, _, _, -, -, -, -, -, hst⟩ := hj.inv
        exact hst.elim
      | skip =>
        cases k with
        | nil => exact .inr (.inr ⟨rfl, .inl rfl⟩)
        | cons f k =>
          cases f with
          | scope | closing | frame =>
            obtain ⟨_, _, _, _, _, _, hk⟩ := hg
            exact hk.elim
          | _ => cases ht
      | seq p q => cases ht
      | loop p => cases ht
      | block ℓ x p => cases ht
      | cond t p q =>
        obtain ⟨A₀, O₀, o₀, hj, hd, hp, -⟩ := hg
        obtain ⟨A, O₁, o, e, -, -, hd', -, side, o₁, o₂, o₃, h₁, -, -, hdd⟩ := hj.inv
        obtain ⟨b, B, hb, -⟩ := h₁ (hdd (hd' hd)).1 _ (e _ hp)
        simp only at hb
        simp [tauCur, hb] at ht
      | exit ℓ eo =>
        obtain ⟨A₀, O₀, o₀, hj, hd, hp, -⟩ := hg
        obtain ⟨A, O₁, o, e, -, -, -, -, -, B, -, -, h₁⟩ := hj.inv
        obtain ⟨v, hv, -⟩ := h₁ _ (e _ hp)
        cases eo with
        | none => cases ht
        | some oo =>
          obtain ⟨h₁, h₂⟩ := hv oo rfl
          simp only at h₁
          have ht : (oo.eval env).map (fun v => (env, some v, (Cur.leave ℓ : Cur Θ X), k)) = none := ht
          rw [h₁] at ht
          cases v with
          | none => exact absurd rfl h₂
          | some v => cases ht
  · obtain ⟨ph, env, pay, cur, k⟩ := q
    simp only at hc hk; subst hc; subst hk
    obtain ⟨A₀, O₀, o₀, hj, -, hp, hk⟩ := hg
    obtain ⟨A, O₁, o, e, -, hle, -, -, hst⟩ := hj.inv
    obtain ⟨B, hB, e'⟩ := (hle.trans hk) .normal A hst
    exact ⟨B, hB, e' _ (e _ hp)⟩
  · obtain ⟨ph, env, pay, cur, k⟩ := q
    simp only at hc hk; subst hc; subst hk
    obtain ⟨O₁, A, B, -, hp, e, hB, hk⟩ := hg
    obtain ⟨B', hB', e'⟩ := hk (.transfer ℓ.target) B hB
    exact ⟨B', hB', e' _ (e _ hp)⟩

/-- B1.7: from a derivation whose obligations are discharged, on every prefix of context `c`, the
facts of the current point apply, every request at the head of its control is formed and legal, no
`PendingReject` is reached, and each exit taken is in the domain of `Out` with its fact. The
premises are those of the rules at each point; none assumes the legality of a reached request. -/
theorem judge_sound {P : Program Θ X} (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ₀ σ : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀)
    (hr : LocalRun D E m c P σ₀ σ) {q : Ctl Θ X} (hq : σ.Q c = some q) (hu : q.phase.User) :
    Secured D E P c Out σ q := by
  rcases (localRun_good hE h₀ hr).2 q hq with ⟨-, hg⟩ | h | h | ⟨h, -⟩
  · exact good_secured hq hu hg
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim

/-- With the epilogue of the entry (B1.6, B1.7): when the fact of the normal exit makes the request
of the epilogue legal, no `PendingReject` of context `c` is reached at all. For a created context, this fact makes its C7 legal (B7.11). The program declares no status: for one with a status, see
`accepted_run`. -/
theorem judge_no_reject {P : Program Θ X} (hst : P.status = none) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ₀ σ : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀)
    (hx : ∀ B, Out .normal = some B → ∀ pt, D.γ B c pt → Legal c (.bootExit : Demand Θ) pt.st)
    (hy : ∀ q, σ.Q c = some q → q.phase = .body → ∀ B, Out .normal = some B → ∀ pt, D.γ B c pt → Legal c (.finish : Demand Θ) pt.st)
    (hr : LocalRun D E m c P σ₀ σ) : ¬ Pending P E σ c .reject := by
  intro hp
  obtain ⟨q, r, hq, hreq, hrej⟩ := id hp
  rcases (localRun_good hE h₀ hr).2 q hq with ⟨hu, hg⟩ | h | h | ⟨-, h⟩
  · have hs := good_secured (P := P) hq hu hg
    obtain ⟨h₁, h₂, h₃⟩ := hs.noReject hp
    obtain ⟨B, hB, hpt⟩ := hs.normal h₂ h₃
    rcases h₁ with h₁ | h₁
    · have : r = .core .bootExit := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
        cases hreq; rw [epilogue_none hst]
      subst this
      exact hrej (hx B hB _ hpt)
    · have hy := hy q hq h₁ B hB _ hpt
      have : r = .core .finish := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
        cases hreq; rfl
      subst this
      exact hrej hy
  · simp [request, h] at hreq
  · simp [request, h] at hreq
  · exact absurd hst h

/-- Row "Calls, actions and creation" (B1.7): each successful phase of a compound form satisfies
the obligation of its position, on every prefix. -/
theorem judge_duty {P : Program Θ X} (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ₀ σ : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀)
    (hr : LocalRun D E m c P σ₀ σ) {q : Ctl Θ X} (hq : σ.Q c = some q) {y : X} {vs : List LVal}
    (hreq : request P q = some (.ext y vs)) {o : Obs} {out : ControlFlow.Out Θ X}
    (ho : E.Adm m c y vs σ.st o) (hs : E.Succ c y vs σ.st o out) : D.Duty c y vs σ.st out := by
  rcases request_position hreq with ⟨n, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ |
    ⟨hu, hc, -⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · rcases (localRun_good hE h₀ hr).2 q hq with ⟨-, hg⟩ | h | h | ⟨h, -⟩
    · obtain ⟨hd, x, alt, fail, hc⟩ := good_head hg hu hreq (good_running hg hc fun ⟨h₁, h₂, h₃⟩ => by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hreq)
      have hr' : hd.request q.env = some (.ext y vs) := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at hc; subst hc
        cases ph <;> first | exact hu.elim | exact hreq
      exact ((good_op (P := P) hg hu hc hr').1 o out ho hs).1 y vs rfl
    · rw [h] at hu; exact hu.elim
    · rw [h] at hu; exact hu.elim
    · rw [h] at hu; exact hu.elim

/-- A wait (B1.3, B1.7): under permitted interference a waiting request is kept with its
operands, stays legal, and is classified again on the new state. -/
theorem judge_wait {P : Program Θ X} (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ₀ σ σ' : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀)
    (hr : LocalRun D E m c P σ₀ σ) {q : Ctl Θ X} {r : Req Θ X} (hq : σ.Q c = some q)
    (hreq : request P q = some r) (hu : q.phase.User) (hc : q.cur ≠ .run .skip)
    (hq' : σ'.Q c = σ.Q c) (hrel : D.rely c σ.st σ'.st) (hl : ControlLive σ') :
    σ'.Q c = some q ∧ request P q = some r ∧ (reqIface E).Legal c r σ'.st ∧
      ∃ k, k ≠ .reject ∧ (reqIface E).HasClass c r σ'.st k := by
  have hs := judge_sound hE h₀ (.env hr hq' hrel hl) (hq'.trans hq) hu
  have hleg : (reqIface E).Legal c r σ'.st := Classical.byContradiction fun hn =>
    hc (hs.noReject ⟨q, r, hq'.trans hq, hreq, hn⟩).2.1
  obtain ⟨k, hk, -⟩ := (reqIface E).class_unique c r σ'.st
  refine ⟨hq'.trans hq, hreq, hleg, k, ?_, hk⟩
  rintro rfl; exact hk hleg

/-! ## Local correctness on the executions of a program -/

/-- No transition of a context puts its control in the body of a created context (B1.6; B7.5): its creation does. -/
theorem step_body {P : Program Θ X} (hE : E.Lawful m) {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} (hl : ControlLive σ) (h : Step P E m σ a (.running σ')) {q' : Ctl Θ X} (hq' : σ'.Q a.ctx = some q') (hb : q'.phase = .body) :
    ∃ q, σ.Q a.ctx = some q ∧ q.phase = .body := by
  cases h with
  | @tau d q q₁ hq ht =>
    have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
    subst this
    exact ⟨q, hq, (tauStep_phase ht).symm.trans hb⟩
  | @complete q hq _ =>
    have : q' = { q with phase := .completed } := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
    subst this; cases hb
  | @failed d q x args lbls st' hq hr hf =>
    have : q' = resumeFail q := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
    subst this
    exact ⟨q, hq, resumeFail_body hb⟩
  | @op d q r o out hq hr ho hout =>
    have h' := (next_self hE hl hq hr hout (st := out.st)).symm.trans hq'
    split at h'
    · cases h'
    · cases Option.some.inj h'
      exact ⟨q, hq, resume_body _ hb⟩

/-- A context that is not in the body of a created context at the start never is (B1.6; B7.5). -/
theorem localRun_body {P : Program Θ X} (hE : E.Lawful m) {σ₀ σ : Config (Ctl Θ X)} (hl₀ : ControlLive σ₀) (hr : LocalRun D E m c P σ₀ σ)
    {q : Ctl Θ X} (hq : σ.Q c = some q) (hb : q.phase = .body) : ∃ q₀, σ₀.Q c = some q₀ ∧ q₀.phase = .body := by
  have key : ControlLive σ ∧ ∀ q, σ.Q c = some q → q.phase = .body → ∃ q₀, σ₀.Q c = some q₀ ∧ q₀.phase = .body := by
    clear hq hb
    induction hr with
    | refl => exact ⟨hl₀, fun q hq hb => ⟨q, hq, hb⟩⟩
    | env _ hq _ hl ih => exact ⟨hl, fun q h => ih.2 q (hq ▸ h)⟩
    | own _ hst hctx ih =>
      subst hctx
      refine ⟨controlLive_step hE ih.1 hst, fun q' hq' hb => ?_⟩
      obtain ⟨q, hq, hb⟩ := step_body hE ih.1 hst hq' hb
      exact ih.2 q hq hb
  exact key.2 q hq hb

/-- The same along the transitions of this context alone. -/
theorem run_body {P : Program Θ X} (hE : E.Lawful m) {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} (hr : Run (Step P E m) s h s') (hown : ∀ x ∈ h, x.2.ctx = c) :
    ∀ {σ₀ σ : Config (Ctl Θ X)}, s = .running σ₀ → s' = .running σ → ControlLive σ₀ → ∀ {q : Ctl Θ X}, σ.Q c = some q → q.phase = .body → ∃ q₀, σ₀.Q c = some q₀ ∧ q₀.phase = .body := by
  induction hr with
  | nil => rintro _ _ rfl h; cases h; exact fun _ q hq hb => ⟨q, hq, hb⟩
  | @cons σ₁ a s₁ s₂ h hst hr ih =>
    rintro _ σ h rfl hl; cases h
    intro q hq hb
    cases s₁ with
    | stopped => cases hr.stopped.2
    | running σ₂ =>
      obtain ⟨q₁, hq₁, hb₁⟩ := ih (fun x hx => hown x (.tail _ hx)) rfl rfl (controlLive_step hE hl hst) hq hb
      have hc : a.ctx = c := hown _ (.head _)
      subst hc
      exact step_body hE hl hst hq₁ hb₁

variable (D c) in
/-- The other contexts respect the rely of `c` along a history that ends in `s` (B1.7; `B1-R06`). It is a premise on
the transitions of the others; B7 owes the guarantees that establish it. A history in which `c` acts
alone satisfies it. -/
def Respects : List (Config (Ctl Θ X) × Act Θ X) → RunState (Ctl Θ X) → Prop
  | [], _ => True
  | [(σ, a)], s => a.ctx ≠ c → ∀ σ', s = .running σ' → D.rely c σ.st σ'.st
  | (σ, a) :: (σ', a') :: h, s => (a.ctx ≠ c → D.rely c σ.st σ'.st) ∧ Respects ((σ', a') :: h) s

theorem run_local {P : Program Θ X} (hE : E.Lawful m) {σ₀ σ : Config (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) s h s') (hs : s = .running σ) (hloc : LocalRun D E m c P σ₀ σ)
    (hl : ControlLive σ) (hreg : lifeOf σ.st.S c ≠ none) (hR : Respects D c h s') :
    ∀ σ', s' = .running σ' → LocalRun D E m c P σ₀ σ' := by
  induction hr generalizing σ with
  | nil => intro σ' h'; subst hs; cases h'; exact hloc
  | @cons σ₁ a s₁ s₂ h hst hr ih =>
    cases hs
    intro σ' h'
    cases s₁ with
    | stopped σ₂ =>
      obtain ⟨-, rfl⟩ := hr.stopped
      cases h'
    | running σ₂ =>
      have hrel : (a.ctx ≠ c → D.rely c σ₁.st σ₂.st) ∧ Respects D c h s₂ := by
        cases hr with
        | nil => exact ⟨fun hc => hR hc _ rfl, trivial⟩
        | cons _ _ => exact hR
      have hl₂ := controlLive_step hE hl hst
      refine ih rfl ?_ hl₂ (step_registered hE hst hreg) hrel.2 σ' h'
      by_cases hc : a.ctx = c
      · exact .own hloc hst hc
      · exact .env hloc (step_keeps hE hst hc hreg) (hrel.1 hc) hl₂

theorem Entry.registered {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {σ₀ : Config (Ctl Θ X)}
    (h : Entry D E m c A p Out σ₀) : lifeOf σ₀.st.S c ≠ none := by
  obtain ⟨-, hl, q₀, hq, -⟩ := h
  rw [live_iff_life.1 ((hl c).1 (by rw [hq]; simp))]; simp

/-- On every finite prefix of an execution of the program in which the other contexts respect the
rely (B1.7). -/
theorem judge_run {P : Program Θ X} (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Exits D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Entry D E m c A p Out σ₀)
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ₀) h (.running σ))
    (hR : Respects D c h (.running σ)) {q : Ctl Θ X} (hq : σ.Q c = some q) (hu : q.phase.User) :
    Secured D E P c Out σ q :=
  judge_sound hE h₀ (run_local hE hr rfl .refl h₀.live h₀.registered hR _ rfl) hq hu

/-- Inside a divergent execution (B1.7, row Repetition): the conclusion holds at each of its
configurations, without any termination or fairness. -/
theorem judge_diverges {P : Program Θ X} (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X}
    {Out : Exits D} {σ : Nat → Config (Ctl Θ X)} {a : Nat → Act Θ X}
    (hd : (sem P E m).Diverges σ a) (h₀ : Entry D E m c A p Out (σ 0))
    (hR : ∀ n, (a n).ctx ≠ c → D.rely c (σ n).st (σ (n + 1)).st) (n : Nat) {q : Ctl Θ X}
    (hq : (σ n).Q c = some q) (hu : q.phase.User) : Secured D E P c Out (σ n) q := by
  have key : ∀ n, LocalRun D E m c P (σ 0) (σ n) ∧ ControlLive (σ n) ∧
      lifeOf (σ n).st.S c ≠ none := by
    intro n
    induction n with
    | zero => exact ⟨.refl, h₀.live, h₀.registered⟩
    | succ n ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      have hl := controlLive_step hE h₂ (hd n)
      refine ⟨?_, hl, step_registered hE (hd n) h₃⟩
      by_cases hc : (a n).ctx = c
      · exact .own h₁ (hd n) hc
      · exact .env h₁ (step_keeps hE (hd n) hc h₃) (hR n hc) hl
  exact judge_sound hE h₀ (key n).1 hq hu

/-- Non-derivability (B1.7): in any fact domain, if the interpretation of `A` contains a point where
the request of the operation is not formed or is illegal, no derivation from `A` has its obligations
discharged. The inversion excludes every other last rule. The fact may be anything: the condition is
on its interpretation, which contains the illegal configurations. -/
theorem not_derivable {A : D.Fact} {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X}
    {Out : Exits D} {O : List D.Ob} {pt : Point} (hp : D.γ A c pt)
    (hbad : ∀ r, h.request pt.env = some r → ¬ (reqIface E).Legal c r pt.st)
    (hj : Judge D E m c A (.op h x alt fail) Out O) : ¬ Discharged D O := by
  intro hd
  have hg : Good D E m c Out
      { phase := .body, env := pt.env, pay := pt.pay, cur := .run (.op h x alt fail) } pt.st :=
    ⟨A, Out, O, hj, hd, hp, .refl _⟩
  obtain ⟨r, hr, hl⟩ := good_request hg rfl
  exact hbad r hr hl

end

/-! ## The third judgment -/

section
variable (D : FactDom Θ X) (E : Ext Θ X) (m : Mach)

/-- **The value at the place `d` is autonomous** (B1.6; B5.9.1): it is there and initialized; neither a part of it nor a storage that it owns has a termination duty, a validity
dependency or a stored authority; and it owns no live storage. The administrative status of a program is such a value. -/
structure Autonomous (st : Shared) (d : Nat) : Prop where
  usable : st.S.flat.Usable d
  init : ∀ l ∈ region st.S d, st.S.I l = .init
  bare : ∀ r, partOf st.S.P r d ∨ OwnedIn st.S.P d r → st.S.flat.Usable r →
    (∀ c k, Θ.EndAdmissible ⟨c, st⟩ (partAt st r) k) ∧ st.S.D r = [] ∧ ∀ (a : Nat) (y : Authority), st.S.A[a]? = some y → y.active = true → y.holder ≠ .place r
  owns : ∀ r, OwnedIn st.S.P d r → ¬ st.S.flat.Usable r

/-- The O4 that delivers the status of an entry (B4.6.1, step 3; B5.9.1). -/
def Status.demand (t : Status) : Demand Θ := .transfer t.a t.p t.r t.d

/-- The alternative that the discriminant of a delivered status carries (B5.1.1), if it has a channel. -/
def Status.Carries (t : Status) (st : Shared) (x : Alternative) : Prop :=
  ∀ h ∈ t.channel, ∃ l, t.shape.locate st.S.P t.d h.disc = some l ∧ ∃ v, st.V l = some v ∧ h.Carries v x

/-- The epilogue of an entry that delivers the status `t` (B4.6.1, steps 3 to 5; B5.9.1), from the fact `C` of the normal end of its code: the O4 of the status is legal and leads to
a stable fact, from which the O7 is legal, and after this O7 the status in the base is autonomous and carries an alternative of its channel. -/
def Reporting (t : Status) (C : D.Fact) : Prop := ∃ M : D.Fact, Stable D 0 M ∧
  (∀ pt, D.γ C 0 pt → Legal 0 (t.demand : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (t.demand : Demand Θ) pt.st o w st' → D.γ M 0 { pt with st := st' }) ∧
  ∀ pt, D.γ M 0 pt → Legal 0 (.bootExit : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θ) pt.st o w st' →
    Autonomous (Θ := Θ) st' t.d ∧ ∃ x, t.Carries st' x

/-- The requests of the boot control (B1.6) under the facts `B n` before each preparation, `A` at the start
of the entry code and `C` at its normal end: each is legal on the whole interpretation, and its
effect leads to the next fact. The epilogue is the O7 of the entry, or the delivery of its status and then this O7 (B5.9.1). -/
structure BootOK (P : Program Θ X) (B : Nat → D.Fact) (A C : D.Fact) : Prop where
  start : D.γ (B 0) 0 ⟨fun _ => none, none, P.initShared⟩
  stable : ∀ n, Stable D 0 (B n)
  prep : ∀ n src rg md, P.prep[n]? = some (src, rg, md) → ∀ pt, D.γ (B n) 0 pt →
    Legal 0 (.bootDerive src rg md : Demand Θ) pt.st ∧ ∀ o w st',
      Succ 0 (.bootDerive src rg md : Demand Θ) pt.st o w st' → D.γ (B (n + 1)) 0 { pt with st := st' }
  enter : ∀ pt, D.γ (B P.prep.length) 0 pt →
    Legal 0 (.bootEnter P.params P.locals : Demand Θ) pt.st ∧ ∀ o w st',
      Succ 0 (.bootEnter P.params P.locals : Demand Θ) pt.st o w st' → D.γ A 0 ⟨P.entryEnv, none, st'⟩
  exit : match P.status with
    | none => ∀ pt, D.γ C 0 pt → Legal 0 (.bootExit : Demand Θ) pt.st
    | some t => Reporting D t C

end

end Ern.ControlFlow
