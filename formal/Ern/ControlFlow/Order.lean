import Ern.ControlFlow.Boot

/-!
# Local evaluation order (B1.5, P23; B2.7, B2.8.1)

Two objects are kept apart:

* the order that elaboration fixes (B1.7, first judgment). An operand is an elaborated subevaluation
  with the operand that carries its result and the slot it is associated with, by position or by
  name (`Operand`). `operands` evaluates them in presentation order; `arrange` associates the results
  with the slots and orders no evaluation;
* the sequences of requests that a plan allows (`Path`), a specification independent of the
  machine: it reads neither a state, nor a machine, nor a continuation. It covers the operation heads,
  the creation and the closing of the scopes and regions, and the deferred actions, each request with
  the scope or region in which it occurs (`Item`).

`run_order` states that on every prefix of an execution the requests issued by a context, followed by
the one at its head, form an allowed sequence of its plan, whatever the interleaving; `operands_order`
reads the allowed sequences of a construction: the heads of an operand come after those of the operands
presented before it, and only if these completed normally.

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
  | transfer (w : Way)
deriving DecidableEq

/-- How the plan of a scope or region is left after its closing (B2.8.1, step 5). -/
def leaveOf : Option Way → Leave
  | none => .normal
  | some w => .transfer w

@[simp] theorem leaveOf_none : leaveOf none = .normal := rfl
@[simp] theorem leaveOf_some {w : Way} : leaveOf (some w) = .transfer w := rfl

variable (Θ X) in
/-- A request as an occurrence in its plan: an operation head with the innermost scope or region that
contains it, the creation of a unit (B2.1.4), an end of rights of a closing, the O13 of a unit
(B2.8.1), or a call (B4.4.2). A call is one occurrence of its plan, at its O6: the requests of the callee, its delivery and
its O7 are those of another activation. -/
inductive Item where
  | head (s : Option Nat) (h : Head Θ X)
  | create (d : Nat)
  | fin (d : Nat) (e : EndOp)
  | free (d : Nat)
  | call (s : Option Nat) (c : Call)
  | launch (s : Option Nat) (c : Call)

/-- The operation head of an occurrence, if it is one. -/
def Item.head? : Item Θ X → Option (Head Θ X)
  | .head _ h => some h
  | _ => none

/-- The creation that the entry of a scope or region issues (B2.1.4, B2.2.1): one for a declared unit, none
otherwise. -/
def ScopeDecl.creates (d : ScopeDecl) : List (Item Θ X) := if d.unit.isSome then [.create d.id] else []

/-- The actions registered in the body of `d` that `d` closes itself (B2.7.1): all for a lexical scope, none
for an evaluation region. -/
def ScopeDecl.owned (d : ScopeDecl) (R : List (Action Θ X)) : List (Action Θ X) :=
  if d.region then [] else R

/-- The actions registered in the body of `d` that belong to the enclosing lexical activation (B2.7.1). -/
def ScopeDecl.passed (d : ScopeDecl) (R : List (Action Θ X)) : List (Action Θ X) :=
  if d.region then R else []

mutual

/-- `Path s p is R e`: the plan `p`, placed in the scope or region `s`, can issue exactly the requests
`is`, in this order, register the actions `R` in the enclosing lexical activation, the last one first,
and be left by `e` (B1.5; B2.7.2; B2.8.1). The second part of a sequence follows a normal completion of
the first; one alternative of a conditional issues its requests and the other none; each iteration
follows a normal completion of the previous one. A scope creates its unit first; once its body is left,
its closing (`Closes`) does what the exit and the registered actions require. -/
inductive Path : Option Nat → Plan Θ X → List (Item Θ X) → List (Action Θ X) → Leave → Prop where
  | cut (s : Option Nat) (p : Plan Θ X) : Path s p [] [] .cut
  | skip {s : Option Nat} : Path s .skip [] [] .normal
  | op {s : Option Nat} {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} :
      Path s (.op h x alt fail) [.head s h] [] .normal
  | opAlt {s : Option Nat} {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X}
      {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} :
      Path s alt is R e → Path s (.op h x alt fail) (.head s h :: is) R e
  | opFail {s : Option Nat} {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X}
      {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} :
      Path s fail is R e → Path s (.op h x alt fail) (.head s h :: is) R e
  | opMore {s : Option Nat} {z y : X} {a b : List Opd} {x : Option Nat} {alt fail : Plan Θ X}
      {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} :
      Path s (.op (.ext y b) x alt fail) is R e →
      Path s (.op (.ext z a) x alt fail) (.head s (.ext z a) :: is) R e
  | seqLeft {s : Option Nat} {p q : Plan Θ X} {is : List (Item Θ X)} {R : List (Action Θ X)}
      {e : Leave} : e ≠ .normal → Path s p is R e → Path s (.seq p q) is R e
  | seqRight {s : Option Nat} {p q : Plan Θ X} {is is' : List (Item Θ X)}
      {R R' : List (Action Θ X)} {e : Leave} : Path s p is R .normal →
      Path s q is' R' e → Path s (.seq p q) (is ++ is') (R' ++ R) e
  | condTrue {s : Option Nat} {t : Opd} {p q : Plan Θ X} {is : List (Item Θ X)}
      {R : List (Action Θ X)} {e : Leave} : Path s p is R e → Path s (.cond t p q) is R e
  | condFalse {s : Option Nat} {t : Opd} {p q : Plan Θ X} {is : List (Item Θ X)}
      {R : List (Action Θ X)} {e : Leave} : Path s q is R e → Path s (.cond t p q) is R e
  | edge {s : Option Nat} {w : Option Way} {p q : Plan Θ X} {is : List (Item Θ X)}
      {R : List (Action Θ X)} {e : Leave} : Path s q is R e → Path s (.edge w p q) is R e
  | loopLeave {s : Option Nat} {p : Plan Θ X} {is : List (Item Θ X)} {R : List (Action Θ X)}
      {e : Leave} : e ≠ .normal → Path s p is R e → Path s (.loop p) is R e
  | loopNext {s : Option Nat} {p : Plan Θ X} {is is' : List (Item Θ X)}
      {R R' : List (Action Θ X)} {e : Leave} : Path s p is R .normal →
      Path s (.loop p) is' R' e → Path s (.loop p) (is ++ is') (R' ++ R) e
  | block {s : Option Nat} {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {is : List (Item Θ X)}
      {R : List (Action Θ X)} {e : Leave} : Path s p is R e → (∀ w, e = .transfer w → w.target ≠ ℓ) →
      Path s (.block ℓ x p) is R e
  | blockTarget {s : Option Nat} {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {is : List (Item Θ X)}
      {R : List (Action Θ X)} {w : Way} : Path s p is R (.transfer w) → w.target = ℓ →
      Path s (.block ℓ x p) is R .normal
  | exit {s : Option Nat} {w : Way} {o : Option Opd} : Path s (.exit w o) [] [] (.transfer w)
  | intro {s : Option Nat} {x : Nat} {o : Opd} : Path s (.intro x o) [] [] .normal
  | register {s : Option Nat} {a : ActDecl} {p : Plan Θ X} {vs : List (Nat × LVal)} :
      Path s (.register a p) [] [⟨a, vs, p⟩] .normal
  /-- What follows a call comes after it (B4.6.1, step 5). -/
  | call {s : Option Nat} {c : Call} : Path s (.call c) [.call s c] [] .normal
  /-- What follows a launch comes after the creation (B7.3, step 5). -/
  | launch {s : Option Nat} {c : Call} {x : Option Nat} : Path s (.launch c x) [.launch s c] [] .normal
  | scopeCut {s : Option Nat} {d : ScopeDecl} {p : Plan Θ X} {is : List (Item Θ X)}
      {R : List (Action Θ X)} : Path (some d.id) p is R .cut →
      Path s (.scope d p) (d.creates ++ is) (d.passed R) .cut
  | scope {s : Option Nat} {d : ScopeDecl} {p : Plan Θ X} {is is' : List (Item Θ X)}
      {R : List (Action Θ X)} {w : Option Way} {b : Bool} : Path (some d.id) p is R (leaveOf w) →
      Closes d.id w (d.toClose d.unit.isSome (d.owned R) w) d.unit.isSome is' b →
      Path s (.scope d p) (d.creates ++ is ++ is') (d.passed R) (if b then leaveOf w else .cut)

/-- `Closes i v t u is b`: a closing of the scope or region `i` by `v` that still has to do `t`, then the O13
of its unit if `u`, can issue exactly the requests `is`, in this order; `b` when it is complete (B2.8.1;
B5.6.2). A deferred action runs in its own region, and only its normal completion lets the closing go
on; it registers nothing in the enclosing activations (B2.7.3). -/
inductive Closes : Nat → Option Way → List (Todo Θ X) → Bool → List (Item Θ X) → Bool → Prop where
  | cut (i : Nat) (v : Option Way) (t : List (Todo Θ X)) (u : Bool) : Closes i v t u [] false
  | done {i : Nat} {v : Option Way} : Closes i v [] false [] true
  | free {i : Nat} {v : Option Way} : Closes i v [] true [.free i] true
  | fin {i : Nat} {v : Option Way} {e : EndOp} {t : List (Todo Θ X)} {u b : Bool} {is : List (Item Θ X)} :
      Closes i v t u is b → Closes i v (.fin e :: t) u (.fin i e :: is) b
  | act {i : Nat} {v : Option Way} {a : Action Θ X} {t : List (Todo Θ X)} {u b : Bool} {is is' : List (Item Θ X)} :
      Path (some i) (.scope a.decl.region (a.body.atEdge v)) is [] .normal → Closes i v t u is' b →
      Closes i v (.act a :: t) u (is ++ is') b
  | actCut {i : Nat} {v : Option Way} {a : Action Θ X} {t : List (Todo Θ X)} {u : Bool} {is : List (Item Θ X)}
      {R : List (Action Θ X)} {e : Leave} :
      Path (some i) (.scope a.decl.region (a.body.atEdge v)) is R e → Closes i v (.act a :: t) u is false

end

/-- The scope or region that contains what runs before the continuations `k`: the innermost activation of the current
invocation. -/
def siteOf : List (Kont Θ X) → Option Nat
  | .scope A :: _ | .closing _ _ A _ _ :: _ => some A.decl.id
  | .frame _ :: _ => none
  | _ :: k => siteOf k
  | [] => none

/-- The requests allowed by the continuations `k` after a plan left by `e`, with the actions `R` that it
registered (B1.2, B1.5; B2.8.1). They are those of one activation: none beyond the end of an invocation (`CtlPath`). -/
def KPath : List (Kont Θ X) → List (Action Θ X) → Leave → List (Item Θ X) → Prop
  | _, _, .cut, is => is = []
  | [], _, _, is => is = []
  | .seq q :: k, R, .normal, is =>
      ∃ i₁ i₂ R' e, Path (siteOf k) q i₁ R' e ∧ is = i₁ ++ i₂ ∧ KPath k (R' ++ R) e i₂
  | .loop p :: k, R, .normal, is =>
      ∃ i₁ i₂ R' e, Path (siteOf k) (.loop p) i₁ R' e ∧ is = i₁ ++ i₂ ∧ KPath k (R' ++ R) e i₂
  | .block _ _ :: k, R, .normal, is => KPath k R .normal is
  | .seq _ :: k, R, .transfer w, is | .loop _ :: k, R, .transfer w, is => KPath k R (.transfer w) is
  | .block ℓ _ :: k, R, .transfer w, is =>
      if w.target = ℓ then KPath k R .normal is else KPath k R (.transfer w) is
  | .scope A :: k, R, .normal, is => ∃ i₁ i₂ b,
      Closes A.decl.id none (A.decl.toClose A.unit.isSome (A.decl.owned R ++ A.acts) none) A.unit.isSome i₁ b ∧
        is = i₁ ++ i₂ ∧ if b then KPath k (A.decl.passed R) .normal i₂ else i₂ = []
  | .scope A :: k, R, .transfer w, is => ∃ i₁ i₂ b,
      Closes A.decl.id (some w) (A.decl.toClose A.unit.isSome (A.decl.owned R ++ A.acts) (some w)) A.unit.isSome
          i₁ b ∧
        is = i₁ ++ i₂ ∧ if b then KPath k (A.decl.passed R) (.transfer w) i₂ else i₂ = []
  | .closing w _ A _ t :: k, R, .normal, is => is = [] ∨ R = [] ∧ ∃ i₁ i₂ b,
      Closes A.decl.id w t A.unit.isSome i₁ b ∧ is = i₁ ++ i₂ ∧
        if b then KPath k [] (leaveOf w) i₂ else i₂ = []
  | .closing _ _ _ _ _ :: _, _, .transfer _, is => is = []
  | .frame _ :: _, _, _, is => is = []

/-- The activation `A` once its unit, if any, is created, as far as its closing depends on it. -/
def Activation.opened (A : Activation Θ X) : Activation Θ X :=
  if A.decl.unit.isSome then { A with unit := some ⟨0, 0, 0⟩ } else A

/-- The requests allowed by an active evaluation with its continuations (B1.5; B2.2.1; B2.8.1). -/
def CurPath : Cur Θ X → List (Kont Θ X) → List (Item Θ X) → Prop
  | .run p, k, is => ∃ i₁ i₂ R e, Path (siteOf k) p i₁ R e ∧ is = i₁ ++ i₂ ∧ KPath k R e i₂
  | .leave w, k, is => KPath k [] (.transfer w) is
  | .opening A p, k, is => is = [] ∨ ∃ i₁ i₂ R e, Path (some A.decl.id) p i₁ R e ∧
      is = A.decl.creates ++ i₁ ++ i₂ ∧ KPath (.scope A.opened :: k) R e i₂
  | .close w A t, k, is => ∃ i₁ i₂ b, Closes A.decl.id w t A.unit.isSome i₁ b ∧ is = i₁ ++ i₂ ∧
      if b then KPath k [] (leaveOf w) i₂ else i₂ = []

theorem KPath.cut_iff {k : List (Kont Θ X)} {R : List (Action Θ X)} {is : List (Item Θ X)} :
    KPath k R .cut is ↔ is = [] := by cases k <;> simp [KPath]

theorem KPath.empty : ∀ (k : List (Kont Θ X)) (R : List (Action Θ X)) (e : Leave), KPath k R e []
  | k, _, .cut => KPath.cut_iff.2 rfl
  | [], _, .normal => rfl
  | [], _, .transfer _ => rfl
  | .seq q :: _, _, .normal => ⟨[], [], [], .cut, .cut _ q, rfl, KPath.cut_iff.2 rfl⟩
  | .loop _ :: _, _, .normal => ⟨[], [], [], .cut, .cut _ _, rfl, KPath.cut_iff.2 rfl⟩
  | .block _ _ :: k, R, .normal => KPath.empty k R .normal
  | .seq _ :: k, R, .transfer w => KPath.empty k R (.transfer w)
  | .loop _ :: k, R, .transfer w => KPath.empty k R (.transfer w)
  | .block ℓ _ :: k, R, .transfer w => by
      unfold KPath; split
      · exact KPath.empty k R .normal
      · exact KPath.empty k R (.transfer w)
  | .scope _ :: _, _, .normal => ⟨[], [], false, .cut _ _ _ _, rfl, rfl⟩
  | .scope _ :: _, _, .transfer _ => ⟨[], [], false, .cut _ _ _ _, rfl, rfl⟩
  | .closing _ _ _ _ _ :: _, _, .transfer _ => rfl
  | .closing _ _ _ _ _ :: _, _, .normal => .inl rfl
  | .frame _ :: _, _, .normal | .frame _ :: _, _, .transfer _ => rfl

theorem CurPath.empty (cur : Cur Θ X) (k : List (Kont Θ X)) : CurPath cur k [] := by
  cases cur with
  | run p => exact ⟨[], [], [], .cut, .cut _ p, rfl, KPath.cut_iff.2 rfl⟩
  | leave w => exact KPath.empty k _ _
  | opening A p => exact .inl rfl
  | close w A t => exact ⟨[], [], false, .cut _ _ _ _, rfl, rfl⟩

theorem ScopeDecl.owned_nil (d : ScopeDecl) : d.owned ([] : List (Action Θ X)) = [] := by
  unfold ScopeDecl.owned; split <;> rfl

theorem ScopeDecl.passed_nil (d : ScopeDecl) : d.passed ([] : List (Action Θ X)) = [] := by
  unfold ScopeDecl.passed; split <;> rfl

/-- The end of a closing by `w` keeps what its continuation allows (B2.8.1, step 5). -/
theorem afterClose_path {w : Option Way} {k : List (Kont Θ X)} {is : List (Item Θ X)}
    (h : CurPath (afterClose w) k is) : KPath k [] (leaveOf w) is := by
  cases w with
  | some w => exact h
  | none =>
    obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := h
    cases hp with
    | cut => rw [KPath.cut_iff.1 hk]; exact KPath.empty _ _ _
    | skip => exact hk

theorem siteOf_onLexical {f : Activation Θ X → Activation Θ X} (hf : ∀ A, (f A).decl = A.decl) :
    ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → siteOf k' = siteOf k
  | .scope A :: k, k', h => by
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h; simp [siteOf, hf]
  | .seq q :: k, k', h | .loop q :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact (siteOf_onLexical hf h' : siteOf k₁ = siteOf k)
  | .block ℓ x :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact (siteOf_onLexical hf h' : siteOf k₁ = siteOf k)
  | .closing _ _ _ _ _ :: _, _, h | .frame _ :: _, _, h => by cases h
  | [], _, h => by cases h

/-- The update of the enclosing lexical activation by the actions `S` (B2.7.1): the continuations allow
what they allowed with these actions registered before those of the plan. -/
theorem onLexical_path {f : Activation Θ X → Activation Θ X} {S : List (Action Θ X)}
    (hf : ∀ A, (f A).decl = A.decl ∧ (f A).unit = A.unit ∧ (f A).acts = S ++ A.acts) :
    ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → ∀ {R : List (Action Θ X)} {e : Leave}
      {is : List (Item Θ X)}, KPath k' R e is → KPath k (R ++ S) e is := by
  intro k
  induction k with
  | nil => intro k' h; cases h
  | cons g k ih =>
    intro k' h R e is hp
    cases g with
    | closing w v A a t | frame I => cases h
    | seq q =>
      obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      cases e with
      | cut => exact KPath.cut_iff.2 (KPath.cut_iff.1 hp)
      | transfer w => exact ih h' hp
      | normal =>
        obtain ⟨i₁, i₂, R', e, hq, rfl, hp⟩ := hp
        rw [siteOf_onLexical (fun A => (hf A).1) h'] at hq
        exact ⟨i₁, i₂, R', e, hq, rfl, by rw [← List.append_assoc]; exact ih h' hp⟩
    | loop q =>
      obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      cases e with
      | cut => exact KPath.cut_iff.2 (KPath.cut_iff.1 hp)
      | transfer w => exact ih h' hp
      | normal =>
        obtain ⟨i₁, i₂, R', e, hq, rfl, hp⟩ := hp
        rw [siteOf_onLexical (fun A => (hf A).1) h'] at hq
        exact ⟨i₁, i₂, R', e, hq, rfl, by rw [← List.append_assoc]; exact ih h' hp⟩
    | block ℓ x =>
      obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      cases e with
      | cut => exact KPath.cut_iff.2 (KPath.cut_iff.1 hp)
      | normal => exact ih h' hp
      | transfer w =>
        unfold KPath at hp ⊢
        split
        · rename_i hw; simp only [hw, ite_true] at hp; exact ih h' hp
        · rename_i hw; simp only [hw, ite_false] at hp; exact ih h' hp
    | scope A =>
      cases hA : A.decl.region with
      | true =>
        rw [onLexical, hA] at h
        obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
        have ho : ∀ T : List (Action Θ X), A.decl.owned T = [] := fun T => by
          simp [ScopeDecl.owned, hA]
        have hs : ∀ T : List (Action Θ X), A.decl.passed T = T := fun T => by
          simp [ScopeDecl.passed, hA]
        have go : ∀ {e' : Leave} {i₂ : List (Item Θ X)} {b : Bool},
            (if b then KPath k₁ (A.decl.passed R) e' i₂ else i₂ = []) →
            if b then KPath k (A.decl.passed (R ++ S)) e' i₂ else i₂ = [] := by
          intro e' i₂ b
          rw [hs, hs]
          cases b with
          | true => exact ih h'
          | false => exact id
        cases e with
        | cut => exact KPath.cut_iff.2 (KPath.cut_iff.1 hp)
        | normal =>
          obtain ⟨i₁, i₂, b, hc, rfl, hp⟩ := hp
          exact ⟨i₁, i₂, b, by rw [ho] at hc ⊢; exact hc, rfl, go hp⟩
        | transfer w =>
          obtain ⟨i₁, i₂, b, hc, rfl, hp⟩ := hp
          exact ⟨i₁, i₂, b, by rw [ho] at hc ⊢; exact hc, rfl, go hp⟩
      | false =>
        rw [onLexical, hA] at h
        cases h
        obtain ⟨h₁, h₂, h₃⟩ := hf A
        have ho : ∀ T : List (Action Θ X), A.decl.owned T = T := fun T => by
          simp [ScopeDecl.owned, hA]
        have hs : ∀ T : List (Action Θ X), A.decl.passed T = [] := fun T => by
          simp [ScopeDecl.passed, hA]
        cases e with
        | cut => exact KPath.cut_iff.2 (KPath.cut_iff.1 hp)
        | normal =>
          obtain ⟨i₁, i₂, b, hc, rfl, hp⟩ := hp
          rw [h₁, h₂, h₃, ho, ← List.append_assoc] at hc
          rw [h₁, hs] at hp
          exact ⟨i₁, i₂, b, by rw [ho]; exact hc, rfl, by rw [hs]; exact hp⟩
        | transfer w =>
          obtain ⟨i₁, i₂, b, hc, rfl, hp⟩ := hp
          rw [h₁, h₂, h₃, ho, ← List.append_assoc] at hc
          rw [h₁, hs] at hp
          exact ⟨i₁, i₂, b, by rw [ho]; exact hc, rfl, by rw [hs]; exact hp⟩

/-- A local step issues no request and keeps the allowed sequences (B1.5; B2.8.1). -/
theorem tauCur_path {env env' : Env} {pay pay' : Option LVal} {cur cur' : Cur Θ X}
    {k k' : List (Kont Θ X)} {is : List (Item Θ X)}
    (h : tauCur env pay cur k = some (env', pay', cur', k')) (hp : CurPath cur' k' is) :
    CurPath cur k is := by
  cases cur with
  | opening A p =>
    simp only [tauCur] at h
    split at h
    · rename_i hu
      cases h
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      have hn : A.decl.unit.isSome = false := by simpa using hu
      exact .inr ⟨i₁, i₂, R, e, hp, by simp [ScopeDecl.creates, hn], by
        simpa [Activation.opened, hn] using hk⟩
    · cases h
  | close w A t =>
    cases t with
    | nil =>
      simp only [tauCur] at h
      split at h
      · rename_i hu
        cases h
        have hn : A.unit.isSome = false := by simpa using hu
        exact ⟨[], is, true, by rw [hn]; exact .done, rfl, afterClose_path hp⟩
      · cases h
    | cons x t =>
      cases x with
      | fin e => cases h
      | act a =>
        cases h
        obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
        cases e with
        | cut => exact ⟨i₁, i₂, false, .actCut hp, rfl, KPath.cut_iff.1 hk⟩
        | transfer w' => exact ⟨i₁, i₂, false, .actCut hp, rfl, hk⟩
        | normal =>
          rcases hk with rfl | ⟨rfl, i₃, i₄, b, hc, rfl, hk⟩
          · exact ⟨i₁, [], false, .actCut hp, rfl, rfl⟩
          · exact ⟨i₁ ++ i₃, i₄, b, .act hp hc, by simp, hk⟩
  | leave w =>
    cases k with
    | nil => simp [tauCur] at h
    | cons f k =>
      cases f with
      | seq q => cases h; exact hp
      | loop p => cases h; exact hp
      | scope A =>
        cases h
        show KPath (.scope A :: _) [] (.transfer w) is
        unfold KPath; rw [A.decl.owned_nil, A.decl.passed_nil]; exact hp
      | closing | frame => cases h
      | block ℓ x =>
        simp only [tauCur] at h
        show KPath (.block ℓ x :: k) [] (.transfer w) is
        unfold KPath
        split at h
        · rename_i he; cases h
          simp only [he, ite_true]
          exact afterClose_path (w := none) hp
        · rename_i he; cases h
          simp only [he, ite_false]; exact hp
  | run p =>
    cases p with
    | skip =>
      cases k with
      | nil => simp [tauCur] at h
      | cons f k =>
        cases f with
        | seq q =>
          cases h
          obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
          exact ⟨[], i₁ ++ i₂, [], .normal, .skip, rfl, i₁, i₂, R, e, hp, rfl, by simpa using hk⟩
        | loop p =>
          cases h
          refine ⟨[], is, [], .normal, .skip, rfl, ?_⟩
          obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
          cases e with
          | normal =>
            obtain ⟨i₃, i₄, R', e', hp', rfl, hk'⟩ := hk
            exact ⟨i₁ ++ i₃, i₄, R' ++ R, e', .loopNext hp hp', by simp, by simpa using hk'⟩
          | cut => exact ⟨i₁, i₂, R, .cut, .loopLeave (by simp) hp, rfl,
              KPath.cut_iff.2 (KPath.cut_iff.1 hk)⟩
          | transfer w => exact ⟨i₁, i₂, R, .transfer w, .loopLeave (by simp) hp, rfl, by
              rw [List.append_nil]; exact hk⟩
        | block ℓ x =>
          cases h
          exact ⟨[], is, [], .normal, .skip, rfl, (afterClose_path (w := none) hp : KPath _ _ _ _)⟩
        | scope A =>
          cases h
          refine ⟨[], is, [], .normal, .skip, rfl, ?_⟩
          unfold KPath; rw [A.decl.owned_nil, A.decl.passed_nil]; exact hp
        | closing w v A a t => cases h; exact ⟨[], is, [], .normal, .skip, rfl, .inr ⟨rfl, hp⟩⟩
        | frame I => cases h
    | call c => simp [tauCur] at h
    | launch c x => simp [tauCur] at h
    | op h' x a f => simp [tauCur] at h
    | seq p q =>
      cases h
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      cases e with
      | normal =>
        obtain ⟨i₃, i₄, R', e', hp', rfl, hk'⟩ := hk
        exact ⟨i₁ ++ i₃, i₄, _, e', .seqRight hp hp', by simp, hk'⟩
      | cut => exact ⟨i₁, i₂, R, .cut, .seqLeft (by simp) hp, rfl, KPath.cut_iff.2 (KPath.cut_iff.1 hk)⟩
      | transfer w => exact ⟨i₁, i₂, R, .transfer w, .seqLeft (by simp) hp, rfl, hk⟩
    | cond t p q =>
      simp only [tauCur, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨b, -, -, -, rfl, rfl⟩ := h
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      cases b with
      | true => exact ⟨i₁, i₂, R, e, .condTrue hp, rfl, hk⟩
      | false => exact ⟨i₁, i₂, R, e, .condFalse hp, rfl, hk⟩
    | edge w p q =>
      cases h
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      exact ⟨i₁, i₂, R, e, .edge hp, rfl, hk⟩
    | loop p =>
      cases h
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      cases e with
      | normal =>
        obtain ⟨i₃, i₄, R', e', hp', rfl, hk'⟩ := hk
        exact ⟨i₁ ++ i₃, i₄, _, e', .loopNext hp hp', by simp, hk'⟩
      | cut => exact ⟨i₁, i₂, R, .cut, .loopLeave (by simp) hp, rfl, KPath.cut_iff.2 (KPath.cut_iff.1 hk)⟩
      | transfer w => exact ⟨i₁, i₂, R, .transfer w, .loopLeave (by simp) hp, rfl, hk⟩
    | block ℓ x p =>
      cases h
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      cases e with
      | normal => exact ⟨i₁, i₂, R, .normal, .block hp (by simp), rfl, hk⟩
      | cut => exact ⟨i₁, i₂, R, .cut, .block hp (by simp), rfl, KPath.cut_iff.2 (KPath.cut_iff.1 hk)⟩
      | transfer w =>
        unfold KPath at hk
        split at hk
        · rename_i he; exact ⟨i₁, i₂, R, .normal, .blockTarget hp he, rfl, hk⟩
        · rename_i he
          exact ⟨i₁, i₂, R, .transfer w, .block hp (by simpa using he), rfl, hk⟩
    | exit w o =>
      cases o with
      | none => cases h; exact ⟨[], is, [], .transfer w, .exit, rfl, hp⟩
      | some o =>
        simp only [tauCur, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨v, -, -, -, rfl, rfl⟩ := h
        exact ⟨[], is, [], .transfer w, .exit, rfl, hp⟩
    | trap => simp [tauCur] at h
    | scope d p => simp [tauCur] at h
    | intro x o =>
      simp only [tauCur, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, -, k₁, hk, -, -, rfl, rfl⟩ := h
      exact ⟨[], is, [], .normal, .intro, rfl, by
        simpa using onLexical_path (f := (·.introduce x)) (S := []) (fun A => ⟨rfl, rfl, rfl⟩) hk
          (afterClose_path (w := none) hp)⟩
    | register a p =>
      simp only [tauCur, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨vs, -, k₁, hk, -, -, rfl, rfl⟩ := h
      exact ⟨[], is, _, .normal, .register (vs := vs), rfl, by
        simpa using onLexical_path (f := (·.enroll ⟨a, vs, p⟩)) (S := [⟨a, vs, p⟩])
          (fun A => ⟨rfl, rfl, rfl⟩) hk
          (afterClose_path (w := none) hp)⟩

/-- The entry of a scope or region keeps the allowed sequences (B2.2.2). -/
theorem open_path {d : ScopeDecl} {p : Plan Θ X} {n : Nat} {k : List (Kont Θ X)}
    {is : List (Item Θ X)} (h : CurPath (.opening ⟨n, d, none, [], []⟩ p) k is) :
    CurPath (.run (.scope d p)) k is := by
  rcases h with rfl | ⟨i₁, i₂, R, e, hp, rfl, hk⟩
  · exact CurPath.empty _ _
  have ho : (Activation.opened (Θ := Θ) (X := X) ⟨n, d, none, [], []⟩).decl = d ∧
      (Activation.opened (Θ := Θ) (X := X) ⟨n, d, none, [], []⟩).unit.isSome = d.unit.isSome ∧
      (Activation.opened (Θ := Θ) (X := X) ⟨n, d, none, [], []⟩).acts = [] := by
    unfold Activation.opened; cases d.unit <;> simp
  obtain ⟨h₁, h₂, h₃⟩ := ho
  cases e with
  | cut => exact ⟨d.creates ++ i₁, i₂, _, .cut, .scopeCut hp, rfl, KPath.cut_iff.2 (KPath.cut_iff.1 hk)⟩
  | normal =>
    obtain ⟨i₃, i₄, b, hc, rfl, hk⟩ := hk
    rw [h₁, h₂, h₃, List.append_nil] at hc; rw [h₁] at hk
    refine ⟨d.creates ++ i₁ ++ i₃, i₄, _, _, .scope (w := none) hp hc, by simp, ?_⟩
    cases b with
    | true => exact hk
    | false => exact KPath.cut_iff.2 hk
  | transfer w =>
    obtain ⟨i₃, i₄, b, hc, rfl, hk⟩ := hk
    rw [h₁, h₂, h₃, List.append_nil] at hc; rw [h₁] at hk
    refine ⟨d.creates ++ i₁ ++ i₃, i₄, _, _, .scope (w := some w) hp hc, by simp, ?_⟩
    cases b with
    | true => exact hk
    | false => exact KPath.cut_iff.2 hk

/-! ## The heads issued along an execution -/

/-- The operation head of a control in user code (B1.1.7), if its depth is `n`: that of the activation of this depth, none
during a call that it has opened. -/
def headIn (n : Nat) (q : Ctl Θ X) : Option (Head Θ X) :=
  if q.phase.User ∧ q.depth = n then match q.cur with
    | .run (.op h _ _ _) => some h
    | _ => none
  else none

/-- The operation head of a control in user code (B1.1.7), in the plan where it has started. -/
abbrev headOf (q : Ctl Θ X) : Option (Head Θ X) := headIn 0 q

/-- The head issued by the activation of depth `n` of context `c` in one element of the history, with the configuration before
it: the head whose request the element performs or declares failed. -/
def headAt (n c : Nat) (p : Config (Ctl Θ X) × Act Θ X) : List (Head Θ X) :=
  match p.2 with
  | .op d _ _ _ _ | .failed d _ _ => if d = c then ((p.1.Q c).bind (headIn n)).toList else []
  | _ => []

/-- The head issued by context `c` in one element of the history, with the configuration before it, in the plan where it has
started. -/
abbrev issuedAt (c : Nat) (p : Config (Ctl Θ X) × Act Θ X) : List (Head Θ X) := headAt 0 c p

/-- The heads issued by context `c` along a history (B1.5). -/
def issued (c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List (Head Θ X) :=
  h.flatMap (issuedAt c)

/-- The request at the head of a control in user code of depth `n`, as an occurrence of the plan of this activation (B1.1.7;
B2.8.1; B4.4.2; B7.3): an operation head, the O14 of an entered activation, an end of rights of a closing, the O13 of a created
unit, a call or a launch. During a call, and at the end of an invocation, the plan issues no occurrence. -/
def itemIn (n : Nat) (q : Ctl Θ X) : Option (Item Θ X) :=
  if q.phase.User ∧ q.depth = n then match q.cur with
    | .run (.op h _ _ _) => some (.head (siteOf q.kont) h)
    | .run (.call c) => some (.call (siteOf q.kont) c)
    | .run (.launch c _) => some (.launch (siteOf q.kont) c)
    | .opening A _ => if A.decl.unit.isSome then some (.create A.decl.id) else none
    | .close _ A (.fin e :: _) => some (.fin A.decl.id e)
    | .close _ A [] => if A.unit.isSome then some (.free A.decl.id) else none
    | _ => none
  else none

/-- The request at the head of a control in user code, as an occurrence of the plan where it has started. -/
abbrev itemOf (q : Ctl Θ X) : Option (Item Θ X) := itemIn 0 q

/-- The request that the activation of depth `n` of context `c` performs or declares failed in one element of the history, as an
occurrence of its plan. -/
def itemAt (n c : Nat) (p : Config (Ctl Θ X) × Act Θ X) : List (Item Θ X) :=
  match p.2 with
  | .op d _ _ _ _ | .failed d _ _ => if d = c then ((p.1.Q c).bind (itemIn n)).toList else []
  | _ => []

/-- The requests that the activation of depth `n` of context `c` performs along a history, as occurrences of its plan (B1.5,
B2.8.1, B4.6.1), as long as it is not left. -/
def itemsAt (n c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List (Item Θ X) := h.flatMap (itemAt n c)

/-- The request that context `c` performs or declares failed in one element of the history, as an
occurrence of the plan where it has started. -/
abbrev emittedAt (c : Nat) (p : Config (Ctl Θ X) × Act Θ X) : List (Item Θ X) := itemAt 0 c p

/-- The requests that context `c` performs along a history, as occurrences of the plan where it has started (B1.5, B2.8.1). -/
abbrev emitted (c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List (Item Θ X) := itemsAt 0 c h

theorem itemIn_head (n : Nat) (q : Ctl Θ X) : (itemIn n q).bind Item.head? = headIn n q := by
  unfold itemIn headIn
  by_cases hu : q.phase.User ∧ q.depth = n
  · simp only [hu, and_self, ite_true]
    cases q.cur with
    | run p => cases p <;> rfl
    | leave w => rfl
    | opening A p => simp only; split <;> rfl
    | close w A t => cases t with
      | nil => simp only; split <;> rfl
      | cons x t => cases x <;> rfl
  · simp only [hu, ite_false]; rfl

theorem itemOf_head (q : Ctl Θ X) : (itemOf q).bind Item.head? = headOf q := itemIn_head 0 q

/-- The operation heads issued are those of the requests performed. -/
theorem issued_eq (c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) :
    issued c h = (emitted c h).filterMap Item.head? := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    have : issuedAt c p = (emittedAt c p).filterMap Item.head? := by
      obtain ⟨σ, a⟩ := p
      cases a <;> simp only [issuedAt, headAt, emittedAt, itemAt, List.filterMap_nil]
      all_goals split
      all_goals first
        | rfl
        | (cases hq : σ.Q c with
           | none => rfl
           | some q =>
             simp only [Option.bind_some, ← itemIn_head]
             cases itemIn 0 q with
             | none => rfl
             | some i => cases i <;> rfl)
    show issuedAt c p ++ issued c h = _
    rw [this, ih]; exact List.filterMap_append.symm

/-- The requests allowed from a control to its activation of depth `n` (B1.5, B1.6): those of its active evaluation and
continuations in user code, those of the declared user code before the entry, none in its epilogue nor after it: the delivery of
its status is not one of its plan (B5.9.1). During a call that it
has opened, those that follow the call in its plan (B4.6.1, step 5); once it is left, none. -/
def PathIn (n : Nat) (P : Program Θ X) (q : Ctl Θ X) (is : List (Item Θ X)) : Prop :=
  match q.phase with
  | .entry | .body => match below n q.kont with
    | none => if q.depth = n then CurPath q.cur q.kont is else is = []
    | some k => KPath k [] .normal is
  | .prep _ => n = 0 ∧ ∃ R e, Path none P.entry is R e
  | .delivered | .returned | .completed => is = []

/-- The requests allowed from a control (B1.5, B1.6) to the plan where it has started. -/
abbrev CtlPath (P : Program Θ X) (q : Ctl Θ X) (is : List (Item Θ X)) : Prop := PathIn 0 P q is

theorem PathIn.user {n : Nat} {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (hf : q.depth = n)
    {is : List (Item Θ X)} : PathIn n P q is ↔ CurPath q.cur q.kont is := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  have hb : below n k = none := below_none.2 (Nat.le_of_eq hf)
  unfold PathIn
  cases ph <;> first | exact False.elim hu | (simp only [hb]; rw [ite_eq_left hf])

theorem CtlPath.user {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (hf : framesOf q.kont = [])
    {is : List (Item Θ X)} : CtlPath P q is ↔ CurPath q.cur q.kont is := PathIn.user hu (by rw [Ctl.depth, hf]; rfl)

/-- During a call, the activation that has opened it allows what follows the call (B4.6.1, step 5). -/
theorem PathIn.suspended {n : Nat} {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) {k : List (Kont Θ X)}
    (hf : below n q.kont = some k) {is : List (Item Θ X)} : PathIn n P q is ↔ KPath k [] .normal is := by
  obtain ⟨ph, env, pay, cur, k'⟩ := q
  unfold PathIn
  simp only at hf
  cases ph <;> first | exact False.elim hu | (simp only [hf])

theorem PathIn.left {n : Nat} {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (hf : q.depth < n)
    {is : List (Item Θ X)} : PathIn n P q is ↔ is = [] := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  have hb : below n k = none := below_none.2 (Nat.le_of_lt hf)
  unfold PathIn
  cases ph <;> first | exact False.elim hu | (simp only [hb]; rw [ite_eq_right (Nat.ne_of_lt hf)])

theorem PathIn.empty (n : Nat) (P : Program Θ X) (q : Ctl Θ X) (h : ∀ m, q.phase = .prep m → n = 0) : PathIn n P q [] := by
  unfold PathIn
  split
  · split
    · split
      · exact CurPath.empty _ _
      · rfl
    · exact KPath.empty _ _ _
  · split
    · split
      · exact CurPath.empty _ _
      · rfl
    · exact KPath.empty _ _ _
  · rename_i m hp; exact ⟨h m hp, [], .cut, .cut _ _⟩
  · rfl
  · rfl
  · rfl

theorem CtlPath.empty (P : Program Θ X) (q : Ctl Θ X) : CtlPath P q [] := PathIn.empty 0 P q fun _ _ => rfl

theorem curPath_nil_kont {p : Plan Θ X} {is : List (Item Θ X)} (h : CurPath (.run p) [] is) :
    ∃ R e, Path none p is R e := by
  obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := h
  have : i₂ = [] := by cases e <;> exact hk
  subst this; exact ⟨R, e, by rw [List.append_nil]; exact hp⟩

/-- What precedes the end of an invocation belongs to its own code (B4.6.1): no continuation of the caller is reached. -/
theorem curPath_frame {p : Plan Θ X} {I : Invocation} {k : List (Kont Θ X)} {is : List (Item Θ X)}
    (h : CurPath (.run p) (.frame I :: k) is) : ∃ R e, Path none p is R e := by
  obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := h
  have : i₂ = [] := by cases e <;> exact hk
  subst this; exact ⟨R, e, by rw [List.append_nil]; exact hp⟩

/-- After an operation, the allowed sequences of an activation that is not left are those that follow its request (B1.2, B1.5;
B2.8.1; B4.6.1). -/
theorem resume_in {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {q : Ctl Θ X}
    {c : Nat} {r : Req Θ X} {st : Shared} {o : Obs} {out : Out Θ X} {is : List (Item Θ X)}
    {n : Nat} (hn : n ≤ q.depth) (hb : q.phase.User ∨ n = 0)
    (hr : request P q = some r) (hout : OutRel E c r st o out) (hp : PathIn n P (resume P q out.w) is) :
    PathIn n P q ((itemIn n q).toList ++ is) := by
  have hemp : ∀ m, q.phase = .prep m → n = 0 := fun m h => hb.resolve_left (by rw [h]; exact id)
  by_cases hu : q.phase.User
  · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
    · obtain ⟨h1, h2, h3⟩ := hx
      have hh : itemIn n q = none := by simp [itemIn, h2]
      have hd : ∃ e res, out.w = .done e res := by
        cases r with
        | core d => exact ⟨_, _, outRel_core hout⟩
        | ext x args =>
          obtain ⟨ph, env, pay, cur, k⟩ := q
          simp only at h1 h2 h3; subst h1; subst h2; subst h3; cases hr
      obtain ⟨e, res, hw⟩ := hd
      rw [hw] at hp
      have : is = [] := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at h1 h2 h3; subst h1; subst h2; subst h3
        have he : (resume P (⟨.entry, env, pay, .run .skip, [], by assumption⟩ : Ctl Θ X) (.done e res)).phase =
          if P.status.isSome then .delivered else .returned := rfl
        unfold PathIn at hp
        rw [he] at hp
        cases hs : P.status <;> rw [hs] at hp <;> exact hp
      rw [hh, this]; exact PathIn.empty n P q hemp
    have hx' : q.cur = .run .skip → q.Ending := user_ending hu hr hx
    have hph : (resume P q out.w).phase = q.phase := (resume_phase hu hx' out.w).1
    have hu' : (resume P q out.w).phase.User := hph ▸ hu
    cases hf₀ : below n q.kont with
    | some k =>
      -- the activation has an open call: its plan is suspended
      have hf : q.depth ≠ n := fun h => by rw [below_none.2 (Nat.le_of_eq h)] at hf₀; cases hf₀
      have hh : itemIn n q = none := by simp [itemIn, hf]
      rw [hh]
      refine (PathIn.suspended hu hf₀).2 ?_
      obtain ⟨h₁, h₂⟩ := resume_below hu hr hf₀ st.S o
      rcases h₂ with h₂ | ⟨d, rfl⟩
      · exact (PathIn.suspended hu' (h₂ out.w)).1 hp
      · rw [outRel_core hout] at hp hu'
        rcases h₁ d rfl with h | ⟨hk, hc, h⟩
        · exact (PathIn.suspended hu' h).1 hp
        · have := (PathIn.user hu' (by
            show (framesOf (resumeDone P q _ _).kont).length = n; rw [h]; exact hk)).1 hp
          rw [show (resume P q (.done _ _)).cur = _ from hc, show (resume P q (.done _ _)).kont = _ from h] at this
          exact afterClose_path (w := none) this
    | none =>
    have hf : q.depth = n := Nat.le_antisymm (below_none.1 hf₀) hn
    have hfr := resume_frames hu hr hx
    rcases request_user hu hr with ⟨hd, x, alt, fail, hcur, hreq⟩ | ⟨h1, h2, h3, rfl⟩ |
      ⟨A, p, u, d, hcur, hau, hreq, rfl⟩ | ⟨w, A, e, t, d, hcur, hreq, rfl⟩ | ⟨w, A, u, hcur, hau, rfl⟩ |
      ⟨c', t, hcur, ht, rfl⟩ | ⟨I, k, hcur, hk, rfl⟩ | ⟨c', x, t, hcur, ht, rfl⟩ | ⟨hb, hcur, hk, rfl⟩
    · have hh : itemIn n q = some (.head (siteOf q.kont) hd) := by simp [itemIn, hu, hf, hcur]
      have hkt : (resume P q out.w).kont = q.kont := by
        obtain ⟨ph, env, pay, cur, k⟩ := q
        simp only at hcur; subst hcur
        cases out.w with
        | done e res => cases ph <;> first | exact hu.elim | rfl
        | more r => cases r <;> rfl
      rw [hh]
      rw [PathIn.user hu' (by unfold Ctl.depth; rw [hkt]; exact hf)] at hp
      refine (PathIn.user hu hf).2 ?_
      revert hp
      show _ → CurPath q.cur q.kont (.head (siteOf q.kont) hd :: is)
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
        show CurPath (resumeDone P q e res).cur (resumeDone P q e res).kont is → _
        rw [hq.1, hq.2, hcur]
        rintro ⟨i₁, i₂, R, e', hp', rfl, hk⟩
        cases e with
        | normal =>
          cases hp' with
          | cut => rw [KPath.cut_iff.1 hk]; exact ⟨[_], [], [], .normal, .op, rfl, KPath.empty _ _ _⟩
          | skip => exact ⟨[_], i₂, [], .normal, .op, rfl, hk⟩
        | casFailure => exact ⟨_ :: i₁, i₂, R, e', .opAlt hp', rfl, hk⟩
      | more r' =>
        obtain ⟨y, z, args, b, rfl, rfl⟩ : ∃ y z args b, hd = .ext y b ∧ r' = .ext z args := by
          cases r with
          | core d => obtain ⟨_, _, hw', _⟩ := hout; rw [hw] at hw'; cases hw'
          | ext y b =>
            obtain ⟨z, args, rfl⟩ := hE.more _ _ _ _ _ _ _ hout hw
            cases hd with
            | ext y' b' => exact ⟨y', z, args, b', rfl, rfl⟩
            | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hreq
        show CurPath (resumeMore q _).cur (resumeMore q _).kont is → _
        unfold resumeMore; rw [hcur]
        rintro ⟨i₁, i₂, R, e', hp', rfl, hk⟩
        exact ⟨_ :: i₁, i₂, R, e', .opMore hp', rfl, hk⟩
    · exact absurd ⟨h1, h2, h3⟩ hx
    · have hh : itemIn n q = some (.create A.decl.id) := by simp [itemIn, hu, hf, hcur, hau]
      obtain ⟨pr, ow, -, hc⟩ := A.created_eq (S := st.S) (o := o) hau hreq
      have hq : resume P q out.w = { q with
          env := u.designate q.env st.S.A.length st.S.P.length, cur := .run p,
          kont := .scope { A with unit := some ⟨st.S.P.length, st.S.A.length, ow⟩ } :: q.kont } := by
        rw [outRel_core hout]
        show resumeDone P q _ _ = _
        unfold resumeDone; rw [hcur]
        obtain ⟨ph, env, pay, cur, k⟩ := q
        cases ph <;> first | (simp only at hc ⊢; rw [hc]) | exact False.elim hu
      rw [hq, PathIn.user (by exact hu) (by exact hf)] at hp
      rw [hh]
      refine (PathIn.user hu hf).2 ?_
      rw [hcur]
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      refine .inr ⟨i₁, i₂, R, e, hp, by simp [ScopeDecl.creates, hau], ?_⟩
      simp only [Activation.opened, hau, Option.isSome_some, ite_true]
      cases e <;> exact hk
    · have hh : itemIn n q = some (.fin A.decl.id e) := by simp [itemIn, hu, hf, hcur]
      have hq : resume P q out.w = { q with cur := .close w A t } := by
        rw [outRel_core hout]
        show resumeDone P q _ _ = _
        unfold resumeDone; rw [hcur]
        obtain ⟨ph, env, pay, cur, k⟩ := q
        cases ph <;> first | rfl | exact False.elim hu
      rw [hq, PathIn.user (by exact hu) (by exact hf)] at hp
      rw [hh]
      refine (PathIn.user hu hf).2 ?_
      rw [hcur]
      obtain ⟨i₁, i₂, b, hc, rfl, hk⟩ := hp
      exact ⟨_ :: i₁, i₂, b, .fin hc, rfl, hk⟩
    · have hh : itemIn n q = some (.free A.decl.id) := by simp [itemIn, hu, hf, hcur, hau]
      have hq : resume P q out.w = { q with cur := .close w { A with unit := none } [] } := by
        rw [outRel_core hout]
        show resumeDone P q (result st.S (.free u.root u.auth : Demand Θ) o).1
          (result st.S (.free u.root u.auth : Demand Θ) o).2 = _
        unfold resumeDone; rw [hcur]
        obtain ⟨ph, env, pay, cur, k⟩ := q
        cases ph <;> first | rfl | exact False.elim hu
      rw [hq, PathIn.user (by exact hu) (by exact hf)] at hp
      rw [hh]
      refine (PathIn.user hu hf).2 ?_
      rw [hcur]
      obtain ⟨i₁, i₂, b, hc, rfl, hk⟩ := hp
      have hf : Closes A.decl.id w ([] : List (Todo Θ X)) A.unit.isSome [.free A.decl.id] true := by
        rw [hau]; exact .free
      cases hc with
      | cut => exact ⟨[_], [], true, hf, by rw [show i₂ = [] from hk]; rfl, KPath.empty _ _ _⟩
      | done => exact ⟨[_], i₂, true, hf, rfl, hk⟩
    · have hh : itemIn n q = some (.call (siteOf q.kont) c') := by simp [itemIn, hu, hf, hcur]
      rw [hh]
      refine (PathIn.user hu hf).2 ?_
      rw [outRel_core hout] at hp hu'
      have hq := ctl_call (S := st.S) (ps := t.2.ceded t.1.sig) (s := t.1.frame) (o := o) hu hcur ht
      change PathIn n P (resumeDone P q _ _) is at hp
      change (resumeDone P q _ _).phase.User at hu'
      rw [hq] at hp hu'
      have hk := (PathIn.suspended hu' (k := q.kont) (by
        show (if (framesOf q.kont).length = n then some q.kont else below n q.kont) = _
        exact ite_eq_left hf)).1 hp
      rw [hcur]
      exact ⟨[_], is, [], .normal, .call, rfl, hk⟩
    · have hh : itemIn n q = none := by simp [itemIn, hcur]
      rw [hh]
      refine (PathIn.user hu hf).2 ?_
      rw [outRel_core hout] at hp hu'
      have hq := ctl_back (P := P) (e := (result st.S (I.request : Demand Θ) o).1)
        (res := (result st.S (I.request : Demand Θ) o).2) hu hcur hk
      change PathIn n P (resumeDone P q _ _) is at hp
      change (resumeDone P q _ _).phase.User at hu'
      rw [hq] at hp hu'
      have hf' : (framesOf (.frame I :: k)).length = n := by rw [← hk]; exact hf
      have : is = [] := by
        rcases back_cases (Θ := Θ) q I k with ⟨t, -, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hp
        · have hp := (PathIn.user (by exact hu) (by exact hf')).1 hp
          change CurPath q.cur _ is at hp
          rw [hcur] at hp
          obtain ⟨i₁, i₂, R, e, h₁, rfl, h₂⟩ := hp
          rw [show i₂ = [] by cases e <;> exact h₂]
          cases h₁ <;> rfl
        · exact (PathIn.left (by exact hu) (by
            show (framesOf k).length < n
            rw [← hf']; exact Nat.lt_succ_self _)).1 hp
      rw [this]; exact CurPath.empty _ _
    · have hh : itemIn n q = some (.launch (siteOf q.kont) c') := by simp [itemIn, hu, hf, hcur]
      rw [hh]
      refine (PathIn.user hu hf).2 ?_
      rw [outRel_core hout] at hp
      change PathIn n P (resumeDone P q _ _) is at hp
      rw [ctl_launch hu hcur, PathIn.user (by exact hu) (by exact hf)] at hp
      rw [hcur]
      obtain ⟨i₁, i₂, R, e, hp, rfl, hk⟩ := hp
      cases hp with
      | cut => rw [KPath.cut_iff.1 hk]; exact ⟨[_], [], [], .normal, .launch, rfl, KPath.empty _ _ _⟩
      | skip => exact ⟨[_], i₂, [], .normal, .launch, rfl, hk⟩
    · have hh : itemIn n q = none := by simp [itemIn, hcur]
      rw [hh]
      rw [outRel_core hout] at hp
      change PathIn n P (resumeDone P q _ _) is at hp
      rwa [ctl_finish hb hcur hk] at hp
  · have hh : itemIn n q = none := by simp [itemIn, hu]
    rw [hh]
    show PathIn n P q is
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
      · have h0 := hb.resolve_left id
        subst h0
        exact ⟨rfl, curPath_nil_kont ((PathIn.user (n := 0)
          (q := { phase := .entry, env := P.entryEnv, cur := .run P.entry }) trivial rfl).1 hp)⟩
    | returned => simp [request] at hr
    | completed => simp [request] at hr
    | delivered =>
      cases cur with
      | run p => cases p <;> cases k <;> cases hr; rw [outRel_core hout] at hp; exact hp
      | _ => cases hr
    | entry => exact absurd trivial hu
    | body => exact absurd trivial hu

/-- `resume_in` for the plan where the control has started. -/
theorem resume_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {q : Ctl Θ X}
    {c : Nat} {r : Req Θ X} {st : Shared} {o : Obs} {out : Out Θ X} {is : List (Item Θ X)}
    (hr : request P q = some r) (hout : OutRel E c r st o out) (hp : CtlPath P (resume P q out.w) is) :
    CtlPath P q ((itemOf q).toList ++ is) := resume_in hE (Nat.zero_le _) (.inr rfl) hr hout hp

/-- The request at the head of a control is allowed by its activation of depth `n` (B1.5). -/
theorem pending_in {n : Nat} (P : Program Θ X) (q : Ctl Θ X) (hb : q.phase.User ∨ n = 0) :
    PathIn n P q (itemIn n q).toList := by
  by_cases hu : q.phase.User ∧ q.depth = n
  · refine (PathIn.user hu.1 hu.2).2 ?_
    unfold itemIn
    simp only [hu, and_self, ite_true]
    split
    · rename_i h x alt fail hc
      rw [hc]; exact ⟨[_], [], [], .normal, .op, rfl, KPath.empty _ _ _⟩
    · rename_i c hc
      rw [hc]; exact ⟨[_], [], [], .normal, .call, rfl, KPath.empty _ _ _⟩
    · rename_i c x hc
      rw [hc]; exact ⟨[_], [], [], .normal, .launch, rfl, KPath.empty _ _ _⟩
    · rename_i A p hc
      rw [hc]
      split
      · rename_i ha
        exact .inr ⟨[], [], [], .cut, .cut _ _, by simp [ScopeDecl.creates, ha], KPath.cut_iff.2 rfl⟩
      · exact .inl rfl
    · rename_i w A e t hc
      rw [hc]; exact ⟨[_], [], false, .fin (.cut _ _ _ _), rfl, rfl⟩
    · rename_i w A hc
      rw [hc]
      split
      · rename_i ha
        exact ⟨[_], [], true, by rw [ha]; exact .free, rfl, KPath.empty _ _ _⟩
      · exact CurPath.empty _ _
    · exact CurPath.empty _ _
  · simp only [itemIn, hu, ite_false]
    exact PathIn.empty n P q fun m h => hb.resolve_left (by rw [h]; exact id)

theorem pending_path (P : Program Θ X) (q : Ctl Θ X) : CtlPath P q (itemOf q).toList := pending_in P q (.inr rfl)

/-- A context whose user code runs with an open call runs user code after its next transition (B4.6.1): the epilogue of the
entry comes when no invocation is open. -/
theorem step_user {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {c : Nat} {q q' : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q c = some q) (hu : q.phase.User) (hd : q.kont ≠ [])
    (hq' : σ'.Q c = some q') : q'.phase.User := by
  by_cases hc : a.ctx = c
  · have hend : ∀ {r}, request P q = some r → q.cur = .run .skip → q.Ending := fun hr => user_ending hu hr fun h => hd h.2.2
    cases h with
    | tau hq₀ ht =>
      cases hc
      simp only [Act.ctx] at hq hq'
      rw [hq] at hq₀; cases hq₀
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      rw [← hq', tauStep_phase ht]; exact hu
    | complete hq₀ hp =>
      cases hc
      simp only [Act.ctx] at hq
      rw [hq] at hq₀; cases hq₀
      rw [hp] at hu; exact hu.elim
    | failed hq₀ hr =>
      cases hc
      simp only [Act.ctx] at hq hq'
      rw [hq] at hq₀; cases hq₀
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      rw [← hq', (resume_phase (P := P) hu (hend hr) (.done .normal none)).2]; exact hu
    | @op d q₀ r o out hq₀ hr _ hout =>
      cases hc
      simp only [Act.ctx] at hq hq'
      rw [hq] at hq₀; cases hq₀
      have hne : ∀ e q₂, P.brings q σ.st.S out = some (e, q₂) → e ≠ d := by
        rintro e q₂ hf rfl
        exact lifeOf_ne_none.2 (Nat.lt_of_not_le fun hge => not_live_of_ge hge
          ((hσ e).1 (by rw [hq]; simp))) (brings_fresh hE hr hout hf)
      have h' : setAt σ.Q d (if out.retire then none else some (resume P q out.w)) d = some q' := by
        rw [← hq']
        unfold Config.next CtlChange.apply
        cases hf : P.brings q σ.st.S out with
        | none => rfl
        | some eq => exact (setAt_ne _ _ (Ne.symm (hne eq.1 eq.2 hf))).symm
      cases hrt : out.retire with
      | true => rw [hrt] at h'; simp [setAt] at h'
      | false =>
        rw [hrt] at h'; simp [setAt] at h'
        rw [← h', (resume_phase hu (hend hr) out.w).1]; exact hu
  · rw [step_keeps hE h hc (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp), hq] at hq'
    cases hq'; exact hu

/-- One element of the history of an execution (B1.5): the allowed sequences of the next control of `c`, for its activation of
depth `n`, follow the request that this activation performs in it, if any. -/
theorem step_in {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {c : Nat} {q : Ctl Θ X} (hσ : ControlLive σ)
    {n : Nat} (h : Step P E m σ a (.running σ')) (hq : σ.Q c = some q) (hn : n ≤ q.depth)
    (hb : q.phase.User ∨ n = 0) :
    (∀ q', σ'.Q c = some q' → ∀ hs, PathIn n P q' hs → PathIn n P q (itemAt n c (σ, a) ++ hs)) ∧
      (σ'.Q c = none → PathIn n P q (itemAt n c (σ, a))) := by
  have hemp : ∀ m, q.phase = .prep m → n = 0 := fun m h => hb.resolve_left (by rw [h]; exact id)
  have other : ∀ {d : Nat}, itemAt n c (σ, a) = [] → σ'.Q c = σ.Q c → d ≠ c →
      (∀ q', σ'.Q c = some q' → ∀ hs, PathIn n P q' hs → PathIn n P q (itemAt n c (σ, a) ++ hs)) ∧
        (σ'.Q c = none → PathIn n P q (itemAt n c (σ, a))) := by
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
      show PathIn n P q hs
      have hkeep := tauStep_frames ht
      have hu' := tauStep_phase ht
      obtain ⟨hu, hcase⟩ := tauStep_iff.1 ht
      cases hf₀ : below n q.kont with
      | some k =>
        exact (PathIn.suspended hu hf₀).2 ((PathIn.suspended (hu' ▸ hu)
          ((hkeep.2 n (by rw [hf₀]; simp)).trans hf₀)).1 hp)
      | none =>
        have hf : q.depth = n := Nat.le_antisymm (below_none.1 hf₀) hn
        have hp := (PathIn.user (hu' ▸ hu) (by unfold Ctl.depth; rw [hkeep.1]; exact hf)).1 hp
        rcases hcase with ⟨e, p, hc, rfl⟩ | ⟨env', pay', cur', k', ht', rfl⟩
        · refine (PathIn.user hu hf).2 ?_
          rw [hc]; exact open_path hp
        · exact (PathIn.user hu hf).2 (tauCur_path ht' hp)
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
      subst this; exact PathIn.empty n P q hemp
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
        | delivered => cases cur with
          | run p => cases p <;> cases k <;> cases hr
          | _ => cases hr
        | entry => trivial
        | body => trivial
      rcases request_user hu hr with ⟨hd, y, alt, fail, hcur, -⟩ | ⟨-, -, -, h⟩ |
        ⟨_, _, _, _, -, -, -, h⟩ | ⟨_, _, _, _, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨-, -, -, h⟩
      · have hq' : resumeFail q = { q with cur := .run fail } := by unfold resumeFail; rw [hcur]
        rw [hq'] at hp
        cases hf₀ : below n q.kont with
        | some k =>
          have hf : q.depth ≠ n := fun h => by rw [below_none.2 (Nat.le_of_eq h)] at hf₀; cases hf₀
          have hi : itemAt n d (σ, Act.failed d (.ext x args) lbls) = [] := by
            simp [itemAt, hq, itemIn, hf]
          rw [hi]
          exact (PathIn.suspended hu hf₀).2 ((PathIn.suspended (by exact hu) (by exact hf₀)).1 hp)
        | none =>
        have hf : q.depth = n := Nat.le_antisymm (below_none.1 hf₀) hn
        have hi : itemAt n d (σ, Act.failed d (.ext x args) lbls) = [.head (siteOf q.kont) hd] := by
          simp [itemAt, hq, itemIn, hu, hf, hcur]
        rw [hi]
        refine (PathIn.user hu hf).2 ?_
        obtain ⟨i₁, i₂, R, e', hp', rfl, hk⟩ := (PathIn.user (by exact hu) (by exact hf)).1 hp
        rw [hcur]; exact ⟨_ :: i₁, i₂, R, e', .opFail hp', rfl, hk⟩
      all_goals cases h
    · refine other (d := d) (by simp [itemAt, hdc]) (next_other (Ne.symm hdc) (by simp)) hdc
  | @op d q₀ r o out hd hr ho hout =>
    by_cases hdc : d = c
    · subst hdc
      rw [hq] at hd; cases hd
      have hi : itemAt n d (σ, Act.op d r o out.lbls ((P.brings q σ.st.S out).map Prod.fst)) =
          (itemIn n q).toList := by simp [itemAt, hq]
      rw [hi]
      have hnew : ∀ e q', P.brings q σ.st.S out = some (e, q') → e ≠ d := by
        intro e q' hf he
        subst he
        exact not_live_of_ge (Decidable.byContradiction fun hlt =>
          lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) (brings_fresh hE hr hout hf)) ((hσ e).1 (by simp [hq]))
      have hself : (σ.next d ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩
          out.st).Q d = if out.retire then none else some (resume P q out.w) := by
        unfold Config.next CtlChange.apply
        cases hf : P.brings q σ.st.S out with
        | none => simp
        | some eq => obtain ⟨e, q'⟩ := eq; simp [Ne.symm (hnew e q' hf)]
      rw [hself]
      cases hret : out.retire with
      | false =>
        refine ⟨fun q' hq' hs hp => ?_, fun hn => by simp at hn⟩
        have : q' = resume P q out.w := by simpa using hq'.symm
        subst this; exact resume_in hE hn hb hr hout hp
      | true =>
        refine ⟨fun q' hq' => by simp at hq', fun _ => ?_⟩
        have := resume_in hE hn hb hr hout (PathIn.empty n P (resume P q out.w) fun m hm =>
          hb.resolve_left fun hu => by
            by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
            · obtain ⟨ph, env, pay, cur, k⟩ := q
              obtain ⟨h₁, h₂, h₃⟩ := hx
              simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
              cases hr; rw [outRel_core hout] at hm
              have hm : (if P.status.isSome then Phase.delivered else .returned) = .prep m := hm
              cases hs : P.status <;> rw [hs] at hm <;> cases hm
            · have hx' : q.cur = .run .skip → q.Ending := user_ending hu hr hx
              rw [(resume_phase hu hx' out.w).1] at hm; rw [hm] at hu; exact hu)
        simpa using this
    · refine other (d := d) (by simp [itemAt, hdc]) (next_other (Ne.symm hdc) fun e q' hf he => ?_) hdc
      subst he
      exact not_live_of_ge (Decidable.byContradiction fun hlt =>
        lifeOf_ne_none.2 (Nat.lt_of_not_le hlt) (brings_fresh hE hr hout hf)) ((hσ e).1 (by simp [hq]))

/-- `step_in` for the plan where the control has started. -/
theorem step_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {c : Nat} {q : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q c = some q) :
    (∀ q', σ'.Q c = some q' → ∀ hs, CtlPath P q' hs → CtlPath P q (emittedAt c (σ, a) ++ hs)) ∧
      (σ'.Q c = none → CtlPath P q (emittedAt c (σ, a))) := step_in hE hσ h hq (Nat.zero_le _) (.inr rfl)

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

/-- The request at the head of the activation of depth `n` of context `c` at the end of a prefix, as an occurrence of its plan:
pending, waiting, rejected or failed (B1.2). There is none after a stop. -/
def pendingAt (n c : Nat) : RunState (Ctl Θ X) → List (Item Θ X)
  | .running σ => ((σ.Q c).bind (itemIn n)).toList
  | .stopped _ => []

/-- The request at the head of context `c` at the end of a prefix, as an occurrence of its plan: pending,
waiting, rejected or failed (B1.2). There is none after a stop. -/
abbrev pendingItem (c : Nat) (s : RunState (Ctl Θ X)) : List (Item Θ X) := pendingAt 0 c s

/-- The requests that the activation of depth `n` of context `c` can still perform from the end of a prefix (B1.5): those that
its control allows, none if it has no control or after a stop. -/
def AllowsAt (n : Nat) (P : Program Θ X) (c : Nat) : RunState (Ctl Θ X) → List (Item Θ X) → Prop
  | .running σ, is => match σ.Q c with
    | some q => PathIn n P q is
    | none => is = []
  | .stopped _, is => is = []

/-- The requests that context `c` can still perform from the end of a prefix (B1.5): those that its control
allows, none if it has no control or after a stop. -/
abbrev Allows (P : Program Θ X) (c : Nat) (s : RunState (Ctl Θ X)) (is : List (Item Θ X)) : Prop := AllowsAt 0 P c s is

/-- The activation of depth `n` of context `c` is not left in the history `h` (B4.6.1): each transition finds it open. -/
def StaysIn (n c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : Prop :=
  ∀ p ∈ h, ∀ q, p.1.Q c = some q → n ≤ q.depth

/-- B1.5, B2.8.1, B4.6.1, on every prefix of every execution that does not leave the activation of depth `n` of a context: the
requests that this activation performs, followed by any sequence that its last control allows, form a sequence allowed by its
control at the start of the prefix. The requests of its calls are not among them: each callee has its own sequence. -/
theorem run_in {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {n c : Nat} :
    ∀ {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
      {q : Ctl Θ X}, Run (Step P E m) (.running σ) h s → ControlLive σ → σ.Q c = some q →
      (q.phase.User ∨ n = 0) → StaysIn n c h →
      ∀ {is : List (Item Θ X)}, AllowsAt n P c s is → PathIn n P q (itemsAt n c h ++ is)
  | [], σ, s, q, hr, _, hq, _, _, is, ha => by
    cases hr with
    | nil => simp only [AllowsAt, hq] at ha; exact ha
  | (σ₀, a) :: h, σ, s, q, hr, hσ, hq, hb, hw, is, ha => by
    have hemp : ∀ m, q.phase = .prep m → n = 0 := fun m h => hb.resolve_left (by rw [h]; exact id)
    cases hr with
    | @cons _ _ s₁ _ _ hs hr =>
      show PathIn n P q (itemAt n c (σ₀, a) ++ itemsAt n c h ++ is)
      rw [List.append_assoc]
      cases s₁ with
      | stopped σ₁ =>
        obtain ⟨rfl, rfl⟩ := hr.stopped
        cases hs with
        | trap | exhausted => rw [show is = [] from ha]; exact PathIn.empty n P q hemp
      | running σ₁ =>
        have hσ₁ := controlLive_step hE hσ hs
        have hn : n ≤ q.depth := hw _ (.head _) q hq
        obtain ⟨h₁, h₂⟩ := step_in hE hσ hs hq hn hb
        cases hq₁ : σ₁.Q c with
        | some q₁ => 
          refine h₁ q₁ hq₁ _ (run_in hE hr hσ₁ hq₁ ?_ (fun p hp => hw p (.tail _ hp)) ha)
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · exact .inr h0
          · refine .inl (step_user hE hσ hs hq (hb.resolve_right (Nat.ne_of_gt h0)) (fun hk => ?_) hq₁)
            rw [Ctl.depth, hk] at hn; exact absurd h0 (Nat.not_lt.2 hn)
        | none =>
          have hnil : itemsAt n c h ++ is = [] := by
            have hdone : lifeOf σ₁.st.S c = some .done := by
              have hreg := step_registered hE hs (d := c)
                (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp)
              cases hl : lifeOf σ₁.st.S c with
              | none => exact absurd hl hreg
              | some x => cases x with
                | done => rfl
                | live => exact absurd hq₁ ((hσ₁ c).2 (live_iff_life.2 hl))
            clear h₁ h₂ hs hq₁ hw
            induction h generalizing σ₁ with
            | nil =>
              cases hr with
              | nil =>
                have hn : σ₁.Q c = none := by
                  cases hc : σ₁.Q c with
                  | none => rfl
                  | some q' =>
                    have := live_iff_life.1 ((hσ₁ c).1 (by simp [hc]))
                    rw [hdone] at this; cases this
                simp only [AllowsAt, hn] at ha; exact ha
            | cons x h ih =>
              cases hr with
              | @cons _ b s₂ _ _ hs' hr' =>
                have hn : σ₁.Q c = none := by
                  cases hc : σ₁.Q c with
                  | none => rfl
                  | some q' =>
                    have := live_iff_life.1 ((hσ₁ c).1 (by simp [hc]))
                    rw [hdone] at this; cases this
                have h0 : itemAt n c (σ₁, b) = [] := by
                  cases b <;> simp only [itemAt] <;> try rfl
                  all_goals split
                  all_goals first | rfl | (rename_i he; subst he; simp [hn])
                show itemAt n c (σ₁, b) ++ itemsAt n c h ++ is = []
                rw [h0]
                cases s₂ with
                | stopped σ₂ => obtain ⟨rfl, rfl⟩ := hr'.stopped; exact ha
                | running σ₂ =>
                  exact ih σ₂ hr' (controlLive_step hE hσ₁ hs') (step_dead hE hs' hdone)
          rw [hnil, List.append_nil]; exact h₂ hq₁

/-- B1.5, B2.8.1, on every prefix of every execution: the requests that a context performs, followed by
any sequence that its last control allows, form a sequence allowed by its control at the start of the
prefix. -/
theorem run_allowed {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat} :
    ∀ {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
      {q : Ctl Θ X}, Run (Step P E m) (.running σ) h s → ControlLive σ → σ.Q c = some q →
      ∀ {is : List (Item Θ X)}, Allows P c s is → CtlPath P q (emitted c h ++ is) :=
  fun hr hσ hq _ ha => run_in hE hr hσ hq (.inr rfl) (fun _ _ _ _ => Nat.zero_le _) ha

/-- The user code of a context stays in user code as long as its activation of depth `n > 0` is not left (B4.6.1). -/
theorem run_user {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {n c : Nat} (hn : n ≠ 0) :
    ∀ {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
      {q : Ctl Θ X}, Run (Step P E m) (.running σ) h s → ControlLive σ → σ.Q c = some q → q.phase.User →
      StaysIn n c h → ∀ σ' q', s = .running σ' → σ'.Q c = some q' → q'.phase.User
  | [], σ, s, q, hr, _, hq, hu, _ => by
    cases hr
    intro σ' q' h hq'; cases h
    rw [hq] at hq'; cases hq'; exact hu
  | (σ₀, a) :: h, σ, s, q, hr, hσ, hq, hu, hw => by
    intro σ' q' he hq'
    cases hr with
    | @cons _ _ s₁ _ _ hs hr =>
      cases s₁ with
      | stopped σ₁ => obtain ⟨-, rfl⟩ := hr.stopped; cases he
      | running σ₁ =>
        have hσ₁ := controlLive_step hE hσ hs
        have hd : q.kont ≠ [] := fun hk => by
          have := hw _ (.head _) q hq
          rw [Ctl.depth, hk] at this
          exact hn (Nat.le_zero.1 this)
        cases hq₁ : σ₁.Q c with
        | some q₁ =>
          exact run_user hE hn hr hσ₁ hq₁ (step_user hE hσ hs hq hu hd hq₁) (fun p hp => hw p (.tail _ hp)) σ' q' he hq'
        | none =>
          exfalso
          have hdone : lifeOf σ₁.st.S c = some .done := by
            have hreg := step_registered hE hs (d := c)
              (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp)
            cases hl : lifeOf σ₁.st.S c with
            | none => exact absurd hl hreg
            | some x => cases x with
              | done => rfl
              | live => exact absurd hq₁ ((hσ₁ c).2 (live_iff_life.2 hl))
          have key : ∀ {h : List (Config (Ctl Θ X) × Act Θ X)} {σ₁ : Config (Ctl Θ X)}, Run (Step P E m) (.running σ₁) h s →
              ControlLive σ₁ → lifeOf σ₁.st.S c = some .done → False := by
            intro h
            induction h with
            | nil =>
              intro σ₁ hr hl hd
              cases hr; cases he
              have := live_iff_life.1 ((hl c).1 (by simp [hq']))
              rw [hd] at this; cases this
            | cons x h ih =>
              intro σ₁ hr hl hd
              cases hr with
              | @cons _ b s₂ _ _ hs' hr' =>
                cases s₂ with
                | stopped σ₂ => obtain ⟨-, rfl⟩ := hr'.stopped; cases he
                | running σ₂ => exact ih hr' (controlLive_step hE hl hs') (step_dead hE hs' hd)
          exact key hr hσ₁ hdone

/-- What the last control allows (B1.5): nothing more, or the request at its head. -/
theorem AllowsAt.pending {n : Nat} (P : Program Θ X) (c : Nat) (s : RunState (Ctl Θ X))
    (hp : n ≠ 0 → ∀ σ q, s = .running σ → σ.Q c = some q → q.phase.User) :
    AllowsAt n P c s [] ∧ AllowsAt n P c s (pendingAt n c s) := by
  cases s with
  | stopped => exact ⟨rfl, rfl⟩
  | running σ =>
    unfold AllowsAt pendingAt
    simp only
    cases h : σ.Q c with
    | none => exact ⟨trivial, rfl⟩
    | some q =>
      have hb : q.phase.User ∨ n = 0 := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact .inr h0
        · exact .inl (hp (Nat.ne_of_gt h0) σ q rfl h)
      exact ⟨PathIn.empty n P q fun m hm => hb.resolve_left (by rw [hm]; exact id), pending_in P q hb⟩

theorem Allows.empty (P : Program Θ X) (c : Nat) (s : RunState (Ctl Θ X)) : Allows P c s [] :=
  (AllowsAt.pending P c s fun h => absurd rfl h).1

theorem Allows.pending (P : Program Θ X) (c : Nat) (s : RunState (Ctl Θ X)) :
    Allows P c s (pendingItem c s) := (AllowsAt.pending P c s fun h => absurd rfl h).2

/-- B1.5, B2.8.1, B4.6.1, on every prefix of every execution that does not leave an invocation: when the control of a context is
at the start of the code `p` of this invocation, whose depth is `n`, the requests that it performs form an allowed sequence
of `p`, and so do these requests followed by the one at its head. This is `run_order` for each activation, at every depth of
the recursion. -/
theorem run_order_in {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat} {p : Plan Θ X}
    {I : Invocation} {k : List (Kont Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ) (hq : σ.Q c = some q)
    (hu : q.phase.User) (hc : q.cur = .run p) (hk : q.kont = .frame I :: k) (hn : q.depth = n) (hw : StaysIn n c h) :
    (∃ R e, Path none p (itemsAt n c h) R e) ∧ ∃ R e, Path none p (itemsAt n c h ++ pendingAt n c s) R e := by
  have h0 : n ≠ 0 := by rw [← hn, Ctl.depth, hk]; exact Nat.succ_ne_zero _
  have ha := AllowsAt.pending (n := n) P c s fun _ σ' q' he hq' => run_user hE h0 hr hσ hq hu hw σ' q' he hq'
  have key : ∀ {is}, PathIn n P q is → ∃ R e, Path none p is R e := fun h => by
    have h := (PathIn.user hu hn).1 h
    rw [hc, hk] at h; exact curPath_frame h
  exact ⟨key (by simpa using run_in hE hr hσ hq (.inl hu) hw ha.1), key (run_in hE hr hσ hq (.inl hu) hw ha.2)⟩

/-- B1.5, B2.8.1, on every prefix of every execution: the requests that a context performs form a sequence
allowed by its control at the start of the prefix, and so do these requests followed by the one at its
head, whatever its class. The interleaving with the other contexts, the observations and the end of the
prefix are arbitrary; a prefix that waits, is illegal, stops or diverges later is included. -/
theorem run_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) :
    CtlPath P q (emitted c h) ∧ CtlPath P q (emitted c h ++ pendingItem c s) :=
  ⟨by simpa using run_allowed hE hr hσ hq (Allows.empty P c s),
    run_allowed hE hr hσ hq (Allows.pending P c s)⟩

/-- `run_order` for the operation heads alone (B1.5): those that a context issues are, on every prefix, the
heads of a sequence allowed by its control. -/
theorem run_order_heads {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) : ∃ is, CtlPath P q is ∧ issued c h = is.filterMap Item.head? :=
  ⟨_, (run_order hE hr hσ hq).1, issued_eq c h⟩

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

/-- The requests allowed for operands in presentation order, up to the first one that does not complete
normally (B1.5; B1.4.2–5: a failed, stopped or pending subevaluation supplies no normal input). -/
inductive OpsPath (s : Option Nat) :
    List (Operand Θ X) → List (Item Θ X) → List (Action Θ X) → Leave → Prop where
  | nil : OpsPath s [] [] [] .normal
  | stop {o : Operand Θ X} {ops : List (Operand Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)}
      {e : Leave} : Path s o.plan is R e → e ≠ .normal → OpsPath s (o :: ops) is R e
  | next {o : Operand Θ X} {ops : List (Operand Θ X)} {is is' : List (Item Θ X)}
      {R R' : List (Action Θ X)} {e : Leave} : Path s o.plan is R .normal → OpsPath s ops is' R' e →
      OpsPath s (o :: ops) (is ++ is') (R' ++ R) e

/-- B1.5: the requests allowed by a construction are those of its operands in presentation order, then,
once all have completed normally, those of what follows them. -/
theorem operands_order {s : Option Nat} {ops : List (Operand Θ X)} {p : Plan Θ X}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path s (present ops p) is R e) :
    (e ≠ .normal ∧ OpsPath s ops is R e) ∨ ∃ i₁ i₂ R₁ R₂, OpsPath s ops i₁ R₁ .normal ∧
      Path s p i₂ R₂ e ∧ is = i₁ ++ i₂ ∧ R = R₂ ++ R₁ := by
  induction ops generalizing is R with
  | nil => exact .inr ⟨[], is, [], R, .nil, h, rfl, by simp⟩
  | cons o ops ih =>
    cases h with
    | cut => exact .inl ⟨by simp, .stop (.cut _ _) (by simp)⟩
    | seqLeft he hp => exact .inl ⟨he, .stop hp he⟩
    | seqRight hp hq =>
      rcases ih hq with ⟨he, hq'⟩ | ⟨i₁, i₂, R₁, R₂, hq', hp', rfl, rfl⟩
      · exact .inl ⟨he, .next hp hq'⟩
      · exact .inr ⟨_, i₂, _, R₂, .next hp hq', hp', by simp, by simp⟩

/-! ## Source constructions and their elaboration (B1.5; B1.7, first judgment) -/

variable (Θ) in
/-- The represented source operations with a fixed operand order (B1.4.2–8, B1.5): the designation of the
accessed place, then the content or the other operands. O4 takes its source, then its destination (S1 §63);
O5 its result, then its anchor (S1 §64); O8 its authority, then its target (S1 §65); O16 the place, then the
obligation (S1 §75). An O2 takes the designation of its source, then the places of its regions, whose
numbers are declared (S1 §61). -/
inductive Form where
  | readV
  | follow (s : UnitShape)
  | write
  | endV
  | observe (ord : MemOrder)
  | store (ord : Option MemOrder)
  | rmw (ord : MemOrder) (f : Θ.ModOp)
  | join
  | derive (m : Mode)
  | release
  | split (ns : List Nat)
  | transfer
  | depend
  | install
  | pin
  | unpin

/-- The consecutive groups of `l` of the sizes `ns`, if they make up `l` (S1 §61: the declared regions). -/
def groups {α : Type} : List Nat → List α → Option (List (List α))
  | [], [] => some []
  | [], _ :: _ => none
  | n :: ns, l => if n ≤ l.length then (groups ns (l.drop n)).map (l.take n :: ·) else none

theorem groups_sizes {α : Type} : ∀ {ns : List Nat} {l : List α} {gs : List (List α)},
    groups ns l = some gs → gs.map List.length = ns ∧ gs.flatten = l
  | [], [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | n :: ns, l, _, h => by
    unfold groups at h
    split at h
    · rename_i hn
      obtain ⟨gs, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨e₁, e₂⟩ := groups_sizes h'
      exact ⟨by simp [e₁, Nat.min_eq_left hn], by simp [e₂]⟩
    · cases h

/-- The head of a source operation from its operands in the order of B1.5. -/
def Form.head : Form Θ → List Opd → Option (Head Θ X)
  | .readV, [d] => some (.readV d)
  | .follow s, [d] => some (.follow d s)
  | .write, [d, e] => some (.write d e)
  | .endV, [d] => some (.endV d)
  | .observe ord, [d] => some (.observe d ord)
  | .store ord, [d, e] => some (.store d ord e)
  | .rmw ord f, d :: args => some (.rmw d ord f args)
  | .join, [t] => some (.join t)
  | .derive m, [d] => some (.derive d m)
  | .release, [d] => some (.release d)
  | .split ns, d :: ps => (groups ns ps).map (.split d)
  | .transfer, [s, d] => some (.transfer s d)
  | .depend, [d, x] => some (.depend d x)
  | .install, [x, d] => some (.install x d)
  | .pin, [d] => some (.pin d)
  | .unpin, [d, t] => some (.unpin d t)
  | _, _ => none

/-- Whether a source operation completes with a value (B1.1.4). -/
def Form.valued : Form Θ → Bool
  | .readV | .follow _ | .observe _ | .rmw _ _ | .derive _ | .split _ | .pin => true
  | _ => false

mutual

/-- The represented source constructions (B1.4, B1.5): a literal and a bound local name; the designation of a
region of a bound O2 (S1 §61); a pure operation
with its declared slots and its arguments in presentation order; an operation of fixed operand
order; a CAS that binds the observed value and evaluates one of two continuations by its actual
branch (B1.2); a conditional evaluation; and the evaluation of a construction whose result is bound
to a name, or discarded, before another one. This abstract syntax fixes no spelling. -/
inductive Src (Θ : Contracts) where
  | value (τ : Θ.LTy) (v : LVal)
  | name (x : Nat)
  | part (x i : Nat)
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
  | .part x i, n => some (.skip, some (.nth (nameVar x) i), n)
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
  | .follow _ s => .op (.follow s)
  | .write _ _ => .op .write
  | .endV _ => .op .endV
  | .observe _ ord => .op (.observe ord)
  | .store _ ord _ => .op (.store ord)
  | .rmw _ ord f _ => .op (.rmw ord f)
  | .cas _ _ _ q _ _ => .cas q
  | .join _ => .op .join
  | .derive _ m => .op (.derive m)
  | .release _ => .op .release
  | .split _ rs => .op (.split (rs.map List.length))
  | .transfer _ _ => .op .transfer
  | .depend _ _ => .op .depend
  | .install _ _ => .op .install
  | .pin _ => .op .pin
  | .unpin _ _ => .op .unpin
  | .fin _ | .mutex _ | .ext _ _ => .other

/-- The operations of the subconstruction at the position `j`, seen from the whole. An occurrence is the path
that leads to it in the syntax, so that two operations of the same kind stay distinct: the arguments of
an operation are under `0`; those of `Args.cons` are its first argument, `0`, and the others, `1`; the
other subconstructions are numbered in the order of the syntax. -/
def under (j : Nat) (os : List (List Nat × Kind Θ)) : List (List Nat × Kind Θ) :=
  os.map fun o => (j :: o.1, o.2)

mutual

/-- The order of B1.5 stated on source constructions, independently of elaboration: `Evals s os done`
when the evaluation of `s` can have issued exactly the operations `os`, in this order, each with its
occurrence and its kind, and, if `done`, can have completed with them. The arguments come first, in
presentation order, whatever the slots and the declared layout; the designation of a destination comes
before the content; an operation follows its operands; only the selected alternative issues
operations. -/
inductive Evals : Src Θ → List (List Nat × Kind Θ) → Bool → Prop where
  | cut (s : Src Θ) : Evals s [] false
  | before {s : Src Θ} {os : List (List Nat × Kind Θ)} : Evals s os true → Evals s os false
  | value {τ : Θ.LTy} {v : LVal} : Evals (.value τ v) [([], .value τ v)] true
  | name {x : Nat} : Evals (.name x) [] true
  | part {x i : Nat} : Evals (.part x i) [] true
  | pureArgs {f : Θ.PureOp} {slots : List Nat} {args : Args Θ} {os : List (List Nat × Kind Θ)}
      {b : Bool} : ArgsEvals args os b → Evals (.pure f slots args) (under 0 os) false
  | pure {f : Θ.PureOp} {slots : List Nat} {args : Args Θ} {os : List (List Nat × Kind Θ)} :
      ArgsEvals args os true → Evals (.pure f slots args) (under 0 os ++ [([], .pure f)]) true
  | opArgs {h : Form Θ} {args : Args Θ} {os : List (List Nat × Kind Θ)} {b : Bool} :
      ArgsEvals args os b → Evals (.op h args) (under 0 os) false
  | op {h : Form Θ} {args : Args Θ} {os : List (List Nat × Kind Θ)} :
      ArgsEvals args os true → Evals (.op h args) (under 0 os ++ [([], .op h)]) true
  | casArgs {x : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {args : Args Θ} {a b : Src Θ}
      {os : List (List Nat × Kind Θ)} {d : Bool} : ArgsEvals args os d →
      Evals (.cas x sc fl q args a b) (under 0 os) false
  | casLeft {x : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {args : Args Θ} {a b : Src Θ}
      {os os' : List (List Nat × Kind Θ)} {d : Bool} : ArgsEvals args os true → Evals a os' d →
      Evals (.cas x sc fl q args a b) (under 0 os ++ ([], .cas q) :: under 1 os') d
  | casRight {x : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {args : Args Θ} {a b : Src Θ}
      {os os' : List (List Nat × Kind Θ)} {d : Bool} : ArgsEvals args os true → Evals b os' d →
      Evals (.cas x sc fl q args a b) (under 0 os ++ ([], .cas q) :: under 2 os') d
  | selectTest {t a b : Src Θ} {os : List (List Nat × Kind Θ)} {d : Bool} : Evals t os d →
      Evals (.select t a b) (under 0 os) false
  | selectLeft {t a b : Src Θ} {os os' : List (List Nat × Kind Θ)} {d : Bool} : Evals t os true →
      Evals a os' d → Evals (.select t a b) (under 0 os ++ under 1 os') d
  | selectRight {t a b : Src Θ} {os os' : List (List Nat × Kind Θ)} {d : Bool} : Evals t os true →
      Evals b os' d → Evals (.select t a b) (under 0 os ++ under 2 os') d
  | bindFirst {x : Option Nat} {a b : Src Θ} {os : List (List Nat × Kind Θ)} {d : Bool} :
      Evals a os d → Evals (.bind x a b) (under 0 os) false
  | bind {x : Option Nat} {a b : Src Θ} {os os' : List (List Nat × Kind Θ)} {d : Bool} :
      Evals a os true → Evals b os' d → Evals (.bind x a b) (under 0 os ++ under 1 os') d

/-- The arguments in presentation order (B1.5). -/
inductive ArgsEvals : Args Θ → List (List Nat × Kind Θ) → Bool → Prop where
  | nil : ArgsEvals .nil [] true
  | stop {n : Nat} {s : Src Θ} {rest : Args Θ} {os : List (List Nat × Kind Θ)} : Evals s os false →
      ArgsEvals (.cons n s rest) (under 0 os) false
  | next {n : Nat} {s : Src Θ} {rest : Args Θ} {os os' : List (List Nat × Kind Θ)} {b : Bool} :
      Evals s os true → ArgsEvals rest os' b → ArgsEvals (.cons n s rest) (under 0 os ++ under 1 os') b

end

mutual

/-- The head that an occurrence issues when the construction is elaborated from the temporary `n`: that of
its operation, on the operands that carry the results of its own arguments (B1.4.2–5, B1.5). -/
def Src.occ : Src Θ → Nat → List Nat → Option (Head Θ X)
  | .value τ v, _, [] => some (.value τ v)
  | .pure f slots args, n, [] => (args.elab (X := X) n).bind fun t => (arrange slots t.1).map (.pure f ·)
  | .pure _ _ args, n, 0 :: π => args.occ n π
  | .op h args, n, [] => (args.elab (X := X) n).bind fun t => h.head (t.1.map (·.opd))
  | .op _ args, n, 0 :: π => args.occ n π
  | .cas _ sc fl q args _ _, n, [] => (args.elab (X := X) n).bind fun t => match t.1.map (·.opd) with
    | [d, e, r] => some (.cas d sc fl q e r)
    | _ => none
  | .cas _ _ _ _ args _ _, n, 0 :: π => args.occ n π
  | .cas _ _ _ _ args a _, n, 1 :: π => (args.elab (X := X) n).bind fun t => a.occ (t.2 + 1) π
  | .cas _ _ _ _ args a b, n, 2 :: π => (args.elab (X := X) n).bind fun t =>
      (a.elab (X := X) (t.2 + 1)).bind fun pa => b.occ pa.2.2 π
  | .select t _ _, n, 0 :: π => t.occ n π
  | .select t a _, n, 1 :: π => (t.elab (X := X) n).bind fun pt => a.occ (pt.2.2 + 1) π
  | .select t a b, n, 2 :: π => (t.elab (X := X) n).bind fun pt =>
      (a.elab (X := X) (pt.2.2 + 1)).bind fun pa => b.occ pa.2.2 π
  | .bind _ a _, n, 0 :: π => a.occ (n + 1) π
  | .bind _ a b, n, 1 :: π => (a.elab (X := X) (n + 1)).bind fun pa => b.occ pa.2.2 π
  | _, _, _ => none

/-- The same for arguments. -/
def Args.occ : Args Θ → Nat → List Nat → Option (Head Θ X)
  | .cons _ s _, n, 0 :: π => s.occ n π
  | .cons _ s rest, n, 1 :: π => (s.elab (X := X) n).bind fun t => rest.occ t.2.2 π
  | _, _, _ => none

end

/-- The requests `is`, issued in the scope or region `i`, are those of the occurrences `os`, one for one and
in the same order: each is the head that `occ` gives to its occurrence, of the same kind. -/
def Emits (i : Option Nat) (occ : List Nat → Option (Head Θ X)) (is : List (Item Θ X))
    (os : List (List Nat × Kind Θ)) : Prop :=
  is.map (fun it => (some it, it.head?.map Head.kind)) =
    os.map fun o => ((occ o.1).map (.head i), some o.2)

theorem Emits.nil {i : Option Nat} {occ : List Nat → Option (Head Θ X)} : Emits i occ [] [] := rfl

theorem Emits.append {i : Option Nat} {occ : List Nat → Option (Head Θ X)} {is is' : List (Item Θ X)}
    {os os' : List (List Nat × Kind Θ)} (h : Emits i occ is os) (h' : Emits i occ is' os') :
    Emits i occ (is ++ is') (os ++ os') := by
  unfold Emits at *; rw [List.map_append, List.map_append, h, h']

theorem Emits.one {i : Option Nat} {occ : List Nat → Option (Head Θ X)} {π : List Nat}
    {hd : Head Θ X} {κ : Kind Θ} (h : occ π = some hd) (hk : hd.kind = κ) :
    Emits i occ [.head i hd] [(π, κ)] := by simp [Emits, h, hk, Item.head?]

theorem Emits.under {i : Option Nat} {occ occ' : List Nat → Option (Head Θ X)} {j : Nat}
    {is : List (Item Θ X)} {os : List (List Nat × Kind Θ)} (h : Emits i occ is os)
    (e : ∀ π, occ' (j :: π) = occ π) : Emits i occ' is (under j os) := by
  unfold Emits at *; rw [h]; simp [Ern.ControlFlow.under, List.map_map, Function.comp_def, e]

/-- The kinds of the operations are those of their occurrences. -/
theorem Emits.kinds {i : Option Nat} {occ : List Nat → Option (Head Θ X)} {is : List (Item Θ X)}
    {os : List (List Nat × Kind Θ)} (h : Emits i occ is os) :
    (is.filterMap Item.head?).map Head.kind = os.map Prod.snd := by
  induction is generalizing os with
  | nil => cases os with
    | nil => rfl
    | cons => simp [Emits] at h
  | cons it is ih => cases os with
    | nil => simp [Emits] at h
    | cons o os =>
      simp only [Emits, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, h₁⟩, h⟩ := h
      obtain ⟨hd, h₂, h₃⟩ := Option.map_eq_some_iff.1 h₁
      simp [h₂, h₃, ih h]

/-- The leaves of a plan as completion of a source construction. -/
def Leave.done : Leave → Bool
  | .normal => true
  | _ => false

@[simp] theorem Leave.done_normal : Leave.normal.done = true := rfl
@[simp] theorem Leave.done_cut : Leave.cut.done = false := rfl

theorem Evals.weaken {s : Src Θ} {os : List (List Nat × Kind Θ)} {d : Bool} (h : Evals s os d) :
    Evals s os false := by
  cases d with
  | false => exact h
  | true => exact .before h

/-- The requests of an operation without a continuation of its own (B1.2). -/
theorem op_path {i : Option Nat} {hd : Head Θ X} (hn : ∀ x args, hd ≠ .ext x args) {x : Option Nat}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (h : Path i (.op hd x .skip .skip) is R e) :
    R = [] ∧ ((is = [] ∧ e = .cut) ∨ (is = [.head i hd] ∧ (e = .cut ∨ e = .normal))) := by
  cases h with
  | cut => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | op => exact ⟨rfl, .inr ⟨rfl, .inr rfl⟩⟩
  | opAlt h => cases h with
    | cut => exact ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | skip => exact ⟨rfl, .inr ⟨rfl, .inr rfl⟩⟩
  | opFail h => cases h with
    | cut => exact ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | skip => exact ⟨rfl, .inr ⟨rfl, .inr rfl⟩⟩
  | opMore => exact absurd rfl (hn _ _)

/-- The requests of a delivered alternative (B1.2): those of the alternative, which leaves by the transfer
to its target once completed. -/
theorem deliver_path {i : Option Nat} {n : Nat} {p : Plan Θ X} {o : Option Opd} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave} (h : Path i (deliver n p o) is R e) :
    (e ≠ .normal ∧ Path i p is R e) ∨ (Path i p is R .normal ∧ (e = .transfer n ∨ e = .cut)) := by
  cases h with
  | cut => exact .inl ⟨by simp, .cut _ _⟩
  | seqLeft he hp => exact .inl ⟨he, hp⟩
  | seqRight hp hq =>
    cases hq with
    | cut => exact .inr ⟨by simpa using hp, .inr rfl⟩
    | exit => exact .inr ⟨by simpa using hp, .inl rfl⟩

/-- What a plan allows, compared with what B1.5 allows for a construction elaborated from the temporary `n`:
the requests are those of the occurrences, in the same order; it registers no action, and is left by no
transfer. -/
def Conforms (s : Src Θ) (n : Nat) (p : Plan Θ X) : Prop := ∀ i is R e, Path i p is R e →
  ∃ os, Evals s os e.done ∧ Emits i (s.occ n) is os ∧ R = [] ∧ ∀ w, e ≠ .transfer w

/-- An alternative delivered to `n` (B1.2): its operations, and how it leaves. -/
theorem deliver_conforms {i : Option Nat} {n k : Nat} {s : Src Θ} {p : Plan Θ X}
    (hp : Conforms s k p) {o : Option Opd} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (h : Path i (deliver n p o) is R e) : ∃ os, Emits i (s.occ k) is os ∧ R = [] ∧
      ((e = .cut ∧ Evals s os false) ∨ (e = .transfer n ∧ Evals s os true)) := by
  rcases deliver_path h with ⟨he, h'⟩ | ⟨h', rfl | rfl⟩
  · obtain ⟨os, h₁, h₂, h₃, h₄⟩ := hp _ _ _ _ h'
    cases e with
    | cut => exact ⟨os, h₂, h₃, .inl ⟨rfl, h₁⟩⟩
    | normal => exact absurd rfl he
    | transfer w => exact absurd rfl (h₄ w)
  · obtain ⟨os, h₁, h₂, h₃, -⟩ := hp _ _ _ _ h'; exact ⟨os, h₂, h₃, .inr ⟨rfl, h₁⟩⟩
  · obtain ⟨os, h₁, h₂, h₃, -⟩ := hp _ _ _ _ h'; exact ⟨os, h₂, h₃, .inl ⟨rfl, h₁.weaken⟩⟩

theorem Form.head_kind {h : Form Θ} {os : List Opd} {hd : Head Θ X} (e : h.head os = some hd) :
    hd.kind = .op h ∧ ∀ x args, hd ≠ .ext x args := by
  unfold Form.head at e
  split at e
  case h_11 ns d ps =>
    obtain ⟨gs, hg, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨by simp [Head.kind, (groups_sizes hg).1], by simp⟩
  all_goals first | cases e; exact ⟨rfl, by simp⟩ | cases e

mutual

/-- B1.5; B1.7, first judgment: the requests allowed by the plan that elaboration gives to a
construction are, occurrence by occurrence and in order, those that B1.5 allows for the construction; the
plan registers no action and is left by no transfer. -/
theorem Src.elab_order : ∀ (s : Src Θ) (n : Nat) {t : Plan Θ X × Option Opd × Nat},
    s.elab n = some t → Conforms s n t.1
  | .value τ v, n, t, h => by
    simp only [Src.elab, Option.some.injEq] at h
    subst h; intro i is R e hp
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ := op_path (by simp) hp
    · exact ⟨[], .cut _, .nil, rfl, by simp⟩
    · exact ⟨_, .before .value, .one rfl rfl, rfl, by simp⟩
    · exact ⟨_, .value, .one rfl rfl, rfl, by simp⟩
  | .name x, n, t, h => by
    simp only [Src.elab, Option.some.injEq] at h
    subst h; intro i is R e hp
    cases hp with
    | cut => exact ⟨[], .cut _, .nil, rfl, by simp⟩
    | skip => exact ⟨[], .name, .nil, rfl, by simp⟩
  | .part x i, n, t, h => by
    simp only [Src.elab, Option.some.injEq] at h
    subst h; intro i is R e hp
    cases hp with
    | cut => exact ⟨[], .cut _, .nil, rfl, by simp⟩
    | skip => exact ⟨[], .part, .nil, rfl, by simp⟩
  | .pure f slots args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨ops, k⟩, ha, os, hs, rfl⟩ := h
    have h0 : ∀ π, (Src.pure f slots args).occ (X := X) n (0 :: π) = args.occ n π := fun π => by
      simp [Src.occ]
    have h1 : (Src.pure f slots args).occ (X := X) n [] = some (.pure f os) := by
      simp [Src.occ, ha, hs]
    intro i is R e hp
    rcases operands_order hp with ⟨he, h₁⟩ | ⟨i₁, i₂, R₁, R₂, hp₁, hp₂, rfl, rfl⟩
    · obtain ⟨os', h', hm, hR, ht⟩ := args.elab_order n ha _ _ _ _ h₁
      cases e with
      | normal => exact absurd rfl he
      | _ => exact ⟨_, .pureArgs h', hm.under h0, hR, ht⟩
    · obtain ⟨os', h', hm, rfl, -⟩ := args.elab_order n ha _ _ _ _ hp₁
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ := op_path (by simp) hp₂
      · exact ⟨_, .pureArgs h', by simpa using hm.under h0, rfl, by simp⟩
      · exact ⟨_, .before (.pure h'), (hm.under h0).append (.one h1 rfl), rfl, by simp⟩
      · exact ⟨_, .pure h', (hm.under h0).append (.one h1 rfl), rfl, by simp⟩
  | .op h' args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨ops, k⟩, ha, hd, hh, rfl⟩ := h
    obtain ⟨hk, hx⟩ := Form.head_kind hh
    have h0 : ∀ π, (Src.op h' args).occ (X := X) n (0 :: π) = args.occ n π := fun π => by
      simp [Src.occ]
    have h1 : (Src.op h' args).occ (X := X) n [] = some hd := by simp only [Src.occ, ha]; exact hh
    intro i is R e hp
    rcases operands_order hp with ⟨he, h₁⟩ | ⟨i₁, i₂, R₁, R₂, hp₁, hp₂, rfl, rfl⟩
    · obtain ⟨os', h', hm, hR, ht⟩ := args.elab_order n ha _ _ _ _ h₁
      cases e with
      | normal => exact absurd rfl he
      | _ => exact ⟨_, .opArgs h', hm.under h0, hR, ht⟩
    · obtain ⟨os', h', hm, rfl, -⟩ := args.elab_order n ha _ _ _ _ hp₁
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ := op_path hx hp₂
      · exact ⟨_, .opArgs h', by simpa using hm.under h0, rfl, by simp⟩
      · exact ⟨_, .before (.op h'), (hm.under h0).append (.one h1 hk), rfl, by simp⟩
      · exact ⟨_, .op h', (hm.under h0).append (.one h1 hk), rfl, by simp⟩
  | .cas x sc fl q args a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ops, k⟩, ha, h⟩ := h
    split at h
    · rename_i d r u hops
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨pa, hpa, pb, hpb, h⟩ := h
      split at h
      · cases h
        have ca := a.elab_order _ hpa
        have cb := b.elab_order _ hpb
        have h0 : ∀ π, (Src.cas x sc fl q args a b).occ (X := X) n (0 :: π) = args.occ n π :=
          fun π => by simp [Src.occ]
        have h1 : (Src.cas x sc fl q args a b).occ (X := X) n [] = some (.cas d sc fl q r u) := by
          simp only at hops; simp [Src.occ, ha, hops]
        have h2 : ∀ π, (Src.cas x sc fl q args a b).occ (X := X) n (1 :: π) = a.occ (k + 1) π :=
          fun π => by simp [Src.occ, ha]
        have h3 : ∀ π, (Src.cas x sc fl q args a b).occ (X := X) n (2 :: π) = b.occ pa.2.2 π :=
          fun π => by simp [Src.occ, ha, hpa]
        intro i is R e hp
        rcases operands_order hp with ⟨he, h₁⟩ | ⟨i₁, i₂, R₁, R₂, hp₁, hp₂, rfl, rfl⟩
        · obtain ⟨os', h', hm, hR, ht⟩ := args.elab_order n ha _ _ _ _ h₁
          cases e with
          | normal => exact absurd rfl he
          | _ => exact ⟨_, .casArgs h', hm.under h0, hR, ht⟩
        · obtain ⟨os', h', hm, rfl, -⟩ := args.elab_order n ha _ _ _ _ hp₁
          have hm := hm.under h0
          -- the sequences of the protected part, before its target
          have inner : ∀ {is R e}, Path i (.seq (.op (.cas d sc fl q r u) (some (nameVar x))
              (deliver k pb.1 pb.2.1) .skip) (deliver k pa.1 pa.2.1)) is R e →
              ∃ os, Emits i ((Src.cas x sc fl q args a b).occ n) (i₁ ++ is) os ∧ R = [] ∧
              ((e = .cut ∧ Evals (.cas x sc fl q args a b) os false) ∨
              (e = .transfer k ∧ Evals (.cas x sc fl q args a b) os true)) := by
            intro is R e hp
            have cut : ∃ os, Emits i ((Src.cas x sc fl q args a b).occ n) (i₁ ++ []) os ∧
                Evals (.cas x sc fl q args a b) os false :=
              ⟨_, by simpa using hm, .casArgs h'⟩
            have onlyCas : ∃ os, Emits i ((Src.cas x sc fl q args a b).occ n)
                (i₁ ++ [.head i (.cas d sc fl q r u)]) os ∧ Evals (.cas x sc fl q args a b) os false :=
              ⟨_, hm.append (.one (κ := .cas q) h1 rfl), by simpa [under] using Evals.casLeft h' (.cut a)⟩
            cases hp with
            | cut => obtain ⟨os, h₁, h₂⟩ := cut; exact ⟨os, h₁, rfl, .inl ⟨rfl, h₂⟩⟩
            | seqLeft he hp =>
              cases hp with
              | cut => obtain ⟨os, h₁, h₂⟩ := cut; exact ⟨os, h₁, rfl, .inl ⟨rfl, h₂⟩⟩
              | op => exact absurd rfl he
              | opAlt hp =>
                obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩⟩ := deliver_conforms cb hp
                · exact ⟨_, hm.append (Emits.append (is := [_]) (.one h1 rfl) (h₁.under h3)), hR,
                    .inl ⟨rfl, .casRight h' h₃⟩⟩
                · exact ⟨_, hm.append (Emits.append (is := [_]) (.one h1 rfl) (h₁.under h3)), hR,
                    .inr ⟨rfl, .casRight h' h₃⟩⟩
              | opFail hp => cases hp with
                | cut => obtain ⟨os, h₁, h₂⟩ := onlyCas; exact ⟨os, h₁, rfl, .inl ⟨rfl, h₂⟩⟩
                | skip => exact absurd rfl he
            | seqRight hp hq =>
              have hone : ∀ {is₁ R₁}, Path i (.op (.cas d sc fl q r u) (some (nameVar x))
                  (deliver k pb.1 pb.2.1) .skip) is₁ R₁ .normal →
                  is₁ = [.head i (.cas d sc fl q r u)] ∧ R₁ = [] := by
                intro is₁ R₁ hp
                cases hp with
                | op => exact ⟨rfl, rfl⟩
                | opAlt hp => obtain ⟨_, _, _, ⟨h, -⟩ | ⟨h, -⟩⟩ := deliver_conforms cb hp <;> cases h
                | opFail hp => cases hp with
                  | skip => exact ⟨rfl, rfl⟩
              obtain ⟨rfl, rfl⟩ := hone hp
              obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩⟩ := deliver_conforms ca hq
              · exact ⟨_, hm.append (Emits.append (is := [_]) (.one h1 rfl) (h₁.under h2)), by simp [hR],
                  .inl ⟨rfl, .casLeft h' h₃⟩⟩
              · exact ⟨_, hm.append (Emits.append (is := [_]) (.one h1 rfl) (h₁.under h2)), by simp [hR],
                  .inr ⟨rfl, .casLeft h' h₃⟩⟩
          cases hp₂ with
          | cut => exact ⟨_, .casArgs h', by simpa using hm, rfl, by simp⟩
          | block hp₃ he =>
            obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, -⟩⟩ := inner hp₃
            · exact ⟨os, h₃, h₁, by simp [hR], by simp⟩
            · exact absurd rfl (he _ rfl)
          | blockTarget hp₃ _ =>
            obtain ⟨os, h₁, hR, ⟨h, -⟩ | ⟨-, h₃⟩⟩ := inner hp₃
            · cases h
            · exact ⟨os, h₃, h₁, by simp [hR], by simp⟩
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
      have h0 : ∀ π, (Src.select t' a b).occ (X := X) n (0 :: π) = t'.occ n π :=
        fun π => by simp [Src.occ]
      have h1 : ∀ π, (Src.select t' a b).occ (X := X) n (1 :: π) = a.occ (pt.2.2 + 1) π :=
        fun π => by simp [Src.occ, hpt]
      have h2 : ∀ π, (Src.select t' a b).occ (X := X) n (2 :: π) = b.occ pa.2.2 π :=
        fun π => by simp [Src.occ, hpt, hpa]
      have inner : ∀ {i is R e}, Path i (.cond ot (deliver pt.2.2 pa.1 pa.2.1)
          (deliver pt.2.2 pb.1 pb.2.1)) is R e → ∀ {i₁ os₁}, Evals t' os₁ true →
          Emits i (t'.occ n) i₁ os₁ →
          ∃ os, Emits i ((Src.select t' a b).occ n) (i₁ ++ is) os ∧ R = [] ∧
          ((e = .cut ∧ Evals (.select t' a b) os false) ∨
          (e = .transfer pt.2.2 ∧ Evals (.select t' a b) os true)) := by
        intro i is R e hp i₁ os₁ hk hm
        have hm := hm.under h0
        cases hp with
        | cut => exact ⟨_, by simpa using hm, rfl, .inl ⟨rfl, .selectTest hk⟩⟩
        | condTrue hp =>
          obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩⟩ := deliver_conforms ca hp
          · exact ⟨_, hm.append (h₁.under h1), hR, .inl ⟨rfl, .selectLeft hk h₃⟩⟩
          · exact ⟨_, hm.append (h₁.under h1), hR, .inr ⟨rfl, .selectLeft hk h₃⟩⟩
        | condFalse hp =>
          obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩⟩ := deliver_conforms cb hp
          · exact ⟨_, hm.append (h₁.under h2), hR, .inl ⟨rfl, .selectRight hk h₃⟩⟩
          · exact ⟨_, hm.append (h₁.under h2), hR, .inr ⟨rfl, .selectRight hk h₃⟩⟩
      intro i is R e hp
      cases hp with
      | cut => exact ⟨[], .cut _, .nil, rfl, by simp⟩
      | seqLeft he hp =>
        obtain ⟨os, h₁, hm, hR, h₂⟩ := ct _ _ _ _ hp
        cases e with
        | normal => exact absurd rfl he
        | cut => exact ⟨_, .selectTest h₁, hm.under h0, hR, h₂⟩
        | transfer w => exact absurd rfl (h₂ w)
      | seqRight hp hq =>
        obtain ⟨os₁, hk, hm, rfl, -⟩ := ct _ _ _ _ hp
        cases hq with
        | cut => exact ⟨_, .selectTest hk, by simpa using hm.under h0, rfl, by simp⟩
        | block hq he =>
          obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, -⟩⟩ := inner hq hk hm
          · exact ⟨os, h₃, h₁, by simp [hR], by simp⟩
          · exact absurd rfl (he _ rfl)
        | blockTarget hq _ =>
          obtain ⟨os, h₁, hR, ⟨h, -⟩ | ⟨-, h₃⟩⟩ := inner hq hk hm
          · cases h
          · exact ⟨os, h₃, h₁, by simp [hR], by simp⟩
    · cases h
  | .bind x a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
    · cases h
      have ca := a.elab_order _ hpa
      have cb := b.elab_order _ hpb
      have h0 : ∀ π, (Src.bind x a b).occ (X := X) n (0 :: π) = a.occ (n + 1) π :=
        fun π => by simp [Src.occ]
      have h1 : ∀ π, (Src.bind x a b).occ (X := X) n (1 :: π) = b.occ pa.2.2 π :=
        fun π => by simp [Src.occ, hpa]
      intro i is R e hp
      cases hp with
      | cut => exact ⟨[], .cut _, .nil, rfl, by simp⟩
      | seqLeft he hp =>
        cases hp with
        | cut => exact ⟨[], .cut _, .nil, rfl, by simp⟩
        | block hp hn =>
          obtain ⟨os, h₁, hR, ⟨rfl, h₃⟩ | ⟨rfl, -⟩⟩ := deliver_conforms ca hp
          · exact ⟨_, .bindFirst h₃, h₁.under h0, hR, by simp⟩
          · exact absurd rfl (hn _ rfl)
        | blockTarget => exact absurd rfl he
      | seqRight hp hq =>
        obtain ⟨os, h₁, hm, rfl, h₂⟩ := cb _ _ _ _ hq
        cases hp with
        | block hp _ => obtain ⟨_, _, _, ⟨h, -⟩ | ⟨h, -⟩⟩ := deliver_conforms ca hp <;> cases h
        | blockTarget hp _ =>
          obtain ⟨os', hm', hR, ⟨h, -⟩ | ⟨-, h₃⟩⟩ := deliver_conforms ca hp
          · cases h
          · exact ⟨_, .bind h₃ h₁, (hm'.under h0).append (hm.under h1), by simp [hR], h₂⟩

/-- The same for arguments, in presentation order (B1.5). -/
theorem Args.elab_order : ∀ (args : Args Θ) (n : Nat) {t : List (Operand Θ X) × Nat},
    args.elab n = some t → ∀ i is R e, OpsPath i t.1 is R e →
      ∃ os, ArgsEvals args os e.done ∧ Emits i (args.occ n) is os ∧ R = [] ∧ ∀ w, e ≠ .transfer w
  | .nil, n, t, h => by
    simp only [Args.elab, Option.some.injEq] at h
    subst h; intro i is R e hp; cases hp; exact ⟨[], .nil, .nil, rfl, by simp⟩
  | .cons slot s rest, n, t, h => by
    simp only [Args.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ps, hps, o, -, r, hr, rfl⟩ := h
    have cs := s.elab_order _ hps
    have h0 : ∀ π, (Args.cons slot s rest).occ (X := X) n (0 :: π) = s.occ n π :=
      fun π => by simp [Args.occ]
    have h1 : ∀ π, (Args.cons slot s rest).occ (X := X) n (1 :: π) = rest.occ ps.2.2 π :=
      fun π => by simp [Args.occ, hps]
    intro i is R e hp
    cases hp with
    | stop hp he =>
      obtain ⟨os, h₁, hm, hR, h₂⟩ := cs _ _ _ _ hp
      cases e with
      | normal => exact absurd rfl he
      | cut => exact ⟨_, .stop h₁, hm.under h0, hR, h₂⟩
      | transfer w => exact absurd rfl (h₂ w)
    | next hp hq =>
      obtain ⟨os', h₁, hm', rfl, h₂⟩ := rest.elab_order _ hr _ _ _ _ hq
      obtain ⟨os, h₃, hm, rfl, -⟩ := cs _ _ _ _ hp
      exact ⟨_, .next h₃ h₁, (hm.under h0).append (hm'.under h1), rfl, h₂⟩

end

/-- B1.5; P23: along every execution that starts with the plan of a source construction, with
nothing after it, the requests that the context performs are, on every prefix, those of the occurrences
that B1.5 allows for the construction, in this order; and so are these requests followed by the one at
its head, whatever its class. -/
theorem elab_run_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat}
    {src : Src Θ} {t : Plan Θ X × Option Opd × Nat} (ht : src.elab n = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    (∃ os d, Evals src os d ∧ Emits none (src.occ n) (emitted c h) os) ∧
      ∃ os d, Evals src os d ∧ Emits none (src.occ n) (emitted c h ++ pendingItem c s) os := by
  have key : ∀ {is : List (Item Θ X)}, CtlPath P q is →
      ∃ os d, Evals src os d ∧ Emits none (src.occ n) is os := by
    intro is hp
    have hp := (CtlPath.user hu (by rw [hk]; rfl)).1 hp
    rw [hcur, hk] at hp
    obtain ⟨R, e, hp⟩ := curPath_nil_kont hp
    obtain ⟨os, h₁, h₂, -⟩ := src.elab_order n ht _ _ _ _ hp
    exact ⟨os, _, h₁, h₂⟩
  exact ⟨key (run_order hE hr hσ hq).1, key (run_order hE hr hσ hq).2⟩

/-- The kinds alone (B1.5; P23): those of the heads that the context issues are, in order, those of the
occurrences that B1.5 allows for the construction. -/
theorem elab_run_kinds {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat}
    {src : Src Θ} {t : Plan Θ X × Option Opd × Nat} (ht : src.elab n = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    ∃ os d, Evals src os d ∧ (issued c h).map Head.kind = os.map Prod.snd := by
  obtain ⟨⟨os, d, h₁, h₂⟩, -⟩ := elab_run_order hE ht hr hσ hq hu hcur hk
  exact ⟨os, d, h₁, by rw [issued_eq]; exact h₂.kinds⟩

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

/-- B1.4.6–8, B1.5: once the test is decided, the activation that decides it, of depth `q.depth`, retains the selected
alternative and its continuations only: a skipped alternative issues no request on any later prefix that does not leave this
activation (B4.6.1). -/
theorem skipped_silent_in {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {σ σ' : Config (Ctl Θ X)} {q : Ctl Θ X} {t : Opd} {a b : Plan Θ X} {d : Bool}
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hcur : q.cur = .run (.cond t a b))
    (ht : testOf q.env t = some d) (hs : Step P E m σ (.tau c) (.running σ'))
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.running σ') h s) (hw : StaysIn q.depth c h) :
    CurPath (.run (if d then a else b)) q.kont (itemsAt q.depth c h ++ pendingAt q.depth c s) := by
  have hσ' := controlLive_step hE hσ hs
  cases hs with
  | @tau _ q₀ q₁ hq₀ hq₁ =>
    rw [hq] at hq₀; cases hq₀
    have hu : q.phase.User := by
      apply Decidable.byContradiction; intro hu; simp [tauStep, hu] at hq₁
    obtain ⟨-, ⟨e, p, hc, -⟩ | ⟨env, pay, cur, k, hc, he⟩⟩ := tauStep_iff.1 hq₁
    · rw [hcur] at hc; cases hc
    simp only [hcur, tauCur, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    have hq' : (σ.next c ⟨some q₁, none⟩ σ.st).Q c = some q₁ := by simp [Config.next, CtlChange.apply]
    have hu' : q₁.phase.User := by rw [he]; exact hu
    have ha := AllowsAt.pending (n := q.depth) P c s fun h0 σ' q' h hq => run_user hE h0 hr hσ' hq' hu' hw σ' q' h hq
    have := run_in hE hr hσ' hq' (.inl hu') hw ha.2
    rw [he] at this
    exact (PathIn.user (by exact hu) rfl).1 this

/-- B1.4.6–8, B1.5: `skipped_silent_in` for a test of the plan where the control has started: a skipped alternative issues no
request on any later prefix. -/
theorem skipped_silent {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {σ σ' : Config (Ctl Θ X)} {q : Ctl Θ X} {t : Opd} {a b : Plan Θ X} {d : Bool}
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hf : framesOf q.kont = []) (hcur : q.cur = .run (.cond t a b))
    (ht : testOf q.env t = some d) (hs : Step P E m σ (.tau c) (.running σ'))
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.running σ') h s) :
    CurPath (.run (if d then a else b)) q.kont (emitted c h ++ pendingItem c s) := by
  have h0 : q.depth = 0 := by rw [Ctl.depth, hf]; rfl
  have := skipped_silent_in hE hσ hq hcur ht hs hr fun _ _ _ _ => by rw [h0]; exact Nat.zero_le _
  rwa [h0] at this

/-- `skipped_silent` for the operation heads alone (B1.4.6–8, B1.5). -/
theorem skipped_silent_heads {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {σ σ' : Config (Ctl Θ X)} {q : Ctl Θ X} {t : Opd} {a b : Plan Θ X} {d : Bool}
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hf : framesOf q.kont = []) (hcur : q.cur = .run (.cond t a b))
    (ht : testOf q.env t = some d) (hs : Step P E m σ (.tau c) (.running σ'))
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.running σ') h s) :
    ∃ is, CurPath (.run (if d then a else b)) q.kont is ∧
      issued c h ++ (pendingItem c s).filterMap Item.head? = is.filterMap Item.head? :=
  ⟨_, skipped_silent hE hσ hq hf hcur ht hs hr, by rw [List.filterMap_append, issued_eq]⟩

end Ern.ControlFlow
