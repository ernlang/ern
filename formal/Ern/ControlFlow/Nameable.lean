import Ern.ControlFlow.Site

/-!
# The identities that a control can name (B2.1.4, B4.1, B4.5.1–3, B4.6.2)

An internal identity, the provider of a frame, its owner slots, a reservation of a protocol or the authority of a result, has no name in
the source. That alone does not say that no request concerns it: a value can be copied from name to name, captured by a deferred
action, passed to a call, or written as a literal.

* `IdSet` is a set of authorities and places, and `Ctl.Inside` says that a control names only identities of this set: in its bindings, its
  payload, its code, its captured values, its units, its registered actions, its suspended closings and its suspended callers;
* an activation can own names that its evaluation neither reads nor binds, whose values are outside the set, and units on
  places outside the set (`Own`): the protocol and the control use them, the evaluation does not;
* `Ctl.Inside.request`: every request of such a control names identities of the set only, or is the O14 of an owned unit;
* `tau_in`, `done_in`: every step of the control keeps it, a call, a delivery and a return included, or leaves the part of the plan
  that is considered (`Crosses`). The code of a callee names the identities of its own frame (`Func.Local`), its literals being
  relative to it.

It is a law of the control. It says nothing of what an authority reaches through the kernel: this is the role of the lemmas on
states.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The set, and what an activation owns -/

/-- A set of identities: authorities and places. -/
structure IdSet where
  auth : Nat → Prop
  place : Nat → Prop

/-- The first `a` authorities and the first `p` places. -/
def upTo (a p : Nat) : IdSet := ⟨(· < a), (· < p)⟩

instance (a p : Nat) : DecidablePred (upTo a p).auth := fun x => inferInstanceAs (Decidable (x < a))
instance (a p : Nat) : DecidablePred (upTo a p).place := fun x => inferInstanceAs (Decidable (x < p))

/-- Every identity of `R` is in `R'`. -/
structure IdSet.Le (R R' : IdSet) : Prop where
  auth : ∀ a, R.auth a → R'.auth a
  place : ∀ p, R.place p → R'.place p

/-- What the evaluation of an activation leaves alone: names with their values, and units declared on internal places. `op` are the operands that some heads of its own plan can designate, for a place that it
prepares itself (B4.6.1; B5.1.3): none by default. -/
structure Own where
  names : List Nat := []
  val : Env := fun _ => none
  unit : UnitDecl → Prop := fun _ => False
  op : Opd → Prop := fun _ => False

/-- Nothing is owned. -/
def Own.none : Own := {}

/-- The same for a deferred action, which is no preparation: no operand of its body is exempt (B4.6.1). -/
def Own.strict (O : Own) : Own := { O with op := fun _ => False }

instance : DecidablePred Own.none.unit := fun _ => isFalse id
instance : DecidablePred Own.none.op := fun _ => isFalse id
instance (O : Own) : DecidablePred O.strict.op := fun _ => isFalse id
instance (O : Own) [h : DecidablePred O.unit] : DecidablePred O.strict.unit := h

/-- The passive value names identities of `R` only. -/
def LVal.Inside (R : IdSet) : LVal → Prop
  | .data _ => True
  | .desig a p => R.auth a ∧ R.place p
  | .desigs l => ∀ t ∈ l, R.auth t.1 ∧ R.place t.2

/-- The operand is a literal of `R`, or reads a name that is not owned. -/
def Opd.Inside (R : IdSet) (O : Own) : Opd → Prop
  | .lit v => v.Inside R
  | .var x | .nth x _ => x ∉ O.names

/-- The owned names keep their values, and the others have values of `R`. -/
def EnvIn (R : IdSet) (O : Own) (env : Env) : Prop :=
  (∀ x, x ∉ O.names → ∀ v, env x = some v → v.Inside R) ∧ ∀ x ∈ O.names, env x = O.val x

def PayIn (R : IdSet) (pay : Option LVal) : Prop := ∀ v, pay = some v → v.Inside R

/-! ## Plans -/

/-- The computed value of an RMW designates nothing else than what its operands designate (B1.4.6–8). For a pure operation, whose result can be a projection, this is a requirement of the request (`Projects`; B1.4.2–5). An extension head is outside this law. -/
def Head.Honest : Head Θ X → Prop
  | .rmw _ _ f _ => ∀ (R : IdSet) vs v v', (∀ w ∈ vs, w.Inside R) → (Θ.modRes f vs v v').Inside R
  | .ext _ _ => False
  | _ => True

/-- The literal of the head `value` is one of its values, not an operand. -/
def Head.lits : Head Θ X → List LVal
  | .value _ v => [v]
  | _ => []

structure Head.Inside (R : IdSet) (O : Own) (h : Head Θ X) : Prop where
  opds : ∀ o ∈ h.opds, o.Inside R O
  lits : ∀ v ∈ h.lits, v.Inside R
  honest : h.Honest

/-- The result of the head designates nothing: an O10, an O4, an O8 or an O12 has none, and an O9 gives contents (B1.4.2–5). -/
def Head.Mute : Head Θ X → Prop
  | .write _ _ | .transfer _ _ | .install _ _ | .readV _ | .endV _ => True
  | _ => False

instance : ∀ h : Head Θ X, Decidable h.Mute
  | .write _ _ | .transfer _ _ | .install _ _ | .readV _ | .endV _ => isTrue trivial
  | .value _ _ | .pure _ _ | .follow _ _ | .observe _ _ | .store _ _ _ | .rmw _ _ _ _ | .cas _ _ _ _ _ _ | .join _ | .derive _ _ | .release _ | .split _ _ | .depend _ _ | .pin _ | .unpin _ _
  | .fin _ | .mutex _ | .ext _ _ => isFalse id

/-- The head is one of those of a preparation (B4.6.1): it is mute, and each of its operands is in `R`, or is one that the activation owns. -/
def Head.Owned (R : IdSet) (O : Own) (h : Head Θ X) : Prop := h.Mute ∧ ∀ o ∈ h.opds, o.Inside R O ∨ O.op o

/-- A mute head whose operands are in `R` is in `R`. -/
theorem Head.Mute.inside {R : IdSet} {O : Own} {h : Head Θ X} (hm : h.Mute) (ho : ∀ o ∈ h.opds, o.Inside R O) : h.Inside R O :=
  ⟨ho, by cases h <;> first | exact hm.elim | exact nofun, by cases h <;> first | exact hm.elim | exact trivial⟩

def EndOp.Inside (R : IdSet) (O : Own) : EndOp → Prop
  | .release d | .endV d => d.Inside R O

/-- The unit of the declaration is owned, or its places are in `R`; its names are those of its parts; its ends are in `R`; and it spares the
owned names. -/
structure ScopeDecl.Inside (R : IdSet) (O : Own) (d : ScopeDecl) : Prop where
  parts : ∀ u ∈ d.unit, ∀ p ∈ u.parts, p.2 < u.shape.length
  unit : ∀ u ∈ d.unit, O.unit u ∨ (u.prov.Inside R O ∧ u.owner.Inside R O)
  ends : ∀ e ∈ d.ends, e.2.Inside R O
  spares : ∀ x ∈ O.names, d.Spares x

/-- What a test names (B1.7, row Conditional; B4.5.1): the identities of its literal, if it is one; a name is read as a scalar. -/
def Opd.Literal (R : IdSet) : Opd → Prop
  | .lit v => v.Inside R
  | _ => True

/-- The plan names identities of `R` only, its tests included, and neither reads nor binds an owned name. Its mute heads can designate the owned operands; a registered action cannot. -/
def Plan.Inside (R : IdSet) (O : Own) : Plan Θ X → Prop
  | .skip | .trap => True
  | .op h x p q => (h.Inside R O ∨ h.Owned R O) ∧ (∀ y ∈ O.names, x ≠ some y) ∧ p.Inside R O ∧ q.Inside R O
  | .seq p q | .edge _ p q => p.Inside R O ∧ q.Inside R O
  | .cond t p q => t.Literal R ∧ p.Inside R O ∧ q.Inside R O
  | .loop p => p.Inside R O
  | .block _ x p => (∀ y ∈ O.names, x ≠ some y) ∧ p.Inside R O
  | .exit _ o => ∀ e, o = some e → e.Inside R O
  | .scope d p => d.Inside R O ∧ p.Inside R O
  | .intro x o => x ∉ O.names ∧ o.Inside R O
  | .register a p => (∀ e ∈ a.prep, e.1 ∉ O.names ∧ e.2.Inside R O) ∧ a.region.Inside R O ∧ p.Inside R O.strict
  | .call c => ∀ o ∈ c.opds, o.Inside R O
  | .launch c x => (∀ y ∈ O.names, x ≠ some y) ∧ ∀ o ∈ c.opds, o.Inside R O

/-! ## Controls -/

structure Action.Inside (R : IdSet) (O : Own) (a : Action Θ X) : Prop where
  region : a.decl.region.Inside R O
  vals : ∀ p ∈ a.vals, p.1 ∉ O.names ∧ p.2.Inside R
  body : a.body.Inside R O.strict

structure Activation.Inside (R : IdSet) (O : Own) (A : Activation Θ X) : Prop where
  decl : A.decl.Inside R O
  binds : ∀ x ∈ A.binds, x ∉ O.names
  unit : ∀ u ∈ A.unit, R.auth u.auth ∧ R.place u.root
  acts : ∀ a ∈ A.acts, a.Inside R O

def Todo.Inside (R : IdSet) (O : Own) : Todo Θ X → Prop
  | .fin e => e.Inside R O
  | .act a => a.Inside R O

/-- The delivery that an invocation owes names identities of `R` only. -/
def Delivery.Inside (R : IdSet) (t : Delivery) : Prop := R.auth t.a ∧ R.place t.p ∧ R.auth t.r ∧ R.place t.d

/-- What the activation that evaluates above the continuations `k` owns, `O` being what the one at their end owns: an open call has its own
activation, which owns nothing, and a deferred action has no exempt operand. -/
def Own.over (O : Own) : List (Kont Θ X) → Own
  | [] => O
  | .frame _ :: _ => .none
  | .closing _ _ _ _ _ :: k => (O.over k).strict
  | _ :: k => O.over k

def Kont.Inside (R : IdSet) (O : Own) : Kont Θ X → Prop
  | .seq p | .loop p => p.Inside R O
  | .block _ x => ∀ y ∈ O.names, x ≠ some y
  | .scope A => A.Inside R O
  | .closing _ v A a t => PayIn R v ∧ A.Inside R O ∧ a.Inside R O ∧ ∀ d ∈ t, d.Inside R O
  | .frame I => EnvIn R O I.env ∧ PayIn R I.pay ∧ ∀ t ∈ I.due, t.Inside R

/-- Each continuation is in `R` for the activation that it belongs to. -/
def KontsIn (R : IdSet) (O : Own) : List (Kont Θ X) → Prop
  | [] => True
  | κ :: k => κ.Inside R (O.over k) ∧ KontsIn R O k

def Cur.Inside (R : IdSet) (O : Own) : Cur Θ X → Prop
  | .run p => p.Inside R O
  | .leave _ => True
  | .opening A p => A.Inside R O ∧ A.unit = none ∧ p.Inside R O
  | .close _ A t => A.Inside R O ∧ ∀ d ∈ t, d.Inside R O

/-- The control names identities of `R` only, from its active evaluation down to the continuations `K`, about which nothing is
said. The activation that `K` belongs to owns `O`. -/
def Ctl.Inside (R : IdSet) (O : Own) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  ∃ M K', q.kont = M ++ K' ∧ K'.map Kont.bare = K.map Kont.bare ∧ EnvIn R (O.over M) q.env ∧ PayIn R q.pay ∧
    q.cur.Inside R (O.over M) ∧ KontsIn R O M

/-- The control is at the end of what is considered: it goes on in the continuations `K`, if there is one. -/
def Crosses (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  K ≠ [] ∧ q.kont.map Kont.bare = K.map Kont.bare ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w)

theorem rest_ne {K K' : List (Kont Θ X)} {κ : Kont Θ X} {k : List (Kont Θ X)} (h : K' = κ :: k) (hK : K'.map Kont.bare = K.map Kont.bare) :
    K ≠ [] := fun e => by rw [h, e] at hK; cases hK

/-! ## Decision on a program -/

section
variable (R : IdSet) (O : Own) [DecidablePred R.auth] [DecidablePred R.place] [DecidablePred O.unit] [DecidablePred O.op]

instance LVal.decInside : (v : LVal) → Decidable (v.Inside R)
  | .data _ => isTrue trivial
  | .desig _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .desigs l => inferInstanceAs (Decidable (∀ t ∈ l, _))

instance Opd.decInside : (o : Opd) → Decidable (o.Inside R O)
  | .lit v => inferInstanceAs (Decidable (v.Inside R))
  | .var x | .nth x _ => inferInstanceAs (Decidable (x ∉ O.names))

instance EndOp.decInside (e : EndOp) : Decidable (e.Inside R O) := by cases e <;> unfold EndOp.Inside <;> infer_instance

instance Head.decInside (h : Head Θ X) [Decidable h.Honest] : Decidable (h.Inside R O) :=
  decidable_of_iff ((∀ o ∈ h.opds, o.Inside R O) ∧ (∀ v ∈ h.lits, v.Inside R) ∧ h.Honest) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

instance Head.decOwned (h : Head Θ X) : Decidable (h.Owned R O) := inferInstanceAs (Decidable (_ ∧ _))

instance ScopeDecl.decInside (d : ScopeDecl) : Decidable (d.Inside R O) :=
  decidable_of_iff ((∀ u ∈ d.unit, ∀ p ∈ u.parts, p.2 < u.shape.length) ∧ (∀ u ∈ d.unit, O.unit u ∨ (u.prov.Inside R O ∧ u.owner.Inside R O)) ∧
    (∀ e ∈ d.ends, e.2.Inside R O) ∧ ∀ x ∈ O.names, d.Spares x) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

/-- The set of the identities of a plan is decided on the plan, if the honesty of its pure operations is. -/
instance Plan.decInside [∀ h : Head Θ X, Decidable h.Honest] : (O : Own) → [DecidablePred O.unit] → [DecidablePred O.op] → (p : Plan Θ X) → Decidable (p.Inside R O)
  | _, _, _, .skip | _, _, _, .trap => isTrue trivial
  | O, _, _, .op _ _ p q => haveI := Plan.decInside O p; haveI := Plan.decInside O q; inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  | O, _, _, .seq p q | O, _, _, .edge _ p q => haveI := Plan.decInside O p; haveI := Plan.decInside O q; inferInstanceAs (Decidable (_ ∧ _))
  | O, _, _, .cond t p q => haveI := Plan.decInside O p; haveI := Plan.decInside O q; haveI : Decidable (t.Literal R) := by cases t <;> unfold Opd.Literal <;> infer_instance
                             inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | O, _, _, .loop p => Plan.decInside O p
  | O, _, _, .block _ _ p | O, _, _, .scope _ p => haveI := Plan.decInside O p; inferInstanceAs (Decidable (_ ∧ _))
  | _, _, _, .exit _ none => isTrue nofun
  | O, _, _, .exit _ (some o) => decidable_of_iff (o.Inside R O) ⟨fun h e he => by cases he; exact h, fun h => h o rfl⟩
  | _, _, _, .intro _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | O, _, _, .register _ p => haveI := Plan.decInside O.strict p; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | _, _, _, .call c => inferInstanceAs (Decidable (∀ o ∈ c.opds, _))
  | _, _, _, .launch c _ => inferInstanceAs (Decidable (_ ∧ ∀ o ∈ c.opds, _))

end

section
variable {R R' : IdSet} {O : Own}

/-! ## Larger sets -/

theorem IdSet.Le.refl (R : IdSet) : R.Le R := ⟨fun _ => id, fun _ => id⟩

theorem LVal.Inside.mono (h : R.Le R') : ∀ {v : LVal}, v.Inside R → v.Inside R'
  | .data _, _ => trivial
  | .desig _ _, hv => ⟨h.auth _ hv.1, h.place _ hv.2⟩
  | .desigs _, hv => fun t ht => ⟨h.auth _ (hv t ht).1, h.place _ (hv t ht).2⟩

theorem Opd.Inside.mono (h : R.Le R') : ∀ {o : Opd}, o.Inside R O → o.Inside R' O
  | .lit _, hv => LVal.Inside.mono h hv
  | .var _, hv | .nth _ _, hv => hv

theorem EnvIn.mono (h : R.Le R') {env : Env} (he : EnvIn R O env) : EnvIn R' O env :=
  ⟨fun x hx v hv => (he.1 x hx v hv).mono h, he.2⟩

theorem PayIn.mono (h : R.Le R') {pay : Option LVal} (hp : PayIn R pay) : PayIn R' pay := fun v hv => (hp v hv).mono h

theorem EndOp.Inside.mono (h : R.Le R') : ∀ {e : EndOp}, e.Inside R O → e.Inside R' O
  | .release _, he | .endV _, he => Opd.Inside.mono h he

theorem Head.Inside.mono (h : R.Le R') {hd : Head Θ X} (hh : hd.Inside R O) : hd.Inside R' O :=
  ⟨fun o ho => (hh.opds o ho).mono h, fun v hv => (hh.lits v hv).mono h, hh.honest⟩

theorem Head.Owned.mono (h : R.Le R') {hd : Head Θ X} (hh : hd.Owned R O) : hd.Owned R' O := ⟨hh.1, fun o ho => (hh.2 o ho).imp_left (Opd.Inside.mono h)⟩

/-- An operand, a declaration of scope and an end do not depend on the exempt operands. -/
theorem Opd.Inside.strict : ∀ {o : Opd}, o.Inside R O → o.Inside R O.strict
  | .lit _, h | .var _, h | .nth _ _, h => h

theorem ScopeDecl.Inside.strict {d : ScopeDecl} (hd : d.Inside R O) : d.Inside R O.strict :=
  ⟨hd.parts, fun u hu => (hd.unit u hu).imp_right fun ⟨h₁, h₂⟩ => ⟨h₁.strict, h₂.strict⟩, fun e he => by
    have := hd.ends e he
    cases h : e.2 <;> rw [h] at this <;> exact Opd.Inside.strict this, hd.spares⟩

theorem ScopeDecl.Inside.mono (h : R.Le R') {d : ScopeDecl} (hd : d.Inside R O) : d.Inside R' O :=
  ⟨hd.parts, fun u hu => (hd.unit u hu).imp_right fun ⟨h₁, h₂⟩ => ⟨h₁.mono h, h₂.mono h⟩, fun e he => (hd.ends e he).mono h, hd.spares⟩

theorem Plan.Inside.mono (h : R.Le R') : ∀ {O : Own} {p : Plan Θ X}, p.Inside R O → p.Inside R' O
  | _, .skip, _ | _, .trap, _ => trivial
  | _, .op _ _ _ _, hp => ⟨hp.1.imp (Head.Inside.mono h) (Head.Owned.mono h), hp.2.1, mono h hp.2.2.1, mono h hp.2.2.2⟩
  | _, .seq _ _, hp | _, .edge _ _ _, hp => ⟨mono h hp.1, mono h hp.2⟩
  | _, .cond t _ _, hp => ⟨by cases t <;> first | exact LVal.Inside.mono h hp.1 | exact trivial, mono h hp.2.1, mono h hp.2.2⟩
  | _, .loop p, hp => mono (p := p) h hp
  | _, .block _ _ _, hp => ⟨hp.1, mono h hp.2⟩
  | _, .exit _ _, hp => fun e he => (hp e he).mono h
  | _, .scope _ _, hp => ⟨hp.1.mono h, mono h hp.2⟩
  | _, .intro _ _, hp => ⟨hp.1, hp.2.mono h⟩
  | _, .register _ _, hp => ⟨fun e he => ⟨(hp.1 e he).1, (hp.1 e he).2.mono h⟩, hp.2.1.mono h, mono h hp.2.2⟩
  | _, .call _, hp => fun o ho => (hp o ho).mono h
  | _, .launch _ _, hp => ⟨hp.1, fun o ho => (hp.2 o ho).mono h⟩

theorem Action.Inside.mono (h : R.Le R') {a : Action Θ X} (ha : a.Inside R O) : a.Inside R' O :=
  ⟨ha.region.mono h, fun p hp => ⟨(ha.vals p hp).1, (ha.vals p hp).2.mono h⟩, ha.body.mono h⟩

theorem Activation.Inside.mono (h : R.Le R') {A : Activation Θ X} (hA : A.Inside R O) : A.Inside R' O :=
  ⟨hA.decl.mono h, hA.binds, fun u hu => ⟨h.auth _ (hA.unit u hu).1, h.place _ (hA.unit u hu).2⟩, fun a ha => (hA.acts a ha).mono h⟩

theorem Todo.Inside.mono (h : R.Le R') : ∀ {t : Todo Θ X}, t.Inside R O → t.Inside R' O
  | .fin _, ht => EndOp.Inside.mono h ht
  | .act _, ht => Action.Inside.mono h ht

theorem Kont.Inside.mono (h : R.Le R') : ∀ {κ : Kont Θ X}, κ.Inside R O → κ.Inside R' O
  | .seq _, hκ | .loop _, hκ => Plan.Inside.mono h hκ
  | .block _ _, hκ => hκ
  | .scope _, hκ => Activation.Inside.mono h hκ
  | .closing .., hκ => ⟨hκ.1.mono h, hκ.2.1.mono h, hκ.2.2.1.mono h, fun d hd => (hκ.2.2.2 d hd).mono h⟩
  | .frame _, hκ => ⟨hκ.1.mono h, hκ.2.1.mono h, fun t ht =>
      ⟨h.auth _ (hκ.2.2 t ht).1, h.place _ (hκ.2.2 t ht).2.1, h.auth _ (hκ.2.2 t ht).2.2.1, h.place _ (hκ.2.2 t ht).2.2.2⟩⟩

theorem KontsIn.mono (h : R.Le R') : ∀ {k : List (Kont Θ X)}, KontsIn R O k → KontsIn R' O k
  | [], _ => trivial
  | _ :: _, hk => ⟨hk.1.mono h, KontsIn.mono h hk.2⟩

theorem Cur.Inside.mono (h : R.Le R') : ∀ {c : Cur Θ X}, c.Inside R O → c.Inside R' O
  | .run _, hc => Plan.Inside.mono h hc
  | .leave _, _ => trivial
  | .opening _ _, hc => ⟨hc.1.mono h, hc.2.1, hc.2.2.mono h⟩
  | .close _ _ _, hc => ⟨hc.1.mono h, fun d hd => (hc.2 d hd).mono h⟩

theorem Ctl.Inside.mono (h : R.Le R') {K : List (Kont Θ X)} {q : Ctl Θ X} : q.Inside R O K → q.Inside R' O K :=
  fun ⟨M, K', h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨M, K', h₁, h₂, h₃.mono h, h₄.mono h, h₅.mono h, h₆.mono h⟩

/-! ## Operands and bindings -/

theorem Opd.Inside.eval {env : Env} (he : EnvIn R O env) {o : Opd} (h : o.Inside R O) {v : LVal} (hv : o.eval env = some v) : v.Inside R := by
  cases o with
  | lit w => cases hv; exact h
  | var x => exact he.1 x h v hv
  | nth x i =>
    simp only [Opd.eval] at hv
    split at hv
    · rename_i l hl
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact he.1 x h _ hl t (List.mem_of_getElem? ht)
    · cases hv

theorem Opd.Inside.desig {env : Env} (he : EnvIn R O env) {o : Opd} (h : o.Inside R O) {t : Nat × Nat}
    (hv : (o.eval env).bind LVal.desig? = some t) : R.auth t.1 ∧ R.place t.2 := by
  obtain ⟨v, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hv
  have := h.eval he h₁
  cases v with
  | desig a p => cases h₂; exact this
  | data | desigs => cases h₂

theorem evalAll_in {env : Env} (he : EnvIn R O env) : ∀ {os : List Opd} {vs : List LVal},
    (∀ o ∈ os, o.Inside R O) → evalAll env os = some vs → ∀ v ∈ vs, v.Inside R
  | [], _, _, h => by cases h; simp
  | o :: os, vs, ho, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨(ho o (.head _)).eval he hv, evalAll_in he (fun o h => ho o (.tail _ h)) h'⟩

theorem capture_in {env : Env} (he : EnvIn R O env) : ∀ {l : List (Nat × Opd)} {vs : List (Nat × LVal)},
    (∀ e ∈ l, e.2.Inside R O) → capture env l = some vs → ∀ p ∈ vs, p.1 ∈ l.map (·.1) ∧ p.2.Inside R
  | [], _, _, h => by cases h; simp
  | (x, o) :: l, vs, ho, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    refine List.forall_mem_cons.2 ⟨⟨List.mem_cons_self, (ho (x, o) (.head _)).eval he hv⟩, fun p hp => ?_⟩
    have := capture_in he (fun o h => ho o (.tail _ h)) h' p hp
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem desigsOf_in {env : Env} (he : EnvIn R O env) : ∀ {os : List Opd} {ts : List (Nat × Nat)},
    (∀ o ∈ os, o.Inside R O) → desigsOf env os = some ts → ∀ t ∈ ts, R.auth t.1 ∧ R.place t.2
  | [], _, _, h => by cases h; simp
  | o :: os, ts, ho, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ts', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨Opd.Inside.desig he (ho o (.head _)) ht, desigsOf_in he (fun o h => ho o (.tail _ h)) h'⟩

theorem placesOf_in {env : Env} (he : EnvIn R O env) : ∀ {os : List Opd} {ps : List Nat},
    (∀ o ∈ os, o.Inside R O) → placesOf env os = some ps → ∀ q ∈ ps, R.place q
  | [], _, _, h => by cases h; simp
  | o :: os, ps, ho, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨(Opd.Inside.desig he (ho o (.head _)) ht).2, placesOf_in he (fun o h => ho o (.tail _ h)) h'⟩

theorem regionsOf_in {env : Env} (he : EnvIn R O env) : ∀ {rs : List (List Opd)} {ps : List (List Nat)},
    (∀ r ∈ rs, ∀ o ∈ r, o.Inside R O) → regionsOf env rs = some ps → ∀ r ∈ ps, ∀ q ∈ r, R.place q
  | [], _, _, h => by cases h; simp
  | r :: rs, ps, ho, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨placesOf_in he (ho r (.head _)) ht, regionsOf_in he (fun r h => ho r (.tail _ h)) h'⟩

theorem bind_in {env : Env} (he : EnvIn R O env) {x : Option Nat} (hx : ∀ y ∈ O.names, x ≠ some y) {res : Option LVal}
    (h : PayIn R res) : EnvIn R O (bind env x res) := by
  refine ⟨fun y hy w hw => ?_, fun y hy => (bind_other (hx y hy)).trans (he.2 y hy)⟩
  unfold bind at hw
  split at hw
  · split at hw
    · cases hw; exact h _ rfl
    · exact he.1 y hy w hw
  · exact he.1 y hy w hw

theorem install_in : ∀ {vs : List (Nat × LVal)} {env : Env}, EnvIn R O env → (∀ p ∈ vs, p.1 ∉ O.names ∧ p.2.Inside R) →
    EnvIn R O (install env vs)
  | [], _, he, _ => he
  | p :: vs, env, he, h => install_in (vs := vs) (bind_in he (x := some p.1) (res := some p.2)
      (fun y hy e => (h p (.head _)).1 (by cases e; exact hy)) fun v hv => by cases hv; exact (h p (.head _)).2)
      fun p' h' => h p' (.tail _ h')

theorem unbind_in {env : Env} (he : EnvIn R O env) {xs : List Nat} (hx : ∀ x ∈ xs, x ∉ O.names) : EnvIn R O (unbind env xs) := by
  refine ⟨fun y hy v hv => ?_, fun y hy => ?_⟩
  · simp only [unbind] at hv
    split at hv
    · cases hv
    · exact he.1 y hy v hv
  · have : y ∉ xs := fun h => hx y h hy
    simp only [unbind, this, ite_false]; exact he.2 y hy

/-! ## The enclosing activation, the body of an action and the agenda -/

theorem Plan.Inside.atEdge (v : Option Way) : ∀ {p : Plan Θ X}, p.Inside R O → (p.atEdge v).Inside R O
  | .op _ _ _ _, h => ⟨h.1, h.2.1, atEdge v h.2.2.1, atEdge v h.2.2.2⟩
  | .seq _ _, h => ⟨atEdge v h.1, atEdge v h.2⟩
  | .cond _ _ _, h => ⟨h.1, atEdge v h.2.1, atEdge v h.2.2⟩
  | .loop p, h => atEdge (p := p) v h
  | .block _ _ _, h | .scope _ _, h => ⟨h.1, atEdge v h.2⟩
  | .edge w _ _, h => by
    unfold Plan.atEdge
    split
    · exact atEdge v h.1
    · exact atEdge v h.2
  | .register _ _, h | .skip, h | .exit _ _, h | .trap, h | .intro _ _, h | .call _, h | .launch _ _, h => h

theorem over_bare : ∀ {k k' : List (Kont Θ X)}, k.map Kont.bare = k'.map Kont.bare → O.over k = O.over k'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | κ :: k, κ' :: k', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := over_bare h.2
    cases κ <;> cases κ' <;> first | exact this | rfl | exact congrArg Own.strict this | cases h.1

/-- An update of the enclosing lexical activation keeps the continuations in `R`, if it keeps an activation in `R`. -/
theorem onLexical_in {f : Activation Θ X → Activation Θ X}
    (hb : ∀ A, ({ f A with binds := [], acts := [] } : Activation Θ X) = { A with binds := [], acts := [] }) :
    ∀ {M K k : List (Kont Θ X)}, (∀ A, A.Inside R (O.over M) → (f A).Inside R (O.over M)) → onLexical f (M ++ K) = some k → KontsIn R O M →
      ∃ M' K', k = M' ++ K' ∧ KontsIn R O M' ∧ M'.map Kont.bare = M.map Kont.bare ∧ K'.map Kont.bare = K.map Kont.bare
  | [], K, k, _, h, _ => ⟨[], k, rfl, trivial, rfl, onLexical_bare hb h⟩
  | .scope A :: M, K, k, hf, h, hM => by
    simp only [List.cons_append, onLexical] at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨M', K', rfl, h₁, h₂, h₃⟩ := onLexical_in hb (M := M) hf h' hM.2
      exact ⟨.scope A :: M', K', rfl, ⟨over_bare h₂ ▸ hM.1, h₁⟩, by simp [h₂], h₃⟩
    · cases h
      exact ⟨.scope (f A) :: M, K, rfl, ⟨hf A hM.1, hM.2⟩, by simp [Kont.bare, hb], rfl⟩
  | .seq p :: M, K, k, hf, h, hM | .loop p :: M, K, k, hf, h, hM | .block ℓ x :: M, K, k, hf, h, hM => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨M', K', rfl, h₁, h₂, h₃⟩ := onLexical_in hb (M := M) hf h' hM.2
    exact ⟨_ :: M', K', rfl, ⟨over_bare h₂ ▸ hM.1, h₁⟩, by simp [h₂], h₃⟩
  | .closing _ _ _ _ _ :: _, _, _, _, h, _ | .frame _ :: _, _, _, _, h, _ => by cases h

theorem agenda_in {A : Activation Θ X} (h : A.Inside R O) (w : Option Way) : ∀ x ∈ A.agenda w, x.Inside R O := by
  intro x hx
  cases x with
  | act a => exact h.acts a (agenda_act hx).1
  | fin e =>
    have at_ : ∀ {p : Pos}, e ∈ A.decl.endsAt w p → e.Inside R O := by
      intro p he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact h.decl.ends e' (List.mem_filter.1 he').1
    simp only [Activation.agenda, ScopeDecl.toClose, List.mem_append, List.mem_map, List.mem_flatMap,
      Todo.fin.injEq, exists_eq_right] at hx
    rcases hx with ((h | ⟨a, -, h | h⟩) | h) | h
    · exact at_ h
    · split at h <;> simp at h
    · exact at_ h
    · exact at_ h
    · split at h
      · simp only [List.mem_map, Todo.fin.injEq, exists_eq_right] at h; exact at_ h
      · cases h

/-! ## Local steps -/

/-- **A local step keeps the control in `R`**, or crosses into the continuations below. -/
theorem tau_in {K : List (Kont Θ X)} {q q' : Ctl Θ X} (h : tauStep q = some q') (hq : q.Inside R O K) : q'.Inside R O K ∨ Crosses K q := by
  obtain ⟨M, K', hkt, hK, he, hp, hc, hk⟩ := hq
  obtain ⟨hu, ⟨d, p, hcur, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
  · rw [hcur] at hc
    exact .inl ⟨M, K', hkt, hK, he, hp, ⟨⟨hc.1, by simp, by simp, by simp⟩, rfl, hc.2⟩, hk⟩
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    clear h
    have h : tauCur env pay cur k = some (env', pay', cur', k') := h'
    clear h'
    simp only at hkt he hp hc hk hu ⊢
    subst hkt
    have none_ : PayIn R (none : Option LVal) := fun _ h => by cases h
    have keep : ∀ {e p c}, EnvIn R (O.over M) e → PayIn R p → c.Inside R (O.over M) →
        (⟨ph, e, p, c, M ++ K', n⟩ : Ctl Θ X).Inside R O K := fun h₁ h₂ h₃ => ⟨M, K', rfl, hK, h₁, h₂, h₃, hk⟩
    have push : ∀ {κ : Kont Θ X} {e p c}, O.over (κ :: M) = O.over M → κ.Inside R (O.over M) → EnvIn R (O.over M) e → PayIn R p →
        c.Inside R (O.over M) → (⟨ph, e, p, c, κ :: (M ++ K'), n⟩ : Ctl Θ X).Inside R O K := by
      intro κ e p c hκ h₀ h₁ h₂ h₃
      have : O.over (κ :: M) = O.over M := hκ
      exact ⟨κ :: M, K', rfl, hK, this ▸ h₁, h₂, this ▸ h₃, h₀, hk⟩
    -- a step that removes the first continuation
    have pop : ∀ {κ : Kont Θ X} {k₀ : List (Kont Θ X)}, M ++ K' = κ :: k₀ → (cur = .run .skip ∨ ∃ w, cur = .leave w) →
        (∀ M, O.over (κ :: M) = O.over M) → ∀ {e p c}, (∀ M', M = κ :: M' → κ.Inside R (O.over M) → EnvIn R (O.over M) e ∧ PayIn R p ∧ c.Inside R (O.over M)) →
        (⟨ph, e, p, c, k₀, n⟩ : Ctl Θ X).Inside R O K ∨ Crosses K ⟨ph, env, pay, cur, M ++ K', n⟩ := by
      intro κ k₀ hkk hs hκ e p c h
      cases M with
      | nil => exact .inr ⟨rest_ne hkk hK, hK, hs⟩
      | cons κ' M =>
        simp only [List.cons_append, List.cons.injEq] at hkk
        obtain ⟨rfl, rfl⟩ := hkk
        have ho : O.over (κ' :: M) = O.over M := hκ M
        rw [ho] at h
        obtain ⟨h₁, h₂, h₃⟩ := h M rfl hk.1
        exact .inl ⟨M, K', rfl, hK, h₁, h₂, h₃, hk.2⟩
    generalize hkk : M ++ K' = kk at h
    unfold tauCur at h
    split at h
    case h_1 => cases h; rw [← hkk]; exact pop hkk (.inl rfl) (fun _ => rfl) fun _ _ h => ⟨he, hp, h⟩
    case h_2 =>
      cases h
      rw [← hkk]
      cases M with
      | nil => exact .inr ⟨rest_ne hkk hK, hK, .inl rfl⟩
      | cons κ M =>
        simp only [List.cons_append, List.cons.injEq] at hkk
        obtain ⟨rfl, -⟩ := hkk
        exact .inl (keep he hp hk.1)
    case h_3 => cases h; rw [← hkk]; exact pop hkk (.inl rfl) (fun _ => rfl) fun _ _ _ => ⟨he, hp, trivial⟩
    case h_4 => cases h; subst hkk; exact .inl (push rfl hc.2 he hp hc.1)
    case h_5 =>
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
      cases h; subst hkk
      refine .inl (keep he hp ?_)
      cases b
      · exact hc.2.2
      · exact hc.2.1
    case h_6 => cases h; subst hkk; exact .inl (keep he hp hc.2)
    case h_7 => cases h; subst hkk; exact .inl (push rfl hc he hp hc)
    case h_8 => cases h; subst hkk; exact .inl (push rfl hc.1 he hp hc.2)
    case h_9 => cases h; subst hkk; exact .inl (keep he none_ trivial)
    case h_10 =>
      obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
      cases h; subst hkk
      exact .inl (keep he (fun w hw => by cases hw; exact (hc _ rfl).eval he hv) trivial)
    case h_11 => cases h; rw [← hkk]; exact pop hkk (.inr ⟨_, rfl⟩) (fun _ => rfl) fun _ _ _ => ⟨he, hp, trivial⟩
    case h_12 => cases h; rw [← hkk]; exact pop hkk (.inr ⟨_, rfl⟩) (fun _ => rfl) fun _ _ _ => ⟨he, hp, trivial⟩
    case h_13 =>
      split at h
      · cases h; rw [← hkk]; exact pop hkk (.inr ⟨_, rfl⟩) (fun _ => rfl) fun _ _ hκ => ⟨bind_in he hκ hp, none_, trivial⟩
      · cases h; rw [← hkk]; exact pop hkk (.inr ⟨_, rfl⟩) (fun _ => rfl) fun _ _ _ => ⟨he, hp, trivial⟩
    case h_14 x o =>
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k₁, hk', h⟩ := Option.map_eq_some_iff.1 h
      cases h; subst hkk
      obtain ⟨M', K'', rfl, h₁, h₂, h₃⟩ := onLexical_in (f := (·.introduce x)) (fun _ => rfl)
        (fun A hA => ⟨hA.decl, List.forall_mem_cons.2 ⟨hc.1, hA.binds⟩, hA.unit, hA.acts⟩) hk' hk
      refine .inl ⟨M', K'', rfl, h₃.trans hK, ?_, hp, trivial, h₁⟩
      rw [over_bare h₂]
      refine bind_in (x := some x) (res := some v) he (fun y hy e => hc.1 ?_) fun w hw => ?_
      · rw [Option.some.inj e]; exact hy
      · rw [← Option.some.inj hw]; exact Opd.Inside.eval he hc.2 hv
    case h_15 a p =>
      obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k₁, hk', h⟩ := Option.map_eq_some_iff.1 h
      cases h; subst hkk
      have hvs := capture_in he (fun e he => (hc.1 e he).2) hv
      obtain ⟨M', K'', rfl, h₁, h₂, h₃⟩ := onLexical_in (f := (·.enroll ⟨a, vs, p⟩)) (fun _ => rfl)
        (fun A hA => ⟨hA.decl, hA.binds, hA.unit, List.forall_mem_cons.2 ⟨⟨hc.2.1, fun e he => ⟨by
          obtain ⟨e', he', h⟩ := List.mem_map.1 (hvs e he).1
          rw [← h]; exact (hc.1 e' he').1, (hvs e he).2⟩, hc.2.2⟩, hA.acts⟩⟩) hk' hk
      exact .inl ⟨M', K'', rfl, h₃.trans hK, over_bare (O := O) h₂ ▸ he, hp, trivial, h₁⟩
    case h_16 =>
      split at h
      · cases h; subst hkk; exact .inl (push rfl hc.1 he hp hc.2.2)
      · cases h
    case h_17 => cases h; rw [← hkk]; exact pop hkk (.inl rfl) (fun _ => rfl) fun _ _ hκ => ⟨he, hp, hκ, agenda_in hκ _⟩
    case h_18 => cases h; rw [← hkk]; exact pop hkk (.inr ⟨_, rfl⟩) (fun _ => rfl) fun _ _ hκ => ⟨he, hp, hκ, agenda_in hκ _⟩
    case h_19 =>
      cases h; subst hkk
      obtain ⟨hA, ht⟩ := hc
      obtain ⟨ha, ht⟩ := List.forall_mem_cons.1 ht
      exact .inl ⟨.closing _ _ _ _ _ :: M, K', rfl, hK, (show EnvIn R (O.over M) _ from install_in he ha.vals), none_, ⟨ha.region.strict, ha.body.atEdge _⟩, ⟨hp, hA, ha, ht⟩, hk⟩
    case h_20 =>
      cases h; rw [← hkk]
      cases M with
      | nil => exact .inr ⟨rest_ne hkk hK, hK, .inl rfl⟩
      | cons κ M =>
        simp only [List.cons_append, List.cons.injEq] at hkk
        obtain ⟨rfl, rfl⟩ := hkk
        exact .inl ⟨M, K', rfl, hK, he, hk.1.1, ⟨hk.1.2.1, hk.1.2.2.2⟩, hk.2⟩
    case h_21 w A _ _ =>
      split at h
      · cases h; subst hkk
        refine .inl (keep (unbind_in he fun x hx => ?_) hp ?_)
        · rcases List.mem_append.1 hx with hx | hx
          · exact hc.1.binds x hx
          · exact fun hn => (hc.1.decl.spares x hn).1 hx
        · cases ‹Option Way› <;> exact trivial
      · cases h
    case h_22 => cases h

/-! ## Requests -/

/-- The request names identities of `R` only: the authorities and the places of its operands, and those that it yields. The requests of the boot control are not those of a plan. -/
def Demand.Inside (R : IdSet) : Demand Θ → Prop
  | .value _ v => v.Inside R
  | .pure _ vs => ∀ v ∈ vs, v.Inside R
  | .readV a p | .follow a p _ | .write a p _ | .observe a p _ | .store a p _ _ | .cas a p _ _ _ _ _ | .derive a p _ | .pin a p | .unpin a p _
  | .free p a => R.auth a ∧ R.place p
  | .rmw a p _ f vs => (R.auth a ∧ R.place p) ∧ ∀ v v', (Θ.modRes f vs v v').Inside R
  | .endV p => R.place p
  | .release a => R.auth a
  | .split a p rs => (R.auth a ∧ R.place p) ∧ ∀ r ∈ rs, ∀ q ∈ r, R.place q
  | .transfer a src a' dst => (R.auth a ∧ R.place src) ∧ R.auth a' ∧ R.place dst
  | .depend a q x => (R.auth a ∧ R.place q) ∧ R.auth x
  | .install x a p => R.auth x ∧ R.auth a ∧ R.place p
  | .alloc pr ow _ => R.place pr ∧ R.place ow
  | .enter ps _ => ∀ a ∈ ps, R.auth a
  | .launch ps _ vs => (∀ a ∈ ps, R.auth a) ∧ ∀ v ∈ vs, R.auth v.1 ∧ R.place v.2.1
  | .mutex o => ∀ d ∈ o.opds, R.auth d.1 ∧ R.place d.2
  | .join _ | .exit | .bootExit | .finish => True
  | .bootDerive _ _ _ | .bootEnter _ _ => False

theorem Demand.Inside.mono (h : R.Le R') {d : Demand Θ} (hd : d.Inside R) : d.Inside R' := by
  have both : ∀ {a p}, R.auth a ∧ R.place p → R'.auth a ∧ R'.place p := fun hd => ⟨h.auth _ hd.1, h.place _ hd.2⟩
  cases d <;> first
    | exact LVal.Inside.mono h hd
    | exact fun v hv => (hd v hv).mono h
    | exact both hd
    | exact ⟨both hd.1, fun v v' => (hd.2 v v').mono h⟩
    | exact ⟨both hd.1, fun r hr q hq => h.place _ (hd.2 r hr q hq)⟩
    | exact ⟨both hd.1, both hd.2⟩
    | exact ⟨both hd.1, h.auth _ hd.2⟩
    | exact ⟨h.auth _ hd.1, both hd.2⟩
    | exact ⟨h.place _ hd.1, h.place _ hd.2⟩
    | exact h.place _ hd
    | exact h.auth _ hd
    | exact fun a ha => h.auth _ (hd a ha)
    | exact ⟨fun a ha => h.auth _ (hd.1 a ha), fun v hv => both (hd.2 v hv)⟩
    | exact fun d hd' => both (hd d hd')
    | exact hd

theorem EndOp.Inside.request {env : Env} (he : EnvIn R O env) {e : EndOp} (h : e.Inside R O) {d : Demand Θ} (hr : e.request env = some d) :
    d.Inside R := by
  cases e <;> obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  · exact (Opd.Inside.desig he h ht).1
  · exact (Opd.Inside.desig he h ht).2

theorem Head.Inside.request {env : Env} (he : EnvIn R O env) {h : Head Θ X} (hh : h.Inside R O) {r : Req Θ X}
    (hr : h.request env = some r) : ∃ d, r = .core d ∧ d.Inside R := by
  obtain ⟨ho, hl, hn⟩ := hh
  cases h with
  | value τ v => cases hr; exact ⟨_, rfl, hl v (.head _)⟩
  | pure f args =>
    obtain ⟨vs, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, evalAll_in he ho h⟩
  | ext => exact hn.elim
  | join t => obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.1 hr; exact ⟨_, rfl, trivial⟩
  | mutex o =>
    obtain ⟨o', h, rfl⟩ := Option.map_eq_some_iff.1 hr
    refine ⟨_, rfl, fun d hd => ?_⟩
    obtain ⟨e, he', hd⟩ := MutexOp.bound_opds h d hd
    exact Opd.Inside.desig he (ho e he') hd
  | split d rs =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h, regionsOf_in he
      (fun r hr o ho' => ho o (.tail _ (List.mem_flatten.2 ⟨r, hr, ho'⟩))) hp⟩
  | transfer =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h', rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h, Opd.Inside.desig he (ho _ (.tail _ (.head _))) h'⟩
  | depend =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h', rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h, (Opd.Inside.desig he (ho _ (.tail _ (.head _))) h').1⟩
  | unpin =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, h', rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h⟩
  | install =>
    obtain ⟨u, h', hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, (Opd.Inside.desig he (ho _ (.tail _ (.head _))) h').1, Opd.Inside.desig he (ho _ (.head _)) h⟩
  | fin e =>
    obtain ⟨d, h, rfl⟩ := Option.map_eq_some_iff.1 hr
    refine ⟨d, rfl, EndOp.Inside.request he ?_ h⟩
    cases e <;> exact ho _ (.head _)
  | endV => obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hr; exact ⟨_, rfl, (Opd.Inside.desig he (ho _ (.head _)) h).2⟩
  | release => obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hr; exact ⟨_, rfl, (Opd.Inside.desig he (ho _ (.head _)) h).1⟩
  | readV | follow | observe | derive | pin =>
    obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.1 hr; exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h⟩
  | write | store =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h⟩
  | rmw =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h, fun v v' => hn R vs v v' (evalAll_in he (fun o h => ho o (.tail _ h)) hv)⟩
  | cas =>
    obtain ⟨t, h, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨_, rfl, Opd.Inside.desig he (ho _ (.head _)) h⟩

/-- What a prepared call gives (B4.4.1–2): its operands, its implicit accesses and its destination name identities of `R` only. -/
structure Entering.Inside (R : IdSet) (t : Entering) : Prop where
  args : ∀ v ∈ t.args, v.2.Inside R
  implicit : ∀ i ∈ t.implicit, R.auth i.1 ∧ R.place i.2
  dest : ∀ d ∈ t.dest, R.auth d.1 ∧ R.place d.2

theorem Entering.Inside.mono (h : R.Le R') {t : Entering} (ht : t.Inside R) : t.Inside R' :=
  ⟨fun v hv => (ht.args v hv).mono h, fun i hi => ⟨h.auth _ (ht.implicit i hi).1, h.place _ (ht.implicit i hi).2⟩,
    fun d hd => ⟨h.auth _ (ht.dest d hd).1, h.place _ (ht.dest d hd).2⟩⟩

theorem Call.bound_in {env : Env} (he : EnvIn R O env) {c : Call} (hc : ∀ o ∈ c.opds, o.Inside R O) {t : Entering}
    (h : c.bound env = some t) : t.Inside R := by
  obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨is, hi, h⟩ := Option.bind_eq_some_iff.1 h
  have h₁ : ∀ v ∈ vs, v.2.Inside R := fun v hv' =>
    (capture_in he (fun e he => hc e.2 (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem he)))) hv v hv').2
  have h₂ := desigsOf_in he (fun o ho => hc o (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ho)))) hi
  split at h
  · cases h; exact ⟨h₁, h₂, nofun⟩
  · rename_i d hd
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨h₁, h₂, fun e he' => ?_⟩
    cases he'
    exact Opd.Inside.desig he (hc d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by rw [hd]; exact .head _))))) hu

theorem Entering.Inside.ceded {t : Entering} (h : t.Inside R) (g : Sig) : ∀ a ∈ t.ceded g, R.auth a := by
  intro a ha
  simp only [Entering.ceded, List.mem_append, List.mem_filterMap, List.mem_map] at ha
  rcases ha with (⟨v, hv, ha⟩ | ⟨i, hi, rfl⟩) | ⟨d, hd, rfl⟩
  · obtain ⟨q, -, ha⟩ := Option.bind_eq_some_iff.1 ha
    split at ha
    · cases ha
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ha
      have := h.args v hv
      cases hv' : v.2 with
      | desig a p => rw [hv'] at ht this; cases ht; exact this.1
      | data | desigs => rw [hv'] at ht; cases ht
  · exact (h.implicit i hi).1
  · exact (h.dest d (by simpa using hd)).1

/-- What a prepared launch yields and moves names identities of `R` only (B7.3). -/
theorem Entering.Inside.departs {t : Entering} (h : t.Inside R) (g : Func Θ X) : (g.departs t : Demand Θ).Inside R := by
  have desig : ∀ {v : Nat × LVal} {d : Nat × Nat}, v ∈ t.args → v.2.desig? = some d → R.auth d.1 ∧ R.place d.2 := fun {v d} hv hd => by
    have := h.args v hv
    cases hv' : v.2 with
    | desig a p => rw [hv'] at hd this; cases hd; exact this
    | data | desigs => rw [hv'] at hd; cases hd
  constructor
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨v, hv, ha⟩ := List.mem_filterMap.1 ha
      obtain ⟨q, -, ha⟩ := Option.bind_eq_some_iff.1 ha
      split at ha
      · cases ha
      · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 ha; exact (desig hv hd).1
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; exact (h.implicit i hi).1
  · intro w hw
    obtain ⟨v, hv, hw⟩ := List.mem_filterMap.1 hw
    obtain ⟨q, -, hw⟩ := Option.bind_eq_some_iff.1 hw
    split at hw
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hw; exact desig hv hd
    · cases hw

/-- The O14 of a unit that the activation at the end of the considered part owns (B2.1.4). -/
def Ctl.OwnUnit (O : Own) (q : Ctl Θ X) (d : Demand Θ) : Prop :=
  ∃ A p u, q.cur = .opening A p ∧ A.decl.unit = some u ∧ O.unit u ∧ u.request q.env = some d

/-- The request is that of a head which designates an owned operand (B4.6.1), in the activation that `K` belongs to, outside its deferred actions and its open calls. -/
def Ctl.OwnOp (R : IdSet) (O : Own) (K : List (Kont Θ X)) (q : Ctl Θ X) (d : Demand Θ) : Prop :=
  ∃ M K' h x alt fail, q.kont = M ++ K' ∧ K'.map Kont.bare = K.map Kont.bare ∧ q.cur = .run (.op h x alt fail) ∧ h.Owned R (O.over M) ∧ (∃ o ∈ h.opds, (O.over M).op o) ∧
    h.request q.env = some (.core d)

/-- The exempt operands of an activation are those that it owns: an open call and a deferred action have none. -/
theorem over_op {o : Opd} : ∀ {M : List (Kont Θ X)}, (O.over M).op o → O.op o
  | [], h => h
  | κ :: M, h => by cases κ <;> first | exact h.elim | exact over_op (M := M) h

theorem Ctl.OwnOp.none {K : List (Kont Θ X)} {q : Ctl Θ X} {d : Demand Θ} (h : q.OwnOp R O K d) (ho : ∀ o, ¬ O.op o) : False := by
  obtain ⟨M, _, _, _, _, _, -, -, -, -, ⟨o, -, h⟩, -⟩ := h; exact ho o (over_op h)

/-- The result of a mute head designates nothing (B1.4.2–5). -/
theorem Head.Mute.result {h : Head Θ X} (hm : h.Mute) {env : Env} {d : Demand Θ} (hr : h.request env = some (.core d)) (S : SC) (o : Obs) : PayIn R (result S d o).2 := by
  have key : ∀ {t : Option (Nat × Nat)} {g : Nat × Nat → Demand Θ}, t.map (fun t => (.core (g t) : Req Θ X)) = some (.core d) → ∃ t, d = g t := fun h => by
    obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨t, rfl⟩
  intro v hv
  cases h <;> first | exact hm.elim | skip
  case readV => obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 hr; cases h; cases o <;> first | (cases hv; done) | (cases hv; trivial)
  case endV => obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 hr; cases h; cases o <;> cases hv
  case write | transfer | install =>
    obtain ⟨t, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨u, -, h⟩ := Option.map_eq_some_iff.1 hr
    cases h; cases o <;> cases hv

/-- The control is at the epilogue of an entry that delivers the status `t` (B1.6; B5.9.1). -/
def Ctl.Reports (P : Program Θ X) (q : Ctl Θ X) (t : Status) : Prop :=
  P.status = some t ∧ q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []

/-- **Every request of a control in `R` names identities of `R` only** (B2.1.4, B4.1), but the O14 of an owned unit, the heads that designate an owned operand, the O4 and the O7
of the invocation that `K` starts with, once its body is complete, and the O4 of the status of the entry, which is not one of its plan. -/
theorem Ctl.Inside.request {P : Program Θ X} {K : List (Kont Θ X)} {q : Ctl Θ X} (hq : q.Inside R O K) (hu : q.phase.User) {r : Req Θ X}
    (hr : request P q = some r) : (∃ d, r = .core d ∧ (d.Inside R ∨ q.OwnUnit O d ∨ q.OwnOp R O K d)) ∨ Crosses K q ∧ (∃ I k, q.kont = .frame I :: k ∧ r = .core I.request) ∨
      ∃ t, q.Reports P t ∧ r = .core (.transfer t.a t.p t.r t.d) := by
  obtain ⟨M, K', hkt, hK, he, hp, hc, hk⟩ := hq
  rcases request_user hu hr with ⟨hd, x, alt, fail, hcur, hreq⟩ | ⟨hx₁, hx₂, hx₃, rfl⟩ | ⟨A, p, u, d, hcur, hau, hreq, rfl⟩ |
    ⟨w, A, e, t, d, hcur, hreq, rfl⟩ | ⟨w, A, u, hcur, hau, rfl⟩ | ⟨c, t, hcur, hent, rfl⟩ | ⟨I, k, hcur, hkk, rfl⟩ | ⟨c, x, t, hcur, hent, rfl⟩ | ⟨-, -, -, rfl⟩
  · rw [hcur] at hc
    have inside : hd.Inside R (O.over M) → ∃ d, r = .core d ∧ (d.Inside R ∨ q.OwnUnit O d ∨ q.OwnOp R O K d) := fun h => by
      obtain ⟨d, h₁, h₂⟩ := Head.Inside.request he h hreq
      exact ⟨d, h₁, .inl h₂⟩
    refine .inl (hc.1.elim inside fun ho => ?_)
    by_cases hall : ∀ o ∈ hd.opds, o.Inside R (O.over M)
    · exact inside (ho.1.inside hall)
    · obtain ⟨o, ho', hn⟩ : ∃ o ∈ hd.opds, ¬ o.Inside R (O.over M) := by
        refine Classical.byContradiction fun h => hall fun o ho => Classical.byContradiction fun hn => h ⟨o, ho, hn⟩
      obtain ⟨d, rfl⟩ : ∃ d, r = .core d := by
        have hm := ho.1
        cases hd <;> first | exact hm.elim | skip
        case readV | endV => obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 hreq; exact ⟨_, h.symm⟩
        case write | transfer | install =>
          obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 hreq
          obtain ⟨u, -, h⟩ := Option.map_eq_some_iff.1 h
          exact ⟨_, h.symm⟩
      exact ⟨d, rfl, .inr (.inr ⟨M, K', hd, x, alt, fail, hkt, hK, hcur, ho, ⟨o, ho', (ho.2 o ho').resolve_left hn⟩, hreq⟩)⟩
  · cases hst : P.status with
    | none => rw [epilogue_none hst]; exact .inl ⟨_, rfl, .inl trivial⟩
    | some t => exact .inr (.inr ⟨t, ⟨hst, hx₁, hx₂, hx₃⟩, by unfold Program.epilogue; rw [hst]⟩)
  · rw [hcur] at hc
    refine .inl ⟨d, rfl, ?_⟩
    rcases hc.1.decl.unit u hau with hn | ⟨h₁, h₂⟩
    · refine .inr (.inl ⟨A, p, u, hcur, hau, ?_, hreq⟩)
      have : ∀ {M : List (Kont Θ X)}, (O.over M).unit u → O.unit u := by
        intro M
        induction M with
        | nil => exact id
        | cons κ M ih => cases κ <;> first | exact ih | exact fun h => h.elim
      exact this hn
    · obtain ⟨t, ht, hreq⟩ := Option.bind_eq_some_iff.1 hreq
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hreq
      exact .inl ⟨(Opd.Inside.desig he h₁ ht).2, (Opd.Inside.desig he h₂ ho).2⟩
  · rw [hcur] at hc
    exact .inl ⟨d, rfl, .inl (EndOp.Inside.request he (hc.2 _ (.head _)) hreq)⟩
  · rw [hcur] at hc
    have := hc.1.unit u hau
    exact .inl ⟨_, rfl, .inl this⟩
  · rw [hcur] at hc
    exact .inl ⟨_, rfl, .inl ((Call.bound_in he hc (entering_some.1 hent).2.1).ceded _)⟩
  · cases M with
    | nil => exact .inr (.inl ⟨⟨rest_ne (hkt.symm.trans hkk) hK, by rw [hkt]; exact hK, .inl hcur⟩, I, k, hkk, rfl⟩)
    | cons κ M =>
      rw [hkk, List.cons_append, List.cons.injEq] at hkt
      obtain ⟨rfl, -⟩ := hkt
      refine .inl ⟨_, rfl, .inl ?_⟩
      unfold Invocation.request
      split
      · rename_i t ht _
        have := hk.1.2.2 t ht
        exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
      · trivial
  · rw [hcur] at hc
    exact .inl ⟨_, rfl, .inl ((Call.bound_in he hc.2 (launching_some.1 hent).2.1).departs _)⟩
  · exact .inl ⟨_, rfl, .inl trivial⟩

/-- What a request can designate without naming it. By the read of a pointer field (B6.3.5), and by the acquisition of a mutex (S2 C16): each authority stored in a place, and the place that it designates at an ordered shape, are in `R`. By a projection (B1.4.2–5): each structural part of a place of `R`
is in `R`. -/
structure Open (S : SC) (R : IdSet) : Prop where
  stored : ∀ x l, HeldBy S x l → R.auth x ∧ ∀ s q, pointee S s x = some q → R.place q
  parts : ∀ p q, R.place p → partOf S.P q p → R.place q

/-- More shown authorities, on the same places, show no more by the storage (B6.3.5). -/
theorem Open.grow {S : SC} (h : Open S R) (ha : ∀ a, R.auth a → R'.auth a) (hp : ∀ p, R.place p ↔ R'.place p) : Open S R' :=
  ⟨fun x l hx => ⟨ha _ (h.stored x l hx).1, fun s q hq => (hp q).1 ((h.stored x l hx).2 s q hq)⟩, fun p q h₁ h₂ => (hp q).1 (h.parts p q ((hp p).2 h₁) h₂)⟩

theorem LVal.inside_iff {v : LVal} : v.Inside R ↔ ∀ t ∈ v.designs, R.auth t.1 ∧ R.place t.2 := by
  cases v with
  | data => exact ⟨fun _ => nofun, fun _ => trivial⟩
  | desig a p => exact ⟨fun h t ht => by cases List.mem_singleton.1 ht; exact h, fun h => h _ (.head _)⟩
  | desigs l => exact Iff.rfl

/-- The lawful designations of a pure operation are in `R`, if those of its operands are (B1.4.2–5). -/
theorem projects_in {S : SC} (h : Open S R) {vs : List LVal} {v : LVal} (hv : ∀ u ∈ vs, u.Inside R) (hp : Projects S.P vs v) : v.Inside R :=
  LVal.inside_iff.2 fun t ht => by
    obtain ⟨u, hu, e, hpart⟩ := hp t ht
    obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
    have := LVal.inside_iff.1 (hv w hw) u hu
    exact ⟨e ▸ this.1, h.parts _ _ this.2 hpart⟩

/-- The result of the read of a pointer field: the contents, or the designation that the stored authority gives. -/
theorem followed_in {S : SC} (h : Open S R) {p : Nat} {s : UnitShape} {vs : List Nat} : (followed S p s vs).Inside R := by
  unfold followed
  cases hq : ((unitOf (region S p)).bind (stored S)).bind fun x => (pointee S s x).map fun q => LVal.desig x q with
  | none => trivial
  | some v =>
    obtain ⟨x, hx, hq⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨l, -, hl⟩ := Option.bind_eq_some_iff.1 hx
    have hl : HeldBy S x l := by have := List.find?_some hl; exact of_decide_eq_true this
    exact ⟨(h.stored x l hl).1, (h.stored x l hl).2 s q hq'⟩

/-- What the result of a request designates (S1 §60, §61, §71, §72; B1.4.2–5; B6.3.5): places that the request names, identities that it creates, the
next ones of the state, what an authority stored in the state designates, and what its pure value designates. -/
theorem result_in {c : Nat} {st : Shared} {d : Demand Θ} (hd : d.Inside R ∨ ∃ pr ow s, d = .alloc pr ow s) (hk : KPre c d st) (o : Obs)
    (ha : ∀ a, st.S.A.length ≤ a → a < (effS st.S c d o).A.length → R.auth a)
    (hp : ∀ p, st.S.P.length ≤ p → p < (effS st.S c d o).P.length → R.place p) (hS : (∃ a p s, d = .follow a p s) ∨ (∃ m s, d = .mutex (.acquire m s)) → Open st.S R)
    (hf : ∀ f vs, d = .pure f vs → (Θ.pureFn f vs).Inside R) : PayIn R (result st.S d o).2 := by
  intro v hv
  cases d with
  | follow => cases o <;> first | (cases hv; done) | (cases hv; exact followed_in (hS (.inl ⟨_, _, _, rfl⟩)))
  | value => rcases hd with hd | ⟨_, _, _, h⟩ <;> cases hv; exact hd; cases h
  | pure => cases hv; exact hf _ _ rfl
  | rmw =>
    cases o <;> cases hv
    rcases hd with hd | ⟨_, _, _, h⟩
    · exact hd.2 _ _
    · cases h
  | derive a p m =>
    cases hv
    rcases hd with hd | ⟨_, _, _, h⟩
    · exact ⟨ha _ (Nat.le_refl _) (by
        show _ < (st.S.A ++ [_]).length
        rw [List.length_append]; exact Nat.lt_succ_self _), hd.2⟩
    · cases h
  | split a p rs =>
    cases hv
    rcases hd with hd | ⟨_, _, _, h⟩
    · intro t ht
      obtain ⟨⟨r, i⟩, hm, rfl⟩ := List.mem_map.1 ht
      have hi := List.mem_zipIdx hm
      have hr : r ∈ rs := by rw [hi.2.2]; exact List.getElem_mem _
      refine ⟨ha _ (Nat.le_add_right ..) ?_, ?_⟩
      · show _ < (st.S.A ++ (splitRegions st.S rs).map _).length
        rw [List.length_append, List.length_map, splitRegions, List.length_map]
        have := hi.2.1; simp only at this ⊢; omega
      · match r, hr with
        | [q], hr => exact hd.2 _ hr _ (.head _)
        | [], _ | _ :: _ :: _, _ => exact hd.1.2
    · cases h
  | alloc pr ow s =>
    cases hv
    have hne := hk.nonempty
    have hroot := hk.oneRoot
    refine ⟨ha _ (Nat.le_refl _) ?_, hp _ (Nat.le_refl _) ?_⟩
    · show _ < (st.S.A ++ (rootIdx (s.at st.S.P.length).toShape).map _).length
      rw [List.length_append, List.length_map, hroot]; exact Nat.lt_succ_self _
    · show _ < (allocP (st.S.view c) ow (s.at st.S.P.length)).length
      have : 0 < (s.at st.S.P.length).length := List.length_pos_iff.2 hne
      rw [allocP, shapeP, List.length_append, List.length_map, List.length_range]
      simp only [List.length_map, LocalShape.toShape]
      exact Nat.lt_add_of_pos_right this
  | enter => cases hv; trivial
  | launch => cases hv; trivial
  | mutex op =>
    cases op with
    | acquire m s =>
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨g, hg, hq⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨l, -, hl⟩ := Option.bind_eq_some_iff.1 hg
      have hl : HeldBy st.S g l := by have := List.find?_some hl; exact of_decide_eq_true this
      refine ⟨ha _ (Nat.le_refl _) ?_, ((hS (.inr ⟨m, s, rfl⟩)).stored g l hl).2 s q hq⟩
      show _ < (effS st.S c (.mutex (.acquire m s) : Demand Θ) o).A.length
      simp only [effS, hg]
      show _ < (st.S.A ++ [_]).length
      rw [List.length_append]; exact Nat.lt_succ_self _
    | _ => cases hv
  | _ => cases o <;> first | (cases hv; done) | (cases hv; trivial)

/-! ## The frame of a callee (B4.5.1) -/

/-- The identities of the frame of a function, relative to it: its root authorities and its places. -/
def Func.scope (g : Func Θ X) : IdSet := upTo g.parts.length g.frame.length

/-- The body of the function names identities of its own frame only (B4.5.1): its literals are relative to the frame, and none designates an
identity that is not created with it. -/
def Func.Local (g : Func Θ X) : Prop := g.body.Inside g.scope .none

theorem joined_length : ∀ {l : List UnitShape} {n : Nat}, (Func.joined n l).length = (l.map List.length).sum
  | [], _ => rfl
  | s :: l, n => by simp [Func.joined, joined_length (l := l)]

private theorem sum_take_lt : ∀ {l : List Nat} {k : Nat}, (∀ n ∈ l, 0 < n) → k < l.length → (l.take k).sum < l.sum
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | n :: l, 0, h, _ => by have := h n (.head _); simp only [List.take_zero, List.sum_nil, List.sum_cons]; omega
  | n :: l, k + 1, h, hk => by
    have := sum_take_lt (l := l) (k := k) (fun n hn => h n (.tail _ hn)) (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.sum_cons]; omega

/-- A place of the schema is a place of the frame (B4.5.1). -/
theorem Func.place_lt {g : Func Θ X} (hg : g.Formed) {k : Nat} (hk : k < g.parts.length) : g.place k < g.frame.length := by
  unfold Func.frame Func.place
  rw [joined_length, List.map_take]
  refine sum_take_lt (fun n hn => ?_) (by simpa using hk)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
  exact List.length_pos_iff.2 (hg.2.2.2.1 s hs).1

theorem Func.parts_length {g : Func Θ X} :
    g.parts.length = 1 + g.schema.slots + g.homes.length + g.sig.result.toList.length + g.schema.locals.length := by
  simp only [Func.parts, List.length_cons, List.length_append, List.length_replicate, List.length_map]; omega

theorem Func.home_lt {g : Func Θ X} {i : Nat} {q : Param} (hi : g.sig.params[i]? = some q) (hq : q.mode.byValue) :
    g.home i < 1 + g.schema.slots + g.homes.length := by
  have hlt := (List.getElem?_eq_some_iff.1 hi)
  have h₁ : g.homes.length = ((g.sig.params.take i).filter (·.mode.byValue)).length +
      ((g.sig.params.drop i).filter (·.mode.byValue)).length := by
    rw [Func.homes, List.length_map, ← List.length_append, ← List.filter_append, List.take_append_drop]
  have h₂ : 0 < ((g.sig.params.drop i).filter (·.mode.byValue)).length := by
    rw [List.drop_eq_getElem_cons hlt.1, hlt.2, List.filter_cons_of_pos (p := fun x : Param => x.mode.byValue) hq]; exact Nat.succ_pos _
  unfold Func.home; omega

/-- The set `R` contains the identities of the frame of `g` that starts at `a` and `p` (B4.5.1). -/
structure Func.Placed (g : Func Θ X) (R : IdSet) (a p : Nat) : Prop where
  auth : ∀ i < g.parts.length, R.auth (a + i)
  place : ∀ j < g.frame.length, R.place (p + j)

theorem Func.Placed.designate {g : Func Θ X} (hg : g.Formed) {a p : Nat} (h : g.Placed R a p) {k : Nat} (hk : k < g.parts.length) :
    (g.designate a p k).Inside R := ⟨h.auth k hk, h.place _ (Func.place_lt hg hk)⟩

/-- The bindings of a callee (B4.5.1): the designations of its frame, but its internal places, and those that it has received. -/
theorem Func.env_in {g : Func Θ X} {a p : Nat}
    (h : ∀ k, 1 + g.schema.slots ≤ k → k < g.parts.length → (g.designate a p k).Inside R) {t : Entering} (ht : t.Inside R) :
    EnvIn R .none (g.env a p t) := by
  refine install_in ⟨fun _ _ _ h => (nomatch h), nofun⟩ fun n hn => ⟨List.not_mem_nil, ?_⟩
  have hlen := g.parts_length
  simp only [Func.names, List.mem_append, List.mem_filterMap, List.mem_map] at hn
  rcases hn with ⟨m, -, hv⟩ | ⟨m, hm, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨v, hv', rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨q, hq, hv⟩ := Option.bind_eq_some_iff.1 hv'
    split at hv
    · rename_i hb
      cases hv
      exact h _ (by unfold Func.home; omega) (by have := Func.home_lt (g := g) hq hb; omega)
    · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact ht.args w (List.mem_of_find?_eq_some hw)
  · exact ht.implicit _ (List.of_mem_zip hm).2
  · refine h _ (by unfold Func.stage; omega) ?_
    have : 0 < g.sig.result.toList.length := List.length_pos_of_mem hs
    unfold Func.stage; omega
  · refine h _ (by unfold Func.localAt Func.stage; omega) ?_
    have := List.mem_zipIdx hm
    unfold Func.localAt Func.stage; omega

theorem Func.delivery_in {g : Func Θ X} (hg : g.Formed) {a p : Nat} (h : g.Placed R a p) {t : Entering} (ht : t.Inside R) :
    ∀ d ∈ g.delivery a p t, d.Inside R := by
  intro d hd
  obtain ⟨s, hs, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hd
  have hk : g.stage < g.parts.length := by
    have := g.parts_length
    have : 0 < g.sig.result.toList.length := by rw [hs]; exact Nat.one_pos
    unfold Func.stage; omega
  exact ⟨h.auth _ hk, h.place _ (Func.place_lt hg hk), ht.dest u hu⟩

/-- An owner of the frame-relative places owns the same units and the same operands once the frame is placed. -/
def Own.At (O₀ O : Own) (a p : Nat) : Prop := O₀.names = O.names ∧
  (∀ u : UnitDecl, O₀.unit u → O.unit { u with prov := u.prov.rebase a p, owner := u.owner.rebase a p }) ∧ ∀ o : Opd, O₀.op o → O.op (o.rebase a p)

section
variable {R₀ : IdSet} {O₀ : Own} {a p : Nat}

theorem LVal.Inside.rebase (ha : ∀ i, R₀.auth i → R.auth (a + i)) (hp : ∀ j, R₀.place j → R.place (p + j)) : ∀ {v : LVal}, v.Inside R₀ →
    (v.rebase a p).Inside R
  | .data _, _ => trivial
  | .desig _ _, h => ⟨ha _ h.1, hp _ h.2⟩
  | .desigs l, h => fun t ht => by
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact ⟨ha _ (h t' ht').1, hp _ (h t' ht').2⟩

theorem Opd.Inside.rebase (ha : ∀ i, R₀.auth i → R.auth (a + i)) (hp : ∀ j, R₀.place j → R.place (p + j)) (hO : O₀.At O a p) :
    ∀ {o : Opd}, o.Inside R₀ O₀ → (o.rebase a p).Inside R O
  | .lit _, h => LVal.Inside.rebase ha hp h
  | .var x, h | .nth x _, h => show x ∉ O.names from hO.1 ▸ h

theorem Head.opds_rebase : ∀ h : Head Θ X, (h.rebase a p).opds = h.opds.map (·.rebase a p)
  | .value _ _ | .pure _ _ | .ext _ _ | .readV _ | .follow _ _ | .endV _ | .observe _ _ | .derive _ _ | .release _ | .pin _ | .join _ | .write _ _
  | .store _ _ _ | .rmw _ _ _ _ | .cas _ _ _ _ _ _ | .transfer _ _ | .depend _ _ | .install _ _ | .unpin _ _
  | .fin (.release _) | .fin (.endV _) => rfl
  | .split d rs => by simp [Head.rebase, Head.opds, List.map_flatten]
  | .mutex o => by cases o <;> rfl

theorem Own.At.strict {O : Own} (hO : O₀.At O a p) : O₀.strict.At O.strict a p := ⟨hO.1, hO.2.1, fun _ h => h.elim⟩

private theorem inside_rebase (ha : ∀ i, R₀.auth i → R.auth (a + i)) (hp : ∀ j, R₀.place j → R.place (p + j)) {q : Plan Θ X} :
    ∀ {O₀ O : Own}, O₀.At O a p → q.Inside R₀ O₀ → (q.rebase a p).Inside R O := by
  have opd : ∀ {O₀ O : Own}, O₀.At O a p → ∀ {o : Opd}, o.Inside R₀ O₀ → (o.rebase a p).Inside R O := fun {_ _} hO {_} h => Opd.Inside.rebase ha hp hO h
  have fin : ∀ {O₀ O : Own}, O₀.At O a p → ∀ {e : EndOp}, e.Inside R₀ O₀ → (e.rebase a p).Inside R O := fun {_ _} hO {e} h => by cases e <;> exact opd hO h
  have head : ∀ {O₀ O : Own}, O₀.At O a p → ∀ {h : Head Θ X}, h.Inside R₀ O₀ → (h.rebase a p).Inside R O := fun {_ _} hO {h} hh => by
    refine ⟨fun o ho => ?_, fun v hv => ?_, ?_⟩
    · rw [Head.opds_rebase] at ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      exact opd hO (hh.opds o' ho')
    · cases h <;> first | (cases hv; done) | skip
      rw [List.mem_singleton.1 hv]; exact LVal.Inside.rebase ha hp (hh.lits _ (.head _))
    · have := hh.honest; cases h <;> exact this
  have owned : ∀ {O₀ O : Own}, O₀.At O a p → ∀ {h : Head Θ X}, h.Owned R₀ O₀ → (h.rebase a p).Owned R O := fun {_ _} hO {h} hh => by
    refine ⟨by have := hh.1; cases h <;> exact this, fun o ho => ?_⟩
    rw [Head.opds_rebase] at ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
    exact (hh.2 o' ho').imp (opd hO) (hO.2.2 o')
  have scope : ∀ {O₀ O : Own}, O₀.At O a p → ∀ {d : ScopeDecl}, d.Inside R₀ O₀ → (d.rebase a p).Inside R O := fun {_ _} hO {d} h => by
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun e he => ?_, fun x hx => ?_⟩
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hu; exact h.parts u' hu'
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hu
      exact (h.unit u' hu').imp (hO.2.1 u') fun ⟨h₁, h₂⟩ => ⟨opd hO h₁, opd hO h₂⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; exact fin hO (h.ends e' he')
    · have := h.spares x (hO.1 ▸ hx)
      refine ⟨this.1, fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hu; exact this.2 u' hu'
  have call : ∀ {O₀ O : Own}, O₀.At O a p → ∀ {c : Call}, (∀ o ∈ c.opds, o.Inside R₀ O₀) → ∀ o ∈ (c.rebase a p).opds, o.Inside R O := by
    intro _ _ hO c hq o ho
    simp only [Call.opds, Call.rebase, List.mem_append, List.mem_map, List.map_map, Function.comp_apply, Option.mem_toList,
      Option.map_eq_some_iff] at ho
    rcases ho with ho | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · have : ∃ e, c.fn.opd? = some e ∧ o = e.rebase a p := by
        cases hf : c.fn <;> rw [hf] at ho <;> cases ho
        exact ⟨_, rfl, rfl⟩
      obtain ⟨e, he, rfl⟩ := this
      exact opd hO (hq e (List.mem_append_left _ (by simpa using he)))
    · exact opd hO (hq e.2 (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem he))))
    · exact opd hO (hq e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he))))
    · exact opd hO (hq e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simpa using he)))))
  induction q with
  | skip | trap => exact fun _ _ => trivial
  | op h x q r iq ir => exact fun hO hq => ⟨hq.1.imp (head hO) (owned hO), hO.1 ▸ hq.2.1, iq hO hq.2.2.1, ir hO hq.2.2.2⟩
  | seq q r iq ir | edge _ q r iq ir => exact fun hO hq => ⟨iq hO hq.1, ir hO hq.2⟩
  | cond t q r iq ir => exact fun hO hq => ⟨by cases t <;> first | exact LVal.Inside.rebase ha hp hq.1 | exact trivial, iq hO hq.2.1, ir hO hq.2.2⟩
  | loop q iq => exact fun hO hq => iq hO hq
  | block ℓ x q iq => exact fun hO hq => ⟨hO.1 ▸ hq.1, iq hO hq.2⟩
  | exit w o =>
    intro _ _ hO hq e he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he; exact opd hO (hq e' he')
  | scope d q iq => exact fun hO hq => ⟨scope hO hq.1, iq hO hq.2⟩
  | intro x o => exact fun hO hq => ⟨hO.1 ▸ hq.1, opd hO hq.2⟩
  | register d q iq =>
    intro _ _ hO hq
    refine ⟨fun e he => ?_, scope hO hq.2.1, iq hO.strict hq.2.2⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨hO.1 ▸ (hq.1 e' he').1, opd hO (hq.1 e' he').2⟩
  | call c => exact fun hO hq => call hO hq
  | launch c x => exact fun hO hq => ⟨hO.1 ▸ hq.1, call hO hq.2⟩

theorem Plan.Inside.rebase (ha : ∀ i, R₀.auth i → R.auth (a + i)) (hp : ∀ j, R₀.place j → R.place (p + j)) (hO : O₀.At O a p) :
    ∀ {q : Plan Θ X}, q.Inside R₀ O₀ → (q.rebase a p).Inside R O := fun hq => inside_rebase ha hp hO hq

end

/-- What a callee evaluates names identities of its frame, and those that it has received (B4.5.1–3). -/
theorem Func.code_in {g : Func Θ X} (hg : g.Formed) (hl : g.Local) {a p : Nat} (h : g.Placed R a p) {t : Entering} (ht : t.Inside R) :
    (g.code a p t : Plan Θ X).Inside R .none := by
  have hlen := g.parts_length
  have h0 : g.place 0 = 0 := rfl
  have nil : ∀ {x : Option Nat}, ∀ y ∈ Own.none.names, x ≠ some y := fun _ h => (nomatch h)
  refine ⟨⟨⟨.inl ⟨fun o ho => ?_, nofun, trivial⟩, nil, trivial, trivial⟩, ?_⟩, nil, ?_⟩
  · simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact h.designate hg (k := 0) (by omega)
    · trivial
  · have := ht.args
    generalize t.args = l at this
    induction l with
    | nil => trivial
    | cons v l ih =>
      refine ⟨?_, ih fun w hw => this w (.tail _ hw)⟩
      have hv := this v (.head _)
      have hd : ∀ {m}, (g.sig.params[v.1]?).map Param.mode = some m → m.byValue → (g.designate a p (g.home v.1)).Inside R := by
        intro m hm hb
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hm
        exact h.designate hg (by have := Func.home_lt (g := g) hq hb; omega)
      unfold Func.installs
      split
      · rename_i hm
        refine ⟨.inl ⟨fun o ho => ?_, nofun, trivial⟩, nil, trivial, trivial⟩
        simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hv
        · exact hd hm rfl
      · rename_i hm
        refine ⟨.inl ⟨fun o ho => ?_, nofun, trivial⟩, nil, trivial, trivial⟩
        simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hd hm rfl
        · exact hv
      · trivial
  · exact Plan.Inside.rebase (fun i hi => h.auth i hi) (fun j hj => h.place j hj) ⟨rfl, fun _ h => h, fun _ h => False.elim h⟩ hl

/-- **The control that a launch installs names identities of its frame, and those that its creator has given** (B7.3, B7.5; B4.5.1–3): it has the bindings of a callee, and nothing below it. -/
theorem Func.launched_in {g : Func Θ X} (hg : g.Formed) (hl : g.Local) {a p : Nat} (h : g.Placed R a p) {t : Entering} (ht : t.Inside R) :
    (g.launched a p t).Inside R .none [] :=
  ⟨[], [], rfl, rfl, Func.env_in (fun _ _ hk => h.designate hg hk) ht, nofun, Func.code_in hg hl h ⟨nofun, nofun, nofun⟩, trivial⟩

/-! ## The control after an operation -/

/-- User code goes on after an operation, or its entry has returned (B1.6). -/
theorem resumeDone_begun {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (e : Edge) (res : Option LVal) :
    (resumeDone P q e res).phase.Begun := by
  have hb := hu.begun
  have back : ∀ I k, (q.back I k).phase.Begun := fun I k => by unfold Ctl.back; split <;> exact hb
  unfold resumeDone
  split
  · rename_i h; exact absurd h (hb _)
  · split
    · exact back _ _
    · intro n h
      cases hs : P.status <;> simp [hs] at h
  · exact fun _ h => (nomatch h)
  · split
    · exact back _ _
    · exact hb
  · split <;> exact hb
  · exact hb
  · exact hb
  · split <;> exact hb
  all_goals exact hb

/-- **The control after an operation stays in `R'`**, a larger set that contains what the operation creates, or goes on in the
continuations below (B1.2, B4.6.1). The O6 of a call starts an activation that names identities of its own frame, and its O7
gives the caller its own bindings back. -/
theorem done_in {P : Program Θ X} {K : List (Kont Θ X)} {q : Ctl Θ X} (hu : q.phase.User) (hq : q.Inside R O K) (hR : R.Le R')
    (e : Edge) {res : Option LVal} (hres : PayIn R' res)
    (hunit : ∀ A p u, q.cur = .opening A p → A.decl.unit = some u → ∀ a r, res = some (.desig a r) →
      ∀ i < u.shape.length, R'.place (r + i))
    (hcall : ∀ c t, q.cur = .run (.call c) → P.entering q.env c = some t → ∀ f a p, res = some (.data [f, a, p]) →
      t.1.Local ∧ t.1.Placed R' a p) : (resumeDone P q e res).Inside R' O K ∨ Crosses K q := by
  obtain ⟨M, K', hkt, hK, he, hp, hc, hk⟩ := hq.mono hR
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hkt he hp hc hk hu hunit hcall ⊢
  subst hkt
  have keep : ∀ {e p c}, EnvIn R' (O.over M) e → PayIn R' p → c.Inside R' (O.over M) →
      (⟨ph, e, p, c, M ++ K', n⟩ : Ctl Θ X).Inside R' O K := fun h₁ h₂ h₃ => ⟨M, K', rfl, hK, h₁, h₂, h₃, hk⟩
  -- the end of an invocation
  have ended : ∀ {I k}, M ++ K' = .frame I :: k → cur = .run .skip →
      ((⟨ph, env, pay, .run .skip, M ++ K', n⟩ : Ctl Θ X).back I k).Inside R' O K ∨ Crosses K ⟨ph, env, pay, cur, M ++ K', n⟩ := by
    intro I k hkk hcur
    cases M with
    | nil => exact .inr ⟨rest_ne hkk hK, hK, .inl hcur⟩
    | cons κ M =>
      simp only [List.cons_append, List.cons.injEq] at hkk
      obtain ⟨rfl, rfl⟩ := hkk
      unfold Ctl.back
      split
      · exact .inl ⟨.frame { I with sent := true } :: M, K', rfl, hK, he, hp, trivial, hk⟩
      · exact .inl ⟨M, K', rfl, hK, hk.1.1, hk.1.2.1, trivial, hk.2⟩
  have same : (⟨ph, env, pay, cur, M ++ K', n⟩ : Ctl Θ X).Inside R' O K := keep he hp hc
  unfold resumeDone
  split
  · rename_i h; simp only at h; subst h; exact (show False from hu).elim
  · rename_i h₁ h₂; simp only at h₁ h₂; subst h₁; subst h₂
    split
    · rename_i I k h; exact ended h rfl
    · exact .inl ⟨M, K', rfl, hK, he, hp, trivial, hk⟩
  · rename_i h; simp only at h; subst h; exact (show False from hu).elim
  · rename_i h _ _ _; simp only at h; subst h
    split
    · rename_i I k h; exact ended h rfl
    · exact .inl same
  · rename_i c h _ _; simp only at h; subst h
    split
    · rename_i t f a p ht
      obtain ⟨hl, hpl⟩ := hcall _ _ rfl ht f a p rfl
      have hent := entering_some.1 ht
      have hg := (resolve_some (select_some.1 hent.1).2.1).2.2.1
      have hin := Call.bound_in he hc hent.2.1
      exact .inl ⟨.frame _ :: M, K', rfl, hK, Func.env_in (fun k _ hk => hpl.designate hg hk) hin, nofun, Func.code_in hg hl hpl hin,
        ⟨he, hp, Func.delivery_in hg hpl hin⟩, hk⟩
    · exact .inl same
  · rename_i h _ _; simp only at h; subst h
    exact .inl (keep (bind_in he hc.1 hres) hp trivial)
  · rename_i h _ _; simp only at h; subst h
    refine .inl (keep (bind_in he hc.2.1 hres) hp ?_)
    cases e
    · exact trivial
    · exact hc.2.2.1
  · rename_i A p h _ _; simp only at h; subst h
    split
    · rename_i env' u h
      simp only [Activation.created, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨d, hd, o, -, t, ⟨v, hv, ht⟩, h⟩ := h
      cases h
      cases v <;> cases ht
      have hv' := hres _ hv
      refine .inl ⟨.scope { A with unit := some _ } :: M, K', rfl, hK, install_in he fun p' hp' => ?_, hp, hc.2.2,
        ⟨hc.1.decl, hc.1.binds, fun u hu => (by cases hu; exact hv'), hc.1.acts⟩, hk⟩
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp'
      exact ⟨fun hn => (hc.1.decl.spares _ hn).2 d hd (List.mem_map_of_mem hp₀), hv'.1,
        hunit A _ d rfl hd _ _ hv _ (hc.1.decl.parts d hd p₀ hp₀)⟩
    · exact .inl same
  · rename_i h _ _; simp only at h; subst h
    exact .inl (keep he hp ⟨hc.1, (List.forall_mem_cons.1 hc.2).2⟩)
  · rename_i h _ _; simp only at h; subst h
    exact .inl (keep he hp ⟨⟨hc.1.decl, hc.1.binds, nofun, hc.1.acts⟩, hc.2⟩)
  · exact .inl same

end

end Ern.ControlFlow
