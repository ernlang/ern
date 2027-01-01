import Ern.ControlFlow.Channel
import Ern.ControlFlow.Relocate

/-!
# The return of a recoverable result (B4.6.1, B5.1.1–3, B5.2.2, B5.4.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.1.1–3, B5.2.2, B4.6.1. A function whose signature declares a channel returns by one construct only:

* `ResultSlot`: the place `P` where the result is prepared, as the body sees it: the target of the returns, its reserved name, the decoding of the channel, and the literals of its elements;
* `Returning`: the evaluation of what is returned, in the region of its protocol (B5.5.3); then, after its boundary, the establishment in `P` of the active payload and of the discriminant, the filling
  of the leaves that they do not cover, and the selection of the return. `Selecting.known` is that of a constructor, whose alternative the construction gives; `Selecting.tagged` reads the discriminant
  of `P` once, decodes it, and chooses between two transfers to the same target, with the two reasons;
* `Returning.Formed`: each leaf of `P` is established once, the discriminant with the code of the alternative, and no filled leaf belongs to its payload (B5.2.2);
* `Rends`: outside these constructs no head of the body designates `P`, no transfer has the target of the returns, and the body does not complete normally: an implicit return is one of these constructs
  (B5.1.2). It is a derivation, as `Sited`, since the plan alone does not say where a construct starts;
* `Func.Channeled`: the formation of a function with a channel. Its isolation (`Func.Isolated`) is decided on the declarations: no name and no literal of the body designates `P` (B4.6.1).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The place of the result (B4.6.1) -/

/-- The place `P` where a body prepares its result (B4.6.1): the target of its returns, the reserved name of `P`, the pure operation that decodes the discriminant (B1.4.6; B5.1.1), and the root authority and the
root place of `P`. -/
structure ResultSlot (Θ : Contracts) where
  ret : Nat
  name : Nat
  decode : Option Θ.PureOp
  auth : Nat
  place : Nat

namespace ResultSlot
variable (T : ResultSlot Θ)

/-- The element `k` of `P`, through its root authority. -/
def out (k : Nat) : Opd := .lit (.desig T.auth (T.place + k))

/-- The same place, in the frame that starts at `a` and `p` (B4.5.1). -/
def rebase (a p : Nat) (T : ResultSlot Θ) : ResultSlot Θ := { T with auth := a + T.auth, place := p + T.place }

/-- What the body leaves to its returns: the name of `P`, and its elements. -/
def own (s : UnitShape) (v : Env) : Own := ⟨[T.name], v, fun _ => False, fun o => ∃ k < s.length, o = T.out k⟩

instance (s : UnitShape) (v : Env) : DecidablePred (T.own s v).unit := fun _ => isFalse id
instance (s : UnitShape) (v : Env) : DecidablePred (T.own s v).op := fun o => inferInstanceAs (Decidable (∃ k < s.length, o = T.out k))

theorem out_rebase {a p k : Nat} : (T.rebase a p).out k = (T.out k).rebase a p := by
  show Opd.lit (.desig (a + T.auth) (p + T.place + k)) = .lit (.desig (a + T.auth) (p + (T.place + k)))
  rw [Nat.add_assoc]

theorem rebase_out {a p k : Nat} {o : Opd} (h : o.rebase a p = (T.rebase a p).out k) : o = T.out k := by
  rw [T.out_rebase] at h
  cases o with
  | lit v =>
    cases v with
    | desig b q =>
      simp only [Opd.rebase, LVal.rebase, out, Opd.lit.injEq, LVal.desig.injEq] at h ⊢
      omega
    | data | desigs => cases h
  | var | nth => cases h

end ResultSlot

namespace Func
variable (g : Func Θ X)

/-- The place of the result of a function, relative to its frame. -/
def slot : ResultSlot Θ := ⟨g.schema.ret, g.schema.result, g.decode, g.stage, g.place g.stage⟩

/-- The identities of the frame, without those of the place of the result (B4.6.1): its root authority and its elements, for a result of the shape `s`. -/
def aside (s : UnitShape) : IdSet :=
  ⟨fun i => i < g.parts.length ∧ i ≠ g.stage, fun j => j < g.frame.length ∧ ¬ (g.place g.stage ≤ j ∧ j < g.place g.stage + s.length)⟩

instance (s : UnitShape) : DecidablePred (g.aside s).auth := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (s : UnitShape) : DecidablePred (g.aside s).place := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The body does not designate the place of the result** outside the heads of its returns (B4.6.1; B5.1.3): neither by its name, nor by a literal, nor through a value that an action captures. -/
def Isolated (s : UnitShape) : Prop := g.body.Inside (g.aside s) (g.slot.own s fun _ => none)

instance (s : UnitShape) [∀ h : Head Θ X, Decidable h.Honest] : Decidable (g.Isolated s) := inferInstanceAs (Decidable (Plan.Inside _ _ _))

end Func

/-! ## The construct -/

/-- The selection of a return (B5.1.3; B1.4.1): by the construction of the alternative `x`; or by one read of the discriminant and its decoding, whose results have the names `t₁` and `t₂`. The other numbers are the edges of the
transfers. -/
inductive Selecting where
  | known (x : Alternative) (edge : Nat := 0)
  | tagged (t₁ t₂ : Nat) (failure success : Nat := 0)

/-- The reason of the return of an alternative (B5.1.2). -/
def Alternative.reason : Alternative → Reason
  | .success => .ordinary
  | .failure => .error

/-- A return (B4.6.1; B5.1.3; B5.4.1): its evaluations up to the boundary of its protocol, with the internal names of this protocol; the requests that establish the discriminant and the active payload in `P`,
and those that end what they have used; the contents of the leaves that remain; and its selection. -/
structure Returning (Θ : Contracts) (X : Type) where
  id : Nat := 0
  stages : List (SiteStage Θ X) := []
  names : List Nat := []
  payload : List (Head Θ X × Option Nat)
  fill : List (Nat × List Nat) := []
  select : Selecting

namespace Returning
variable (T : ResultSlot Θ) (h : Channel) (r : Returning Θ X)

/-- The requests that establish the result, in their order. -/
def asks : List (Head Θ X × Option Nat) := r.payload ++ r.fill.map fun e => (.write (T.out e.1) (.lit (.data e.2)), none)

/-- The requests that discriminate the prepared result (B5.1.3): none for a constructor; otherwise the O9 of its discriminant, and its decoding. -/
def reads : List (Head Θ X × Option Nat) := match r.select, T.decode with
  | .tagged t₁ t₂ _ _, some f => [(.readV (T.out h.disc), some t₁), (.pure f [.var t₁], some t₂)]
  | _, _ => []

/-- The way of the return of an alternative: the target of the returns, with its reason. -/
def way (x : Alternative) (e : Nat) : Way := ⟨T.ret, x.reason, e⟩

/-- The selection (B5.1.3): one structured transfer to the target of the returns. -/
def final : Plan Θ X := match r.select with
  | .known x e => .exit (way T x e) none
  | .tagged _ t₂ e e' => .cond (.var t₂) (.exit (way T .failure e) none) (.exit (way T .success e') none)

/-- The protocol of a return (B4.4.3; B5.5.3): what follows its boundary establishes the result and selects the return, without any recoverable preparation. -/
def guarded : Guarded Θ X := ⟨r.id, r.stages, .seq .skip (Site.line (r.asks T ++ r.reads T h) (r.final T)), r.names⟩

/-- The elaboration of a return. -/
def plan : Plan Θ X := (r.guarded T h).plan

/-- The leaves of `P` that a head establishes (S1 §63, §65, §67): those of the element that it designates there. -/
def covers (s : UnitShape) : Head Θ X → List Nat
  | .write d _ | .transfer _ d | .install _ d => ((List.range s.length).filter fun k => decide (d = T.out k)).flatMap s.leavesOf
  | _ => []

/-- A head designates `P` only as the place that it establishes: the source of an O4, the authority of an O8 and the content of an O10 are elsewhere. -/
def Places (s : UnitShape) : Head Θ X → Prop
  | .write _ e => ∀ k < s.length, e ≠ T.out k
  | .transfer e _ | .install e _ => ∀ k < s.length, e ≠ T.out k
  | h => ∀ o ∈ h.opds, ∀ k < s.length, o ≠ T.out k

instance (s : UnitShape) : (h : Head Θ X) → Decidable (Places T s h)
  | .write _ e | .transfer e _ | .install e _ => inferInstanceAs (Decidable (∀ k < s.length, e ≠ T.out k))
  | .value _ _ | .pure _ _ | .readV _ | .follow _ _ | .endV _ | .observe _ _ | .store _ _ _ | .rmw _ _ _ _ | .cas _ _ _ _ _ _ | .join _ | .derive _ _ | .release _ | .split _ _ | .depend _ _ | .pin _ | .unpin _ _
  | .fin _ | .mutex _ | .ext _ _ => inferInstanceAs (Decidable (∀ o ∈ _, ∀ k < s.length, o ≠ T.out k))

/-- What a selection needs of the preparation (B5.1.1–3; B5.2.2). A constructor writes the code of its alternative in the discriminant, and establishes the parts of its payload by its own requests, not by the filling; a result
that comes from another place is moved whole, and its discriminant is read afterwards, under two names of the body. -/
def Selects (s : UnitShape) : Prop := match r.select with
  | .known x _ => (Head.write (T.out h.disc) (.lit (.data [h.code x])), none) ∈ r.payload ∧ ∀ k ∈ h.parts x, ∀ l ∈ s.leavesOf k, l ∈ r.payload.flatMap fun a => covers T s a.1
  | .tagged t₁ t₂ _ _ => (∃ a ∈ r.payload, ∃ e, a = (Head.transfer e (T.out 0), none)) ∧ r.fill = [] ∧ (∃ f, T.decode = some f ∧ h.Decodes f) ∧ t₁ ≠ T.name ∧ t₂ ≠ T.name ∧ t₁ ≠ t₂

/-- The ways of its selection. -/
def chosen : List Way := match r.select with
  | .known x e => [way T x e]
  | .tagged _ _ e e' => [way T .failure e, way T .success e']

/-- **The formation of a return** (B4.6.1; B5.1.1–3; B5.2.2; B5.5.2–3): its protocol is formed, and its own transfers are not those that abandon a reservation of its evaluation; each request establishes an element of `P`, or
designates it nowhere, as the requests of the protocol; every leaf of `P` is established once, those that remain by an O10 of a content that is given; and the selection has what it needs. -/
structure Formed (s : UnitShape) : Prop where
  guarded : (r.guarded T h).Formed
  apart : ∀ w ∈ r.chosen T, ∀ d ∈ departures [] r.stages, d.1 = w → d.2 = []
  staged : ∀ hd x, .ask hd x ∈ r.stages → ∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k
  heads : ∀ a ∈ r.payload, Places T s a.1 ∧ (∀ y os, a.1 ≠ .ext y os) ∧ a.2 ≠ some T.name
  filled : ∀ e ∈ r.fill, s.leaf e.1 = true
  once : ((r.asks T).flatMap fun a => covers T s a.1).Nodup
  whole : ∀ l < s.length, s.leaf l = true → l ∈ (r.asks T).flatMap fun a => covers T s a.1
  selects : r.Selects T h s

end Returning

/-! ## The body of the function (B4.6.1; B5.1.2–3) -/

/-- The outcomes of the first part of a sequence, from those of the whole (B1.2): its normal end goes on with the second part, under the condition `n`. -/
def outcome (n : Prop) (A : Option Way → Prop) : Option Way → Prop
  | none => n
  | some w => A (some w)

/-- The outcomes of the inside of a block (B2.6): a transfer to it completes it. -/
def landing (ℓ : Nat) (A : Option Way → Prop) : Option Way → Prop
  | none => A none
  | some w => if w.target = ℓ then A none else A (some w)

/-- `Rends T h s A p`: the plan `p` returns by the constructs only, and its other outcomes, its normal end (`none`) and the transfers that leave it, are among `A` (B5.1.2–3). A head outside the constructs designates no element of
`P`; an action has no transfer to the returns (B5.6.3), and its body is evaluated in its own region. -/
inductive Rends (T : ResultSlot Θ) (h : Channel) (s : UnitShape) : (Option Way → Prop) → Plan Θ X → Prop where
  | ret {A : Option Way → Prop} {r : Returning Θ X} : r.Formed T h s → (∀ w, .eval w ∈ r.stages → Rends T h s (outcome True A) w.eval) → Rends T h s A (r.plan T h)
  | skip {A : Option Way → Prop} : A none → Rends T h s A .skip
  | trap {A : Option Way → Prop} : Rends T h s A .trap
  | exit {A : Option Way → Prop} {w : Way} {o : Option Opd} : w.target ≠ T.ret → A (some w) → Rends T h s A (.exit w o)
  | intro {A : Option Way → Prop} {x : Nat} {o : Opd} : A none → Rends T h s A (.intro x o)
  | call {A : Option Way → Prop} {c : Call} : A none → Rends T h s A (.call c)
  | launch {A : Option Way → Prop} {c : Call} {x : Option Nat} : A none → Rends T h s A (.launch c x)
  | op {A : Option Way → Prop} {hd : Head Θ X} {x : Option Nat} {p q : Plan Θ X} : (∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k) → (∀ y os, hd ≠ .ext y os) → A none →
      Rends T h s A p → Rends T h s A q → Rends T h s A (.op hd x p q)
  | seq {A : Option Way → Prop} {p q : Plan Θ X} : Rends T h s (outcome True A) p → Rends T h s A q → Rends T h s A (.seq p q)
  | cond {A : Option Way → Prop} {t : Opd} {p q : Plan Θ X} : Rends T h s A p → Rends T h s A q → Rends T h s A (.cond t p q)
  | edge {A : Option Way → Prop} {w : Option Way} {p q : Plan Θ X} : Rends T h s A q → Rends T h s A (.edge w p q)
  | loop {A : Option Way → Prop} {p : Plan Θ X} : Rends T h s (outcome True A) p → Rends T h s A (.loop p)
  | block {A : Option Way → Prop} {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} : ℓ ≠ T.ret → Rends T h s (landing ℓ A) p → Rends T h s A (.block ℓ x p)
  | scope {A : Option Way → Prop} {d : ScopeDecl} {p : Plan Θ X} : Rends T h s A p → Rends T h s A (.scope d p)
  | register {A : Option Way → Prop} {a : ActDecl} {p : Plan Θ X} : A none → Rends T h s A (.register a p)

/-- **The formation of a function with a channel** (B4.6.1; B5.1.1–3): the channel is formed on the shape of the result; the body designates its place in its returns only; it returns by the constructs, and has no other completion, so
that an implicit return is one of them too. -/
structure Func.Channeled (g : Func Θ X) (h : Channel) (s : UnitShape) : Prop where
  channel : g.sig.channel = some h
  result : g.sig.result = some s
  formed : h.Formed s
  isolated : g.Isolated s
  rends : Rends g.slot h s (fun _ => False) g.body

/-! ## Larger outcomes, and the frame of an activation -/

section
variable {T : ResultSlot Θ} {h : Channel} {s : UnitShape}

theorem outcome.mono {n n' : Prop} {A A' : Option Way → Prop} (hn : n → n') (hA : ∀ e, A e → A' e) : ∀ e, outcome n A e → outcome n' A' e
  | none => hn
  | some w => hA (some w)

theorem Rends.mono {A A' : Option Way → Prop} {q : Plan Θ X} (hq : Rends T h s A q) (hA : ∀ e, A e → A' e) : Rends T h s A' q := by
  induction hq generalizing A' with
  | ret hr _ ih => exact .ret hr fun w hw => ih w hw (outcome.mono id hA)
  | skip h => exact .skip (hA _ h)
  | trap => exact .trap
  | exit h₁ h₂ => exact .exit h₁ (hA _ h₂)
  | intro h => exact .intro (hA _ h)
  | call h => exact .call (hA _ h)
  | launch h => exact .launch (hA _ h)
  | op h₁ h₀ h₂ _ _ i₁ i₂ => exact .op h₁ h₀ (hA _ h₂) (i₁ hA) (i₂ hA)
  | seq _ _ i₁ i₂ => exact .seq (i₁ (outcome.mono id hA)) (i₂ hA)
  | cond _ _ i₁ i₂ => exact .cond (i₁ hA) (i₂ hA)
  | edge _ i => exact .edge (i hA)
  | loop _ i => exact .loop (i (outcome.mono id hA))
  | block hn _ i => exact .block hn (i fun e => by cases e with
    | none => exact hA none
    | some w => unfold landing; simp only; split <;> exact hA _)
  | scope _ i => exact .scope (i hA)
  | register h => exact .register (hA _ h)

end

namespace Returning
variable {T : ResultSlot Θ} {h : Channel} {s : UnitShape} {r : Returning Θ X} {a p : Nat}

/-- The return, placed in the frame. -/
def rebase (a p : Nat) (r : Returning Θ X) : Returning Θ X :=
  { r with stages := r.stages.map (·.rebase a p), payload := r.payload.map fun e => (e.1.rebase a p, e.2) }

theorem asks_rebase : (r.rebase a p).asks (T.rebase a p) = (r.asks T).map fun e => (e.1.rebase a p, e.2) := by
  unfold asks rebase
  rw [List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => by rw [T.out_rebase]; rfl

theorem reads_rebase : (r.rebase a p).reads (T.rebase a p) h = (r.reads T h).map fun e => (e.1.rebase a p, e.2) := by
  unfold reads
  rw [show (r.rebase a p).select = r.select from rfl, show (T.rebase a p).decode = T.decode from rfl]
  cases r.select with
  | known => rfl
  | tagged =>
    cases T.decode with
    | none => rfl
    | some f => simp only [List.map_cons, List.map_nil, T.out_rebase]; rfl

theorem final_rebase : (r.rebase a p).final (T.rebase a p) = (r.final T).rebase a p := by
  unfold final
  rw [show (r.rebase a p).select = r.select from rfl]
  cases r.select <;> rfl

theorem guarded_rebase : (r.rebase a p).guarded (T.rebase a p) h = (r.guarded T h).rebase a p := by
  unfold guarded Guarded.rebase
  congr 1
  show Plan.seq _ _ = Plan.seq _ _
  congr 1
  rw [asks_rebase, reads_rebase, final_rebase, ← List.map_append]
  exact (line_rebase (l := r.asks T ++ r.reads T h) (C := r.final T)).symm

theorem plan_rebase : (r.plan T h).rebase a p = (r.rebase a p).plan (T.rebase a p) h := by
  unfold plan; rw [Guarded.plan_rebase, guarded_rebase]

theorem covers_rebase {hd : Head Θ X} : covers (T.rebase a p) s (hd.rebase a p) = covers T s hd := by
  have key : ∀ d : Opd, ((List.range s.length).filter fun k => decide (d.rebase a p = (T.rebase a p).out k)) = (List.range s.length).filter fun k => decide (d = T.out k) := fun d =>
    List.filter_congr fun k _ => decide_eq_decide.2 ⟨fun h => T.rebase_out h, fun h => by rw [h, T.out_rebase]⟩
  cases hd <;> first | rfl | (unfold covers Head.rebase; simp only [key])

theorem places_rebase {hd : Head Θ X} (hp : Places T s hd) : Places (T.rebase a p) s (hd.rebase a p) := by
  have one : ∀ {e : Opd}, (∀ k < s.length, e ≠ T.out k) → ∀ k < s.length, e.rebase a p ≠ (T.rebase a p).out k := fun h k hk e => h k hk (T.rebase_out e)
  have all : (∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k) → ∀ o ∈ (hd.rebase a p).opds, ∀ k < s.length, o ≠ (T.rebase a p).out k := fun h o ho => by
    rw [Head.opds_rebase] at ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho; exact one (h o' ho')
  cases hd <;> first | exact one hp | exact all hp

/-- **A return stays formed in the frame of its activation** (B4.5.1). -/
theorem Formed.rebase (hr : r.Formed T h s) : (r.rebase a p).Formed (T.rebase a p) h s := by
  have hcov : ∀ l : List (Head Θ X × Option Nat), ((l.map fun e => (e.1.rebase a p, e.2)).flatMap fun a' => covers (T.rebase a p) s a'.1) = l.flatMap fun a' => covers T s a'.1 := fun l => by
    rw [List.flatMap_map]; exact congrArg (l.flatMap ·) (funext fun e => covers_rebase)
  refine ⟨by rw [guarded_rebase]; exact hr.guarded.rebase, ?_, fun hd x ha o ho k hk e => ?_, ?_, hr.filled, by rw [asks_rebase, hcov]; exact hr.once, by rw [asks_rebase, hcov]; exact hr.whole, ?_⟩
  · show ∀ w ∈ r.chosen T, ∀ d ∈ departures [] (r.stages.map _), _
    rw [departures_rebase]; exact hr.apart
  · obtain ⟨t, ht, e'⟩ := List.mem_map.1 (show SiteStage.ask hd x ∈ r.stages.map (·.rebase a p) from ha)
    cases t with
    | ask hd' x' =>
      cases e'
      rw [Head.opds_rebase] at ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      exact hr.staged hd' x ht o' ho' k hk (T.rebase_out e)
    | eval | boundary => cases e'
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨h₁, h₂, h₃⟩ := hr.heads e' he'
    exact ⟨places_rebase h₁, fun y os h => (by cases hd : e'.1 <;> rw [hd] at h <;> first | exact h₂ _ _ hd | cases h), h₃⟩
  · have := hr.selects
    unfold Selects at this ⊢
    rw [show (r.rebase a p).select = r.select from rfl, show (r.rebase a p).payload = r.payload.map fun e => (e.1.rebase a p, e.2) from rfl]
    cases hs : r.select with
    | known x e =>
      rw [hs] at this
      refine ⟨List.mem_map.2 ⟨_, this.1, by rw [T.out_rebase]; rfl⟩, fun k hk l hl => ?_⟩
      rw [hcov]; exact this.2 k hk l hl
    | tagged t₁ t₂ e e' =>
      rw [hs] at this
      obtain ⟨⟨b, hb, src, rfl⟩, g₂, g₃⟩ := this
      exact ⟨⟨_, List.mem_map_of_mem hb, src.rebase a p, by rw [T.out_rebase]; rfl⟩, g₂, g₃⟩

private theorem only_out {k : Nat} (hk : k < s.length) : ((List.range s.length).filter fun k' => decide (T.out k = T.out k')) = [k] := by
  have h₁ : ((List.range s.length).filter fun k' => decide (T.out k = T.out k')) = (List.range s.length).filter fun k' => decide (k' = k) :=
    List.filter_congr fun k' _ => decide_eq_decide.2 ⟨fun h => by simp only [ResultSlot.out, Opd.lit.injEq, LVal.desig.injEq] at h; omega, fun h => by rw [h]⟩
  rw [h₁]
  generalize s.length = n at hk
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : k = n
    · subst h
      rw [List.filter_eq_nil_iff.2 fun x hx => by simpa using Nat.ne_of_lt (List.mem_range.1 hx)]; simp
    · rw [ih (by omega)]; simp [Ne.symm h]

/-- The leaves that a head establishes on an element of `P` are those of this element (B5.2.2). -/
theorem covers_write {k : Nat} (hk : k < s.length) {e : Opd} : covers T s (.write (T.out k) e : Head Θ X) = s.leavesOf k := by
  show List.flatMap _ _ = _; rw [only_out hk]; simp

theorem covers_transfer {k : Nat} (hk : k < s.length) {e : Opd} : covers T s (.transfer e (T.out k) : Head Θ X) = s.leavesOf k := by
  show List.flatMap _ _ = _; rw [only_out hk]; simp

theorem covers_install {k : Nat} (hk : k < s.length) {e : Opd} : covers T s (.install e (T.out k) : Head Θ X) = s.leavesOf k := by
  show List.flatMap _ _ = _; rw [only_out hk]; simp

/-- A return whose protocol takes no reservation (B5.1.3): its evaluations, if any, are one after the other, and no transfer that leaves one of them has a withdrawal. -/
theorem formed_plain (hst : ∀ t ∈ r.stages, ∃ w, t = .eval w) (hn : r.names = [])
    (heads : ∀ a ∈ r.payload, Places T s a.1 ∧ (∀ y os, a.1 ≠ .ext y os) ∧ a.2 ≠ some T.name) (filled : ∀ e ∈ r.fill, s.leaf e.1 = true) (once : ((r.asks T).flatMap fun a => covers T s a.1).Nodup)
    (whole : ∀ l < s.length, s.leaf l = true → l ∈ (r.asks T).flatMap fun a => covers T s a.1) (selects : r.Selects T h s) : r.Formed T h s := by
  have hdep : ∀ (l : List (SiteStage Θ X)) (due : List Nat), (∀ t ∈ l, ∃ w, t = .eval w) → ∀ d ∈ departures due l, d.2 = due := by
    intro l
    induction l with
    | nil => intro due _ d hd; cases hd
    | cons t l ih =>
      intro due hl d hd
      obtain ⟨w, rfl⟩ := hl t (.head _)
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hd; rfl
      · exact ih due (fun t ht => hl t (.tail _ ht)) d hd
  refine ⟨⟨fun t ht => .inl (hst t ht), fun w _ x hx => ?_, ?_, fun d hd e he _ => ?_, _, rfl⟩, fun _ _ d hd _ => hdep _ _ hst d hd, fun hd x ha => ?_, heads, filled, once, whole, selects⟩
  · have hx : x ∈ r.names := hx
    rw [hn] at hx; cases hx
  · show (r.stages.filterMap SiteStage.makes).Nodup
    have : r.stages.filterMap SiteStage.makes = [] := List.filterMap_eq_nil_iff.2 fun t ht => by obtain ⟨w, rfl⟩ := hst t ht; rfl
    rw [this]; exact .nil
  · exact (hdep _ _ hst d hd).trans (hdep _ _ hst e he).symm
  · obtain ⟨w, h⟩ := hst _ ha; cases h

end Returning

/-- **The returns of a body stay so in the frame of its activation** (B4.5.1). -/
theorem Rends.rebase {T : ResultSlot Θ} {h : Channel} {s : UnitShape} {A : Option Way → Prop} {q : Plan Θ X} {a p : Nat} (hq : Rends T h s A q) : Rends (T.rebase a p) h s A (q.rebase a p) := by
  induction hq with
  | @ret A r hr _ ih =>
    rw [Returning.plan_rebase]
    refine .ret hr.rebase fun w hw => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.1 (show SiteStage.eval w ∈ r.stages.map (·.rebase a p) from hw)
    cases t with
    | eval w' => cases e; exact ih w' ht
    | ask | boundary => cases e
  | skip h => exact .skip h
  | trap => exact .trap
  | exit h₁ h₂ => exact .exit h₁ h₂
  | intro h => exact .intro h
  | call h => exact .call h
  | launch h => exact .launch h
  | @op A hd x p q h₁ h₀ h₂ _ _ i₁ i₂ =>
    refine .op (fun o ho k hk e => ?_) (fun y os e => ?_) h₂ i₁ i₂
    · rw [Head.opds_rebase] at ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho; exact h₁ o' ho' k hk (T.rebase_out e)
    · cases hd <;> first | exact h₀ _ _ rfl | cases e
  | seq _ _ i₁ i₂ => exact .seq i₁ i₂
  | cond _ _ i₁ i₂ => exact .cond i₁ i₂
  | edge _ i => exact .edge i
  | loop _ i => exact .loop i
  | block hn _ i => exact .block hn i
  | scope _ i => exact .scope i
  | register h => exact .register h

end Ern.ControlFlow
