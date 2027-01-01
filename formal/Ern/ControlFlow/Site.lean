import Ern.ControlFlow.Ways

/-!
# The site of a call (B4.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.4.1–4 and B4.5.1:

* `Site` is a call whose operands are resolved: the function, then the written operands in the textual order, the receiver
  first, each with its parameter, its own evaluation and the internal names of its authorities; the implicit accesses in the
  declared order; the destination and the name of its authority;
* `Site.plan` is its elaboration: the evaluations and the reservations, at their positions; the preparation of the entry; the boundary; the ends of
  the reservations to replace; the exclusive acquisitions; the implicit accesses; the authority of the result; the O6;
* `Site.sealed` is the same in the region of its protocol, whose ends are the withdrawals of an interrupted protocol: on each transfer that leaves it, the O3 of the reservations that
  are still due there, the last one first (B4.4.3; B5.5.3);
* `SiteOrder` says, without the elaboration, which requests a site can issue and in which order, and where the boundary is.
  `site_order`: on every prefix of every execution, at any depth, each occurrence of a site issues its requests in this order;
* `Site.Formed` is the formation of a site: the association of the operands, and the internal names, that no operand reads or
  binds; `Sited` relates every call of a plan to a formed site, with its withdrawals if a transfer can abandon a reservation. A bare `Plan.call` says nothing of its preparation.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The operands of a site (B4.4.1) -/

/-- The operand is reserved by an `Observe` that a fresh `Modify` replaces before the O6 (B4.4.1, table, rows `ModifyAccess` and
direct `MoveValue`). -/
def Passing.replaced : Passing → Bool
  | .modify | .move => true
  | .observe | .copy => false

/-- A written operand (B4.4.1): the parameter to which it is associated; its own evaluation, with its reads, conversions, transfers
and calls; what it gives, the designation of its place through its provider or a prepared content; and the internal names of its
reservation and of the authority that replaces it. -/
structure Written (Θ : Contracts) (X : Type) where
  param : Nat
  eval : Plan Θ X := .skip
  opd : Opd
  held : Nat
  taken : Nat

/-- The stages of a site (B4.4.1–2), in their order: the evaluation of an operand, a request of the protocol with the name of its result,
and the boundary. -/
inductive SiteStage (Θ : Contracts) (X : Type) where
  | eval (w : Written Θ X)
  | ask (h : Head Θ X) (x : Option Nat)
  | boundary

/-- What a stage evaluates. The boundary has no request. -/
def SiteStage.plan : SiteStage Θ X → Plan Θ X
  | .eval w => w.eval
  | .ask h x => .op h x .skip .skip
  | .boundary => .skip

/-- The stages `l`, then `C`. -/
def staging (l : List (SiteStage Θ X)) (C : Plan Θ X) : Plan Θ X := l.foldr (fun t p => .seq t.plan p) C

/-- The reservation that a stage takes (B4.4.1), by its internal name. -/
def SiteStage.reserves : SiteStage Θ X → Option Nat
  | .ask (.derive _ .observe) x => x
  | _ => none

/-! ## The withdrawals of an abandoned protocol (B4.4.3; B5.5.3) -/

/-- The transfers that can leave the evaluations of a sequence of stages, each with the reservations that are still due there, the last one first: `due` are those that are due before
these stages. A transfer that is intercepted inside an evaluation does not leave it (`Plan.ways`). -/
def departures : List Nat → List (SiteStage Θ X) → List (Way × List Nat)
  | _, [] => []
  | due, .eval w :: l => w.eval.ways.map (·, due) ++ departures due l
  | due, t :: l => departures (t.reserves.toList ++ due) l

/-- One element for each way. -/
def perWay : List (Way × List Nat) → List (Way × List Nat)
  | [] => []
  | d :: l => d :: (perWay l).filter fun e => decide (e.1 ≠ d.1)

/-- The ends that a protocol designates on its edges (B4.4.3, B5.5.3): on each transfer that abandons it, the O3 of all the reservations that are still due there, and of those only, in the reverse order of
their acquisition; none at its normal end. -/
def withdrawals (l : List (SiteStage Θ X)) : List ((Option Way × Pos) × EndOp) :=
  (perWay (departures [] l)).flatMap fun d => d.2.map fun x => ((some d.1, .start), .release (.var x))

/-- Two transfers that leave the protocol with different reservations due have different ways: the same target and the same reason, but another edge (B2.6; B4.4.3; B5.5.3). -/
def Separate (l : List (SiteStage Θ X)) : Prop := ∀ d ∈ departures [] l, ∀ e ∈ departures [] l, d.1 = e.1 → d.2 = e.2

instance (l : List (SiteStage Θ X)) : Decidable (Separate l) := by unfold Separate; infer_instance

/-- The region of a protocol (B4.4.3; B5.5.3): an evaluation region without unit, whose ends are the withdrawals. -/
def protocolRegion (n : Nat) (l : List (SiteStage Θ X)) : ScopeDecl := { id := n, region := true, ends := withdrawals l }

private theorem perWay_filter {w : Way} {xs : List Nat} : ∀ {l : List (Way × List Nat)}, (w, xs) ∈ l → (∀ ys, (w, ys) ∈ l → ys = xs) →
    (perWay l).filter (fun d => decide (d.1 = w)) = [(w, xs)]
  | [], h, _ => nomatch h
  | (w', ys) :: l, h, hs => by
    unfold perWay
    by_cases hw : w' = w
    · subst hw
      cases hs ys (.head _)
      rw [List.filter_cons_of_pos (by simp), List.filter_filter]
      congr 1
      exact List.filter_eq_nil_iff.2 fun d _ => by simp
    · rw [List.filter_cons_of_neg (by simpa using hw), List.filter_filter]
      rw [← perWay_filter (l := l) (((List.mem_cons.1 h).resolve_left fun e => hw (by cases e; rfl))) fun ys h => hs ys (.tail _ h)]
      refine List.filter_congr fun d _ => ?_
      by_cases h : d.1 = w
      · simp [h, Ne.symm hw]
      · simp [h]

/-- **On each edge, the designated ends are those of the reservations due there, the last one first** (B4.4.3, B5.5.3). -/
theorem withdrawals_at {l : List (SiteStage Θ X)} (hs : Separate l) {n : Nat} {w : Way} {xs : List Nat} (h : (w, xs) ∈ departures [] l) :
    (protocolRegion n l).endsAt (some w) .start = xs.map fun x => .release (.var x) := by
  have key : ∀ (ds : List (Way × List Nat)), ((ds.flatMap fun d => d.2.map fun x => (((some d.1, .start), .release (.var x)) : (Option Way × Pos) × EndOp)).filter
      fun e => decide (e.1 = (some w, .start))).map (·.2) = (ds.filter fun d => decide (d.1 = w)).flatMap fun d => d.2.map fun x => .release (.var x) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, ih]
      by_cases hd : d.1 = w
      · rw [List.filter_cons_of_pos (by simpa using hd), List.flatMap_cons]
        congr 1
        rw [List.filter_eq_self.2 (by simp [hd]), List.map_map]; rfl
      · rw [List.filter_cons_of_neg (by simpa using hd), List.filter_eq_nil_iff.2 (by simp [hd])]; rfl
  unfold ScopeDecl.endsAt protocolRegion withdrawals
  rw [key, perWay_filter h fun ys h' => (hs _ h _ h' rfl).symm]
  simp

/-- Nothing is designated elsewhere (B4.4.3): neither at the normal end of the protocol, nor at another position. -/
theorem withdrawals_else {l : List (SiteStage Θ X)} {n : Nat} {w : Option Way} {p : Pos} (h : p ≠ .start ∨ w = none) : (protocolRegion n l).endsAt w p = [] := by
  unfold ScopeDecl.endsAt protocolRegion withdrawals
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨d, -, he⟩ := List.mem_flatMap.1 he
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
  rcases h with h | rfl
  · simpa using fun _ => Ne.symm h
  · simp

/-- An authority that the protocol takes for the call itself (B4.4.2, phases 4 and 5): the designation of the place through its
provider, already resolved, and the internal name of the fresh authority. -/
structure Taken where
  opd : Opd
  name : Nat
deriving DecidableEq, Repr

/-- A call whose operands are resolved (B4.4.1–2): its site and its function, designated first; the written operands in the textual
order; the preparation of the resources of the entry, none by default (B4.4.2, phase 1): an explicit operation or call, whose recoverable failure is a transfer that leaves the site;
the implicit accesses in the declared order; and the destination of the result. -/
structure Site (Θ : Contracts) (X : Type) where
  site : Nat := 0
  fn : Callee
  args : List (Written Θ X) := []
  admission : Option (Plan Θ X) := none
  implicit : List Taken := []
  dest : Option Taken := none

namespace Site

variable (g : Sig) (s : Site Θ X)

/-- The mode of a written operand: that of its parameter (B4.4.1). -/
def modeOf (w : Written Θ X) : Option Passing := (g.params[w.param]?).map Param.mode

/-- The operands whose reservation is replaced, in the textual order (B4.4.2, phases 2 and 3). -/
def replaced : List (Written Θ X) := s.args.filter fun w => (modeOf g w).any Passing.replaced

/-- What a written operand yields (B4.4.1): the reservation itself for `ObserveAccess`, its replacement for `ModifyAccess` and for
a direct move, the prepared content for a copy. -/
def yielded (w : Written Θ X) : Opd := match modeOf g w with
  | some .copy => w.opd
  | some .observe => .var w.held
  | _ => .var w.taken

/-- The call of a site, once it is prepared (B4.4.2, phase 6). -/
def call : Call where
  site := s.site
  fn := s.fn
  args := s.args.map fun w => (w.param, yielded g w)
  implicit := s.implicit.map fun t => .var t.name
  dest := s.dest.map fun t => .var t.name

/-! ## The heads of the protocol -/

/-- The reservation of a written operand, at its position (B4.4.1): a fresh O1 `Observe`, none for a copy. -/
def reserve (w : Written Θ X) : Option (Head Θ X) := match modeOf g w with
  | some .copy => none
  | _ => some (.derive w.opd .observe)

/-- The preparation of the entry (B4.4.2, phase 1), as an evaluation that gives no operand. -/
def admitted : List (Written Θ X) := s.admission.toList.map fun p => { param := 0, eval := p, opd := .lit (.data []), held := 0, taken := 0 }

/-- What the site evaluates before its boundary: the written operands, then the preparation of the entry. -/
def evals : List (Written Θ X) := s.args ++ s.admitted

/-- The stages before the boundary (B4.4.1–2): each written operand in the textual order, its evaluation, then its reservation; then the preparation of the entry. -/
def early : List (SiteStage Θ X) := (s.args.flatMap fun w => .eval w :: (reserve g w).toList.map fun h => .ask h (some w.held)) ++ s.admitted.map .eval

/-- The requests from the boundary to the O6, in their order (B4.4.2, phases 2 to 5), with the names that receive the fresh
authorities. -/
def protocol : List (Head Θ X × Option Nat) :=
  (s.replaced g).map (fun w => (.release (.var w.held), none)) ++
    ((s.replaced g).map (fun w => (.derive w.opd .modify, some w.taken)) ++
      ((s.implicit.zip g.implicit).map (fun t => (.derive t.1.opd t.2, some t.1.name)) ++
        s.dest.toList.map fun t => (.derive t.opd .modify, some t.name)))

/-! ## The elaboration (B4.4.2) -/

/-- Operations in sequence. -/
def line : List (Head Θ X × Option Nat) → Plan Θ X → Plan Θ X
  | [], p => p
  | h :: l, p => .seq (.op h.1 h.2 .skip .skip) (line l p)

/-- The evaluations of the written operands, each followed by its reservation, then `p`. -/
def operands : List (Written Θ X) → Plan Θ X → Plan Θ X
  | [], p => p
  | w :: l, p => .seq w.eval (line ((reserve g w).toList.map (·, some w.held)) (operands l p))

/-- The preparation of the entry, if there is one, then `p` (B4.4.2, phase 1). -/
def admitting (p : Plan Θ X) : Plan Θ X := match s.admission with
  | none => p
  | some r => .seq r p

/-- What follows the preparation (B4.4.2): the boundary, present even if the next phases are empty; then
these phases and the O6. -/
def beyond : Plan Θ X := .seq .skip (line (s.protocol g) (.call (s.call g)))

/-- The elaboration of a site. No request is merged, and none precedes the evaluation of the operand that it depends on. -/
def plan : Plan Θ X := operands g s.args (s.admitting (s.beyond g))

/-- The elaboration of a site that a transfer can abandon (B4.4.3; B5.5.3): the same, in the region of its protocol, which ends the reservations that are still due on each of the
transfers that leave an operand or the preparation of the entry. The region is closed without any end once the call has completed. -/
def sealed : Plan Θ X := .scope (protocolRegion s.site (s.early g)) (s.plan g)

/-- No transfer that leaves the site abandons a reservation (B4.4.3): the protocol needs no withdrawal, and none is invented for a traversal that no transfer reaches. -/
def Unbroken : Prop := ∀ d ∈ departures [] (s.early g), d.2 = []

instance : Decidable (s.Unbroken g) := by unfold Unbroken; infer_instance

/-! ## Formation (B4.4.1; B3.2.1) -/

/-- The internal names of a site: those of the reservations, of their replacements, of the implicit accesses and of the result. -/
def internal : List Nat :=
  s.args.flatMap (fun w => [w.held, w.taken]) ++ (s.implicit.map (·.name) ++ s.dest.toList.map (·.name))

end Site

/-- The operand does not read the name `x`. -/
def Opd.Avoids (x : Nat) : Opd → Prop
  | .lit _ => True
  | .var y | .nth y _ => y ≠ x

instance (x : Nat) (o : Opd) : Decidable (o.Avoids x) := by unfold Opd.Avoids; split <;> infer_instance

def EndOp.Avoids (x : Nat) : EndOp → Prop
  | .release d | .endV d => d.Avoids x

instance (x : Nat) (e : EndOp) : Decidable (e.Avoids x) := by unfold EndOp.Avoids; split <;> infer_instance

/-- The declaration of a scope reads the name `x` neither for its unit nor for its ends. -/
def ScopeDecl.Avoids (x : Nat) (d : ScopeDecl) : Prop :=
  (∀ u ∈ d.unit, u.prov.Avoids x ∧ u.owner.Avoids x) ∧ ∀ e ∈ d.ends, e.2.Avoids x

instance (x : Nat) (d : ScopeDecl) : Decidable (d.Avoids x) := by unfold ScopeDecl.Avoids; infer_instance

/-- The operands of an operation head. -/
def Head.opds : Head Θ X → List Opd
  | .value _ _ => []
  | .pure _ os | .ext _ os => os
  | .readV d | .follow d _ | .endV d | .observe d _ | .derive d _ | .release d | .pin d | .join d => [d]
  | .write d e | .store d _ e => [d, e]
  | .rmw d _ _ os => d :: os
  | .cas d _ _ _ e n => [d, e, n]
  | .split d rs => d :: rs.flatten
  | .transfer s d => [s, d]
  | .depend d x | .install x d => [d, x]
  | .unpin d t => [d, t]
  | .mutex o => o.opds
  | .fin (.release d) | .fin (.endV d) => [d]

/-- The operands of a call, or of a launch. -/
def Call.opds (c : Call) : List Opd := c.fn.opd?.toList ++ (c.args.map (·.2) ++ (c.implicit ++ c.dest.toList))

/-- The plan reads the name `x` nowhere, its registered actions and its closings included: what `x` designates is out of the reach of
its names. It says nothing of what a chain of authorities could reach. -/
def Plan.Avoids (x : Nat) : Plan Θ X → Prop
  | .skip | .trap => True
  | .op h _ p q => (∀ o ∈ h.opds, o.Avoids x) ∧ p.Avoids x ∧ q.Avoids x
  | .seq p q | .edge _ p q => p.Avoids x ∧ q.Avoids x
  | .cond t p q => t.Avoids x ∧ p.Avoids x ∧ q.Avoids x
  | .loop p | .block _ _ p => p.Avoids x
  | .exit _ o => ∀ e ∈ o, e.Avoids x
  | .scope d p => d.Avoids x ∧ p.Avoids x
  | .intro _ o => o.Avoids x
  | .register a p => (∀ e ∈ a.prep, e.2.Avoids x) ∧ a.region.Avoids x ∧ p.Avoids x
  | .call c | .launch c _ => ∀ o ∈ c.opds, o.Avoids x

instance Plan.decAvoids (x : Nat) : (p : Plan Θ X) → Decidable (p.Avoids x)
  | .skip | .trap => isTrue trivial
  | .op _ _ p q | .cond _ p q =>
    haveI := Plan.decAvoids x p; haveI := Plan.decAvoids x q; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .seq p q | .edge _ p q =>
    haveI := Plan.decAvoids x p; haveI := Plan.decAvoids x q; inferInstanceAs (Decidable (_ ∧ _))
  | .loop p | .block _ _ p => Plan.decAvoids x p
  | .exit _ o => inferInstanceAs (Decidable (∀ e ∈ o, e.Avoids x))
  | .scope _ p => haveI := Plan.decAvoids x p; inferInstanceAs (Decidable (_ ∧ _))
  | .intro _ o => inferInstanceAs (Decidable (o.Avoids x))
  | .register a p => haveI := Plan.decAvoids x p; inferInstanceAs (Decidable ((∀ e ∈ a.prep, e.2.Avoids x) ∧ _ ∧ _))
  | .call c | .launch c _ => inferInstanceAs (Decidable (∀ o ∈ c.opds, o.Avoids x))

/-- The name that an operand reads, if any. -/
def Opd.name? : Opd → Option Nat
  | .lit _ => none
  | .var x | .nth x _ => some x

namespace Site

variable (g : Sig) (s : Site Θ X)

/-- The names that the fixed designations and the prepared contents of a site read (B4.4.1). -/
def fixed : List Nat := (s.fn.opd?.bind Opd.name?).toList ++ (s.args.filterMap (·.opd.name?) ++ (s.implicit.filterMap (·.opd.name?) ++ s.dest.toList.filterMap (·.opd.name?)))

/-- The formation of a site for the signature `g` (B4.3; B4.4.1; B3.2.1):

* each parameter has one operand, the implicit accesses have their number, and there is a destination exactly for a result;
* the internal names are distinct, and none is that of an operand;
* the evaluation of an operand, and the preparation of the entry, neither read nor bind an internal name, and do not bind the name of an operand
  evaluated before, of an implicit access or of the destination: a designation is fixed once, and no index is evaluated again.

An error of formation forms no request: it is neither a rejection nor a failure (B1.2). -/
def Formed : Prop :=
  ((s.args.map (·.param)).Perm (List.range g.params.length) ∧ s.implicit.length = g.implicit.length ∧ s.dest.isSome = g.result.isSome) ∧
    s.internal.Nodup ∧ (∀ x ∈ s.internal, x ∉ s.fixed) ∧
    (∀ w ∈ s.evals, ∀ x ∈ s.internal, w.eval.Avoids x ∧ w.eval.Spares x) ∧
    (∀ w ∈ s.evals, ∀ x ∈ (s.fn.opd?.bind Opd.name?).toList ++ (s.implicit.filterMap (·.opd.name?) ++ s.dest.toList.filterMap (·.opd.name?)), w.eval.Spares x) ∧
    s.evals.Pairwise fun w w' => ∀ x ∈ w.opd.name?, w'.eval.Spares x

instance : Decidable (s.Formed g) := by unfold Formed; infer_instance

end Site

/-! ## The literal of an aggregate (B5.4.1; B8.2.1) -/

/-- What a field takes (B5.4.1; B8.2.1), with the internal names of the protocol: the value of a designated place, by a direct move, with the names of its reservation and of the authority that replaces it; the `Observe` that a reference `&x` stores, with its
name; the `Modify` that a reference `&mut x` stores, with the names of its reservation and of the authority that replaces it (B6.3.2); the content of a designated place, with the name of what is read; or the value that a nested production has left in its evaluation place. -/
inductive Feeding where
  | move (src : Opd) (held taken : Nat)
  | share (src : Opd) (held : Nat)
  | lend (src : Opd) (held taken : Nat)
  | copy (src : Opd) (value : Nat)
  | nested (src : Opd)
deriving DecidableEq, Repr

/-- The place that it designates. -/
def Feeding.source : Feeding → Opd
  | .move o _ _ | .share o _ | .lend o _ _ | .copy o _ | .nested o => o

/-- Its internal names. -/
def Feeding.names : Feeding → List Nat
  | .move _ h t | .lend _ h t => [h, t]
  | .share _ h => [h]
  | .copy _ x => [x]
  | .nested _ => []

/-- The field is a pointer field: it stores an authority (B6.3.1). -/
def Feeding.points : Feeding → Bool
  | .share _ _ | .lend _ _ _ => true
  | _ => false

/-- Its request at the position of the field (B5.4.1, B6.3.2, B8.2.1), with the name of the result: a fresh O1 `Observe` for a direct move and for a reference of either mode, a read for a copy, none for a nested production, whose requests are those of its own protocol. -/
def Feeding.position : Feeding → Option (Head Θ X × Nat)
  | .move o h _ | .share o h | .lend o h _ => some (.derive o .observe, h)
  | .copy o x => some (.readV o, x)
  | .nested _ => none

/-- The end of the reservation to replace (B6.3.2): that of a direct move, and that of a `&mut`. -/
def Feeding.ended : Feeding → List (Head Θ X × Option Nat)
  | .move _ h _ | .lend _ h _ => [(.release (.var h), none)]
  | _ => []

/-- The replacement: a fresh O1 `Modify` of the same designation (B6.3.2), for a direct move and for a `&mut`. -/
def Feeding.replaced : Feeding → List (Head Θ X × Option Nat)
  | .move o _ t | .lend o _ t => [(.derive o .modify, some t)]
  | _ => []

/-- The establishment of the field at `d` (B5.4.1; B8.2.1): the O4 of a direct move, followed by the only O3 of its replacement; the O8 of the reservation itself for a `&x`, and that of the replacement for a `&mut x`, which no O3 follows; the O10 of what was read for a copy; the O4 from the evaluation place of a
nested production. -/
def Feeding.established (d : Opd) : Feeding → List (Head Θ X × Option Nat)
  | .move _ _ t => [(.transfer (.var t) d, none), (.release (.var t), none)]
  | .share _ h => [(.install (.var h) d, none)]
  | .lend _ _ t => [(.install (.var t) d, none)]
  | .copy _ x => [(.write d (.var x), none)]
  | .nested o => [(.transfer o d, none)]

/-- A field of a literal: its expression, evaluated at its position; what it takes; the element of the shape of the destination that it establishes; and the designation of this element. -/
structure Field (Θ : Contracts) (X : Type) where
  eval : Plan Θ X := .skip
  takes : Feeding
  part : Nat
  into : Opd

/-- The expression of a field, as an operand of the protocol. -/
def Field.written (f : Field Θ X) : Written Θ X := { param := 0, eval := f.eval, opd := f.takes.source, held := 0, taken := 0 }

/-- A literal (B5.4.1): its number, the ordered shape of its destination, and its fields in the textual order. The destination can be the place `P` of a result. -/
structure Literal (Θ : Contracts) (X : Type) where
  id : Nat := 0
  shape : UnitShape
  fields : List (Field Θ X)

namespace Literal
variable (L : Literal Θ X)

def names : List Nat := L.fields.flatMap (·.takes.names)

/-- What the literal does before its engagement (B5.4.1): each expression in the textual order, followed by its own request. -/
def early : List (SiteStage Θ X) := L.fields.flatMap fun f => .eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)

/-- What it does from its engagement on (B5.4.1; B8.2.1): the ends of the reservations to replace, in the order of the fields; their replacements, in this order; then each field, in this order. -/
def engagement : List (Head Θ X × Option Nat) :=
  L.fields.flatMap (·.takes.ended) ++ (L.fields.flatMap (·.takes.replaced) ++ L.fields.flatMap fun f => f.takes.established f.into)

/-- Its elaboration, followed by `C` (B5.4.1; B4.4.3): in the region of its protocol, which ends the reservations that are still due on each transfer that abandons it. It has no O6 of its own. -/
def followed (C : Plan Θ X) : Plan Θ X := .scope (protocolRegion L.id L.early) (staging L.early (.seq .skip (Site.line L.engagement C)))

def plan : Plan Θ X := L.followed .skip

/-- **The formation of a literal** (B5.4.1; B4.4.1; B3.2.1; B5.5.2): the internal names are distinct, no designation of a field reads one, and no expression reads or binds one; a designation is fixed once, so that a later expression does not bind its name, nor any
expression the name of a destination; the transfers that abandon it with different reservations have different edges; and the fields establish disjoint elements of the shape, a reference a leaf of it. -/
structure Formed : Prop where
  names : L.names.Nodup
  fixed : ∀ f ∈ L.fields, ∀ x ∈ L.names, f.takes.source.Avoids x ∧ f.into.Avoids x
  evals : ∀ f ∈ L.fields, ∀ x ∈ L.names, f.eval.Avoids x ∧ f.eval.Spares x
  sources : L.fields.Pairwise fun f f' => ∀ x ∈ f.takes.source.name?, f'.eval.Spares x
  dests : ∀ f ∈ L.fields, ∀ f' ∈ L.fields, ∀ x ∈ f.into.name?, f'.eval.Spares x
  separate : Separate L.early
  shape : L.shape.OneRoot
  parts : ∀ f ∈ L.fields, f.part < L.shape.length ∧ (f.takes.points = true → L.shape.leaf f.part = true)
  once : (L.fields.flatMap fun f => L.shape.leavesOf f.part).Nodup

instance : Decidable L.Formed := decidable_of_iff
  (L.names.Nodup ∧ (∀ f ∈ L.fields, ∀ x ∈ L.names, f.takes.source.Avoids x ∧ f.into.Avoids x) ∧ (∀ f ∈ L.fields, ∀ x ∈ L.names, f.eval.Avoids x ∧ f.eval.Spares x) ∧
    (L.fields.Pairwise fun f f' => ∀ x ∈ f.takes.source.name?, f'.eval.Spares x) ∧ (∀ f ∈ L.fields, ∀ f' ∈ L.fields, ∀ x ∈ f.into.name?, f'.eval.Spares x) ∧ Separate L.early ∧ L.shape.OneRoot ∧
    (∀ f ∈ L.fields, f.part < L.shape.length ∧ (f.takes.points = true → L.shape.leaf f.part = true)) ∧ (L.fields.flatMap fun f => L.shape.leavesOf f.part).Nodup)
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

end Literal

/-! ## The site of a launch (B7.3–4) -/

/-- **A launch whose operands are resolved** (B7.3): the callable, the written operands in the textual order, the receiver first, each with its evaluation and its internal names, the preparation of the resources of the creation and of the publication (B7.4), and the implicit accesses in the declared order, as for a call: `site`,
without destination; `task`, the name that receives the identity of the created context; and `kept`, the parameters of the direct moves for which the creator keeps a separate witness after the creation (R2; B7.3, B7.6). For another direct move, the transfer uses the provider that its operand designates. `direct` are the parameters of the `ModifyAccess` whose operand designates a derivative that the creator holds, and yields itself (B7.35, step 3): their reservations end as the other ones, and no reborrow is taken. -/
structure Launch (Θ : Contracts) (X : Type) where
  site : Site Θ X
  task : Nat
  kept : List Nat := []
  direct : List Nat := []

namespace Launch

variable (g : Sig) (L : Launch Θ X)

/-- The operand is a direct move whose source keeps a separate witness (R2). -/
def keeps (w : Written Θ X) : Bool := match Site.modeOf g w with
  | some .move => decide (w.param ∈ L.kept)
  | _ => false

/-- The reservation of the operand is replaced by a fresh `Modify` after the boundary (B7.3, table): that of a `ModifyAccess` which is a reborrow, and that of a direct move whose witness is kept. -/
def renews (w : Written Θ X) : Bool := match Site.modeOf g w with
  | some .modify => decide (w.param ∉ L.direct)
  | some .move => decide (w.param ∈ L.kept)
  | _ => false

/-- What a written operand gives to the creation (B7.3, table): the reservation itself for an `ObserveAccess`; its replacement for a `ModifyAccess`, or the derivative that the operand designates if it is yielded directly; for a direct move the source, through its witness or through the provider that the operand designates; and for a copy its staging place. -/
def yielded (w : Written Θ X) : Opd := match Site.modeOf g w with
  | some .observe => .var w.held
  | some .modify => if w.param ∈ L.direct then w.opd else .var w.taken
  | some .move => if w.param ∈ L.kept then .var w.taken else w.opd
  | _ => w.opd

/-- The launch, once it is prepared (B7.3, step 4). -/
def call : Call where
  site := L.site.site
  fn := L.site.fn
  args := L.site.args.map fun w => (w.param, L.yielded g w)
  implicit := L.site.implicit.map fun t => .var t.name

/-- The requests from the boundary to the creation, in their order (B7.3; B7.4): the ends of all the reservations to replace, the receiver first; then the fresh `Modify` of the accesses and of the kept witnesses, in the same order; then the implicit accesses in the declared order. A separate witness is thus acquired on the state that all these ends have left. -/
def protocol : List (Head Θ X × Option Nat) :=
  (L.site.replaced g).map (fun w => (.release (.var w.held), none)) ++
    ((L.site.args.filter (L.renews g)).map (fun w => (.derive w.opd .modify, some w.taken)) ++ (L.site.implicit.zip g.implicit).map fun t => (.derive t.1.opd t.2, some t.1.name))

/-- The ends of the witnesses that the creator has kept, after the creation (B7.3, step 5; B3.5.5–6). -/
def witnesses : List (Head Θ X × Option Nat) := (L.site.args.filter (L.keeps g)).map fun w => (.release (.var w.taken), none)

/-- What follows the preparation (B7.3–4): the boundary, present even if no reservation is replaced; the protocol; the single request that creates the context; the ends of the kept witnesses. -/
def beyond : Plan Θ X := .seq .skip (Site.line (L.protocol g) (.seq (.launch (L.call g) (some L.task)) (Site.line (L.witnesses g) .skip)))

/-- **The elaboration of a launch** (B7.3): the evaluations and the reservations are those of a site. -/
def plan : Plan Θ X := Site.operands g L.site.args (L.site.admitting (L.beyond g))

/-- The same in the region of its protocol, whose ends are the withdrawals of an interrupted launch (B7.7; B5.5.3): on each transfer that leaves it before the boundary, the O3 of the reservations that are still due there, the last one first. -/
def sealed : Plan Θ X := .scope (protocolRegion L.site.site (L.site.early g)) (L.plan g)

/-- The formation of a launch for the signature `g` (B7.3; B4.4.1): that of its site, without result nor destination: the initial function of a context has no channel of return and no receiver by `end self` (B7.11); the kept witnesses are those of direct moves, and the direct cessions those of `ModifyAccess`; and the name of the created context is none of the internal names. An operand without association is an error of
formation: no request is formed. -/
def Formed : Prop := L.site.Formed g ∧ L.site.dest = none ∧ g.result = none ∧ g.channel = none ∧ g.endSelf = false ∧ (∀ i ∈ L.kept, ∃ w ∈ L.site.args, w.param = i ∧ Site.modeOf g w = some .move) ∧ (∀ i ∈ L.direct, ∃ w ∈ L.site.args, w.param = i ∧ Site.modeOf g w = some .modify) ∧ L.task ∉ L.site.internal

instance : Decidable (L.Formed g) := by unfold Formed; infer_instance

end Launch

/-- The signature that a site uses for its elaboration (B4.4.1; B6.12.4): the public one of the function that it names, or the one that it presents. -/
def Callee.Signed (S : Nat → Option Sig) : Callee → Sig → Prop
  | .code f, g => S f = some g
  | .held _ s, g => g = s

/-- Every call of a plan is the end of the elaboration of a formed site, for the public signatures `S` of the functions
(B4.4.1–2), every creation of a context is that of a formed launch (B7.3), and a literal is a formed one (B5.4.1). It is a derivation, since the plan alone does not say where a site starts: a bare `Plan.call` or `Plan.launch` has none. A site whose operands a transfer can leave while a reservation is due has
the withdrawals of B4.4.3 and B5.5.3 on this transfer. -/
inductive Sited (S : Nat → Option Sig) : Plan Θ X → Prop where
  | site {s : Site Θ X} {g : Sig} : s.fn.Signed S g → s.Formed g → s.Unbroken g → (∀ w ∈ s.evals, Sited S w.eval) → Sited S (s.plan g)
  | sealed {s : Site Θ X} {g : Sig} : s.fn.Signed S g → s.Formed g → Separate (s.early g) → (∀ w ∈ s.evals, Sited S w.eval) → Sited S (s.sealed g)
  | launch {L : Launch Θ X} {g : Sig} : L.site.fn.Signed S g → L.Formed g → L.site.Unbroken g → (∀ w ∈ L.site.evals, Sited S w.eval) → Sited S (L.plan g)
  | launched {L : Launch Θ X} {g : Sig} : L.site.fn.Signed S g → L.Formed g → Separate (L.site.early g) → (∀ w ∈ L.site.evals, Sited S w.eval) → Sited S (L.sealed g)
  | literal {L : Literal Θ X} {C : Plan Θ X} : L.Formed → (∀ f ∈ L.fields, Sited S f.eval) → Sited S C → Sited S (L.followed C)
  | skip : Sited S .skip
  | trap : Sited S .trap
  | exit {w : Way} {o : Option Opd} : Sited S (.exit w o)
  | intro {x : Nat} {o : Opd} : Sited S (.intro x o)
  | op {h : Head Θ X} {x : Option Nat} {p q : Plan Θ X} : Sited S p → Sited S q → Sited S (.op h x p q)
  | seq {p q : Plan Θ X} : Sited S p → Sited S q → Sited S (.seq p q)
  | cond {t : Opd} {p q : Plan Θ X} : Sited S p → Sited S q → Sited S (.cond t p q)
  | edge {w : Option Way} {p q : Plan Θ X} : Sited S p → Sited S q → Sited S (.edge w p q)
  | loop {p : Plan Θ X} : Sited S p → Sited S (.loop p)
  | block {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} : Sited S p → Sited S (.block ℓ x p)
  | scope {d : ScopeDecl} {p : Plan Θ X} : Sited S p → Sited S (.scope d p)
  | register {a : ActDecl} {p : Plan Θ X} : Sited S p → Sited S (.register a p)

/-- The public signatures of the functions of a program (B4.3). -/
def Program.sigs (P : Program Θ X) (f : Nat) : Option Sig := (P.resolve f).map (·.sig)

/-- The calls of the entry and of each function come from formed sites (B4.4.1–2). -/
def Program.Sited (P : Program Θ X) : Prop :=
  ControlFlow.Sited P.sigs P.entry ∧ ∀ g ∈ P.funs, ControlFlow.Sited P.sigs g.body

/-- A plan without call has no site to relate. -/
theorem Plan.CallFree.sited {S : Nat → Option Sig} : ∀ {p : Plan Θ X}, p.CallFree → Sited S p
  | .op _ _ _ _, h => .op (sited h.1) (sited h.2)
  | .seq _ _, h => .seq (sited h.1) (sited h.2)
  | .cond _ _ _, h => .cond (sited h.1) (sited h.2)
  | .edge _ _ _, h => .edge (sited h.1) (sited h.2)
  | .loop p, h => .loop (sited (p := p) h)
  | .block _ _ p, h => .block (sited (p := p) h)
  | .scope _ p, h => .scope (sited (p := p) h)
  | .register _ p, h => .register (sited (p := p) h)
  | .call _, h => h.elim
  | .skip, _ => .skip
  | .exit _ _, _ => .exit
  | .trap, _ => .trap
  | .intro _ _, _ => .intro

/-! ## The order of a site (B4.4.1–3; B1.5) -/

/-- `Operands g z ws is rs e`: the evaluation of the written operands `ws` in the textual order can issue the requests `is`, after which
it is left by `e`, or cut (B4.4.1). Each operand issues the requests of its own evaluation, then its reservation. `rs` are the
operands whose reservation has been issued: the inventory of the protocol before the boundary (B4.4.3). The requests of an
evaluation, those of its nested calls included, are not in it. -/
inductive Operands (g : Sig) (z : Option Nat) : List (Written Θ X) → List (Item Θ X) → List (Written Θ X) → Leave → Prop where
  | done : Operands g z [] [] [] .normal
  | inside {w : Written Θ X} {ws : List (Written Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} :
      Path z w.eval is R e → e ≠ .normal → Operands g z (w :: ws) is [] e
  | copied {w : Written Θ X} {ws : List (Written Θ X)} {is is' : List (Item Θ X)} {rs : List (Written Θ X)}
      {R : List (Action Θ X)} {e : Leave} : Site.reserve g w = none → Path z w.eval is R .normal → Operands g z ws is' rs e →
      Operands g z (w :: ws) (is ++ is') rs e
  | evaluated {w : Written Θ X} {ws : List (Written Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)} :
      Path z w.eval is R .normal → Operands g z (w :: ws) is [] .cut
  | reserved {w : Written Θ X} {ws : List (Written Θ X)} {is is' : List (Item Θ X)} {rs : List (Written Θ X)}
      {R : List (Action Θ X)} {e : Leave} {h : Head Θ X} : Site.reserve g w = some h → Path z w.eval is R .normal →
      Operands g z ws is' rs e → Operands g z (w :: ws) (is ++ .head z h :: is') (w :: rs) e

/-- What an occurrence of a site issues from the boundary on (B4.4.2): the phases 2 to 5, then the O6. -/
def Site.after (g : Sig) (z : Option Nat) (s : Site Θ X) : List (Item Θ X) :=
  (s.protocol g).map (fun h => .head z h.1) ++ [.call z (s.call g)]

/-- What the preparation of the entry issues when it completes (B4.4.2, phase 1): nothing if there is none. -/
def Site.Admits (z : Option Nat) (s : Site Θ X) (is : List (Item Θ X)) : Prop := match s.admission with
  | none => is = []
  | some p => ∃ R, Path z p is R .normal

/-- `SiteOrder g z s is o e`: an occurrence of the site `s` can issue the requests `is`, after which it is left by `e`, or cut
(B4.4.1–3). Either it is before the boundary (`o = none`), and these requests are those of its operands, then, if they have all completed, those of the preparation of the entry; or it is
beyond (`o = some i`), all this has completed, and `i`, what it has issued since the boundary, is a prefix of the phases. The boundary is this
point of the sequence, present even if nothing follows but the O6. The site is complete when its O6 is issued. -/
inductive SiteOrder (g : Sig) (z : Option Nat) (s : Site Θ X) : List (Item Θ X) → Option (List (Item Θ X)) → Leave → Prop where
  | before {is : List (Item Θ X)} {rs : List (Written Θ X)} {e : Leave} : Operands g z s.args is rs e → e ≠ .normal →
      SiteOrder g z s is none e
  | admitting {is j : List (Item Θ X)} {rs : List (Written Θ X)} {p : Plan Θ X} {R : List (Action Θ X)} {e : Leave} : Operands g z s.args is rs .normal →
      s.admission = some p → Path z p j R e → e ≠ .normal → SiteOrder g z s (is ++ j) none e
  | beyond {is j i : List (Item Θ X)} {rs : List (Written Θ X)} : Operands g z s.args is rs .normal → s.Admits z j → i <+: s.after g z →
      SiteOrder g z s (is ++ (j ++ i)) (some i) .cut
  | complete {is j : List (Item Θ X)} {rs : List (Written Θ X)} : Operands g z s.args is rs .normal → s.Admits z j →
      SiteOrder g z s (is ++ (j ++ s.after g z)) (some (s.after g z)) .normal

private theorem protocol_heads {g : Sig} {s : Site Θ X} : ∀ h ∈ s.protocol g, ∀ y os, h.1 ≠ .ext y os := by
  intro h hm y os
  simp only [Site.protocol, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> nofun

private theorem line_path {z : Option Nat} {c : Call} : ∀ {l : List (Head Θ X × Option Nat)} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave}, (∀ h ∈ l, ∀ y os, h.1 ≠ .ext y os) → Path z (Site.line l (.call c)) is R e →
    (e = .cut ∧ is <+: l.map (fun h => .head z h.1) ++ [.call z c]) ∨
      (e = .normal ∧ is = l.map (fun h => .head z h.1) ++ [.call z c])
  | [], is, R, e, _, hp => by
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | call => exact .inr ⟨rfl, rfl⟩
  | h :: l, is, R, e, hx, hp => by
    have hx₁ := hx h List.mem_cons_self
    have hx₂ := fun h' hm => hx h' (List.mem_cons_of_mem _ hm)
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | seqLeft hn hp =>
      rcases (op_path (x := h.2) hx₁ hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact .inl ⟨rfl, List.nil_prefix⟩
      · exact .inl ⟨rfl, by simp⟩
      · exact absurd rfl hn
    | seqRight hp hq =>
      rcases (op_path (x := h.2) hx₁ hp).2 with ⟨-, h'⟩ | ⟨rfl, -⟩
      · cases h'
      · rcases line_path hx₂ hq with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, by simpa using hi⟩
        · exact .inr ⟨rfl, by simp⟩

/-- What a site or a launch can issue after its operands (B4.4.1–2; B7.3): a part of the preparation of the entry, which does not complete; or all of it, then a prefix of `T`, the requests that follow the boundary. -/
def After (z : Option Nat) (s : Site Θ X) (T i₂ : List (Item Θ X)) (e : Leave) : Prop := (∃ r R, s.admission = some r ∧ Path z r i₂ R e ∧ e ≠ .normal) ∨
  ∃ j i, i₂ = j ++ i ∧ s.Admits z j ∧ ((e = .cut ∧ i <+: T) ∨ (e = .normal ∧ i = T))

/-- The paths of the operands of a site, then of its preparation, then of a plan `B` that issues the requests `T` in their order. -/
theorem operands_path {g : Sig} {z : Option Nat} {s : Site Θ X} {B : Plan Θ X} {T : List (Item Θ X)} (bound : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z B is R e → (e = .cut ∧ is <+: T) ∨ (e = .normal ∧ is = T)) :
    ∀ {ws : List (Written Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z (Site.operands g ws (s.admitting B)) is R e →
      (∃ rs, Operands g z ws is rs e ∧ e ≠ .normal) ∨ ∃ i₁ i₂ rs, is = i₁ ++ i₂ ∧ Operands g z ws i₁ rs .normal ∧ After z s T i₂ e := by
  -- what comes after the operands
  have tail : After z s T [] .cut := by
    cases ha : s.admission with
    | none => exact .inr ⟨[], [], rfl, by unfold Site.Admits; rw [ha], .inl ⟨rfl, List.nil_prefix⟩⟩
    | some r => exact .inl ⟨r, [], ha, .cut z r, nofun⟩
  intro ws
  induction ws with
  | nil =>
    intro is R e hp
    refine .inr ⟨[], is, [], rfl, .done, ?_⟩
    replace hp : Path z (s.admitting B) is R e := hp
    unfold Site.admitting at hp
    split at hp
    · rename_i ha; exact .inr ⟨[], is, rfl, by unfold Site.Admits; rw [ha], bound hp⟩
    · rename_i r ha
      cases hp with
      | cut => exact .inl ⟨r, [], ha, .cut z r, nofun⟩
      | seqLeft hn hp => exact .inl ⟨r, _, ha, hp, hn⟩
      | seqRight hp hq => exact .inr ⟨_, _, rfl, by unfold Site.Admits; rw [ha]; exact ⟨_, hp⟩, bound hq⟩
  | cons w ws ih =>
    intro is R e hp
    cases hp with
    | cut => exact .inl ⟨[], .inside (.cut z w.eval) nofun, nofun⟩
    | seqLeft hn hp => exact .inl ⟨[], .inside hp hn, hn⟩
    | @seqRight _ _ _ i₁ i₂ _ _ _ hp hq =>
      cases hr : Site.reserve g w with
      | none =>
        rw [hr] at hq
        rcases ih hq with ⟨rs, h₁, h₂⟩ | ⟨j₁, j₂, rs, rfl, h₁, h₂⟩
        · exact .inl ⟨rs, .copied hr hp h₁, h₂⟩
        · exact .inr ⟨i₁ ++ j₁, j₂, rs, (List.append_assoc ..).symm, .copied hr hp h₁, h₂⟩
      | some h =>
        rw [hr] at hq
        have hx : ∀ y os, h ≠ .ext y os := by
          unfold Site.reserve at hr; split at hr <;> cases hr <;> nofun
        cases hq with
        | cut => rw [List.append_nil]; exact .inl ⟨[], .evaluated hp, nofun⟩
        | seqLeft hn hq =>
          rcases (op_path (x := some w.held) hx hq).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
          · rw [List.append_nil]; exact .inl ⟨[], .evaluated hp, nofun⟩
          · cases ws with
            | nil => exact .inr ⟨i₁ ++ [.head z h], [], [w], (List.append_nil _).symm, .reserved hr hp .done, tail⟩
            | cons w' ws => exact .inl ⟨[w], .reserved hr hp (.inside (.cut z w'.eval) nofun), nofun⟩
          · exact absurd rfl hn
        | seqRight hp' hq =>
          rcases (op_path (x := some w.held) hx hp').2 with ⟨-, h'⟩ | ⟨rfl, -⟩
          · cases h'
          · rcases ih hq with ⟨rs, h₁, h₂⟩ | ⟨j₁, j₂, rs, rfl, h₁, h₂⟩
            · exact .inl ⟨w :: rs, .reserved hr hp h₁, h₂⟩
            · exact .inr ⟨i₁ ++ .head z h :: j₁, j₂, w :: rs, by simp, .reserved hr hp h₁, h₂⟩

/-- The paths of the elaboration of a site are those of its order (B4.4.1–3). -/
theorem site_path {g : Sig} {z : Option Nat} {s : Site Θ X} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hp : Path z (s.plan g) is R e) : ∃ o, SiteOrder g z s is o e := by
  have bound : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z (s.beyond g) is R e → (e = .cut ∧ is <+: s.after g z) ∨ (e = .normal ∧ is = s.after g z) := fun hp => by
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | seqLeft hn hp => cases hp with
      | cut => exact .inl ⟨rfl, List.nil_prefix⟩
      | skip => exact absurd rfl hn
    | seqRight hp hq => cases hp with
      | skip => exact line_path protocol_heads hq
  rcases operands_path bound hp with ⟨rs, h₁, h₂⟩ | ⟨i₁, i₂, rs, rfl, h₁, ⟨r, R, ha, h₂, h₃⟩ | ⟨j, i, rfl, ha, ⟨rfl, h₂⟩ | ⟨rfl, rfl⟩⟩⟩
  · exact ⟨none, .before h₁ h₂⟩
  · exact ⟨none, .admitting h₁ ha h₂ h₃⟩
  · exact ⟨some i, .beyond h₁ ha h₂⟩
  · exact ⟨some _, .complete h₁ ha⟩

/-! ## The order on the executions (B4.4.1–3) -/

/-- **The order of each occurrence of a site** (B4.4.1–2; B1.5, P23), on every prefix of every execution, whatever the other
contexts, from any point where an activation of any depth `n` starts to evaluate the elaboration of a site, and as long as this
activation is not left: the requests that the activation performs, with the one at its head whatever its class, are those of the
site in its order, followed by those of what comes after it, if the site is complete or if an operand has left it by a transfer. A
named association changes no position: the operands are those of the site, in the textual order. The requests of a nested
call are those of its callee, which has its own sequence (`run_order_in`). -/
theorem site_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat} {g : Sig} {s : Site Θ X}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {st : RunState (Ctl Θ X)} {q : Ctl Θ X}
    (hr : Run (Step P E m) (.running σ) h st) (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User)
    (hc : q.cur = .run (s.plan g)) (hn : q.depth = n) (hw : StaysIn n c h) :
    ∃ i₁ i₂ o e, itemsAt n c h ++ pendingAt n c st = i₁ ++ i₂ ∧ SiteOrder g (siteOf q.kont) s i₁ o e ∧ (e = .cut → i₂ = []) := by
  have ha := AllowsAt.pending (n := n) P c st fun h0 σ' q' he hq' => run_user hE h0 hr hσ hq hu hw σ' q' he hq'
  have hp := (PathIn.user hu hn).1 (run_in hE hr hσ hq (.inl hu) hw ha.2)
  rw [hc] at hp
  obtain ⟨i₁, i₂, R, e, h₁, h₂, h₃⟩ := hp
  obtain ⟨o, h₁⟩ := site_path h₁
  exact ⟨i₁, i₂, o, e, h₂, h₁, fun he => by subst he; exact KPath.cut_iff.1 h₃⟩

/-! ## The order of a launch (B7.3; B7.4) -/

/-- The requests of a launch from its boundary on (B7.3): the ends of the reservations to replace, the acquisitions, the single creation, then the ends of the kept witnesses. -/
def Launch.after (g : Sig) (z : Option Nat) (L : Launch Θ X) : List (Item Θ X) := (L.protocol g).map (fun h => .head z h.1) ++ .launch z (L.call g) :: (L.witnesses g).map fun h => .head z h.1

/-- **`LaunchOrder g z L is o e`**: an occurrence of the launch `L` can issue the requests `is`, after which it is left by `e`, or cut (B7.3; B7.4). Either it is before `CommitBegin` (`o = none`), and these requests are those of its operands in the textual order, the receiver first, each one followed by its reservation, then those of the admission; or it is committed
(`o = some i`), all this has completed, and `i`, what it has issued since, is a prefix of the phases. `CommitBegin` is this point of the sequence: it is there even if no reservation is replaced. This relation does not mention the elaboration. -/
inductive LaunchOrder (g : Sig) (z : Option Nat) (L : Launch Θ X) : List (Item Θ X) → Option (List (Item Θ X)) → Leave → Prop where
  | before {is : List (Item Θ X)} {rs : List (Written Θ X)} {e : Leave} : Operands g z L.site.args is rs e → e ≠ .normal → LaunchOrder g z L is none e
  | admitting {is j : List (Item Θ X)} {rs : List (Written Θ X)} {p : Plan Θ X} {R : List (Action Θ X)} {e : Leave} : Operands g z L.site.args is rs .normal → L.site.admission = some p → Path z p j R e → e ≠ .normal →
      LaunchOrder g z L (is ++ j) none e
  | committed {is j i : List (Item Θ X)} {rs : List (Written Θ X)} : Operands g z L.site.args is rs .normal → L.site.Admits z j → i <+: L.after g z → LaunchOrder g z L (is ++ (j ++ i)) (some i) .cut
  | complete {is j : List (Item Θ X)} {rs : List (Written Θ X)} : Operands g z L.site.args is rs .normal → L.site.Admits z j → LaunchOrder g z L (is ++ (j ++ L.after g z)) (some (L.after g z)) .normal

private theorem line_then {z : Option Nat} {C : Plan Θ X} {T : List (Item Θ X)} (bound : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z C is R e → (e = .cut ∧ is <+: T) ∨ (e = .normal ∧ is = T)) :
    ∀ {l : List (Head Θ X × Option Nat)} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, (∀ h ∈ l, ∀ y os, h.1 ≠ .ext y os) → Path z (Site.line l C) is R e →
      (e = .cut ∧ is <+: l.map (fun h => .head z h.1) ++ T) ∨ (e = .normal ∧ is = l.map (fun h => .head z h.1) ++ T)
  | [], is, R, e, _, hp => bound hp
  | h :: l, is, R, e, hx, hp => by
    have hx₁ := hx h List.mem_cons_self
    have hx₂ := fun h' hm => hx h' (List.mem_cons_of_mem _ hm)
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | seqLeft hn hp =>
      rcases (op_path (x := h.2) hx₁ hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact .inl ⟨rfl, List.nil_prefix⟩
      · exact .inl ⟨rfl, by simp⟩
      · exact absurd rfl hn
    | seqRight hp hq =>
      rcases (op_path (x := h.2) hx₁ hp).2 with ⟨-, h'⟩ | ⟨rfl, -⟩
      · cases h'
      · rcases line_then bound hx₂ hq with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, by simpa using hi⟩
        · exact .inr ⟨rfl, by simp⟩

/-- The heads that a launch issues after its boundary are ends and acquisitions only (B7.3): no observation, no user operation. -/
theorem launch_heads {g : Sig} {L : Launch Θ X} : ∀ h ∈ L.protocol g ++ L.witnesses g, (∃ x, h.1 = .release (.var x)) ∨ ∃ o m, h.1 = .derive o m := by
  intro h hm
  simp only [Launch.protocol, Launch.witnesses, List.mem_append, List.mem_map] at hm
  rcases hm with (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) | ⟨w, -, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

private theorem launch_no_ext {g : Sig} {L : Launch Θ X} {l : List (Head Θ X × Option Nat)} (hl : ∀ h ∈ l, h ∈ L.protocol g ++ L.witnesses g) : ∀ h ∈ l, ∀ y os, h.1 ≠ .ext y os := fun h hm y os => by
  rcases launch_heads h (hl h hm) with ⟨x, e⟩ | ⟨o, m, e⟩ <;> rw [e] <;> nofun

/-- The paths of the elaboration of a launch are those of its order. -/
theorem launch_path {g : Sig} {z : Option Nat} {L : Launch Θ X} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (hp : Path z (L.plan g) is R e) : ∃ o, LaunchOrder g z L is o e := by
  have last : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z (.seq (.launch (L.call g) (some L.task)) (Site.line (L.witnesses g) .skip)) is R e →
      (e = .cut ∧ is <+: .launch z (L.call g) :: (L.witnesses g).map fun h => .head z h.1) ∨ (e = .normal ∧ is = .launch z (L.call g) :: (L.witnesses g).map fun h => .head z h.1) := fun hp => by
    have skip : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z (.skip : Plan Θ X) is R e → (e = .cut ∧ is <+: []) ∨ (e = .normal ∧ is = []) := fun hp => by
      cases hp with
      | cut => exact .inl ⟨rfl, List.nil_prefix⟩
      | skip => exact .inr ⟨rfl, rfl⟩
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | seqLeft hn hp => cases hp with
      | cut => exact .inl ⟨rfl, List.nil_prefix⟩
      | launch => exact absurd rfl hn
    | seqRight hp hq => cases hp with
      | launch =>
        rcases line_then skip (launch_no_ext fun h hm => List.mem_append_right _ hm) hq with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, by simpa using h⟩
        · exact .inr ⟨rfl, by simp⟩
  have bound : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z (L.beyond g) is R e → (e = .cut ∧ is <+: L.after g z) ∨ (e = .normal ∧ is = L.after g z) := fun hp => by
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | seqLeft hn hp => cases hp with
      | cut => exact .inl ⟨rfl, List.nil_prefix⟩
      | skip => exact absurd rfl hn
    | seqRight hp hq => cases hp with
      | skip => exact line_then last (launch_no_ext fun h hm => List.mem_append_left _ hm) hq
  rcases operands_path bound hp with ⟨rs, h₁, h₂⟩ | ⟨i₁, i₂, rs, rfl, h₁, ⟨r, R, ha, h₂, h₃⟩ | ⟨j, i, rfl, ha, ⟨rfl, h₂⟩ | ⟨rfl, rfl⟩⟩⟩
  · exact ⟨none, .before h₁ h₂⟩
  · exact ⟨none, .admitting h₁ ha h₂ h₃⟩
  · exact ⟨some i, .committed h₁ ha h₂⟩
  · exact ⟨some _, .complete h₁ ha⟩

/-- **The order of each occurrence of a launch** (B7.3; B7.4; B1.5), on every prefix of every execution, whatever the other contexts do, from any point where an activation starts to evaluate it, as long as this activation is not left: the requests that it performs, with the one at its head whatever its class, a request that is refused included, are those of the launch in its order,
followed by those of what comes after it, if the launch is complete or if an operand or the admission has left it. -/
theorem launch_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat} {g : Sig} {L : Launch Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {st : RunState (Ctl Θ X)} {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h st)
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run (L.plan g)) (hn : q.depth = n) (hw : StaysIn n c h) :
    ∃ i₁ i₂ o e, itemsAt n c h ++ pendingAt n c st = i₁ ++ i₂ ∧ LaunchOrder g (siteOf q.kont) L i₁ o e ∧ (e = .cut → i₂ = []) := by
  have ha := AllowsAt.pending (n := n) P c st fun h0 σ' q' he hq' => run_user hE h0 hr hσ hq hu hw σ' q' he hq'
  have hp := (PathIn.user hu hn).1 (run_in hE hr hσ hq (.inl hu) hw ha.2)
  rw [hc] at hp
  obtain ⟨i₁, i₂, R, e, h₁, h₂, h₃⟩ := hp
  obtain ⟨o, h₁⟩ := launch_path h₁
  exact ⟨i₁, i₂, o, e, h₂, h₁, fun he => by subst he; exact KPath.cut_iff.1 h₃⟩

/-- **What a launch issues once it is committed** (B7.3; B7.4), in a prefix `i` of its phases: at most one creation, C4 or C5; before it, ends and acquisitions only; after it, the ends of the kept witnesses only. There is no observation of a cancellation, nor any user operation, between `CommitBegin` and the last of them. -/
theorem launch_once {g : Sig} {z : Option Nat} {L : Launch Θ X} {i : List (Item Θ X)} (h : i <+: L.after g z) :
    (∀ x ∈ i, (∃ y, x = .head z (.release (.var y))) ∨ (∃ o m, x = .head z (.derive o m)) ∨ x = .launch z (L.call g)) ∧ (i.filter fun x => match x with | .launch _ _ => true | _ => false).length ≤ 1 := by
  have heads : ∀ {l : List (Head Θ X × Option Nat)}, (∀ h ∈ l, h ∈ L.protocol g ++ L.witnesses g) → ∀ x ∈ l.map (fun h => Item.head z h.1), (∃ y, x = .head z (.release (.var y))) ∨ ∃ o m, x = .head z (.derive o m) := fun hl x hx => by
    obtain ⟨h, hm, rfl⟩ := List.mem_map.1 hx
    rcases launch_heads h (hl h hm) with ⟨y, e⟩ | ⟨o, m, e⟩
    · exact .inl ⟨y, by rw [e]⟩
    · exact .inr ⟨o, m, by rw [e]⟩
  constructor
  · intro x hx
    have hx := h.subset hx
    unfold Launch.after at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (heads (fun h hm => List.mem_append_left _ hm) x hx).imp_right .inl
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr (.inr rfl)
      · exact (heads (fun h hm => List.mem_append_right _ hm) x hx).imp_right .inl
  · refine Nat.le_trans (h.sublist.filter _).length_le ?_
    have none : ∀ {l : List (Item Θ X)}, (∀ x ∈ l, ∃ s h, x = .head s h) → l.filter (fun x => match x with | .launch _ _ => true | _ => false) = [] := fun hl =>
      List.filter_eq_nil_iff.2 fun x hx => by obtain ⟨s, h, rfl⟩ := hl x hx; simp
    unfold Launch.after
    rw [List.filter_append, List.filter_cons, none (fun x hx => by obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, _, rfl⟩), none (fun x hx => by obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, _, rfl⟩)]
    simp

/-- **All the ends of the second phase come before all the acquisitions of the third one** (B4.4.2, DS-B4-2): in what a site issues from
its boundary on, an acquisition is after each designated end of a reservation. -/
theorem ends_before_takes {g : Sig} {z : Option Nat} {s : Site Θ X} {i : List (Item Θ X)} (h : i <+: s.after g z) {j : Nat}
    {d : Opd} {md : Mode} (hj : i[j]? = some (.head z (.derive d md))) :
    ∀ w ∈ s.replaced g, ∃ k, k < j ∧ i[k]? = some (.head z (.release (.var w.held))) := by
  intro w hw
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
  obtain ⟨t, ht⟩ := h
  -- the ends are the beginning of the sequence
  have hsplit : ∃ r, s.after g z = ((s.replaced g).map fun w => Item.head z (.release (.var w.held))) ++ r := by
    refine ⟨?r, ?h⟩
    case h => unfold Site.after Site.protocol; rw [List.map_append, List.map_map, List.append_assoc]; exact rfl
  obtain ⟨r, hr⟩ := hsplit
  have hlen : ((s.replaced g).map fun w => (Item.head z (.release (.var w.held)) : Item Θ X)).length = (s.replaced g).length :=
    List.length_map ..
  have hij : ∀ m, m < i.length → i[m]? = (s.after g z)[m]? := fun m hm => by rw [← ht, List.getElem?_append_left hm]
  have hjl : j < i.length := (List.getElem?_eq_some_iff.1 hj).1
  have hkl : k < (s.replaced g).length := (List.getElem?_eq_some_iff.1 hk).1
  have hge : (s.replaced g).length ≤ j := Nat.le_of_not_lt fun hlt => by
    rw [hij j hjl, hr, List.getElem?_append_left (by rw [hlen]; exact hlt), List.getElem?_map] at hj
    cases hs : (s.replaced g)[j]? <;> rw [hs] at hj <;> cases hj
  refine ⟨k, Nat.lt_of_lt_of_le hkl hge, ?_⟩
  rw [hij k (by omega), hr, List.getElem?_append_left (by rw [hlen]; exact hkl), List.getElem?_map, hk]; rfl

/-- **The inventory before the boundary** (B4.4.3): the requests that the protocol of a site has issued there for its arguments, apart
from those of their own evaluations, are the reservations of the positions reached, each an O1 `Observe` in the textual order. There
is neither an end, nor a replacement `Modify`, nor the authority of the result. -/
theorem Operands.inventory {g : Sig} {z : Option Nat} {ws : List (Written Θ X)} {is : List (Item Θ X)} {rs : List (Written Θ X)}
    {e : Leave} (h : Operands g z ws is rs e) :
    rs <+: ws.filter (fun w => (Site.reserve g w).isSome) ∧ (e = .normal → rs = ws.filter fun w => (Site.reserve g w).isSome) ∧
      ∀ w ∈ rs, Site.reserve g w = some (.derive w.opd .observe) := by
  induction h with
  | done => exact ⟨List.nil_prefix, fun _ => rfl, nofun⟩
  | inside _ hn => exact ⟨List.nil_prefix, fun h => absurd h hn, nofun⟩
  | evaluated => exact ⟨List.nil_prefix, nofun, nofun⟩
  | copied hr _ _ ih =>
    rw [List.filter_cons_of_neg (by simp [hr])]
    exact ih
  | @reserved w _ _ _ _ _ _ h hr _ _ ih =>
    rw [List.filter_cons_of_pos (by simp [hr])]
    refine ⟨List.cons_prefix_cons.2 ⟨rfl, ih.1⟩, fun he => by rw [ih.2.1 he], fun w' hw' => ?_⟩
    rcases List.mem_cons.1 hw' with rfl | hw'
    · unfold Site.reserve at hr ⊢
      split at hr
      · cases hr
      · rfl
    · exact ih.2.2 w' hw'

/-! ## The position of a control in a site (B4.4.1–3) -/

namespace Site

variable (g : Sig) (s : Site Θ X)

/-- The stages from the boundary to the O6, both excluded (B4.4.2, phases 2 to 5). -/
def late : List (SiteStage Θ X) := (s.protocol g).map fun h => .ask h.1 h.2

/-- The stages of a site. -/
def stages : List (SiteStage Θ X) := s.early g ++ .boundary :: s.late g

theorem plan_stages : s.plan g = staging (s.stages g) (.call (s.call g)) := by
  have hl : ∀ l : List (Head Θ X × Option Nat), line l (.call (s.call g)) = staging (l.map fun h => .ask h.1 h.2) (.call (s.call g)) := by
    intro l
    induction l with
    | nil => rfl
    | cons h l ih => show Plan.seq _ _ = Plan.seq _ _; rw [ih]; rfl
  have ha : ∀ B : Plan Θ X, s.admitting B = staging (s.admitted.map .eval) B := fun B => by
    unfold admitting admitted
    cases s.admission <;> rfl
  have hw : ∀ (ws : List (Written Θ X)) (B : Plan Θ X), operands g ws B =
      staging (ws.flatMap fun w => .eval w :: (reserve g w).toList.map fun h => .ask h (some w.held)) B := by
    intro ws B
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      unfold operands
      rw [ih, List.flatMap_cons]
      cases reserve g w <;> rfl
  unfold plan
  rw [hw, ha, beyond, hl, stages, early]
  unfold staging
  rw [List.foldr_append, List.foldr_append]; rfl

end Site

/-- `SiteAt C K l q`: a control that evaluates stages followed by `C`, above the continuations `K`, has the stages `l` left, the first one
being perhaps started (B4.4.1–3): it is at their start; or inside the evaluation of an operand, whatever this evaluation has
opened; or at a request of the protocol; or it has completed the stage before them. -/
inductive SiteAt (C : Plan Θ X) (K : List (Kont Θ X)) : List (SiteStage Θ X) → Ctl Θ X → Prop where
  | start {l : List (SiteStage Θ X)} {q : Ctl Θ X} : q.phase.User → q.cur = .run (staging l C) →
      q.kont.map Kont.bare = K.map Kont.bare → SiteAt C K l q
  | inside {w : Written Θ X} {l : List (SiteStage Θ X)} {q : Ctl Θ X} : Before (staging l C) K q → SiteAt C K (.eval w :: l) q
  | asking {h : Head Θ X} {x : Option Nat} {l : List (SiteStage Θ X)} {q : Ctl Θ X} : q.phase.User → q.cur = .run (.op h x .skip .skip) →
      q.kont.map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare → SiteAt C K (.ask h x :: l) q
  | passed {l : List (SiteStage Θ X)} {q : Ctl Θ X} : q.phase.User → q.cur = .run .skip →
      q.kont.map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare → SiteAt C K l q

theorem SiteAt.user {C : Plan Θ X} {K : List (Kont Θ X)} {l : List (SiteStage Θ X)} {q : Ctl Θ X} (h : SiteAt C K l q) : q.phase.User := by
  cases h with
  | start h | asking h | passed h => exact h
  | inside h => exact h.1

/-- What one step of its context does to the position of a control in a site (B4.4.1–3; P23). -/
inductive Advances (C : Plan Θ X) (K : List (Kont Θ X)) (q q' : Ctl Θ X) : List (SiteStage Θ X) → Option (Req Θ X) → Prop where
  /-- It stays in the same stage: a local step, or a request of the evaluation of an operand, at any depth. -/
  | stays {l : List (SiteStage Θ X)} {r : Option (Req Θ X)} : SiteAt C K l q' →
      (r.isSome → ∃ w l', l = .eval w :: l' ∧ Before (staging l' C) K q) → Advances C K q q' l r
  /-- The evaluation of an operand completes normally, or the boundary is passed: no request is issued. -/
  | leaves {t : SiteStage Θ X} {l : List (SiteStage Θ X)} : (∀ h x, t ≠ .ask h x) → SiteAt C K l q' → Advances C K q q' (t :: l) none
  /-- The request of a stage of the protocol succeeds: its result is bound to its name, and nothing else is. -/
  | asks {h : Head Θ X} {x : Option Nat} {l : List (SiteStage Θ X)} {d : Demand Θ} {res : Option LVal} :
      q.cur = .run (.op h x .skip .skip) → h.request q.env = some (.core d) → q'.env = bind q.env x res → q'.pay = q.pay →
      SiteAt C K l q' → Advances C K q q' (.ask h x :: l) (some (.core d))
  /-- An operand is left by a transfer, which passes the site over (B4.4.3): the site has requested nothing beyond its reservations. -/
  | exits {w : Written Θ X} {l : List (SiteStage Θ X)} {wy : Way} : q'.cur = .leave wy → q'.kont.map Kont.bare = K.map Kont.bare →
      Advances C K q q' (.eval w :: l) none
  /-- All the stages are complete, and the control evaluates `C`. -/
  | ends {r : Option (Req Θ X)} : q.cur = .run C → q.kont.map Kont.bare = K.map Kont.bare → Advances C K q q' [] r

/-- A step that performs a request removes a continuation only at the end of a call, whose delimiter it removes (B4.6.1). -/
theorem request_pop {P : Program Θ X} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} {r : Req Θ X} (hu : q.phase.User)
    (hr : request P q = some r) (hm : Move Θ X q e q') (hl : q'.kont.length < q.kont.length) :
    ∃ I, q.kont = .frame I :: q'.kont := by
  cases hm with
  | back => exact ⟨_, rfl⟩
  | @next ph | @blockEnd ph | @passSeq ph | @passLoop ph | @passBlock ph | @land ph | @bodyEnd ph | @bodyLeft ph | @finish ph =>
    cases ph <;> first | exact hu.elim | cases hr
  | intro _ _ hk =>
    have := congrArg List.length (onLexical_bare (f := (·.introduce _)) (fun _ => rfl) hk)
    simp only [List.length_map] at this; simp only at hl; omega
  | register _ _ _ hk =>
    have := congrArg List.length (onLexical_bare (f := (·.enroll _)) (fun _ => rfl) hk)
    simp only [List.length_map] at this; simp only at hl; omega
  | call => simp only [Ctl.call, List.length_cons] at hl; omega
  | complete => exact hu.elim
  | _ => first | exact absurd hl (Nat.lt_irrefl _) | (simp only [List.length_cons] at hl; omega)

/-- The request that a transition performs for its context, if any. -/
def Act.req? : Act Θ X → Option (Req Θ X)
  | .op _ r _ _ _ => some r
  | .failed _ r _ => some r
  | _ => none

/-- A control that evaluates neither an operation, nor a call, nor a launch, nor an entry or a closing, and that is not at the end of an evaluation,
performs no request. -/
theorem silent_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q : Ctl Θ X}
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (h₁ : ∀ h x p r, q.cur ≠ .run (.op h x p r))
    (h₂ : ∀ A p, q.cur ≠ .opening A p) (h₃ : ∀ w A t, q.cur ≠ .close w A t) (h₄ : ∀ c, q.cur ≠ .run (.call c))
    (h₅ : q.cur = .run .skip → ¬ q.Ending ∧ q.kont ≠ []) (h₆ : ∀ c x, q.cur ≠ .run (.launch c x)) : a.req? = none := by
  have key : ∀ {r}, request P q = some r → False := fun hr => by
    rcases request_user hu hr with ⟨_, _, _, _, hc, -⟩ | ⟨-, hc, hk, -⟩ | ⟨_, _, _, _, hc, -⟩ | ⟨_, _, _, _, _, hc, -⟩ | ⟨_, _, _, hc, -⟩ |
      ⟨_, _, hc, -⟩ | ⟨I, k, hc, hk, -⟩ | ⟨_, _, _, hc, -⟩ | ⟨-, hc, hk, -⟩
    · exact h₁ _ _ _ _ hc
    · exact (h₅ hc).2 hk
    · exact h₂ _ _ hc
    · exact h₃ _ _ _ hc
    · exact h₃ _ _ _ hc
    · exact h₄ _ hc
    · exact (h₅ hc).1 (.inl ⟨I, k, hk⟩)
    · exact h₆ _ _ hc
    · exact (h₅ hc).2 hk
  cases h with
  | tau | complete => rfl
  | failed hq₀ hr => cases Option.some.inj (hq₀.symm.trans hq); exact (key hr).elim
  | op hq₀ hr => cases Option.some.inj (hq₀.symm.trans hq); exact (key hr).elim

/-- **The position of a control in a site advances in the order of its stages** (B4.4.1–3; P23), one at a time. Every head of the
protocol is one of `Head.derive` and `Head.release`, so it has no declared failure. -/
theorem site_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {C : Plan Θ X} {K : List (Kont Θ X)}
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} {l : List (SiteStage Θ X)} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hi : SiteAt C K l q) (hq' : σ'.Q a.ctx = some q')
    (hx : ∀ h x, .ask h x ∈ l → ∀ y os, h ≠ .ext y os) : Advances C K q q' l a.req? := by
  have hu := hi.user
  have hstep := step_move hE hσ h hq hu.begun
  obtain ⟨q₁, hm, rfl⟩ : ∃ q₁, Move Θ X q (eventOf q σ.st.S a) q₁ ∧ q' = q₁ := by
    rcases hstep with ⟨hn, -⟩ | ⟨-, q₁, hm, h₁⟩
    · exact absurd rfl hn
    · exact ⟨q₁, hm, h₁ _ hq'⟩
  cases hi with
  | start hu hc hk =>
    cases l with
    | nil => exact .ends hc hk
    | cons t l =>
      replace hc : q.cur = .run (.seq t.plan (staging l C)) := hc
      have hr : a.req? = none := silent_step h hq hu (fun _ _ _ _ e => by rw [hc] at e; cases e)
        (fun _ _ e => by rw [hc] at e; cases e) (fun _ _ _ e => by rw [hc] at e; cases e) (fun _ e => by rw [hc] at e; cases e)
        (fun e => by rw [hc] at e; cases e) (fun _ _ e => by rw [hc] at e; cases e)
      rw [hr]
      obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only at hc hk hu; subst hc
      generalize eventOf _ _ _ = ev at hm
      cases hm with
      | complete => exact hu.elim
      | seq =>
        have hk' : (Kont.seq (staging l C) :: k).map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare := by
          rw [List.map_cons, List.map_cons, hk]
        cases t with
        | eval w => exact .stays (.inside ⟨hu, [], hk'⟩) nofun
        | ask h x => exact .stays (.asking hu rfl hk') nofun
        | boundary => exact .leaves nofun (.passed hu rfl hk')
  | @inside w l q hb =>
    rcases before_step hb hm with h' | ⟨hk, hc | ⟨wy, hc⟩⟩
    · exact .stays (.inside h') fun _ => ⟨w, l, rfl, hb⟩
    all_goals
      have hne : a.req? = none := by
        -- the step pops the last continuation of the evaluation
        obtain ⟨-, N, hN⟩ := hb
        have hlen : q'.kont.length < q.kont.length := by
          have h₁ := congrArg List.length hN; have h₂ := congrArg List.length hk
          simp only [List.length_map, List.length_append, List.length_cons] at h₁ h₂; omega
        cases h with
        | tau | complete => rfl
        | failed hq₀ hr _ =>
          cases Option.some.inj (hq₀.symm.trans hq)
          simp only [Act.ctx, Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
          exfalso; rw [← hq'] at hlen
          have : (resumeFail q).kont = q.kont := by unfold resumeFail; split <;> rfl
          rw [this] at hlen; exact Nat.lt_irrefl _ hlen
        | @op d q₀ r o out hq₀ hr _ hout =>
          exfalso
          cases Option.some.inj (hq₀.symm.trans hq)
          -- the end of an open call is not that of the evaluation: its continuation is not a sequence
          obtain ⟨I, hI⟩ := request_pop hu hr hm hlen
          rw [hI, List.map_cons, hk] at hN
          cases N with
          | nil => cases hN
          | cons κ N =>
            simp only [List.cons_append, List.cons.injEq] at hN
            have := congrArg List.length hN.2
            simp only [List.length_append, List.length_cons] at this; omega
      rw [hne]
    · exact .leaves nofun (.start (by
        have : q'.phase = q.phase := by
          generalize eventOf q σ.st.S a = ev at hm
          cases hm <;> first | rfl | exact hu.elim | (simp at hc; done) | (obtain ⟨-, N, hN⟩ := hb; cases N <;> cases hN)
        rw [this]; exact hu) hc hk)
    · exact .exits hc hk
  | @asking h₀ x l q hu hc hk =>
    have hx := hx h₀ x List.mem_cons_self
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk hu; subst hc
    have ht : tauStep (⟨ph, env, pay, .run (.op h₀ x .skip .skip), k, n⟩ : Ctl Θ X) = none := by
      cases ph <;> first | rfl | exact hu.elim
    have hreq : request P (⟨ph, env, pay, .run (.op h₀ x .skip .skip), k, n⟩ : Ctl Θ X) = h₀.request env := by
      cases ph <;> first | rfl | exact hu.elim
    have core : ∀ {r}, h₀.request env = some r → ∃ d, r = .core d ∧ d.Stays := fun {r} hr => by
      cases r with
      | core d => exact ⟨d, rfl, head_stays hr⟩
      | ext y os =>
        cases h₀ with
        | ext y' os' => exact absurd rfl (hx _ _)
        | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
    cases h with
    | tau hq₀ ht' => cases Option.some.inj (hq₀.symm.trans hq); rw [ht] at ht'; cases ht'
    | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); simp only at hp; subst hp; exact hu.elim
    | failed hq₀ hr =>
      cases Option.some.inj (hq₀.symm.trans hq)
      rw [hreq] at hr; obtain ⟨d, h, -⟩ := core hr; cases h
    | @op c q₀ r o out hq₀ hr _ hout =>
      cases Option.some.inj (hq₀.symm.trans hq)
      have hr₀ := hr
      rw [hreq] at hr
      obtain ⟨d, rfl, hst⟩ := core hr
      have hw := outRel_core hout
      obtain ⟨-, -, -, -, hf, hrt⟩ := hout
      simp only [Act.ctx, Config.next, CtlChange.apply, brings_core hr₀ hst hf, hrt, hst.retires, hw, setAt_same, Option.some.injEq, Bool.false_eq_true, ite_false] at hq'
      have hres : ∀ e v, resume P (⟨ph, env, pay, .run (.op h₀ x .skip .skip), k, n⟩ : Ctl Θ X) (.done e v) =
          ⟨ph, bind env x v, pay, .run .skip, k, n⟩ := by
        intro e v; cases ph <;> first | exact hu.elim | (cases e <;> rfl)
      rw [hres] at hq'; subst hq'
      exact .asks rfl hr rfl rfl (.passed hu rfl hk)
  | passed hu hc hk =>
    have hr : a.req? = none := silent_step h hq hu (fun _ _ _ _ e => by rw [hc] at e; cases e)
      (fun _ _ e => by rw [hc] at e; cases e) (fun _ _ _ e => by rw [hc] at e; cases e) (fun _ e => by rw [hc] at e; cases e)
      (fun _ => ⟨fun h => h.elim (fun ⟨I, k, h⟩ => (by rw [h] at hk; cases hk)) fun ⟨_, h⟩ => (by rw [h] at hk; cases hk), fun h => (by rw [h] at hk; cases hk)⟩)
      (fun _ _ e => by rw [hc] at e; cases e)
    rw [hr]
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk hu; subst hc
    cases k with
    | nil => cases hk
    | cons κ k =>
      simp only [List.map_cons, List.cons.injEq] at hk
      generalize eventOf _ _ _ = ev at hm
      cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq, false_and] at hk
      cases hm with
      | next => exact .stays (.start hu (by rw [hk.1]) hk.2) nofun
      | complete => exact hu.elim

end Ern.ControlFlow
