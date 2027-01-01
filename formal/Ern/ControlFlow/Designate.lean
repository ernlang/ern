import Ern.ControlFlow.Demand

/-!
# The designated plan (B3.1.1, B3.5.5, B3.5.6)

* `Faulty`: the causes of a formation error (B3.5.2, B3.5.5, step 5; B3.5.6; B3.5.7), and the plans that this computation does not
  represent, which are not formation errors (`Cause.Formation`);
* `Places`: the ends that the frontiers put at the insertion boundaries;
* `Plan.weave`: a plan with ends inserted at its boundaries, and `Plan.erase`, which removes them;
* `Designated`: the relation between the declarations, a base plan and its designated plan. It is stated from the rules of
  `Ern.ControlFlow.Demand`, before any computation;
* `designate`: its computation, by an exploration and an iteration bounded by a fuel. A computation that runs out of fuel
  has no result.

Neither reads a contract, a legality or a verdict: a plan enters only by its skeleton, and by the operations that the
insertion copies.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Base plans -/

/-- A base plan (B3.1.1): no inserted end, and no placement of an end by the edge of a closing. -/
def Skel.Base : Skel → Prop
  | .op h _ p q => (match h with | .fin _ => False | _ => True) ∧ p.Base ∧ q.Base
  | .seq p q | .cond p q => p.Base ∧ q.Base
  | .loop p | .block _ _ p => p.Base
  | .scope d p => d.ends = [] ∧ p.Base
  | .register a p => a.region.ends = [] ∧ p.Base
  | .edge _ _ _ => False
  | .skip | .exit _ _ | .trap | .intro _ _ | .call => True

instance : (p : Skel) → Decidable p.Base
  | .op h _ p q =>
    have := instDecidableBase p; have := instDecidableBase q
    have : Decidable (match h with | .fin _ => False | _ => True) := by cases h <;> infer_instance
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .seq p q | .cond p q =>
    have := instDecidableBase p; have := instDecidableBase q
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop p | .block _ _ p => instDecidableBase p
  | .scope _ p | .register _ p =>
    have := instDecidableBase p
    inferInstanceAs (Decidable (_ ∧ _))
  | .edge _ _ _ => .isFalse id
  | .skip | .exit _ _ | .trap | .intro _ _ | .call => .isTrue trivial

/-! ## Formation errors -/

/-- The causes for which the computation gives no designated plan: those of a formation error (B3.5.7), and the plans that it
does not represent. `Cause.Formation` separates them.

* outside the represented plans: `calls`, a call, which is outside the fragment of this computation and says nothing on a
  modular derivation; `prepared`, ends already inserted; `unsupported`, an operation of an extension;
* ambiguous designation: `unresolved` and `ambiguous`, an operand without a role, or with two at a join (B3.2.1);
  `role`, a required authority with two origins, holders or routes at a join (B3.2.1, B3.2.3); `collision`, an O4 onto a unit with an open
  occurrence (B3.5.5, step 1); `conditional`, two lists of ends at one boundary (B3.5.2);
* unsupported multiplicity (B3.2.1): `repeats`, a site registered twice in one activation; `multiple`, a required
  role of an earlier execution of its site;
* unavailable witness (B3.2.2): `route`, a stored operand without a declared route;
* individual ends that cannot be scheduled: `cyclic` (B3.5.6); `unnamed`, no operand designates the role; `nowhere`, the
  plan has no boundary at the frontier (B3.5.5, step 5). -/
inductive Cause where
  | calls (i : Nat)
  | prepared
  | unsupported (i : Nat)
  | unresolved (i : Nat)
  | ambiguous (i : Nat)
  | role (a : Ref)
  | collision (i : Nat)
  | conditional (p : Slot)
  | repeats (i : Nat)
  | multiple (r : Role)
  | route (i : Nat)
  | cyclic (n : Node)
  | unnamed (r : Role)
  | nowhere (n : Node)
deriving DecidableEq, Repr

/-- The cause is an error of formation of the plan (B3.5.7). A call, an end that is already inserted and an extension head are not: they
are outside this computation, which says nothing of the plan (B3.6.3). -/
def Cause.Formation : Cause → Prop
  | .calls _ | .prepared | .unsupported _ => False
  | _ => True

instance : DecidablePred Cause.Formation := fun c => by cases c <;> unfold Cause.Formation <;> infer_instance

/-- The operands of an operation that must designate a role (B3.2.2). -/
def SHead.operands : SHead → List Opd
  | .pass | .other | .fin _ => []
  | .read d | .write d | .cas d | .endV d | .derive d | .release d | .pin d | .unpin d => [d]
  | .split d rs => d :: rs.flatten
  | .transfer s d => [s, d]
  | .depend d x | .install x d => [d, x]

namespace Decls

variable (Γ : Decls) (P : Skel)

/-- The position of the operation of a node, with the operands that must designate a role. -/
def asks (n : Node) : Option (Nat × List Opd) := match n.cur with
  | .run i => match P.sub i with
    | some (.op h _ _ _) => some (i, h.operands ++ Γ.route i)
    | _ => none
  | .opening i => ((P.declAt i).bind (·.unit)).map fun u => (i, [u.prov, u.owner])
  | _ => none

/-- An operand designates a stored alias: its exercise needs a declared route to its holder (B3.2.2). -/
def Stored (s : Sym) (o : Opd) : Prop :=
  ((s.desig o).bind fun t => pick s.rights t.1).any (fun y => y.hold.isSome && y.org.isSome) = true

instance (s : Sym) (o : Opd) : Decidable (Stored s o) := by unfold Stored; infer_instance

/-- An O4 at the position `i` carries an open occurrence onto a unit whose occurrence is open (B3.5.5, step 1). -/
def Collides (n : Node) (s : Sym) (i : Nat) : Prop := n.cur = .run i ∧ match P.sub i with
  | some (.op (.transfer o d) _ _ _) => match s.desig o, s.desig d with
    | some (_, p), some (_, q) => ∃ u ∈ s.occ, Γ.Part P u.1 p ∧
        ∃ u' ∈ Γ.carried P p q u.1, (pick s.occ u').isSome
    | _, _ => False
  | _ => False

instance (n : Node) (s : Sym) (i : Nat) : Decidable (Γ.Collides P n s i) := by
  unfold Collides
  have : Decidable (match P.sub i with
    | some (.op (.transfer o d) _ _ _) => match s.desig o, s.desig d with
      | some (_, p), some (_, q) => ∃ u ∈ s.occ, Γ.Part P u.1 p ∧ ∃ u' ∈ Γ.carried P p q u.1, (pick s.occ u').isSome
      | _, _ => False
    | _ => False) := by
    split
    · split <;> infer_instance
    · infer_instance
  infer_instance

/-- An authority is open in two states with two descriptions: two origins, two holders or two routes (B3.2.1, B3.2.3). -/
def Forked (s s' : Sym) (a : Ref) : Prop :=
  s.Open (.aut a) ∧ s'.Open (.aut a) ∧ pick s.rights a ≠ pick s'.rights a

instance (s s' : Sym) (a : Ref) : Decidable (Forked s s' a) := by unfold Forked; infer_instance

/-- The virtual edge that enters the plan: every open role of the entry starts its first segment there (B3.5.5, step 1). -/
def entryLink : Link Spot Role :=
  { dst := Γ.init P, map := [], new := Γ.entry.canon.roles.filter fun r => decide (Γ.entry.canon.Open r) }

/-- The edges of the flow with the demands before them, that of the entry first: `none`, or its source and its issue. -/
def Edge (e : Option (Spot × (Issue × Node))) : Prop := match e with
  | none => True
  | some (v, e) => Γ.Reached P v ∧ e ∈ P.succ v.1

/-- The link of an edge. -/
def linkOf : Option (Spot × (Issue × Node)) → Link Spot Role
  | none => Γ.entryLink P
  | some (v, e) => Γ.link P v e

/-- The demands before an edge. -/
def NeededBefore : Option (Spot × (Issue × Node)) → Role → Prop
  | none, _ => False
  | some (v, _), r => Γ.Needed P v r

/-- The boundary of an edge. -/
def boundary : Option (Spot × (Issue × Node)) → Option Slot
  | none => some .entry
  | some (v, e) => pointOf P v.1 e.1

/-- The node after an edge. -/
def nodeOf : Option (Spot × (Issue × Node)) → Node
  | none => P.first
  | some (_, e) => e.2

/-- The end of the role `r` is requested at an edge (B3.5.5). -/
def Ends (e : Option (Spot × (Issue × Node))) (r : Role) : Prop :=
  Asked Γ P (Γ.NeededBefore P e) (Γ.Needed P (Γ.linkOf P e).dst) (Γ.linkOf P e) r

/-- The precedence between the ends of an edge (B3.5.6). -/
def Precedes (e : Option (Spot × (Issue × Node))) (a b : Role) : Prop :=
  Ahead Γ P (Γ.linkOf P e).dst.2 (Γ.Arisen P (Γ.linkOf P e).dst) a b

/-- The order of the requests of an edge (B3.5.5, step 5; B3.5.6). -/
def Orders (e : Option (Spot × (Issue × Node))) (q : List Role) : Prop :=
  ∃ c, (∀ r, r ∈ c ↔ Γ.Ends P e r) ∧ c.Nodup ∧ Queue (Γ.Precedes P e) (Γ.linkOf P e).dst.2.later c q

/-- The ends `es` are, at each edge of the boundary `p`, those of its requests in their order (B3.5.2, B3.5.5). -/
def Serves (p : Slot) (es : List EndOp) : Prop :=
  ∀ e, Γ.Edge P e → Decls.boundary P e = some p → ∃ q, Γ.Orders P e q ∧ (Γ.linkOf P e).dst.2.Names es q

/-- A role of an earlier execution of its site is open, and it is required, or its last segment ends, at an edge (B3.2.1):
one role would have two instances. -/
def Doubled (e : Option (Spot × (Issue × Node))) (r : Role) : Prop :=
  r.old = true ∧ (Γ.linkOf P e).dst.2.Open r ∧ (Γ.Needed P (Γ.linkOf P e).dst r ∨ Γ.Ends P e r)

/-- The formation errors of a plan (B3.5.2, B3.5.5, B3.5.6, B3.5.7), and what puts it outside the represented plans. -/
def Faulty : Cause → Prop
  | .calls i => P.sub i = some .call
  | .prepared => ¬ P.Base
  | .unsupported i => ∃ v, Γ.Reached P v ∧ v.1.cur = .run i ∧ ∃ x p q, P.sub i = some (.op .other x p q)
  | .unresolved i => ∃ v, Γ.Reached P v ∧ ∃ os, Γ.asks P v.1 = some (i, os) ∧ ∃ o ∈ os, v.2.desig o = none
  | .ambiguous i => ∃ v v', Γ.Reached P v ∧ Γ.Reached P v' ∧ v.1 = v'.1 ∧ ∃ os, Γ.asks P v.1 = some (i, os) ∧
      ∃ o ∈ os, v.2.desig o ≠ v'.2.desig o
  | .role a => ∃ v v', Γ.Reached P v ∧ Γ.Reached P v' ∧ v.1 = v'.1 ∧ Γ.Needed P v (.aut a) ∧ Forked v.2 v'.2 a
  | .collision i => ∃ v, Γ.Reached P v ∧ Γ.Collides P v.1 v.2 i
  | .conditional p => (∀ e, Γ.Edge P e → Decls.boundary P e = some p → ∃ q es, Γ.Orders P e q ∧
      (Γ.linkOf P e).dst.2.Names es q) ∧ ¬ ∃ es, Γ.Serves P p es
  | .repeats i => ∃ v, Γ.Reached P v ∧ v.1.cur = .run i ∧ P.Repeats v.1
  | .multiple r => ∃ e, Γ.Edge P e ∧ Γ.Doubled P e r
  | .route i => ∃ v, Γ.Reached P v ∧ ∃ os, Γ.asks P v.1 = some (i, os) ∧ Γ.route i = [] ∧ ∃ o ∈ os, Stored v.2 o
  | .cyclic n => ∃ e, Γ.Edge P e ∧ Decls.nodeOf P e = n ∧ Cyclic (Γ.Precedes P e) (Γ.Ends P e)
  | .unnamed r => ∃ e, Γ.Edge P e ∧ Γ.Ends P e r ∧ (Γ.linkOf P e).dst.2.operands r = []
  | .nowhere n => ∃ e, Γ.Edge P e ∧ Decls.nodeOf P e = n ∧ Decls.boundary P e = none ∧ ∃ r, Γ.Ends P e r

/-- The ends that the frontiers put at the boundaries of a plan (B3.5.5): those of the edges of a boundary, with the first
operands that serve all of them, and nothing elsewhere. -/
structure Places (ins : Slot → List EndOp) : Prop where
  edge : ∀ p, Γ.Serves P p (ins p)
  first : ∀ p es, (∃ e, Γ.Edge P e ∧ Decls.boundary P e = some p) → Γ.Serves P p es →
    ∀ t ∈ (ins p).zip es, t.2.opd.lt (Γ.mentions P) t.1.opd = false
  only : ∀ p, ins p ≠ [] → ∃ e, Γ.Edge P e ∧ Decls.boundary P e = some p

end Decls

/-! ## Insertion -/

section
variable {Θ : Contracts} {X : Type}

/-- The individual ends `es`, in their order, none being the completed plan. -/
def finsOf : List EndOp → Plan Θ X
  | [] => .skip
  | [e] => .op (.fin e) none .skip .skip
  | e :: es => .seq (.op (.fin e) none .skip .skip) (finsOf es)

/-- The plan `p` after the ends `es`. -/
def before (es : List EndOp) (p : Plan Θ X) : Plan Θ X := if es = [] then p else .seq (finsOf es) p

/-- A label above the targets of a plan. -/
def Skel.fresh : Skel → Nat
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => max p.fresh q.fresh
  | .loop p | .scope _ p | .register _ p => p.fresh
  | .block ℓ _ p => max (ℓ + 1) p.fresh
  | .exit w _ => w.target + 1
  | .skip | .trap | .intro _ _ | .call => 0

/-- The edges that can close an activation of a plan: the normal end, and the transfers. -/
def Skel.ways : Skel → List (Option Way)
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => p.ways ++ q.ways
  | .loop p | .scope _ p | .register _ p | .block _ _ p => p.ways
  | .exit w _ => [some w]
  | .skip | .trap | .intro _ _ | .call => []

/-- The boundaries of the body of an action at the position `i`, for the closing edge `v`: those of the bodies registered
inside belong to other closings. -/
def Skel.points (ws : List (Option Way)) (v : Option (Option Way)) : Nat → Skel → List Slot
  | i, .op _ _ p q => .after i false v :: .after i true v :: (points ws v (i + 1) p ++ points ws v (i + 1 + p.size) q)
  | i, .seq p q | i, .edge _ p q => points ws v (i + 1) p ++ points ws v (i + 1 + p.size) q
  | i, .cond p q => .branch i true v :: .branch i false v :: (points ws v (i + 1) p ++ points ws v (i + 1 + p.size) q)
  | i, .loop p | i, .block _ _ p => points ws v (i + 1) p
  | i, .scope _ p => .body i v :: (ws.map fun w => .freed i w v) ++ points ws v (i + 1) p
  | _, .register _ _ | _, .skip | _, .exit _ _ | _, .trap | _, .intro _ _ | _, .call => []

/-- The body of an action with the ends of each closing edge (B3.5.5, B5.6.2): one alternative for each edge of `ws`. -/
def choose (f : Option Way → Plan Θ X) (p : Plan Θ X) : List (Option Way) → Plan Θ X
  | [] => p
  | w :: ws => .edge w (f w) (choose f p ws)

/-- The plan with the ends `ins` at its boundaries (B3.5.5), `i` being its position, `v` the edge of the closing that runs it,
`ws` the edges that can close an activation, and `ℓ` a label above its targets. The ends after the normal issue of a CAS are
kept apart from its failure branch by a block of their own; those after an O13 are the first of the closing of a region
around the scope. -/
def Plan.weave (ins : Slot → List EndOp) (ws : List (Option Way)) (ℓ : Nat) :
    Option (Option Way) → Nat → Plan Θ X → Plan Θ X
  | v, i, .op h x p q =>
      let p' := before (ins (.after i true v)) (p.weave ins ws ℓ v (i + 1))
      let q' := q.weave ins ws ℓ v (i + 1 + p.skel.size)
      let es := ins (.after i false v)
      if es = [] then .op h x p' q' else match h.skel with
        | .cas _ => .block (ℓ + i) none (.seq (.op h x (.seq p' (.exit ⟨ℓ + i, .ordinary, 0⟩ none)) q') (finsOf es))
        | _ => .seq (.op h x p' q') (finsOf es)
  | v, i, .seq p q => .seq (p.weave ins ws ℓ v (i + 1)) (q.weave ins ws ℓ v (i + 1 + p.skel.size))
  | v, i, .cond t p q => .cond t (before (ins (.branch i true v)) (p.weave ins ws ℓ v (i + 1)))
      (before (ins (.branch i false v)) (q.weave ins ws ℓ v (i + 1 + p.skel.size)))
  | v, i, .loop p => .loop (p.weave ins ws ℓ v (i + 1))
  | v, i, .block ℓ' x p => .block ℓ' x (p.weave ins ws ℓ v (i + 1))
  | v, i, .scope d p =>
      let p' : Plan Θ X := .scope d (before (ins (.body i v)) (p.weave ins ws ℓ v (i + 1)))
      let es := ws.flatMap fun w => (ins (.freed i w v)).map fun e => ((w, Pos.start), e)
      if es = [] then p' else .scope { id := d.id, region := true, ends := es } p'
  | _, i, .register a p => .register a (choose (fun w => before (ins (.body i (some w)))
      (p.weave ins ws ℓ (some w) (i + 1))) p (ws.filter fun w => decide (ins (.body i (some w)) ≠ []) ||
        (p.skel.points ws (some w) (i + 1)).any fun q => decide (ins q ≠ [])))
  | _, _, p => p

/-- The edges that can close an activation, each once. -/
def Skel.closings (P : Skel) : List (Option Way) := (none :: P.ways).foldl (fun l w => if w ∈ l then l else l ++ [w]) []

/-- The plan with the ends `ins` at its boundaries, that of the entry included. -/
def Plan.insert (ins : Slot → List EndOp) (p : Plan Θ X) : Plan Θ X :=
  before (ins .entry) (p.weave ins p.skel.closings p.skel.fresh none 0)

/-- One inserted end. -/
def Plan.isFin : Plan Θ X → Bool
  | .op (.fin _) none .skip .skip => true
  | _ => false

/-- The plan is a list of inserted ends. -/
def Plan.isFins : Plan Θ X → Bool
  | .seq p q => p.isFin && q.isFins
  | p => p.isFin

def SHead.isCas : SHead → Bool
  | .cas _ => true
  | _ => false

/-- The plan without the inserted ends (B3.1.1): the inverse of `Plan.insert` on base plans. -/
def Plan.erase : Plan Θ X → Plan Θ X
  | .op h x p q => .op h x p.erase q.erase
  | .seq p q => if p.isFins then q.erase else if q.isFins then p.erase else .seq p.erase q.erase
  | .cond t p q => .cond t p.erase q.erase
  | .loop p => .loop p.erase
  | .block ℓ x (.seq (.op h y (.seq p e) q) r) =>
      if h.skel.isCas && r.isFins then .op h y p.erase q.erase else .block ℓ x (Plan.erase (.seq (.op h y (.seq p e) q) r))
  | .block ℓ x p => .block ℓ x p.erase
  | .scope d p => if d.ends = [] then .scope d p.erase else p.erase
  | .register a p => .register a p.erase
  | .edge _ _ q => q.erase
  | p => p

/-- `Designate` as a relation (B3.1.1): `d` is the plan designated by the declarations `Γ` for the base plan `b`. There is no
formation error, and `d` is `b` with, at each boundary, the ends of its frontier in the order of their cohort. -/
def Designated (Γ : Decls) (b d : Plan Θ X) : Prop :=
  (∀ c, ¬ Γ.Faulty b.skel c) ∧ ∃ ins, Γ.Places b.skel ins ∧ d = b.insert ins

/-! ## The computation -/

/-- The order of a cohort: the last request in the canonical order without pending predecessor, at each step. -/
def lineup (before : Role → Role → Bool) (later : Role → Role → Bool) : Nat → List Role → Option (List Role)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, l =>
    let free := l.filter fun r => decide (Free (fun a b => before a b = true) l r)
    match free.find? fun r => free.all fun r' => !later r' r with
    | some r => (lineup before later n (l.filter fun r' => decide (r' ≠ r))).map (r :: ·)
    | none => none

variable (Γ : Decls) (P : Skel)

/-- An edge of the explored flow: its source, if any, its link, its boundary, and the rows of its two ends. -/
structure Arc where
  from? : Option (Spot × (Issue × Node))
  before : List Role
  after : List Role × List (Role × Role)

/-- The requests of an explored edge. -/
def Arc.cohort (e : Arc) : List Role :=
  let l := Γ.linkOf P e.from?
  let due := l.dst.2.roles.filter fun r => decide (Lapses Γ P (· ∈ e.before) (· ∈ e.after.1) l r)
  addAll (due.filter fun r => due.all fun u => match u with
    | .val u => !decide (Γ.Inside P l.dst.2 u r)
    | .aut _ => true) []

/-- What a role requires directly. -/
def pulls (s : Sym) (ars : List (Role × Role)) (r : Role) : List Role :=
  ((Γ.sups P s).filter fun p => decide (p.1 = r)).map (·.2) ++
    ((Γ.bars P s).filter fun p => decide (p.1 = r ∧ p ∈ ars)).map (·.2)

/-- The precedence at an explored edge, `need` being the roles that each request requires. -/
def Arc.before? (e : Arc) (need : Role → List Role) (a b : Role) : Bool :=
  let s := (Γ.linkOf P e.from?).dst.2
  let xs := Γ.reach P s a
  let ys := Γ.reach P s b
  (need a).any (fun y => decide (y ∈ ys)) ||
  xs.any fun x => ys.any fun y => decide ((x, y) ∈ Γ.bars P s ∧ (x, y) ∈ e.after.2) || match x, y with
    | .aut c, .aut o => decide (s.Descends c o) || decide (((c.site, c.ix), (o.site, o.ix)) ∈ Γ.before)
    | .val u, .aut o => s.deps.any fun q => decide (Γ.Part P q.1 u ∧ q.2 = o)
    | _, _ => false

/-- The roles that each request of a list requires. -/
def Arc.needs (e : Arc) (n : Nat) : List Role → Option (List (Role × List Role))
  | [] => some []
  | r :: l => (explore (pulls Γ P (Γ.linkOf P e.from?).dst.2 e.after.2) n []
      (Γ.reach P (Γ.linkOf P e.from?).dst.2 r)).bind fun c => (needs e n l).map ((r, c) :: ·)

/-- The ends of an explored edge: none when the cohort has a cycle. -/
def Arc.queue (e : Arc) (n : Nat) : Option (Option (List Role)) :=
  let c := e.cohort Γ P
  (e.needs Γ P n c).map fun t =>
    lineup (e.before? Γ P fun r => (pick t r).getD []) (Γ.linkOf P e.from?).dst.2.later c.length c

/-- The explored flow with its solution. -/
structure Explored where
  spots : List Spot
  table : Tbl Role

/-- The row of a vertex of the flow, in the list of the vertices. -/
def rowAt (vs : List Spot) (v : Spot) : Row Role where
  need := Γ.uses P v.1 v.2 ++ Γ.persist P v.2
  sup := Γ.sups P v.2
  bars := Γ.bars P v.2
  links := (P.succ v.1).map fun e => let l := Γ.link P v e; ⟨vs.idxOf l.dst, l.map, l.new⟩

/-- The exploration of the flow and the least solution of its demands. -/
def exploreFlow (n : Nat) : Option Explored :=
  (explore (Γ.next P) n [] [Γ.init P]).bind fun vs => (solve (vs.map (rowAt Γ P vs)) n).map (⟨vs, ·⟩)

/-- The entry of a vertex in the solution. -/
def Explored.at' (F : Explored) (v : Spot) : List Role × List (Role × Role) := entryOf F.table (F.spots.idxOf v)

/-- The edges of the explored flow, that of the entry first. -/
def Explored.steps (F : Explored) : List Arc :=
  ⟨none, [], F.at' (Γ.init P)⟩ :: F.spots.flatMap fun v => (P.succ v.1).map fun e =>
    ⟨some (v, e), (F.at' v).1, F.at' (Γ.link P v e).dst⟩

/-- The formation errors read at the vertices of the explored flow. -/
def Explored.faults (F : Explored) : List Cause :=
  F.spots.flatMap (fun v =>
    (match v.1.cur with
      | .run i =>
        (match P.sub i with
          | some (.op .other _ _ _) => [.unsupported i]
          | some (.register _ _) => if P.onLex (Skel.enlist i) v.1.kont = none then [.repeats i] else []
          | _ => []) ++ if Γ.Collides P v.1 v.2 i then [.collision i] else []
      | _ => []) ++
    (match Γ.asks P v.1 with
      | some (i, os) =>
        (if ∃ o ∈ os, v.2.desig o = none then [.unresolved i] else []) ++
        (if Γ.route i = [] ∧ ∃ o ∈ os, Decls.Stored v.2 o then [.route i] else []) ++
        (if ∃ v' ∈ F.spots, v.1 = v'.1 ∧ ∃ o ∈ os, v.2.desig o ≠ v'.2.desig o then [.ambiguous i] else [])
      | none => []))

/-- The required authorities with two descriptions at one node of the explored flow. -/
def Explored.forks (F : Explored) : List Cause :=
  F.spots.flatMap fun v => (F.at' v).1.filterMap fun r => match r with
    | .aut a => if ∃ v' ∈ F.spots, v.1 = v'.1 ∧ Decls.Forked v.2 v'.2 a then some (.role a) else none
    | .val _ => none

/-- The formation errors read at an explored edge, `q` being its order. -/
def Arc.faults (e : Arc) (q : Option (List Role)) : List Cause :=
  let s := (Γ.linkOf P e.from?).dst.2
  let c := e.cohort Γ P
  (s.roles.filterMap fun r => if r.old = true ∧ s.Open r ∧ (r ∈ e.after.1 ∨ r ∈ c) then some (.multiple r) else none) ++
  (if q = none then [.cyclic (Decls.nodeOf P e.from?)] else []) ++
  (c.filterMap fun r => if s.operands r = [] then some (.unnamed r) else none) ++
  if Decls.boundary P e.from? = none ∧ c ≠ [] then [.nowhere (Decls.nodeOf P e.from?)] else []

/-- The explored edges with their orders. -/
def orders (n : Nat) : List Arc → Option (List (Arc × Option (List Role)))
  | [] => some []
  | e :: l => (e.queue Γ P n).bind fun q => (orders n l).map ((e, q) :: ·)

/-- The first of the operands `os` that satisfies `q`, in the order of the names `N`. -/
def firstOpd (N : List Nat) (q : Opd → Bool) (os : List Opd) : Option Opd :=
  let l := os.filter q
  l.find? fun o => l.all fun o' => !o'.lt N o

/-- The first ends that serve the requests `q` in the state `s` and the other lists of requests, each with the state of its
edge (B3.5.2). -/
def serveFrom (N : List Nat) (s : Sym) : List Role → List (Sym × List Role) → Option (List EndOp)
  | [], ts => if ts.all (·.2.isEmpty) then some [] else none
  | r :: q, ts =>
      (firstOpd N (fun o => ts.all fun t => t.2.head?.any fun r' => decide (r'.endBy o = r.endBy o ∧ o ∈ t.1.operands r'))
        (s.operands r)).bind fun o => (serveFrom N s q (ts.map fun t => (t.1, t.2.tail))).map (r.endBy o :: ·)

def serve (N : List Nat) : List (Sym × List Role) → Option (List EndOp)
  | [] => some []
  | (s, q) :: ts => serveFrom N s q ts

/-- The ends at a boundary, from the ordered edges. -/
def placed (l : List (Arc × Option (List Role))) (p : Slot) : Option (List EndOp) :=
  serve (Γ.mentions P) ((l.filter fun t => decide (Decls.boundary P t.1.from? = some p)).map fun t =>
    ((Γ.linkOf P t.1.from?).dst.2, t.2.getD []))

/-- The boundaries of the explored edges, each once. -/
def slots (l : List (Arc × Option (List Role))) : List Slot :=
  (l.filterMap fun t => Decls.boundary P t.1.from?).foldl (fun q p => if p ∈ q then q else q ++ [p]) []

/-- The formation errors of an explored flow with its ordered edges: at the vertices, at the edges, at the joins and at the
boundaries. -/
def causes (F : Explored) (l : List (Arc × Option (List Role))) : List Cause :=
  F.faults Γ P ++ l.flatMap (fun t => t.1.faults Γ P t.2) ++ F.forks ++
    (slots P l).filterMap fun p => if placed Γ P l p = none then some (.conditional p) else none

/-- The boundaries that have ends, with them. -/
def table (l : List (Arc × Option (List Role))) : List (Slot × List EndOp) :=
  (slots P l).filterMap fun p => match placed Γ P l p with
    | some (e :: es) => some (p, e :: es)
    | _ => none

/-- The placement of the individual ends in a skeleton: the boundaries with their ends, or a formation error; no result when
the fuel runs out. It reads no contract (B3.1.1). A call is reported before anything else, wherever it is in the plan (B3.6.3). -/
def placement (n : Nat) : Option (Except Cause (List (Slot × List EndOp))) :=
  match P.called with
  | some i => some (.error (.calls i))
  | none =>
    if P.Base then
      (exploreFlow Γ P n).bind fun F => (orders Γ P n (F.steps Γ P)).map fun l => match causes Γ P F l with
        | c :: _ => .error c
        | [] => .ok (table Γ P l)
    else some (.error .prepared)

/-- The ends of a table at a boundary. -/
def endsIn (t : List (Slot × List EndOp)) (p : Slot) : List EndOp := (pick t p).getD []

/-- `Designate` (B3.1.1): the designated plan, or a formation error; no result when the fuel runs out. -/
def designate (n : Nat) (b : Plan Θ X) : Option (Except Cause (Plan Θ X)) :=
  (placement Γ b.skel n).map fun r => r.map fun t => b.insert (endsIn t)

end

end Ern.ControlFlow
