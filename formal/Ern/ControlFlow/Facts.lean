import Ern.ControlFlow.Demand

/-!
# Finite facts, proof queries and announced effects (B3.6.1–B3.6.4)

* `Atom`: the atoms of the finite domain (B3.6.1), on the structural roles of one plan;
* `Query`, `Query.may`: the fixed queries on these atoms and their evaluation with the three-valued truth tables
  (B3.6.2). A state gives to each atom the set of its possible truths;
* `Rules`: what the judgment reads of the contracts (B3.6.1; B3.7.3), apart from the structural declarations of the
  designation;
* the queries: origin chains, effective rights, exercise by the designated route, anchors, ended roles;
* `Eff`: the announced effect of an edge (B3.6.3), given by the facts that it keeps and those that it establishes;
* `Clause`: the obligations of a point, each a query that must be guaranteed.

A fact on an authority that is not active, or on a place that is not usable, is false: so is every fact on an absent role
(B3.2.1).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Facts -/

/-- The atoms (B3.6.1). A name has components: 0 for a designation, `j + 1` for the designation `j` of an O2.

* `bound`, `right`, `place`, `fits`, `owing`, `oblig`: a name has a value; its component designates this authority, or this
  place; it holds contents valid for these types; it holds one content, which has a termination duty in this type; it holds
  the pinning obligation of this site;
* `act`, `excl`, `framed`, `held`, `via`, `org`, `foot`: an authority is active; its mode is `Modify`; it is held by the
  current frame, or by this place, whose recorded provider is this one (B3.2.3); its origin; a leaf of its footprint;
* `live`, `ini`: a place is usable; the initialization state of a leaf;
* `own`, `dep`, `pinned`, `due`: the owner of the unit of a site; a dependency of a place; the active obligation of a
  pinning site on a place; an outstanding termination duty of the content of a leaf (B3.7.3);
* `caller`: the current frame has a surviving caller. -/
inductive Atom where
  | bound (k : NKey)
  | right (k : NKey) (j : Nat) (a : Ref)
  | place (k : NKey) (j : Nat) (p : Ref)
  | fits (k : NKey) (ts : List Nat)
  | owing (k : NKey) (t : Nat)
  | oblig (k : NKey) (i : Nat)
  | act (a : Ref)
  | excl (a : Ref)
  | framed (a : Ref)
  | held (a h : Ref)
  | via (a b : Ref)
  | org (a o : Ref)
  | foot (a l : Ref)
  | live (p : Ref)
  | ini (l : Ref) (s : InitSt)
  | own (i : Nat) (h : Ref)
  | dep (q a : Ref)
  | pinned (i : Nat) (p : Ref)
  | due (l : Ref)
  | caller
deriving DecidableEq, Repr

/-- The authorities that an atom names. -/
def Atom.auts : Atom → List Ref
  | .right _ _ a | .act a | .excl a | .framed a | .held a _ | .foot a _ | .dep _ a => [a]
  | .via a b | .org a b => [a, b]
  | _ => []

/-- The key of a fact on a name. -/
def Atom.key : Atom → Option NKey
  | .bound k | .right k _ _ | .place k _ _ | .fits k _ | .owing k _ | .oblig k _ => some k
  | _ => none

/-! ## Queries -/

/-- The queries (B3.6.2): formulas on the atoms. `any` is an unknown truth. The second part of a connective is delayed: it is
built only when the first one does not decide. -/
inductive Query where
  | tt
  | ff
  | any
  | fact (f : Atom)
  | not (φ : Query)
  | con (φ : Query) (ψ : Unit → Query)
  | dis (φ : Query) (ψ : Unit → Query)

/-- The conjunction and the disjunction. -/
@[macro_inline] def Query.and (φ ψ : Query) : Query := .con φ fun _ => ψ
@[macro_inline] def Query.or (φ ψ : Query) : Query := .dis φ fun _ => ψ

/-- A state of the analysis (B3.6.1): the possible truths of each atom. `Unreachable` gives none to any atom. -/
abbrev AState := Atom → Bool → Prop

/-- The possible truths of a query (B3.6.2): the three-valued truth tables, read on possibility sets. -/
def Query.may (S : AState) : Query → Bool → Prop
  | .tt, b => b = true
  | .ff, b => b = false
  | .any, _ => True
  | .fact f, b => S f b
  | .not φ, b => φ.may S !b
  | .con φ ψ, true => φ.may S true ∧ (ψ ()).may S true
  | .con φ ψ, false => φ.may S false ∨ (ψ ()).may S false
  | .dis φ ψ, true => φ.may S true ∨ (ψ ()).may S true
  | .dis φ ψ, false => φ.may S false ∧ (ψ ()).may S false

/-- A query is guaranteed when its falsity is not possible (B3.6.2). -/
def Query.Must (S : AState) (φ : Query) : Prop := ¬ φ.may S false

/-- The finite quantifications. -/
def Query.all {α : Type} : List α → (α → Query) → Query
  | [], _ => .tt
  | a :: l, f => .and (f a) (all l f)
def Query.ex {α : Type} : List α → (α → Query) → Query
  | [], _ => .ff
  | a :: l, f => .or (f a) (ex l f)

/-- An implication. -/
@[macro_inline] def Query.imp (φ ψ : Query) : Query := .or (.not φ) ψ

/-- A static condition. -/
def Query.when (p : Prop) [Decidable p] : Query := if p then .tt else .ff

/-- The query where the atoms are replaced by queries: a query on the state after an effect (B3.6.3). -/
def Query.subst (σ : Atom → Query) : Query → Query
  | .fact f => σ f
  | .not φ => .not (φ.subst σ)
  | .con φ ψ => .con (φ.subst σ) fun _ => (ψ ()).subst σ
  | .dis φ ψ => .dis (φ.subst σ) fun _ => (ψ ()).subst σ
  | .tt => .tt
  | .ff => .ff
  | .any => .any

/-! ## The contracts read by the judgment -/

/-- What the judgment reads of the contracts (B3.6.1): the data by kind of leaf, and by position of the plan. It is not read
by the designation (B3.1.1). A datum that is not declared refuses: an unknown proof is a refusal (B3.6.3).

* `ty`, `atomic`, `fixed`: the declared type of a kind of leaf, its class, and its static pinning;
* `shared`, `sized`: a leaf of the kind is `SharedMutable`, and its atomic unit has a physical size (S1 §68.1; S2 C37.3, C38);
* `valid`, `owes`, `mayOwe`, `stores`, `quiet`: a value belongs to a type; its content has a termination duty; some content of
  the type may have one; the type admits the passive representation of an authority, which has no duty;
* `outer`: a place of the entry that belongs to a frame below that of the entry;
* `rights`: the number of authorities known at the entry, that of the names, the roots and the origins included;
* `entry`: the facts at the entry, the others being false;
* `cap`: the capacity of the provider (B2.1.4); `freeable`: its units can be released by their roots (S1 §70.2);
* `route`: the designated providers of the operation of a position (B3.2.2);
* `domain`: the contract of a local or Atomic operation of this position is established for scalar arguments of the types `args` (B1.4.6);
  `out`: the types of its result; `truth`: the type of the scalar that a condition tests;
* `real`: the O5 of this position is a real dependency (S1 §64.2); `ended`: the obligation of this pinning site is ended
  (S1 §75);
* `settles`: what the operation of this position does, on its normal issue, of the termination duty of a content that it
  overwrites: it discharges it, or it keeps it due (B3.7.3). -/
structure Rules where
  ty : Nat → Nat := id
  atomic : Nat → Bool
  fixed : Nat → Bool := fun _ => true
  shared : Nat → Bool := fun _ => false
  sized : Nat → Bool := fun _ => false
  valid : Nat → Nat → Bool := fun _ _ => false
  owes : Nat → Nat → Bool := fun _ _ => true
  mayOwe : Nat → Bool := fun _ => true
  stores : Nat → Bool := fun _ => false
  quiet : Nat → Bool := fun _ => false
  outer : Ref → Bool := fun _ => true
  rights : Nat := 0
  entry : List Atom := []
  cap : Nat := 0
  freeable : Bool := false
  route : Nat → List Opd := fun _ => []
  domain : Nat → Bool := fun _ => false
  out : Nat → List Nat := fun _ => []
  args : Nat → List Nat := fun _ => []
  truth : Nat → Nat := fun _ => 0
  real : Nat → Bool := fun _ => false
  ended : Nat → Bool := fun _ => false
  settles : Nat → Option Bool := fun _ => none

/-! ## Roles -/

section
variable (Γ : Decls) (P : Skel) (G : Rules)

/-- The number of authorities that the position `i` creates, or names as the common positions of its join (B3.2.1). -/
def madeAt (i : Nat) : Nat := match P.sub i with
  | some (.op (.derive _) _ _ _) => 1
  | some (.op (.split _ rs) _ _ _) => rs.length
  | some (.block _ _ _) | some (.loop _) => (Γ.common i).length
  | _ => ((P.declAt i).bind (·.unit)).elim 0 fun u => (Decls.rootsOf u.shape).length

/-- The authorities of the site `s`. -/
def rightsOf (s : Nat) : List Ref := match s with
  | 0 => (List.range G.rights).map (⟨0, ·, false⟩)
  | i + 1 => (List.range (madeAt Γ P i)).map (⟨i + 1, ·, false⟩)

/-- The places of the site `s`. -/
def spotsOf (s : Nat) : List Ref := (List.range (Γ.shape P s).length).map (⟨s, ·, false⟩)

def sites : List Nat := List.range (P.size + 1)
def auths : List Ref := (sites P).flatMap (rightsOf Γ P G)
def store : List Ref := (sites P).flatMap (spotsOf Γ P)

/-- The positions that create a unit, and those that pin. -/
def unitSites : List Nat := (List.range P.size).filter fun i => ((P.declAt i).bind (·.unit)).isSome
def pinners : List Nat := (List.range P.size).filter fun i => match P.sub i with
  | some (.op (.pin _) _ _ _) => true
  | _ => false

/-- The kind of a place. -/
def kindOf (p : Ref) : Nat := (((Γ.shape P p.site)[p.ix]?).map (·.2)).getD 0

/-- The types of the leaves of a place. -/
def typesOf (p : Ref) : List Nat := (Γ.leaves P p).map fun l => G.ty (kindOf Γ P l)

/-- The lists of types that the queries name: those of the places and of their leaves, of the results, the arguments and the
tests. -/
def shapes : List (List Nat) :=
  ((store Γ P).map (typesOf Γ P G) ++ (store Γ P).map (fun l => [G.ty (kindOf Γ P l)]) ++
    (List.range P.size).flatMap fun i => match P.sub i with
      | some (.op _ _ _ _) => (if G.out i = [] then [] else [G.out i]) ++ (G.args i).map ([·])
      | some (.cond _ _) => [[G.truth i]]
      | _ => []).foldl (fun l t => if t ∈ l then l else l ++ [t]) []

/-- The number of components of a name. -/
def width : Nat := (List.range P.size).foldl (fun n i => max n (madeAt Γ P i)) 0 + 1

end

/-! ## Derived queries (B3.6.2) -/

section
variable (Γ : Decls) (P : Skel) (G : Rules)

open Query

/-- `p` is in the origin chain of `c` (S1 §43): a path of the relation of origin. -/
def anc : Nat → Ref → Ref → Query
  | 0, _, _ => .ff
  | n + 1, c, p => ex (auths Γ P G) fun o => .and (.fact (.org c o)) (if o = p then .tt else anc n o p)

/-- `p` is in the origin chain of `c`. -/
def desc (c p : Ref) : Query := anc Γ P G (auths Γ P G).length c p

/-- `j` is `a` or an origin of it (S1 §63.4). -/
def chain (a j : Ref) : Query := if j = a then .tt else desc Γ P G a j

/-- An authority that has an origin. -/
def derived (a : Ref) : Query := ex (auths Γ P G) fun o => .fact (.org a o)

/-- The effective right of `a` on the leaf `l` permits the mode `m` (S1 §43): `Modify` without an active descendant that covers
the leaf, `Observe` without one in `Modify`. -/
def allows (m : Mode) (a l : Ref) : Query :=
  .and (.and (.fact (.act a)) (.fact (.foot a l))) <| .and (match m with | .modify => .fact (.excl a) | .observe => .tt) <|
    all (auths Γ P G) fun c => .not (.and (.fact (.foot c l)) (.and (match m with
      | .modify => .tt
      | .observe => .fact (.excl c)) (desc Γ P G c a)))

/-- `ExercisableAt` by the designated route (B3.2.2, B3.6.2; S1 §43): `R a b` tells that `b` is the designated provider of the
holder of `a`. No other provider is searched. -/
def exer (R : Ref → Ref → Query) (m : Mode) : Nat → Ref → Query
  | 0, _ => .ff
  | n + 1, a => .and (.and (.fact (.act a)) (match m with | .modify => .fact (.excl a) | .observe => .tt)) <|
      .or (.fact (.framed a)) <| ex (store Γ P) fun h => .and (.fact (.held a h)) <|
        ex (auths Γ P G) fun b => .and (R a b) <| .and (exer R m n b) <|
          all (Γ.leaves P h) fun l => allows Γ P G m b l

/-- The authority `a` is exercisable in the mode `m`. -/
def exercise (R : Ref → Ref → Query) (m : Mode) (a : Ref) : Query := exer Γ P G R m ((auths Γ P G).length + 1) a

/-- The authority `a` grounds the right `m` on the place `p` (S1 §43). -/
def grounds (R : Ref → Ref → Query) (m : Mode) (a p : Ref) : Query :=
  .and (exercise Γ P G R m a) (all (Γ.leaves P p) fun l => allows Γ P G m a l)

/-- The unit of the position `i` is owned, transitively, by a place that `sel` selects: a path of the relation of ownership
(S1 §40). -/
def dies (sel : Ref → Bool) : Nat → Nat → Query
  | 0, _ => .ff
  | n + 1, i => ex (store Γ P) fun h => .and (.fact (.own i h)) (if sel h then .tt else match h.site with
      | 0 => .ff
      | j + 1 => dies sel n j)

/-- The place `h` is selected, or belongs to a unit that a selected place owns. -/
def gone (sel : Ref → Bool) (h : Ref) : Query := if sel h then .tt else match h.site with
  | 0 => .ff
  | i + 1 => dies Γ P sel (P.size + 1) i

/-- The place `p` belongs to the current frame (S1 §44): declared for a place of the entry, that of its owner for a unit. -/
def home (p : Ref) : Query := gone Γ P (fun h => decide (h.site = 0) && !G.outer h) p

/-- The holder of an authority belongs to the current frame. -/
def homeR (a : Ref) : Query :=
  .or (.fact (.framed a)) (ex (store Γ P) fun h => .and (.fact (.held a h)) (home Γ P G h))

/-- The frame of the effective anchor of `x` is that of the place `q` or an ancestor (S1 §44): with two frames, a root held by
the current one anchors only its own places. -/
def anchorOK (x q : Ref) : Query :=
  .and (.fact (.act x)) <| all (auths Γ P G) fun r => .imp (.and (chain Γ P G x r) (.and (.not (derived Γ P G r)) (homeR Γ P G r)))
    (home Γ P G q)

/-- The anchors of the places that contain the leaf `l` are active (S1 §44). -/
def valids (l : Ref) : Query :=
  all (Γ.above P l) fun q => all (auths Γ P G) fun x => .imp (.fact (.dep q x)) (.fact (.act x))

/-! ## Ended roles (B3.6.3; S1 §69, §70) -/

/-- What an O12 on `p` selects: its parts. What the O13 of the position `i` selects: its unit. -/
def partsOf (p q : Ref) : Bool := decide (Γ.Part P q p)
def ofUnit (i : Nat) (q : Ref) : Bool := decide (q.site = i + 1)

/-- The authority `a` ends with the selected places: its holder is one of them or dies with them, or, for an O13 (`cover`), it
covers one of their leaves (S1 §69, §70). -/
def lost (cover : Bool) (sel : Ref → Bool) (a : Ref) : Query :=
  .or (ex (store Γ P) fun h => .and (.fact (.held a h)) (gone Γ P sel h)) <|
    if cover then ex (store Γ P) fun l => .and (.fact (.foot a l)) (gone Γ P sel l) else .ff

/-- The usability of `q` ends with the selected places: those of an O13 (`cover`) die, those of an O12 stay usable. -/
def dead (cover : Bool) (sel : Ref → Bool) (q : Ref) : Query :=
  if sel q && !cover then .ff else gone Γ P sel q

/-- What the end of the selected places makes of a fact (B3.6.3): whether it ends it. -/
def hit (cover : Bool) (sel : Ref → Bool) : Atom → Query
  | .act a | .excl a | .framed a | .held a _ | .via a _ | .org a _ | .foot a _ => lost Γ P cover sel a
  | .live q => dead Γ P cover sel q
  | .ini l s => if s = .uninit then dead Γ P cover sel l else gone Γ P sel l
  | .own i _ => dead Γ P cover sel ⟨i + 1, 0, false⟩
  | .dep q _ | .due q => gone Γ P sel q
  | _ => .ff

end

/-! ## Announced effects (B3.6.3) -/

/-- The announced effect of an edge: `keep f` tells whether it keeps the fact `f`, and `gain` lists the facts that it may
establish with their condition, both read before the edge. -/
structure Eff where
  keep : Atom → Query := fun _ => .tt
  gain : List (Atom × Query) := []

/-- The query, before the edge, that gives the truth of `f` after it. -/
def Eff.post (E : Eff) (f : Atom) : Query :=
  .or (.and (.fact f) (E.keep f)) (Query.ex (E.gain.filter fun g => decide (g.1 = f)) (·.2))

/-- Two effects at once, on distinct facts. -/
def Eff.also (E E' : Eff) : Eff := ⟨fun f => .and (E.keep f) (E'.keep f), E.gain ++ E'.gain⟩

/-- An effect, then another one: the conditions of the second are read after the first. -/
def Eff.next (E E' : Eff) : Eff where
  keep f := .and (E.keep f) ((E'.keep f).subst E.post)
  gain := E'.gain.map (fun g => (g.1, g.2.subst E.post)) ++ E.gain.map fun g => (g.1, .and g.2 ((E'.keep g.1).subst E.post))

section
variable {Θ : Contracts} {X : Type} (Γ : Decls) (P : Skel) (G : Rules)

open Query

/-- The key and the component that an operand reads. A literal has a key only if it designates (B2.1.4). -/
def compOf : Opd → Option (NKey × Nat)
  | .lit (.desig a p) => some (nLit a p, 0)
  | .lit _ => none
  | .var x => some (nVar x, 0)
  | .nth x i => some (nVar x, i + 1)

/-- The operand designates the authority `a`, or the place `p`. -/
def onRight (o : Opd) (a : Ref) : Query := (compOf o).elim .ff fun c => .fact (.right c.1 c.2 a)
def onPlace (o : Opd) (p : Ref) : Query := (compOf o).elim .ff fun c => .fact (.place c.1 c.2 p)

/-- The operand holds the obligation of the pinning site `j`. A component of a value holds none: its evaluation is a designation. -/
def onOblig (o : Opd) (j : Nat) : Query := match o with
  | .var x => .fact (.oblig (nVar x) j)
  | _ => .ff

/-- The value belongs to these types. -/
def validAll : List Nat → List Nat → Bool
  | [], [] => true
  | t :: ts, v :: vs => G.valid t v && validAll ts vs
  | _, _ => false

/-- The operand holds contents valid for the types `ts`. -/
def fitsAt (o : Opd) (ts : List Nat) : Query := match o with
  | .lit (.data vs) => Query.when (validAll G ts vs = true)
  | .var x => .fact (.fits (nVar x) ts)
  | _ => .ff

/-- The operand has a value. -/
def boundAt : Opd → Query
  | .lit _ => .tt
  | .var x => .fact (.bound (nVar x))
  | .nth x i => ex (auths Γ P G) fun a => .fact (.right (nVar x) (i + 1) a)

/-- The leaves of the place that the operand designates contain `l`. -/
def covers (o : Opd) (l : Ref) : Query := ex (Γ.above P l) fun p => onPlace o p

/-- The names of the keys that `sel` selects lose their value. -/
def forget (sel : NKey → Bool) : Eff := ⟨fun f => Query.when ((f.key.any sel) = false), []⟩

/-- The types of one leaf. -/
def singles : List Nat := (shapes Γ P G).filterMap fun | [t] => some t | _ => none

/-- A content of the type `t` that is not known may have a termination duty (B3.7.3). -/
def unsure (t : Nat) : Query := if G.mayOwe t then .any else .ff

/-- The operand holds one content, which has a duty in the type `t` (B3.7.3). -/
def owingAt (o : Opd) (t : Nat) : Query := match o with
  | .lit (.data [v]) => Query.when (G.owes t v = true)
  | .var x => .fact (.owing (nVar x) t)
  | _ => .ff

/-- The facts that a name takes from the operand `o`. -/
def fromOpd (k : NKey) (o : Opd) : List (Atom × Query) :=
  (.bound k, boundAt Γ P G o) ::
  (auths Γ P G).map (fun a => (.right k 0 a, onRight o a)) ++ (store Γ P).map (fun p => (.place k 0 p, onPlace o p)) ++
  (match o with
    | .var x => (List.range (width Γ P)).flatMap fun j =>
        (auths Γ P G).map (fun a => (.right k (j + 1) a, .fact (.right (nVar x) (j + 1) a))) ++
        (store Γ P).map (fun p => (.place k (j + 1) p, .fact (.place (nVar x) (j + 1) p)))
    | _ => []) ++
  (shapes Γ P G).map (fun ts => (.fits k ts, fitsAt G o ts)) ++
  (singles Γ P G).map (fun t => (.owing k t, owingAt G o t)) ++
  (match o with
    | .var x => (pinners P).map fun i => (.oblig k i, .fact (.oblig (nVar x) i))
    | _ => [])

/-- The facts that a name takes from the name `k'`. -/
def fromKey (k k' : NKey) : List (Atom × Query) :=
  (.bound k, .fact (.bound k')) ::
  ((List.range (width Γ P + 1)).flatMap fun j =>
    (auths Γ P G).map (fun a => (.right k j a, .fact (.right k' j a))) ++
    (store Γ P).map (fun p => (.place k j p, .fact (.place k' j p)))) ++
  (shapes Γ P G).map (fun ts => (.fits k ts, .fact (.fits k' ts))) ++
  (singles Γ P G).map (fun t => (.owing k t, .fact (.owing k' t))) ++
  (pinners P).map fun i => (.oblig k i, .fact (.oblig k' i))

/-- The value given to a name: none, that of an operand, or that of another name. -/
inductive Origin where
  | none
  | opd (o : Opd)
  | key (k : NKey)

/-- The bindings of a list that hold after all of them: for a key given twice, the last one. -/
def lasts {K A : Type} [DecidableEq K] : List (K × A) → List (K × A)
  | [] => []
  | p :: l => if l.any fun q => decide (q.1 = p.1) then lasts l else p :: lasts l

/-- Bindings done at once; for a key given twice, the last one holds. -/
def rebinds (l : List (NKey × Origin)) : Eff where
  keep := fun f => Query.when ((f.key.any fun k => decide (k ∈ l.map (·.1))) = false)
  gain := (lasts l).flatMap fun p => match p.2 with
    | .none => []
    | .opd o => fromOpd Γ P G p.1 o
    | .key k => fromKey Γ P G p.1 k

/-- The result of an operation goes to its name: the facts `g` for the key of the name, which loses its old value. -/
def giving (x : Option Nat) (g : NKey → List (Atom × Query)) (E : Eff) : Eff := match x with
  | none => E
  | some x => (forget (decide <| · = nVar x)).also { E with gain := g (nVar x) ++ E.gain }

/-- A result of the types `ts`, whose value is not known. -/
def ofTypes (ts : List Nat) (k : NKey) : List (Atom × Query) :=
  (.bound k, .tt) :: (.fits k ts, .tt) :: (singles Γ P G).map fun t => (.owing k t, unsure G t)

/-- The literal `v`. -/
def ofLit (v : LVal) (k : NKey) : List (Atom × Query) :=
  (.bound k, .tt) :: (shapes Γ P G).map (fun ts => (.fits k ts, fitsAt G (.lit v) ts)) ++
    (singles Γ P G).map fun t => (.owing k t, owingAt G (.lit v) t)

/-- The contents of the place of `d`, with their types and the duty of a single one. That of an ordinary leaf is known by its
content (B1.4.6). An observation of an Atomic leaf may give every value of its type (B1.4.6–8, B1.8): its duty is unknown. -/
def ofPlace (d : Opd) (k : NKey) : List (Atom × Query) :=
  (.bound k, .tt) :: (shapes Γ P G).map (fun ts =>
      (.fits k ts, ex (store Γ P) fun p => .and (onPlace d p) (Query.when (typesOf Γ P G p = ts)))) ++
    (singles Γ P G).map fun t => (.owing k t, ex (store Γ P) fun p => .and (onPlace d p)
      (match Γ.leaves P p with
        | [l] => if G.ty (kindOf Γ P l) = t ∧ G.atomic (kindOf Γ P l) = false then .fact (.due l) else unsure G t
        | _ => .ff))

/-- The content of the leaf `l` has a duty after a write of the operand `e` (B3.7.3): that of the operand if it holds one
content, possible for another value of a type that may have one. -/
def dueOf (e : Option Opd) (l : Ref) : Query :=
  let t := G.ty (kindOf Γ P l)
  match e with
  | some (.lit (.data [v])) => Query.when (G.owes t v = true)
  | some (.var x) => .or (.fact (.owing (nVar x) t)) (.and (.not (.fact (.fits (nVar x) [t]))) (unsure G t))
  | _ => unsure G t

/-- The leaves of the place of `o` are established (O10, O11). The duty of a content that is overwritten stays due if `m` says
that the operation keeps it (B3.7.3). -/
def written (o : Opd) (e : Option Opd) (m : Option Bool) : Eff where
  keep := fun f => match f with
    | .ini l s => if s = .init then .tt else .not (covers Γ P o l)
    | .due l => if m = some false then .tt else .not (covers Γ P o l)
    | _ => .tt
  gain := ((store Γ P).filter fun l => (Γ.kids P l).isEmpty).flatMap fun l =>
    [(.ini l .init, .and (.fact (.live l)) (covers Γ P o l)), (.due l, .and (covers Γ P o l) (dueOf Γ P G e l))]

/-- The end of the places that `sel` selects, under the condition `c` for each choice (O12, O13). -/
def ending {α : Type} (l : List α) (c : α → Query) (cover : Bool) (sel : α → Ref → Bool) : Eff where
  keep := fun f => .not (ex l fun p => .and (c p) (hit Γ P cover (sel p) f))
  gain := if cover then [] else ((store Γ P).filter fun l => (Γ.kids P l).isEmpty).map fun q =>
    (.ini q .uninit, .and (.fact (.live q)) (ex l fun p => .and (c p) (Query.when (sel p q = true))))

/-- The new authority `n` (O1, O2): active, held by the current frame, with the origin and the leaves given. -/
def newRight (n : Ref) (m : Mode) (org : Ref → Query) (foot : Ref → Query) : List (Atom × Query) :=
  [(.act n, .tt), (.framed n, .tt)] ++ (if m = .modify then [(.excl n, .tt)] else []) ++
    (auths Γ P G).map (fun o => (.org n o, org o)) ++
    ((store Γ P).filter fun l => (Γ.kids P l).isEmpty).map fun l => (.foot n l, foot l)

/-- The facts on the earlier roles of the site `s` do not hold for its new roles (B3.2.1). -/
def renewed (s : Nat) : Atom → Bool
  | .right _ _ a | .act a | .excl a | .framed a | .foot a _ => decide (a.site = s)
  | .held a h => decide (a.site = s) || decide (h.site = s)
  | .via a b | .org a b => decide (a.site = s) || decide (b.site = s)
  | .place _ _ p | .live p | .ini p _ | .due p => decide (p.site = s)
  | .own i h => decide (i + 1 = s) || decide (h.site = s)
  | .dep q a => decide (q.site = s) || decide (a.site = s)
  | .pinned i p => decide (p.site = s) || decide (i + 1 = s)
  | .oblig _ i => decide (i + 1 = s)
  | _ => false

/-- The facts on the earlier obligation of the pinning site `i` do not hold for its new one (B3.2.1; S1 §74). -/
def repinned (i : Nat) : Atom → Bool
  | .pinned j _ | .oblig _ j => decide (j = i)
  | _ => false

/-- The place where an O4 from `p` to `q` puts what is in `h` (S1 §63.2). -/
def goes (p q h h' : Ref) : Bool := decide (Γ.Part P h p) && decide (Γ.corr P p q h = some h')

/-- The pairs of places. -/
def pairs : List (Ref × Ref) := (store Γ P).flatMap fun p => (store Γ P).map fun q => (p, q)

/-- The announced effect of an O4 from the place of `o` to that of `d` (B3.3.1; S1 §63): the holders, the owners, the
dependencies and the duties go to the corresponding positions, with the designated provider of the destination. -/
def transferring (o d : Opd) : Eff :=
  let on := fun (p q : Ref) => Query.and (onPlace o p) (onPlace d q)
  let out := fun (h : Ref) => ex (Γ.above P h) fun p => onPlace o p
  -- what is in `h` goes to `h'`
  let to := fun (h h' : Ref) => ex (pairs Γ P) fun t => if goes Γ P t.1 t.2 h h' then on t.1 t.2 else .ff
  let leaves := (store Γ P).filter fun l => (Γ.kids P l).isEmpty
  { keep := fun f => match f with
      | .held _ h | .own _ h | .dep h _ | .due h => .not (out h)
      | .via a _ => .not (ex (store Γ P) fun h => .and (.fact (.held a h)) (out h))
      | .ini l s => if s = .init then .not (out l) else .not (.or (out l) (covers Γ P d l))
      | _ => .tt
    gain := (auths Γ P G).flatMap (fun a =>
        (store Γ P).map (fun h' => (.held a h', ex (store Γ P) fun h => .and (.fact (.held a h)) (to h h'))) ++
        (auths Γ P G).map (fun b => (.via a b, .and (onRight d b) (ex (store Γ P) fun h => .and (.fact (.held a h)) (out h)))) ++
        (store Γ P).map fun q' => (.dep q' a, ex (store Γ P) fun q => .and (.fact (.dep q a)) (to q q'))) ++
      (unitSites P).flatMap (fun i => (store Γ P).map fun h' =>
        (.own i h', ex (store Γ P) fun h => .and (.fact (.own i h)) (to h h'))) ++
      leaves.flatMap fun l' => [(.ini l' .init, .and (.fact (.live l')) (covers Γ P d l')),
        (.ini l' .moved, .and (.fact (.live l')) (out l')),
        (.due l', ex leaves fun l => .and (.fact (.due l)) (to l l'))] }

/-- The announced effect of an operation at the position `i`, on its normal edge (B3.6.3). It is computed whether or not the
obligations of the operation are met. -/
def headEff (i : Nat) (h : Head Θ X) (x : Option Nat) : Eff :=
  match h with
  | .value _ v => giving x (ofLit Γ P G v) {}
  | .pure _ _ => giving x (ofTypes Γ P G (G.out i)) {}
  | .readV d => giving x (ofPlace Γ P G d) {}
  | .observe d _ => giving x (ofPlace Γ P G d) {}
  | .write d e => written Γ P G d (some e) (G.settles i)
  | .store d _ e => written Γ P G d (some e) (G.settles i)
  | .rmw d _ _ _ => giving x (ofTypes Γ P G (G.out i)) (written Γ P G d none (G.settles i))
  | .cas d _ _ _ _ n => giving x (ofPlace Γ P G d) (written Γ P G d (some n) (G.settles i))
  | .endV d | .fin (.endV d) => ending Γ P (store Γ P) (onPlace d) false (partsOf Γ P)
  | .release d | .fin (.release d) =>
      { keep := fun f => match f with
          | .act a | .excl a | .framed a | .held a _ | .via a _ | .org a _ | .foot a _ => .not (onRight d a)
          | .dep q a => .not (.and (onRight d a) (.fact (.held a q)))
          | _ => .tt }
  | .derive d m =>
      let n : Ref := ⟨i + 1, 0, false⟩
      (Eff.mk (fun f => Query.when (renewed (i + 1) f = false)) []).also <|
        giving x (fun k => [(.bound k, .tt), (.right k 0 n, .tt)] ++ (store Γ P).map fun p => (.place k 0 p, onPlace d p))
          { gain := newRight Γ P G n m (onRight d) (covers Γ P d) }
  | .split d rs =>
      let n : Nat → Ref := fun j => ⟨i + 1, j, false⟩
      (Eff.mk (fun f => Query.when (renewed (i + 1) f = false)) []).also <|
        giving x (fun k => (.bound k, .tt) :: rs.zipIdx.flatMap fun r => (.right k (r.2 + 1) (n r.2), .tt) ::
            (store Γ P).map fun p => (.place k (r.2 + 1) p, match r.1 with | [o] => onPlace o p | _ => onPlace d p))
          { gain := rs.zipIdx.flatMap fun r => newRight Γ P G (n r.2) .modify (onRight d) fun l => ex r.1 fun o => covers Γ P o l }
  | .transfer o d => transferring Γ P G o d
  | .depend d y => { gain := (store Γ P).flatMap fun q => (auths Γ P G).map fun a => (.dep q a, .and (onPlace d q) (onRight y a)) }
  | .install y d =>
      { keep := fun f => match f with
          | .framed a | .held a _ | .via a _ => .not (onRight y a)
          | .ini l s => if s = .init then .tt else .not (onPlace d l)
          | .due l => if G.settles i = some false then .tt else .not (onPlace d l)
          | _ => .tt
        gain := (auths Γ P G).flatMap (fun a =>
            (store Γ P).flatMap (fun p => [(.held a p, .and (onRight y a) (onPlace d p)), (.dep p a, .and (onRight y a) (onPlace d p))]) ++
            (auths Γ P G).map fun b => (.via a b, .and (onRight y a) (onRight d b))) ++
          (store Γ P).flatMap fun p => [(.ini p .init, .and (.fact (.live p)) (onPlace d p)),
            (.due p, if G.quiet (G.ty (kindOf Γ P p)) then .ff else .and (onPlace d p) (dueOf Γ P G none p))] }
  | .pin d => (Eff.mk (fun f => Query.when (repinned i f = false)) []).also <|
      giving x (fun k => [(.bound k, .tt), (.oblig k i, .tt)] ++ (singles Γ P G).map fun t => (.owing k t, unsure G t)) { gain := (store Γ P).map fun p => (.pinned i p, onPlace d p) }
  | .unpin _ t => { keep := fun f => match f with
      | .pinned j _ => .not (onOblig t j)
      | _ => .tt }
  | .join _ | .follow _ _ | .mutex _ | .ext _ _ => {}

/-- The announced effect of the O14 of the unit `u` of the position `i` (S1 §71). -/
def creating (i : Nat) (u : UnitDecl) : Eff :=
  let s := i + 1
  (Eff.mk (fun f => Query.when (renewed s f = false)) []).also <|
    (rebinds Γ P G (u.parts.map fun p => (nVar p.1, .none))).also
    { gain := (spotsOf Γ P s).flatMap (fun p => [(.live p, .tt), (.ini p .uninit, Query.when ((Γ.kids P p).isEmpty = true))]) ++
        (store Γ P).map (fun h => (.own i h, onPlace u.owner h)) ++
        ((Decls.rootsOf u.shape).zipIdx.flatMap fun r => let n : Ref := ⟨s, r.2, false⟩
          [(.act n, .tt), (.excl n, .tt)] ++ (store Γ P).map (fun h => (.held n h, onPlace u.owner h)) ++
            (auths Γ P G).map (fun b => (.via n b, onRight u.owner b)) ++
            (Γ.leaves P ⟨s, r.1, false⟩).map fun l => (.foot n l, .tt)) ++
        (lasts u.parts).flatMap fun p => [(.bound (nVar p.1), .tt), (.right (nVar p.1) 0 ⟨s, 0, false⟩, .tt),
          (.place (nVar p.1) 0 ⟨s, p.2, false⟩, Query.when (p.2 < u.shape.length))] }

/-- The bindings of an edge without request (B1.2, B2.2.1, B2.7.1, B2.8.1), as `Decls.rebind`. -/
def binding (n : Node) : Eff :=
  match n.cur, n.kont with
  | .leave w, .block i :: _ => match P.sub i with
    | some (.block ℓ (some x) _) => if w.target = ℓ then rebinds Γ P G [(nVar x, .key nPay), (nPay, .none)] else {}
    | some (.block ℓ none _) => if w.target = ℓ then rebinds Γ P G [(nPay, .none)] else {}
    | _ => {}
  | .run i, _ => match P.sub i with
    | some (.exit _ (some o)) => rebinds Γ P G [(nPay, .opd o)]
    | some (.exit _ none) => rebinds Γ P G [(nPay, .none)]
    | some (.intro x o) => rebinds Γ P G [(nVar x, .opd o)]
    | some (.register a _) => rebinds Γ P G (a.prep.map fun p => (nCap i p.1, .opd p.2))
    | _ => {}
  | .close _ A (.act r :: _), _ => match P.sub r with
    | some (.register a _) => rebinds Γ P G (a.prep.map (fun p => (nVar p.1, .key (nCap r p.1))) ++
        [(nKept A.pos, .key nPay), (nPay, .none)])
    | _ => {}
  | .done, .closing _ A _ _ :: _ => rebinds Γ P G [(nPay, .key (nKept A.pos)), (nKept A.pos, .none)]
  | .close _ A [], _ => if A.made then {} else
      forget fun k => decide ((k.1 = 0 ∧ (k.2.1 ∈ A.binds ∨ k.2.1 ∈ ((P.declAt A.pos).elim [] (·.names)))) ∨
        (k.1 = 1 ∧ k.2.1 ∈ A.acts))
  | _, _ => {}

/-- The names that an edge of the plan or the entry may bind. -/
def bindable : List NKey :=
  G.entry.filterMap Atom.key ++ (List.range P.size).flatMap fun i => nKept i :: match P.sub i with
    | some (.op _ (some x) _ _) | some (.block _ (some x) _) | some (.intro x _) => [nVar x]
    | some (.register a _) => a.prep.flatMap fun p => [nVar p.1, nCap i p.1]
    | some (.scope d _) => d.unit.elim [] fun u => u.parts.map (nVar ·.1)
    | _ => []

/-- One of the names `xs` designates the authority `r`. -/
def named (xs : List Nat) (r : Ref) : Query := ex xs fun x => .fact (.right (nVar x) 0 r)

/-- At the arrival at the join of the position `j`, whose common positions have the names `xs`, the authority `r` takes the name
`c` (B3.2.1, B3.5.6), as `Decls.gather`: that of the first position whose name designates it, or its own, which a common
position does not keep otherwise. -/
def becomes (j : Nat) (xs : List Nat) (r c : Ref) : Query :=
  if c.site = j + 1 then
    match xs[c.ix]? with
    | some x => .and (.fact (.right (nVar x) 0 r)) (.not (named (xs.take c.ix) r))
    | none => .ff
  else if c = r then .not (named xs r) else .ff

/-- The announced effect of the arrival at the join of the position `j` (B3.2.1, B3.5.6): each fact on an authority goes to the
name that this authority takes. No authority is created. The facts that name no common position keep their names. -/
def merging (j : Nat) (xs : List Nat) : Eff where
  keep := fun f => all f.auts fun a => if a.site = j + 1 then .ff else .not (named xs a)
  gain :=
    let A := auths Γ P G
    let to := becomes j xs
    let one := fun (c : Ref) (f : Ref → Atom) => (f c, ex A fun r => .and (to r c) (.fact (f r)))
    let two := fun (c c' : Ref) (f : Ref → Ref → Atom) =>
      (f c c', ex A fun r => .and (to r c) (ex A fun r' => .and (to r' c') (.fact (f r r'))))
    (rightsOf Γ P G (j + 1)).flatMap (fun c =>
      one c .act :: one c .excl :: one c .framed ::
        (nPay :: bindable P G).flatMap (fun k => (List.range (width Γ P + 1)).map fun i => one c (.right k i ·)) ++
        (store Γ P).flatMap fun h => [one c (.held · h), one c (.foot · h), one c (.dep h ·)]) ++
      A.flatMap fun c => A.flatMap fun c' =>
        if c.site = j + 1 ∨ c'.site = j + 1 then [two c c' .via, two c c' .org] else []

/-- The announced effect of an edge without request: its bindings, then the arrival at a join with common positions. -/
def arriving (n : Node) : Eff := match Decls.join P n with
  | some j => if Γ.common j = [] then binding Γ P G n else (binding Γ P G n).next (merging Γ P G j (Γ.common j))
  | none => binding Γ P G n

/-- The announced effect of the edge out of the node `n` by the issue `e` (B3.6.3, B3.6.4). `hd` gives the operations of the
plan. No edge is removed because of an obligation. -/
def edgeEff (hd : Nat → Option (Head Θ X)) (n : Node) (e : Issue) : Eff :=
  match n.cur with
  | .run i => match P.sub i, hd i with
    | some (.op _ x _ _), some h => if e = .alt then (match h with
        | .cas d _ _ _ _ _ => giving x (ofPlace Γ P G d) {}
        | _ => {}) else headEff Γ P G i h x
    | _, _ => arriving Γ P G n
  | .opening i => match (P.declAt i).bind (·.unit) with
    | some u => creating Γ P G i u
    | none => {}
  | .close _ _ (.fin x :: _) => headEff (Θ := Θ) (X := X) Γ P G 0 (.fin x) none
  | .close _ A [] => if A.made then ending Γ P [()] (fun _ => .tt) true (fun _ => ofUnit A.pos) else binding Γ P G n
  | _ => arriving Γ P G n

end

/-! ## Obligations (B3.6.3, B3.6.6) -/

/-- What an obligation is about (B3.6.6): the clause of the operation that it transcribes. The label has no effect on the
judgment. -/
inductive Clause where
  | form | operand | usable | right | route | content | type | regime | exclusive | origin | descendant | anchor | pin | frame
  | storage | shape | stored | self | real | fresh | capacity | contract | duty | exit | unsupported
deriving DecidableEq, Repr

/-- An obligation: a query that must be guaranteed on the joined facts (B3.6.3). -/
abbrev Obl := Clause × Query

section
variable {Θ : Contracts} {X : Type} (Γ : Decls) (P : Skel) (G : Rules)

open Query

/-- The designated providers of the holders for an operation of the plan: the authorities of its declared route (B3.2.2). -/
def routed (i : Nat) (_ b : Ref) : Query :=
  ex (G.route i) fun o => onRight o b

/-- The recorded provider of the holder, for the implicit end of a stored authority (B3.2.3). -/
def recorded (a b : Ref) : Query := .fact (.via a b)

/-- For every role that the operand may designate. -/
def forRight (o : Opd) (φ : Ref → Query) : Query := all (auths Γ P G) fun a => .imp (onRight o a) (φ a)
def forPlace (o : Opd) (φ : Ref → Query) : Query := all (store Γ P) fun p => .imp (onPlace o p) (φ p)

/-- The operand designates one authority and one place. -/
def resolved (o : Opd) : List Obl :=
  [(.operand, ex (auths Γ P G) (onRight o)), (.operand, ex (store Γ P) (onPlace o))]

/-- A leaf of an operand is in this state. -/
def leafAll (o : Opd) (φ : Ref → Query) : Query := forPlace Γ P o fun p => all (Γ.leaves P p) φ

/-- The access in `Observe` to the place of `o`, through its designated authority (B3.2.2; S1 §43, §44): the conditions common to
O9 and O11 (S1 §66, §68). -/
def reaching (R : Ref → Ref → Query) (o : Opd) : List Obl :=
  resolved Γ P G o ++
  [(.usable, forPlace Γ P o fun p => .fact (.live p)),
   (.right, forRight Γ P G o fun a => exercise Γ P G R .observe a),
   (.right, forRight Γ P G o fun a => leafAll Γ P o fun l => allows Γ P G .observe a l),
   (.anchor, leafAll Γ P o fun l => valids Γ P G l)]

/-- The leaves of the place of `o` are initialized (S1 §66.1). -/
def filled (o : Opd) : Obl := (.content, leafAll Γ P o fun l => .fact (.ini l .init))

/-- The exercisable `Modify` over the place of `o`, through its designated authority (B3.2.2; S1 §43). -/
def modifying (R : Ref → Ref → Query) (o : Opd) : List Obl :=
  resolved Γ P G o ++
  [(.usable, forPlace Γ P o fun p => .fact (.live p)),
   (.right, forRight Γ P G o fun a => exercise Γ P G R .modify a),
   (.right, forRight Γ P G o fun a => leafAll Γ P o fun l => allows Γ P G .modify a l)]

/-- The access is ordinary on the leaves of `o` (B1.4.6; S2 C42): on an Atomic leaf, in `Modify`, effective and exercisable by the
designated route. -/
def ordinary (R : Ref → Ref → Query) (o : Opd) : Obl := (.regime, forPlace Γ P o fun p =>
  .imp (.when ((Γ.leaves P p).any (fun l => G.atomic (kindOf Γ P l)) = true))
    (forRight Γ P G o fun a => .and (exercise Γ P G R .modify a) (leafAll Γ P o fun l => allows Γ P G .modify a l)))

/-- The place of `o` is one leaf of the class Atomic, `SharedMutable`, whose unit has a physical size (S1 §68.1; S2 C37, C38). -/
def atomicLeaf (o : Opd) : Obl := (.regime, forPlace Γ P o fun p => match Γ.leaves P p with
  | [l] => .when (G.atomic (kindOf Γ P l) = true ∧ G.shared (kindOf Γ P l) = true ∧ G.sized (kindOf Γ P l) = true)
  | _ => .ff)

/-- The operation of the position `i` overwrites no content with an outstanding duty, unless the plan declares what becomes of
this duty (B3.3.2, B3.7.3). -/
def overwriting (i : Nat) (o : Opd) : Obl :=
  (.duty, if G.settles i = none then leafAll Γ P o fun l => .not (.fact (.due l)) else .tt)

/-- No leaf of the place of `o` holds an authority (B1.4.2–5, the condition on the contents of a holder). -/
def unheld (o : Opd) : Obl := (.stored, leafAll Γ P o fun l => all (auths Γ P G) fun a =>
  .not (.and (.fact (.held a l)) (derived Γ P G a)))

/-- The operand `e` gives contents valid for the leaves of the place of `o` (B1.4.2–5). -/
def typed (o e : Opd) : Obl := (.type, forPlace Γ P o fun p => fitsAt G e (typesOf Γ P G p))

/-- No other authority has an effective right on the leaves of `o` (S1 §67.2). -/
def alone (o : Opd) : Obl := (.exclusive, forRight Γ P G o fun a => leafAll Γ P o fun l =>
  all ((auths Γ P G).filter fun b => decide (b ≠ a)) fun b => .not (allows Γ P G .observe b l))

/-- The operands `os` give scalars of the types `ts` (B1.4.6). -/
def scalars (os : List Opd) (ts : List Nat) : Obl :=
  (.type, .and (.when (os.length = ts.length)) (all (os.zip ts) fun t => fitsAt G t.1 [t.2]))

/-- The conditions of an end of the places that `sel` selects (S1 §69, §70), exercised through the authority `g`:

* no active derived authority on an ending leaf is held outside, `g` and its origins excepted;
* no authority that ends has an active descendant that stays;
* no place that stays usable depends on an authority that ends, or on a root of what ends;
* no ending leaf is pinned. -/
def endable (cover : Bool) (sel : Ref → Bool) (g : Ref) : List Obl :=
  let over := fun j => ex ((store Γ P).filter fun l => (Γ.kids P l).isEmpty) fun l => .and (.fact (.foot j l)) (gone Γ P sel l)
  let top := fun x => ex ((store Γ P).filter fun l => sel l && (Γ.kids P l).isEmpty) fun l => .fact (.foot x l)
  [(.descendant, all (auths Γ P G) fun j =>
      .imp (.and (.fact (.act j)) (.and (derived Γ P G j) (over j))) (.or (chain Γ P G g j) (lost Γ P false sel j))),
   (.descendant, all (auths Γ P G) fun j => .imp (.and (.fact (.act j)) (.not (lost Γ P cover sel j)))
      (all (auths Γ P G) fun a => .not (.and (lost Γ P cover sel a) (desc Γ P G j a)))),
   (.anchor, all (store Γ P) fun q => .imp (.and (.fact (.live q)) (.not (if cover then gone Γ P sel q else dead Γ P false sel q)))
      (all (auths Γ P G) fun x => .imp (.and (.fact (.dep q x)) (.not (if cover then .ff else gone Γ P sel q)))
        (.not (.or (lost Γ P cover sel x) (if cover then .ff else .and (.not (derived Γ P G x)) (top x)))))),
   (.pin, all ((store Γ P).filter fun l => (Γ.kids P l).isEmpty) fun l => .imp (gone Γ P sel l)
      (.and (.when (G.fixed (kindOf Γ P l) = false))
        (all (pinners P) fun i => all (Γ.above P l) fun p => .not (.fact (.pinned i p)))))]

/-- No content that ends has an outstanding duty (B2.3.2, B3.7.3). -/
def discharged (sel : Ref → Bool) : Obl := (.duty, all (store Γ P) fun l => .not (.and (.fact (.due l)) (gone Γ P sel l)))

/-- The conditions of the end of rights `e` with the providers `R` (B3.5.1; S1 §62, §69). For an individual one (`own`), no
owned storage dies with the place (B3.5.1). -/
def endObls (R : Ref → Ref → Query) (own : Bool) : EndOp → List Obl
  | .endV o => modifying Γ P G R o ++
      ((store Γ P).flatMap fun p => (endable Γ P G false (partsOf Γ P p)
        ⟨0, 0, false⟩).map fun c => (c.1, .imp (onPlace o p) c.2)).filter (fun c => decide (c.1 ≠ .descendant)) ++
      (store Γ P).flatMap (fun p => (auths Γ P G).flatMap fun g => ((endable Γ P G false (partsOf Γ P p) g).filter
        fun c => decide (c.1 = .descendant)).map fun c => (c.1, .imp (.and (onPlace o p) (onRight o g)) c.2)) ++
      [(.duty, forPlace Γ P o fun p => (discharged Γ P (partsOf Γ P p)).2)] ++
      if own then [(.storage, forPlace Γ P o fun p => all (unitSites P) fun i => all (store Γ P) fun h =>
        .not (.and (.fact (.own i h)) (.when (partsOf Γ P p h = true))))] else []
  | .release o =>
      [(.operand, ex (auths Γ P G) (onRight o)),
       (.origin, forRight Γ P G o fun a => .and (.fact (.act a)) (derived Γ P G a)),
       (.right, forRight Γ P G o fun a => .or (.fact (.framed a)) (ex (store Γ P) fun h => .and (.fact (.held a h))
          (ex (auths Γ P G) fun b => .and (R a b) (grounds Γ P G R .modify b h)))),
       (.descendant, forRight Γ P G o fun a => all (auths Γ P G) fun j => .not (.and (.fact (.act j)) (desc Γ P G j a))),
       (.anchor, forRight Γ P G o fun a => all (store Γ P) fun q => .imp (.fact (.dep q a)) (.fact (.held a q))),
       (.duty, forRight Γ P G o fun a => all (store Γ P) fun h => .imp (.fact (.held a h))
          (all (Γ.leaves P h) fun l => .not (.fact (.due l))))]

/-- A query on the state after the announced effect `E` (B3.6.3, O4 and O8). -/
def after (E : Eff) (φ : Query) : Query := φ.subst E.post

/-- Nothing of an earlier execution of the site `s` stays (B3.2.1): neither an active authority, nor a usable place, nor an
active obligation. A new instance has then the only role of its name. -/
def vacant (s : Nat) : Obl := (.fresh, .and (all (rightsOf Γ P G s) fun a => .not (.fact (.act a))) <|
  .and (all (spotsOf Γ P s) fun p => .not (.fact (.live p))) <|
  all (store Γ P) fun p => .not (.fact (.pinned (s - 1) p)))

/-- The obligations of the operation `h` of the position `i` (B3.6.3): its precondition formula, the requirements of its
contract and the coverage of its effect (B3.9.1). -/
def demands (i : Nat) (h : Head Θ X) : List Obl :=
  let R := routed G i
  match h with
  | .value _ _ => [(.contract, .when (G.domain i = true))]
  | .pure _ args => [(.contract, .when (G.domain i = true)), scalars G args (G.args i)]
  | .readV d => reaching Γ P G R d ++ [filled Γ P d, ordinary Γ P G R d]
  | .write d e => modifying Γ P G R d ++ [alone Γ P G d, (.anchor, leafAll Γ P d fun l => valids Γ P G l), typed Γ P G d e,
      unheld Γ P G d, overwriting Γ P G i d]
  | .endV d => endObls Γ P G R false (.endV d)
  | .release d => endObls Γ P G R true (.release d)
  | .fin e => endObls Γ P G (recorded) true e
  | .observe d o => reaching Γ P G R d ++ [filled Γ P d, atomicLeaf Γ P G d, (.contract, .when (LoadOrderOK o))]
  | .store d o e => reaching Γ P G R d ++ [atomicLeaf Γ P G d, typed Γ P G d e, (.contract, .when (AnnotatedOK .store o)),
      overwriting Γ P G i d]
  | .rmw d o _ args => reaching Γ P G R d ++ [filled Γ P d, atomicLeaf Γ P G d, scalars G args (G.args i),
      (.contract, .when (G.domain i = true ∧ RMWOrderOK o)), overwriting Γ P G i d]
  | .cas d s f _ e n => reaching Γ P G R d ++ [filled Γ P d, atomicLeaf Γ P G d, typed Γ P G d n, scalars G [e] (G.args i),
      (.contract, .when (G.domain i = true ∧ CasOrdersOK s f)), overwriting Γ P G i d]
  | .derive d m => resolved Γ P G d ++
      [(.usable, forPlace Γ P d fun p => .fact (.live p)),
       (.right, forRight Γ P G d fun a => exercise Γ P G R m a),
       (.right, forRight Γ P G d fun a => leafAll Γ P d fun l => allows Γ P G m a l),
       (.origin, forRight Γ P G d fun a => all (auths Γ P G) fun x => .imp (desc Γ P G a x) (.fact (.act x))),
       (.exclusive, forRight Γ P G d fun a => leafAll Γ P d fun l => all (auths Γ P G) fun b =>
         .imp (.and (.fact (.act b)) (.and (.fact (.foot b l)) (.not (chain Γ P G a b))))
           (if m = .observe then .not (.fact (.excl b)) else .ff)),
       vacant Γ P G (i + 1)]
  | .split d rs => resolved Γ P G d ++ (rs.flatten.flatMap fun o => [(.operand, ex (store Γ P) (onPlace o)),
        (.usable, forPlace Γ P o fun p => .fact (.live p)),
        (.right, forRight Γ P G d fun a => leafAll Γ P o fun l => allows Γ P G .modify a l)]) ++
      [(.usable, forPlace Γ P d fun p => .fact (.live p)),
       (.right, forRight Γ P G d fun a => exercise Γ P G R .modify a),
       (.shape, all rs.zipIdx fun r => all (rs.zipIdx.filter fun r' => decide (r.2 < r'.2)) fun r' =>
         all r.1 fun o => all r'.1 fun o' => leafAll Γ P o fun l => .not (covers Γ P o' l)),
       vacant Γ P G (i + 1)]
  | .transfer o d =>
      let E := transferring Γ P G o d
      modifying Γ P G R o ++ modifying Γ P G R d ++
      [(.shape, forPlace Γ P o fun p => forPlace Γ P d fun q => .when (
          (Γ.parts P p).all (fun r => ((Γ.corr P p q r).any fun r' =>
            decide ((Γ.kids P r').length = (Γ.kids P r).length))) = true ∧
          (Γ.parts P q).all (fun z => (Γ.parts P p).any fun r => decide (Γ.corr P p q r = some z)) = true ∧
          (Γ.parts P p).all (fun r => decide (r ∉ Γ.parts P q)) = true)),
       (.type, forPlace Γ P o fun p => forPlace Γ P d fun q => .when ((Γ.leaves P p).all (fun l =>
          (Γ.corr P p q l).all fun l' => decide (G.ty (kindOf Γ P l) = G.ty (kindOf Γ P l'))) = true)),
       (.usable, forPlace Γ P o fun p => forPlace Γ P d fun q => .not (gone Γ P (partsOf Γ P p) q)),
       (.content, leafAll Γ P o fun l => .fact (.ini l .init)),
       (.content, leafAll Γ P d fun l => .not (.fact (.ini l .init))),
       (.descendant, forPlace Γ P o fun p => forRight Γ P G o fun g => all (auths Γ P G) fun j =>
         .imp (.and (.and (.fact (.act j)) (derived Γ P G j)) (ex (Γ.leaves P p) fun l => .fact (.foot j l)))
           (.or (chain Γ P G g j) (ex (Γ.parts P p) fun h => .fact (.held j h)))),
       (.pin, forPlace Γ P o fun p => all (Γ.leaves P p) fun l => .and (.when (G.fixed (kindOf Γ P l) = false))
         (all (pinners P) fun k => all (Γ.above P l) fun r => .not (.fact (.pinned k r)))),
       (.anchor, forPlace Γ P o fun p => all (store Γ P) fun q => all (auths Γ P G) fun x =>
         .imp (.and (gone Γ P (partsOf Γ P p) q) (.fact (.dep q x))) (.fact (.act x))),
       (.anchor, after E <| all (store Γ P) fun q => all (auths Γ P G) fun x =>
         .imp (.and (.fact (.live q)) (.fact (.dep q x))) (anchorOK Γ P G x q)),
       (.anchor, forPlace Γ P o fun p => all (auths Γ P G) fun x => .imp (ex (store Γ P) fun h =>
           .and (.fact (.held x h)) (gone Γ P (partsOf Γ P p) h))
         (after E <| all (store Γ P) fun h => .imp (.fact (.held x h)) (anchorOK Γ P G x h))),
       (.self, after E <| forPlace Γ P d fun q => all (Γ.parts P q) fun h => all (auths Γ P G) fun a =>
         .imp (.fact (.held a h)) (all (Γ.leaves P h) fun l => .not (.fact (.foot a l)))),
       (.stored, .and (leafAll Γ P o fun l => .when (G.atomic (kindOf Γ P l) = false))
         (leafAll Γ P d fun l => .when (G.atomic (kindOf Γ P l) = false)))]
  | .depend d y => modifying Γ P G R d ++
      [(.operand, ex (auths Γ P G) (onRight y)),
       (.anchor, forPlace Γ P d fun q => forRight Γ P G y fun x => anchorOK Γ P G x q),
       (.real, .when (G.real i = true))]
  | .install y d =>
      let E : Eff := headEff (Θ := Θ) (X := X) Γ P G i (.install y d) none
      modifying Γ P G R d ++
      [(.operand, ex (auths Γ P G) (onRight y)),
       (.origin, forRight Γ P G y fun a => .and (.fact (.framed a)) (derived Γ P G a)),
       (.shape, forPlace Γ P d fun p => .when ((Γ.kids P p).isEmpty = true ∧ G.atomic (kindOf Γ P p) = false ∧
          G.stores (G.ty (kindOf Γ P p)) = true)),
       (.stored, forPlace Γ P d fun p => all (auths Γ P G) fun a => .not (.fact (.held a p))),
       (.self, forRight Γ P G y fun a => all (store Γ P) fun l => .imp (.fact (.foot a l))
          (forPlace Γ P d fun p => .not (gone Γ P (partsOf Γ P p) l))),
       (.anchor, forRight Γ P G y fun a => forPlace Γ P d fun p => anchorOK Γ P G a p),
       (.right, after E <| forRight Γ P G d fun b => forPlace Γ P d fun p => grounds Γ P G R .modify b p),
       (.anchor, after E <| all (store Γ P) fun h => all (auths Γ P G) fun x => .imp (.fact (.held x h)) (anchorOK Γ P G x h)),
       overwriting Γ P G i d]
  | .pin d => modifying Γ P G R d ++ [vacant Γ P G (i + 1)]
  | .unpin d t => modifying Γ P G R d ++
      [(.pin, ex (pinners P) (onOblig t)),
       (.pin, all (pinners P) fun j => .imp (onOblig t j)
         (.and (.when (G.ended j = true)) (forPlace Γ P d fun p => .fact (.pinned j p))))]
  | .join _ | .follow _ _ | .mutex _ | .ext _ _ => [(.unsupported, .ff)]

/-- The number of places of the units that are due at a node (B2.1.4): a fact of the control (B3.6.1, row Provider). -/
def dueAt : List SKont → Nat
  | [] => 0
  | .scope A :: k | .closing _ A _ _ :: k => (if A.made then (Γ.shape P (A.pos + 1)).length else 0) + dueAt k
  | _ :: k => dueAt k

/-- The obligations of the O14 of the unit `u` of the position `i` (S1 §71; B2.1.4). -/
def creation (i : Nat) (u : UnitDecl) (k : List SKont) : List Obl :=
  let R := routed G i
  modifying Γ P G R u.prov ++ modifying Γ P G R u.owner ++
  [(.shape, .when (u.shape ≠ [] ∧ (Decls.rootsOf u.shape).length = 1 ∧
      (u.shape.zipIdx.all fun s => s.1.1.all fun j => decide (j < s.2)) = true)),
   (.content, leafAll Γ P u.prov fun l => .fact (.ini l .init)),
   (.capacity, .when (dueAt Γ P k + u.shape.length ≤ G.cap)),
   vacant Γ P G (i + 1)]

/-- The obligations of the O13 of the unit of the position `i` (S1 §70; B2.1.5), through its root authority. -/
def freeing (i : Nat) : List Obl :=
  let r : Ref := ⟨i + 1, 0, false⟩
  let p : Ref := ⟨i + 1, (Decls.rootsOf (Γ.shape P (i + 1))).headD 0, false⟩
  [(.usable, .fact (.live p)), (.contract, .when (G.freeable = true)), (.right, grounds Γ P G recorded .modify r p),
   discharged Γ P (ofUnit i)] ++ endable Γ P G true (ofUnit i) r

/-- The obligations of the end of the entry invocation (S1 §73), at the completed plan: it has a caller; no place that
survives depends on an authority that ends; no surviving authority descends from ended ones only; no leaf that dies is
pinned; the anchors stay ordered; the duties are discharged (B3.7.3). A single other frame survives. -/
def exiting : List Obl :=
  let stays := fun a => .not (homeR Γ P G a)
  [(.frame, .fact .caller),
   (.anchor, all (store Γ P) fun q => .imp (.and (.fact (.live q)) (.not (home Γ P G q))) (all (auths Γ P G) fun x =>
      .imp (.fact (.dep q x)) (ex (auths Γ P G) fun y => .and (chain Γ P G x y) (.and (.fact (.act y)) (stays y))))),
   (.origin, all (auths Γ P G) fun a => .imp (.and (.fact (.act a)) (.and (stays a) (derived Γ P G a)))
      (ex (auths Γ P G) fun y => .and (desc Γ P G a y) (.and (.fact (.act y)) (stays y)))),
   (.pin, all ((store Γ P).filter fun l => (Γ.kids P l).isEmpty) fun l => .imp (.and (.fact (.live l)) (home Γ P G l))
      (.and (.when (G.fixed (kindOf Γ P l) = false))
        (all (pinners P) fun i => all (Γ.above P l) fun p => .not (.fact (.pinned i p))))),
   (.duty, all (store Γ P) fun l => .not (.and (.fact (.due l)) (home Γ P G l)))]

/-- The formation obligations of a node (B1.2, B2.2.1, B2.7): the control has an edge for each issue, a registration does not repeat its
site, and a value that moves without request is bound. A stop has no obligation (B1-D01). A call is refused: this calculus does not
judge it (B3.6.3). -/
def shaped (tests : Nat → Option Opd) (n : Node) : List Obl :=
  let sure := fun (φ : Query) => [((Clause.form, φ) : Obl)]
  match n.cur, n.kont with
  | .done, [] => []
  | .leave w, .block i :: _ => match P.sub i with
    | some (.block ℓ (some _) _) => sure (if w.target = ℓ then .fact (.bound nPay) else .tt)
    | _ => []
  | .leave _, [] | .leave _, .closing _ _ _ _ :: _ => sure .ff
  | .run i, k => match P.sub i with
    | some .trap => []
    | some .call => sure .ff
    | some (.exit _ (some o)) => sure (boundAt Γ P G o)
    | some (.intro _ o) => sure (.and (boundAt Γ P G o) (.when (P.succ n ≠ [])))
    | some (.register a _) => sure (.and (all a.prep fun p => boundAt Γ P G p.2) (.when (P.onLex (Skel.enlist i) k ≠ none)))
    | some (.cond _ _) => sure ((tests i).elim .ff fun o => fitsAt G o [G.truth i])
    | _ => []
  | .close _ _ (.act r :: _), _ => match P.sub r with
    | some (.register a _) => sure (all a.prep fun p => .fact (.bound (nCap r p.1)))
    | _ => sure .ff
  | _, _ => []

/-- The activations of a static control. -/
def Node.frames (n : Node) : List Frm :=
  (match n.cur with
    | .opening i => [⟨i, [], [], false⟩]
    | .close _ A _ => [A]
    | _ => []) ++
  n.kont.filterMap fun
    | .scope A | .closing _ A _ _ => some A
    | _ => none

/-- One activation at most of each scope, and one registration at most of each site, are in the control: another one would be a
second instance of its roles (B3.2.1). -/
def Node.Single (n : Node) : Prop := (n.frames.map (·.pos)).Nodup ∧ (n.frames.flatMap (·.acts)).Nodup

instance (n : Node) : Decidable n.Single := by unfold Node.Single; infer_instance

/-- At the arrival at a join with common positions, each active authority of such a position takes one of them again: another
one would be a second instance of its role (B3.2.1). -/
def rejoined (n : Node) : List Obl := match Decls.join P n with
  | some j => if Γ.common j = [] then [] else [(.fresh, after (binding Γ P G n) <| all (rightsOf Γ P G (j + 1)) fun c =>
      .imp (.fact (.act c)) (named (Γ.common j) c))]
  | none => []

/-- The obligations of a node (B3.6.6). `hd` gives the operations of the plan and `tests` the operands of its conditions. -/
def oblsAt (hd : Nat → Option (Head Θ X)) (tests : Nat → Option Opd) (n : Node) : List Obl :=
  (.fresh, .when n.Single) :: shaped Γ P G tests n ++ rejoined Γ P G n ++ match n.cur with
  | .run i => (hd i).elim [] (demands Γ P G i)
  | .opening i => ((P.declAt i).bind (·.unit)).elim [] fun u => creation Γ P G i u n.kont
  | .close _ _ (.fin e :: _) => endObls Γ P G recorded true e
  | .close _ A [] => if A.made then freeing Γ P G A.pos else []
  | .done => if n.kont = [] then exiting Γ P G else []
  | _ => []

end

end Ern.ControlFlow
