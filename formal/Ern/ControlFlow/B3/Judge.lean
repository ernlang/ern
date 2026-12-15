import Ern.ControlFlow.B3.Designate

/-!
# B3 — the forward judgment on a designated plan

Exploratory formalization of sections B3.6.1 to B3.6.6 of the B3 design text (path-sensitive
static judgment), for the fragment of the plans of `Plan`. The design text is not normative; the
frozen specifications prevail.

The judgment reads the designated plan; designation never reads it (B3.1.1).

* Domain (B3.6.1): for each authority role the possible statuses `{absent, active, inactive}`, for
  each place role the possible states `{absent, Uninit, Init, Moved, dead}`, as sets of
  possibilities; `none` is `Unreachable`. The holder entries, anchors and statuses of `Flow0`
  (B3.5.2) are the structural facts read by the transfer and by the proof queries.
* Join (B3.6.2): pointwise union of the possibility sets; `Unreachable` is its identity.
* Transfer (B3.6.3): the announced effect of each operation overwrites or joins components with
  constants determined by the plan and by `Flow0`; legality is never read.
* Proof queries (B3.6.2, B3.6.3): each request yields a list of requirements, a component and the
  set of its allowed possibilities, read from the clauses of its S1 precondition that the domain
  represents; the clauses that it does not represent are listed in the docstring of `needOp`.
* `judgeC`, `judge`: the decision; `Judged` the relation it decides (see `JudgeProps`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-! ## Domain (B3.6.1) -/

/-- The possibility of an authority role not yet created. -/
def aAbsent : Nat := 0
/-- The possibility of an active authority role (S1 §42). -/
def aActive : Nat := 1
/-- The possibility of an inactive authority role (S1 §42, §62). -/
def aInactive : Nat := 2

/-- The possibility of a place role not yet created. -/
def pAbsent : Nat := 0
/-- The possibility of a usable place role whose leaves are `Uninit` (S1 §40). -/
def pUninit : Nat := 1
/-- The possibility of a usable place role whose leaves are `Init` (S1 §40). -/
def pInit : Nat := 2
/-- The possibility of a usable place role whose leaves are `Moved` (S1 §40, §63). -/
def pMoved : Nat := 3
/-- The possibility of a dead place role (S1 §40, §70, §73). -/
def pDead : Nat := 4

/-- A set of possibilities among `w`. -/
def ps (w : Nat) (vs : List Nat) : BS := BS.ofList w vs

/-- An abstract state of a reachable edge (B3.6.1): the possibility sets of the authority roles,
then of the place roles. -/
abbrev JS := List BS

/-- The component of authority role `r`. -/
def cA (r : Nat) : Nat := r

/-- The component of place role `q` among `nA` authority roles. -/
def cP (nA q : Nat) : Nat := nA + q

/-- The entry state (B3.6.1, "declared entry state seed"): no role is created. -/
def JS.init (S : Stat) : JS :=
  List.replicate S.nA (ps 3 [aAbsent]) ++ List.replicate S.nP (ps 5 [pAbsent])

/-- Join of reachable abstract states (B3.6.2): pointwise union; a missing component is empty. -/
def JS.join : JS → JS → JS
  | [], Y => Y
  | a :: X, [] => a :: X
  | a :: X, b :: Y => a.or b :: JS.join X Y

/-- Join of possibly unreachable abstract states (B3.6.2): `Unreachable` is the identity. -/
def jjoin : Option JS → Option JS → Option JS
  | none, y => y
  | x, none => x
  | some X, some Y => some (X.join Y)

/-- `X` with empty components up to component `i`. -/
def pad (X : JS) (i : Nat) : JS := X ++ List.replicate (i + 1 - X.length) []

/-- A definite update (B3.6.3): component `i` becomes `c`. -/
def setC (X : JS) (i : Nat) (c : BS) : JS := (pad X i).set i c

/-- An update conditioned by an unknown fact (B3.6.3): component `i` may become `c`. -/
def orC (X : JS) (i : Nat) (c : BS) : JS := modAt (pad X i) i (·.or c)

/-! ## Static facts of a designated plan -/

/-- The mode of authority role `a` (S1 §42, §60): that of its `derive`, `Modify` for a root. -/
def Graph.modeOf (G : Graph) (a : Nat) : AMode :=
  G.foldl (fun acc n => match n.op with
    | .derive r _ _ m => if r = a then m else acc
    | _ => acc) .modify

/-- The context of the judgment of a canonical designated plan: its static views, `Flow0`, its
operations and modes. -/
structure JCtx where
  S : Stat
  G : Graph
  In : List (Option FS)

namespace JCtx
variable (J : JCtx)

/-- The operation of node `n`. -/
def op (n : Nat) : POp := (J.G.getD n ⟨.skip, []⟩).op

/-- The `Flow0` facts before node `n` (B3.5.2). -/
def fin (n : Nat) : Option FS := J.In.getD n none

/-- The authority roles possibly held, according to `F`, within the places `ps`: unresolved holder
entries included (B3.6.3, "possible affected roles"). -/
def mayHeldIn (F : FS) (ps : List Nat) : List Nat :=
  (List.range F.a.length).filter fun x => match F.a.getD x .absent with
    | .place r _ => r ∈ ps
    | .top => true
    | _ => false

/-- The roles made inactive by `endUse p` according to `Flow0` (S1 §69): definitely, possibly. -/
def endUseA (F : FS) (p : Nat) : List Nat × List Nat :=
  let dead := J.S.owned p
  (F.heldIn (J.S.subtree p ++ dead) ++ dead.filterMap J.S.rootA, mayHeldIn F (J.S.subtree p ++ dead))

/-- The roles made inactive by `free p` according to `Flow0` (S1 §70): definitely, possibly. -/
def freeA (F : FS) (p : Nat) : List Nat × List Nat :=
  let dead := J.S.freed p
  (F.heldIn dead ++ dead.filterMap J.S.rootA ++
    (List.range J.S.nA).filter (fun x => (J.S.fp x).any (· ∈ dead)), mayHeldIn F dead)

/-- Authority roles `xs` definitely inactive, `ys` possibly. -/
def endAs (X : JS) (xs ys : List Nat) : JS :=
  let X := xs.foldl (fun X r => setC X (cA r) (ps 3 [aInactive])) X
  ys.foldl (fun X r => orC X (cA r) (ps 3 [aInactive])) X

/-- Place roles `qs` in state `v` (definite update). -/
def setPs (X : JS) (qs : List Nat) (v : Nat) : JS :=
  qs.foldl (fun X q => setC X (cP J.S.nA q) (ps 5 [v])) X

/-- **Transfer** (B3.6.3, B3.3.1): the announced effect of the operation of node `n` with
`Flow0` facts `F` before it. Creations make roles active and places `Uninit`; O3 makes the role
inactive; O8 initializes the target leaf; O4 moves the source leaves and initializes the
destination leaves; O10 initializes the written leaves; O12 makes the leaves `Uninit` and ends
the held roles and owned storage; O13 kills the freed places and ends their roles; the exit kills
the frame. -/
def jstep (n : Nat) (F : FS) (X : JS) : JS :=
  match J.op n with
  | .skip | .read .. | .depend .. => X
  | .enter ls | .alloc _ _ ls =>
    let X := J.setPs X (ls.map (·.place)) pUninit
    ls.foldl (fun X e => match e.root with
      | some r => setC X (cA r) (ps 3 [aActive])
      | none => X) X
  | .derive r .. => setC X (cA r) (ps 3 [aActive])
  | .store _ p _ => J.setPs X [p] pInit
  | .release a | .iRelease a => setC X (cA a) (ps 3 [aInactive])
  | .transfer s d _ _ => J.setPs (J.setPs X (J.S.leaves s) pMoved) (J.S.leaves d) pInit
  | .write _ ls => J.setPs X ls pInit
  | .endUse p _ | .iEndUse p _ =>
    let (xs, ys) := J.endUseA F p
    J.setPs (endAs (J.setPs X (J.S.leaves p) pUninit) xs ys) (J.S.owned p) pDead
  | .free p _ =>
    let (xs, ys) := J.freeA F p
    J.setPs (endAs X xs ys) (J.S.freed p) pDead
  | .exit => J.setPs (endAs X (List.range J.S.nA) []) (List.range J.S.nP) pDead

/-! ## Fixed proof queries (B3.6.2) -/

/-- A requirement: component and allowed possibilities. -/
abbrev Need := Nat × BS

/-- The role is active in every possibility (S1 §42, `Active`). -/
def nAct (r : Nat) : Need := (cA r, ps 3 [aActive])

/-- The role is not active in any possibility. -/
def nInact (r : Nat) : Need := (cA r, ps 3 [aAbsent, aInactive])

/-- The place is usable in every possibility (S1 §40, `Usable`). -/
def nUsable (nA q : Nat) : Need := (cP nA q, ps 5 [pUninit, pInit, pMoved])

/-- The leaves of the place are `Init` in every possibility (S1 §66.1). -/
def nInit (nA q : Nat) : Need := (cP nA q, ps 5 [pInit])

/-- No leaf of the place is `Init` in any possibility, the place usable (S1 §63.3). -/
def nNotInit (nA q : Nat) : Need := (cP nA q, ps 5 [pUninit, pMoved])

/-- The descendants of `r` along origins (S1 §42). -/
def desc (r : Nat) : List Nat := (List.range J.S.nA).filter fun d => r ∈ J.S.chain d

/-- **Effective mode** (S1 §43, `effective`, `Allows`): `r` permits mode `m` on leaf `l` when it is
active, covers `l`, its mode is at least `m`, and no descendant over `l` restricting it may be
active (a `Modify` descendant for `Observe`, any descendant for `Modify`). `none` when the static
facts already fail. -/
def effNeed (r l : Nat) (m : AMode) : Option (List Need) :=
  if l ∈ J.S.fp r && (m == .observe || J.G.modeOf r == .modify) then
    some (nAct r :: ((J.desc r).filter fun d =>
      l ∈ J.S.fp d && (m == .modify || J.G.modeOf d == .modify)).map nInact)
  else none

/-- Concatenation of optional requirement lists. -/
def allN : List (Option (List Need)) → Option (List Need)
  | [] => some []
  | x :: xs => match x, allN xs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- **`ExercisableAt` by the designated holder route** (S1 §43, B3.6.2, B3.2.2), within `k` steps:
the role is active, its mode permits `m`, and its holder entry in `Flow0` is the frame, or a
usable place on whose leaves the provider of its recorded route is exercisable at `m` with an
effective mode permitting `m`. An unresolved, ended or absent holder entry fails. The fragment has
a single frame (see `needOp`), so the frame is the current frame. -/
def exerN (F : FS) : Nat → Nat → AMode → Option (List Need)
  | 0, _, _ => none
  | k + 1, r, m =>
    if m == .modify && J.G.modeOf r == .observe then none else
    match F.a.getD r .absent with
    | .frame => some [nAct r]
    | .place q w => match J.S.provider q w with
      | some g => allN (some [nAct r, nUsable J.S.nA q] :: exerN F k g m ::
          (J.S.leaves q).map fun l => J.effNeed g l m)
      | none => none
    | _ => none

/-- `HasRight(modify, q)` through the designated witness `w` (S1 §43, B3.2.2): the place is usable
and the provider of `w` is exercisable with effective `Modify` over its leaves. -/
def rightN (F : FS) (q : Nat) (w : Route) : Option (List Need) :=
  match J.S.provider q w with
  | some g => allN (some [nUsable J.S.nA q] :: J.exerN F (J.S.nA + 1) g .modify ::
      (J.S.leaves q).map fun l => J.effNeed g l .modify)
  | none => none

/-- `ExercisableAt(r, m)` within the number of authority roles plus one steps. -/
def exer (F : FS) (r : Nat) (m : AMode) : Option (List Need) := J.exerN F (J.S.nA + 1) r m

/-- **The requirements of the request of node `n`** (B3.6.3), from the clauses of its S1
precondition that the domain represents; `none` when a static clause fails.

* §66 `read`: usable, `Init`, effective `Observe` on each leaf; exercisable. Not represented:
  §66.3 `DepsValid`.
* §67 `write`: usable, effective `Modify` on each leaf; exclusive (§67.2, every other role over the
  leaf outside the origin chain inactive); exercisable. Not represented: §67.3.
* §60 `derive`: source active and exercisable; origin chain active; region within the source;
  mode within its effective right; I1 (§60.3) for roles over the region outside the origin chain.
  Not represented: effective anchor of §60.1, §60.4 frame liveness.
* §62 `release`: active, derived, holder right (frame, or place under the designated witness), no
  possibly active descendant. Not represented: §62.3–§62.4 anchors.
* §65 `store`: active, derived, held by the frame; target usable leaf under the designated
  witness; no role possibly held there active; no cover of the target. Not represented: §65.4,
  §65.5.
* §63 `transfer`: both usable under their witnesses; source `Init`, destination not `Init`, same
  shape, disjoint. Not represented: §63.4–§63.9.
* §69 `endUse`: usable under the witness. Not represented: §69.2–§69.4.
* §70 `free`: owned root, right under the root witness. Not represented: §70.2–§70.4.
* §71 `alloc`: provider usable, `Init`, under its root witness. Not represented: availability.
* §64 `depend`: usable, right under the root witness, anchor active. Not represented: §64.3.
* §72 `enter`: the fragment has a single frame: an `enter` after a created role is refused.
* §73 `exit`: no requirement represented. -/
def needOp (F : FS) (n : Nat) : Option (List Need) :=
  let nA := J.S.nA
  match J.op n with
  | .skip | .exit => some []
  | .enter .. => if F.p.all (· == .absent) then some [] else none
  | .read a ls => allN (J.exer F a .observe ::
      ls.map fun l => allN [some [nUsable nA l, nInit nA l], J.effNeed a l .observe])
  | .write a ls => allN (J.exer F a .modify ::
      ls.map fun l => allN [some [nUsable nA l], J.effNeed a l .modify,
        some (((List.range nA).filter fun b =>
          b != a && l ∈ J.S.fp b && b ∉ J.S.chain a).map nInact)])
  | .derive _ s rg m => allN (J.exer F s m :: some ((J.S.chain s).map nAct) ::
      (rg.map fun l => if J.S.kids l == [] then J.effNeed s l m else none) ++
      rg.map fun l => some (((List.range nA).filter fun b =>
        b != s && b ∉ J.S.chain s && l ∈ J.S.fp b &&
          (m == .modify || J.G.modeOf b == .modify)).map nInact))
  | .release a | .iRelease a =>
    if J.S.orig a == none then none else
    allN [some (nAct a :: (J.desc a).map nInact),
      match F.a.getD a .absent with
      | .frame => some []
      | .place q w => J.rightN F q w
      | _ => none]
  | .store a p w =>
    if J.S.orig a == none || J.S.kids p != [] || (J.S.fp a).any (· ∈ J.S.leaves p ++ J.S.owned p)
    then none else
    match F.a.getD a .absent with
    | .frame => allN [some [nAct a], J.rightN F p w,
        some ((F.heldIn [p]).map nInact)]
    | _ => none
  | .transfer s d w dw =>
    if (J.S.subtree s).any (· ∈ J.S.subtree d) ||
      (J.S.leaves s).length != (J.S.leaves d).length then none else
    allN ([J.rightN F s w, J.rightN F d dw] ++
      (J.S.leaves s).map (fun l => some [nInit nA l]) ++
      (J.S.leaves d).map (fun l => some [nNotInit nA l]))
  | .endUse p w | .iEndUse p w => J.rightN F p w
  | .free p _ => if J.S.parent p == none && J.S.ownerOf p != none then J.rightN F p .root else none
  | .alloc pr _ _ => allN (J.rightN F pr .root :: (J.S.leaves pr).map fun l => some [nInit nA l])
  | .depend q x => allN [J.rightN F q .root, some [nAct x]]

/-- The possibilities of component `i` are among `al`. -/
def sat (X : JS) (nd : Need) : Bool := ((X.getD nd.1 []).elems).all fun v => nd.2.mem v

/-- **The request of node `n` is proved** (B3.6.3) in the abstract state `X`: its static clauses
hold and every requirement is satisfied. -/
def okAt (n : Nat) (X : JS) : Bool :=
  match J.fin n with
  | some F => match J.needOp F n with
    | some ns => ns.all (sat X)
    | none => false
  | none => false

/-! ## Forward equations and their least solution (B3.6.4, B3.6.5) -/

/-- The abstract state after node `n` from `X` before it. -/
def outJ (n : Nat) (X : Option JS) : Option JS :=
  match X, J.fin n with
  | some X, some F => some (J.jstep n F X)
  | _, _ => none

/-- One round of the forward equations (B3.6.5): the state before node `n` joins the entry seed
(for the entry node) and the states after every predecessor, on every semantic edge. -/
def roundJ (A : List (Option JS)) : List (Option JS) :=
  (List.range J.G.length).map fun n =>
    (List.range J.G.length).foldl (fun acc m =>
      if n ∈ (J.G.getD m ⟨.skip, []⟩).succ then jjoin acc (J.outJ m (A.getD m none)) else acc)
      (if n = 0 then some (JS.init J.S) else none)

/-- A bound on the rounds: one per node and possibility of each component. -/
def boundJ : Nat := J.G.length * (3 * J.S.nA + 5 * J.S.nP + 1) + 1

/-- The least solution of the forward equations, from `Unreachable` everywhere (B3.6.5). -/
def solveJ : List (Option JS) := iterFix J.roundJ J.boundJ (List.replicate J.G.length none)

/-- The nodes whose request is not proved in the least solution. -/
def failing : List Nat :=
  (List.range J.G.length).filter fun n => match J.solveJ.getD n none with
    | some X => !J.okAt n X
    | none => false

end JCtx

/-- The judgment context of a canonical plan. -/
def Graph.jctx (G : Graph) : JCtx := ⟨G.stat, G, flowIn G⟩

/-- **The forward judgment of a canonical designated plan** (B3.6.6): every reachable request is
proved in the least solution of the forward equations. -/
def judgeC (G : Graph) : Bool := G.jctx.failing == []

/-- **The static judgment** (B3.1.1, B3.6.6): designation succeeds and the forward judgment of the
canonical form of the designated plan holds. -/
def judge (G : Graph) (Γ : Contract) : Bool :=
  match designate G Γ with
  | .ok H => judgeC H.canon
  | .error _ => false

end Ern.ControlFlow.B3
