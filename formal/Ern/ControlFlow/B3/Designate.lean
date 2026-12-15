import Ern.ControlFlow.B3.Live

/-!
# B3 — frontiers, cohorts and the designated plan

Exploratory formalization of block B3 of the control flow design text, sections B3.5.5, B3.5.6
and B3.5.7. The design text is not normative; the frozen specifications prevail.

* `URole`, `FErr`: the roles named by a diagnostic and the static formation errors (B3.5.2,
  B3.5.5, item 5, B3.5.6, B3.5.7).
* `Ctx.cohort`: the individual ends designated on an edge (B3.5.5).
* `Ctx.prec`, `Ctx.order`: the precedence of the requests of a cohort and its deterministic order
  by the tie rule of the greatest creation rank (B3.5.6).
* `Ctx.check`: the formation errors of a canonical plan.
* `insertEnds`: the designated requests inserted on their edges.
* `designate`: the designated plan of a base plan under its contracts (B3.1.1, B3.5).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-- A role named by a diagnostic: an authority role or a place role. -/
inductive URole where
  | a (r : Nat)
  | p (q : Nat)
deriving DecidableEq, Repr

/-- A static formation error of designation (B3.5.2, B3.5.5, B3.5.6, B3.5.7).

* `malformed`: a role without a unique creation site, a dangling successor, or a designated end in
  the base plan (B3.2.1);
* `unresolved`: a role or route that does not designate a unique binding where a use or an
  individual end needs one (B3.5.2);
* `usedAfterEnd`: roles required after an explicit or structural end (B3.5.4);
* `multiplicity`: roles created while an earlier instance is still required (B3.2.1);
* `ownedDeath`: an independent value whose declared early end would kill owned storage (B3.5.1);
* `cyclicCohort`: the precedence of a cohort has a cycle among these roles (B3.5.6). -/
inductive FErr where
  | malformed
  | unresolved (rs : List URole)
  | usedAfterEnd (rs : List URole)
  | multiplicity (rs : List URole)
  | ownedDeath (rs : List URole)
  | cyclicCohort (rs : List URole)
deriving DecidableEq, Repr

deriving instance DecidableEq for Except

/-- A role renamed. -/
def URole.ren (σa σp : Nat → Nat) : URole → URole
  | .a r => .a (σa r)
  | .p q => .p (σp q)

/-- A diagnostic renamed. -/
def FErr.ren (σa σp : Nat → Nat) : FErr → FErr
  | .malformed => .malformed
  | .unresolved rs => .unresolved (rs.map (URole.ren σa σp))
  | .usedAfterEnd rs => .usedAfterEnd (rs.map (URole.ren σa σp))
  | .multiplicity rs => .multiplicity (rs.map (URole.ren σa σp))
  | .ownedDeath rs => .ownedDeath (rs.map (URole.ren σa σp))
  | .cyclicCohort rs => .cyclicCohort (rs.map (URole.ren σa σp))

/-- The joint least solution of a designation context, with its equations (B3.5.4). -/
structure Res where
  E : Eqs
  Lv : List BS
  Sp : List BS

/-- The joint least solution of a designation context. -/
def Ctx.res (C : Ctx) : Res :=
  let E := C.eqs
  let s := E.solve
  ⟨E, s.1, s.2⟩

namespace Ctx
variable (C : Ctx) (R : Res)

/-- The role of unit `u`. -/
def role (u : Nat) : URole := if u < C.S.nA then .a u else .p (u - C.S.nA)

/-- The demand set `L_e` of the `k`-th edge of node `n`. -/
def lE (n k : Nat) : BS := R.E.edgeL R.Lv R.Sp n ((R.E.nd n).edges.getD k none)

/-- The demand after node `n`. -/
def outN (n : Nat) : BS := R.E.outL R.Lv R.Sp n

/-- The unit `u` is a role of an individual end contract (B3.5.1): a declared alias, or a declared
independent value. -/
def indivDecl (u : Nat) : Bool :=
  if u < C.S.nA then C.Γ.alias.contains u else (C.indepW (u - C.S.nA)).isSome

/-- The candidates for an individual end on the `k`-th edge of node `n` (B3.5.5, items 1–3): units
required before `n` or created by it, not required on the edge, not ended by `n` itself. -/
def ending (n k : Nat) : List Nat :=
  let lv := R.Lv.getD n (BS.none C.nU)
  let l := lE R n k
  let d := C.defs n
  let kl := C.kills n
  (List.range C.nU).filter fun u => (lv.mem u || d.contains u) && !l.mem u && !kl.contains u

/-- The **cohort** of the `k`-th edge of node `n` (B3.5.5): the candidates present after `n` whose
class on the edge is an individual end. -/
def cohort (n k : Nat) : List Nat :=
  match C.fout n with
  | some F => (C.ending R n k).filter fun u => C.present F u && C.cls F u == .indiv
  | none => []

/-- The candidates of a declared individual contract whose binding after `n` is unresolved: an
individual end would be conditional (B3.5.2). -/
def unresolvedEnd (n k : Nat) : List Nat :=
  match C.fout n with
  | some F => (C.ending R n k).filter fun u =>
      C.indivDecl u && if u < C.S.nA then F.a.getD u .absent == .top
        else F.p.getD (u - C.S.nA) .absent == .top
  | none => []

/-- The request of the individual end of unit `u` (B3.5.1): O3 for an authority role, O12 with
its declared witness for an independent value. -/
def request (u : Nat) : POp :=
  if u < C.S.nA then .iRelease u
  else .iEndUse (u - C.S.nA) ((C.indepW (u - C.S.nA)).getD .root)

/-- The support closure of the single unit `a` after node `n`. -/
def reachFrom (n a : Nat) : BS := R.E.closeT (R.E.nd n).sa R.Sp (BS.ofList C.nU [a])

/-- The precedence after node `n` (B3.5.6), given the support closures `cl` of the requests: the
end of `a` precedes the end of `b` when keeping or ending `a` requires `b` along the support
relation on the edge, suspended-route support included. No self-edge. -/
def prec (cl : List (Nat × BS)) (a b : Nat) : Bool :=
  a != b && match cl.lookup a with
    | some s => s.mem b
    | none => false

/-- The canonical creation rank of a unit (B3.5.6): the ordinal of its creation site, then its
position among the results. -/
def rank (u : Nat) : Nat × Nat :=
  if u < C.S.nA then (C.S.nodeA u, u) else (C.S.nodeP (u - C.S.nA), u)

/-- `u` has a greater canonical creation rank than `v`. -/
def rankGt (u v : Nat) : Bool :=
  let (a, b) := C.rank u
  let (c, d) := C.rank v
  a > c || (a == c && b > d)

/-- The unit of greatest rank in a list. -/
def maxRank : List Nat → Option Nat
  | [] => none
  | u :: us => match maxRank us with
    | none => some u
    | some v => if C.rankGt u v then some u else some v

/-- The order of a cohort (B3.5.6): repeatedly, among the requests no remaining request must
precede, the one of greatest canonical creation rank; an error with the remaining requests when
the precedence has a cycle. -/
def orderF (cl : List (Nat × BS)) : Nat → List Nat → List Nat → Except (List Nat) (List Nat)
  | 0, _, acc => .ok acc.reverse
  | f + 1, rem, acc =>
    if rem = [] then .ok acc.reverse else
    match C.maxRank (rem.filter fun b => !rem.any fun a => prec cl a b) with
    | none => .error rem
    | some u => orderF cl f (rem.erase u) (u :: acc)

/-- The order of the cohort of the `k`-th edge of node `n` (B3.5.6). -/
def order (n k : Nat) : Except (List Nat) (List Nat) :=
  let c := C.cohort R n k
  C.orderF (c.map fun a => (a, C.reachFrom R n a)) c.length c []

/-- The units listed by a diagnostic, by increasing rank. -/
def roles (us : List Nat) : List URole :=
  ((List.range C.nU).filter (· ∈ us)).map C.role

/-- The units required by node `n` whose binding before it is not a live one: ended or dead roles,
then unresolved or absent ones. -/
def badUse (n : Nat) : List Nat × List Nat :=
  match C.fin n with
  | some F =>
    let us := C.uses n
    (us.filter fun u => if u < C.S.nA then F.a.getD u .absent == .ended
        else F.p.getD (u - C.S.nA) .absent == .dead,
     us.filter fun u => if u < C.S.nA then
        (match F.a.getD u .absent with | .frame | .place .. | .ended => false | _ => true)
        else (match F.p.getD (u - C.S.nA) .absent with | .live | .dead => false | _ => true))
  | none => ([], [])

/-- The route witnesses of node `n` that do not resolve to a role (B3.2.2). -/
def badRoute (n : Nat) : Bool :=
  let none? (p : Nat) (w : Route) := (C.S.provider p w).isNone
  match (C.node n).op with
  | .store _ p w | .endUse p w => none? p w
  | .transfer s d w dw => none? s w || none? d dw
  | _ => false

/-- The use errors of node `n` (B3.5.2): a use of an ended role, an unresolved use or route. -/
def useErr (n : Nat) : Option FErr :=
  let (ended, unres) := C.badUse n
  if ended ≠ [] then some (.usedAfterEnd (C.roles ended))
  else if unres ≠ [] then some (.unresolved (C.roles unres))
  else if C.badRoute n then some (.unresolved [])
  else none

/-- The demand errors of node `n` (B3.5.4): a role required after its end, a role created while
still required. -/
def nodeErr (n : Nat) : Option FErr :=
  let out := outN R n
  let lv := R.Lv.getD n (BS.none C.nU)
  let after := (C.kills n).filter out.mem
  let multi := (C.defs n).filter lv.mem
  if after ≠ [] then some (.usedAfterEnd (C.roles after))
  else if multi ≠ [] then some (.multiplicity (C.roles multi))
  else none

/-- The formation errors of the `k`-th edge of node `n` (B3.5.1, B3.5.2, B3.5.6). -/
def edgeErr (n k : Nat) : Option FErr :=
  let un := C.unresolvedEnd R n k
  let owned := (C.cohort R n k).filter fun u =>
    C.S.nA ≤ u && C.S.owned (u - C.S.nA) ≠ []
  if un ≠ [] then some (.unresolved (C.roles un))
  else if owned ≠ [] then some (.ownedDeath (C.roles owned))
  else match C.order R n k with
    | .error rem => some (.cyclicCohort (C.roles rem))
    | .ok _ => none

/-- The reachable nodes. -/
def reach : List Nat := (List.range C.G.length).filter fun n => (C.fin n).isSome

/-- The first formation error of the canonical plan: the use errors in node order, then the
demand errors in node order, then the edge errors in node and edge order. -/
def check : Option FErr :=
  (C.reach.findSome? C.useErr).orElse fun _ =>
  (C.reach.findSome? (C.nodeErr R)).orElse fun _ =>
  C.reach.findSome? fun n => (List.range (C.edges n).length).findSome? (C.edgeErr R n)

/-- The designated requests of every edge, in node order then edge order: `(n, k, requests)`. -/
def plan : List (Nat × Nat × List POp) :=
  C.reach.flatMap fun n => (List.range (C.edges n).length).filterMap fun k =>
    match C.order R n k with
    | .ok (u :: us) => some (n, k, (u :: us).map C.request)
    | _ => none

end Ctx

/-- The plan with the chain `ops` inserted on the `k`-th edge of node `n` (B3.5.5): new nodes are
appended; the edge is redirected to the first of them and the last continues to the former target,
or ends the plan on an edge to the landing. -/
def insertChain (G : Graph) (n k : Nat) (ops : List POp) : Graph :=
  let b := G.length
  let node := G.getD n ⟨.skip, []⟩
  let tgt : List Nat := (node.succ[k]?).toList
  let succ' := if node.succ = [] then [b] else node.succ.set k b
  let chain := (List.range ops.length).map fun i =>
    (⟨ops.getD i .skip, if i + 1 < ops.length then [b + i + 1] else tgt⟩ : Node)
  (G.set n { node with succ := succ' }) ++ chain

/-- The plan with all designated chains inserted. -/
def insertEnds (G : Graph) (cs : List (Nat × Nat × List POp)) : Graph :=
  cs.foldl (fun H c => insertChain H c.1 c.2.1 c.2.2) G

/-- The designation context of a canonical plan. -/
def Graph.ctx (G : Graph) (Γ : Contract) (pol : SuspPolicy) : Ctx :=
  ⟨G.stat, G, Γ, flowIn G, pol⟩

/-- The designated plan of a canonical plan, or its first formation error. -/
def designateC (G : Graph) (Γ : Contract) (pol : SuspPolicy) : Except FErr Graph :=
  let C := G.ctx Γ pol
  let R := C.res
  match C.check R with
  | some e => .error e
  | none => .ok (insertEnds G (C.plan R))

/-- The **designated plan** of a base plan under its contracts (B3.1.1, B3.5): computed on the
canonical form and renamed back; the suspended route read according to `pol` (`cond` is the rule).
No kernel step, precondition or judgment is read. -/
def designateP (pol : SuspPolicy) (G : Graph) (Γ : Contract) : Except FErr Graph :=
  if !Formed G Γ then .error .malformed else
  let σa := fun u => G.sitesA.getD u u
  let σp := fun u => G.sitesP.getD u u
  match designateC G.canon (Γ.canon G) pol with
  | .error e => .error (e.ren σa σp)
  | .ok H => .ok (H.ren σa σp)

/-- The designated plan under the rule (B3.5). -/
def designate (G : Graph) (Γ : Contract) : Except FErr Graph := designateP .cond G Γ

/-- The operations met from the entry by following the first successor, at most `f` nodes: the
designated plan of a straight-line base plan. -/
def Graph.lineF (G : Graph) : Nat → Nat → List POp
  | 0, _ => []
  | f + 1, n => match G[n]? with
    | some nd => nd.op :: match nd.succ with
      | m :: _ => Graph.lineF G f m
      | [] => []
    | none => []

/-- The operations of a straight-line plan, in order. -/
def Graph.line (G : Graph) : List POp := G.lineF G.length 0

/-- A straight-line base plan: each node continues to the next one, the last ends the plan. -/
def Graph.ofLine (ops : List POp) : Graph :=
  (List.range ops.length).map fun i =>
    ⟨ops.getD i .skip, if i + 1 < ops.length then [i + 1] else []⟩

end Ern.ControlFlow.B3
