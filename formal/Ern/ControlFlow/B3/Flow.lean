import Ern.ControlFlow.B3.Plan

/-!
# B3 — static structure and the structural flow `Flow0`

Exploratory formalization of block B3 of the control flow design text, sections B3.2.3 and
B3.5.2. The design text is not normative; the frozen specifications prevail.

The functions of this module take a plan in canonical form (`Graph.canon`): the authority roles are
`0, …, nA - 1` and the place roles `0, …, nP - 1`, by creation rank.

* `PInfo`, `AInfo`, `Graph.pinfo`, `Graph.ainfo`: the static structure declared by the creation
  sites: parents, root authorities, owners of allocated units, origins and footprints.
* `HF`, `PF`, `FS`: the facts of `Flow0` on one edge: for each authority role, absent, held by the
  frame, held by a place with its recorded route, ended, or unresolved; for each place role,
  absent, live, dead or unresolved; the possible anchors of each place.
* `flowStep`: the structural effect announced by an operation (B3.5.2), never its legality.
* `flowIn`: `Flow0` before each node, the least solution of the forward equations.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-! ## Lists used as finite maps -/

/-- The list `l` with the element at `i` replaced by `f` of it. -/
def modAt {α : Type} (l : List α) (i : Nat) (f : α → α) : List α :=
  l.modify i f

/-- The `i`-th element of `l`, `d` if absent. -/
abbrev at! {α : Type} (l : List α) (i : Nat) (d : α) : α := l.getD i d

/-! ## Static structure -/

/-- What the creation site of a place role declares (S1 §40, §71, §72): its structural parent, its
root authority role when it is a root, the owner place of an allocated unit root, and the node of
its creation site. -/
structure PInfo where
  parent : Option Nat
  root : Option Nat
  owner : Option Nat
  node : Nat
deriving DecidableEq, Repr

/-- What the creation site of an authority role declares (S1 §42, §60): its origin role, the place
roles of its footprint as written at the site (the root place for a root authority), and the node
of its creation site. -/
structure AInfo where
  origin : Option Nat
  region : List Nat
  isRoot : Bool
  node : Nat
deriving DecidableEq, Repr

/-- The place roles created by node `i`, with their declarations. -/
def POp.pinfos (i : Nat) : POp → List PInfo
  | .enter ls => ls.map fun e => ⟨e.parent, e.root, none, i⟩
  | .alloc _ ow sh => sh.map fun e => ⟨e.parent, e.root, if e.parent.isNone then some ow else none, i⟩
  | _ => []

/-- The authority roles created by node `i`, with their declarations. -/
def POp.ainfos (i : Nat) : POp → List AInfo
  | .enter ls => ls.filterMap fun e => e.root.map fun _ => ⟨none, [e.place], true, i⟩
  | .alloc _ _ sh => sh.filterMap fun e => e.root.map fun _ => ⟨none, [e.place], true, i⟩
  | .derive _ s rg _ => [⟨some s, rg, false, i⟩]
  | _ => []

/-- The declarations of the place roles, by creation rank. -/
def Graph.pinfo (G : Graph) : List PInfo :=
  (List.range G.length).flatMap fun i => (G.getD i ⟨.skip, []⟩).op.pinfos i

/-- The declarations of the authority roles, by creation rank. -/
def Graph.ainfo (G : Graph) : List AInfo :=
  (List.range G.length).flatMap fun i => (G.getD i ⟨.skip, []⟩).op.ainfos i

/-- Static views of a canonical plan. -/
structure Stat where
  nA : Nat
  nP : Nat
  pi : List PInfo
  ai : List AInfo

/-- The static views of a canonical plan. -/
def Graph.stat (G : Graph) : Stat :=
  ⟨G.sitesA.length, G.sitesP.length, G.pinfo, G.ainfo⟩

namespace Stat
variable (S : Stat)

/-- The structural parent of place role `p` (S1 §40). -/
def parent (p : Nat) : Option Nat := (S.pi.getD p ⟨none, none, none, 0⟩).parent

/-- The children of place role `p`, in creation order (S1 §63.2). -/
def kids (p : Nat) : List Nat := (List.range S.nP).filter fun q => S.parent q == some p

/-- `q` is `p` or one of its structural descendants (S1 §40, `partOf`), within `n` steps. -/
def under : Nat → Nat → Nat → Bool
  | 0, q, p => q == p
  | n + 1, q, p => q == p || match S.parent q with
    | some r => under n r p
    | none => false

/-- `q` is `p` or a structural part of `p` (S1 §40). -/
def partOf (q p : Nat) : Bool := S.under S.nP q p

/-- The places of the value at `p`: `p` and its parts. -/
def subtree (p : Nat) : List Nat := (List.range S.nP).filter fun q => S.partOf q p

/-- The leaves of the value at `p` (S1 §40, `footprint`). -/
def leaves (p : Nat) : List Nat := (S.subtree p).filter fun q => S.kids q == []

/-- The root place of place role `p`, within `n` steps (S1 §40). -/
def rootPF : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => match S.parent p with
    | some r => rootPF n r
    | none => p

/-- The root place of place role `p` (S1 §40). -/
def rootP (p : Nat) : Nat := S.rootPF S.nP p

/-- The root authority role of the root place of `p` (S1 §40, `RootHeld`). -/
def rootA (p : Nat) : Option Nat := (S.pi.getD (S.rootP p) ⟨none, none, none, 0⟩).root

/-- The place owning the allocated unit whose root is `u` (S1 §71). -/
def ownerOf (u : Nat) : Option Nat := (S.pi.getD u ⟨none, none, none, 0⟩).owner

/-- Places owned, directly or transitively, by the value at `p` (S1 §40, `OwnedIn`), as declared
by the allocation sites, within `n` steps. -/
def ownedF : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, p => (List.range S.nP).flatMap fun u =>
      match S.ownerOf u with
      | some o => if S.partOf o p then S.subtree u ++ ownedF n u else []
      | none => []

/-- Places owned, directly or transitively, by the value at `p` (S1 §40, `OwnedIn`). -/
def owned (p : Nat) : List Nat := S.ownedF S.nP p

/-- The places that die with `free p` (S1 §70, `FreedPlace`). -/
def freed (p : Nat) : List Nat := S.subtree p ++ S.owned p

/-- The origin role of authority role `a` (S1 §42). -/
def orig (a : Nat) : Option Nat := (S.ai.getD a ⟨none, [], false, 0⟩).origin

/-- `a` is a root authority role (S1 §40, §42). -/
def isRoot (a : Nat) : Bool := (S.ai.getD a ⟨none, [], false, 0⟩).isRoot

/-- The leaves covered by authority role `a` (S1 §42): the region of its derivation, or the leaves
of its root place. -/
def fp (a : Nat) : List Nat :=
  let i := S.ai.getD a ⟨none, [], false, 0⟩
  if i.isRoot then i.region.flatMap S.leaves else i.region

/-- The strict ancestors of authority role `a` along its origin roles (S1 §42), within `n`
steps. -/
def chainF : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, a => match S.orig a with
    | some o => o :: chainF n o
    | none => []

/-- The strict ancestors of authority role `a` along its origin roles (S1 §42). -/
def chain (a : Nat) : List Nat := S.chainF S.nA a

/-- The node of the creation site of authority role `a`. -/
def nodeA (a : Nat) : Nat := (S.ai.getD a ⟨none, [], false, 0⟩).node

/-- The node of the creation site of place role `p`. -/
def nodeP (p : Nat) : Nat := (S.pi.getD p ⟨none, none, none, 0⟩).node

/-- The authority role of the `Modify` witness over place `p` along route `w` (B3.2.2): the
designated role, or the root authority of `p`. -/
def provider (p : Nat) : Route → Option Nat
  | .via r => some r
  | .root => S.rootA p

/-- The part of `dst` corresponding to the part `r` of `src` (S1 §63.2), by position among the
children, within `n` steps. -/
def corrF : Nat → Nat → Nat → Nat → Option Nat
  | 0, src, dst, r => if r = src then some dst else none
  | n + 1, src, dst, r => if r = src then some dst else
      match S.parent r with
      | some q => (corrF n src dst q).bind fun q' =>
          (S.kids q')[(S.kids q).idxOf r]?
      | none => none

/-- The part of `dst` corresponding to the part `r` of `src` (S1 §63.2). -/
def corr (src dst r : Nat) : Nat := (S.corrF S.nP src dst r).getD dst

end Stat

/-! ## Facts of `Flow0` -/

/-- The holder entry of an authority role on an edge (B3.2.3, B3.5.2): not yet created, held by the
frame, held by a place with its recorded route, ended, or unresolved (`top`). -/
inductive HF where
  | absent
  | frame
  | place (p : Nat) (w : Route)
  | ended
  | top
deriving DecidableEq, Repr

/-- The status of a place role on an edge (B3.5.2): not yet created, live, dead, or unresolved. -/
inductive PF where
  | absent
  | live
  | dead
  | top
deriving DecidableEq, Repr

/-- Join of two holder entries (B3.5.2, B3.2.3): a common entry, otherwise unresolved. -/
def HF.join (x y : HF) : HF := if x = y then x else .top

/-- Join of two place statuses. -/
def PF.join (x y : PF) : PF := if x = y then x else .top

/-- The facts of `Flow0` on a reachable edge: holder entries of the authority roles, statuses of
the place roles, possible anchors of the places (B3.5.2). -/
structure FS where
  a : List HF
  p : List PF
  d : List (List Nat)
deriving DecidableEq, Repr

/-- The union of two lists of roles, without duplicates added. -/
def union (l m : List Nat) : List Nat := l ++ m.filter (· ∉ l)

/-- Join of reachable facts, pointwise. -/
def FS.join (F G : FS) : FS :=
  ⟨List.zipWith HF.join F.a G.a, List.zipWith PF.join F.p G.p, List.zipWith union F.d G.d⟩

/-- Join of possibly unreachable facts: `none` (unreachable) is the identity. -/
def ojoin : Option FS → Option FS → Option FS
  | none, y => y
  | x, none => x
  | some F, some G => some (F.join G)

/-- The facts at the entry of a plan: no role is created. -/
def FS.init (S : Stat) : FS :=
  ⟨List.replicate S.nA .absent, List.replicate S.nP .absent, List.replicate S.nP []⟩

/-- The authority roles held, according to `F`, within one of the places `ps`. -/
def FS.heldIn (F : FS) (ps : List Nat) : List Nat :=
  (List.range F.a.length).filter fun x => match F.a.getD x .absent with
    | .place r _ => r ∈ ps
    | _ => false

namespace FS

/-- Authority roles `xs` ended. -/
def endA (F : FS) (xs : List Nat) : FS :=
  { F with a := (List.range F.a.length).map fun x =>
      if x ∈ xs then (match F.a.getD x .absent with | .absent => .absent | .top => .top | _ => .ended)
      else F.a.getD x .absent }

/-- Place roles `ps` dead, their anchors removed. -/
def endP (F : FS) (ps : List Nat) : FS :=
  { F with
    p := (List.range F.p.length).map fun q =>
      if q ∈ ps then (match F.p.getD q .absent with | .absent => .absent | .top => .top | _ => .dead)
      else F.p.getD q .absent
    d := (List.range F.d.length).map fun q => if q ∈ ps then [] else F.d.getD q [] }

end FS

/-- The structural effect announced by an operation on the facts of `Flow0` (B3.5.2, B3.3.1):
creations, holder changes, explicit and structural ends, anchors. No legality is read. -/
def flowStep (S : Stat) (op : POp) (F : FS) : FS :=
  match op with
  | .skip | .read .. | .write .. => F
  | .enter ls =>
    { F with
      a := ls.foldl (fun a e => match e.root with | some r => a.set r .frame | none => a) F.a
      p := ls.foldl (fun p e => p.set e.place .live) F.p }
  | .alloc _ ow sh =>
    { F with
      a := sh.foldl (fun a e => match e.root with | some r => a.set r (.place ow .root) | none => a) F.a
      p := sh.foldl (fun p e => p.set e.place .live) F.p }
  | .derive r _ _ _ => { F with a := F.a.set r .frame }
  | .store a p w => { F with a := F.a.set a (.place p w) }
  | .release a | .iRelease a => F.endA [a]
  | .transfer s d _ dw =>
    let src := S.subtree s
    { F with
      a := F.a.map fun h => match h with
        | .place r w => if r ∈ src then .place (S.corr s d r) dw else .place r w
        | h => h
      d := (List.range F.d.length).map fun q =>
        if q ∈ src then [] else
          union (F.d.getD q []) (src.flatMap fun r => if S.corr s d r = q then F.d.getD r [] else []) }
  | .depend q x => { F with d := modAt F.d q fun l => union l [x] }
  | .endUse p _ | .iEndUse p _ =>
    let dead := S.owned p
    let deadA := F.heldIn (S.subtree p ++ dead) ++ dead.filterMap S.rootA
    let F' := (F.endA deadA).endP dead
    { F' with d := (List.range F'.d.length).map fun q => if q ∈ S.subtree p then [] else F'.d.getD q [] }
  | .free p _ =>
    let dead := S.freed p
    let deadA := F.heldIn dead ++ dead.filterMap S.rootA ++
      (List.range S.nA).filter fun x => (S.fp x).any (· ∈ dead)
    (F.endA deadA).endP dead
  | .exit => (F.endA (List.range S.nA)).endP (List.range S.nP)

/-- The facts after node `n` when its entry facts are `F`. -/
def outF (S : Stat) (G : Graph) (n : Nat) (F : Option FS) : Option FS :=
  F.map (flowStep S (G.getD n ⟨.skip, []⟩).op)

/-- One round of the forward equations of `Flow0` (B3.5.2): the entry facts of node `n` join the
initial facts (for the entry node) and the facts after every predecessor. -/
def flowRound (S : Stat) (G : Graph) (In : List (Option FS)) : List (Option FS) :=
  (List.range G.length).map fun n =>
    (List.range G.length).foldl (fun acc m =>
      if n ∈ (G.getD m ⟨.skip, []⟩).succ then ojoin acc (outF S G m (In.getD m none)) else acc)
      (if n = 0 then some (FS.init S) else none)

/-- Iterate `f` from `x` at most `k` times, stopping at the first fixed point. -/
def iterFix {α : Type} [DecidableEq α] (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => if f x = x then x else iterFix f k (f x)

/-- A bound on the number of rounds of `Flow0`: each round that changes the facts raises one of
finitely many components (B3.5.2). -/
def flowBound (S : Stat) (G : Graph) : Nat :=
  G.length * (2 + 2 * S.nA + 2 * S.nP + S.nP * S.nA) + 1

/-- `Flow0` before each node (B3.5.2): the forward equations iterated from the unreachable facts. -/
def flowIn (G : Graph) : List (Option FS) :=
  let S := G.stat
  iterFix (flowRound S G) (flowBound S G) (List.replicate G.length none)

end Ern.ControlFlow.B3
