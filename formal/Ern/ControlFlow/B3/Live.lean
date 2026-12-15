import Ern.ControlFlow.B3.Flow

/-!
# B3 — demands, supports and the joint least solution of the backward equations

Exploratory formalization of block B3 of the control flow design text, sections B3.5.1, B3.5.3
and B3.5.4. The design text is not normative; the frozen specifications prevail.

A **unit** is a role of either sort: the authority role `x` is the unit `x`, the place role `q` is
the unit `nA + q`. Sets of units are boolean vectors of length `nA + nP`.

* `UCls`, `Ctx.clsA`, `Ctx.cls`: the end class of a unit on an edge (B3.5.1).
* `Ctx.uses`, `Ctx.defs`, `Ctx.kills`, `Ctx.persist`: the demands, definitions and ends of a node
  (B3.5.3, B3.5.4).
* `Ctx.sup`: the support relation on an edge (B3.5.3): origin chain, recorded route, joint end of
  an independent value, dependency, and the suspended-route support when it is established.
* `Ctx.suspends`: the structural condition of the suspended route (B3.5.3).
* `Ctx.round`, `Ctx.solve`: the backward equations and the suspended-route facts, solved jointly
  from bottom (B3.5.4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-! ## Boolean vectors as finite sets -/

/-- A finite set of units, as a boolean vector. -/
abbrev BS := List Bool

/-- The empty set of `n` units. -/
def BS.none (n : Nat) : BS := List.replicate n false

/-- The set of the units of `xs` among `n` units. -/
def BS.ofList (n : Nat) (xs : List Nat) : BS := (List.range n).map fun i => xs.contains i

/-- Membership. -/
def BS.mem (s : BS) (i : Nat) : Bool := s.getD i false

/-- Union; a missing position is `false`. -/
def BS.or : BS → BS → BS
  | [], t => t
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a || b) :: BS.or s t

/-- Difference; a missing position is `false`. -/
def BS.diff : BS → BS → BS
  | [], _ => []
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a && !b) :: BS.diff s t

/-- The members of a set, increasing. -/
def BS.elems (s : BS) : List Nat := (List.range s.length).filter s.mem

/-- One step of the support closure: `X` and the supports of its members. -/
def closeStep (n : Nat) (sup : Nat → List Nat) (X : BS) : BS :=
  X.or (BS.ofList n (X.elems.flatMap sup))

/-- The least set containing `X` and closed under `sup` (B3.5.4, `close`), by `n` steps on `n`
units. -/
def close (n : Nat) (sup : Nat → List Nat) (X : BS) : BS := Nat.repeat (closeStep n sup) n X

/-- How the suspended-route support is read (B3.5.3). `cond` is the rule; `none` and `noReq`
serve only the contrasts of the witness modules: no suspended-route support at all, or the support
established on the edge that follows the creation of `c` without the premise that `x` is still
required there. -/
inductive SuspPolicy where
  | cond
  | none
  | noReq
deriving DecidableEq, Repr

/-- The end class of a unit on an edge (B3.5.1): an individual end, a constituent of the
independent value at a place, or no early individual end. -/
inductive UCls where
  | indiv
  | member (q : Nat)
  | structural
deriving DecidableEq, Repr

/-- What the designation of a canonical plan reads: its static structure, its contract, `Flow0`
before each node, and the reading of the suspended route. -/
structure Ctx where
  S : Stat
  G : Graph
  Γ : Contract
  In : List (Option FS)
  pol : SuspPolicy

namespace Ctx
variable (C : Ctx)

/-- The number of units. -/
def nU : Nat := C.S.nA + C.S.nP

/-- The unit of place role `q`. -/
def pu (q : Nat) : Nat := C.S.nA + q

/-- The node `n`. -/
def node (n : Nat) : Node := C.G.getD n ⟨.skip, []⟩

/-- The facts before node `n`, `none` if it is unreachable. -/
def fin (n : Nat) : Option FS := C.In.getD n none

/-- The facts after node `n`. -/
def fout (n : Nat) : Option FS := outF C.S C.G n (C.fin n)

/-- The declared witness of the independent value at place role `q` (B3.5.1). -/
def indepW (q : Nat) : Option Route := (C.Γ.indep.find? (·.1 == q)).map (·.2)

/-- The independent value enclosing place role `p`, the first declared (B3.5.1). -/
def indepOf (p : Nat) : Option Nat :=
  (C.Γ.indep.find? fun e => C.S.partOf p e.1).map (·.1)

/-- The end class of authority role `x` on an edge with facts `F` (B3.5.1): `FrameAlias` while held
by the frame, `StoredAliasResidual` while held by a place under the residual permission, a
constituent of an enclosing independent value otherwise, else `StructuralOrExplicit`. A root is
never ended locally (S1 §62.1). -/
def clsA (F : FS) (x : Nat) : UCls :=
  if C.S.isRoot x then .structural else
  match F.a.getD x .absent with
  | .frame => if C.Γ.alias.contains x then .indiv else .structural
  | .place p _ =>
    if C.Γ.alias.contains x && C.Γ.residual.contains x then .indiv else
    match C.indepOf p with
    | some q => .member q
    | none => .structural
  | _ => .structural

/-- The end class of unit `u` on an edge with facts `F` (B3.5.1). -/
def cls (F : FS) (u : Nat) : UCls :=
  if u < C.S.nA then C.clsA F u
  else if (C.indepW (u - C.S.nA)).isSome then .indiv else .structural

/-- Unit `u` is present on an edge with facts `F`: a created and not ended authority role with a
resolved holder entry, or a live place role (B3.5.2). -/
def present (F : FS) (u : Nat) : Bool :=
  if u < C.S.nA then
    match F.a.getD u .absent with
    | .frame | .place .. => true
    | _ => false
  else F.p.getD (u - C.S.nA) .absent == .live

/-- The units of the provider of the witness over place `p` along route `w` (B3.2.2). -/
def provU (p : Nat) (w : Route) : List Nat := (C.S.provider p w).toList

/-- The place units of the values that contain one of the leaves `ls`: each leaf and its
structural ancestors (B3.5.3, `ValueUse`). -/
def valueU (ls : List Nat) : List Nat :=
  ((List.range C.S.nP).filter fun q => ls.any fun l => C.S.partOf l q).map C.pu

/-- The authority roles held within the value at `p`, according to `F`. -/
def heldU (F : FS) (p : Nat) : List Nat := F.heldIn (C.S.subtree p)

/-- The demands of operation `op` before it, with facts `F` (B3.5.3): the authority exercised and
the witnesses of its routes (`AuthorityUse`), the values it reads or transports (`ValueUse`), the
anchor it attaches (`DependencyUse`), and the operands of an explicit end (`ClosingUse`). A `store`
or a `write` replaces the content of its target: it is no use of the value there. The authorities
that an explicit O12, O13 or O7 ends jointly are not demands of it (B3.5.5, item 3). -/
def usesOp (F : FS) : POp → List Nat
  | .skip | .enter _ | .exit => []
  | .alloc pr ow _ =>
    C.valueU (C.S.leaves pr) ++ (C.S.rootA pr).toList ++ (C.S.rootA ow).toList
  | .derive _ s _ _ => [s]
  | .store a p w => a :: C.provU p w
  | .release a | .iRelease a => [a]
  | .transfer s d w dw =>
    C.provU s w ++ C.provU d dw ++ C.valueU (C.S.leaves s) ++ C.heldU F s
  | .read a ls => a :: C.valueU ls
  | .write a _ => [a]
  | .depend q x => [C.pu q, x]
  | .endUse p w | .iEndUse p w => C.pu p :: C.provU p w
  | .free p _ => C.pu p :: (C.S.rootA p).toList

/-- The units created by operation `op` (B3.5.4, `Def`). -/
def defsOp (op : POp) : List Nat := op.newA ++ op.newP.map C.pu

/-- The units ended by operation `op` before it, with facts `F` (B3.5.4, `Kill`): the explicit
end, the joint ends of O12, O13 and O7 (S1 §69, §70, §73). -/
def killsOp (F : FS) : POp → List Nat
  | .release a | .iRelease a => [a]
  | .endUse p _ | .iEndUse p _ =>
    let dead := C.S.owned p
    C.heldU F p ++ F.heldIn dead ++ dead.filterMap C.S.rootA ++ (C.S.subtree p ++ dead).map C.pu
  | .free p _ =>
    let dead := C.S.freed p
    F.heldIn dead ++ dead.filterMap C.S.rootA ++
      ((List.range C.S.nA).filter fun x => (C.S.fp x).any (· ∈ dead)) ++ dead.map C.pu
  | .exit => List.range C.nU
  | _ => []

/-- The lifetime demands before a node with facts `F` (B3.5.4, `Persist`): the anchors of the live
places (B3.5.3, `DependencyUse`), and every present authority role with no early individual end,
until its explicit or structural end (B3.5.3). The storage of a place is not an end unit: its
death is the structural effect of `Flow0`. -/
def persistF (F : FS) : List Nat :=
  ((List.range C.S.nP).filter fun q => F.p.getD q .absent == .live).flatMap (F.d.getD · []) ++
  (List.range C.S.nA).filter fun u => C.present F u && C.cls F u == .structural

/-- The demands of node `n` (B3.5.3). -/
def uses (n : Nat) : List Nat :=
  match C.fin n with
  | some F => C.usesOp F (C.node n).op
  | none => []

/-- The units created by node `n`. -/
def defs (n : Nat) : List Nat := C.defsOp (C.node n).op

/-- The units ended by node `n`. -/
def kills (n : Nat) : List Nat :=
  match C.fin n with
  | some F => C.killsOp F (C.node n).op
  | none => []

/-- The lifetime demands before node `n`. -/
def persist (n : Nat) : List Nat :=
  match C.fin n with
  | some F => C.persistF F
  | none => []

/-- The **structural condition of the suspended route** (B3.5.3), with facts `F`: `x` is held by
a place `h` whose recorded route exercises `Modify` through a role `r`, or through the root; `c`
derives, directly or transitively, from `r`; and the footprint of `c` contains the leaf `h`. -/
def suspends (F : FS) (c x : Nat) : Bool :=
  c != x && c < C.S.nA && x < C.S.nA &&
  match F.a.getD x .absent with
  | .place h w => match C.S.provider h w with
    | some r => (C.S.chain c).contains r && (C.S.fp c).contains h
    | none => false
  | _ => false

/-- The authority roles through which the declared witness of the independent value at `q`
exercises its `Modify` right: the provider of the witness and its origin chain (S1 §69.2). -/
def witnessChain (q : Nat) (w : Route) : List Nat :=
  (C.S.provider q w).toList.flatMap fun r => r :: C.S.chain r

/-- The supports of unit `u` on an edge with facts `F` other than the suspended route (B3.5.3,
`Support_e`): the units that keeping or ending `u` requires. For an authority role: its origin, the
provider of its recorded route, the independent value it is a constituent of, and, for a derived
role, the independent values whose leaves it covers, unless it is on the witness chain of that
value (S1 §69.2). For an independent value: the provider of its declared witness, its anchors, its
root authority and the origins of its constituents (S1 §62.3). -/
def supStatic (F : FS) (u : Nat) : List Nat :=
  if u < C.S.nA then
    (C.S.orig u).toList ++
    (match F.a.getD u .absent with
      | .place p w => C.provU p w ++ (match C.clsA F u with
          | .member q => [C.pu q]
          | _ => [])
      | _ => []) ++
    ((C.Γ.indep.filter fun e => !C.S.isRoot u && !(C.witnessChain e.1 e.2).contains u &&
        (C.S.leaves e.1).any fun l => (C.S.fp u).contains l).map
      fun e => C.pu e.1)
  else
    let q := u - C.S.nA
    (match C.indepW q with
      | some w => C.provU q w
      | none => []) ++
    (C.S.subtree q).flatMap (F.d.getD · []) ++ (C.S.rootA q).toList ++
    ((List.range C.S.nA).filter fun x => C.clsA F x == .member q).filterMap C.S.orig

end Ctx

/-- The support table of an edge (B3.5.3): for each unit, its supports other than the suspended
route, and the roles whose recorded route it suspends. -/
structure STab where
  st : List (List Nat)
  su : List (List Nat)
deriving DecidableEq, Repr

namespace Ctx
variable (C : Ctx)

/-- The support table of an edge with facts `F`. -/
def stab (F : FS) : STab :=
  ⟨(List.range C.nU).map (C.supStatic F),
   (List.range C.nU).map fun c => (List.range C.S.nA).filter (C.suspends F c)⟩

end Ctx

/-- What designation reads at node `n`: whether it is reachable, the support tables before and
after it, its demands and lifetime demands (`gen`), its definitions and ends (`cut`), and its
edges (B3.5.4). -/
structure NT where
  reach : Bool
  sb : STab
  sa : STab
  gen : BS
  cut : BS
  edges : List (Option Nat)
deriving DecidableEq, Repr

namespace Ctx
variable (C : Ctx)

/-- The successor edges of node `n`: its successors, or one edge to the landing for a node without
successor (B3.5.4: no continuation is required there). -/
def edges (n : Nat) : List (Option Nat) :=
  match (C.node n).succ with
  | [] => [none]
  | l => l.map some

/-- What designation reads at node `n`. -/
def nt (n : Nat) : NT :=
  match C.fin n, C.fout n with
  | some F, some F' =>
    ⟨true, C.stab F, C.stab F', BS.ofList C.nU (C.uses n ++ C.persist n),
     BS.ofList C.nU (C.defs n ++ C.kills n), C.edges n⟩
  | _, _ => ⟨false, ⟨[], []⟩, ⟨[], []⟩, BS.none C.nU, BS.none C.nU, C.edges n⟩

/-- What designation reads at every node. -/
def tab : List NT := (List.range C.G.length).map C.nt

end Ctx

/-- The empty node table. -/
def NT.empty : NT := ⟨false, ⟨[], []⟩, ⟨[], []⟩, [], [], []⟩

/-- The **support relation** on an edge with table `T` (B3.5.3, `Support_e`), given the established
suspended-route facts `Sp`: the static supports, and the suspended routes whose support is
established; none under the contrast policy `none`. -/
def STab.sup (pol : SuspPolicy) (T : STab) (Sp : List BS) (u : Nat) : List Nat :=
  T.st.getD u [] ++ match pol with
    | .none => []
    | _ => (T.su.getD u []).filter (Sp.getD u []).mem

/-- The equations of B3.5.4 on `nU` units and `nA` authority roles, over a node table. -/
structure Eqs where
  nU : Nat
  nA : Nat
  pol : SuspPolicy
  nodeA : Nat → Nat
  T : List NT

namespace Eqs
variable (E : Eqs)

/-- The node table of node `n`. -/
def nd (n : Nat) : NT := E.T.getD n NT.empty

/-- Support closure on an edge with table `T` (B3.5.4, `close_e`). -/
def closeT (T : STab) (Sp : List BS) (X : BS) : BS := close E.nU (T.sup E.pol Sp) X

/-- The demand set `L_e` of the edge from node `n` to `m` (B3.5.4): the closure, with the facts
after `n`, of the demand before `m`; empty towards the landing. -/
def edgeL (Lv Sp : List BS) (n : Nat) : Option Nat → BS
  | none => BS.none E.nU
  | some m => if (E.nd n).reach then E.closeT (E.nd n).sa Sp (Lv.getD m (BS.none E.nU))
      else BS.none E.nU

/-- The demand after node `n` (B3.5.4, `Out`): the union over its edges. -/
def outL (Lv Sp : List BS) (n : Nat) : BS :=
  (E.nd n).edges.foldl (fun acc e => acc.or (E.edgeL Lv Sp n e)) (BS.none E.nU)

/-- The demand before node `n` (B3.5.4, `LiveIn`): the closure, with the facts before `n`, of its
demands, its lifetime demands, and the demand after it less its definitions and ends. -/
def liveIn (Lv Sp : List BS) (n : Nat) : BS :=
  let t := E.nd n
  if t.reach then E.closeT t.sb Sp (t.gen.or ((E.outL Lv Sp n).diff t.cut))
  else BS.none E.nU

/-- The suspended-route facts established by the demands `Lv` (B3.5.3): `c` supports `x` when, on
an edge that follows the creation of `c`, the structural condition holds and `x` is still
required; under the contrast policy `noReq`, without that premise. -/
def suspNew (Lv Sp : List BS) (c : Nat) : BS :=
  let n := E.nodeA c
  let t := E.nd n
  let Ls := t.edges.map (E.edgeL Lv Sp n)
  (List.range E.nA).map fun x =>
    t.reach && (t.sa.su.getD c []).contains x &&
      (E.pol == .noReq || Ls.any (·.mem x))

/-- One round of the joint equations (B3.5.4): the demands before every node, and the
suspended-route facts, kept and extended. -/
def round (st : List BS × List BS) : List BS × List BS :=
  ((List.range E.T.length).map fun n => E.liveIn st.1 st.2 n,
   (List.range E.nA).map fun c => (st.2.getD c (BS.none E.nA)).or (E.suspNew st.1 st.2 c))

/-- The bottom of the joint equations: no demand, no suspended-route fact. -/
def bot : List BS × List BS :=
  (List.replicate E.T.length (BS.none E.nU), List.replicate E.nA (BS.none E.nA))

/-- A bound on the rounds of the joint equations: one per unit and node, and per pair of
authority roles. -/
def bound : Nat := E.T.length * E.nU + E.nA * E.nA + 1

/-- The **joint least solution** of the backward equations and of the suspended-route facts
(B3.5.4), iterated from bottom. -/
def solve : List BS × List BS := iterFix E.round E.bound E.bot

end Eqs

/-- The equations of a designation context. -/
def Ctx.eqs (C : Ctx) : Eqs := ⟨C.nU, C.S.nA, C.pol, C.S.nodeA, C.tab⟩

end Ern.ControlFlow.B3
