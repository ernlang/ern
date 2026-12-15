/-!
# B3 — base plans, structural roles and recorded routes

Exploratory formalization of block B3 of the control flow design text (path-sensitive validity and
end of use), sections B3.1.1, B3.2 and B3.5.2. The design text is not normative; the frozen
specifications prevail.

A base plan is a finite graph of elaborated operations over **structural roles** (B3.2.1): an
authority role or a place role is a label declared by its creation site, never a kernel identity.
Every request that needs a `Modify` witness over a place carries its recorded exercise route
(B3.2.2, B3.2.3). The declared end contracts of the roles are a separate parameter (B3.5.1).

This module imports nothing from the reference: designation reads no kernel step, no
precondition and no judgment (B3.1.1).

* `AMode`, `Route`, `PElem`, `POp`, `Node`, `Graph`: plans and their operations.
* `Contract`: the declared end classes (B3.5.1).
* `POp.ren`, `Graph.ren`, `Contract.ren`: renaming of the role labels.
* `Graph.sitesA`, `Graph.sitesP`: the roles in the order of their creation sites (B3.5.6).
* `Graph.canon`, `Contract.canon`: the roles replaced by their creation rank.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

/-- Mode of a designated derivation (S1 §42, §43). -/
inductive AMode where
  | observe
  | modify
deriving DecidableEq, Repr

/-- The recorded exercise route of a `Modify` witness over a place (B3.2.2, B3.2.3): through the
root authority of the place, or through a designated authority role. -/
inductive Route where
  | root
  | via (r : Nat)
deriving DecidableEq, Repr

/-- One element of a creation shape (S1 §71.1, §72): the place role it creates, its optional
structural parent (a place role of the same shape), and the root authority role it declares when it
has no parent (S1 §40, `RootHeld`). -/
structure PElem where
  place : Nat
  parent : Option Nat
  root : Option Nat
deriving DecidableEq, Repr

/-- An operation of a plan (B3.1.1, B3.2.2). Arguments are role labels (B3.2.1): authority roles
for authorities, place roles for places and leaves.

* `skip`: a control node (test, join, loop header); its successors are the outcomes.
* `enter`, `alloc`: O6 and O14 (S1 §72, §71), creating place roles and root authority roles.
* `derive`: O1 (S1 §60), creating the authority role `res` from `src`.
* `store a p w`: O8 (S1 §65); `w` is the recorded route of the `Modify` witness over `p`
  (B3.2.3).
* `release`: an O3 written by the program (S1 §62).
* `transfer src dst w dw`: O4 (S1 §63) with its source and destination witnesses.
* `read`, `write`: O9, O10 (S1 §66, §67).
* `depend`: O5 (S1 §64).
* `endUse p w`: an O12 written by the program (S1 §69) with its witness.
* `free`: O13 (S1 §70), `auth` being the opaque deallocation parameter.
* `exit`: O7 (S1 §73).
* `iRelease`, `iEndUse`: an O3 or O12 designated by the placement rule (B3.5.1); they never occur
  in a base plan. -/
inductive POp where
  | skip
  | enter (locals : List PElem)
  | alloc (prov owner : Nat) (shape : List PElem)
  | derive (res src : Nat) (region : List Nat) (m : AMode)
  | store (a p : Nat) (w : Route)
  | release (a : Nat)
  | transfer (src dst : Nat) (w dw : Route)
  | read (a : Nat) (ls : List Nat)
  | write (a : Nat) (ls : List Nat)
  | depend (q x : Nat)
  | endUse (p : Nat) (w : Route)
  | free (p auth : Nat)
  | exit
  | iRelease (a : Nat)
  | iEndUse (p : Nat) (w : Route)
deriving DecidableEq, Repr

/-- A node of a plan: its operation and its successors, one per outcome (B3.1.1). A node without
successor ends the plan. -/
structure Node where
  op : POp
  succ : List Nat
deriving DecidableEq, Repr

/-- A plan: a finite graph whose entry is the node 0 (B3.1.1, B3.6.1). The index of a node is its
ordinal in the elaboration (B3.5.6). -/
abbrev Graph := List Node

/-- The declared end contracts of the roles (B3.5.1):

* `alias`: the derived authority roles that are ordinary aliases with an implicit individual end
  (`FrameAlias` while held by the frame);
* `residual`: those of them whose holder declares the passive residual permission
  (`StoredAliasResidual` while held by a place);
* `indep`: the place roles declared independently endable values, with the route of their
  declared place witness (`IndependentValueEnd`).

A role in none of these lists is `StructuralOrExplicit`. -/
structure Contract where
  alias : List Nat
  residual : List Nat
  indep : List (Nat × Route)
deriving DecidableEq, Repr

/-! ## Renaming of role labels -/

/-- A route with its authority role renamed. -/
def Route.ren (σa : Nat → Nat) : Route → Route
  | .root => .root
  | .via r => .via (σa r)

/-- A shape element with its roles renamed. -/
def PElem.ren (σa σp : Nat → Nat) (e : PElem) : PElem :=
  ⟨σp e.place, e.parent.map σp, e.root.map σa⟩

/-- An operation with its authority roles renamed by `σa` and its place roles by `σp`. -/
def POp.ren (σa σp : Nat → Nat) : POp → POp
  | .skip => .skip
  | .enter ls => .enter (ls.map (PElem.ren σa σp))
  | .alloc pr ow sh => .alloc (σp pr) (σp ow) (sh.map (PElem.ren σa σp))
  | .derive r s rg m => .derive (σa r) (σa s) (rg.map σp) m
  | .store a p w => .store (σa a) (σp p) (w.ren σa)
  | .release a => .release (σa a)
  | .transfer s d w dw => .transfer (σp s) (σp d) (w.ren σa) (dw.ren σa)
  | .read a ls => .read (σa a) (ls.map σp)
  | .write a ls => .write (σa a) (ls.map σp)
  | .depend q x => .depend (σp q) (σa x)
  | .endUse p w => .endUse (σp p) (w.ren σa)
  | .free p au => .free (σp p) au
  | .exit => .exit
  | .iRelease a => .iRelease (σa a)
  | .iEndUse p w => .iEndUse (σp p) (w.ren σa)

/-- A plan with its roles renamed; the graph structure is unchanged. -/
def Graph.ren (σa σp : Nat → Nat) (G : Graph) : Graph :=
  G.map fun n => ⟨n.op.ren σa σp, n.succ⟩

/-- A contract with its roles renamed. -/
def Contract.ren (σa σp : Nat → Nat) (Γ : Contract) : Contract :=
  ⟨Γ.alias.map σa, Γ.residual.map σa, Γ.indep.map fun e => (σp e.1, e.2.ren σa)⟩

/-! ## Creation sites -/

/-- The authority roles created by an operation, in result order (B3.5.6). -/
def POp.newA : POp → List Nat
  | .enter ls => ls.filterMap (·.root)
  | .alloc _ _ sh => sh.filterMap (·.root)
  | .derive r _ _ _ => [r]
  | _ => []

/-- The place roles created by an operation, in result order (B3.5.6). -/
def POp.newP : POp → List Nat
  | .enter ls => ls.map (·.place)
  | .alloc _ _ sh => sh.map (·.place)
  | _ => []

/-- The authority roles of a plan in the order of their creation sites: node ordinal, then
result position (B3.5.6). -/
def Graph.sitesA (G : Graph) : List Nat := G.flatMap fun n => n.op.newA

/-- The place roles of a plan in the order of their creation sites (B3.5.6). -/
def Graph.sitesP (G : Graph) : List Nat := G.flatMap fun n => n.op.newP

/-- Position of `x` in `l`, the length of `l` if absent. -/
def idxIn (l : List Nat) (x : Nat) : Nat := l.idxOf x

/-- The authority role of a route, if any. -/
def Route.roles : Route → List Nat
  | .root => []
  | .via r => [r]

/-- The authority roles an operation refers to. -/
def POp.refA : POp → List Nat
  | .skip | .exit | .free .. => []
  | .enter ls => ls.filterMap (·.root)
  | .alloc _ _ sh => sh.filterMap (·.root)
  | .derive r s _ _ => [r, s]
  | .store a _ w => a :: w.roles
  | .release a | .iRelease a | .read a _ | .write a _ | .depend _ a => [a]
  | .transfer _ _ w dw => w.roles ++ dw.roles
  | .endUse _ w | .iEndUse _ w => w.roles

/-- The place roles an operation refers to. -/
def POp.refP : POp → List Nat
  | .skip | .exit | .release _ | .iRelease _ => []
  | .enter ls => ls.map (·.place) ++ ls.filterMap (·.parent)
  | .alloc pr ow sh => pr :: ow :: (sh.map (·.place) ++ sh.filterMap (·.parent))
  | .derive _ _ rg _ => rg
  | .store _ p _ | .endUse p _ | .iEndUse p _ | .free p _ | .depend p _ => [p]
  | .transfer s d _ _ => [s, d]
  | .read _ ls | .write _ ls => ls

/-- The place roles of the contract and the authority roles of their witnesses. -/
def Contract.refP (Γ : Contract) : List Nat := Γ.indep.map (·.1)

/-- The authority roles of a contract. -/
def Contract.refA (Γ : Contract) : List Nat :=
  Γ.alias ++ Γ.residual ++ Γ.indep.flatMap (·.2.roles)

/-- A creation shape declares its structure (S1 §71.1, §72): each element declares a root authority
role exactly when it has no parent, and its parent is an earlier element of the shape. -/
def shapeOK (ls : List PElem) : Bool :=
  (List.range ls.length).all fun i =>
    let e := ls.getD i ⟨0, none, none⟩
    e.root.isSome == e.parent.isNone &&
    match e.parent with
    | some q => ((ls.take i).map (·.place)).contains q
    | none => true

/-- The creation sites of an operation declare its structure (S1 §71.1, §72): the shapes of `enter`
and `alloc` are formed, and an allocation has exactly one root (S1 §71, "a new storage root"). -/
def POp.sitesOK : POp → Bool
  | .enter ls => shapeOK ls
  | .alloc _ _ sh => shapeOK sh && (sh.filter (·.parent.isNone)).length == 1
  | _ => true

/-- A plan is **formed on its roles** (B3.2.1, B3.5.2): each role has exactly one creation site,
every creation shape declares its structure, every role referred to by an operation or by the
contract has a creation site, no designated end occurs in it, and every successor is a node. -/
def Formed (G : Graph) (Γ : Contract) : Bool :=
  G.sitesA.Nodup && G.sitesP.Nodup &&
  G.all (fun n => n.op.sitesOK && n.op.refA.all (· ∈ G.sitesA) && n.op.refP.all (· ∈ G.sitesP) &&
    n.succ.all (· < G.length) &&
    match n.op with
    | .iRelease _ | .iEndUse _ _ => false
    | _ => true) &&
  Γ.refA.all (· ∈ G.sitesA) && Γ.refP.all (· ∈ G.sitesP)

/-! ## Canonical form -/

/-- The plan with every role replaced by its creation rank (B3.5.6): the position of its creation
site among the roles of its sort. -/
def Graph.canon (G : Graph) : Graph := G.ren (idxIn G.sitesA) (idxIn G.sitesP)

/-- The contract with every role replaced by its creation rank in `G`. -/
def Contract.canon (G : Graph) (Γ : Contract) : Contract :=
  Γ.ren (idxIn G.sitesA) (idxIn G.sitesP)

end Ern.ControlFlow.B3
