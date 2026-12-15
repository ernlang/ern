import Ern.ControlFlow.B3.Designate
import Ern.MemoryModel.Access.Main

/-!
# B3 — binding the roles of a plan path to kernel identities

Exploratory formalization of block B3 of the control flow design text, sections B3.2.1 and
B3.5.6. The design text is not normative; the frozen specifications prevail.

A structural role is not a runtime identity (B3.2.1): along one path of a plan, each activation of
a creation site binds its roles to the fresh identities that the kernel gives (S1 §60, §71, §72),
and every later operation refers to the current binding.

* `Graph.walk`: the nodes of a path from the entry, a successor chosen at each branch.
* `Bind`, `renderOp`, `renderPath`: the kernel operations of a path under the creation binding.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B3

open Ern.MemoryModel.Access

/-- The nodes of a path from the entry, at most `f` of them: at a node with several successors the
next choice of `cs` selects one (the first by default). -/
def Graph.walkF (G : Graph) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, cs, n => match G[n]? with
    | none => []
    | some nd => n :: match nd.succ with
      | [] => []
      | [m] => Graph.walkF G f cs m
      | ms => match cs with
        | c :: cs' => Graph.walkF G f cs' (ms.getD c 0)
        | [] => Graph.walkF G f [] (ms.getD 0 0)

/-- The binding of the roles to kernel identities along a path (B3.2.1): the identity of the
current activation of each role, and the next fresh identities. -/
structure Bind where
  sa : Nat → Nat
  sp : Nat → Nat
  na : Nat
  np : Nat

/-- The binding before the first operation of a plan run from `S3.init []` (S1 §47). -/
def Bind.init : Bind := ⟨id, id, 0, 0⟩

/-- `f` updated at `x`. -/
def upd (f : Nat → Nat) (x v : Nat) : Nat → Nat := fun y => if y = x then v else f y

/-- The binding after the creation of a shape (S1 §71, §72): its places in order, then one root
authority per element without parent, in order. -/
def Bind.shape (B : Bind) (ls : List PElem) : Bind :=
  let B1 := (List.range ls.length).foldl (fun B i =>
    { B with sp := upd B.sp (ls.getD i ⟨0, none, none⟩).place (B.np + i) }) B
  let B2 := (ls.filterMap (·.root)).foldl (fun B r => { B with sa := upd B.sa r B.na, na := B.na + 1 })
    B1
  { B2 with np := B.np + ls.length }

/-- The kernel local shape of a creation shape under a binding (S1 §72): parents by identity. -/
def Bind.local (B : Bind) (ls : List PElem) : LocalShape :=
  ls.map fun e => (e.parent.map B.sp, 0)

/-- The kernel mode of a plan mode. -/
def AMode.toMode : AMode → Mode
  | .observe => .observe
  | .modify => .modify

/-- The kernel operation of a plan operation under a binding, and the binding after it (B3.2.1).
A control node has no operation. -/
def renderOp (B : Bind) : POp → Option KernelOp × Bind
  | .skip => (none, B)
  | .enter ls => let B' := B.shape ls; (some (.enter [] (B'.local ls)), B')
  | .alloc pr ow sh => let B' := B.shape sh; (some (.alloc (B.sp pr) (B.sp ow) (B'.local sh)), B')
  | .derive r s rg m =>
    (some (.derive (B.sa s) (rg.map B.sp) m.toMode), { B with sa := upd B.sa r B.na, na := B.na + 1 })
  | .store a p _ => (some (.store (B.sa a) (B.sp p)), B)
  | .release a | .iRelease a => (some (.release (B.sa a)), B)
  | .transfer s d _ _ => (some (.transfer (B.sp s) (B.sp d)), B)
  | .read a ls => (some (.read (B.sa a) (ls.map B.sp)), B)
  | .write a ls => (some (.write (B.sa a) (ls.map B.sp)), B)
  | .depend q x => (some (.depend (B.sp q) (B.sa x)), B)
  | .endUse p _ | .iEndUse p _ => (some (.endUse (B.sp p)), B)
  | .free p au => (some (.free (B.sp p) au), B)
  | .exit => (some .exit, B)

/-- The kernel operations of a list of plan operations under a binding. -/
def renderOps : Bind → List POp → List KernelOp
  | _, [] => []
  | B, o :: os => let (k, B') := renderOp B o; k.toList ++ renderOps B' os

/-- The kernel operations of the path of `G` chosen by `cs`, at most `f` nodes, from
`S3.init []`. -/
def renderPath (G : Graph) (f : Nat) (cs : List Nat) : List KernelOp :=
  renderOps Bind.init ((G.walkF f cs 0).map fun n => (G.getD n ⟨.skip, []⟩).op)

end Ern.ControlFlow.B3
