import Ern.ControlFlow.B7.Run
import Ern.ControlFlow.B7.Reach
import Ern.ConcurrencyModel.WitnessFrames

/-!
# B7 — the witness base of the launch plans (B7.42–45)

A witness module (`formal/DESIGN.md`, "Representation"): the instantiation of the runner of
`Ern.ControlFlow.B7.Run` on the frame contract `kFrames` of the base witnesses (every place
ordinary, no `SharedMutable` leaf, `DeclaredDisjoint` empty, so `DDSound` holds), the layout
`mutexLayout` and the initial state `f0` (Spec 1 §47, statics `frameStatics`), with empty
registries. A script mixes hand-written requests, declared as such, and plans emitted by `elabSite`.

* `obs`, `finS`, `capF`, `reachF`: the verdict of a checked script (number of executed steps and
  qualification of the stop), its final state, the capability (C43) of a context on a leaf and its
  structural reach in that state.
* `op`, `site`, `pl`: the operands, sites and plan segments of the witnesses.
* `elabRetired`: the retired elaborator of B7.3 « R2 », one separate witness per by-value source
  that no yielded access designates, **declared incorrect**: it is kept only as a contrast.
* `dd_kFrames`: `DDSound` of the contract, for the stability theorem of B7.2.2.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.Wit

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
open Ern.ControlFlow.B4 (KOp KMode)

/-- A place that exists before the site. -/
def P (n : Nat) : Ref := .pre .place n

/-- An authority that exists before the site. -/
def Au (n : Nat) : Ref := .pre .auth n

/-- A hand-written inherited operation of context `c`. -/
def R (c : Nat) (op : KOp Nat) : Seg := .req c (.k op)

/-- The verdict of a checked script from `f0`: executed steps and qualification of the stop. -/
def obs (sc : List Seg) : Nat × Q7 := obs7 kFrames mutexLayout true f0 sc

/-- The state reached by a checked script from `f0`. -/
def finS (sc : List Seg) : SC := (runS kFrames mutexLayout true f0 sc).fin

/-- The capability (C43) of context `c` on the leaf `l` in the state reached, with no
synchronization entry. -/
def capF (sc : List Seg) (c l : Nat) : Option Mode := cap (finS sc) [] c l

/-- The structural reach of context `c` in the state reached (B7.3 « R2 »). -/
def reachF (sc : List Seg) (c : Nat) : List Nat := reachLeaves (finS sc) c

/-- An operand on a place of one leaf with its designated provider, and for a by-value operand the
root-local index of its destination. -/
def op (pos : Pos) (p prov : Nat) (dst : Nat := 0) : Operand := ⟨pos, P p, [P p], Au prov, dst, []⟩

/-- A site of protocol 0, activation 0, without receiver nor implicit access. -/
def site (args : List Operand) (xo : List Nat) (env : Env)
    (locals : List (Option Nat × Nat) := [(none, 0)]) : Site :=
  { proto := 0, act := 0, recv := none, args := args, impl := [], locals := locals, xorder := xo,
    needs := [], ends := [], env := env }

/-- The plan of context 0 with declared insertions of hand-written requests. -/
def pl (p : Plan) (ins : List (Nat × List (Nat × Req Nat)) := []) : Seg := .plan 0 p ins

/-- **The retired elaborator, declared incorrect** (B7.3 « R2 », B7.6): the elaboration of the
site with R2 read on a structure without authorities, so every by-value source that no yielded
access designates gets a separate witness. A contrast only. -/
def elabRetired (s : Site) : Plan := elabSite { s with env := { s.env with auths := [] } }

/-- The contract of the frame witnesses declares no disjointness, so `DDSound` holds
(Spec 1 §80). -/
theorem dd_kFrames : DDSound kFrames.toK := fun _ _ h => h.elim

/-- The owner of the step-two witnesses: context 0 enters frame 1 with `X` (place 1, root 1) and a
provider (place 2, root 2), allocates `H` (place 3, root 3 held by `X`), initialises the three.
Hand-written. -/
def ownerP : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.write 2 [2]),
   R 0 (.alloc 2 1 [(none, 0)]), R 0 (.write 3 [3])]

/-- The static structure of `ownerP` that R2 reads: `X` contains `H`; the root of `H` is held by
`X`. -/
def envXH : Env :=
  ⟨[⟨P 1, [P 1], [P 1, P 3]⟩, ⟨P 2, [P 2], [P 2]⟩, ⟨P 3, [P 3], [P 3]⟩],
   [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩, ⟨Au 3, [P 3], some (P 1)⟩]⟩

end Ern.ControlFlow.B7.Wit
