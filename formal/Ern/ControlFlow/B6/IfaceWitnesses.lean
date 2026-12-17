import Ern.ControlFlow.B6.InvokeWitnesses
import Ern.ControlFlow.B6.DutyWitnesses
import Ern.ControlFlow.B6.Iface
import Ern.ControlFlow.B6.Table

/-!
# B6 — witnesses of interfaces and indirect calls (B6.12, B6.13, B6.14)

The contract checks of `Iface` and `Table` on finite resolved interfaces and on elaborated plans,
next to the kernel verdicts of the same plans; no contract check reads a kernel verdict.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe KOp KMode PStep Ctx Desig Operand PMode)

/-- A contract check of an elaborated plan, from the counters reached by the prefix. -/
def chk (f : Ctx → List (PStep Nat) → Bool) (L : LState) (pre : List Op)
    (p : Option (List (PStep Nat) × Ctx)) : Option Bool := do
  let c ← cx L pre
  let q ← p
  pure (f c q.1)

/-! ## E2. Equality of resolved interfaces (B6.13.1, B6.13.2) -/

/-- An interface over the roles `1` and `2`. -/
def ifR : Iface :=
  ⟨[(1, 10, .modifyAccess), (2, 11, .observeAccess)], some .modify, [(1, 2, 0)], [], [(1, 2)],
   [(1, .write), (2, .read)], [.read], [(20, [2]), (21, [])], [(1, 0)], [], false, true, none⟩

/-- A coherent renaming `1 ↦ 7`, `2 ↦ 3`. -/
def ren : Iface := ifR.map fun r => if r = 1 then 7 else if r = 2 then 3 else r

/-- An undue fusion of the two roles. -/
def fused : Iface := ifR.map fun _ => 5

/-- **Equality of resolved interfaces, on instances** (B6.13.1, B6.13.2). A coherent renaming is
compatible; the fusion of two roles is not a resolved interface and is incompatible; the order of
the parameters is significant. A difference of receiver mode, requirement, prefix effect, return
alternative or duty makes incompatible. Two closures of different code and environment and the
same interface are compatible; two branches establishing different interfaces before a common call
are refused. An explicit adaptation presents another interface and is compared as an ordinary
callable. -/
theorem interface_equality_instances :
    ifR.wf = true ∧ ren.wf = true ∧ ifaceEq ifR ren = true ∧
    fused.wf = false ∧ ifaceEq ifR fused = false ∧
    ifaceEq ifR { ifR with params := [(2, 11, .observeAccess), (1, 10, .modifyAccess)] } = false ∧
    ifaceEq ifR { ifR with recv := some .observe } = false ∧
    ifaceEq ifR { ifR with reqs := [(0, .modify)] } = false ∧
    ifaceEq ifR { ifR with pre := [(1, .read), (2, .read)] } = false ∧
    ifaceEq ifR { ifR with alts := [(20, [2])] } = false ∧
    ifaceEq ifR { ifR with duties := [] } = false ∧
    compat ⟨1, [3, 4], ifR⟩ ⟨2, [9], ren⟩ = true ∧
    joinOK [ifR, ren] = true ∧ joinOK [ifR, { ifR with recv := some .observe }] = false ∧
    compat ⟨3, [5], { ifR with recv := some .observe }⟩ ⟨4, [], { ren with recv := some .observe }⟩ =
      true ∧
    compat ⟨3, [5], { ifR with recv := some .observe }⟩ ⟨1, [3, 4], ifR⟩ = false := by
  and_intros <;> decide +kernel

/-! ## E1. Eligibility at the boundary (B6.12.1, B6.12.2; OB-C07, C9) -/

/-- An interface declaring nothing; one declaring transferability only. -/
def ifN : Iface := ⟨[], some .modify, [], [], [], [], [], [(0, [])], [], [], false, false, none⟩

/-- The same, transferable and not shareable. -/
def ifT : Iface := { ifN with transf := true }

/-- **The three rows of B6.12.2** (B6.12.2; OB-C07, C9). The boundary reads the interface only: an
eligibility the hidden body would reveal is refused; declared and verified at the definition, it is
admitted, and a closure that does not satisfy it is refused there; a local closure is checked on its
actual captures. Transfer and sharing differ. Eligibility is not legality: a transfer of a value
whose leaf is pinned stops in the kernel (S1 §63.5); without the pin, or after its end, it is
accepted. -/
theorem eligibility_at_the_boundary :
    eligAt ifN ⟨true, false⟩ = false ∧
    eligAt ifT ⟨true, false⟩ = true ∧ eligDeclOK ifT ⟨true, true⟩ = true ∧
    eligDeclOK ifT ⟨false, true⟩ = false ∧
    eligLocal ⟨true, false⟩ ⟨true, false⟩ = true ∧ eligLocal ⟨true, false⟩ ⟨false, true⟩ = false ∧
    eligAt ifT ⟨false, true⟩ = false ∧
    obs [.enter [] [lf, pt 0, lf, pt 2], .write 0 [1], .pin 1, .transfer 0 2] = .stopped 3 .reject ∧
    obs [.enter [] [lf, pt 0, lf, pt 2], .write 0 [1], .transfer 0 2] = .accepted 3 ∧
    obs [.enter [] [lf, pt 0, lf, pt 2], .write 0 [1], .pin 1, .unpin 0, .transfer 0 2] =
      .accepted 5 := by
  and_intros <;> decide +kernel

/-! ## E3. Effect on a prefix without return (B6.13.3, B6.12.1) -/

/-- A place `0`, `Init`. -/
def preE3 : List Op := [.enter [] [lf], .write 0 [0]]

/-- The operand `0` in modification over the place `0`. -/
def opM : Operand := .mk 0 .modifyAccess (.desig ⟨.abs 0, [.abs 0], .abs 0, []⟩)

/-- A target that writes its parameter and returns. -/
def tgt : Option (List (PStep Nat) × Ctx) :=
  cl L0 preE3 [opM] [] [(.modifyAccess, [])] [wr (.param 0) [.abs 0]]

/-- The same target that writes, then does not return: its plan has no `O7`. -/
def dvg : Option (List (PStep Nat) × Ctx) := tgt.map fun q => (q.1.dropLast, q.2)

/-- An interface that allows only reading its parameter. -/
def ifRO : Iface :=
  ⟨[(1, 0, .modifyAccess)], none, [], [], [], [(1, .read)], [], [(0, [])], [], [], false, false, none⟩

/-- The twin interface that allows the write and announces no completion. -/
def ifRW : Iface := { ifRO with pre := [(1, .write)] }

/-- **A hidden write before divergence** (B6.13.3, B6.12.1). The kernel accepts the prefix. A check
limited to the returning alternatives accepts the non-returning target; the check of the prefix
effects refuses it, and refuses the returning target as well. Twin: the interface allows the
write. No liveness is derived. -/
theorem prefix_effect_without_return :
    vd L0 preE3 dvg = some (.accepted 7) ∧ vd L0 preE3 tgt = some (.accepted 8) ∧
    (dvg.map fun q => returns q.1) = some false ∧
    chk (fun c p => decide (prefixEffects false c p = [(.param 0, .write)])) L0 preE3 dvg = some true ∧
    chk (retOnlyOK false ifRO []) L0 preE3 dvg = some true ∧
    chk (prefixOK false ifRO []) L0 preE3 dvg = some false ∧
    chk (retOnlyOK false ifRO []) L0 preE3 tgt = some false ∧
    chk (prefixOK false ifRW []) L0 preE3 dvg = some true := by
  and_intros <;> decide +kernel

/-- An invocation interface in modification that declares a write through the receiver; its twin
declares the consumption as well. -/
def ifW : Iface := ⟨[], some .modify, [], [], [], [], [.write], [(0, [])], [], [], false, false, none⟩

/-- **A consumption before an error return is a prefix effect** (B6.12.1, B6.13.3; B6.7.2): the
extraction of the buffer by `d2neg` is read on its plan as a consumption through the receiver; an
interface that declares only the write refuses it, its twin that declares the consumption admits
it. -/
theorem consumption_is_a_prefix_effect :
    chk (fun c p => decide (prefixEffects true c p = [(.param 0, .consume)])) L0 envD1 d2neg =
      some true ∧
    chk (prefixOK true ifW []) L0 envD1 d2neg = some false ∧
    chk (prefixOK true { ifW with recvPre := [.write, .consume] } []) L0 envD1 d2neg = some true := by
  and_intros <;> decide +kernel

/-! ## E5. Global storage at the contract (B6.12.3; S1 §28, §90) -/

/-- A silent function interface, a silent invocation interface, a declared requirement, a declared
effect through the receiver. -/
def ifSF : Iface := ⟨[], none, [], [], [], [], [], [(0, [])], [], [], false, false, none⟩

/-- The silent invocation. -/
def ifSI : Iface := { ifSF with recv := some .modify }

/-- The declared global requirement in modification. -/
def ifRq : Iface := { ifSF with reqs := [(0, .modify)] }

/-- The write through the receiver, declared. -/
def ifCv : Iface := { ifSI with recvPre := [.write] }

/-- The base derives the provider and enters a frame with it. -/
def preR3 : List Op := [.derive 0 [0] .modify, .enter [1] [lf, pt 1]]

/-- The call with the provider derived from the chain and passed under `O6`. -/
def planR3 : Option (List (PStep Nat) × Ctx) :=
  cl LG preR3 [] [⟨.abs 1, [.abs 0], .modify, []⟩] [] [wr (.abs 3) [.abs 0]]

/-- **Two independent verdicts per row of B6.12.3** (B6.12.3; S1 §28, §90): the contract and the
kernel. A silent contract with an ambient access: refused by both. A silent contract with the
access through a capturing environment along a legal chain of holders: accepted by the kernel,
refused by the contract. A declared requirement with a legal provider and transmission: admitted
by both. A legally established capture with the chain covered by the contract: admitted by both;
the same contract allows nothing through the static root, which is no capture of the receiver
(the kernel stops that write as well). The capture `4` is a datum of the construction. -/
theorem global_storage_at_the_contract :
    chk (prefixOK false ifSF []) LG envG (cl LG envG [] [] [] [wr (.abs 0) [.abs 0]]) = some false ∧
    vd LG envG (cl LG envG [] [] [] [wr (.abs 0) [.abs 0]]) = some (.stopped 7 .reject) ∧
    chk (prefixOK true ifSI [4]) LG envG (gInv envG) = some false ∧
    vd LG envG (gInv envG) = some (.accepted 12) ∧
    chk (prefixOK false ifRq []) LG preR3 planR3 = some true ∧
    vd LG preR3 planR3 = some (.accepted 6) ∧
    chk (prefixOK false ifSF []) LG preR3 planR3 = some false ∧
    chk (prefixOK true ifCv [4]) LG envG (gInv envG) = some true ∧
    chk (prefixOK true ifCv [4]) LG envG (call0 LG envG .modify envDG [wr (.abs 0) [.abs 0]]) =
      some false ∧
    vd LG envG (call0 LG envG .modify envDG [wr (.abs 0) [.abs 0]]) = some (.stopped 10 .reject) := by
  and_intros <;> decide +kernel

/-! ## E4. Association between code and environment (B6.1.2, B6.14.1, B6.14.2) -/

/-- A CPU state `0`, a GPU state `1`, a table `2` of two entries `3` and `5`, with leaves `4` and
`6`; the literal of the table captures each state in modification. -/
def tT : List Op :=
  lit [.enter [] [lf, lf, lf, pt 2, pt 3, pt 2, pt 5], .write 0 [0], .write 1 [1]]
    (elabLit6 0 0 0 [mutF 0 4 2, mutF 1 6 2])

/-- The entries, designated through the root of the table. -/
def eA : Desig := ⟨.abs 3, [.abs 4], .abs 2, []⟩

/-- The second entry. -/
def eB : Desig := ⟨.abs 5, [.abs 6], .abs 2, []⟩

/-- The backend of a code (`1` CPU, `2` GPU) and of a state place. -/
def codeB (c : Nat) : Nat := c - 1

/-- The backend of a state place. -/
def stateB (p : Nat) : Nat := p

/-- A coupled table and a table whose codes are swapped. -/
def tOK : List Entry := [⟨1, 0⟩, ⟨2, 1⟩]

/-- The swapped table. -/
def tBad : List Entry := [⟨2, 0⟩, ⟨1, 1⟩]

/-- **Two backends** (B6.14.2, B6.1.2): the kernel accepts the construction and the invocation
whatever code the entry holds (it sees no code); the association check refuses the swapped table and
admits the coupled one, at its construction and at each replacement. The selection of an entry: its
identity, its association, its read and preparation by the elaborated invocation (the first
operation of the plan is the `O1 Observe` of the entry), its validity until the use (a replacement
of the entry under that reservation stops), the contract of the interface. Two occurrences keep
each its resources: an invocation of the first entry that writes through the capture of the second
stops. -/
theorem table_association :
    obs tT = .accepted 11 ∧
    tableOK codeB stateB tBad = false ∧ tableOK codeB stateB tOK = true ∧
    replaceOK codeB stateB tOK 0 ⟨1, 0⟩ = true ∧ replaceOK codeB stateB tOK 0 ⟨2, 0⟩ = false ∧
    select tOK 0 = some ⟨1, 0⟩ ∧ assocOK codeB stateB ⟨1, 0⟩ = true ∧
    ob L0 tT (call0 L0 tT .modify eA [wr (.abs 5) [.abs 0]]) =
      some ([.derive 2 [4] .observe, .release 7, .derive 2 [4] .modify, .enter [8] [], .write 5 [0],
        .exit], .accepted 17) ∧
    obs (tT ++ [.derive 2 [4] .observe, .read 7 [4]]) = .accepted 13 ∧
    obs (tT ++ [.derive 2 [4] .observe, .write 2 [4]]) = .stopped 12 .reject ∧
    ifaceEq ifSI ifSI = true ∧
    vd L0 tT (call0 L0 tT .modify eB [wr (.abs 6) [.abs 1]]) = some (.accepted 17) ∧
    vd L0 tT (call0 L0 tT .modify eA [wr (.abs 6) [.abs 1]]) = some (.stopped 15 .reject) ∧
    vd L0 tT (call0 L0 tT .modify eB [wr (.abs 5) [.abs 0]]) = some (.stopped 15 .reject) := by
  and_intros <;> decide +kernel

/-- A table `0` of two code entries `1`, `2` and a local `3`; a designation `2` of the entry `1`
and its read. -/
def tb : List Op := [.enter [] [lf, pt 0, pt 0, lf], .write 0 [1, 2], .derive 0 [1] .observe, .read 2 [1]]

/-- **Stale designations and autonomous copies** (B6.14.1). The mutation of an entry still needed
by the call stops; after an autonomous extraction into the local and the end of the designation,
the replacement is accepted and the copy survives it; the old designation is no longer usable. -/
theorem stale_designation_and_copy :
    obs tb = .accepted 4 ∧ obs (tb ++ [.write 0 [1]]) = .stopped 4 .reject ∧
    obs (tb ++ [.write 1 [3], .release 2, .write 0 [1], .read 1 [3]]) = .accepted 8 ∧
    obs (tb ++ [.write 1 [3], .release 2, .write 0 [1], .read 2 [1]]) = .stopped 7 .reject := by
  and_intros <;> decide +kernel

/-- An arena value `0` holding the `Modify` authority `4` over the storage `1` (leaves `2`, `3`), a
destination leaf `4` and a handle value `5`. -/
def arB : List Op :=
  [.enter [] [lf, lf, pt 1, pt 1, lf, lf], .write 0 [0], .write 3 [5], .derive 1 [2, 3] .modify,
   .store 4 0, .newArena 1 4]

/-- **A handle is no administrative authority** (B6.14.2; S1 §36, §77): a callee that received
only the handle value refuses `issue` (no `MetaRight`); the twin that receives a `Modify` access to
the arena value issues, and the issued authority is held by its local. -/
theorem handle_is_no_authority :
    obs arB = .accepted 6 ∧
    obs (arB ++ [.derive 3 [5] .observe, .enter [5] [lf], .read 5 [5], .write 6 [6], .issue 0 [2] 6]) =
      .stopped 10 .reject ∧
    obs (arB ++ [.derive 0 [0] .modify, .enter [5] [lf], .issue 0 [2] 6]) = .accepted 9 ∧
    ((lrun kB (LState.init []) (arB ++ [.derive 0 [0] .modify, .enter [5] [lf], .issue 0 [2] 6])).map
      fun L => L.kern.A[7]?) = some (some ⟨.modify, some 4, [2], .place 6, true⟩) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
