import Ern.ControlFlow.B6.WBase
import Ern.ControlFlow.B6.Invoke

/-!
# B6 — witnesses of invocation and access (B6.6, B6.7, B6.8.1; B4.3, B4.4)

The restated hand-written verdicts of the joined witness files `b6-temoins-etape2.lean` (B6.18)
and `b6-temoins-etape4.lean`, then invocations
elaborated by `elabInvoke`, the elaboration of block B4 with the whole environment as receiver,
seeded with the counters read on the state the prefix reaches.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe KOp KMode PStep Item Callee Env Ctx Desig Operand Impl PMode Ref
  elabCall)
open Ern.ControlFlow.B4.PW (toOp)

/-! ## Restated verdicts (`b6-temoins-etape2.lean`, B6.18; `b6-temoins-etape4.lean`) -/

/-- A source `0`, an environment leaf `1`, and the `Modify` authority `2` over the source stored
in the environment. -/
def captured : List Op :=
  [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .modify, .store 2 1]

/-- Restated from B6.18, witness 1; `B6W1.captured_modify_needs_modify_on_its_holder` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). The frame that holds the environment writes the source through the capture, and can neither
write nor read it through the root while the capture is active. A callee that receives the
environment under `Observe` reads through the capture and cannot write through it; under `Modify`
it writes, and after its return the caller writes through the same capture again. -/
theorem captured_modify_needs_modify_on_its_holder :
    obs (captured ++ [.write 2 [0]]) = .accepted 5 ∧
    obs (captured ++ [.write 0 [0]]) = .stopped 4 .reject ∧
    obs (captured ++ [.read 0 [0]]) = .stopped 4 .reject ∧
    obs (captured ++ [.derive 1 [1] .observe, .enter [3] [], .read 2 [0]]) = .accepted 7 ∧
    obs (captured ++ [.derive 1 [1] .observe, .enter [3] [], .write 2 [0]]) = .stopped 6 .reject ∧
    obs (captured ++ [.derive 1 [1] .modify, .enter [3] [], .write 2 [0], .read 2 [0], .exit,
      .write 2 [0]]) = .accepted 10 := by
  decide +kernel

/-- A source `0`, an environment of leaves `1` and `2`, the capture `3` stored in `1`, its
`Modify` derivative `4` and an `Observe` access `5` to the holding leaf. -/
def lent : List Op :=
  [.enter [] [lf, lf, lf], .write 0 [0], .derive 0 [0] .modify, .store 3 1,
   .derive 3 [0] .modify, .derive 1 [1] .observe]

/-- Restated from B6.18, witness 2; `B6W1.derivative_cannot_enter_with_the_holder_of_its_origin` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). Passing the derivative together with an access to the leaf that holds its origin is rejected
at entry. The derivative alone, or with an access to another leaf of the environment, is
accepted. With the access to the holding leaf alone the entry is accepted and the read through
the capture is rejected, since its derivative is still active in the caller. -/
theorem derivative_cannot_enter_with_the_holder_of_its_origin :
    obs lent = .accepted 6 ∧
    obs (lent ++ [.enter [4, 5] []]) = .stopped 6 .reject ∧
    obs (lent ++ [.enter [4] [], .write 4 [0]]) = .accepted 8 ∧
    obs (lent ++ [.derive 2 [2] .observe, .enter [4, 6] [], .write 4 [0]]) = .accepted 9 ∧
    obs (lent ++ [.enter [5] [], .read 3 [0]]) = .stopped 7 .reject := by
  decide +kernel

/-- The observation of a run from a base frame with one `Init` static place `0`. -/
def gobs (os : List Op) : Obs := observe kB (LState.init [((none, none, 0), true)]) os

/-- The base derives `1` over the global and enters a frame with it; that frame has an
environment leaf `1` and stores in it the `Modify` authority `3` over the global. -/
def overGlobal : List Op :=
  [.derive 0 [0] .modify, .enter [1] [lf], .write 1 [0], .derive 1 [0] .modify, .store 3 1]

/-- Restated from B6.18, witness 7; `B6W1.captured_global_is_exercised_through_the_environment` of `b6-temoins-etape2.lean` (hand-written sequences, kernel verdicts). A callee that receives a `Modify` access to the environment writes the global through the
capture, twice in succession, and through an intermediate frame. A callee that receives nothing
can write the global neither through the capture, nor through the root, nor through the
parameter of its caller. Deriving from the capture and passing the derivative is accepted alone
and rejected with any access to the holding leaf. -/
theorem captured_global_is_exercised_through_the_environment :
    gobs (overGlobal ++ [.derive 2 [1] .modify, .enter [4] [], .write 3 [0], .exit,
      .derive 2 [1] .modify, .enter [5] [], .write 3 [0], .exit]) = .accepted 13 ∧
    gobs (overGlobal ++ [.derive 2 [1] .modify, .enter [4] [], .derive 4 [1] .modify,
      .enter [5] [], .write 3 [0], .exit, .exit]) = .accepted 12 ∧
    gobs (overGlobal ++ [.enter [] [], .write 3 [0]]) = .stopped 6 .reject ∧
    gobs (overGlobal ++ [.enter [] [], .write 0 [0]]) = .stopped 6 .reject ∧
    gobs (overGlobal ++ [.enter [] [], .write 1 [0]]) = .stopped 6 .reject ∧
    gobs (overGlobal ++ [.derive 3 [0] .modify, .enter [4] [], .write 4 [0], .exit]) =
      .accepted 9 ∧
    gobs (overGlobal ++ [.derive 3 [0] .modify, .derive 2 [1] .modify, .enter [4, 5] []]) =
      .stopped 7 .reject ∧
    gobs (overGlobal ++ [.derive 3 [0] .modify, .derive 2 [1] .observe, .enter [4, 5] []]) =
      .stopped 7 .reject := by
  decide +kernel


/-- A source `0`, an environment `1` holding the observation `4` of the source, a destination `2`
and a spare place `3`. The callee receives an observation `5` of the environment and the result
authority `6`; it derives the view `8` from the capture, stores it in its local `4`, delivers it
and returns. -/
def invoked : List Op :=
  [.enter [] [lf, lf, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 4 1,
   .derive 1 [1] .observe, .derive 2 [2] .modify, .enter [5, 6] [lf], .derive 4 [0] .observe,
   .store 8 4, .transfer 4 2, .exit]

/-- The same invocation with an environment that holds a plain value: the callee derives the
view `7` of the environment leaf from its parameter `4`, which ends at the return. -/
def invokedOnValue : List Op :=
  [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 1 [1], .derive 1 [1] .observe,
   .derive 2 [2] .modify, .enter [4, 5] [lf], .derive 4 [1] .observe, .store 7 4,
   .transfer 4 2, .exit]

/-- A source `0` and an environment `1` of parts `2` and `3`: the capture `2` stored in the part
`2`, and its `Modify` derivative `3`. -/
def parts : List Op :=
  [.enter [] [lf, lf, pt 1, pt 1], .write 0 [0], .derive 0 [0] .modify, .store 2 2,
   .derive 2 [0] .modify]

/-- Restated from `B6W2.derivative_enters_with_the_other_part_only` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). The derivative enters alone, or with an observation of the other part. It does not enter with
an observation of the part that holds its origin, nor with a `Modify` access to the whole
environment. -/
theorem derivative_enters_with_the_other_part_only :
    obs (parts ++ [.enter [3] [], .write 3 [0]]) = .accepted 7 ∧
    obs (parts ++ [.derive 1 [3] .observe, .enter [3, 4] [], .write 3 [0]]) = .accepted 8 ∧
    obs (parts ++ [.derive 1 [2] .observe, .enter [3, 4] []]) = .stopped 6 .reject ∧
    obs (parts ++ [.derive 1 [2, 3] .modify, .enter [3, 4] []]) = .stopped 6 .reject := by
  decide +kernel

/-- A source `0` and an environment `1` holding the `Modify` capture `2`. The caller reserves the
environment, replaces the reservation by the `Modify` authority `4` and enters; the callee moves
the environment into its local `2`, writes the source through the capture and returns. -/
def consumed : List Op :=
  [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .modify, .store 2 1, .derive 1 [1] .observe,
   .release 3, .derive 1 [1] .modify, .enter [4] [lf], .transfer 1 2, .write 2 [0], .exit]

/-- Restated from `B6W2.consuming_invocation_moves_the_capture_into_the_callee` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). After the return the capture is gone: the caller writes the source through the root, and no
longer through the capture. A second consuming invocation is accepted by the kernel up to its
entry and rejected at the incoming transfer. The same protocol over a capture of global storage
is accepted, and the frame that created the environment writes the global again afterwards. -/
theorem consuming_invocation_moves_the_capture_into_the_callee :
    obs consumed = .accepted 11 ∧ obs (consumed ++ [.write 0 [0]]) = .accepted 12 ∧
    obs (consumed ++ [.write 2 [0]]) = .stopped 11 .reject ∧
    obs (consumed ++ [.derive 1 [1] .observe, .release 6, .derive 1 [1] .modify, .enter [7] [lf],
      .transfer 1 2]) = .stopped 15 .reject ∧
    gobs [.derive 0 [0] .modify, .enter [1] [lf], .write 1 [0], .derive 1 [0] .modify,
      .store 3 1, .derive 2 [1] .modify, .enter [4] [lf], .transfer 1 2, .write 3 [0], .exit,
      .write 1 [0]] = .accepted 11 := by
  decide +kernel

/-- Restated from `B6W2.second_invocation_depends_on_what_the_result_covers` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). After `invoked`, whose result observes the source, a second invocation is accepted with an
observation of the environment and with a `Modify` access to it. After `invokedOnValue`, whose
result observes the environment leaf, it is accepted with an observation and rejected at the
`Modify` acquisition, until the result is released. -/
theorem second_invocation_depends_on_what_the_result_covers :
    obs (invoked ++ [.derive 1 [1] .observe, .enter [9] [], .read 4 [0], .exit]) = .accepted 15 ∧
    obs (invoked ++ [.derive 1 [1] .modify, .enter [9] [], .exit]) = .accepted 14 ∧
    obs (invokedOnValue ++ [.derive 1 [1] .observe, .enter [8] [], .read 8 [1], .exit]) =
      .accepted 14 ∧
    obs (invokedOnValue ++ [.derive 1 [1] .modify]) = .stopped 10 .reject ∧
    obs (invokedOnValue ++ [.release 7, .derive 1 [1] .modify, .enter [8] [], .write 8 [1],
      .exit]) = .accepted 15 := by
  decide +kernel

/-- A source `0`, an environment `1` holding the observation `4` of the source, a buffer `2` and
a holder `3`. The invocation receives an observation of the environment and a `Modify` access to
the buffer; it reads through the capture, writes the buffer and returns. -/
def withArgument : List Op :=
  [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 2 [2], .derive 0 [0] .observe, .store 4 1,
   .derive 1 [1] .observe, .derive 2 [2] .modify, .enter [5, 6] [], .read 4 [0], .write 6 [2],
   .exit]

/-- Restated from `B6W2.outside_right_on_an_argument_blocks_the_second_invocation` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). A second invocation is accepted. Once another holder keeps an observation of the buffer, it
is rejected at the `Modify` acquisition of the argument, although the environment is still read
and no result of the first invocation remains. After the release of that observation it is
accepted. -/
theorem outside_right_on_an_argument_blocks_the_second_invocation :
    obs withArgument = .accepted 11 ∧
    obs (withArgument ++ [.derive 1 [1] .observe, .derive 2 [2] .modify, .enter [7, 8] [],
      .write 8 [2], .exit]) = .accepted 16 ∧
    obs (withArgument ++ [.derive 2 [2] .observe, .store 7 3, .derive 1 [1] .observe,
      .derive 2 [2] .modify]) = .stopped 14 .reject ∧
    obs (withArgument ++ [.derive 2 [2] .observe, .store 7 3, .derive 1 [1] .observe,
      .read 8 [1]]) = .accepted 15 ∧
    obs (withArgument ++ [.derive 2 [2] .observe, .store 7 3, .release 7, .derive 1 [1] .observe,
      .derive 2 [2] .modify, .enter [8, 9] [], .write 9 [2], .exit]) = .accepted 19 := by
  decide +kernel

/-- The environment `parts` with an observing derivative `3` of the capture instead of a
`Modify` one. -/
def partsObserved : List Op :=
  [.enter [] [lf, lf, pt 1, pt 1], .write 0 [0], .derive 0 [0] .modify, .store 2 2,
   .derive 2 [0] .observe]

/-- Restated from `B6W2.observing_derivative_enters_with_the_holder_of_its_origin` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). An observing derivative enters with an observation of the part that holds its origin, and
with a `Modify` access to that part: the protection of the origin concerns `Modify`
parameters. -/
theorem observing_derivative_enters_with_the_holder_of_its_origin :
    obs (partsObserved ++ [.derive 1 [2] .observe, .enter [3, 4] [], .read 3 [0]]) =
      .accepted 8 ∧
    obs (partsObserved ++ [.derive 1 [2] .modify, .enter [3, 4] []]) = .accepted 7 := by
  decide +kernel

/-- A source `0`, an environment `1` holding the `Modify` capture `3` of the source, and an
outer environment `2` holding the `Modify` capture `4` of the first. -/
def chained : List Op :=
  [.enter [] [lf, lf, lf], .write 0 [0], .derive 0 [0] .modify, .store 3 1,
   .derive 1 [1] .modify, .store 4 2]

/-- The same chain with an observing link `4` between the two environments. -/
def chainedObserved : List Op :=
  [.enter [] [lf, lf, lf], .write 0 [0], .derive 0 [0] .modify, .store 3 1,
   .derive 1 [1] .observe, .store 4 2]

/-- Restated from `B6W2.write_through_two_holders_needs_modify_on_each_link` of `b6-temoins-etape4.lean` (hand-written sequences, kernel verdicts). The source is written through the inner capture by a callee that holds a `Modify` access to
the outer environment. Under an observation of the outer environment, or through an observing
link, the read is accepted and the write is rejected. -/
theorem write_through_two_holders_needs_modify_on_each_link :
    obs (chained ++ [.write 3 [0]]) = .accepted 7 ∧
    obs (chained ++ [.derive 2 [2] .modify, .enter [5] [], .write 3 [0], .exit]) = .accepted 10 ∧
    obs (chained ++ [.derive 2 [2] .observe, .enter [5] [], .read 3 [0], .write 3 [0]]) =
      .stopped 9 .reject ∧
    obs (chainedObserved ++ [.derive 2 [2] .modify, .enter [5] [], .read 3 [0], .write 3 [0]]) =
      .stopped 9 .reject := by
  decide +kernel


/-! ## Elaborated invocations (B6.6.1–B6.6.3; B4.4–B4.6) -/

/-- The initial library state without static place. -/
def L0 : LState := LState.init []

/-- The initial library state with one `Init` static place `0` (S1 §28, §90). -/
def LG : LState := LState.init [((none, none, 0), true)]

/-- The counters of block B4 read on the state a prefix reaches from `L`: the seed of `elabCall`
(`CtxAgree`). -/
def cx (L : LState) (os : List Op) : Option Ctx := (lrun kB L os).map fun L' => ctxOf L'.kern

/-- An invocation after the prefix `pre` from `L`: receiver mode `r`, the whole environment
designated by `env`, the further operands, implicit requirements and destination, and a callee of
signature `sig`, private locals `locs`, body and result place. -/
def inv (L : LState) (pre : List Op) (r : RecvMode) (env : Desig) (args : List Operand)
    (impl : List Impl) (dest : Option Desig) (sig : List (PMode × List (Option Nat × Nat)))
    (locs : List (Option Nat × Nat)) (body : List Item) (res : Option (Ref × Ref)) :
    Option (List (PStep Nat) × Ctx) := do
  let c ← cx L pre
  elabInvoke 2 (Env.top c.nA) c r env args impl dest (.mk sig locs body [] res)

/-- A call of block B4 without receiver after the prefix `pre` from `L`. -/
def cl (L : LState) (pre : List Op) (ops : List Operand) (impl : List Impl)
    (sig : List (PMode × List (Option Nat × Nat))) (body : List Item) :
    Option (List (PStep Nat) × Ctx) := do
  let c ← cx L pre
  elabCall 1 (Env.top c.nA) c (.mk ops impl none) (.mk sig [] body [] none)

/-- The plan operations of an elaborated call and the observation of the run of the prefix
followed by the plan. -/
def ob (L : LState) (pre : List Op) (p : Option (List (PStep Nat) × Ctx)) :
    Option (List (KOp Nat) × Obs) :=
  p.map fun q => (q.1.map (·.op), observe kB L (pre ++ q.1.map (toOp ·.op)))

/-- The verdict alone. -/
def vd (L : LState) (pre : List Op) (p : Option (List (PStep Nat) × Ctx)) : Option Obs :=
  (ob L pre p).map (·.2)

/-- The prefix followed by the operations of an elaborated plan. -/
def cat (pre : List Op) (p : Option (List (PStep Nat) × Ctx)) : List Op :=
  pre ++ ((p.map (·.1.map (toOp ·.op))).getD [])

/-- The prefix followed by the accepted steps of a literal plan, from `L`. -/
def lit' (L : LState) (pre : List Op) (p : List SStep) : List Op :=
  pre ++ (((lrun kB L pre).map fun L' => opsOf (strace kB L' p)).getD [])

/-- The same from the initial state without static place. -/
def lit (pre : List Op) (p : List SStep) : List Op := pre ++ (((stB pre p).map opsOf).getD [])

/-- A body write through `a` on `fp`. -/
def wr (a : Ref) (fp : List Ref) : Item := .step ⟨.write a fp, .body, [⟨a, [], .modify, fp⟩]⟩

/-- A body read through `a` on `fp`. -/
def rd (a : Ref) (fp : List Ref) : Item := .step ⟨.read a fp, .body, [⟨a, [], .observe, fp⟩]⟩

/-- A body that derives an observation of `fp` from `a`, stores it in the result local and
delivers it (B4.6). -/
def viewOf (a : Ref) (fp : List Ref) : List Item :=
  [.step ⟨.derive a fp .observe, .body, [⟨a, [], .observe, fp⟩]⟩,
   .step ⟨.store (.fresh 0) (.loc 0), .body, [⟨.fresh 0, [], .observe, fp⟩, ⟨.root 0, [], .modify, [.loc 0]⟩]⟩]

/-- The `&x` and `&mut x` fields of `x` (`0`) in the leaf `2` of the environment `1`. -/
def fObs : LField := obsF 0 2 1
/-- See `fObs`. -/
def fMut : LField := mutF 0 2 1

/-- A source `0` and an environment `1` of leaf `2`. -/
def preB : List Op := [.enter [] [lf, lf, pt 1], .write 0 [0]]

/-- The environment `1` with the `&x` capture `2` (the literal plan, below). -/
def envObs : List Op := lit preB (elabLit6 0 0 0 [fObs])

/-- The environment `1` with the `&mut x` capture `3` (the literal plan, below). -/
def envMut : List Op := lit preB (elabLit6 0 0 0 [fMut])

/-- The whole environment `1`, designated through its root `1`. -/
def envD : Desig := ⟨.abs 1, [.abs 2], .abs 1, []⟩

/-- The construction site of the formation check: the capture of the binding `0`, written with
the initializer `i`. -/
def siteC (i : Init) : Site := ⟨[i], [⟨0, 0⟩]⟩

/-- A body that reads, or writes, the binding `0`. -/
def bodyR (w : Bool) : Body := ⟨[⟨⟨0, 0⟩, w⟩], []⟩

/-- An invocation without further operand nor result whose body is `body`. -/
def call0 (L : LState) (pre : List Op) (r : RecvMode) (env : Desig) (body : List Item) :=
  inv L pre r env [] [] none [(recvPMode r, [])] [] body none

/-- **The five rows of the table of B6.6.3, on elaborated invocations** (B6.6.1–B6.6.3; B4.4,
B4.5; S1 §43, O1, O3, O6). The environments are the plans of the literal; the invocation is the
plan of block B4 with the environment as receiver: under observation, the reservation is yielded
as is; under modification, it is replaced before `O6`. Each row gives the formation verdict and
the kernel verdict: read through `&x` under `Observe`; read through `&mut x` under `Observe`;
write through `&mut x` under `Observe` (formation refuses, the kernel stops at the write); write
through `&mut x` under `Modify`; write through `&x` under `Modify` (formation refuses, the kernel
stops at the write). A function without environment has no receiver: its plan is the plan of
block B4 for its site. -/
theorem receiver_rows_on_elaborated_invocations :
    (stB preB (elabLit6 0 0 0 [fObs])).map kopsOf = some [.derive 0 [0] .observe, .store 2 2] ∧
    (stB preB (elabLit6 0 0 0 [fMut])).map kopsOf =
      some [.derive 0 [0] .observe, .release 2, .derive 0 [0] .modify, .store 3 2] ∧
    formOK (siteC (.obs ⟨0, 0⟩)) (bodyR false) .observe = true ∧
    ob L0 envObs (call0 L0 envObs .observe envD [rd (.abs 2) [.abs 0]]) =
      some ([.derive 1 [2] .observe, .enter [3] [], .read 2 [0], .exit], .accepted 8) ∧
    formOK (siteC (.mut ⟨0, 0⟩)) (bodyR false) .observe = true ∧
    vd L0 envMut (call0 L0 envMut .observe envD [rd (.abs 3) [.abs 0]]) = some (.accepted 10) ∧
    formOK (siteC (.mut ⟨0, 0⟩)) (bodyR true) .observe = false ∧
    vd L0 envMut (call0 L0 envMut .observe envD [wr (.abs 3) [.abs 0]]) = some (.stopped 8 .reject) ∧
    formOK (siteC (.mut ⟨0, 0⟩)) (bodyR true) .modify = true ∧
    ob L0 envMut (call0 L0 envMut .modify envD [wr (.abs 3) [.abs 0]]) =
      some ([.derive 1 [2] .observe, .release 4, .derive 1 [2] .modify, .enter [5] [],
        .write 3 [0], .exit], .accepted 12) ∧
    formOK (siteC (.obs ⟨0, 0⟩)) (bodyR true) .modify = false ∧
    vd L0 envObs (call0 L0 envObs .modify envD [wr (.abs 2) [.abs 0]]) = some (.stopped 8 .reject) ∧
    (elabCall 1 (Env.top 0) ⟨0, 0, 0⟩ (.mk [] [] none) (.mk [] [] [] [] none)).map
      (·.1.map (·.op)) = some [.enter [] [], .exit] := by
  and_intros <;> decide +kernel

/-- A source `0`, an environment `1` of leaf `2` and an outer environment `3` of leaf `4`. -/
def preC : List Op := [.enter [] [lf, lf, pt 1, lf, pt 3], .write 0 [0]]

/-- The inner environment `1` with the `&mut x` capture `4`. -/
def chIn : List Op := lit preC (elabLit6 0 0 0 [fMut])

/-- The outer environment `3` (root authority `2`) capturing the inner one in modification
(capture `6`) or in observation (capture `5`). -/
def chM : List Op := lit chIn (elabLit6 1 0 0 [.mut (.abs 1) [] [.abs 2] (.abs 4) (.abs 2)])
/-- See `chM`. -/
def chO : List Op := lit chIn (elabLit6 1 0 0 [.obs (.abs 1) [] [.abs 2] (.abs 4) (.abs 2)])

/-- The outer environment `3`, designated through its root `2`. -/
def env2 : Desig := ⟨.abs 3, [.abs 4], .abs 2, []⟩

/-- **Chain of holders, on elaborated invocations** (B6.6.3; S1 §43, O1, O6): the source is
written through the inner capture `4` under a `Modify` receiver on the outer environment whose
link is `Modify`; under an `Observe` receiver the read is accepted and the write stops; through an
observing link the write stops even under a `Modify` receiver. -/
theorem holder_chain_on_elaborated_invocations :
    vd L0 chM (call0 L0 chM .modify env2 [wr (.abs 4) [.abs 0]]) = some (.accepted 16) ∧
    vd L0 chM (call0 L0 chM .observe env2 [rd (.abs 4) [.abs 0]]) = some (.accepted 14) ∧
    vd L0 chM (call0 L0 chM .observe env2 [rd (.abs 4) [.abs 0], wr (.abs 4) [.abs 0]]) =
      some (.stopped 13 .reject) ∧
    vd L0 chO (call0 L0 chO .modify env2 [rd (.abs 4) [.abs 0], wr (.abs 4) [.abs 0]]) =
      some (.stopped 13 .reject) := by
  and_intros <;> decide +kernel

/-- A consuming invocation of the environment `1` (a by-value receiver local of shape `[lf, pt 0]`)
with a body `body`, private locals, destination and result. -/
def mv (L : LState) (pre : List Op) (env : Desig) (dest : Option Desig)
    (locs : List (Option Nat × Nat)) (body : List Item) (res : Option (Ref × Ref)) :=
  inv L pre .moveValue env [] [] dest [(.moveValue, [lf, pt 0])] locs body res

/-- The run of `envMut` and a consuming invocation writing the source through the capture. -/
def a1 : List Op := cat envMut (mv L0 envMut envD none [] [wr (.abs 3) [.abs 0]] none)

/-- After `a1`, a new `&mut x` capture `8` stored in the leaf `2` of the moved environment. -/
def a1r : List Op := lit a1 (elabLit6 1 0 0 [fMut])

/-- **Consuming invocation with a real installation** (B6.6.1, B6.6.2, B6.8.1; B4.4, B4.5;
S1 O1, O3, O4, O6, O7, §43). Reservation of the environment, `O3`, `O1 Modify`, `O6` with the
by-value receiver local `3` (leaf `4`) created by the kernel, incoming `O4` of the environment
into that local, write of the source through the capture now held by the local leaf, `O7`. After
the return the source is written by its root; the capture and the old place are no longer usable.
A second consuming invocation of the same occurrence reaches its `O6` (the fresh local is `5`) and
stops at the incoming transfer, the first refusal: no earlier check of this formalization sees
the moved state. After a new occurrence is established in `1`, the consuming invocation is
accepted. -/
theorem consuming_invocation_on_an_elaborated_plan :
    ob L0 envMut (mv L0 envMut envD none [] [wr (.abs 3) [.abs 0]] none) =
      some ([.derive 1 [2] .observe, .release 4, .derive 1 [2] .modify,
        .enter [5] [(none, 0), (some 3, 0)], .transfer 1 3, .write 3 [0], .exit], .accepted 13) ∧
    observe kB L0 (a1 ++ [.write 0 [0]]) = .accepted 14 ∧
    observe kB L0 (a1 ++ [.write 3 [0]]) = .stopped 13 .reject ∧
    observe kB L0 (a1 ++ [.read 1 [2]]) = .stopped 13 .reject ∧
    ob L0 a1 (mv L0 a1 envD none [] [wr (.abs 3) [.abs 0]] none) =
      some ([.derive 1 [2] .observe, .release 7, .derive 1 [2] .modify,
        .enter [8] [(none, 0), (some 5, 0)], .transfer 1 5, .write 3 [0], .exit],
        .stopped 17 .reject) ∧
    (stB a1 (elabLit6 1 0 0 [fMut])).map kopsOf =
      some [.derive 0 [0] .observe, .release 7, .derive 0 [0] .modify, .store 8 2] ∧
    vd L0 a1r (mv L0 a1r envD none [] [wr (.abs 8) [.abs 0]] none) = some (.accepted 24) := by
  and_intros <;> decide +kernel

/-- **The second consuming transfer, discriminated** (B6.8.1; S1 O4, O6, O7). The joined sequence
asks `.transfer 1 2` towards the first local `2`, dead since the return; the second `O6` adds the
local `3`. Towards the fresh local `3` with the source `Moved`, the transfer stops at the same
step. With a new occurrence established in `1` (the capture `6` stored in it), the transfer
towards the fresh local `3` is accepted and the body writes through the new capture; the transfer
towards the dead local `2` still stops. -/
theorem second_consuming_transfer_discriminated :
    obs (consumed ++ [.derive 1 [1] .observe, .release 6, .derive 1 [1] .modify, .enter [7] [lf],
      .transfer 1 2]) = .stopped 15 .reject ∧
    obs (consumed ++ [.derive 1 [1] .observe, .release 6, .derive 1 [1] .modify, .enter [7] [lf],
      .transfer 1 3]) = .stopped 15 .reject ∧
    obs (consumed ++ [.derive 0 [0] .modify, .store 6 1, .derive 1 [1] .observe, .release 7,
      .derive 1 [1] .modify, .enter [8] [lf], .transfer 1 3, .write 6 [0], .exit]) = .accepted 20 ∧
    obs (consumed ++ [.derive 0 [0] .modify, .store 6 1, .derive 1 [1] .observe, .release 7,
      .derive 1 [1] .modify, .enter [8] [lf], .transfer 1 2]) = .stopped 17 .reject := by
  and_intros <;> decide +kernel

/-- A source `0`, an environment `1` of leaf `2` and a destination `3` (root authority `2`). -/
def preE : List Op := [.enter [] [lf, lf, pt 1, lf], .write 0 [0]]

/-- The environment with the `&mut x` capture `4`. -/
def envE : List Op := lit preE (elabLit6 0 0 0 [fMut])

/-- A consuming invocation delivering an error value: the callee writes the source through the
capture, writes its result local and delivers it to `3`. -/
def mvE : Option (List (PStep Nat) × Ctx) :=
  mv L0 envE envD (some ⟨.abs 3, [.abs 3], .abs 2, []⟩) [lf] [wr (.abs 4) [.abs 0],
    wr (.root 2) [.loc 2]] (some (.loc 2, .root 2))

/-- **A delivered error does not restore the receiver** (B6.8.1; B4.6; S1 O4, O7.4): after a
consuming invocation that delivers its error to the destination, the destination is read, the old
environment is not usable, and the source is written by its root. -/
theorem delivered_error_does_not_restore_the_receiver :
    ob L0 envE mvE = some ([.derive 1 [2] .observe, .release 5, .derive 1 [2] .modify,
      .derive 2 [3] .modify, .enter [6, 7] [(none, 0), (some 4, 0), (none, 0)], .transfer 1 4,
      .write 4 [0], .write 9 [6], .transfer 6 3, .exit], .accepted 16) ∧
    observe kB L0 (cat envE mvE ++ [.read 2 [3]]) = .accepted 17 ∧
    observe kB L0 (cat envE mvE ++ [.read 1 [2]]) = .stopped 16 .reject ∧
    observe kB L0 (cat envE mvE ++ [.write 0 [0]]) = .accepted 17 := by
  and_intros <;> decide +kernel

/-- A source `0`, an environment `1` of leaf `2` holding the observation `4` of the source, a
buffer `3` (root authority `2`) and a holder `4` (root authority `3`). -/
def preW : List Op :=
  [.enter [] [lf, lf, pt 1, lf, lf], .write 0 [0], .write 2 [3], .derive 0 [0] .observe, .store 4 2]

/-- An invocation under observation of the environment, with a `Modify` access to the buffer `3`
as second operand; the body reads through the capture and writes the buffer. -/
def callArg (pre : List Op) : Option (List (PStep Nat) × Ctx) :=
  inv L0 pre .observe envD [.mk 1 .modifyAccess (.desig ⟨.abs 3, [.abs 3], .abs 2, []⟩)] [] none
    [(.observeAccess, []), (.modifyAccess, [])] [] [rd (.abs 4) [.abs 0],
      wr (.param 1) [.abs 3]] none

/-- The first invocation. -/
def w1 : List Op := cat preW (callArg preW)

/-- **Refuted: "a whole environment suffices for a second invocation"** (B6.7.3; B4.4; S1 O1).
After a first invocation, a second one is accepted. Once another holder keeps an observation `8`
of the buffer, the second invocation stops at the `O1 Modify` of its argument (phase 3), while the
environment is still whole and read through its capture; after the legal end of that observation
it is accepted. -/
theorem whole_environment_does_not_suffice_for_a_second_invocation :
    vd L0 w1 (callArg w1) = some (.accepted 21) ∧
    ob L0 (w1 ++ [.derive 2 [3] .observe, .store 8 4]) (callArg (w1 ++ [.derive 2 [3] .observe, .store 8 4])) =
      some ([.derive 1 [2] .observe, .derive 2 [3] .observe, .release 10, .derive 2 [3] .modify,
        .enter [9, 11] [], .read 4 [0], .write 11 [3], .exit], .stopped 18 .reject) ∧
    observe kB L0 (w1 ++ [.derive 2 [3] .observe, .store 8 4, .read 4 [0]]) = .accepted 16 ∧
    vd L0 (w1 ++ [.derive 2 [3] .observe, .store 8 4, .release 8])
      (callArg (w1 ++ [.derive 2 [3] .observe, .store 8 4, .release 8])) = some (.accepted 24) := by
  and_intros <;> decide +kernel

/-- A source `0`, an environment `1` of leaf `2` holding the observation `4` of the source, and two
destinations `3` and `4` (root authorities `2` and `3`). -/
def preR : List Op := [.enter [] [lf, lf, pt 1, lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 4 2]

/-- An invocation under observation that delivers to `d` a view of the source derived from the
capture `4`. -/
def resTo (pre : List Op) (d dr : Nat) : Option (List (PStep Nat) × Ctx) :=
  inv L0 pre .observe envD [] [] (some ⟨.abs d, [.abs d], .abs dr, []⟩) [(.observeAccess, [])] [lf]
    (viewOf (.abs 4) [.abs 0]) (some (.loc 0, .root 0))

/-- **Refuted: "a dependent result still active forbids a second invocation"** (B6.7.3; B4.6;
S1 O1, O7.4): with the first view of the source still active, a second invocation of the same
interface, to another destination, is accepted; both views then restrict the source. -/
theorem active_dependent_result_does_not_forbid_a_second_invocation :
    vd L0 preR (resTo preR 3 2) = some (.accepted 11) ∧
    vd L0 (cat preR (resTo preR 3 2)) (resTo (cat preR (resTo preR 3 2)) 4 3) = some (.accepted 18) ∧
    observe kB L0 (cat (cat preR (resTo preR 3 2)) (resTo (cat preR (resTo preR 3 2)) 4 3) ++
      [.write 0 [0]]) = .stopped 18 .reject := by
  and_intros <;> decide +kernel

/-- A source `0`, an environment `1` whose leaf `2` holds a value, and two destinations. -/
def preL : List Op := [.enter [] [lf, lf, pt 1, lf, lf], .write 0 [0], .write 1 [2]]

/-- An invocation under modification that writes the leaf of the environment and delivers to `d`
a view of that leaf derived from its receiver parameter. -/
def leafView (pre : List Op) (d dr : Nat) : Option (List (PStep Nat) × Ctx) :=
  inv L0 pre .modify envD [] [] (some ⟨.abs d, [.abs d], .abs dr, []⟩) [(.modifyAccess, [])] [lf]
    (wr (.param 0) [.abs 2] :: viewOf (.param 0) [.abs 2]) (some (.loc 0, .root 0))

/-- The first invocation, whose view `8` of the leaf is delivered to `3`. -/
def l1 : List Op := cat preL (leafView preL 3 2)

/-- **The real refusal: an exclusive acquisition under an observation of the same leaf** (B6.7.3;
B4.4; S1 O1, §43). After a first invocation under modification delivers a view of the receiver
leaf, a second invocation of the same interface stops at its `O1 Modify` of the environment
(phase 3 of block B4). After the legal end of the view it is accepted. -/
theorem receiver_leaf_view_blocks_the_exclusive_acquisition :
    vd L0 preL (leafView preL 3 2) = some (.accepted 13) ∧
    ob L0 l1 (leafView l1 4 3) = some ([.derive 1 [2] .observe, .release 9, .derive 1 [2] .modify,
      .derive 3 [4] .modify, .enter [10, 11] [(none, 0)], .write 10 [2], .derive 10 [2] .observe,
      .store 13 6, .transfer 6 4, .exit], .stopped 15 .reject) ∧
    vd L0 (l1 ++ [.release 8]) (leafView (l1 ++ [.release 8]) 4 3) = some (.accepted 24) := by
  and_intros <;> decide +kernel

/-- A source `0`, an environment `1` of leaf `2` and two destinations `3`, `4`, with the
`&mut x` capture `5`. -/
def envS : List Op := lit [.enter [] [lf, lf, pt 1, lf, lf], .write 0 [0]] (elabLit6 0 0 0 [fMut])

/-- An invocation under modification whose body reads and writes the source through the capture,
then delivers to `d` a view of the source derived from the capture. -/
def srcView (pre : List Op) (d dr : Nat) : Option (List (PStep Nat) × Ctx) :=
  inv L0 pre .modify envD [] [] (some ⟨.abs d, [.abs d], .abs dr, []⟩) [(.modifyAccess, [])] [lf]
    (rd (.abs 5) [.abs 0] :: wr (.abs 5) [.abs 0] :: viewOf (.abs 5) [.abs 0]) (some (.loc 0, .root 0))

/-- **Under a view of the source, a second invocation of the same interface** (B6.7.3; S1 O1,
§43): it acquires its `Modify` receiver, enters and reads the source through the capture (a
compatible effective use), and stops at the write of the source, the referent of the view. After
the legal end of the view the second invocation is accepted. -/
theorem source_view_admits_reading_and_stops_the_write :
    vd L0 envS (srcView envS 3 2) = some (.accepted 17) ∧
    ob L0 (cat envS (srcView envS 3 2)) (srcView (cat envS (srcView envS 3 2)) 4 3) =
      some ([.derive 1 [2] .observe, .release 11, .derive 1 [2] .modify, .derive 3 [4] .modify,
        .enter [12, 13] [(none, 0)], .read 5 [0], .write 5 [0], .derive 5 [0] .observe,
        .store 15 6, .transfer 6 4, .exit], .stopped 23 .reject) ∧
    vd L0 (cat envS (srcView envS 3 2) ++ [.release 10])
      (srcView (cat envS (srcView envS 3 2) ++ [.release 10]) 4 3) = some (.accepted 29) := by
  and_intros <;> decide +kernel

/-- An invocation of the environment from its own callee body: the receiver of the nested
invocation is derived from `src`. -/
def nested (cap : Nat) (src : Ref) : Item :=
  .call (invokeSite .observe ⟨.abs 1, [.abs 2], src, []⟩ [] [] none)
    (.mk [(.observeAccess, [])] [] [rd (.abs cap) [.abs 0]] [] none)

/-- **Reentrance** (B6.7.4; B4.4; S1 O1, O6, §43): a nested invocation of the same environment
whose receiver is derived from the parameter of the current activation is accepted, under an
`Observe` and under a `Modify` outer receiver; one that has recourse to the root of the
environment, held by the suspended caller frame, stops at its derivation. -/
theorem reentrance_through_the_current_parameter_only :
    vd L0 envObs (call0 L0 envObs .observe envD [rd (.abs 2) [.abs 0], nested 2 (.param 0)]) =
      some (.accepted 12) ∧
    vd L0 envObs (call0 L0 envObs .observe envD [rd (.abs 2) [.abs 0], nested 2 (.abs 1)]) =
      some (.stopped 7 .reject) ∧
    vd L0 envMut (call0 L0 envMut .modify envD [wr (.abs 3) [.abs 0], nested 3 (.param 0)]) =
      some (.accepted 16) ∧
    vd L0 envMut (call0 L0 envMut .modify envD [wr (.abs 3) [.abs 0], nested 3 (.abs 1)]) =
      some (.stopped 11 .reject) := by
  and_intros <;> decide +kernel

/-- A source `0` and an environment `1` of parts `2` and `3`, the part `3` holding a value, with
the `&mut x` capture `3` stored in the part `2`. -/
def envP : List Op := lit [.enter [] [lf, lf, pt 1, pt 1], .write 0 [0], .write 1 [3]] (elabLit6 0 0 0 [fMut])

/-- The operand `0` designating the source through the capture `cap`, in mode `m`. -/
def dv (cap : Nat) (m : PMode) : Operand := .mk 0 m (.desig ⟨.abs 0, [.abs 0], .abs cap, []⟩)

/-- The operand `1` designating the footprint `fp` of the environment `e` through its root `rt`,
in mode `m`. -/
def partOp (e rt : Nat) (m : PMode) (fp : List Nat) : Operand :=
  .mk 1 m (.desig ⟨.abs e, fp.map .abs, .abs rt, []⟩)

/-- **Protection of the origin on true parts of one environment** (B6.6.4; B4.4; S1 §72.3, O1,
O6). A `Modify` derivative of the capture `3` enters alone, or with an observation of the other
part `3`. With an observation of the part `2` that holds its origin, the elaborated plan stops
before `O6`, at its phase-3 `O1 Modify` from the capture (the observation of the holder makes the
capture exercisable in observation only). With a `Modify` access to the whole environment it stops
at `O6` (§72.3). An observing derivative enters with an observation, or a `Modify` access, of the
part that holds its origin. -/
theorem origin_protection_on_parts_of_one_environment :
    vd L0 envP (cl L0 envP [dv 3 .modifyAccess] [] [(.modifyAccess, [])] [wr (.param 0) [.abs 0]]) =
      some (.accepted 13) ∧
    vd L0 envP (cl L0 envP [dv 3 .modifyAccess, partOp 1 1 .observeAccess [3]] []
      [(.modifyAccess, []), (.observeAccess, [])] [wr (.param 0) [.abs 0]]) = some (.accepted 14) ∧
    ob L0 envP (cl L0 envP [dv 3 .modifyAccess, partOp 1 1 .observeAccess [2]] []
      [(.modifyAccess, []), (.observeAccess, [])] []) =
      some ([.derive 3 [0] .observe, .derive 1 [2] .observe, .release 4, .derive 3 [0] .modify,
        .enter [6, 5] [], .exit], .stopped 10 .reject) ∧
    ob L0 envP (cl L0 envP [dv 3 .modifyAccess, partOp 1 1 .modifyAccess [2, 3]] []
      [(.modifyAccess, []), (.modifyAccess, [])] []) =
      some ([.derive 3 [0] .observe, .derive 1 [2, 3] .observe, .release 4, .release 5,
        .derive 3 [0] .modify, .derive 1 [2, 3] .modify, .enter [6, 7] [], .exit], .stopped 13 .reject) ∧
    vd L0 envP (cl L0 envP [dv 3 .observeAccess, partOp 1 1 .observeAccess [2]] []
      [(.observeAccess, []), (.observeAccess, [])] [rd (.param 0) [.abs 0]]) = some (.accepted 12) ∧
    vd L0 envP (cl L0 envP [dv 3 .observeAccess, partOp 1 1 .modifyAccess [2]] []
      [(.observeAccess, []), (.modifyAccess, [])] []) = some (.accepted 13) := by
  and_intros <;> decide +kernel

/-- From the base frame of `LG`, the `Modify` derivation `1` of the global and a frame that
receives it, with an environment `1` of leaf `2` (root authority `2`) holding the `&mut` capture
`4` of the global. -/
def envG : List Op :=
  lit' LG [.derive 0 [0] .modify, .enter [1] [lf, pt 1]] (elabLit6 0 0 0 [.mut (.abs 1) [] [.abs 0] (.abs 2) (.abs 2)])

/-- The environment `1` of `envG`, designated through its root `2`. -/
def envDG : Desig := ⟨.abs 1, [.abs 2], .abs 2, []⟩

/-- An invocation under modification writing the global through the capture `4`. -/
def gInv (pre : List Op) : Option (List (PStep Nat) × Ctx) :=
  call0 LG pre .modify envDG [wr (.abs 4) [.abs 0]]

/-- **Global storage at the kernel** (B6.6.3, B6.12.3; S1 §28, §43, §90, O6.3). The closure that
captures the global in modification writes it at each invocation that receives the modification of
the environment, and through an intermediate frame. A callee without parameter writes the global
through no authority: the capture, the static root, the parameter of its caller, its caller's
environment root. A `Modify` derivative of the capture enters alone; with an observation of the
leaf that holds its origin it stops before `O6`, at its `O1 Modify`; an observing derivative
enters with it. Twin by declared requirement: a plain function whose implicit `Modify`
requirement is derived by the caller from the chain issued from the base and passed under `O6`
writes the global. -/
theorem captured_global_on_elaborated_invocations :
    ob LG envG (gInv envG) = some ([.derive 2 [2] .observe, .release 5, .derive 2 [2] .modify,
      .enter [6] [], .write 4 [0], .exit], .accepted 12) ∧
    vd LG (cat envG (gInv envG)) (gInv (cat envG (gInv envG))) = some (.accepted 18) ∧
    vd LG envG (call0 LG envG .modify envDG [.call (invokeSite .modify ⟨.abs 1, [.abs 2], .param 0, []⟩
      [] [] none) (.mk [(.modifyAccess, [])] [] [wr (.abs 4) [.abs 0]] [] none)]) = some (.accepted 17) ∧
    vd LG envG (cl LG envG [] [] [] [wr (.abs 4) [.abs 0]]) = some (.stopped 7 .reject) ∧
    vd LG envG (cl LG envG [] [] [] [wr (.abs 0) [.abs 0]]) = some (.stopped 7 .reject) ∧
    vd LG envG (cl LG envG [] [] [] [wr (.abs 1) [.abs 0]]) = some (.stopped 7 .reject) ∧
    vd LG envG (cl LG envG [] [] [] [wr (.abs 2) [.abs 2]]) = some (.stopped 7 .reject) ∧
    vd LG envG (cl LG envG [dv 4 .modifyAccess] [] [(.modifyAccess, [])] [wr (.param 0) [.abs 0]]) =
      some (.accepted 12) ∧
    vd LG envG (cl LG envG [dv 4 .modifyAccess, partOp 1 2 .observeAccess [2]] []
      [(.modifyAccess, []), (.observeAccess, [])] []) = some (.stopped 9 .reject) ∧
    vd LG envG (cl LG envG [dv 4 .observeAccess, partOp 1 2 .observeAccess [2]] []
      [(.observeAccess, []), (.observeAccess, [])] [rd (.param 0) [.abs 0]]) = some (.accepted 11) ∧
    ob LG [.derive 0 [0] .modify, .enter [1] [lf, pt 1]]
      (cl LG [.derive 0 [0] .modify, .enter [1] [lf, pt 1]] [] [⟨.abs 1, [.abs 0], .modify, []⟩] []
        [wr (.abs 3) [.abs 0]]) =
      some ([.derive 1 [0] .modify, .enter [3] [], .write 3 [0], .exit], .accepted 6) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
