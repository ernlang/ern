import Ern.ControlFlow.VEffectsCheck
import Ern.ControlFlow.ObsWitnessCentral

/-!
# A transfer between two contexts: program, schedule, graphs

One execution of three contexts on the raw instance (B1.4.1.4; C44–C46, C51; Spec 1 §63), and
two event graphs for it.

Context 0 writes 9 in the `Confined` leaf 4, empties the leaf 5 by a transfer into a local of a
frame that it reads and leaves, derives the authorities, and creates the contexts 1 and 2.
Context 2 transfers the leaf 4 into the leaf 5, releases its authority, and writes the `Atomic`
unit of leaf 1 with `release`. Context 1 reads that unit with `acquire`, then reads the leaf 5.

In the graph `XW.G false` the `acquire` read of context 1 reads from the `release` write of
context 2: `hb` relates the release of the authority to the read of the leaf 5. In the graph
`XW.G true` it reads from the initial write, of the same value: no `hb` relates context 2 to
context 1.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace XW

/-- The deferred effect of the instance, with the identity as passive representation. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance, on the bounds in which every value is valid. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK ty0)

/-- The body of context 1: it reads the unit of leaf 1 with `acquire`, then the leaf 5. -/
def reader : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.readShared 5 1 .acquire) (x := some 0),
    owOp ty0 T D (.kernel (.read 3 [5]) ()) (x := some 1)]

/-- The body of context 2: it transfers the leaf 4 into the leaf 5, releases its authority, and
writes the unit of leaf 1 with `release`. -/
def mover : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.transfer 4 5) ()),
    owOp ty0 T D (.kernel (.release 4) ()),
    owOp ty0 T D (.store 6 [1] (some .release) (fun _ => 0))]

/-- The program. The authority 3 covers the leaves 4 and 5 in `Modify` and is given to context
1; the authority 4 is derived from it and given to context 2: the authority 3 has an effective
mode on the leaves 4 and 5 only once context 2 has released the authority 4 (Spec 1 §43). -/
def prog : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.write 0 [4]) (fun _ => 9)),
    owOp ty0 T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (bseq [owOp ty0 T D (.kernel (.transfer 5 7) ()),
        owOp ty0 T D (.kernel (.read 2 [7]) ())]),
    owOp ty0 T D (.kernel (.derive 0 [4, 5] .modify) ()),
    owOp ty0 T D (.kernel (.derive 3 [4, 5] .modify) ()),
    owOp ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    owOp ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    .spawn (fun _ => ⟨.spawn [3, 5] [], rfl⟩) .trap reader (some 0),
    .spawn (fun _ => ⟨.spawn [4, 6] [], rfl⟩) .trap mover (some 1)]

/-- The schedule: the creator, then context 2, then context 1. -/
def sched : List (Move (owI ty0 T D)) :=
  (List.replicate 30 0 ++ List.replicate 7 2 ++ List.replicate 4 1).map fun c =>
    owMv ty0 T D c (fun _ => 0) (fun _ => 0)

/-- The trace. -/
abbrev tr := owTrace ty0 T D OW42.V0 prog sched .localStop
/-- The operation steps. -/
abbrev steps := owSteps ty0 T D OW42.V0 prog sched .localStop
/-- The named states. -/
abbrev σ := owNamed ty0 T D OW42.V0 prog sched .localStop
/-- The initial state. -/
abbrev st₀ : EState := (owInit ty0 T D OW42.V0 prog).st
/-- The last configuration of the run. -/
abbrev fin := owFinal ty0 T D OW42.V0 prog sched .localStop

/-- The labels of the steps (Spec 1 §60, §62, §63, §66, §67, §72, §73; C4, C37, C39). -/
def lbls : List Label :=
  [.kernel 0 (.write 0 [4]), .kernel 0 (.derive 0 [5] .modify),
   .kernel 0 (.enter [1] [(none, 0)]), .kernel 0 (.transfer 5 7), .kernel 0 (.read 2 [7]),
   .kernel 0 .exit, .kernel 0 (.derive 0 [4, 5] .modify), .kernel 0 (.derive 3 [4, 5] .modify),
   .kernel 0 (.derive 0 [1] .observe), .kernel 0 (.derive 0 [1] .observe),
   .spawn 0 [3, 5] [], .spawn 0 [4, 6] [], .kernel 2 (.transfer 4 5), .kernel 2 (.release 4),
   .writeShared 2 6 [1] (some .release) .store, .readShared 1 5 1 .acquire 0,
   .kernel 1 (.read 3 [5])]

/-- The graphs. Event 0 is the initial write of the unit of leaf 1. The events of the steps of
context 0 are 1 to 11 and 13; event 6, of the frame exit, ends the validity of the storage of
the leaf 7. Events 12 and 14 are the starts of contexts 1 and 2. Events 15 to 17 are those of
context 2: the transfer, the release of the authority, the `release` write. Events 18 and 19
are those of context 1: the `acquire` read and the read of the leaf 5. With `twin` the `acquire`
read reads from the initial write; otherwise from the write of context 2. -/
def G (twin : Bool) : ListGraph 20 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨17, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => accEv 0 0 (.plain (rLeaf 4) .write)
    | 2 => pEv 0 1 | 3 => pEv 0 2 | 4 => pEv 0 3
    | 5 => accEv 0 4 (.plain (rLeaf 7) .read)
    | 6 => valEv 0 5 false 7
    | 7 => pEv 0 6 | 8 => pEv 0 7 | 9 => pEv 0 8 | 10 => pEv 0 9
    | 11 => lEv 0 10 0 (.spawn 1) | 12 => lEv 1 10 1 (.start 1)
    | 13 => lEv 0 11 0 (.spawn 2) | 14 => lEv 2 11 1 (.start 2)
    | 15 => pEv 2 12 | 16 => pEv 2 13
    | 17 => accEv 2 14 (.atomic 1 .release (.write 0))
    | 18 => accEv 1 15 (.atomic 1 .acquire (.read 0))
    | _ => accEv 1 16 (.plain (rLeaf 5) .read)
  uRange := rLeaf
  rf := [(if twin then 0 else 17, 18)]
  mo := [(0, 17)]

/-- The correspondence: one event for each step, and the starts of the created contexts. -/
def K : StepEvents (Fin 20) :=
  listK [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19] [(1, 12), (2, 14)] []

/-- The initial writes. -/
def init (e : Fin 20) : Bool := e.val == 0

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sid (e : Fin 20) : Nat :=
  if e.val = 0 ∨ e.val = 17 ∨ e.val = 18 then 1 else if e.val = 1 then 4
  else if e.val = 5 then 7 else if e.val = 19 then 5 else 0

set_option maxHeartbeats 4000000 in
/-- The executor follows the schedule. -/
theorem ok : owOk ty0 T D OW42.V0 prog sched .localStop = true := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The labels of the steps of the trace are `lbls`. -/
theorem labels_eq : olabels steps = lbls := by decide +kernel

/-- The steps of the trace form a chain from the initial state. -/
theorem chain : OChain mutexLayout T D st₀ steps := obsRecs_chain (owPreExec ok)

set_option maxHeartbeats 16000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRun {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σ lbls := by
  have hls : ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (σ i) (σ (i + 1)) := ochain_lstep chain
  have hmap : (steps.map fun x => eLabel x.req x.ctx x.obs.1) = lbls := labels_eq
  rw [hmap] at hls
  refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
  match i, hi with
  | 0, _ => cases hlb; encap_step
  | 1, _ => cases hlb; encap_step
  | 2, _ => cases hlb; encap_step
  | 3, _ => cases hlb; encap_step
  | 4, _ => cases hlb; encap_step
  | 5, _ => cases hlb; encap_step
  | 6, _ => cases hlb; encap_step
  | 7, _ => cases hlb; encap_step
  | 8, _ => cases hlb; encap_step
  | 9, _ => cases hlb; encap_step
  | 10, _ => cases hlb; encap_step
  | 11, _ => cases hlb; encap_step
  | 12, _ => cases hlb; encap_step
  | 13, _ => cases hlb; encap_step
  | 14, _ => cases hlb; encap_step
  | 15, _ => cases hlb; encap_step
  | 16, _ => cases hlb; encap_step

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution, for each graph (C29, C31). -/
def dat (twin : Bool) : AccessData (G twin).toGraph (olabels steps) K :=
  ⟨sid, init, by cases twin <;> decide +kernel, by cases twin <;> decide +kernel,
    initOrigin_of_check (lbls := olabels steps) (listK_none (by decide +kernel))
      (by cases twin <;> decide +kernel)⟩

end XW

end Ern.ControlFlow
