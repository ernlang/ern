import Ern.ControlFlow.B7.WitRights
import Ern.ControlFlow.B7.WitLaunch

/-!
# B7 — witnesses on emitted plans: frames, pools and handles (B7.30–40, B7.26–29)

Witnesses of nature « noyau » on plans emitted by `elabSite`, run from `f0` with the encapsulation
check; hand-written prefixes, suffixes and insertions are declared as such. Each run that a theorem
calls encapsulated is a run of the checked runner that executes the whole script (`obs` ends with
`done`), and `encapsulated_of_runS` gives its `EncapsulatedTrace` from `(f0, [], [])` with empty
registries (C10 is outside this domain: no registry entry is ever created).

* Exercise without ancestry (B7.30–32): `movedOwner`, `movedByCall`, `posted`, and the direct
  storage above the frame of a local, refused.
* Pools (B7.34–37): the creating frame under a surviving access, and a child surviving its creating
  frame on a surviving origin.
* Handle (B7.38–40): the handle keeps the loan; the completion observed does not give the release;
  a view, a dependency left in the storage of the creator, a dependency taken by identity.
* Diagnostic runs (B7.26–29): the runs of the negatives are encapsulated traces.

A `join` of a live task that is not done is a non-activation (C8): it is qualified `wait`, not
`refused`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitFrames

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
  Ern.ControlFlow.B7.Wit Ern.ControlFlow.B7.WitRights Ern.ControlFlow.B7.WitLaunch

/-- The labels of the executed steps of a checked script from `f0`. -/
def labs (sc : List Seg) : List Label := (runS kFrames mutexLayout true f0 sc).recs.map (·.lbl)

/-- The frame of the place `p` in the state reached (S1 §40, `placeFrame`). -/
def pf (sc : List Seg) (p : Nat) : Option Nat := (finS sc).flat.pframe p

/-- Whether the frame `f` is `g` or one of its ancestors in the state reached (C3). -/
def ancF (sc : List Seg) (f g : Nat) : Bool := decide ((finS sc).ancestorC f g)

/-- Whether both anchor orders hold in the state reached (S1 §44, §54; C2). -/
def anch (sc : List Seg) : Bool := decide (AnchorOrderC (finS sc) ∧ AnchorOrderHeldC (finS sc))

/-- The checked run of a script is an encapsulated trace from `(f0, [], [])` (C44–C46). -/
theorem encap (pm : ProviderMeta) (sc : List Seg) :
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], []) (labs sc) (finS sc, [], []) :=
  encapsulated_of_runS kFrames mutexLayout pm f0 sc

/-! ## Exercise without ancestry (B7.30–32) -/

/-- `movedOwner`: after the worker of `owned1` (context 1, frame 2, parameter 5) has written `H`,
the emitted plan moves `X` by value into the local 4 of context 2 (frame 3). -/
def movedOwner : List Seg :=
  owned1 ++ [R 1 (.write 5 [3]), pl (elabSite (site [op .moveValue 1 1 0] [0] envO))]

/-- **The worker keeps its right when the owner moves to another context** (B7.30–31): every step
is accepted; the frame of `H` becomes the frame 3, which is not an ancestor of the frame 2 of the
worker (before, frame 1 was); the worker still writes and reads `H`; the new context does not read
`H` through the root it now reaches; both anchor orders hold in the final state, and the run with
the write of the worker is an encapsulated trace. -/
theorem worker_keeps_its_right_when_the_owner_moves_to_another_context (pm : ProviderMeta) :
    obs movedOwner = (15, .done) ∧ pf movedOwner 3 = some 3 ∧ ancF movedOwner 3 2 = false ∧
    ancF owned1 1 2 = true ∧ obs (movedOwner ++ [R 1 (.write 5 [3])]) = (16, .done) ∧
    obs (movedOwner ++ [R 1 (.read 5 [3])]) = (16, .done) ∧
    obs (movedOwner ++ [R 2 (.read 3 [3])]) = (15, .refused) ∧
    anch movedOwner = true ∧ anch (movedOwner ++ [R 1 (.write 5 [3])]) = true ∧
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], []) (labs (movedOwner ++ [R 1 (.write 5 [3])]))
      (finS (movedOwner ++ [R 1 (.write 5 [3])]), [], []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, encap pm _⟩ <;> decide +kernel

/-- `movedByCall`: the same owner moved by an ordinary O4 into the local 4 of a frame 3 that
context 0 enters after the creation of the worker. Hand-written suffix. -/
def movedByCall : List Seg :=
  owned1 ++ [R 0 (.derive 1 [1] .modify), R 0 (.enter [6] [(none, 0)]), R 0 (.transfer 1 4)]

/-- **The worker keeps its right when the owner moves into a callee frame** (B7.30–31): without a
second launch, but with the move of the owner, the frame of `H` becomes the callee frame 3, not an
ancestor of the frame of the worker; the worker still writes `H`; frame 3 does not exit; both
anchor orders hold, and the run is an encapsulated trace. -/
theorem worker_keeps_its_right_when_the_owner_moves_into_a_callee_frame (pm : ProviderMeta) :
    obs movedByCall = (12, .done) ∧ pf movedByCall 3 = some 3 ∧ ancF movedByCall 3 2 = false ∧
    obs (movedByCall ++ [R 1 (.write 5 [3])]) = (13, .done) ∧
    obs (movedByCall ++ [R 0 .exit]) = (12, .refused) ∧
    anch movedByCall = true ∧ anch (movedByCall ++ [R 1 (.write 5 [3])]) = true ∧
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], []) (labs (movedByCall ++ [R 1 (.write 5 [3])]))
      (finS (movedByCall ++ [R 1 (.write 5 [3])]), [], []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, encap pm _⟩ <;> decide +kernel

/-- `X` (place 1) owns `H` (place 3), which owns `B` (place 4); the creator derives `dB`
(authority 5, `Modify` over the leaf of `B`). Hand-written. -/
def mailP : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.write 2 [2]),
   R 0 (.alloc 2 1 [(none, 0)]), R 0 (.write 3 [3]), R 0 (.alloc 2 3 [(none, 0)]),
   R 0 (.derive 4 [4] .modify)]

/-- The structure of `mailP`. -/
def envM : Env :=
  ⟨[⟨P 1, [P 1], [P 1, P 3, P 4]⟩, ⟨P 2, [P 2], [P 2]⟩, ⟨P 3, [P 3], [P 3, P 4]⟩,
    ⟨P 4, [P 4], [P 4]⟩],
   [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩, ⟨Au 3, [P 3], some (P 1)⟩, ⟨Au 4, [P 4], some (P 3)⟩,
    ⟨Au 5, [P 4], none⟩, ⟨Au 7, [P 3], none⟩]⟩

/-- The C4 site of the worker: a `Modify` access on `H`. -/
def mailSite1 : Site := site [op .modifyAccess 3 3] [] envM []

/-- The C5 site of context 2: a `Modify` access on `B` through `dB`, and `X` moved by value. -/
def mailSite2 : Site := site [op .modifyAccess 4 5, op .moveValue 1 1 0] [1] envM [(none, 0), (none, 0)]

/-- `mailbox`: the worker (context 1, frame 2) by C4 with a `Modify` access on `H` (parameter 7);
then context 2 (frame 3) by C5 with a `Modify` access on `B` through `dB` (parameter 10) and `X`
moved by value into its local 5; its second local is the place 6 (root 13). -/
def mailbox : List Seg :=
  mailP ++ [pl (elabSite mailSite1), pl (elabSite mailSite2)]

/-- `posted`: context 2 initialises its local 6, derives an observation 14 of it and stores it in
the leaf of `B`. Hand-written suffix. -/
def posted : List Seg :=
  mailbox ++ [R 2 (.write 13 [6]), R 2 (.derive 13 [6] .observe), R 2 (.store 14 4)]

/-- The releases of the parameter `dB′` by context 2 and of `dB` by the creator. Hand-written. -/
def postedRel : List Seg := [R 2 (.release 10), R 0 (.release 5)]

/-- **A worker reads a local of a context created after it** (B7.32): every step is accepted. While
`dB′` or `dB` is active the worker does not read the local; once both are released (on the emitted
plan, `dB` stays with the creator, which reborrows it), the worker reads the place 6, a local of
frame 3, which is not an ancestor of its frame 2; it does not write it. Context 2 then neither
writes its local nor terminates. Both anchor orders hold in the final state, and the run with the
read is an encapsulated trace. -/
theorem worker_reads_a_local_of_a_context_created_after_it (pm : ProviderMeta) :
    obs mailbox = (19, .done) ∧ obs posted = (22, .done) ∧
    obs (posted ++ [R 1 (.read 14 [6])]) = (22, .refused) ∧
    obs (posted ++ [R 2 (.release 10), R 1 (.read 14 [6])]) = (23, .refused) ∧
    obs (posted ++ postedRel ++ [R 1 (.read 14 [6])]) = (25, .done) ∧
    obs (posted ++ postedRel ++ [R 1 (.write 14 [6])]) = (24, .refused) ∧
    pf (posted ++ postedRel) 6 = some 3 ∧ ancF (posted ++ postedRel) 3 2 = false ∧
    obs (posted ++ postedRel ++ [R 2 (.write 13 [6])]) = (24, .refused) ∧
    obs (posted ++ postedRel ++ [.req 2 .term]) = (24, .refused) ∧
    anch (posted ++ postedRel) = true ∧
    EncapsulatedTrace pm kFrames mutexLayout (f0, [], [])
      (labs (posted ++ postedRel ++ [R 1 (.read 14 [6])]))
      (finS (posted ++ postedRel ++ [R 1 (.read 14 [6])]), [], []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, encap pm _⟩ <;> decide +kernel

/-- **`posted` is refused by R1-M** (B7.33): on the state just before the launch of `mailSite2`
(item 9, its only launch item), the C5 is refused, and already its transfer of `X`: the worker holds
the active derivative 7 over `H`, owned by `X`. Twin: after the release of that derivative by the
worker, the transfer passes, and the C5 is still refused after the cessions, the creator keeping
`dB` (authority 5, from which the plan derived the parameter) over the storage carried by `X`. -/
theorem posted_is_refused_by_r1m :
    launchIdx (elabSite mailSite2) = [9] ∧
    r1m (mailP ++ [pl (elabSite mailSite1), pl ((elabSite mailSite2).take 9)]) [10]
      [(none, 0), (none, 0)] [(1, 5)] = false ∧
    (let s := finS (mailP ++ [pl (elabSite mailSite1), pl ((elabSite mailSite2).take 9)])
     decide (r1mTransfers 0 s.nF (spawnCreate s 0 [(none, 0), (none, 0)]) [(1, 5)])) = false ∧
    obs (mailP ++ [pl (elabSite mailSite1), R 1 (.release 7), pl ((elabSite mailSite2).take 9)]) =
      (18, .done) ∧
    (let s := finS (mailP ++ [pl (elabSite mailSite1), R 1 (.release 7),
      pl ((elabSite mailSite2).take 9)])
     decide (r1mTransfers 0 s.nF (spawnCreate s 0 [(none, 0), (none, 0)]) [(1, 5)])) = true ∧
    r1m (mailP ++ [pl (elabSite mailSite1), R 1 (.release 7), pl ((elabSite mailSite2).take 9)])
      [10] [(none, 0), (none, 0)] [(1, 5)] = false := by
  and_intros <;> decide +kernel

/-- Context 0 enters frame 1 with two locals and derives an observation 3 of its local 1.
Hand-written: no launch site. -/
def localView : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.derive 1 [1] .observe)]

/-- **An access to a local is not stored above its frame** (B7.32; S1 §44): the observation of a
local of frame 1 is not stored in the static place 0 of the base frame; it is stored in another
local of frame 1. -/
theorem access_to_a_local_is_not_stored_above_its_frame :
    obs localView = (3, .done) ∧ obs (localView ++ [R 0 (.store 3 0)]) = (3, .refused) ∧
    obs (localView ++ [R 0 (.store 3 2)]) = (4, .done) := by
  and_intros <;> decide +kernel

/-! ## Pools: the creating frame and the surviving origin (B7.34–37, B7.9–10) -/

/-- A local initialised. Hand-written. -/
def lentP : List Seg := [R 0 (.enter [] [(none, 0)]), R 0 (.write 1 [1])]

/-- The structure of `lentP`. -/
def envLt : Env := ⟨[⟨P 1, [P 1], [P 1]⟩], [⟨Au 1, [P 1], none⟩]⟩

/-- `lent`: the emitted plan of a `Modify` access on the local (parameter 3), then the new context
writes it. -/
def lent : List Seg :=
  lentP ++ [pl (elabSite (site [op .modifyAccess 1 1] [] envLt [])), R 1 (.write 3 [1])]

/-- **The release alone gives the right back** (B7.2.3, C4): the creator does not read the local
while the parameter is active; after its release alone, the new context still live, it reads and
writes it. -/
theorem release_alone_gives_the_right_back :
    obs lent = (7, .done) ∧ obs (lent ++ [R 0 (.read 1 [1])]) = (7, .refused) ∧
    obs (lent ++ [R 1 (.release 3), R 0 (.read 1 [1])]) = (9, .done) ∧
    obs (lent ++ [R 1 (.release 3), R 0 (.write 1 [1])]) = (9, .done) := by
  and_intros <;> decide +kernel

/-- **The creating frame does not exit under a surviving access to its local** (B7.9–10, C6): it
exits after the release, the new context still live. -/
theorem creating_frame_does_not_exit_under_a_surviving_access_to_its_local :
    obs (lent ++ [R 0 .exit]) = (7, .refused) ∧
    obs (lent ++ [R 1 (.release 3), R 0 .exit]) = (9, .done) := by
  and_intros <;> decide +kernel

/-- Context 0 derives a `Modify` authority 1 over the static place 0 and enters frame 1 with it,
then the emitted plan of a `Modify` access on the place 0 through it (parameter 3). -/
def relayed : List Seg :=
  [R 0 (.derive 0 [0] .modify), R 0 (.enter [1] []),
   pl (elabSite (site [op .modifyAccess 0 1] [] ⟨[⟨P 0, [P 0], [P 0]⟩], [⟨Au 1, [P 0], none⟩]⟩ []))]

/-- **The child survives the creating frame on a surviving origin** (B7.9–10, C6): the creating
frame exits; the new context writes the static place; the root does not until the new context has
released its parameter. -/
theorem child_survives_the_creating_frame_on_a_surviving_origin :
    obs relayed = (6, .done) ∧ obs (relayed ++ [R 0 .exit]) = (7, .done) ∧
    obs (relayed ++ [R 0 .exit, R 1 (.write 3 [0])]) = (8, .done) ∧
    obs (relayed ++ [R 0 .exit, R 0 (.write 0 [0])]) = (7, .refused) ∧
    obs (relayed ++ [R 0 .exit, R 1 (.release 3), R 0 (.write 0 [0])]) = (9, .done) := by
  and_intros <;> decide +kernel

/-! ## The minimal handle (B7.38–40) -/

/-- Context 0 enters frame 1 with the data (place 1) and the handle (place 2), derives `d0`
(authority 3) over the data and stores it in the handle. Hand-written. -/
def handleP : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.derive 1 [1] .modify),
   R 0 (.store 3 2)]

/-- The structure of `handleP`. -/
def envH : Env :=
  ⟨[⟨P 1, [P 1], [P 1]⟩, ⟨P 2, [P 2], [P 2]⟩],
   [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩, ⟨Au 3, [P 1], some (P 2)⟩]⟩

/-- `lentByHandle`: the emitted plan of a `Modify` access on the data through `d0` (the task,
context 1, receives `d1`, authority 5), then the task writes the data. -/
def lentByHandle : List Seg :=
  handleP ++ [pl (elabSite (site [op .modifyAccess 1 3] [] envH [])), R 1 (.write 5 [1])]

/-- **The handle keeps the loan after the termination of the task** (B7.38–39): the creating frame
does not exit while the task lives; it does not write through `d0` while `d1` is active. After the
termination of the task, the creator neither reads nor writes the data through its root, `d0`
held by the handle being active; it writes through `d0`; after the release of `d0` it writes
through the root. The frame also exits without that release. -/
theorem handle_keeps_the_loan_after_the_termination_of_the_task :
    obs lentByHandle = (9, .done) ∧ obs (lentByHandle ++ [R 0 .exit]) = (9, .refused) ∧
    obs (lentByHandle ++ [R 0 (.write 3 [1])]) = (9, .refused) ∧
    obs (lentByHandle ++ [.req 1 .term]) = (10, .done) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.read 1 [1])]) = (10, .refused) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.write 1 [1])]) = (10, .refused) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.write 3 [1])]) = (11, .done) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 (.release 3), R 0 (.write 1 [1])]) = (12, .done) ∧
    obs (lentByHandle ++ [.req 1 .term, R 0 .exit]) = (11, .done) := by
  and_intros <;> decide +kernel

/-- **Without the handle, the right is back at termination** (B7.38–39, C7). -/
theorem without_the_handle_the_right_is_back_at_termination :
    obs (lent ++ [.req 1 .term]) = (8, .done) ∧
    obs (lent ++ [.req 1 .term, R 0 (.write 1 [1])]) = (9, .done) := by
  and_intros <;> decide +kernel

/-- The task delegates by the emitted plan of its own `Modify` access on the data through `d1`
(the delegate, context 2, receives the authority 7). -/
def delegation : Seg :=
  .plan 1 (elabSite (site [op .modifyAccess 1 5] [] ⟨[⟨P 1, [P 1], [P 1]⟩], [⟨Au 5, [P 1], none⟩]⟩ []))
    []

/-- `delegated`: the delegation, then the termination of the task. -/
def delegated : List Seg := lentByHandle ++ [delegation, .req 1 .term]

/-- **The observed completion does not give the release** (B7.39; C8): the `join` of a live task is
a non-activation; after the termination of the task its completion is observed, the release of
`d0` is still refused and the delegate still writes the data; the completion of the delegate is
not observed. After the termination of the delegate, both observations, the release and a write
through the root are accepted. -/
theorem observed_completion_does_not_give_the_release :
    obs (lentByHandle ++ [.req 0 (.join 1)]) = (9, .wait) ∧
    obs (delegated ++ [.req 0 (.join 1)]) = (15, .done) ∧
    obs (delegated ++ [.req 0 (.join 1), R 0 (.release 3)]) = (15, .refused) ∧
    obs (delegated ++ [.req 0 (.join 1), R 2 (.write 7 [1])]) = (16, .done) ∧
    obs (delegated ++ [.req 0 (.join 2)]) = (14, .wait) ∧
    obs (delegated ++ [.req 2 .term, .req 0 (.join 2), .req 0 (.join 1), R 0 (.release 3),
      R 0 (.write 1 [1])]) = (19, .done) := by
  and_intros <;> decide +kernel

/-- The delegate writes, releases its parameter and stays live; the task terminates; the creator
observes the task, releases `d0` and writes through the root. -/
def releasedDelegate : List Seg :=
  lentByHandle ++ [delegation, R 2 (.write 7 [1]), R 2 (.release 7), .req 1 .term, .req 0 (.join 1),
    R 0 (.release 3), R 0 (.write 1 [1])]

/-- **A delegate that released is never observed** (B7.39): every step is accepted; the completion
of the delegate is not observed. -/
theorem delegate_that_released_is_never_observed :
    obs releasedDelegate = (19, .done) ∧
    obs (releasedDelegate ++ [.req 0 (.join 2)]) = (19, .wait) := by
  and_intros <;> decide +kernel

/-- The handle with a third local 3 (slot): `d0` is the authority 4, stored in the handle.
Hand-written. -/
def slotP : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0), (none, 0)]), R 0 (.write 1 [1]),
   R 0 (.derive 1 [1] .modify), R 0 (.store 4 2)]

/-- The structure of `slotP`. -/
def envSl : Env :=
  ⟨[⟨P 1, [P 1], [P 1]⟩, ⟨P 2, [P 2], [P 2]⟩, ⟨P 3, [P 3], [P 3]⟩],
   [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩, ⟨Au 3, [P 3], none⟩, ⟨Au 4, [P 1], some (P 2)⟩]⟩

/-- `lentWithSlot`: the emitted plan of a `Modify` access on the data through `d0` and on the slot
(the task receives `d1`, authority 7, and the authority 8 over the slot). -/
def lentWithSlot : List Seg :=
  slotP ++ [pl (elabSite (site [op .modifyAccess 1 4, op .modifyAccess 3 3] [] envSl []))]

/-- `viewLeft`: the task derives an observation 9 from `d1`, stores it in the slot of the creator
and terminates; the creator observes the completion. Hand-written suffix. -/
def viewLeft : List Seg :=
  lentWithSlot ++ [R 1 (.derive 7 [1] .observe), R 1 (.store 9 3), .req 1 .term, .req 0 (.join 1)]

/-- **A view left in the storage of the creator** (B7.39–40): the completion is observed and the
release of `d0` is refused; the creator reads the data through the view and does not write them
through the root; after the release of the view, the release of `d0` and the write are
accepted. -/
theorem view_left_in_the_storage_of_the_creator :
    obs viewLeft = (15, .done) ∧ obs (viewLeft ++ [R 0 (.release 4)]) = (15, .refused) ∧
    obs (viewLeft ++ [R 0 (.read 9 [1])]) = (16, .done) ∧
    obs (viewLeft ++ [R 0 (.write 1 [1])]) = (15, .refused) ∧
    obs (viewLeft ++ [R 0 (.release 9), R 0 (.release 4), R 0 (.write 1 [1])]) = (18, .done) := by
  and_intros <;> decide +kernel

/-- `dependencyLeft`: the task initialises the slot, makes it depend on `d1` and terminates; the
creator observes the completion. Hand-written suffix. -/
def dependencyLeft : List Seg :=
  lentWithSlot ++ [R 1 (.write 8 [3]), R 1 (.depend 3 7), .req 1 .term, .req 0 (.join 1)]

/-- **A dependency left in the storage of the creator** (B7.39–40; S1 §62): the release of `d0` is
refused, also after a write of the slot by the creator; the creating frame exits. -/
theorem dependency_left_in_the_storage_of_the_creator :
    obs dependencyLeft = (15, .done) ∧ obs (dependencyLeft ++ [R 0 (.release 4)]) = (15, .refused) ∧
    obs (dependencyLeft ++ [R 0 (.write 3 [3]), R 0 (.release 4)]) = (16, .refused) ∧
    obs (dependencyLeft ++ [R 0 .exit]) = (16, .done) := by
  and_intros <;> decide +kernel

/-- `stranger`: the creator creates a context 2 with a local 3 (root 6) and no parameter; that
context initialises its local and makes it depend on `d0`, named by its identity. Hand-written
suffix. -/
def stranger : List Seg :=
  lentByHandle ++ [.req 0 (.spawn [] [(none, 0)]), R 2 (.write 6 [3]), R 2 (.depend 3 3)]

/-- **A dependency taken by identity blocks the release of the handle** (B7.39; S1 §62): after the
termination of the task and the observation of its completion, the release of `d0` is refused
while the other context lives, and accepted after its termination. The same dependency taken by
the task itself on `d0`, into the slot of the creator, also blocks the release. -/
theorem dependency_taken_by_identity_blocks_the_release_of_the_handle :
    obs stranger = (12, .done) ∧
    obs (stranger ++ [.req 1 .term, .req 0 (.join 1), R 0 (.release 3)]) = (14, .refused) ∧
    obs (stranger ++ [.req 1 .term, .req 0 (.join 1), .req 2 .term, R 0 (.release 3)]) =
      (16, .done) ∧
    obs (lentWithSlot ++ [R 1 (.write 8 [3]), R 1 (.depend 3 4), .req 1 .term, .req 0 (.join 1),
      R 0 (.release 4)]) = (15, .refused) := by
  and_intros <;> decide +kernel

/-! ## Diagnostic runs (B7.26–29) -/

/-- **The runs of the negatives are encapsulated traces** (B7.26–29; C44–C46): `posted`, `retained`,
`leftover` and `gated` with their access suffixes, and the run of the delegate that released,
execute the whole script and are encapsulated traces from `(f0, [], [])`. `gated` is run on the
retired elaborator, declared incorrect, with the write of the creator inserted before the end of
the witness. -/
theorem runs_of_the_negatives_are_encapsulated_traces (pm : ProviderMeta) :
    obs (posted ++ postedRel ++ [R 1 (.read 14 [6])]) = (25, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX), R 0 (.write 4 [3]),
      R 0 (.release 4), R 1 (.read 3 [3])]) = (14, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo), R 0 (.write 4 [3]),
      R 0 (.release 4), R 1 (.read 3 [3])]) = (16, .done) ∧
    obs (ownerP ++ [pl (elabRetired siteU) [(10, [(0, .k (.write 7 [3]))])], R 1 (.read 3 [3])]) =
      (15, .done) ∧
    obs releasedDelegate = (19, .done) ∧
    (∀ sc ∈ [posted ++ postedRel ++ [R 1 (.read 14 [6])],
        ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX), R 0 (.write 4 [3]),
          R 0 (.release 4), R 1 (.read 3 [3])],
        ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo), R 0 (.write 4 [3]),
          R 0 (.release 4), R 1 (.read 3 [3])],
        ownerP ++ [pl (elabRetired siteU) [(10, [(0, .k (.write 7 [3]))])], R 1 (.read 3 [3])],
        releasedDelegate],
      EncapsulatedTrace pm kFrames mutexLayout (f0, [], []) (labs sc) (finS sc, [], [])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun sc _ => encap pm sc⟩ <;> decide +kernel

end Ern.ControlFlow.B7.WitFrames
