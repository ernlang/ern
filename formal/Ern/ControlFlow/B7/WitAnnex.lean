import Ern.ControlFlow.B7.WitEvents
import Ern.ControlFlow.B7.R1M
import Ern.ControlFlow.B7.Phases
import Ern.ControlFlow.B7.WitControls

/-!
# B7 — R1-M and the phase machine on the hand-written trajectories (B7.2.4, B7.5, B7.33)

The check R1-M (`r1mSpawnVal`, `r1mTransfers`, `r1mAt`), the entry test R1-A.1 (`R1A1At`) and the
phase machine (`phases`) of B7, evaluated on hand-written request sequences run on the base machine
(`step7`, no encapsulation check) from `f0`, then on one emitted plan. Every result is a theorem
decided by the kernel.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitAnnex

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
open Ern.ControlFlow.B7.WitEvents (K owner)
open Ern.ControlFlow.B4 (KOp KMode)

/-! ## Base runs -/

/-- The run of the requests on the base machine (C2, C4–C8): the number of requests with an `ok`
step before the first without, and the final state when all have one. -/
def runB : SC → List (Nat × Req Nat) → Nat → Nat × Option SC
  | s, [], n => (n, some s)
  | s, (c, r) :: rest, n =>
    match step7 kFrames s c r with
    | .ok s' => runB s' rest (n + 1)
    | _ => (n, none)

/-- The verdict of a run from `f0`. -/
def obs (rs : List (Nat × Req Nat)) : Nat × Bool := let r := runB f0 rs 0; (r.1, r.2.isSome)

/-- The final state of a run from `f0`. -/
def fin (rs : List (Nat × Req Nat)) : Option SC := (runB f0 rs 0).2

/-- Both anchor orders in the final state (Spec 1 §44, §54; C2). -/
def anchored (rs : List (Nat × Req Nat)) : Option Bool :=
  (fin rs).map fun s => decide (AnchorOrderC s ∧ AnchorOrderHeldC s)

/-- R1-M of a by-value creation (B7.33; C5) of context `c` in the state reached by `pre`. -/
def r1mC5 (pre : List (Nat × Req Nat)) (c : Nat) (ps : List Nat) (ls : LocalShape)
    (vs : List (Nat × Nat)) : Option Bool :=
  (fin pre).map fun s => decide (r1mSpawnVal s c ps ls vs)

/-- The transfer-time clause of R1-M alone (B7.33). -/
def r1mT (pre : List (Nat × Req Nat)) (c : Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Option Bool :=
  (fin pre).map fun s => decide (r1mTransfers c s.nF (spawnCreate s c ls) vs)

/-- R1-M of the O4 of `src` towards the place `dst` by context `c` (B7.33; Spec 1 §63). -/
def r1mO4 (pre : List (Nat × Req Nat)) (c src dst : Nat) : Option Bool :=
  (fin pre).bind fun s => (s.flat.pframe dst).map fun fd => decide (r1mAt s c src fd)

/-- The entry test R1-A.1 on the state reached, empty registry (B7.2.4). -/
def a1 (rs : List (Nat × Req Nat)) (c : Nat) (needs : List (Nat × Mode)) : Option Bool :=
  (fin rs).map fun s => decide (R1A1At s [] c needs)

/-- A by-value creation by context 0. -/
def c5 (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Nat × Req Nat :=
  (0, .spawnVal ps ls vs)

/-- The first failing check of the phase machine (B7.5): 0 success, 1 creation, 2 transfer,
3 yield, 4 origin hidden, 5 anchor order, 6 anchor order held, 7 destination usable,
8 self-lock. -/
def why (pre : List (Nat × Req Nat)) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Option Nat :=
  (fin pre).map fun s => match phases kFrames.toK s 0 ps ls vs with
    | .ok _ => 0
    | .error (.create _) => 1
    | .error (.transfer _ _) => 2
    | .error .yield => 3
    | .error (.final .originHidden) => 4
    | .error (.final .anchorOrder) => 5
    | .error (.final .anchorOrderHeld) => 6
    | .error (.final .dstUsableAfter) => 7
    | .error (.final (.noSelfLock _)) => 8

/-! ## Sequences -/

/-- The worker (context 1) holds `dH` (authority 4) over `H` (leaf 3). -/
def w1owned : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.alloc 2 1 [(none, 0)]), K 0 (.write 3 [3]), K 0 (.derive 3 [3] .modify),
   (0, .spawn [4] [])]

/-- The mailbox before its by-value creation: `dB` is the authority 5, the worker holds `dH`
(authority 6). -/
def w1mail : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.alloc 2 1 [(none, 0)]), K 0 (.write 3 [3]), K 0 (.alloc 2 3 [(none, 0)]),
   K 0 (.derive 4 [4] .modify), K 0 (.derive 3 [3] .modify), (0, .spawn [6] [])]

/-- A third local in the frame of `X`; the worker holds `dH` (authority 5) over `H` (leaf 4). -/
def sameFrame : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.alloc 2 1 [(none, 0)]), K 0 (.write 4 [4]), K 0 (.derive 4 [4] .modify),
   (0, .spawn [5] [])]

/-- The aggregate of two sibling fields, owner of `H` and holder of its derivative, before its
O4. -/
def aggPre : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (some 1, 0), (some 1, 0), (none, 0)]),
   K 0 (.write 1 [2, 3]), K 0 (.write 2 [4]), K 0 (.alloc 4 2 [(none, 0)]), K 0 (.write 3 [5]),
   K 0 (.derive 3 [5] .modify), K 0 (.store 4 3), K 0 (.derive 1 [2, 3] .modify),
   K 0 (.enter [5] [(none, 0), (some 6, 0), (some 6, 0)])]

/-- `X` (place 1) owns `H` (place 4); `P` (place 2) and `Y` (place 3) are locals of the same frame;
`dH` (authority 5) is stored in `P`. -/
def stored : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.write 3 [3]), K 0 (.alloc 2 1 [(none, 0)]), K 0 (.write 4 [4]),
   K 0 (.derive 4 [4] .modify), K 0 (.store 5 2)]

/-- `stored`, then the reservations of the site and their end, the parameter `dX` (authority 8)
and the witness of `Y` (authority 9). -/
def sC5pre : List (Nat × Req Nat) :=
  stored ++ [K 0 (.derive 1 [1] .observe), K 0 (.derive 3 [3] .observe), K 0 (.release 6),
    K 0 (.release 7), K 0 (.derive 1 [1] .modify), K 0 (.derive 3 [3] .modify)]

/-- The scope keeps `d_i` (authority 4) over the leaf of `H`, derives `r_i` (authority 5) from it,
yields `r_i` and moves the owner `X` by value. -/
def carried : List (Nat × Req Nat) :=
  owner ++ [K 0 (.derive 3 [3] .modify), K 0 (.derive 4 [3] .modify),
    (0, .spawnVal [5] [(none, 0)] [(1, 4)])]

/-- The scope keeps `d_i` (authority 3), derives `r_i` (authority 6) from it and the witness of `Y`
(authority 7), yields `r_i` and moves `Y` by value. -/
def reborrowed : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.derive 1 [1] .modify), K 0 (.derive 3 [1] .observe), K 0 (.derive 2 [2] .observe),
   K 0 (.release 4), K 0 (.release 5), K 0 (.derive 3 [1] .modify), K 0 (.derive 2 [2] .modify),
   (0, .spawnVal [6] [(none, 0)] [(2, 3)])]

/-! ## R1-M against the base -/

/-- **R1-M refuses the moves under a foreign derivative** (B7.33; C5, Spec 1 §63): the owner moved
by value and by O4 while the worker holds `dH`, and the by-value creation of the mailbox, are
accepted by the base and refused by R1-M (for the mailbox from the transfer-time clause on); after
the release of the worker each passes R1-M, and the creation of the mailbox is then refused by the
base. -/
theorem r1m_refuses_the_moves_under_a_foreign_derivative :
    obs (w1owned ++ [K 1 (.write 4 [3]), c5 [] [(none, 0)] [(1, 4)]]) = (9, true) ∧
    r1mC5 (w1owned ++ [K 1 (.write 4 [3])]) 0 [] [(none, 0)] [(1, 4)] = some false ∧
    obs (w1owned ++ [K 1 (.release 4), c5 [] [(none, 0)] [(1, 4)]]) = (9, true) ∧
    r1mC5 (w1owned ++ [K 1 (.release 4)]) 0 [] [(none, 0)] [(1, 4)] = some true ∧
    obs (w1owned ++ [K 0 (.derive 1 [1] .modify), K 0 (.enter [5] [(none, 0)]),
      K 0 (.transfer 1 4)]) = (10, true) ∧
    r1mO4 (w1owned ++ [K 0 (.derive 1 [1] .modify), K 0 (.enter [5] [(none, 0)])]) 0 1 4 =
      some false ∧
    obs (w1owned ++ [K 1 (.release 4), K 0 (.derive 1 [1] .modify), K 0 (.enter [5] [(none, 0)]),
      K 0 (.transfer 1 4)]) = (11, true) ∧
    r1mO4 (w1owned ++ [K 1 (.release 4), K 0 (.derive 1 [1] .modify),
      K 0 (.enter [5] [(none, 0)])]) 0 1 4 = some true ∧
    obs (w1mail ++ [c5 [5] [(none, 0), (none, 0)] [(1, 5)]]) = (10, true) ∧
    r1mC5 w1mail 0 [5] [(none, 0), (none, 0)] [(1, 5)] = some false ∧
    r1mT w1mail 0 [(none, 0), (none, 0)] [(1, 5)] = some false ∧
    obs (w1mail ++ [K 1 (.release 6), c5 [5] [(none, 0), (none, 0)] [(1, 5)]]) = (10, false) ∧
    r1mC5 (w1mail ++ [K 1 (.release 6)]) 0 [5] [(none, 0), (none, 0)] [(1, 5)] = some true := by
  and_intros <;> decide +kernel

/-- **R1-M and the entry test are independent** (B7.33, B7.2.4; C5): R1-M refuses the creations
that keep a derivative over the moved storage and passes their twins without it; `carried` is
accepted, refused by R1-M and passes the entry test; the stored right passes R1-M and fails the
entry test with `Observe` over `H`, which it passes with `Modify` over `X` alone; `reborrowed` passes
both. -/
theorem r1m_and_the_entry_test_are_independent :
    r1mC5 (owner ++ [K 0 (.derive 3 [3] .modify)]) 0 [] [(none, 0)] [(1, 4)] = some false ∧
    r1mC5 owner 0 [] [(none, 0)] [(1, 4)] = some true ∧
    r1mC5 (owner ++ [K 0 (.derive 3 [3] .modify)]) 0 [] [(none, 0), (none, 0)] [(1, 4), (3, 5)] =
      some false ∧
    r1mC5 owner 0 [] [(none, 0), (none, 0)] [(1, 4), (3, 5)] = some true ∧
    obs carried = (8, true) ∧ r1mC5 (carried.take 7) 0 [5] [(none, 0)] [(1, 4)] = some false ∧
    a1 carried 1 [(3, .modify)] = some true ∧
    obs (sC5pre ++ [c5 [8] [(none, 0)] [(3, 5)]]) = (15, true) ∧
    r1mC5 sC5pre 0 [8] [(none, 0)] [(3, 5)] = some true ∧
    a1 (sC5pre ++ [c5 [8] [(none, 0)] [(3, 5)]]) 1 [(1, .modify), (4, .observe)] = some false ∧
    a1 (sC5pre ++ [c5 [8] [(none, 0)] [(3, 5)]]) 1 [(1, .modify)] = some true ∧
    obs reborrowed = (11, true) ∧ r1mC5 (reborrowed.take 10) 0 [6] [(none, 0)] [(2, 3)] = some true ∧
    a1 reborrowed 1 [(1, .modify)] = some true := by
  and_intros <;> decide +kernel

/-- **R1-M leaves the held place to the base** (B7.33; C5, Spec 1 §44, §54): the holder moved with
its owner passes R1-M by C5 in both orders and by the O4 of the aggregate; the owner alone passes
R1-M and is stopped by the phase machine on the anchor order; a move inside the frame of the source
passes R1-M under a foreign derivative and the base accepts it, the anchor orders holding. -/
theorem r1m_leaves_the_place_held_case_to_the_base :
    r1mC5 stored 0 [] [(none, 0), (none, 0)] [(1, 5), (2, 6)] = some true ∧
    r1mC5 stored 0 [] [(none, 0), (none, 0)] [(2, 6), (1, 5)] = some true ∧
    r1mC5 stored 0 [] [(none, 0)] [(1, 5)] = some true ∧
    why stored [] [(none, 0)] [(1, 5)] = some 5 ∧
    why stored [] [(none, 0), (none, 0)] [(1, 5), (2, 6)] = some 0 ∧
    obs (aggPre ++ [K 0 (.transfer 1 6)]) = (10, true) ∧ r1mO4 aggPre 0 1 6 = some true ∧
    obs (sameFrame ++ [K 0 (.transfer 1 3), K 1 (.write 5 [4])]) = (9, true) ∧
    r1mO4 sameFrame 0 1 3 = some true ∧
    anchored (sameFrame ++ [K 0 (.transfer 1 3)]) = some true := by
  and_intros <;> decide +kernel

/-- **The mailbox creation is accepted only under the access of the worker** (B7.5, B7.33; C5): the
phase machine accepts it while the worker holds `dH`; after the release of the worker it stops at
the hidden origin; the owner alone is then accepted, refused by R1-M while the creator keeps `dB`,
and passes once `dB` is released. -/
theorem posted_is_accepted_only_under_the_access_of_the_worker :
    why w1mail [5] [(none, 0), (none, 0)] [(1, 5)] = some 0 ∧
    why (w1mail ++ [K 1 (.release 6)]) [5] [(none, 0), (none, 0)] [(1, 5)] = some 4 ∧
    why (w1mail ++ [K 1 (.release 6)]) [] [(none, 0)] [(1, 5)] = some 0 ∧
    r1mC5 (w1mail ++ [K 1 (.release 6)]) 0 [] [(none, 0)] [(1, 5)] = some false ∧
    why (w1mail ++ [K 1 (.release 6), K 0 (.release 5)]) [] [(none, 0)] [(1, 5)] = some 0 ∧
    r1mC5 (w1mail ++ [K 1 (.release 6), K 0 (.release 5)]) 0 [] [(none, 0)] [(1, 5)] =
      some true := by
  and_intros <;> decide +kernel

/-- **The owner alone does not follow its stored right** (B7.33; C5, S1 §44, §54, §63): with `dH`
stored in `P`, the O4 of `X` alone into a callee frame passes R1-M and is refused by the base; on
the state that it would produce, neither anchor order holds; the same holds for the state that the
by-value creation of `X` alone would produce. -/
theorem stored_owner_alone_is_refused_by_the_base :
    obs (stored ++ [K 0 (.derive 1 [1] .modify), K 0 (.enter [6] [(none, 0)]), K 0 (.transfer 1 5)]) =
      (10, false) ∧
    r1mO4 (stored ++ [K 0 (.derive 1 [1] .modify), K 0 (.enter [6] [(none, 0)])]) 0 1 5 = some true ∧
    (fin (stored ++ [K 0 (.derive 1 [1] .modify), K 0 (.enter [6] [(none, 0)])])).map
      (fun s => (decide (AnchorOrderC (transferEffC s 0 1 5)),
        decide (AnchorOrderHeldC (transferEffC s 0 1 5)))) = some (false, false) ∧
    (fin stored).map (fun s => (decide (AnchorOrderC (spawnValEff s 0 [] [(none, 0)] [(1, 5)])),
      decide (AnchorOrderHeldC (spawnValEff s 0 [] [(none, 0)] [(1, 5)])))) = some (false, false) := by
  and_intros <;> decide +kernel

/-! ## The mailbox in four situations -/

/-- Two fresh locals. -/
def sameLocals : LocalShape := [(none, 0), (none, 0)]

/-- The worker releases `dH`, terminates and is observed (C7, C8). -/
def returned : List (Nat × Req Nat) := w1mail ++ [K 1 (.release 6), (1, .term), (0, .join 1)]

/-- The creator also releases `dB`. -/
def bothReturned : List (Nat × Req Nat) := returned ++ [K 0 (.release 5)]

/-- `X` alone moved by value, after both releases. -/
def noParam : List (Nat × Req Nat) := bothReturned ++ [c5 [] sameLocals [(1, 5)]]

/-- **The mailbox in four situations** (B7.5, B7.33; C5, C7, C8): with the worker holding `dH`,
`X` and `dB` are accepted and R1-M refuses at the transfer; once the worker has released,
terminated and been observed, the same creation is stopped at the hidden origin and R1-M passes;
`X` alone with `dB` kept is accepted and refused by R1-M after the cessions; with `dB` released too,
`X` alone is accepted, R1-M passes, and the new context writes its second local, derives an
observation of it and stores it in `B` (seventeen requests). The last pair: after the two releases
alone, without observation, the creation is accepted and R1-M passes. -/
theorem mailbox_in_four_situations :
    obs (w1mail ++ [c5 [5] sameLocals [(1, 5)]]) = (10, true) ∧
    r1mT w1mail 0 sameLocals [(1, 5)] = some false ∧
    (obs returned, why returned [5] sameLocals [(1, 5)], r1mC5 returned 0 [5] sameLocals [(1, 5)]) =
      ((12, true), some 4, some true) ∧
    (why returned [] sameLocals [(1, 5)], r1mC5 returned 0 [] sameLocals [(1, 5)]) =
      (some 0, some false) ∧
    r1mT returned 0 sameLocals [(1, 5)] = some true ∧
    (obs noParam, why bothReturned [] sameLocals [(1, 5)],
      r1mC5 bothReturned 0 [] sameLocals [(1, 5)]) = ((14, true), some 0, some true) ∧
    (obs (noParam ++ [K 2 (.write 8 [6]), K 2 (.derive 8 [6] .observe), K 2 (.store 9 4)]),
      a1 noParam 2 [(4, .modify)]) = ((17, true), some true) ∧
    (obs (w1mail ++ [K 1 (.release 6), K 0 (.release 5), c5 [] sameLocals [(1, 5)]]),
      r1mC5 (w1mail ++ [K 1 (.release 6), K 0 (.release 5)]) 0 [] sameLocals [(1, 5)]) =
      ((12, true), some true) := by
  and_intros <;> decide +kernel

/-- **The reverse order and the transport** (B7.5, B7.33; Spec 1 §44, §54): the phase machine
accepts the holder moved before its owner; the transfer-time clause passes once the worker has
returned; the O4 of the aggregate keeps both anchor orders. -/
theorem reverse_order_and_transport :
    why stored [] sameLocals [(2, 6), (1, 5)] = some 0 ∧
    r1mT returned 0 sameLocals [(1, 5)] = some true ∧
    anchored (aggPre ++ [K 0 (.transfer 1 6)]) = some true := by
  and_intros <;> decide +kernel

/-- The request of the item `i` of a plan. -/
def itemReq (p : Plan) (i : Nat) : Option (Req Ref) :=
  match p[i]? with
  | some (.step r _) => some r
  | _ => none

open Ern.ControlFlow.B7.Wit Ern.ControlFlow.B7.WitRights Ern.ControlFlow.B7.WitFrames
  Ern.ControlFlow.B7.WitControls in
/-- **The emitted plan in the reverse order** (B7.3, B7.33): the plan of the holder moved with its
owner, order `[1, 0]`, launches at item 10; that item, resolved through the table of the plan on the
state reached just before it, is the C5 with the pairs `(2, 6)` then `(1, 5)`; its prefix up to the
launch executes fourteen steps; R1-M passes on those pairs. -/
theorem emitted_reverse :
    launchIdx (elabSite (movedWithHolder [1, 0])) = [10] ∧
    (let sc := storedP ++ [pl ((elabSite (movedWithHolder [1, 0])).take 10)]
     ((runS kFrames mutexLayout true f0 sc).tbls.getLast?).bind fun t =>
       (itemReq (elabSite (movedWithHolder [1, 0])) 10).bind (instReq t (finS sc))) =
      some (.spawnVal [] [(none, 0), (none, 0)] [(2, 6), (1, 5)]) ∧
    Wit.obs (storedP ++ [pl ((elabSite (movedWithHolder [1, 0])).take 10)]) = (14, .done) ∧
    r1m (storedP ++ [pl ((elabSite (movedWithHolder [1, 0])).take 10)]) []
      [(none, 0), (none, 0)] [(2, 6), (1, 5)] = true := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B7.WitAnnex
