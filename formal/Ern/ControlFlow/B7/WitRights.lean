import Ern.ControlFlow.B7.WitBase
import Ern.ControlFlow.B7.R1M
import Ern.ControlFlow.B7.Stability

/-!
# B7 — witnesses on emitted plans: entering rights, promised ends and the move of an owner
(B7.2.1–B7.2.4, B7.30–B7.33)

Witnesses of nature « élaboration », « noyau » and « discipline » on plans emitted by `elabSite`,
run from `f0` with the encapsulation check. Hand-written prefixes, suffixes and insertions are
declared as such. The discipline checks are read on the real state: `r1mSpawnVal` on the state just
before the launch item, `R1A1At` (the concrete entry test of R1-A.1, not its static analysis) on the
state just after it.

The six trajectories of B7.30–32 and their verdicts: kernel, R1-M (first refused step), R1-A.1.

| trajectory | kernel | R1-M | R1-A.1 |
|---|---|---|---|
| `movedOwner` | accepted | refused at the C5 | not read |
| `movedByCall` | accepted | refused at the O4 | « sans objet » at an O4 |
| `retained` | accepted | refused at the C5 (kept derivative) | `Modify` on `X′` passes |
| `carried` | accepted | refused at the C5 (kept origin) | passes |
| `storedC5` | accepted | passes | fails on `Observe` of `H` |
| `reborrowed` | accepted | passes | passes |
| `posted` | accepted | refused at the C5 (transfer of `X`) | not read |

The theorems of `posted` are in `Ern.ControlFlow.B7.WitFrames`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitRights

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
  Ern.ControlFlow.B7.Wit
open Ern.ControlFlow.B4 (KMode)

/-- R1-M of a C5 request of context 0 on the state reached by a script. -/
def r1m (sc : List Seg) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Bool :=
  decide (r1mSpawnVal (finS sc) 0 ps ls vs)

/-- R1-M of an O4 of context `c` towards the frame `fd` on the state reached by a script. -/
def r1mO4 (sc : List Seg) (c src fd : Nat) : Bool := decide (r1mAt (finS sc) c src fd)

/-- The entry test of R1-A.1 for context `c` on the state reached by a script. -/
def a1 (sc : List Seg) (c : Nat) (needs : List (Nat × Mode)) : Bool :=
  decide (R1A1At (finS sc) [] c needs)

/-- The indices of the items of a plan that carry the role `launch` (B7.4). -/
def launchIdx (p : Plan) : List Nat :=
  (p.zipIdx.filter fun x => match x.1 with
    | .step _ roles => roles.contains .launch
    | .mark _ => false).map (·.2)

/-! ## A right stored by O8 in a place of the creator (B7.2.2) -/

/-- `X` (place 1) owns `H` (place 4); `P` (place 2) and `Y` (place 3) are locals; the creator
derives `dH` (authority 5) and stores it in `P`. Hand-written. -/
def storedP : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.write 2 [2]),
   R 0 (.write 3 [3]), R 0 (.alloc 2 1 [(none, 0)]), R 0 (.write 4 [4]),
   R 0 (.derive 4 [4] .modify), R 0 (.store 5 2)]

/-- The structure of `storedP`: `dH` is held by the place `P`. -/
def envS : Env :=
  ⟨[⟨P 1, [P 1], [P 1, P 4]⟩, ⟨P 2, [P 2], [P 2]⟩, ⟨P 3, [P 3], [P 3]⟩, ⟨P 4, [P 4], [P 4]⟩],
   [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩, ⟨Au 3, [P 3], none⟩, ⟨Au 4, [P 4], some (P 1)⟩,
    ⟨Au 5, [P 4], some (P 2)⟩]⟩

/-- `storedC5`: a `Modify` access on `X` and `Y` moved by value (items: 0–1 reservations,
2–3 markers, 4–5 withdrawals, 6 replacement, 7 R2 decision, 8 witness of `Y`, 9 launch, 10 end of
the witness). -/
def sS : Site := site [op .modifyAccess 1 1, op .moveValue 3 3 0] [1] envS

/-- The same access by C4. -/
def sSc4 : Site := site [op .modifyAccess 1 1] [] envS []

/-- **A stored right delays the access of the new context** (B7.2.2; contrast: kernel `ok`,
R1-A.1 refused, under C5 and C4): the emitted composite is accepted and the anchor orders hold; the
new context does not read `H`, which it reaches through its parameter (authority 8); after a write
and the release of `dH` by the creator it reads it. The same with C4. With `dH` released before
the site, it reads `H` at once, in both forms. The entry test with `Observe` on `H` fails, and
holds with `Modify` on `X` alone. -/
theorem stored_right_delays_the_access_of_the_new_context :
    obs (storedP ++ [pl (elabSite sS)]) = (16, .done) ∧
    decide (AnchorOrderC (finS (storedP ++ [pl (elabSite sS)])) ∧
      AnchorOrderHeldC (finS (storedP ++ [pl (elabSite sS)]))) = true ∧
    obs (storedP ++ [pl (elabSite sS), R 1 (.read 4 [4])]) = (16, .refused) ∧
    obs (storedP ++ [pl (elabSite sS), R 0 (.write 5 [4]), R 0 (.release 5), R 1 (.read 4 [4])]) =
      (19, .done) ∧
    obs (storedP ++ [pl (elabSite sSc4), R 1 (.read 4 [4])]) = (12, .refused) ∧
    obs (storedP ++ [pl (elabSite sSc4), R 0 (.write 5 [4]), R 0 (.release 5), R 1 (.read 4 [4])]) =
      (15, .done) ∧
    obs (storedP ++ [R 0 (.release 5), pl (elabSite sSc4), R 1 (.read 4 [4])]) = (14, .done) ∧
    obs (storedP ++ [R 0 (.release 5), pl (elabSite sS), R 1 (.read 4 [4])]) = (18, .done) ∧
    a1 (storedP ++ [pl ((elabSite sS).take 10)]) 1 [(1, .modify), (4, .observe)] = false ∧
    a1 (storedP ++ [pl ((elabSite sS).take 10)]) 1 [(1, .modify)] = true := by
  and_intros <;> decide +kernel

/-- **A stored right does not follow a moved owner** (B7.2.4, B7.33): moving `X` alone by the
emitted plan is refused at the composite; the state that the composite would produce satisfies
neither anchor order; after the release of `dH` the plan is accepted. -/
theorem stored_right_does_not_follow_a_moved_owner :
    obs (storedP ++ [pl (elabSite (site [op .moveValue 1 1 0] [0] envS))]) = (11, .refused) ∧
    (let s := finS (storedP ++ [pl ((elabSite (site [op .moveValue 1 1 0] [0] envS)).take 6)])
     (decide (AnchorOrderC (spawnValEff s 0 [] [(none, 0)] [(1, 5)])),
      decide (AnchorOrderHeldC (spawnValEff s 0 [] [(none, 0)] [(1, 5)])))) = (false, false) ∧
    obs (storedP ++ [R 0 (.release 5), pl (elabSite (site [op .moveValue 1 1 0] [0] envS))]) =
      (14, .done) := by
  and_intros <;> decide +kernel

/-! ## The origin of the parameter kept by the creator (B7.2.2) -/

/-- The scope keeps `d_i` (authority 3, `Modify` over its local 1). Hand-written. -/
def rbP : List Seg :=
  [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.write 2 [2]),
   R 0 (.derive 1 [1] .modify)]

/-- The structure of `rbP`. -/
def envR : Env :=
  ⟨[⟨P 1, [P 1], [P 1]⟩, ⟨P 2, [P 2], [P 2]⟩], [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩,
    ⟨Au 3, [P 1], none⟩]⟩

/-- `reborrowed`: a `Modify` access on the region through `d_i`, and `Y` moved by value (items:
9 launch, 10 end of the witness of `Y`). -/
def sR : Site := site [op .modifyAccess 1 3, op .moveValue 2 2 0] [1] envR

/-- **The kept origin of the parameter is no obstacle** (B7.2.2; twin: kernel and both checks
accept): the new context writes the region at once, before the end of the witness; the scope does
not write it through `d_i`; after the plan the new context writes and terminates. R1-M and the entry
test pass. -/
theorem kept_origin_of_the_parameter_is_no_obstacle :
    obs (rbP ++ [pl (elabSite sR)]) = (12, .done) ∧
    obs (rbP ++ [pl (elabSite sR) [(10, [(1, .k (.write 6 [1]))])]]) = (13, .done) ∧
    obs (rbP ++ [pl (elabSite sR) [(10, [(0, .k (.write 3 [1]))])]]) = (11, .refused) ∧
    obs (rbP ++ [pl (elabSite sR), R 1 (.write 6 [1]), .req 1 .term]) = (14, .done) ∧
    r1m (rbP ++ [pl ((elabSite sR).take 9)]) [6] [(none, 0)] [(2, 3)] = true ∧
    a1 (rbP ++ [pl ((elabSite sR).take 10)]) 1 [(1, .modify)] = true := by
  and_intros <;> decide +kernel

/-! ## Obstacles that neither ownership nor storage explains (B7.2.2) -/

/-- A local initialised. Hand-written. -/
def kdP : List Seg := [R 0 (.enter [] [(none, 0)]), R 0 (.write 1 [1])]

/-- The structure of `kdP`. -/
def envK : Env := ⟨[⟨P 1, [P 1], [P 1]⟩], [⟨Au 1, [P 1], none⟩]⟩

/-- A `Modify` access on the local (items: 4 replacement, authority 3; 5 launch). -/
def sK : Site := site [op .modifyAccess 1 1] [] envK []

/-- The emitted plan with a derivative of mode `m` of the parameter (authority 4) taken and kept by
the creator just before the launch: a declared insertion. -/
def kd (m : KMode) : List Seg := kdP ++ [pl (elabSite sK) [(5, [(0, .k (.derive 3 [1] m))])]]

/-- **A derivative of the parameter kept by the creator** (B7.2.2; contrast in both modes):
with an `Observe` derivative kept, the new context reads and does not write, its capability is
`Observe`; with a `Modify` derivative kept, it does not read, its capability is absent; after the
release by the creator the access is accepted. -/
theorem derivative_of_the_parameter_kept_by_the_creator :
    obs (kd .observe) = (7, .done) ∧ obs (kd .observe ++ [R 1 (.write 3 [1])]) = (7, .refused) ∧
    obs (kd .observe ++ [R 1 (.read 3 [1])]) = (8, .done) ∧
    obs (kd .observe ++ [R 0 (.release 4), R 1 (.write 3 [1])]) = (9, .done) ∧
    obs (kd .modify) = (7, .done) ∧ obs (kd .modify ++ [R 1 (.read 3 [1])]) = (7, .refused) ∧
    obs (kd .modify ++ [R 0 (.write 4 [1]), R 0 (.release 4), R 1 (.read 3 [1])]) = (10, .done) ∧
    capF (kd .observe) 1 1 = some .observe ∧ capF (kd .modify) 1 1 = none := by
  and_intros <;> decide +kernel

/-- `H` with a `Modify` access, by C4 (items: 4 replacement, authority 5; 5 launch). -/
def s1 : Site := site [op .modifyAccess 3 3] [] envXH []

/-- The worker (context 1, frame 2) created by the emitted plan of `s1` with `dH` (authority 5). -/
def owned1 : List Seg := ownerP ++ [pl (elabSite s1)]

/-- The structure after `owned1`: `dH` is held by the frame of the worker. -/
def envO : Env := { envXH with auths := envXH.auths ++ [⟨Au 5, [P 3], none⟩] }

/-- The worker holds `dH`; the creator then creates context 2 with a `Modify` access on `X`
(parameter: authority 7). -/
def tp : List Seg := owned1 ++ [pl (elabSite (site [op .modifyAccess 1 1] [] envO []))]

/-- **An obstacle held by a third context** (B7.2.2; contrast): the new context writes `X`
and does not read `H` until the worker has released `dH`; its capability over `H` is absent, that
of the worker is `Modify`. Moving the content of `H` by value is refused, on the emitted plan at the
reservation of `H` already. -/
theorem obstacle_held_by_a_third_context :
    obs tp = (13, .done) ∧ obs (tp ++ [R 2 (.read 3 [3])]) = (13, .refused) ∧
    obs (tp ++ [R 2 (.write 7 [1])]) = (14, .done) ∧
    obs (tp ++ [R 1 (.release 5), R 2 (.read 3 [3])]) = (15, .done) ∧
    obs (owned1 ++ [pl (elabSite (site [op .modifyAccess 1 1, op .moveValue 3 3 0] [1] envO))]) =
      (10, .refused) ∧
    capF tp 2 3 = none ∧ capF tp 1 3 = some .modify := by
  and_intros <;> decide +kernel

/-- **The capability in the final state of the creation separates the cases** (C43; B7.2.2):
absent for the new context in the delayed cases, `Modify` for the creator holding the obstacle,
`Modify` in the twins and under the kept origin. -/
theorem capability_in_the_final_state_separates_the_cases :
    capF (storedP ++ [pl ((elabSite sS).take 10)]) 1 4 = none ∧
    capF (storedP ++ [pl ((elabSite sS).take 10)]) 0 4 = some .modify ∧
    capF (storedP ++ [pl (elabSite sSc4)]) 1 4 = none ∧
    capF (storedP ++ [R 0 (.release 5), pl (elabSite sSc4)]) 1 4 = some .modify ∧
    capF (rbP ++ [pl ((elabSite sR).take 10)]) 1 1 = some .modify ∧
    capF (rbP ++ [pl ((elabSite sR).take 10)]) 0 1 = none := by
  and_intros <;> decide +kernel

/-- **Stability on a witness run** (B7.2.2 [R]): the premises of `cap_stable` are
obtained independently of the conclusion: `DDSound` of the contract `kFrames` (`dd_kFrames`),
`StaticsOK frameStatics` (`frameStatics_ok`), and the encapsulated trace of the checked script from
`f0 = SC.ofS3 (S3.init frameStatics)` (`encapsulated_of_runS`), with empty registries. After the
creation of `reborrowed`, no continuation by steps of other contexts decreases the capability of the
new context. -/
theorem stability_after_reborrowed (pm : ProviderMeta) {seg : List Label}
    {st' : SC × SyncReg × ArenaReg}
    (hseg : EncapsulatedTrace pm kFrames mutexLayout (finS (rbP ++ [pl (elabSite sR)]), [], []) seg st')
    (hc : ∀ lbl ∈ seg, lbl.requester ≠ 1) (l : Nat) :
    capRank (cap (finS (rbP ++ [pl (elabSite sR)])) [] 1 l) ≤ capRank (cap st'.1 st'.2.1 1 l) :=
  cap_stable dd_kFrames frameStatics_ok
    (encapsulated_of_runS kFrames mutexLayout pm f0 (rbP ++ [pl (elabSite sR)])) hseg hc l

/-! ## A dependency anchored on the parameter (B7.2.1, B7.2.3) -/

/-- Two locals initialised. Hand-written. -/
def lpP : List Seg := [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.write 2 [2])]

/-- The structure of `lpP`. -/
def envL : Env := ⟨[⟨P 1, [P 1], [P 1]⟩, ⟨P 2, [P 2], [P 2]⟩], [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩]⟩

/-- A `Modify` access on the local 1 (parameter: authority 4; items: 5 launch). -/
def sL : Site := site [op .modifyAccess 1 1] [] envL []

/-- **A dependency on the parameter blocks its release only** (B7.2.3; contrast): after the
creation, a dependency of the local 2 of the creator on the parameter leaves the write and the
termination of the new context accepted and refuses the release of the parameter; the same with the
dependency inserted before the launch, a write of the dependent place not lifting it. -/
theorem dependency_on_the_parameter_blocks_its_release_only :
    obs (lpP ++ [pl (elabSite sL), R 1 (.release 4)]) = (8, .done) ∧
    obs (lpP ++ [pl (elabSite sL), R 0 (.depend 2 4), R 1 (.write 4 [1])]) = (9, .done) ∧
    obs (lpP ++ [pl (elabSite sL), R 0 (.depend 2 4), R 1 (.release 4)]) = (8, .refused) ∧
    obs (lpP ++ [pl (elabSite sL), R 0 (.depend 2 4), .req 1 .term]) = (9, .done) ∧
    obs (lpP ++ [pl (elabSite sL) [(5, [(0, .k (.depend 2 4))])], R 1 (.release 4)]) =
      (8, .refused) ∧
    obs (lpP ++ [pl (elabSite sL) [(5, [(0, .k (.depend 2 4))])], R 0 (.write 2 [2]),
      R 1 (.release 4)]) = (9, .refused) ∧
    obs (lpP ++ [pl (elabSite sL) [(5, [(0, .k (.depend 2 4))])], .req 1 .term,
      R 0 (.write 1 [1])]) = (10, .done) := by
  and_intros <;> decide +kernel

/-- A worker (context 1) with an `Observe` access on the place 2, then context 2 with a `Modify`
access on `X` (parameter: authority 6). -/
def by1 : List Seg :=
  ownerP ++ [pl (elabSite (site [op .observeAccess 2 2] [] envXH [])),
    pl (elabSite (site [op .modifyAccess 1 1] [] envXH []))]

/-- **A dependency taken by a third context blocks the release** (B7.2.3; contrast): the
worker, with no right over `X`, enters a frame and makes its local depend on the parameter of
context 2, named by its identity; context 2 then no longer releases its parameter. -/
theorem dependency_taken_by_a_third_context_blocks_the_release :
    obs (by1 ++ [R 2 (.release 6)]) = (12, .done) ∧
    obs (by1 ++ [R 1 (.enter [] [(none, 0)]), R 1 (.depend 4 6)]) = (13, .done) ∧
    obs (by1 ++ [R 1 (.enter [] [(none, 0)]), R 1 (.depend 4 6), R 2 (.release 6)]) =
      (13, .refused) := by
  and_intros <;> decide +kernel

/-! ## R1-M on the six trajectories (B7.30–33) -/

/-- `X` moved by value alone (items: 6 launch). -/
def sX : Site := site [op .moveValue 1 1 0] [0] envXH

/-- **movedOwner** (B7.30–31): after the worker has written `H` through `dH`, the emitted plan
moving `X` is accepted by the kernel and the worker still writes `H`; R1-M refuses the C5, the
worker holding `dH` over storage owned by `X`. -/
theorem moved_owner_is_refused_by_r1m :
    obs (owned1 ++ [R 1 (.write 5 [3]), pl (elabSite (site [op .moveValue 1 1 0] [0] envO)),
      R 1 (.write 5 [3])]) = (16, .done) ∧
    r1m (owned1 ++ [R 1 (.write 5 [3]), pl ((elabSite (site [op .moveValue 1 1 0] [0] envO)).take 6)])
      [] [(none, 0)] [(1, 4)] = false := by
  and_intros <;> decide +kernel

/-- **movedByCall** (B7.30–31): the O4 of `X` into a local of a callee frame 3 is accepted by the
kernel, the worker still writes `H` and frame 3 does not exit; R1-M refuses the O4; after the
release of `dH` by the worker it passes. R1-A.1 is « sans objet » at an O4. -/
theorem moved_by_call_is_refused_by_r1m :
    obs (owned1 ++ [R 0 (.derive 1 [1] .modify), R 0 (.enter [6] [(none, 0)]), R 0 (.transfer 1 4),
      R 1 (.write 5 [3])]) = (13, .done) ∧
    obs (owned1 ++ [R 0 (.derive 1 [1] .modify), R 0 (.enter [6] [(none, 0)]), R 0 (.transfer 1 4),
      R 0 .exit]) = (12, .refused) ∧
    r1mO4 (owned1 ++ [R 0 (.derive 1 [1] .modify), R 0 (.enter [6] [(none, 0)])]) 0 1 3 = false ∧
    r1mO4 (owned1 ++ [R 1 (.release 5), R 0 (.derive 1 [1] .modify), R 0 (.enter [6] [(none, 0)])])
      0 1 3 = true := by
  and_intros <;> decide +kernel

/-- **retained** (B7.30–32; regression `owner_is_moved_while_the_creator_keeps_an_access_to_its_storage`
on the emitted plan): with a `Modify` authority over `H` kept by the creator, moving `X` is accepted;
the new context does not read `H` until the creator has written and released; R1-M refuses after
the cessions; the entry test passes with `Modify` on `X′` (place 4) and fails when `Observe` on `H`
is added. Twin without the kept authority: R1-M passes, the new context reads `H`. -/
theorem owner_is_moved_while_the_creator_keeps_an_access_to_its_storage :
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX)]) = (11, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX), R 1 (.read 3 [3])]) =
      (11, .refused) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sX), R 0 (.write 4 [3]),
      R 0 (.release 4), R 1 (.read 3 [3])]) = (14, .done) ∧
    r1m (ownerP ++ [R 0 (.derive 3 [3] .modify), pl ((elabSite sX).take 6)]) [] [(none, 0)] [(1, 4)] =
      false ∧
    a1 (ownerP ++ [R 0 (.derive 3 [3] .modify), pl ((elabSite sX).take 7)]) 1 [(4, .modify)] = true ∧
    a1 (ownerP ++ [R 0 (.derive 3 [3] .modify), pl ((elabSite sX).take 7)]) 1
      [(4, .modify), (3, .observe)] = false ∧
    r1m (ownerP ++ [pl ((elabSite sX).take 6)]) [] [(none, 0)] [(1, 4)] = true ∧
    obs (ownerP ++ [pl (elabSite sX), R 1 (.read 3 [3])]) = (11, .done) := by
  and_intros <;> decide +kernel

/-- The structure with `d_i` (authority 4) over `H` kept by the frame of the creator. -/
def envC : Env := { envXH with auths := envXH.auths ++ [⟨Au 4, [P 3], none⟩] }

/-- `carried`: a `Modify` access on `H` through `d_i`, and `X` moved by value (parameter `r_i`:
authority 7; items: 9 launch). -/
def sC : Site := site [op .modifyAccess 3 4, op .moveValue 1 1 0] [1] envC

/-- **carried** (B7.30–32; regression `kept_origin_over_carried_storage_blocks_the_termination` on
the emitted plan): the composite is accepted and the new context writes `H`; it does not terminate;
after its release of `r_i` and the release of `d_i` by the scope it terminates. R1-M refuses (the
frame of the creator keeps `d_i` over the carried storage); the entry test with `Modify` on `H`
passes. -/
theorem kept_origin_over_carried_storage_blocks_the_termination :
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sC)]) = (14, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sC), R 1 (.write 7 [3])]) =
      (15, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sC), .req 1 .term]) = (14, .refused) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sC), R 1 (.release 7), R 0 (.release 4),
      .req 1 .term]) = (17, .done) ∧
    r1m (ownerP ++ [R 0 (.derive 3 [3] .modify), pl ((elabSite sC).take 9)]) [7] [(none, 0)]
      [(1, 4)] = false ∧
    a1 (ownerP ++ [R 0 (.derive 3 [3] .modify), pl ((elabSite sC).take 10)]) 1 [(3, .modify)] = true := by
  and_intros <;> decide +kernel

/-- **storedC5 passes R1-M** (B7.33 (iv)): `dH` is held by a place, not by a frame; R1-M passes
and the entry test with `Observe` on `H` fails (`stored_right_delays_the_access_of_the_new_context`). -/
theorem stored_passes_r1m :
    r1m (storedP ++ [pl ((elabSite sS).take 9)]) [8] [(none, 0)] [(3, 5)] = true := by
  decide +kernel

/-- `leftover`: `X` then `H` moved by value, `H` reserved through the kept authority 4 (items:
9 launch, 10 end of the witness of `X`). -/
def sLo : Site := site [op .moveValue 1 1 0, op .moveValue 3 4 1] [0, 1]
  { envXH with auths := envXH.auths ++ [⟨Au 4, [P 3], none⟩] } [(none, 0), (none, 0)]

/-- **The creator keeps a right over storage owned by the new context** (B7.30–32; regression on
the emitted plan): the composite is accepted, `H` is in the new frame 2; the new context does not
write it, the creator does through its authority 4; after the release the new context writes and
reads it. R1-M refuses the composite; without the authority kept by the creator it passes. -/
theorem creator_keeps_a_right_over_storage_owned_by_the_new_context :
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo)]) = (13, .done) ∧
    (finS (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo)])).flat.pframe 3 = some 2 ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo), R 1 (.write 3 [3])]) =
      (13, .refused) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo), R 0 (.write 4 [3])]) =
      (14, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify), pl (elabSite sLo), R 0 (.release 4),
      R 1 (.write 3 [3])]) = (15, .done) ∧
    r1m (ownerP ++ [R 0 (.derive 3 [3] .modify), pl ((elabSite sLo).take 9)]) []
      [(none, 0), (none, 0)] [(1, 4), (3, 5)] = false ∧
    r1m (ownerP ++ [pl ((elabSite (site [op .moveValue 1 1 0, op .moveValue 3 3 1] [0, 1] envXH
      [(none, 0), (none, 0)])).take 9)]) [] [(none, 0), (none, 0)] [(1, 4), (3, 5)] = true := by
  and_intros <;> decide +kernel

/-- **The launch items read by the discipline checks** (B7.4): in each emitted plan above, the only
item with the role `launch` is the one at the index used to cut the plan (`take n` is the state
just before the launch, `take (n + 1)` just after it). -/
theorem launch_items :
    launchIdx (elabSite sS) = [9] ∧ launchIdx (elabSite sR) = [9] ∧ launchIdx (elabSite sX) = [6] ∧
    launchIdx (elabSite sC) = [9] ∧ launchIdx (elabSite sLo) = [9] ∧
    launchIdx (elabSite (site [op .moveValue 1 1 0] [0] envO)) = [6] ∧
    launchIdx (elabSite (site [op .moveValue 1 1 0] [0] envS)) = [6] ∧
    launchIdx (elabSite (site [op .moveValue 1 1 0, op .moveValue 3 3 1] [0, 1] envXH
      [(none, 0), (none, 0)])) = [9] := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B7.WitRights
