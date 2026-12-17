import Ern.ControlFlow.B5.WitnessBase

/-!
# B5 — witnesses of termination and external commitments (B5.9.1, B5.9.2)

Kernel sequences under the contract `kB`; `srun` and `srun2` start from a base frame with one,
then two, `Init` static places (S1 §47).

* The base frame never exits; a pinned local blocks the return; after the `O16` the return is
  accepted.
* An `O16` requires its attestation: accepted under `kB` (`ExternalDone` of the obligations `0`
  and `1`), rejected under the contract with `done := []`.
* A dynamic pin on static storage survives the return of the entry, also under that contract.
* In two sequences, a dependency and a stored authority from an older place on a local of a
  younger frame are refused when they are created, before any `O7` of that frame; this is no
  statement on every run.
* The final status of the entry: written into a static place, it carries no duty, validity
  dependency or stored authority; its twins carrying one are refused by `statusClean`.

Not represented: contexts, C6 to C8 and P30 (`NormalTerminal`, `Live`); `EndedCoherent`;
`ExternallyQuiescent`, a property of the hosting contract (B5.9.2 [O]).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B4 (obs)

/-- **The base frame never exits; a pinned local blocks the return** (B5.9.1; S1 §73, §74, §75):
a frame whose local is pinned neither exits nor ends that local; after the withdrawal of the pin
the exit is accepted. -/
theorem base_frame_never_exits_and_a_pinned_local_blocks_the_return :
    obs [.exit] = .stopped 0 .reject ∧
    obs [.enter [] [lf], .exit, .exit] = .stopped 2 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .pin 0, .exit] = .stopped 3 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .pin 0, .endUse 0] = .stopped 3 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .pin 0, .unpin 0, .exit] = .accepted 5 := by
  decide +kernel

/-- The run from a base frame with one `Init` static place `0` (S1 §47). -/
def srun (os : List Op) : Option LState := lrun kB (LState.init [((none, none, 0), true)]) os

/-- **A pinned static place survives the return of the entry** (B5.9.1; S1 §47, §73, §74): an
invocation entered from the base frame returns while the pin stays; the base frame still does
not exit and the pinned place cannot be ended. -/
theorem entry_returns_while_static_storage_stays_pinned :
    (srun [.pin 0, .enter [] [lf], .write 1 [1], .exit]).map (·.kern.pins.length) = some 1 ∧
    (srun [.pin 0, .enter [] [lf], .write 1 [1], .exit, .exit]).isSome = false ∧
    (srun [.pin 0, .endUse 0]).isSome = false := by
  decide +kernel

/-- **The accepted prefixes and the verdicts of the next steps** (B5.9.1, B5.9.2): the return of
the entry is accepted (four steps, one pin left); the exit of the base frame that would follow is
rejected; after the pin of the static place, its end of use is rejected. -/
theorem entry_returns_while_static_storage_stays_pinned_verdicts :
    (srun [.pin 0, .enter [] [lf], .write 1 [1], .exit]).map
      (fun L => (L.kern.pins.length, verdictOf (lstep kB L .exit))) = some (1, .reject) ∧
    (srun [.pin 0]).map (fun L => verdictOf (lstep kB L (.endUse 0))) = some .reject := by
  decide +kernel

/-- The test contract of `KB` with no external completion (S1 §48, §75). -/
def KN : KD := { KB with done := [] }

/-- **An `O16` requires its attestation** (B5.9.2; S1 §75): the withdrawal of a pin is accepted
when the contract attests `ExternalDone`, rejected under `KN`; under `KN`, the pin on static
storage still survives the return of the entry. -/
theorem unpin_needs_external_done :
    (lrun kB (LState.init []) [.enter [] [lf], .write 0 [0], .pin 0, .unpin 0]).isSome = true ∧
    (lrun KN.toK (LState.init []) [.enter [] [lf], .write 0 [0], .pin 0, .unpin 0]).isSome = false ∧
    (lrun KN.toK (LState.init [((none, none, 0), true)])
      [.pin 0, .enter [] [lf], .write 1 [1], .exit]).map (·.kern.pins.length) = some 1 := by
  decide +kernel

/-- **A dependency on a younger local, refused at its creation** (B5.9.1; S1 §64, §65): from an
outer frame (local `0`) and an inner frame (local `1`), the dependency of `0` on `1` and the
storage in `0` of an authority over `1` are rejected in these sequences; the dependency of `1` on
`0` is accepted and the inner frame exits. -/
theorem dependency_on_a_dying_local_is_refused :
    obs [.enter [] [lf], .write 0 [0], .enter [] [lf], .write 1 [1], .depend 0 1] =
      .stopped 4 .reject ∧
    obs [.enter [] [lf], .enter [] [lf], .write 1 [1], .derive 1 [1] .observe, .store 2 0] =
      .stopped 4 .reject ∧
    obs [.enter [] [lf], .write 0 [0], .enter [] [lf], .write 1 [1], .depend 1 0, .exit] =
      .accepted 6 := by
  decide +kernel

/-- The run from a base frame with two `Init` static places `0` and `1` (S1 §47). -/
def srun2 (os : List Op) : Option LState :=
  lrun kB (LState.init [((none, none, 0), true), ((none, none, 0), true)]) os

/-- **The final status of the entry is clean** (B5.9.1): the root leaf `p` has no validity
dependency, no active authority is stored in it, and no active dynamic pin covers it. Not
represented: the administrative status value, its type and adapters, places with several leaves,
P30. -/
def statusClean (s : S3) (p : Nat) : Bool :=
  s.D p == [] && !(s.A.any fun a => a.active && a.holder == .place p) && !(s.pin p)

/-- The entry, receiving a `Modify` over the static place `0`, writes its status into it. -/
def entryStatus : List Op := [.derive 0 [0] .modify, .enter [2] [lf], .write 2 [0]]

/-- **The final status of the entry** (B5.9.1): after the return, the status written into the
static place `0` is clean; it is not when it depends on the static place `1`, when it stores an
`Observe` over `1`, or when it is dynamically pinned. -/
theorem entry_final_status :
    (srun2 (entryStatus ++ [.exit])).map (fun L => statusClean L.kern 0) = some true ∧
    (srun2 (entryStatus ++ [.depend 0 1, .exit])).map (fun L => statusClean L.kern 0) =
      some false ∧
    (srun2 [.derive 1 [1] .observe, .derive 0 [0] .modify, .enter [2, 3] [lf], .write 3 [0],
      .store 2 0, .exit]).map (fun L => statusClean L.kern 0) = some false ∧
    (srun2 (entryStatus ++ [.pin 0, .exit])).map (fun L => statusClean L.kern 0) = some false := by
  decide +kernel

end Ern.ControlFlow.B5.W
