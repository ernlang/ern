import Ern.ControlFlow.B7.WitBase
import Ern.ControlFlow.B7.PlanFacts

/-!
# B7 — witnesses on emitted plans: reservations, R2 and the order of the transfers (B7.3–B7.6)

Witnesses of nature « élaboration » and « noyau » on plans emitted by `elabSite` (B7.3, B7.4),
run from `f0` with the encapsulation check (`Ern.ControlFlow.B7.WitBase`). Prefixes, suffixes and
insertions are hand-written and declared as such. A verdict `(n, q)` counts the executed steps of
the script; `q` qualifies the first request without `ok` step (`refused`: no `ok` step of the base,
`step7_complete`). The counts differ from those of the step-two and step-three files: emitted plans
carry their reservations and withdrawals. The statements re-derive, on emitted plans, the
regressions of those files named by B7.3 « R2 », B7.4 and B7.5.

Plan items of the site `sHX` (moves of `X` then `H` in the order `H`, `X`): 0–1 reservations,
2 admission, 3 `CommitBegin`, 4–5 withdrawals, 6 R2 decision of `X` (not reached), 7 witness of
`X`, 8 R2 decision of `H` (reached), 9 launch, 10 end of the witness.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitLaunch

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
  Ern.ControlFlow.B7.Wit

/-- `X` then `H` moved by value, the transfers in the order `X`, `H`. -/
def sXH : Site := site [op .moveValue 1 1 0, op .moveValue 3 3 1] [0, 1] envXH [(none, 0), (none, 0)]

/-- The same site, the transfers in the order `H`, `X`. -/
def sHX : Site := site [op .moveValue 1 1 0, op .moveValue 3 3 1] [1, 0] envXH [(none, 0), (none, 0)]

/-- A `Modify` access on `X` and the content of `H` moved by value. -/
def siteU : Site := site [op .modifyAccess 1 1, op .moveValue 3 3 0] [1] envXH

/-- **R2 on the emitted plan decides the witnesses; the explicit order decides the composite**
(B7.3 « R2 », B7.5 Transfer; CF-T22): `H` is reached through its holder `X`, which moves; `X` is
not reached. The emitted plan gives a witness to `X` alone. With the transfers in the order `X`,
`H` the composite is refused; in the order `H`, `X` it is accepted (regression
`order_of_the_transfers_decides_the_composite`, first two cases, on emitted plans). -/
theorem order_of_the_transfers_decides_the_composite :
    sXH.reaches (P 3) = true ∧ sXH.reaches (P 1) = false ∧
    obs (ownerP ++ [pl (elabSite sXH)]) = (10, .refused) ∧
    obs (ownerP ++ [pl (elabSite sHX)]) = (12, .done) := by
  and_intros <;> decide +kernel

/-- **One witness per source makes the order indifferent** (B7.3 « R2 », contrast): the plans of
the retired elaborator, declared incorrect, which give a witness to `H` too, are accepted in both
orders. -/
theorem one_witness_per_source_makes_the_order_indifferent :
    obs (ownerP ++ [pl (elabRetired sXH)]) = (14, .done) ∧
    obs (ownerP ++ [pl (elabRetired sHX)]) = (14, .done) := by
  and_intros <;> decide +kernel

/-- **Explicit order with a witness on the owner only** (B7.3 « R2 », B7.5): in the accepted
plan the new context writes `H` at once and has `Modify` over it, the creator has no capability
over it; between the launch and the end of the witness the creator writes `X` through the witness
and not through the root; after the end of the witness it writes `X` through the root. -/
theorem explicit_order_with_a_witness_on_the_owner_only :
    obs (ownerP ++ [pl (elabSite sHX), R 1 (.write 3 [3])]) = (13, .done) ∧
    capF (ownerP ++ [pl (elabSite sHX)]) 1 3 = some .modify ∧
    capF (ownerP ++ [pl (elabSite sHX)]) 0 3 = none ∧
    obs (ownerP ++ [pl (elabSite sHX) [(10, [(0, .k (.write 6 [1]))])]]) = (13, .done) ∧
    obs (ownerP ++ [pl (elabSite sHX) [(10, [(0, .k (.write 1 [1]))])]]) = (11, .refused) ∧
    obs (ownerP ++ [pl (elabSite sHX), R 0 (.write 1 [1])]) = (13, .done) := by
  and_intros <;> decide +kernel

/-- **Without a separate witness the right is available at once** (B7.3 « R2 »): `H` is reached
through the `Modify` access on `X`, the emitted plan gives it no witness, and the new context
writes `H` right after the composite. -/
theorem without_a_separate_witness_the_right_is_available_at_once :
    siteU.reaches (P 3) = true ∧
    obs (ownerP ++ [pl (elabSite siteU), R 1 (.write 3 [3])]) = (12, .done) := by
  and_intros <;> decide +kernel

/-- **A source witness gates a right of the new context** (B7.3 « R2 », B7.6; contrast of the
retired elaborator, declared incorrect): with the witness over `H`, between the launch (item 9) and
the end of the witness (item 10), the new context does not write `H` and writes `X` through its
parameter (authority 6); the creator writes `H` through the witness (authority 7); after the end of
the witness the new context writes `H`. -/
theorem source_witness_gates_a_right_of_the_new_context :
    obs (ownerP ++ [pl (elabRetired siteU) [(10, [(1, .k (.write 3 [3]))])]]) = (12, .refused) ∧
    obs (ownerP ++ [pl (elabRetired siteU) [(10, [(1, .k (.write 6 [1]))])]]) = (14, .done) ∧
    obs (ownerP ++ [pl (elabRetired siteU) [(10, [(0, .k (.write 7 [3]))])]]) = (14, .done) ∧
    obs (ownerP ++ [pl (elabRetired siteU), R 1 (.write 3 [3])]) = (14, .done) := by
  and_intros <;> decide +kernel

/-- **The structural reach does not read the witness** (B7.3 « R2 », C43): after the launch, with
the witness of the retired plan still active and with the emitted plan, the reach of the new
context is the same and contains the leaf of `H`; its capability over `H` is absent with the
witness and `Modify` without it. On the plan, a witness held by a frame never changes R2
(`r2_witness`). -/
theorem structural_reach_does_not_read_the_witness :
    reachF (ownerP ++ [pl ((elabRetired siteU).take 10)]) 1 = [3, 1, 4] ∧
    reachF (ownerP ++ [pl (elabSite siteU)]) 1 = [3, 1, 4] ∧
    capF (ownerP ++ [pl ((elabRetired siteU).take 10)]) 1 3 = none ∧
    capF (ownerP ++ [pl (elabSite siteU)]) 1 3 = some .modify := by
  and_intros <;> decide +kernel

/-- Context 0 enters frame 1 with `X` (place 1) and a provider (place 2) and initialises them.
Hand-written. -/
def wP : List Seg := [R 0 (.enter [] [(none, 0), (none, 0)]), R 0 (.write 1 [1]), R 0 (.write 2 [2])]

/-- The structure of `wP`. -/
def envW : Env := ⟨[⟨P 1, [P 1], [P 1]⟩, ⟨P 2, [P 2], [P 2]⟩], [⟨Au 1, [P 1], none⟩, ⟨Au 2, [P 2], none⟩]⟩

/-- `X` moved by value alone. Items: 0 reservation, 1 admission, 2 `CommitBegin`, 3 withdrawal,
4 R2 decision, 5 witness, 6 launch, 7 end of the witness. -/
def sW : Site := site [op .moveValue 1 1 0] [0] envW

/-- **The source witness is released after the composite** (B7.3 « R2 », B7.5): `X` is not
reached, the plan keeps a witness (authority 4); between the launch and its end the root does not
write `X` and the witness does; after its end the root does. -/
theorem source_witness_is_released_after_the_composite :
    sW.reaches (P 1) = false ∧ obs (wP ++ [pl (elabSite sW)]) = (8, .done) ∧
    obs (wP ++ [pl (elabSite sW) [(7, [(0, .k (.write 1 [1]))])]]) = (7, .refused) ∧
    obs (wP ++ [pl (elabSite sW) [(7, [(0, .k (.write 4 [1]))])]]) = (9, .done) ∧
    obs (wP ++ [pl (elabSite sW), R 0 (.write 1 [1])]) = (9, .done) := by
  and_intros <;> decide +kernel

/-- **The `Observe` reservation of the owner blocks a `Modify` of its storage** (B7.3 table, B7.4;
F8.1): with an `ObserveAccess` on `X` and a `ModifyAccess` on `H`, the replacement acquisition of
`H` is refused under the reservation of `X`, which is yielded and not withdrawn; with two
`ObserveAccess` the plan is accepted. -/
theorem observe_reservation_of_the_owner_blocks_a_modify_of_its_storage :
    obs (ownerP ++ [pl (elabSite (site [op .observeAccess 1 1, op .modifyAccess 3 3] [] envXH []))]) =
      (8, .refused) ∧
    obs (ownerP ++ [pl (elabSite (site [op .observeAccess 1 1, op .observeAccess 3 3] [] envXH []))]) =
      (8, .done) := by
  and_intros <;> decide +kernel

/-- **A borrow of the source that exists before the site** (B7.3 « R2 », B7.2.4): with a `Modify`
borrow of `H` (authority 4), the reservation of `H` through its root is refused and through the
borrow accepted; with an `Observe` borrow kept, the composite that moves `H` is refused; a
`Modify` access on `H` with `H` moved by value is refused at the composite (CF-T21). -/
theorem borrow_of_the_source_that_exists_before_the_site :
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify),
      pl (elabSite (site [op .observeAccess 1 1, op .moveValue 3 3 0] [1] envXH))]) = (7, .refused) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .modify),
      pl (elabSite (site [op .observeAccess 1 1, op .moveValue 3 4 0] [1] envXH))]) = (10, .done) ∧
    obs (ownerP ++ [R 0 (.derive 3 [3] .observe), pl (elabSite siteU)]) = (11, .refused) ∧
    obs (ownerP ++ [pl (elabSite (site [op .modifyAccess 3 3, op .moveValue 3 3 0] [1] envXH))]) =
      (10, .refused) := by
  and_intros <;> decide +kernel

/-- **The moved environment exposes the origin of a parameter** (B7.5 Final, Spec 1 §72.3, O6.3):
a `Modify` access on `H` with `X`, the holder of the root of `H`, moved by value is refused at the
composite; with the provider moved instead it is accepted; so is the access alone. With an
`ObserveAccess` on `X` added, the emitted plan stops earlier than the hand-written sequence of
step two: the replacement acquisition over `H` is refused under the reservation of `X`. -/
theorem moved_environment_exposes_the_origin_of_a_parameter :
    obs (ownerP ++ [pl (elabSite (site [op .modifyAccess 3 3, op .moveValue 1 1 0] [1] envXH))]) =
      (11, .refused) ∧
    obs (ownerP ++ [pl (elabSite (site [op .modifyAccess 3 3, op .moveValue 2 2 0] [1] envXH))]) =
      (13, .done) ∧
    obs (ownerP ++ [pl (elabSite (site [op .modifyAccess 3 3] [] envXH []))]) = (9, .done) ∧
    obs (ownerP ++ [pl (elabSite (site [op .modifyAccess 3 3, op .observeAccess 1 1] [] envXH []))]) =
      (8, .refused) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B7.WitLaunch
