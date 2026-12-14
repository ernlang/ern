import Ern.ControlFlow.UnitHygiene
import Ern.ControlFlow.UnitCloseWitnesses

/-!
# Scopes with automatic storage: witnesses of provider and capacity

Concrete executions of the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§69–§71) for the capacity of the units of block B2 of the control flow design text (B2.1.4,
B2.1.5, "Reference capacity contract"). Runs start from `S3.init []` (§47) and are executed by the
corpus executor, under the test contract `kB` or under the capacity contract `capK kB [1] cap`
(B2.1.4), whose other predicates are those of `kB`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2.Lot16

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2
  Ern.ControlFlow.B2.Lot14

/-! ## The capacity contract on the test contract (B2.1.4) -/

/-- The capacity contract of the witnesses (B2.1.4): `kB` with the capacity `c` for the slot 1. -/
abbrev kc (c : Nat) : K := capK kB [1] c

/-- Decidability of `DeclaredDisjoint` under `kc` (§48). -/
instance (c : Nat) : ∀ r r', Decidable ((kc c).DeclaredDisjoint r r') :=
  fun r r' => inferInstanceAs (Decidable (kB.DeclaredDisjoint r r'))
/-- Decidability of `SharedMutable` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).SharedMutable :=
  fun l => inferInstanceAs (Decidable (kB.SharedMutable l))
/-- Decidability of `Pinned` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).Pinned :=
  fun l => inferInstanceAs (Decidable (kB.Pinned l))
/-- Decidability of `ExternalDone` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).ExternalDone :=
  fun l => inferInstanceAs (Decidable (kB.ExternalDone l))
/-- Decidability of `Deallocable` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).Deallocable :=
  fun l => inferInstanceAs (Decidable (kB.Deallocable l))
/-- Decidability of `FreeCompat` under `kc` (§48). -/
instance (c : Nat) : ∀ p a, Decidable ((kc c).FreeCompat p a) :=
  fun p a => inferInstanceAs (Decidable (kB.FreeCompat p a))

/-- A step of the executor that fails, from the state after `os` (§58). -/
theorem fails {k : K} [∀ r r', Decidable (k.DeclaredDisjoint r r')]
    [DecidablePred k.SharedMutable] [DecidablePred k.Pinned] [DecidablePred k.ExternalDone]
    [DecidablePred k.Deallocable] [∀ p a, Decidable (k.FreeCompat p a)]
    [∀ p ls s, Decidable (k.Satisfiable p ls s)] {L : LState} {o : Op}
    (h : verdictOf (lstep k L o) = .fail) : OpRel k L o .fail := by
  have hs := lstep_sound (k := k) L o
  revert hs h
  cases lstep k L o with
  | ok => intro h; cases h
  | reject => intro h; cases h
  | fail => intro _ hs; exact hs

/-- A step of the executor that fails leaves the state unchanged (§58). -/
theorem next_fail {k : K} [∀ r r', Decidable (k.DeclaredDisjoint r r')]
    [DecidablePred k.SharedMutable] [DecidablePred k.Pinned] [DecidablePred k.ExternalDone]
    [DecidablePred k.Deallocable] [∀ p a, Decidable (k.FreeCompat p a)]
    [∀ p ls s, Decidable (k.Satisfiable p ls s)] {L : LState} {o : Op}
    (h : verdictOf (lstep k L o) = .fail) : next k L o = L := by
  unfold next
  split
  · rename_i heq; rw [heq] at h; cases h
  · rfl

/-! ## Outcomes under the capacity contract (§71; B2.1.4) -/

/-- Provider 0, slot 1 and a unit of one place (§71). -/
def w164 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf]]

/-- **Witness: `fail` then `ok`** (§71 outcomes; B2.1.4, B2-T27). Under the capacity 1, after
`w164` the load is 1: a second allocation of one place fails, by `capK_fail_iff`, and the
executor's state stays the same; after `free 2 7`, the same allocation is `ok`. -/
theorem witness_capacity_fail_ok :
    Runs (kc 1) [] w164 ∧ load (final (kc 1) [] w164).kern [1] = 1 ∧
      AllocStep (kc 1) 0 1 [lf] (final (kc 1) [] w164).kern .fail ∧
      (AllocStatic kB (final (kc 1) [] w164).kern 0 1 [lf] ∧
        1 < load (final (kc 1) [] w164).kern [1] + [lf].length) ∧
      next (kc 1) (final (kc 1) [] w164) (.alloc 0 1 [lf]) = final (kc 1) [] w164 ∧
      Runs (kc 1) [] (w164 ++ [.free 2 7, .alloc 0 1 [lf]]) := by
  have hf : AllocStep (kc 1) 0 1 [lf] (final (kc 1) [] w164).kern .fail :=
    fails (k := kc 1) (o := .alloc 0 1 [lf]) (by decide)
  exact ⟨runsTo (by decide), by decide, hf, capK_fail_iff.1 hf,
    next_fail (k := kc 1) (o := .alloc 0 1 [lf]) (by decide), runsTo (by decide)⟩

/-! ## Accounting of the load (§70, §71; B2.1.4) -/

/-- **Witness: accounting of an allocation** (§71; B2.1.4). In `u1`, the allocation of the slot 1
creates the unit 2 and raises the load from 0 to 1 (`alloc_load`). -/
theorem witness_alloc_load :
    IsUnit (st u1) [1] 2 ∧ load (st u1) [1] = load (st pre1) [1] + 1 ∧
      load (st pre1) [1] = 0 := by
  have hr : Runs kB [] pre1 := runsTo (by decide)
  have h := alloc_load (kinv hr).1 (by decide : 1 ∈ [1])
    (oks (k := kB) (L := final kB [] pre1) (o := .alloc 0 1 [lf]) (by decide)).1
  exact ⟨h.1, h.2, by decide⟩

/-- **Witness: accounting of a `free`** (§70; B2.1.4). In `u1`, `free 2 7` removes the unit 2 and
lowers the load from 1 to 0 (`free_load`, the slot 1 being a frame leaf with no parent). -/
theorem witness_free_load :
    ¬ IsUnit (nx u1 (.free 2 7)) [1] 2 ∧
      load (nx u1 (.free 2 7)) [1] = load (st u1) [1] - size (st u1) 2 ∧
      load (st u1) [1] = 1 ∧ size (st u1) 2 = 1 :=
  have h := free_load (k := kB) (by decide) (by decide)
    (oks (k := kB) (L := final kB [] u1) (o := .free 2 7) (by decide)).1
  ⟨h.1, h.2, by decide, by decide⟩

/-- A unit with the root 2 and the leaf 3, then a unit 4 whose slot is the leaf 3 (§71). -/
def cb : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2], .alloc 0 3 [lf]]

/-- **Counterexample: a slot within a unit** (§70 effect; B2.1.4). With the slots `[1, 3]`, the
slot 3 is a part of the unit 2. `free 2 7` is `ok` and also ends the unit 4 owned by the slot 3
(§70: storage owned by a released place): the load falls from 3 to 0, not to `3 - size 2 = 1`.
The accounting of `free` holds only when the slots are no parts of a unit, which `free_load`
requires and `ProviderOK` gives. -/
theorem counterexample_free_load_slot_in_unit :
    Runs kB [] cb ∧ IsUnit (st cb) [1, 3] 2 ∧ IsUnit (st cb) [1, 3] 4 ∧
      FreeStep kB 2 7 (st cb) (.ok (nx cb (.free 2 7))) ∧
      load (st cb) [1, 3] = 3 ∧ size (st cb) 2 = 2 ∧ load (nx cb (.free 2 7)) [1, 3] = 0 ∧
      load (nx cb (.free 2 7)) [1, 3] ≠ load (st cb) [1, 3] - size (st cb) 2 ∧
      parentOf (st cb).P 3 = some 2 :=
  ⟨runsTo (by decide), by decide, by decide,
    (oks (k := kB) (L := final kB [] cb) (o := .free 2 7) (by decide)).1,
    by decide, by decide, by decide, by decide, by decide⟩

/-- A unit 2 of the slot 1, then a unit 3 whose slot is the root 2 (§71). -/
def cp : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .alloc 0 2 [lf]]

/-- **Counterexample: a slot owned by a place** (§70 effect; B2.1.4). With the slots `[1, 2]`,
the slot 2 has no structural parent but is the unit of the slot 1. `free 2 7` is `ok` and also
ends the unit 3 owned by 2 (§70: storage owned by the released place): the load falls from 2 to 0,
not to `2 - size 2 = 1`. `free_load` requires the slots not to be owned by a place. -/
theorem counterexample_free_load_slot_owned :
    Runs kB [] cp ∧ IsUnit (st cp) [1, 2] 2 ∧ IsUnit (st cp) [1, 2] 3 ∧
      FreeStep kB 2 7 (st cp) (.ok (nx cp (.free 2 7))) ∧
      load (st cp) [1, 2] = 2 ∧ size (st cp) 2 = 1 ∧ load (nx cp (.free 2 7)) [1, 2] = 0 ∧
      parentOf (st cp).P 2 = none :=
  ⟨runsTo (by decide), by decide, by decide,
    (oks (k := kB) (L := final kB [] cp) (o := .free 2 7) (by decide)).1,
    by decide, by decide, by decide, by decide⟩

/-- **Witness: a hygienic request keeps units and load** (B2.1.4). In `c0`, `derive 2 [4]
.observe` names neither the provider 0 nor the slot 1: by `hygOp_keeps` the unit 2, its size,
the load and `ProviderOK` are kept. -/
theorem witness_hygOp_keeps :
    ProviderOK (st c0) 0 [1] ∧ HygOp [1] 0 (.derive 2 [4] .observe) ∧
      IsUnit (nx c0 (.derive 2 [4] .observe)) [1] 2 ∧
      load (nx c0 (.derive 2 [4] .observe)) [1] = 4 ∧
      ProviderOK (nx c0 (.derive 2 [4] .observe)) 0 [1] := by
  have hr : Runs kB [] c0 := runsTo (by decide)
  have hpo : ProviderOK (st c0) 0 [1] := by decide
  have h := hygOp_keeps (k := kB) (op := .derive 2 [4] .observe) (kinv hr).1 hpo (by decide)
    (oks (k := kB) (L := final kB [] c0) (o := .derive 2 [4] .observe) (by decide)).1
  exact ⟨hpo, by decide, (h.1 2).2 (by decide), by rw [h.2.2.1]; decide, h.2.2.2⟩

/-- The provider 1 and the slot 2 are parts of the frame aggregate 0; the unit 3 (§71). -/
def nc : List Op := [.enter [] [lf, pt 0, pt 0], .write 0 [1], .alloc 1 2 [lf]]

/-- **Necessity witness: provider and slot parts of a frame aggregate** (B2.1.4, B2-T30). Before
the allocation, `ProviderOK` fails only by the structural parent of the provider 1 and the slot 2.
`endUse 0`, which names neither, is hygienic and `ok`; it ends the unit 3 owned by the slot 2
(§69: storage owned by a part of the place) and leaves the provider not `Init`. -/
theorem necessity_provider_aggregate :
    Runs kB [] nc ∧ ¬ ProviderOK (st (nc.take 2)) 1 [2] ∧
      parentOf (st (nc.take 2)).P 1 = some 0 ∧ parentOf (st (nc.take 2)).P 2 = some 0 ∧
      HygOp [2] 1 (.endUse 0) ∧ EndUseStep kB 0 (st nc) (.ok (nx nc (.endUse 0))) ∧
      IsUnit (st nc) [2] 3 ∧ ¬ IsUnit (nx nc (.endUse 0)) [2] 3 ∧
      load (st nc) [2] = 1 ∧ load (nx nc (.endUse 0)) [2] = 0 ∧
      (st nc).I 1 = .init ∧ (nx nc (.endUse 0)).I 1 ≠ .init :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide,
    (oks (k := kB) (L := final kB [] nc) (o := .endUse 0) (by decide)).1,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Death of a unit without `free` (§69; B2.1.5) -/

/-- **Witness: death without O13** (§69 effect; B2.1.4, B2.1.5, B2-T14). In `u1`, `endUse 1` of
the slot ends the unit 2 without any `free`: `IsUnit` becomes false and the load falls from 1 to 0.
The state after `endUse 1` and the state after `free 2 7` have the same live units and the same
load: the capacity relation of `capK`, which reads only the state, does not tell them apart. -/
theorem witness_death_without_free :
    EndUseStep kB 1 (st u1) (.ok (nx u1 (.endUse 1))) ∧
      FreeStep kB 2 7 (st u1) (.ok (nx u1 (.free 2 7))) ∧
      IsUnit (st u1) [1] 2 ∧ ¬ IsUnit (nx u1 (.endUse 1)) [1] 2 ∧
      load (st u1) [1] = 1 ∧ load (nx u1 (.endUse 1)) [1] = 0 ∧
      liveUnits (nx u1 (.endUse 1)) [1] = liveUnits (nx u1 (.free 2 7)) [1] ∧
      load (nx u1 (.endUse 1)) [1] = load (nx u1 (.free 2 7)) [1] :=
  ⟨(oks (k := kB) (L := final kB [] u1) (o := .endUse 1) (by decide)).1,
    (oks (k := kB) (L := final kB [] u1) (o := .free 2 7) (by decide)).1,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Deallocation contracts (§70.2) -/

/-- **Witness: `free` under a contract where the root is not deallocable** (§70.2). Under `kD`,
the place 2 is not `K.Deallocable`: `free 2 7` is `reject`, and `free` has no `fail` outcome
(`free_never_fails`); under `kB`, the same request is `ok`. -/
theorem witness_free_reject_not_fail :
    Runs Lot15.kD [] u1 ∧ FreeStep Lot15.kD 2 7 (final Lot15.kD [] u1).kern .reject ∧
      ¬ FreeStep Lot15.kD 2 7 (final Lot15.kD [] u1).kern .fail ∧
      ¬ Lot15.kD.Deallocable 2 ∧ FreeStep kB 2 7 (st u1) (.ok (nx u1 (.free 2 7))) :=
  ⟨runsTo (by decide), rejects (k := Lot15.kD) (o := .free 2 7) (by decide), free_never_fails,
    by decide, (oks (k := kB) (L := final kB [] u1) (o := .free 2 7) (by decide)).1⟩

/-- A contract whose deallocation predicates hold for every identity from 2 on, through the
deallocator 7 (§48, §70.2). -/
abbrev kHb : K := { kB with Deallocable := fun r => 2 ≤ r, FreeCompat := fun _ a => a = 7 }

/-- The contract of the habitation (B2.1.4): `kHb` with the capacity 1 for the slot 1. -/
abbrev kH : K := capK kHb [1] 1

/-- Decidability of `DeclaredDisjoint` under `kH` (§48). -/
instance : ∀ r r', Decidable (kH.DeclaredDisjoint r r') :=
  fun r r' => inferInstanceAs (Decidable (kB.DeclaredDisjoint r r'))
/-- Decidability of `SharedMutable` under `kH` (§48). -/
instance : DecidablePred kH.SharedMutable := fun l => inferInstanceAs (Decidable (kB.SharedMutable l))
/-- Decidability of `Pinned` under `kH` (§48). -/
instance : DecidablePred kH.Pinned := fun l => inferInstanceAs (Decidable (kB.Pinned l))
/-- Decidability of `ExternalDone` under `kH` (§48). -/
instance : DecidablePred kH.ExternalDone := fun l => inferInstanceAs (Decidable (kB.ExternalDone l))
/-- Decidability of `Deallocable` under `kH` (§48). -/
instance : DecidablePred kH.Deallocable := fun l => inferInstanceAs (Decidable (2 ≤ l))
/-- Decidability of `FreeCompat` under `kH` (§48). -/
instance : ∀ p a, Decidable (kH.FreeCompat p a) := fun _ a => inferInstanceAs (Decidable (a = 7))

/-- Two units of one place created and freed in turn under the capacity 1 (§70, §71). -/
def hab : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .free 2 7, .alloc 0 1 [lf],
  .free 3 7]

/-- **Habitation: the deallocation hypothesis and the capacity relation together** (§70.2;
B2.1.4). `kH` satisfies `HDealloc` for the deallocator 7 and every identity from 2 on, the
identities the units of the slot 1 receive after the provider and the slot; its `Satisfiable` is
the relation of `capK`. Under `kH`, two units are created and terminated in turn; a third allocation without a
`free` fails. -/
theorem habitation_hdealloc_capacity :
    HDealloc kH 7 (fun r => 2 ≤ r) ∧ (∀ p ls s, kH.Satisfiable p ls s ↔ load s [1] + ls.length ≤ 1) ∧
      Runs kH [] hab ∧ IsUnit (final kH [] (hab.take 3)).kern [1] 2 ∧
      IsUnit (final kH [] (hab.take 5)).kern [1] 3 ∧ load (final kH [] hab).kern [1] = 0 ∧
      AllocStep kH 0 1 [lf] (final kH [] (hab.take 5)).kern .fail :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ _ _ => Iff.rfl, runsTo (by decide), by decide, by decide, by decide,
    fails (k := kH) (o := .alloc 0 1 [lf]) (by decide)⟩

end Ern.ControlFlow.B2.Lot16
