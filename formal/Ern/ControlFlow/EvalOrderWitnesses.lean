import Ern.ControlFlow.EvalOrderObs
import Ern.ControlFlow.AcceptWitnesses

/-!
# Witnesses of the ordered evaluation

Exploratory formalization of the design text of the evaluation model, section B1.5 (P23, P24).
The design text is not normative; the frozen specifications prevail.

The witnesses run on the safe instance, for one datum of the provider metadata.

* `witness_same_place_twice`: two operands of a list transfer the same place (Spec 1 §63): the
  second request is of class `reject`, at the operand 1 of the attribution. Twin: two distinct
  places, and both transfers succeed.
* `witness_destination_released`: the designation of a destination is computed, then an operand
  releases its storage (Spec 1 §70): the write is of class `reject` (Spec 1 §67.1). Twin: the
  operand keeps the storage, and the write succeeds.

* `witness_operand_leaves`: an operand transfers the control out of the list: the later operand
  has no step, and the effect of the earlier operand is kept.

The executable check of the instance does not cover the release of an owned storage unit; this
module extends it with that request, whose precondition is decidable.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

namespace EW

open AW (I R T D S₀)

/-! ## An executable check with the release of an owned storage unit (Spec 1 §70) -/

/-- The inherited state after the release of the owned storage unit `p` by the context `c`. -/
def freeRef (c p : Nat) (st : RefState) : RefState :=
  (st.1.set (freeEff (st.1.view c) p), st.2.1, st.2.2)

/-- The check of the safe instance, extended with the release of an owned storage unit (Spec 1
§70): its precondition and the restrictions of the safe instance are decided. -/
def xStep? : (r : EReq) → Nat → OObs kAtomic (gK tyB) r → EState → Option EState
  | .kernel (.free p auth) w, c, o, st =>
    if FreePre kAtomic.toK (st.1.1.view c) p auth ∧
        SafeRestr awPm kAtomic mutexLayout st.1 (.kernel c (.free p auth)) (freeRef c p st.1) then
      some (freeRef c p st.1,
        updateVO kAtomic D (.kernel (.free p auth) w) c o st.1 (freeRef c p st.1) st.2)
    else none
  | r, c, o, st => safeStep? awPm kAtomic mutexLayout (gK tyB) T D r c o st

/-- Every result of `xStep?` is a successful step of the safe instance. -/
theorem xStep?_sound {r : EReq} {c : Nat} {o : OObs kAtomic (gK tyB) r} {st st' : EState}
    (h : xStep? r c o st = some st') :
    SafeObsStep awPm kAtomic mutexLayout (gK tyB) T D r c o st st' := by
  unfold xStep? at h
  split at h
  · split at h
    · next hp =>
      cases h
      exact ⟨⟨trivial, LStep.kernel ⟨_, .ok hp.1, rfl⟩, rfl⟩, hp.2⟩
    · cases h
  · exact safeStep?_sound _ _ _ _ _ _ h

/-- The executable check of the safe instance with the release of an owned storage unit. -/
def X : IExec I where
  step? := xStep?
  fail? := (safeIExec awPm kAtomic mutexLayout (gK tyB) T D).fail?
  step?_sound := xStep?_sound
  fail?_sound := (safeIExec awPm kAtomic mutexLayout (gK tyB) T D).fail?_sound

/-- The executor follows `n` moves of context 0 from the configuration `cfg`. -/
def okFrom (cfg : Config I) (n : Nat) : Bool :=
  X.eok (noRealFail I) R .localStop cfg (List.replicate n (AW.mv 0))

/-- The trace of that run. -/
def trFrom (cfg : Config I) (n : Nat) : List (StepLabel I × Config I) :=
  X.etrace (noRealFail I) R .localStop cfg (List.replicate n (AW.mv 0))

/-- The last configuration of that run. -/
def finFrom (cfg : Config I) (n : Nat) : Config I :=
  X.efinal (noRealFail I) R .localStop cfg (List.replicate n (AW.mv 0))

/-- An operation that traps on failure. -/
def opq (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) : Prog I :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-! ## Two operands transfer the same place (Spec 1 §63; B1.5, P23) -/

/-- In a frame with two local leaves, of identities 7 and 8: the list of two operands that
transfer the leaf 5 into the first local, then the leaf `s` into the second. -/
def twoX (s : Nat) (reg : List Nat) : Prog I :=
  .seq (opq (.kernel (.derive 0 reg .modify) ()))
    (.frame (fun _ => ⟨.kernel (.enter [1] [(none, 0), (none, 0)]) (), rfl⟩) .trap
      (seqList [opq (.kernel (.transfer 5 7) ()), opq (.kernel (.transfer s 8) ())]))

/-- The two operands transfer the same leaf 5. -/
def cfgSame : Config I := Config.init S₀ 0 (twoX 5 [5])
/-- Twin: the operands transfer the leaves 5 and 4. -/
def cfgTwo : Config I := Config.init S₀ 0 (twoX 4 [4, 5])

/-- **Witness: two operands transfer the same place** (Spec 1 §63.3; B1.5, P23). After the entry
of the frame the context runs the list of the two operands. The transfer of the first operand
succeeds and the leaf 5 is `Moved`; the context is then at the operand 1, in front of the second
transfer, of class `reject` for every observation: the second use does not ignore the effect of
the first. The steps are attributed to the operand 0, then to the operand 1. Twin: with two
distinct source leaves both transfers succeed, and the second local receives its content. -/
theorem witness_same_place_twice :
    okFrom cfgSame 8 = true ∧
    (finFrom cfgSame 5).st.1.1.flat.I 5 = .init ∧ (finFrom cfgSame 8).st.1.1.flat.I 5 = .moved ∧
    attrib 0 1 (some 0) (trFrom (finFrom cfgSame 4) 4) = [some 0, some 0, some 0, some 1] ∧
    (finFrom cfgSame 8).Fronts 0 (.kernel (.transfer 5 8) ()) ∧
    (finFrom cfgSame 8).PendingReject 0 ∧
    okFrom cfgTwo 9 = true ∧ (finFrom cfgTwo 9).st.2 8 = some 0 ∧
    (finFrom cfgTwo 9).st.1.1.flat.I 4 = .moved := by
  have hf : (finFrom cfgSame 8).Fronts 0 (.kernel (.transfer 5 8) ()) :=
    fronts_of_front? (by rfl)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hf,
    ⟨_, hf, fun _ => .inl (.inr ?_)⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  show opStepC kAtomic.toK (.transfer 5 8) 0 (finFrom cfgSame 8).st.1.1 .reject
  exact .reject (by decide +kernel)

/-! ## A destination whose storage an operand releases (Spec 1 §67.1, §70; B1.5, P23) -/

/-- The operands of `destW`. -/
def destOps (f : Env → EReq) (hf : ∀ e, eKind (f e) = .plain) : List (Prog I) :=
  [opq (.kernel (.alloc 4 5 [(none, 0)]) ()) (x := some 0),
    .op (fun e => ⟨f e, hf e⟩) (fun _ => 0) none .trap]

/-- The write of the content 3 in a destination: the first operand allocates a storage unit and
binds its designation; the second operand is the request `f` of the designation; then the write
in the designated leaf, through the authority of the unit. -/
def destW (f : Env → EReq) (hf : ∀ e, eKind (f e) = .plain) : Prog I :=
  nary (destOps f hf) (fun e => ⟨.kernel (.write 1 [e 0]) fun _ => 3, rfl⟩) (fun _ => 0) none .trap

/-- The second operand releases the storage unit of the destination. -/
def cfgFree : Config I :=
  Config.init S₀ 0 (destW (fun e => .kernel (.free (e 0) 0) ()) fun _ => rfl)
/-- Twin: the second operand reads the owner of the unit and keeps the storage. -/
def cfgKeep : Config I :=
  Config.init S₀ 0 (destW (fun _ => .kernel (.read 0 [5]) ()) fun _ => rfl)

/-- **Witness: the storage of a computed destination is released by an operand** (Spec 1 §67.1,
§70; B1.5, P23). The first operand allocates the storage unit of leaf 7 and binds its
designation; the leaf is then a leaf of a usable place. The second operand releases the unit:
the release is a successful step, after which the place is not usable. The context then
completes the list and is in front of the write in the designated leaf, of class `reject` for
every observation. The steps are attributed to the operand 0, then to the operand 1, then the
list completes. Twin: the second operand keeps the storage, and the write succeeds. -/
theorem witness_destination_released :
    okFrom cfgFree 9 = true ∧
    ((finFrom cfgFree 3).thr 0).map (fun th => th.env 0) = some 7 ∧
    ((finFrom cfgFree 5).st.1.1.view 0).Usable 7 ∧
    ¬ ((finFrom cfgFree 6).st.1.1.view 0).Usable 7 ∧
    attrib 0 1 (some 0) (trFrom (finFrom cfgFree 1) 8) =
      [some 0, some 0, some 0, some 1, some 1, some 1, some 2, none] ∧
    opAttrib 0 1 (some 0) (trFrom (finFrom cfgFree 1) 8) = [some 0, some 1] ∧
    (finFrom cfgFree 9).Fronts 0 (.kernel (.write 1 [7]) fun _ => 3) ∧
    (finFrom cfgFree 9).PendingReject 0 ∧
    okFrom cfgKeep 10 = true ∧ (finFrom cfgKeep 10).st.2 7 = some 3 := by
  have hf : (finFrom cfgFree 9).Fronts 0 (.kernel (.write 1 [7]) fun _ => 3) :=
    fronts_of_front? (by rfl)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hf, ⟨_, hf, fun _ => .inl (.inr ?_)⟩,
    by decide +kernel, by decide +kernel⟩
  show opStepC kAtomic.toK (.write 1 [7]) 0 (finFrom cfgFree 9).st.1.1 .reject
  exact ⟨.reject, .reject (by decide +kernel), rfl⟩

/-- **The attribution of the witness is that of its program** (B1.5, P23, P24). The run of
`witness_destination_released` satisfies the premises of `attributed_run`: the context is at the
operand 0 of the list, and no created context takes its identity (`noReuse_safe`). So every step
attributed to an operand is a step of the context at that operand. -/
theorem witness_attributed :
    Attributed (destOps (fun e => .kernel (.free (e 0) 0) ()) fun _ => rfl)
      [.seq (.op (fun e => ⟨.kernel (.write 1 [e 0]) fun _ => 3, rfl⟩) (fun _ => 0) none .trap)]
      0 (some 0) (finFrom cfgFree 1) (trFrom (finFrom cfgFree 1) 8) := by
  have hrun := X.erun_of_ok (noRealFail I) R (pol := .localStop) (cfg := finFrom cfgFree 1)
    (ms := List.replicate 8 (AW.mv 0)) (by decide +kernel)
  refine attributed_run hrun (fun i hi => ?_) (noReuse_safe hrun (by decide +kernel))
  cases hi
  exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩

/-! ## A transfer of control leaves the list (B1.5, P23, P24) -/

/-- In a block: the list of an operand that derives an authority, an operand that transfers the
control to the end of the block, and an operand that writes 9 in the leaf 5. -/
def leaves : Prog I :=
  .block 7 (seqList [opq (.kernel (.derive 0 [5] .modify) ()), .xfer (.named 7),
    opq (.kernel (.write 1 [5]) fun _ => 9)])

/-- The initial configuration of `leaves`. -/
def cfgLeave : Config I := Config.init S₀ 0 leaves

/-- **Witness: an operand leaves the list** (B1.5, P23, P24). The first operand derives an
authority; the second transfers the control out of the list. The steps are attributed to the
operand 0, then to the operand 1; the step that leaves the list ends the activation, and the
next step of the context is attributed to no operand. The context finishes; the write of the
third operand has not taken place, and the authority that the first operand derived is still
there. -/
theorem witness_operand_leaves :
    okFrom cfgLeave 8 = true ∧
    attrib 0 1 (some 0) (trFrom (finFrom cfgLeave 1) 7) =
      [some 0, some 0, some 0, some 1, some 1, some 1, none] ∧
    (finFrom cfgLeave 8).Finished 0 ∧ (finFrom cfgLeave 8).st.2 5 = some 0 ∧
    (finFrom cfgLeave 1).st.1.1.A.length = 1 ∧ (finFrom cfgLeave 8).st.1.1.A.length = 2 :=
  ⟨by decide +kernel, by decide +kernel, finished_of_status (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end EW

end Ern.ControlFlow
