import Ern.ControlFlow.B6.EscapeWitnesses
import Ern.ControlFlow.B6.Integrity
import Ern.ControlFlow.B6.Duty

/-!
# B6 — witnesses of integrity, duties and errors (B6.7.1, B6.7.2, B6.8, B6.11; B5.6)

Integrity `Whole` along elaborated invocations on both issues, the two programs of B6.7.2, and
termination duties carried as plan data along elaborated plans, with T1 (`t1`) and T2 (`t2`) of
block B5 reused as they are.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe KOp KMode PStep Item Callee Env Ctx Desig Operand Impl PMode Ref
  elabCall)
open Ern.ControlFlow.B4.PW (toOp)
open Ern.ControlFlow.B5 (RetAlt Alt t1 discharges t2 Tm OTy)

/-- `Whole` after the run of `os`. -/
def wh (sch : List WField) (os : List Op) : Option Bool := (ks os).map (Whole sch)

/-- `Whole` after each prefix of an elaborated plan: the per-operation condition checked on the
instance. -/
def whAlong (sch : List WField) (pre : List Op) (p : Option (List (PStep Nat) × Ctx)) :
    Option (List Bool) :=
  p.map fun q => (List.range (q.1.length + 1)).map fun n =>
    ((ks (pre ++ (q.1.take n).map (toOp ·.op))).map (Whole sch)).getD false

/-- The body operations of an elaborated invocation (after its `O6`, before its `O7`). -/
def bodyOps (p : Option (List (PStep Nat) × Ctx)) : Option (List (KOp Nat)) :=
  p.map fun q => (q.1.filter (·.phase = .body)).map (·.op)

/-! ## D1. Integrity on the returns (B6.7.1, B6.4.3) -/

/-- A source `0`, an environment `1` of a pointer leaf `2` and a value leaf `3`, a destination `4`
(root `2`), with the `&mut x` capture `4` in the leaf `2`. -/
def envD1 : List Op := lit [.enter [] [lf, lf, pt 1, pt 1, lf], .write 0 [0], .write 1 [3]] (elabLit6 0 0 0 [fMut])

/-- Its schema: the pointer leaf `2`, `Modify` over the source, and the value leaf `3`. -/
def schD : List WField := [.ptr 2 .modify [0], .val [3]]

/-- The whole environment `1`. -/
def envDD : Desig := ⟨.abs 1, [.abs 2, .abs 3], .abs 1, []⟩

/-- A non-consuming invocation writing through the capture and the value field, returning
normally. -/
def nOk : Option (List (PStep Nat) × Ctx) :=
  call0 L0 envD1 .modify envDD [wr (.abs 4) [.abs 0], wr (.param 0) [.abs 3]]

/-- The same invocation on its error alternative: it writes through the capture, prepares its error
in its local and delivers it to `4` (B4.6, B5.2). -/
def nErr : Option (List (PStep Nat) × Ctx) :=
  inv L0 envD1 .modify envDD [] [] (some ⟨.abs 4, [.abs 4], .abs 2, []⟩) [(.modifyAccess, [])] [lf]
    [wr (.abs 4) [.abs 0], wr (.root 0) [.loc 0]] (some (.loc 0, .root 0))

/-- **Integrity on both issues, on instances** (B6.7.1, B6.4.3): `Whole` holds at the entry and
after every step of the invocation, on the normal return and on the error alternative; the body
operations belong to the class `basicOp` for which `wholePres_basic` proves the per-operation
condition in general. -/
theorem whole_on_both_issues :
    wh schD envD1 = some true ∧
    vd L0 envD1 nOk = some (.accepted 14) ∧
    whAlong schD envD1 nOk = some [true, true, true, true, true, true, true, true] ∧
    (bodyOps nOk).map (·.all fun o => basicOp (Ern.ControlFlow.B5.kop o)) = some true ∧
    vd L0 envD1 nErr = some (.accepted 16) ∧
    whAlong schD envD1 nErr = some [true, true, true, true, true, true, true, true, true, true] ∧
    (bodyOps nErr).map (·.all fun o => basicOp (Ern.ControlFlow.B5.kop o)) = some true := by
  and_intros <;> decide +kernel

/-- The environment `withdrawn` of lot C as a schema: a pointer leaf `1` observing the source. -/
def schW : List WField := [.ptr 1 .observe [0]]

/-- **The withdrawn capture fails `Whole`** (B6.5.4, B6.7.1): the kernel still accepts an
invocation whose body does not exercise the capture, the integrity check refuses the environment;
the twin establishes the capture again by a new `O1` and a new `O8` in the same leaf. -/
theorem withdrawn_capture_fails_whole :
    wh schW (withdrawn.take 4) = some true ∧ wh schW withdrawn = some false ∧
    obs (withdrawn ++ [.derive 1 [1] .observe, .enter [4] [], .exit]) = .accepted 8 ∧
    wh schW (withdrawn ++ [.derive 0 [0] .observe, .store 4 1]) = some true := by
  and_intros <;> decide +kernel

/-! ## D2. Replacement of a capture (B6.7.2) -/

/-- `old = move environment.buffer` into the local `0`, then the allocation fails: the error is
prepared in the local `1` and delivered. -/
def d2neg : Option (List (PStep Nat) × Ctx) :=
  inv L0 envD1 .modify envDD [] [] (some ⟨.abs 4, [.abs 4], .abs 2, []⟩) [(.modifyAccess, [])] [lf, lf]
    [.step ⟨.transfer (.abs 3) (.loc 0), .body, [⟨.param 0, [], .modify, [.abs 3]⟩, ⟨.root 0, [], .modify, [.loc 0]⟩]⟩,
     wr (.root 1) [.loc 1]] (some (.loc 1, .root 1))

/-- `replacement = try allocate()` first (the local `1`), then extraction into `0` and
replacement; `old` is returned. -/
def d2pos : Option (List (PStep Nat) × Ctx) :=
  inv L0 envD1 .modify envDD [] [] (some ⟨.abs 4, [.abs 4], .abs 2, []⟩) [(.modifyAccess, [])] [lf, lf]
    [wr (.root 1) [.loc 1],
     .step ⟨.transfer (.abs 3) (.loc 0), .body, [⟨.param 0, [], .modify, [.abs 3]⟩, ⟨.root 0, [], .modify, [.loc 0]⟩]⟩,
     .step ⟨.transfer (.loc 1) (.abs 3), .body, [⟨.root 1, [], .modify, [.loc 1]⟩, ⟨.param 0, [], .modify, [.abs 3]⟩]⟩]
    (some (.loc 0, .root 0))

/-- The twin on its error alternative: the allocation fails before any extraction. -/
def d2posE : Option (List (PStep Nat) × Ctx) :=
  inv L0 envD1 .modify envDD [] [] (some ⟨.abs 4, [.abs 4], .abs 2, []⟩) [(.modifyAccess, [])] [lf, lf]
    [wr (.root 1) [.loc 1]] (some (.loc 1, .root 1))

/-- The environment of `envD1` and an aggregate destination `4` of leaves `5`, `6` (root `2`). -/
def envD3 : List Op :=
  lit [.enter [] [lf, lf, pt 1, pt 1, lf, pt 4, pt 4], .write 0 [0], .write 1 [3]] (elabLit6 0 0 0 [fMut])

/-- The third form: a consuming invocation that installs the environment in its local `0` (leaves
`1`, `2`), prepares the replacement in its local `3`, moves the old buffer to its local `4`, the
replacement into the buffer, and returns the new state to `4`. -/
def d2mv : Option (List (PStep Nat) × Ctx) :=
  inv L0 envD3 .moveValue envDD [] [] (some ⟨.abs 4, [.abs 5, .abs 6], .abs 2, []⟩)
    [(.moveValue, [lf, pt 0, pt 0])] [lf, lf]
    [wr (.root 3) [.loc 3],
     .step ⟨.transfer (.loc 2) (.loc 4), .body, [⟨.root 0, [], .modify, [.loc 2]⟩, ⟨.root 4, [], .modify, [.loc 4]⟩]⟩,
     .step ⟨.transfer (.loc 3) (.loc 2), .body, [⟨.root 3, [], .modify, [.loc 3]⟩, ⟨.root 0, [], .modify, [.loc 2]⟩]⟩]
    (some (.loc 0, .root 0))

/-- **The two programs of B6.7.2** (B6.7.2; B4.6; B5.2). Extraction then failed allocation: the
kernel accepts the error alternative, `Whole` fails from the extraction to the return; the extracted
buffer is in the callee local `5`, which ends at `O7` (a value without duty in this instance, so no
abandoned duty is involved). The twin keeps `Whole` on both alternatives; it fails only between the
extraction and the replacement, inside the body. The consuming third form returns the new state
to `4`, where it is whole. -/
theorem replacement_of_a_capture :
    vd L0 envD1 d2neg = some (.accepted 16) ∧
    whAlong schD envD1 d2neg = some [true, true, true, true, true, true, false, false, false, false] ∧
    vd L0 envD1 d2pos = some (.accepted 17) ∧
    whAlong schD envD1 d2pos = some [true, true, true, true, true, true, true, false, true, true, true] ∧
    vd L0 envD1 d2posE = some (.accepted 15) ∧
    whAlong schD envD1 d2posE = some [true, true, true, true, true, true, true, true, true] ∧
    vd L0 envD3 d2mv = some (.accepted 18) ∧ wh [.ptr 5 .modify [0], .val [6]] (cat envD3 d2mv) = some true := by
  and_intros <;> decide +kernel

/-! ## D3, D6. Terminator of a closure with a duty; residual resource (B6.8.1–B6.8.3; B5.6.4) -/

/-- A file `0`, an environment `1` of leaf `2` and a destination `3` (root `2`); the closure
`closure [move file]`: the file moves into the leaf `2`. -/
def envF : List Op := lit [.enter [] [lf, lf, pt 1, lf], .write 0 [0]] (elabLit6 0 0 0 [moveF 0 2 1])

/-- The terminator on its normal alternative: the consuming invocation installs the environment in
its receiver local `4` (leaf `5`) and closes the file (the discharge of duty `1`). -/
def tN : Option (List (PStep Nat) × Ctx) := mv L0 envF envD none [] [rd (.root 0) [.loc 1]] none

/-- The terminator on its error alternative: the residual file moves into the result local `6`,
delivered to `3` by a real `O4`. -/
def tE : Option (List (PStep Nat) × Ctx) :=
  mv L0 envF envD (some ⟨.abs 3, [.abs 3], .abs 2, []⟩) [lf]
    [.step ⟨.transfer (.loc 1) (.loc 2), .body, [⟨.root 0, [], .modify, [.loc 1]⟩, ⟨.root 2, [], .modify, [.loc 2]⟩]⟩]
    (some (.loc 2, .root 2))

/-- The place correspondence of the transfers of these plans (S1 §63.2): the environment `1` and
its leaf `2` to the receiver local `4` and its leaf `5`; a leaf to a leaf otherwise. -/
def corrF : KOp Nat → List (Nat × Nat)
  | .transfer 1 4 => [(1, 4), (2, 5)]
  | .transfer s d => [(s, d)]
  | _ => []

/-- The events of an elaborated plan with the correspondence `corrF`, and the events `ins` inserted
before its `O7`. -/
def evsOf (p : Option (List (PStep Nat) × Ctx)) (ins : List DEv) : List DEv :=
  match p with
  | some q => (q.1.dropLast.map fun s => .op s.op (corrF s.op)) ++ ins ++
      (q.1.getLast?.map fun s => DEv.op s.op (corrF s.op)).toList
  | none => []

/-- The construction of the closure: the file and its duty `1` move into the leaf `2`. -/
def buildF : List DEv := (((stB [.enter [] [lf, lf, pt 1, lf], .write 0 [0]] (elabLit6 0 0 0 [moveF 0 2 1])).map
  kopsOf).getD []).map fun o => .op o (corrF o)

/-- The receiver places of the terminator: the local `4` and its leaf `5`. -/
def recvF : List Nat := [4, 5]

/-- **The terminator satisfies T1, with alternatives computed from the elaborated plans** (B6.8.1–
B6.8.3; B5.6.4): the duty `1` of the file follows the `O4` into the environment, then into the
receiver local; on the normal alternative it is discharged, on the error alternative it travels in
the charge delivered to `3` by a real `O4` (the destination is then read); the consumed receiver
keeps none. An alternative that returns without discharge leaves the duty on the receiver and fails
T1. Each duty is attributed once. A list without returning alternative witnesses no discharge. -/
theorem terminator_satisfies_t1 :
    dutyRun [(1, 0)] buildF = [(1, 2)] ∧
    vd L0 envF tN = some (.accepted 13) ∧ vd L0 envF tE = some (.accepted 15) ∧
    observe kB L0 (cat envF tE ++ [.read 2 [3]]) = .accepted 16 ∧
    retAlt [(1, 2)] (evsOf tN [.discharge 1]) recvF [] = ⟨[], [], [1]⟩ ∧
    retAlt [(1, 2)] (evsOf tE []) recvF [3] = ⟨[], [1], []⟩ ∧
    t1 [1] [.ret (retAlt [(1, 2)] (evsOf tN [.discharge 1]) recvF []),
      .ret (retAlt [(1, 2)] (evsOf tE []) recvF [3])] = true ∧
    retAlt [(1, 2)] (evsOf tN []) recvF [] = ⟨[1], [], []⟩ ∧
    t1 [1] [.ret (retAlt [(1, 2)] (evsOf tN []) recvF [])] = false ∧
    single (retAlt [(1, 2)] (evsOf tN [.discharge 1]) recvF []) 1 = true ∧
    single (retAlt [(1, 2)] (evsOf tE []) recvF [3]) 1 = true ∧
    t1 [1] [] = true ∧ t1 [1] [.noReturn] = true ∧ discharges .noReturn 1 = false := by
  and_intros <;> decide +kernel

/-- A terminator offered by an interface: consuming or not, with its returning alternatives. -/
structure Term where
  consuming : Bool
  alts : List Alt

/-- **Termination admissible for a closure with a duty** (B6.8.2; B5.6.4): some offered invocation
is consuming and satisfies T1 for the duties carried by the captures of value. -/
def termOK (duties : List Nat) (iface : List Term) : Bool :=
  duties.isEmpty || iface.any fun t => t.consuming && t1 duties t.alts

/-- **An interface of non-consuming invocations only does not terminate a closure with a duty**
(B6.8.2): refused; the twin offers the consuming terminator above. A transfer of the whole closure
moves the duty without discharging it. -/
theorem only_nonconsuming_interface_does_not_terminate :
    termOK [1] [⟨false, [.ret ⟨[], [], [1]⟩]⟩] = false ∧
    termOK [1] [⟨false, [.ret ⟨[], [], [1]⟩]⟩, ⟨true, [.ret ⟨[], [], [1]⟩, .ret ⟨[], [1], []⟩]⟩] = true ∧
    termOK [] [] = true ∧
    dutyRun [(1, 2)] [.op (.transfer 1 4) (corrF (.transfer 1 4))] = [(1, 5)] ∧
    dischargedBy [.op (.transfer 1 4) (corrF (.transfer 1 4))] = [] := by
  and_intros <;> decide +kernel

/-! ## D4. A closure never invoked (B6.8.4) -/

/-- The places that end with the frame of `envF`. -/
def dyingF : List Nat := [0, 1, 2, 3]

/-- **The five rows of B6.8.4, at the level of duties** (B6.8.4): abandoned at the end of the scope,
refused while the kernel accepts the `O7`; ended by the terminator, admitted; moved to a new
responsible place outside the scope (`9`), the duty follows the `O4`, admitted; the resource kept
outside and captured by access, with its own termination, admitted; a passive end without duty,
admitted. The named state with an explicit terminator is the terminating row under its contract. -/
theorem never_invoked_closure_rows :
    noAbandon [(1, 2)] [] dyingF = false ∧ obs (envF ++ [.exit]) = .accepted 7 ∧
    noAbandon [(1, 2)] (evsOf tN [.discharge 1]) (dyingF ++ recvF) = true ∧
    noAbandon [(1, 2)] [.op (.transfer 1 9) [(1, 9), (2, 10)]] dyingF = true ∧
    noAbandon [(1, 0)] [.discharge 1] dyingF = true ∧
    noAbandon [] [] dyingF = true := by
  and_intros <;> decide +kernel

/-! ## D5. Deferred actions (B6.11; B5.6) -/

/-- **`errdefer close(file)`, then `closure [move file]`, then an error return** (B6.11.3; B5.6.1).
The selected action designates the moved file `0`. Its acquisition stops first: the `O1 Modify`
`4` of the move position is still active over the moved place (the literal plan has no `O3` after
its `O4`, as in B5.4.1). With that authority ended, the acquisition alone is accepted (it does not
read the `Moved` content) and the read stops. Twin: the file kept outside, captured by access,
the incompatible access ended before the close. A closure with a recoverable result called as the
direct action of `defer` is refused by T2; bound inside the action block it is admitted. -/
theorem deferred_close_of_a_moved_file :
    (ks envF).map (fun s => s.I 0) = some .moved ∧
    au envF 4 = some ⟨.modify, some 0, [0], .frame 1, true⟩ ∧
    obs (envF ++ [.derive 0 [0] .modify]) = .stopped 6 .reject ∧
    obs (envF ++ [.release 4, .derive 0 [0] .modify]) = .accepted 8 ∧
    obs (envF ++ [.release 4, .derive 0 [0] .modify, .read 5 [0]]) = .stopped 8 .reject ∧
    obs [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 2 1, .release 2,
      .derive 0 [0] .modify, .write 3 [0]] = .accepted 7 ∧
    t2 false (.defer (.call [] (.recov .plain))) = false ∧
    t2 false (.defer (.block [.bind (.call [] (.recov .plain))] none)) = true := by
  and_intros <;> decide +kernel

/-! ## D6. Residual resource in an error charge (B6.8.3; B5.2.2) -/

/-- **A result carrying a duty must declare it; an error depending on a destroyed buffer is
refused** (B6.8.3; B5.2.2; S1 §63.6, §63.7): the charge of `tE` carries the duty `1`, refused by an
interface whose error charge declares no duty, admitted by its declared twin. An error whose
capture observes a callee buffer stops at its delivery (row 1 of C1), against an autonomous
diagnostic copied into the charge. The consumed closure is not reused (lot B). -/
theorem residual_resource_in_the_error_charge :
    ((retAlt [(1, 2)] (evsOf tE []) recvF [3]).inCharge.all ([] : List Nat).contains) = false ∧
    ((retAlt [(1, 2)] (evsOf tE []) recvF [3]).inCharge.all [1].contains) = true ∧
    vd L0 preM f1 = some (.stopped 7 .reject) ∧ vd L0 preM f4 = some (.accepted 9) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
