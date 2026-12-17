import Ern.ControlFlow.B6.WBase

/-!
# B6 — witnesses of the interruption of a literal with pointer fields (B6.4; B5.3, B5.5.3)

The environment of B6.4.2, `a = &mut counter`, `b = move file`, `c = try prepare()`, elaborated
with a complete sub-call of `prepare` that delivers an error: its `O6`, its body, the final `O4` of
its result (discriminant and payload), its `O7`, then the read of the discriminant by the caller.
The identities of the locals and root authorities of the `O6` are taken from the kernel.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe KOp KMode AWit)

/-- A witness without route. -/
def wt (a : SRef) (m : KMode) (fp : List SRef) : AWit SRef := ⟨a, [], m, fp⟩

/-- `counter` `0`, `file` `1`, the destination of the result of `prepare`, discriminant `2` and
payload `3`, and the environment `4` of fields `5` (`a`), `6` (`b`), `7` (`c`). -/
def preInt : List Op :=
  [.enter [] [lf, lf, lf, lf, lf, pt 4, pt 4, pt 4], .write 0 [0], .write 1 [1]]

/-- The complete sub-call of `prepare` delivering an error (B4.4, B4.6; B5.2): the caller derives
the result rights, `O6` with two locals, the callee writes the discriminant and the payload, the
two final `O4` into the destination, `O7`, and the caller reads the discriminant. -/
def prepare : List SStep :=
  [⟨.derive (.abs 2) [.abs 2] .modify, .other, [wt (.abs 2) .modify [.abs 2]]⟩,
   ⟨.derive (.abs 3) [.abs 3] .modify, .other, [wt (.abs 3) .modify [.abs 3]]⟩,
   ⟨.enter [.auth 0 0, .auth 1 0] [lf, lf], .other, []⟩,
   ⟨.write (.auth 2 0) [.place 2 0], .other, [wt (.auth 2 0) .modify [.place 2 0]]⟩,
   ⟨.write (.auth 2 1) [.place 2 1], .other, [wt (.auth 2 1) .modify [.place 2 1]]⟩,
   ⟨.transfer (.place 2 0) (.abs 2), .other,
     [wt (.auth 2 0) .modify [.place 2 0], wt (.auth 0 0) .modify [.abs 2]]⟩,
   ⟨.transfer (.place 2 1) (.abs 3), .other,
     [wt (.auth 2 1) .modify [.place 2 1], wt (.auth 1 0) .modify [.abs 3]]⟩,
   ⟨.exit, .other, []⟩,
   ⟨.read (.abs 2) [.abs 2], .other, [wt (.abs 2) .observe [.abs 2]]⟩]

/-- A nested call that consumes `file`: `O1 Modify`, `O6`, the transfer of `file` into the local
of the callee, `O7`. -/
def consume : List SStep :=
  [⟨.derive (.abs 1) [.abs 1] .modify, .other, [wt (.abs 1) .modify [.abs 1]]⟩,
   ⟨.enter [.auth 0 0] [lf], .other, []⟩,
   ⟨.transfer (.abs 1) (.place 1 0), .other,
     [wt (.auth 0 0) .modify [.abs 1], wt (.auth 1 0) .modify [.place 1 0]]⟩,
   ⟨.exit, .other, []⟩]

/-- The environment of B6.4.2. -/
def fsI : List LField := [mutF 0 5 4, moveF 1 6 4, .nested prepare]

/-- Its twin: `b` is produced by a nested call that consumed `file`. -/
def fsT : List LField := [mutF 0 5 4, .nested consume, .nested prepare]

/-- A third form: `b` is a completed nested literal that stores an observation of `file` in its
leaf. -/
def fsS : List LField := [mutF 0 5 4, .nested (elabLit6 1 0 0 [obsF 1 6 4]), .nested prepare]

/-- **The literal interrupted by the error of `prepare`** (B6.4.1, B6.4.2; B5.3, B5.5.3). The
positions of `a` and `b`, the complete sub-call, then the withdrawal of the reservations of
`file` (`6`) and of `counter` (`5`), in reverse order of acquisition: no `O4` and no `O8` of the
literal. The locals and roots of the `O6` are the identities the kernel created (places `8`, `9`,
authorities `9`, `10`). The checks pass; afterwards both sources are written. The full literal,
when `prepare` succeeds, is accepted with its `O4` and `O8`. -/
theorem interrupted_environment_withdraws_its_reservations :
    ck preInt (elabLitInt 0 0 0 fsI 2 9) [] = some (13, .done, true, true, true) ∧
    (stB preInt (elabLitInt 0 0 0 fsI 2 9)).map kopsOf = some
      [.derive 0 [0] .observe, .derive 1 [1] .observe, .derive 2 [2] .modify,
       .derive 3 [3] .modify, .enter [7, 8] [lf, lf], .write 9 [8], .write 10 [9],
       .transfer 8 2, .transfer 9 3, .exit, .read 2 [2], .release 6, .release 5] ∧
    (stB preInt (elabLitInt 0 0 0 fsI 2 9)).map
      (fun t => obs (preInt ++ opsOf t ++ [.write 0 [0], .write 1 [1]])) = some (.accepted 18) ∧
    ck preInt (elabLit6 0 0 0 fsI) [] = some (17, .done, true, true, true) := by
  and_intros <;> decide +kernel

/-- **The twin: the consumption by a completed nested call stays effective** (B6.4.2): only the
reservation of `counter` is withdrawn; afterwards `file` is not readable (moved), `counter` is
written. -/
theorem consumption_by_a_nested_call_survives_the_error :
    ck preInt (elabLitInt 0 0 0 fsT 2 9) [] = some (15, .done, true, true, true) ∧
    (stB preInt (elabLitInt 0 0 0 fsT 2 9)).map (fun t => (t.steps.getLast?.map (·.1.op))) =
      some (some (.release 5)) ∧
    (stB preInt (elabLitInt 0 0 0 fsT 2 9)).map
      (fun t => (obs (preInt ++ opsOf t ++ [.read 1 [1]]), obs (preInt ++ opsOf t ++ [.write 0 [0]]))) =
      some (.stopped 18 .reject, .accepted 19) := by
  and_intros <;> decide +kernel

/-- **A completed nested literal keeps its stored authority** (B6.4.2, B6.4.3): after the error,
the observation of `file` stored by the nested literal is still active in its leaf, so `file` is
not writable while the environment holds it (restriction by the capture, not a duty); the end of
the environment `4` lifts it. -/
theorem completed_nested_literal_keeps_its_capture :
    ck preInt (elabLitInt 0 0 0 fsS 2 9) [⟨⟨1, 0, 0⟩, 6⟩] = some (13, .done, true, true, true) ∧
    (stB preInt (elabLitInt 0 0 0 fsS 2 9)).map
      (fun t => (obs (preInt ++ opsOf t ++ [.write 1 [1]]),
        obs (preInt ++ opsOf t ++ [.endUse 4, .write 1 [1]]),
        obs (preInt ++ opsOf t ++ [.write 0 [0]]))) =
      some (.stopped 16 .reject, .accepted 18, .accepted 17) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
