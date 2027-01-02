import Ern.Corpus.TypeSystemStage

/-!
# Type system corpus: the plans of the two contract instances (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-050 and TS-051. One stage, so one contract for each flavor of `Ern.Corpus.TypeSystemContracts`, and three source plans on it that cover together the list of TS-050:

* `lending`: a stored ordinary derivative in `Selection { target, locked }` with its passive residual, whose O3 the designation inserts; a resource with two phases, whose duty an O4 moves with its carrier and whose closing write is a declared discharge;
* `counting`: a stored derivative in `View { at }`, declared independently endable, whose O12 the designation inserts; the local operations `value`, `pure`, `cas` and `rmw`, the last two on an Atomic leaf;
* `choosing`: an automatic unit of the provider, and a condition on a discriminant.

The verdicts are in `Ern.Corpus.TypeSystemLending`, `Ern.Corpus.TypeSystemCounting` and `Ern.Corpus.TypeSystemChoosing`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-- The frame: the provider 0, the slot 1, the scalar 2, the discriminant 3, `Selection` at 4 with its pointer 5 and its boolean 6, `View` at 7, the phase of a file at 8 and at 9, and the counter 10. The kind of a leaf is its type (TS-050). The provider and the slot are two other scalar leaves. -/
def stage : Stage where
  frame := [(none, 0), (none, 0), (none, 0), (none, 1), (none, 0), (some 4, 2), (some 4, 1), (none, 2), (none, 3), (none, 3), (none, 4)]
  residual := [5]
  valued := [7]
  via := [(20, 5), (21, 7)]
  units := [40]
  counters := [10]

theorem stage_sane : stage.Sane := by decide +kernel

section plans
variable {E : Stage} {m : Bool}

/-- One operation, a write, a read, and plans in sequence. -/
abbrev one (h : Head (E.Θ m) Empty) (x : Option Nat := none) : E.Body m := .op h x .skip .skip
abbrev put (d v : Nat) : E.Body m := one (.write (.var d) (.lit (.data [v])))
abbrev get (d : Nat) (x : Option Nat := none) : E.Body m := one (.readV (.var d)) x
def steps : List (E.Body m) → E.Body m
  | [] => .skip
  | [a] => a
  | a :: l => .seq a (steps l)

end plans

variable (m : Bool)

/-- The writes that are declared as discharges: the closing one in the phase 9, and the last one in the counter, which settles what a modification may have left. -/
def settling : Head (stage.Θ m) Empty → Bool
  | .write (.var 9) (.lit (.data [0])) | .write (.var 10) (.lit (.data [31])) => true
  | _ => false

/-- The declarations and the base rules of a plan. -/
abbrev Γs (b : stage.Body m) : Decls := stage.decls m b
abbrev Gs (b : stage.Body m) : Rules := stage.rules m b (settling m)

def lending : stage.Body m := steps [put 2 5, one (.derive (.var 2) .observe) (some 20), one (.install (.var 20) (.var 5)), get 20 (some 34), put 8 (δ m), one (.transfer (.var 8) (.var 9)), put 9 0]

def counting : stage.Body m := steps [put 2 5, one (.derive (.var 2) .observe) (some 21), one (.install (.var 21) (.var 7)), get 21, one (.value (0 : Nat) (.data [4])) (some 30), one (.pure TOp.half [.var 30]) (some 31),
  put 10 30, one (.cas (.var 10) .relaxed .relaxed true (.lit (.data [30])) (.lit (.data [35]))) (some 33), one (.rmw (.var 10) .relaxed () [.var 31]) (some 32), put 10 31]

def choosing : stage.Body m := steps [put 2 5, put 3 1, put 6 0, .scope (unitIn 1 1 40 oneCell) (steps [put 40 9, get 40]), get 3 (some 35), .cond (.var 35) (get 2) (get 6)]

/-- The designated plans: the O3 of the residual after its last use, the O12 of the view after its last use, and no inserted end. -/
def lendingEnds : List (Slot × List EndOp) := [(.after 13 false none, [.release (.var 20)])]
def countingEnds : List (Slot × List EndOp) := [(.after 13 false none, [.endV (.var 7)])]
def lent : stage.Body m := (lending m).insert (endsIn lendingEnds)
def counted : stage.Body m := (counting m).insert (endsIn countingEnds)
def chosen : stage.Body m := (choosing m).insert (endsIn [])

end Ern.Corpus.TypeSystem
