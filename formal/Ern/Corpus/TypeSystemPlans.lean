import Ern.Corpus.TypeSystemStage
import Ern.TypeSystem.Forms

/-!
# Type system corpus: the plans of the two contract instances (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-050 and TS-051. One stage, so one contract for each flavor of `Ern.Corpus.TypeSystemContracts`, and four source plans on it that cover together the list of TS-050:

* `lending`: a stored ordinary derivative in `Selection { target, locked }` with its passive residual, whose O3 the designation inserts; the origin is then written again, and the boolean of the same value read;
* `handing`: a resource with two phases, whose duty an O4 moves with its carrier, and whose closing write is a declared discharge;
* `counting`: a stored derivative in `View { at }`, declared independently endable, whose O12 the designation inserts; the local operations `value`, `pure`, `cas` and `rmw`, the last two on an Atomic leaf;
* `choosing`: an automatic unit of the provider, and a condition on a discriminant.

`frame_forms`: the frame is the sequence of the shapes of the forms of its types (TS-014). The verdicts are in `Ern.Corpus.TypeSystemLending`, `Ern.Corpus.TypeSystemHanding`, `Ern.Corpus.TypeSystemCounting` and `Ern.Corpus.TypeSystemChoosing`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-- The declarations of the frame: `Selection { target: *f32, locked: bool }`, without a contract of its own; `View { at: *f32 }`, whose declared invariant goes through its pointer and which is independently endable as a whole; `File { }` with its protocol of two phases; and an Atomic counter. -/
def carriers : List Decl :=
  [ { body := .struct [("target", .ptr .observe (.prim .f32)), ("locked", .prim .bool)] },
    { body := .struct [("at", .ptr .observe (.prim .f32))], covers := [.paths [[.part 0, .deref]]], endable := [[]] },
    { body := .struct [], duty := true },
    { body := .cell .atomic (.prim .u32) } ]

def carrierCtx : TypeCtx := { decls := carriers, target := ⟨64, 64, fun _ => True, fun _ => True, fun _ => True⟩ }

abbrev selection : Ty := .app 0 .nil
abbrev view : Ty := .app 1 .nil
abbrev file : Ty := .app 2 .nil
abbrev counter : Ty := .app 3 .nil

/-- The kind of each class of leaf: it is its leaf type in the contracts. -/
def kindCode : Option LeafTy → Nat
  | some (.scalar .bool) => 1
  | some (.ptr _ _) => 2
  | some (.phase _) => 3
  | some (.cell .atomic _) => 4
  | _ => 0

/-- The frame: the provider 0, the slot 1, the scalar 2, the boolean 3, `Selection` at 4 with its pointer 5 and its boolean 6, `View` at 7 with its pointer 8, a `File` at 9 with its phase 10, another one at 11 with its phase 12, and the counter 13. The kind of a leaf is its type (TS-050). -/
def stage : Stage where
  frame := [(none, 0), (none, 0), (none, 0), (none, 1), (none, 0), (some 4, 2), (some 4, 1), (none, 0), (some 7, 2), (none, 0), (some 9, 3), (none, 0), (some 11, 3), (none, 4)]
  residual := [5]
  valued := [7]
  via := [(20, 5), (21, 8)]
  units := [40]
  counters := [13]

theorem stage_sane : stage.Sane := by decide +kernel

/-- **The frame is the sequence of the shapes of the forms of its types** (TS-007, TS-014): three scalars, a boolean, the four values and the counter, each form being that of its type. -/
theorem frame_forms : ∃ fs : List Form, FormsOf carrierCtx (fun _ _ _ => True) [.prim .f32, .prim .f32, .prim .f32, .prim .bool, selection, view, file, file, counter] fs ∧ stage.frame = Func.joined 0 (fs.map (Form.shape kindCode)) := by
  have hs : ∀ p : Prim, p ≠ .void → p ≠ .never → FormOf carrierCtx (fun _ _ _ => True) (.prim p) (.leaf (.scalar p)) := fun _ h h' => .scalar h h'
  have hf := hs .f32 (by decide) (by decide)
  have hb := hs .bool (by decide) (by decide)
  have hp : FormOf carrierCtx (fun _ _ _ => True) (.ptr .observe (.prim .f32)) (.leaf (.ptr .observe (.prim .f32))) := .ptr (.prim _)
  refine ⟨[_, _, _, _, _, _, _, _, _], .cons hf (.cons hf (.cons hf (.cons hb (.cons (.struct (D := carriers[0]) rfl rfl trivial (.cons hp (.cons hb .nil))) (.cons (.struct (D := carriers[1]) rfl rfl trivial (.cons hp .nil))
    (.cons (.struct (D := carriers[2]) rfl rfl trivial .nil) (.cons (.struct (D := carriers[2]) rfl rfl trivial .nil) (.cons (.cell (D := carriers[3]) rfl rfl trivial (.prim _)) .nil)))))))), ?_⟩
  decide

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

/-- The writes that are declared as discharges: the closing one in the phase 12, and the last one in the counter, which settles what a modification may have left. -/
def settling : Head (stage.Θ m) Empty → Bool
  | .write (.var 12) (.lit (.data [0])) | .write (.var 13) (.lit (.data [31])) => true
  | _ => false

/-- The declarations and the base rules of a plan. -/
abbrev Γs (b : stage.Body m) : Decls := stage.decls m b
abbrev Gs (b : stage.Body m) : Rules := stage.rules m b (settling m)

def lending : stage.Body m := steps [put 2 5, put 6 0, one (.derive (.var 2) .observe) (some 20), one (.install (.var 20) (.var 5)), get 20 (some 34), put 2 6, get 6]

def handing : stage.Body m := steps [put 10 (δ m), one (.transfer (.var 9) (.var 11)), put 12 0]

def counting : stage.Body m := steps [put 2 5, one (.derive (.var 2) .observe) (some 21), one (.install (.var 21) (.var 8)), get 21, one (.value (0 : Nat) (.data [4])) (some 30), one (.pure TOp.half [.var 30]) (some 31),
  put 13 30, one (.cas (.var 13) .relaxed .relaxed true (.lit (.data [30])) (.lit (.data [35]))) (some 33), one (.rmw (.var 13) .relaxed () [.var 31]) (some 32), put 13 31]

def choosing : stage.Body m := steps [put 2 5, put 3 1, put 6 0, .scope (unitIn 1 1 40 oneCell) (steps [put 40 9, get 40]), get 3 (some 35), .cond (.var 35) (get 2) (get 6)]

/-- The designated plans: the O3 of the residual after its last use, the O12 of the view after its last use, and no inserted end in the two others. -/
def lendingEnds : List (Slot × List EndOp) := [(.after 17 false none, [.release (.var 20)])]
def countingEnds : List (Slot × List EndOp) := [(.after 13 false none, [.endV (.var 7)])]
def lent : stage.Body m := (lending m).insert (endsIn lendingEnds)
def counted : stage.Body m := (counting m).insert (endsIn countingEnds)
def handed : stage.Body m := (handing m).insert (endsIn [])
def chosen : stage.Body m := (choosing m).insert (endsIn [])

end Ern.Corpus.TypeSystem
