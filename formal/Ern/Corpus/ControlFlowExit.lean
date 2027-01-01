import Ern.ControlFlow.Exit
import Ern.Corpus.ControlFlowScope

/-!
# Control flow corpus: exits and closing of units (test module)

Witnesses of B2.6 and B2.8.1–2 (`specs/ERN_Control_Flow_Specification_v0.1.md`), with their positive twins.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The declaration `id` of a scope or region with a unit of one leaf, owned by the place `own` and named
`x`. -/
def cell (id own x : Nat) (region : Bool := false) (ends : List ((Option Way × Pos) × EndOp) := []) :
    ScopeDecl :=
  { id := id, region := region, unit := some ⟨.var 0, .var own, [(none, 0)], [(x, 0)]⟩,
    names := [x], ends := ends }

/-! ## The path of a transfer (B2.6.1, B2.8.1) -/

/-- A transfer that leaves two nested scopes and a region, with the payload 5. -/
def leaves : Plan Θ₂ WX :=
  .block 9 (some 30) <| .scope (cell 0 1 10) <| .scope (cell 1 2 11) <| .scope (cell 2 3 12 true) <|
    .seq (put 12 7) (.exit 9 (some (.lit (.data [5]))))

/-- Observations of operations that have none. -/
abbrev quiet (n : Nat) : List Obs := List.replicate n .none

/-- The complete schedule from the start of `p`, whose operations have no observation. -/
abbrev whole (k : Nat) (p : Plan Θ₂ WX) (n : Nat) : List (Nat × Obs) := path k p 80 (quiet n)

/-- The schedules that end at the departure, after the last removal, and after the landing. -/
def leavesTo (n : Nat) : List (Nat × Obs) := path 4 leaves n (quiet 9)

/-- The rest of a schedule from the departure. -/
def leavesOn : List (Nat × Obs) :=
  solo (frame 4 leaves) 0 40 (reached 4 leaves (leavesTo 11)) (quiet 5)

/-- The value of a name in the control of the context 0. -/
def valueOf (σ : Config (Ctl Θ₂ WX)) (x : Nat) : Option LVal := (σ.Q 0).bind (·.env x)

/-- The two scopes and the region are closed from the innermost one, each by the O13 of its own unit then its
removal, before the resumption at the target, which receives the payload (B2.6.1–2, B2.8.1). -/
theorem leaves_order :
    leaves.Formed [] false ∧ (∀ m, Runs (frame 4 leaves) m (start 4 leaves) (leavesTo 60)) ∧
    events (hist 4 leaves (leavesTo 60)) = [.enter 0 0, .create 0 4, .enter 1 1, .create 1 5, .enter 2 2,
      .create 2 6, .close 2, .free 2 6, .retire 2, .close 1, .free 1 5, .retire 1, .close 0, .free 0 4,
      .retire 0] ∧
    tags (hist 4 leaves (leavesTo 60)) = [.alloc 4, .alloc 5, .alloc 6, .write 6 [7], .free 6, .free 5,
      .free 4, .exit] ∧
    valueOf (reached 4 leaves (leavesTo 60)) 30 = some (.data [5]) := by
  refine ⟨by decide, fun m => ?_, by decide, by decide, rfl⟩
  cases m <;> decide

/-- Every activation of the suffix has been removed, and the transfer has not landed: the target is still to
reach, and its name has no payload (B2.8.1; B5.6.3; `OnPath.not_landed`). The next step lands. -/
theorem exhausted_not_landed :
    (∀ m, Runs (frame 4 leaves) m (start 4 leaves) (leavesTo 21)) ∧
    events (hist 4 leaves (leavesTo 20)) = events (hist 4 leaves (leavesTo 60)) ∧
    (∃ q, (reached 4 leaves (leavesTo 20)).Q 0 = some q ∧ q.live = [] ∧ q.cur = .leave 9 ∧
      q.kont = [.block 9 (some 30)]) ∧
    valueOf (reached 4 leaves (leavesTo 20)) 30 = none ∧
    valueOf (reached 4 leaves (leavesTo 21)) 30 = some (.data [5]) := by
  exact ⟨fun m => by cases m <;> decide, by decide, ⟨_, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The general theorem applies to this path with its premises proved: the start is reached by the machine
from the initial configuration, and the transfer departs after eleven steps. -/
theorem leaves_path (m : Mach) : ∃ q J K, (reached 4 leaves (leavesTo 11)).Q 0 = some q ∧ q.kont = J ++ K ∧
    Suffix (some 9) J K ∧ (ids J).Nodup := by
  obtain ⟨hl, -⟩ := start_inv 4 (by decide) leaves m
  have hs : Runs (frame 4 leaves) m (start 4 leaves) (leavesTo 11) := by cases m <;> decide
  have hs' : Runs (frame 4 leaves) m (reached 4 leaves (leavesTo 11)) leavesOn := by cases m <;> decide
  obtain ⟨J, K, h₁, h₂, h₃, -⟩ := exit_path (wExt_lawful m) (runs_run hs) hl
    (frame_start leaves m 4 (by decide)).2 (starts trivial rfl rfl (by decide)) rfl rfl (runs_run hs')
  exact ⟨_, J, K, rfl, h₁, h₂, h₃⟩

/-- A transfer that leaves the scope 0 before the entry of its nested scope 2, if `b`. -/
def partly (b : Bool) : Plan Θ₂ WX :=
  .block 9 none <| .scope (cell 0 1 10) <|
    .seq (.scope (cell 1 2 11 true) (if b then .exit 9 none else .skip)) (.scope (cell 2 3 12) .skip)

/-- A partial entry: only the units that have been created are closed; the scope 2, declared in the same body
and not entered, has no activation, no O14 and no O13. In the twin it is entered, and closed (B2.8.1). -/
theorem partial_entry :
    (∀ b ∈ [true, false], ∀ m, (partly b).Formed [] false ∧
      Runs (frame 4 (partly b)) m (start 4 (partly b)) (whole 4 (partly b) (if b then 6 else 8))) ∧
    events (hist 4 (partly true) (whole 4 (partly true) 6)) = [.enter 0 0,
      .create 0 4, .enter 1 1, .create 1 5, .close 1, .free 1 5, .retire 1, .close 0, .free 0 4, .retire 0] ∧
    events (hist 4 (partly false) (whole 4 (partly false) 8)) = [.enter 0 0,
      .create 0 4, .enter 1 1, .create 1 5, .close 1, .free 1 5, .retire 1, .enter 2 2, .create 2 6,
      .close 2, .free 2 6, .retire 2, .close 0, .free 0 4, .retire 0] := by
  refine ⟨fun b _ m => ?_, by decide, by decide⟩
  cases b <;> cases m <;> decide

/-- The payload 1 is pending while the deferred action runs an inner block that returns 2 (B2.6.2, B2.7.3). -/
def pending : Plan Θ₂ WX :=
  .block 9 (some 30) <| .scope { id := 0 } <|
    .seq (.register { site := 0, region := { id := 1 } }
      (.seq (.block 8 (some 31) (.exit 8 (some (.lit (.data [2]))))) (put 1 6)))
      (.exit 9 (some (.lit (.data [1]))))

/-- The target of the outer transfer receives its payload 1, the one of the inner block receives 2: the
transfers inside the action do not replace the pending payload (B2.6.2). -/
theorem payload_kept :
    pending.Formed [] false ∧ (∀ m, Runs (frame 2 pending) m (start 2 pending)
      (whole 2 pending 3)) ∧
    events (hist 2 pending (whole 2 pending 3)) = [.enter 0 0, .enroll 0 0,
      .close 0, .start 0 0, .enter 1 1, .close 1, .retire 1, .finish 0 0, .retire 0] ∧
    valueOf (reached 2 pending (whole 2 pending 3)) 30 = some (.data [1]) ∧
    valueOf (reached 2 pending (whole 2 pending 3)) 31 = some (.data [2]) := by
  refine ⟨by decide, fun m => ?_, by decide, rfl, rfl⟩
  cases m <;> decide

/-! ## The closing of a unit (B2.1.5, B2.8.1–2) -/

/-- The configuration at the first request that is not performed. -/
abbrev stuck (k : Nat) (p : Plan Θ₂ WX) (n : Nat) : Config (Ctl Θ₂ WX) :=
  reached k p (whole k p n)

/-- A scope whose body does nothing. -/
def untouched : Plan Θ₂ WX := .scope (cell 0 1 10) .skip

/-- The unit has never been initialized: its O13 is issued all the same (B2.1.5; B2.8.1, step 4). -/
theorem uninit_freed :
    (∀ m, Runs (frame 2 untouched) m (start 2 untouched) (whole 2 untouched 4)) ∧
    tags (hist 2 untouched (whole 2 untouched 4)) = [.alloc 2, .free 2, .exit] ∧
    Heads (frame 2 untouched) (stuck 2 untouched 1) (.free 2 2) ∧
    (stuck 2 untouched 1).st.S.I 2 = .uninit := by
  refine ⟨fun m => by cases m <;> decide, by decide, by unfold Heads; rfl, by decide⟩

/-- A body that derives an `Observe` right on its unit, held by the frame under the name 40, with the ends
that the plan designates before the O13. -/
def observed (ends : List ((Option Way × Pos) × EndOp)) : Plan Θ₂ WX :=
  .scope (cell 0 1 10 false ends) <| .seq (put 10 7) (act (.derive (.var 10) .observe) (some 40))

/-- The end that releases this authority just before the O13. -/
def releaseIt : List ((Option Way × Pos) × EndOp) := [((none, .free), .release (.var 40))]

/-- The derived authority suspends `Modify` on the whole unit: its due O13 is illegal, at the first condition
of S1 §70.3, the exercisable right; it is rejected and pending, and the unit is still active and due
(B2.1.5; B2.8.1). Nothing is added to repair it. In the twin, the plan designates an O3 before the O13, and
the closing succeeds. -/
theorem derived_blocks_free :
    (∀ m, Runs (frame 2 (observed [])) m (start 2 (observed [])) (whole 2 (observed []) 3)) ∧
    Heads (frame 2 (observed [])) (stuck 2 (observed []) 3) (.free 2 2) ∧
    OwnedRoot ((stuck 2 (observed []) 3).st.S.view 0) 2 ∧
    ¬ HasRight ((stuck 2 (observed []) 3).st.S.view 0) .modify 2 ∧
    Pending (frame 2 (observed [])) wExt (stuck 2 (observed []) 3) 0 .reject ∧
    (stuck 2 (observed []) 3).st.S.dead 2 = false ∧
    events (hist 2 (observed []) (whole 2 (observed []) 3)) = [.enter 0 0, .create 0 2, .close 0] ∧
    (∀ m, Runs (frame 2 (observed releaseIt)) m (start 2 (observed releaseIt))
      (whole 2 (observed releaseIt) 7)) ∧
    tags (hist 2 (observed releaseIt) (whole 2 (observed releaseIt) 7)) =
      [.alloc 2, .write 2 [7], .derive 2, .release 3, .free 2, .exit] := by
  have hn : ¬ HasRight ((stuck 2 (observed []) 3).st.S.view 0) .modify 2 := by decide
  have hh : Heads (frame 2 (observed [])) (stuck 2 (observed []) 3) (.free 2 2) := by unfold Heads; rfl
  exact ⟨fun m => by cases m <;> decide, hh, by decide, hn, reject_of hh fun h => hn h.right, by decide,
    by decide, fun m => by cases m <;> decide, by decide⟩

/-- A body that ends its owner place by O12, if `b`. The names 0 and 1 are those of the internal places of
the frame, which no source binding designates (B2.1.4). -/
def ownerEnd (b : Bool) : Plan Θ₂ WX :=
  .scope (cell 0 1 10) <| if b then act (.endV (.var 1)) else .skip

/-- At the inherited level, an O12 on the owner place ends the unit with it, without any O13 (S1 §69): the
unit is dead and still due, and its O13 is illegal at the exercisable right (S1 §70.3), the first condition that
fails, since no right is exercisable on a dead place. No O12 replaces an O13 (B2.1.5). The twin without this O12 closes the unit. -/
theorem owner_end_blocks_free :
    (∀ m, Runs (frame 2 (ownerEnd true)) m (start 2 (ownerEnd true)) (whole 2 (ownerEnd true) 2)) ∧
    tags (hist 2 (ownerEnd true) (whole 2 (ownerEnd true) 2)) = [.alloc 2, .endV 1] ∧
    (stuck 2 (ownerEnd true) 2).st.S.dead 2 = true ∧
    Heads (frame 2 (ownerEnd true)) (stuck 2 (ownerEnd true) 2) (.free 2 2) ∧
    OwnedRoot ((stuck 2 (ownerEnd true) 2).st.S.view 0) 2 ∧
    ¬ HasRight ((stuck 2 (ownerEnd true) 2).st.S.view 0) .modify 2 ∧
    Pending (frame 2 (ownerEnd true)) wExt (stuck 2 (ownerEnd true) 2) 0 .reject ∧
    events (hist 2 (ownerEnd true) (whole 2 (ownerEnd true) 2)) = [.enter 0 0, .create 0 2, .close 0] ∧
    (∀ m, Runs (frame 2 (ownerEnd false)) m (start 2 (ownerEnd false)) (whole 2 (ownerEnd false) 4)) ∧
    tags (hist 2 (ownerEnd false) (whole 2 (ownerEnd false) 4)) = [.alloc 2, .free 2, .exit] := by
  have hn : ¬ HasRight ((stuck 2 (ownerEnd true) 2).st.S.view 0) .modify 2 := by decide
  have hh : Heads (frame 2 (ownerEnd true)) (stuck 2 (ownerEnd true) 2) (.free 2 2) := by unfold Heads; rfl
  exact ⟨fun m => by cases m <;> decide, by decide, by decide, hh, by decide, hn,
    reject_of hh fun h => hn h.right, by decide, fun m => by cases m <;> decide, by decide⟩

end Ern.Corpus.ControlFlow
