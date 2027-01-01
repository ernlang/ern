import Ern.Corpus.ControlFlowEntirePlan
import Ern.Corpus.ControlFlowStages

/-!
# Control flow corpus: `entire` without the discharge of its duty (test module)

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

namespace Entire

/-- The unmet obligations of a source, by point of its plan. -/
def left (b : Body) : Option (Except Cause (List (SCur × Clause))) :=
  (judge (decls b) rules 3000 b).map fun r => r.map fun l => l.map fun x => (x.1.cur, x.2)

theorem refused {b : Body} {x : SCur × Clause} {l : List (SCur × Clause)} (h : left b = some (.ok (x :: l))) :
    ¬ Judged (decls b) rules b := fun hj => by
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
  rw [(judge_iff hr).2 hj] at e
  cases e

/-- The end that the designation inserts in the plan without the write. -/
def undueEnds : List (Slot × List EndOp) := [(.after 56 false none, [.release (.var 20)])]

abbrev undue : Body := (source false).insert (endsIn undueEnds)
abbrev undueRules : Rules := rules.on (decls (source false)) undue
private abbrev undueNodes : List Node := nodesOf undue (decls (source false)) undueRules 3000

private def undueFlow : Explored := value% (exploreFlow (decls (source false)) (source false).skel 3000).getD ⟨[], []⟩

private def undueEdges : List (Arc × Option (List Role)) :=
  value% (orders (decls (source false)) (source false).skel 3000 (undueFlow.steps (decls (source false)) (source false).skel)).getD []

set_option maxRecDepth 50000 in
private theorem undue_flow : exploreFlow (decls (source false)) (source false).skel 3000 = some undueFlow := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_orders :
    orders (decls (source false)) (source false).skel 3000 (undueFlow.steps (decls (source false)) (source false).skel) = some undueEdges := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_vertices : undueFlow.faults (decls (source false)) (source false).skel = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_edges :
    undueEdges.flatMap (fun t => t.1.faults (decls (source false)) (source false).skel t.2) = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_joins : undueFlow.forks = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_boundaries : ((slots (source false).skel undueEdges).filterMap fun p =>
    if placed (decls (source false)) (source false).skel undueEdges p = none then some (Cause.conditional p) else none) = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_ends : placement (decls (source false)) (source false).skel 3000 = some (.ok undueEnds) :=
  placement_stages (by decide +kernel) (by decide +kernel) undue_flow undue_orders undue_vertices undue_edges undue_joins undue_boundaries
    (by decide +kernel)

private def undueOrder : List Nat := value% orderOf undue (decls (source false)) undueRules undueNodes

/-- One stage of the computation for the plan without the write. -/
private abbrev undueStage (n : Nat) (s : Tab × List Nat) : Tab × List Nat :=
  stage undue (decls (source false)) undueRules undueNodes undueOrder n s

private abbrev undue₀ : Tab × List Nat := openingOf undue (decls (source false)) undueRules undueNodes
private def undue₁ : Tab × List Nat := value% undueStage 40 undue₀
private def undue₂ : Tab × List Nat := value% undueStage 40 undue₁
private def undue₃ : Tab × List Nat := value% undueStage 35 undue₂

set_option maxRecDepth 50000 in
private theorem undue_first : undueStage 40 undue₀ = undue₁ := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_second : undueStage 40 undue₁ = undue₂ := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_third : undueStage 35 undue₂ = undue₃ := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_rest : ((run ((undue.flow (decls (source false)) undueRules).edges undueNodes) (fun v => undueOrder.idxOf v)
    2885 undue₃.1 undue₃.2).map fun T => undue.unmet (decls (source false)) undueRules (undueNodes, T)).map
      (List.map fun x => (x.1.cur, x.2)) = some [(.run 68, .duty)] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem undue_order : orderOf undue (decls (source false)) undueRules undueNodes = undueOrder := by decide +kernel

private theorem undue_checked : ∃ l, undue.check (decls (source false)) undueRules 3000 = some l ∧
    l.map (fun x => (x.1.cur, x.2)) = [(.run 68, .duty)] := by
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 undue_rest
  refine ⟨l, check_stages (n := 40 + 40 + 35) (m := 2885) (by decide +kernel) undue_order ?_ hl, e⟩
  rw [stage, walk_add, walk_add]
  exact (congrArg (undueStage 35) ((congrArg (undueStage 40) undue_first).trans undue_second)).trans undue_third

theorem left_undue : left (source false) = some (.ok [(.run 68, .duty)]) := by
  obtain ⟨l, h, e⟩ := undue_checked
  unfold left
  rw [judge_of (designate_of undue_ends rfl) h, ← e]; rfl

/-- Without the write that discharges the duty moved by the O4, the static judgment refuses the O12 of the replacement, and
nothing else (B3.3.2, step 4; B3.7.3). -/
theorem duty_needed : left (source false) = some (.ok [(.run 68, .duty)]) ∧ ¬ Judged (decls (source false)) rules (source false) :=
  ⟨left_undue, refused left_undue⟩

end Entire

end Ern.Corpus.ControlFlow
