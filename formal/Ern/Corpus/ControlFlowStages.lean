import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Eval
import Ern.ControlFlow.Accept

/-!
# Verdicts computed in stages (test module)

A verdict that one reduction of the kernel cannot hold in memory is computed in several ones: the nodes of the plan, their
order, and the turns of the worklist from one intermediate table to the next. Each intermediate value is a literal, which the
elaborator computes and which the kernel checks (`value%`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel.Access Ern.ControlFlow

section
open Lean Elab Term Meta

deriving instance ToExpr for InitSt
deriving instance ToExpr for Reason
deriving instance ToExpr for Ern.ControlFlow.LVal
deriving instance ToExpr for Opd
deriving instance ToExpr for EndOp
deriving instance ToExpr for Way
deriving instance ToExpr for STodo
deriving instance ToExpr for Frm
deriving instance ToExpr for SCur
deriving instance ToExpr for SKont
deriving instance ToExpr for Issue
deriving instance ToExpr for Node
deriving instance ToExpr for Ref
deriving instance ToExpr for Atom
deriving instance ToExpr for Tree
deriving instance ToExpr for Facts
deriving instance ToExpr for Role
deriving instance ToExpr for SVal
deriving instance ToExpr for SAuth
deriving instance ToExpr for Sym
deriving instance ToExpr for Explored
deriving instance ToExpr for Arc
deriving instance DecidableEq for Tree
deriving instance DecidableEq for Facts
deriving instance DecidableEq for Explored
deriving instance DecidableEq for Arc

/-- The value of a closed term, as a literal. -/
elab "value% " t:term : term => do
  let e ← instantiateMVars (← elabTermAndSynthesize t none)
  let x ← mkAppM ``toExpr #[e]
  unsafe evalExpr Expr (mkConst ``Expr) x

end

/-- The table and the worklist after `n` turns of `run`. -/
def walk (D : Edges) (rk : Nat → Nat) : Nat → Tab × List Nat → Tab × List Nat
  | 0, s => s
  | _ + 1, (T, []) => (T, [])
  | n + 1, (T, v :: todo) => match T.at v with
    | none => walk D rk n (T, todo)
    | some S =>
      let r := (D.getD v []).foldl (push S) (T, [])
      walk D rk n (r.1, r.2.foldl (fun l u => queue rk u l) todo)

theorem run_walk {D : Edges} {rk : Nat → Nat} {m : Nat} : ∀ {n : Nat} {s : Tab × List Nat},
    run D rk (n + m) s.1 s.2 = run D rk m (walk D rk n s).1 (walk D rk n s).2
  | 0, s => by rw [Nat.zero_add]; rfl
  | n + 1, (T, []) => by
    show run D rk (n + 1 + m) T [] = run D rk m T []
    cases m <;> rw [run.eq_def, run.eq_def]
  | n + 1, (T, v :: todo) => by
    show run D rk (n + 1 + m) T (v :: todo) = _
    rw [Nat.add_right_comm, run, walk]
    cases T.at v with
    | none => exact run_walk (n := n) (s := (T, todo))
    | some S =>
      exact run_walk (n := n) (s := (((D.getD v []).foldl (push S) (T, [])).1,
        ((D.getD v []).foldl (push S) (T, [])).2.foldl (fun l u => queue rk u l) todo))

/-- Two stages in a row. -/
theorem walk_add {D : Edges} {rk : Nat → Nat} {m : Nat} : ∀ {n : Nat} {s : Tab × List Nat},
    walk D rk (n + m) s = walk D rk m (walk D rk n s)
  | 0, s => by rw [Nat.zero_add]; rfl
  | n + 1, (T, []) => by
    rw [Nat.add_right_comm]
    show (T, []) = walk D rk m (T, [])
    cases m <;> rfl
  | n + 1, (T, v :: todo) => by
    rw [Nat.add_right_comm, walk, walk]
    cases T.at v with
    | none => exact walk_add (n := n)
    | some S => exact walk_add (n := n)

section
variable {Θ : Contracts} {X : Type} (p : Plan Θ X) (Γ : Decls) (G : Rules)

/-- The nodes of a plan, in the order of their exploration. -/
def nodesOf (n : Nat) : List Node :=
  (explore (fun v => (((p.flow Γ G).succ v).map (·.2))) n [] [(p.flow Γ G).first]).getD []

/-- The rank of the nodes in the worklist. -/
def orderOf (R : List Node) : List Nat :=
  (dfs ((p.flow Γ G).edges R) (R.length + 1) ([], []) (R.idxOf (p.flow Γ G).first)).2

/-- The table and the worklist at the start. -/
def openingOf (R : List Node) : Tab × List Nat := ((p.flow Γ G).start R, [R.idxOf (p.flow Γ G).first])

/-- `n` turns of the worklist of a plan. -/
abbrev stage (R : List Node) (o : List Nat) (n : Nat) (s : Tab × List Nat) : Tab × List Nat :=
  walk ((p.flow Γ G).edges R) (fun v => o.idxOf v) n s

variable {p Γ G}

/-- The obligations of a plan from the stages of the computation. -/
theorem check_stages {n m : Nat} {o : List Nat} {s : Tab × List Nat} {l : List (Node × Clause)}
    (hR : (explore (fun v => (((p.flow Γ G).succ v).map (·.2))) (n + m) [] [(p.flow Γ G).first]).isSome = true)
    (ho : orderOf p Γ G (nodesOf p Γ G (n + m)) = o)
    (hs : stage p Γ G (nodesOf p Γ G (n + m)) o n (openingOf p Γ G (nodesOf p Γ G (n + m))) = s)
    (hl : (run ((p.flow Γ G).edges (nodesOf p Γ G (n + m))) (fun v => o.idxOf v) m s.1 s.2).map
      (fun T => p.unmet Γ G (nodesOf p Γ G (n + m), T)) = some l) : p.check Γ G (n + m) = some l := by
  subst ho; subst hs
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 hR
  have e : nodesOf p Γ G (n + m) = R := by unfold nodesOf; rw [hR]; rfl
  rw [e] at hl
  have hw : run ((p.flow Γ G).edges R) (fun v => (orderOf p Γ G R).idxOf v) (n + m) ((p.flow Γ G).start R)
      [R.idxOf (p.flow Γ G).first] = _ := run_walk (s := openingOf p Γ G R)
  unfold Plan.check FSys.solve
  rw [hR, Option.bind_some]
  show Option.map _ (Option.map _ (run ((p.flow Γ G).edges R) (fun v => (orderOf p Γ G R).idxOf v) (n + m) _ _)) = _
  rw [hw, Option.map_map]
  exact hl

end

/-- The placement of the ends from the stages of the computation: the absence of a call, the explored flow, its ordered edges, the absence of a cause
at its vertices, at its edges and at its boundaries, and the table. -/
theorem placement_stages {Γ : Decls} {P : Skel} {n : Nat} {F : Explored} {l : List (Arc × Option (List Role))}
    {t : List (Slot × List EndOp)} (hn : P.called = none) (hb : P.Base) (hF : exploreFlow Γ P n = some F) (hl : orders Γ P n (F.steps Γ P) = some l)
    (h₁ : F.faults Γ P = []) (h₂ : l.flatMap (fun t => t.1.faults Γ P t.2) = []) (h₃ : F.forks = [])
    (h₄ : (slots P l).filterMap (fun p => if placed Γ P l p = none then some (Cause.conditional p) else none) = [])
    (ht : table Γ P l = t) : placement Γ P n = some (.ok t) := by
  unfold placement
  simp only [hn]
  rw [ite_eq_left hb, hF, Option.bind_some, hl, Option.map_some]
  have hc : causes Γ P F l = [] := by unfold causes; rw [h₁, h₂, h₃, h₄]; rfl
  rw [hc, ht]

end Ern.Corpus.ControlFlow
