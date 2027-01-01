import Ern.Corpus.ControlFlowContrasts
import Ern.Corpus.ControlFlowDerive
import Ern.Corpus.ControlFlowJoins
import Ern.Corpus.ControlFlowStages

/-!
# Verdicts of the static judgment: common positions, owners and declared data (B3.2.1, B3.3.1, B3.5.6, B3.6.3)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-! ## Common positions of a join -/

/-- The declarations where the join of the position `j` has the common names `xs`. -/
abbrev meeting (j : Nat) (xs : List Nat) : Decls := entryDecl (leaves' 4) [] [] [] [(j, xs)]

/-- The source where the roles are used after the join. -/
abbrev crossing : Plan Θ₂ WX := line [put 1 1, put 2 1, local' [merged, useAll]]

/-- Its ends: each after the last use of its role, and all of them on the alternative without a use. -/
def crossingEnds : List (Slot × List EndOp) := [(.after 63 false none, [.release (.var 22)]),
  (.after 60 false none, [.release (.var 21)]), (.after 56 false none, [.release (.var 20)]),
  (.branch 54 false none, [.release (.var 21), .release (.var 20), .release (.var 22)])]

abbrev crossed : Plan Θ₂ WX := crossing.insert (endsIn crossingEnds)
abbrev crossedRules : Rules := plain.on (meeting 14 [20, 21, 22]) crossed

private theorem crossing_ends : placement (meeting 14 [20, 21, 22]) crossing.skel 3000 = some (.ok crossingEnds) := by
  decide +kernel

private def crossedOrder : List Nat :=
  value% orderOf crossed (meeting 14 [20, 21, 22]) crossedRules (nodesOf crossed (meeting 14 [20, 21, 22]) crossedRules 3000)

private def crossedHalf : Tab × List Nat :=
  value% stage crossed (meeting 14 [20, 21, 22]) crossedRules (nodesOf crossed (meeting 14 [20, 21, 22]) crossedRules 3000)
    crossedOrder 50 (openingOf crossed (meeting 14 [20, 21, 22]) crossedRules
      (nodesOf crossed (meeting 14 [20, 21, 22]) crossedRules 3000))

private theorem crossed_checked : crossed.check (meeting 14 [20, 21, 22]) crossedRules 3000 = some [] :=
  check_stages (n := 50) (m := 2950) (o := crossedOrder) (s := crossedHalf) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem used_common : Admits (meeting 14 [20, 21, 22]) plain (line [put 1 1, put 2 1, local' [merged, useAll]]) := by
  show Option.map _ (judge _ _ _ _) = _
  rw [judge_of (designate_of crossing_ends rfl) crossed_checked]; rfl

private theorem used_apart : Misformed four (line [put 1 1, put 2 1, local' [merged, useAll]]) (.ambiguous 63) := by
  decide +kernel

/-- **B-09**. The three roles that the two paths bring to the join are used after it under their common names. Without the common
positions, the names designate no role there. -/
theorem used_after_join :
    Admits (meeting 14 [20, 21, 22]) plain (line [put 1 1, put 2 1, local' [merged, useAll]]) ∧
    Misformed four (line [put 1 1, put 2 1, local' [merged, useAll]]) (.ambiguous 63) := ⟨used_common, used_apart⟩

/-- The unmet obligations of a plan that is given and not designated. -/
def unmetOf (Γ : Decls) (p : Plan Θ₂ WX) : Option (List (SCur × Clause)) :=
  (p.check Γ (plain.on Γ p) 3000).map fun l => l.map fun x => (x.1.cur, x.2)

private theorem renewed_ended : Admits (meeting 9 [20]) plain
    (local' [put 1 1, obs 1 20, .loop (line [look 20, rel 20, put 1 2, obs 1 21, .intro 20 (.var 21)])]) := by decide +kernel

private theorem renewed_twice :
    unmetOf (meeting 9 [20]) (local' [put 1 1, obs 1 20, .loop (line [look 20, obs 1 21, .intro 20 (.var 21)])]) =
      some [(.done, .fresh)] := by decide +kernel

private theorem renewed_placed : Admits (meeting 9 [20]) plain
    (local' [put 1 1, obs 1 20, .loop (line [look 20, obs 1 21, .intro 20 (.var 21)])]) := by decide +kernel

/-- A loop whose head has the common name 20: each turn ends the right of the preceding one and creates another. A turn that does
not end it brings to the head a second instance of the role (B3.2.1), and the designation places the end. -/
theorem renewed_right :
    Admits (meeting 9 [20]) plain
      (local' [put 1 1, obs 1 20, .loop (line [look 20, rel 20, put 1 2, obs 1 21, .intro 20 (.var 21)])]) ∧
    unmetOf (meeting 9 [20]) (local' [put 1 1, obs 1 20, .loop (line [look 20, obs 1 21, .intro 20 (.var 21)])]) =
      some [(.done, .fresh)] ∧
    Admits (meeting 9 [20]) plain
      (local' [put 1 1, obs 1 20, .loop (line [look 20, obs 1 21, .intro 20 (.var 21)])]) :=
  ⟨renewed_ended, renewed_twice, renewed_placed⟩

/-- **B-08**, with a unit that survives the turn, the place 2: a formation error, whatever the contracts are. With an explicit O12
of the unit at the end of each turn, the same source is accepted (B3.5.5, step 1). -/
theorem unit_ended_each_turn :
    (∀ G, ¬ Judged (entryDecl (leaves' 4) [2]) G (line [put 1 1, .loop (line [obs 1 20, dep 2 20, put 2 7, look 2])])) ∧
    Admits (entryDecl (leaves' 4) [2]) plain (line [put 1 1, .loop (line [obs 1 20, dep 2 20, put 2 7, look 2, endAt 2])]) :=
  ⟨fun _ => misformed_judged (c := .multiple (.aut ⟨7, 0, true⟩)) (by decide +kernel), by decide +kernel⟩

/-! ## The destination of an O4 -/

/-- The place 3 owns the unit 10, which owns the unit 11. The O4 puts the value of `s` in the unit 11, and the program stops. -/
def nestIn (s : Nat) : Plan Θ₂ WX :=
  .scope (cell 0 3 10) (.scope (cell 1 10 11) (line [put s 1, mv s 11, .trap]))

abbrev nestDecl₂ (s : Nat) : Decls :=
  entryDecl (leaves' 4) [] [] ((1, [3]) :: routes [(10, [3]), (11, [10, 3])] (nestIn s))

private theorem cyclic_refused : Rejects (nestDecl₂ 3) plain (nestIn 3) [(.run 7, .usable)] := by decide +kernel

private theorem cyclic_meets : Meets 4 (nestIn 3) (quiet 3) (.transfer 3 3 5 5) :=
  ⟨by decide, fun m => by cases m <;> decide +kernel, rfl⟩

private theorem cyclic_unusable : ¬ (transferEff ((halt 4 (nestIn 3) (quiet 3)).st.S.view 0) 3 5).Usable 5 := by decide +kernel

private theorem nested_admitted : Admits (nestDecl₂ 2) plain (nestIn 2) := by decide +kernel

private theorem nested_runs :
    ∀ m ∈ [Mach.typed, .raw], Runs (frame 4 (nestIn 2)) m (start 4 (nestIn 2)) (path 4 (nestIn 2) 200 (quiet 4)) := by
  decide +kernel

private theorem nested_tags :
    tags (hist 4 (nestIn 2) (path 4 (nestIn 2) 200 (quiet 4))) = [.alloc 4, .alloc 5, .write 2 [1], .transfer 2 5] := by
  decide +kernel

/-- An O4 to a unit that its source owns through another unit: the unit would own itself, and the destination would not be usable
(S1 §63.9). The execution of the plan reaches this request, which is a rejection. A source that owns nothing is accepted, and
its O4 is done. -/
theorem cyclic_owner :
    Rejects (nestDecl₂ 3) plain (nestIn 3) [(.run 7, .usable)] ∧
    Meets 4 (nestIn 3) (quiet 3) (.transfer 3 3 5 5) ∧
    Pending (frame 4 (nestIn 3)) wExt (halt 4 (nestIn 3) (quiet 3)) 0 .reject ∧
    Admits (nestDecl₂ 2) plain (nestIn 2) ∧
    (∀ m ∈ [Mach.typed, .raw], Runs (frame 4 (nestIn 2)) m (start 4 (nestIn 2)) (path 4 (nestIn 2) 200 (quiet 4))) ∧
    tags (hist 4 (nestIn 2) (path 4 (nestIn 2) 200 (quiet 4))) = [.alloc 4, .alloc 5, .write 2 [1], .transfer 2 5] := by
  exact ⟨cyclic_refused, cyclic_meets, reject_of cyclic_meets.2.2 fun h => cyclic_unusable h.dstUsableAfter, nested_admitted,
    nested_runs, nested_tags⟩

/-! ## Names of the parts of a unit -/

/-- A unit of two parts whose names are `x` and `y`: the second part is written, then the place of the name `r` is read. -/
def partNames (x y r : Nat) : Plan Θ₂ WX :=
  .scope { id := 0, unit := some ⟨.var 0, .var 3, [(none, 0), (some 0, 0), (some 0, 0)], [(x, 1), (y, 2)]⟩, names := [x, y] }
    (line [put y 1, look r])

abbrev partDecl (b : Plan Θ₂ WX) : Decls := entryDecl (leaves' 4) [] [] (routes [(10, [3]), (11, [3])] b)

private theorem one_name : Admits (partDecl (partNames 10 10 10)) plain (partNames 10 10 10) := by decide +kernel

private theorem first_unwritten :
    Rejects (partDecl (partNames 10 11 10)) plain (partNames 10 11 10) [(.run 5, .content)] := by decide +kernel

private theorem second_written : Admits (partDecl (partNames 10 11 11)) plain (partNames 10 11 11) := by decide +kernel

/-- For two parts with one name the last binding holds, as in the control (B2.1.3): the name designates the part written. With
two names, the read of the first part is refused, since nothing writes it. -/
theorem last_part_named :
    Admits (partDecl (partNames 10 10 10)) plain (partNames 10 10 10) ∧
    Rejects (partDecl (partNames 10 11 10)) plain (partNames 10 11 10) [(.run 5, .content)] ∧
    Admits (partDecl (partNames 10 11 11)) plain (partNames 10 11 11) := ⟨one_name, first_unwritten, second_written⟩

/-! ## Data without a declaration -/

/-- The facts of the entry, without any other declared datum. -/
def undeclared : Rules := { atomic := fun _ => false, rights := 4, entry := plain.entry }

private theorem untyped_value : Rejects four undeclared (put 1 1) [(.run 0, .type)] := by decide +kernel

private theorem unknown_pin : Rejects four undeclared (endAt 1) [(.run 0, .pin)] := by decide +kernel

private theorem declared_value : Admits four plain (put 1 1) := by decide +kernel

private theorem declared_pin : Admits four plain (endAt 1) := by decide +kernel

/-- A datum without a declaration refuses (B3.6.3): the value written belongs to no known type, and the place that ends may be
pinned. -/
theorem undeclared_refused :
    Rejects four undeclared (put 1 1) [(.run 0, .type)] ∧ Rejects four undeclared (endAt 1) [(.run 0, .pin)] ∧
    Admits four plain (put 1 1) ∧ Admits four plain (endAt 1) := ⟨untyped_value, unknown_pin, declared_value, declared_pin⟩

end Ern.Corpus.ControlFlow
