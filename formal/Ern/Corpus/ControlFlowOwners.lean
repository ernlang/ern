import Ern.Corpus.ControlFlowExit
import Ern.Corpus.ControlFlowOperands
import Ern.Corpus.ControlFlowRegimes

/-!
# Control flow corpus: the owner of a unit that moves, and a unit used after its death (test module)

* `moved_owner_duty`: an O4 moves the value that owns an automatic unit (S1 §63; B3.3.1). The duty of the storage of this unit goes with its
  owner: the O13 of the unit is illegal while it is due, and the judgment refuses it (B3.7.3). The write that discharges it after the O4 is
  the only variation;
* `dead_unit_reopened`: a name that outlives an automatic unit gives a second instance to the role of its value in the next turn (B3.2.1).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-! ## The duty of the storage of a moved owner -/

/-- The place 2 owns the unit 10, whose content 40 is due. An O4 moves this owner to the place 3, then `ps` is done in the unit. The place 3
ends after the unit. -/
def handed (ps : List (Plan Θo Empty)) : Plan Θo Empty :=
  seq₁ [set₁ 2 1, .scope (cell 7 2 10) (seq₁ ([set₁ 10 40, op₁ (.transfer (.var 2) (.var 3))] ++ ps)), op₁ (.endV (.var 3))]

/-- The unit is reached through its owner, the place 2 before the O4 and the place 3 after it (B3.2.2, B3.2.3). -/
def throughOwner (p : Plan Θo Empty) : Decls :=
  entryDecl four₁ [] [] ((p.heads.zipIdx.filterMap fun h => match h.1 with
    | some (.write (.var 10) (.lit (.data [40]))) => some (h.2, [2])
    | some (.write (.var 10) _) => some (h.2, [3])
    | _ => none))

/-- The configuration of the program of `handed ps` after `n` operations and the local steps that follow them. -/
def handedAt (ps : List (Plan Θo Empty)) (n : Nat) : Config (Ctl Θo Empty) :=
  after (prog₁ (handed ps)) (prog₁ (handed ps)).init (solo (prog₁ (handed ps)) 0 60 (prog₁ (handed ps)).init (List.replicate n .none))

/-- The only obligation left is the duty at the O13 of the unit, whose kernel conditions hold in the execution. The write of the position 14
discharges it. -/
theorem moved_owner_duty :
    left₁ (throughOwner (handed [])) rules₄₀ (handed []) = some (.ok [(.close none ⟨5, [], [], true⟩ [], .duty)]) ∧
    (((handedAt [] 6).st.S.P[4]?).map (·.owner)) = some (.place 3) ∧
    ((handedAt [] 6).Q 0).bind (request (prog₁ (handed []))) = some (.core (.free 4 4)) ∧
    KPre 0 (.free 4 4 : Demand Θo) (handedAt [] 6).st ∧ ¬ Legal 0 (.free 4 4 : Demand Θo) (handedAt [] 6).st ∧
    left₁ (throughOwner (handed [set₁ 10 5])) { rules₄₀ with settles := fun i => if i = 14 then some true else none } (handed [set₁ 10 5]) =
      some (.ok []) ∧
    ((handedAt [set₁ 10 5] 7).Q 0).bind (request (prog₁ (handed [set₁ 10 5]))) = some (.core (.free 4 4)) ∧
    Legal 0 (.free 4 4 : Demand Θo) (handedAt [set₁ 10 5] 7).st := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, ?_, fun h => ?_, by decide +kernel, rfl,
    legal_of_checks rfl (by decide +kernel) (by decide +kernel)⟩
  · show FreePre _ _ _ _; decide +kernel
  · have h₂ := h.2.2 4 (by decide +kernel) (.inl (by decide +kernel))
    revert h₂; decide +kernel

/-! ## Two instances of the role of a value -/

/-- Each turn opens a unit and observes it under the name 20, which outlives it; then `ps` is done after its O13. -/
def outlived (ps : List (Plan Θ₂ WX)) : Plan Θ₂ WX := .loop (line (.scope (cell 1 1 10) (obs 10 20) :: ps))

/-- The units of one leaf have an end of their own. -/
abbrev valuedAll : Decls := { four with valued := fun _ => true }

/-- The write through 20 opens again the occurrence of the dead unit, and the pinned value is required at the head of the next turn, where the
O14 of the same site creates another instance: the role of a value has two instances. In the unit, the same operations are accepted. -/
theorem dead_unit_reopened :
    Misformed valuedAll (outlived [put 20 1, pinAt 20 50]) (.multiple (.val ⟨3, 0, true⟩)) ∧
    Admits { valuedAll with route := fun i => if i ∈ [3, 7, 10] then [.var 1] else [] } finished
      (.loop (.scope (cell 1 1 10) (line [put 10 1, pinAt 10 50, unpinAt 10 50]))) := by decide +kernel

end Ern.Corpus.ControlFlow
