import Ern.ControlFlow.Channel
import Ern.ControlFlow.Reuse
import Ern.Corpus.ControlFlowDesignate

/-!
# Control flow corpus: the clauses on equal ranks, common names, open occurrences and stray contents (test module)

One refusal and one accepted twin, or the two sides of one rule, for each clause:

* `open_across_turns` (B3.5.5): a unit whose occurrence is open on a backedge stays open in the next turn. The further writes are demands of the same occurrence, no end is put at the end of a turn, and the only end is on the exit. `Turns.unit_across_turns` is the refusal: a second instance of the anchor, where one is required;
* `first_common_name` (B3.5.2): the end goes through the first name, in the declared order, that designates the role on all the incoming paths; a name that designates it on one path only is passed over;
* `equal_ranks` (B3.5.6): at one creation rank, the greatest position first; at two, the newest one;
* `stray_content` (B5.1.1): a discriminant that is none of the declared codes carries no alternative, so it is no success;
* `moved_fresh` (B2.8.3): a place whose leaves are `Moved` is logically fresh; with an `Init` leaf, or with an active authority in one of its parts, it is not.

The transfers from the condition or the progression of a loop (B2.6.1) are in `ControlFlowStructured`: `refused_targets`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Settled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow

/-- **An open occurrence goes through the turns** (B3.5.5, step 1): the unit 2, declared outside of the loop, is written and read in each turn. It has one end, on the exit of the loop; in a loop without exit it has none. -/
theorem open_across_turns :
    Frontiers (flat 3 [2]) (line [put 1 1, .block 5 none (.loop (line [put 2 7, look 2, when' (.exit ⟨5, .ordinary, 0⟩ none)]))]) [(.branch 14 true none, [o12 2])] ∧
    Frontiers (flat 3 [2]) (line [put 1 1, .loop (line [put 2 7, look 2])]) [] := by decide +kernel

/-- **The end goes through the first common name** (B3.5.2). The name 20 is declared before 21. If both designate the observation on each incoming path, the end uses 20; if 20 designates it on one path only, the end uses 21. The request, and its place, are the same. -/
theorem first_common_name :
    Frontiers (flat 3) (local' [put 1 5, .intro 20 (.var 1), obs 1 21, .cond (.var 0) (.intro 20 (.var 21)) (.intro 20 (.var 21)), look 21]) [(aft 15, [o3 20])] ∧
    Frontiers (flat 3) (local' [put 1 5, .intro 20 (.var 1), obs 1 21, .cond (.var 0) (.intro 20 (.var 21)) .skip, look 21]) [(aft 15, [o3 21])] := by decide +kernel

/-- Two units in the parts of one place. -/
abbrev parted : Decls := decl [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0)] [3, 4]

/-- **At one creation rank the greatest position ends first** (B3.5.6): one write opens the two units 3 and 4, and 4 ends first. With one write for each, the newest one ends first, whatever its position is. -/
theorem equal_ranks : Frontiers parted (put 2 5) [(aft 0, [o12 4, o12 3])] ∧ Frontiers parted (line [put 4 5, put 3 5, look 2]) [(aft 8, [o12 3, o12 4])] := by decide +kernel

/-- For two authorities that one operation gives: the one of the greatest position comes first, in the canonical order (B3.5.6). -/
theorem equal_results : ({} : Sym).later (.aut ⟨3, 1, false⟩) (.aut ⟨3, 0, false⟩) = true ∧ ({} : Sym).later (.aut ⟨3, 0, false⟩) (.aut ⟨3, 1, false⟩) = false := by decide

/-- **A content that is none of the codes carries no alternative** (B5.1.1): 5, for the codes 7 and 2. The codes carry one each. -/
theorem stray_content : (∀ x, ¬ ({ disc := 0, success := 7, failure := 2 } : Channel).Carries 5 x) ∧ ({ disc := 0, success := 7, failure := 2 } : Channel).Carries 7 .success ∧ ({ disc := 0, success := 7, failure := 2 } : Channel).Carries 2 .failure :=
  ⟨fun x => by cases x <;> decide, rfl, rfl⟩

/-- A place with two parts, whose leaves are in the states `a` and `b`, and an authority held by the second part, active or not. -/
def housing (a b : InitSt) (held : Bool) : S3 where
  F := [0]
  nF := 1
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩]
  I l := if l = 1 then a else if l = 2 then b else .uninit
  A := [⟨.modify, none, [1, 2], .frame 0, true⟩, ⟨.observe, some 0, [1], .place 2, held⟩]
  D _ := []
  dead _ := false
  pins := []

/-- **`LogicalFreshness`** (B2.8.3): no leaf is `Init`, and no active authority is held in the place or in its parts. `Moved` qualifies. -/
theorem moved_fresh : LogicalFreshness (housing .moved .uninit false) 0 ∧ ¬ LogicalFreshness (housing .init .uninit false) 0 ∧ ¬ LogicalFreshness (housing .moved .uninit true) 0 := by
  have held : ∀ {a b : InitSt} {h : Bool} (j : Nat) (y : Authority), (housing a b h).A[j]? = some y → j = 0 ∧ y = ⟨.modify, none, [1, 2], .frame 0, true⟩ ∨ j = 1 ∧ y = ⟨.observe, some 0, [1], .place 2, h⟩ := fun j y hy => by
    match j with
    | 0 => cases hy; exact .inl ⟨rfl, rfl⟩
    | 1 => cases hy; exact .inr ⟨rfl, rfl⟩
    | j + 2 => cases hy
  refine ⟨⟨fun l hl => ?_, fun j y hy ya => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have hl : l ∈ [1, 2] := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> nofun
  · rcases held j y hy with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact id
    · cases ya
  · exact h.1 1 (by decide) rfl
  · exact h.2 1 _ rfl rfl (by decide)

end Ern.Corpus.ControlFlow.Settled
