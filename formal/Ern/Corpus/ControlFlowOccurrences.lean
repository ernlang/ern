import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: transfers between units (B3.5.5, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowStatic`. For each source, the frontiers of its designated plan come with
the verdict.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The source `b` is accepted, and the ends of its designated plan are those of `t`. -/
abbrev Accepts (Γ : Decls) (G : Rules) (b : Plan Θ₂ WX) (t : List (Slot × List EndOp)) : Prop :=
  Frontiers Γ b t ∧ Admits Γ G b

/-! ## HC-04 -/

/-- Four places of one leaf; the units of the places 1 and 2 have an end of their own. -/
abbrev singles' : Decls := entryDecl (leaves' 4) [1, 2]

/-- **HC-04**. The occurrence opened by an O5 on the uninitialized place 2 is open when an O4 brings that of the place 1: the
formation fails, and the judgment refuses the source for each system of contracts. The kernel permits the same requests
(`both_orders_accepted`). -/
theorem colliding_refused (G : Rules) :
    ¬ Judged singles' G (line [put 1 1, put 3 3, obs 3 20, dep 2 20, mv 1 2]) ∧
    ¬ Judged singles' G (line [put 1 1, put 3 3, obs 3 20, dep 2 20, mv 1 2, look 2]) :=
  ⟨misformed_judged (c := .collision 16) (by decide +kernel), misformed_judged (c := .collision 17) (by decide +kernel)⟩

/-- **HC-04**, variations. The dependency is attached to the source before the transfer, or to the destination after it: the
resulting unit has one end, before that of its anchor. An observation of intermediate rank ends first. -/
theorem attached_apart :
    Accepts singles' plain (line [put 1 1, put 3 3, obs 3 20, dep 1 20, mv 1 2]) [(aft 16, [o12 2, o3 20])] ∧
    Accepts singles' plain (line [put 1 1, put 3 3, obs 3 20, mv 1 2, dep 2 20]) [(aft 16, [o12 2, o3 20])] ∧
    Accepts singles' plain
      (line [put 1 1, put 3 3, obs 3 21, obs 3 20, mv 1 2, dep 2 20, ask 30, on 30 (line [look 2, look 21])])
      [(aft 33, [o3 21]), (aft 30, [o12 2, o3 20]), (.branch 28 false none, [o3 21, o12 2, o3 20])] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **HC-04**: an O10 after the O5 is a use of the open occurrence, not a new one. An explicit O12 closes the occurrence, and the
O4 is then permitted; the source has no second end. -/
theorem written_or_ended :
    Accepts singles' plain (line [put 1 1, put 3 3, obs 3 20, dep 2 20, put 2 7, look 2])
      [(aft 20, [o12 2, o3 20]), (aft 1, [o12 1])] ∧
    Accepts singles' plain (line [put 1 1, put 3 3, obs 3 20, dep 2 20, endAt 2, mv 1 2])
      [(aft 20, [o12 2]), (aft 17, [o3 20])] :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## A-1 -/

/-- The unit `U` is the place 1. It contains `L`, the place 2, whose parts are 3 and 4, and `R`, the place 5, whose parts are 6
and 7. The place 8 is another unit, whose parts are 9 and 10. The place 11 is independent. -/
abbrev boxes : UnitShape := [(none, 0), (none, 0), (some 1, 0), (some 2, 0), (some 2, 0), (some 1, 0), (some 5, 0), (some 5, 0),
  (none, 0), (some 8, 0), (some 8, 0), (none, 0)]

/-- **A-1**. An O4 from `U.L.a` to `U.R.b`, after the creation of an independent observation 20, is one demand of `U`. The
occurrence of `U` keeps the rank of its first write: on the edge that uses neither, the observation ends before `U`, and on
the other one each is used and then ends. The rest of `L`, that of `R`, and the whole of `R` when both parts are established,
stay readable; `L`, which lost a part, is not. -/
theorem moved_inside :
    Accepts (entryDecl boxes [1, 8]) (entryRules boxes)
      (line [put 11 4, put 3 1, obs 11 20, mv 3 6, ask 30, on 30 (line [look 6, look 20])])
      [(aft 25, [o3 20]), (aft 22, [o12 1]), (.branch 20 false none, [o3 20, o12 1])] ∧
    Accepts (entryDecl boxes [1, 8]) (entryRules boxes)
      (line [put 11 4, put 3 1, put 4 1, obs 11 20, mv 3 6, ask 30, on 30 (line [look 6, look 4, look 20])])
      [(aft 33, [o3 20]), (aft 30, [o12 1]), (.branch 24 false none, [o3 20, o12 1])] ∧
    Accepts (entryDecl boxes [1, 8]) (entryRules boxes)
      (line [put 11 4, put 3 1, put 7 1, obs 11 20, mv 3 6, ask 30, on 30 (line [look 5, look 20])])
      [(aft 29, [o3 20]), (aft 26, [o12 1]), (.branch 24 false none, [o3 20, o12 1])] ∧
    Rejects (entryDecl boxes [1, 8]) (entryRules boxes) (line [put 11 4, put 3 1, put 4 1, mv 3 6, look 2])
      [(.run 17, .content)] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A-1**, towards another unit. The O4 opens its occurrence, whose rank is later than that of the observation. What stays in
`U` keeps its occurrence open; when nothing stays, it closes without an end. A unit already open keeps its rank. -/
theorem moved_outside :
    Accepts (entryDecl boxes [1, 8]) (entryRules boxes)
      (line [put 11 4, put 3 1, put 4 1, obs 11 20, mv 3 9, ask 30, on 30 (line [look 9, look 4, look 20])])
      [(aft 33, [o3 20]), (aft 30, [o12 1]), (aft 26, [o12 8]), (.branch 24 false none, [o12 8, o3 20, o12 1])] ∧
    Accepts (entryDecl boxes [1, 8]) (entryRules boxes)
      (line [put 11 4, put 3 1, obs 11 20, mv 3 9, ask 30, on 30 (line [look 9, look 20])])
      [(aft 25, [o3 20]), (aft 22, [o12 8]), (.branch 20 false none, [o12 8, o3 20])] ∧
    Accepts (entryDecl boxes [1, 8]) (entryRules boxes)
      (line [put 11 4, put 10 1, put 3 1, obs 11 20, mv 3 9, ask 30, on 30 (line [look 8, look 20])])
      [(aft 29, [o3 20]), (aft 26, [o12 8]), (.branch 24 false none, [o3 20, o12 8])] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Ern.Corpus.ControlFlow
