import Ern.Corpus.ControlFlowDesignate

/-!
# Designated plans: joins and deferred actions (B3.2.1, B3.5.5–6, B5.6.1–2, Appendix C)

The conventions are those of `Ern.Corpus.ControlFlowDesignate`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Joins (B3.2.1, B3.5.6) -/

/-- Two paths, chosen by a scalar read at the provider, create a role `z` on the place 1, a role `x` from it and a role `y` on
the place 2, in two orders, and a join receives them under the names 20 for `x`, 21 for `y` and 22 for `z`. -/
def merged : Plan Θ₂ WX :=
  .seq (look 0 (some 50)) <| .block 5 none (.cond (.var 50)
    (line [obs 1 32, obs 32 30 .observe, obs 2 31, .intro 20 (.var 30), .intro 21 (.var 31), .intro 22 (.var 32),
      .exit ⟨5, .ordinary, 0⟩ none])
    (line [obs 2 41, obs 1 42, obs 42 40 .observe, .intro 20 (.var 40), .intro 21 (.var 41), .intro 22 (.var 42),
      .exit ⟨5, .ordinary, 1⟩ none]))

abbrev useAll : Plan Θ₂ WX := .cond (.var 50) (line [look 20, look 21, look 22]) .skip

/-- **B-09**. With the common positions 20, 21, 22 at the join, one order for both paths: `y`, whose position is the
greatest among the requests without predecessor, then `x`, then `z`, from which `x` derives. -/
theorem common_positions :
    Frontiers (flat 4 [] [] [] [(6, [20, 21, 22])]) (local' [merged, useAll])
      [(aft 55, [o3 22]), (aft 52, [o3 21]), (aft 48, [o3 20]),
        (.branch 46 false none, [o3 21, o3 20, o3 22])] := by decide +kernel

/-- **B-09**. A declared order against the derivation gives opposite precedences; without a common position the names
designate two roles. Both are formation errors. -/
theorem no_common_order :
    Misformed { flat 4 [] [] [] [(6, [20, 21, 22])] with before := [((7, 2), (7, 0))] } (local' [merged, useAll])
      (.cyclic ⟨.done, [.scope ⟨0, [], [20, 21, 22], false⟩]⟩) ∧
    Misformed (flat 4) (local' [merged, useAll]) (.ambiguous 55) := by decide +kernel

/-! ## Deferred actions (B5.6.1–2) -/

/-- An error-only read registered before an unconditional write: on the ordinary edge the observation ends before the write,
in the other order it ends on the error edge between the two bodies. -/
theorem read_and_write_deferred :
    Frontiers (flat 3) (.block 7 none (local' [put 1 1, obs 1 20, later 0 (look 20) true, later 1 (put 1 2),
        when' (.exit ⟨7, .error, 0⟩ none)]))
      [(aft 12 (some (some ⟨7, .error, 0⟩)), [o3 20]), (.branch 20 false none, [o3 20])] ∧
    Frontiers (flat 3) (.block 7 none (local' [put 1 1, obs 1 20, later 1 (put 1 2), later 0 (look 20) true,
        when' (.exit ⟨7, .error, 0⟩ none)]))
      [(aft 17 (some (some ⟨7, .error, 0⟩)), [o3 20]), (.branch 20 false none, [o3 20])] := by decide +kernel

/-- An error-only read and an unconditional action that reads, then writes. Registered in this order, the end of the error
edge is in the body of the read and that of the ordinary edge is in the action, between its read and its write. In the
other order, both are in the action, at one place of the source. -/
theorem end_inside_action :
    Frontiers (flat 3) (.block 7 none (local' [put 1 1, obs 1 20, later 1 (look 20) true,
        later 0 (.seq (look 20) (put 1 2)), when' (.exit ⟨7, .error, 0⟩ none)]))
      [(aft 18 (some none), [o3 20]), (aft 12 (some (some ⟨7, .error, 0⟩)), [o3 20])] ∧
    Frontiers (flat 3) (.block 7 none (local' [put 1 1, obs 1 20, later 0 (.seq (look 20) (put 1 2)),
        later 1 (look 20) true, when' (.exit ⟨7, .error, 0⟩ none)]))
      [(aft 13 (some none), [o3 20]), (aft 13 (some (some ⟨7, .error, 0⟩)), [o3 20])] := by decide +kernel

/-! ## The woven plans (B3.5.5, B5.6.2) -/

/-- The write that is deferred before an error-only read: its end is in the body of the read, on the error edge only. -/
theorem woven_action :
    designate (flat 3) 1000 (.block 7 none (local' [put 1 1, obs 1 20, later 0 (look 20) true, later 1 (put 1 2),
        when' (.exit ⟨7, .error, 0⟩ none)])) =
      some (.ok (.block 7 none (local' [put 1 1, obs 1 20,
        later 0 (.edge (some ⟨7, .error, 0⟩) (.seq (look 20) (finR 20)) (look 20)) true, later 1 (put 1 2),
        .cond (.var 0) (.exit ⟨7, .error, 0⟩ none) (.seq (finR 20) .skip)]))) :=
  designate_of read_and_write_deferred.1 rfl

/-- A unit whose owner is reached through a derived authority. -/
abbrev derivedOwner : ScopeDecl := { id := 9, unit := some ⟨.var 0, .var 20, [(none, 0)], [(30, 0)]⟩, names := [30] }

/-- The O13 exercises the authority of the owner (B2.1.5): it ends after this O13. -/
theorem owner_after_free :
    Frontiers (flat 4) (.seq (der 3 20) (.scope derivedOwner (put 30 1))) [(.freed 4 none none, [o3 20])] := by
  decide +kernel

/-- An end after an O13 is the first of the closing of a region around the scope. -/
theorem woven_free :
    designate (flat 4) 1000 (.seq (der 3 20) (.scope derivedOwner (put 30 1))) =
      some (.ok (.seq (der 3 20)
        (.scope { id := 9, region := true, ends := [((none, .start), o3 20)] } (.scope derivedOwner (put 30 1))))) :=
  designate_of owner_after_free rfl

/-- A CAS whose failure branch reads through an observation. -/
def casThenRead : Plan Θ₂ WX :=
  .seq (obs 1 20) (.op (.cas (.var 2) .relaxed .relaxed true (.lit (.data [3])) (.lit (.data [9]))) none (look 20) .skip)

/-- The observation ends at once on success, and after its read on failure. -/
theorem cas_two_ends :
    Frontiers (flat 4) casThenRead [(aft 5, [o3 20]), (aft 4, [o3 20])] := by decide +kernel

/-- The end on success is apart from the failure branch, which leaves the block of the operation. -/
theorem woven_cas :
    designate (flat 4) 1000 casThenRead =
      some (.ok (.seq (obs 1 20) (.block 4 none (.seq
        (.op (.cas (.var 2) .relaxed .relaxed true (.lit (.data [3])) (.lit (.data [9]))) none
          (.seq (.seq (look 20) (finR 20)) (.exit ⟨4, .ordinary, 0⟩ none)) .skip) (finR 20))))) :=
  designate_of cas_two_ends rfl

end Ern.Corpus.ControlFlow
