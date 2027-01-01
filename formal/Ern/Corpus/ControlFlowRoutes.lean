import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: roles, routes and the exit (B3.2, B3.5.3, B3.6.2, B5.6.1)

The conventions are those of `Ern.Corpus.ControlFlowStatic`.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Roles (B3.2.1) -/

/-- An authority that one path only creates designates no role after the join; its use in the branch is accepted. -/
theorem right_of_one_path :
    ¬ Judged four plain (line [ask 30, put 1 1, on 30 (obs 1 20), look 20]) ∧
    Admits four plain (line [ask 30, put 1 1, on 30 (line [obs 1 20, look 20])]) :=
  ⟨misformed_judged (c := .unresolved 14) (by decide +kernel), by decide +kernel⟩

/-- A loop that keeps an authority and creates another one at the same site has no judgment; an end before the backedge is
accepted. -/
theorem two_instances :
    ¬ Judged four plain (local' [put 1 1, obs 1 21, .loop (line [obs 1 20, look 21, .intro 21 (.var 20)])]) ∧
    Admits four plain (local' [put 1 1, .loop (line [obs 1 20, look 20])]) :=
  ⟨misformed_judged (c := .multiple (.aut ⟨12, 0, true⟩)) (by decide +kernel), by decide +kernel⟩

/-- A unit with an end of its own, written once, and ended and written again: the inserted O12 are legal. -/
theorem own_ends :
    Admits (entryDecl (leaves' 4) [1]) plain (put 1 5) ∧
    Admits (entryDecl (leaves' 4) [1]) plain (line [put 1 5, endAt 1, put 1 6]) := by decide +kernel

/-! ## Suspended routes (B3.2.2, B3.5.3) -/

/-- `x` observes the place 1 and is stored in the place 2, with the root 2 for its end. `c` is created by `create`; `x` is used
with the provider `via`; `after'` is the last use of `c`. -/
def suspended (create after' : Plan Θ₂ WX) : Plan Θ₂ WX :=
  line [put 1 1, obs 1 20, keep 20 2, create, obs 20 22 .observe, after']

abbrev used (via : Nat) : Decls := entryDecl (leaves' 4) [] [2] [(17, [via])]

/-- `c` covers the holder, and `x` is used through `c`: `c` ends, then `x`, in `Observe` and in `Modify`. The root is the
provider of the use in the last statement: a `Modify` derivative blocks it, and no other provider is searched (B3.6.2). -/
theorem suspended_uses :
    Frontiers (used 21) (suspended (obs 2 21) (look 21)) [(aft 20, [o3 21, o3 20]), (aft 17, [o3 22])] ∧
    Admits (used 21) plain (suspended (obs 2 21) (look 21)) ∧
    Admits (used 21) plain (suspended (der 2 21) (look 21)) ∧
    Rejects (used 2) plain (suspended (der 2 21) (look 21)) [(.run 18, .right)] := by decide +kernel

/-- `c` does not cover the holder: `x` ends at its own frontier, before `c`, with its route through the root. A provider that
does not cover the holder is refused. -/
theorem disjoint_uses :
    Frontiers (used 2) (suspended (obs 3 21) (rel 21)) [(aft 17, [o3 22, o3 20])] ∧
    Admits (used 2) plain (suspended (obs 3 21) (rel 21)) ∧
    Rejects (used 21) plain (suspended (obs 3 21) (rel 21)) [(.run 18, .right)] := by decide +kernel

/-! ## Selected actions (B5.6.1) -/

/-- An action selected on an error only, which captures an observation of `x` in its preparation, and an unconditional
one that writes `x`, registered in the two orders. The scope is left by an error or normally. -/
def bothReasons (a b : Plan Θ₂ WX) : Plan Θ₂ WX :=
  .block 7 none (.scope { id := 0, names := [20, 30] }
    (line [put 1 1, obs 1 20, a, b, ask 30, on 30 (.exit ⟨7, .error, 0⟩ none)]))

abbrev watch : Plan Θ₂ WX := later 0 (look 50) true [(50, .var 20)]

/-- The write runs first in the first order: on the error edge the observation is still required, and the write is refused.
In the other order the observation ends before the write on both edges. The first order without an error edge is accepted. -/
theorem error_edge_keeps_right :
    Rejects four plain (bothReasons watch (later 1 (put 1 2))) [(.run 25, .right), (.run 25, .exclusive)] ∧
    Admits four plain (bothReasons (later 1 (put 1 2)) watch) ∧
    Admits four plain (.scope { id := 0, names := [20] } (line [put 1 1, obs 1 20, watch, later 1 (put 1 2)])) := by
  decide +kernel

/-! ## The exit (S1 §73) -/

/-- The query of an O7 on a state whose current frame may have no caller is not guaranteed (S1 §73.1), whatever the other facts
are. No plan has an O7 on the initial frame: the test bears on the query. -/
theorem initial_frame (Γ : Decls) (P : Skel) (G : Rules) {S : AState} (h : S .caller false) :
    ∃ c ∈ exiting Γ P G, c.1 = .frame ∧ ¬ c.2.Must S :=
  ⟨_, List.mem_cons_self .., rfl, fun hm => hm h⟩

/-- The same entry without a caller, and with one. -/
theorem caller_needed :
    Rejects four { plain with entry := plain.entry.tail } (put 1 1) [(.done, .frame)] ∧ Admits four plain (put 1 1) := by
  decide +kernel

end Ern.Corpus.ControlFlow
