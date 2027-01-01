import Ern.ControlFlow.AlphaVerdict
import Ern.Corpus.ControlFlowStatic

/-!
# Two names of one authority, before and after a renaming (B3.5.6, B3.6.6; P26)

The renaming exchanges the names 20 and 21, so that it does not keep their numeric order.

* `first_mentioned`: the inserted end goes through the name that the source mentions first, and the renamed source gets the renamed end;
* `renamed_verdict`: both sources are accepted, and without the first write both have the same unmet obligation;
* `renamed_error`: a formation error stays the same one.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The exchange of the names 20 and 21, with other sites and scopes. -/
def swapNames : Alpha where
  name x := if x = 20 then 21 else if x = 21 then 20 else x
  site := (· + 1)
  scope := (· + 1)
  name_inj {x y} h := by split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  site_inj h := by omega
  scope_inj h := by omega

/-- The observation 21 of the place 1 gets the second name 20. -/
abbrev renamable (ps : List (Plan Θ₂ WX)) : Plan Θ₂ WX := local' (ps ++ [obs 1 21, .intro 20 (.var 21), look 20])

/-- The end goes through 21, which the source mentions first, and not through the smaller number 20. After the renaming it goes through 20. -/
theorem first_mentioned :
    placement (flat 3) (renamable [put 1 1]).skel 1000 = some (.ok [(aft 11, [o3 21])]) ∧
    placement ((flat 3).ren swapNames) ((renamable [put 1 1]).ren swapNames).skel 1000 = some (.ok [(aft 11, [o3 20])]) := by
  constructor <;> decide +kernel

/-- Both sources are accepted; without the write, the read of the uninitialized place is refused in both, at the same position. -/
theorem renamed_verdict :
    verdict four plain (renamable [put 1 1]) = some (.ok []) ∧
    verdict (four.ren swapNames) (plain.ren swapNames) ((renamable [put 1 1]).ren swapNames) = some (.ok []) ∧
    verdict four plain (renamable []) = some (.ok [(.run 8, .content)]) ∧
    verdict (four.ren swapNames) (plain.ren swapNames) ((renamable []).ren swapNames) = some (.ok [(.run 8, .content)]) := by
  decide +kernel

/-- A formation error of the source is that of the renamed source (B3.5.7): two instances of the role of one site. -/
theorem renamed_error :
    let b := local' [obs 1 21, .loop (line [obs 1 20, look 21, .intro 21 (.var 20)])]
    Misformed (flat 3) b (.multiple (.aut ⟨8, 0, true⟩)) ∧
    Misformed ((flat 3).ren swapNames) (b.ren swapNames) (.multiple (.aut ⟨8, 0, true⟩)) := by decide +kernel

end Ern.Corpus.ControlFlow
