import Ern.Corpus.ControlFlowDefer
import Ern.Corpus.ControlFlowStatic

/-!
# Verdicts of the static judgment: the obligation of an O16 and the values that an action captures (B2.7.1, B3.6.3)

* `unpin_by_component`: an O16 designates the obligation of an O15 by the name that holds it (S1 §75). A component of this name is no
  value, so the request is never formed; the judgment refuses it;
* `captured_through_region`: a registration in an evaluation region belongs to the enclosing lexical activation (B2.2.2, B2.7.1). The
  values that it captures outlive the region; a name of the region that it does not capture does not.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-- The external obligations are ended (S1 §75). -/
abbrev finished : Rules := { plain with ended := fun _ => true }

theorem unpin_by_component :
    Rejects four finished (line [put 1 1, pinAt 1 50, act (.unpin (.var 1) (.nth 50 0)), endAt 1])
      [(.done, .pin), (.run 12, .pin), (.run 9, .pin)] ∧
    (∀ (env : Env) (o : Nat), env 50 = some (.data [o]) → (Head.unpin (.var 1) (.nth 50 0) : Head Θ₂ WX).request env = none) ∧
    Admits four finished (line [put 1 1, pinAt 1 50, unpinAt 1 50, endAt 1]) :=
  ⟨by decide +kernel, fun env o h => by simp only [Head.request, Opd.eval, h]; cases env 1 <;> simp, by decide +kernel⟩

/-- An action that reads the place of the name `d`, registered in a region that gives the name 32 to the place 1. -/
def fromRegion (prep : List (Nat × Opd)) (d : Nat) : Plan Θ₂ WX := .scope { id := 7 } (line [put 1 1,
  .scope { id := 8, region := true, names := [32] } (line [.intro 32 (.var 1), later 0 (look d) false prep])])

theorem captured_through_region :
    Admits four plain (fromRegion [(31, .var 32)] 31) ∧
    Misformed four (fromRegion [] 32) (.unresolved 9) := by decide +kernel

end Ern.Corpus.ControlFlow
