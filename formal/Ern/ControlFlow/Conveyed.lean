import Ern.ControlFlow.Handover
import Ern.ControlFlow.Observed

/-!
# The order of the history in the graphs of a program (B7.26–29; B8.4, point 4; S2 C28, C32, C48, C49)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.26–29 and B8.4.

* `Ordering`: what the correspondence says of `mo` on the controllers, read on the data of a triple;
* `Enacted.of`: an element of `Exec_type(P)`, for an accepted program of the fragment and the contracts of others, is an execution in the sense of `Enacted`;
* `translated`: **`Aim.Translated`**.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {ρ : Realization Θ}

/-- `mo` follows the protocol on each controller, for the data of a triple (B7.21; P37). -/
def Ordering (ρ : Realization Θ) {Ev : Type} (G : Graph Ev Nat Nat Nat Nat) (d : Produced ρ Ev) : Prop := ∀ a b u, OnController ρ d.hist (cast d.same a) u → OnController ρ d.hist (cast d.same b) u → (ρ.chronicle d.hist).Before (cast d.same a) (cast d.same b) → G.mo a b

theorem Mirrors.ordering {Ev : Type} {t : Trace Θ Empty} {G : Graph Ev Nat Nat Nat Nat} {d : Produced ρ Ev} (h : Mirrors P ρ t G d) : Ordering ρ G d := by
  cases h with
  | mk h rf mo hmo => exact hmo

/-- **An element of `Exec_type(P)`, for an accepted program of the fragment** (B1.8; B8.4, point 4). -/
theorem Enacted.of (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop} (h : Records P t cfg acts more)
    (he : ExecType P (Ext.empty Θ) (side P ρ) (Aim.triple P ρ t cfg acts more rf mo)) : Enacted Γ P B t cfg acts more ρ rf mo where
  accepted := hA
  fragment := hB
  blind := hE.blind
  excludes := hE.excludes
  lawful := hE.lawful
  run := progress_typed he.1.pre he.2
  records := h
  consistent := he.1.consistent
  past := he.1.past
  linear := Mirrors.ordering he.1.corr

/-- **`Aim.Translated`** (B7.26–29; B8.4, point 4; S2 C28, C32, C48). -/
theorem translated (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) : Aim.Translated P ρ := fun _ _ _ _ _ _ h he _ _ hik a b ha had hb hbd => (Enacted.of hA hB hE h he).conveyed hik a b (Nat.le_of_eq ha) (ha ▸ had) hb hbd

end Ern.ControlFlow
