import Ern.ControlFlow.Perished

/-!
# A program with a disordered history has no accepted terms (B7.28–31; B8.1; B8.4; S2 C33, C43–C46, C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.28–31, B8.1 and B8.4. The converse reading of the orders of the history: where an execution of `P` lacks one of them, no contract and no invariant can be found for `P`. The other conditions are on the text of `P`, on its places and on the contracts of the operations; none of them is on the terms.

* `Disorder`: two entries that the history does not order, and that the accesses, the losses or the validity of a leaf require in order;
* `disorder_refused`: then no terms have `P` accepted.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {P : Program Θ Empty} (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ))

/-- **A lack of order in a history** (B7.28–30; S2 C33, C44–C46, C51.2(c–f)): two entries `i` and `j`, not ordered, with a leaf `l` for which an order is required:
* `contest`: two accesses of two contexts, one of which can write and one of which is not atomic;
* `loss`: the capability of the first context excludes the access of the other one at the first entry, and no later step of this context, ordered before the access, has lost it;
* `birth`: the step at `i` has created the leaf that the step at `j` accesses;
* `death`: the step at `j` ends the leaf that the step at `i` accesses. -/
inductive Disorder : Prop
  | contest {i j l : Nat} {x y : Happening Θ} (hij : i < j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hne : x.source.1 ≠ y.source.1) (htx : x.source.2.1.Touches (cfg i).st l) (hty : y.source.2.1.Touches (cfg j).st l) (hl : l < (cfg (i + 1)).st.S.P.length)
      (hw : x.source.2.1.Writes (cfg i).st l ∨ y.source.2.1.Writes (cfg j).st l) (hs : ¬ x.source.2.1.Shares Θ l ∨ ¬ y.source.2.1.Shares Θ l) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j)
  | loss {i j l c : Nat} {y : Happening Θ} (hij : i < j) (hy : annals cfg acts more j = some y) (hne : c ≠ y.source.1) (hty : y.source.2.1.Touches (cfg j).st l) (hl : l < (cfg i).st.S.P.length) (hi : IncompatModify (cap (cfg i).st.S (cfg i).st.L.reg c l) (y.source.2.1.exerts Θ l))
      (hn : ∀ r, i ≤ r → r < j → ¬ Earlier (doer acts more) (annals cfg acts more) r j)
  | birth {i j l : Nat} {x y : Happening Θ} (hij : i ≠ j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hl₀ : (cfg i).st.S.P.length ≤ l) (hl : l < (cfg (i + 1)).st.S.P.length) (hty : y.source.2.1.Touches (cfg j).st l) (hlj : l < (cfg (j + 1)).st.S.P.length)
      (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j)
  | death {i j l c : Nat} {x : Happening Θ} {d : Demand Θ} {o : Obs} {st st' : Shared} (hij : i ≠ j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some (.done c d o st st')) (hd : Dies st.S c d l) (hul : st.S.flat.Usable l) (hleaf : isLeaf st.S.P l)
      (htx : x.source.2.1.Touches (cfg i).st l) (hl : l < (cfg (i + 1)).st.S.P.length) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j)

end

/-- **No terms make such a program accepted** (B7.31; B8.1; B8.4): the context identities, the contracts of the tasks and the invariants are arbitrary. -/
theorem disorder_refused {Θ : Contracts} {P : Program Θ Empty} {B : Bounds} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {t : Trace Θ Empty} (hg : P.Grounded) (hst : P.StatusIn) (hB : Fragment B P) (hbl : Blind Θ) (hex : Excludes Θ)
    (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hd : Disorder cfg acts more) (N : Concert Θ Empty) (D : Roster → Dom Θ Empty) : ¬ SafeConcurrent N D (Ext.empty Θ) .typed P := fun hs => by
  have hA : Accepted ⟨N, D⟩ P := ⟨hs, hg, hst⟩
  cases hd with
  | contest hij hx hy hne htx hty hl hw hs hn => exact hn (h.contest_earlier hA hB hbl hex ht hij hx hy hne htx hty hl hw hs)
  | loss hij hy hne hty hl hi hn => obtain ⟨r, -, h₁, h₂, -, -, -, -, h₃⟩ := h.loss_earlier hA hB hbl ht hij hy hne hty hl _ (.inl rfl) hi; exact hn r h₁ h₂ h₃
  | birth hij hx hy hl₀ hl hty hlj hn => exact (h.birth_earlier hA hB hbl ht hx hy hl₀ hl hty hlj).elim hij hn
  | death hij hx hy hd hul hleaf htx hl hn => exact (h.end_later hA hB hbl hex ht hx hy hd hul hleaf htx hl).elim hij hn

end Ern.ControlFlow
