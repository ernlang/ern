import Ern.TypeSystem.Fidelity
import Ern.TypeSystem.Laws

/-!
# The uses of a whole value (TS-035, TS-038)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-035 and TS-038; S3 B3.5.2; S1 §62, §63 and §65.

* `Whole`: the value at a place is complete for a use of the whole: its leaves are `Init`, and each leaf that the active alternative and phase require to carry an access has an active one. The contract of an O4 reads only the first part, and the inherited interface is not changed: this is the demand that the type system adds;
* `installed`: what an O8 establishes: the access is stored, with its representation, in this leaf and nowhere else;
* `release_not_whole`: **after an O3 through the holder, the value is not complete**, though its initialization and its contents have not changed;
* `release_keeps_duty`: an O3 settles no duty.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- **The value at `p` is complete for a use of the whole** (TS-038: "A complete read, transfer, argument or return demands every authority required by the active alternative and phase. A passive residue cannot meet that demand even when every leaf remains `Init`"). `need` holds the leaves that the type requires to carry an access in the
active alternative and phase. -/
def Whole (S : SC) (p : Nat) (need : Nat → Prop) : Prop := (∀ l ∈ region S p, S.I l = .init) ∧ ∀ l ∈ region S p, need l → stored S l ≠ none

instance (S : SC) (p : Nat) (need : Nat → Prop) [DecidablePred need] : Decidable (Whole S p need) := by unfold Whole; infer_instance

/-- **What an O8 establishes** (TS-035; S1 §65): the derivative is stored in the leaf, which it is the first one to hold; an ordinary leaf contains its passive representation; the other contents do not change; and the derivative was active, with an origin, in the current frame: an ownership root is installed by no O8. -/
theorem installed {x a p : Nat} (hi : StoredInv Θ st) (hs : Succ c (.install x a p : Demand Θ) st o w st') : HeldBy st'.S x p ∧ (Ordinary Θ p → st'.V p = some (Θ.repr x)) ∧ (∀ l, l ≠ p → st'.V l = st.V l) ∧
    (∃ y, st.S.A[x]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame (st.S.view c).top) ∧ ∀ z, ¬ HeldBy st.S z p := by
  obtain ⟨h₁, h₂, -, h₄⟩ := succ_install hi hs
  have hpre : StorePreC st.S c x p := (kout_ok hs.1 hs.2.2.1).1
  refine ⟨h₁, h₂, h₄, ?_, fun z hz => ?_⟩
  · have hd := hpre.derivedHeld
    unfold OptP at hd; split at hd
    · rename_i y hy; exact ⟨y, hy, hd.1, hd.2.1, hd.2.2⟩
    · exact hd.elim
  · obtain ⟨y, hy, ya, -, yh⟩ := hz
    have := hpre.free z (List.mem_range.2 (lt_of_getElem? hy))
    rw [show (st.S.view c).A[z]? = some y from hy] at this
    exact this ya yh

/-- **So a value that needs this access is not complete any more** (TS-038), at every place `p` that contains the leaf, although the O3 has written nothing: the initialization and the contents of every leaf are unchanged. -/
theorem release_not_whole {a l p : Nat} {need : Nat → Prop} (hi : StoredInv Θ st) (hh : HeldBy st.S a l) (hs : Succ c (.release a : Demand Θ) st o w st') (hl : l ∈ region st.S p) (hn : need l) : ¬ Whole st'.S p need ∧ st'.S.I = st.S.I ∧ st'.V = st.V := by
  obtain ⟨h₁, h₂, -⟩ := succ_release hs
  refine ⟨fun h => h.2 l ?_ hn (stored_none.2 (released_empty hi hh hs)), h₂, h₁⟩
  have hP : st'.S.P = st.S.P := by rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl
  show l ∈ footprint st'.S.P p
  rw [hP]; exact hl

/-- **An O3 settles no duty** (TS-041: "Represent the duty separately from pointer activity"; S3 B3.7.3), under the typed condition on the termination contract: each value is due after it exactly when it was due before. The code of the pointer does not change either, so the phase of a guard needs its own leaf. -/
theorem release_keeps_duty {a r : Nat} (hT : ByTypedContents Θ) (hs : Succ c (.release a : Demand Θ) st o w st') : Owing Θ st r ↔ Owing Θ st' r := by
  obtain ⟨hV, -⟩ := succ_release hs
  have hS := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hP : st'.S.P = st.S.P := by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl
  have hu : st.S.flat.Usable r ↔ st'.S.flat.Usable r := by
    rw [hS]
    refine S3.Usable.congr (s := (st.S.set (releaseEff (st.S.view c) a)).flat) (s' := st.S.flat) ?_ ?_ ?_ <;>
      (show _ = _; unfold releaseEff; split <;> rfl)
  have hp : ∀ e k, Θ.EndAdmissible e (partAt st r) k ↔ Θ.EndAdmissible ⟨e.ctx, st'⟩ (partAt st' r) k := fun e k => by
    unfold partAt region
    rw [hP, hV]; exact hT _ _ _ _ _ _ _ (List.Perm.refl _)
  exact ⟨fun ⟨h₁, c, k, h₂⟩ => ⟨hu.1 h₁, c, k, mt (hp ⟨c, st⟩ k).2 h₂⟩, fun ⟨h₁, c, k, h₂⟩ => ⟨hu.2 h₁, c, k, mt (hp ⟨c, st⟩ k).1 h₂⟩⟩

end Ern.TypeSystem
