import Ern.ControlFlow.Lone
import Ern.ConcurrencyModel.WitnessLegality
import Ern.Corpus.ControlFlowLinearized

/-!
# Control flow corpus: one live context, and the shared writes of the two models (test module)

B8.5; S2 C24, C35, C39, C53.

* `ended_lone`: a state where two contexts have ended after they have worked under a lock: only the initial one is live, and the equivalence with S1 applies there (`lone_kernel`, `lone_state`);
* `unclassed_separates`: a leaf that the contract declares shared, without a class: the shared write succeeds in S1 and is refused by S2, on a region that is not empty;
* `classed_agrees`: on the leaf of the class `Synchronized` beside it the two models have the same outcomes, and the write succeeds in both.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Lone

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Linearized

/-- **After other contexts** (B8.5; S2 C24, last paragraph): three contexts have existed, one is live. The exercise, the ancestry and the invariant are those of S1 on the projection. -/
theorem ended_lone : Did forth (fun st => (st.S.C.length = 3 ∧ ∀ c, st.S.Live c → c = 0) ∧ st.S.view 0 = st.S.toS3 ∧ KInv st.S.toS3) := by
  have h : Did forth (fun st => st.S.C.length = 3 ∧ ∀ c < 3, st.S.Live c → c = 0) := did (by decide +kernel)
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hU := went_unfolding (Θ := Θm) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  have hl : ∀ c, (stateAt forth (origin [] blank) forth.length).S.Live c → c = 0 := fun c hc => h₃ c (Nat.lt_of_not_le fun h => not_live_of_ge (by rw [h₂]; exact h) hc) hc
  obtain ⟨-, g₁, -, g₂⟩ := lone_state (hU.kernels forth.length) hl
  exact ⟨h₁, ⟨h₂, hl⟩, g₁, g₂⟩

theorem v0_lone : FramesC v0 ∧ ∀ c, v0.Live c → c = 0 := by
  obtain ⟨h₁, h₂, -⟩ := reachable_single (k := kAtomic.toK) (fun _ _ h => h.elim) atomicStatics_ok (Reachable.init (k := kAtomic.toK) (statics := atomicStatics))
  exact ⟨h₂, h₁.sole.2⟩

/-- **A shared leaf without a class separates the two domains** (B8.5; S2 C35): S1 asks for `SharedMutable` only. -/
theorem unclassed_separates : kAtomic.SharedMutable 5 ∧ kAtomic.SharedDiscipline 5 = none ∧ KernelOp.Step kAtomic.toK (.writeShared 0 [5]) v0.toS3 (.ok (writeSharedCEff v0 0 [5]).toS3) ∧ WriteSharedCStep kAtomic v0 0 0 [5] none .store .reject ∧ ¬ WriteSharedCStep kAtomic v0 0 0 [5] none .store (.ok (writeSharedCEff v0 0 [5])) := by
  have h : ¬ WriteDisciplineOK kAtomic [5] none .store := by decide
  have hk : opStepC kAtomic.toK (.writeShared 0 [5]) 0 v0 (.ok (writeSharedCEff v0 0 [5])) := ⟨.ok _, .ok (by decide), rfl⟩
  exact ⟨by decide, by decide, ((sole_conservativity v0_lone.1 v0_lone.2).2.1 _ _ hk).2, .reject fun h' => h h'.discipline, fun h' => h (Guarded.ok_iff.1 h').1.discipline⟩

/-- **The twin** (B8.5; S2 C38, C52): on the leaf 3, of the class `Synchronized`, the hypotheses of `shared_agrees` hold, and the write succeeds in both models. -/
theorem classed_agrees : (∀ out, WriteSharedCStep kAtomic v0 0 0 [3] none .store out → KernelOp.Step kAtomic.toK (.writeShared 0 [3]) v0.toS3 (omap SC.toS3 out)) ∧ (∀ out₃, KernelOp.Step kAtomic.toK (.writeShared 0 [3]) v0.toS3 out₃ → ∃ out, WriteSharedCStep kAtomic v0 0 0 [3] none .store out ∧ omap SC.toS3 out = out₃) ∧
    WriteSharedCStep kAtomic v0 0 0 [3] none .store (.ok (writeSharedCEff v0 0 [3])) := by
  obtain ⟨h₁, h₂⟩ := shared_agrees (ks := kAtomic) v0_lone.1 v0_lone.2 (a := 0) (ls := [3]) (ord := none) (kind := .store) (by decide) (fun h => absurd rfl h)
  exact ⟨h₁, h₂, .ok witness_6i.1⟩

end Ern.Corpus.ControlFlow.Lone
