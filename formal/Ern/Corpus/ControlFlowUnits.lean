import Ern.Corpus.ControlFlowDoubled
import Ern.Corpus.ControlFlowPremises

/-!
# Control flow corpus: a step that reaches two atomic units (test module)

B8.3; B8.4, point 4; S2 C31, C38, C42, C51.2(b). The inherited trace has one event for each step, and that event designates one unit at most. An ordinary read of an aggregate under `Modify` can reach several `Atomic` leaves.

* `units_confused`: two units are written apart, then read by one step: no choice of the events, and no graph, satisfies the condition of the inherited trace on the units;
* `paired`, `paired_reads`: a program that makes these requests: its text is in the fragment (`paired_discreet`), the read is legal, and it is outside of the domain of the projection (`paired_twofold`).

So the projection to the inherited trace is not proven for each program of the fragment, but for those of `Single`. The safety of the events, at the grain of the phases, does not ask for it. `paired` is accepted: `ControlFlowTwofold`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Units

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-- **Two units that one step reads have no representation in the inherited trace** (S2 C31, C38, C51.2(b)): the leaves `l` and `l'` are written by two steps, and read by a third one. If each step has its event, the two units are the same one by the read, and then the two writes would share a leaf. -/
theorem units_confused {E U V S : Type} {ks : KShared} {L : MutexLayout} {R : CtlOrders} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {G : Events.Graph E Nat U V S} {K : StepEvents E} {i j k c a b d l l' : Nat} (hne : l ≠ l')
    (hl : AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l) (hl' : AtomicLeaf ks l' ∧ ¬ ZeroAtomic ks l') (hi : lbls[i]? = some (.kernel c (.write a [l]))) (hj : lbls[j]? = some (.kernel c (.write b [l']))) (hk : lbls[k]? = some (.kernel c (.read d [l, l'])))
    (hK : ∀ n < lbls.length, K.ev n ≠ none) : ¬ UnitLeaf ks L R σ lbls G K := fun h => by
  have acc : ∀ {n lbl x as}, lbls[n]? = some lbl → classify ks L R (σ n) lbl = some as → x ∈ as → StepAccess ks L R σ lbls n x := fun h₁ h₂ h₃ => by
    obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 h₁
    exact ⟨hn, _, by rw [e]; exact h₂, h₃⟩
  have ev : ∀ {n lbl}, lbls[n]? = some lbl → ∃ e, K.ev n = some e := fun h => Option.ne_none_iff_exists'.1 (hK _ (List.getElem?_eq_some_iff.1 h).1)
  obtain ⟨e₁, h₁⟩ := ev hi
  obtain ⟨e₂, h₂⟩ := ev hj
  obtain ⟨e₃, h₃⟩ := ev hk
  obtain ⟨u, g₁, g₃⟩ := h.unit i k e₁ e₃ ⟨l, .write, none, .modify⟩ ⟨l, .read, none, .observe⟩ h₁ h₃ (acc hi rfl (by simp)) (acc hk rfl (by simp)) rfl hl.1 hl.2
  obtain ⟨u', g₂, g₄⟩ := h.unit j k e₂ e₃ ⟨l', .write, none, .modify⟩ ⟨l', .read, none, .observe⟩ h₂ h₃ (acc hj rfl (by simp)) (acc hk rfl (by simp)) rfl hl'.1 hl'.2
  cases g₃.symm.trans g₄
  obtain ⟨x, y, ⟨_, as, hx, hx'⟩, ⟨_, bs, hy, hy'⟩, hxy, -⟩ := h.leaf i j e₁ e₂ u h₁ h₂ g₁ g₂
  obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', e'⟩ := List.getElem?_eq_some_iff.1 hj
  rw [e] at hx; rw [e'] at hy
  cases hx; cases hy
  simp at hx' hy'
  subst hx'; subst hy'
  exact hne hxy

/-- The two leaves are `Atomic`. -/
abbrev Φ : List Nat := [1, 2]

/-- `let mut p = { a, b }`, whose two parts are written, then the whole is read. -/
def paired : Program (Θo Φ) Empty where
  statics := []
  initV := fun _ => none
  locals := UnitShape.at [(none, 0), (some 0, 0), (some 0, 0)] 0
  entryEnv := Roles.look [(3, .desig 0 0), (1, .desig 0 1), (2, .desig 0 2)]
  entry := series [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 6)), once (.readV (.var 3)) (some 9)]
  funs := []

/-- **The read of both units is legal** (B1.4.6; S2 C42), after the two writes, on both machines. -/
theorem paired_reads (m : Mach) : Strolled paired m [(0, .did (.enter [] 3)), (0, .did (.write 0 1 [5])), (0, .did (.write 0 2 [6]))] fun σ => region σ.st.S 0 = [1, 2] ∧ Legal 0 (.readV 0 0 : Demand (Θo Φ)) σ.st := by
  have h : Strolled paired m [(0, .did (.enter [] 3)), (0, .did (.write 0 1 [5])), (0, .did (.write 0 2 [6]))] fun σ => region σ.st.S 0 = [1, 2] ∧ (σ.st.L.reg = [] ∧ σ.st.L.ar = []) ∧ Check 0 (.readV 0 0 : Demand (Θo Φ)) σ.st.S σ.st.V := roamed [(0, 7, 0)] (by decide +kernel)
  obtain ⟨t, σ, hr, hl, h₁, ⟨h₂, h₃⟩, h₄⟩ := h
  exact ⟨t, σ, hr, hl, h₁, legal_of_checks (by cases hL : σ.st.L; rw [hL] at h₂ h₃; cases h₂; cases h₃; rfl) h₄ trivial⟩

/-- Its text is in the fragment. -/
theorem paired_discreet : paired.Discreet { tasks := [] } := by decide +kernel

/-- It is outside of the domain of the projection: the place 0 has two `Atomic` leaves. -/
theorem paired_twofold : ¬ Single paired := fun h => absurd (h.once 0 (by decide)) (by decide +kernel)

end Ern.Corpus.ControlFlow.Units
