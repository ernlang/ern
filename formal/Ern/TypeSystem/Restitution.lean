import Ern.ConcurrencyModel.Encapsulation

/-!
# The restitution of a grant (TS-041)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-041: "Require a performed `unlock` under C17–19 and C22 with their exact conditions and exceptions"; S2 C17, C18, C22, C51.1.

* `Restored`: **the restitution of a grant is a step of a history**: the C17 of its entry, in a state where this entry records it. A state where the entry does not record the grant shows nothing: it may never have been acquired;
* `not_restored`: without a C17 of this entry, the history has no restitution. An O3 of the grant, a recovery (C18) and a phase write are other steps;
* `restored_frees`: after this step the entry records no grant and the grant is inactive.

The link between this step and the write of the neutral phase of a typed guard is not stated here: it belongs to the concurrent part of Specification 4.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {s₀ : SC × SyncReg × ArenaReg} {l : List Label} {e g : Nat}

/-- **The grant `g` of the entry `e` has been returned in the history `l`** from the state `s₀` (TS-041; S2 C17): `l` is a history of the safe abstraction (S2 C22, C51.1), and one of its steps is a successful unlock of this entry, in a state where the entry records `g`. -/
def Restored (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (s₀ : SC × SyncReg × ArenaReg) (l : List Label) (e g : Nat) : Prop :=
  ∃ (l₁ l₂ : List Label) (c : Nat) (s₁ s₂ s : SC × SyncReg × ArenaReg), l = l₁ ++ .unlock c e :: l₂ ∧ EncapsulatedTrace pm ks L s₀ l₁ s₁ ∧ EncapStep pm ks L s₁ (.unlock c e) s₂ ∧ LStep ks L (.unlock c e) s₁ s₂ ∧ EncapsulatedTrace pm ks L s₂ l₂ s ∧ (s₁.2.1[e]?).bind (·.grant) = some g

/-- **A history without a C17 of the entry returns no grant of it**, whatever its last state is. -/
theorem not_restored (h : ∀ c, .unlock c e ∉ l) : ¬ Restored pm ks L s₀ l e g := by
  rintro ⟨l₁, l₂, c, -, -, -, rfl, -⟩
  exact h c (List.mem_append_right _ List.mem_cons_self)

/-- A history that ends by the C17 of the entry returns the grant that the entry records before it. -/
theorem restored_last {l₁ : List Label} {c : Nat} {s₁ s₂ : SC × SyncReg × ArenaReg} (h₁ : EncapsulatedTrace pm ks L s₀ l₁ s₁) (h₂ : EncapsulatedTrace pm ks L s₁ [.unlock c e] s₂) (hg : (s₁.2.1[e]?).bind (·.grant) = some g) : Restored pm ks L s₀ (l₁ ++ [.unlock c e]) e g := by
  cases h₂ with
  | cons he hs hn => exact ⟨l₁, [], c, s₁, _, s₂, rfl, h₁, he, hs, hn, hg⟩

/-- **What the restitution does** (S2 C17, effect): right after this step, the entry records no grant, and the grant is inactive. -/
theorem restored_frees {c : Nat} {s₁ s₂ : SC × SyncReg × ArenaReg} (hs : LStep ks L (.unlock c e) s₁ s₂) (hg : (s₁.2.1[e]?).bind (·.grant) = some g) : (s₂.2.1[e]?).bind (·.grant) = none ∧ ¬ s₂.1.flat.Active g := by
  cases hs with
  | unlock h =>
    obtain ⟨x, g', hx, -, hg', hr, -, -, rfl⟩ := h
    rw [hx] at hg
    obtain rfl : g' = g := Option.some.inj (hg'.symm.trans hg)
    refine ⟨by simp [lt_of_getElem? hx], ?_⟩
    obtain ⟨y, hy, -⟩ := hr.active
    rintro ⟨z, hz, za⟩
    have hz : (releaseEff _ g').A[g']? = some z := hz
    rw [releaseEff_eq hy] at hz
    have hz : (List.set _ g' { y with active := false })[g']? = some z := hz
    rw [List.getElem?_set_self (lt_of_getElem? hy)] at hz
    cases hz; cases za

end Ern.TypeSystem
