import Ern.ControlFlow.VCoherenceExt

/-!
# The end of the validity of a storage and the classified accesses

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, for the
steps that end the validity of the storage of a leaf (C27, C29, C47, C51). The design text is
not normative; the frozen specifications prevail.

* `ValidityCorr`: a named premise on the correspondence. The event of a step that reads or
  fixes a leaf by a classified access is an access event whose storage identity is that of the
  leaf; the event of a step that ends the validity of the storage of a leaf is the end-validity
  event of that identity.
* `classified_end_hb`: under `ValidityCorr`, `LifetimeOrdered` (L2) orders the event of a step
  with a classified access to a leaf before the event of a step that ends the validity of its
  storage, whatever the ranks of the two steps.
* `classified_end_lt`: when the two steps are of one context, the step with the classified
  access is the earlier one: a classified access of the context after the end of validity is
  excluded.

The premise speaks of steps with one event. A step that ends the validity of the storages of
several leaves, or a classified access to leaves of several storages, has no event that
satisfies it: such steps are outside its reach. L1 is not used: no step of a classified access
begins a validity. A step that leaves a content without ending the validity of the storage (an
`endUse`, a transfer) is no end of validity and is not concerned (`ObsRec.LeavesV`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract}

/-- **`ValidityCorr`** (C27, C29, C47, C51; exported obligation `OB-C20`), a named premise, for
the storage identities `sid` of the events and the storage identity `ι` of each leaf:

* `access`: the event of a step that reads or fixes the leaf `l` by a classified access is an
  access event whose storage identity is that of `l`;
* `ends`: the event of a step that ends the validity of the storage of `l` is the end-validity
  event of that identity. -/
structure ValidityCorr {E U V S : Type} (ks : KShared) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (sid : E → S) (ι : Nat → S) : Prop where
  access : ∀ (i : Nat) (x : ObsRec ks K) (l : Nat) (a : E), steps[i]? = some x →
    (x.FixesV ks l ∨ x.ReadsVO ks l) → x.vClass ks l = .classified → ρ.ev i = some a →
    G.IsAcc a ∧ sid a = ι l
  ends : ∀ (i : Nat) (x : ObsRec ks K) (l : Nat) (a : E), steps[i]? = some x →
    x.EndsValidityV ks l → ρ.ev i = some a → G.EndOf a (ι l)

section Order

variable {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ} {ι : Nat → S}

/-- **A classified access precedes the end of the validity of its storage** (C51, L2; C47).
Under `ValidityCorr`, `LifetimeOrdered` orders for `hb` the event of a step that reads or fixes
the leaf `l` by a classified access before the event of a step that ends the validity of the
storage of `l`. The ranks of the two steps are not compared. -/
theorem classified_end_hb (hvc : ValidityCorr ks steps G ρ dat.sid ι)
    (hlt : LifetimeOrdered G dat) {i j l : Nat} {x y : ObsRec ks K} (hx : steps[i]? = some x)
    (hy : steps[j]? = some y) (h : x.FixesV ks l ∨ x.ReadsVO ks l)
    (hcl : x.vClass ks l = .classified) (he : y.EndsValidityV ks l) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d := by
  obtain ⟨hacc, hsid⟩ := hvc.access i x l a hx h hcl ha
  exact hlt.before_end a d hacc (hsid ▸ hvc.ends j y l d hy he hd)

/-- **No classified access of the context after the end of validity** (C51, L2; C26 item 3).
Under `ValidityCorr` and `LifetimeOrdered`, when `hb` is irreflexive, a step with a classified
access to the leaf `l` and a step of the same context that ends the validity of the storage of
`l`, both with an event, are in this order in the trace. -/
theorem classified_end_lt {σ : Nat → RefState} (hcor : Corresponds G σ (olabels steps) ρ)
    (hirr : G.HbIrrefl) (hvc : ValidityCorr ks steps G ρ dat.sid ι)
    (hlt : LifetimeOrdered G dat) {i j l : Nat} {x y : ObsRec ks K} (hx : steps[i]? = some x)
    (hy : steps[j]? = some y) (h : x.FixesV ks l ∨ x.ReadsVO ks l)
    (hcl : x.vClass ks l = .classified) (he : y.EndsValidityV ks l) (hctx : x.ctx = y.ctx)
    {a d : E} (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : i < j := by
  have hb := classified_end_hb hvc hlt hx hy h hcl he ha hd
  rcases Nat.lt_trichotomy i j with hlt' | heq | hgt
  · exact hlt'
  · subst heq
    obtain rfl : a = d := Option.some.inj (ha.symm.trans hd)
    exact absurd hb (hirr a)
  · exact absurd (G.hb_trans hb (hb_of_po (osteps_po hcor hy hx hgt hctx.symm hd ha))) (hirr a)

end Order

end Ern.ControlFlow
