import Ern.ControlFlow.GraphWitnessesSafeStore

/-!
# Evaluation model: the order of steps under a safe concurrent trace

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7, with the theorems of the reference model of Spec 2 on the pairs in conflict (C44–C46,
C51, C52). The design text is not normative; the frozen specifications prevail.

* `ordAt_of_safe` (B1.4.1.4; C44–C46, C51 items 2(c) and 2(f)): in a `SafeConcurrentTrace`, the
  step that fixes a content before a step that reads it precedes it in the order of steps, when
  the two steps are of one context, or form a pair in conflict on a `Confined` leaf, or an
  exclusive pair in conflict on a leaf that is not `Confined`.
* `witness_sync_unordered` (B1.4.1.4; C44, C51 item 2(d), C52): the same does not hold for a
  pair in conflict that is not exclusive, on a `Synchronized` leaf: the reference orders its
  events in one direction or the other.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract}

/-- **The order of steps for one context, `Confined` leaves and exclusive pairs** (B1.4.1.4,
B1.4.7; C28, C43–C46, C51 items 2(c) and 2(f)). In a `SafeConcurrentTrace` from the initial state
of Spec 1 §47, let step `j` read a content of the logical store and step `k` be the last step
before `j` that fixes it, both with an event. If the two steps are of one context, or form a pair
in conflict on a `Confined` leaf, or an exclusive pair in conflict on a leaf that is not
`Confined`, then `hb` relates the event of `k` to that of `j`. The pair in conflict is the one of
the reference, on the classified accesses of the two steps; that a step which fixes or reads a
content has such an access is a premise here. -/
theorem ordAt_of_safe {E U V S : Type} {pm : ProviderMeta} {R₀ : CtlOrders} {statics : Statics}
    {σ : Nat → RefState} {steps : List (OpStep ks K)} {G : Events.Graph E Nat U V S}
    {ρ : StepEvents E} {dat : AccessData G (steps.map fun x => eLabel x.req x.ctx x.obs) ρ}
    (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hS : SafeConcurrentTrace pm ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ dat)
    (hev : ∀ i x, steps[i]? = some x → ((∃ l, x.Fixes ks l) ∨ ∃ l, x.ReadsV ks l) →
      ∃ e, ρ.ev i = some e)
    {j : Nat}
    (hpair : ∀ x l k y, steps[j]? = some x → x.ReadsV ks l → LastFix ks steps l k j →
      steps[k]? = some y →
      y.ctx = x.ctx ∨
        ∃ ax ay, ConflictPair ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) k j ax ay ∧
          (ConfinedLeaf ks ax.leaf ∨
            (¬ ConfinedLeaf ks ax.leaf ∧
              ExclusivePair ks σ (steps.map fun x => eLabel x.req x.ctx x.obs) k j ax ay))) :
    OrdAt ks steps G ρ j := by
  intro x l k hx hr hl
  obtain ⟨hkj, ⟨y, hy, hf⟩, -⟩ := id hl
  obtain ⟨a, ha⟩ := hev k y hy (.inl ⟨l, hf⟩)
  obtain ⟨d, hd⟩ := hev j x hx (.inr ⟨l, hr⟩)
  refine ⟨a, d, ha, hd, ?_⟩
  rcases hpair x l k y hx hr hl hy with hc | ⟨ax, ay, hp, hcf | ⟨hnc, hex⟩⟩
  · exact hb_of_po (steps_po hcor hy hx hkj hc ha hd)
  · exact pair_confined hdd hst h0 hcor hS hp hcf ha hd
  · exact pair_exclusive hdd hst h0 hcor hS hp hex hnc ha hd

set_option maxHeartbeats 4000000 in
/-- **Witness: a pair that is not exclusive, on a `Synchronized` leaf** (B1.4.1.4, B1.4.7; C44,
C51 item 2(d), C52). In the execution of `witness_cycle_safe`, a `SafeConcurrentTrace`, steps 5
and 6 form a pair in conflict on leaf 3, of class `Synchronized`; the pair is not exclusive;
step 5 is the last step before step 6 that fixes the content of that leaf, and `hb` relates the
event of step 6 to that of step 5: `OrdAt` fails at step 6. -/
theorem witness_sync_unordered :
    ConflictPair kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) 5 6
      ⟨3, .write, none, .observe⟩ ⟨3, .read, none, .observe⟩ ∧
    SyncLeaf kAtomic 3 ∧
    ¬ ExclusivePair kAtomic GW42.σC (eprojLabels GW42.trC) 5 6
      ⟨3, .write, none, .observe⟩ ⟨3, .read, none, .observe⟩ ∧
    LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 ∧
    StepPrec (GW42.G true 1).toGraph GW42.K 6 5 ∧
    ¬ OrdAt kAtomic (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K 6 := by
  obtain ⟨-, -, -, -, -, hl, hp, hn, -⟩ := witness_cycle_through_store
  rw [GW42.labelsC_eq]
  exact ⟨⟨by decide,
      ⟨by decide, [⟨3, .write, none, .observe⟩], by decide +kernel, by decide⟩,
      ⟨by decide, [⟨3, .read, none, .observe⟩], by decide +kernel, by decide⟩, rfl, by decide,
      .inl trivial, .inl rfl⟩,
    by decide +kernel, by decide +kernel, hl, hp, hn⟩

end Ern.ControlFlow
