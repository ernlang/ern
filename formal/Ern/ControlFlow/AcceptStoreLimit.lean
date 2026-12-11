import Ern.ControlFlow.AcceptReady

/-!
# The rely read from the rights and the contents of the logical store

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33).
The design text is not normative; the frozen specifications prevail.

No clause of the guarantee read from the rights reads the logical store. Hence:

* `GuarOf.of_store`, `RelyOf.of_store`: the guarantee of a context and the rely of a context
  contain every change of the logical store alone;
* `not_ready_read_store`: under a rely that contains the loss of the contents of the store, no
  stable analysis state that holds in a state where a leaf of the region is in the domain of the
  store makes an ordinary read `Ready`; in the state without contents the contract of the read
  (Spec 1 §66.3) fails, and the request is of class `reject`;
* `not_opPrem_read_store`: the premises of the rule of the operation do not hold with `Ready`;
* `not_vinvO_none`: the state without contents is not a state of the invariant of the domain; no
  run kept by `orun_vinvO` reaches it. The stability of an analysis state quantifies over the
  transitions of the rely, not over the steps of a run.

`ready_read` keeps the contract of the read as a premise on the analysis state; these results
say when that premise has no stable analysis state. They say nothing of a rely read from the
states of an invariant that reads the store.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The guarantee of a context contains every change of the logical store alone (B1.7, P33): no
clause of `GuarOf` reads the store. -/
theorem GuarOf.of_store (d : Nat) (s : EState) (V' : VStore) : GuarOf d s (s.1, V') :=
  .of_same (fun h => h) rfl rfl rfl fun _ h => h

/-- The rely of a context contains every change of the logical store alone (B1.7, P33). -/
theorem RelyOf.of_store (c : Nat) (s : EState) (V' : VStore) : RelyOf c s (s.1, V') :=
  ⟨c + 1, Nat.succ_ne_self c, .of_store _ s V'⟩

/-- The state without contents does not satisfy the invariant of the domain when a leaf is in
the domain of the store (B1.4.1.4): it is the last state of no run that `orun_vinvO` keeps. -/
theorem not_vinvO_none {ks : KShared} {s : SC} {l : Nat} (hd : VDomO ks s l) :
    ¬ VInvO ks s fun _ => none :=
  fun h => by cases (h l).2 hd

section Read

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K K' : TyContract} {D : DeferredV} {Φ : Nat → Nat → Prop}
  {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop}
  {c : Nat} {A : Env → EState → Prop} {a : Env → Nat} {ls : Env → List Nat}

/-- **No ordinary read of a content of the logical store is `Ready` in a stable analysis state,
under a rely that keeps no content of the store** (B1.7, P31, P33; Spec 1 §66.3). The contracts
are those of the instance: the contract of the read asks a content for every leaf of the region
that is in the domain of the store. If the rely contains the loss of the contents of the store,
a stable analysis state that holds in a state where a leaf of the region is in the domain holds
in the state without contents too; there the contract fails and the request is of class `reject`
for every observation. The rely read from the rights is such a rely (`RelyOf.of_store`). The
state without contents is reached by no run that keeps the invariant of the domain
(`not_vinvO_none`): the obstacle is in the stability, which quantifies over the transitions of
the rely. -/
theorem not_ready_read_store {e : Env} {s : EState} {l : Nat}
    (hst : Stable (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom) A) (hA : A e s)
    (hl : l ∈ ls e) (hd : VDomO ks s.1.1 l) (hrel : rely s (s.1, fun _ => none)) :
    ¬ Ready (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom) c A
      (readReq ks L K (obsContracts ks K') D a ls) := by
  intro hr
  obtain ⟨⟨o, ho⟩, hno⟩ := hr e _ (hst e s _ hA hrel)
  exact hno o ho (.inl (.inl fun hp => hp l hl hd))

/-- **The premises of the rule of such a read do not hold with `Ready`** (B1.7, P31, P33). -/
theorem not_opPrem_read_store {e : Env} {s : EState} {l : Nat} {x : Option Nat}
    {Post : Env → EState → Prop} {O : List Nat} (hA : A e s) (hl : l ∈ ls e)
    (hd : VDomO ks s.1.1 l) (hrel : rely s (s.1, fun _ => none)) :
    ¬ OpPrem (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom)
      (safeResult pm ks L K (obsContracts ks K') D) c True A
      (readReq ks L K (obsContracts ks K') D a ls) x Post O :=
  fun h => not_ready_read_store h.stable hA hl hd hrel (h.ready trivial)

end Read

end Ern.ControlFlow
