import Ern.ConcurrencyModel.LocalLoss
import Ern.ConcurrencyModel.LossMarker
import Ern.ConcurrencyModel.FrameAncestry

/-!
# B7 — stability of the entering rights and the bridge to exercise at entry (B7.2.2)

Two results on the base machine, read with the premises of the base theorems unchanged.

* `cap_stable`, `allows_stable` (B7.2.2 [R]): along an `EncapsulatedTrace` from the initial state,
  under `DDSound` and `StaticsOK`, a segment of steps none of which is requested by `c` does not
  decrease `capRank (cap · c l)`; a required threshold `Allows (cap · c l) m` is kept. By `local_loss`
  (C44, L1) and induction on the segment.
* `exercisable_of_capAttr`, `entry_exercisable` (B7.2.2 [I/O]): when the local stack of `c` is a
  single frame, which it is at the entry of a new context (`spawnVal_initial_parent`), an authority
  attributable to `c` in mode `m` (C43) is exercisable in mode `m` from its current frame (S1 §43);
  `attr_of_exercisable` is the other direction, without the `guarded` exclusion.

Not established here: the designated provider, the coverage required by an operation, `Init` and
the legality of the route of a given step, which are read on each step; several maxima per leaf do
not give a common provider over an aggregate.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {pm : ProviderMeta}

/-- **Stability of the capability of `c` under foreign steps** (B7.2.2 [R]; C43, C44 L1): along an
`EncapsulatedTrace` from the initial state of Spec 1 §47, under `DDSound` (Spec 1 §80) and
`StaticsOK` (Spec 1 §47), every segment that continues it, each of whose steps is an `EncapStep`
and an `LStep` requested by a context other than `c`, does not decrease `capRank (cap · c l)`, for
every leaf `l`. Fragment: every such trace and segment. -/
theorem cap_stable {ks : KShared} {L : MutexLayout} {statics : Statics} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) {c : Nat} :
    ∀ {lbls seg : List Label} {st st' : SC × SyncReg × ArenaReg},
      EncapsulatedTrace pm ks L (SC.ofS3 (S3.init statics), [], []) lbls st →
      EncapsulatedTrace pm ks L st seg st' → (∀ lbl ∈ seg, lbl.requester ≠ c) →
      ∀ l, capRank (cap st.1 st.2.1 c l) ≤ capRank (cap st'.1 st'.2.1 c l) := by
  intro lbls seg st st' htr hseg hc l
  induction hseg generalizing lbls with
  | nil => exact Nat.le_refl _
  | cons he hs _ ih =>
    have h1 := Nat.not_lt.1 fun hlt =>
      hc _ (List.mem_cons_self ..) (local_loss hdd hst htr he hs c l hlt)
    exact Nat.le_trans h1 (ih (htr.snoc he hs) fun lbl h => hc lbl (List.mem_cons_of_mem _ h))

/-- A capability of greater or equal rank allows what a smaller one allows (C43). -/
theorem allows_of_rank {e e' : Option Mode} {m : Mode} (hr : capRank e ≤ capRank e')
    (h : Allows e m) : Allows e' m := by
  cases e with
  | none => exact h.elim
  | some x =>
    cases e' with
    | none => cases x <;> simp [capRank] at hr
    | some y =>
      cases x <;> cases y <;> cases m <;> simp_all [Allows, OptP, capRank, Mode.le]

/-- **The required threshold is kept** (B7.2.2 [R]): under the premises of `cap_stable`, if
`Allows (cap · c l) m` holds before a segment of foreign steps, it holds after it. -/
theorem allows_stable {ks : KShared} {L : MutexLayout} {statics : Statics} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) {c l : Nat} {m : Mode} {lbls seg : List Label}
    {st st' : SC × SyncReg × ArenaReg}
    (htr : EncapsulatedTrace pm ks L (SC.ofS3 (S3.init statics), [], []) lbls st)
    (hseg : EncapsulatedTrace pm ks L st seg st') (hc : ∀ lbl ∈ seg, lbl.requester ≠ c)
    (h : Allows (cap st.1 st.2.1 c l) m) : Allows (cap st'.1 st'.2.1 c l) m :=
  allows_of_rank (cap_stable hdd hst htr hseg hc l) h

/-- **Bridge from attribution to exercise on a single frame** (B7.2.2 [I/O]; C43, Spec 1 §43): when
the local stack of `c` is the single frame `f`, every authority attributable to `c` in mode `m`
(`CapAttr`) is exercisable in mode `m` from the current frame of `c`. -/
theorem exercisable_of_capAttr {s : SC} {reg : SyncReg} {c f a : Nat} {m : Mode}
    (hs : s.stk c = [f]) (h : CapAttr s reg c a m) : (s.view c).ExercisableAt a m := by
  have htop : (s.view c).top = f := SC.view_top hs
  induction h with
  | base _ hy ha hm hf hin =>
    rw [hs, List.mem_singleton] at hin
    subst hin
    exact .base hy ha hm (by rw [hf, htop])
  | held _ hy ha hm hp _ hc ih => exact .held hy ha hm hp ih hc

/-- **Entry of a new context** (B7.2.2 [I/O]; C3, C5, C43): in the state produced by C5, the stack
of the new context is its single initial frame (`spawnVal_initial_parent`), so every authority
attributable to it in mode `m` is exercisable in mode `m` from its current frame. -/
theorem entry_exercisable (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape)
    (vs : List (Nat × Nat)) (reg : SyncReg) {a : Nat} {m : Mode}
    (h : CapAttr (spawnValEff s c ps ls vs) reg s.C.length a m) :
    ((spawnValEff s c ps ls vs).view s.C.length).ExercisableAt a m :=
  exercisable_of_capAttr (spawnVal_initial_parent s c ps ls vs).1 h

/-- **Entry of a new context by C4** (B7.2.2 [I/O]; C3, C4, C43): the same bridge for `spawn`
without value. -/
theorem entry_exercisable4 (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (reg : SyncReg)
    {a : Nat} {m : Mode} (h : CapAttr (spawnEff s c ps ls) reg s.C.length a m) :
    ((spawnEff s c ps ls).view s.C.length).ExercisableAt a m :=
  exercisable_of_capAttr (spawn_initial_parent s c ps ls).1 h

end Ern.ControlFlow.B7
