import Ern.ControlFlow.IdRenaming
import Ern.ControlFlow.ObsWitnessSafe
import Ern.ControlFlow.ReorderWitnesses

/-!
# Witnesses of the renaming of the identities of authorities

Exploratory formalization of the design text of the evaluation model, section B1.5, P26. The
design text is not normative; the frozen specifications prevail.

* `witness_idsBound_init`: the premise `IdsBound` holds on the initial state.
* `witness_idsBound_necessary`: on a state with a dependency that names no authority of the
  state, the conclusion of `scRen_swap` fails. The state is not shown to be reachable.
* `witness_derive_orders_equiv`: two contexts each derive an authority, from two authorities
  of disjoint footprints; both orders are steps from one configuration, and the two last
  configurations are related by the transposition of the two new identities. The configuration
  is the one a run reaches with its dependencies replaced by the empty ones: the dependencies
  of the configuration of the run are not computed here.
* `witness_identity_compare`: a context compares by `<` the identity it derived and the
  identity another context derived and wrote in a leaf; it takes one branch in one order of
  the two `derive` and the other branch in the other order.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Rename Ern.ConcurrencyModel

/-! ## Helpers -/

/-- The projected label of an operation step of the instance. -/
def opLabel {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}
    {D : DeferredV} : StepLabel (obsInterface ks L K T D) → Option Label
  | .op c r o _ => some (eLabel r c o.1)
  | _ => none

/-- A step whose projected label is a `derive` is an operation step of that request. -/
theorem opLabel_derive {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}
    {D : DeferredV} {l : StepLabel (obsInterface ks L K T D)} {c a : Nat} {rg : List Nat}
    {m : Mode} (h : opLabel l = some (.kernel c (.derive a rg m))) :
    ∃ o w, l = .op c (.kernel (.derive a rg m) ()) o w := by
  cases l with
  | ctl _ => cases h
  | fail _ _ _ => cases h
  | op c' r o w =>
    have h' : eLabel r c' o.1 = .kernel c (.derive a rg m) := Option.some.inj h
    cases r with
    | kernel op u =>
      have h'' : Label.kernel c' op = .kernel c (.derive a rg m) := h'
      injection h'' with e₁ e₂
      subst e₁ e₂
      cases u
      exact ⟨o, w, rfl⟩
    | _ => cases h'

/-- A run of two steps. -/
theorem erun_two {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg')
    (hl : tr.length = 2) :
    ∃ l₁ m l₂, tr = [(l₁, m), (l₂, cfg')] ∧ EStep P R cfg l₁ m ∧ EStep P R m l₂ cfg' := by
  cases h with
  | nil => cases hl
  | cons hs h' =>
    cases h' with
    | nil => cases hl
    | cons hs' h'' =>
      cases h'' with
      | nil => exact ⟨_, _, _, rfl, hs.2, hs'.2⟩
      | cons _ _ => cases hl

/-- The Boolean check of the origins of `IdsBound`. -/
theorem origins_of_check {s : SC}
    (h : s.A.all (fun y => y.origin.all fun o => decide (o < s.A.length)) = true) (x : Nat)
    (y : Authority) (o : Nat) (hy : s.A[x]? = some y) (ho : y.origin = some o) :
    o < s.A.length := by
  have hm := List.all_eq_true.1 h y (List.mem_of_getElem? hy)
  rw [ho] at hm
  exact of_decide_eq_true hm

/-! ## The premise `IdsBound` (Spec 1 §42, §44, §47, §49.5) -/

/-- **Witness: `IdsBound` on the initial state** (Spec 1 §47). -/
theorem witness_idsBound_init : IdsBound (SC.ofS3 (S3.init atomicStatics)) :=
  ⟨origins_of_check (by decide +kernel), fun _ _ hx => (by cases hx)⟩

/-- The initial state with a dependency of the place 0 on the identity 1, which names no
authority of the state. -/
def danglingDep : SC :=
  { SC.ofS3 (S3.init atomicStatics) with D := fun q => if q = 0 then [1] else [] }

/-- **Witness: `IdsBound` is necessary to `scRen_swap`** (B1.5, P26). The state `danglingDep`
has one authority and its origins name authorities of the state; a dependency names the
identity 1. With two more authorities of origin 0, the two orders are not related by the
transposition of the identities 1 and 2: the dependency names the first new authority in both
states. The state is not shown to be reachable. -/
theorem witness_idsBound_necessary (y₁ y₂ : Authority) :
    danglingDep.A.length = 1 ∧
    (∀ (x : Nat) (y : Authority) (o : Nat), danglingDep.A[x]? = some y → y.origin = some o →
      o < danglingDep.A.length) ∧
    ¬ IdsBound danglingDep ∧
    ¬ SCRen (swapRen 1 2) { danglingDep with A := danglingDep.A ++ [y₁, y₂] }
      { danglingDep with A := danglingDep.A ++ [y₂, y₁] } := by
  refine ⟨by decide +kernel, origins_of_check (by decide +kernel), fun h => ?_, fun h => ?_⟩
  · have h1 : 1 < danglingDep.A.length := h.deps 0 1 (List.mem_singleton.2 rfl)
    have h2 : danglingDep.A.length = 1 := by decide +kernel
    rw [h2] at h1
    exact absurd h1 (by decide)
  · have h1 : (swapRen 1 2).f 1 ∈ [1] := (h.mem_D 0 1).2 (List.mem_singleton.2 rfl)
    have h2 : (swapRen 1 2).f 1 = 2 := swapNat_left 1 2
    rw [h2] at h1
    exact absurd (List.mem_singleton.1 h1) (by decide)

/-! ## Two `derive` of two contexts in both orders (B1.5, P26; Spec 1 §60) -/

namespace IRW

/-- The bounds of the contract. -/
abbrev ty : Nat → Nat := OWMixed.ty
/-- The deferred effect of the instance, with the identity as passive representation. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance on the bounds `ty`. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK ty)
/-- The instance. -/
abbrev I : OpInterface := owI ty T D

/-- The creator derives an authority over the leaf 1 and an authority over the leaf 3, and gives
one to each of two contexts. Context 1 derives an authority over the leaf 1 from the first,
context 2 an authority over the leaf 3 from the second: the footprints of the two sources are
disjoint. Each binds the identity it receives to its variable 0. -/
def prog : Prog I :=
  bseq [owOp ty T D (.kernel (.derive 0 [1] .observe) ()),
    owOp ty T D (.kernel (.derive 0 [3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (owOp ty T D (.kernel (.derive 1 [1] .observe) ()) (x := some 0)) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (owOp ty T D (.kernel (.derive 2 [3] .observe) ()) (x := some 0)) (some 1)]

/-- The configuration the run of the creator reaches: the two contexts are created and each is
in front of its `derive`. -/
def base : Config I :=
  owFinal ty T D OW42.V0 prog (List.replicate 10 (owMv ty T D 0)) .localStop

/-- The configuration of the witness: `base` with the empty dependencies. -/
def cfg₀ : Config I :=
  ⟨(({ base.st.1.1 with D := fun _ => [] }, base.st.1.2), base.st.2), base.threads⟩

/-- The executable check of the instance. -/
abbrev X : IExec I := obsIExec kAtomic mutexLayout (rawK (gK ty)) T D
/-- The result function of the instance. -/
abbrev R : ResultFn I := obsResult kAtomic mutexLayout (rawK (gK ty)) T D

/-- One step of each context; context 2 first when `rev`. -/
def ms (rev : Bool) : List (Move I) :=
  if rev then [owMv ty T D 2, owMv ty T D 1] else [owMv ty T D 1, owMv ty T D 2]

/-- The trace from `cfg₀`. -/
def tr (rev : Bool) : List (StepLabel I × Config I) :=
  X.etrace (noRealFail I) R .localStop cfg₀ (ms rev)
/-- The last configuration. -/
def fin (rev : Bool) : Config I := X.efinal (noRealFail I) R .localStop cfg₀ (ms rev)

/-- The marked positions: the variable 0 of the contexts 1 and 2; no leaf. -/
def mk : IdMarks := ⟨fun c x => decide ((c = 1 ∨ c = 2) ∧ x = 0), fun _ => false⟩

end IRW

/-- **Witness: two `derive` of two contexts in both orders lead to equivalent configurations**
(B1.5, P26; Spec 1 §60; C2). From `IRW.cfg₀`, the executor follows the step of context 1 then
that of context 2, and the two steps in the other order; the sources of the two `derive` are
two authorities of disjoint footprints. The state has three authorities and
satisfies `IdsBound`. The identity a context receives is 3 when its `derive` is first and 4
otherwise. The two last configurations are related by the transposition of the identities 3
and 4, for the marked variable 0 of each of the two contexts, and they are equivalent: the
transposition fixes the three authorities of the state. -/
theorem witness_derive_orders_equiv :
    IRW.X.eok (noRealFail IRW.I) IRW.R .localStop IRW.cfg₀ (IRW.ms false) = true ∧
    IRW.X.eok (noRealFail IRW.I) IRW.R .localStop IRW.cfg₀ (IRW.ms true) = true ∧
    ((IRW.tr false).map fun x => opLabel x.1) =
      [some (.kernel 1 (.derive 1 [1] .observe)), some (.kernel 2 (.derive 2 [3] .observe))] ∧
    ((IRW.tr true).map fun x => opLabel x.1) =
      [some (.kernel 2 (.derive 2 [3] .observe)), some (.kernel 1 (.derive 1 [1] .observe))] ∧
    IRW.cfg₀.st.1.1.A.length = 3 ∧ IdsBound IRW.cfg₀.st.1.1 ∧
    (IRW.fin false).envAt 1 0 = some 3 ∧ (IRW.fin false).envAt 2 0 = some 4 ∧
    (IRW.fin true).envAt 1 0 = some 4 ∧ (IRW.fin true).envAt 2 0 = some 3 ∧
    CfgRen (swapRen 3 4) IRW.mk (IRW.fin false) (IRW.fin true) ∧
    CfgEquiv 3 IRW.mk (IRW.fin false) (IRW.fin true) := by
  have okA : IRW.X.eok (noRealFail IRW.I) IRW.R .localStop IRW.cfg₀ (IRW.ms false) = true := by
    decide +kernel
  have okB : IRW.X.eok (noRealFail IRW.I) IRW.R .localStop IRW.cfg₀ (IRW.ms true) = true := by
    decide +kernel
  have labA : ((IRW.tr false).map fun x => opLabel x.1) =
      [some (.kernel 1 (.derive 1 [1] .observe)), some (.kernel 2 (.derive 2 [3] .observe))] := by
    decide +kernel
  have labB : ((IRW.tr true).map fun x => opLabel x.1) =
      [some (.kernel 2 (.derive 2 [3] .observe)), some (.kernel 1 (.derive 1 [1] .observe))] := by
    decide +kernel
  have hlen : IRW.cfg₀.st.1.1.A.length = 3 := by decide +kernel
  have hb : IdsBound IRW.cfg₀.st.1.1 :=
    ⟨origins_of_check (by decide +kernel), fun _ _ hx => (by cases hx)⟩
  have runA : ERun (noRealFail IRW.I) IRW.R .localStop IRW.cfg₀ (IRW.tr false) (IRW.fin false) :=
    IExec.erun_of_ok _ _ _ okA
  have runB : ERun (noRealFail IRW.I) IRW.R .localStop IRW.cfg₀ (IRW.tr true) (IRW.fin true) :=
    IExec.erun_of_ok _ _ _ okB
  obtain ⟨l₁, m₁, l₂, eA, sA₁, sA₂⟩ := erun_two runA (by decide +kernel)
  obtain ⟨l₁', m₂, l₂', eB, sB₁, sB₂⟩ := erun_two runB (by decide +kernel)
  rw [eA] at labA
  rw [eB] at labB
  have a1 : opLabel l₁ = some (.kernel 1 (.derive 1 [1] .observe)) := by injection labA
  have a2 : opLabel l₂ = some (.kernel 2 (.derive 2 [3] .observe)) := by
    injection labA with _ t; injection t
  have b1 : opLabel l₁' = some (.kernel 2 (.derive 2 [3] .observe)) := by injection labB
  have b2 : opLabel l₂' = some (.kernel 1 (.derive 1 [1] .observe)) := by
    injection labB with _ t; injection t
  obtain ⟨o₁, w₁, rfl⟩ := opLabel_derive a1
  obtain ⟨o₂, w₂, rfl⟩ := opLabel_derive a2
  obtain ⟨o₂', w₂', rfl⟩ := opLabel_derive b1
  obtain ⟨o₁', w₁', rfl⟩ := opLabel_derive b2
  have bn : (IRW.cfg₀.thr 1).bind Thread.binder = some 0 ∧
      (IRW.cfg₀.thr 2).bind Thread.binder = some 0 := by decide +kernel
  have ev : IRW.cfg₀.envAt 1 0 = some 0 ∧ IRW.cfg₀.envAt 2 0 = some 0 := by decide +kernel
  have hren := derive_orders_cfgRen (mk := IRW.mk) (c₁ := 1) (c₂ := 2) (by decide) sA₁ sA₂ sB₁
    sB₂ hb
    (fun th y ht hy => by
      have h := bn.1
      rw [ht] at h
      have e : y = 0 := Option.some.inj (hy.symm.trans h)
      subst e
      rfl)
    (fun th y ht hy => by
      have h := bn.2
      rw [ht] at h
      have e : y = 0 := Option.some.inj (hy.symm.trans h)
      subst e
      rfl)
    (fun c th x ht hm => by
      obtain ⟨hc, rfl⟩ := of_decide_eq_true hm
      rw [hlen]
      rcases hc with rfl | rfl
      · have h := ev.1
        unfold Config.envAt at h
        rw [ht] at h
        have e : th.env 0 = 0 := Option.some.inj h
        rw [e]
        decide
      · have h := ev.2
        unfold Config.envAt at h
        rw [ht] at h
        have e : th.env 0 = 0 := Option.some.inj h
        rw [e]
        decide)
    (fun _ _ hm => (by cases hm))
  rw [hlen] at hren
  exact ⟨okA, okB, by decide +kernel, by decide +kernel, hlen, hb, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, hren,
    ⟨swapRen 3 4, fun x hx => swapNat_of_ne (Nat.ne_of_lt hx) (Nat.ne_of_lt (Nat.lt_succ_of_lt hx)),
      hren⟩⟩

/-! ## A comparison of two identities by `<` (B1.5, P26) -/

namespace WCmp

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The creator derives an authority over the leaf 1 and two authorities over the leaf 3. It
gives the first and the third to context 1, and the second to context 2. Context 1 derives an
authority over the leaf 1 from the first, binds its identity and writes it in the leaf 3 through
the third. Context 2 derives an authority over the leaf 3 from the second, binds its identity to
the variable 0, reads the leaf 3 into the variable 1, and compares the two variables by `<`: it
reads the leaf 3 again when the first is below the second. The footprints of the sources of the
two `derive` of the contexts are disjoint. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [3] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1, 3] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.kernel (.derive 1 [1] .observe) ()) (x := some 0),
        .op (fun e => ⟨.store 3 [3] none (fun _ => e 0), rfl⟩) (fun e => e 0) none .trap])
      (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.kernel (.derive 2 [3] .observe) ()) (x := some 0),
        gop ty0 T D (.kernel (.read 2 [3]) ()) (x := some 1),
        .ite (fun e => decide (e 0 < e 1)) (gop ty0 T D (.kernel (.read 2 [3]) ())) .skip])
      (some 1)]

/-- The schedule: the creator; the `derive` of each context, that of context 2 first when
`rev`; the write of context 1; the read, the comparison and the branch of context 2. -/
def sched (rev : Bool) : List (Move (gI ty0 T D)) :=
  (List.replicate 13 0 ++ (if rev then [2, 2, 1, 1] else [1, 1, 2, 2]) ++
    [1, 1, 2, 2, 2, 2, 2, 2]).map fun c => gmv ty0 T D c

/-- The trace. -/
abbrev tr (rev : Bool) := gTrace ty0 T D bV0 prog (sched rev) .localStop
/-- The last configuration. -/
abbrev fin (rev : Bool) := gFinal ty0 T D bV0 prog (sched rev) .localStop

end WCmp

set_option maxHeartbeats 4000000 in
/-- **Witness: a comparison of two identities by `<` separates the two orders** (B1.5, P26;
Spec 1 §60). The executor follows both schedules, which differ by the order of the `derive` of
context 1 and of the `derive` of context 2, from sources of disjoint footprints. The identities
of context 2, its own and the one it reads, are 5 and 4 in one order and 4 and 5 in the other:
the transposition of the two new identities sends one pair to the other. The comparison by `<`
takes the second branch in the first order and the first branch in the other: the trace of the
other order has one more read. A program that orders two identities is not kept by the
renaming. -/
theorem witness_identity_compare :
    gOk ty0 WCmp.T WCmp.D bV0 WCmp.prog (WCmp.sched false) .localStop = true ∧
    gOk ty0 WCmp.T WCmp.D bV0 WCmp.prog (WCmp.sched true) .localStop = true ∧
    (eprojLabels (WCmp.tr false)).take 5 = (eprojLabels (WCmp.tr true)).take 5 ∧
    ((eprojLabels (WCmp.tr false)).drop 5).take 2 =
      [.kernel 1 (.derive 1 [1] .observe), .kernel 2 (.derive 2 [3] .observe)] ∧
    ((eprojLabels (WCmp.tr true)).drop 5).take 2 =
      [.kernel 2 (.derive 2 [3] .observe), .kernel 1 (.derive 1 [1] .observe)] ∧
    (WCmp.fin false).envAt 2 0 = some 5 ∧ (WCmp.fin false).envAt 2 1 = some 4 ∧
    (WCmp.fin true).envAt 2 0 = some 4 ∧ (WCmp.fin true).envAt 2 1 = some 5 ∧
    (eprojLabels (WCmp.tr false)).drop 7 =
      [.writeShared 1 3 [3] none .store, .kernel 2 (.read 2 [3])] ∧
    (eprojLabels (WCmp.tr true)).drop 7 =
      [.writeShared 1 3 [3] none .store, .kernel 2 (.read 2 [3]), .kernel 2 (.read 2 [3])] := by
  decide +kernel

end Ern.ControlFlow
