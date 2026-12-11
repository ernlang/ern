import Ern.ControlFlow.AcceptGuar

/-!
# `Ready` established from the facts of an analysis state

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34) and section B1.4.1.2. The design text is not normative; the frozen specifications prevail.

On the safe instance a request is `Ready` as soon as it has one successful step
(`safe_not_reject`). The facts of an analysis state give that step:

* `read3Pre_of_facts`: the preconditions of an ordinary read (Spec 1 §66) on the view of the
  context, from the kernel invariant, `held`, `exer` and `init`; the usability of the leaves and
  the validity of their anchors follow from the invariant;
* `ready_read`, `ready_readShared`, `ready_store`: `Ready` for an ordinary read, a `readShared`
  (C37) and a `store` (C39), from the facts and the conditions of the request that no state
  enters;
* `ready_read_facts`, `ready_readShared_facts`, `ready_store_facts`: the same, the facts being
  read in a finite analysis state.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The preconditions of the kernel, from the facts -/

/-- What a context holds by its current frame is exercisable in `Observe` from that frame, when
the registry of synchronization entries is empty (Spec 1 §43, base case; C22.6). -/
theorem Held.exerFree_observe {s : SC} {reg : SyncReg} {a c : Nat} (h : Held s a c)
    (hreg : reg = []) : ExerFree s reg c a .observe := by
  obtain ⟨y, f, r, hs, hy, ha, hh⟩ := h.get
  refine .base (fun e he' => by rw [hreg] at he'; cases he') hy ha (.inl rfl) ?_
  rw [SC.view_top hs]; exact hh

/-- What a context holds by its current frame is exercisable in `Observe` on its view (Spec 1
§43, base case; C2). -/
theorem Held.exercisable {s : SC} {a c : Nat} (h : Held s a c) :
    (s.view c).ExercisableAt a .observe := by
  obtain ⟨y, f, r, hs, hy, ha, hh⟩ := h.get
  refine .base hy ha (.inl rfl) ?_
  rw [SC.view_top hs]; exact hh

/-- The leaves on which an authority held by the context has a present effective mode are usable
and their anchors are valid, on the view of the context, under the kernel invariant (Spec 1 §52,
§54; C2, C20). -/
theorem view_usable_deps {s : SC} {a c : Nat} (hk : KInvCA s) (h : Held s a c) {l : Nat}
    (he : effective s.flat a l ≠ none) :
    LeafOfUsable (s.view c) l ∧ DepsValid (s.view c) l := by
  obtain ⟨hw, hb, hnd, -, -⟩ := PreservationAux.view_facts hk (SC.live_of_stk h.1)
  have he' : effective (s.view c) a l ≠ none := by
    rw [effective_of_A (t := s.view c) (t' := s.flat) rfl]; exact he
  exact ⟨leafOfUsable_of_eff hw hnd he', depsValid_of_usable hw hb.2.2.1 (usable_of_eff hw hnd he').1⟩

/-- **The preconditions of an ordinary read, from the facts** (Spec 1 §66; B1.7, P31): the
kernel invariant, an authority held by the context, a present effective mode on each leaf, and
each leaf `Init`. -/
theorem read3Pre_of_facts {s : SC} {a c : Nat} {ls : List Nat} (hk : KInvCA s) (h : Held s a c)
    (he : ∀ l ∈ ls, Allows (effective s.flat a l) .observe) (hi : ∀ l ∈ ls, s.I l = .init) :
    Read3Pre (s.view c) a ls where
  usable := fun l hl => (view_usable_deps hk h (allows_present (he l hl))).1
  init := hi
  exercisable := h.exercisable
  effectivePresent := fun l hl => by
    rw [effective_of_A (t := s.view c) (t' := s.flat) rfl]; exact allows_present (he l hl)
  anchorsValid := fun l hl => (view_usable_deps hk h (allows_present (he l hl))).2

/-- **The O11 preconditions of a shared write, from the facts** (Spec 1 §68; B1.7, P31). -/
theorem writeSharedPre_of_facts {k : K} {s : SC} {a c : Nat} {ls : List Nat} (hk : KInvCA s)
    (h : Held s a c) (he : ∀ l ∈ ls, Allows (effective s.flat a l) .observe)
    (hsh : ∀ l ∈ ls, k.SharedMutable l) : WriteSharedPre k (s.view c) a ls where
  usable := fun l hl => (view_usable_deps hk h (allows_present (he l hl))).1
  shared := hsh
  exercisable := h.exercisable
  effectivePresent := fun l hl => by
    rw [effective_of_A (t := s.view c) (t' := s.flat) rfl]; exact allows_present (he l hl)
  depsValid := fun l hl => (view_usable_deps hk h (allows_present (he l hl))).2

/-- With no synchronization entry, no step touches a controller (C22.4). -/
theorem controllerRestriction_quiet {pm : ProviderMeta} {L : MutexLayout} {st st' : RefState}
    {lbl : Label} (hreg : st.2.1 = []) : ControllerRestriction pm L st lbl st' := by
  intro i hi
  rw [hreg] at hi
  cases hi

section Ready

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {A : Env → EState → Prop}

/-! ## `Ready` for each form (B1.7, P31) -/

/-- **`Ready` of an ordinary read, established** (B1.7, P31; Spec 1 §66; C22, C42). In every
state of the analysis state: the kernel invariant, the authority held by the context, a present
effective mode and `Init` on each leaf of the region, no synchronization entry. Conditions that
no state enters: no leaf of the region is `Atomic` (C42). The contract of the read (Spec 1
§66.3) is a premise on the analysis state, and so is an admissible observation. -/
theorem ready_read {a : Env → Nat} {ls : Env → List Nat}
    (hk : ∀ e s, A e s → KInvCA s.1.1) (hheld : ∀ e s, A e s → Held s.1.1 (a e) c)
    (hexer : ∀ e s, A e s → ∀ l ∈ ls e, Allows (effective s.1.1.flat (a e) l) .observe)
    (hinit : ∀ e s, A e s → ∀ l ∈ ls e, s.1.1.I l = .init)
    (hquiet : ∀ e s, A e s → s.1.2.1 = []) (hna : ∀ e, ∀ l ∈ ls e, ¬ AtomicLeaf ks l)
    (hT : ∀ e s, A e s → T.readOK s.1 s.2 c (a e) (ls e))
    (hdom : ∀ e s, A e s → ∃ o, dom (.kernel (.read (a e) (ls e)) ()) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls) := by
  intro e s hA
  obtain ⟨o, ho⟩ := hdom e s hA
  refine ⟨⟨o, ho⟩, fun o' _ => ?_⟩
  obtain ⟨⟨sc, reg, ar⟩, V⟩ := s
  have hp := read3Pre_of_facts (hk e _ hA) (hheld e _ hA) (hexer e _ hA) (hinit e _ hA)
  have hl : LStep ks L (.kernel c (.read (a e) (ls e))) (sc, reg, ar) (sc, reg, ar) :=
    LStep.kernel (s' := sc) ⟨.ok (sc.view c), Guarded.ok hp, rfl⟩
  exact safe_not_reject (pm := pm) (L := L) (T := T) (D := D) (c := c) (o := o)
    (st := ((sc, reg, ar), V))
    (st' := ((sc, reg, ar), updateVO ks D _ c o (sc, reg, ar) (sc, reg, ar) V))
    ⟨⟨hT e _ hA, hl, rfl⟩, ⟨trivial, controllerRestriction_quiet (hquiet e _ hA),
      (hheld e _ hA).exerFree_observe (hquiet e _ hA)⟩,
      fun l hl' ha => absurd ha (hna e l hl'), trivial⟩ o'

/-- **`Ready` of a `readShared`, established** (B1.7, P31; C37; C22). In every state of the
analysis state: the kernel invariant, the authority held by the context, a present effective mode
and `Init` on the unit, no synchronization entry. Conditions that no state enters: the unit is
`SharedMutable`, its discipline is `Atomic` of non-zero size, and the order is one of a load
(C37.3, C37.4, C40). An admissible observation is a premise. -/
theorem ready_readShared {a l : Env → Nat} {ord : Env → MemOrder}
    (hk : ∀ e s, A e s → KInvCA s.1.1) (hheld : ∀ e s, A e s → Held s.1.1 (a e) c)
    (hexer : ∀ e s, A e s → Allows (effective s.1.1.flat (a e) (l e)) .observe)
    (hinit : ∀ e s, A e s → s.1.1.I (l e) = .init) (hquiet : ∀ e s, A e s → s.1.2.1 = [])
    (hsh : ∀ e, ks.SharedMutable (l e))
    (hat : ∀ e, ∃ sz al, ks.SharedDiscipline (l e) = some (.atomic sz al))
    (hnz : ∀ e, ¬ ZeroAtomic ks (l e)) (hord : ∀ e, LoadOrderOK (ord e))
    (hdom : ∀ e s, A e s → ∃ o, dom (.readShared (a e) (l e) (ord e)) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord) := by
  intro e s hA
  obtain ⟨o, ho⟩ := hdom e s hA
  refine ⟨⟨o, ho⟩, fun o' _ => ?_⟩
  obtain ⟨⟨sc, reg, ar⟩, V⟩ := s
  have hp : ReadSharedPre ks sc c (a e) (l e) (ord e) :=
    ⟨read3Pre_of_facts (hk e _ hA) (hheld e _ hA)
      (fun l' hl' => by obtain rfl := List.mem_singleton.1 hl'; exact hexer e _ hA)
      (fun l' hl' => by obtain rfl := List.mem_singleton.1 hl'; exact hinit e _ hA),
      hsh e, hat e, hnz e, hord e⟩
  have hl : LStep ks L (.readShared c (a e) (l e) (ord e) o.1.1) (sc, reg, ar) (sc, reg, ar) :=
    LStep.readShared (Guarded.ok hp)
  exact safe_not_reject (pm := pm) (L := L) (T := T) (D := D) (c := c) (o := o)
    (st := ((sc, reg, ar), V))
    (st' := ((sc, reg, ar), updateVO ks D _ c o (sc, reg, ar) (sc, reg, ar) V))
    ⟨⟨trivial, hl, rfl⟩, ⟨trivial, controllerRestriction_quiet (hquiet e _ hA),
      (hheld e _ hA).exerFree_observe (hquiet e _ hA)⟩, trivial, trivial⟩ o'

/-- **`Ready` of a `store`, established** (B1.7, P31; C39; Spec 1 §68; C22). In every state of
the analysis state: the kernel invariant, the authority held by the context, a present effective
mode on each leaf of the region, no synchronization entry. Conditions that no state enters: the
leaves of the region are `SharedMutable` and the region and its order follow the table of
C35–C40. An admissible observation is a premise. -/
theorem ready_store {a : Env → Nat} {ls : Env → List Nat} {ord : Env → Option MemOrder}
    {w : Env → Nat → Nat}
    (hk : ∀ e s, A e s → KInvCA s.1.1) (hheld : ∀ e s, A e s → Held s.1.1 (a e) c)
    (hexer : ∀ e s, A e s → ∀ l ∈ ls e, Allows (effective s.1.1.flat (a e) l) .observe)
    (hquiet : ∀ e s, A e s → s.1.2.1 = []) (hsh : ∀ e, ∀ l ∈ ls e, ks.SharedMutable l)
    (hdis : ∀ e, WriteDisciplineOK ks (ls e) (ord e) .store)
    (hdom : ∀ e s, A e s → ∃ o, dom (.store (a e) (ls e) (ord e) (w e)) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w) := by
  intro e s hA
  obtain ⟨o, ho⟩ := hdom e s hA
  refine ⟨⟨o, ho⟩, fun o' _ => ?_⟩
  obtain ⟨⟨sc, reg, ar⟩, V⟩ := s
  have hp : WriteSharedCPre ks sc c (a e) (ls e) (ord e) .store :=
    ⟨writeSharedPre_of_facts (hk e _ hA) (hheld e _ hA) (hexer e _ hA) (hsh e), hdis e,
      fun hne => absurd rfl hne⟩
  have hl : LStep ks L (.writeShared c (a e) (ls e) (ord e) .store) (sc, reg, ar)
      (writeSharedCEff sc c (ls e), reg, ar) := LStep.writeShared (Guarded.ok hp)
  exact safe_not_reject (pm := pm) (L := L) (T := T) (D := D) (c := c) (o := o)
    (st := ((sc, reg, ar), V))
    (st' := ((writeSharedCEff sc c (ls e), reg, ar),
      updateVO ks D _ c o (sc, reg, ar) (writeSharedCEff sc c (ls e), reg, ar) V))
    ⟨⟨trivial, hl, rfl⟩, ⟨trivial, controllerRestriction_quiet (hquiet e _ hA),
      (hheld e _ hA).exerFree_observe (hquiet e _ hA)⟩, trivial, trivial⟩ o'

/-! ## The facts of each form, read in a finite analysis state -/

variable {K' : TyContract}

/-- **The facts that make an ordinary read `Ready`** (B1.7, P31): `held a c`, `quiet`, and for
each leaf of the region `exer a Observe l` and `init l`. -/
theorem ready_read_facts {fs : SState K'} {a : Nat} {ls : List Nat}
    (hh : SFact.ref (.held a c) ∈ fs) (hq : SFact.ref .quiet ∈ fs)
    (hl : ∀ l ∈ ls, SFact.ref (.exer a .observe l) ∈ fs ∧ SFact.ref (.init l) ∈ fs)
    (hna : ∀ l ∈ ls, ¬ AtomicLeaf ks l)
    (hT : ∀ e s, fs.inv e s → T.readOK s.1 s.2 c a ls)
    (hdom : ∀ e s, fs.inv e s → ∃ o, dom (.kernel (.read a ls) ()) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
      (readReq ks L K T D (fun _ => a) (fun _ => ls)) :=
  ready_read (fun _ _ h => h.1) (fun _ _ h => h.2 _ hh) (fun _ _ h l hl' => h.2 _ (hl l hl').1)
    (fun _ _ h l hl' => h.2 _ (hl l hl').2) (fun _ _ h => h.2 _ hq) (fun _ => hna) hT hdom

/-- **The facts that make a `readShared` `Ready`** (B1.7, P31): `held a c`, `quiet`,
`exer a Observe l` and `init l`. -/
theorem ready_readShared_facts {fs : SState K'} {a l : Nat} {ord : MemOrder}
    (hh : SFact.ref (.held a c) ∈ fs) (hq : SFact.ref .quiet ∈ fs)
    (he : SFact.ref (.exer a .observe l) ∈ fs) (hi : SFact.ref (.init l) ∈ fs)
    (hsh : ks.SharedMutable l) (hat : ∃ sz al, ks.SharedDiscipline l = some (.atomic sz al))
    (hnz : ¬ ZeroAtomic ks l) (hord : LoadOrderOK ord)
    (hdom : ∀ e s, fs.inv e s → ∃ o, dom (.readShared a l ord) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
      (sharedReq ks L K T D (fun _ => a) (fun _ => l) (fun _ => ord)) :=
  ready_readShared (fun _ _ h => h.1) (fun _ _ h => h.2 _ hh) (fun _ _ h => h.2 _ he)
    (fun _ _ h => h.2 _ hi) (fun _ _ h => h.2 _ hq) (fun _ => hsh) (fun _ => hat) (fun _ => hnz)
    (fun _ => hord) hdom

/-- **The facts that make a `store` `Ready`** (B1.7, P31): `held a c`, `quiet`, and for each
leaf of the region `exer a Observe l`. No fact on initialization: a `store` reads no content. -/
theorem ready_store_facts {fs : SState K'} {a : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w : Env → Nat → Nat}
    (hh : SFact.ref (.held a c) ∈ fs) (hq : SFact.ref .quiet ∈ fs)
    (hl : ∀ l ∈ ls, SFact.ref (.exer a .observe l) ∈ fs)
    (hsh : ∀ l ∈ ls, ks.SharedMutable l) (hdis : WriteDisciplineOK ks ls ord .store)
    (hdom : ∀ e s, fs.inv e s → ∃ o, dom (.store a ls ord (w e)) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
      (storeReq ks L K T D (fun _ => a) (fun _ => ls) (fun _ => ord) w) :=
  ready_store (fun _ _ h => h.1) (fun _ _ h => h.2 _ hh) (fun _ _ h l hl' => h.2 _ (hl l hl'))
    (fun _ _ h => h.2 _ hq) (fun _ => hsh) (fun _ => hdis) hdom

end Ready

end Ern.ControlFlow
