import Ern.ControlFlow.EvalClasses
import Ern.ConcurrencyModel.SafeTrace

/-!
# Evaluation model: the safe abstract interface

Exploratory formalization of the design text of the evaluation model, section B1.4.1.2. The design
text is not normative; the frozen specifications prevail.

B1.4.1.2 distinguishes three levels: the legality of the kernel, the legality of the safe abstract
interface, the admissibility of the safe execution.

* The kernel level is the successful step of the enriched instance, `EvalStep`: a transition of
  the reference machine under the type contracts (Spec 1 §66.3, §67.3).
* `SafeRestr`, `SafeStep`: the level of the safe abstract interface adds, on one step, the
  restrictions that the safe contracts state on a step: C22 (`EncapStep`), C42
  (`AtomicOrdinaryOK`) and the table of C35–C40 for an inherited `writeShared` (`InheritedOK`).
  They are predicates of the reference, unchanged; the datum of the provider metadata of C22.4,
  `ProviderMeta`, is a parameter. They are restrictions on steps, not a class: `Outcome3` and the
  preconditions of the kernel are unchanged.
* The third level is not restated: it is `SafeConcurrentTrace` of the reference on the projection
  of a run. `safeConcurrentTrace_local` relates it to the second level.
* `safeStep_kernel`: a success of the safe interface is a success of the kernel.
* `ctlRestriction_succ`, `safeRestr_obs`, `safeStep_obs`: the restriction that reads the successor
  has one verdict for all the successors of a request, whatever the observation.
* `read_ok_pre`, `write_ok_pre`: a successful ordinary read or write satisfies its type contract
  and the preconditions of Spec 1 §66 and §67.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## The level of the safe abstract interface (B1.4.1.2) -/

/-- The restrictions of the safe abstract interface on one step from `st` to `st'` with the label
`lbl` (B1.4.1.2): the six requirements of C22 (`EncapStep`: C22.1–C22.3 and C22.5, C22.4 with the
datum `pm` of the provider metadata, C22.6), the rule of C42 on an ordinary access to `Atomic`
storage, and the table of C35–C40 for an inherited `writeShared` (C51 item 2(e)). These are the
conditions of `SafeConcurrentTrace` that are stated on a single step. -/
def SafeRestr (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (st : RefState) (lbl : Label)
    (st' : RefState) : Prop :=
  EncapStep pm ks L st lbl st' ∧ AtomicOrdinaryOK ks st.1 lbl ∧ InheritedOK ks lbl

/-- A successful step of the safe abstract interface (B1.4.1.2): a successful step of the enriched
instance, the kernel level, whose inherited transition satisfies the restrictions `SafeRestr`. -/
def SafeStep (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r)
    (st st' : EState) : Prop :=
  EvalStep ks L K T D r c o st st' ∧ SafeRestr pm ks L st.1 (eLabel r c o) st'.1

/-- **B1.4.1.2**: a success of the safe abstract interface is a success of the kernel, with the
same successor: its projection is a transition of the reference machine. The statement gives
neither the equality of the two domains nor the soundness of the safe interface. Fragment: every
request. -/
theorem safeStep_kernel {pm : ProviderMeta} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : SafeStep pm ks L K T D r c o st st') :
    EvalStep ks L K T D r c o st st' ∧ LStep ks L (eLabel r c o) st.1 st'.1 :=
  ⟨h.1, h.1.2.1⟩

/-- C51: the conditions of `SafeConcurrentTrace`, the third level of B1.4.1.2, give the
restrictions of the second level on each step of its trace. -/
theorem safeConcurrentTrace_local {E U V S : Type} {pm : ProviderMeta} {R : CtlOrders}
    {σ : Nat → RefState} {lbls : List Label} {G : Events.Graph E Nat U V S} {Kev : StepEvents E}
    {A : AccessData G lbls Kev} (h : SafeConcurrentTrace pm ks L R σ lbls G Kev A) (i : Nat)
    (hi : i < lbls.length) :
    LStep ks L lbls[i] (σ i) (σ (i + 1)) ∧ SafeRestr pm ks L (σ i) lbls[i] (σ (i + 1)) :=
  ⟨(h.run i hi).2, (h.run i hi).1, h.ordinary i hi, h.inherited i hi⟩

/-! ## The restriction that reads the successor (B1.4.1.2; C22.4) -/

/-- **B1.4.1.2; C22.4**: the restriction that reads the successor of a step,
`ControllerRestriction`, has the same verdict for all the successors the reference machine allows
to a label: the machine allows one (`lstep_det`). Fragment: every label. -/
theorem ctlRestriction_succ (pm : ProviderMeta) {lbl : Label} {st st₁ st₂ : RefState}
    (h₁ : LStep ks L lbl st st₁) (h₂ : LStep ks L lbl st st₂) :
    ControllerRestriction pm L st lbl st₁ ↔ ControllerRestriction pm L st lbl st₂ := by
  rw [lstep_det h₁ h₂]

/-- **B1.4.1.2**: the restrictions of the safe abstract interface on the step of a request do not
depend on the observation: the labels of two observations differ only by the observed value or
the branch of a compare-and-exchange, which no restriction reads, and the inherited successor is
the same (`lstep_obs_state`). Fragment: every request, every pair of observations. -/
theorem safeRestr_obs (pm : ProviderMeta) (r : EReq) (c : Nat) (o o' : EObs ks K r)
    {s s₁ s₂ : RefState} (h₁ : LStep ks L (eLabel r c o) s s₁)
    (h₂ : LStep ks L (eLabel r c o') s s₂) (h : SafeRestr pm ks L s (eLabel r c o) s₁) :
    SafeRestr pm ks L s (eLabel r c o') s₂ := by
  have e := lstep_obs_state r c o o' h₁ h₂
  subst e
  cases r <;> exact h

/-- **B1.4.1.2**: a request that has a successful step of the safe abstract interface for one
observation has one for every observation of its domain. Fragment: every request. -/
theorem safeStep_obs (pm : ProviderMeta) (r : EReq) (c : Nat) (o o' : EObs ks K r) {st : EState}
    (h : ∃ st', SafeStep pm ks L K T D r c o st st') :
    ∃ st', SafeStep pm ks L K T D r c o' st st' := by
  obtain ⟨st₁, hk, hr⟩ := h
  obtain ⟨st₂, hk'⟩ := (eclass_obs (L := L) (T := T) (D := D) r c o o' st).1 ⟨st₁, hk⟩
  exact ⟨st₂, hk', safeRestr_obs pm r c o o' hk.2.1 hk'.2.1 hr⟩

/-! ## The ordinary read and write (Spec 1 §66, §67) -/

/-- **Spec 1 §66**: a successful ordinary read of the enriched instance satisfies its type
contract and the preconditions of §66 on the view of the executing context. The converse does not
hold for a contract that is not trivial. Fragment: every state, every contracts. -/
theorem read_ok_pre {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : EObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st') :
    T.readOK st.1 st.2 c a ls ∧ Read3Pre (st.1.1.view c) a ls := by
  refine ⟨h.1, ?_⟩
  have hs : LStep ks L (.kernel c (.read a ls)) st.1 st'.1 := h.2.1
  obtain ⟨⟨s, reg, ar⟩, V⟩ := st
  obtain ⟨⟨s', reg', ar'⟩, V'⟩ := st'
  cases hs with
  | kernel hk =>
    obtain ⟨o₃, hR, ho⟩ := hk
    have hR' : Guarded (Read3Pre (s.view c) a ls) (s.view c) o₃ := hR
    cases hR' with
    | ok hp => exact hp
    | reject => cases ho

/-- **Spec 1 §67**: a successful ordinary write of the enriched instance satisfies its type
contract and the preconditions of §67 on the view of the executing context. The converse does not
hold for a contract that is not trivial. Fragment: every state, every contracts. -/
theorem write_ok_pre {a c : Nat} {ls : List Nat} {w : KWritten (.write a ls)}
    {o : EObs ks K (.kernel (.write a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.write a ls) w) c o st st') :
    T.writeOK st.1 st.2 c a ls w ∧ Write3Pre (st.1.1.view c) a ls := by
  refine ⟨h.1, ?_⟩
  have hs : LStep ks L (.kernel c (.write a ls)) st.1 st'.1 := h.2.1
  obtain ⟨⟨s, reg, ar⟩, V⟩ := st
  obtain ⟨⟨s', reg', ar'⟩, V'⟩ := st'
  cases hs with
  | kernel hk =>
    obtain ⟨o₃, hR, ho⟩ := hk
    have hR' : Guarded (Write3Pre (s.view c) a ls) (write3Eff (s.view c) ls) o₃ := hR
    cases hR' with
    | ok hp => exact hp
    | reject => cases ho

end Ern.ControlFlow
