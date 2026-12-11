import Ern.ControlFlow.AcceptCentralChecks
import Ern.ControlFlow.ObsStoreObserved

/-!
# No uncovered effect on an observed leaf, at the request point

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4 and
section B1.7 (P34). The design text is not normative; the frozen specifications prevail.

* `NoUncoveredAt`: at a request point, in every state of the analysis state and for every
  successor, the request has no uncovered effect on an observed leaf. It is posed beside the
  formation contract of the judgment, which does not read the state. It is an explicit
  restriction of the fragment, not a rejection rule.
* `noUncoveredAt_of_ruleForm`: it holds, from every analysis state, for the requests of the
  forms of the instance rules. `noUncoveredAt_store_iff`: for the O8 `store` it holds exactly
  when the target is not observed or no state of the analysis state has a successor.
* `orun_observedFree`: the statement that consumes it along a run, from `step_observedFree`.
* `ACS.witness_noUncovered`: the request points and the runs of the bodies of the central
  witness; the creation prefix, whose context creations `step_observedFree` does not treat.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Def

variable (pm : ProviderMeta) (ks : KShared) [DecidablePred ks.toK.SharedMutable]
  (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV)

/-- **Named premise at the request point** (B1.4.1.4; B1.7, P34): in every state of the analysis
state `A`, and for every successor by the request of context `c`, the request has no uncovered
effect on an observed leaf (`NoUncoveredObservedEffect`). The formation contract of the judgment
reads the request only; this premise reads the pair of the analysis state and the request. It
restricts the fragment; it is not a rejection rule. -/
def NoUncoveredAt (c : Nat) (A : APred (safeInterface pm ks L K T D))
    (req : Env → ReqOf (safeInterface pm ks L K T D) .plain) : Prop :=
  ∀ e s, A e s → ∀ (o : OObs ks K (req e).1) (s' : EState),
    SafeObsStep pm ks L K T D (req e).1 c o s s' →
    NoUncoveredObservedEffect ks (req e).1 s.1 s'.1

end Def

/-- The forms of the requests of the instance rules (B1.7, P34): ordinary read, ordinary write,
write of a shared region, `readShared`, `store`, RMW and compare-and-exchange. -/
def EReq.ruleForm : EReq → Bool
  | .kernel (.read ..) _ => true
  | .kernel (.write ..) _ => true
  | .kernel (.writeShared ..) _ => true
  | .readShared .. => true
  | .store .. => true
  | .rmw .. => true
  | .cas .. => true
  | _ => false

/-- A request of a form of the instance rules has no uncovered effect on an observed leaf
(B1.4.1.4): none is an O8 `store`, a transfer, an `issue` or a by-value context creation. -/
theorem noUncovered_of_ruleForm {ks : KShared} {r : EReq} (h : r.ruleForm = true)
    (s s' : RefState) : NoUncoveredObservedEffect ks r s s' := by
  cases r with
  | kernel op w =>
    cases op <;>
      first
      | (unfold NoUncoveredObservedEffect; trivial)
      | (simp [EReq.ruleForm] at h)
  | _ =>
    first
    | (unfold NoUncoveredObservedEffect; trivial)
    | (simp [EReq.ruleForm] at h)

section Facts

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {c : Nat}
  {A : APred (safeInterface pm ks L K T D)}

/-- **`NoUncoveredAt` holds for the requests of the forms of the instance rules** (B1.4.1.4;
B1.7, P34), from every analysis state: the premise constrains none of them. -/
theorem noUncoveredAt_of_ruleForm {req : Env → ReqOf (safeInterface pm ks L K T D) .plain}
    (h : ∀ e, (req e).1.ruleForm = true) : NoUncoveredAt pm ks L K T D c A req :=
  fun e s _ _ s' _ => noUncovered_of_ruleForm (h e) s.1 s'.1

/-- **`NoUncoveredAt` for the O8 `store`** (B1.4.1.4; Spec 1 §65): it holds exactly when the
target is not an observed leaf, or no state of the analysis state has a successor by the
request. On an observed target it holds only where the request never succeeds. -/
theorem noUncoveredAt_store_iff {a p : Nat} :
    NoUncoveredAt pm ks L K T D c A (fun _ => ⟨.kernel (.store a p) (), rfl⟩) ↔
      (¬ Observed ks p ∨ ∀ e s, A e s →
        ∀ (o : OObs ks K (.kernel (.store a p) ())) (s' : EState),
          ¬ SafeObsStep pm ks L K T D (.kernel (.store a p) ()) c o s s') :=
  ⟨fun h =>
    if hp : Observed ks p then .inr fun e s hA o s' hs => (h e s hA o s' hs) hp else .inl hp,
    fun h e s hA o s' hs => h.elim id fun hn => absurd hs (hn e s hA o s')⟩

end Facts

section Chain

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- **The statement that consumes the premise along a run** (B1.4.1.4; C36; Spec 1 §65, §77):
when every operation step of a run of the instance is of a family that `domFam` treats and has no
uncovered effect on an observed leaf, the property that no observed leaf holds an active derived
authority is kept from the first state to the last. Each step is `step_observedFree`. Fragment:
no frame entry, allocation, context creation or transfer. -/
theorem orun_observedFree {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg')
    (hs : ∀ x ∈ obsRecs cfg.st tr, domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect ks x.req x.pre.1 x.post.1)
    (hf : ∀ l, Observed ks l → ¬ StoredAccess cfg.st.1.1 l) :
    ∀ l, Observed ks l → ¬ StoredAccess cfg'.st.1.1 l := by
  induction h with
  | nil => exact hf
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    cases l with
    | ctl c =>
      refine ih (fun x hx => hs x hx) ?_
      rw [estep_ctl_state hst.2 id]
      exact hf
    | fail c r o =>
      refine ih (fun x hx => hs x hx) ?_
      rw [estep_ctl_state hst.2 id]
      exact hf
    | op c r o w =>
      have he : ObsStep ks L K T D r c o cfg.st cfg₁.st := hst.2.op_state
      obtain ⟨hfam, hn⟩ := hs ⟨c, r, o, cfg.st, cfg₁.st⟩ (List.mem_cons_self ..)
      exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (step_observedFree he hfam hn hf)

end Chain

namespace ACS

/-- The holder of an authority is a frame. -/
def framed (y : Authority) : Bool :=
  match y.holder with
  | .frame _ => true
  | .place _ => false

/-- After the creations, no place holds an authority. -/
theorem cfgA_no_stored (l : Nat) : ¬ StoredAccess AWC.cfgA.st.1.1 l := by
  rintro ⟨b, -, hb⟩
  obtain ⟨y, hy, -, -, hh⟩ := storedBy_iff.1 hb
  have hall : (AWC.cfgA.st.1.1.A.all framed) = true := by decide +kernel
  have hfr := List.all_eq_true.1 hall y (List.mem_of_getElem? hy)
  unfold framed at hfr
  rw [hh] at hfr
  cases hfr

/-- **Witness: the premise at the request points of the central witness, and what consumes it**
(B1.4.1.4; B1.7, P34; C36). The four request points of the two accepted bodies satisfy
`NoUncoveredAt` from their analysis states: their requests are of the forms of the instance
rules. Every operation step of the runs of the bodies, with the observed value 0 and with the
observed value 1, has a request of these forms, hence no uncovered effect on an observed leaf,
and is of a family that `domFam` treats: `orun_observedFree` carries to the last state the
property that no observed leaf holds an active derived authority. The creation prefix is not in
its fragment: its two `derive` are of the family `keeps`, its two context creations of no treated
family; the property is read directly on the state after the creations, where no place holds an
authority. -/
theorem witness_noUncovered (pm : ProviderMeta) {v : Nat} (hv : v = 0 ∨ v = 1) :
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 1 A₁.inv
      (fun _ => ⟨.readShared 1 1 .acquire, rfl⟩) ∧
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 1 B₁.inv
      (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) ∧
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 2 A₂.inv
      (fun _ => ⟨.kernel (.read 2 [3]) (), rfl⟩) ∧
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 2 B₂.inv
      (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) ∧
    (∀ x ∈ obsRecs AWC.cfgA.st (AWC.restTr v), x.req.ruleForm = true ∧
      domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1) ∧
    (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop).map
      (fun x => domFam (eLabel x.req x.ctx x.obs.1)) = [.keeps, .keeps, .other, .other] ∧
    (∀ l, Observed kAtomic l → ¬ StoredAccess AWC.cfgA.st.1.1 l) ∧
    ∀ l, Observed kAtomic l → ¬ StoredAccess (fin v).st.1.1 l := by
  have hall : ((obsRecs AWC.cfgA.st (AWC.restTr v)).all fun x =>
      x.req.ruleForm && decide (domFam (eLabel x.req x.ctx x.obs.1) ≠ .other)) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  have hrecs : ∀ x ∈ obsRecs AWC.cfgA.st (AWC.restTr v), x.req.ruleForm = true ∧
      domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1 := fun x hx => by
    have h := List.all_eq_true.1 hall x hx
    rw [Bool.and_eq_true] at h
    exact ⟨h.1, of_decide_eq_true h.2, noUncovered_of_ruleForm h.1 _ _⟩
  refine ⟨noUncoveredAt_of_ruleForm fun _ => rfl, noUncoveredAt_of_ruleForm fun _ => rfl,
    noUncoveredAt_of_ruleForm fun _ => rfl, noUncoveredAt_of_ruleForm fun _ => rfl, hrecs,
    by decide +kernel, fun l _ => cfgA_no_stored l, ?_⟩
  have hrun : ERun (noRealFail AWC.I) AWC.R .localStop AWC.cfgA (AWC.restTr v) (fin v) :=
    IExec.erun_of_ok AWC.X (noRealFail AWC.I) AWC.R (rest_ok hv)
  generalize fin v = cfg' at hrun ⊢
  exact orun_observedFree hrun (fun x hx => (hrecs x hx).2) fun l _ => cfgA_no_stored l

end ACS

end Ern.ControlFlow
