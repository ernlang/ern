import Ern.ControlFlow.EvalControl

/-!
# Evaluation model: local soundness on the enriched instance, and prior writes

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7, with B1.1.9. The design text is not normative; the frozen specifications prevail.

* `ESoundAll`, `EPriorWrite`, `ESoundPriorWrite` (B1.1.9): the local soundness over all the
  pre-executions and the device of the prior writes, stated again on the enriched instance. Those
  of the control infrastructure are on the reference interface and are not changed.
* `WriteCovered` (C27, C31): a named premise, the write of a unit by a step has an event with a
  write component.
* `overwritten_read` (C34.2, C34.4, C34.5): in a consistent graph, a read does not read a
  modification that another modification of the same unit follows in `po` before the read.
* `prior_write_unjustified` (B1.4.1.4; C34): a trace whose read observes the content of an
  overwritten write of its own context has no consistent graph with the correspondence of values.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## Local soundness on the enriched instance (B1.1.9) -/

/-- Local soundness over all the enriched pre-executions (B1.1.9): no pre-execution of the
program, whatever its observations, reaches a pending request of class `reject`. -/
def ESoundAll (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) : Prop :=
  ∀ tr cfg, EPreExec P R pol statics V₀ p tr cfg → ∀ c, ¬ cfg.PendingReject c

/-- Each value that a step observes on a leaf is one that an earlier step of the trace wrote on
the same leaf. A device of this formalization for B1.1.9: it follows the order of the trace,
which is not a memory order (C26). -/
def EPriorWrite (steps : List (OpStep ks K)) : Prop :=
  ∀ (j : Nat) (x : OpStep ks K) (l v : Nat), steps[j]? = some x →
    x.req.obsAt x.obs l = some v →
    ∃ (i : Nat) (y : OpStep ks K), i < j ∧ steps[i]? = some y ∧ y.req.written y.obs l = some v

/-- Local soundness over the enriched pre-executions that satisfy `EPriorWrite` (B1.1.9; an
intermediate device). -/
def ESoundPriorWrite (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) : Prop :=
  ∀ tr cfg, EPreExec P R pol statics V₀ p tr cfg →
    EPriorWrite (opSteps (evalInit ks L K T D statics V₀ p).st tr) → ∀ c, ¬ cfg.PendingReject c

/-- `ESoundAll` implies `ESoundPriorWrite`: the second ranges over fewer pre-executions. -/
theorem ESoundAll.priorWrite {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (evalInterface ks L K T D)} (h : ESoundAll P R pol statics V₀ p) :
    ESoundPriorWrite P R pol statics V₀ p := fun tr cfg hp _ => h tr cfg hp

/-! ## A read does not read an overwritten write (C34) -/

section Graph

variable {E U V S : Type} {G : Events.Graph E Nat U V S}

/-- **C34.2, C34.4, C34.5**: in an `EventConsistent` graph, a read of a unit does not read by `rf`
a modification `w₁` when another modification `w₂` of the unit is after `w₁` and before the read
in `hb`. -/
theorem overwritten_read (hc : G.EventConsistent) {w₁ w₂ r : E} {u : U} (h₁ : G.ModOn w₁ u)
    (h₂ : G.ModOn w₂ u) (hb₁ : G.HB w₁ w₂) (hb₂ : G.HB w₂ r) (hrf : G.rf w₁ r) : False := by
  obtain ⟨-, hmo, -, hcoh, hirr, -, -⟩ := hc
  have hne : w₁ ≠ w₂ := fun e => hirr w₁ (e ▸ hb₁)
  rcases (hmo.2 u).2.2 w₁ w₂ h₁ h₂ hne with h | h
  · have hne' : r ≠ w₂ := fun e => hirr w₂ (e ▸ hb₂)
    exact hcoh w₂ r hb₂ (.inr (.single (.inr (.inr ⟨⟨w₁, hrf, h⟩, hne'⟩))))
  · exact hcoh w₁ w₂ hb₁ (.inr (.single (.inr (.inl h))))

end Graph

/-! ## A trace with prior writes that no graph justifies (B1.4.1.4; C34) -/

section Unjustified

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}

/-- Named premise (C27, C31; B1.4.7): the write of a unit by a step has an event with a write
component. The conditions of the reference go from the event to the step (`StepOrders`), not from
the content the step writes to the event. -/
def WriteCovered (ks : KShared) (steps : List (OpStep ks K)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop :=
  ∀ (i : Nat) (x : OpStep ks K) (l v : Nat), steps[i]? = some x → x.req.units ks = [l] →
    x.req.written x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valW e = some v'

/-- An event with a value written writes (C31). -/
theorem writes_of_valW {e : E} {v : Nat} (h : G.valW e = some v) : G.Writes e := by
  unfold Graph.valW at h
  unfold Graph.Writes Graph.kind?
  cases ha : G.acc? e with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    cases a with
    | atomic u o k => cases k <;> first | exact ⟨_, rfl, trivial⟩ | cases h
    | unit u k => cases k <;> first | exact ⟨_, rfl, trivial⟩ | cases h
    | plain r k => cases h

/-- **B1.4.1.4; C34**: a trace that the prior writes accept and that no graph justifies. Steps
`i < k < j` of one context access one `Atomic` leaf `l` of nonzero size; `i` writes `v`, `k`
writes on `l`, `j` observes `v`, and `i` is the only step that writes `v` on its unit. Then no
`EventConsistent` graph has the correspondence of the reference and of values with the trace,
when the events cover the accesses and no initial write has the value `v`. -/
theorem prior_write_unjustified {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {steps : List (OpStep ks K)} {i k j l v v' : Nat} {yi yk x : OpStep ks K}
    {ak aj : LeafAccess}
    (hi : steps[i]? = some yi) (hk : steps[k]? = some yk) (hj : steps[j]? = some x)
    (hik : i < k) (hkj : k < j) (hci : yi.ctx = yk.ctx) (hck : yk.ctx = x.ctx)
    (huk : yk.req.units ks = [l]) (huj : x.req.units ks = [l])
    (hwk : yk.req.written yk.obs l = some v') (hobs : x.req.obsAt x.obs l = some v)
    (honly : ∀ m z, steps[m]? = some z → z.req.units ks = [l] →
      z.req.written z.obs l = some v → m = i)
    (hat : AtomicLeaf ks l) (hnz : ¬ ZeroAtomic ks l)
    (hak : StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) k ak)
    (haj : StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) j aj)
    (hlk : ak.leaf = l) (hlj : aj.leaf = l)
    (hcons : G.EventConsistent)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ) (hwc : WriteCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hinit : ∀ w, init w = true → G.valW w ≠ some v) : False := by
  have hmem : ∀ {i : Nat} {x : OpStep ks K}, steps[i]? = some x → x ∈ steps :=
    fun h => List.mem_of_getElem? h
  obtain ⟨d, vr, hd, hvr⟩ := hoc j x l v hj huj hobs
  obtain ⟨b, vb, hb, hvb⟩ := hwc k yk l v' hk huk hwk
  have hvv := (hvc j x d l hj hd huj).1 vr hvr
  rw [hobs] at hvv
  cases hvv
  obtain ⟨-, w, hrf, hvw, hsrc⟩ := rf_transport hcons hvc hcov hj hd huj hvr
  rcases hsrc with hw | ⟨m, z, hz, hwz, hwr⟩
  · exact hinit w hw hvw
  · obtain ⟨u, hmo, hro⟩ := hcons.1.1 w d hrf
    obtain ⟨xa, ya, hxa, hya, hleaf, hat', hnz'⟩ := hul.leaf m j w d u hwz hd hmo.1 hro.1
    have h2 : ya.leaf ∈ x.req.units ks :=
      stepAccess_units hj hya (hnc x (hmem hj)) (hleaf ▸ hat') (hleaf ▸ hnz')
    rw [huj] at h2
    have e2 : ya.leaf = l := List.mem_singleton.1 h2
    have h1 : xa.leaf ∈ z.req.units ks := stepAccess_units hz hxa (hnc z (hmem hz)) hat' hnz'
    have hzu : z.req.units ks = [l] :=
      units_eq_of_mem (hone z (hmem hz)) (by rw [← e2, ← hleaf]; exact h1)
    have hmi : m = i := honly m z hz hzu (hwr l hzu)
    subst hmi
    -- the event of `k` modifies the unit that `d` reads
    obtain ⟨u', hub, hud⟩ := hul.unit k j b d ak aj hb hd hak haj (hlk.trans hlj.symm)
      (hlk ▸ hat) (hlk ▸ hnz)
    have hu' : u' = u := Option.some.inj (hud.symm.trans hro.1)
    subst hu'
    have hpo₁ : G.po w b := steps_po hcor hz hk hik (by rw [hi] at hz; cases hz; exact hci) hwz hb
    have hpo₂ : G.po b d := steps_po hcor hk hj hkj hck hb hd
    exact overwritten_read hcons hmo ⟨hub, writes_of_valW hvb⟩ (.single (.inl hpo₁))
      (.single (.inl hpo₂)) hrf

end Unjustified

end Ern.ControlFlow
