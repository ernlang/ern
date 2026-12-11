import Ern.ControlFlow.AcceptLocal
import Ern.ControlFlow.AcceptWitnesses

/-!
# The acceptance judgment on the central witness

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P34) and
section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

The program `OW42.prog` creates two contexts: context 1 reads the `Atomic` unit of leaf 1 and
writes what it read in the `Synchronized` leaf 3; context 2 reads the leaf 3 and writes what it
read in the unit of leaf 1. On the raw instance, in the configuration after the creations:

* the bodies of the contexts 1 and 2 have a derivation without `Ready`, under every rely, with
  the results valid for the bounds as admissible observations; each records a protocol premise
  for the leaf 3 and for it only; the rest of the initial context is empty;
* hence the steps of the contexts 1 and 2 are locally well formed on every run in which the
  other contexts create no context that takes their identity, whatever the observations of the
  other contexts; the run of the witness is such a run, also when it observes a raw value that
  is not valid.

* `witness_central_accepted`: with the rely that every transition satisfies, the configuration
  is an accepted configuration without `Ready`, once the protocol premise of the leaf 3 is
  supplied; the formation of the requests follows on every run with valid observations.

`Ready` is not established for these bodies, and neither the protocol premise of the leaf 3 nor a
rely that says something of the steps is: the complete acceptance of the configuration is not
claimed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

namespace AWC

/-- The raw instance of the central witness. -/
abbrev I : OpInterface := owI tyB OW42.T OW42.D
/-- Its result function. -/
abbrev R : ResultFn I := obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D
/-- The validity of a content for the bound of its leaf. -/
abbrev Φ : Nat → Nat → Prop := fun l v => (gK tyB).Valid ((gK tyB).tyOf l) v
/-- The judgment: the written contents are valid, the admissible observations are the results
valid for the bounds, the guarantee is trivial. -/
abbrev J (rely : EState → EState → Prop) : Judgment I Nat :=
  obsJudg kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D Φ rely (fun _ _ => True)
    (resDom kAtomic Φ)

/-- The body of context 1. -/
def body₁ : Prog I :=
  .seq (.op (fun _ => ⟨.readShared 1 1 .acquire, rfl⟩) (fun _ => 0) (some 0) .trap)
    (.op (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) (fun _ => 0) none .trap)

/-- The body of context 2. -/
def body₂ : Prog I :=
  .seq (.op (fun _ => ⟨.kernel (.read 2 [3]) (), rfl⟩) (fun _ => 0) (some 0) .trap)
    (.op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
      .trap)

/-- The program of the central witness creates the contexts 1 and 2 with these bodies. -/
theorem prog_eq : OW42.prog =
    bseq [owOp tyB OW42.T OW42.D (.kernel (.derive 0 [1, 3] .observe) ()),
      owOp tyB OW42.T OW42.D (.kernel (.derive 0 [1, 3] .observe) ()),
      .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap body₁ (some 0),
      .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap body₂ (some 1)] :=
  rfl

/-- The validity for the bound of the leaf 1 and for that of the leaf 3 are the same. -/
theorem valid_13 {v : Nat} : Φ 1 v ↔ Φ 3 v := Iff.rfl

/-- The value that an ordinary read of the region `[3]` observes for the leaf 3. -/
theorem obsAt_3 (o : OObs kAtomic (rawK (gK tyB)) (.kernel (.read 2 [3]) ())) :
    EReq.obsAtO (.kernel (.read 2 [3]) ()) o 3 =
      some (o.2 3 (List.mem_singleton.2 rfl) (by decide)).1 := by
  have hna : ¬ AtomicLeaf kAtomic 3 := by decide
  have hs : SyncLeaf kAtomic 3 := by decide
  simp [EReq.obsAtO, EReq.obsAt, EReq.syncAt, hna, hs]

/-- The result of an ordinary read of the region `[3]`: the observed value of the leaf 3. -/
theorem readVals_3 (V : VStore)
    (o : OObs kAtomic (rawK (gK tyB)) (.kernel (.read 2 [3]) ())) :
    readValsO kAtomic (rawK (gK tyB)) V [3] o.1 o.2 =
      [some (o.2 3 (List.mem_singleton.2 rfl) (by decide)).1] := by
  have hna : ¬ AtomicLeaf kAtomic 3 := by decide
  have hs : SyncLeaf kAtomic 3 := by decide
  simp [readValsO, hna, hs]

/-- The body of context 1 has a derivation without `Ready`, under every rely; it records a
protocol premise for the leaf 3. -/
theorem body₁_derives (rely : EState → EState → Prop) :
    Derives (J rely) R 1 False (fun _ _ => True) body₁ (fun _ _ => True) [3] := by
  refine .seq (B := fun e _ => Φ 3 (e 0)) (O₁ := []) (O₂ := [3])
    (.opTrap (rule_observe_shared (a := fun _ => 1) (l := fun _ => 1) (ord := fun _ => .acquire)
      (fun _ _ _ h _ => h) (fun h => h.elim) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ hs => absurd hs (by decide)) fun e s _ v hv s' _ => ?_))
    (.opTrap (rule_store (a := fun _ => 1) (ls := fun _ => [3]) (ord := fun _ => none)
      (w := fun e _ => e 0) (fun _ _ _ h _ => h) (fun h => h.elim)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun e s hA l hl => by
        obtain rfl := List.mem_singleton.1 hl
        exact hA)
      (fun _ _ _ l hl _ => hl) fun _ _ _ _ _ => trivial))
  show Φ 3 ((e.bindRes (some 0) (.vals [some v.1])) 0)
  rw [AW.bind_val]
  exact valid_13.1 (hv.1 1 v.1 (by simp [EReq.obsAtO, EReq.obsAt]))

/-- The body of context 2 has a derivation without `Ready`, under every rely; it records a
protocol premise for the leaf 3. -/
theorem body₂_derives (rely : EState → EState → Prop) :
    Derives (J rely) R 2 False (fun _ _ => True) body₂ (fun _ _ => True) [3] := by
  refine .seq (B := fun e _ => Φ 1 (e 0)) (O₁ := [3]) (O₂ := [])
    (.opTrap (rule_observe (a := fun _ => 2) (ls := fun _ => [3])
      (fun _ _ _ h _ => h) (fun h => h.elim) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ l hl _ => hl) fun e s _ o ho s' _ => ?_))
    (.opTrap (rule_store (a := fun _ => 2) (ls := fun _ => [1])
      (ord := fun _ => some .release) (w := fun e _ => e 0) (fun _ _ _ h _ => h)
      (fun h => h.elim) (fun _ _ _ _ _ _ _ => trivial)
      (fun e s hA l hl => by
        obtain rfl := List.mem_singleton.1 hl
        exact hA)
      (fun _ _ _ l hl hs => by
        obtain rfl := List.mem_singleton.1 hl
        exact absurd hs (by decide)) fun _ _ _ _ _ => trivial))
  show Φ 1 ((e.bindRes (some 0) (.vals (readValsO kAtomic (rawK (gK tyB)) s.2 [3] o.1 o.2))) 0)
  rw [readVals_3, AW.bind_val]
  exact valid_13.2 (ho.1 3 _ (obsAt_3 o))

/-! ## The configuration after the creations -/

/-- The executor of the raw instance. -/
abbrev X : IExec I := obsIExec kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D

/-- The moves of the initial context until the end of its program. -/
def creations : List (Move I) := (List.replicate 10 0).map fun c => owMv tyB OW42.T OW42.D c

/-- The configuration after the creations of the contexts 1 and 2. -/
def cfgA : Config I := owFinal tyB OW42.T OW42.D OW42.V0 OW42.prog creations .localStop

/-- The rest of the schedule of the witness: context 1, then context 2; the reads observe `v`. -/
def rest (v : Nat) : List (Move I) :=
  (List.replicate 4 1 ++ List.replicate 4 2).map fun c =>
    owMv tyB OW42.T OW42.D c (fun _ => v) (fun _ => v)

/-- The executor follows the rest of the schedule from `cfgA`. -/
def restOk (v : Nat) : Bool := X.eok (noRealFail I) R .localStop cfgA (rest v)

/-- The trace of the rest of the schedule. -/
def restTr (v : Nat) : List (StepLabel I × Config I) :=
  X.etrace (noRealFail I) R .localStop cfgA (rest v)

/-- No operation step of the trace is of kind `create`. -/
def noCreate (tr : List (StepLabel I × Config I)) : Bool :=
  tr.all fun x =>
    match x.1 with
    | .op _ r _ _ => decide (eKind r ≠ .create)
    | _ => true

/-- `noCreate` gives the hypothesis on the other contexts, under a rely that every transition
satisfies. -/
theorem otherHyp_of_check {c : Nat} {s : EState} {tr : List (StepLabel I × Config I)}
    (h : noCreate tr = true) : OtherHyp (J fun _ _ => True) c s tr := by
  refine otherHyp_of_noCreate (J := J fun _ _ => True) (fun _ _ => trivial) s tr
    fun x hx d r o w e => ?_
  have hx' := List.all_eq_true.1 h x hx
  rw [e] at hx'
  exact of_decide_eq_true hx'

/-- After the creations, context 1 runs its body, as the body of a created context. -/
theorem thr₁ : cfgA.thr 1 = some ⟨.run body₁, [.finish], Env.empty, false⟩ := rfl

/-- After the creations, context 2 runs its body, as the body of a created context. -/
theorem thr₂ : cfgA.thr 2 = some ⟨.run body₂, [.finish], Env.empty, false⟩ := rfl

/-- The executor follows the creations. -/
theorem creations_ok : owOk tyB OW42.T OW42.D OW42.V0 OW42.prog creations .localStop = true := by
  decide +kernel

/-- After the creations, the initial context has finished: the rest of its program is empty. -/
theorem finished₀ : cfgA.Finished 0 := finished_of_status (by decide +kernel)

/-- The executor follows the rest of the schedule, with the valid value 1 and with the raw value
5. -/
theorem rest_ok {v : Nat} (hv : v = 1 ∨ v = 5) : restOk v = true := by
  rcases hv with rfl | rfl <;> decide +kernel

/-- The rest of the schedule creates no context. -/
theorem rest_noCreate {v : Nat} (hv : v = 1 ∨ v = 5) : noCreate (restTr v) = true := by
  rcases hv with rfl | rfl <;> decide +kernel

/-- The steps of the contexts 1 and 2 are locally well formed on every run from `cfgA` in which
the steps of the other contexts are transitions of the rely and give their identity to no
created context. -/
theorem local_wf (rely : EState → EState → Prop) {P : RealParams I} {pol : TrapPolicy}
    {tr : List (StepLabel I × Config I)} {cfg' : Config I} (hrun : ERun P R pol cfgA tr cfg') :
    (OtherHyp (J rely) 1 cfgA.st tr → LocalWFOCtx kAtomic Φ 1 (obsRecs cfgA.st tr)) ∧
    (OtherHyp (J rely) 2 cfgA.st tr → LocalWFOCtx kAtomic Φ 2 (obsRecs cfgA.st tr)) :=
  ⟨fun ho => derives_localWFO (.inr rfl) (body₁_derives rely) thr₁ trivial hrun ho,
    fun ho => derives_localWFO (.inr rfl) (body₂_derives rely) thr₂ trivial hrun ho⟩

/-- On a run from `cfgA` that creates no context, the steps of the contexts 1 and 2 are locally
well formed. -/
theorem local_wf_check {P : RealParams I} {pol : TrapPolicy}
    {tr : List (StepLabel I × Config I)} {cfg' : Config I} (hrun : ERun P R pol cfgA tr cfg')
    (hnc : noCreate tr = true) :
    LocalWFOCtx kAtomic Φ 1 (obsRecs cfgA.st tr) ∧ LocalWFOCtx kAtomic Φ 2 (obsRecs cfgA.st tr) :=
  ⟨(local_wf (fun _ _ => True) hrun).1 (otherHyp_of_check hnc),
    (local_wf (fun _ _ => True) hrun).2 (otherHyp_of_check hnc)⟩

/-- **Witness: local derivations of the bodies of the central witness** (B1.7, P31, P34; B1.8,
P36). In the configuration after the creations, the contexts 1 and 2 run their bodies and the
initial context has finished. Each body has a derivation without `Ready` under every rely, with
the results valid for the bounds as admissible observations; the protocol premise recorded is
that of the leaf 3 and of it only. Hence, on every run from this configuration in which the
steps of the other contexts are transitions of the rely and give its identity to no created
context, the steps of the context are locally well formed. The run of the witness is such a run
under the rely that every transition satisfies, with the valid value 1 and with the raw value 5,
which is not valid. Neither `Ready`, nor the protocol premise of the leaf 3, nor a rely is
established here. -/
theorem witness_central_bodies :
    owOk tyB OW42.T OW42.D OW42.V0 OW42.prog creations .localStop = true ∧
    cfgA.thr 1 = some ⟨.run body₁, [.finish], Env.empty, false⟩ ∧
    cfgA.thr 2 = some ⟨.run body₂, [.finish], Env.empty, false⟩ ∧
    cfgA.Finished 0 ∧
    (∀ rely, Derives (J rely) R 1 False (fun _ _ => True) body₁ (fun _ _ => True) [3]) ∧
    (∀ rely, Derives (J rely) R 2 False (fun _ _ => True) body₂ (fun _ _ => True) [3]) ∧
    (∀ (rely : EState → EState → Prop) (P : RealParams I) (pol : TrapPolicy)
      (tr : List (StepLabel I × Config I)) (cfg' : Config I), ERun P R pol cfgA tr cfg' →
      (OtherHyp (J rely) 1 cfgA.st tr → LocalWFOCtx kAtomic Φ 1 (obsRecs cfgA.st tr)) ∧
      (OtherHyp (J rely) 2 cfgA.st tr → LocalWFOCtx kAtomic Φ 2 (obsRecs cfgA.st tr))) ∧
    (∀ v, v = 1 ∨ v = 5 → restOk v = true ∧
      LocalWFOCtx kAtomic Φ 1 (obsRecs cfgA.st (restTr v)) ∧
      LocalWFOCtx kAtomic Φ 2 (obsRecs cfgA.st (restTr v))) ∧
    ¬ Φ 1 5 := by
  refine ⟨creations_ok, thr₁, thr₂, finished₀, body₁_derives, body₂_derives,
    fun rely _ _ _ _ hrun => local_wf rely hrun, fun v hv => ?_, by decide⟩
  have hrun : ERun (noRealFail I) R .localStop cfgA (restTr v)
      (X.efinal (noRealFail I) R .localStop cfgA (rest v)) :=
    IExec.erun_of_ok X (noRealFail I) R (rest_ok hv)
  exact ⟨rest_ok hv, local_wf_check (tr := restTr v) hrun (rest_noCreate hv)⟩

/-- The protocol premises that the requests of the two bodies ask for: the `Synchronized` leaf 3
for the `store` of context 1 and for the read of context 2, none for the two other requests. -/
theorem proto_requests (w : Nat → Nat) :
    EReq.syncLeaves kAtomic (.readShared 1 1 .acquire) = [] ∧
    EReq.syncLeaves kAtomic (.store 1 [3] none w) = [3] ∧
    EReq.syncLeaves kAtomic (.kernel (.read 2 [3]) ()) = [3] ∧
    EReq.syncLeaves kAtomic (.store 2 [1] (some .release) w) = [] :=
  ⟨by decide, rfl, by decide, rfl⟩

/-- The control states of the configuration after the creations. -/
theorem threadsA : ∃ e₀ : Env, cfgA.threads =
    [(2, ⟨.run body₂, [.finish], Env.empty, false⟩),
      (1, ⟨.run body₁, [.finish], Env.empty, false⟩), (0, ⟨.ret, [], e₀, false⟩)] :=
  ⟨_, rfl⟩

/-- **Witness: the configuration after the creations is accepted without `Ready`** (B1.7, P31,
P33), once the protocol premise of the leaf 3 is supplied for the contexts 1 and 2. The rely of
each context is the relation that every transition satisfies, and the guarantee is trivial: the
conditions on the rely hold, and say nothing of the steps. The contexts 1 and 2 run their
derived bodies and the initial context has completed its program. `Ready` is not part of this
acceptance: no absence of `reject` follows from it. -/
theorem witness_central_accepted (PC : Nat → Nat → Prop) (h₁ : PC 1 3) (h₂ : PC 2 3) :
    Accepted (fun _ => J fun _ _ => True) R False (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC
      (fun _ => [.finish]) (fun _ _ _ => True) cfgA := by
  obtain ⟨e₀, hthr⟩ := threadsA
  refine ⟨fun _ => .inr rfl, fun c th hth => ?_, fun _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ => trivial⟩
  unfold Config.thr at hth
  rw [hthr] at hth
  simp only [getT] at hth
  split at hth
  · next hc =>
    subst hc
    obtain rfl := Option.some.inj hth
    exact ⟨.inr (.inr rfl), .inr (.inr ⟨_, body₂, [3], Env.empty, rfl, body₂_derives _, trivial,
      fun ob hob => by
        obtain rfl := List.mem_singleton.1 hob
        exact h₂⟩)⟩
  · split at hth
    · next hc =>
      subst hc
      obtain rfl := Option.some.inj hth
      exact ⟨.inr (.inl rfl), .inr (.inr ⟨_, body₁, [3], Env.empty, rfl, body₁_derives _,
        trivial, fun ob hob => by
          obtain rfl := List.mem_singleton.1 hob
          exact h₁⟩)⟩
    · split at hth
      · next hc =>
        subst hc
        obtain rfl := Option.some.inj hth
        exact ⟨.inl rfl, .inr (.inl ⟨e₀, .inr rfl⟩)⟩
      · cases hth

/-- On every run from the configuration after the creations whose observations are valid for the
bounds, the request a context is in front of writes contents valid for the bounds, or is its
context end. No rely is supposed of the run. -/
theorem central_wf {P : RealParams I} {pol : TrapPolicy} {tr : List (StepLabel I × Config I)}
    {cfg' : Config I} (hrun : ERun P R pol cfgA tr cfg')
    (hdom : DomHyp (fun _ => J fun _ _ => True) cfgA.st tr) (c : Nat) (r : EReq)
    (hf : cfg'.Fronts c r) : EReq.WritesOK Φ r ∨ r = .terminate :=
  accepted_wf (witness_central_accepted (fun _ _ => True) trivial trivial) hrun hdom c r hf

end AWC

end Ern.ControlFlow
