import Ern.ControlFlow.Waiting
import Ern.ConcurrencyModel.WitnessFrames

/-!
# Control flow corpus: classes and lifecycle at the kernel projection (test module)

Kernel parts of B1.2 and B1.3 (`specs/ERN_Control_Flow_Specification_v0.md`) and of the cases
S3-REF-02 (site B1.3 of D.8.4), HC-03 and CF-T46. Every state is reached from the initial state of
Spec 1 §47 by `ok` steps (`WitnessFrames`, `kernel_steps`). The adapters of `Waiting` are used: no
allocation, creation or library protocol of the control flow specification is exercised here.

* O14 (S1 §71): the same request and state with a satisfiable and an unsatisfiable demand, and an
  illegal provider under the unsatisfiable one;
* C8 (S2): an unknown target, a live target, a target that has really ended, two observers, a repeated
  observation, and a requester that is not live;
* `IF-03`, `IF-04`: a lawful exit, a lawful end, and a creation after an end.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The shared components of a kernel state with empty registries and no content. -/
def bare (S : SC) : Shared := ⟨S, fun _ => none, ⟨[], []⟩⟩

/-! ## O14: success, declared failure and rejection (B1.2, B1.3; S1 §71) -/

/-- The kernel contract of `testK` with the availability `n`: a shape of at most `n` places is
satisfiable (S1 §71). -/
def allocK (n : Nat) : K := { testK [] with Satisfiable := fun _ ls _ => ls.length ≤ n }

instance (n : Nat) : ∀ r r', Decidable ((allocK n).DeclaredDisjoint r r') :=
  fun _ _ => inferInstanceAs (Decidable False)
instance (n : Nat) : DecidablePred (allocK n).SharedMutable :=
  fun l => inferInstanceAs (Decidable (l ∈ ([] : List Nat)))
instance (n : Nat) : DecidablePred (allocK n).Pinned := fun _ => inferInstanceAs (Decidable False)

/-- One leaf allocated from the provider `p` (place 2) for the owner `v` (place 1). -/
def allocReq : AllocReq := ⟨2, 1, [(none, 0)]⟩

/-- The same demand on the static place 0 as provider: usable and `Init`, but its only authority is held
by the suspended base frame, so its metadata cannot be updated (S1 §71.2). -/
def allocBad : AllocReq := ⟨0, 1, [(none, 0)]⟩

/-- **E2**, O14: the static preconditions hold in both cases and only the availability changes. A
satisfiable demand has class `ok` and its success; an unsatisfiable one has class `fail`, keeps the
state unchanged and has no success. -/
theorem alloc_ok_fail :
    (allocIface (allocK 1)).HasClass 0 allocReq (bare f3) .ok ∧
    (∃ w st', (allocIface (allocK 1)).Succ 0 allocReq (bare f3) .none w st') ∧
    (allocIface (allocK 0)).Legal 0 allocReq (bare f3) ∧
    (allocIface (allocK 0)).HasClass 0 allocReq (bare f3) .fail ∧
    (allocIface (allocK 0)).FailTo 0 allocReq (bare f3) (bare f3) ∧
    ∀ o w st', ¬ (allocIface (allocK 0)).Succ 0 allocReq (bare f3) o w st' := by
  have h1 : AllocStatic (allocK 1) (f3.view 0) 2 1 [(none, 0)] := by decide
  have h0 : AllocStatic (allocK 0) (f3.view 0) 2 1 [(none, 0)] := by decide
  have hf : (allocIface (allocK 0)).HasClass 0 allocReq (bare f3) .fail :=
    ⟨h0, trivial, by show ¬ ([(none, 0)] : LocalShape).length ≤ 0; decide⟩
  have ho : (allocIface (allocK 1)).HasClass 0 allocReq (bare f3) .ok :=
    ⟨h1, trivial, fun hn => hn (by show ([(none, 0)] : LocalShape).length ≤ 1; decide)⟩
  obtain ⟨hs, -, h2, -, hc⟩ := allocIface_laws (allocK 0) .raw
  exact ⟨ho, (allocIface_laws (allocK 1) .raw).2.2.1 0 allocReq _ .none ho.1 ho.2.1 ho.2.2 rfl,
    h0, hf, ⟨alloc_class.2.1.1 hf, rfl⟩, fun o w st' h => (hs _ _ _ _ _ _ h).2.2 hf.2.2⟩

/-- **E2**, O14: an illegal provider rejects although the demand is also unsatisfiable (B1.3: the
illegality is checked first). The provider is usable and `Init`, the shape is that of `allocReq`: the
discriminator is the missing right on the provider. Its twins are the two cases of
`alloc_ok_fail`. -/
theorem alloc_reject : ¬ (allocK 0).Satisfiable 0 [(none, 0)] (f3.view 0) ∧
    (f3.view 0).Usable 0 ∧ (∀ l ∈ footprint f3.P 0, f3.I l = .init) ∧
    (allocIface (allocK 0)).HasClass 0 allocBad (bare f3) .reject ∧
    ¬ (allocIface (allocK 0)).HasClass 0 allocBad (bare f3) .fail ∧
    opStepC (allocK 0) (.alloc 0 1 [(none, 0)]) 0 f3 .reject := by
  have hr : (allocIface (allocK 0)).HasClass 0 allocBad (bare f3) .reject := by
    show ¬ AllocStatic (allocK 0) (f3.view 0) 0 1 [(none, 0)]; decide
  exact ⟨by show ¬ ([(none, 0)] : LocalShape).length ≤ 0; decide, by decide, by decide, hr, fun h => hr h.1,
    alloc_class.2.2.1.1 hr⟩

/-! ## C8: unknown, live and ended targets -/

/-- After `f6` (contexts 0 and 1 live), context 0 creates the independent context 2 (C4). -/
def g1 : SC := spawnEff f6 0 [] [(none, 0)]
/-- Context 1 ends (C7). -/
def g2 : SC := termEffC g1 1
/-- Context 0 creates context 3 after the end of context 1 (C4). -/
def g3 : SC := spawnEff g2 0 [] [(none, 0)]

/-- The steps that reach the states of this section are inherited transitions (S2 C4, C7, C6). -/
theorem kernel_steps :
    LStep kFrames mutexLayout (.spawn 0 [] [(none, 0)]) (f6, [], []) (g1, [], []) ∧
    LStep kFrames mutexLayout (.terminate 1) (g1, [], []) (g2, [], []) ∧
    LStep kFrames mutexLayout (.spawn 0 [] [(none, 0)]) (g2, [], []) (g3, [], []) ∧
    LStep kFrames mutexLayout (.kernel 0 .exit) (g3, [], []) (exitEffC g3 0, [], []) :=
  ⟨.spawn (.ok (by decide)), .terminate (.ok (by decide)), .spawn (.ok (by decide)),
    .kernel (.ok (by decide))⟩

/-- **E2**, C8 (S3-REF-02, HC-03, CF-T46): the live requester 0 is rejected on an unknown target, waits
legally on the live target 1 with no inherited outcome, and succeeds once context 1 has really
ended. -/
theorem join_classes_reached :
    joinIface.HasClass 0 7 (bare g1) .reject ∧ JoinStep g1 0 7 .reject ∧
    joinIface.HasClass 0 1 (bare g1) .waiting ∧ (∀ o, ¬ JoinStep g1 0 1 o) ∧
    joinIface.HasClass 0 1 (bare g2) .ok ∧ JoinStep g2 0 1 (.ok g2) := by
  have hr : joinIface.HasClass 0 7 (bare g1) .reject := by
    show ¬ JoinLegal g1 0 7; decide
  have hw : joinIface.HasClass 0 1 (bare g1) .waiting := by
    show JoinLegal g1 0 1 ∧ ¬ JoinEnabled g1 1; decide
  have hk : joinIface.HasClass 0 1 (bare g2) .ok := by
    show JoinLegal g2 0 1 ∧ JoinEnabled g2 1 ∧ ¬ False; decide
  exact ⟨hr, join_class.2.1.1 hr, hw, join_class.2.2.2.1 hw, hk, join_class.2.2.2.2.2.1.1 hk⟩

/-- **E2**, C8: a requester that is not live is rejected even though its target 2 lives; restoring the
legality of the requester alone isolates the wait on the same target. -/
theorem join_dead_requester :
    ¬ g2.Live 1 ∧ g2.Live 2 ∧ joinIface.HasClass 1 2 (bare g2) .reject ∧ JoinStep g2 1 2 .reject ∧
    g2.Live 0 ∧ joinIface.HasClass 0 2 (bare g2) .waiting := by
  have hr : joinIface.HasClass 1 2 (bare g2) .reject := by
    show ¬ JoinLegal g2 1 2; decide
  exact ⟨by decide, by decide, hr, join_class.2.1.1 hr, by decide,
    by show JoinLegal g2 0 2 ∧ ¬ JoinEnabled g2 2; decide⟩

/-- S3-REF-02 (site B1.3 of D.8.4) and HC-03, kernel part: after the real end of context 1 two live
observers succeed, the first one again, and the recorded completion is unchanged throughout. The
completion edge of each success and the absence of a mutual order belong to the event level. -/
theorem join_two_observers :
    LRun kFrames mutexLayout (g2, [], []) [.join 0 1, .join 2 1, .join 0 1] (g2, [], []) ∧
    lifeOf g2 1 = some .done ∧ ∀ c, g2.Live c → JoinStep g2 c 1 (.ok g2) :=
  have h : JoinStep g2 0 1 (.ok g2) := .ok (by decide) (by decide)
  have h' : JoinStep g2 2 1 (.ok g2) := .ok (by decide) (by decide)
  ⟨.cons (.join h) (.cons (.join h') (.cons (.join h) .nil)), (join_repeat h).2.1,
    (join_repeat h).2.2⟩

/-- CF-T46, C8 part: along the inherited step that ends context 1 the pending `join` passes from the wait
to enablement, and that step is the end of the target (`join_enabled_by_termination`). -/
theorem join_wait_then_ok : JoinNotEnabled g1 0 1 ∧ JoinEnabled g2 1 ∧
    ∀ lbl, LStep kFrames mutexLayout lbl (g1, [], []) (g2, [], []) → lbl = .terminate 1 :=
  have hw : JoinNotEnabled g1 0 1 := ⟨by decide, by decide⟩
  have he : JoinEnabled g2 1 := by decide
  ⟨hw, he, fun _ h => join_enabled_by_termination h hw he⟩

/-! ## IF-03 and IF-04 -/

/-- **E3**, `IF-03`: the lawful end of context 1 (C7) and the lawful exit of frame 1 (O7, C6) succeed, and
neither relation has the outcome `fail` at these states. -/
theorem if03_reached :
    TermStep kFrames.toK g1 1 (.ok g2) ∧ ¬ TermStep kFrames.toK g1 1 .fail ∧
    opStepC kFrames.toK .exit 0 g3 (.ok (exitEffC g3 0)) ∧ ¬ opStepC kFrames.toK .exit 0 g3 .fail :=
  ⟨.ok (by decide), if03_kernel.2, .ok (by decide), if03_kernel.1⟩

/-- **E3**, `IF-04`: the creation that follows the end of context 1 takes the identity 3, registered in no
earlier state of the run; the record of the ended context is kept and its identity is not taken
again. -/
theorem if04_reached :
    g2.C.length = 3 ∧ lifeOf f6 3 = none ∧ lifeOf g2 3 = none ∧ lifeOf g3 3 = some .live ∧
    lifeOf g2 1 = some .done ∧ lifeOf g3 1 = some .done ∧
    ∀ l st'', LRun kFrames mutexLayout (g3, [], []) l st'' → lifeOf st''.1 3 ≠ none ∧
      ∀ lbl st₃, LStep kFrames mutexLayout lbl st'' st₃ → IsCreation lbl → st''.1.C.length ≠ 3 := by
  obtain ⟨h1, h2, h3, -⟩ := kernel_steps
  obtain ⟨hpast, hlive, hold, hfut⟩ := if04_kernel h3 (.inl ⟨_, _, _, rfl⟩)
  have hlen : g2.C.length = 3 := by decide
  rw [hlen] at hpast hlive hfut
  exact ⟨hlen, hpast _ _ (.cons h1 (.cons h2 .nil)), hpast _ _ .nil, hlive, by decide,
    by decide, hfut⟩

end Ern.Corpus.ControlFlow
