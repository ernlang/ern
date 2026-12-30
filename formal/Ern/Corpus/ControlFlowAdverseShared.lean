import Ern.Corpus.ControlFlowAdverse
import Ern.Corpus.ControlFlowSalvaged
import Ern.Corpus.ControlFlowSynchronized
import Ern.Corpus.ControlFlowIsolated
import Ern.Corpus.ControlFlowStopped

/-!
# Control flow corpus: adverse cases of several contexts (test module)

The cases S3-HC-04 and S3-HC-11 to S3-HC-16, on the reference, each at its level.

* 04: a weak exchange that fails on the expected value, and a deferred read of a place without a value;
* 11: the three states of the grant of an entry, and the order of two actions;
* 12a, 12b: the creator keeps the grant of a lock that it moves, with a leaf or without any;
* 13: a grant under a suspended frame of another context;
* 14: the anchor that an ordinary call replaces, then a yield;
* 15: **partial**, in three projections that are not joined: a wait during a cleaning, the change of its class, and a global stop beside it;
* 16: a write by a kept observation, before or after the end of the other context is observed.

A verdict of the kernel, of R1-M or of a graph is no acceptance of a program. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Adverse

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Severed

/-! ## S3-HC-04 -/

/-- **S3-HC-04, a weak exchange** (S2 C37–C40; B1.4.6–8): with a relaxed success and an `acquire` failure, a comparison that finds the expected value 1 can fail if it is weak, and cannot if it is strong; both can succeed, and both fail on another value. The pair of orders is checked apart: `release` is no order of a failure. The strength is a parameter of the contract, and no branch says why it has been taken. -/
theorem weak_failure {st : Shared} {a n : Nat} : ((∀ q, Adm .typed (.cas a 3 .relaxed .acquire q 1 n : Demand Θt) st (.cas 1 false) ↔ q = false) ∧
    (∀ q, Adm .typed (.cas a 3 .relaxed .acquire q 1 n : Demand Θt) st (.cas 1 true)) ∧ ∀ q, Adm .typed (.cas a 3 .relaxed .acquire q 1 n : Demand Θt) st (.cas 0 false)) ∧ CasOrdersOK .relaxed .acquire ∧ ¬ CasOrdersOK .relaxed .release := by
  have dom : ∀ v < 100, ∀ l ∈ region st.S 3, LeafDom Θt .typed l v := fun v hv l _ => hv
  refine ⟨⟨fun q => ⟨fun h => ?_, fun e => ?_⟩, fun q => ⟨trivial, dom 1 (by decide), fun _ => rfl, fun _ _ => rfl⟩, fun q => ⟨trivial, dom 0 (by decide), nofun, fun _ e => absurd (show 1 = 0 from e) (by decide)⟩⟩, by decide, by decide⟩
  · cases q with
    | false => rfl
    | true => exact absurd (h.2.2.2 rfl rfl) nofun
  · subst e; exact ⟨trivial, dom 1 (by decide), nofun, nofun⟩

/-- **S3-HC-04, a deferred read** (S1 §66): the read of a place without a value is refused on the initialization alone. After a write it is legal. -/
theorem deferred_read : Did ([(0, .bootEnter [] [own], .none)] : List Step₁) (fun st => failures st 0 (.readV 0 0) = [(66, 1, 2)]) ∧ Did ([(0, .bootEnter [] [own], .none), (0, .write 0 0 [5], .none), (0, .readV 0 0, .content [5])] : List Step₁) (fun _ => True) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## The order of two actions, in S3-HC-11 and S3-HC-16 -/

/-- Two actions of each exit, which write 1 and 2, in this order of registration. -/
def marked : Program Θf Empty := { statics := [], initV := fun _ => none, locals := [(none, 0)], entryEnv := Roles.look [(1, .desig 0 0)], funs := [], entry := series [once (.write (.var 1) (datum 5)), .scope { id := 1 } (series [.register { site := 1, region := { id := 11 } } (once (.write (.var 1) (datum 1))), .register { site := 2, region := { id := 12 } } (once (.write (.var 1) (datum 2)))])] }

/-- **The last action that is registered runs first** (B2.7; B5.6.1): a recovery that is registered after the end of a grant runs before it, and an observation of an end that is registered before a write runs after it. What the two actions do is judged in the order of the execution, not in that of the text. -/
theorem registered_reversed (m : Mach) : Strolled marked m [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .did (.write 0 0 [2])), (0, .did (.write 0 0 [1])), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) :=
  roamed [(0, 28, 0)] (by decide +kernel)

/-! ## S3-HC-14: the anchor that a call replaces -/

/-- `X` and `D`; `d`, the authority 2, on `X`. A call takes a reborrow of `d` and gives in `D` a result that depends on its parameter, the authority 4. -/
def called₁₄ : List Step₁ := [(0, .bootEnter [] [own, own], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .derive 2 0 .observe, .none), (0, .release 3, .none), (0, .derive 2 0 .modify, .none), (0, .derive 1 1 .modify, .none), (0, .enter [4, 5] [own], .none), (0, .readV 4 0, .content [5]), (0, .write 6 2 [3], .none), (0, .depend 6 2 4, .none), (0, .transfer 6 2 5 1, .none), (0, .exit, .none)]
def ceded₁₄ : List Step₁ := called₁₄ ++ [(0, .launch [2] [] [], .none)]
def fresh₁₄ : List Step₁ := called₁₄ ++ [(0, .derive 2 0 .modify, .none), (0, .launch [7] [] [], .none)]

/-- **S3-HC-14, the yield of the anchor** (S1 §62.3–4, §64, §73.4; C4, C7; B7.2.1–5): the O5 names the parameter 4, and after the return of the call `D` depends on `d`, which no O5 names. Yielded, `d` still blocks: the created context writes through it, cannot end it by O3, for the dependence alone, and can end, which gives the dependence to the owner of `X`. -/
theorem anchor_yielded : Did called₁₄ (fun st => st.S.D 1 = [2]) ∧ Did ceded₁₄ (fun st => st.S.D 1 = [2] ∧ failures st 1 (.write 2 0 [6]) = [] ∧ failures st 1 (.release 2) = [(62, 4, 1)]) ∧
    Did (ceded₁₄ ++ [(1, .write 2 0 [6], .none), (1, .finish, .none)]) (fun st => st.S.D 1 = [0]) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-- **S3-HC-14, the twin** (B7.2.3; B7.35, step 3): the creator keeps `d` and yields a fresh reborrow of it. The created context writes, ends this access by O3, ends, and is observed; the creator reads `D` and writes `X` through `d`. -/
theorem reborrow_yielded : Did fresh₁₄ (fun st => st.S.D 1 = [2] ∧ failures st 1 (.release 7) = []) ∧
    Did (fresh₁₄ ++ [(1, .write 7 0 [6], .none), (1, .release 7, .none), (1, .finish, .none), (0, .join 1, .none), (0, .readV 1 1, .content [3]), (0, .write 2 0 [7], .none)]) (fun st => st.V 0 = some 7) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## S3-HC-15: a wait, a request to stop and a stop, during a cleaning -/

/-- The value in the place 0 after each action; `B` is registered last, so it runs first: it writes 2, then observes the end of the task. `A`, an action of the error, writes 1. -/
def cleaning₁₅ (task : Func Θf Empty) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0)]
  entry := series [once (.write (.var 1) (datum 5)), ({ site := { fn := .code 24, site := 1 }, task := 22 } : Launch Θf Empty).plan task.sig,
    .block 9 none (.scope { id := 1 } (series [.register { site := 1, errOnly := true, region := { id := 11 } } (once (.write (.var 1) (datum 1))), .register { site := 2, region := { id := 12 } } (series [once (.write (.var 1) (datum 2)), once (.join (.var 22))]), .exit ⟨9, .error, 0⟩ none])), once (.readV (.var 1)) (some 40)]
  funs := [task]

/-- The entry asks to observe the end of the context 1. -/
def observing₁₅ (P : Program Θf Empty) (σ : Config (Ctl Θf Empty)) : Bool := match (σ.Q 0).bind (request P) with
  | some (.core (.join 1)) => true
  | _ => false

/-- What precedes the wait: the task is launched, the error leaves the scope, and `B` has written 2. -/
def waiting₁₅ : List (Nat × Stride) := [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .launch 1 [] []), (0, .did (.write 0 0 [2]))]

/-- What is computed on the request of the entry: it is the observation of the end of 1, which is legal and not enabled. -/
def Stays (P : Program Θf Empty) (σ : Config (Ctl Θf Empty)) : Prop := observing₁₅ P σ = true ∧ (σ.st.L.reg.isEmpty = true ∧ σ.st.L.ar.isEmpty = true ∧ Check 0 (.join 1 : Demand Θf) σ.st.S σ.st.V ∧ EndsMet 0 (.join 1 : Demand Θf) σ.st) ∧ ¬ JoinEnabled σ.st.S 1

instance (P : Program Θf Empty) (σ : Config (Ctl Θf Empty)) : Decidable (Stays P σ) := by unfold Stays; infer_instance

/-- Then no step is one of the entry (B1.2). -/
theorem Stays.blocked {P : Program Θf Empty} {σ : Config (Ctl Θf Empty)} (h : Stays P σ) {m : Mach} {a : Act Θf Empty} {s : RunState (Ctl Θf Empty)} (hs : Step P (Ext.empty Θf) m σ a s) : a.ctx ≠ 0 := by
  obtain ⟨h₁, ⟨h₂, h₃, h₄, h₅⟩, h₆⟩ := h
  unfold observing₁₅ at h₁
  split at h₁
  · rename_i e
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 e
    refine pending_no_step (Ext.empty_lawful m) (.inr ⟨q, _, hq, hr, legal_of_checks ?_ h₄ h₅, h₆⟩) hs
    rw [show σ.st.L = ⟨σ.st.L.reg, σ.st.L.ar⟩ from rfl, List.isEmpty_iff.1 h₂, List.isEmpty_iff.1 h₃]
  · cases h₁

/-- **S3-HC-15, first projection** (B5.6.2; B7.14): the closing waits in the middle of `B`. `A` has not run, the scope is not closed, and no step of the entry follows, whatever the machine is, as long as the task lives. -/
theorem waits_in_cleaning (m : Mach) : Strolled (cleaning₁₅ rest) m waiting₁₅ fun σ => Stays (cleaning₁₅ rest) σ ∧ σ.st.V 0 = some 2 ∧ standing σ = some (.entry, [1, 0], 0) :=
  roamed [(0, 29, 0)] (by decide +kernel)

/-- **S3-HC-15, second projection**: the end of the task changes the class of the same request; `B` ends, then `A` runs once, and the block of the error goes on. A request to stop would not change it: `signal_and_wait`. -/
theorem resumes_in_cleaning (m : Mach) : Strolled (cleaning₁₅ rest) m (waiting₁₅ ++ [(1, .did (.write 1 1 [0])), (1, .finish), (0, .join 1), (0, .did (.write 0 0 [1])), (0, .did (.read 0 0)), (0, .did .exit)]) fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 40 = some (.data [1]) :=
  roamed [(0, 29, 0), (1, 8, 0), (0, 17, 0)] (by decide +kernel)

/-- **S3-HC-15, third projection** (B1-D01; B5.7.1; B5.9): the task stops the program while `B` waits. The configuration is kept: `B` is not concluded, `A` never runs, and nothing follows. -/
theorem stopped_in_cleaning (m : Mach) : Halted (cleaning₁₅ trip) m (waiting₁₅ ++ [(1, .did (.write 1 1 [0]))]) fun σ => Stays (cleaning₁₅ trip) σ ∧ σ.st.V 0 = some 2 :=
  halted (roamed [(0, 29, 0), (1, 6, 0)] (by decide +kernel))

end Ern.Corpus.ControlFlow.Adverse

namespace Ern.Corpus.ControlFlow.Scripted

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events
open Ern.Corpus.ControlFlow.Scripts (Unkept decUnkept)

/-! ## S3-HC-11 to S3-HC-13: a grant that survives the move of its lock -/

/-- The state after the creation of a context that takes M whole. -/
def taken₂ (st : Shared) : Shared := effect 0 (.launch [] whole [(0, 0, 0)] : Demand Θm) .none st

/-- The context `c` can end (S2 C7). -/
abbrev Closes (c : Nat) (st : Shared) : Prop := TermPre Θm.ks.toK st.S c

/-- The entry has acquired its own lock: the grant is the authority 3, on the protected place. -/
def own₂ : List Act₂ := building ++ [(0, .mutex (.acquire (0, 0) [Scripts.cell]), .none)]

/-- **S3-HC-11, the three states of an entry** (S1 §43, §62; S2 C12–C18; B7.21): no grant; a grant in force; and a grant that has ended without a C17, which the entry still records: an acquisition waits then, and the recovery is legal. With an authority without any leaf the kernel also admits the recovery of a grant in force, and the discipline refuses it: `hollow_recovery`. -/
theorem three_grants : Did building (fun st => st.L.reg.map (·.grant) = [none]) ∧ Did own₂ (fun st => st.L.reg.map (·.grant) = [some 3] ∧ st.S.flat.Active 3 ∧ ¬ Recoverable st) ∧
    Did (own₂ ++ [(0, .release 3, .none)]) (fun st => (st.L.reg.map (·.grant) = [some 3] ∧ ¬ st.S.flat.Active 3) ∧ Awaiting ((0, .mutex (.acquire (0, 0) [Scripts.cell]), .none) : Act₂) st ∧ Recoverable st) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-- **S3-HC-12, line a: a grant on the protected place** (S1 §63.4; S2 C5, C12, C13.5; B7.33): the kernel admits that the creator moves the lock while it keeps the grant, and R1-M refuses it; the created context could not end. From the free lock, both accept the move. -/
theorem own_grant : Did own₂ (fun st => (st.S.flat.Active 3 ∧ st.S.flat.afp 3 = [3]) ∧ Takes st ∧ ¬ Unkept 0 [] whole [(0, 0, 0)] st ∧ ¬ Closes 1 (taken₂ st)) ∧ Did building (fun st => Takes st ∧ Unkept 0 [] whole [(0, 0, 0)] st ∧ Closes 1 (taken₂ st)) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- A lock whose authority has no leaf, which nobody shares. -/
def hollow₀ : List Act₂ := hollow.take 8

/-- The state after the acquisition of the kernel by the entry, and that after the O3 of its grant, 4: no request of the machine makes this acquisition, since there is no protected place to designate. -/
def held₂ (st : Shared) : Shared := effect 0 (.mutex (.acquire (0, 0) [Scripts.cell]) : Demand Θm) .none st
def freed₂ (st : Shared) : Shared := effect 0 (.release 4 : Demand Θm) .none st

/-- **S3-HC-12, line b: a grant without any leaf** (S1 §63.4, §73.4; S2 C5, C7; B7.33): no leaf of what moves is covered, and the kernel admits the move. The current chain of the grant goes to the root of the storage that moves, so the created context could not end. R1-M reads this chain and refuses the move; a check of the leaves alone would accept it. If the grant ends before the move, both accept it, and the created context can end; it can also end if the creator ends the grant after. -/
theorem hollow_grant : Did hollow₀ fun st => (((held₂ st).L.reg.map (·.grant) = [some 4] ∧ (held₂ st).S.flat.Active 4 ∧ (held₂ st).S.flat.afp 4 = []) ∧ Takes (held₂ st) ∧ ¬ Unkept 0 [] whole [(0, 0, 0)] (held₂ st) ∧ ¬ Closes 1 (taken₂ (held₂ st))) ∧
    Closes 1 (freed₂ (taken₂ (held₂ st))) ∧ Takes (freed₂ (held₂ st)) ∧ Unkept 0 [] whole [(0, 0, 0)] (freed₂ (held₂ st)) ∧ Closes 1 (taken₂ (freed₂ (held₂ st))) :=
  did (by decide +kernel)

/-- **S3-HC-12, line b, an independent root**: the creator keeps an authority without any leaf that comes from the place of the lock, not from the storage that moves with it: it is no obstacle, for the kernel, for R1-M, and for the end of the created context. -/
theorem independent_grant : Did (building ++ [(0, .split 0 0 [[1], []], .none), (0, .release 3, .none)]) fun st => (st.S.flat.org 4 = some 0 ∧ st.S.flat.afp 4 = [] ∧ st.S.flat.Active 4) ∧ Takes st ∧ Unkept 0 [] whole [(0, 0, 0)] st ∧ Closes 1 (taken₂ st) :=
  did (by decide +kernel)

/-- A has given back its access to M, keeps its grant, 4, and is in another frame. -/
def under₂ : List Act₂ := holdingA ++ [(1, .release 3, .none), (1, .enter [] [], .none)]

/-- **S3-HC-13, a grant under a suspended frame** (S1 §63, §72, §73.4; S2 C5, C7, C16; B7.33): the frame that has the grant is suspended by a call. The kernel admits the move of the lock by the creator, and R1-M, which looks at each frame of each other context, refuses it: the created context could not end. If A also keeps its access to M, the kernel refuses the move first, for the right of the creator. -/
theorem suspended_grant : Did under₂ (fun st => (st.S.stk 1 = [3, 2] ∧ (st.S.A[4]?).map (·.holder) = some (.frame 2) ∧ st.S.flat.Active 4) ∧ Takes st ∧ ¬ Unkept 0 [] whole [(0, 0, 0)] st ∧ ¬ Closes 2 (taken₂ st)) ∧
    Did (holdingA ++ [(1, .enter [] [], .none)]) (fun st => firstFailure Θm.ks.toK st.S 0 [] (whole.at st.S.P.length) (boards st.S [(0, 0, 0)]) = some (.right 0)) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- **S3-HC-13, the twin**: A returns, ends its grant and ends; the creator observes it, recovers the lock, and moves it. -/
theorem suspended_undone : Did (under₂ ++ [(1, .exit, .none), (1, .release 4, .none), (1, .finish, .none), (0, .join 1, .none), (0, .mutex (.recover (0, 0)), .none)]) fun st => Takes st ∧ Unkept 0 [] whole [(0, 0, 0)] st ∧ Closes 2 (taken₂ st) :=
  did (by decide +kernel)

end Ern.Corpus.ControlFlow.Scripted

namespace Ern.Corpus.ControlFlow.Synchronized

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Events

/-! ## S3-HC-16: a write by a kept observation -/

/-- `x`, the place 3, is `Synchronized`; no protocol is asked for. The entry keeps the observation 4 of `x`, and the task has 5; it writes `x`. -/
def kept₁₆ : List (Nat × Demand (Θs fun _ _ => True) × Obs) := [(0, .bootEnter [] [Scripts.cell, Scripts.cell, Scripts.cell, Scripts.cell], .none), (0, .write 3 3 [6], .none), (0, .derive 3 3 .observe, .none), (0, .derive 3 3 .observe, .none), (0, .launch [5] [] [], .none), (1, .store 5 3 none [7], .none)]

/-- **S3-HC-16, the write before the observation of the end** (S1 §68; S2 C32, C44, C47): each request is legal, both contexts have an observation of `x`, and nothing orders the two stores: a data race. -/
theorem written_before : Went [] blank (kept₁₆ ++ [(0, .store 4 3 none [8], .none), (1, .finish, .none), (0, .join 1, .none)]) fun H s => Graphed (reference (Θs fun _ _ => True)) H s 9 ∧ Raced (reference (Θs fun _ _ => True)) H 5 6 :=
  clashing (Can := Ready₃) (Θ := Θs fun _ _ => True) (fun _ _ h => h.elim) ready_goes (by decide) (by decide +kernel)

/-- **S3-HC-16, the write after it**: the same two stores, by the same rights. The end of the task and its observation order them, and all the conditions of `Conforms` hold, `SyncOrdered` among them. -/
theorem written_after : Went [] blank (kept₁₆ ++ [(1, .finish, .none), (0, .join 1, .none), (0, .store 4 3 none [8], .none)]) fun H s => Conforms (reference (Θs fun _ _ => True)) H s 9 ∧ Cleared (reference (Θs fun _ _ => True)) H 5 8 := by
  have h : passing Ready₃ (kept₁₆ ++ [(1, .finish, .none), (0, .join 1, .none), (0, .store 4 3 none [8], .none)]) (origin [] blank) 0 [] (fun ys _ => okay (reference (Θs fun _ _ => True)) ys && (ys.all (fun y => settledAt y.2) && decide (Linking (reference (Θs fun _ _ => True)) ys 1 5 0 8))) = true := by decide +kernel
  obtain ⟨h₁, h₂⟩ := passing_spec ready_goes h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  obtain ⟨g₁, g₂, hord⟩ := okay_iff.1 h₂.1
  have hU := went_unfolding (Θ := Θs fun _ _ => True) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  obtain ⟨g₃, g₄, g₅⟩ := orderly_of hord pass_lists hU g₁
  refine ⟨h₁, conforming hU (by decide) rfl (fun i hi => ?_) (fun i c d v st hx => ?_) g₃ g₄ g₅ (g₂.sources pass_lists), (of_decide_eq_true h₂.2.2 : Linking _ _ 1 5 0 8).cleared hord pass_lists hU⟩
  · unfold historyAt; rw [List.getElem?_eq_none hi]; rfl
  · obtain ⟨x, hx', e⟩ := Option.map_eq_some_iff.1 hx
    have := List.all_eq_true.1 h₂.2.1 _ ((pass_lists.mem i _).1 hx)
    cases this

end Ern.Corpus.ControlFlow.Synchronized
