import Ern.Corpus.ControlFlowUsages
import Ern.Corpus.ControlFlowCharted

/-!
# Control flow corpus: a cooperative cancellation (test module)

`let own = 0; let token = 0; let env = due; let state = n; launch signal(&own);`
`if load own { settle env; out = 2 } else { { let k = launch work(&token, &mut state, move env); defer join k; if load own { store token 1 } }; out = if state { 1 } else { 0 } }; join signal; out`.

The task `signal` lives before the launch of `work`, and is another context than it: it can reach the token `own` of the activation of its creator, and nothing else. The token `token` is that of the future task: its
creator keeps its owner, by which it can signal, and yields an `Observe` only. The value of `env` is due (B2.3.2): whoever has it must settle it before its end.

* `signalling`, `working`: the public contracts, fixed before the bodies;
* `cancelled_accepted`, `cancelled_safe`, `cancelled_grounded`: the program is accepted with its concurrent terms, on both machines, for two contents of `state`;
* `cancelled_aborts`: the first control sees the signal: nothing is launched, and the creator settles `env`, which has stayed with it;
* `cancelled_forwards`: the first control sees nothing (B7.18); the task is launched and registered, the second control sees the signal, and the creator signals the task, which stops and settles `env`; `cancelled_misses`: the same operations, where the first control comes after the store that it does not see;
* `cancelled_late`: the signal comes between the first control and the creation: the published task is registered all the same; the task has already made its control, so it completes;
* `cancelled_completes`: no control sees a signal.

The deferred action observes the identity that the launch has returned, and exists only once this launch has succeeded (B7.8; B7.18). No duty of `work` asks for a consuming call: its first control is its first operation. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Cancelled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## The public contracts -/

/-- The two tokens are `Atomic` (S2 C35). -/
abbrev Φ : List Nat := [0, 1]

/-- One place of the creator, with a yielded `Observe` that derives from its owner. -/
def seen : Pat where
  ext := 1
  A := [foreign, ⟨.observe, some 0, [0], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩]
  I := [.init]
  D := [[]]
  dead := [false]
  solo := false

/-- **The contract of the emitter** (B7.1; B6.15.2): it receives a shared access to a token, and changes no content that its creator follows. -/
def signalling : Errand where
  sig := { params := [⟨.observe, leaf⟩] }
  q := seen
  V := [none]
  t := ⟨[(0, .desig 1 0)], [], none⟩
  who := [(0, true), (0, false)]
  sites := [(0, 0)]
  needs := [(0, .observe)]
  flags := [0]

/-- Two places of the creator, with a yielded `Observe` on the first one and a yielded `Modify` on the second one. -/
def offered : Pat where
  ext := 2
  A := [foreign, foreign, ⟨.observe, some 0, [0], .frame 1, true⟩, ⟨.modify, some 1, [1], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.init, .init]
  D := [[], []]
  dead := [false, false]
  solo := false

/-- **The contract of the task** (B7.1; B6.15.2; B7.18): it receives its token, the storage of its state, and a value that is due; its end leaves an initialized state, and what it has received by the C5 is settled, as nothing due can end with it (B7.11). -/
def working : Errand where
  sig := { params := [⟨.observe, leaf⟩, ⟨.modify, leaf⟩, ⟨.move, leaf⟩] }
  q := offered
  V := [none, none]
  t := ⟨[(0, .desig 2 0), (1, .desig 3 1), (2, .data [])], [], none⟩
  who := [(0, true), (1, true), (0, false), (1, false)]
  sites := [(0, 0), (1, 0)]
  gifts := [(2, 49)]
  eff := [1]
  V' := [none, none]
  needs := [(0, .observe), (1, .modify)]
  flags := [0]

/-! ## The program -/

/-- `signal(t)`: `store t 1`. -/
def signal : Func (Θo Φ) Empty where
  name := 14
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := once (.store (.var 10) (some .release) (datum 1))

/-- `work(t, s, e)`: the first control, then on each path the value `e` is settled and the state is given. -/
def work : Func (Θo Φ) Empty where
  name := 15
  sig := { params := [⟨.observe, leaf⟩, ⟨.modify, leaf⟩, ⟨.move, leaf⟩] }
  schema := { params := [10, 11, 12] }
  body := .seq (once (.observe (.var 10) .acquire) (some 31)) (.cond (.var 31)
    (.seq (once (.write (.var 12) (datum 0))) (once (.write (.var 11) (datum 1))))
    (.seq (once (.write (.var 12) (datum 0))) (once (.write (.var 11) (datum 0)))))

/-- The launch of `signal(&own)`, whose identity is bound to 22 (B7.3). -/
def emitting : Launch (Θo Φ) Empty where
  site := { fn := .code 14, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }] }
  task := 22

/-- The launch of `work(&token, &mut state, move env)`, whose identity is bound to 29. -/
def launching : Launch (Θo Φ) Empty where
  site := { fn := .code 15, site := 2, args := [{ param := 0, opd := .var 2, held := 23, taken := 24 }, { param := 1, opd := .var 4, held := 25, taken := 26 }, { param := 2, opd := .var 3, held := 27, taken := 28 }] }
  task := 29
  kept := [2]

/-- The deferred action: it captures the identity that the launch has returned, and awaits this task. -/
def awaiting : ActDecl × Plan (Θo Φ) Empty := ({ site := 1, prep := [(50, .var 29)], region := { id := 2, region := true } }, once (.join (.var 50)))

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 3 3), (5, .desig 4 4)]

/-- What follows the engagement: the registration of the published task, the second control, and the signal to the task. -/
def engaged : Plan (Θo Φ) Empty := .scope { id := 1, names := [29, 43] } (series [launching.plan work.sig, .register awaiting.1 awaiting.2, once (.observe (.var 1) .acquire) (some 43), .cond (.var 43) (once (.store (.var 2) (some .release) (datum 1))) .skip])

/-- The program, for the first content `n` of `state`. -/
def program (n : Nat) : Program (Θo Φ) Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (none, 0), (none, 0)]
  entryEnv := Roles.look names
  entry := series [once (.write (.var 1) (datum 0)), once (.write (.var 2) (datum 0)), once (.write (.var 3) (datum 49)), once (.write (.var 4) (datum n)), emitting.plan signal.sig, once (.observe (.var 1) .acquire) (some 40),
    .cond (.var 40) (.seq (once (.write (.var 3) (datum 0))) (once (.write (.var 5) (datum 2))))
      (series [engaged, once (.readV (.var 4)) (some 44), .cond (.var 44) (once (.write (.var 5) (datum 1))) (once (.write (.var 5) (datum 0)))]),
    once (.join (.var 22)), once (.readV (.var 5)) (some 41)]
  funs := [signal, work]

/-- The public contracts of the tasks. -/
def terms : Roll := [(14, signalling), (15, working)]

/-- The functions, with these contracts. -/
def hires : List (Hire Φ) := [{ F := signal, K := signalling }, { F := work, K := working }]

/-- The roles of the contracts at the launches. -/
def front : Front where
  shape := [(none, 0), (none, 0), (none, 0), (none, 0), (none, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [0, 5], iq := [0], codes := [] }, { site := 2, case := 0, ia := [1, 3, 6, 9], iq := [1, 3], codes := [] }] }

/-! ## The acceptance -/

/-- Each task keeps its contract, for every use that its precondition allows. -/
theorem both_hold : ∀ x ∈ hires, x.Holds := by decide +kernel

/-- Two contents of `state`, for the same contracts. -/
abbrev Tried (n : Nat) : Prop := n = 5 ∨ n = 6

theorem entry_weaves {n : Nat} (hn : Tried n) : front.Weaves (program n) terms [awaiting] := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem entry_drawn (n : Nat) : (front.loom terms [awaiting]).Drawn (program n).entry := by
  refine ⟨by repeat' first | exact trivial | exact rfl | constructor, fun e he => ?_⟩
  cases List.mem_singleton.1 he
  exact ⟨⟨trivial, trivial⟩, rfl, rfl⟩

theorem program_formed (n : Nat) : InitContract (program n) := init_of rfl fun _ => rfl

theorem program_sited (n : Nat) : (program n).Sited := by
  have h₁ : (program n).sigs 14 = some signal.sig := congrArg (Option.map Func.sig) (resolves (P := program n) (F := signal) rfl (by decide +kernel))
  have h₂ : (program n).sigs 15 = some work.sig := congrArg (Option.map Func.sig) (resolves (P := program n) (F := work) rfl (by decide +kernel))
  have ops : ∀ {h : Head (Θo Φ) Empty} {x : Option Nat}, Sited (program n).sigs (once h x) := .op .skip .skip
  refine ⟨series_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .launch h₁ (by decide) (by decide) (silent_sited rfl) | skip
    refine .cond (.seq ops ops) (series_sited fun p hp => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine .scope (series_sited fun p hp => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact .launch h₂ (by decide) (by decide) (silent_sited rfl)
      · exact .register ops
      · exact ops
      · exact .cond ops .skip
    · exact ops
    · exact .cond ops ops
  · simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ops
    · exact .seq ops (.cond (.seq ops ops) (.seq ops ops))

/-- **The program is accepted with its concurrent terms** (B1.7; B2.7; B7.1; B7.18), on both machines: every interleaving of the entry, of the emitter and of the task is covered, whatever value each control reads. -/
theorem cancelled_accepted {n : Nat} (hn : Tried n) (m : Mach) : SafeConcurrent (concert (Φ := Φ) terms) (fun ρ => Woven.weaving (entryWeave (Φ := Φ) terms m ρ)) (Ext.empty (Θo Φ)) m (program n) :=
  Front.concurrent (E := front) both_hold (program_formed n) (program_sited n) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ (entry_weaves hn) (entry_drawn n)

theorem cancelled_safe {n : Nat} (hn : Tried n) (m : Mach) (ρ : Roster) : SafeAccepted (Woven.weaving (entryWeave (Φ := Φ) terms m ρ)) (Ext.empty (Θo Φ)) m (program n) := (cancelled_accepted hn m).accepted ρ

theorem cancelled_grounded {n : Nat} (hn : Tried n) : (program n).Grounded := by
  rcases hn with rfl | rfl <;> exact series_grounded (names := names) (fun _ => rfl) (by decide) (n := 5) (m := 5) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## Executions -/

/-- **The first control sees the signal** (B7.18): nothing is launched, no task is awaited but the emitter, and the creator settles the value that has stayed with it. -/
theorem cancelled_aborts (m : Mach) : Realized (reference _) (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (1, .did (.write 6 5 [0])), (1, .store 0 [1]), (1, .finish),
      (0, .see 0 1), (0, .did (.write 2 2 [0])), (0, .did (.write 4 4 [2])), (0, .join 1), (0, .did (.read 4 4)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [2]) ∧ σ.st.S.C.length = 2 := by
  refine charted (program_formed _) [(0, 23, 0), (1, 9, 0), (0, 18, 1)] ?_ ?_ <;> decide +kernel

/-- **The signal is forwarded** (B7.18): the first control has not seen it, the task is launched and registered; the second control sees it, and the creator signals the task, which stops at its first control and settles what it has received. -/
theorem cancelled_forwards (m : Mach) : Realized (reference _) (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (0, .see 0 0), (1, .did (.write 6 5 [0])), (1, .store 0 [1]),
      (1, .finish), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 3 3 .modify)), (0, .did (.derive 2 2 .modify)),
      (0, .launch 2 [7, 10] [(11, 2)]), (0, .did (.release 11)), (0, .see 0 1), (0, .store 1 [1]), (2, .did (.write 12 6 [0])), (2, .see 1 1), (2, .did (.write 13 7 [0])), (2, .did (.write 10 3 [1])), (2, .finish), (0, .join 2), (0, .did (.read 3 3)),
      (0, .did (.write 4 4 [1])), (0, .join 1), (0, .did (.read 4 4)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [1]) := by
  refine charted (program_formed _) [(0, 27, 0), (1, 9, 0), (0, 55, 1), (2, 16, 1), (0, 18, 0)] ?_ ?_ <;> decide +kernel

/-- **The first control misses the publication** (S2 C37; B7.18): in the interleaving the emitter has stored 1 before, and the load gives 0. The machine allows it, since nothing orders the two events; the operations and the values of each context are those of `cancelled_forwards`. -/
theorem cancelled_misses (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (1, .did (.write 6 5 [0])), (1, .store 0 [1]), (1, .finish),
      (0, .see 0 0), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 3 3 .modify)), (0, .did (.derive 2 2 .modify)),
      (0, .launch 2 [7, 10] [(11, 2)]), (0, .did (.release 11)), (0, .see 0 1), (0, .store 1 [1]), (2, .did (.write 12 6 [0])), (2, .see 1 1), (2, .did (.write 13 7 [0])), (2, .did (.write 10 3 [1])), (2, .finish), (0, .join 2), (0, .did (.read 3 3)),
      (0, .did (.write 4 4 [1])), (0, .join 1), (0, .did (.read 4 4)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [1]) := by
  refine roamed [(0, 23, 0), (1, 9, 0), (0, 4, 0), (0, 55, 1), (2, 16, 1), (0, 18, 0)] ?_
  decide +kernel

/-- **The signal comes during the preparation, after the first control** (B7.18): the task that is published is registered all the same. It makes its control before the signal of its creator, which it misses, so it completes, and the deferred action awaits it. -/
theorem cancelled_late (m : Mach) : Realized (reference _) (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 8)), (1, .did (.write 6 5 [0])), (1, .store 0 [1]), (1, .finish), (0, .did (.release 9)), (0, .did (.derive 3 3 .modify)), (0, .did (.derive 2 2 .modify)),
      (0, .launch 2 [7, 10] [(11, 2)]), (0, .did (.release 11)), (2, .did (.write 12 6 [0])), (2, .see 1 0), (2, .did (.write 13 7 [0])), (2, .did (.write 10 3 [0])), (2, .finish), (0, .see 0 1), (0, .store 1 [1]), (0, .join 2), (0, .did (.read 3 3)),
      (0, .did (.write 4 4 [0])), (0, .join 1), (0, .did (.read 4 4)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [0]) := by
  refine charted (program_formed _) [(0, 53, 0), (1, 9, 0), (0, 15, 0), (2, 16, 0), (0, 32, 1)] ?_ ?_ <;> decide +kernel

/-- No control sees a signal: the emitter acts last. -/
theorem cancelled_completes (m : Mach) : Realized (reference _) (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 3 3 .modify)), (0, .did (.derive 2 2 .modify)), (0, .launch 2 [7, 10] [(11, 2)]), (0, .did (.release 11)),
      (0, .see 0 0), (2, .did (.write 12 6 [0])), (2, .see 1 0), (2, .did (.write 13 7 [0])), (2, .did (.write 10 3 [0])), (2, .finish), (0, .join 2), (0, .did (.read 3 3)), (0, .did (.write 4 4 [0])), (1, .did (.write 6 5 [0])), (1, .store 0 [1]),
      (1, .finish), (0, .join 1), (0, .did (.read 4 4)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [0]) := by
  refine charted (program_formed _) [(0, 81, 0), (2, 16, 0), (0, 11, 0), (1, 9, 0), (0, 7, 0)] ?_ ?_ <;> decide +kernel

/-- **The witness of `env` is that of the rule R2** (B7.3; B7.6): where the operands are resolved, the created context will not reach `env`. -/
theorem cancelled_ruled (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe))] fun σ => launching.Ruled work.sig σ.st.S [2] [7] [[3]] fun i => if i = 2 then some 2 else none := by
  refine roamed [(0, 48, 0)] ?_
  decide +kernel

/-! ### Two uses of each contract -/

/-- The state before the creation of `work`, where the content of `state` is 5. -/
theorem cancelled_ready (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 3 3 .modify)), (0, .did (.derive 2 2 .modify))] fun σ => launchedBy (program 5) σ 0 = some (15, [(0, .desig 7 1), (1, .desig 10 3), (2, .desig 11 2)]) ∧ σ.st.V 3 = some 5 := by
  refine roamed [(0, 64, 0)] ?_
  decide +kernel

/-- The state before the creation of `work`, where the content of `state` is 6. -/
theorem cancelled_ready_other (m : Mach) : Strolled (program 6) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [6])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (0, .see 0 0), (0, .did (.derive 1 1 .observe)),
      (0, .did (.derive 3 3 .observe)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 8)), (0, .did (.release 9)), (0, .did (.derive 3 3 .modify)), (0, .did (.derive 2 2 .modify))] fun σ => launchedBy (program 6) σ 0 = some (15, [(0, .desig 7 1), (1, .desig 10 3), (2, .desig 11 2)]) ∧ σ.st.V 3 = some 6 := by
  refine roamed [(0, 64, 0)] ?_
  decide +kernel

/-- The state before the creation of `signal`, where the content of `state` is 5. -/
theorem emitter_ready (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe))] fun σ => launchedBy (program 5) σ 0 = some (14, [(0, .desig 5 0)]) ∧ σ.st.V 3 = some 5 := by
  refine roamed [(0, 22, 0)] ?_
  decide +kernel

/-- The state before the creation of `signal`, where the content of `state` is 6. -/
theorem emitter_ready_other (m : Mach) : Strolled (program 6) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [6])), (0, .did (.derive 0 0 .observe))] fun σ => launchedBy (program 6) σ 0 = some (14, [(0, .desig 5 0)]) ∧ σ.st.V 3 = some 6 := by
  refine roamed [(0, 22, 0)] ?_
  decide +kernel

/-- **The preconditions of the contracts have distinct uses** (B7.1; B7.3): the same operands, on states where a place has distinct contents. -/
theorem cancelled_uses : (∃ t st t' st', working.Enlisted Φ (working.sense t st) 0 t st ∧ working.Enlisted Φ (working.sense t' st') 0 t' st' ∧ st.V 3 = some 5 ∧ st'.V 3 = some 6) ∧
    ∃ t st t' st', signalling.Enlisted Φ (signalling.sense t st) 0 t st ∧ signalling.Enlisted Φ (signalling.sense t' st') 0 t' st' ∧ st.V 3 = some 5 ∧ st'.V 3 = some 6 := by
  constructor
  · obtain ⟨t, st, h₁, -, h₂⟩ := used (cancelled_accepted (.inl rfl) .typed) (ψ := fun st => st.V 3 = some 5) (c := 0) (f := 15) (cancelled_ready .typed) (K := working) rfl
    obtain ⟨t', st', h₁', -, h₂'⟩ := used (cancelled_accepted (.inr rfl) .typed) (ψ := fun st => st.V 3 = some 6) (c := 0) (f := 15) (cancelled_ready_other .typed) (K := working) rfl
    exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩
  · obtain ⟨t, st, h₁, -, h₂⟩ := used (cancelled_accepted (.inl rfl) .typed) (ψ := fun st => st.V 3 = some 5) (c := 0) (f := 14) (emitter_ready .typed) (K := signalling) rfl
    obtain ⟨t', st', h₁', -, h₂'⟩ := used (cancelled_accepted (.inr rfl) .typed) (ψ := fun st => st.V 3 = some 6) (c := 0) (f := 14) (emitter_ready_other .typed) (K := signalling) rfl
    exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩

end Ern.Corpus.ControlFlow.Cancelled
