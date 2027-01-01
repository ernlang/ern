import Ern.Corpus.ControlFlowRejoins
import Ern.Corpus.ControlFlowCancelled

/-!
# Control flow corpus: programs that no public terms accept (test module)

A program is refused, whatever its contracts, its guarantees and its invariant are, if one of its executions asks for a request that is not legal: the acceptance covers every execution and every interleaving (`refused`; B1.7; B7.1). The execution is one of the machine, with typed observations; nothing asks it to have a graph (B7.1, domain D(P)).

* `peeking`, `asking`: a flag that is read as a right, and its twin that awaits the task (HC-05);
* `abandoned`: the handle of a task without its terminator (CF-T49);
* `skipping`: a cancellation that skips a value whose end is due (B7.18; B8.2.4).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Paths

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach}

/-- The request that the context `c` asks for. -/
def pendingOf (P : Program (capΘ at4 sat ends) Empty) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) (c : Nat) : Option (Demand (capΘ at4 sat ends)) := (σ.Q c).bind fun q => match request P q with | some (.core d) => some d | _ => none

/-- A reason for a refusal: a read without an exercise that covers its leaves, or on a leaf that is not initialized (S1 §66, §67); a write without its right (S1 §67); a derivation or a division that the source does not permit (S1 §60, §61); the end of the entry while a termination contract does not permit it (B2.3.2; B5.9.1). -/
def Bars (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Prop := match d with
  | .readV a p => ¬ Read3Pre (st.S.view c) a (region st.S p)
  | .write a p _ => ¬ Write3Pre (st.S.view c) a (region st.S p)
  | .derive a p r => ¬ DerivePre (st.S.view c) a (region st.S p) r
  | .split a _ rs => ¬ SplitPre (capΘ at4 sat ends).ks.toK (st.S.view c) a (splitRegions st.S rs)
  | .bootExit => ¬ EndsMet (at4 := at4) (sat := sat) (ends := ends) c .bootExit st
  | _ => False

instance [∀ e p k, Decidable (ends e p k)] (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Decidable (Bars c d st) := by unfold Bars; split <;> infer_instance

theorem Bars.illegal {c : Nat} {d : Demand (capΘ at4 sat ends)} {st : Shared} (h : Bars c d st) : ¬ Legal c d st := fun hl => by
  unfold Bars at h
  split at h
  · exact h hl.1
  · exact h hl.1
  · exact h hl.1
  · exact h hl.1
  · refine h fun q hq => ?_
    by_cases he : Ended st.S c (.bootExit : Demand (capΘ at4 sat ends)) q
    · exact .inl (hl.2.2 q hq he)
    · exact .inr he
  · exact h

/-- **A program that can ask for such a request is accepted with no terms** (B1.7; B7.1). -/
theorem refused {l : List (Nat × Stride)} {c : Nat} (h : Strolled P m l fun σ => OptP (pendingOf P σ c) (fun d => Bars c d σ.st) False) (N : Concert (capΘ at4 sat ends) Empty) (D : Roster → Dom (capΘ at4 sat ends) Empty) : ¬ SafeConcurrent N D (Ext.empty (capΘ at4 sat ends)) m P := fun hS => by
  obtain ⟨h, σ, hr, -, hb⟩ := h
  unfold pendingOf at hb
  cases hq : σ.Q c with
  | none => rw [hq] at hb; exact hb.elim
  | some q =>
    rw [hq, Option.bind_some] at hb
    split at hb
    · rename_i d hd; exact Bars.illegal hb ((concurrent_safe hS hr).2 q d hq hd).1
    · exact hb.elim

end

end Ern.Corpus.ControlFlow.Paths

namespace Ern.Corpus.ControlFlow.Handled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-- The program of the handle, without the call of the terminator: the entry drops the handle. -/
def abandoned (v : Nat) : Program Θf Empty := { program v with entry := series [once (.write (.var 1) (datum v)), starts.plan start.sig] }

/-- **CF-T49** (B7.38–39; B5.9.1): the entry drops the handle: its mark is still due when the entry asks for its end, and the termination contract does not permit it. With `join(end self)` the same program is accepted (`handled_accepted`). -/
theorem abandoned_refused (m : Mach) (N : Concert _ Empty) (D : Roster → Dom _ Empty) : ¬ SafeConcurrent N D (Ext.empty _) m (abandoned 5) :=
  refused (c := 0) (l := [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify)), (0, .launch 1 [9] []), (0, .did (.write 6 8 [1])),
      (0, .did (.write 6 9 [49])), (0, .did (.move 6 6 4 1)), (0, .did .exit)]) (roamed [(0, 76, 0)] (by decide +kernel)) N D

end Ern.Corpus.ControlFlow.Handled

namespace Ern.Corpus.ControlFlow.Cancelled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-- The program of the cancellation, where the path that launches nothing does not settle `env`. -/
def skipping (n : Nat) : Program (Θo Φ) Empty :=
  { program n with entry := series [once (.write (.var 1) (datum 0)), once (.write (.var 2) (datum 0)), once (.write (.var 3) (datum 49)), once (.write (.var 4) (datum n)), emitting.plan signal.sig, once (.observe (.var 1) .acquire) (some 40),
    .cond (.var 40) (once (.write (.var 5) (datum 2)))
      (series [engaged, once (.readV (.var 4)) (some 44), .cond (.var 44) (once (.write (.var 5) (datum 1))) (once (.write (.var 5) (datum 0)))]),
    once (.join (.var 22)), once (.readV (.var 5)) (some 41)] }

/-- **B7.18, B8.2.4** (« Before first invocation »): the first control sees the request, the task that would settle `env` is not launched, and nothing settles it: the entry cannot end. In `cancelled_accepted` this path settles it; once the task is published, even just before the request, it enters, and its first control is inside (`cancelled_forwards`, `cancelled_late`). -/
theorem skipping_refused (m : Mach) (N : Concert _ Empty) (D : Roster → Dom _ Empty) : ¬ SafeConcurrent N D (Ext.empty _) m (skipping 5) :=
  refused (c := 0) (l := [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [0])), (0, .did (.write 2 2 [49])), (0, .did (.write 3 3 [5])), (0, .did (.derive 0 0 .observe)), (0, .launch 1 [5] []), (1, .did (.write 6 5 [0])), (1, .store 0 [1]), (1, .finish),
      (0, .see 0 1), (0, .did (.write 4 4 [2])), (0, .join 1), (0, .did (.read 4 4))]) (roamed [(0, 23, 0), (1, 9, 0), (0, 13, 1)] (by decide +kernel)) N D

end Ern.Corpus.ControlFlow.Cancelled

namespace Ern.Corpus.ControlFlow.Peeking

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-- The flag is `Atomic`. -/
abbrev Φ : List Nat := [1]

/-- Two places of the creator, with a yielded `Modify` on the first one and a yielded `Observe` on the second one. -/
def handed : Pat where
  ext := 2
  A := [foreign, foreign, ⟨.modify, some 0, [0], .frame 1, true⟩, ⟨.observe, some 1, [1], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.init, .init]
  D := [[], []]
  dead := [false, false]
  solo := false

/-- **The contract of the task** (B7.1; B6.15.2): any content before; 7 in the first place after its C7. It says nothing of the flag. -/
def telling : Errand where
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  q := handed
  V := [none, none]
  t := ⟨[(0, .desig 2 0), (1, .desig 3 1)], [], none⟩
  who := [(0, true), (1, true), (0, false), (1, false)]
  sites := [(0, 0), (1, 0)]
  eff := [0]
  V' := [some 7, none]
  needs := [(0, .modify), (1, .observe)]
  flags := [1]

/-- `tell(p, f)`: `*p = 7; store release f 1`. -/
def tell : Func (Θo Φ) Empty where
  name := 21
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 11] }
  body := .seq (once (.write (.var 10) (datum 7))) (once (.store (.var 11) (some .release) (datum 1)))

def telling₁ : Launch (Θo Φ) Empty where
  site := { fn := .code 21, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }, { param := 1, opd := .var 2, held := 23, taken := 24 }] }
  task := 22

def names : Names := [(1, .desig 0 0), (2, .desig 1 1)]

/-- `let mut x = 5; let f = 0; let k = launch tell(&mut x, &f); if load acquire f { ... }; join k; x`. -/
def entry (seen : Plan (Θo Φ) Empty) : Plan (Θo Φ) Empty := series [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 0)), telling₁.plan tell.sig, once (.observe (.var 2) .acquire) (some 40), .cond (.var 40) seen .skip, once (.join (.var 22)), once (.readV (.var 1)) (some 41)]

def program (seen : Plan (Θo Φ) Empty) : Program (Θo Φ) Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look names
  entry := entry seen
  funs := [tell]

/-- The entry reads `x` as soon as the flag is 1. -/
def peeking : Program (Θo Φ) Empty := program (once (.readV (.var 1)) (some 42))

/-- The entry awaits the task when the flag is 1, then reads `x`. -/
def asking : Program (Θo Φ) Empty := program (.seq (once (.join (.var 22))) (once (.readV (.var 1)) (some 42)))

def terms : Roll := [(21, telling)]
def hires : List (Hire Φ) := [{ F := tell, K := telling }]

def front : Front where
  shape := [(none, 0), (none, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [0, 1, 4, 3], iq := [0, 1], codes := [] }] }

theorem tell_holds : ∀ x ∈ hires, x.Holds := by decide +kernel

theorem asking_weaves : front.Weaves asking terms := by decide +kernel

/-- **HC-05** (B7.1; B1.8): the load of the flag gives 1 before the task has done anything: the machine allows it, with typed observations. The entry asks for a read of `x` while the task has its only `Modify`: the value of the flag gives no right. A graph where this load has no source does not make the program an accepted one. -/
theorem peeking_refused (m : Mach) (N : Concert _ Empty) (D : Roster → Dom _ Empty) : ¬ SafeConcurrent N D (Ext.empty _) m peeking :=
  refused (c := 0) (l := [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [0])), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [4, 3] []), (0, .see 1 1)]) (roamed [(0, 35, 1)] (by decide +kernel)) N D

theorem asking_sited : asking.Sited := by
  have h₁ : asking.sigs 21 = some tell.sig := congrArg (Option.map Func.sig) (resolves (P := asking) (F := tell) rfl (by decide +kernel))
  have ops : ∀ {h : Head (Θo Φ) Empty} {x : Option Nat}, Sited asking.sigs (once h x) := .op .skip .skip
  refine ⟨series_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .launch h₁ (by decide) (by decide) (silent_sited rfl) | exact .cond (.seq ops ops) .skip
  · cases List.mem_singleton.1 hg; exact .seq ops ops

/-- **The twin of `peeking` is accepted** (HC-05; B7.1), on both machines: whatever the flag says, the entry reads `x` after the C8 only, when the right is back and the write is in order. -/
theorem asking_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ) terms) (fun ρ => Woven.weaving (entryWeave (Φ := Φ) terms m ρ)) (Ext.empty (Θo Φ)) m asking :=
  Front.concurrent (E := front) tell_holds (init_of rfl fun _ => rfl) asking_sited ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ asking_weaves ⟨by repeat' first | exact trivial | exact rfl | constructor, nofun⟩

theorem asking_grounded : asking.Grounded := series_grounded (names := names) (fun _ => rfl) (by decide) (n := 2) (m := 2) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- The load misses the flag: the entry awaits the task after the condition. -/
theorem asking_waits (m : Mach) : Realized (reference _) asking m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [0])), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [4, 3] []), (0, .see 1 0),
      (1, .did (.write 5 2 [0])), (1, .did (.write 4 0 [7])), (1, .store 1 [1]), (1, .finish), (0, .join 1), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 37, 0), (1, 12, 0), (0, 5, 1)] ?_ ?_ <;> decide +kernel

/-- The load reads the publication of the task: the entry awaits it at once, reads 7, and awaits it again. -/
theorem asking_hears (m : Mach) : Realized (reference _) asking m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [0])), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [4, 3] []), (1, .did (.write 5 2 [0])),
      (1, .did (.write 4 0 [7])), (1, .store 1 [1]), (1, .finish), (0, .see 1 1), (0, .join 1), (0, .did (.read 0 0)), (0, .join 1), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [7]) ∧ seenAt σ 42 = some (.data [7]) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 28, 1), (1, 12, 0), (0, 18, 1)] ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Peeking
