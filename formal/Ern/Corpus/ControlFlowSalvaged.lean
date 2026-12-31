import Ern.Corpus.ControlFlowScripted
import Ern.ControlFlow.Positions

/-!
# Control flow corpus: the locks and the observations, in scripts with their graphs (test module)

A lock M is the place 0, a local of the entry: its slot is the place 1, which stores the `guarded` authority, and its controller the place 2; it owns the protected storage, the place 3 (B7.19). The verdicts of the kernel, of the discipline and of the order are separate (B7.20–21, B7.33, D.8.4).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripted

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events
open Ern.Corpus.ControlFlow.Scripts (Unkept decUnkept)

/-- The controllers are `Atomic`: that of M, and that of the place to which one of the scripts moves it. -/
abbrev every : Sat := fun _ _ _ => True
abbrev Θm : Contracts := capΘ [2, 6] every dueF
abbrev Act₂ := Deed [2, 6] every dueF

abbrev whole : UnitShape := [Scripts.cell, (some 0, 0), (some 0, 0)]

/-- The entry makes M: the content 5 is protected. -/
def building : List Act₂ := [(0, .bootEnter [] whole, .none), (0, .write 0 0 [0, 0], .none), (0, .alloc 0 0 [Scripts.cell], .none), (0, .write 1 3 [5], .none), (0, .derive 1 3 .modify, .none), (0, .install 2 0 1, .none), (0, .mutex (.create (0, 0)), .none)]

/-- A, the context 1, shares M by the authority 3; it acquires it, with the grant 4, and writes 7. -/
def holdingA : List Act₂ := building ++ [(0, .derive 0 0 .observe, .none), (0, .launch [3] [] [], .none), (1, .mutex (.acquire (3, 0) [Scripts.cell]), .none), (1, .write 4 3 [7], .none)]

/-- A and B, the contexts 1 and 2, share M by the authorities 3 and 4; A acquires it, with the grant 5, and writes 7. -/
def sharing : List Act₂ := building ++ [(0, .derive 0 0 .observe, .none), (0, .derive 0 0 .observe, .none), (0, .launch [3] [] [], .none), (0, .launch [4] [] [], .none), (1, .mutex (.acquire (3, 0) [Scripts.cell]), .none), (1, .write 5 3 [7], .none)]

/-! ## The end of a grant without a C17 (CF-T18) -/

/-- **CF-T18**: the O3 of the grant gives the protected storage back to nobody. The entry records a grant that is no longer active, and the acquisition of B is legal and waits. After a C17, B acquires, reads 7, and its read is in order after the write of A. -/
theorem ended_grant : Did (sharing ++ [(1, .release 5, .none)]) (fun st => (¬ st.S.flat.Active 5 ∧ st.L.reg.map (·.grant) = [some 5]) ∧ Awaiting ((2, .mutex (.acquire (4, 0) [Scripts.cell]), .none) : Act₂) st) ∧
    Orders (reference Θm) (sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none), (2, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (2, .readV 6 3, .content [7])]) fun st => st.L.reg.map (·.grant) = [some 6] :=
  ⟨did (by decide +kernel), orders (by decide +kernel)⟩

/-! ## Abandonment and recovery (CF-T36; B7.21) -/

/-- The conditions of the recovery by the entry (S2 C18), one by one: the exercise of `Modify` on `guarded` (C18.1), and no active derivative on what it protects (C18.2). -/
def Recoverable (st : Shared) : Prop := OptP (lockAt mutexLayout st.S st.L.reg 0) (fun i => ResetLockPre mutexLayout st.S st.L.reg 0 i) False

instance (st : Shared) : Decidable (Recoverable st) := by unfold Recoverable; infer_instance

/-- What the entry does then: it recovers M, acquires it, and reads. -/
def salvaging : List Act₂ := [(0, .mutex (.recover (0, 0)), .none), (0, .mutex (.acquire (0, 0) [Scripts.cell]), .none), (0, .readV 5 3, .content [7])]

/-- **CF-T36, first level** (S2 C18.1): A has ended its grant and still shares M: the entry cannot exercise `Modify` on `guarded`, though nothing covers the protected storage. If A has given back the access and keeps the grant, C18.2 fails instead. -/
theorem recovery_refused : Did (holdingA ++ [(1, .release 4, .none)]) (fun st => (¬ (st.S.view 0).ExercisableAt 2 .modify ∧ NoCoveringDesc st.S 2) ∧ ¬ Recoverable st) ∧
    Did (holdingA ++ [(1, .release 3, .none)]) (fun st => ((st.S.view 0).ExercisableAt 2 .modify ∧ ¬ NoCoveringDesc st.S 2) ∧ ¬ Recoverable st) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- **CF-T36, second level**: A has ended the grant and its access by O3, and lives. The recovery is legal, and the discipline admits it, since the recorded grant is inactive; but nothing orders the write of A before the read of the entry: it is a data race. -/
theorem recovery_unordered : Did (holdingA ++ [(1, .release 4, .none), (1, .release 3, .none)]) (fun st => Recoverable st ∧ ¬ st.S.flat.Active 4) ∧ Races (reference Θm) (holdingA ++ [(1, .release 4, .none), (1, .release 3, .none)] ++ salvaging) 10 15 :=
  ⟨did (by decide +kernel), races (by decide +kernel)⟩

/-- **CF-T36, third level**: the entry has observed the end of A before the recovery. Every loss and every pair in conflict is in order. -/
theorem recovery_ordered : Orders (reference Θm) (holdingA ++ [(1, .release 4, .none), (1, .release 3, .none), (1, .finish, .none), (0, .join 1, .none)] ++ salvaging) fun st => st.L.reg.map (·.grant) = [some 5] := orders (by decide +kernel)

/-! ## A protected authority without any leaf (HC-01; D.8.4) -/

/-- The same lock with an authority whose footprint is empty in its slot. -/
def hollow : List Act₂ := [(0, .bootEnter [] whole, .none), (0, .write 0 0 [0, 0], .none), (0, .alloc 0 0 [Scripts.cell], .none), (0, .write 1 3 [5], .none), (0, .split 1 3 [[3], []], .none), (0, .release 2, .none), (0, .install 3 0 1, .none), (0, .mutex (.create (0, 0)), .none), (0, .derive 0 0 .observe, .none), (0, .launch [4] [] [], .none)]

/-- The state after the acquisition of the kernel (S2 C16) by A, from the state `st`; it has given back the shared access then. -/
def gained (st : Shared) : Shared := effect 1 (.release 4 : Demand Θm) .none (effect 1 (.mutex (.acquire (4, 0) [Scripts.cell]) : Demand Θm) .none st)

/-- The same, once A has ended its grant by O3. -/
def ended₂ (st : Shared) : Shared := effect 1 (.release 5 : Demand Θm) .none (gained st)

/-- What the kernel asks for an acquisition, without the designation of a protected place, which a lock value gives (B7.20). -/
def Gains (st : Shared) : Prop := OptP ((lockAt mutexLayout st.S st.L.reg 0).bind (st.L.reg[·]?)) (fun e => e.Live st.S ∧ CtrlRight mutexLayout st.S e (st.S.view 1).top ∧ AcquireIndependent st.S 1 e.guarded ∧ (e.grant = none → AcquireGrantSensitive st.S 1 e.guarded)) False

instance (st : Shared) : Decidable (Gains st) := by unfold Gains; infer_instance

theorem gain_traced {st : Shared} (hg : Gains st) (he : Enabled (.mutex (.acquire (4, 0) [Scripts.cell]) : Demand Θm) st) (hf : Fenced (at4 := [2, 6]) (sat := every) (ends := dueF) 1 (.mutex (.acquire (4, 0) [Scripts.cell])) st) :
    ∃ lbls, EncapsulatedTrace Θm.pm Θm.ks Θm.L st.kern lbls (effect 1 (.mutex (.acquire (4, 0) [Scripts.cell]) : Demand Θm) .none st).kern := by
  have hpre : KPre 1 (.mutex (.acquire (4, 0) [Scripts.cell]) : Demand Θm) st := by
    show OptP (lockAt mutexLayout st.S st.L.reg 0) _ False
    unfold Gains at hg
    cases hi : lockAt mutexLayout st.S st.L.reg 0 with
    | none => rw [hi] at hg; exact hg.elim
    | some i =>
      cases hr : st.L.reg[i]? with
      | none => rw [hi, Option.bind_some, hr] at hg; exact hg.elim
      | some e => rw [hi, Option.bind_some, hr] at hg; exact ⟨e, hr, hg⟩
  obtain ⟨lbl, hl, hs⟩ := mutex_step (ob := .none) hpre he
  exact ⟨[lbl], .cons (fenced_encap (d := .mutex (.acquire (4, 0) [Scripts.cell])) trivial hf he .none (by simp [Shape]) lbl (by rw [hl]; exact .head _)) hs .nil⟩

/-- **HC-01** (B7.21; D.8.4): the authority of the slot covers no leaf. In the kernel, A acquires the lock, and its grant is active, without any leaf; it has given back the shared access. No request of the machine makes this acquisition: there is no protected place to designate. The kernel admits the recovery by the entry, since C18.2 says nothing of a grant without any leaf; the discipline refuses it,
since it would erase an acquisition that is in force: after it, a second acquisition would give a second active grant. If the grant has ended, its inactive record blocks nothing, and both verdicts accept the recovery. -/
theorem hollow_recovery : Did hollow fun st => (∃ lbls, EncapsulatedTrace Θm.pm Θm.ks Θm.L st.kern lbls (gained st).kern) ∧ pointee st.S [Scripts.cell] 3 = none ∧
    (((gained st).L.reg.map (·.grant) = [some 5] ∧ (gained st).S.flat.Active 5 ∧ (gained st).S.flat.afp 5 = []) ∧ Recoverable (gained st) ∧ ∀ (W : Crew Θm Empty) (h : Past Θm Empty), ¬ W.Orderly 0 h (.mutex (.recover (0, 0))) (gained st)) ∧
    ((ended₂ st).L.reg.map (·.grant) = [some 5] ∧ ¬ (ended₂ st).S.flat.Active 5) ∧ Recoverable (ended₂ st) ∧ ∀ (W : Crew Θm Empty) (h : Past Θm Empty), W.Orderly 0 h (.mutex (.recover (0, 0))) (ended₂ st) := by
  have H : Did hollow fun st => ((Gains st ∧ Enabled (.mutex (.acquire (4, 0) [Scripts.cell]) : Demand Θm) st ∧ Fenced (at4 := [2, 6]) (sat := every) (ends := dueF) 1 (.mutex (.acquire (4, 0) [Scripts.cell])) st) ∧ Doable ((1, .release 4, .none) : Act₂) (effect 1 (.mutex (.acquire (4, 0) [Scripts.cell]) : Demand Θm) .none st)) ∧
      pointee st.S [Scripts.cell] 3 = none ∧ (((gained st).L.reg.map (·.grant) = [some 5] ∧ (gained st).S.flat.Active 5 ∧ (gained st).S.flat.afp 5 = []) ∧ Recoverable (gained st)) ∧ (((ended₂ st).L.reg.map (·.grant) = [some 5] ∧ ¬ (ended₂ st).S.flat.Active 5) ∧ Recoverable (ended₂ st)) ∧
      lockAt mutexLayout (gained st).S (gained st).L.reg 0 = some 0 ∧ lockAt mutexLayout (ended₂ st).S (ended₂ st).L.reg 0 = some 0 := did (by decide +kernel)
  refine ⟨H.1, ?_⟩
  obtain ⟨-, ⟨⟨g₁, g₂, g₃⟩, g₄⟩, g₅, ⟨g₆, g₇⟩, ⟨g₈, g₉⟩, g₁₀, g₁₁⟩ := H
  have only : ∀ {st : Shared}, st.L.reg.map (·.grant) = [some 5] → ∃ e, st.L.reg[0]? = some e ∧ e.grant = some 5 := fun {st} h => by
    cases hr : st.L.reg with
    | nil => rw [hr] at h; cases h
    | cons e l => rw [hr] at h; exact ⟨e, rfl, (List.cons.inj h).1⟩
  refine ⟨?_, g₅, ⟨g₆, g₇, fun W h ho => ?_⟩, g₈, g₉, fun W h i e g hi he hg => ?_⟩
  · obtain ⟨l₁, h₁⟩ := gain_traced g₁ g₂ g₃
    exact ⟨_, encapTrace_append h₁ (succ_trace g₄.succ)⟩
  · obtain ⟨e, he, hg⟩ := only g₆.1
    exact ho 0 e 5 g₁₀ he hg g₆.2.1
  · obtain ⟨e', he', hg'⟩ := only g₈.1
    cases g₁₁.symm.trans hi
    cases he'.symm.trans he
    cases hg'.symm.trans hg
    exact g₈.2

/-! ## The controller, and the lock that moves (B7.19–20; B7.33) -/

/-- **An ordinary write of the controller** (S2 C22.4): before the registration it is the initial write; once the lock lives, the same request, whose own conditions hold, is no step of the safe abstraction. So no store can come between a release and the acquisition that reads it. -/
theorem controller_closed : Did (building.take 6) (Doable ((0, .write 0 2 [1], .none) : Act₂)) ∧
    Did building (fun st => Check (at4 := [2, 6]) (sat := every) (ends := dueF) 0 (.write 0 2 [1]) st.S st.V ∧ ¬ Fenced (at4 := [2, 6]) (sat := every) (ends := dueF) 0 (.write 0 2 [1]) st) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- The creation that takes M whole (S2 C5), and its first condition that does not hold. -/
def Takes (st : Shared) : Prop := LaunchPre Θm.ks.toK st.S 0 [] (whole.at st.S.P.length) (boards st.S [(0, 0, 0)])

instance (st : Shared) : Decidable (Takes st) := by unfold Takes; infer_instance

/-- **The move of a lock while a third party has the grant** (B7.33; B8.2.4): as long as A shares M, the kernel already refuses the move, for the right of the creator on M. Once A has given back this access and keeps the grant, the kernel accepts it, and R1-M refuses it: A holds a derivative on the storage that M owns. After the C17 and the end of A, both accept it. -/
theorem lock_kept : Did holdingA (fun st => firstFailure Θm.ks.toK st.S 0 [] (whole.at st.S.P.length) (boards st.S [(0, 0, 0)]) = some (.right 0)) ∧ Did (holdingA ++ [(1, .release 3, .none)]) (fun st => Takes st ∧ ¬ Unkept 0 [] whole [(0, 0, 0)] st) ∧
    Did (holdingA ++ [(1, .mutex (.unlock (3, 0) (4, 3)), .none), (1, .release 3, .none), (1, .finish, .none), (0, .join 1, .none)]) (fun st => Takes st ∧ Unkept 0 [] whole [(0, 0, 0)] st) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-- The creator has observed A, and moves M whole into a task, where it is the place 4. The move conveys the value of the controller, which the release has put there (B8.3). -/
def moved₂ : List Act₂ := holdingA ++ [(1, .mutex (.unlock (3, 0) (4, 3)), .none), (1, .release 3, .none), (1, .finish, .none), (0, .join 1, .none), (0, .launch [] whole [(0, 0, 0)], .content [0])]

/-- **The lock is the same one at its new place** (S2 C12, C21; B7.5): the entry of the registry follows the positions, the controller is the place 6, and nothing is a lock at the old place. The task acquires it there, on the new unit: the write of A comes before its read, by the C8 and by the creation. -/
theorem lock_follows : Did moved₂ (fun st => (lockAt mutexLayout st.S st.L.reg 0 = none ∧ lockAt mutexLayout st.S st.L.reg 4 = some 0) ∧ controllerAt mutexLayout st.S 4 = some 6 ∧ Doable ((2, .mutex (.acquire (5, 4) [Scripts.cell]), .none) : Act₂) st) ∧
    Clears (reference Θm) (moved₂ ++ [(2, .mutex (.acquire (5, 4) [Scripts.cell]), .none), (2, .readV 6 3, .content [7]), (2, .mutex (.unlock (5, 4) (6, 3)), .none)]) 10 17 :=
  ⟨did (by decide +kernel), clears_through 1 0 14 2 ⟨.inl rfl, .inl rfl⟩ (by decide +kernel)⟩

/-! ## Observations and attempts (HC-03; CF-T46; CF-T35; B7.14; B7.23–25) -/

/-- **HC-03, CF-T46**: the observation of an unknown context is refused, and so is the request of a context that has ended; that of a live context is legal, and waits. After the end of 1, two observers succeed, and the first one succeeds again: each success has its own edge from the completion. -/
theorem observations : Did holdingA (fun st => ¬ JoinLegal st.S 0 7 ∧ Awaiting ((0, .join 1, .none) : Act₂) st) ∧
    Did ([(0, .bootEnter [] [Scripts.cell], .none), (0, .launch [] [] [], .none), (0, .launch [] [] [], .none), (1, .finish, .none)] : List Act₂) (fun st => ¬ st.S.Live 1 ∧ ¬ JoinLegal st.S 1 2) ∧
    Orders (reference Θm) [(0, .bootEnter [] [Scripts.cell], .none), (0, .launch [] [] [], .none), (0, .launch [] [] [], .none), (1, .finish, .none), (2, .join 1, .none), (0, .join 1, .none), (0, .join 1, .none), (2, .join 1, .none)] fun _ => True :=
  ⟨did (by decide +kernel), did (by decide +kernel), orders (by decide +kernel)⟩

/-- B asks for M twice while A has it; then A releases it, and B acquires it. -/
def contending : List Act₂ := sharing ++ [(2, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (2, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (1, .mutex (.unlock (3, 0) (5, 3)), .none), (2, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (2, .readV 6 3, .content [7])]

/-- **The attempts of a waiting context are real accesses** (CF-T46; CF-T35; B7.14; B7.23–25): each of the two requests that wait has a load of the controller, by B, which finds it occupied; none of them is a refusal, nor changes the state. The write of A comes before the read of B by the handoff of the lock, whatever these loads are. -/
theorem attempts : Went [] blank contending (fun H s => Graphed (reference Θm) H s contending.length ∧ Tried (reference Θm) H 2 13 (.load 2 .relaxed 1) ∧ Tried (reference Θm) H 2 14 (.load 2 .relaxed 1)) ∧ Clears (reference Θm) contending 12 17 :=
  ⟨trying (by decide) (by decide +kernel), clears_by 1 2 ⟨.inl rfl, .inl rfl⟩ (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Scripted
