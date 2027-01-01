import Ern.Corpus.ControlFlowExternal
import Ern.Corpus.ControlFlowExternalLock
import Ern.Corpus.ControlFlowSalvaged

/-!
# Control flow corpus: the four sites of D.8.4, and the external declarations (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, D.8.4. Each site is exercised elsewhere, and the link with the declarations T01 to T15 is here.

* **B1.3**, a success of C8 does not use up the completion: an unknown target is refused, a live one is awaited, an ended one is observed by two contexts, and by the first one again, each time with its own edge (`observations`); nothing orders the observers (`observers_unordered`). At the kernel, `completion_kept`: the state does not change, so the same request stays possible. The receiver of a library that has been consumed is refused by its own contract before a second call: `twice_refused`. That is another layer.
* **B3.5.5**, the two corrections: the collision of two open occurrences at the same exact position (`colliding_refused`, with `attached_apart` and `written_or_ended`; for the kernel, `External.HC04.both_orders_accepted`); and the common container that is not transported (`transfer_within`, `moved_inside`, `moved_outside`). The four classes of a unit before the update are there: with both positions, with the source only, with the destination only, with neither. The controls A-2, B-08 and B-09: `ControlFlowContrasts`, `ControlFlowTurns`, `ControlFlowRepeated`, `ControlFlowCommon` and `ControlFlowJoins`.
* **B7.21**, a recovery while the recorded grant is active: `prefix_disorderly`, on the very state of T01. The conditions of S2 C18 are met there, and those of C18.1 and C18.2 fail one at a time in `recovery_refused` and in T05; the discipline refuses the recovery, and accepts it once the recorded grant has ended. The order is another matter (`recovery_unordered`, `recovery_ordered`; S2 C48, C49), and so are the rights (`recover_effect`) and the encapsulation (T04).
* **B7.33**, the owners that move: `External.Passe2.empty_derivative_refused_now`, beside T11. The frames of the others, the suspended ones too, at an O4 and at the start of each transfer of a C5 (`empty_lent`, `suspended_holder`, `retained`); the frames of the creator after the yields (`empty_kept`, `kept_or_yielded`); the storage that a container keeps (`owner_stays`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.FourSites

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.External

/-- **A success of C8 leaves the state as it is** (B1.3; S2 C8): the completion that it relies on is still there, for the same observer and for each other live one. -/
theorem completion_kept {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c d : Nat} (h : LStep ks L (.join c d) st st') : st' = st ∧ ∀ c', st.1.Live c' → LStep ks L (.join c' d) st st := by
  cases h with
  | join h =>
    cases h with
    | ok _ hd => exact ⟨rfl, fun c' hc' => .join (.ok hc' hd)⟩

/-- The state of T01 where the grant 3 is recorded and active; and the same one once this grant has ended by an O3. -/
def holding₃ : Shared := ⟨HC01.e3, fun _ => none, ⟨HC01.reg3, []⟩⟩
def given₃ : Shared := ⟨HC01.e3.set (releaseEff (HC01.e3.view 0) 3), fun _ => none, ⟨HC01.reg3, []⟩⟩

/-- **The recovery of T01 is refused by the discipline** (B7.21; D.8.4), whatever the contracts of the tasks and the past: S2 accepts it, and the recorded grant is active, though it covers nothing. Once this grant has ended, its inactive record prevents nothing: both accept. -/
theorem prefix_disorderly : (ResetLockPre mutexLayout holding₃.S holding₃.L.reg 0 0 ∧ holding₃.S.flat.Active 3 ∧ ∀ (W : Crew Θm Empty) (h : Past Θm Empty), ¬ W.Orderly 0 h (.mutex (.recover (0, 0))) holding₃) ∧
    ResetLockPre mutexLayout given₃.S given₃.L.reg 0 0 ∧ ¬ given₃.S.flat.Active 3 ∧ ∀ (W : Crew Θm Empty) (h : Past Θm Empty), W.Orderly 0 h (.mutex (.recover (0, 0))) given₃ := by
  have h₁ : lockAt mutexLayout holding₃.S holding₃.L.reg 0 = some 0 ∧ lockAt mutexLayout given₃.S given₃.L.reg 0 = some 0 := by decide +kernel
  refine ⟨⟨HC01.prefix_ok.2.2.2.2.2.1, HC01.prefix_ok.2.2.2.2.1, fun W h ho => ho 0 ⟨2, some 3⟩ 3 h₁.1 rfl rfl HC01.prefix_ok.2.2.2.2.1⟩, by unfold ResetLockPre; decide +kernel, by decide +kernel, fun W h i e g hi he hg => ?_⟩
  cases h₁.2.symm.trans hi
  cases he
  cases hg
  decide +kernel

end Ern.Corpus.ControlFlow.FourSites
