import Ern.ControlFlow.Escape
import Ern.ControlFlow.Invocations
import Ern.Corpus.ControlFlowAbandoned
import Ern.Corpus.ControlFlowAdapters
import Ern.Corpus.ControlFlowAdverse
import Ern.Corpus.ControlFlowAdverseShared
import Ern.Corpus.ControlFlowArguments
import Ern.Corpus.ControlFlowBarred
import Ern.Corpus.ControlFlowBatchRuns
import Ern.Corpus.ControlFlowBatched
import Ern.Corpus.ControlFlowBlocks
import Ern.Corpus.ControlFlowBoot
import Ern.Corpus.ControlFlowBounds
import Ern.Corpus.ControlFlowCancelled
import Ern.Corpus.ControlFlowCarriedLoss
import Ern.Corpus.ControlFlowCases
import Ern.Corpus.ControlFlowChosen
import Ern.Corpus.ControlFlowCleanup
import Ern.Corpus.ControlFlowCleared
import Ern.Corpus.ControlFlowCombined
import Ern.Corpus.ControlFlowCommon
import Ern.Corpus.ControlFlowContrasts
import Ern.Corpus.ControlFlowCutShort
import Ern.Corpus.ControlFlowDesignate
import Ern.Corpus.ControlFlowDestined
import Ern.Corpus.ControlFlowDomains
import Ern.Corpus.ControlFlowDoubled
import Ern.Corpus.ControlFlowDoubledClosing
import Ern.Corpus.ControlFlowDoubledCut
import Ern.Corpus.ControlFlowDoubledEngaged
import Ern.Corpus.ControlFlowDoubledRuns
import Ern.Corpus.ControlFlowDoubledShort
import Ern.Corpus.ControlFlowDoubledSignalled
import Ern.Corpus.ControlFlowDuties
import Ern.Corpus.ControlFlowElsewhere
import Ern.Corpus.ControlFlowEnded
import Ern.Corpus.ControlFlowExits
import Ern.Corpus.ControlFlowExternal
import Ern.Corpus.ControlFlowExternalLock
import Ern.Corpus.ControlFlowFourSites
import Ern.Corpus.ControlFlowGlobal
import Ern.Corpus.ControlFlowHidden
import Ern.Corpus.ControlFlowInjected
import Ern.Corpus.ControlFlowInstalled
import Ern.Corpus.ControlFlowInternal
import Ern.Corpus.ControlFlowIsolated
import Ern.Corpus.ControlFlowJoins
import Ern.Corpus.ControlFlowKeptLocal
import Ern.Corpus.ControlFlowKernel
import Ern.Corpus.ControlFlowKernelRows
import Ern.Corpus.ControlFlowLineage
import Ern.Corpus.ControlFlowLoaned
import Ern.Corpus.ControlFlowLoops
import Ern.Corpus.ControlFlowMovements
import Ern.Corpus.ControlFlowOccurrences
import Ern.Corpus.ControlFlowPlaced
import Ern.Corpus.ControlFlowPooled
import Ern.Corpus.ControlFlowProtected
import Ern.Corpus.ControlFlowReentered
import Ern.Corpus.ControlFlowReinvoked
import Ern.Corpus.ControlFlowRepeated
import Ern.Corpus.ControlFlowResults
import Ern.Corpus.ControlFlowResumed
import Ern.Corpus.ControlFlowRetried
import Ern.Corpus.ControlFlowSalvaged
import Ern.Corpus.ControlFlowSequenced
import Ern.Corpus.ControlFlowSettled
import Ern.Corpus.ControlFlowSilent
import Ern.Corpus.ControlFlowSpent
import Ern.Corpus.ControlFlowStatic
import Ern.Corpus.ControlFlowStopped
import Ern.Corpus.ControlFlowSynchronized
import Ern.Corpus.ControlFlowTransmitted
import Ern.Corpus.ControlFlowTurns
import Ern.Corpus.ControlFlowUnordered
import Ern.Corpus.ControlFlowWords
import Ern.Corpus.ControlFlowWorldsBroken
import Ern.Corpus.ControlFlowWorldsClosing
import Ern.Corpus.ControlFlowWorldsCommands
import Ern.Corpus.ControlFlowWorldsEngaged
import Ern.Corpus.ControlFlowWorldsFull
import Ern.Corpus.ControlFlowWorldsHalted
import Ern.Corpus.ControlFlowWorldsKept
import Ern.Corpus.ControlFlowWorldsOrdered
import Ern.Corpus.ControlFlowWorldsPartial
import Ern.Corpus.ControlFlowWorldsReduced
import Ern.Corpus.ControlFlowWorldsRepaired
import Ern.Corpus.ControlFlowWorldsSignalled
import Ern.Corpus.ControlFlowWorldsWords

/-!
# Control flow corpus: the statements of each case (test module)

For each case of C.1, each site of D.8.4, each declaration of D.8.5, each case CF-T of Appendix C, each adverse case S3-HC and each local case of B4.10.2 and B5.12.2: the statements that treat it, and the limit of what they say. A name that does not exist is an error of this module. The level of each statement is in its own text: a verdict of the kernel, of the discipline, of a designated plan or of a graph is no acceptance of a program.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Ledger

/-- A case, the statements that treat it, and their limit. -/
structure Entry where
  case : String
  statements : List Lean.Name
  limit : String

/-- `n` cases, all distinct, each with a statement. -/
def Counted (l : List Entry) (n : Nat) : Prop := l.length = n ∧ (l.map (·.case)).Nodup ∧ ∀ e ∈ l, e.statements ≠ []

instance (l : List Entry) (n : Nat) : Decidable (Counted l n) := by unfold Counted; infer_instance

/-- The 33 rows of C.1, with the checks of D.8.2 and D.8.3. -/
def rows : List Entry := [
  ⟨"HC-01", [``Ern.Corpus.ControlFlow.External.HC01.prefix_ok, ``Ern.Corpus.ControlFlow.External.HC01.two_active_grants, ``Ern.Corpus.ControlFlow.External.HC01.unlock_releases_the_recorded_grant_only, ``Ern.Corpus.ControlFlow.External.HC01.encapsulated, ``Ern.Corpus.ControlFlow.External.HC01.retained_borrow_blocks_recovery, ``Ern.Corpus.ControlFlow.Scripted.hollow_recovery, ``Ern.Corpus.ControlFlow.Scripted.recovery_refused, ``Ern.Corpus.ControlFlow.Scripted.recovery_unordered, ``Ern.Corpus.ControlFlow.Scripted.recovery_ordered, ``Ern.Corpus.ControlFlow.Scripted.lock_kept], "scripts of the kernel, verdicts of the discipline, and the order of S2 C48, each apart; the contract of an abandonment stays with the library"⟩,
  ⟨"HC-02", [``Ern.Corpus.ControlFlow.External.HC02.transfer_into_pinned_destination, ``Ern.Corpus.ControlFlow.External.HC02.delivery_into_pinned_destination, ``Ern.Corpus.ControlFlow.Rows.pinned_source, ``Ern.Corpus.ControlFlow.Rows.pinned_destination, ``Ern.Corpus.ControlFlow.Rows.two_pins], "kernel, for the external contract that a pin asks; the write under a pin is the one that S1 §75 permits"⟩,
  ⟨"HC-03", [``Ern.Corpus.ControlFlow.join_classes_reached, ``Ern.Corpus.ControlFlow.join_two_observers, ``Ern.Corpus.ControlFlow.Scripted.observations, ``Ern.Corpus.ControlFlow.Unordered.observers_unordered, ``Ern.Corpus.ControlFlow.FourSites.completion_kept], "kernel and events; the consumed handle is a duty of the library, at its own level"⟩,
  ⟨"HC-04", [``Ern.Corpus.ControlFlow.External.HC04.both_orders_accepted, ``Ern.Corpus.ControlFlow.External.HC04.anchor_is_held, ``occurrences_collide, ``one_occurrence, ``intermediate_rank, ``Ern.Corpus.ControlFlow.colliding_refused, ``Ern.Corpus.ControlFlow.attached_apart, ``Ern.Corpus.ControlFlow.written_or_ended], "designated plans and kernel"⟩,
  ⟨"HC-05", [``Ern.Corpus.ControlFlow.Peeking.peeking_refused, ``Ern.Corpus.ControlFlow.Peeking.asking_accepted], "the refusal is for all public terms; the twin is accepted on both machines"⟩,
  ⟨"HC-06", [``Ern.Corpus.ControlFlow.Rows.losing, ``Ern.Corpus.ControlFlow.Rows.published_early, ``Ern.Corpus.ControlFlow.Rows.published_late, ``Ern.Corpus.ControlFlow.Rows.published_relaxed], "graphs that are given: no verdict on a program comes from them alone"⟩,
  ⟨"HC-07", [``Ern.Corpus.ControlFlow.Rows.overwritten, ``Ern.Corpus.ControlFlow.Rows.republished, ``Ern.Corpus.ControlFlow.Rows.extended, ``Ern.Corpus.ControlFlow.Rows.crossed_units, ``Ern.Corpus.ControlFlow.Scripted.recovery_unordered, ``Ern.Corpus.ControlFlow.Scripted.recovery_ordered], "graphs that are given; the incoming order of a recovery is apart"⟩,
  ⟨"HC-08", [``Ern.Corpus.ControlFlow.Scripted.comparison_orders, ``Ern.Corpus.ControlFlow.Scripted.comparison_branches, ``Ern.Corpus.ControlFlow.Scripted.write_classes, ``Ern.Corpus.ControlFlow.Rows.failed_comparison], "the static conditions on the orders and on the leaves; the two branches on the machine; the event of the failure"⟩,
  ⟨"HC-09", [``Ern.Corpus.ControlFlow.Cleanup.refused_ordinary, ``Ern.Corpus.ControlFlow.Cleanup.refused_error, ``Ern.Corpus.ControlFlow.Cleanup.unordered_return, ``Ern.Corpus.ControlFlow.Cleanup.awaited, ``Ern.Corpus.ControlFlow.Cleanup.settled_ordinary, ``Ern.Corpus.ControlFlow.Cleanup.settled_error], "the two ends of one scope, on the machine and with their events; no public terms are given for the good order"⟩,
  ⟨"HC-10", [``Ern.Corpus.ControlFlow.Rows.moved_diagnostic, ``Ern.Corpus.ControlFlow.Scripted.stored_ends], "kernel, under H1–H5 as hypotheses; EX-22 stays open"⟩,
  ⟨"HC-11", [``Ern.Corpus.ControlFlow.Rows.short_refused, ``Ern.Corpus.ControlFlow.Rows.stopped_between, ``Ern.Corpus.ControlFlow.Batched.batch_accepted, ``Ern.Corpus.ControlFlow.Batched.batch_short], "the capacity at the admission, and the cut between two transfers; OB-C09, OB-C14 and OB-C24 stay apart"⟩,
  ⟨"HC-12", [``Ern.Corpus.ControlFlow.Severed.stopped_delivery, ``Ern.Corpus.ControlFlow.Severed.stopped_before, ``Ern.Corpus.ControlFlow.Severed.resumed_delivery], "one stop on each side of the final O4, and the continuation without a stop"⟩,
  ⟨"HC-13", [``Ern.Corpus.ControlFlow.Rows.intervals_ordered, ``Ern.Corpus.ControlFlow.Rows.intervals_apart, ``Ern.Corpus.ControlFlow.Scripted.overlaid, ``Ern.Corpus.ControlFlow.Scripted.reused_bytes], "the intervals of two lives on the same bytes, with an order or without one"⟩,
  ⟨"HC-14", [``Ern.Corpus.ControlFlow.Rows.built_first, ``Ern.Corpus.ControlFlow.Rows.published_first, ``Ern.Corpus.ControlFlow.Combined.transits, ``Ern.Corpus.ControlFlow.Combined.crossed_first, ``Ern.Corpus.ControlFlow.Combined.crossed_between, ``Ern.Corpus.ControlFlow.Combined.crossed_last, ``Ern.Corpus.ControlFlow.Severed.private_states, ``Ern.Corpus.ControlFlow.Severed.cut_construction, ``Ern.Corpus.ControlFlow.Loaned.erased_excluded], "one program, one content, three places of an independent write; the loss of `V` alone is no step of the machine"⟩,
  ⟨"A-1", [``transfer_within, ``Ern.Corpus.ControlFlow.transfer_into, ``transfer_out_of, ``transfer_of, ``Ern.Corpus.ControlFlow.moved_inside, ``Ern.Corpus.ControlFlow.moved_outside], "designated plans; the collision of HC-04 is apart"⟩,
  ⟨"A-2", [``Ern.Corpus.ControlFlow.uninit_owner, ``Ern.Corpus.ControlFlow.owner_end_refused], "designated plans, with the end of the owner that is given"⟩,
  ⟨"A-3", [``Ern.Corpus.ControlFlow.External.Passe2.empty_derivative_passes_r1m_and_blocks_c7, ``Ern.Corpus.ControlFlow.External.Passe2.empty_derivative_refused_now, ``Ern.Corpus.ControlFlow.Scripts.empty_kept, ``Ern.Corpus.ControlFlow.Scripts.empty_lent, ``Ern.Corpus.ControlFlow.Scripts.suspended_holder], "R1-M on both machines of the discipline; the end of the derivative is a step of the kernel"⟩,
  ⟨"B-01", [``Ern.Corpus.ControlFlow.External.Passe2.reentrant_modify_receiver, ``Ern.Corpus.ControlFlow.Calls.reentry_refused, ``Ern.Corpus.ControlFlow.Calls.reentry_done, ``Ern.Corpus.ControlFlow.Reentered.recursion_accepted, ``Ern.Corpus.ControlFlow.Reentered.recursion_restores, ``Ern.Corpus.ControlFlow.Reinvoked.nested_refused, ``Ern.Corpus.ControlFlow.Reinvoked.nested_released, ``Ern.Corpus.ControlFlow.Reinvoked.nested_observed, ``Ern.Corpus.ControlFlow.Reinvoked.nested_apart], "kernel, and one accepted recursion"⟩,
  ⟨"B-02", [``Ern.Corpus.ControlFlow.External.Passe2.delivery_of_a_stored_borrow, ``Ern.Corpus.ControlFlow.Calls.own_local, ``Ern.Corpus.ControlFlow.Calls.own_anchor, ``Ern.Corpus.ControlFlow.Calls.caller_anchor, ``Ern.Corpus.ControlFlow.Calls.closing_refused, ``Ern.Corpus.ControlFlow.Calls.closing_done], "both machines"⟩,
  ⟨"B-03", [``Ern.Corpus.ControlFlow.External.Passe2.moved_holder_and_surviving_view, ``Ern.Corpus.ControlFlow.Movements.viewed_refused, ``Ern.Corpus.ControlFlow.Movements.viewing_refused, ``Ern.Corpus.ControlFlow.Movements.viewing_ended, ``Ern.ControlFlow.views_reanchored, ``Ern.ControlFlow.anchors_reanchored], "both machines; the anchors after an O7 are for every state"⟩,
  ⟨"B-04", [``Ern.Corpus.ControlFlow.Scenes.refresh_incomplete, ``Ern.Corpus.ControlFlow.Scenes.refresh_whole, ``Ern.Corpus.ControlFlow.Scenes.refresh_replaced, ``Ern.Corpus.ControlFlow.Scenes.taken_again, ``Ern.Corpus.ControlFlow.Scenes.taken_fresh, ``Ern.Corpus.ControlFlow.Reinvoked.emptied_refused, ``Ern.Corpus.ControlFlow.Reinvoked.emptied_success, ``Ern.Corpus.ControlFlow.Reinvoked.mended_error, ``Ern.Corpus.ControlFlow.Reinvoked.twice_refused, ``Ern.Corpus.ControlFlow.Reinvoked.twice_renewed], "both machines, one call at a time"⟩,
  ⟨"B-05", [``Ern.Corpus.ControlFlow.External.Passe2.empty_derivative_passes_r1m_and_blocks_c7, ``Ern.Corpus.ControlFlow.Scripts.owner_stays, ``Ern.Corpus.ControlFlow.Scripts.covering_yield, ``Ern.Corpus.ControlFlow.Scripts.witness_blocks], "kernel and discipline"⟩,
  ⟨"B-06", [``Ern.Corpus.ControlFlow.incomplete_exits, ``Ern.Corpus.ControlFlow.b06], "static judgment, with the infinite executions of the loop"⟩,
  ⟨"B-07", [``Ern.Corpus.ControlFlow.before_divergence, ``Ern.Corpus.ControlFlow.b07_join, ``Ern.Corpus.ControlFlow.b07_divergence, ``Ern.Corpus.ControlFlow.resumed_refused, ``Ern.Corpus.ControlFlow.resumed_derived, ``Ern.Corpus.ControlFlow.b07_raw, ``Ern.Corpus.ControlFlow.b07_typed, ``Ern.Corpus.ControlFlow.b07_initialized, ``Ern.Corpus.ControlFlow.b07_exec], "static judgment, and the executions of the domain"⟩,
  ⟨"B-08", [``Ern.Corpus.ControlFlow.deferred_read_first, ``Ern.Corpus.ControlFlow.skipped_action, ``Ern.Corpus.ControlFlow.unit_across_turns, ``Ern.Corpus.ControlFlow.unit_ended_each_turn, ``Ern.Corpus.ControlFlow.Scenes.skipped_turn, ``Ern.Corpus.ControlFlow.Scenes.last_turn, ``Ern.Corpus.ControlFlow.Scenes.deferred_turn, ``Ern.Corpus.ControlFlow.Scenes.early_anchor, ``Ern.Corpus.ControlFlow.Settled.open_across_turns], "designated plans, and both machines for the two edges"⟩,
  ⟨"B-09", [``Ern.Corpus.ControlFlow.common_positions, ``Ern.Corpus.ControlFlow.no_common_order, ``Ern.Corpus.ControlFlow.used_after_join, ``Ern.Corpus.ControlFlow.Settled.first_common_name, ``Ern.Corpus.ControlFlow.Settled.equal_ranks], "designated plans"⟩,
  ⟨"B-10", [``Ern.Corpus.ControlFlow.Scenes.carried_away, ``Ern.Corpus.ControlFlow.Scenes.carried_safe, ``Ern.Corpus.ControlFlow.Scenes.unregistered, ``Ern.Corpus.ControlFlow.Scenes.registered], "both machines, without another context"⟩,
  ⟨"B-11", [``Ern.Corpus.ControlFlow.Arenas.stale_refused, ``Ern.Corpus.ControlFlow.Arenas.observing_refused, ``Ern.Corpus.ControlFlow.Internal.observed_state], "the administration of the arena and the state of a selected function; the authenticity of a handle is of Specification 8"⟩,
  ⟨"B-12", [``Ern.Corpus.ControlFlow.Arenas.destination_refused, ``Ern.Corpus.ControlFlow.Arenas.exceeding_fails, ``Ern.Corpus.ControlFlow.Arenas.inside_refused, ``Ern.Corpus.ControlFlow.Arenas.diagnosed_refused, ``Ern.Corpus.ControlFlow.Arenas.attached_refused, ``Ern.Corpus.ControlFlow.Arenas.resolved_runs], "both machines, with the contract of the arena"⟩,
  ⟨"B-13", [``Ern.Corpus.ControlFlow.Arenas.pinned_clears, ``Ern.Corpus.ControlFlow.Arenas.suspended_refused, ``Ern.Corpus.ControlFlow.Arenas.pinned_refused, ``Ern.Corpus.ControlFlow.Arenas.unclosed_refused, ``Ern.Corpus.ControlFlow.Arenas.unpinned_runs, ``Ern.Corpus.ControlFlow.Arenas.external_hypothesis], "both machines; `K.ExternalDone` stays a hypothesis of the contracts"⟩,
  ⟨"B-14", [``Ern.Corpus.ControlFlow.Scripted.overlaid, ``Ern.Corpus.ControlFlow.Scripted.reused_bytes], "events; the graph of HC-13"⟩,
  ⟨"C-NNE", [``Ern.Corpus.ControlFlow.External.Passe2.batch_isolation, ``Ern.Corpus.ControlFlow.External.Passe2.batch_return, ``Ern.Corpus.ControlFlow.Doubled.doubled_typed, ``Ern.Corpus.ControlFlow.Doubled.doubled_raw, ``Ern.Corpus.ControlFlow.Doubled.doubled_reduces, ``Ern.Corpus.ControlFlow.Doubled.doubled_overlaps, ``Ern.Corpus.ControlFlow.Doubled.doubled_short, ``Ern.Corpus.ControlFlow.Doubled.doubled_none, ``Ern.Corpus.ControlFlow.Doubled.doubled_last, ``Ern.Corpus.ControlFlow.Doubled.doubled_idle, ``Ern.Corpus.ControlFlow.Doubled.doubled_whole, ``Ern.Corpus.ControlFlow.Doubled.aliased_refused, ``Ern.Corpus.ControlFlow.Doubled.accumulator_refused, ``Ern.Corpus.ControlFlow.Doubled.overlapping_refused, ``Ern.Corpus.ControlFlow.Doubled.faulty_accepted, ``Ern.Corpus.ControlFlow.Doubled.faulty_whole, ``Ern.Corpus.ControlFlow.Doubled.faulty_total, ``Ern.Corpus.ControlFlow.Doubled.waiting_observed, ``Ern.Corpus.ControlFlow.Doubled.halted_batch, ``Ern.Corpus.ControlFlow.Worlds.halted_batch_ordered, ``Ern.Corpus.ControlFlow.Doubled.asked_before, ``Ern.Corpus.ControlFlow.Doubled.asked_after, ``Ern.Corpus.ControlFlow.Doubled.asked_closing, ``Ern.Corpus.ControlFlow.Batched.batch_stops, ``Ern.Corpus.ControlFlow.Batched.batch_reduces], "the programs with a request to stop are executions with their events, not accepted ones; three fixed sites: no family without a bound (EX-14), no typed interface of a parallel loop (EX-04)"⟩,
  ⟨"C-ECS", [``Ern.Corpus.ControlFlow.Worlds.shared_word_refused, ``Ern.Corpus.ControlFlow.Worlds.missing_word_refused, ``Ern.Corpus.ControlFlow.Worlds.lent_word_refused, ``Ern.Corpus.ControlFlow.Worlds.owned_runs, ``Ern.Corpus.ControlFlow.Worlds.kept_typed, ``Ern.Corpus.ControlFlow.Worlds.kept_raw, ``Ern.Corpus.ControlFlow.Worlds.kept_whole, ``Ern.Corpus.ControlFlow.Worlds.kept_reduced, ``Ern.Corpus.ControlFlow.Worlds.kept_ordered, ``Ern.Corpus.ControlFlow.Worlds.commands_resolved, ``Ern.Corpus.ControlFlow.Worlds.commands_cut, ``Ern.Corpus.ControlFlow.Worlds.commands_reused, ``Ern.Corpus.ControlFlow.Worlds.commands_careless, ``Ern.Corpus.ControlFlow.Worlds.broken_typed, ``Ern.Corpus.ControlFlow.Worlds.broken_whole, ``Ern.Corpus.ControlFlow.Worlds.broken_cut, ``Ern.Corpus.ControlFlow.Worlds.broken_repaired, ``Ern.Corpus.ControlFlow.Worlds.spilled_typed, ``Ern.Corpus.ControlFlow.Worlds.partial_accepted, ``Ern.Corpus.ControlFlow.Worlds.partial_whole, ``Ern.Corpus.ControlFlow.Worlds.partial_none, ``Ern.Corpus.ControlFlow.Worlds.partial_two, ``Ern.Corpus.ControlFlow.Worlds.rows_asked_before, ``Ern.Corpus.ControlFlow.Worlds.rows_asked_after, ``Ern.Corpus.ControlFlow.Worlds.rows_asked_closing, ``Ern.Corpus.ControlFlow.Worlds.rows_waiting, ``Ern.Corpus.ControlFlow.Worlds.rows_halted, ``Ern.Corpus.ControlFlow.Worlds.rows_halted_ordered, ``Ern.Corpus.ControlFlow.Words.union_contract, ``Ern.Corpus.ControlFlow.Words.joined_marks, ``Ern.Corpus.ControlFlow.Words.lost_marks, ``Ern.Corpus.ControlFlow.Words.kept_marks], "the same for the request to stop; one entity that the commands name, logs of one record, no installation of the whole batch at once"⟩]

/-- The four sites of D.8.4. -/
def sites : List Entry := [
  ⟨"B1.3", [``Ern.Corpus.ControlFlow.join_classes_reached, ``Ern.Corpus.ControlFlow.join_wait_then_ok, ``Ern.Corpus.ControlFlow.join_two_observers, ``Ern.Corpus.ControlFlow.Scripted.observations, ``Ern.Corpus.ControlFlow.Unordered.observers_unordered, ``Ern.Corpus.ControlFlow.Reinvoked.twice_refused, ``Ern.Corpus.ControlFlow.FourSites.completion_kept], ""⟩,
  ⟨"B3.5.5", [``Ern.Corpus.ControlFlow.External.HC04.both_orders_accepted, ``occurrences_collide, ``transfer_within, ``one_occurrence, ``Ern.Corpus.ControlFlow.colliding_refused, ``Ern.Corpus.ControlFlow.attached_apart, ``Ern.Corpus.ControlFlow.written_or_ended, ``Ern.Corpus.ControlFlow.moved_inside, ``Ern.Corpus.ControlFlow.moved_outside], ""⟩,
  ⟨"B7.21", [``Ern.Corpus.ControlFlow.External.HC01.prefix_ok, ``Ern.Corpus.ControlFlow.External.HC01.unlock_releases_the_recorded_grant_only, ``Ern.Corpus.ControlFlow.External.HC01.two_active_grants, ``Ern.Corpus.ControlFlow.External.HC01.encapsulated, ``Ern.Corpus.ControlFlow.External.HC01.retained_borrow_blocks_recovery, ``Ern.Corpus.ControlFlow.Scripted.hollow_recovery, ``Ern.Corpus.ControlFlow.Scripted.recovery_refused, ``Ern.Corpus.ControlFlow.Scripted.recovery_unordered, ``Ern.Corpus.ControlFlow.Scripted.recovery_ordered], ""⟩,
  ⟨"B7.33", [``Ern.Corpus.ControlFlow.External.Passe2.empty_derivative_refused_now, ``Ern.Corpus.ControlFlow.Scripts.empty_kept, ``Ern.Corpus.ControlFlow.Scripts.empty_lent, ``Ern.Corpus.ControlFlow.Scripts.owner_stays, ``Ern.Corpus.ControlFlow.Scripts.suspended_holder, ``Ern.Corpus.ControlFlow.FourSites.prefix_disorderly], ""⟩]

/-- The fifteen declarations of D.8.5. -/
def declarations : List Entry := [
  ⟨"T01", [``Ern.Corpus.ControlFlow.External.HC01.prefix_ok], ""⟩,
  ⟨"T02", [``Ern.Corpus.ControlFlow.External.HC01.unlock_releases_the_recorded_grant_only], ""⟩,
  ⟨"T03", [``Ern.Corpus.ControlFlow.External.HC01.two_active_grants], ""⟩,
  ⟨"T04", [``Ern.Corpus.ControlFlow.External.HC01.encapsulated], ""⟩,
  ⟨"T05", [``Ern.Corpus.ControlFlow.External.HC01.retained_borrow_blocks_recovery], ""⟩,
  ⟨"T06", [``Ern.Corpus.ControlFlow.External.HC02.transfer_into_pinned_destination], ""⟩,
  ⟨"T07", [``Ern.Corpus.ControlFlow.External.HC02.delivery_into_pinned_destination], ""⟩,
  ⟨"T08", [``Ern.Corpus.ControlFlow.External.HC04.both_orders_accepted], ""⟩,
  ⟨"T09", [``Ern.Corpus.ControlFlow.External.HC04.anchor_is_held], ""⟩,
  ⟨"T10", [``Ern.Corpus.ControlFlow.External.Passe2.reentrant_modify_receiver], ""⟩,
  ⟨"T11", [``Ern.Corpus.ControlFlow.External.Passe2.empty_derivative_passes_r1m_and_blocks_c7], ""⟩,
  ⟨"T12", [``Ern.Corpus.ControlFlow.External.Passe2.delivery_of_a_stored_borrow], ""⟩,
  ⟨"T13", [``Ern.Corpus.ControlFlow.External.Passe2.moved_holder_and_surviving_view], ""⟩,
  ⟨"T14", [``Ern.Corpus.ControlFlow.External.Passe2.batch_isolation], ""⟩,
  ⟨"T15", [``Ern.Corpus.ControlFlow.External.Passe2.batch_return], ""⟩]

/-- The cases CF-T01 to CF-T61 of Appendix C. CF-T28 to CF-T30 are at the level of compatibility only. -/
def families : List Entry := [
  ⟨"CF-T01", [``Ern.Corpus.ControlFlow.init_on_each_path], ""⟩,
  ⟨"CF-T02", [``Ern.Corpus.ControlFlow.established_part], ""⟩,
  ⟨"CF-T03", [``Ern.Corpus.ControlFlow.consumed_on_a_branch], ""⟩,
  ⟨"CF-T04", [``Ern.Corpus.ControlFlow.carried_right], ""⟩,
  ⟨"CF-T05", [``Ern.Corpus.ControlFlow.bypassed_write], ""⟩,
  ⟨"CF-T06", [``Ern.Corpus.ControlFlow.deferred_last_use], ""⟩,
  ⟨"CF-T07", [``Ern.Corpus.ControlFlow.Calls.nested_blocks, ``Ern.Corpus.ControlFlow.Calls.disjoint_writes], ""⟩,
  ⟨"CF-T08", [``Ern.Corpus.ControlFlow.Calls.early_return, ``Ern.Corpus.ControlFlow.Calls.anchor_kept, ``Ern.Corpus.ControlFlow.Calls.anchor_none, ``Ern.Corpus.ControlFlow.Calls.early_abandons, ``Ern.Corpus.ControlFlow.Calls.early_ends], ""⟩,
  ⟨"CF-T09", [``Ern.Corpus.ControlFlow.Calls.lent_blocks, ``Ern.Corpus.ControlFlow.Calls.lent_first, ``Ern.Corpus.ControlFlow.Calls.lineage_exits], ""⟩,
  ⟨"CF-T10", [``Ern.Corpus.ControlFlow.Calls.early_end, ``Ern.Corpus.ControlFlow.Calls.identity_ends, ``Ern.Corpus.ControlFlow.Calls.reborrow_lasts], ""⟩,
  ⟨"CF-T11", [``Ern.Corpus.ControlFlow.Calls.caller_anchor], ""⟩,
  ⟨"CF-T12", [``Ern.Corpus.ControlFlow.Calls.own_local, ``Ern.Corpus.ControlFlow.Calls.own_anchor], ""⟩,
  ⟨"CF-T13", [``Ern.Corpus.ControlFlow.Calls.pinned_storage], ""⟩,
  ⟨"CF-T14", [``Ern.Corpus.ControlFlow.Calls.pinned_refused], ""⟩,
  ⟨"CF-T15", [``Ern.Corpus.ControlFlow.Scenes.consumed_first, ``Ern.Corpus.ControlFlow.Scenes.reserved_first, ``Ern.Corpus.ControlFlow.Calls.stop_direct, ``Ern.Corpus.ControlFlow.Calls.stop_nested, ``Ern.Corpus.ControlFlow.Severed.nested_refused], ""⟩,
  ⟨"CF-T16", [``Ern.Corpus.ControlFlow.deferred_consumed], ""⟩,
  ⟨"CF-T17", [``Ern.Corpus.ControlFlow.Scenes.mended, ``Ern.Corpus.ControlFlow.Scenes.propagated_inside], ""⟩,
  ⟨"CF-T18", [``Ern.Corpus.ControlFlow.Scripted.ended_grant], ""⟩,
  ⟨"CF-T19", [``Ern.Corpus.ControlFlow.Reinvoked.escaping_refused, ``Ern.Corpus.ControlFlow.Reinvoked.invoked_inside, ``Ern.Corpus.ControlFlow.Reinvoked.anchored_escapes], ""⟩,
  ⟨"CF-T20", [``Ern.Corpus.ControlFlow.Silences.claim_refused], ""⟩,
  ⟨"CF-T21", [``Ern.Corpus.ControlFlow.Scripts.covering_yield], ""⟩,
  ⟨"CF-T22", [``Ern.Corpus.ControlFlow.Scripts.owner_first], ""⟩,
  ⟨"CF-T23", [``Ern.Corpus.ControlFlow.Scripted.dying_local], ""⟩,
  ⟨"CF-T24", [``Ern.Corpus.ControlFlow.Scripted.loss_order], ""⟩,
  ⟨"CF-T25", [``Ern.Corpus.ControlFlow.Scripted.delegate_order], ""⟩,
  ⟨"CF-T26", [``Ern.Corpus.ControlFlow.Scripted.reused_bytes], ""⟩,
  ⟨"CF-T27", [``Ern.Corpus.ControlFlow.Scripted.construction_order], ""⟩,
  ⟨"CF-T28", [``Ern.Corpus.ControlFlow.Scripts.asleep_keeps], "compatibility only (B8.6; Q14, EX-15)"⟩,
  ⟨"CF-T29", [``Ern.Corpus.ControlFlow.Scripts.asleep_pin], "compatibility only (B8.6; Q14, EX-15)"⟩,
  ⟨"CF-T30", [``Ern.Corpus.ControlFlow.Scripts.resumed_elsewhere], "compatibility only (B8.6; Q14, EX-15)"⟩,
  ⟨"CF-T31", [``Ern.Corpus.ControlFlow.Severed.nested_refused, ``Ern.Corpus.ControlFlow.Severed.forgotten_reservation], ""⟩,
  ⟨"CF-T32", [``Ern.Corpus.ControlFlow.Severed.private_states], ""⟩,
  ⟨"CF-T33", [``Ern.Corpus.ControlFlow.Scripted.pinned_local], ""⟩,
  ⟨"CF-T34", [``Ern.Corpus.ControlFlow.Scripts.parent_ended], ""⟩,
  ⟨"CF-T35", [``Ern.Corpus.ControlFlow.Scripted.signal_and_wait, ``Ern.Corpus.ControlFlow.Scripted.attempts], ""⟩,
  ⟨"CF-T36", [``Ern.Corpus.ControlFlow.Scripted.recovery_refused, ``Ern.Corpus.ControlFlow.Scripted.recovery_unordered, ``Ern.Corpus.ControlFlow.Scripted.recovery_ordered], ""⟩,
  ⟨"CF-T37", [``Ern.Corpus.ControlFlow.Scenes.dive_exhausted, ``Ern.Corpus.ControlFlow.Scenes.cleaning_exhausted], ""⟩,
  ⟨"CF-T38", [``Ern.Corpus.ControlFlow.Severed.launch_alone], ""⟩,
  ⟨"CF-T39", [``Ern.Corpus.ControlFlow.Scenes.dying_pinned, ``Ern.Corpus.ControlFlow.Scenes.dying_unpinned], ""⟩,
  ⟨"CF-T40", [``Ern.Corpus.ControlFlow.Scripted.hidden_task], ""⟩,
  ⟨"CF-T41", [``Ern.Corpus.ControlFlow.Scripts.older_worker], ""⟩,
  ⟨"CF-T42", [``Ern.Corpus.ControlFlow.Scripts.same_worker], ""⟩,
  ⟨"CF-T43", [``Ern.Corpus.ControlFlow.Calls.onto_itself, ``Ern.Corpus.ControlFlow.Calls.replaced, ``Ern.Corpus.ControlFlow.Scenes.assign_failed, ``Ern.Corpus.ControlFlow.Scenes.assign_replaced], ""⟩,
  ⟨"CF-T44", [``Ern.Corpus.ControlFlow.Items.requirement_hidden, ``Ern.Corpus.ControlFlow.Items.sly_violates], ""⟩,
  ⟨"CF-T45", [``Ern.Corpus.ControlFlow.Arenas.observing_refused, ``Ern.Corpus.ControlFlow.Arenas.external_hypothesis], ""⟩,
  ⟨"CF-T46", [``Ern.Corpus.ControlFlow.join_classes_reached, ``Ern.Corpus.ControlFlow.join_wait_then_ok, ``Ern.Corpus.ControlFlow.Scripted.observations, ``Ern.Corpus.ControlFlow.Scripted.attempts], ""⟩,
  ⟨"CF-T47", [``Ern.Corpus.ControlFlow.Calls.original_refused, ``Ern.Corpus.ControlFlow.Calls.without_enters, ``Ern.Corpus.ControlFlow.Calls.holders_apart, ``Ern.Corpus.ControlFlow.Calls.corrected_steps], ""⟩,
  ⟨"CF-T48", [``Ern.Corpus.ControlFlow.reuse_in_a_loop], ""⟩,
  ⟨"CF-T49", [``Ern.Corpus.ControlFlow.Handled.abandoned_refused], ""⟩,
  ⟨"CF-T50", [``Ern.Corpus.ControlFlow.other_placement], ""⟩,
  ⟨"CF-T51", [``Ern.Corpus.ControlFlow.Scripted.comparison_orders, ``Ern.Corpus.ControlFlow.Scripted.comparison_branches], ""⟩,
  ⟨"CF-T52", [``Ern.Corpus.ControlFlow.Calls.low_anchor, ``Ern.Corpus.ControlFlow.Calls.five_eight], ""⟩,
  ⟨"CF-T53", [``Ern.Corpus.ControlFlow.Scripted.overlaid], ""⟩,
  ⟨"CF-T54", [``Ern.Corpus.ControlFlow.no_choice_after_join], ""⟩,
  ⟨"CF-T55", [``Ern.Corpus.ControlFlow.Calls.identity_ends, ``Ern.Corpus.ControlFlow.Calls.reborrow_lasts], ""⟩,
  ⟨"CF-T56", [``Ern.Corpus.ControlFlow.Calls.passed_on, ``Ern.Corpus.ControlFlow.Calls.passed_fresh], ""⟩,
  ⟨"CF-T57", [``Ern.Corpus.ControlFlow.Calls.lineage_exits], ""⟩,
  ⟨"CF-T58", [``Ern.Corpus.ControlFlow.Items.global_accepted, ``Ern.Corpus.ControlFlow.Calls.by_name], ""⟩,
  ⟨"CF-T59", [``Ern.Corpus.ControlFlow.Calls.filled_refused, ``Ern.Corpus.ControlFlow.Calls.wider_refused, ``Ern.Corpus.ControlFlow.Calls.blank_accepted], ""⟩,
  ⟨"CF-T60", [``Ern.Corpus.ControlFlow.Severed.private_states], ""⟩,
  ⟨"CF-T61", [``Ern.Corpus.ControlFlow.t61_child_lives, ``Ern.Corpus.ControlFlow.t61_child_ends, ``t61_not_completed, ``Ern.Corpus.ControlFlow.Scenes.base_pinned], ""⟩]

/-- The seventeen targets S3-HC. S3-HC-15 is partial. -/
def adverse : List Entry := [
  ⟨"S3-HC-01", [``Ern.Corpus.ControlFlow.Adverse.taken_then_read, ``Ern.Corpus.ControlFlow.Adverse.two_arrivals, ``Ern.Corpus.ControlFlow.consumed_on_a_branch], "the static join, the kernel and the two paths of a program"⟩,
  ⟨"S3-HC-02", [``Ern.Corpus.ControlFlow.Adverse.skipped_by_exit, ``Ern.Corpus.ControlFlow.Adverse.kept_by_exit], "one program and its twin, on both machines"⟩,
  ⟨"S3-HC-03", [``Ern.Corpus.ControlFlow.Adverse.two_orders, ``Ern.Corpus.ControlFlow.Adverse.two_ranks], "the kernel, then the designated plans"⟩,
  ⟨"S3-HC-04", [``Ern.Corpus.ControlFlow.Adverse.weak_failure, ``Ern.Corpus.ControlFlow.Adverse.deferred_read, ``Ern.Corpus.ControlFlow.Scripted.comparison_orders, ``Ern.Corpus.ControlFlow.Scripted.comparison_branches], "the observations of the machine; no link with a closure"⟩,
  ⟨"S3-HC-05", [``Ern.Corpus.ControlFlow.Adverse.two_activations, ``Ern.Corpus.ControlFlow.Adverse.two_edges, ``Ern.Corpus.ControlFlow.Adverse.handled_in_place], "the kernel, then the edges of a program"⟩,
  ⟨"S3-HC-06", [``Ern.Corpus.ControlFlow.Adverse.pin_unseen, ``Ern.Corpus.ControlFlow.Adverse.pin_unlisted], "the states after a call; no public contract is verified"⟩,
  ⟨"S3-HC-07", [``Ern.Corpus.ControlFlow.Arenas.second_block, ``Ern.Corpus.ControlFlow.Arenas.kept_observation, ``Ern.Corpus.ControlFlow.Arenas.reset_between, ``Ern.Corpus.ControlFlow.Arenas.calling_live, ``Ern.Corpus.ControlFlow.Arenas.exceeding_fails, ``Ern.Corpus.ControlFlow.Arenas.destination_refused, ``Ern.Corpus.ControlFlow.Arenas.inside_refused, ``Ern.Corpus.ControlFlow.Arenas.observing_refused], "programs with an arena, under the contract of the arena"⟩,
  ⟨"S3-HC-08", [``Ern.Corpus.ControlFlow.Adverse.owner_taken, ``Ern.Corpus.ControlFlow.Adverse.owner_given_back], "the kernel"⟩,
  ⟨"S3-HC-09", [``Ern.Corpus.ControlFlow.Adverse.charge_ignored, ``Ern.Corpus.ControlFlow.Adverse.charge_ended], "programs; the discharge by the terminator is a contract"⟩,
  ⟨"S3-HC-10", [``Ern.Corpus.ControlFlow.Adverse.two_survivors], "the kernel"⟩,
  ⟨"S3-HC-11", [``Ern.Corpus.ControlFlow.Scripted.three_grants, ``Ern.Corpus.ControlFlow.Adverse.registered_reversed, ``Ern.Corpus.ControlFlow.Scripted.hollow_recovery, ``Ern.Corpus.ControlFlow.Scripted.ended_grant, ``Ern.Corpus.ControlFlow.Scripted.recovery_unordered], "the kernel and the discipline; the contract of an abandonment stays with the library"⟩,
  ⟨"S3-HC-12A", [``Ern.Corpus.ControlFlow.Scripted.own_grant], "the kernel and R1-M"⟩,
  ⟨"S3-HC-12B", [``Ern.Corpus.ControlFlow.Scripted.hollow_grant, ``Ern.Corpus.ControlFlow.Scripted.independent_grant], "the kernel and R1-M; the acquisition is one of the kernel only"⟩,
  ⟨"S3-HC-13", [``Ern.Corpus.ControlFlow.Scripted.suspended_grant, ``Ern.Corpus.ControlFlow.Scripted.suspended_undone, ``Ern.Corpus.ControlFlow.Scripted.lock_kept], "the kernel and R1-M"⟩,
  ⟨"S3-HC-14", [``Ern.Corpus.ControlFlow.Adverse.anchor_yielded, ``Ern.Corpus.ControlFlow.Adverse.reborrow_yielded, ``Ern.Corpus.ControlFlow.Scripts.promise_blocked, ``Ern.Corpus.ControlFlow.Scripts.same_anchor], "the kernel; the promise is judged in promise_blocked"⟩,
  ⟨"S3-HC-15", [``Ern.Corpus.ControlFlow.Adverse.waits_in_cleaning, ``Ern.Corpus.ControlFlow.Adverse.resumes_in_cleaning, ``Ern.Corpus.ControlFlow.Adverse.stopped_in_cleaning, ``Ern.Corpus.ControlFlow.Scripted.signal_and_wait], "partial: three projections that are not joined"⟩,
  ⟨"S3-HC-16", [``Ern.Corpus.ControlFlow.Synchronized.written_before, ``Ern.Corpus.ControlFlow.Synchronized.written_after, ``Ern.Corpus.ControlFlow.Adverse.registered_reversed, ``Ern.Corpus.ControlFlow.Synchronized.sections_apart], "graphs of two scripts; no protocol is asked for"⟩]

/-- The 29 local cases of B4.10.2. -/
def invocations : List Entry := [
  ⟨"B4-T01", [``Ern.Corpus.ControlFlow.Calls.joint_refused, ``Ern.Corpus.ControlFlow.Calls.couple_refused, ``Ern.Corpus.ControlFlow.Calls.derived_alone], ""⟩,
  ⟨"B4-T02", [``Ern.Corpus.ControlFlow.Calls.without_enters], ""⟩,
  ⟨"B4-T03", [``Ern.Corpus.ControlFlow.Calls.early_read], ""⟩,
  ⟨"B4-T04", [``Ern.Corpus.ControlFlow.Calls.designation_lost, ``Ern.Corpus.ControlFlow.Calls.designation_kept], ""⟩,
  ⟨"B4-T05", [``Ern.Corpus.ControlFlow.Calls.read_bump, ``Ern.Corpus.ControlFlow.Calls.copy_bump], ""⟩,
  ⟨"B4-T06", [``Ern.Corpus.ControlFlow.Calls.double_refused, ``Ern.Corpus.ControlFlow.Calls.disjoint_moves], ""⟩,
  ⟨"B4-T07", [``Ern.Corpus.ControlFlow.Calls.partial_refused, ``Ern.Corpus.ControlFlow.Calls.field_moves], ""⟩,
  ⟨"B4-T08", [``Ern.Corpus.ControlFlow.Calls.behind_refused, ``Ern.Corpus.ControlFlow.Calls.itself_refused, ``Ern.Corpus.ControlFlow.Calls.deep_refused], ""⟩,
  ⟨"B4-T09", [``Ern.Corpus.ControlFlow.Calls.bare_refused, ``Ern.Corpus.ControlFlow.Calls.host_supplies], ""⟩,
  ⟨"B4-T10", [``Ern.ControlFlow.entries_apart, ``Ern.Corpus.ControlFlow.Calls.identity_ends, ``Ern.Corpus.ControlFlow.Calls.reborrow_lasts], ""⟩,
  ⟨"B4-T11", [``Ern.Corpus.ControlFlow.Due.duty_abandoned, ``Ern.Corpus.ControlFlow.Due.duty_delivered], ""⟩,
  ⟨"B4-T12", [``Ern.Corpus.ControlFlow.Calls.early_end], ""⟩,
  ⟨"B4-T13", [``Ern.Corpus.ControlFlow.Calls.deferred_dead, ``Ern.Corpus.ControlFlow.Calls.deferred_live], ""⟩,
  ⟨"B4-T14", [``Ern.Corpus.ControlFlow.Calls.anchor_destroyed, ``Ern.Corpus.ControlFlow.Calls.replaced], ""⟩,
  ⟨"B4-T15", [``Ern.Corpus.ControlFlow.Items.one_source, ``Ern.Corpus.ControlFlow.Calls.five_eight], "the bound is declared: none is inferred"⟩,
  ⟨"B4-T16", [``Ern.Corpus.ControlFlow.Arenas.calling_live], "one call, with the contract of the arena; the program is no accepted one"⟩,
  ⟨"B4-T17", [``Ern.Corpus.ControlFlow.Items.requirement_hidden, ``Ern.Corpus.ControlFlow.Items.sly_violates, ``Ern.Corpus.ControlFlow.Silences.selected_silent], ""⟩,
  ⟨"B4-T18", [``Ern.Corpus.ControlFlow.Calls.delivered_pair, ``Ern.Corpus.ControlFlow.Calls.types_differ], ""⟩,
  ⟨"B4-T19", [``Ern.Corpus.ControlFlow.Calls.host_supplies], ""⟩,
  ⟨"B4-T20", [``Ern.Corpus.ControlFlow.no_choice_after_join, ``Ern.Corpus.ControlFlow.init_on_each_path, ``Ern.Corpus.ControlFlow.consumed_on_a_branch, ``Ern.Corpus.ControlFlow.no_correlation], "a plan without call; at a join after a call, the derivations decide, and the computation of the calls has no representation"⟩,
  ⟨"B4-T21", [``Ern.Corpus.ControlFlow.Due.duty_abandoned, ``Ern.Corpus.ControlFlow.Due.duty_delivered], ""⟩,
  ⟨"B4-T22", [``Ern.Corpus.ControlFlow.Scenes.looked_abandoned, ``Ern.Corpus.ControlFlow.Scenes.looked_entered], ""⟩,
  ⟨"B4-T23", [``Ern.Corpus.ControlFlow.Scenes.first_edge, ``Ern.Corpus.ControlFlow.Scenes.pinned_edge, ``Ern.Corpus.ControlFlow.Calls.closing_refused, ``Ern.Corpus.ControlFlow.Calls.closing_done], ""⟩,
  ⟨"B4-T24", [``Ern.Corpus.ControlFlow.Scripted.hidden_task], "the states of a script; the notation of the bound is EX-03 and EX-21"⟩,
  ⟨"B4-T25", [``Ern.Corpus.ControlFlow.Calls.reservation_ends], ""⟩,
  ⟨"B4-T26", [``Ern.Corpus.ControlFlow.Scenes.cut_before, ``Ern.Corpus.ControlFlow.Scenes.cut_after, ``Ern.Corpus.ControlFlow.Scenes.cut_never], ""⟩,
  ⟨"B4-T27", [``Ern.Corpus.ControlFlow.Calls.early_use], ""⟩,
  ⟨"B4-T28", [``Ern.Corpus.ControlFlow.Calls.designated_chain], ""⟩,
  ⟨"B4-T29", [``Ern.Corpus.ControlFlow.Calls.late_read], ""⟩]

/-- The 20 local cases of B5.12.2. -/
def cleanups : List Entry := [
  ⟨"B5-T01", [``Ern.Corpus.ControlFlow.Scenes.error_built, ``Ern.Corpus.ControlFlow.Scenes.error_variable, ``Ern.Corpus.ControlFlow.Scenes.success_variable, ``Ern.Corpus.ControlFlow.Scenes.error_inside], ""⟩,
  ⟨"B5-T02", [``Ern.Corpus.ControlFlow.Scenes.block_closed, ``Ern.Corpus.ControlFlow.Scenes.block_active], ""⟩,
  ⟨"B5-T03", [``Ern.Corpus.ControlFlow.Calls.injections_refused, ``Ern.Corpus.ControlFlow.Calls.injections_accepted, ``Ern.Corpus.ControlFlow.Calls.shapes_apart], ""⟩,
  ⟨"B5-T04", [``Ern.Corpus.ControlFlow.Scenes.consumed_first, ``Ern.Corpus.ControlFlow.Scenes.reserved_first, ``Ern.Corpus.ControlFlow.Scenes.settled_locally], ""⟩,
  ⟨"B5-T05", [``Ern.Corpus.ControlFlow.Scenes.looked_abandoned], ""⟩,
  ⟨"B5-T06", [``Ern.Corpus.ControlFlow.Scenes.first_edge, ``Ern.Corpus.ControlFlow.Scenes.pinned_edge, ``Ern.Corpus.ControlFlow.Scenes.anchored_edge], ""⟩,
  ⟨"B5-T07", [``Ern.Corpus.ControlFlow.Scenes.cut_before, ``Ern.Corpus.ControlFlow.Scenes.cut_after], ""⟩,
  ⟨"B5-T08", [``Ern.Corpus.ControlFlow.Scenes.action_anchors, ``Ern.Corpus.ControlFlow.Scenes.action_renumbered, ``Ern.Corpus.ControlFlow.Scenes.delivered_after, ``Ern.Corpus.ControlFlow.Scenes.delivered_renumbered], ""⟩,
  ⟨"B5-T09", [``Ern.Corpus.ControlFlow.Scenes.unregistered, ``Ern.Corpus.ControlFlow.Scenes.registered, ``Ern.Corpus.ControlFlow.Scenes.set_aside], ""⟩,
  ⟨"B5-T10", [``Ern.Corpus.ControlFlow.Scenes.mended, ``Ern.Corpus.ControlFlow.Severed.task_rest, ``Ern.Corpus.ControlFlow.Cancelled.cancelled_completes], ""⟩,
  ⟨"B5-T11", [``Ern.Corpus.ControlFlow.Cleanup.blank_unit], "no unit of size zero has a representation"⟩,
  ⟨"B5-T12", [``Ern.Corpus.ControlFlow.Arenas.doubled_refused, ``Ern.Corpus.ControlFlow.Arenas.exceeding_fails], "with the contract of the arena; the program is no accepted one"⟩,
  ⟨"B5-T13", [``Ern.Corpus.ControlFlow.Scenes.assign_failed, ``Ern.Corpus.ControlFlow.Scenes.assign_replaced, ``Ern.Corpus.ControlFlow.Scenes.target_dead, ``Ern.Corpus.ControlFlow.Scenes.route_dead], ""⟩,
  ⟨"B5-T14", [``Ern.Corpus.ControlFlow.Severed.task_trap], ""⟩,
  ⟨"B5-T15", [``Ern.Corpus.ControlFlow.Scenes.dive_exhausted, ``Ern.Corpus.ControlFlow.Scenes.cleaning_exhausted], "the abstract stop; the guard and the diagnostic are of the realization"⟩,
  ⟨"B5-T16", [``Ern.Corpus.ControlFlow.Scenes.status_error, ``Ern.Corpus.ControlFlow.Scenes.status_owing, ``Ern.Corpus.ControlFlow.Scenes.status_attached, ``Ern.Corpus.ControlFlow.Scenes.status_holding], "the adaptation for a host is of Specification 9"⟩,
  ⟨"B5-T17", [``Ern.Corpus.ControlFlow.Scenes.corrupted, ``Ern.Corpus.ControlFlow.Scenes.respected], ""⟩,
  ⟨"B5-T18", [``Ern.Corpus.ControlFlow.Scenes.boundary_silent, ``Ern.Corpus.ControlFlow.Cancelled.cancelled_late, ``Ern.Corpus.ControlFlow.Cancelled.cancelled_forwards, ``Ern.Corpus.ControlFlow.Scripted.pinned_local], ""⟩,
  ⟨"B5-T19", [``Ern.Corpus.ControlFlow.Scenes.pinned_edge, ``Ern.Corpus.ControlFlow.Scenes.anchored_edge, ``Ern.Corpus.ControlFlow.Scenes.outer_unit, ``Ern.Corpus.ControlFlow.Scenes.both_units], ""⟩,
  ⟨"B5-T20", [``Ern.Corpus.ControlFlow.Scenes.ending, ``Ern.Corpus.ControlFlow.Scenes.freed_untouched, ``Ern.Corpus.ControlFlow.Scenes.late_contact, ``Ern.Corpus.ControlFlow.Scenes.late_apart], ""⟩]

/-- Each table is complete, without a repetition, and each entry has a statement. -/
theorem counted : Counted rows 33 ∧ Counted sites 4 ∧ Counted declarations 15 ∧ Counted families 61 ∧ Counted adverse 17 ∧ Counted invocations 29 ∧ Counted cleanups 20 := by decide +kernel

end Ern.Corpus.ControlFlow.Ledger
