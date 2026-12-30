import Ern.Corpus.ControlFlowLoaned
import Ern.Corpus.ControlFlowDetached
import Ern.Corpus.ControlFlowCancelled
import Ern.Corpus.ControlFlowBatchRuns

/-!
# Control flow corpus: the events in conflict of the accepted programs (test module)

For each execution of the accepted programs whose graph has been given (`Realized`), the list of all its events in conflict of two contexts (`crossing_complete`): the place and the context of the first event, those of the second one, the leaf, and the operation that orders them, a creation or an awaiting, by its place. The copies of
the constructions are among them: in `detached_survives` the only transmission is that of the C5. That each of these pairs is ordered is a part of `Realized`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.Corpus.ControlFlow.Paths Ern.ControlFlow

section
open Ern.Corpus.ControlFlow.Launched

theorem launch_runs_pairs : gather program 0 (phrases [(0, 26, 0), (1, 9, 0), (0, 5, 0)]) program.init [] (clashes (reference _)) =
    [⟨(2, 0), (32, 1), 0, some 19, none⟩, ⟨(32, 1), (37, 0), 0, none, some 35⟩] := by decide +kernel

theorem launch_overtaken_pairs : gather program 0 (phrases [(0, 23, 0), (1, 9, 0), (0, 8, 0)]) program.init [] (clashes (reference _)) =
    [⟨(2, 0), (29, 1), 0, some 19, none⟩, ⟨(29, 1), (37, 0), 0, none, some 35⟩] := by decide +kernel

end

section
open Ern.Corpus.ControlFlow.Loaned

theorem loan_runs_pairs : gather (program 7) 0 (phrases [(0, 46, 0), (1, 12, 0), (0, 8, 0)]) (program 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (55, 1), 0, some 36, none⟩, ⟨(36, 0), (53, 1), 4, some 36, none⟩, ⟨(55, 1), (63, 0), 0, none, some 58⟩] := by decide +kernel

theorem loan_overtaken_pairs : gather (program 7) 0 (phrases [(0, 40, 0), (1, 12, 0), (0, 14, 0)]) (program 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (49, 1), 0, some 36, none⟩, ⟨(36, 0), (47, 1), 4, some 36, none⟩, ⟨(49, 1), (63, 0), 0, none, some 58⟩] := by decide +kernel

theorem loan_other_pairs : gather (program 9) 0 (phrases [(0, 46, 0), (1, 12, 0), (0, 8, 0)]) (program 9).init [] (clashes (reference _)) =
    [⟨(2, 0), (55, 1), 0, some 36, none⟩, ⟨(36, 0), (53, 1), 4, some 36, none⟩, ⟨(55, 1), (63, 0), 0, none, some 58⟩] := by decide +kernel

theorem crossed_before_pairs : gather crossed 0 (phrases [(0, 29, 0), (1, 9, 0), (0, 38, 0), (2, 12, 0), (0, 11, 0)]) crossed.init [] (clashes (reference _)) =
    [⟨(2, 0), (85, 2), 0, some 66, none⟩, ⟨(8, 0), (35, 1), 3, some 28, none⟩, ⟨(66, 0), (83, 2), 6, some 66, none⟩, ⟨(85, 2), (94, 0), 0, none, some 88⟩] := by decide +kernel

theorem crossed_after_pairs : gather crossed 0 (phrases [(0, 67, 0), (2, 12, 0), (1, 9, 0), (0, 11, 0)]) crossed.init [] (clashes (reference _)) =
    [⟨(2, 0), (76, 2), 0, some 57, none⟩, ⟨(8, 0), (85, 1), 3, some 28, none⟩, ⟨(57, 0), (74, 2), 6, some 57, none⟩, ⟨(76, 2), (94, 0), 0, none, some 88⟩] := by decide +kernel

end

section
open Ern.Corpus.ControlFlow.Cancelled

theorem cancelled_aborts_pairs : gather (program 5) 0 (phrases [(0, 23, 0), (1, 9, 0), (0, 18, 1)]) (program 5).init [] (clashes (reference _)) =
    [⟨(2, 0), (29, 1), 0, some 22, none⟩] := by decide +kernel

theorem cancelled_forwards_pairs : gather (program 5) 0 (phrases [(0, 27, 0), (1, 9, 0), (0, 55, 1), (2, 16, 1), (0, 18, 0)]) (program 5).init [] (clashes (reference _)) =
    [⟨(2, 0), (33, 1), 0, some 22, none⟩, ⟨(5, 0), (98, 2), 1, some 73, none⟩, ⟨(11, 0), (104, 2), 3, some 73, none⟩, ⟨(73, 0), (102, 2), 7, some 73, none⟩, ⟨(104, 2), (114, 0), 3, none, some 107⟩] := by decide +kernel

theorem cancelled_late_pairs : gather (program 5) 0 (phrases [(0, 53, 0), (1, 9, 0), (0, 15, 0), (2, 16, 0), (0, 32, 1)]) (program 5).init [] (clashes (reference _)) =
    [⟨(2, 0), (59, 1), 0, some 22, none⟩, ⟨(5, 0), (84, 2), 1, some 73, none⟩, ⟨(11, 0), (90, 2), 3, some 73, none⟩, ⟨(73, 0), (88, 2), 7, some 73, none⟩, ⟨(90, 2), (114, 0), 3, none, some 107⟩] := by decide +kernel

theorem cancelled_completes_pairs : gather (program 5) 0 (phrases [(0, 81, 0), (2, 16, 0), (0, 11, 0), (1, 9, 0), (0, 7, 0)]) (program 5).init [] (clashes (reference _)) =
    [⟨(2, 0), (114, 1), 0, some 22, none⟩, ⟨(5, 0), (88, 2), 1, some 64, none⟩, ⟨(11, 0), (94, 2), 3, some 64, none⟩, ⟨(64, 0), (92, 2), 7, some 64, none⟩, ⟨(94, 2), (104, 0), 3, none, some 97⟩] := by decide +kernel

end

section
open Ern.Corpus.ControlFlow.Detached

theorem detached_survives_pairs : gather (program 7) 0 (phrases [(0, 30, 0), (1, 12, 0)]) (program 7).init [] (clashes (reference _)) =
    [⟨(20, 0), (37, 1), 4, some 20, none⟩] := by decide +kernel

theorem detached_ends_pairs : gather (program 7) 0 (phrases [(0, 24, 0), (1, 12, 0), (0, 6, 0)]) (program 7).init [] (clashes (reference _)) =
    [⟨(20, 0), (31, 1), 4, some 20, none⟩] := by decide +kernel

end

section
open Ern.Corpus.ControlFlow.Batched

set_option maxRecDepth 4000 in
theorem batch_reduces_pairs : gather (program 3 7) 0 (phrases [(0, 245, 0), (3, 28, 0), (2, 37, 0), (1, 36, 0), (0, 68, 0)]) (program 3 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (267, 3), 0, some 235, none⟩, ⟨(2, 0), (304, 2), 0, some 173, none⟩, ⟨(2, 0), (343, 1), 0, some 108, none⟩, ⟨(5, 0), (252, 3), 1, some 235, none⟩, ⟨(5, 0), (280, 2), 1, some 173, none⟩,
    ⟨(5, 0), (317, 1), 1, some 108, none⟩, ⟨(11, 0), (323, 1), 4, some 108, none⟩, ⟨(14, 0), (329, 1), 5, some 108, none⟩, ⟨(17, 0), (286, 2), 7, some 173, none⟩, ⟨(20, 0), (292, 2), 8, some 173, none⟩,
    ⟨(23, 0), (255, 3), 9, some 235, none⟩, ⟨(26, 0), (335, 1), 11, some 108, none⟩, ⟨(29, 0), (341, 1), 12, some 108, none⟩, ⟨(32, 0), (298, 2), 14, some 173, none⟩, ⟨(35, 0), (307, 2), 15, some 173, none⟩,
    ⟨(38, 0), (261, 3), 17, some 235, none⟩, ⟨(41, 0), (270, 3), 18, some 235, none⟩, ⟨(261, 3), (386, 0), 17, none, some 346⟩, ⟨(270, 3), (376, 0), 18, none, some 346⟩, ⟨(298, 2), (383, 0), 14, none, some 353⟩,
    ⟨(307, 2), (372, 0), 15, none, some 353⟩, ⟨(335, 1), (380, 0), 11, none, some 360⟩, ⟨(341, 1), (368, 0), 12, none, some 360⟩] := by decide +kernel

set_option maxRecDepth 4000 in
theorem batch_overlaps_pairs : gather (program 3 7) 0 (phrases [(0, 118, 0), (1, 14, 0), (0, 127, 0), (2, 37, 0), (3, 28, 0), (1, 22, 0), (0, 68, 0)]) (program 3 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (290, 2), 0, some 187, none⟩, ⟨(2, 0), (318, 3), 0, some 249, none⟩, ⟨(2, 0), (343, 1), 0, some 108, none⟩, ⟨(5, 0), (125, 1), 1, some 108, none⟩, ⟨(5, 0), (266, 2), 1, some 187, none⟩,
    ⟨(5, 0), (303, 3), 1, some 249, none⟩, ⟨(11, 0), (131, 1), 4, some 108, none⟩, ⟨(14, 0), (329, 1), 5, some 108, none⟩, ⟨(17, 0), (272, 2), 7, some 187, none⟩, ⟨(20, 0), (278, 2), 8, some 187, none⟩,
    ⟨(23, 0), (306, 3), 9, some 249, none⟩, ⟨(26, 0), (335, 1), 11, some 108, none⟩, ⟨(29, 0), (341, 1), 12, some 108, none⟩, ⟨(32, 0), (284, 2), 14, some 187, none⟩, ⟨(35, 0), (293, 2), 15, some 187, none⟩,
    ⟨(38, 0), (312, 3), 17, some 249, none⟩, ⟨(41, 0), (321, 3), 18, some 249, none⟩, ⟨(284, 2), (383, 0), 14, none, some 353⟩, ⟨(293, 2), (372, 0), 15, none, some 353⟩, ⟨(312, 3), (386, 0), 17, none, some 346⟩,
    ⟨(321, 3), (376, 0), 18, none, some 346⟩, ⟨(335, 1), (380, 0), 11, none, some 360⟩, ⟨(341, 1), (368, 0), 12, none, some 360⟩] := by decide +kernel

set_option maxRecDepth 4000 in
theorem batch_fails_pairs : gather (program 3 7) 0 (phrases [(0, 245, 0), (3, 28, 0), (1, 36, 0), (2, 37, 1), (0, 49, 0)]) (program 3 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (267, 3), 0, some 235, none⟩, ⟨(2, 0), (306, 1), 0, some 108, none⟩, ⟨(2, 0), (340, 2), 0, some 173, none⟩, ⟨(5, 0), (252, 3), 1, some 235, none⟩, ⟨(5, 0), (280, 1), 1, some 108, none⟩,
    ⟨(5, 0), (316, 2), 1, some 173, none⟩, ⟨(11, 0), (286, 1), 4, some 108, none⟩, ⟨(14, 0), (292, 1), 5, some 108, none⟩, ⟨(17, 0), (322, 2), 7, some 173, none⟩, ⟨(20, 0), (328, 2), 8, some 173, none⟩,
    ⟨(23, 0), (255, 3), 9, some 235, none⟩, ⟨(26, 0), (298, 1), 11, some 108, none⟩, ⟨(29, 0), (304, 1), 12, some 108, none⟩, ⟨(32, 0), (334, 2), 14, some 173, none⟩, ⟨(35, 0), (343, 2), 15, some 173, none⟩,
    ⟨(38, 0), (261, 3), 17, some 235, none⟩, ⟨(41, 0), (270, 3), 18, some 235, none⟩, ⟨(304, 1), (368, 0), 12, none, some 360⟩, ⟨(343, 2), (372, 0), 15, none, some 353⟩] := by decide +kernel

set_option maxRecDepth 4000 in
theorem batch_stops_pairs : gather (program 3 7) 0 (phrases [(0, 109, 0), (1, 36, 0), (0, 48, 1)]) (program 3 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (142, 1), 0, some 108, none⟩, ⟨(5, 0), (116, 1), 1, some 108, none⟩, ⟨(11, 0), (122, 1), 4, some 108, none⟩, ⟨(14, 0), (128, 1), 5, some 108, none⟩, ⟨(26, 0), (134, 1), 11, some 108, none⟩,
    ⟨(29, 0), (140, 1), 12, some 108, none⟩] := by decide +kernel

set_option maxRecDepth 4000 in
theorem batch_short_pairs : gather (program 2 7) 0 (phrases [(0, 231, 0), (2, 37, 0), (1, 36, 0), (0, 34, 0)]) (program 2 7).init [] (clashes (reference _)) =
    [⟨(2, 0), (262, 2), 0, some 173, none⟩, ⟨(2, 0), (301, 1), 0, some 108, none⟩, ⟨(5, 0), (238, 2), 1, some 173, none⟩, ⟨(5, 0), (275, 1), 1, some 108, none⟩, ⟨(11, 0), (281, 1), 4, some 108, none⟩,
    ⟨(14, 0), (287, 1), 5, some 108, none⟩, ⟨(17, 0), (244, 2), 7, some 173, none⟩, ⟨(20, 0), (250, 2), 8, some 173, none⟩, ⟨(26, 0), (293, 1), 11, some 108, none⟩, ⟨(29, 0), (299, 1), 12, some 108, none⟩,
    ⟨(32, 0), (256, 2), 14, some 173, none⟩, ⟨(35, 0), (265, 2), 15, some 173, none⟩] := by decide +kernel

end

/-- **No history has an end of the entry as a context** (B7.13; S2 C7): the C7 is not one of the entry, whose end is the O7 of its frame, so no graph that depicts a history has a `complete` of the context 0. -/
theorem base_uncompleted {Θ : Contracts} {ρ : Realization Θ} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} (h : Unfolding H s) (e : (ρ.chronicle H).Ev) : ((ρ.chronicle H).bare ρ.bytes).sync? e ≠ some (.complete 0) := fun hr => by
  obtain ⟨c, d, o, w, hx, hs, hcl⟩ := h.roles e _ hr
  rcases hcl with ⟨-, ⟨e, -⟩ | ⟨e, rfl⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩
  · cases e
  · cases e
    exact (show Ern.ConcurrencyModel.TermPre Θ.ks.toK (s e.1).S 0 from (kout_ok hs.1 hs.2.2.1).1).nonInitial rfl
  · cases e
  · cases e

end Ern.Corpus.ControlFlow.Events
