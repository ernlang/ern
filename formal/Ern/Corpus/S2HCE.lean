import Ern.ConcurrencyModel.ControllerGraph
import Ern.ConcurrencyModel.EventWitnesses
import Ern.ConcurrencyModel.WitnessSafeShared
import Ern.Corpus.S2HC

/-!
# Corpus S2-HC: event-graph cases of S2-HC-01, 06, 09, 11 to 15 and 17 (test module)

Event targets of the adversarial cases on
`specs/ERN_Concurrency_Model_Specification_v0.1.md` (clauses `C…`). The machine and interface
targets are in `Ern.Corpus.S2HC`. This is a test module: no model module imports it.

Every expected verdict is fixed by the clause its docstring cites; a docstring gives the clauses,
the expected and the obtained verdicts, and the twin. Each statement is about the graphs and the
executions it names.

* Graph: given by its events and by the lists of its `rf` and `mo` edges; `po` is the order of the
  indices within a context (`ListGraph`). `HC01G` uses `ctlGraph`.
* Graph fact and correspondence are separated. `HC01G`, `HC09G`, `HC11`, `HC12` and `HC14` have an
  execution (`EncapRun`) and the correspondence K1–K4 (`Corresponds`). `HC06G` has two executions
  and realization R, with no claim K1–K4; `HC15` relates two events to two labels; `HC13` and
  `HC17G` are graphs alone.
* The events that a conditional predicate (`PairHandoff`, `LifetimeOrdered`) is about are shown to
  be present before the predicate is used; an empty field is reported.
* Contexts: P is the context 0. An access of a leaf `l` of the atomic statics carries the range
  `rLeaf l`; the atomic unit of a leaf is the leaf. An initial write (C31) is an ordinary write that
  is the event of no step.

Twins that are not the same execution or graph without the faulty element:
* another source of a read: `HC06G`, second graph;
* another execution: `HC06G`, third graph (no transfer), `HC09G` (B terminates and is joined before
  the exit), `HC11` (the loss before the publication), `HC12` (no attempt under occupation);
* another contract: `HC13` (the reverse order);
* another order or kind of one access: `HC14`, `HC15`;
* further events: `HC17G` (a third context);
* `HC01G` has no twin of its own: `R48` is the neighboring execution with a covering footprint.
-/

namespace Ern.Corpus.S2HCE

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Events
open Ern.Corpus.Concurrency Ern.Corpus.S2HC
open Events.Witness (T7 t7_verdict)

variable {pm : ProviderMeta}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## S2-HC-01: the controller projection -/

/-- Steps 1–6 of `HC01`: `derive`, `store`, `newMutex` (index 2), `acquire` (3), `resetLock` (4),
`acquire` (5). -/
def hc01L6 : List Label := hc01L4 ++ [.resetLock 0 0] ++ [.acquire 0 0]

/-- The states of steps 1–6 of `HC01`. -/
def hc01σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (m0, [], []) | 1 => (e1, [], []) | 2 => (e2, [], []) | 3 => (e2, regFree, [])
  | 4 => (e3, regG2 3, []) | 5 => (e3, regFree, []) | _ => (e4, regG2 4, [])

/-- **S2-HC-01**, controller projection, reach (C22): steps 1–6 of `HC01` with named states. -/
theorem HC01G_run : EncapRun pm kMutex mutexLayout hc01σ hc01L6 := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .newMutex (st' := (e2, regFree)) ⟨by decide, rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap,
      .acquire (st' := (e3, regG2 3)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .resetLock (st' := (e3, regFree))
      ⟨⟨2, some 3⟩, rfl, by decide, by decide, by decide, by decide, rfl⟩⟩
  | 5, _ => cases hl; exact ⟨by decide_encap,
      .acquire (st' := (e4, regG2 4)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩⟩

/-- **S2-HC-01**, controller projection (C12, C14, C16, C18, C31, C34, C48, C49), under the
reference orders, the controller being the place 2. Expected: the four controller steps are at the
indices 2, 3, 4 and 5; the graph of realization R is consistent, and the second `acquire` reads by
`rf` the publication of the recovery and receives it by `sw`. Obtained: `Realizes`, `OrderLegal`,
`EventConsistent` and `Corresponds` by `controller_graph`, then `rf` and `SW` by `recovery_sw`, no
index lying strictly between 4 and 5, the two events being identified. At the recovery the recorded
grant 3 is active. Scope: this does not say that the publication of the recovery satisfies C48. The
projection carries no independent condition requiring the previously recorded grant to be inactive
at the recovery, and it does not establish that no acquisition already linearized is overwritten
(C48): that is an obligation of the realization, `OB-C05`. Neighbor: `R48`, where the recorded grant
is inactive and its footprint covering. -/
theorem HC01G :
    EncapRun pm kMutex mutexLayout hc01σ hc01L6 ∧ hc01σ 0 = (m0, [], []) ∧
    (∀ k, CtlStep mutexLayout hc01σ hc01L6 0 2 k ↔ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) ∧
    Realizes (ctlGraph mutexLayout hc01σ hc01L6 0 2 refOrders 0 1) mutexLayout hc01σ hc01L6
      (ctlK mutexLayout hc01σ hc01L6 0 2) 0 2 refOrders 0 1 ∧
    (ctlGraph mutexLayout hc01σ hc01L6 0 2 refOrders 0 1).OrderLegal ∧
    (ctlGraph mutexLayout hc01σ hc01L6 0 2 refOrders 0 1).EventConsistent ∧
    Corresponds (ctlGraph mutexLayout hc01σ hc01L6 0 2 refOrders 0 1) hc01σ hc01L6
      (ctlK mutexLayout hc01σ hc01L6 0 2) ∧
    e3.flat.Active 3 ∧ (hc01σ 4).2.1[0]? = some ⟨2, some 3⟩ ∧
    hc01L6[4]? = some (.resetLock 0 0) ∧ hc01L6[5]? = some (.acquire 0 0) ∧
    ∃ er ep, (ctlK mutexLayout hc01σ hc01L6 0 2).ev 4 = some er ∧
      (ctlK mutexLayout hc01σ hc01L6 0 2).ev 5 = some ep ∧ er.1 = 4 ∧ ep.1 = 5 ∧
      (ctlGraph mutexLayout hc01σ hc01L6 0 2 refOrders 0 1).rf er ep ∧
      (ctlGraph mutexLayout hc01σ hc01L6 0 2 refOrders 0 1).SW er ep := by
  have c4 : CtlStep mutexLayout hc01σ hc01L6 0 2 4 := by decide
  have c5 : CtlStep mutexLayout hc01σ hc01L6 0 2 5 := by decide
  have hstab : ∀ k, ProtoOn hc01L6 0 k → ctlOf mutexLayout (hc01σ k) 0 = some 2 :=
    stab_of_check (by decide)
  obtain ⟨hR, hO, hE, hK⟩ := controller_graph (R := refOrders) (v₀ := 0) (v₁ := 1)
    (HC01G_run (pm := pm)) (n := 2) (c := 0) (g := 2) rfl (by decide) (fun k _ => hstab k)
    ⟨by decide, by decide, by decide⟩ (by decide)
  obtain ⟨hrf, hsw, -⟩ := recovery_sw (pm := pm) (r := 4) (p := 5) HC01G_run hR hE.1 hE.2.2.1
    (by decide) rfl c4 rfl c5 (fun k h h' => absurd h' (by omega)) (ctlK_ev (e := ⟨4, c4⟩).2 rfl)
    (ctlK_ev (e := ⟨5, c5⟩).2 rfl)
  refine ⟨HC01G_run, rfl, fun k => ⟨fun h => ?_, ?_⟩, hR, hO, hE, hK, by decide, rfl, rfl,
    rfl, ⟨4, c4⟩, ⟨5, c5⟩, ctlK_ev.2 rfl, ctlK_ev.2 rfl, rfl, rfl, hrf, hsw rfl⟩
  · match k with
    | 0 | 1 => exact absurd h (by decide)
    | 2 | 3 | 4 | 5 => decide
    | n + 6 => exact h.elim
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-! ## S2-HC-06: the projection on the place 2 -/

/-- An ordinary write of the unit 2 by context `c`, of value 0 (C31): an event of a copy, a
hypothesis on the realization of O4. A `.plain` write of overlapping bytes would not be a
modification of the unit. -/
def hc06Copy (c k : Nat) : Event Nat Nat Nat Unit :=
  ⟨c, ⟨k, 0⟩, .marks (some (.unit 2 (.write 0))) none⟩

/-- The projection of `HC06` on the unit 2, with the `rf` edges `rf`: N (0, `newMutex`), A (1,
`acquire`), U (2, `unlock`), W (3, the copy write), B (4, `acquire`), in this order in `mo`. -/
def hc06G (rf : List (Fin 5 × Fin 5)) : ListGraph 5 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => nmEv 0 2 | 1 => acqEv 0 3 .acquire | 2 => pubEv 0 4 .release | 3 => hc06Copy 0 6
    | _ => acqEv 0 7 .acquire
  uRange _ := ⟨8, 8⟩
  rf := rf
  mo := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The events of the controller steps of `HC06` (steps 2, 3, 4 and 7). W is the event of no step:
the accesses of the copies made by O4 are left to the realization (C25, C29). -/
def hc06K : StepEvents (Fin 5) where
  ev k := match k with
    | 2 => some 0 | 3 => some 1 | 4 => some 2 | 7 => some 4 | _ => none
  start _ := none
  complete _ := none

/-- `acquire` directly after the `unlock` of `HC06`: the grant 5 (C16). -/
def hc06d6 : SC := deriveSyncEff z5 0 3

/-- The direct sequence: the steps of `HC06` without the two transfers. -/
def hc06dL : List Label := pL ++ [.acquire 0 0, .unlock 0 0, .acquire 0 0]

/-- The states of the direct sequence. -/
def hc06dσ : Nat → SC × SyncReg × ArenaReg
  | 0 => (p0, [], []) | 1 => (p1, [], []) | 2 => (p2, [], []) | 3 => (p2, pReg, [])
  | 4 => (p3g, [⟨3, some 4⟩], []) | 5 => (z5, pReg, []) | _ => (hc06d6, [⟨3, some 5⟩], [])

/-- **S2-HC-06**, twin, reach: the direct sequence under `kTwoPos` (C22). -/
theorem HC06G_direct_run : EncapRun pm kTwoPos mutexLayout hc06dσ hc06dL := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .newMutex (st' := (p2, pReg)) ⟨by decide, rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .acquire (st' := (p3g, [⟨3, some 4⟩]))
      ⟨⟨3, none⟩, rfl, by decide, by decide, rfl⟩⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .unlock (st' := (z5, pReg))
      ⟨⟨3, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .acquire (st' := (hc06d6, [⟨3, some 5⟩]))
      ⟨⟨3, none⟩, rfl, by decide, by decide, rfl⟩⟩

/-- The graph of the direct sequence: `newMutex` (2), `acquire` (3), `unlock` (4), `acquire` (5) on
the unit 2. -/
def hc06Direct : ListGraph 6 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => pureEv 0 0 | 1 => pureEv 0 1 | 2 => nmEv 0 2 | 3 => acqEv 0 3 .acquire
    | 4 => pubEv 0 4 .release | _ => acqEv 0 5 .acquire
  uRange _ := ⟨8, 8⟩
  rf := [(2, 3), (4, 5)]
  mo := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

/-- **S2-HC-06**, projection: the fields `values`, `ev` and `mo` of `Realizes` hold for the first
graph and the execution of `HC06` (C31, C48). -/
theorem HC06G_values : (0 : Nat) ≠ 1 ∧
    (∀ k lbl, hc06L[k]? = some lbl → CtlStep mutexLayout hc06σ hc06L 0 2 k →
      ∃ e, hc06K.ev k = some e ∧
        (hc06G [(0, 1), (3, 4)]).toGraph.acc? e = some (ctlAcc 2 refOrders 0 1 lbl) ∧
        (hc06G [(0, 1), (3, 4)]).toGraph.sync? e = ctlSync lbl) ∧
    ∀ k k' e e', CtlStep mutexLayout hc06σ hc06L 0 2 k →
      CtlStep mutexLayout hc06σ hc06L 0 2 k' → hc06K.ev k = some e → hc06K.ev k' = some e' →
      ((hc06G [(0, 1), (3, 4)]).toGraph.mo e e' ↔ k < k') := by
  have hk : ∀ k, CtlStep mutexLayout hc06σ hc06L 0 2 k → k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 7 := by
    intro k h
    match k with
    | 0 | 1 | 5 | 6 => exact absurd h (by decide)
    | 2 | 3 | 4 | 7 => decide
    | n + 8 => exact h.elim
  refine ⟨by decide, fun k lbl hl hc => ?_, fun k k' e e' hc hc' he he' => ?_⟩
  · rcases hk k hc with rfl | rfl | rfl | rfl <;> cases hl <;> exact ⟨_, rfl, rfl, rfl⟩
  · rcases hk k hc with rfl | rfl | rfl | rfl <;> cases he <;>
      rcases hk k' hc' with rfl | rfl | rfl | rfl <;> cases he' <;> decide

/-- **S2-HC-06**, projection on the place 2 (C22.3, C25, C29, C31, C34, C49). The four controller
steps N, A, U, B of `HC06` and an ordinary write W of the unit 2 between U and B, in one context.
Expected: (1) if B reads W, the graph is consistent, the fields `values`, `ev` and `mo` of
`Realizes` hold (`HC06G_values`), `only` fails because of W, and there is no `sw` from U to B; (2)
if B reads U in the same `mo`, C34.3 fails, W lying between U and B; (3) without W, B reads U, its
immediate predecessor, and receives the publication. Obtained: as expected; in (2) C34.4 fails as
well: the refutation goes through C34.3 and does not isolate it. Twin: (3), the graph `hc06Direct`
of the direct sequence, which satisfies realization R. Scope: W is a hypothesis on the realization
of O4, no step of the model makes it; the omitted accesses of the copies to the places 2 and 6
belong to `OB-C20`. The stability shown in `HC06` does not prevent the failure of `Realizes`;
`lock_order` is not applied to (1). -/
theorem HC06G :
    (EncapRun pm kTwoPos mutexLayout hc06σ hc06L ∧
      (hc06G [(0, 1), (3, 4)]).toGraph.EventConsistent ∧
      (hc06G [(0, 1), (3, 4)]).toGraph.ModOn 3 2 ∧ ¬ (hc06G [(0, 1), (3, 4)]).toGraph.Atomic 3 ∧
      (∀ k, hc06K.ev k ≠ some 3) ∧
      ¬ Realizes (hc06G [(0, 1), (3, 4)]).toGraph mutexLayout hc06σ hc06L hc06K 0 2 refOrders
        0 1 ∧
      ¬ (hc06G [(0, 1), (3, 4)]).toGraph.SW 2 4) ∧
    ((hc06G [(0, 1), (2, 4)]).toGraph.rf 2 4 ∧ (hc06G [(0, 1), (2, 4)]).toGraph.mo 2 3 ∧
      (hc06G [(0, 1), (2, 4)]).toGraph.mo 3 4 ∧ ¬ (hc06G [(0, 1), (2, 4)]).toGraph.RmwAtomic ∧
      Witness.Verdict (hc06G [(0, 1), (2, 4)]).toGraph true true false false true true true) ∧
    EncapRun pm kTwoPos mutexLayout hc06dσ hc06dL ∧ hc06Direct.toGraph.EventConsistent ∧
      Realizes hc06Direct.toGraph mutexLayout hc06dσ hc06dL (listK [0, 1, 2, 3, 4, 5] [] []) 0 2
        refOrders 0 1 ∧
      hc06Direct.toGraph.rf 4 5 ∧ (∀ x, ¬ (hc06Direct.toGraph.mo 4 x ∧ hc06Direct.toGraph.mo x 5)) ∧
      hc06Direct.toGraph.SW 4 5 := by
  have hW : ∀ k, hc06K.ev k ≠ some 3 := fun k h => by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact absurd h (by decide)
    | n + 8 => cases h
  have hm : (hc06G [(0, 1), (3, 4)]).toGraph.ModOn 3 2 := ⟨rfl, _, rfl, by decide⟩
  exact ⟨⟨HC06_run, by decide +kernel, hm, by decide +kernel, hW,
      fun h => let ⟨k, _, hk⟩ := h.only 3 hm; hW k hk, by decide +kernel⟩,
    ⟨by decide, by decide, by decide,
      fun h => (h 2 4 (by decide +kernel) (by decide +kernel) (by decide)).2 3
        ⟨by decide, by decide⟩, by decide +kernel⟩,
    HC06G_direct_run, by decide +kernel,
    realizes_of_check _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel), by decide, by decide,
    by decide +kernel⟩

/-! ## S2-HC-09: the lifetime of the local -/

/-- The graph of `hc09L`: the begin-validity event of `X` (0, `enter`), the initializing write (1),
the creation of A (3, 4) and of B (6, 7), the completion of A (9) and its two `join` (10, 11), the
read of `X` by B (12), the end-validity event of `X` (14, `exit`), the completion of B (16). -/
def hc09G : ListGraph 17 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => valEv 0 0 true 1 | 1 => accEv 0 1 (.plain (rLeaf 1) .write) | 2 => pEv 0 2
    | 3 => lEv 0 3 0 (.spawn 1) | 4 => lEv 1 3 1 (.start 1) | 5 => pEv 1 4
    | 6 => lEv 1 5 0 (.spawn 2) | 7 => lEv 2 5 1 (.start 2) | 8 => pEv 1 6
    | 9 => lEv 1 6 1 (.complete 1) | 10 => lEv 0 7 0 (.join 1) | 11 => lEv 0 8 0 (.join 1)
    | 12 => accEv 2 9 (.plain (rLeaf 1) .read) | 13 => pEv 2 10 | 14 => valEv 0 11 false 1
    | 15 => pEv 2 12 | _ => lEv 2 12 1 (.complete 2)
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence of `hc09G`. -/
def hc09K : StepEvents (Fin 17) :=
  listK [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 15] [(1, 4), (2, 7)] [(1, 9), (2, 16)]

/-- The data of reading 9 of `hc09G`: every access is to the storage of `X`, the place 1; no initial
write, the write of O10 being the event of step 1. -/
def hc09D : AccessData hc09G.toGraph hc09L hc09K := noInit fun _ => 1

/-- The graph of the twin `hc09L'`: the same events up to the O3 of B (13), then the completion of B
(15), its `join` by P (16) and the end-validity event of `X` (17). -/
def hc09G' : ListGraph 18 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => valEv 0 0 true 1 | 1 => accEv 0 1 (.plain (rLeaf 1) .write) | 2 => pEv 0 2
    | 3 => lEv 0 3 0 (.spawn 1) | 4 => lEv 1 3 1 (.start 1) | 5 => pEv 1 4
    | 6 => lEv 1 5 0 (.spawn 2) | 7 => lEv 2 5 1 (.start 2) | 8 => pEv 1 6
    | 9 => lEv 1 6 1 (.complete 1) | 10 => lEv 0 7 0 (.join 1) | 11 => lEv 0 8 0 (.join 1)
    | 12 => accEv 2 9 (.plain (rLeaf 1) .read) | 13 => pEv 2 10 | 14 => pEv 2 11
    | 15 => lEv 2 11 1 (.complete 2) | 16 => lEv 0 12 0 (.join 2) | _ => valEv 0 13 false 1
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence of `hc09G'`. -/
def hc09K' : StepEvents (Fin 18) :=
  listK [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17] [(1, 4), (2, 7)] [(1, 9), (2, 15)]

/-- The data of reading 9 of `hc09G'`. -/
def hc09D' : AccessData hc09G'.toGraph hc09L' hc09K' := noInit fun _ => 1

/-- K1–K4 for `hc09G` (C26–C28, C32, C47). -/
theorem HC09G_corr : Corresponds hc09G.toGraph hc09σ hc09L hc09K :=
  corresponds_of_check _ _ _ [(3, 1), (5, 2)] _ _ _ (by decide +kernel) (by decide)
    (by decide +kernel)
/-- K1–K4 for `hc09G'` (C26–C28, C32, C47). -/
theorem HC09G_corr' : Corresponds hc09G'.toGraph hc09σ' hc09L' hc09K' :=
  corresponds_of_check _ _ _ [(3, 1), (5, 2)] _ _ _ (by decide +kernel) (by decide)
    (by decide +kernel)
/-- `hc09G` is `EventConsistent` (C34). -/
theorem HC09G_consistent : hc09G.toGraph.EventConsistent := by decide +kernel
/-- `hc09G'` is `EventConsistent` (C34). -/
theorem HC09G_consistent' : hc09G'.toGraph.EventConsistent := by decide +kernel
/-- No pair of events of `hc09G` races (C33). -/
theorem HC09G_noRace : ∀ a b, ¬ hc09G.toGraph.Race a b := by decide +kernel
/-- No pair of events of `hc09G'` races (C33). -/
theorem HC09G_noRace' : ∀ a b, ¬ hc09G'.toGraph.Race a b := by decide +kernel
/-- `LifetimeOrdered` for `hc09G'` (C51). -/
theorem HC09G_lifetime : LifetimeOrdered hc09G'.toGraph hc09D' :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **S2-HC-09**, events (C32, C33, C47, C51). The read of `X` by B (step 9), the initializing write
of P (step 1) and the validity events of `X` (steps 0 and 11) are about the same storage, the place
1. Expected: the write is `hb`-before the read, by the two creations; when only A has been joined
before the exit, the read is not `hb`-before the end of validity, so `before_end` fails, without a
race; when P has joined B before the exit, the three fields hold. Obtained: as expected, the graphs
being consistent and in correspondence with the executions of `HC09` and `HC09_twin`. `init_first`
is empty in both graphs: the write of O10 is the event of a step and no write is declared initial;
the order of the write before the read is proved directly. Twin: `hc09G'`, in the same statement. -/
theorem HC09G :
    (EncapRun pm kFrames mutexLayout hc09σ hc09L ∧
      Corresponds hc09G.toGraph hc09σ hc09L hc09K ∧ hc09G.toGraph.EventConsistent ∧
      hc09L[0]? = some (.kernel 0 (.enter [] [(none, 0)])) ∧ hc09K.ev 0 = some 0 ∧
      hc09G.toGraph.BeginOf 0 1 ∧
      hc09L[1]? = some (.kernel 0 (.write 1 [1])) ∧ hc09K.ev 1 = some 1 ∧
      hc09G.toGraph.IsAcc 1 ∧ hc09D.sid 1 = 1 ∧
      hc09L[9]? = some (.kernel 2 (.read 3 [1])) ∧ hc09K.ev 9 = some 12 ∧
      hc09G.toGraph.IsAcc 12 ∧ hc09D.sid 12 = 1 ∧
      hc09L[11]? = some (.kernel 0 .exit) ∧ hc09K.ev 11 = some 14 ∧
      hc09G.toGraph.EndOf 14 1 ∧
      (∀ w, hc09D.init w = false) ∧ hc09G.toGraph.HB 1 12 ∧ ¬ hc09G.toGraph.HB 12 14 ∧
      ¬ LifetimeOrdered hc09G.toGraph hc09D ∧ ∀ a b, ¬ hc09G.toGraph.Race a b) ∧
    EncapRun pm kFrames mutexLayout hc09σ' hc09L' ∧
      Corresponds hc09G'.toGraph hc09σ' hc09L' hc09K' ∧ hc09G'.toGraph.EventConsistent ∧
      hc09G'.toGraph.BeginOf 0 1 ∧ hc09K'.ev 1 = some 1 ∧ hc09G'.toGraph.IsAcc 1 ∧
      hc09L'[9]? = some (.kernel 2 (.read 3 [1])) ∧ hc09K'.ev 9 = some 12 ∧
      hc09G'.toGraph.IsAcc 12 ∧ hc09L'[13]? = some (.kernel 0 .exit) ∧
      hc09K'.ev 13 = some 17 ∧ hc09G'.toGraph.EndOf 17 1 ∧
      hc09G'.toGraph.sync? 15 = some (.complete 2) ∧ hc09K'.ev 12 = some 16 ∧
      hc09G'.toGraph.sync? 16 = some (.join 2) ∧ hc09G'.toGraph.po 16 17 ∧
      hc09G'.toGraph.HB 1 12 ∧ hc09G'.toGraph.HB 12 17 ∧ (∀ w, hc09D'.init w = false) ∧
      LifetimeOrdered hc09G'.toGraph hc09D' ∧ ∀ a b, ¬ hc09G'.toGraph.Race a b := by
  exact ⟨⟨HC09_run, HC09G_corr, HC09G_consistent, rfl, rfl, by decide +kernel, rfl, rfl,
      by decide +kernel, rfl, rfl, rfl, by decide +kernel, rfl, rfl, rfl, by decide +kernel,
      fun _ => rfl, by decide +kernel, by decide +kernel,
      fun h => absurd (h.before_end 12 14 (by decide +kernel) (by decide +kernel))
        (by decide +kernel), HC09G_noRace⟩,
    HC09_run', HC09G_corr', HC09G_consistent', by decide +kernel, rfl, by decide +kernel, rfl, rfl,
    by decide +kernel, rfl, rfl, by decide +kernel, rfl, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => rfl,
    HC09G_lifetime, HC09G_noRace'⟩

/-! ## S2-HC-11 -/

/-- `derive(root, Observe, {X})`, authority 1 (O1); `X` is the leaf 1. -/
def hc11s1 : SC := v0.set (deriveEff (v0.view 0) 0 [1] .observe)
/-- `derive(root, Observe, {F})`, authority 2 (O1); `F` is the leaf 2. -/
def hc11s2 : SC := hc11s1.set (deriveEff (hc11s1.view 0) 0 [2] .observe)
/-- `spawn` of A yielding the two observations (C4). -/
def hc11s3 : SC := spawnEff hc11s2 0 [1, 2] []
/-- w: A stores into `X` through the authority 1 (C39). -/
def hc11s4 : SC := wrS hc11s3 1 1
/-- p: A stores into `F` through the authority 2 (C39). -/
def hc11s5 : SC := wrS hc11s4 1 2
/-- l: A releases the authority 1 (O3) and keeps the authority 2. -/
def hc11s6 : SC := relS hc11s5 1 1
/-- Twin: l directly after w. -/
def hc11t5 : SC := relS hc11s4 1 1
/-- Twin: p after l. -/
def hc11t6 : SC := wrS hc11t5 1 2

/-- The common steps of `HC11` and of its twin, up to w (step 3). -/
def hc11P : List Label :=
  [.kernel 0 (.derive 0 [1] .observe), .kernel 0 (.derive 0 [2] .observe), .spawn 0 [1, 2] [],
    .writeShared 1 1 [1] (some .relaxed) .store]
/-- The steps of `HC11`: w (3), p (4), l (5), then P reads `F` with `acquire` (6) and reads `X` by
the ordinary `read3` through its root authority (7). -/
def hc11L : List Label :=
  hc11P ++ [.writeShared 1 2 [2] (some .release) .store, .kernel 1 (.release 1),
    .readShared 0 0 2 .acquire 1, .kernel 0 (.read 0 [1])]
/-- The steps of the twin: w (3), l (4), p (5), then the same two reads of P. -/
def hc11L' : List Label :=
  hc11P ++ [.kernel 1 (.release 1), .writeShared 1 2 [2] (some .release) .store,
    .readShared 0 0 2 .acquire 1, .kernel 0 (.read 0 [1])]

/-- The states of `HC11`. -/
def hc11σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (hc11s1, [], []) | 2 => (hc11s2, [], []) | 3 => (hc11s3, [], [])
  | 4 => (hc11s4, [], []) | 5 => (hc11s5, [], []) | _ => (hc11s6, [], [])
/-- The states of the twin of `HC11`. -/
def hc11σ' : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (hc11s1, [], []) | 2 => (hc11s2, [], []) | 3 => (hc11s3, [], [])
  | 4 => (hc11s4, [], []) | 5 => (hc11t5, [], []) | _ => (hc11t6, [], [])

/-- **S2-HC-11**, reach: the eight steps of `hc11L` (C22, C37, C39). -/
theorem HC11_run : EncapRun pm kAtomic mutexLayout hc11σ hc11L := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 3, _ => cases hl; exact ⟨by decide_encap,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 4, _ => cases hl; exact ⟨by decide_encap,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 6, _ => cases hl; exact ⟨by decide_encap,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 7, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩

/-- **S2-HC-11**, twin, reach: the eight steps of `hc11L'`. -/
theorem HC11_run' : EncapRun pm kAtomic mutexLayout hc11σ' hc11L' := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 3, _ => cases hl; exact ⟨by decide_encap,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 5, _ => cases hl; exact ⟨by decide_encap,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 6, _ => cases hl; exact ⟨by decide_encap,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 7, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩

/-- The events common to the two graphs of `HC11`: the initial writes of `X` and `F` (0, 1), the
derivations, the creation of A (4, 5), w (6), the acquire read of `F` (9), r (10), an ordinary read
of the unit of `X`. -/
def hc11Ev (i : Fin 11) : Event Nat Nat Nat Nat :=
  match i.val with
  | 0 => ⟨0, ⟨8, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
  | 1 => ⟨0, ⟨8, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
  | 2 => pEv 0 0 | 3 => pEv 0 1 | 4 => lEv 0 2 0 (.spawn 1) | 5 => lEv 1 2 1 (.start 1)
  | 6 => accEv 1 3 (.atomic 1 .relaxed (.write 1))
  | 9 => accEv 0 6 (.atomic 2 .acquire (.read 1))
  | _ => accEv 0 7 (.unit 1 (.read 1))

/-- The graph of `HC11`: p is the event 7 and l the event 8. -/
def hc11G : ListGraph 11 Nat Nat Nat Nat where
  ev i := match i.val with
    | 7 => accEv 1 4 (.atomic 2 .release (.write 1)) | 8 => pEv 1 5 | _ => hc11Ev i
  uRange := rLeaf
  rf := [(7, 9), (6, 10)]
  mo := [(0, 6), (1, 7)]
/-- The graph of the twin of `HC11`: l is the event 7 and p the event 8. -/
def hc11G' : ListGraph 11 Nat Nat Nat Nat where
  ev i := match i.val with
    | 7 => pEv 1 4 | 8 => accEv 1 5 (.atomic 2 .release (.write 1)) | _ => hc11Ev i
  uRange := rLeaf
  rf := [(8, 9), (6, 10)]
  mo := [(0, 6), (1, 8)]

/-- The correspondence of `HC11` and of its twin. -/
def hc11K : StepEvents (Fin 11) := listK [2, 3, 4, 6, 7, 8, 9, 10] [(1, 5)] []

/-- The access of w: an atomic `relaxed` write of `X` under `Observe` (11e). -/
abbrev hc11x : LeafAccess := ⟨1, .write, some .relaxed, .observe⟩
/-- The access of r: a non-atomic read of `X` (11e). -/
abbrev hc11y : LeafAccess := ⟨1, .read, none, .observe⟩

/-- **S2-HC-11** (C32, C33, C42, C44–C46). A, holding two distinct observations, writes `X` with
`relaxed` (w, step 3), publishes `F` with `release` (p, step 4), then releases its observation of
`X` (l, step 5); P reads `F` with `acquire`, reading p, then reads `X` ordinarily (r, step 7),
reading w. Expected: the ordinary read of an `Atomic` leaf uses `Modify` (C42), so the pair (w, r)
is in conflict and exclusive, `X` not being `Confined`; the loss marker is l, which the publication
p does not carry: no `hb` from l to r, the handoff of the pair is not ordered and `HandoffOrdered`
fails, although w is `hb`-before r and the pair does not race. Obtained: as expected; `PairHandoff`
is refuted by the uniqueness of the first compatible step and the absence of `hb` from l to r. Twin,
in the same statement: l before p; the same pair has its handoff ordered. Scope: the twin claims
`PairHandoff` for this pair, not `HandoffOrdered`. -/
theorem HC11 :
    (EncapRun pm kAtomic mutexLayout hc11σ hc11L ∧
      Corresponds hc11G.toGraph hc11σ hc11L hc11K ∧ hc11G.toGraph.EventConsistent ∧
      AtomicOrdinaryOK kAtomic (hc11σ 7).1 (.kernel 0 (.read 0 [1])) ∧
      hc11L[7]? = some (.kernel 0 (.read 0 [1])) ∧
      usedMode kAtomic hc11σ hc11L 7 hc11y = .modify ∧
      ConflictPair kAtomic mutexLayout refOrders hc11σ hc11L 3 7 hc11x hc11y ∧
      ExclusivePair kAtomic hc11σ hc11L 3 7 hc11x hc11y ∧ ¬ ConfinedLeaf kAtomic 1 ∧
      hc11K.ev 3 = some 6 ∧ hc11K.ev 5 = some 8 ∧ hc11K.ev 7 = some 10 ∧
      ¬ hc11G.toGraph.Atomic 10 ∧ hc11L[5]? = some (.kernel 1 (.release 1)) ∧
      FirstCompatible IncompatModify hc11σ 3 1 1 .modify 5 ∧ hc11G.toGraph.SW 7 9 ∧
      ¬ hc11G.toGraph.HB 8 10 ∧
      ¬ PairHandoff IncompatModify kAtomic hc11σ hc11L hc11G.toGraph hc11K 3 7 hc11x hc11y ∧
      ¬ HandoffOrdered kAtomic mutexLayout refOrders hc11σ hc11L hc11G.toGraph hc11K ∧
      hc11G.toGraph.rf 6 10 ∧ hc11G.toGraph.HB 6 10 ∧ ¬ hc11G.toGraph.Race 6 10) ∧
    EncapRun pm kAtomic mutexLayout hc11σ' hc11L' ∧
      Corresponds hc11G'.toGraph hc11σ' hc11L' hc11K ∧ hc11G'.toGraph.EventConsistent ∧
      ConflictPair kAtomic mutexLayout refOrders hc11σ' hc11L' 3 7 hc11x hc11y ∧
      ExclusivePair kAtomic hc11σ' hc11L' 3 7 hc11x hc11y ∧
      hc11K.ev 4 = some 7 ∧ hc11L'[4]? = some (.kernel 1 (.release 1)) ∧
      FirstCompatible IncompatModify hc11σ' 3 1 1 .modify 4 ∧ hc11G'.toGraph.HB 7 10 ∧
      PairHandoff IncompatModify kAtomic hc11σ' hc11L' hc11G'.toGraph hc11K 3 7 hc11x
        hc11y := by
  have hm : usedMode kAtomic hc11σ hc11L 7 hc11y = .modify := by decide
  have hm' : usedMode kAtomic hc11σ' hc11L' 7 hc11y = .modify := by decide
  have hc : ConflictPair kAtomic mutexLayout refOrders hc11σ hc11L 3 7 hc11x hc11y :=
    conflictPair_of (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  have he : ExclusivePair kAtomic hc11σ hc11L 3 7 hc11x hc11y := by
    unfold ExclusivePair; decide
  have hf : FirstCompatible IncompatModify hc11σ 3 1 1 .modify 5 :=
    firstCompatible_of_check (by decide) (by decide) (by decide)
  have hf' : FirstCompatible IncompatModify hc11σ' 3 1 1 .modify 4 :=
    firstCompatible_of_check (by decide) (by decide) (by decide)
  have hb : ¬ hc11G.toGraph.HB 8 10 := by decide +kernel
  have hb' : hc11G'.toGraph.HB 7 10 := by decide +kernel
  have hp : ¬ PairHandoff IncompatModify kAtomic hc11σ hc11L hc11G.toGraph hc11K 3 7 hc11x
      hc11y := fun h => by
    obtain ⟨r, -, hr, b, hkb, hbd⟩ := h 6 10 rfl rfl
    rw [hm] at hr
    cases hf.unique hr
    cases hkb
    exact hb hbd
  exact ⟨⟨HC11_run, corresponds_of_check _ _ _ [(2, 1)] _ _ _ (by decide +kernel) (by decide)
        (by decide +kernel), by decide +kernel, by decide, rfl, hm, hc, he, by decide, rfl, rfl,
      rfl, by decide +kernel, rfl, hf, by decide +kernel, hb, hp,
      fun h => hp (h 3 7 _ _ hc he (by decide)), by decide, by decide +kernel,
      by decide +kernel⟩,
    HC11_run', corresponds_of_check _ _ _ [(2, 1)] _ _ _ (by decide +kernel) (by decide)
      (by decide +kernel), by decide +kernel,
    conflictPair_of (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide),
    by unfold ExclusivePair; decide, rfl, rfl, hf', hb', fun a d ha hd => by
      cases ha; cases hd
      exact ⟨4, by decide, hm' ▸ hf', 7, rfl, hb'⟩⟩

/-! ## S2-HC-12 -/

/-- P (context 0) acquires from `m4`: the grant 4 (C16). -/
def hc12s6 : SC := deriveSyncEff m4 0 2
/-- P releases the grant 4 (`unlock`, C17). -/
def hc12s7 : SC := prospectiveUnlock hc12s6 0 4
/-- B (context 1) acquires: the grant 5 (C16). -/
def hc12s8 : SC := deriveSyncEff hc12s7 1 2

/-- The steps of the first execution: the shared reference mutex, then `acquire` by P. -/
def hc12L : List Label := sharedMutexL ++ [.acquire 0 0]
/-- The steps of the second execution: then `unlock` by P and `acquire` by B. -/
def hc12L' : List Label := sharedMutexL ++ [.acquire 0 0, .unlock 0 0, .acquire 1 0]

/-- The states of both executions, the first being a prefix of the second. -/
def hc12σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (m0, [], []) | 1 => (m1, [], []) | 2 => (m2, [], []) | 3 => (m2, regFree, [])
  | 4 => (m3, regFree, []) | 5 => (m4, regFree, []) | 6 => (hc12s6, regTaken, [])
  | 7 => (hc12s7, regFree, []) | _ => (hc12s8, regG2 5, [])

/-- **S2-HC-12**, contrast, reach: the eight steps of `hc12L'` (C22). -/
theorem HC12_run' : EncapRun pm kMutex mutexLayout hc12σ hc12L' := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel (.ok (by decide))⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .newMutex (st' := (m2, regFree)) ⟨by decide, rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 5, _ => cases hl; exact ⟨by decide_encap,
      .acquire (st' := (hc12s6, regTaken)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩⟩
  | 6, _ => cases hl; exact ⟨by decide_encap, .unlock (st' := (hc12s7, regFree))
      ⟨⟨2, some 4⟩, 4, rfl, by decide, rfl, by decide, by decide, by decide, rfl⟩⟩
  | 7, _ => cases hl; exact ⟨by decide_encap,
      .acquire (st' := (hc12s8, regG2 5)) ⟨⟨2, none⟩, rfl, by decide, by decide, rfl⟩⟩

/-- **S2-HC-12**, reach: the six steps of `hc12L`. -/
theorem HC12_run : EncapRun pm kMutex mutexLayout hc12σ hc12L := fun i hi => by
  have h : i < 6 := hi
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact HC12_run' _ (by decide)

/-- The graph of the first execution with the failed comparison of B: the event E (7), an atomic
read of the controller by context 1 that reads the 1 written by the RMW of P (6). -/
def hc12G : ListGraph 8 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => pureEv 0 0 | 1 => pureEv 0 1 | 2 => nmEv 0 2 | 3 => pureEv 0 3
    | 4 => lifeEv 0 4 0 (.spawn 1) | 5 => lifeEv 1 4 1 (.start 1) | 6 => acqEv 0 5 .acquire
    | _ => ⟨1, ⟨6, 0⟩, .marks (some (.atomic 2 .acquire (.read 1))) none⟩
  uRange _ := ⟨8, 8⟩
  rf := [(2, 6), (6, 7)]
  mo := [(2, 6)]
/-- The correspondence of `hc12G`: E is the event of no step. -/
def hc12K : StepEvents (Fin 8) := listK [0, 1, 2, 3, 4, 6] [(1, 5)] []

/-- The graph of the second execution: the `unlock` of P (7) and the `acquire` of B (8), which reads
it. -/
def hc12G' : ListGraph 9 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => pureEv 0 0 | 1 => pureEv 0 1 | 2 => nmEv 0 2 | 3 => pureEv 0 3
    | 4 => lifeEv 0 4 0 (.spawn 1) | 5 => lifeEv 1 4 1 (.start 1) | 6 => acqEv 0 5 .acquire
    | 7 => pubEv 0 6 .release | _ => acqEv 1 7 .acquire
  uRange _ := ⟨8, 8⟩
  rf := [(2, 6), (7, 8)]
  mo := [(2, 6), (2, 7), (2, 8), (6, 7), (6, 8), (7, 8)]
/-- The correspondence of `hc12G'`. -/
def hc12K' : StepEvents (Fin 9) := listK [0, 1, 2, 3, 4, 6, 7, 8] [(1, 5)] []

/-- **S2-HC-12** (C16.2, C26, C29, C39, C52). From `m4`, P acquires; the `acquire` of B is legal and
not enabled. Expected: it has no outcome and no labelled step (C16.2), hence no index in the trace;
if the implementation executes a comparison that expects 0 and fails, its atomic read E is an access
event of the graph that is the event of no step and, having no write, is no initial write: `CorrQ1`
fails for this association, whatever the data of reading 9. The graph stays consistent. Obtained: as
expected. Contrast, in the same statement: another execution, in which B waits without a physical
read, then acquires after the `unlock` and reads its publication; every access is the event of a
step and `CorrQ1` holds. Scope: this does not allow removing a real access of an executed attempt;
`CorrQ1` is about the accesses of the graph only, and says nothing of an access left out of it. The
expected value 0 is a datum of the case, not a field of the event. Distinct from `R55`, whose
unassociated event is an atomic write that orders two accesses; E is the read of a legal attempt and
writes nothing. -/
theorem HC12 :
    hc12σ 0 = (m0, [], []) ∧ hc12σ 5 = (m4, regFree, []) ∧
    (EncapRun pm kMutex mutexLayout hc12σ hc12L ∧
      hc12σ hc12L.length = (hc12s6, regTaken, []) ∧
      AcquireNotEnabled mutexLayout hc12s6 regTaken 1 0 ∧
      (∀ o, ¬ AcquireOutcome kMutex mutexLayout hc12s6 regTaken 1 0 o) ∧
      (∀ st', ¬ LStep kMutex mutexLayout (.acquire 1 0) (hc12s6, regTaken, []) st') ∧
      Corresponds hc12G.toGraph hc12σ hc12L hc12K ∧ hc12G.toGraph.EventConsistent ∧
      hc12G.toGraph.OrderLegal ∧ hc12K.ev 5 = some 6 ∧ hc12G.toGraph.rf 6 7 ∧
      hc12G.toGraph.valW 6 = some 1 ∧ hc12G.toGraph.valR 7 = some 1 ∧
      hc12G.toGraph.IsAcc 7 ∧ ¬ hc12G.toGraph.Writes 7 ∧ hc12G.toGraph.sync? 7 = none ∧
      (∀ i, hc12K.ev i ≠ some 7) ∧
      (∀ D : AccessData hc12G.toGraph hc12L hc12K, D.init 7 = false) ∧
      ∀ D : AccessData hc12G.toGraph hc12L hc12K, ¬ CorrQ1 hc12G.toGraph hc12L hc12K D) ∧
    EncapRun pm kMutex mutexLayout hc12σ hc12L' ∧
      hc12σ hc12L'.length = (hc12s8, regG2 5, []) ∧
      Corresponds hc12G'.toGraph hc12σ hc12L' hc12K' ∧ hc12G'.toGraph.EventConsistent ∧
      hc12K'.ev 6 = some 7 ∧ hc12K'.ev 7 = some 8 ∧ hc12G'.toGraph.rf 7 8 ∧
      hc12G'.toGraph.SW 7 8 ∧ CorrQ1 hc12G'.toGraph hc12L' hc12K' unitData := by
  have hn : AcquireNotEnabled mutexLayout hc12s6 regTaken 1 0 :=
    ⟨⟨⟨2, some 4⟩, rfl, by decide, by decide, by unfold AcquireIndependent; decide,
      fun h => by cases h⟩, ⟨2, some 4⟩, rfl, by decide⟩
  have hE : ∀ i, hc12K.ev i ≠ some 7 := fun i h => by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact absurd h (by decide)
    | n + 6 => cases h
  have hW : ¬ hc12G.toGraph.Writes 7 := by decide +kernel
  have hD : ∀ D : AccessData hc12G.toGraph hc12L hc12K, D.init 7 = false := fun D => by
    cases h : D.init 7
    · rfl
    · exact absurd (D.init_writes 7 h) hW
  have hA : hc12G.toGraph.IsAcc 7 := by decide +kernel
  exact ⟨rfl, rfl, ⟨HC12_run, rfl, hn, (acquire_blocked (ar := []) hn).1,
      (acquire_blocked hn).2, corresponds_of_check _ _ _ [(4, 1)] _ _ _ (by decide +kernel)
        (by decide) (by decide +kernel), by decide +kernel, orderLegal_of_check (by decide +kernel),
      rfl, by decide, rfl, rfl, hA, hW, rfl, hE, hD, fun D h => by
        rcases h 7 hA with ⟨i, -, hi⟩ | hi
        · exact hE i hi
        · rw [hD D] at hi; cases hi⟩,
    HC12_run', rfl, corresponds_of_check _ _ _ [(4, 1)] _ _ _ (by decide +kernel) (by decide)
      (by decide +kernel), by decide +kernel, rfl, rfl, by decide, by decide +kernel,
    by unfold CorrQ1; decide +kernel⟩

/-! ## S2-HC-13 -/

/-- The local contract of `HC13` whose composite contract enumerates `{F, S}` as `[F, S]` (`F` the
leaf 1, `Atomic(4, 4)`; `S` the leaf 3, `Synchronized`) and admits no other region (C38). It grants
the order; that an implementation performs the accesses in it is outside this test. -/
abbrev kFS : KShared := testKS [1, 2, 3, 4, 5, 6] atomicDisc
  (fun r => if sameLeaves r [1, 3] then some [1, 3] else none)
/-- The same contract with the enumeration `[S, F]`. -/
abbrev kSF : KShared := testKS [1, 2, 3, 4, 5, 6] atomicDisc
  (fun r => if sameLeaves r [1, 3] then some [3, 1] else none)

/-- `DDSound` of `kFS` (Spec 1 §80). -/
theorem kFS_dd : DDSound kFS.toK := testKS_dd _ _ _
/-- `DDSound` of `kSF` (Spec 1 §80). -/
theorem kSF_dd : DDSound kSF.toK := testKS_dd _ _ _

/-- An access event of context `c` at step `k`, position `p` within the step (C28). -/
def hc13Ev (c k p : Nat) (a : Acc Nat Nat) : Event Nat Nat Nat Nat :=
  ⟨c, ⟨k, p⟩, .marks (some a) none⟩

/-- The graph of `HC13`: the creation of the reader (0, 1); the two accesses `a` then `b` of the
composite store of P (2, 3), in this order in the step; the acquire read of `F` (4) and the ordinary
read of `S` (5) of the reader. -/
def hc13G (a b : Acc Nat Nat) (rf : List (Fin 6 × Fin 6)) : ListGraph 6 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => lEv 0 0 0 (.spawn 1) | 1 => lEv 1 0 1 (.start 1) | 2 => hc13Ev 0 1 0 a
    | 3 => hc13Ev 0 1 1 b | 4 => accEv 1 2 (.atomic 1 .acquire (.read 1))
    | _ => accEv 1 3 (.plain (rLeaf 3) .read)
  uRange := rLeaf
  rf := rf
  mo := []

/-- The graph under `kFS`: P writes `F`, then `S`; the read of `F` reads the write of `F`. -/
abbrev hc13FS : ListGraph 6 Nat Nat Nat Nat :=
  hc13G (.atomic 1 .release (.write 1)) (.plain (rLeaf 3) .write) [(2, 4)]
/-- The graph under `kSF`: P writes `S`, then `F`; the read of `F` reads the write of `F`. -/
abbrev hc13SF : ListGraph 6 Nat Nat Nat Nat :=
  hc13G (.plain (rLeaf 3) .write) (.atomic 1 .release (.write 1)) [(3, 4)]

/-- **S2-HC-13**, graphs alone (C28, C33, C38, C51 item 2(d)). One composite store on the region
`{F, S}`, disjoint ranges, annotated `release` on `F` only, under two contracts of same classes and
reverse enumerations. Expected: both contracts allow the region and the store; when P writes `F`
then `S`, the write of `S` is `po`-after the publication and is not ordered with the read of `S`
that follows the acquire read of `F`: a race; when P writes `S` then `F`, with the same reading of
`F`, the write of `S` is `hb`-before the read. Obtained: as expected. Twin: the reverse order, in
the same statement. Scope: neither `SyncOrdered` nor a correspondence is claimed; the two accesses
of the composite step have two events, and `StepEvents` gives at most one event per step. -/
theorem HC13 :
    kFS.SharedDiscipline 1 = some (.atomic 4 4) ∧ kFS.SharedDiscipline 3 = some .synchronized ∧
    kSF.SharedDiscipline = kFS.SharedDiscipline ∧ ¬ (rLeaf 1).Inter (rLeaf 3) ∧
    (kFS.CompositeContract [1, 3] = some [1, 3] ∧ CompositeAdmits kFS [1, 3] ∧
      WriteDisciplineOK kFS [1, 3] (some .release) .store ∧
      sharedWrites kFS [1, 3] (some .release) .store =
        [⟨1, .write, some .release, .observe⟩, ⟨3, .write, none, .observe⟩]) ∧
    (kSF.CompositeContract [1, 3] = some [3, 1] ∧ CompositeAdmits kSF [1, 3] ∧
      WriteDisciplineOK kSF [1, 3] (some .release) .store ∧
      sharedWrites kSF [1, 3] (some .release) .store =
        [⟨1, .write, some .release, .observe⟩, ⟨3, .write, none, .observe⟩]) ∧
    (hc13FS.toGraph.EventConsistent ∧ hc13FS.toGraph.OrderLegal ∧
      hc13FS.toGraph.acc? 2 = some (.atomic 1 .release (.write 1)) ∧
      hc13FS.toGraph.acc? 3 = some (.plain (rLeaf 3) .write) ∧
      hc13FS.toGraph.acc? 5 = some (.plain (rLeaf 3) .read) ∧ hc13FS.toGraph.po 2 3 ∧
      hc13FS.toGraph.rf 2 4 ∧ hc13FS.toGraph.po 4 5 ∧ hc13FS.toGraph.SW 2 4 ∧
      ¬ hc13FS.toGraph.HB 3 5 ∧ ¬ hc13FS.toGraph.HB 5 3 ∧ hc13FS.toGraph.Race 3 5) ∧
    hc13SF.toGraph.EventConsistent ∧ hc13SF.toGraph.OrderLegal ∧
      hc13SF.toGraph.acc? 2 = some (.plain (rLeaf 3) .write) ∧
      hc13SF.toGraph.acc? 3 = some (.atomic 1 .release (.write 1)) ∧
      hc13SF.toGraph.acc? 5 = some (.plain (rLeaf 3) .read) ∧ hc13SF.toGraph.po 2 3 ∧
      hc13SF.toGraph.rf 3 4 ∧ hc13SF.toGraph.SW 3 4 ∧ hc13SF.toGraph.po 4 5 ∧
      hc13SF.toGraph.HB 2 5 ∧ ∀ a b, ¬ hc13SF.toGraph.Race a b :=
  ⟨by decide, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide +kernel, orderLegal_of_check (by decide +kernel), rfl, rfl, rfl, by decide,
      by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩,
    by decide +kernel, orderLegal_of_check (by decide +kernel), rfl, rfl, rfl, by decide,
    by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

/-! ## S2-HC-14 -/

/-- `derive(root, Observe, {F})`, authority 1, for D (O1); `F` is the leaf 1. -/
def hc14s1 : SC := v0.set (deriveEff (v0.view 0) 0 [1] .observe)
/-- `derive(root, Observe, {F})`, authority 2, for A (O1). -/
def hc14s2 : SC := hc14s1.set (deriveEff (hc14s1.view 0) 0 [1] .observe)
/-- `derive(root, Modify, {X})`, authority 3, for A (O1); `X` is the leaf 5. -/
def hc14s3 : SC := hc14s2.set (deriveEff (hc14s2.view 0) 0 [5] .modify)
/-- `spawn` of D (context 1) yielding the authority 1 (C4). -/
def hc14s4 : SC := spawnEff hc14s3 0 [1] []
/-- `spawn` of A (context 2) yielding the authorities 2 and 3 (C4). -/
def hc14s5 : SC := spawnEff hc14s4 0 [2, 3] []
/-- A writes `X` by `write3` (O10). -/
def hc14s6 : SC := wrS hc14s5 2 5
/-- l: A releases the authority 3 (O3). -/
def hc14s7 : SC := relS hc14s6 2 3
/-- h: A stores 1 into `F` with `release` (C39). -/
def hc14s8 : SC := wrS hc14s7 2 1
/-- m: D modifies `F` (C39). -/
def hc14s9 : SC := wrS hc14s8 1 1

/-- The order and the kind of m in the four rows of `HC14`: `relaxed` store, `release` store,
`relaxed` RMW from 1 to 1 in the last two rows. -/
def hc14m : Fin 4 → MemOrder × WriteKind
  | 0 => (.relaxed, .store) | 1 => (.release, .store) | _ => (.relaxed, .rmw 1)
/-- The failure order of the compare-and-exchange of P in the four rows: `acquire`, and `relaxed` in
the last row. -/
def hc14f : Fin 4 → MemOrder
  | 3 => .relaxed | _ => .acquire

/-- The steps of the row `r` of `HC14`: the write of `X` (5), l (6), h (7), m (8), the failed
compare-and-exchange f of P, which observes 1 (9), the ordinary read of `X` by P (10). -/
def hc14L (r : Fin 4) : List Label :=
  [.kernel 0 (.derive 0 [1] .observe), .kernel 0 (.derive 0 [1] .observe),
    .kernel 0 (.derive 0 [5] .modify), .spawn 0 [1] [], .spawn 0 [2, 3] [],
    .kernel 2 (.write 3 [5]), .kernel 2 (.release 3),
    .writeShared 2 2 [1] (some .release) .store,
    .writeShared 1 1 [1] (some (hc14m r).1) (hc14m r).2,
    .cas 0 0 1 .relaxed (hc14f r) (.failure 1), .kernel 0 (.read 0 [5])]

/-- The states of `HC14`, common to the four rows. -/
def hc14σ : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (hc14s1, [], []) | 2 => (hc14s2, [], []) | 3 => (hc14s3, [], [])
  | 4 => (hc14s4, [], []) | 5 => (hc14s5, [], []) | 6 => (hc14s6, [], [])
  | 7 => (hc14s7, [], []) | 8 => (hc14s8, [], []) | _ => (hc14s9, [], [])

/-- **S2-HC-14**, reach: the eleven steps of each row (C22, C39, C40). The failed branch given to
the step does not show that a comparison has been executed. -/
theorem HC14_run (r : Fin 4) : EncapRun pm kAtomic mutexLayout hc14σ (hc14L r) := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 3, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 4, _ => cases hl; exact ⟨by decide_encap, .spawn (.ok (by decide))⟩
  | 5, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 6, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 7, _ => cases hl; exact ⟨by decide_encap,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 8, _ =>
    cases hl
    match r with
    | 0 | 1 => exact ⟨by decide_encap, .writeShared (.ok ⟨by decide,
        by show WriteDisciplineOK _ _ _ .store; decide, fun h => absurd rfl h⟩)⟩
    | 2 | 3 => exact ⟨by decide_encap, .writeShared (.ok ⟨by decide,
        ⟨1, 4, 4, rfl, rfl, by decide, by decide⟩, fun _ => by decide⟩)⟩
  | 9, _ =>
    cases hl
    match r with
    | 0 | 1 | 2 | 3 => exact ⟨by decide_encap, .cas (.inr ⟨by decide,
        .ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩⟩)⟩
  | 10, _ => cases hl; exact ⟨by decide_encap, .kernel ⟨_, .ok (by decide), rfl⟩⟩

/-- The graph of the row `r` of `HC14`: the initial write of `F` (0), the creations of D (4, 5) and
A (6, 7), the write of `X` (8), l (9), h (10), m (11), f (12), the read of `X` (13); `mo` is
initial, h, m; f reads m, and m reads h when it is an RMW. -/
def hc14G (r : Fin 4) : ListGraph 14 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨11, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1 | 3 => pEv 0 2 | 4 => lEv 0 3 0 (.spawn 1)
    | 5 => lEv 1 3 1 (.start 1) | 6 => lEv 0 4 0 (.spawn 2) | 7 => lEv 2 4 1 (.start 2)
    | 8 => accEv 2 5 (.plain (rLeaf 5) .write) | 9 => pEv 2 6
    | 10 => accEv 2 7 (.atomic 1 .release (.write 1))
    | 11 => accEv 1 8 (.atomic 1 (hc14m r).1 (if r.val < 2 then .write 1 else .rmw 1 1))
    | 12 => accEv 0 9 (.atomic 1 (hc14f r) (.read 1))
    | _ => accEv 0 10 (.plain (rLeaf 5) .read)
  uRange := rLeaf
  rf := if r.val < 2 then [(11, 12)] else [(10, 11), (11, 12)]
  mo := [(0, 10), (0, 11), (10, 11)]

/-- The correspondence of `HC14`; the initial write is the event of no step. -/
def hc14K : StepEvents (Fin 14) :=
  listK [1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13] [(1, 5), (2, 7)] []

/-- The access of the write of `X` by A (11e). -/
abbrev hc14x : LeafAccess := ⟨5, .write, none, .modify⟩
/-- The access of the ordinary read of `X` by P (11e). -/
abbrev hc14y : LeafAccess := ⟨5, .read, none, .observe⟩

/-- K1–K4 for each row of `HC14` (C26–C28, C32, C47). -/
theorem HC14_corr (r : Fin 4) : Corresponds (hc14G r).toGraph hc14σ (hc14L r) hc14K := by
  match r with
  | 0 | 1 | 2 | 3 =>
    exact corresponds_of_check _ _ _ [(3, 1), (4, 2)] _ _ _ (by decide +kernel) (by decide)
      (by decide +kernel)

set_option maxHeartbeats 400000 in
/-- Each graph of `HC14` is `EventConsistent` (C34). -/
theorem HC14_consistent (r : Fin 4) : (hc14G r).toGraph.EventConsistent := by
  match r with
  | 0 | 1 | 2 | 3 => decide +kernel

set_option maxHeartbeats 400000 in
/-- **S2-HC-14**, facts common to the four rows (C34, C39, C40, C43–C45). Expected and obtained: the
execution is admitted, the graph is consistent and in correspondence with it; the declared orders of
the compare-and-exchange are legal, the branch is `.failure 1`, and the effective order is the
declared failure order, both in the classification of the step and in the event f; the write of `X`
by A and the ordinary read of `X` by P are in conflict and exclusive, and the first compatible step
of A is l (step 6), evaluated on the states; no event of A is `hb`-before m. A `release` failure
order is a static `reject` (C40, `witness_6g`) and has no graph here. -/
theorem HC14_common (r : Fin 4) :
    EncapRun pm kAtomic mutexLayout hc14σ (hc14L r) ∧
    Corresponds (hc14G r).toGraph hc14σ (hc14L r) hc14K ∧ (hc14G r).toGraph.EventConsistent ∧
    (hc14G r).toGraph.OrderLegal ∧
    CasOrdersOK .relaxed (hc14f r) ∧
    (hc14L r)[9]? = some (.cas 0 0 1 .relaxed (hc14f r) (.failure 1)) ∧
    classify kAtomic mutexLayout refOrders (hc14σ 9)
      (.cas 0 0 1 .relaxed (hc14f r) (.failure 1)) = some [⟨1, .read, some (hc14f r), .observe⟩] ∧
    (hc14G r).toGraph.acc? 12 = some (.atomic 1 (hc14f r) (.read 1)) ∧
    hc14K.ev 5 = some 8 ∧ hc14K.ev 6 = some 9 ∧ hc14K.ev 7 = some 10 ∧ hc14K.ev 8 = some 11 ∧
    hc14K.ev 9 = some 12 ∧ hc14K.ev 10 = some 13 ∧
    ConflictPair kAtomic mutexLayout refOrders hc14σ (hc14L r) 5 10 hc14x hc14y ∧
    ExclusivePair kAtomic hc14σ (hc14L r) 5 10 hc14x hc14y ∧
    usedMode kAtomic hc14σ (hc14L r) 10 hc14y = .observe ∧
    FirstCompatible IncompatModify hc14σ 5 2 5 .observe 6 ∧
    (hc14G r).toGraph.mo 0 10 ∧ (hc14G r).toGraph.mo 10 11 ∧ (hc14G r).toGraph.rf 11 12 ∧
    (∀ e, (hc14G r).toGraph.ctx e = 2 → ¬ (hc14G r).toGraph.HB e 11) := by
  have hf : FirstCompatible IncompatModify hc14σ 5 2 5 .observe 6 :=
    firstCompatible_of_check (by decide) (by decide) (by decide)
  match r with
  | 0 | 1 | 2 | 3 =>
    exact ⟨HC14_run _, HC14_corr _, HC14_consistent _, orderLegal_of_check (by decide +kernel),
      by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      conflictPair_of (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide),
      by unfold ExclusivePair; decide, by decide, hf, by decide, by decide, by decide,
      by decide +kernel⟩

/-- **S2-HC-14** (C32, C39, C40, C46, C48, sequence rule). P observes 1 by a compare-and-exchange
that expects 0 and fails, reading m, then reads `X`. Expected, by row: (0) m a `relaxed` store,
failure `acquire`: no `sw` to f, race on `X`; (1) m a `release` store: `sw` from m alone, which
carries nothing from A, race; (2) m a `relaxed` RMW that reads h: m belongs to the release sequence
of h, `sw` from h to f, l is `hb`-before the read of `X`, no race; (3) the same RMW, failure
`relaxed`: no `sw` to f, race. Obtained: as expected. The observed value is the same in the four
rows. Twin: the row (2). `HC14_common` gives the execution, the legality of the orders and the loss
marker. Scope: `sw` in the row (2) rests on `RSMember` (reading 5); the graph names the source of f,
the machine step does not. -/
theorem HC14 :
    ((∀ e, ¬ (hc14G 0).toGraph.SW e 12) ∧ (hc14G 0).toGraph.Race 8 13) ∧
    ((∀ e, (hc14G 1).toGraph.SW e 12 ↔ e = 11) ∧ ¬ (hc14G 1).toGraph.HB 9 13 ∧
      (hc14G 1).toGraph.Race 8 13) ∧
    ((hc14G 2).toGraph.rf 10 11 ∧ (hc14G 2).toGraph.RSMember 1 10 11 ∧
      (∀ e, (hc14G 2).toGraph.SW e 12 ↔ e = 10) ∧ (hc14G 2).toGraph.HB 9 13 ∧
      ∀ a b, ¬ (hc14G 2).toGraph.Race a b) ∧
    ((hc14G 3).toGraph.rf 10 11 ∧ (hc14G 3).toGraph.RSMember 1 10 11 ∧
      (∀ e, ¬ (hc14G 3).toGraph.SW e 12) ∧ (hc14G 3).toGraph.Race 8 13) :=
  ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-! ## S2-HC-15 -/

/-- The failed compare-and-exchange `lbl`, observing 0, agrees with the event `e` (C39, C40): the
event is an atomic read of value 0 and order `o`, of the requester of `lbl`, and the step is
classified as one atomic read of the order `o` of the leaf of that unit. The units 0 and 1 of T7
(`X`, `Y`) are the leaves 1 and 2 of `kAtomic`. -/
abbrev CasFailAgrees (G : ListGraph 10 (Fin 3) (Fin 2) Nat Unit) (e : Fin 10) (lbl : Label)
    (o : MemOrder) : Prop :=
  ∃ u : Fin 2, G.toGraph.acc? e = some (.atomic u o (.read 0)) ∧
    (G.toGraph.ctx e).val = lbl.requester ∧
    ∀ st, classify kAtomic mutexLayout refOrders st lbl =
      some [⟨u.val + 1, .read, some o, .observe⟩]

/-- T7 with the failure order of a (event 6) changed to `acquire`; `rf` and `mo` are those of T7. -/
def hc15T : ListGraph 10 (Fin 3) (Fin 2) Nat Unit :=
  { T7 with ev := fun i => if i = 6 then Witness.rd 1 1 .acquire 0 else T7.ev i }

/-- **S2-HC-15**, attached to T7 (C34.7, C39, C40). The two reads of T7, a (6, of `Y`) and b (9, of
`X`), are failed comparisons that expect 1 and observe 0, with a declared success order `relaxed`
and a failure order `seq_cst`. Expected: the pairs of orders are legal, no strength relation being
required (C40); each step is classified as an atomic read with its failure order, which is the order
of the event; the graph fails C34.7 alone, through X, a, Y, b. With the failure order of a alone
changed to `acquire`, same `rf` and `mo`, the seven conditions hold. Obtained: as expected. Twin:
`hc15T`; `T7t` changes the source of b and is not this twin. Scope: the cycle of T7 is not a new
result; the expected value 1 is a datum of the case, not a field of the label; the labels are
related to the events of T7 one by one, with no correspondence of an execution. -/
theorem HC15 (g g' : Nat) :
    CasOrdersOK .relaxed .seqCst ∧ CasOrdersOK .relaxed .acquire ∧
    CasFailAgrees T7 6 (.cas 1 g 2 .relaxed .seqCst (.failure 0)) .seqCst ∧
    CasFailAgrees T7 9 (.cas 2 g' 1 .relaxed .seqCst (.failure 0)) .seqCst ∧
    T7.toGraph.po 5 6 ∧ T7.toGraph.RB 6 8 ∧ T7.toGraph.po 8 9 ∧ T7.toGraph.RB 9 5 ∧
    Witness.Verdict T7.toGraph true true true true true true false ∧
    CasFailAgrees hc15T 6 (.cas 1 g 2 .relaxed .acquire (.failure 0)) .acquire ∧
    CasFailAgrees hc15T 9 (.cas 2 g' 1 .relaxed .seqCst (.failure 0)) .seqCst ∧
    hc15T.rf = T7.rf ∧ hc15T.mo = T7.mo ∧ (∀ e, e ≠ 6 → hc15T.ev e = T7.ev e) ∧
    hc15T.toGraph.EventConsistent :=
  ⟨by decide, by decide, ⟨1, by decide, rfl, fun _ => rfl⟩,
    ⟨0, by decide, rfl, fun _ => rfl⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, t7_verdict, ⟨1, by decide, rfl, fun _ => rfl⟩,
    ⟨0, by decide, rfl, fun _ => rfl⟩, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-! ## S2-HC-17: the order across the move -/

/-- A controller event on the unit 6, the position of the controller after the move (role
`protocol`, C31, C48). -/
def hc17Ctl (c k : Nat) (o : MemOrder) (a : UKind Nat) : Event Nat Nat Nat Unit :=
  ⟨c, ⟨k, 0⟩, .marks (some (.atomic 6 o a)) (some .protocol)⟩

/-- The graph of `HC17G` without relay: the creation of Q (0, 1), w (2, P writes `T`), l (3, P
releases the grant), the recovery R by Q (4), the `acquire` of Q (5), which reads R, its gain marker
(6), x (7, Q reads `T`). -/
def hc17G : ListGraph 8 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => lifeEv 0 0 0 (.spawn 1) | 1 => lifeEv 1 0 1 (.start 1) | 2 => wrEv 0 1 rT
    | 3 => pureEv 0 2 | 4 => hc17Ctl 1 3 .release (.write 0) | 5 => hc17Ctl 1 4 .acquire (.rmw 0 1)
    | 6 => ⟨1, ⟨4, 1⟩, .marks none none⟩ | _ => ⟨1, ⟨5, 0⟩, .marks (some (.plain rT .read)) none⟩
  uRange _ := ⟨40, 8⟩
  rf := [(4, 5)]
  mo := [(4, 5)]

/-- The graph of `HC17G` with a relay: after l, P creates D (4, 5), D completes (6), Q joins D (7)
before the recovery (8), the `acquire` (9), the gain marker (10) and x (11). -/
def hc17Gd : ListGraph 12 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => lifeEv 0 0 0 (.spawn 1) | 1 => lifeEv 1 0 1 (.start 1) | 2 => wrEv 0 1 rT
    | 3 => pureEv 0 2 | 4 => lifeEv 0 3 0 (.spawn 2) | 5 => lifeEv 2 3 1 (.start 2)
    | 6 => lifeEv 2 4 0 (.complete 2) | 7 => lifeEv 1 5 0 (.join 2)
    | 8 => hc17Ctl 1 6 .release (.write 0) | 9 => hc17Ctl 1 7 .acquire (.rmw 0 1)
    | 10 => ⟨1, ⟨7, 1⟩, .marks none none⟩ | _ => ⟨1, ⟨8, 0⟩, .marks (some (.plain rT .read)) none⟩
  uRange _ := ⟨40, 8⟩
  rf := [(8, 9)]
  mo := [(8, 9)]

/-- **S2-HC-17**, order, graphs alone on the new position (C32, C33, C46, C48). After a by-value
`spawn` that moves the mutex to Q while P holds the grant, P writes `T` (w) and releases the grant
(l); Q recovers, acquires by an RMW that reads the recovery, then reads `T` (x). No `rf` crosses the
move. Expected: the creation of Q is before w, and the `rf` and `sw` edges on the new position are
within Q: neither w nor l is `hb`-before x, nor x before w, and w and x race; with a context D
created by P after l, completed, and joined by Q before the recovery, l and w are `hb`-before x.
Obtained: as expected; w, l and x are present in both graphs. Twin: `hc17Gd`, in the same statement.
Scope: no quantification over the sequences; the graphs alone prove neither that l is the first loss
of P in an execution nor that the write and the release, two branches of the same state in `HC17`,
follow one another. -/
theorem HC17G :
    (hc17G.toGraph.EventConsistent ∧ hc17G.toGraph.OrderLegal ∧
      hc17G.toGraph.sync? 0 = some (.spawn 1) ∧ hc17G.toGraph.sync? 1 = some (.start 1) ∧
      hc17G.toGraph.po 0 2 ∧ hc17G.toGraph.acc? 2 = some (.plain rT .write) ∧
      hc17G.toGraph.po 2 3 ∧ hc17G.toGraph.acc? 3 = none ∧ hc17G.toGraph.sync? 3 = none ∧
      hc17G.toGraph.SW 4 5 ∧ hc17G.toGraph.po 5 6 ∧ hc17G.toGraph.po 6 7 ∧
      hc17G.toGraph.acc? 7 = some (.plain rT .read) ∧
      (∀ a b, hc17G.toGraph.rf a b → hc17G.toGraph.ctx a = hc17G.toGraph.ctx b) ∧
      ¬ hc17G.toGraph.HB 2 7 ∧ ¬ hc17G.toGraph.HB 3 7 ∧ ¬ hc17G.toGraph.HB 7 2 ∧
      hc17G.toGraph.Race 2 7) ∧
    hc17Gd.toGraph.EventConsistent ∧ hc17Gd.toGraph.OrderLegal ∧
      hc17Gd.toGraph.acc? 2 = some (.plain rT .write) ∧ hc17Gd.toGraph.po 2 3 ∧
      hc17Gd.toGraph.po 3 4 ∧ hc17Gd.toGraph.sync? 4 = some (.spawn 2) ∧
      hc17Gd.toGraph.sync? 5 = some (.start 2) ∧ hc17Gd.toGraph.SW 4 5 ∧ hc17Gd.toGraph.po 5 6 ∧
      hc17Gd.toGraph.sync? 6 = some (.complete 2) ∧ hc17Gd.toGraph.sync? 7 = some (.join 2) ∧
      hc17Gd.toGraph.ctx 7 = 1 ∧ hc17Gd.toGraph.SW 6 7 ∧ hc17Gd.toGraph.po 7 8 ∧
      hc17Gd.toGraph.rf 8 9 ∧ hc17Gd.toGraph.po 9 10 ∧ hc17Gd.toGraph.po 10 11 ∧
      hc17Gd.toGraph.acc? 11 = some (.plain rT .read) ∧
      (∀ a b, hc17Gd.toGraph.rf a b → hc17Gd.toGraph.ctx a = hc17Gd.toGraph.ctx b) ∧
      hc17Gd.toGraph.HB 2 11 ∧ hc17Gd.toGraph.HB 3 11 ∧ ∀ a b, ¬ hc17Gd.toGraph.Race a b :=
  ⟨⟨by decide +kernel, orderLegal_of_check (by decide +kernel), rfl, rfl, by decide, rfl,
      by decide, rfl, rfl, by decide +kernel, by decide, by decide, rfl, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, orderLegal_of_check (by decide +kernel), rfl, by decide, by decide, rfl,
    rfl, by decide +kernel, by decide, rfl, rfl, rfl, by decide +kernel, by decide, by decide,
    by decide, by decide, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end Ern.Corpus.S2HCE
