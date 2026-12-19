import Ern.ControlFlow.B7.Gen
import Ern.ControlFlow.B7.Run
import Ern.ConcurrencyModel.WitnessSafeExec
import Ern.ConcurrencyModel.WitnessFrames

/-!
# B7 — event-level diagnostics of the negatives and their twins (B7.26–29)

The generated graphs (`Gen`) of exact request sequences, run on the base machine with the
encapsulation check (C22, C51.1) from `f0`, with named states:

* `chk`: the run of a list of requests with the list of its states, and `chk_encapRun`: an accepted
  run is an `EncapRun` with those states;
* `hb_quiet`: `hb` from an event of a context that emits no `spawn` and no `complete` from that
  step on stays in that context (C32: the only sources of `sw` in a generated graph);
* `hb_of_path`: `hb` along a checked path of `po` and `sw` edges;
* the four exact sequences of the negatives and the fifteen-request prefix of the delegate: the
  pair, its events, the first compatible step, no `hb` from its event to the reader, and the
  failure of `HandoffOrdered`; their twins; the physical transfer of the ungated composite.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitEvents

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events
open Ern.ControlFlow.B7 Ern.ControlFlow.B7.Gen
open Ern.ControlFlow.B4 (KOp KMode)

/-! ## Runs with named states -/

/-- The run of the requests `rs` from `s` with the encapsulation check (C22.1–C22.3, C22.5, C22.6,
empty registries): the list of its states, when every request has an `ok` step. -/
def chk (s : SC) : List (Nat × Req Nat) → Option (List SC)
  | [] => some [s]
  | (c, r) :: rest =>
    match step7 kFrames s c r with
    | .ok s' =>
      if decide (EncOK kFrames mutexLayout s (lab7 c r)) then (chk s' rest).map (s :: ·) else none
    | _ => none

/-- The labels of the requests. -/
def labs (rs : List (Nat × Req Nat)) : List Label := rs.map fun x => lab7 x.1 x.2

theorem chk_head {s : SC} {rs : List (Nat × Req Nat)} {l : List SC} (h : chk s rs = some l) :
    ∃ t, l = s :: t := by
  cases rs with
  | nil => simp only [chk, Option.some.injEq] at h; exact ⟨[], h.symm⟩
  | cons x rest =>
    obtain ⟨c, r⟩ := x
    simp only [chk] at h
    split at h
    · split at h
      · obtain ⟨l', _, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨l', rfl⟩
      · cases h
    · cases h

/-- **An accepted run is an `EncapRun`** (C51.1) with the states of `chk`, for every provider
metadata and every default state past the end. -/
theorem chk_encapRun (pm : ProviderMeta) :
    ∀ (rs : List (Nat × Req Nat)) (s : SC) (l : List SC) (d : SC), chk s rs = some l →
      EncapRun pm kFrames mutexLayout (fun i => (l.getD i d, [], [])) (labs rs)
  | [], _, _, _, _ => fun i h => absurd h (Nat.not_lt_zero _)
  | (c, r) :: rest, s, l, d, h => by
    simp only [chk] at h
    split at h
    · rename_i s' hs
      split at h
      · rename_i he
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 h
        have he' := of_decide_eq_true he
        have ih := chk_encapRun pm rest s' l' d hl'
        intro i hi
        cases i with
        | zero =>
          have h0 : l'.getD 0 d = s' := by
            obtain ⟨t, rfl⟩ := chk_head hl'
            rfl
          show EncapStep pm kFrames mutexLayout (s, [], []) (lab7 c r) (l'.getD 0 d, [], []) ∧
            LStep kFrames mutexLayout (lab7 c r) (s, [], []) (l'.getD 0 d, [], [])
          rw [h0]
          exact ⟨⟨he'.1, controllerRestriction_empty mutexLayout pm _ _ _, he'.2⟩,
            step7_sound kFrames mutexLayout [] [] hs⟩
        | succ i =>
          exact ih i (by simpa [labs] using hi)
      · cases h
    · cases h

/-! ## Order in a generated graph -/

section Order

variable {lay : Nat → Events.Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Events.Range)}

/-- No `spawn` and no `complete` role (C32: the sources of `sw` in a generated graph). -/
def quietB (x : At) : Bool :=
  match syncOf x with
  | some (.spawn _) | some (.complete _) => false
  | _ => true

/-- From step `r` on, the events of context `c` carry no `spawn` and no `complete` role. -/
def QuietFrom (es : List Ev) (c r : Nat) : Prop :=
  ∀ k (hk : k < es.length), es[k].ctx = c → r ≤ es[k].origin.step → quietB es[k].attrs = true

instance (es : List Ev) (c r : Nat) : Decidable (QuietFrom es c r) := by
  unfold QuietFrom; infer_instance

theorem step_mono {a b : Fin (evs lay σ lbls att).length} (h : a.1 < b.1) :
    ((evs lay σ lbls att)[a.1]'a.2).origin.step ≤ ((evs lay σ lbls att)[b.1]'b.2).origin.step := by
  have := List.pairwise_iff_getElem.1 (evs_sorted (lay := lay) (σ := σ) (lbls := lbls) (att := att))
    a.1 b.1 a.2 b.2 h
  rcases this with h' | ⟨h', -⟩ <;> omega

/-- **`hb` from a quiet context stays in it** (C32, C34): when context `c` emits no `spawn` and no
`complete` from the step of `a` on, every event `hb`-after `a` is an event of `c`. The only `sw`
edges of a generated graph leave a `spawn` or a `complete` event. -/
theorem hb_quiet {a b : Fin (evs lay σ lbls att).length}
    (hq : QuietFrom (evs lay σ lbls att) ((evs lay σ lbls att)[a.1]'a.2).ctx
      ((evs lay σ lbls att)[a.1]'a.2).origin.step)
    (h : (graph lay σ lbls att).toGraph.HB a b) :
    ((evs lay σ lbls att)[b.1]'b.2).ctx = ((evs lay σ lbls att)[a.1]'a.2).ctx := by
  have key : ∀ x y, Relation.TransGen (graph lay σ lbls att).toGraph.PoSw x y →
      ((evs lay σ lbls att)[x.1]'x.2).ctx = ((evs lay σ lbls att)[a.1]'a.2).ctx →
      ((evs lay σ lbls att)[a.1]'a.2).origin.step ≤ ((evs lay σ lbls att)[x.1]'x.2).origin.step →
      ((evs lay σ lbls att)[y.1]'y.2).ctx = ((evs lay σ lbls att)[a.1]'a.2).ctx ∧
      ((evs lay σ lbls att)[a.1]'a.2).origin.step ≤ ((evs lay σ lbls att)[y.1]'y.2).origin.step := by
    intro x y hxy
    induction hxy with
    | single e =>
      intro hc hs
      rcases e with ⟨hp, hlt⟩ | hsw
      · exact ⟨(show _ = _ from hp).symm.trans hc, Nat.le_trans hs (step_mono hlt)⟩
      · exfalso
        have hqx := hq x.1 x.2 hc hs
        rcases hsw with ⟨_, _, ⟨_, _, hacc, -⟩, -⟩ | ⟨c, hsa, -⟩ | ⟨c, hsa, -⟩
        · exact not_atomic x hacc
        · rw [sync?_eq] at hsa; simp [quietB, hsa] at hqx
        · rw [sync?_eq] at hsa; simp [quietB, hsa] at hqx
    | @tail m z _ e ih =>
      intro hc hs
      obtain ⟨hc', hs'⟩ := ih hc hs
      rcases e with ⟨hp, hlt⟩ | hsw
      · exact ⟨(show _ = _ from hp).symm.trans hc', Nat.le_trans hs' (step_mono hlt)⟩
      · exfalso
        have hqx := hq m.1 m.2 hc' hs'
        rcases hsw with ⟨_, _, ⟨_, _, hacc, -⟩, -⟩ | ⟨c, hsa, -⟩ | ⟨c, hsa, -⟩
        · exact not_atomic m hacc
        · rw [sync?_eq] at hsa; simp [quietB, hsa] at hqx
        · rw [sync?_eq] at hsa; simp [quietB, hsa] at hqx
  exact (key a b h rfl (Nat.le_refl _)).1

/-- One checked edge of `po` or of `sw` from `spawn(c)` to `start(c)` or from `complete(c)` to
`join(c)` (C28, C32). -/
def linkB (es : List Ev) (a b : Nat) : Bool :=
  match es[a]?, es[b]? with
  | some x, some y =>
    (decide (x.ctx = y.ctx) && decide (a < b)) ||
      match syncOf x.attrs, syncOf y.attrs with
      | some (.spawn c), some (.start c') => decide (c = c')
      | some (.complete c), some (.join c') => decide (c = c')
      | _, _ => false
  | _, _ => false

/-- A checked path of edges from `a` through `ms` to `b`. -/
def pathB (es : List Ev) : Nat → List Nat → Nat → Bool
  | a, [], b => linkB es a b
  | a, m :: ms, b => linkB es a m && pathB es m ms b

theorem posw_of_link {a b : Nat} (ha : a < (evs lay σ lbls att).length)
    (hb : b < (evs lay σ lbls att).length) (h : linkB (evs lay σ lbls att) a b = true) :
    (graph lay σ lbls att).toGraph.PoSw ⟨a, ha⟩ ⟨b, hb⟩ := by
  unfold linkB at h
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hc, hlt⟩ | h
  · exact .inl ⟨hc, hlt⟩
  · refine .inr ?_
    split at h
    · rename_i c c' hx hy
      have := of_decide_eq_true h
      subst this
      refine .inr (.inl ⟨c, ?_, ?_⟩) <;> rw [sync?_eq] <;> assumption
    · rename_i c c' hx hy
      have := of_decide_eq_true h
      subst this
      refine .inr (.inr ⟨c, ?_, ?_⟩) <;> rw [sync?_eq] <;> assumption
    · cases h

/-- **`hb` along a checked path** (C34: `hb = (po ∪ sw)⁺`). -/
theorem hb_of_path : ∀ (ms : List Nat) {a b : Nat} (ha : a < (evs lay σ lbls att).length)
    (hb : b < (evs lay σ lbls att).length), pathB (evs lay σ lbls att) a ms b = true →
    (graph lay σ lbls att).toGraph.HB ⟨a, ha⟩ ⟨b, hb⟩
  | [], _, _, ha, hb, h => .single (posw_of_link ha hb h)
  | m :: ms, a, b, ha, hb, h => by
    simp only [pathB, Bool.and_eq_true] at h
    have hm : m < (evs lay σ lbls att).length := by
      unfold linkB at h
      cases h' : (evs lay σ lbls att)[m]? with
      | none => simp [h'] at h
      | some _ => exact (List.getElem?_eq_some_iff.1 h').1
    exact Relation.TransGen.trans (.single (posw_of_link ha hm h.1)) (hb_of_path ms hm hb h.2)

end Order

/-! ## The graph of a run from `f0` -/

section Run

variable (rs : List (Nat × Req Nat))

/-- The states of the run of `rs` from `f0` (empty when a request has no `ok` step). -/
def sts : List SC := (chk f0 rs).getD []

/-- The named states of the run, with empty registries. -/
def σw (i : Nat) : SC × SyncReg × ArenaReg := ((sts rs).getD i f0, [], [])

/-- The byte layout of the witnesses: leaf `l` is the byte `l` (C38: one byte per leaf). -/
def lay (l : Nat) : Events.Range := ⟨l, 1⟩

/-- No failed attempt. -/
def noAtt : Nat → List (Nat × Events.Range) := fun _ => []

/-- The generated events of the run. -/
abbrev Ew : List Ev := evs lay (σw rs) (labs rs) noAtt

/-- The generated graph of the run. -/
abbrev Gw := (graph lay (σw rs) (labs rs) noAtt).toGraph

/-- The projection of the run. -/
abbrev Kw := proj lay (σw rs) (labs rs) noAtt

end Run

/-- An accepted run from `f0` is an `EncapRun` with the states of `chk` (C51.1). -/
theorem run_of (pm : ProviderMeta) {rs : List (Nat × Req Nat)} (h : (chk f0 rs).isSome = true) :
    EncapRun pm kFrames mutexLayout (σw rs) (labs rs) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  have : sts rs = l := by simp [sts, hl]
  unfold σw
  rw [this]
  exact chk_encapRun pm rs f0 l f0 hl

/-- No `hb` from the event of step `r` to the event of step `j` when the context of `r` is quiet
from `r` on and the contexts differ (C32, C34). -/
theorem no_hb_of_quiet {rs : List (Nat × Req Nat)} {r j : Nat} (hr : r < (labs rs).length)
    (hj : j < (labs rs).length) (hq : QuietFrom (Ew rs) (ctxAt (labs rs) r) r)
    (hc : ctxAt (labs rs) j ≠ ctxAt (labs rs) r) :
    ∀ b d, (Kw rs).ev r = some b → (Kw rs).ev j = some d → ¬ (Gw rs).HB b d := by
  intro b d hb hd hbd
  have cb := ev_ctx hr hb
  have cd := ev_ctx hj hd
  have ob := ev_origin hb
  rw [← ctxAt_eq hr] at cb
  rw [← ctxAt_eq hj] at cd
  have hq' : QuietFrom (Ew rs) ((Ew rs)[b.1]'b.2).ctx ((Ew rs)[b.1]'b.2).origin.step := by
    rw [cb, ob]; exact hq
  have := hb_quiet hq' hbd
  rw [cd, cb] at this
  exact hc this

/-- **The diagnostic of a negative** (C44–C46; C30, C43): for the accesses `x` of step `i` and `y`
of step `j` of the run of `rs` from `f0`, the run is accepted, the pair is in conflict and exclusive
on a leaf that is not `Confined`, step `r` is the first step at the end of which the capability of
the context of `i` is compatible with the mode used by `j`; the three steps have events; no event of
step `r` is `hb`-before the event of step `j`; `HandoffOrdered` fails. -/
structure Negative (rs : List (Nat × Req Nat)) (i j r : Nat) (x y : LeafAccess) : Prop where
  run : (chk f0 rs).isSome = true
  pair : ConflictPair kFrames mutexLayout refOrders (σw rs) (labs rs) i j x y
  excl : ExclusivePair kFrames (σw rs) (labs rs) i j x y
  notConfined : ¬ ConfinedLeaf kFrames x.leaf
  first : FirstCompatible IncompatModify (σw rs) i (ctxAt (labs rs) i) x.leaf
    (usedMode kFrames (σw rs) (labs rs) j y) r
  left : ∃ a, (Kw rs).ev i = some a
  right : ∃ d, (Kw rs).ev j = some d
  loss : ∃ b, (Kw rs).ev r = some b
  noHb : ∀ b d, (Kw rs).ev r = some b → (Kw rs).ev j = some d → ¬ (Gw rs).HB b d
  notOrdered : ¬ HandoffOrdered kFrames mutexLayout refOrders (σw rs) (labs rs) (Gw rs) (Kw rs)

/-- The diagnostic of a negative from its decidable facts. -/
theorem negative_of {rs : List (Nat × Req Nat)} {i j r : Nat} {x y : LeafAccess}
    (hrun : (chk f0 rs).isSome = true) (hij : i < j) (hj : j < (labs rs).length)
    (hx : x ∈ stepAcc kFrames mutexLayout refOrders (σw rs) (labs rs) i)
    (hy : y ∈ stepAcc kFrames mutexLayout refOrders (σw rs) (labs rs) j) (hl : x.leaf = y.leaf)
    (hc : ctxAt (labs rs) i ≠ ctxAt (labs rs) j) (hw : x.kind.Writes ∨ y.kind.Writes)
    (hn : x.order = none ∨ y.order = none) (hex : ExclusivePair kFrames (σw rs) (labs rs) i j x y)
    (hnc : ¬ ConfinedLeaf kFrames x.leaf)
    (hfc : FirstCompatible IncompatModify (σw rs) i (ctxAt (labs rs) i) x.leaf
      (usedMode kFrames (σw rs) (labs rs) j y) r)
    (hrj : r < j) (hq : QuietFrom (Ew rs) (ctxAt (labs rs) r) r)
    (hcr : ctxAt (labs rs) j ≠ ctxAt (labs rs) r) : Negative rs i j r x y := by
  have hp := conflictPair_of hij hx hy hl hc hw hn
  have hnb := no_hb_of_quiet (by omega) hj hq hcr
  refine ⟨hrun, hp, hex, hnc, hfc, proj_total (by omega), proj_total hj, proj_total (by omega),
    hnb, fun h => ?_⟩
  obtain ⟨a, ha⟩ := proj_total (lay := lay) (σ := σw rs) (att := noAtt) (show i < (labs rs).length by omega)
  obtain ⟨d, hd⟩ := proj_total (lay := lay) (σ := σw rs) (att := noAtt) hj
  obtain ⟨r', -, hfc', b, hb, hbd⟩ := h i j x y hp hex hnc a d ha hd
  obtain rfl := hfc.unique hfc'
  exact hnb b d hb hd hbd

/-- `PairHandoff` along a checked path from the event of the first compatible step (C45, C46). -/
theorem pairHandoff_of {rs : List (Nat × Req Nat)} {i j : Nat} {x y : LeafAccess} (r kb kd : Nat)
    (hfc : FirstCompatible IncompatModify (σw rs) i (ctxAt (labs rs) i) x.leaf
      (usedMode kFrames (σw rs) (labs rs) j y) r)
    (hrj : r < j) (hb : ((Kw rs).ev r).map Fin.val = some kb)
    (hd : ((Kw rs).ev j).map Fin.val = some kd) (ms : List Nat)
    (hpath : pathB (Ew rs) kb ms kd = true) :
    PairHandoff IncompatModify kFrames (σw rs) (labs rs) (Gw rs) (Kw rs) i j x y := by
  intro a d _ hd'
  obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  rw [hd'] at hd
  obtain ⟨dk, hdk⟩ := d
  simp only [Option.map_some, Option.some.injEq] at hd
  subst hd
  exact ⟨r, hrj, hfc, b, hb', hb_of_path ms b.2 hdk hpath⟩

/-- The events of steps `r` and `j` exist and are ordered by `hb` along a checked path (C34). -/
theorem hb_of_steps {rs : List (Nat × Req Nat)} {r j : Nat} (kb kd : Nat)
    (hb : ((Kw rs).ev r).map Fin.val = some kb) (hd : ((Kw rs).ev j).map Fin.val = some kd)
    (ms : List Nat) (hpath : pathB (Ew rs) kb ms kd = true) :
    ∃ b d, (Kw rs).ev r = some b ∧ (Kw rs).ev j = some d ∧ (Gw rs).HB b d := by
  obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 hd
  exact ⟨b, d, hb', hd', hb_of_path ms b.2 d.2 hpath⟩

/-- `HandoffOrdered` from the list `ps` of the pairs in conflict and a handoff for each exclusive
one (C44–C46). -/
theorem handoffOrdered_of_list {rs : List (Nat × Req Nat)}
    (ps : List (Nat × Nat × LeafAccess × LeafAccess))
    (hall : PairCheck kFrames mutexLayout refOrders (σw rs) (labs rs)
      fun i j x y => (i, j, x, y) ∈ ps)
    (hp : ∀ q ∈ ps, ExclusivePair kFrames (σw rs) (labs rs) q.1 q.2.1 q.2.2.1 q.2.2.2 →
      ¬ ConfinedLeaf kFrames q.2.2.1.leaf →
      PairHandoff IncompatModify kFrames (σw rs) (labs rs) (Gw rs) (Kw rs) q.1 q.2.1 q.2.2.1
        q.2.2.2) :
    HandoffOrdered kFrames mutexLayout refOrders (σw rs) (labs rs) (Gw rs) (Kw rs) :=
  fun i j x y hc => hp (i, j, x, y) (forall_conflictPairs hall i j x y hc)

/-! ## The exact sequences of the negatives -/

/-- The inherited operation `op` requested by context `c`. -/
def K (c : Nat) (op : KOp Nat) : Nat × Req Nat := (c, .k op)

/-- Context 0 enters frame 1 with two locals `X` (place 1) and a provider (place 2), and allocates
the root `H` (place 3) owned by `X`. -/
def owner : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.alloc 2 1 [(none, 0)]), K 0 (.write 3 [3])]

/-- The owner alone moved by value (C5) while the creator keeps the authority 4 over the leaf of
`H`. -/
def retained : List (Nat × Req Nat) :=
  owner ++ [K 0 (.derive 3 [3] .modify), (0, .spawnVal [] [(none, 0)] [(1, 4)])]

/-- The composite of two sources, the owner first, under the authority 4 over the leaf of `H`. -/
def leftover : List (Nat × Req Nat) :=
  owner ++ [K 0 (.derive 3 [3] .modify),
    (0, .spawnVal [] [(none, 0), (none, 0)] [(1, 4), (3, 5)])]

/-- One `Modify` witness per source. -/
def twoWitnesses : List (Nat × Req Nat) :=
  owner ++ [K 0 (.derive 1 [1] .modify), K 0 (.derive 3 [3] .modify)]

/-- The parameter 4 over `X` yielded and the content of `H` moved by value, with the witness 5 over
the leaf of `H`. -/
def gated : List (Nat × Req Nat) := twoWitnesses ++ [(0, .spawnVal [4] [(none, 0)] [(3, 4)])]

/-- The same composite without a separate witness. -/
def ungated : List (Nat × Req Nat) :=
  owner ++ [K 0 (.derive 1 [1] .modify), (0, .spawnVal [4] [(none, 0)] [(3, 4)])]

/-- The worker (context 1) by C4 with the authority 6 and context 2 by C5 with the authority 5, `X`
moved by value. -/
def mailbox : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.write 2 [2]),
   K 0 (.alloc 2 1 [(none, 0)]), K 0 (.write 3 [3]), K 0 (.alloc 2 3 [(none, 0)]),
   K 0 (.derive 4 [4] .modify), K 0 (.derive 3 [3] .modify), (0, .spawn [6] []),
   (0, .spawnVal [5] [(none, 0), (none, 0)] [(1, 5)])]

/-- Context 2 initialises its local 6, derives an observation 9 of it and stores it in the leaf of
`B`. -/
def posted : List (Nat × Req Nat) :=
  mailbox ++ [K 2 (.write 8 [6]), K 2 (.derive 8 [6] .observe), K 2 (.store 9 4)]

/-- The loan by a handle: the task (context 1) receives the authority 4 and writes the data. -/
def lentByHandle : List (Nat × Req Nat) :=
  [K 0 (.enter [] [(none, 0), (none, 0)]), K 0 (.write 1 [1]), K 0 (.derive 1 [1] .modify),
   K 0 (.store 3 2), K 0 (.derive 3 [1] .modify), (0, .spawn [4] []), K 1 (.write 4 [1])]

/-- The fifteen requests of the delegate: the task delegates to context 2, which writes and
releases, the task terminates, the creator observes it, releases and writes through the root. -/
def delegate15 : List (Nat × Req Nat) :=
  lentByHandle ++ [K 1 (.derive 4 [1] .modify), (1, .spawn [5] []), K 2 (.write 5 [1]),
    K 2 (.release 5), (1, .term), (0, .join 1), K 0 (.release 3), K 0 (.write 1 [1])]

/-- `retained` with its suffix: the creator writes `H` and releases, the new context reads `H`. -/
def retainedX : List (Nat × Req Nat) :=
  retained ++ [K 0 (.write 4 [3]), K 0 (.release 4), K 1 (.read 3 [3])]

/-- `leftover` with its suffix. -/
def leftoverX : List (Nat × Req Nat) :=
  leftover ++ [K 0 (.write 4 [3]), K 0 (.release 4), K 1 (.read 3 [3])]

/-- `gated` with its suffix. -/
def gatedX : List (Nat × Req Nat) :=
  gated ++ [K 0 (.write 5 [3]), K 0 (.release 5), K 1 (.read 3 [3])]

/-- `posted` with its suffix: context 2 releases its parameter, the worker reads the local 6. -/
def postedX : List (Nat × Req Nat) := posted ++ [K 2 (.release 5), K 1 (.read 9 [6])]

/-- `ungated` with its suffix: the new context writes `H`. -/
def ungatedX : List (Nat × Req Nat) := ungated ++ [K 1 (.write 3 [3])]

/-- A non-atomic write of leaf `l` under `Modify`. -/
def wr (l : Nat) : LeafAccess := ⟨l, .write, none, .modify⟩

/-- A non-atomic read of leaf `l` under `Observe`. -/
def rd (l : Nat) : LeafAccess := ⟨l, .read, none, .observe⟩

/-- **`retained`, at event level** (C44–C46): the write of the creator (step 7) and the read of the
new context (step 9) on the leaf of `H`; the first compatible step is the release (step 8); no
`hb` from it to the read; `HandoffOrdered` fails. -/
theorem retained_negative : Negative retainedX 7 9 8 (wr 3) (rd 3) :=
  negative_of (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (.inl trivial) (.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- **`leftover`, at event level** (C44–C46): the write of the creator (step 7) and the read of the
new context (step 9); the first compatible step is the release (step 8). -/
theorem leftover_negative : Negative leftoverX 7 9 8 (wr 3) (rd 3) :=
  negative_of (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (.inl trivial) (.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- **`gated`, at event level** (C44–C46): the write of the creator through the witness (step 8)
and the read of the new context (step 10); the first compatible step is the release of the witness
(step 9). -/
theorem gated_negative : Negative gatedX 8 10 9 (wr 3) (rd 3) :=
  negative_of (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (.inl trivial) (.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- **`posted`, at event level** (C44–C46): the write of context 2 to its local 6 (step 10) and the
read of the worker (step 14). The first compatible step is the derivation of the observation
(step 11), before the store (O8) and before the release (O3): the `Observe` capability left to
context 2 is compatible with the read. No `hb` from it to the read. -/
theorem posted_negative : Negative postedX 10 14 11 (wr 6) (rd 6) :=
  negative_of (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (.inl trivial) (.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- **The delegate, at event level** (C44–C46; C8): on the fifteen requests, the write of the
delegate (context 2, step 9) and the write of the creator through the root (step 14); the first
compatible step is the release by the delegate (step 10); the observed completion is that of the
task (context 1), and no `hb` goes from the release to the write. -/
theorem delegate15_negative : Negative delegate15 9 14 10 (wr 1) (wr 1) :=
  negative_of (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (.inl trivial) (.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-! ## The twins -/

/-- The twin of `retained`: the creator writes `H` through the authority 4 and releases it before
the composite; the new context reads `H`. -/
def retainedT : List (Nat × Req Nat) :=
  owner ++ [K 0 (.derive 3 [3] .modify), K 0 (.write 4 [3]), K 0 (.release 4),
    (0, .spawnVal [] [(none, 0)] [(1, 4)]), K 1 (.read 3 [3])]

/-- The twin of `leftover`: the composite of two sources with the owned root first, accepted with no
authority kept; the new context writes `H`. -/
def leftoverT : List (Nat × Req Nat) :=
  owner ++ [(0, .spawnVal [] [(none, 0), (none, 0)] [(3, 5), (1, 4)]), K 1 (.write 3 [3])]

/-- The twin of the delegate: the delegate terminates and the creator observes both completions
before its release and its write. -/
def delegate15T : List (Nat × Req Nat) :=
  lentByHandle ++ [K 1 (.derive 4 [1] .modify), (1, .spawn [5] []), K 2 (.write 5 [1]),
    K 2 (.release 5), (2, .term), (1, .term), (0, .join 1), (0, .join 2), K 0 (.release 3),
    K 0 (.write 1 [1])]

/-- **The twin of `retained`** (C44–C46, C32): the run is accepted; the pair of the write of the
creator (step 6) and the read (step 9) is in conflict and exclusive; its first compatible step is
the composite (step 8), whose event (`spawn`) is `hb`-before the read through `start`; every pair
in conflict of the run has its handoff ordered. -/
theorem retained_twin :
    (chk f0 retainedT).isSome = true ∧
    ConflictPair kFrames mutexLayout refOrders (σw retainedT) (labs retainedT) 6 9 (wr 3) (rd 3) ∧
    ExclusivePair kFrames (σw retainedT) (labs retainedT) 6 9 (wr 3) (rd 3) ∧
    FirstCompatible IncompatModify (σw retainedT) 6 0 3 .observe 8 ∧
    (∃ b d, (Kw retainedT).ev 8 = some b ∧ (Kw retainedT).ev 9 = some d ∧ (Gw retainedT).HB b d) ∧
    HandoffOrdered kFrames mutexLayout refOrders (σw retainedT) (labs retainedT) (Gw retainedT)
      (Kw retainedT) := by
  refine ⟨by decide +kernel,
    conflictPair_of (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (.inl trivial) (.inl rfl), by decide +kernel, by decide +kernel,
    hb_of_steps 15 17 (by decide +kernel) (by decide +kernel) [16] (by decide +kernel),
    handoffOrdered_of_list [(4, 9, wr 3, rd 3), (6, 9, wr 3, rd 3)] (by decide +kernel) ?_⟩
  intro q hq _ _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact pairHandoff_of 8 15 17 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [16] (by decide +kernel)
  · exact pairHandoff_of 8 15 17 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [16] (by decide +kernel)

/-- **The twin of `leftover`** (C44–C46, C32): the write of the creator before the composite (step 4)
and the write of the new context (step 6); the first compatible step is the composite (step 5). -/
theorem leftover_twin :
    (chk f0 leftoverT).isSome = true ∧
    ConflictPair kFrames mutexLayout refOrders (σw leftoverT) (labs leftoverT) 4 6 (wr 3) (wr 3) ∧
    ExclusivePair kFrames (σw leftoverT) (labs leftoverT) 4 6 (wr 3) (wr 3) ∧
    FirstCompatible IncompatModify (σw leftoverT) 4 0 3 .modify 5 ∧
    (∃ b d, (Kw leftoverT).ev 5 = some b ∧ (Kw leftoverT).ev 6 = some d ∧ (Gw leftoverT).HB b d) ∧
    HandoffOrdered kFrames mutexLayout refOrders (σw leftoverT) (labs leftoverT) (Gw leftoverT)
      (Kw leftoverT) := by
  refine ⟨by decide +kernel,
    conflictPair_of (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (.inl trivial) (.inl rfl), by decide +kernel, by decide +kernel,
    hb_of_steps 15 17 (by decide +kernel) (by decide +kernel) [16] (by decide +kernel),
    handoffOrdered_of_list [(4, 6, wr 3, wr 3)] (by decide +kernel) ?_⟩
  intro q hq _ _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  subst hq
  exact pairHandoff_of 5 15 17 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) [16] (by decide +kernel)

/-- **The twin of `gated`: `ungated`** (C44–C46, C32): the write of the creator (step 4) and the write
of the new context (step 7); the first compatible step is the composite (step 6). -/
theorem gated_twin :
    (chk f0 ungatedX).isSome = true ∧
    ConflictPair kFrames mutexLayout refOrders (σw ungatedX) (labs ungatedX) 4 7 (wr 3) (wr 3) ∧
    ExclusivePair kFrames (σw ungatedX) (labs ungatedX) 4 7 (wr 3) (wr 3) ∧
    FirstCompatible IncompatModify (σw ungatedX) 4 0 3 .modify 6 ∧
    (∃ b d, (Kw ungatedX).ev 6 = some b ∧ (Kw ungatedX).ev 7 = some d ∧ (Gw ungatedX).HB b d) ∧
    HandoffOrdered kFrames mutexLayout refOrders (σw ungatedX) (labs ungatedX) (Gw ungatedX)
      (Kw ungatedX) := by
  refine ⟨by decide +kernel,
    conflictPair_of (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (.inl trivial) (.inl rfl), by decide +kernel, by decide +kernel,
    hb_of_steps 13 15 (by decide +kernel) (by decide +kernel) [14] (by decide +kernel),
    handoffOrdered_of_list [(4, 7, wr 3, wr 3)] (by decide +kernel) ?_⟩
  intro q hq _ _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  subst hq
  exact pairHandoff_of 6 13 15 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) [14] (by decide +kernel)

/-- **The twin of the delegate** (C44–C46, C32, C8): the pair of the write of the delegate (step 9)
and the write of the creator (step 16); the first compatible step is the release by the delegate
(step 10), whose event is `hb`-before the write through `complete(2)` and `join(2)`; every pair in
conflict of the run has its handoff ordered. -/
theorem delegate15_twin :
    (chk f0 delegate15T).isSome = true ∧
    ConflictPair kFrames mutexLayout refOrders (σw delegate15T) (labs delegate15T) 9 16 (wr 1) (wr 1) ∧
    ExclusivePair kFrames (σw delegate15T) (labs delegate15T) 9 16 (wr 1) (wr 1) ∧
    FirstCompatible IncompatModify (σw delegate15T) 9 2 1 .modify 10 ∧
    (∃ b d, (Kw delegate15T).ev 10 = some b ∧ (Kw delegate15T).ev 16 = some d ∧
      (Gw delegate15T).HB b d) ∧
    HandoffOrdered kFrames mutexLayout refOrders (σw delegate15T) (labs delegate15T) (Gw delegate15T)
      (Kw delegate15T) := by
  refine ⟨by decide +kernel,
    conflictPair_of (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (.inl trivial) (.inl rfl), by decide +kernel, by decide +kernel,
    hb_of_steps 17 25 (by decide +kernel) (by decide +kernel) [19, 23] (by decide +kernel),
    handoffOrdered_of_list [(1, 6, wr 1, wr 1), (1, 9, wr 1, wr 1), (6, 9, wr 1, wr 1),
      (6, 16, wr 1, wr 1), (9, 16, wr 1, wr 1)] (by decide +kernel) ?_⟩
  intro q hq _ _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact pairHandoff_of 5 9 11 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [10] (by decide +kernel)
  · exact pairHandoff_of 5 9 16 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [10, 14, 15] (by decide +kernel)
  · exact pairHandoff_of 8 14 16 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [15] (by decide +kernel)
  · exact pairHandoff_of 8 14 25 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [21, 22] (by decide +kernel)
  · exact pairHandoff_of 10 17 25 (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) [19, 23] (by decide +kernel)

/-! ## The physical transfer of `ungated` and the domain of the projection -/

/-- **`ungated`: the physical transfer** (C5, C28, C47; C30, C43–C46): the composite (step 6)
reads the leaf of `H` (event 10) and writes the new local (event 11), then emits its loss marker
(event 12) and `spawn` (event 13, the event of the step). 11e gives the composite no access, so no
pair in conflict of the base starts at step 6; the capability of the creator on the leaf of `H` is
compatible with the write of the new context at the end of step 6 itself (`r = i`). On the generated
graph the read conflicts with the write of the new context (event 15); the read is `po`-before the
loss marker, the construction write `po`-before `spawn`, and the loss marker and the read are
`hb`-before the write, through `start`. -/
theorem ungated_transfer :
    (chk f0 ungatedX).isSome = true ∧
    stepAcc kFrames mutexLayout refOrders (σw ungatedX) (labs ungatedX) 6 = [] ∧
    (∀ j x y, ¬ ConflictPair kFrames mutexLayout refOrders (σw ungatedX) (labs ungatedX) 6 j x y) ∧
    (Ew ungatedX)[10]? = some ⟨0, ⟨6, 1⟩, acc (lay 3) .read⟩ ∧
    (Ew ungatedX)[11]? = some ⟨0, ⟨6, 2⟩, acc (lay 4) .write⟩ ∧
    (Ew ungatedX)[12]? = some ⟨0, ⟨6, 3⟩, mk⟩ ∧
    (Ew ungatedX)[15]? = some ⟨1, ⟨7, 0⟩, acc (lay 3) .write⟩ ∧
    ((Kw ungatedX).ev 6).map Fin.val = some 13 ∧
    FirstCompatible IncompatModify (σw ungatedX) 6 0 3 .modify 6 ∧
    (Gw ungatedX).Conflict ⟨10, by decide +kernel⟩ ⟨15, by decide +kernel⟩ ∧
    (Gw ungatedX).po ⟨10, by decide +kernel⟩ ⟨12, by decide +kernel⟩ ∧
    (Gw ungatedX).po ⟨11, by decide +kernel⟩ ⟨13, by decide +kernel⟩ ∧
    (Gw ungatedX).HB ⟨12, by decide +kernel⟩ ⟨15, by decide +kernel⟩ ∧
    (Gw ungatedX).HB ⟨10, by decide +kernel⟩ ⟨15, by decide +kernel⟩ := by
  have h6 : stepAcc kFrames mutexLayout refOrders (σw ungatedX) (labs ungatedX) 6 = [] := by
    decide +kernel
  refine ⟨by decide +kernel, h6, fun j x y hp => ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨lay 3, lay 3, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨3, ⟨Nat.le_refl 3, by decide⟩, ⟨Nat.le_refl 3, by decide⟩⟩, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, hb_of_path [13, 14] _ _ (by decide +kernel),
    hb_of_path [13, 14] _ _ (by decide +kernel)⟩
  have := mem_stepAcc hp.left
  rw [h6] at this
  cases this

/-- Past the end of the trace the projection gives no event. -/
theorem proj_none {lay : Nat → Events.Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
    {att : Nat → List (Nat × Events.Range)} {i : Nat} (h : lbls.length ≤ i) :
    (proj lay σ lbls att).ev i = none := by
  cases he : (proj lay σ lbls att).ev i with
  | none => rfl
  | some e => obtain ⟨hi, -⟩ := ev_rep he; omega

/-- **Q4 holds on every generated graph** (C26): every step has an event. -/
theorem corrQ4_gen {ks : KShared} {L : MutexLayout} {R : CtlOrders} {lay : Nat → Events.Range}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {att : Nat → List (Nat × Events.Range)} :
    CorrQ4 ks L R σ lbls (proj lay σ lbls att) :=
  fun _ _ h => proj_total h.1

/-- **`StepOrders` holds on every generated graph, vacuously** (C37, C40): the realization has no
atomic event; the fragment represents no atomic access. -/
theorem stepOrders_gen {ks : KShared} {L : MutexLayout} {R : CtlOrders} {lay : Nat → Events.Range}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {att : Nat → List (Nat × Events.Range)} :
    StepOrders ks L R σ lbls (graph lay σ lbls att).toGraph (proj lay σ lbls att) :=
  fun _ e _ _ _ _ h => absurd h (not_atomic e)

/-- **Q1 fails on `ungated`** (C26, C29, C31): the read of the transfer (event 10) carries an access,
is the event of no step and is not an initial write, for every access data. The projection keeps one
event per step: the other accesses of a compound step are outside its domain. -/
theorem corrQ1_fails_on_ungated (D : AccessData (Gw ungatedX) (labs ungatedX) (Kw ungatedX)) :
    ¬ CorrQ1 (Gw ungatedX) (labs ungatedX) (Kw ungatedX) D := by
  intro h
  rcases h ⟨10, by decide +kernel⟩ (by decide +kernel) with ⟨i, hi, he⟩ | hw
  · have ho := ev_origin he
    have h10 : ((Ew ungatedX)[10]'(by decide +kernel)).origin = ⟨6, 1⟩ := by decide +kernel
    rw [h10] at ho
    simp only [Origin.mk.injEq] at ho
    obtain ⟨rfl, hp⟩ := ho
    revert hp
    decide +kernel
  · exact absurd (D.init_writes _ hw) (by decide +kernel)

end Ern.ControlFlow.B7.WitEvents
