import Ern.ConcurrencyModel.WitnessExec
import Ern.ConcurrencyModel.WitnessHandoff
import Ern.ConcurrencyModel.WitnessSafeExec
import Ern.ControlFlow.Domains
import Ern.Corpus.ControlFlowJudgment

/-!
# Control flow corpus: the execution domains and the case B-07 (test module)

Witnesses for the domains (`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.8), on executions from the initial
configuration of a program:

* `b07`: the case B-07 (C.1) on its two branches. On the branch that does not initialize `b`, a legal
  observation C8 waits for a live child, the child really ends, the observation succeeds, and the
  read O9 of `b` is illegal. The raw prefixes (`b07_raw`) and the typed ones (`b07_typed`) are
  exhibited separately. `b07_initialized` initializes `b` before the read, on each branch;
* `b07_exec`: the same prefix, with its illegal request, in `Exec_0` and `Exec_type` for the inherited
  correspondence of fragment F and a graph with the lifecycle events of the child;
* `peek_raw`: a prefix without graph extension, kept by `PreExec_0`, and an observation that the raw
  machine admits and the typed one does not;
* `glance_raw`: the same with an ordinary read of the Atomic leaf.

The verdict of acceptance on B-07 is not examined here. This is a test module: no model module imports
it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable {at4 : List Nat} {X : Type} [A : Adapter at4 X]

/-- The finite pre-execution of a schedule from the initial configuration. -/
def preOf (P : Program (wΘ at4) X) (ts : List (Nat × Obs)) : Trace (wΘ at4) X :=
  .fin (trace P P.init ts) (.running (after P P.init ts))

theorem preOf_progress {P : Program (wΘ at4) X} {m : Mach} {ts : List (Nat × Obs)}
    (h : Runs P m P.init ts) : Progress P A.ext m P.init (preOf P ts) := runs_run h

end

/-! ## B-07 -/

/-- An entry with a scalar test (name 2). One alternative initializes `b`, the leaf 1. The other observes
the end of the child, then evaluates `late`. The read of `b` follows the join point. -/
def b07Of (k : Nat) (late : Plan Θ₂ WX) : Program Θ₂ WX := closed k
  (.seq (.op (.ext .spawn []) (some 3) .skip .skip)
    (.seq (.cond (.var 2) (.op (.write (.var 1) (.lit (.data [4]))) none .skip .skip)
        (.seq (.op (.join (.var 3)) none .skip .skip) late))
      (.op (.readV (.var 1)) (some 4) .skip .skip)))

/-- B-07 (C.1): nothing initializes `b` on the alternative of the observation. -/
def b07 (k : Nat) : Program Θ₂ WX := b07Of k .skip
/-- The contrast of B-07: `b` is initialized after the success of C8 and before the join point. -/
def b07Init (k : Nat) : Program Θ₂ WX := b07Of k (.op (.write (.var 1) (.lit (.data [4]))) none .skip .skip)

/-- The schedule of context 0 up to its next operations, whose observations are `os`. -/
def drive (P : Program Θ₂ WX) (ts : List (Nat × Obs)) (os : List Obs) : List (Nat × Obs) :=
  ts ++ solo P 0 40 (from₀ P ts) os

/-- The boot, the creation and the local steps up to the observation C8. -/
def b07Wait (P : Program Θ₂ WX) : List (Nat × Obs) := drive P [] [.none, .none, .none, .none]
/-- The same, then the real end of the child (C7). -/
def b07Ended (P : Program Θ₂ WX) : List (Nat × Obs) := b07Wait P ++ [(1, .none)]
/-- The same, then the success of C8 and the local steps up to the next operation. -/
def b07Joined (P : Program Θ₂ WX) : List (Nat × Obs) := drive P (b07Ended P) [.none]

/-- The four points of B-07 without initialization, for the machine `m`: the wait on a live child, legal;
the same request after the real end of the child, enabled; the success of C8, recorded in the
public history; and the read O9 of `b`, illegal because the leaf is `Uninit`, every other condition
of O9 being satisfied. The last request
needs no observation to be exposed, and context 0 has no transition from it. -/
def B07Points (m : Mach) (P : Program Θ₂ WX) : Prop :=
  Progress P wExt m P.init (preOf P (b07Wait P)) ∧ (from₀ P (b07Wait P)).st.S.Live 1 ∧
    Pending P wExt (from₀ P (b07Wait P)) 0 .waiting ∧
  Progress P wExt m P.init (preOf P (b07Ended P)) ∧
    lifeOf (from₀ P (b07Ended P)).st.S 1 = some .done ∧ Pending P wExt (from₀ P (b07Ended P)) 0 .ok ∧
  Progress P wExt m P.init (preOf P (b07Joined P)) ∧
    Trace.pub (trace P P.init (b07Joined P)) = [.kernel 0 (.derive 0 [0] .modify),
      .kernel 0 (.derive 1 [1] .modify), .kernel 0 (.enter [2, 3] []), .spawn 0 [] [(none, 0)],
      .terminate 1, .join 0 1] ∧
    ((from₀ P (b07Joined P)).Q 0).bind (request P) = some (.core (.readV 3 1)) ∧
    OnlyInitFails (Θ := Θ₂) 0 3 1 (from₀ P (b07Joined P)).st ∧
    Pending P wExt (from₀ P (b07Joined P)) 0 .reject ∧
    ∀ a s, Step P wExt m (from₀ P (b07Joined P)) a s → a.ctx ≠ 0

theorem b07_points (m : Mach) (hr : Runs (b07 0) m (b07 0).init (b07Joined (b07 0)))
    (hw : Runs (b07 0) m (b07 0).init (b07Wait (b07 0)))
    (he : Runs (b07 0) m (b07 0).init (b07Ended (b07 0))) : B07Points m (b07 0) := by
  have hu : OnlyInitFails (Θ := Θ₂) 0 3 1 (from₀ (b07 0) (b07Joined (b07 0))).st :=
    onlyInit_of_check rfl (by decide)
  have hrej : Pending (b07 0) wExt (from₀ (b07 0) (b07Joined (b07 0))) 0 .reject :=
    ⟨_, .core (.readV 3 1), rfl, rfl, hu.illegal⟩
  refine ⟨preOf_progress hw, by decide, ⟨_, .core (.join 1), rfl, rfl, legal_of_check rfl (by decide), ?_⟩,
    preOf_progress he, by decide, ⟨_, .core (.join 1), rfl, rfl, legal_of_check rfl (by decide), ?_⟩,
    preOf_progress hr, rfl, rfl, hu, hrej, fun a s h =>
      pending_no_step (wExt_lawful m) (.inl hrej) h⟩
  · show ¬ Enabled (.join 1 : Demand Θ₂) (from₀ (b07 0) (b07Wait (b07 0))).st; decide
  · exact ⟨(by decide : Enabled (.join 1 : Demand Θ₂) (from₀ (b07 0) (b07Ended (b07 0))).st), id⟩

/-- B-07 in `PreExec_0`: the prefixes of the raw machine. -/
theorem b07_raw : B07Points .raw (b07 0) ∧ PreExec₀ (b07 0) wExt (preOf (b07 0) (b07Joined (b07 0))) ∧
    (preOf (b07 0) (b07Joined (b07 0))).Demand (b07 0) wExt 0 .reject := by
  have h := b07_points .raw (by decide) (by decide) (by decide)
  exact ⟨h, h.2.2.2.2.2.2.1, _, _, .inl ⟨rfl, rfl⟩, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- B-07 in `D(P)`: the prefixes of the typed machine, under the formation and entry contracts. -/
theorem b07_typed : B07Points .typed (b07 0) ∧
    TypedPre (b07 0) wExt (preOf (b07 0) (b07Joined (b07 0))) ∧
    (preOf (b07 0) (b07Joined (b07 0))).Demand (b07 0) wExt 0 .reject := by
  have h := b07_points .typed (by decide) (by decide) (by decide)
  exact ⟨h, ⟨closed_init _ _, h.2.2.2.2.2.2.1⟩, _, _, .inl ⟨rfl, rfl⟩, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The rest of an execution of `b07Of`: the read of `b`, the epilogue and the record of completion. -/
def rest : List Obs := [.content [4], .none, .none]

/-- B-07, contrasts: with `b` initialized before the read, on the alternative that writes it, or
after the success of C8 on the other one, the same read O9 is legal, observes the written content,
and the program reaches its normal end. Both machines have these executions. -/
theorem b07_initialized : ∀ m : Mach,
    (Runs (b07 1) m (b07 1).init (drive (b07 1) [] ([.none, .none, .none, .none, .none] ++ rest)) ∧
      ((from₀ (b07 1) (drive (b07 1) [] ([.none, .none, .none, .none, .none] ++ rest))).Q 0).map
        (fun q => (q.phase, q.env 4)) = some (.completed, some (.data [4]))) ∧
    (Runs (b07Init 0) m (b07Init 0).init (drive (b07Init 0) (b07Ended (b07Init 0)) ([.none, .none] ++ rest)) ∧
      ((from₀ (b07Init 0) (drive (b07Init 0) (b07Ended (b07Init 0)) ([.none, .none] ++ rest))).Q 0).map
        (fun q => (q.phase, q.env 4)) = some (.completed, some (.data [4]))) ∧
    Pending (b07Init 0) wExt (from₀ (b07Init 0) (drive (b07Init 0) (b07Ended (b07Init 0)) [.none, .none])) 0 .ok := by
  intro m
  refine ⟨⟨by cases m <;> decide, rfl⟩, ⟨by cases m <;> decide, rfl⟩,
    ⟨_, .core (.readV 3 1), rfl, rfl, legal_of_check rfl (by decide), trivial, id⟩⟩

/-! ## `Exec_0` with a graph -/

/-- The kernel state before each inherited label of a finite history, then the last one. The extension of
these witnesses projects each transition to one label at most. -/
def kernStates {Θ : Contracts} {X : Type} (h : List (Config (Ctl Θ X) × Act Θ X))
    (σ : Config (Ctl Θ X)) : List (SC × SyncReg × ArenaReg) :=
  h.flatMap (fun p => p.2.labels.map fun _ => p.1.st.kern) ++ [σ.st.kern]

/-- An instance of the event side, for the tests only: finite histories that end in a running state, with
the inherited correspondence of fragment F (S2 C26–C28, C32) on the public history. It is partial and at
the grain of the inherited steps: it is not the correspondence of B7.23–B7.29. `src` adds a
condition on the history, the graph and the correspondence. No value is justified here. -/
def fragF {Θ : Contracts} {X : Type}
    (src : {Ev : Type} → List Label → Events.Graph Ev Nat Nat Nat Unit → StepEvents Ev → Prop) :
    EventSide Θ X where
  U := Nat
  V := Nat
  S := Unit
  Data := StepEvents
  Corresponds t G K := ∃ h σ, t = .fin h (.running σ) ∧
    Corresponds G (fun i => (kernStates h σ).getD i σ.st.kern) (Trace.pub h) K ∧ src (Trace.pub h) G K
  ContentJustified _ _ _ := False

/-- The graph of B-07 without initialization: the events of the six inherited steps and the markers
`start(1)` and `complete(1)`. The illegal read has no event. -/
def b07G : Events.ListGraph 8 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => pureEv 0 0 | 1 => pureEv 0 1 | 2 => pureEv 0 2 | 3 => lifeEv 0 3 0 (.spawn 1)
    | 4 => lifeEv 1 3 1 (.start 1) | 5 => pureEv 1 4 | 6 => lifeEv 1 4 1 (.complete 1)
    | _ => lifeEv 0 5 0 (.join 1)
  uRange _ := ⟨0, 0⟩
  rf := []
  mo := []

/-- The correspondence of `b07G`. -/
def b07K : StepEvents (Fin 8) := listK [0, 1, 2, 3, 5, 7] [(1, 4)] [(1, 6)]

/-- Non-vacuity of `Exec_0` and `Exec_type`: the B-07 prefix whose last request is illegal belongs
to both, for the inherited correspondence and a consistent graph in which the end of the child
happens before the observation (`sw` from `complete(1)` to `join(1)`). Neither domain removes the
prefix for its pending request. -/
theorem b07_exec : ∃ e : Exec (fragF (Θ := Θ₂) (X := WX) fun _ _ _ => True),
    ExecType (b07 0) wExt _ e ∧ e.t = preOf (b07 0) (b07Joined (b07 0)) ∧
    e.t.Demand (b07 0) wExt 0 .reject ∧ b07G.toGraph.SW 6 7 := by
  refine ⟨⟨preOf (b07 0) (b07Joined (b07 0)), Fin 8, b07G.toGraph, b07K⟩,
    ⟨⟨b07_raw.2.1, ⟨_, _, rfl, ?_, trivial⟩,
      (by decide +kernel : b07G.toGraph.EventConsistent), finitePast_fin _⟩, ?_⟩, rfl,
    b07_raw.2.2, by decide +kernel⟩
  · exact corresponds_of_check _ _ _ [(3, 1)] _ _ _ (by decide +kernel) (by decide) (by decide +kernel)
  · exact b07_typed.2.1.2.typedObs

/-! ## A prefix without graph, and the two machines -/

/-- An entry that observes the Atomic static leaf of `full`, which no transition writes. -/
def peek : Program Θ₃ WX := { full with entry := op₀ (.observe (.var 1) .acquire) (some 4) }

/-- The boot and an observation of the value `v`. -/
def peekAt (v : Nat) : List (Nat × Obs) := silent [0, 0, 0] ++ [(0, .val v)]

/-- A condition on the sources of the Atomic observations: each is the event of a step, and it reads from
the event of a step that writes the leaf (S2 C31). -/
def Sourced {Ev : Type} (lbls : List Label) (G : Events.Graph Ev Nat Nat Nat Unit) (K : StepEvents Ev) :
    Prop :=
  ∀ i c a l ord v, lbls[i]? = some (.readShared c a l ord v) → ∃ e w j c' a' ls ord' k,
    K.ev i = some e ∧ G.rf w e ∧ K.ev j = some w ∧ lbls[j]? = some (.writeShared c' a' ls ord' k) ∧ l ∈ ls

/-- B1.8: the raw machine observes 200 on a leaf that nothing wrote. The prefix is in
`PreExec_0`; it has no graph with a source for its observation, so it is the projection of no triple
of `Exec_0` for this event side, and the domain keeps it. The observation is not typed: no
pre-execution of the typed machine has this last transition. The value 6 is typed and has no source
either: the prefix is then in `D(P)`, whatever the graphs. The two machines are not identified. -/
theorem peek_raw :
    PreExec₀ peek wExt (preOf peek (peekAt 200)) ∧
    (∀ e, Exec₀ peek wExt (fragF fun {_} => Sourced) e → e.t ≠ preOf peek (peekAt 200)) ∧
    ¬ TypedObs wExt (preOf peek (peekAt 200)) ∧ ¬ TypedPre peek wExt (preOf peek (peekAt 200)) ∧
    TypedPre peek wExt (preOf peek (peekAt 6)) ∧
    (∀ e, Exec₀ peek wExt (fragF fun {_} => Sourced) e → e.t ≠ preOf peek (peekAt 6)) := by
  have nog : ∀ v, Trace.pub (trace peek peek.init (peekAt v)) = [.kernel 0 (.derive 0 [0] .modify),
      .kernel 0 (.derive 1 [1] .modify), .kernel 0 (.enter [2, 3] [(none, 0)]),
      .readShared 0 3 1 .acquire v] → ∀ e, Exec₀ peek wExt (fragF fun {_} => Sourced) e →
        e.t ≠ preOf peek (peekAt v) := by
    intro v hv
    refine no_graph fun Ev G K => ?_
    rintro ⟨h, σ, ht, -, hs⟩
    cases ht
    rw [hv] at hs
    obtain ⟨_, _, j, _, _, _, _, _, -, -, -, hw, -⟩ := hs 3 _ _ _ _ _ rfl
    match j with
    | 0 | 1 | 2 | 3 => cases hw
    | n + 4 => cases hw
  have hm : (after peek peek.init (silent [0, 0, 0]), Act.op 0 (.core (.observe 3 1 .acquire)) (.val 200)
      [.readShared 0 3 1 .acquire 200] none) ∈ trace peek peek.init (peekAt 200) :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have hnt : ¬ TypedObs wExt (preOf peek (peekAt 200)) := fun h =>
    absurd ((h _ _ _ _ _ _ hm).2 1 (by decide)) (by decide : ¬ 200 < 100)
  refine ⟨preOf_progress (m := .raw) (by decide), nog 200 rfl, hnt, fun h => hnt h.2.typedObs,
    ⟨⟨full_init.disjoint, full_init.statics, full_init.sources, full_init.valid, full_init.observed, full_init.typed, full_init.holders⟩,
      preOf_progress (m := .typed) (by decide)⟩, nog 6 rfl⟩

/-- An entry that reads the Atomic static leaf of `full` by an ordinary read. -/
def glance : Program Θ₃ WX := { full with entry := op₀ (.readV (.var 1)) (some 4) }

/-- The configuration after the boot, and the ordinary read. -/
def glance₀ : Config (Ctl Θ₃ WX) := after glance glance.init (silent [0, 0, 0])
abbrev glanced : Demand Θ₃ := .readV 3 1

/-- The boot, then this read with the value `v`. -/
def glanceAt (v : Nat) : Trace Θ₃ WX :=
  .fin (trace glance glance.init (silent [0, 0, 0]) ++ [(glance₀, .op 0 (.core glanced) (.content [v])
    (labels glance₀.st 0 glanced (.content [v])) none)]) (.running (advance glance 0 (.content [v]) glance₀).2)

theorem glance_progress {m : Mach} {v : Nat} (hv : LeafDom Θ₃ m 1 v) : Progress glance wExt m glance.init (glanceAt v) := by
  have h₁ : Runs glance m glance.init (silent [0, 0, 0]) := by cases m <;> decide
  refine (runs_run h₁).append (.cons ?_ (.nil _))
  exact step_core (d := glanced) (q := ⟨.entry, glance.entryEnv, none, .run glance.entry, [], 0⟩) trivial rfl rfl
    (legal_of_checks rfl (by decide) (by decide)) trivial id
    ⟨(by decide : 1 = (region glance₀.st.S 1).length), fun l hl => by
      obtain rfl : l = 1 := by revert l; decide
      exact ⟨fun h => absurd h (by decide), fun _ w hw => by cases hw; exact hv⟩⟩

/-- B1.4.6–8, B1.8: an ordinary read of an Atomic leaf is legal under an exclusive right (S2 C42), and its raw observation may be
outside the type of the leaf. The raw prefix is then not in `D(P)`: a program without Atomic operation is not enough for
`PreExec₀.typed`, which excludes this read. -/
theorem glance_raw : PreExec₀ glance wExt (glanceAt 200) ∧ ¬ TypedPre glance wExt (glanceAt 200) ∧
    TypedPre glance wExt (glanceAt 6) := by
  refine ⟨glance_progress (m := .raw) trivial, fun h => ?_,
    ⟨full_init.disjoint, full_init.statics, full_init.sources, full_init.valid, full_init.observed, full_init.typed, full_init.holders⟩,
      glance_progress (m := .typed) (by decide : 6 < 100)⟩
  exact absurd (((h.2.typedObs _ _ _ _ _ _ (List.mem_append_right _ (.head _))).2 1 (by decide)).2 (by decide) 200 rfl)
    (by decide : ¬ 200 < 100)

end Ern.Corpus.ControlFlow
