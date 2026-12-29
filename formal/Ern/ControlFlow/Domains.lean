import Ern.ConcurrencyModel.EventFinitePast
import Ern.ControlFlow.Boot

/-!
# Independent execution domains (B1.8)

`specs/ERN_Control_Flow_Specification_v0.md`, B1.8 and P35–P37:

* a pre-execution (`Trace`) keeps the enriched history at the grain of the producing phases of the
  machine, finite or infinite; its cuts are the finite prefixes. A phase is one indivisible
  transition of the machine: the prefix of a partially realized phase is not represented here
  (`Obligations`);
* `PreExec₀` and `Exec₀` use the raw machine, `TypedPre` (the domain `D(P)`) the typed one, under the
  formation and entry contracts of B1.6; `ExecType` and `ExecVal` filter `Exec₀`;
* the correspondence between a producing history and an event graph, and `ContentJustified`, are the
  fields of `EventSide`, a parameter: its instance at the grain of the phases is owed by B7.23–B7.29
  and B8.3 (`Obligations`). The conditions on the graph are the inherited `EventConsistent` (S2 C34)
  and `FiniteCausalPast`.

The inclusions of the definitions, and the retention of every prefix with its pending requests,
whatever their class (`TypedPre.demand`, `PreExec₀.demand`), without any condition on a graph. No
generator mentions `VInv`, a future readiness, `ScopeClosed`, an absence of rejection, `VCoherent` or
S2 C51.

`PreExec₀.typed` takes a raw pre-execution to `D(P)` when all its observations are stored contents: neither an Atomic
observation, nor an ordinary read of an Atomic leaf, whose raw value may be outside its type.

Three facts are not consequences of these definitions and are not claimed: `ExecVal` inside
`ExecType` (value coverage), the transport of `ExecType` to `TypedPre` (P36, `H3-Cover`), and any
identification of the two machines beyond the stored contents.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Pre-executions and their cuts -/

/-- A pre-execution with its enriched control (B1.8): a finite history with its last state, or an infinite
one. An element of the history is one producing phase of the machine. -/
inductive Trace (Θ : Contracts) (X : Type) where
  | fin (h : List (Config (Ctl Θ X) × Act Θ X)) (s : RunState (Ctl Θ X))
  | inf (σ : Nat → Config (Ctl Θ X)) (a : Nat → Act Θ X)

namespace Trace

/-- The finite prefixes of a pre-execution, the whole of a finite one included, with the state that each
reaches (B1.8: all relevant prefixes; B1.2: a finite cut). -/
def Cut : Trace Θ X → List (Config (Ctl Θ X) × Act Θ X) → RunState (Ctl Θ X) → Prop
  | .fin h s, h', s' => (h' = h ∧ s' = s) ∨ ∃ σ a rest, h = h' ++ (σ, a) :: rest ∧ s' = .running σ
  | .inf σ a, h', s' => ∃ n, h' = Sem.cutHistory σ a n ∧ s' = .running (σ n)

/-- An element of the history. -/
def Has : Trace Θ X → Config (Ctl Θ X) × Act Θ X → Prop
  | .fin h _, p => p ∈ h
  | .inf σ a, p => ∃ n, p = (σ n, a n)

/-- The public authority history of the finite cut `h` (B1.1.8–9): the inherited projection. -/
def pub (h : List (Config (Ctl Θ X) × Act Θ X)) : List Label := publicHistory (h.map Prod.snd)

/-- A pre-execution exposes, at one of its cuts, a pending request of context `c` of class `k` (B1.2, B1.8).
A class `reject` is a `PendingReject`; it needs no transition to be exposed. -/
def Demand (P : Program Θ X) (E : Ext Θ X) (t : Trace Θ X) (c : Nat) (k : OpClass) : Prop :=
  ∃ h σ, t.Cut h (.running σ) ∧ Pending P E σ c k

end Trace

/-- The pre-executions of the machine `m` from `σ₀` (B1.8). -/
def Progress (P : Program Θ X) (E : Ext Θ X) (m : Mach) (σ₀ : Config (Ctl Θ X)) : Trace Θ X → Prop
  | .fin h s => Run (Step P E m) (.running σ₀) h s
  | .inf σ a => σ 0 = σ₀ ∧ (sem P E m).Diverges σ a

/-- Every finite prefix of a pre-execution is a pre-execution (B1.8). -/
theorem Progress.cut {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ₀ : Config (Ctl Θ X)}
    {t : Trace Θ X} (ht : Progress P E m σ₀ t) {h : List (Config (Ctl Θ X) × Act Θ X)}
    {s : RunState (Ctl Θ X)} (hc : t.Cut h s) : Progress P E m σ₀ (.fin h s) := by
  cases t with
  | fin h' s' =>
    rcases hc with ⟨rfl, rfl⟩ | ⟨σ, a, rest, rfl, rfl⟩
    · exact ht
    · obtain ⟨s₂, h₁, h₂⟩ := Run.split ht
      cases h₂; exact h₁
  | inf σ a =>
    obtain ⟨n, rfl, rfl⟩ := hc
    obtain ⟨rfl, hd⟩ := ht
    exact hd.cut n

/-- `TypedObs(t)` (B1.8): each observation belongs to the structural domain of the typed machine for its
request, in the state where it was made. -/
def TypedObs (E : Ext Θ X) (t : Trace Θ X) : Prop :=
  ∀ σ c r o lbls new, t.Has (σ, .op c r o lbls new) → (reqIface E).Adm .typed c r σ.st o

/-- Each element of a finite history is a transition of the machine. -/
theorem Run.step_of {κ α : Type} {S : Config κ → α → RunState κ → Prop}
    {s s' : RunState κ} {h : List (Config κ × α)} (hr : Run S s h s') {σ : Config κ} {a : α}
    (hm : (σ, a) ∈ h) : ∃ s₁, S σ a s₁ := by
  induction hr with
  | nil => cases hm
  | cons hs _ ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact ⟨_, hs⟩
    · exact ih hm

/-- The typed progress makes typed observations only (B1.8). The converse, from typed observations of the
raw machine to the typed one, is the transport of P36 and is not claimed. -/
theorem Progress.typedObs {P : Program Θ X} {E : Ext Θ X} {σ₀ : Config (Ctl Θ X)} {t : Trace Θ X}
    (ht : Progress P E .typed σ₀ t) : TypedObs E t := by
  intro σ c r o lbls new hh
  obtain ⟨s, hs⟩ : ∃ s, Step P E .typed σ (.op c r o lbls new) s := by
    cases t with
    | fin h s => exact Run.step_of ht hh
    | inf τ a =>
      obtain ⟨n, hn⟩ := hh
      obtain ⟨rfl, h₂⟩ := Prod.mk.injEq .. ▸ hn
      exact ⟨_, h₂ ▸ ht.2 n⟩
  cases hs with
  | op _ _ ho _ => exact ho

/-! ## The five domains (B1.8) -/

/-- `PreExec_0(P)` (B1.8): the raw progress of the program, with structural observations and every prefix.
It requires no graph, no typed observation, no formation and no property of the pending requests. -/
def PreExec₀ (P : Program Θ X) (E : Ext Θ X) (t : Trace Θ X) : Prop := Progress P E .raw P.init t

/-- `D(P)` (B1.8): the pre-executions of the typed machine under the formation and entry contracts of B1.6
(`InitContract`). It requires no graph and no property of the pending requests. -/
def TypedPre (P : Program Θ X) (E : Ext Θ X) (t : Trace Θ X) : Prop :=
  InitContract P ∧ Progress P E .typed P.init t

/-- The event side of B1.8, a parameter: the units, values and storage identities of the graphs, the
correspondence data `ρ` for a type of events, the relation `Corresponds(t, G, ρ)` at the grain of the
producing phases (B7.23–B7.29, B8.3), and `ContentJustified(t, G, ρ)` (P35). -/
structure EventSide (Θ : Contracts) (X : Type) where
  U : Type
  V : Type
  S : Type
  Data : Type → Type
  Corresponds : {Ev : Type} → Trace Θ X → Events.Graph Ev Nat U V S → Data Ev → Prop
  ContentJustified : {Ev : Type} → Trace Θ X → Events.Graph Ev Nat U V S → Data Ev → Prop

/-- A triple `(t, G, ρ)` (B1.8). -/
structure Exec (C : EventSide Θ X) where
  t : Trace Θ X
  Ev : Type
  G : Events.Graph Ev Nat C.U C.V C.S
  ρ : C.Data Ev

/-- `Exec_0(P)` (B1.8): the raw pre-executions with a corresponding, consistent graph whose causal past is
finite. -/
structure Exec₀ (P : Program Θ X) (E : Ext Θ X) (C : EventSide Θ X) (e : Exec C) : Prop where
  pre : PreExec₀ P E e.t
  corr : C.Corresponds e.t e.G e.ρ
  consistent : e.G.EventConsistent
  past : e.G.FiniteCausalPast

/-- `Exec_type(P)` (B1.8). It has no condition on the source of a value. -/
def ExecType (P : Program Θ X) (E : Ext Θ X) (C : EventSide Θ X) (e : Exec C) : Prop :=
  Exec₀ P E C e ∧ TypedObs E e.t

/-- `Exec_val(P)` (B1.8). It has no condition on the type of an observation: that a justified observation
is typed is to be proved (P36). -/
def ExecVal (P : Program Θ X) (E : Ext Θ X) (C : EventSide Θ X) (e : Exec C) : Prop :=
  Exec₀ P E C e ∧ C.ContentJustified e.t e.G e.ρ

/-! ## Inclusions and retention -/

section
variable {P : Program Θ X} {E : Ext Θ X} {C : EventSide Θ X}

/-- B1.8: `Exec_type(P) ⊆ Exec_0(P)`. -/
theorem execType_exec₀ {e : Exec C} (h : ExecType P E C e) : Exec₀ P E C e := h.1

/-- B1.8: `Exec_val(P) ⊆ Exec_0(P)`. -/
theorem execVal_exec₀ {e : Exec C} (h : ExecVal P E C e) : Exec₀ P E C e := h.1

/-- B1.8: the first component of a triple of `Exec_0(P)` is in `PreExec_0(P)`. -/
theorem exec₀_preExec₀ {e : Exec C} (h : Exec₀ P E C e) : PreExec₀ P E e.t := h.pre

/-- B1.8: `PreExec_0(P)` retains every finite prefix of its elements. -/
theorem PreExec₀.cut {t : Trace Θ X} (ht : PreExec₀ P E t) {h : List (Config (Ctl Θ X) × Act Θ X)}
    {s : RunState (Ctl Θ X)} (hc : t.Cut h s) : PreExec₀ P E (.fin h s) := Progress.cut ht hc

/-- B1.8: `D(P)` retains every finite prefix of its elements. -/
theorem TypedPre.cut {t : Trace Θ X} (ht : TypedPre P E t) {h : List (Config (Ctl Θ X) × Act Θ X)}
    {s : RunState (Ctl Θ X)} (hc : t.Cut h s) : TypedPre P E (.fin h s) := ⟨ht.1, ht.2.cut hc⟩

/-- B1.8: a request pending at a cut, of any class, is exposed by a prefix of the raw domain that
ends with it: a wait, an illegal request, or an operation not yet taken. The prefix keeps its local
obligation, and no graph is involved. -/
theorem PreExec₀.demand {t : Trace Θ X} (ht : PreExec₀ P E t) {c : Nat} {k : OpClass}
    (hd : t.Demand P E c k) : ∃ h σ, t.Cut h (.running σ) ∧ PreExec₀ P E (.fin h (.running σ)) ∧
      Pending P E σ c k :=
  let ⟨h, σ, hc, hp⟩ := hd
  ⟨h, σ, hc, ht.cut hc, hp⟩

/-- B1.8: the same for `D(P)`. -/
theorem TypedPre.demand {t : Trace Θ X} (ht : TypedPre P E t) {c : Nat} {k : OpClass}
    (hd : t.Demand P E c k) : ∃ h σ, t.Cut h (.running σ) ∧ TypedPre P E (.fin h (.running σ)) ∧
      Pending P E σ c k :=
  let ⟨h, σ, hc, hp⟩ := hd
  ⟨h, σ, hc, ht.cut hc, hp⟩

/-- B1.8: a pre-execution without a corresponding graph is the projection of no triple of
`Exec_0(P)`. `PreExec_0(P)` and `D(P)` have no such condition: they keep it when it is theirs. -/
theorem no_graph {t : Trace Θ X}
    (hg : ∀ (Ev : Type) (G : Events.Graph Ev Nat C.U C.V C.S) (ρ : C.Data Ev),
      ¬ C.Corresponds t G ρ) (e : Exec C) (he : Exec₀ P E C e) : e.t ≠ t :=
  fun h => hg e.Ev e.G e.ρ (h ▸ he.corr)

/-! ## From the raw machine to the typed one, on stored contents (B1.4.6–8, B1.8) -/

/-- A transition is one of the other machine as soon as its observation is in the domain of that machine. -/
theorem Step.of_adm {m m' : Mach} {σ : Config (Ctl Θ X)} {a : Act Θ X} {s : RunState (Ctl Θ X)} (h : Step P E m σ a s)
    (ho : ∀ c r o lbls new, a = .op c r o lbls new → (reqIface E).Adm m' c r σ.st o) : Step P E m' σ a s := by
  cases h with
  | tau h₁ h₂ => exact .tau h₁ h₂
  | op h₁ h₂ _ h₃ => exact .op h₁ h₂ (ho _ _ _ _ _ rfl) h₃
  | failed h₁ h₂ h₃ => exact .failed h₁ h₂ h₃
  | complete h₁ h₂ => exact .complete h₁ h₂
  | trap h₁ h₂ h₃ => exact .trap h₁ h₂ h₃
  | exhausted h₁ h₂ h₃ => exact .exhausted h₁ h₂ h₃

/-- A pre-execution of one machine whose transitions are all transitions of the other one. -/
theorem Progress.of_step {m m' : Mach} {σ₀ : Config (Ctl Θ X)} {t : Trace Θ X} (ht : Progress P E m σ₀ t)
    (h : ∀ σ a s, t.Has (σ, a) → Step P E m σ a s → Step P E m' σ a s) : Progress P E m' σ₀ t := by
  cases t with
  | fin l s =>
    have key : ∀ {s₀ s l}, Run (Step P E m) s₀ l s → (∀ σ a s', (σ, a) ∈ l → Step P E m σ a s' → Step P E m' σ a s') →
        Run (Step P E m') s₀ l s := by
      intro s₀ s l hr
      induction hr with
      | nil => exact fun _ => .nil _
      | cons hs _ ih => exact fun h => .cons (h _ _ _ (.head _) hs) (ih fun σ a s' hm => h σ a s' (.tail _ hm))
    exact key ht h
  | inf σ a => exact ⟨ht.1, fun n => h _ _ _ ⟨n, rfl⟩ (ht.2 n)⟩

/-- The request observes stored contents only: it is not an Atomic observation, and it reads no leaf of another class
(B1.4.6–8). An ordinary read of an Atomic leaf, alone or with ordinary ones, is excluded: its value is free. -/
def Demand.Stored (st : Shared) : Demand Θ → Prop
  | .readV _ p | .follow _ p _ => ∀ l ∈ region st.S p, Ordinary Θ l
  | .observe _ _ _ | .rmw _ _ _ _ _ | .cas _ _ _ _ _ _ _ => False
  | _ => True

/-- On stored contents, the two machines have the same admissible observations (B1.8). -/
theorem Adm.stored {m m' : Mach} {d : Demand Θ} {st : Shared} {o : Obs} (hd : d.Stored st) (h : Adm m d st o) :
    Adm m' d st o := by
  cases d with
  | readV a p | follow a p s =>
    cases o with
    | content vs => exact ⟨h.1, fun l hl => ⟨(h.2 l hl).1, fun hn => absurd (hd l hl) hn⟩⟩
    | _ => exact ⟨h.1, trivial⟩
  | observe | rmw | cas => exact hd.elim
  | _ => exact ⟨h.1, trivial⟩

/-- **From `PreExec_0(P)` to `D(P)`** (B1.8), for a program without extension whose observations are all stored contents.
Prefixes, pending requests and infinite pre-executions are kept as they are: the pre-execution is the same. -/
theorem PreExec₀.typed {t : Trace Θ Empty} {P : Program Θ Empty} (hP : InitContract P) (ht : PreExec₀ P (.empty Θ) t)
    (hs : ∀ σ c d o lbls new, t.Has (σ, .op c (.core d) o lbls new) → d.Stored σ.st) : TypedPre P (.empty Θ) t :=
  ⟨hP, ht.of_step fun σ a s hm h => h.of_adm fun c r o lbls new e => by
    subst e
    cases r with
    | core d => cases h with | op _ _ ho _ => exact Adm.stored (hs _ _ _ _ _ _ hm) ho
    | ext x => exact x.elim⟩

/-- The same when every leaf is ordinary (B1.1.5): no Atomic observation is then legal (S2 C35, C37, C39). -/
theorem PreExec₀.typed_of_ordinary {t : Trace Θ Empty} {P : Program Θ Empty} (hP : InitContract P) (ho : ∀ l, Ordinary Θ l)
    (ht : PreExec₀ P (.empty Θ) t) : TypedPre P (.empty Θ) t := by
  refine ht.typed hP fun σ c d o lbls new hm => ?_
  obtain ⟨s, hs⟩ : ∃ s, Step P (.empty Θ) .raw σ (.op c (.core d) o lbls new) s := by
    cases t with
    | fin h s => exact Run.step_of ht hm
    | inf τ a =>
      obtain ⟨n, hn⟩ := hm
      obtain ⟨rfl, h₂⟩ := Prod.mk.injEq .. ▸ hn
      exact ⟨_, h₂ ▸ ht.2 n⟩
  obtain ⟨hk⟩ : Nonempty (KPre c d σ.st) := by
    cases hs with
    | op _ _ _ h => obtain ⟨_, h, -⟩ := h; exact ⟨(kout_ok h.1 h.2.2.1).1⟩
  have none_atomic : ∀ {l sz al}, Θ.ks.SharedDiscipline l ≠ some (.atomic sz al) := fun {l _ _} e =>
    (ho l).1 (by simp [AtomicLeaf, e, Discipline.cls])
  have unread : ∀ {a p : Nat} {ord : MemOrder}, OptP (unitOf (region σ.st.S p))
      (fun l => ReadSharedPre Θ.ks σ.st.S c a l ord) False → False := by
    intro a p ord h
    cases hu : unitOf (region σ.st.S p) with
    | none => rw [hu] at h; exact h
    | some l => rw [hu] at h; obtain ⟨_, _, e⟩ := ReadSharedPre.atomic h; exact none_atomic e
  cases d with
  | readV a p | follow a p s => exact fun l _ => ho l
  | observe => exact unread hk
  | cas => exact unread hk.2
  | rmw => obtain ⟨_, _, _, _, e, _⟩ := (hk 0).discipline; exact none_atomic e
  | _ => trivial

end

end Ern.ControlFlow
