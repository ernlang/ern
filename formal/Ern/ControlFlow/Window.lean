import Ern.ControlFlow.Eventful
import Ern.ControlFlow.Local

/-!
# What is stated of the composition (B1.5; B7.26–29; B8.3; B8.4; S2 C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5, B1.8, B7.23–29, B8.3 and B8.4. This module gives, before any proof, the meaning of each statement of the composition; it proves none of them.

* `Act.Image`, `Replay`: in a window of a recorded pre-execution, the images of some steps, and of these only, from the configuration that starts the window; `Displaced`: what is kept: the controls of the contexts whose steps are all there, those of the contexts that have none, the places and the contents;
* `SafePrefix`: the conditions of the inherited `SafeConcurrentTrace` on a finite part of the public steps, with the complete graph;
* `Aim`: the statements. Their premises are the acceptance, the fragment and the contracts of others. None is a legality, an absence of rejection, the safety of events, an independence of steps, or the justification of a value.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-! ## The replay of a part of a window (B1.5) -/

/-- **The image of a transition by a renaming** (B1.5): the same local step, or the same request with its identities renamed, with the same observation and the same new context. The labels are those of the request in its state. A global stop has none. -/
def Act.Image (φ : Relabel) : Act Θ Empty → Act Θ Empty → Prop
  | .tau c, .tau c' => c' = c
  | .op c (.core d) o _ new, .op c' r o' _ new' => c' = c ∧ r = .core (d.over φ) ∧ o' = o ∧ new' = new
  | .complete, .complete => True
  | _, _ => False

/-- **The images of the steps `K` of the window from the entry `i`, and of these only** (B1.5; B8.4), in their order, from the configuration before `i`: a step outside `K` is left out, and an entry of `K` without transition does nothing. A global stop is the transition of no configuration that goes on. -/
inductive Replay (P : Program Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (K : Nat → Prop) (φ : Relabel) (i : Nat) : Nat → Config (Ctl Θ Empty) → Prop
  | start : Replay P cfg acts K φ i i (cfg i)
  | skip {n : Nat} {σ : Config (Ctl Θ Empty)} (h : Replay P cfg acts K φ i n σ) (hk : K n → going acts n = none) : Replay P cfg acts K φ i (n + 1) σ
  | step {n : Nat} {σ σ' : Config (Ctl Θ Empty)} {a a' : Act Θ Empty} (h : Replay P cfg acts K φ i n σ) (hk : K n) (ha : going acts n = some a) (hi : a.Image φ a') (hs : Step P (Ext.empty Θ) .typed σ a' (.running σ')) : Replay P cfg acts K φ i (n + 1) σ'

/-- The step `k` changes the content or the state of the leaf `l` (B1.4.2–8). -/
def Reworks (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (k l : Nat) : Prop := ∃ c d o lbls new, acts k = some (.op c (.core d) o lbls new) ∧ d.Alters (cfg k).st.S l

/-- **What a window becomes without some of its steps** (B1.5; S1 §49; S2 C4), at the entry `n`, for the window from `i`: `K` are the steps that are kept, `σ'` is the configuration that their images reach, `R` the identities of the correspondence and `φ` this correspondence.

* `replay`, `reached`: `σ'` is a configuration of the machine, by the images of these steps, and of no other one, from the configuration before `i`;
* `auth`, `place`, `domain`: the identities of the correspondence are those that existed before `i`, and those that the kept steps have created: the others have no image;
* `fixed`, `fresh`, `single`: those that existed before `i` are their own images; the image of a new one is new, and exists; two of them have two images;
* `control`: the control of each context whose steps and whose creation, in the window, are all kept is, renamed, the one that it has before `n`;
* `still`: that of each context with no kept step is the one that it had before `i`;
* `stacks`, `parents`, `regions`, `contents`: the contexts of the first kind keep their frames; the places keep their parents and their parts; on each leaf that no step left out has changed, a content that both states have is the same. -/
structure Displaced (P : Program Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (K : Nat → Prop) (i n : Nat) (φ : Relabel) (R : IdSet) (σ' : Config (Ctl Θ Empty)) : Prop where
  replay : Replay P cfg acts K φ i n σ'
  reached : ∃ h, Run (Step P (Ext.empty Θ) .typed) (.running P.init) h (.running σ')
  auth : ∀ a, R.auth a ↔ a < (cfg i).st.S.A.length ∨ ∃ k, i ≤ k ∧ k < n ∧ K k ∧ (cfg k).st.S.A.length ≤ a ∧ a < (cfg (k + 1)).st.S.A.length
  place : ∀ p, R.place p ↔ p < (cfg i).st.S.P.length ∨ ∃ k, i ≤ k ∧ k < n ∧ K k ∧ (cfg k).st.S.P.length ≤ p ∧ p < (cfg (k + 1)).st.S.P.length
  fixed : (∀ a < (cfg i).st.S.A.length, φ.auth a = a) ∧ (∀ p < (cfg i).st.S.P.length, φ.place p = p) ∧ ∀ f < (cfg i).st.S.nF, φ.frame f = f
  fresh : (∀ a, R.auth a → (cfg i).st.S.A.length ≤ a → (cfg i).st.S.A.length ≤ φ.auth a ∧ φ.auth a < σ'.st.S.A.length) ∧ ∀ p, R.place p → (cfg i).st.S.P.length ≤ p → (cfg i).st.S.P.length ≤ φ.place p ∧ φ.place p < σ'.st.S.P.length
  single : (∀ a b, R.auth a → R.auth b → φ.auth a = φ.auth b → a = b) ∧ ∀ p q, R.place p → R.place q → φ.place p = φ.place q → p = q
  control : ∀ c, (∀ k, i ≤ k → k < n → doer acts more k = some c ∨ Begets (annals cfg acts more) k c → K k) → σ'.Q c = ((cfg n).Q c).map (·.over φ) ∧ ∀ q, (cfg n).Q c = some q → q.Inside R .none []
  still : ∀ c, (∀ k, i ≤ k → k < n → K k → doer acts more k ≠ some c ∧ ¬ Begets (annals cfg acts more) k c) → σ'.Q c = (cfg i).Q c
  stacks : ∀ c, (∀ k, i ≤ k → k < n → doer acts more k = some c ∨ Begets (annals cfg acts more) k c → K k) → σ'.st.S.stk c = ((cfg n).st.S.stk c).map φ.frame
  parents : ∀ p, R.place p → (σ'.st.S.P[φ.place p]?).bind (·.parent) = ((cfg n).st.S.P[p]?).bind fun x => x.parent.map φ.place
  regions : ∀ p, R.place p → region σ'.st.S (φ.place p) = (region (cfg n).st.S p).map φ.place
  contents : ∀ l, R.place l → (∀ k, i ≤ k → k < n → ¬ K k → ¬ Reworks cfg acts k l) → ∀ v v', (cfg n).st.V l = some v → σ'.st.V (φ.place l) = some v' → v = v'

/-! ## The inherited conditions on the complete graph (S2 C51) -/

/-- **The conditions of `SafeConcurrentTrace` for a finite part of the public steps, on the complete graph** (B8.4, point 4; S2 C51): the run of these steps, and each condition on their events with the graph that has all the others, those that come later included. It has the first direction of the lifecycle conditions only: the event of a later step is that of none of these. -/
structure SafePrefix {E U V S : Type} (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (R : CtlOrders) (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) (G : Events.Graph E Nat U V S) (K : StepEvents E) (D : AccessData G lbls K) : Prop where
  run : EncapRun pm ks L σ lbls
  consistent : G.EventConsistent
  finitePast : G.FiniteCausalPast
  ordinary : OrdinaryAtomicOK ks σ lbls
  orderLegal : G.OrderLegal
  stepOrders : StepOrders ks L R σ lbls G K
  unitLeaf : UnitLeaf ks L R σ lbls G K
  confinedExcl : ConfinedExcl ks σ lbls
  confinedHandoff : ConfinedHandoff ks L R σ lbls G K
  synchronized : SyncOrdered ks L R σ lbls G K
  inherited : InheritedLegal ks lbls
  handoff : HandoffOrdered ks L R σ lbls G K
  lifetime : LifetimeOrdered G D
  spawnRole : ∀ s c, ConcurrencyModel.Creates σ lbls s c → ∀ e, K.ev s = some e → G.sync? e = some (.spawn c)
  start : ∀ c x, K.start c = some x → G.ctx x = c ∧ G.sync? x = some (.start c) ∧ ∀ j (h : j < lbls.length) d, lbls[j].requester = c → K.ev j = some d → G.po x d
  complete : ∀ c x, K.complete c = some x → G.ctx x = c ∧ G.sync? x = some (.complete c) ∧ ∀ j (h : j < lbls.length) d, lbls[j].requester = c → K.ev j = some d → G.po d x
  joinRole : ∀ q (h : q < lbls.length) c d e, lbls[q] = .join c d → K.ev q = some e → G.sync? e = some (.join d)
  lockOrder : LockEdge G lbls K

/-! ## The statements -/

namespace Aim

section
variable (Γ : Judging Θ) (P : Program Θ Empty) (B : Bounds) (ρ : Realization Θ)

/-- **The premises on others** (B8.7): each one is a law of its own interface. -/
structure Established (ρ : Realization Θ) : Prop where
  blind : Blind Θ
  represents : Represents Θ
  excludes : Excludes Θ
  lawful : ρ.Lawful

/-- **A window without the steps on which nothing kept depends** (B1.5; P26; S1 §49; S2 C4): whatever the kept steps are, as soon as they contain what precedes each of them in the window for the order of the history, their images are transitions of the machine, and keep the controls. -/
def Displaces : Prop := ∀ (t : Trace Θ Empty) cfg acts more, Progress P (Ext.empty Θ) .typed P.init t → Records P t cfg acts more → ∀ (i n : Nat) (K : Nat → Prop), i ≤ n →
  (∀ k k', i ≤ k → k' < n → Earlier (doer acts more) (annals cfg acts more) k k' → K k' → K k) → ∃ φ R σ', Displaced P cfg acts more K i n φ R σ'

/-- **Two steps that the history does not order meet in one configuration** (B7.26–29; B8.4; S2 C44–C46): before `i`, for the first context, and, at the renaming near, before `j` for the second one. It is reached from the configuration before `i` by the images of the steps that precede `j`, and by these only; none is of the first context. The requests that the two contexts have then are both pending there, and legal. An entry without request, an attempt or a cut has its control there. -/
def Meet : Prop := ∀ (t : Trace Θ Empty) cfg acts more, Progress P (Ext.empty Θ) .typed P.init t → Records P t cfg acts more → ∀ i j c d, i < j → doer acts more i = some c → doer acts more j = some d → c ≠ d → ¬ Earlier (doer acts more) (annals cfg acts more) i j →
  ∃ φ R σ', Displaced P cfg acts more (fun k => Earlier (doer acts more) (annals cfg acts more) k j) i j φ R σ' ∧ (∀ k, i ≤ k → k < j → Earlier (doer acts more) (annals cfg acts more) k j → doer acts more k ≠ some c) ∧
    σ'.Q c = (cfg i).Q c ∧ σ'.Q d = ((cfg j).Q d).map (·.over φ) ∧
    (∀ q r, (cfg i).Q c = some q → request P q = some (.core r) → Legal c r σ'.st ∧ ¬ Fails c r σ'.st) ∧
    ∀ q r, (cfg j).Q d = some q → request P q = some (.core r) → request P (q.over φ) = some (.core (r.over φ)) ∧ Legal d (r.over φ) σ'.st ∧ ¬ Fails d (r.over φ) σ'.st

/-- The triple of a recorded pre-execution, with its two relations (B1.8; B8.3). -/
abbrev triple (t : Trace Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop) : Exec (side P ρ) :=
  ⟨t, _, ρ.graph (annals cfg acts more) rf mo, ⟨annals cfg acts more, fun i => (cfg i).st, rfl⟩⟩

/-- **The order of the history is in `hb`, at its exact ends** (B7.26–29; B8.4, point 4; S2 C28, C32): each event that the first entry makes for its own context comes before each event of the context of the second one, from this second entry on. The `start` of a created context is no event of the creator, so nothing is said of it. -/
def Translated : Prop := ∀ (t : Trace Θ Empty) cfg acts more rf mo, Records P t cfg acts more → ExecType P (Ext.empty Θ) (side P ρ) (triple P ρ t cfg acts more rf mo) → ∀ i k, Earlier (doer acts more) (annals cfg acts more) i k →
  ∀ a b : (ρ.chronicle (annals cfg acts more)).Ev, a.1 = i → doer acts more i = some ((ρ.graph (annals cfg acts more) rf mo).ctx a) → k ≤ b.1 → doer acts more k = some ((ρ.graph (annals cfg acts more) rf mo).ctx b) → (ρ.graph (annals cfg acts more) rf mo).HB a b

/-- **The events are safe on all of `Exec_type(P)`** (B8.4, point 4; S2 C51), with every producer, finite or infinite, without any premise on the source of a value. -/
def Safe : Prop := ∀ e : Exec (side P ρ), ExecType P (Ext.empty Θ) (side P ρ) e → Secure ρ e.G e.ρ

/-- **The projection to one event for each public step** (B8.3; B8.4, point 4; S2 C51), where the steps have one representative: on each finite part of the public steps with the complete graph, whose later sources it keeps; its data give the leaf of each access, and mark as initial exactly the initial writes that the graph has (B1.6), which no step has; and the inherited `SafeConcurrentTrace` itself on a history that ends. -/
def Projects : Prop := ∀ (t : Trace Θ Empty) cfg acts more rf mo, Records P t cfg acts more → ExecType P (Ext.empty Θ) (side P ρ) (triple P ρ t cfg acts more rf mo) → ∀ N (K : StepEvents (ρ.chronicle (annals cfg acts more)).Ev), Depicts ρ (annals cfg acts more) N K →
  ∃ D : AccessData (ρ.graph (annals cfg acts more) rf mo) ((publics (annals cfg acts more) N).map (·.2)) K, (∀ a t l, traitAt ρ (annals cfg acts more) a = some t → t.leaf = some l → D.sid a = l) ∧ (∀ a, D.init a = true ↔ Opening ρ (annals cfg acts more) a) ∧
    SafePrefix Θ.pm Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K D ∧
    ((∀ i, N ≤ i → annals cfg acts more i = none) → SafeConcurrentTrace Θ.pm Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K D)

/-- **`SourceOK`, `ValueCover`** (B8.4, point 2; P36): a justified execution makes typed observations only. -/
def Valued : Prop := ∀ e : Exec (side P ρ), ExecVal P (Ext.empty Θ) (side P ρ) e → ExecType P (Ext.empty Θ) (side P ρ) e

/-- **`H3-Cover` on the transitions** (B8.4, point 2; P36): a transition of the raw machine whose observation is typed is a transition of the typed one, with the same request, observation, outcome and effect, from any configuration; and the class of a request does not depend on the machine. -/
def Stepped : Prop := ∀ (σ : Config (Ctl Θ Empty)) (a : Act Θ Empty) (s : RunState (Ctl Θ Empty)), Step P (Ext.empty Θ) .raw σ a s → (∀ c r o lbls new, a = .op c r o lbls new → (reqIface (Ext.empty Θ)).Adm .typed c r σ.st o) → Step P (Ext.empty Θ) .typed σ a s

/-- **`H3-Cover` on the program** (B8.4, point 2; P36): the pre-execution of each element of `Exec_type(P)`, finite, stopped, waiting or infinite, is one of `D(P)`. -/
def Typed : Prop := ∀ e : Exec (side P ρ), ExecType P (Ext.empty Θ) (side P ρ) e → TypedPre P (Ext.empty Θ) e.t

/-- **`GraphCover`** (B8.3; B8.4, point 3; P37), in its two directions and without any value: for each recorded pre-execution of the raw machine, each event is at one position of one producer, with the context and the kind that this producer gives; and the positions of each producer, transition, attempt or interrupted phase, have their events, none if it has none.

* The start is one of the producers (B1.6): each content that the declarations give to a leaf that `V` does not follow is in the first entry, and has its write there exactly when it has bytes; a content without byte has its source in the declaration, and no access.
* An operation that changes a capability of its own context has its main event after its accesses, and no role of the lifecycle before it.
* An operation that lowers a capability has the event of its loss (S2 C45), one, in its own context: after each access of the step, or before the one of the release of a lock, whose store publishes it (S2 C48), and before each role of the lifecycle. An order inside one step says nothing of `hb` between two contexts. -/
def Covers : Prop := ∀ (t : Trace Θ Empty) cfg acts more, PreExec₀ P (Ext.empty Θ) t → Records P t cfg acts more →
  (∀ e : (ρ.chronicle (annals cfg acts more)).Ev, ∃ x, annals cfg acts more e.1 = some x ∧ Producer P t cfg e.1 x ∧ ∃ hk : e.2.1 < (ρ.events x).length, ((ρ.chronicle (annals cfg acts more)) e.1)[e.2.1] = ⟨(ρ.events x)[e.2.1].1, ⟨e.1, e.2.1⟩, ρ.mark (ρ.events x)[e.2.1].2⟩) ∧
    (∀ k σ c d o lbls new, t.at? k = some (σ, .op c (.core d) o lbls new) → ∃ i, cfg i = σ ∧ annals cfg acts more i = some (.done c d o σ.st (cfg (i + 1)).st)) ∧
    (∀ i x, annals cfg acts more i = some x → ∀ j, j < (ρ.events x).length ↔ ∃ e : (ρ.chronicle (annals cfg acts more)).Ev, e.1 = i ∧ e.2.1 = j) ∧
    (∀ i c d o st st' l, annals cfg acts more i = some (.done c d o st st') → cap st.S st.L.reg c l ≠ cap st'.S st'.L.reg c l → ∃ e : (ρ.chronicle (annals cfg acts more)).Ev, e.1 = i ∧ e.2.1 = (ρ.beat c st st' d o).before.length ∧ ((ρ.chronicle (annals cfg acts more)).bare ρ.bytes).ctx e = c ∧
      ∀ a t, a.1 = i → traitAt ρ (annals cfg acts more) a = some t → (t.leaf ≠ none → a.2.1 ≤ e.2.1) ∧ (t.role? ≠ none → e.2.1 ≤ a.2.1)) ∧
    (∀ l v, P.initObs l = some v → ∃ ws, annals cfg acts more 0 = some (.initial ws (cfg 0).st) ∧ (l, v) ∈ ws ∧ (ρ.Material l ↔ ∃ e : (ρ.chronicle (annals cfg acts more)).Ev, e.1 = 0 ∧ traitAt ρ (annals cfg acts more) e = some (.write l v))) ∧
    ∀ i c d o st st' a l, annals cfg acts more i = some (.done c d o st st') → Lowers st st' a l → ∃ e : (ρ.chronicle (annals cfg acts more)).Ev, e.1 = i ∧ traitAt ρ (annals cfg acts more) e = some .loss ∧ ((ρ.chronicle (annals cfg acts more)).bare ρ.bytes).ctx e = c ∧
      (∀ e' : (ρ.chronicle (annals cfg acts more)).Ev, e'.1 = i → traitAt ρ (annals cfg acts more) e' = some .loss → e' = e) ∧
      ∀ a t, a.1 = i → traitAt ρ (annals cfg acts more) a = some t → (t.leaf ≠ none → ¬ d.Unlocks ∧ a.2.1 < e.2.1 ∨ d.Unlocks ∧ e.2.1 < a.2.1) ∧ (t.role? ≠ none → e.2.1 < a.2.1)

end

/-- **The composition** (B8.4), for each judgment, each program of the fragment, each plan that it has, each realization and each choice: under the acceptance and the contracts of others, each prefix of `D(P)` satisfies its local obligations without a pending rejection; and each element of `Exec_type(P)` has safe events, on its whole producing history. -/
def Composes : Prop := ∀ (Θ : Contracts) (Γ : Judging Θ) (P : Program Θ Empty) (B : Bounds) (ρ : Realization Θ), Accepted Γ P → Fragment B P → Established ρ →
  (∀ t, TypedPre P (Ext.empty Θ) t → ∀ h σ, t.Cut h (.running σ) → LocalObligations Γ P h σ ∧ ∀ c, ¬ Pending P (Ext.empty Θ) σ c .reject) ∧ Safe P ρ

end Aim

end Ern.ControlFlow
