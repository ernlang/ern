import Ern.ControlFlow.Fragment

/-!
# The executions with their events (B1.8; B7.23–29; B8.3; P35–P37; S2 C26–C34, C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.8, B7.23–29, B8.3–4 and Appendix A, P35–P37. The event side of the domains of B1.8, at the grain of the producing phases, for a program and a realization.

* `Produced`: the data of a triple: the history of the producers, on whose events the graph is; `Mirrors`: the graph is one of a recorded pre-execution, with any `rf` and `mo`, and `mo` agrees on each controller with the successes of the protocol (`Linear`);
* `Eligible`, `Original`, `Justified`: the source of each observation of a `Synchronized` leaf (P35, P36, `VSource`), an initial write included, or the declaration itself for a content without byte (B1.6). The other observations are justified by the domain itself: that of an atomic unit by `rf` and its value (S2 C34.1), that of an ordinary leaf by the contents of the machine (O9.3), and the values that an operation writes by its request and its observation;
* `side`: this event side; `ExecType (side P ρ)` and `ExecVal (side P ρ)` are the domains of B1.8. Neither the acceptance, nor a condition of S2 C51, nor the validity of a value is in them;
* `EventSafe`: the conditions of S2 C51 on the whole producing history, finite or infinite, with the accesses that no public step represents.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-! ## The correspondence (B7.23–25; B8.3) -/

section
variable (ρ : Realization Θ) (H : Nat → Option (Happening Θ))

/-- The event is the modification of the controller `u` by an operation of the protocol of the locks (S2 C13.11, C16–C18, C48): the registration, a success of an acquisition, a release or a recovery. -/
def OnController (e : (ρ.chronicle H).Ev) (u : Nat) : Prop := ∃ c op o st st', H e.1 = some (.done c (.mutex op) o st st') ∧ controllerAt Θ.L st.S op.value.2 = some u ∧ ((ρ.chronicle H).bare ρ.bytes).ModOn e u

/-- **The modification order of a controller follows the points of the protocol** (B7.21; P37; S2 C31–C34, C48, C49; Spec 10 and the realization, OB-C05): each success modifies the controller at its point of linearization, and `mo`, on these modifications of one unit, is the order of the successes. It says nothing of two units, nor of another modification. -/
def Linear (mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) : Prop := ∀ a b u, OnController ρ H a u → OnController ρ H b u → (ρ.chronicle H).Before a b → mo a b

end

/-- The data of a triple (B1.8; B8.3), for the realization `ρ`: the history of the producers, and the state before each of its entries; the events of the graph are those that they produce. -/
structure Produced (ρ : Realization Θ) (Ev : Type) where
  hist : Nat → Option (Happening Θ)
  states : Nat → Shared
  same : Ev = (ρ.chronicle hist).Ev

/-- **The graph corresponds to the pre-execution** (B7.23–25; B8.3): it is on the events of a time of this pre-execution, with the initial writes of its declarations, and with the attempts and the interrupted phases that the realization adds; each event has the context, the kind and the attributes that its producer gives, at its place in the order of its context; `rf` and `mo` are any relations, a source to come included, but that `mo` follows the protocol on each controller. A pre-execution that nothing completes, that waits or that is cut corresponds to graphs as another one. -/
inductive Mirrors (P : Program Θ Empty) (ρ : Realization Θ) : {Ev : Type} → Trace Θ Empty → Graph Ev Nat Nat Nat Nat → Produced ρ Ev → Prop where
  | mk {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} (h : Records P t cfg acts more) (rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop)
      (hmo : Linear ρ (annals cfg acts more) mo) : Mirrors P ρ t (ρ.graph (annals cfg acts more) rf mo) ⟨annals cfg acts more, fun i => (cfg i).st, rfl⟩

/-! ## The sources of the observations (P21; P35; P36; B1.4.6–8; S2 C31, C34, C52) -/

section
variable (ρ : Realization Θ) (H : Nat → Option (Happening Θ))

/-- The event acts on the content of the leaf `l` (B1.4.5; B8.3; P36): it writes it, it ends its validity, or it is one of an operation that leaves the leaf without content, an O12, an O4 or a C5 whose source has it, at a position after the read of this leaf by the operation. So what precedes the copy of the leaf in its own step, a birth or the copy of another leaf, takes nothing from it: the read that conveys the content has its source, and every observation after the step finds the leaf emptied. An O12 reads nothing, so each of its events is one. -/
def Unsettles (l : Nat) (e : (ρ.chronicle H).Ev) : Prop := (∃ v, traitAt ρ H e = some (.write l v)) ∨ traitAt ρ H e = some (.ends l) ∨ ∃ c d o st st', H e.1 = some (.done c d o st st') ∧ Empties st.S d l ∧ ∀ (r : (ρ.chronicle H).Ev) v, r.1 = e.1 → traitAt ρ H r = some (.read l v) → r.2.1 < e.2.1

/-- **An eligible source of the observation `r` of the value `v` on the leaf `l`** (P35; P36, `VSource`; S2 C52): an event `w` that writes this very value on this leaf, before `r` for `hb`, and no event that acts on the content of the leaf is between them for `hb`: a source of an occurrence that a transfer, an end or another write has closed since is none. Two sources can be eligible. -/
structure Eligible (G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat) (l v : Nat) (w r : (ρ.chronicle H).Ev) : Prop where
  writes : traitAt ρ H w = some (.write l v)
  before : G.HB w r
  last : ∀ x, Unsettles ρ H l x → G.HB w x → ¬ G.HB x r

/-- **The start is the source of the observation `r` of the value `v` on the leaf `l`** (B1.6; P35; P36, `VSource`): the declarations give this content to the leaf, it has no byte, so no write stands for it, and nothing has acted on it before `r` for `hb`. The content of a leaf with bytes, or of an atomic unit, has its initial write, which is `Eligible` or an `rf` source as another one. -/
structure Original (G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat) (l v : Nat) (r : (ρ.chronicle H).Ev) : Prop where
  declared : ∃ ws st, H 0 = some (.initial ws st) ∧ (l, v) ∈ ws
  bare : ¬ ρ.Material l
  last : ∀ x, Unsettles ρ H l x → ¬ G.HB x r

end

/-- **`ContentJustified`** (P35; P36, `SourceOK`), on the observations that neither `rf` nor the contents of the machine justify: each observation of a leaf of the class `Synchronized` has an eligible source, or the start for a content without byte (B1.6). An `Atomic` leaf of size zero is no unit (S2 C38), so that an ordinary read of it has no `rf`, and is here too. It asks for no validity of the value, and no unique source. -/
inductive Justified (ρ : Realization Θ) : {Ev : Type} → Trace Θ Empty → Graph Ev Nat Nat Nat Nat → Produced ρ Ev → Prop where
  | mk {t : Trace Θ Empty} {hist : Nat → Option (Happening Θ)} {states : Nat → Shared} {G : Graph (ρ.chronicle hist).Ev Nat Nat Nat Nat} (h : ∀ r l v, traitAt ρ hist r = some (.read l v) → ¬ Ordinary Θ l → ¬ OneUnit Θ l → (∃ w, Eligible ρ hist G l v w r) ∨ Original ρ hist G l v r) : Justified ρ t G ⟨hist, states, rfl⟩

/-- **The event side of the executions** (B1.8; B7.23–29; B8.3; P35), at the grain of the producing phases, for a program and a realization. Units, values and storage identities are numbers: a unit is an `Atomic` leaf, a storage identity a leaf. -/
def side (P : Program Θ Empty) (ρ : Realization Θ) : EventSide Θ Empty where
  U := Nat
  V := Nat
  S := Nat
  Data := Produced ρ
  Corresponds := fun t G d => Mirrors P ρ t G d
  ContentJustified := fun t G d => Justified ρ t G d

/-! ## The conditions of S2 C51 on the producing history -/

/-- An operation that lowers the capability of a context on a leaf (S2 C45). -/
def Lowers (st st' : Shared) (c l : Nat) : Prop := capRank (cap st'.S st'.L.reg c l) < capRank (cap st.S st.L.reg c l)

/-- The operation is a release of a lock (B7.21; S2 C17). -/
def Demand.Unlocks : Demand Θ → Prop
  | .mutex (.unlock _ _) => True
  | _ => False

/-- **The mode with which the operation exercises a right on the leaf `l`** (S2 C42–C44; S1 §§60–75): `Modify` for an exclusive access, the ordinary read of an `Atomic` leaf included, for a transfer, for an O8 and for a registration; `Observe` for the other reads and for the shared accesses. The destination of a construction is storage of the created context. -/
def Demand.exerts (Θ : Contracts) : Demand Θ → Nat → Mode
  | .readV _ _, l | .follow _ _ _, l => if AtomicLeaf Θ.ks l then .modify else .observe
  | .write _ _ _, _ | .transfer _ _ _ _, _ | .install _ _ _, _ | .launch _ _ _, _ | .mutex (.create _), _ => .modify
  | _, _ => .observe

/-- A modification of the protocol of a lock is no initial write (B1.6; S2 C13.11): the registration writes the controller again. -/
theorem OnController.apart {ρ : Realization Θ} {H : Nat → Option (Happening Θ)} {e : (ρ.chronicle H).Ev} {u : Nat} (h : OnController ρ H e u) : ¬ Opening ρ H e := by
  rintro ⟨ws, st, h'⟩
  obtain ⟨c, op, o, st, st', h, -⟩ := h
  cases h.symm.trans h'

/-- What produces the entry: its context, its request and the state before it. The initial writes have no request (`Happening.Opens`): what stands here for one touches nothing, and every statement on a request leaves them out. -/
def Happening.source : Happening Θ → Nat × Demand Θ × Shared
  | .initial _ st => (0, .release 0, st)
  | .done c d _ st _ | .tried c d _ st | .begun c d _ st _ _ => (c, d, st)

section
variable (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop)

/-- The event `a` is an access to the leaf `l` by the context `c`, that the producer of its entry makes with the mode `m` (S2 C27, C36, C43). An initial write is none: no request makes it, and it exercises no capability. -/
def Reaching (a : (ρ.chronicle H).Ev) (c l : Nat) (m : Mode) : Prop := ∃ x t, H a.1 = some x ∧ ¬ x.Opens ∧ traitAt ρ H a = some t ∧ t.leaf = some l ∧ x.source.1 = c ∧ (ρ.graph H rf mo).ctx a = c ∧ m = Demand.exerts Θ x.source.2.1 l

/-- **Two accesses of distinct contexts in conflict on one leaf** (S2 C30, C33), the first one before the second one in the history: one of them writes. -/
structure Clash (a b : (ρ.chronicle H).Ev) (c d l : Nat) (m : Mode) : Prop where
  first : ∃ m', Reaching ρ H rf mo a c l m'
  second : Reaching ρ H rf mo b d l m
  apart : c ≠ d
  before : (ρ.chronicle H).Before a b
  conflict : (ρ.graph H rf mo).Conflict a b

/-- **The loss of the first context is ordered before the access of the second one** (S2 C45, C46), for the criterion `Inc` of C43: there is a first entry `r`, from that of the access `a` on, at the end of which the capability of the first context is compatible with the mode `m` of the second access. The event `w` is the loss of this very entry (`Trait.loss`), unique there (`loss_once`): it is one of the first context, strictly after the access `a` in its order (L1), at another position if the access is of the same step, and it comes before `b` for `hb`. The access itself, a gain or another event of the step does not stand for the loss. -/
def HandsOver (Inc : Option Mode → Mode → Prop) (a b : (ρ.chronicle H).Ev) (c l : Nat) (m : Mode) : Prop := ∃ r, a.1 ≤ r ∧ r < b.1 ∧ (∀ k, a.1 ≤ k → k ≤ r → Inc (cap (s k).S (s k).L.reg c l) m) ∧ ¬ Inc (cap (s (r + 1)).S (s (r + 1)).L.reg c l) m ∧
  ∃ w : (ρ.chronicle H).Ev, w.1 = r ∧ traitAt ρ H w = some .loss ∧ (ρ.graph H rf mo).ctx w = c ∧ (ρ.graph H rf mo).po a w ∧ (ρ.graph H rf mo).HB w b

/-- **The conditions of S2 C51 on a producing history** (B8.4, point 4; P37, `EventSafe`), finite or infinite, on the graph with its `rf` and its `mo`. Each access has its producer: those of an O4, of an O8, of a C5, of an attempt and of an interrupted phase are among them.

* `opened`, `founded`, `clashes`: the initial writes (B1.6), which no pair of `Clash` has: each one comes before every other event but an initial one; it is the first modification of its unit; and two events of two contexts in conflict are a pair of `Clash`, in one of the two directions, or one of them is an initial write, and is ordered before the other. An initial write exercises no capability that existed before it, so it has no loss (S2 C45);
* `encapsulated`: C51.1, on the public steps of each prefix;
* `consistent`, `past`: C51.2(a);
* `ordinary`, `orders`, `atoms`, `cut`, `probes`, `units`: C51.2(b): C42, the legality of the orders, the kind and the order of each atomic event, none in interrupted phases, those of an attempt, and its unit, which is a leaf of the class `Atomic` and of a size that is not zero (C38);
* `confined`, `confinedHandoff`: C51.2(c), where the leaf exists before the first access: a construction in a new frame is no use of a capability, and `ordered` and `born` are about it;
* `synchronized`: C51.2(d), for the leaves of this class;
* `shared`, `inherited`: C51.2(e), for each O11;
* `ordered`: two accesses in conflict, one of them at least not atomic, are in the order of the history; two atomic accesses are not concerned;
* `handoff`: C51.2(f), C44–C46, for an exclusive pair outside `Confined`;
* `born`, `ended`: C51.2(f), `LifetimeOrdered`, for the initial writes too: the birth of a leaf comes before each access, the constructions included, and each access before its end;
* `spawned`, `awaited`: C51.2(f), K3 and K4: the creation and the first event of the created context, the completion and its observation, with their edge; `started`, `completed`: every other event of a context is after its first one, and before its completion;
* `locks`: C51.2(f), C48–C49, `LockOrder`, up to the protected accesses: an acquisition reads what has put the lock at disposal, and each event of the context that released, up to it, comes before each event of the one that acquires, from it on. -/
structure EventSafe : Prop where
  opened : ∀ a b, Opening ρ H a → ¬ Opening ρ H b → (ρ.graph H rf mo).HB a b
  founded : ∀ a u, Opening ρ H a → (ρ.graph H rf mo).ModOn a u → ∀ w, (ρ.graph H rf mo).ModOn w u → w = a ∨ mo a w
  clashes : ∀ a b, (ρ.graph H rf mo).Conflict a b →
    (∃ c d l m, Clash ρ H rf mo a b c d l m ∨ Clash ρ H rf mo b a c d l m) ∨ (Opening ρ H a ∧ ¬ Opening ρ H b ∧ (ρ.graph H rf mo).HB a b) ∨ (Opening ρ H b ∧ ¬ Opening ρ H a ∧ (ρ.graph H rf mo).HB b a)
  encapsulated : ∀ N, EncapRun Θ.pm Θ.ks Θ.L (publicState H s N) ((publics H N).map (·.2))
  consistent : (ρ.graph H rf mo).EventConsistent
  past : (ρ.graph H rf mo).FiniteCausalPast
  ordinary : ∀ N, OrdinaryAtomicOK Θ.ks (publicState H s N) ((publics H N).map (·.2))
  orders : (ρ.graph H rf mo).OrderLegal
  atoms : ∀ e u o k c d ob st st', (ρ.graph H rf mo).acc? e = some (.atomic u o k) → H e.1 = some (.done c d ob st st') → ∃ lbl acc, labels st c d ob = [lbl] ∧ classify Θ.ks Θ.L ρ.orders st.kern lbl = some acc ∧ ∃ x ∈ acc, x.leaf = u ∧ x.order = some o ∧ x.kind = k.kind
  cut : ∀ e c d ob st st' n, H e.1 = some (.begun c d ob st st' n) → ¬ (ρ.graph H rf mo).Atomic e
  probes : ∀ e c d v st, H e.1 = some (.tried c d v st) → ∃ m sh u o, d = .mutex (.acquire m sh) ∧ controllerAt Θ.L st.S m.2 = some u ∧ (ρ.graph H rf mo).acc? e = some (.atomic u o (.read v))
  units : ∀ e u, (ρ.graph H rf mo).unitOf e = some u → OneUnit Θ u ∧ ∃ t, traitAt ρ H e = some t ∧ t.leaf = some u
  confined : ∀ i, ConfinedOnce Θ.ks (s i)
  confinedHandoff : ∀ a b c d l m, Clash ρ H rf mo a b c d l m → Θ.ks.SharedDiscipline l = some .confined → l < (s a.1).S.P.length → HandsOver ρ H s rf mo IncompatConfined a b c l m
  synchronized : ∀ a b c d l m, Clash ρ H rf mo a b c d l m → Θ.ks.SharedDiscipline l = some .synchronized → (ρ.graph H rf mo).HB a b
  shared : ∀ i c d o st st' c' a ls ord kind, H i = some (.done c d o st st') → .writeShared c' a ls ord kind ∈ labels st c d o → WriteDisciplineOK Θ.ks ls ord kind
  inherited : ∀ N, InheritedLegal Θ.ks ((publics H N).map (·.2))
  ordered : ∀ a b c d l m, Clash ρ H rf mo a b c d l m → (¬ (ρ.graph H rf mo).Atomic a ∨ ¬ (ρ.graph H rf mo).Atomic b) → (ρ.graph H rf mo).HB a b
  handoff : ∀ a b c d l m, Clash ρ H rf mo a b c d l m → Θ.ks.SharedDiscipline l ≠ some .confined → IncompatModify (cap (s a.1).S (s a.1).L.reg c l) m → HandsOver ρ H s rf mo IncompatModify a b c l m
  born : ∀ a v l t, traitAt ρ H a = some t → t.leaf = some l → traitAt ρ H v = some (.begins l) → (ρ.graph H rf mo).HB v a
  ended : ∀ a v l t, traitAt ρ H a = some t → t.leaf = some l → traitAt ρ H v = some (.ends l) → (ρ.graph H rf mo).HB a v
  spawned : ∀ q c, (ρ.graph H rf mo).sync? q = some (.start c) → (ρ.graph H rf mo).ctx q = c ∧ ∃ p, (ρ.graph H rf mo).sync? p = some (.spawn c) ∧ (ρ.graph H rf mo).SW p q
  started : ∀ q c e, (ρ.graph H rf mo).sync? q = some (.start c) → (ρ.graph H rf mo).ctx e = c → e = q ∨ (ρ.graph H rf mo).po q e
  awaited : ∀ r c, (ρ.graph H rf mo).sync? r = some (.join c) → ∃ p, (ρ.graph H rf mo).sync? p = some (.complete c) ∧ (ρ.graph H rf mo).SW p r
  completed : ∀ p c e, (ρ.graph H rf mo).sync? p = some (.complete c) → (ρ.graph H rf mo).ctx p = c ∧ ((ρ.graph H rf mo).ctx e = c → e = p ∨ (ρ.graph H rf mo).po e p)
  locks : ∀ i j e u, Relinquishes H i e u → Seizes H j e u → i < j → (∀ k, i < k → k < j → ∀ u', ¬ Relinquishes H k e u' ∧ ¬ Seizes H k e u') → ∃ p q, p.1 = i ∧ q.1 = j ∧ (ρ.graph H rf mo).RelCap p u ∧ (ρ.graph H rf mo).AcqCap q u ∧ rf p q ∧
    ∀ a b, (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx p → a.1 ≤ i → (ρ.graph H rf mo).ctx b = (ρ.graph H rf mo).ctx q → j ≤ b.1 → (ρ.graph H rf mo).HB a b

end

/-- The conditions of S2 C51 on the graph and the data of a triple (B8.4, point 4). -/
inductive Secure (ρ : Realization Θ) : {Ev : Type} → Graph Ev Nat Nat Nat Nat → Produced ρ Ev → Prop where
  | mk {hist : Nat → Option (Happening Θ)} {states : Nat → Shared} {rf mo : (ρ.chronicle hist).Ev → (ρ.chronicle hist).Ev → Prop} (h : EventSafe ρ hist states rf mo) : Secure ρ (ρ.graph hist rf mo) ⟨hist, states, rfl⟩

end Ern.ControlFlow
