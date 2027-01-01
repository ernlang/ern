import Ern.ControlFlow.Chronicle
import Ern.ControlFlow.Locks

/-!
# The events of the operations, phase by phase (B7.5; B7.23–29; B8.3; S2 C27–C29, C47, C50)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.5, B7.23–25 and B8.3. The events of each operation are determined by the operation, its observation, the states before and after it, and the realization, without any graph. An operation can produce several accesses; its `main` event stands for it in the projection to one event per step.

* `Realization`: the bytes of each leaf, the orders and the values of the controllers, and the physical accesses of an attempt; `reference`: one of them;
* `beat`: the events of a successful operation: those before `main`, `main`, and those after it. The births come before the constructions, the constructions before the publication, the losses and the ends before the marker that publishes them. A transfer reads and writes the values that it conveys (`Demand.conveyed`; B8.3);
* `Program.opening`, `Realization.Material`: the initial writes of the leaves whose content `V` does not follow, before every operation (B1.6);
* `Happening`, `Unfolding`: a history of operations and of actual attempts, finite or infinite, on its states, after its initial writes;
* `chronicle`: its events; `chronicle_sound`: the lifecycle edges go forward, so that a graph exists.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-- The attributes of an event here: contexts, units, values and storage identities are numbers; a unit is an `Atomic` leaf, and a storage identity is that of a leaf. -/
abbrev Mark := Attrs Nat Nat Nat Nat

/-- **What an event does**, apart from its bytes (S2 C27, C28): an ordinary read or write of a leaf; an atomic load, store or read-modify-write, with its order; the beginning or the end of the validity of a leaf; a lifecycle role; the loss of the capabilities that the operation takes from its context (S2 C45); or a marker of another logical effect, a gain included. -/
inductive Trait where
  | read (l v : Nat)
  | write (l v : Nat)
  | load (l : Nat) (o : MemOrder) (v : Nat)
  | store (l : Nat) (o : MemOrder) (v : Nat)
  | update (l : Nat) (o : MemOrder) (v v' : Nat)
  | begins (l : Nat)
  | ends (l : Nat)
  | role (r : SyncRole Nat)
  | loss
  | marker
deriving DecidableEq

/-- The leaf that an access reaches, that is its storage identity (S2 C27, C50). -/
def Trait.leaf : Trait → Option Nat
  | .read l _ | .write l _ | .load l _ _ | .store l _ _ | .update l _ _ _ => some l
  | _ => none

/-- The lifecycle role of an event, if it has one. -/
def Trait.role? : Trait → Option (SyncRole Nat)
  | .role r => some r
  | _ => none

/-- **A realization** (B7.23–25; S2 C27, C48, C50): where the bytes of each leaf are; the orders and the two values of the controllers; and the physical accesses that an attempt makes on a request that does not succeed. These are atomic loads, or nothing: an attempt gives no right and modifies no unit here. -/
structure Realization (Θ : Contracts) where
  bytes : Nat → Range
  orders : CtlOrders
  free : Nat
  busy : Nat
  tests : Shared → Demand Θ → Nat → List Trait
  loads : ∀ st d v, ∀ a ∈ tests st d v, ∃ u o, a = .load u o v ∧ LoadOrderOK o

/-- **The reference realization**: one byte for each leaf, at its own number, so no byte is used twice; the reference orders of the controller; and an attempt on an occupied lock is a failed comparison, that is a relaxed load of its controller. A C8 that waits makes no access, so no auxiliary atomic is added. -/
def reference (Θ : Contracts) : Realization Θ where
  bytes l := ⟨l, 1⟩
  orders := refOrders
  free := 0
  busy := 1
  tests st d v := match d with
    | .mutex (.acquire m _) => ((controllerAt Θ.L st.S m.2).toList).map fun u => .load u .relaxed v
    | _ => []
  loads st d v a ha := by
    split at ha
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha; exact ⟨u, .relaxed, rfl, trivial⟩
    · cases ha

/-- The leaf is an atomic unit (S2 C38): it is of the class `Atomic`, and its declared size is not zero. -/
def OneUnit (Θ : Contracts) (l : Nat) : Prop := AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l

instance (l : Nat) : Decidable (OneUnit Θ l) := by unfold OneUnit; infer_instance

/-- The attributes of an event (S2 C27, C31, C38, C42): an ordinary access is not atomic; on an atomic unit, which it can reach with an exclusive right only, it designates this unit. A leaf of the class `Atomic` and of size zero is no unit. The loss of a capability is a pure logical marker (S2 C45). -/
def Realization.mark (ρ : Realization Θ) : Trait → Mark
  | .read l v => if OneUnit Θ l then .marks (some (.unit l (.read v))) none else .marks (some (.plain (ρ.bytes l) .read)) none
  | .write l v => if OneUnit Θ l then .marks (some (.unit l (.write v))) none else .marks (some (.plain (ρ.bytes l) .write)) none
  | .load l o v => .marks (some (.atomic l o (.read v))) none
  | .store l o v => .marks (some (.atomic l o (.write v))) none
  | .update l o v v' => .marks (some (.atomic l o (.rmw v v'))) none
  | .begins l => .validity ⟨true, l⟩
  | .ends l => .validity ⟨false, l⟩
  | .role r => .marks none (some r)
  | .loss | .marker => .marks none none

/-- The events of an operation: those before the main one, the main one, and those after it. -/
structure Beat where
  before : List Trait := []
  main : Trait := .marker
  after : List Trait := []

/-- All the events of an operation, in order. -/
def Beat.all (b : Beat) : List Trait := b.before ++ b.main :: b.after

/-- The accesses `l` of an operation without other effect: the last one stands for it, or a marker if there is none. -/
def Beat.of (l : List Trait) : Beat := match l.reverse with
  | [] => {}
  | x :: r => { before := r.reverse, main := x }

/-- The accesses `l`, in their order, where the first one that `u` selects stands for the operation: the others come before it or after it, as they are. Without any, the last one stands for it. -/
def Beat.on (u : Trait → Bool) (l : List Trait) : Beat := match l.dropWhile (!u ·) with
  | [] => .of l
  | x :: r => { before := l.takeWhile (!u ·), main := x, after := r }

/-- The choice of the event that stands for an operation changes neither its events nor their order. -/
theorem Beat.on_all {u : Trait → Bool} {l : List Trait} : (Beat.on u l).all = (Beat.of l).all := by
  unfold Beat.on
  split
  · rfl
  · rename_i x r e
    have h : l = l.takeWhile (!u ·) ++ x :: r := by rw [← e, List.takeWhile_append_dropWhile]
    have ho : ∀ m : List Trait, m ≠ [] → (Beat.of m).all = m := fun m hm => by
      unfold Beat.of Beat.all
      split
      · rename_i e; exact absurd (List.reverse_eq_nil_iff.1 e) hm
      · rename_i y t e; show t.reverse ++ [y] = m; rw [← List.reverse_reverse m, e]; simp
    rw [ho l (by rw [h]; simp)]; exact h.symm

theorem Beat.mem_on {u : Trait → Bool} {l : List Trait} {m : Trait} : m ∈ (Beat.on u l).all ↔ m ∈ (Beat.of l).all := by rw [Beat.on_all]

/-- The access designates an atomic unit (S2 C31, C38, C42). -/
def Trait.onUnit (Θ : Contracts) : Trait → Bool
  | .read l _ | .write l _ | .load l _ _ | .store l _ _ | .update l _ _ _ => decide (AtomicLeaf Θ.ks l)
  | _ => false

/-- The access of an O11 to a leaf (S2 C38): atomic on an `Atomic` leaf. -/
def stores (Θ : Contracts) (o : Option MemOrder) (l v : Nat) : Trait := if AtomicLeaf Θ.ks l then .store l (o.getD .relaxed) v else .write l v

/-- The leaves whose validity begins, and those whose validity ends (S2 C27, C51): a value that is moved or not initialized ends no validity. -/
def born (st st' : Shared) : List Nat := (List.range st'.S.P.length).filter fun l => decide (st.S.P.length ≤ l ∧ isLeaf st'.S.P l)
def dying (st st' : Shared) : List Nat := (List.range st.S.P.length).filter fun l => decide (isLeaf st.S.P l ∧ st.S.flat.Usable l ∧ ¬ st'.S.flat.Usable l)

def opens (st st' : Shared) : List Trait := (born st st').map .begins
def shuts (st st' : Shared) : List Trait := (dying st st').map .ends

/-- What `V` holds is what a transfer conveys (B8.3). -/
theorem conveyed_some {st : Shared} {d : Demand Θ} {o : Obs} {l x : Nat} (h : st.V l = some x) : d.conveyed st o l = some x := by
  unfold Demand.conveyed; split
  · show (st.V l).or _ = _; rw [h]; rfl
  · exact h

/-- The copies of a transfer: each leaf of the source is read, then written at its counterpart (S1 §63; B7.5, phase 2). -/
def copies (P : List Place) (V : Content) (src dst : Nat) : List Trait :=
  (footprint P src).flatMap fun l => match corr P src dst l with
    | some l' => [.read l ((V l).getD 0), .write l' ((V l).getD 0)]
    | none => []

/-- **The events of a successful operation** (B7.5; B7.23–25; B8.3).

* **The loss of the capabilities of the context** (S2 C45, L1): each operation that can take one has one event for it, at its own place. In a transfer, an O8 and a registration, it comes after their accesses, which the lost capability can justify; in a creation, after the constructions, where the parameters are yielded, and before the publication (S2 C5, phases 2 and 3; C47); in a release of a lock, before the store that publishes it (S2 C48); in a C7, before `complete`. In an operation without access, it stands for the operation. The ordinary and the atomic accesses, an acquisition, a recovery, a C8, an O5 and the pins take no capability (`loss_shown`), and have none; the marker of a gain is another one.
* A creation: the births of the new frame, the copies of the values in their order, the loss, then `spawn`, which publishes them; the first event of the created context is added by its entry.
* A C7: the ends that it causes, the loss, then `complete`.
* A registration: the write of the controller, which is not atomic (S2 C13.11, C48), then the loss. An acquisition: the read-modify-write that takes the controller, then the gain. A release: the loss of the grant, then the store that publishes it.
* A composite store: the ordinary leaves, then the atomic one, which stands for it.
* An ordinary read or write of a region with an `Atomic` leaf (S2 C36, C42): the access to this unit stands for it, at its place among the others.
* An O8 writes its leaf, then loses the right that it stores; its step has no access in the classification of S2 C36, so on an `Atomic` leaf, that is a unit, the loss stands for it. -/
def Realization.beat (ρ : Realization Θ) (c : Nat) (st st' : Shared) (d : Demand Θ) (o : Obs) : Beat := match d, o with
  | .readV _ p, .content vs | .follow _ p _, .content vs => .on (Trait.onUnit Θ) ((region st.S p).map fun l => .read l ((assoc (region st.S p) vs l).getD 0))
  | .write _ p vs, _ => .on (Trait.onUnit Θ) ((region st.S p).map fun l => .write l ((assoc (region st.S p) vs l).getD 0))
  | .observe _ p ord, .val v => match unitOf (region st.S p) with
    | some l => { main := .load l ord v }
    | none => {}
  | .store _ p ord vs, _ =>
    .of (((region st.S p).filter fun l => decide (¬ AtomicLeaf Θ.ks l)).map (fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)) ++ ((region st.S p).filter fun l => decide (AtomicLeaf Θ.ks l)).map fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0))
  | .rmw _ p ord f args, .val v => match unitOf (region st.S p) with
    | some l => { main := .update l ord v (Θ.modFn f args v) }
    | none => {}
  | .cas _ p sc fl _ _ n, .cas v b => match unitOf (region st.S p) with
    | some l => { main := if b then .update l sc v n else .load l fl v }
    | none => {}
  | .transfer _ src _ dst, _ => { Beat.of (copies st.S.P (d.conveyed st o) src dst) with after := [.loss] }
  | .install x _ p, _ => if AtomicLeaf Θ.ks p then { before := [.write p (Θ.repr x)], main := .loss } else { main := .write p (Θ.repr x), after := [.loss] }
  | .derive _ _ _, _ | .bootDerive _ _ _, _ | .release _, _ | .split _ _ _, _ => { main := .loss }
  | .endV _, _ | .free _ _, _ | .exit, _ | .bootExit, _ => { before := shuts st st', main := .loss }
  | .alloc _ _ _, _ | .enter _ _, _ | .bootEnter _ _, _ => { before := opens st st', main := .loss }
  | .launch _ _ vs, _ => { before := opens st st' ++ (vs.flatMap fun v => copies st'.S.P (d.conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss], main := .role (.spawn st.S.C.length) }
  | .finish, _ => { before := shuts st st', main := .loss, after := [.role (.complete c)] }
  | .join e, _ => { main := .role (.join e) }
  | .mutex (.create m), _ => match controllerAt Θ.L st.S m.2 with
    | some u => { main := .write u ρ.free, after := [.loss] }
    | none => { main := .loss }
  | .mutex (.acquire m _), _ => match controllerAt Θ.L st.S m.2 with
    | some u => { main := .update u ρ.orders.acq ρ.free ρ.busy, after := [.marker] }
    | none => {}
  | .mutex (.unlock m _), _ => match controllerAt Θ.L st.S m.2 with
    | some u => { before := [.loss], main := .store u ρ.orders.rel ρ.free }
    | none => { main := .loss }
  | .mutex (.recover m), _ => match controllerAt Θ.L st.S m.2 with
    | some u => { main := .store u ρ.orders.reset ρ.free }
    | none => {}
  | _, _ => {}

/-- The events of an O8, on a leaf of any class: the write of its leaf, then the loss (S2 C27, C42, C45). -/
theorem Realization.install_all {ρ : Realization Θ} {c : Nat} {st st' : Shared} {x p : Nat} {a : Nat} {o : Obs} : (ρ.beat c st st' (.install x a p) o).all = [.write p (Θ.repr x), .loss] := by
  show (if AtomicLeaf Θ.ks p then ({ before := [.write p (Θ.repr x)], main := .loss } : Beat) else { main := .write p (Θ.repr x), after := [.loss] }).all = _
  split <;> rfl

theorem Realization.install_mem {ρ : Realization Θ} {c : Nat} {st st' : Shared} {x p : Nat} {a : Nat} {o : Obs} {m : Trait} : m ∈ (ρ.beat c st st' (.install x a p) o).all ↔ m = .write p (Θ.repr x) ∨ m = .loss := by
  rw [Realization.install_all]; simp

/-- The events of an O4: its copies, then the loss. -/
theorem Realization.transfer_mem {ρ : Realization Θ} {c : Nat} {st st' : Shared} {a src a' dst : Nat} {o : Obs} {m : Trait} (h : m ∈ (ρ.beat c st st' (.transfer a src a' dst) o).all) : m ∈ (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).all ∨ m = .loss := by
  rcases List.mem_append.1 (show m ∈ (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).before ++ [(Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).main, .loss] from h) with h | h
  · exact .inl (List.mem_append_left _ h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl (List.mem_append_right _ (.head _))
    · exact .inr rfl

theorem Realization.transfer_all {ρ : Realization Θ} {c : Nat} {st st' : Shared} {a src a' dst : Nat} {o : Obs} : (ρ.beat c st st' (.transfer a src a' dst) o).all = (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).all ++ [.loss] := by
  have ha : (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).after = [] := by unfold Beat.of; split <;> rfl
  show (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).before ++ [(Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).main, .loss] = _
  unfold Beat.all; rw [ha, List.append_assoc]; rfl

theorem Realization.transfer_in {ρ : Realization Θ} {c : Nat} {st st' : Shared} {a src a' dst : Nat} {o : Obs} {m : Trait} (h : m ∈ (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).all) : m ∈ (ρ.beat c st st' (.transfer a src a' dst) o).all := by
  rw [Realization.transfer_all]; exact List.mem_append_left _ h

/-- The events of a creation, apart from the loss (S2 C5, C47): the births, the copies and the publication. -/
theorem Realization.launch_mem {ρ : Realization Θ} {c : Nat} {st st' : Shared} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {o : Obs} {m : Trait} (h : m ∈ (ρ.beat c st st' (.launch ps s vs) o).all) :
    m ∈ (opens st st' ++ vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.role (.spawn st.S.C.length)] ∨ m = .loss := by
  rcases List.mem_append.1 (show m ∈ (opens st st' ++ (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss]) ++ [.role (.spawn st.S.C.length)] from h) with h | h
  · rcases List.mem_append.1 h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr (List.mem_singleton.1 h)
  · exact .inl (List.mem_append_right _ h)

/-! ## Which operation carries a lifecycle role (S2 C28, C32) -/

theorem Beat.of_mem {l : List Trait} {m : Trait} (h : m ∈ (Beat.of l).all) : m ∈ l ∨ m = .marker := by
  unfold Beat.of Beat.all at h
  split at h
  · simp at h; exact .inr h
  · rename_i x r e
    have hl : l = r.reverse ++ [x] := by rw [← List.reverse_reverse l, e]; simp
    rw [hl]; exact .inl h

theorem stores_role {o : Option MemOrder} {l v : Nat} : (stores Θ o l v).role? = none := by unfold stores; split <;> rfl

theorem copies_role {P : List Place} {V : Content} {src dst : Nat} {m : Trait} (h : m ∈ copies P V src dst) : m.role? = none := by
  obtain ⟨l, -, h⟩ := List.mem_flatMap.1 h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · cases h

theorem opens_role {st st' : Shared} {m : Trait} (h : m ∈ opens st st' ∨ m ∈ shuts st st') : m.role? = none := by
  rcases h with h | h <;> · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl

/-- **The lifecycle roles belong to three operations** (S2 C28, C32.2–3): `spawn` to the creation of this very context, `complete` to the C7 of its own, `join` to a C8 on its target. No other operation has one. -/
theorem Realization.beat_role {ρ : Realization Θ} {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {m : Trait} (h : m ∈ (ρ.beat c st st' d o).all) {r : SyncRole Nat} (hr : m.role? = some r) :
    (r = .spawn st.S.C.length ∧ ∃ ps s vs, d = .launch ps s vs) ∨ (r = .complete c ∧ d = .finish) ∨ ∃ e, r = .join e ∧ d = .join e := by
  have none_of : ∀ {l : List Trait}, (∀ x ∈ l, x.role? = none) → m ∈ (Beat.of l).all → False := fun hl hm => by
    rcases Beat.of_mem hm with h | rfl
    · rw [hl m h] at hr; cases hr
    · cases hr
  have ends : ∀ {l : List Trait} {t : Trait}, t.role? = none → (∀ x ∈ l, x.role? = none) → m ∈ l ++ [t] → False := fun ht hl hm => by
    rcases List.mem_append.1 hm with h | h
    · rw [hl m h] at hr; cases hr
    · cases List.mem_singleton.1 h; rw [ht] at hr; cases hr
  cases d with
  | launch ps s vs =>
    refine .inl ⟨?_, ps, s, vs, rfl⟩
    have h : m ∈ (opens st st' ++ (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss]) ++ [.role (.spawn st.S.C.length)] := h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rw [opens_role (.inl h)] at hr; cases hr
        · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; rw [copies_role h] at hr; cases hr
      · cases List.mem_singleton.1 h; cases hr
    · cases List.mem_singleton.1 h; cases hr; rfl
  | finish =>
    have h : m ∈ shuts st st' ++ [.loss, .role (.complete c)] := h
    rcases List.mem_append.1 h with h | h
    · rw [opens_role (.inr h)] at hr; cases hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · cases hr
      · cases hr; exact .inr (.inl ⟨rfl, rfl⟩)
  | join e =>
    have h : m ∈ [Trait.role (.join e)] := h
    cases List.mem_singleton.1 h; cases hr; exact .inr (.inr ⟨e, rfl, rfl⟩)
  | write a p vs => exact (none_of (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) (Beat.mem_on.1 h)).elim
  | readV a p | follow a p =>
    exfalso
    cases o with
    | content vs => exact none_of (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) (Beat.mem_on.1 h)
    | _ => exact ends (l := []) rfl nofun h
  | store a p ord vs =>
    refine (none_of (fun x hx => ?_) h).elim
    rcases List.mem_append.1 hx with hx | hx <;> · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact stores_role
  | transfer a src a' dst => exact ((Realization.transfer_mem h).elim (none_of fun x hx => copies_role hx) fun e => by rw [e] at hr; cases hr).elim
  | install x a p => rcases Realization.install_mem.1 h with rfl | rfl <;> cases hr
  | endV | free | exit | bootExit => exact (ends rfl (fun x hx => opens_role (.inr hx)) h).elim
  | alloc | enter | bootEnter => exact (ends rfl (fun x hx => opens_role (.inl hx)) h).elim
  | observe a p ord =>
    exfalso
    cases o with
    | val v =>
      unfold Realization.beat at h; dsimp only at h
      split at h
      · cases List.mem_singleton.1 h; cases hr
      · cases List.mem_singleton.1 h; cases hr
    | _ => exact ends (l := []) rfl nofun h
  | rmw a p ord f args =>
    exfalso
    cases o with
    | val v =>
      unfold Realization.beat at h; dsimp only at h
      split at h
      · cases List.mem_singleton.1 h; cases hr
      · cases List.mem_singleton.1 h; cases hr
    | _ => exact ends (l := []) rfl nofun h
  | cas a p sc fl q e n =>
    exfalso
    cases o with
    | cas v b =>
      unfold Realization.beat at h; dsimp only at h
      split at h
      · cases List.mem_singleton.1 h; cases b <;> cases hr
      · cases List.mem_singleton.1 h; cases hr
    | _ => exact ends (l := []) rfl nofun h
  | mutex op =>
    exfalso
    cases op with
    | create | acquire | unlock | recover =>
      unfold Realization.beat at h; dsimp only at h
      split at h <;> simp [Beat.all] at h <;> first | (subst h; cases hr; done) | (rcases h with rfl | rfl <;> cases hr)
  | _ => exact (ends (l := []) rfl nofun h).elim

/-- What comes before the main event of an operation has no role of the lifecycle: a construction that stops there has published nothing (B7.5; S2 C28). -/
theorem Realization.before_role {ρ : Realization Θ} {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {m : Trait} (h : m ∈ (ρ.beat c st st' d o).before) : m.role? = none := by
  cases hr : m.role? with
  | none => rfl
  | some r =>
    rcases Realization.beat_role (ρ := ρ) (show m ∈ (ρ.beat c st st' d o).all from List.mem_append_left _ h) hr with ⟨-, ps, sh, vs, rfl⟩ | ⟨-, rfl⟩ | ⟨e, -, rfl⟩
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rw [opens_role (.inl h)] at hr; cases hr
        · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; rw [copies_role h] at hr; cases hr
      · cases List.mem_singleton.1 h; cases hr
    · rw [opens_role (.inr h)] at hr; cases hr
    · cases h

/-! ## The history of an execution, with its attempts (B7.14; B7.23–25) -/

/-- What happens in a history (B7.14; B7.23–25): a successful operation, with its observation and its two states; an actual attempt of a context on its pending request, with the value that its accesses read, which changes no logical state; or an operation that the program stops in its private phases, whose first `n` events are there and whose publication is not (B7.5; B7.12). An attempt and a cut are given with the history: that a success was possible proves none.

`initial` is no operation: these are the contents `ws` that the declarations give, at the start, to leaves that `V` does not follow (B1.6). No request of a control, no public step and no change of the state stands behind it. -/
inductive Happening (Θ : Contracts) where
  | initial (ws : List (Nat × Nat)) (st : Shared)
  | done (c : Nat) (d : Demand Θ) (o : Obs) (st st' : Shared)
  | tried (c : Nat) (d : Demand Θ) (v : Nat) (st : Shared)
  | begun (c : Nat) (d : Demand Θ) (o : Obs) (st st' : Shared) (n : Nat)

/-- The entry gives the initial writes (B1.6). -/
def Happening.Opens : Happening Θ → Prop
  | .initial _ _ => True
  | _ => False

instance : (x : Happening Θ) → Decidable x.Opens
  | .initial _ _ => .isTrue trivial
  | .done _ _ _ _ _ | .tried _ _ _ _ | .begun _ _ _ _ _ _ => .isFalse id

/-- The declared initial contents of the leaves of the classes `Atomic` and `Synchronized`, by increasing index, each one once (B1.6). -/
def Program.founds {X : Type} (P : Program Θ X) : List (Nat × Nat) := (List.range P.statics.length).filterMap fun l => (P.initObs l).map (l, ·)

theorem Program.mem_founds {X : Type} {P : Program Θ X} {l v : Nat} : (l, v) ∈ P.founds ↔ l < P.statics.length ∧ P.initObs l = some v := by
  unfold Program.founds
  simp only [List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, _, h', e, e'⟩ => e ▸ e' ▸ ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨l, h, v, h', rfl, rfl⟩⟩

theorem Program.founds_sorted {X : Type} {P : Program Θ X} : P.founds.Pairwise (·.1 < ·.1) :=
  List.Pairwise.filterMap _ (fun a a' h b hb b' hb' => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact h) List.pairwise_lt_range

/-- **What precedes the operations of a program** (B1.6): the sources of these contents, if it declares some. The later construction of a value, that of a lock included, is an operation, and is not here. -/
def Program.opening {X : Type} (P : Program Θ X) : Option (Happening Θ) := if P.founds = [] then none else some (.initial P.founds P.initShared)

theorem Program.opening_some {X : Type} {P : Program Θ X} {x : Happening Θ} : P.opening = some x ↔ P.founds ≠ [] ∧ x = .initial P.founds P.initShared := by
  unfold Program.opening
  split
  · rename_i h; exact ⟨nofun, fun h' => absurd h h'.1⟩
  · rename_i h; exact ⟨fun e => ⟨h, (Option.some.inj e).symm⟩, fun e => congrArg some e.2.symm⟩

/-- What stands before the operations of a program, and nothing after it (B1.6). -/
def Program.prelude {X : Type} (P : Program Θ X) (i : Nat) : Option (Happening Θ) := if i = 0 then P.opening else none

/-- The content of the leaf `l` at the start is a write (B1.6; S2 C27, C31, C38): `l` is an atomic unit, or has some byte. Without byte, the content has its source in the declaration, and no access. -/
def Realization.Material (ρ : Realization Θ) (l : Nat) : Prop := if AtomicLeaf Θ.ks l then ¬ ZeroAtomic Θ.ks l else (ρ.bytes l).len ≠ 0

instance (ρ : Realization Θ) (l : Nat) : Decidable (ρ.Material l) := by unfold Realization.Material; infer_instance

/-- **The events of what happens**, each with its context, in order (B7.23–25). The first event of a created context follows the publication of its creation. The initial writes are those of the initial context, in the order of their leaves, and are not atomic (B1.6). -/
def Realization.events (ρ : Realization Θ) : Happening Θ → List (Nat × Trait)
  | .initial ws _ => (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, .write w.1 w.2)
  | .done c d o st st' => (ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, .role (.start n))
  | .tried c d v st => (ρ.tests st d v).map (c, ·)
  | .begun c d o st st' n => ((ρ.beat c st st' d o).before.take n).map (c, ·)

/-- The chronicle of a history, finite or infinite (S2 C27): each event has its origin, an entry and a position. -/
def Realization.chronicle (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) : Chronicle Nat Nat Nat := fun i =>
  ((H i).elim [] ρ.events).mapIdx fun k e => ⟨e.1, ⟨i, k⟩, ρ.mark e.2⟩

/-- **A history on its states** (B1.1.8–9; B7.14; B7.23–25), from the state `s 0`: each operation is a success of a live context from the current state, each attempt is one of a live context, a cut is one of an operation that could be made, and it ends the history; nothing else changes the state. No attempt follows the completion of its context. The initial writes, if there are some, come before everything else, in the state of the start, where the initial context is alone (B1.6). -/
structure Unfolding (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop where
  kernel : KInvCA (s 0).S
  disjoint : DDSound Θ.ks.toK
  done : ∀ i c d o st st', H i = some (.done c d o st st') → st = s i ∧ st' = s (i + 1) ∧ st.S.Live c ∧ ∃ w, Succ c d st o w st'
  tried : ∀ i c d v st, H i = some (.tried c d v st) → st = s i ∧ s (i + 1) = s i ∧ st.S.Live c
  begun : ∀ i c d o st st' n, H i = some (.begun c d o st st' n) → st = s i ∧ s (i + 1) = s i ∧ st.S.Live c ∧ (∃ w, Succ c d st o w st') ∧ ∀ j, i < j → H j = none
  idle : ∀ i, H i = none → s (i + 1) = s i
  initial : ∀ i ws st, H i = some (.initial ws st) → i = 0 ∧ st = s i ∧ s (i + 1) = s i ∧ (∃ statics, (s i).S = SC.ofS3 (S3.init statics)) ∧ (∀ w ∈ ws, w.1 < (s i).S.P.length) ∧ ws.Pairwise (·.1 < ·.1)

namespace Unfolding
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ}

/-- One entry: a success, or no change. -/
theorem step (h : Unfolding H s) (i : Nat) : (∃ c d o w, H i = some (.done c d o (s i) (s (i + 1))) ∧ Succ c d (s i) o w (s (i + 1))) ∨ s (i + 1) = s i ∧ ∀ c d o st st', H i ≠ some (.done c d o st st') := by
  cases hi : H i with
  | none => exact .inr ⟨h.idle i hi, nofun⟩
  | some e =>
    cases e with
    | done c d o st st' =>
      obtain ⟨rfl, rfl, -, w, hs⟩ := h.done i c d o st st' hi
      exact .inl ⟨c, d, o, w, rfl, hs⟩
    | initial ws st => exact .inr ⟨(h.initial i ws st hi).2.2.1, nofun⟩
    | tried c d v st => exact .inr ⟨(h.tried i c d v st hi).2.1, nofun⟩
    | begun c d o st st' n => exact .inr ⟨(h.begun i c d o st st' n hi).2.1, nofun⟩

theorem kernels (h : Unfolding H s) : ∀ i, KInvCA (s i).S
  | 0 => h.kernel
  | i + 1 => by
    rcases h.step i with ⟨c, d, o, w, -, hs⟩ | ⟨e, -⟩
    · exact lrun_kInvCA h.disjoint (succ_trace hs).restricted.run (h.kernels i)
    · rw [e]; exact h.kernels i

/-- The contexts only grow in number, and a completion stays (S2 C2, C7). -/
theorem lives (h : Unfolding H s) {i j : Nat} (hij : i ≤ j) : (s i).S.C.length ≤ (s j).S.C.length ∧ ∀ c, lifeOf (s i).S c = some .done → lifeOf (s j).S c = some .done := by
  induction hij with
  | refl => exact ⟨Nat.le_refl _, fun _ h => h⟩
  | @step j _ ih =>
    rcases h.step j with ⟨c, d, o, w, -, hs⟩ | ⟨e, -⟩
    · refine ⟨Nat.le_trans ih.1 (by rw [succ_created hs]; exact Nat.le_add_right _ _), fun c' hc => ?_⟩
      exact (lrun_done (succ_trace hs).restricted.run c').2 (.inl (ih.2 c' hc))
    · rw [e]; exact ih

/-- An event of the chronicle is one of its entry, with its context, its origin and its attributes. -/
theorem _root_.Ern.ControlFlow.Realization.event {H : Nat → Option (Happening Θ)} {ρ : Realization Θ} : ∀ (e : (ρ.chronicle H).Ev), ∃ x, H e.1 = some x ∧ ∃ hk : e.2.1 < (ρ.events x).length, ((ρ.chronicle H) e.1)[e.2.1] = ⟨(ρ.events x)[e.2.1].1, ⟨e.1, e.2.1⟩, ρ.mark (ρ.events x)[e.2.1].2⟩ := by
  rintro ⟨i, ⟨k, hk⟩⟩
  cases hi : H i with
  | none => exact absurd hk (by simp [Realization.chronicle, hi])
  | some x =>
    have hk' : k < (ρ.events x).length := by simpa [Realization.chronicle, hi] using hk
    exact ⟨x, rfl, hk', by simp [Realization.chronicle, hi]⟩

theorem _root_.Ern.ControlFlow.Realization.event_role {H : Nat → Option (Happening Θ)} {ρ : Realization Θ} : ∀ (e : (ρ.chronicle H).Ev) x (_ : H e.1 = some x) (hk : e.2.1 < (ρ.events x).length), ((ρ.chronicle H).bare ρ.bytes).sync? e = ((ρ.events x)[e.2.1].2).role? := by
  intro e x hx hk
  obtain ⟨x', hx', hk', he⟩ := Realization.event e
  cases hx.symm.trans hx'
  have he : ((ρ.chronicle H).bare ρ.bytes).ev e = ⟨(ρ.events x)[e.2.1].1, ⟨e.1, e.2.1⟩, ρ.mark (ρ.events x)[e.2.1].2⟩ := he
  unfold Graph.sync?; rw [he]
  generalize (ρ.events x)[e.2.1] = m
  obtain ⟨_, m⟩ := m
  cases m with
  | read l v | write l v => by_cases h : OneUnit Θ l <;> simp [Realization.mark, h, Trait.role?]
  | _ => rfl

/-- **A lifecycle role is one of a successful operation, or the `start` of a creation** (S2 C28). -/
theorem roles (h : Unfolding H s) : ∀ (e : (ρ.chronicle H).Ev) (r : SyncRole Nat), ((ρ.chronicle H).bare ρ.bytes).sync? e = some r →
    ∃ c d o w, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) ∧ Succ c d (s e.1) o w (s (e.1 + 1)) ∧
      ((e.2.1 < ((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all).length ∧ ((r = .spawn (s e.1).S.C.length ∧ ∃ ps s vs, d = .launch ps s vs) ∨ (r = .complete c ∧ d = .finish) ∨ ∃ e, r = .join e ∧ d = .join e)) ∨
        (((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all).length ≤ e.2.1 ∧ ∃ n, d.fresh (s e.1).S = some n ∧ r = .start n)) := by
  intro e r hr
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  rw [Realization.event_role e x hx hk] at hr
  cases x with
  | initial ws st =>
    exfalso
    obtain ⟨w, -, e'⟩ := List.mem_map.1 (show _ ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
    rw [← e'] at hr; cases hr
  | tried c d v st =>
    exfalso
    have := List.getElem_mem hk
    obtain ⟨m, hm, e'⟩ := List.mem_map.1 (show _ ∈ (ρ.tests st d v).map (c, ·) from this)
    obtain ⟨u, o, hmo, -⟩ := ρ.loads st d v m hm
    rw [← e', hmo] at hr; cases hr
  | begun c d o st st' n =>
    exfalso
    obtain ⟨m, hm, e'⟩ := List.mem_map.1 (show _ ∈ ((ρ.beat c st st' d o).before.take n).map (c, ·) from List.getElem_mem hk)
    rw [← e', Realization.before_role (List.mem_of_mem_take hm)] at hr; cases hr
  | done c d o st st' =>
    obtain ⟨e₁, e₂, -, w, hs⟩ := h.done _ _ _ _ _ _ hx
    subst e₁; subst e₂
    refine ⟨c, d, o, w, hx, hs, ?_⟩
    have hk' : e.2.1 < ((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s e.1).S).toList.map fun n => (n, Trait.role (.start n))).length := hk
    have hr : (((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s e.1).S).toList.map fun n => (n, Trait.role (.start n)))[e.2.1]'hk').2.role? = some r := hr
    rcases Nat.lt_or_ge e.2.1 ((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all).length with hlt | hge'
    · refine .inl ⟨hlt, ?_⟩
      rw [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map] at hr
      exact Realization.beat_role (List.getElem_mem hlt) hr
    · refine .inr ⟨hge', ?_⟩
      rw [List.getElem_append_right (by rw [List.length_map]; exact hge')] at hr
      have hm := List.getElem_mem (l := (d.fresh (s e.1).S).toList.map fun n => (n, Trait.role (.start n))) (n := e.2.1 - ((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all.map (c, ·)).length) (by rw [List.length_append] at hk'; rw [List.length_map] at hk' ⊢; omega)
      obtain ⟨n, hn, e'⟩ := List.mem_map.1 hm
      rw [← e'] at hr
      cases hr
      exact ⟨n, by simpa using hn, rfl⟩

/-- **The lifecycle edges go forward** (S2 C32.2–3; B7.26, B7.27): the `start` of a context follows its `spawn`, which one creation has published, and each observed completion precedes its observation. -/
theorem sound (h : Unfolding H s) (hr : ∀ r u, ((ρ.chronicle H).bare ρ.bytes).ReadOn r u → ∃ w, (ρ.chronicle H).Before w r ∧ ((ρ.chronicle H).bare ρ.bytes).ModOn w u ∧ (∀ x, (ρ.chronicle H).Before w x → (ρ.chronicle H).Before x r → ¬ ((ρ.chronicle H).bare ρ.bytes).ModOn x u) ∧ ∃ v, ((ρ.chronicle H).bare ρ.bytes).valW w = some v ∧ ((ρ.chronicle H).bare ρ.bytes).valR r = some v) : (ρ.chronicle H).Sound ρ.bytes := by
  have roles := h.roles (ρ := ρ)
  refine ⟨fun a b c ha hb => ?_, fun a b c ha hb => ?_, hr⟩
  · obtain ⟨c₁, d₁, o₁, w₁, h₁, hs₁, hr₁⟩ := roles a _ ha
    obtain ⟨c₂, d₂, o₂, w₂, h₂, hs₂, hr₂⟩ := roles b _ hb
    obtain ⟨ha₁, ps, sh, vs, rfl, rfl⟩ : a.2.1 < ((ρ.beat c₁ (s a.1) (s (a.1 + 1)) d₁ o₁).all).length ∧ ∃ ps sh vs, d₁ = .launch ps sh vs ∧ c = (s a.1).S.C.length := by
      rcases hr₁ with ⟨h, ⟨e, ps, sh, vs, hd⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩
      · cases e; exact ⟨h, ps, sh, vs, hd, rfl⟩
      · cases e
      · cases e
      · cases e
    obtain ⟨hb₁, hn⟩ : ((ρ.beat c₂ (s b.1) (s (b.1 + 1)) d₂ o₂).all).length ≤ b.2.1 ∧ d₂.fresh (s b.1).S = some (s a.1).S.C.length := by
      rcases hr₂ with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨h, n, hn, e⟩
      · cases e
      · cases e
      · cases e
      · cases e; exact ⟨h, hn⟩
    obtain ⟨ps', sh', vs', rfl⟩ : ∃ ps s vs, d₂ = .launch ps s vs := by cases d₂ <;> first | exact ⟨_, _, _, rfl⟩ | cases hn
    have hlen : (s b.1).S.C.length = (s a.1).S.C.length := Option.some.inj hn
    rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact .inl hlt
    · refine .inr ⟨heq, ?_⟩
      obtain ⟨i, ka⟩ := a
      obtain ⟨j, kb⟩ := b
      cases heq
      cases h₁.symm.trans h₂
      exact Nat.lt_of_lt_of_le ha₁ hb₁
    · have h₃ := (h.lives (show b.1 + 1 ≤ a.1 from hgt)).1
      rw [succ_created hs₂] at h₃
      simp [Demand.Creates] at h₃
      omega
  · obtain ⟨c₁, d₁, o₁, w₁, h₁, hs₁, hr₁⟩ := roles a _ ha
    obtain ⟨c₂, d₂, o₂, w₂, h₂, hs₂, hr₂⟩ := roles b _ hb
    obtain ⟨rfl, rfl⟩ : c₁ = c ∧ d₁ = .finish := by
      rcases hr₁ with ⟨-, ⟨e, -⟩ | ⟨e, hd⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩
      · cases e
      · cases e; exact ⟨rfl, hd⟩
      · cases e
      · cases e
    obtain rfl : d₂ = .join c₁ := by
      rcases hr₂ with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, hd⟩⟩ | ⟨-, _, -, e⟩
      · cases e
      · cases e
      · cases e; exact hd
      · cases e
    refine .inl (Nat.lt_of_not_le fun hle => ?_)
    -- an observed context has ended, and an ended one makes no C7
    have hd : lifeOf (s b.1).S c₁ = some .done := by
      have := (kout_ok hs₂.1 hs₂.2.2.1).2.1
      have : OptP ((s b.1).S.C[c₁]?) (fun x => x.life = .done) False := this
      unfold lifeOf
      cases hc : (s b.1).S.C[c₁]? with
      | none => rw [hc] at this; exact this.elim
      | some x => rw [hc] at this; exact congrArg some this
    have hd' := (h.lives hle).2 c₁ hd
    obtain ⟨-, ⟨f, p, hf, -⟩, -⟩ := finish_effect (h.kernels a.1) hs₁
    exact not_live_of_done hd' (SC.live_of_stk (by rw [hf]; nofun))

end Unfolding

end Ern.ControlFlow
