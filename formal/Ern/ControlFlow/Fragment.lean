import Ern.ControlFlow.Discreet
import Ern.ControlFlow.Precedence
import Ern.ControlFlow.Composed
import Ern.ControlFlow.Departure

/-!
# The programs of the composition, and the contracts that it relies on (B8.4; B8.7; B1.5; B1.7)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5, B1.7, B4.5.1, B5.9.1, B7.1, B8.4 and B8.7. Three things are kept apart.

1. **The acceptance** (`Accepted`): the third judgment for the concurrent program on the typed machine, with the terms and the domains of the judgment explicit (`Judging`), and the conditions of formation on the identities that the text names.
2. **The contracts of others**: `Blind`, for the pure and the modifying operations (Specs 4, 5 and 7); `Represents`, for the types (Specs 4 and 8); `Excludes`, for the named protocols of the `Synchronized` leaves (Specs 4 and 10); `Realization.Lawful`, for a realization (Spec 10 and the realization, under OB-C04, OB-C05, OB-C19, OB-C20). Each one is a law of its own interface: none is on a program, an execution, a graph or a safety property. The premise `DDSound` is in the entry contract.
3. **The fragment** (`Fragment`): conditions of formation on the text of the program and on the declared classes of the leaves. They are a choice of this reconstruction: they change no rule of admission, and a program outside of them is not refused. Without extension head by its type. `Single` is another domain, that of the projection to one event for each step.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## The acceptance (B1.7; B7.1) -/

/-- **What a program with several contexts is judged with** (B1.7; B7.1), the `Γ` of the third judgment: the public terms, that is the contracts of the tasks, the common invariant, the guarantee and the tolerance of the entry; and, for each family of created contexts, the domain of facts of the judgment, whose table gives each function its public contract. The implementations are those of the program. -/
structure Judging (Θ : Contracts) where
  terms : Concert Θ Empty
  domain : Roster → Dom Θ Empty

/-- **`Accepted(Γ, P)`** (B1.7; B4.5.1; B5.9.1; B7.1; B8.4), on the typed machine: the third judgment for the concurrent program; the literals and the bindings of its text name identities that exist, or those of their own frame; and the status that it delivers is at places that exist. -/
structure Accepted {Θ : Contracts} (Γ : Judging Θ) (P : Program Θ Empty) : Prop where
  safe : SafeConcurrent Γ.terms Γ.domain (Ext.empty Θ) .typed P
  grounded : P.Grounded
  status : P.StatusIn

/-! ## The contracts of the operations (B1.5; B8.7) -/

/-- The renaming moves the result of a projection as the place that it is taken from (S1 §40, §63.2): inside one value, the places keep their distances. -/
def Relabel.Carries (φ : Relabel) (vs : List LVal) (v : LVal) : Prop := ∀ t ∈ v.designs, ∃ u ∈ vs.flatMap LVal.designs, t.1 = u.1 ∧ u.2 ≤ t.2 ∧ φ.place t.2 = φ.place u.2 + (t.2 - u.2)

/-- **The declared operations do not read the identities** (B1.5; B8.7; Specs 4, 5 and 7): the domain and the result of a pure operation go with a renaming of the designations, the projections inside a value included; and the domain, the computed value and the result of a modification do not depend on it. It is a law of the operations, for every renaming, whatever the program is. -/
structure Blind (Θ : Contracts) : Prop where
  pureDom : ∀ (φ : Relabel) f vs, Θ.pureDom f vs → Θ.pureDom f (vs.map φ.val)
  pureFn : ∀ (φ : Relabel) f vs, Θ.pureDom f vs → φ.Carries vs (Θ.pureFn f vs) → Θ.pureFn f (vs.map φ.val) = φ.val (Θ.pureFn f vs)
  modDom : ∀ (φ : Relabel) f vs, Θ.modDom f vs → Θ.modDom f (vs.map φ.val)
  modFn : ∀ (φ : Relabel) f vs v, Θ.modDom f vs → Θ.modFn f (vs.map φ.val) v = Θ.modFn f vs v
  modRes : ∀ (φ : Relabel) f vs v v', Θ.modDom f vs → Θ.modRes f (vs.map φ.val) v v' = φ.val (Θ.modRes f vs v v')

/-- **What the types owe to the observations of the leaves that `V` does not follow** (B1.1.5; B1.4.6–8; B3.9.1; P36; Specs 4 and 8): the passive representation of an authority is a value of the type of such a leaf, and on the values of the type the raw comparison is the typed one. It is a law of the declarations, whatever the program is. -/
structure Represents (Θ : Contracts) : Prop where
  stored : ∀ x l, ¬ Ordinary Θ l → Θ.Valid l (Θ.repr x)
  compared : ∀ l q e v, Θ.cmpDom q e → Θ.Valid l v → (Θ.Match .raw q e v ↔ Θ.Match .typed q e v)

/-- The authority `a` gives the context `c` a capability on the leaf `l` (S2 C43). -/
def Capable (st : SC × SyncReg × ArenaReg) (c a l : Nat) : Prop := ∃ m, CapAttr st.1 st.2.1 c a m ∧ MemoryModel.Access.Allows (effective st.1.flat a l) m

/-- **The named protocols exclude one another** (B7.22; P37; S2 C35, C44–C46, C51.2(d); Specs 4 and 10): in no state of the kernel that satisfies `WF3`, `Inv3` and `ConcurrentWF` (S2 C20), reached by the program or not, the protocol of a `Synchronized` leaf is established for the access of two contexts at once, each one by an authority that gives it a capability there. A protocol without this law is outside. -/
def Excludes (Θ : Contracts) : Prop := ∀ (st : SC × SyncReg × ArenaReg) (c d a b l : Nat), ConcurrentWF st.1 → Inv3C st.1 → c ≠ d → Θ.ks.SharedDiscipline l = some .synchronized → Capable st c a l → Capable st d b l →
  ¬ (Θ.Protocol st c a l ∧ Θ.Protocol st d b l)

/-! ## The contract of a realization (B7.21; B7.23–25; S2 C40, C48–C50) -/

/-- **What a realization owes to the protocol of the locks, to the attempts and to the disposition of the storage** (B7.21–25; B8.7; P37; S2 C16–C18, C30, C38, C40, C48, C50):

* `acquires`, `releases`, `resets`: the acquisition is at least an `acquire`, and what puts the lock at disposal, by a release or by a recovery, at least a `release`; `published`: these publications are atomic stores, so their orders are in the row of the stores (S2 C40), and `acq_rel` is not;
* `states`, `typed`: the available state is not the occupied one, and both are values of the type of a controller;
* `probes`: an attempt that does not succeed reads the controller of the lock that is asked for, and nothing else; the attempt of a C8 makes no access. Its order is legal (`Realization.loads`);
* `apart`: the bytes of two distinct leaves do not meet, so there is no reuse to order; `sized`: an atomic unit has some bytes. -/
structure Realization.Lawful {Θ : Contracts} (ρ : Realization Θ) : Prop where
  acquires : AcquireOrder ρ.orders.acq
  releases : ReleaseOrder ρ.orders.rel
  resets : ReleaseOrder ρ.orders.reset
  published : StoreOrderOK ρ.orders.rel ∧ StoreOrderOK ρ.orders.reset
  states : ρ.free ≠ ρ.busy
  probes : ∀ st d v, ∀ t ∈ ρ.tests st d v, ∃ m s u o, d = .mutex (.acquire m s) ∧ controllerAt Θ.L st.S m.2 = some u ∧ t = .load u o v
  typed : ∀ S m u, controllerAt Θ.L S m = some u → AtomicLeaf Θ.ks u → Θ.Valid u ρ.free ∧ Θ.Valid u ρ.busy
  apart : ∀ l l', l ≠ l' → ¬ (ρ.bytes l).Inter (ρ.bytes l')
  sized : ∀ l, AtomicLeaf Θ.ks l → ¬ ZeroAtomic Θ.ks l → (ρ.bytes l).len ≠ 0

/-- The reference realization satisfies them, where the numbers of its two states are values of the `Atomic` leaves. -/
theorem reference_lawful {Θ : Contracts} (h : ∀ l, AtomicLeaf Θ.ks l → Θ.Valid l 0 ∧ Θ.Valid l 1) : (reference Θ).Lawful where
  acquires := .inl rfl
  releases := .inl rfl
  resets := .inl rfl
  published := ⟨trivial, trivial⟩
  states := Nat.zero_ne_one
  typed _ _ u _ hu := h u hu
  probes st d v t ht := by
    unfold reference at ht; dsimp only at ht
    split at ht
    · rename_i m s
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact ⟨m, s, u, .relaxed, rfl, mem_toList.1 hu, rfl⟩
    · cases ht
  apart _ _ hn := reference_bytes hn
  sized _ _ _ := Nat.one_ne_zero

/-! ## The fragment (B8.4) -/

section
variable {Θ : Contracts}

/-- **The fragment of the composition** (B8.4), on the text of the program and on the declared classes and types of the leaves:

* `discreet`: what a context can learn of the numbers of the fresh identities (B1.5): only the initial context creates contexts and pins storage, and so on (`Program.Discreet`);
* `status`: the authorities of the status that the entry delivers exist when its code starts, as its places (`Program.StatusIn`);
* `observed`: the leaves of the classes `Atomic` and `Synchronized` are among the statics and the locals of the entry: the class of a leaf does not depend on the number of a fresh one, and each C5, whose destination is fresh, carries ordinary leaves (`HXfer`);
* `carried`: if the text has an O4, two of these leaves have distinct declared types: so no O4 carries one (`HXfer`). -/
structure Fragment (B : Bounds) (P : Program Θ Empty) : Prop where
  discreet : P.Discreet B
  status : ∀ t, P.status = some t → P.scope.auth t.a ∧ P.scope.auth t.r
  observed : ∀ l, ¬ Ordinary Θ l → P.scope.place l
  carried : B.moves = true → ∀ l l', ¬ Ordinary Θ l → ¬ Ordinary Θ l' → Θ.ty l = Θ.ty l' → l = l'

/-- **The programs whose steps have one representative** (B8.3; S2 C31, C38): no place of the start has two `Atomic` leaves, and none is of size zero, so no operation reaches two atomic units. This is the domain of the projection to the inherited trace, and no condition of the fragment. The places of the start are those of the state where the code of the entry begins. -/
structure Single (P : Program Θ Empty) : Prop where
  sized : ∀ l, ¬ ZeroAtomic Θ.ks l
  once : ∀ p < P.statics.length + P.locals.length, ((footprint (enterP (S3.init P.statics) P.locals) p).filter fun l => decide (AtomicLeaf Θ.ks l)).length ≤ 1

end

end Ern.ControlFlow
