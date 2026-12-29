import Ern.ControlFlow.State

/-!
# Local results, contents and operation interfaces (B1.1.4–6)

* control-local values and passive designations (`LVal`, B1.1.4);
* the external contracts as parameters (`Contracts`, B1.1.6, B1.4.6–8; B8.7): the kernel contract,
  the local types and pure operations, the typed and raw value domains, the modification and
  comparison families, the end contract and the passive representation of an authority. They are
  hypotheses; none states the legality of a request or the safety of a program;
* the content domain and `StoredInv` with its four components (`VInvO`, `StoredRepr`,
  `StoredUnique`, `HolderInit`; B1.1.5, B3.9.1);
* the interface of an operation (`Iface`) and the laws `IF-01`, `IF-02` and `IF-05` (B1.1.6).
  `IF-03` and `IF-04` concern named operations and are stated in `Waiting`.

**Which authorities `StoredInv` counts.** The stored ones (`HeldBy`): active, derived and held by a
place. A root is never stored (S1 §65.1), and B3.9.1 (rows O8 and O3) speaks of the installed access.
The roots of dynamic storage that a place owns (S1 §71) are not counted: O14 asks its owner neither
to be `Init` nor to own a single root.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- A control-local value (B1.1.4): self-contained passive data, or a passive designation of the
place `p` with the identity `a` of the authority named for its later exercise. The authority itself
stays in `S_C` with its holder. `desigs` is the result of O2 (S1 §61): one designation for each region, in
the declared order. Completion without a value is the absence of a result (`Option LVal`). -/
inductive LVal where
  | data (vs : List Nat)
  | desig (a p : Nat)
  | desigs (l : List (Nat × Nat))
deriving DecidableEq, Repr

/-- The two local machines of B1.8: raw structural observations, or typed ones. -/
inductive Mach where
  | raw
  | typed
deriving DecidableEq, Repr

/-- The point at which an end is checked, `Γ` (B2.3.2): the acting context and the shared components before
the operation. -/
structure EndPoint where
  ctx : Nat
  st : Shared

/-- The value or typed part that ends, `p` (B2.3.2): its place, and its leaves with their contents. At the
release of an authority that a frame holds, the carrier is the authority itself (B3.7.3). -/
inductive EndPart where
  | place (q : Nat) (leaves : List (Nat × Option Nat))
  | authority (a : Nat)
deriving DecidableEq, Repr

/-- The boundary of an end with its operation, `k` (B2.3.2): O12 or O13 on a designated place, the exit
O7 of an invocation, or the O3 of an authority, insofar as it abandons the responsibility of its carrier
(B3.5.1, B3.7.3). -/
inductive Boundary where
  | endV (p : Nat)
  | free (p : Nat)
  | exit
  | release (a : Nat)
deriving DecidableEq, Repr

/-- What an actual operation did, without the parameters `Θ` (B2.3.2; B5.6.4): its public labels, with their context, their identities, their regions and their
observed values (B1.1.8–9), and the content that it established on each leaf that it wrote. The local forms `value` and `pure` have neither. It is the vocabulary in which the
contract of a type names the operations of its protocol. -/
structure Performed where
  labels : List Label := []
  written : List (Nat × Nat) := []

/-- The external contracts of the represented forms (B1.1.6, B1.4.2–8; B8.7), the parameters `Θ` of
B1.1.1–3 other than the declarations. -/
structure Contracts where
  /-- The kernel contract with its companion shared-mutation contract (S1 §48; S2 C35). -/
  ks : KShared
  /-- Field positions of the reference mutex (S2 C12). -/
  L : MutexLayout
  /-- The provider metadata datum of S2 C22.4 (B1.1.6). -/
  pm : ProviderMeta
  /-- Local types (B1.1.4). -/
  LTy : Type
  /-- Admissibility of a control-local value under its type contract (B1.1.4). -/
  LocalOK : LTy → LVal → Prop
  /-- Declared pure operations (B1.4.6, B1.7 row `value`, `local`). -/
  PureOp : Type
  /-- Proved or checked domain of a pure operation (B1.4.6). -/
  pureDom : PureOp → List LVal → Prop
  /-- Result of a pure operation on its domain (B1.4.6). -/
  pureFn : PureOp → List LVal → LVal
  /-- The type contract of that result (B1.1.4, B1.4.2–5 row `EvalLocal`). -/
  pureTy : PureOp → LTy
  /-- `Valid l v`: `v` belongs to `ValidValues` of the type of leaf `l` (B1.4.6–8; S1 §66.3). -/
  Valid : Nat → Nat → Prop
  /-- `RawOK l v`: the raw decoding relation of leaf `l` admits `v` (B1.4.6–8, B1.8). Independent of
  `Valid`. -/
  RawOK : Nat → Nat → Prop
  /-- The declared type of a leaf (S1 §40; B3.9.1), as a code. -/
  ty : Nat → Nat
  /-- Two leaves of one declared type have the same valid values and the same raw decoding. -/
  ty_law : ∀ l l', ty l = ty l' → ∀ v, (Valid l v ↔ Valid l' v) ∧ (RawOK l v ↔ RawOK l' v)
  /-- Declared modifications of an unconditional RMW (B1.4.6–8). -/
  ModOp : Type
  /-- Domain of the evaluated operands of a modification (B1.4.6–8). -/
  modDom : ModOp → List LVal → Prop
  /-- `Modify_r` (B1.4.6–8), total on the observed values. -/
  modFn : ModOp → List LVal → Nat → Nat
  /-- The result of an unconditional RMW from the observed and the computed value (B1.4.6–8). -/
  modRes : ModOp → List LVal → Nat → Nat → LVal
  /-- The comparison family `K` (B1.4.6–8). -/
  CmpOp : Type
  /-- The comparison contract admits the expected value (B1.4.6–8). -/
  cmpDom : CmpOp → Nat → Prop
  /-- `Match_K expected observed` (B1.4.6–8). The raw machine has its own declared interpretation. -/
  Match : Mach → CmpOp → Nat → Nat → Prop
  /-- `Strong_K` (B1.4.6–8). -/
  Strong : CmpOp → Prop
  /-- `Protocol st c a l`: the named protocol on which an access of context `c` through the authority
  `a` to the Synchronized leaf `l` relies is established in the state `st` (B1.4.6–8). -/
  Protocol : SC × SyncReg × ArenaReg → Nat → Nat → Nat → Prop
  /-- `EndAdmissible_T(Γ, p, k)` (B2.3.2): the termination contract admits the end of the value or typed part
  `p` at the boundary `k`, with the facts established at the point. Its content belongs to
  Specification 4. -/
  EndAdmissible : EndPoint → EndPart → Boundary → Prop
  /-- `Discharges x st st' q`: the operation `x`, from the state `st` to the state `st'`, is one by which the protocol of the resource at `q` ends its duty (B2.3.2; B5.6.4: "Mutation is
  not proof of discharge"; B6.8.3). It is a declaration of the type of the resource, as `EndAdmissible`, fixed for the whole program: no function, contract of a function nor
  judgment chooses it. Its content belongs to Specification 4. -/
  Discharges : Performed → Shared → Shared → Nat → Prop
  /-- `Depends c st q x`: at an O5 of context `c`, the anchor `x` represents a real dependency of the rights
  or of the storage of the result in `q` (S1 §64.2; B3.2.2). It is a declared contract of the operation that
  produced the result; the kernel does not check it. -/
  Depends : Nat → Shared → Nat → Nat → Prop
  /-- The passive representation of the authority of a given identity (B1.1.5). -/
  repr : Nat → Nat

/-- The termination contract that reads the place only (B2.3.2): neither the facts, nor the content. It
concerns the ends of places: it admits every release (B3.7.3). -/
def endByPlace (ok : Nat → Prop) : EndPoint → EndPart → Boundary → Prop
  | _, _, .release _ => True
  | _, .place q _, _ => ok q
  | _, .authority _, _ => True

variable (Θ : Contracts)

/-! ## The content domain and `StoredInv` (B1.1.5, B3.9.1) -/

/-- A leaf outside the Atomic and Synchronized observation classes (B1.1.5; S2 C35). -/
def Ordinary (l : Nat) : Prop :=
  ¬ AtomicLeaf Θ.ks l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized

instance (l : Nat) : Decidable (Ordinary Θ l) := by unfold Ordinary; infer_instance

/-- The leaves to which the reference representation assigns a content (B1.1.5): the usable,
initialized ordinary leaves. -/
def ContentLeaf (S : SC) (l : Nat) : Prop :=
  isLeaf S.P l ∧ S.flat.Usable l ∧ S.I l = .init ∧ Ordinary Θ l

instance (S : SC) (l : Nat) : Decidable (ContentLeaf Θ S l) := by
  unfold ContentLeaf; infer_instance

/-- Authority `a` is stored in the place `q`: active, derived and held by `q` (B1.1.5; B3.9.1;
S1 §65.1). These are the authorities that `StoredInv` counts. -/
def HeldBy (S : SC) (a q : Nat) : Prop :=
  ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧
    y.holder = .place q

/-- `HeldBy` on the entry of `A` (decision procedure). -/
theorem heldBy_iff {S : SC} {a q : Nat} : HeldBy S a q ↔ OptP (S.A[a]?) (fun y =>
    y.active = true ∧ y.origin ≠ none ∧ y.holder = .place q) False := by
  unfold HeldBy
  cases S.A[a]? with
  | none => simp [OptP]
  | some y => simp [OptP]

instance (S : SC) (a q : Nat) : Decidable (HeldBy S a q) := decidable_of_iff _ heldBy_iff.symm

/-- `StoredInv` (B1.1.5; B3.9.1; `B1-R02`): its four components, on the shared components. -/
structure StoredInv (st : Shared) : Prop where
  /-- `VInvO`: `V` is defined exactly on the content leaves (B1.1.5; B1.4.5 for the removal of
  unusable or no longer initialized leaves). -/
  vInvO : ∀ l, st.V l ≠ none ↔ ContentLeaf Θ st.S l
  /-- `StoredRepr`: a content leaf that holds a stored authority contains its passive
  representation. -/
  storedRepr : ∀ a l, HeldBy st.S a l → ContentLeaf Θ st.S l → st.V l = some (Θ.repr a)
  /-- `StoredUnique`: a place holds at most one stored authority. -/
  storedUnique : ∀ a b q, HeldBy st.S a q → HeldBy st.S b q → a = b
  /-- `HolderInit`: the leaves of a place that holds a stored authority are `Init`. -/
  holderInit : ∀ a q, HeldBy st.S a q → ∀ l ∈ footprint st.S.P q, st.S.I l = .init

/-! ## Operation interfaces and their laws (B1.1.6) -/

/-- The actual observation of an operation (B1.4.6–8): none for a nonobserving operation, the contents
of the leaves of the resolved region for an ordinary read, the value of the read component of an
Atomic operation, or the pair of B1.4.6–8 for a comparison (`true` for success). Its admissible
values are indexed by the request and the state, hence by the resolution (`Iface.Adm`; B1.1.7). -/
inductive Obs where
  | none
  | content (vs : List Nat)
  | val (v : Nat)
  | cas (v : Nat) (b : Bool)
deriving DecidableEq, Repr

/-- The result edge of a successful operation (B1.2): the normal edge, or the failure branch of a
legal conditional CAS. -/
inductive Edge where
  | normal
  | casFailure
deriving DecidableEq, Repr

/-- What a successful transition of a request yields (B1.2, B1.7 last row): the completion of the
form on an edge with its result, if any, or the next request of a declared compound form. -/
inductive Yield (R : Type) where
  | done (k : Edge) (res : Option LVal)
  | more (r : R)

/-- The interface of the operations of requests `R` (B1.1.6), each condition read on the acting
context, the request and the state before the transition.

* `Legal`: the independent legality of the request (B1.2, row `reject`);
* `Enabled`: a legal request that is not enabled waits (B1.2, last row);
* `Fails`: the declared recoverable failure, at fixed availability (B1.2, row `fail`);
* `Adm`: the structurally admissible observations, for each machine of B1.8;
* `Succ`: the declared success relation;
* `FailTo`: the declared contract of a recoverable failure. -/
structure Iface (R : Type) where
  Legal : Nat → R → Shared → Prop
  Enabled : Nat → R → Shared → Prop
  Fails : Nat → R → Shared → Prop
  Adm : Mach → Nat → R → Shared → Obs → Prop
  Succ : Nat → R → Shared → Obs → Yield R → Shared → Prop
  FailTo : Nat → R → Shared → Shared → Prop

namespace Iface

variable {R : Type} (I : Iface R)

/-- Success is declared only for legal, enabled requests outside the declared failure: the three
conditions, which read no observation, account for every successful transition (B1.1.6, B1.2). -/
def Sound : Prop := ∀ c r st o w st', I.Succ c r st o w st' →
  I.Legal c r st ∧ I.Enabled c r st ∧ ¬ I.Fails c r st

/-- `IF-01` (B1.1.6): whether a request succeeds does not depend on which admissible observation is
made. The result may depend on it. -/
def IF01 (m : Mach) : Prop := ∀ c r st o o', I.Adm m c r st o → I.Adm m c r st o' →
  ((∃ w st', I.Succ c r st o w st') ↔ ∃ w st', I.Succ c r st o' w st')

/-- `IF-02` (B1.1.6): every structurally admissible observation of an enabled legal request has a
successor in the declared success relation. A request in its declared failure class has the contract
`FailTo` and no success; the premise on `Fails` states this distinction and is vacuous for an
interface without declared failure. -/
def IF02 (m : Mach) : Prop := ∀ c r st o, I.Legal c r st → I.Enabled c r st → ¬ I.Fails c r st →
  I.Adm m c r st o → ∃ w st', I.Succ c r st o w st'

/-- `IF-05` (B1.1.6): the observation domain of a legal request is inhabited. -/
def IF05 (m : Mach) : Prop := ∀ c r st, I.Legal c r st → ∃ o, I.Adm m c r st o

/-- A functional transition contract (B1.1.7): the request, the state and the actual observation
determine what the transition yields and the state after it. -/
def Functional : Prop := ∀ c r st o w w' st₁ st₂,
  I.Succ c r st o w st₁ → I.Succ c r st o w' st₂ → w = w' ∧ st₁ = st₂

/-- `IF-01` follows from `IF-02` and the soundness of the conditions, which read no observation
(B1.1.6). -/
theorem if01_of (hs : I.Sound) {m : Mach} (h2 : I.IF02 m) : I.IF01 m := by
  have key : ∀ c r st o o', I.Adm m c r st o' →
      (∃ w st', I.Succ c r st o w st') → ∃ w st', I.Succ c r st o' w st' :=
    fun c r st o o' ho' ⟨w, st', h⟩ =>
      let ⟨hl, he, hf⟩ := hs c r st o w st' h
      h2 c r st o' hl he hf ho'
  exact fun c r st o o' ho ho' => ⟨key c r st o o' ho', key c r st o' o ho⟩

end Iface

end Ern.ControlFlow
