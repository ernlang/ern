import Ern.ControlFlow.StoreFamilies
import Ern.ControlFlow.StoreWitnessBase

/-!
# Evaluation model: witnesses on the domain of the logical store and on the type contracts

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

Each witness is a concrete execution of the enriched instance on the statics of `kAtomic`,
obtained by the executor: it establishes that a conjunction is inhabited, and replaces no general
statement. The verdict each witness is compared with comes from the clause it cites.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- A state none of whose authorities is derived has the uniqueness of the stored authority of a
leaf: it has no stored authority (Spec 1 §65.1). -/
theorem storedUnique_of_roots {s : SC} (h : ∀ y ∈ s.A, y.origin = none) : StoredUnique s :=
  fun _ _ _ ha _ => by
    obtain ⟨y, hy, _, ho, _⟩ := storedBy_iff.1 ha
    exact absurd (h y (List.mem_of_getElem? hy)) ho

/-- Sequential composition of a list of programs. -/
def bseq {I : OpInterface} : List (Prog I) → Prog I
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (bseq ps)

/-- The schedule of `n` moves of context 0. -/
def bsched (T : TypeContracts) (D : DeferredV) (n : Nat) : List (Move (bI T D)) :=
  List.replicate n (bmv T D 0)

/-- The executor follows `n` moves of context 0. -/
abbrev bRuns (T : TypeContracts) (D : DeferredV) (V₀ : VStore) (p : Prog (bI T D)) (n : Nat)
    (pol : TrapPolicy) : Prop :=
  bOk T D V₀ p (bsched T D n) pol = true

/-- The configuration after `n` moves of context 0. -/
abbrev bAfter (T : TypeContracts) (D : DeferredV) (V₀ : VStore) (p : Prog (bI T D)) (n : Nat)
    (pol : TrapPolicy) : Config (bI T D) :=
  bFinal T D V₀ p (bsched T D n) pol

/-- An initial logical store of the witnesses: the content 1 for the leaves 3, 4 and 5 of the
statics of `kAtomic`. -/
def bV1 : VStore := fun l => if l = 3 ∨ l = 4 ∨ l = 5 then some 1 else none

/-- The trivial type contracts on the witnesses (`fragContracts`). -/
abbrev fT : TypeContracts := fragContracts kAtomic bK

/-! ## The initial state (B1.4.1.4) -/

/-- **Witness: an initial state with the domain invariant, valid contents and the uniqueness**
(B1.4.1.4; Spec 1 §65.2). On the statics of `kAtomic`, the store `bV1` has exactly the leaves 3, 4
and 5 for domain, which are the usable `Init` leaves that are not `Atomic`; its contents are valid
for the declared types; no authority of the initial state is derived. The initial configuration
of every program has this state. -/
theorem witness_store_init :
    VInv kAtomic v0 bV1 ∧ VValid bK bV1 ∧ StoredUnique v0 ∧
    ∀ (T : TypeContracts) (D : DeferredV) (p : Prog (bI T D)),
      (bInit T D bV1 p).st = ((v0, [], []), bV1) := by
  refine ⟨vinv_of_seven rfl (by decide +kernel) fun l hl => ?_, fun l v h => ?_,
    storedUnique_of_roots (by decide +kernel), fun _ _ _ => rfl⟩
  · unfold bV1
    split
    · rename_i h
      rcases h with rfl | rfl | rfl <;> exact absurd hl (by decide)
    · rfl
  · unfold bV1 at h
    split at h
    · rename_i hl
      cases h
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (by decide : (1 : Nat) < 2)
    · cases h

/-! ## An `Atomic` leaf holding a stored authority (Spec 1 §65.2; C35) -/

namespace WAtomStored

/-- `derive` of an authority over leaf 2, then `store` of it into the `Atomic` leaf 1. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 1) ())]

end WAtomStored

/-- **Witness: an `Atomic` leaf that holds a stored authority** (Spec 1 §65.2; C35; B1.4.1.4). The
reference machine accepts the `store` of a derived authority into the `Atomic` leaf 1 of
`kAtomic`: in the state reached, leaf 1 is a usable `Init` leaf, `Atomic`, and holds an active
derived authority. The classes `Atomic` and `StoredAccess` are not disjoint on the reached
states. -/
theorem witness_atomic_stored (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol ∧ AtomicLeaf kAtomic 1 ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1 1 ∧
    isLeaf (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1.P 1 ∧
    (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1.flat.Usable 1 ∧
    (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1.I 1 = .init := by
  cases pol <;> decide +kernel

/-! ## A root authority held by a place; provider metadata (Spec 1 §71; B1.4.1.4) -/

namespace WRoot

/-- `alloc` with the provider 4 and the owner 5, a write and a read of the allocated leaf, a read
of the owner leaf and a read of the provider leaf. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.alloc 4 5 [(none, 0)]) ()),
    brq T D (.kernel (.write 1 [7]) fun _ => 9),
    brq T D (.kernel (.read 1 [7]) ()) rfl (some 0),
    brq T D (.kernel (.read 0 [5]) ()) rfl (some 1),
    brq T D (.kernel (.read 0 [4]) ()) rfl (some 2)]

end WRoot

/-- **Witness: a root authority held by a place, and the leaves of a provider** (Spec 1 §71;
B1.4.1.4). After `alloc`, the root authority of the allocated storage is held by the owner leaf
5; it has no origin, so leaf 5 holds no stored authority: it is in the domain, with its ordinary
content, which a read returns. The allocated leaf 7 enters the domain by its write (Spec 1 §59).
The provider leaf 4 is in the domain after `alloc`, with the content it had before, which a read
returns: the logical store keeps the content of a provider leaf across `alloc`. -/
theorem witness_place_root (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol ∧
    OptP ((bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1.A[1]?)
      (fun y => y.active = true ∧ y.origin = none ∧ y.holder = .place 5) False ∧
    ¬ StoredAccess (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 5 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.2 5 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 1 = some 1 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.2 7 = some 9 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 0 = some 9 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 4 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.2 4 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 2 = some 1 := by
  cases pol <;> decide +kernel

/-! ## Transfer of a content; a dead place (Spec 1 §63, §73; B1.4.5) -/

namespace WDead

/-- In a frame with one local leaf, of identity 7: `transfer` of leaf 5 into the local, a read of
the local, then the frame exit. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (bseq [brq T D (.kernel (.transfer 5 7) ()),
        brq T D (.kernel (.read 2 [7]) ()) rfl (some 0)])]

end WDead

/-- **Witness: the transfer of a content, and an `Init` leaf of an unusable place** (Spec 1 §63,
§73; B1.4.5). After the `transfer` of leaf 5 into the local leaf 7, leaf 7 is in the domain with
the content of leaf 5, which a read returns, and leaf 5 is `Moved` and out of the store. After the
frame exit, leaf 7 is still an `Init` leaf, its place is not usable, it is not in the domain and
the store has no content for it: the usability condition of the domain is not implied by the
others. -/
theorem witness_dead_place (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol ∧
    bRuns bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.2 7 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).envAt 0 0 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.1.1.I 5 = .moved ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.2 5 = none ∧
    isLeaf (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1.P 7 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1.I 7 = .init ∧
    ¬ (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1.flat.Usable 7 ∧
    ¬ VDom kAtomic (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.2 7 = none := by
  cases pol <;> decide +kernel

/-! ## Transfer of an `Atomic` content into a leaf that is not `Atomic` (Spec 1 §63; B1.4.5) -/

/-- A concurrent `store` on `Atomic` leaves does not change the enriched state beyond what its
label says: two stores of the same region with different contents, from the same state, reach
the same state. The enriched state does not record the content of an `Atomic` leaf (B1.4.1.4). -/
theorem atomic_store_blind {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} {a c : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w w' : Nat → Nat} {st st₁ st₂ : EState} (ha : ∀ l ∈ ls, AtomicLeaf ks l)
    (h₁ : EvalStep ks L K T D (.store a ls ord w) c () st st₁)
    (h₂ : EvalStep ks L K T D (.store a ls ord w') c () st st₂) : st₁ = st₂ := by
  have e : st₁.1 = st₂.1 := lstep_det h₁.2.1 h₂.2.1
  have key : ∀ (w : Nat → Nat) (s' : RefState),
      updateV (K := K) ks D (.store a ls ord w) c () st.1 s' st.2 = st.2 := by
    intro w s'
    funext l
    show (match (if l ∈ ls then some (w l) else none : Option Nat) with
      | some w => if AtomicLeaf ks l then st.2 l else some w
      | none => st.2 l) = st.2 l
    split
    · rename_i x hx
      split at hx
      · rename_i hm
        simp [ha l hm]
      · cases hx
    · rfl
  exact Prod.ext e (by rw [h₁.2.2, h₂.2.2, key, key])

/-- The store after a step is a function of the request, the context, the observation, the
states before and after and the store before: two steps that agree on these agree on the store,
whatever the deferred effect (B1.4.5). -/
theorem step_store_determined {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st₁ st₂ : EState} (h₁ : EvalStep ks L K T D r c o st st₁)
    (h₂ : EvalStep ks L K T D r c o st st₂) : st₁.2 = st₂.2 := by
  rw [h₁.2.2, h₂.2.2, lstep_det h₁.2.1 h₂.2.1]

namespace WAtomXfer

/-- A concurrent `store` of the content `v` into the `Atomic` leaf 1, then, in a frame with one
local leaf of identity 7, the `transfer` of leaf 1 into the local, which is not `Atomic`. -/
def prog (T : TypeContracts) (D : DeferredV) (v : Nat) : Prog (bI T D) :=
  bseq [brq T D (.store 0 [1] (some .relaxed) fun _ => v),
    brq T D (.kernel (.derive 0 [1] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (brq T D (.kernel (.transfer 1 7) ()))]

end WAtomXfer

/-- **Witness: the reference machine accepts the transfer of an `Atomic` leaf into a leaf that is
not `Atomic`** (Spec 1 §63; B1.4.1.4, B1.4.5). Two executions write the contents 0 and 1 into the
`Atomic` leaf 1, then transfer it into the local leaf 7, which has no discipline. In both, the
transfer is a successful step, after which leaf 7 is in the domain; the store has no content for
it, under the deferred effect of the fragment, and the stores of the two executions agree on the
eight places before and after the transfer. By `atomic_store_blind` the two executions are in the
same enriched state after their first step, and by `step_store_determined` no deferred effect
distinguishes them. -/
theorem witness_atomic_transfer (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 9 pol ∧
    bRuns bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 9 pol ∧
    AtomicLeaf kAtomic 1 ∧ ¬ AtomicLeaf kAtomic 7 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.1.1 7 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.2 7 = none ∧
    (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.2 7 = none ∧
    (∀ l, l < 8 → (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 7 pol).st.2 l =
      (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 7 pol).st.2 l) ∧
    ∀ l, l < 8 → (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.2 l =
      (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.2 l := by
  cases pol <;> decide +kernel

/-! ## `store` into a leaf of the domain (Spec 1 §65) -/

namespace WStoreLeaf

/-- Two derived authorities, over the leaves 2 and 4; `store` of the second into leaf 5; a read
of leaf 5; `store` of the first into leaf 5. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()),
    brq T D (.kernel (.derive 0 [4] .modify) ()),
    brq T D (.kernel (.store 2 5) ()),
    brq T D (.kernel (.read 0 [5]) ()) rfl (some 0),
    brq T D (.kernel (.store 1 5) ())]

end WStoreLeaf

/-- **Witness: `store` into a leaf of the domain** (Spec 1 §65; B1.4.1.4). Before the `store`,
leaf 5 is in the domain with the content 1. After it, leaf 5 holds the stored authority 2, is not
in the domain, and the store has no content for it; the read of leaf 5 returns the name 2 of the
authority, not the former content. Rejected twin: the `store` of another authority into leaf 5,
which holds an active authority, is of class `reject` (§65.2), and the execution does not go
on. -/
theorem witness_store_leaf (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 7 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 7 pol).st.2 5 = some 1 ∧
    StoredBy (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.1.1 5 2 ∧
    ¬ VDom kAtomic (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.2 5 = none ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).envAt 0 0 = some 2 ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).front? 0 =
      some (.kernel (.store 1 5) ()) ∧
    (bI bT (bD 0)).reject (.kernel (.store 1 5) ()) 0 ()
      (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).st ∧
    ¬ bRuns bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 13 pol := by
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> rfl, .inr (.reject ?_),
    by cases pol <;> decide +kernel⟩
  cases pol <;> decide +kernel

/-! ## The read contract as a guard: a residual content (Spec 1 §66.3; B1.4.3, B1.4.5) -/

namespace WResidual

/-- `store` of a derived authority into leaf 5, its `release`, then a read of leaf 5. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
    brq T D (.kernel (.release 1) ()), brq T D (.kernel (.read 0 [5]) ()) rfl (some 0)]

end WResidual

/-- **Witness: the read of a residual content** (Spec 1 §66.3; B1.4.3, B1.4.5). After the
`store` of an authority into leaf 5 and its `release`, leaf 5 is in the domain again, with the
residual content. With the residual content 7, which is not a valid value of the type of leaf 5,
the read of leaf 5 satisfies the preconditions of the reference machine (`Read3Pre`) and is of
class `reject` by its type contract: the content does not enter the environment. Twin: with the
residual content 1, valid, the read is a successful step and returns 1. -/
theorem witness_residual_read (pol : TrapPolicy) :
    bRuns bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol ∧
    VDom kAtomic (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.1.1 5 ∧
    (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.2 5 = some 7 ∧
    ¬ bK.Valid (bK.tyOf 5) 7 ∧
    Read3Pre ((bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.1.1.view 0) 0 [5] ∧
    (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).front? 0 =
      some (.kernel (.read 0 [5]) ()) ∧
    (∀ o, (bI bT (bD 7)).reject (.kernel (.read 0 [5]) ()) 0 o
      (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st) ∧
    ¬ bRuns bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 10 pol ∧
    bRuns bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol ∧
    (bAfter bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol).st.2 5 = some 1 ∧
    (bAfter bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol).envAt 0 0 = some 1 := by
  have hno : ¬ ∀ l ∈ [5],
      VDom kAtomic (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.1.1 l →
      OptP ((bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.2 l)
        (fun v => bK.Valid (bK.tyOf l) v) False := by
    cases pol <;> decide +kernel
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> rfl, fun _ => .inl hno, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel⟩

/-! ## An ordinary write of a leaf holding a stored authority (Spec 1 §67.3, §82.3; B1.4.3) -/

namespace WStoredWrite

/-- `store` of a derived authority into leaf 5, then an ordinary write of leaf 5. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
    brq T D (.kernel (.write 0 [5]) fun _ => 1)]

/-- Twin: an ordinary write of leaf 5, in the domain. -/
def twin (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  brq T D (.kernel (.write 0 [5]) fun _ => 0)

end WStoredWrite

/-- **Witness: an ordinary write of a leaf that holds a stored authority** (Spec 1 §67.3, §82.3;
B1.4.3). The write of leaf 5, which holds a stored authority, satisfies the preconditions of the
reference machine (`Write3Pre`) and is of class `reject` by the write contract of the fragment.
With the trivial contracts it is a successful step, after which the store has a content for leaf
5, which is not in the domain: the domain invariant fails. Twin: the write of leaf 5 when it is
in the domain is a successful step under the contract of the fragment. -/
theorem witness_stored_write (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.1.1 5 ∧
    Write3Pre ((bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.1.1.view 0) 0 [5] ∧
    (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).front? 0 =
      some (.kernel (.write 0 [5]) fun _ => 1) ∧
    (bI bT (bD 0)).reject (.kernel (.write 0 [5]) fun _ => 1) 0 ()
      (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st ∧
    ¬ bRuns bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 7 pol ∧
    bRuns fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol ∧
    (bAfter fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol).st.2 5 = some 1 ∧
    ¬ VDom kAtomic (bAfter fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol).st.1.1 5 ∧
    bRuns bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol).st.2 5 = some 0 := by
  have hno : ¬ ((∀ l ∈ [5], bK.Valid (bK.tyOf l) ((fun _ => 1 : Nat → Nat) l)) ∧ ∀ l ∈ [5],
      ¬ StoredAccess (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.1.1 l) := by
    cases pol <;> decide +kernel
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> rfl, .inl hno,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel⟩

/-! ## A shared write of a leaf holding a stored authority (Spec 1 §68.3; B1.4.3) -/

namespace WSharedStored

/-- `store` of a derived authority into the `Synchronized` leaf 3, then a concurrent `store` of a
content into leaf 3. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 3) ()),
    brq T D (.store 0 [3] none fun _ => 1)]

end WSharedStored

/-- **Witness: a shared write of a leaf that holds a stored authority** (Spec 1 §68.3; C39;
B1.4.3). Leaf 3 of `kAtomic`, `Synchronized`, holds a stored authority; the concurrent `store`
of a content into it is a successful step under the type contracts of the fragment, which read
O9 and O10 only. After it the store has a content for leaf 3, which still holds its authority
and is not in the domain: the domain invariant fails. The premise `SharedWriteFree` does not
follow from the preconditions of the reference machine. -/
theorem witness_shared_write_stored (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol ∧ ¬ AtomicLeaf kAtomic 3 ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 6 pol).st.1.1 3 ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.1.1 3 ∧
    (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.2 3 = some 1 ∧
    ¬ VDom kAtomic (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.1.1 3 := by
  cases pol <;> decide +kernel

/-! ## Copy and name (Spec 1 §66, §67; B1.4.5) -/

/-- An initial logical store of the witnesses: the content 1 for leaf 5, the content 0 for the
leaves 3 and 4. -/
def bV2 : VStore := fun l => if l = 5 then some 1 else if l = 3 ∨ l = 4 then some 0 else none

namespace WCopy

/-- A read of leaf 5, then a write of the content read into leaf 4. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.read 0 [5]) ()) rfl (some 0),
    .op (fun env => ⟨.kernel (.write 0 [4]) fun _ => env 0, rfl⟩) (fun _ => 0) none .trap]

/-- `store` of a derived authority into leaf 5, a read of leaf 5, then a write of the name read
into leaf 4. -/
def nameProg (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
    brq T D (.kernel (.read 0 [5]) ()) rfl (some 0),
    .op (fun env => ⟨.kernel (.write 0 [4]) fun _ => env 0, rfl⟩) (fun _ => 0) none .trap]

end WCopy

/-- **Witness: a copy** (Spec 1 §66, §67; B1.4.5). A read of leaf 5 followed by a write of the
content read into leaf 4 leaves leaf 5 `Init`, in the domain, with its content, and gives the
same content to leaf 4. -/
theorem witness_copy (pol : TrapPolicy) :
    bRuns bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.1.1.I 5 = .init ∧
    VDom kAtomic (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.2 5 = some 1 ∧
    VDom kAtomic (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.1.1 4 ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.2 4 = some 1 := by
  cases pol <;> decide +kernel

/-- **Witness: the copy of a name** (Spec 1 §66, §67; B1.4.1.4, B1.4.5). The read of leaf 5,
which holds the stored authority 1, returns the name 1; writing it into leaf 4 changes no
authority and no holder: the list of authorities is the one before the read. Leaf 4 is in the
domain with the content 1 and holds no stored authority; leaf 5 still holds its authority. -/
theorem witness_name_copy (pol : TrapPolicy) :
    bRuns bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).envAt 0 0 = some 1 ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1.A =
      (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 5 pol).st.1.1.A ∧
    StoredBy (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1 5 1 ∧
    VDom kAtomic (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1 4 ∧
    ¬ StoredAccess (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1 4 ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.2 4 = some 1 := by
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> rfl, by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel⟩

/-! ## The name of an authority that has ended (B1.4.3, B1.4.6) -/

namespace WStaleName

/-- `store` of a derived authority into leaf 5, a read of leaf 5, the `release` of the authority
when `rel` holds, then a `derive` from the name read. -/
def prog (T : TypeContracts) (D : DeferredV) (rel : Bool) : Prog (bI T D) :=
  bseq ([brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
      brq T D (.kernel (.read 0 [5]) ()) rfl (some 0)] ++
    (if rel then [brq T D (.kernel (.release 1) ())] else []) ++
    [.op (fun env => ⟨.kernel (.derive (env 0) [2] .observe) (), rfl⟩) (fun _ => 0) none .trap])

end WStaleName

/-- **Witness: the name of a stored authority used after the end of the authority** (B1.4.3,
B1.4.6; Spec 1 §60.1). The read of leaf 5 returns the name 1 of the stored authority. After the
`release` of the authority, the `derive` from the name read is of class `reject`: the name is a
natural number, valid for its type, that designates no active authority. Twin: without the
`release`, the same `derive` is a successful step and creates the authority 2. -/
theorem witness_stale_name (pol : TrapPolicy) :
    bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).envAt 0 0 = some 1 ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).front? 0 =
      some (.kernel (.derive 1 [2] .observe) ()) ∧
    (bI bT (bD 0)).reject (.kernel (.derive 1 [2] .observe) ()) 0 ()
      (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).st ∧
    ¬ bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 13 pol ∧
    bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) false) 10 pol ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) false) 10 pol).st.1.1.A.length = 3 := by
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> rfl, .inr ⟨.reject, .reject ?_, rfl⟩, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel⟩
  cases pol <;> decide +kernel

/-! ## The class of a read depends on the store (Spec 1 §15.4, §66.3; B1.4.1.3) -/

/-- **Witness: the class of a read depends on the logical store** (Spec 1 §15.4, §66.3;
B1.4.1.3). The same read of leaf 5, in the same inherited state, whose preconditions of the
reference machine hold: with a store whose content for leaf 5 is valid it has a successful step;
with a store whose content for leaf 5 is not valid it is of class `reject` and has no successful
step. Fragment: every deferred effect, every observation. -/
theorem witness_read_contract (D : DeferredV) (o : EObs kAtomic bK (.kernel (.read 0 [5]) ())) :
    Read3Pre (v0.view 0) 0 [5] ∧
    (∃ st', EvalStep kAtomic mutexLayout bK bT D (.kernel (.read 0 [5]) ()) 0 o
      ((v0, [], []), bV1) st') ∧
    (bI bT D).reject (.kernel (.read 0 [5]) ()) 0 o
      ((v0, [], []), fun l => if l = 5 then some 7 else bV1 l) ∧
    ¬ ∃ st', EvalStep kAtomic mutexLayout bK bT D (.kernel (.read 0 [5]) ()) 0 o
      ((v0, [], []), fun l => if l = 5 then some 7 else bV1 l) st' := by
  have hok : ∀ l ∈ [5], VDom kAtomic v0 l →
      OptP (bV1 l) (fun v => bK.Valid (bK.tyOf l) v) False := by decide +kernel
  have hno : ¬ ∀ l ∈ [5], VDom kAtomic v0 l →
      OptP ((fun l => if l = 5 then some 7 else bV1 l : VStore) l)
        (fun v => bK.Valid (bK.tyOf l) v) False := by decide +kernel
  have hno' : ¬ bT.Permits (.kernel (.read 0 [5]) ()) 0 (v0, [], [])
      (fun l => if l = 5 then some 7 else bV1 l) := hno
  exact ⟨by decide +kernel,
    evalStep_exists_iff.2 ⟨hok, _, .kernel ⟨_, .ok (by decide +kernel), rfl⟩⟩, .inl hno,
    (contract_reject hno').2.1⟩

end Ern.ControlFlow
