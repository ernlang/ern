import Ern.ControlFlow.Reference

/-!
# Evaluation model: enriched requests, observation domains and type contracts

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.1, B1.4.1.2,
B1.4.1.4 and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `EReq` (B1.4.1.1, B1.4.7): the requests of the reference machine with the operands their
  evaluation needs: the contents an ordinary or shared write writes, the total modification
  function of an RMW, the expected value and the replacement of a compare-and-exchange. A request
  carries no observed value and no outcome of a comparison.
* `TyContract`, `EObs` (B1.4.7): the typed contract of the fragment and the observation domain of
  a request, which the request alone determines.
* `EReq.WF` (B1.4.7): the formation condition of a typed read: every `Atomic` unit it reads has a
  valid value.
* `EReq.toRef`, `EReq.toRefObs`, `eLabel` (B1.4.1.3): the projection of a request and of the
  observation of its step onto the requests, observations and labels of the reference machine.
* `VStore` (B1.4.1.4): the logical store.
* `TypeContracts` (Spec 1 §66.3, §67.3): the type contracts of the ordinary read and write, which
  the reference machine does not represent.

No reference module and no module of the control infrastructure is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The typed contract of the fragment (B1.4.7) -/

/-- The typed contract of the fragment (B1.4.7; C35, C37, C39): the type of each `Atomic` unit, by
leaf identity; the values intrinsically valid for a type, a decidable set; the comparison of a
compare-and-exchange and whether its contract is strong. The comparison and the strength are
parameters: neither is a decision on the compare-and-exchange of the language. -/
structure TyContract where
  Ty : Type
  tyOf : Nat → Ty
  Valid : Ty → Nat → Prop
  Match : Ty → Nat → Nat → Prop
  Strong : Bool
  validDec : ∀ τ v, Decidable (Valid τ v)
  matchDec : ∀ τ v e, Decidable (Match τ v e)

attribute [instance] TyContract.validDec TyContract.matchDec

/-- Every type of the contract has a valid value (B1.4.7). A hypothesis of the statements that
need an observation for every request; `natContract_inhabited` inhabits it. -/
def TyContract.Inhabited (K : TyContract) : Prop := ∀ τ, ∃ v, K.Valid τ v

/-! ## Enriched requests (B1.4.1.1, B1.4.7) -/

/-- What an inherited operation writes (B1.4.7; Spec 1 §67, §68): a content for each leaf, for the
ordinary write and the inherited `writeShared`; nothing for the other operations. The contents are
operands of the request, never read from the current content of a place (B1.4.1.5). -/
def KWritten : KernelOp → Type
  | .write _ _ => Nat → Nat
  | .writeShared _ _ => Nat → Nat
  | _ => Unit

/-- An enriched request (B1.4.1.1, B1.4.7): a request of the reference machine with its operands.

* `kernel op w`: an inherited operation, with the contents it writes (`KWritten`).
* `store a region ord w`: the concurrent `writeShared` of kind `store` (C39) writing the contents
  `w`.
* `rmw a l ord f`: the concurrent `writeShared` of kind RMW on the single leaf `l` (C39), with the
  total modification function `f`. It carries no observed value.
* `cas a l succ fail expected replacement`: a compare-and-exchange (C39) with its two orders
  (C40). It carries no branch.

The other requests are those of the reference machine. -/
inductive EReq where
  | kernel (op : KernelOp) (w : KWritten op)
  | spawn (ps : List Nat) (ls : LocalShape)
  | terminate
  | join (d : Nat)
  | deriveSync (g : Nat)
  | newMutex (g : Nat)
  | acquire (i : Nat)
  | unlock (i : Nat)
  | resetLock (i : Nat)
  | spawnVal (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat))
  | newArena (storage internal : Nat)
  | issue (arena : Nat) (region : List Nat) (dst : Nat)
  | reset (arena : Nat)
  | readShared (access leaf : Nat) (order : MemOrder)
  | store (access : Nat) (region : List Nat) (order : Option MemOrder) (w : Nat → Nat)
  | rmw (access leaf : Nat) (order : MemOrder) (f : Nat → Nat)
  | cas (access leaf : Nat) (succ fail : MemOrder) (expected replacement : Nat)

/-- The observation domain of a request (B1.4.7), determined by the request and the contracts:

* an ordinary read of a region (Spec 1 §66): one valid value for each `Atomic` unit of the region
  the request names (C35, C36), indexed by the unit; the components are independent;
* `readShared` (C37) and RMW (C39): a valid value of the type of the unit;
* compare-and-exchange (C39): a valid value and a branch; the success branch requires the
  comparison to hold, and under a strong contract the comparison forces it;
* any other request: the trivial observation.

No component is filtered by an event graph. -/
def EObs (ks : KShared) (K : TyContract) : EReq → Type
  | .kernel (.read _ ls) _ =>
    (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }
  | .readShared _ l _ => { v : Nat // K.Valid (K.tyOf l) v }
  | .rmw _ l _ _ => { v : Nat // K.Valid (K.tyOf l) v }
  | .cas _ l _ _ e _ =>
    { p : Nat × Bool // K.Valid (K.tyOf l) p.1 ∧ (p.2 = true → K.Match (K.tyOf l) p.1 e) ∧
      (K.Strong = true → K.Match (K.tyOf l) p.1 e → p.2 = true) }
  | _ => Unit

/-- The formation condition of a request (B1.4.7): every `Atomic` unit that the request reads has a
valid value. It is a condition on the request and the contracts, not a filter by a graph. -/
def EReq.WF (ks : KShared) (K : TyContract) : EReq → Prop
  | .kernel (.read _ ls) _ => ∀ l ∈ ls, AtomicLeaf ks l → ∃ v, K.Valid (K.tyOf l) v
  | .readShared _ l _ => ∃ v, K.Valid (K.tyOf l) v
  | .rmw _ l _ _ => ∃ v, K.Valid (K.tyOf l) v
  | .cas _ l _ _ _ _ => ∃ v, K.Valid (K.tyOf l) v
  | _ => True

/-! ## Projection onto the reference machine (B1.4.1.3) -/

variable {ks : KShared} {K : TyContract}

/-- The request of the reference machine that an enriched request and the observation of its step
project onto (B1.4.1.3). The operands are forgotten; the value an RMW observed, which the
reference machine keeps in the kind of the `writeShared` (C39), comes from the observation. -/
def EReq.toRef : (r : EReq) → EObs ks K r → RefReq
  | .kernel op _, _ => .kernel op
  | .spawn ps ls, _ => .spawn ps ls
  | .terminate, _ => .terminate
  | .join d, _ => .join d
  | .deriveSync g, _ => .deriveSync g
  | .newMutex g, _ => .newMutex g
  | .acquire i, _ => .acquire i
  | .unlock i, _ => .unlock i
  | .resetLock i, _ => .resetLock i
  | .spawnVal ps ls vs, _ => .spawnVal ps ls vs
  | .newArena sto i, _ => .newArena sto i
  | .issue a region dst, _ => .issue a region dst
  | .reset a, _ => .reset a
  | .readShared a l ord, _ => .readShared a l ord
  | .store a region ord _, _ => .writeShared a region ord .store
  | .rmw a l ord _, v => .writeShared a [l] (some ord) (.rmw v.1)
  | .cas a l succ fail _ _, _ => .cas a l succ fail

/-- The observation of the reference machine that the observation of an enriched step projects
onto (B1.4.1.3): the observed value of a `readShared` (C37); the branch of a compare-and-exchange
with its observed value (C39). -/
def EReq.toRefObs : (r : EReq) → (o : EObs ks K r) → RefObs (r.toRef o)
  | .kernel _ _, _ => ()
  | .spawn _ _, _ => ()
  | .terminate, _ => ()
  | .join _, _ => ()
  | .deriveSync _, _ => ()
  | .newMutex _, _ => ()
  | .acquire _, _ => ()
  | .unlock _, _ => ()
  | .resetLock _, _ => ()
  | .spawnVal _ _ _, _ => ()
  | .newArena _ _, _ => ()
  | .issue _ _ _, _ => ()
  | .reset _, _ => ()
  | .readShared _ _ _, v => v.1
  | .store _ _ _ _, _ => ()
  | .rmw _ _ _ _, _ => ()
  | .cas _ _ _ _ _ _, p => if p.1.2 = true then CasBranch.success p.1.1 else CasBranch.failure p.1.1

/-- The label of the reference machine of an enriched request of context `c` with the observation
of its step (B1.4.1.3). -/
def eLabel (r : EReq) (c : Nat) (o : EObs ks K r) : Label := refLabel (r.toRef o) c (r.toRefObs o)

/-- The structural requests (Spec 1 §72, §73; C4, C5, C7), as on the reference machine. -/
def eKind : EReq → ReqKind
  | .kernel (.enter _ _) _ => .enter
  | .kernel .exit _ => .exit
  | .spawn .. => .create
  | .spawnVal .. => .create
  | .terminate => .finish
  | _ => .plain

/-- The role of an enriched request is the role of its projection. -/
theorem refKind_toRef (r : EReq) (o : EObs ks K r) : refKind (r.toRef o) = eKind r := by
  cases r with
  | kernel op w => cases op <;> rfl
  | _ => rfl

/-! ## Formation and inhabited domains (B1.4.7) -/

/-- A choice of one valid value for each `Atomic` unit of a finite region. -/
theorem regionObs_nonempty : ∀ ls : List Nat,
    (∀ l ∈ ls, AtomicLeaf ks l → ∃ v, K.Valid (K.tyOf l) v) →
    Nonempty ((l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
  | [], _ => ⟨fun _ h _ => absurd h List.not_mem_nil⟩
  | x :: xs, h => by
    obtain ⟨f⟩ := regionObs_nonempty xs fun l hl => h l (List.mem_cons_of_mem _ hl)
    by_cases hx : AtomicLeaf ks x
    · obtain ⟨v, hv⟩ := h x List.mem_cons_self hx
      exact ⟨fun l hl ha =>
        if e : l = x then ⟨v, e ▸ hv⟩ else f l ((List.mem_cons.1 hl).resolve_left e) ha⟩
    · exact ⟨fun l hl ha =>
        if e : l = x then absurd (e ▸ ha) hx else f l ((List.mem_cons.1 hl).resolve_left e) ha⟩

/-- **B1.4.7**: a request is well formed exactly when its observation domain is inhabited. In
particular a well-formed request has an observation, and a request whose domain is empty is not
well formed. Fragment: every request, every contract. -/
theorem wf_iff_obs (r : EReq) : r.WF ks K ↔ Nonempty (EObs ks K r) := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      exact ⟨regionObs_nonempty ls, fun ⟨f⟩ l hl ha => ⟨(f l hl ha).1, (f l hl ha).2⟩⟩
    | _ => exact ⟨fun _ => ⟨()⟩, fun _ => trivial⟩
  | readShared a l ord => exact ⟨fun ⟨v, hv⟩ => ⟨⟨v, hv⟩⟩, fun ⟨v⟩ => ⟨v.1, v.2⟩⟩
  | rmw a l ord f => exact ⟨fun ⟨v, hv⟩ => ⟨⟨v, hv⟩⟩, fun ⟨v⟩ => ⟨v.1, v.2⟩⟩
  | cas a l succ fail e rep =>
    refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨p⟩ => ⟨p.1.1, p.2.1⟩⟩
    by_cases hm : K.Match (K.tyOf l) v e
    · exact ⟨⟨(v, true), hv, fun _ => hm, fun _ _ => rfl⟩⟩
    · exact ⟨⟨(v, false), hv, fun h => Bool.noConfusion h, fun _ h => absurd h hm⟩⟩
  | _ => exact ⟨fun _ => ⟨()⟩, fun _ => trivial⟩

/-- Under a contract whose types are inhabited, every request is well formed (B1.4.7). -/
theorem wf_of_inhabited (hK : K.Inhabited) (r : EReq) : r.WF ks K := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact fun l _ _ => hK (K.tyOf l)
    | _ => trivial
  | readShared a l ord => exact hK (K.tyOf l)
  | rmw a l ord f => exact hK (K.tyOf l)
  | cas a l succ fail e rep => exact hK (K.tyOf l)
  | _ => trivial

/-! ## The logical store (B1.4.1.4) -/

/-- The logical store `V` (B1.4.1.4): a partial function from leaves to a logical content, distinct
from the authorities and their relations. A content carries no declared type. No condition on its
domain is stated here. -/
abbrev VStore := Nat → Option Nat

/-! ## The type contracts of the ordinary read and write (Spec 1 §66.3, §67.3) -/

/-- The type contracts of the fragment (Spec 1 §66.3, §67.3), parameters of the enriched interface:

* `readOK st V c a ls`: the type and storage contract permits the ordinary read of the region `ls`
  through the access `a` by context `c` (Spec 1 §66.3);
* `writeOK st V c a ls w`: the constraints of the relevant types, storage and abstractions remain
  valid after the ordinary write of the contents `w` (Spec 1 §67.3).

They are conditions of the kernel, which the reference machine does not represent (`Read3Pre`,
`Write3Pre`). They do not read the observation of the step. -/
structure TypeContracts where
  readOK : RefState → VStore → Nat → Nat → List Nat → Prop
  writeOK : RefState → VStore → Nat → Nat → List Nat → (Nat → Nat) → Prop
  readDec : ∀ st V c a ls, Decidable (readOK st V c a ls)
  writeDec : ∀ st V c a ls w, Decidable (writeOK st V c a ls w)

attribute [instance] TypeContracts.readDec TypeContracts.writeDec

/-- The type contract of a request holds (Spec 1 §66.3, §67.3): the contract of the ordinary read
or of the ordinary write; the other requests have none. -/
def TypeContracts.Permits (T : TypeContracts) : EReq → Nat → RefState → VStore → Prop
  | .kernel (.read a ls) _, c, st, V => T.readOK st V c a ls
  | .kernel (.write a ls) w, c, st, V => T.writeOK st V c a ls w
  | _, _, _, _ => True

instance (T : TypeContracts) (r : EReq) (c : Nat) (st : RefState) (V : VStore) :
    Decidable (T.Permits r c st V) := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact T.readDec st V c a ls
    | write a ls => exact T.writeDec st V c a ls w
    | _ => exact instDecidableTrue
  | _ => exact instDecidableTrue

/-- The type contracts of the fragment (Spec 1 §66.3, §67.3; B1.4.7): the contract of the read is
trivial; the contract of the write requires every content written in an `Atomic` unit to be a valid
value of the type of the unit. -/
def fragContracts (ks : KShared) (K : TyContract) : TypeContracts where
  readOK _ _ _ _ _ := True
  writeOK _ _ _ _ ls w := ∀ l ∈ ls, AtomicLeaf ks l → K.Valid (K.tyOf l) (w l)
  readDec _ _ _ _ _ := inferInstanceAs (Decidable True)
  writeDec _ _ _ _ _ _ := inferInstance

/-- A request other than an ordinary read or write has no type contract (Spec 1 §66.3, §67.3). -/
theorem permits_of_not_rw (T : TypeContracts) {r : EReq} (c : Nat) (st : RefState) (V : VStore)
    (hr : ∀ a ls w, r ≠ .kernel (.read a ls) w) (hw : ∀ a ls w, r ≠ .kernel (.write a ls) w) :
    T.Permits r c st V := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact absurd rfl (hr a ls w)
    | write a ls => exact absurd rfl (hw a ls w)
    | _ => trivial
  | _ => trivial

end Ern.ControlFlow
