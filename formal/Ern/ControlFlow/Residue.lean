import Ern.ControlFlow.Contract

/-!
# What a call leaves to its caller, and the duties of a consumed receiver (B4.7.2, B5.6.4, B6.8.3, B6.9.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.7.2, B5.6.4, B6.8.3 and B6.9.4; S1 §63, §64, §79.

* `Belongs`, `OwnDep`: the part or the storage that bears a dependence, and the dependences that it bears itself; `Actual`: those of a survivor, on all that belongs to it;
* `Outlives`: what survives a call: every place that existed before its O6 and is usable after its O7, whatever names it, and every context that the call has created;
* `Renewed`, `SameDep`: a relation that was there before the O6 at the same place is not new, and neither is an anchor that an O7 has replaced by its first surviving origin (S1 §73.4);
* `Covers`: each other dependence is declared by the bound, for the part or the storage that bears it, or for a place between this one and the survivor;
* `covers_exposed`: the relation to the coverage of the destination and of the places that a `Modify` of the call designates only;
* `Owing`, `Bearer`: a value whose termination contract refuses some end, and the least parts that bear such a duty;
* `Rec.performed`, `Rec.Discharges`: an actual operation in the vocabulary of the types, and the duties that it ends by the declaration of the resource;
* `Rec.Bears`, `Course`: the duty followed on the actual operations, from its bearer: with the value through an O4, in place otherwise, up to an operation that discharges it. A value that is replaced, ended or changed without
  a discharge has no course: the duty is lost;
* `Relinquished`: the three requirements on an `end self` receiver at a resumption (T1).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- `r` is a part of the place `q`, or a storage that such a part owns, transitively (S1 §40, §41). -/
def Belongs (S : SC) (q r : Nat) : Prop := partOf S.P r q ∨ OwnedIn S.P q r

/-! ## The duties of a value (B2.3.2) -/

/-- The value at `r` has a due duty (B2.3.2, B5.6.4): it is usable, and its termination contract refuses its end at some boundary. -/
def Owing (Θ : Contracts) (st : Shared) (r : Nat) : Prop := st.S.flat.Usable r ∧ ∃ c k, ¬ Θ.EndAdmissible ⟨c, st⟩ (partAt st r) k

/-- `r` bears a duty itself: it is due, and no proper part of it is (B2.3.2: "partial aggregates"). -/
def Bearer (Θ : Contracts) (st : Shared) (r : Nat) : Prop := Owing Θ st r ∧ ∀ q, partOf st.S.P q r → q ≠ r → ¬ Owing Θ st q

/-! ## The dependences of a survivor (B4.7.2) -/

/-- **The actual dependences** of a survivor in the state `st` (B4.7.2). For a place: the active authorities that it or its storages hold, their origins, the leaves that they cover, with those that only a
storage gives apart; the storages; the anchors of its dependences (S1 §44); the values that bear a due duty; and the active pins on its leaves. For a
context: the frame that is its parent (S2 C3), and the authorities that its frames hold, with their origins and their leaves. -/
def Actual (Θ : Contracts) (st : Shared) : Survivor → Dependence → Prop :=
  let S := st.S
  fun
  | .place q, .holds a => ∃ y r, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ Belongs S q r
  | .place q, .origin x => ∃ a y r, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ Belongs S q r ∧ x ∈ S.flat.ancs a
  | .place q, .direct l => ∃ (a : Nat) (y : Authority) (r : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ partOf S.P r q ∧ l ∈ y.footprint
  | .place q, .indirect l => ∃ (a : Nat) (y : Authority) (r : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ OwnedIn S.P q r ∧ l ∈ y.footprint
  | .place q, .owns r => OwnedIn S.P q r ∧ S.flat.Usable r
  | .place q, .anchor x => ∃ r, Belongs S q r ∧ x ∈ S.D r
  | .place q, .duty r => Belongs S q r ∧ Bearer Θ st r
  | .place q, .pin o => ∃ ob, S.pins[o]? = some ob ∧ ob.active = true ∧ ∃ l ∈ ob.leaves, ∃ r, Belongs S q r ∧ l ∈ region S r
  | .place _, .parent _ => False
  | .context d, .parent f => S.ctxParent d = some f
  | .context d, .holds a => ∃ y f, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d
  | .context d, .origin x => ∃ a y f, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d ∧ x ∈ S.flat.ancs a
  | .context d, .direct l => ∃ (a : Nat) (y : Authority) (f : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d ∧ l ∈ y.footprint
  | .context _, _ => False

/-- The destination of a call and the places that its yielded `Modify` designate, and each live context that was not live before (B4.7.2): the survivors that the operands name. What the callee reaches through a stored right is not among them (B6.9.4). -/
def Exposed (g : Sig) (t : Entering) (st st' : Shared) : Survivor → Prop
  | .place q => ∃ b ∈ t.bindings g, b.mode = .modify ∧ b.place = q
  | .context d => st'.S.Live d ∧ ¬ st.S.Live d

/-- **The dependences that the place `r` bears itself** (B4.7.2; S1 §40, §42, §44, §74), and not one of its parts nor a storage that it owns: the active authorities that it holds, with their origins and their leaves, the usable storages of which it is the owner, its anchors,
the duty that it bears, and the active pins on this leaf. -/
def OwnDep (Θ : Contracts) (st : Shared) (r : Nat) : Dependence → Prop
  | .holds a => ∃ y, st.S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r
  | .origin x => ∃ a y, st.S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ x ∈ st.S.flat.ancs a
  | .direct l => ∃ (a : Nat) (y : Authority), st.S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ l ∈ y.footprint
  | .owns u => (∃ pl, st.S.P[u]? = some pl ∧ pl.owner = .place r) ∧ st.S.flat.Usable u
  | .anchor x => x ∈ st.S.D r
  | .duty u => u = r ∧ Bearer Θ st r
  | .pin o => ∃ ob, st.S.pins[o]? = some ob ∧ ob.active = true ∧ isLeaf st.S.P r ∧ r ∈ ob.leaves
  | .indirect _ | .parent _ => False

/-- The dependence `y` that `r` bears, as the place `u` has it, to which `r` belongs (B4.7.2, "direct and indirect leaves"): a leaf is indirect through a storage. -/
def Dependence.Seen (S : SC) (u r : Nat) : Dependence → Dependence → Prop
  | .direct l, x => partOf S.P r u ∧ x = .direct l ∨ OwnedIn S.P u r ∧ x = .indirect l
  | y, x => x = y

/-- **What survives a call** (B4.7.2; B6.9.4): each place that existed before the O6 and is usable after the O7, and each live context that was not live before. The operands do not appear: a place that is reached through a right stored in one of them survives too. -/
def Outlives (st st' : Shared) : Survivor → Prop
  | .place q => q < st.S.P.length ∧ st'.S.flat.Usable q
  | .context d => st'.S.Live d ∧ ¬ st.S.Live d

/-- The anchor `x` of the state `st'` is the anchor `x₀` of the state `st`, or the first origin of `x₀` that has survived it (S1 §73.4): an O7 has replaced it (B4.6.1; B6.10.3). An active anchor is not replaced, and no surviving origin is skipped. -/
def Renewed (st st' : Shared) (x₀ x : Nat) : Prop := (x₀ :: st.S.flat.ancs x₀).find? (fun a => decide (st'.S.flat.Active a)) = some x

/-- **The relation is not new** (B4.7.2): the same place bore it before the O6, up to the reanchoring of an O7. A transfer to another place makes another relation, and a dependence that has ended is none. -/
def SameDep (Θ : Contracts) (st st' : Shared) (r : Nat) : Dependence → Prop
  | .anchor x => ∃ x₀ ∈ st.S.D r, Renewed st st' x₀ x
  | x => OwnDep Θ st r x

/-- The bound declares, for the survivor `q`, the dependence `x` that `r` bears: for `r` itself, for `q`, or for a place between them. A declaration for a part is one for the places that contain it. -/
def Allowed (B : Allowance) (S : SC) (q r : Nat) (x : Dependence) : Prop := ∃ u, Belongs S q u ∧ Belongs S u r ∧ ∃ x', x.Seen S u r x' ∧ B (.place u) x'

/-- **The bound covers what the call leaves** (B4.7.2; B6.9.4; S1 §64, §79): each dependence of a surviving place, read on the part or on the storage that bears it, is one that this place had before by the same part, or is declared; and so is each dependence of a new context. -/
structure Covers (Θ : Contracts) (B : Allowance) (st st' : Shared) : Prop where
  place : ∀ q r x, Outlives st st' (.place q) → Belongs st'.S q r → OwnDep Θ st' r x → (Belongs st.S q r ∧ SameDep Θ st st' r x) ∨ Allowed B st'.S q r x
  context : ∀ d x, Outlives st st' (.context d) → Actual Θ st' (.context d) x → Actual Θ st (.context d) x ∨ B (.context d) x

theorem Belongs.lt {S : SC} {q r : Nat} (h : Belongs S q r) : r < S.P.length := h.elim (·.1) (·.lt)

/-- The parts of what belongs to a place belong to it (S1 §40, §49): a storage is owned with its parts. -/
theorem Belongs.part {S : SC} (hw : WF3 S.flat) {q r l : Nat} (h : Belongs S q r) (hl : partOf S.P l r) : Belongs S q l := by
  rcases h with h | h
  · exact .inl (SyncInitAux.partOf_trans hw hl h)
  · obtain ⟨pl, pr, hpl, hpr, ho⟩ := hw.ownerOf hl
    exact .inr (EndFree.ownedIn_of_owner hpr hpl ho h)

/-- What a storage of a place owns belongs to this place (S1 §40). -/
theorem Belongs.owned {S : SC} (hw : WF3 S.flat) {q u r : Nat} (h : Belongs S q u) (ho : OwnedIn S.P u r) : OwnedIn S.P q r := by
  induction ho with
  | direct hpl hpo hp => exact (h.part hw hp).elim (.direct hpl hpo) (.step hpl hpo)
  | step hpl hpo _ ih => exact .step hpl hpo ih

/-- A part of a usable place is not one of its storages (S1 §40). -/
theorem part_not_owned {S : SC} (hw : WF3 S.flat) {q r : Nat} (hu : S.flat.Usable q) (hp : partOf S.P r q) (ho : OwnedIn S.P q r) : False := by
  obtain ⟨pr, pq, hpr, hpq, he⟩ := hw.ownerOf hp
  exact EndFree.not_ownedIn_chain hw hu (.inl rfl) (EndFree.ownedIn_of_owner hpr hpq he.symm ho)

/-- The actual dependences of a place are those that its parts and its storages bear (B4.7.2). -/
theorem actual_iff {st : Shared} (hw : WF3 st.S.flat) {q : Nat} {x : Dependence} : Actual Θ st (.place q) x ↔ ∃ r y, Belongs st.S q r ∧ OwnDep Θ st r y ∧ y.Seen st.S q r x := by
  constructor
  · intro h
    cases x with
    | holds a => obtain ⟨y, r, h₁, h₂, h₃, h₄⟩ := h; exact ⟨r, .holds a, h₄, ⟨y, h₁, h₂, h₃⟩, rfl⟩
    | origin x => obtain ⟨a, y, r, h₁, h₂, h₃, h₄, h₅⟩ := h; exact ⟨r, .origin x, h₄, ⟨a, y, h₁, h₂, h₃, h₅⟩, rfl⟩
    | direct l => obtain ⟨a, y, r, h₁, h₂, h₃, h₄, h₅⟩ := h; exact ⟨r, .direct l, .inl h₄, ⟨a, y, h₁, h₂, h₃, h₅⟩, .inl ⟨h₄, rfl⟩⟩
    | indirect l => obtain ⟨a, y, r, h₁, h₂, h₃, h₄, h₅⟩ := h; exact ⟨r, .direct l, .inr h₄, ⟨a, y, h₁, h₂, h₃, h₅⟩, .inr ⟨h₄, rfl⟩⟩
    | owns u =>
      obtain ⟨h₁, h₂⟩ := h
      cases h₁ with
      | direct hpl ho hp => exact ⟨_, .owns u, .inl hp, ⟨⟨_, hpl, ho⟩, h₂⟩, rfl⟩
      | step hpl ho hp => exact ⟨_, .owns u, .inr hp, ⟨⟨_, hpl, ho⟩, h₂⟩, rfl⟩
    | anchor x => obtain ⟨r, h₁, h₂⟩ := h; exact ⟨r, .anchor x, h₁, h₂, rfl⟩
    | duty u => exact ⟨u, .duty u, h.1, ⟨rfl, h.2⟩, rfl⟩
    | pin o =>
      obtain ⟨ob, h₁, h₂, l, h₃, r, h₄, h₅⟩ := h
      obtain ⟨hl, hlf, hp⟩ := mem_footprint.1 h₅
      exact ⟨l, .pin o, h₄.part hw hp, ⟨ob, h₁, h₂, hlf, h₃⟩, rfl⟩
    | parent f => exact h.elim
  · rintro ⟨r, y, hb, hy, hs⟩
    cases y with
    | holds a => cases hs; obtain ⟨y, h₁, h₂, h₃⟩ := hy; exact ⟨y, r, h₁, h₂, h₃, hb⟩
    | origin x => cases hs; obtain ⟨a, y, h₁, h₂, h₃, h₄⟩ := hy; exact ⟨a, y, r, h₁, h₂, h₃, hb, h₄⟩
    | direct l =>
      obtain ⟨a, y, h₁, h₂, h₃, h₄⟩ := hy
      rcases hs with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> exact ⟨a, y, r, h₁, h₂, h₃, hp, h₄⟩
    | owns u =>
      cases hs
      obtain ⟨⟨pl, h₁, h₂⟩, h₃⟩ := hy
      exact ⟨hb.elim (.direct h₁ h₂) (.step h₁ h₂), h₃⟩
    | anchor x => cases hs; exact ⟨r, hb, hy⟩
    | duty u => cases hs; obtain ⟨rfl, h⟩ := hy; exact ⟨hb, h⟩
    | pin o =>
      cases hs; obtain ⟨ob, h₁, h₂, h₃, h₄⟩ := hy
      exact ⟨ob, h₁, h₂, r, h₄, r, hb, mem_footprint.2 ⟨hb.lt, h₃, hb.lt, .inl rfl⟩⟩
    | indirect | parent => exact hy.elim

/-- A dependence of the place `q` that the bound declares for `q`, or for what belongs to `q` (B4.7.2). -/
def Allowance.Within (B : Allowance) (S : SC) (q : Nat) (x : Dependence) : Prop := ∃ u y, Belongs S q u ∧ B (.place u) y ∧ (y = x ∨ ∃ l, y = .direct l ∧ x = .indirect l)

/-- **The coverage of all the survivors gives that of the destination and of the places that the operands designate** (B4.7.2): each of their dependences was there before the call, or is declared, or is an anchor that an O7 has put in the place of one of theirs, which has not survived. The reanchoring is the only
alternative that this coverage adds. The parts of the places that existed are the same after the call (S1 §40). -/
theorem covers_exposed {B : Allowance} {st st' : Shared} (h : Covers Θ B st st') (hw : WF3 st.S.flat) (hw' : WF3 st'.S.flat) (hP : ∀ r q, r < st.S.P.length → (partOf st'.S.P r q ↔ partOf st.S.P r q)) {g : Sig} {t : Entering} {s : Survivor} (hs : Exposed g t st st' s)
    (hu : ∀ q, s = .place q → q < st.S.P.length ∧ st'.S.flat.Usable q) {x : Dependence} (hx : Actual Θ st' s x) :
    Actual Θ st s x ∨ B s x ∨ (∃ q, s = .place q ∧ B.Within st'.S q x) ∨ ∃ q r x₀ x₁, s = .place q ∧ x = .anchor x₁ ∧ Belongs st.S q r ∧ x₀ ∈ st.S.D r ∧ x₀ ≠ x₁ ∧ Renewed st st' x₀ x₁ := by
  cases s with
  | context d => exact (h.context d x hs hx).imp_right .inl
  | place q =>
    obtain ⟨r, y, hb, hy, hsn⟩ := (actual_iff hw').1 hx
    rcases h.place q r y (hu q rfl) hb hy with ⟨hb₀, hst⟩ | ⟨u, hqu, hur, x', hsx, hB⟩
    · have seen : y.Seen st.S q r x := by
        cases y with
        | direct l =>
          rcases hsn with ⟨hp, rfl⟩ | ⟨ho, rfl⟩
          · exact .inl ⟨(hP r q hb₀.lt).1 hp, rfl⟩
          · refine .inr ⟨hb₀.resolve_left fun hp => ?_, rfl⟩
            exact part_not_owned hw' (hu q rfl).2 ((hP r q hb₀.lt).2 hp) ho
        | _ => exact hsn
      have own : ∀ y : Dependence, OwnDep Θ st r y → y.Seen st.S q r x → Actual Θ st (.place q) x := fun y h₁ h₂ => (actual_iff hw).2 ⟨r, y, hb₀, h₁, h₂⟩
      cases y with
      | holds a => exact .inl (own (.holds a) hst seen)
      | origin a => exact .inl (own (.origin a) hst seen)
      | direct l => exact .inl (own (.direct l) hst seen)
      | owns u => exact .inl (own (.owns u) hst seen)
      | duty u => exact .inl (own (.duty u) hst seen)
      | pin o => exact .inl (own (.pin o) hst seen)
      | indirect | parent => exact hst.elim
      | anchor x₁ =>
        cases hsn
        obtain ⟨x₀, h₀, hr⟩ := hst
        by_cases he : x₀ = x₁
        · subst he; exact .inl ⟨r, hb₀, h₀⟩
        · exact .inr (.inr (.inr ⟨q, r, x₀, x₁, rfl, rfl, hb₀, h₀, he, hr⟩))
    · refine .inr (.inr (.inl ⟨q, rfl, u, x', hqu, hB, ?_⟩))
      cases y with
      | direct l =>
        rcases hsx with ⟨hp, rfl⟩ | ⟨ho, rfl⟩ <;> rcases hsn with ⟨hp', rfl⟩ | ⟨ho', rfl⟩
        · exact .inl rfl
        · exact .inr ⟨l, rfl, rfl⟩
        · exact (part_not_owned hw' (hu q rfl).2 hp' (hqu.owned hw' ho)).elim
        · exact .inl rfl
      | _ => cases hsx; cases hsn; exact .inl rfl

/-! ## Whose effect a dependence is (B4.7.2; B7.1; B7.9–12)

A survivor can also have a new dependence because of a context that the call has not launched. This dependence is an effect of the contract of that context, and the call only tolerates it. The attribution follows each occurrence on the actual
operations of the activation, between their actual states: what appears between two of them has been made by another context. -/

/-- The request ends a frame (S1 §73; S2 C6, C7): an O7 or a C7. -/
def Demand.Pops : Demand Θ → Prop
  | .bootExit | .exit | .finish => True
  | _ => False

instance (d : Demand Θ) : Decidable d.Pops := by cases d <;> unfold Demand.Pops <;> infer_instance

/-- The operation ends a frame. -/
def Rec.Pops (y : Rec Θ X) : Prop := match y.act with
  | .op _ (.core d) _ _ _ => d.Pops
  | _ => False

/-- The occurrence `x` of a dependence is at `r`, which belongs to `q` (B4.7.2), and it is not an anchor that has ended. -/
structure Seat (Θ : Contracts) (st : Shared) (q r : Nat) (x : Dependence) : Prop where
  belongs : Belongs st.S q r
  own : OwnDep Θ st r x
  active : ∀ a, x = .anchor a → st.S.flat.Active a

/-- The state after the operations `h` of an activation that has started from `st`. -/
def lastOf (st : Shared) (h : Past Θ X) : Shared := (h.getLast?.map (·.post)).getD st

theorem lastOf_nil {st : Shared} : lastOf st ([] : Past Θ X) = st := rfl
theorem lastOf_snoc {st : Shared} {h : Past Θ X} {y : Rec Θ X} : lastOf st (h ++ [y]) = y.post := by simp [lastOf]

/-- **The operation leaves the occurrence where it is** (B4.7.2; S1 §73.4): the same dependence at the same place, on the same support; or an anchor that the end of a frame has replaced, by this very operation, by its first surviving origin. A transfer to another
place is not this: it makes another occurrence. -/
structure Rec.Passes (y : Rec Θ X) (q r : Nat) (x x' : Dependence) : Prop where
  before : Seat Θ y.pre q r x
  after : Seat Θ y.post q r x'
  same : x' = x ∨ y.Pops ∧ ∃ a a', x = .anchor a ∧ x' = .anchor a' ∧ Renewed y.pre y.post a a'

/-- **No operation of `h` has contracted, transported nor attached this occurrence** (B4.7.2; B7.9–12): it was there before them, or another context has made it between two of them, and each later one has left it where it is. Equal final anchors prove nothing here:
each substitution is that of an actual end of a frame. -/
inductive Untouched (Θ : Contracts) (st : Shared) (q r : Nat) : Past Θ X → Dependence → Prop where
  | start {x : Dependence} : Seat Θ st q r x → Untouched Θ st q r [] x
  | kept {h : Past Θ X} {y : Rec Θ X} {x x' : Dependence} : Untouched Θ st q r h x → y.Passes q r x x' → Untouched Θ st q r (h ++ [y]) x'
  | found {h : Past Θ X} {y : Rec Θ X} {x x' : Dependence} : ¬ Seat Θ (lastOf st h) q r x → y.Passes q r x x' → Untouched Θ st q r (h ++ [y]) x'

/-- **The bound covers what the call leaves by its own effects** (B4.7.2; B6.9.4; B7.1; B7.9–12; S1 §64, §79), on the survivors of `Covers`, those that no operand names included: each dependence of a surviving place is one that this place had before by the same part; or no operation of the
activation has made it; or it is declared. A relation that is removed and made again identical is not in the bound: the relation on the prefixes says it. Each live context that an operation of the activation has created has only declared dependences. What the launched tasks do is declared
apart (`Crew.Declares`). -/
structure CoversOwn (Θ : Contracts) (B : Allowance) (st : Shared) (h : Past Θ X) (st' : Shared) : Prop where
  place : ∀ q r x, Outlives st st' (.place q) → Belongs st'.S q r → OwnDep Θ st' r x → (Seat Θ st q r x ∧ ∀ a, x = .anchor a → st'.S.flat.Active a) ∨ Untouched Θ st q r h x ∨ Allowed B st'.S q r x
  context : ∀ d x, Outlives st st' (.context d) → (∃ y ∈ h, y.Creates d) → Actual Θ st' (.context d) x → B (.context d) x

/-- The storage that an operation writes, with the contents that it establishes there (B1.4.2–8): those of an O10, of a store, of an RMW, of a comparison that succeeds, and the representation of the authority that an O8 stores. -/
def Demand.written (S : SC) : Demand Θ → Obs → List (Nat × Nat)
  | .write _ p vs, _ | .store _ p _ vs, _ => (region S p).zip vs
  | .rmw _ p _ f args, .val v => (region S p).map fun l => (l, Θ.modFn f args v)
  | .cas _ p _ _ _ _ n, .cas _ true => (region S p).map fun l => (l, n)
  | .install x _ p, _ => [(p, Θ.repr x)]
  | _, _ => []

/-- **An actual operation in the vocabulary of the types** (B2.3.2; B5.6.4): its public labels, and what it writes, with its actual observation. Nothing of a local form, of a stop nor of a failure is in it. -/
def Rec.performed (x : Rec Θ X) : Performed := match x.act with
  | .op c (.core d) o _ _ => ⟨labels x.pre c d o, d.written x.pre.S o⟩
  | _ => {}

/-- The operation moves the value at `r` (S1 §63): an O4 of a place that contains it, or a launch that transfers one (B7.3; S2 C5). -/
def Rec.Moves (x : Rec Θ X) (r : Nat) : Prop := match x.act with
  | .op _ (.core (.transfer _ src _ _)) _ _ _ => partOf x.pre.S.P r src
  | .op _ (.core (.launch _ _ vs)) _ _ _ => ∃ v ∈ vs, partOf x.pre.S.P r v.2.1
  | _ => False

/-- **The operation discharges the duty of the value at `r`** (B2.3.2; B5.6.4; B6.8.3), by the declaration of its resource, which reads the actual operation and both states: nothing is due there after it, and the operation is not an O4 of this value, which transports the duty. -/
def Rec.Discharges (x : Rec Θ X) (r : Nat) : Prop := ¬ x.Moves r ∧ Θ.Discharges x.performed x.pre x.post r ∧ ¬ Owing Θ x.post r

/-- The operation keeps the duty of the value that was at `r` before it, and this value is at `r'` after it (S1 §63; B5.6.4): an O4 moves it with its source; any other operation leaves it in place, unless it writes a part of it. The duty is still due there.
A value that a launch transfers leaves with the created context (`Rec.Hands`). -/
def Rec.Bears (x : Rec Θ X) (r r' : Nat) : Prop := Owing Θ x.post r' ∧ match x.act with
  | .op _ (.core (.transfer _ src _ dst)) _ _ _ => partOf x.pre.S.P r src ∧ corr x.pre.S.P src dst r = some r' ∨ ¬ partOf x.pre.S.P r src ∧ r' = r
  | .op _ (.core (.write _ p _)) _ _ _ | .op _ (.core (.store _ p _ _)) _ _ _ | .op _ (.core (.rmw _ p _ _ _)) _ _ _ | .op _ (.core (.cas _ p _ _ _ _ _)) _ _ _ => r' = r ∧ ¬ overlap x.pre.S.P p r
  | .op _ (.core (.launch _ _ vs)) _ _ _ => r' = r ∧ ∀ v ∈ vs, ¬ partOf x.pre.S.P r v.2.1
  | _ => r' = r

/-- An operation does not both transport and discharge one duty (B5.6.4: "Transfer transports duties. Mutation is not proof of discharge"). -/
theorem Rec.Discharges.apart {x : Rec Θ X} {r r' : Nat} (hd : x.Discharges r) : ¬ x.Bears r r' := by
  rintro ⟨ho, h⟩
  obtain ⟨hm, -, hn⟩ := hd
  obtain ⟨a, st, st'⟩ := x
  cases a with
  | op c d o ls n =>
    cases d with
    | ext => exact hn (h ▸ ho)
    | core d =>
      cases d <;> first
        | exact hn (h ▸ ho)
        | exact hn (h.1 ▸ ho)
        | (rcases h with ⟨h₁, -⟩ | ⟨-, h₂⟩
           · exact hm h₁
           · exact hn (h₂ ▸ ho))
  | _ => exact hn (h ▸ ho)

/-- **What has become of the duty of the value at `r`**, along the operations `h` (B5.6.4; B6.8.3): it is borne by the value now at `q` (`some q`), or it has been discharged (`none`), by an operation that its resource declares for the place where the
value then was. There is no other case: a duty that is neither borne nor discharged has no course. -/
inductive Course (r : Nat) : Past Θ X → Option Nat → Prop where
  | start : Course r [] (some r)
  | borne {h : Past Θ X} {x : Rec Θ X} {q q' : Nat} : Course r h (some q) → x.Bears q q' → Course r (h ++ [x]) (some q')
  | discharged {h : Past Θ X} {x : Rec Θ X} {q : Nat} : Course r h (some q) → x.Discharges q → Course r (h ++ [x]) none
  | after {h : Past Θ X} {x : Rec Θ X} : Course r h none → Course r (h ++ [x]) none

/-- The operation is a launch that transfers the value at `r`, with its duties, to the place `r'` of the frame of the context `d` that it creates (B7.3; B7.5; S2 C5), by the first transfer whose source contains it. The duty is still due there. -/
def Rec.Hands (x : Rec Θ X) (r d r' : Nat) : Prop := x.Creates d ∧ Owing Θ x.post r' ∧ match x.act with
  | .op _ (.core (.launch _ _ vs)) _ _ _ => ∃ v, (vs.find? fun v => decide (partOf x.pre.S.P r v.2.1)) = some v ∧ corr x.post.S.P v.2.1 (x.pre.S.P.length + v.2.2) r = some r'
  | _ => False

/-- The duty of the value at `r` has passed to the context `d`, at the place `q` of its frame (B5.6.4; B7.10): the operations `h` have followed it up to the launch that transfers it. What this context does of it is in its own contract. -/
def Handed (r : Nat) (h : Past Θ X) (d q : Nat) : Prop := ∃ h₀ x h₁ q₀, h = h₀ ++ x :: h₁ ∧ Course r h₀ (some q₀) ∧ x.Hands q₀ d q

/-- **Between two operations the duty stays with the same value at the same place** (B5.6.4; B7.14): the steps of the others neither discharge it, nor move it, nor replace its value. Interference alone discharges nothing. -/
def Stationary (Θ : Contracts) (st : Shared) (p : Nat) (h : Past Θ X) : Prop := ∀ r, Belongs st.S p r → Bearer Θ st r → ∀ h₀ x h₁ q, h = h₀ ++ x :: h₁ → Course r h₀ (some q) →
  Owing Θ x.pre q ∧ ∀ l ∈ region x.pre.S q, x.pre.V l = (lastOf st h₀).V l ∧ x.pre.S.I l = (lastOf st h₀).S.I l

/-- The receiver of a call (B4.3; B6.8.3): the place of the first parameter. -/
def Entering.receiver (t : Entering) : Option Nat := ((t.args.find? fun v => decide (v.1 = 0)).bind fun v => v.2.desig?).map (·.2)

/-- `q` is in the charge of the error that the destination of the call holds (B5.1.1; B5.6.4): a part of a value of the payload of the failure, or a storage that it owns. -/
def Charged (g : Sig) (t : Entering) (S : SC) (q : Nat) : Prop := ∃ h ∈ g.channel, ∃ d ∈ t.dest, ∃ s ∈ g.result, ∃ k ∈ h.failureParts, ∃ l, s.locate S.P d.2 k = some l ∧ Belongs S l q

/-- **T1 at a resumption** (B5.6.4, first paragraph; B6.8.3), for the receiver `p` of the operands `t`, between the state `st` before the O6 and the state `st'` after the O7, on the actual operations `h`, for the outcome `i` and its declared bound `B`:

* `consumed`: no duty remains on the receiver, and its former value is not there any more;
* `settled`: each duty that it bore has been discharged by an operation that its resource declares, or is due in a survivor for which the bound declares it, or has passed with its value to a context that the call has launched, for which the bound declares it;
* `returned`: on an error the value that bears it is in the charge that is delivered, and so is each right that the receiver held and that is still active: a place of the caller that would receive it otherwise is refused, even declared. -/
structure Relinquished (B : Allowance) (g : Sig) (t : Entering) (p : Nat) (st : Shared) (i : Reply) (h : Past Θ X) (st' : Shared) : Prop where
  consumed : (∀ r, Belongs st'.S p r → ¬ Owing Θ st' r) ∧ ∀ l ∈ region st'.S p, st'.S.I l ≠ .init
  settled : ∀ r, Belongs st.S p r → Bearer Θ st r → (∃ o, Course r h o ∧ ∀ q, o = some q → ∃ s, Outlives st st' (.place s) ∧ Belongs st'.S s q ∧ Owing Θ st' q ∧ B (.place s) (.duty q)) ∨
    ∃ d q, Handed r h d q ∧ B (.context d) (.duty q)
  returned : i = .failure → (∀ r q, Belongs st.S p r → Bearer Θ st r → Course r h (some q) → Charged g t st'.S q) ∧
    ∀ (a : Nat) (y y' : Authority) (u : Nat), st.S.A[a]? = some y → y.active = true → y.holder = .place u → Belongs st.S p u → st'.S.A[a]? = some y' → y'.active = true → ∃ u', y'.holder = .place u' ∧ Charged g t st'.S u'

/-- **What each contract owes at each outcome besides its relation** (B4.7.2; B5.6.4; B6.9.4; B7.1; B7.9–12): its bound covers what the operations of the call leave; the receiver of an `end self` function is relinquished, for the same bound, and no step of another context has touched
its duties; and the bound contains what the tasks that the call has launched can leave. A `move` keeps its own contract. -/
def Pact.Settles (W : Crew Θ X) (K : Pact Θ X) (lam : K.Param) (c : Nat) (t : Entering) (st : Shared) (i : Reply) (h : Past Θ X) (st' : Shared) : Prop :=
  CoversOwn Θ (K.bound i lam c t st) st h st' ∧
    (K.sig.endSelf = true → ∃ p, t.receiver = some p ∧ Relinquished (K.bound i lam c t st) K.sig t p st i h st' ∧ Stationary Θ st p h) ∧
    W.Declares h st (K.bound i lam c t st)

section
variable {W : Crew Θ X} {K : Pact Θ X} {lam : K.Param} {c : Nat} {t : Entering} {st st' : Shared} {i : Reply} {h : Past Θ X}

theorem Pact.Settles.covers (hs : K.Settles W lam c t st i h st') : CoversOwn Θ (K.bound i lam c t st) st h st' := hs.1
theorem Pact.Settles.ends (hs : K.Settles W lam c t st i h st') (he : K.sig.endSelf = true) :
    ∃ p, t.receiver = some p ∧ Relinquished (K.bound i lam c t st) K.sig t p st i h st' ∧ Stationary Θ st p h := hs.2.1 he
theorem Pact.Settles.declares (hs : K.Settles W lam c t st i h st') : W.Declares h st (K.bound i lam c t st) := hs.2.2

end

/-- After an operation the value of a duty is at one place at most (S1 §63). -/
theorem Rec.Bears.unique {x : Rec Θ X} {r r' r'' : Nat} (h : x.Bears r r') (h' : x.Bears r r'') : r' = r'' := by
  obtain ⟨-, h⟩ := h; obtain ⟨-, h'⟩ := h'
  obtain ⟨a, st, st'⟩ := x
  cases a with
  | op c d o ls n =>
    cases d with
    | core d =>
      cases d <;> first
        | exact h.trans h'.symm
        | exact h.1.trans h'.1.symm
        | (rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
           · exact Option.some.inj (h₂.symm.trans h₄)
           · exact absurd h₁ h₃
           · exact absurd h₃ h₁
           · exact h₂.trans h₄.symm)
    | ext => exact h.trans h'.symm
  | _ => exact h.trans h'.symm

/-- The duty of a value has one course (B5.6.4). -/
theorem Course.unique {r : Nat} {h : Past Θ X} {o : Option Nat} (h₁ : Course r h o) : ∀ {o' : Option Nat}, Course r h o' → o = o' := by
  induction h₁ with
  | start =>
    intro o' h₂
    generalize hl : ([] : Past Θ X) = l at h₂
    cases h₂ <;> first | rfl | simp at hl
  | borne h₁ hb ih =>
    intro o' h₂
    generalize hl : _ ++ [_] = l at h₂
    cases h₂ with
    | start => simp at hl
    | borne h₂ hb' =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases hx; cases ih h₂
      rw [hb.unique hb']
    | discharged h₂ hd =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases hx; cases ih h₂
      exact absurd hb hd.apart
    | after h₂ =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases ih h₂
  | discharged h₁ hd ih =>
    intro o' h₂
    generalize hl : _ ++ [_] = l at h₂
    cases h₂ with
    | start => simp at hl
    | borne h₂ hb =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases hx; cases ih h₂
      exact absurd hb hd.apart
    | discharged | after => rfl
  | after h₁ ih =>
    intro o' h₂
    generalize hl : _ ++ [_] = l at h₂
    cases h₂ with
    | start => simp at hl
    | borne h₂ | discharged h₂ =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases ih h₂
    | after => rfl

/-- **A residue elsewhere than in the charge is refused** (B5.6.4: "A residual resource returned on failure travels in the error charge"), whatever the bound declares: a place that a parameter of the caller designates is no channel of restitution. -/
theorem residue_refused {B : Allowance} {g : Sig} {t : Entering} {p r q : Nat} {st st' : Shared} {h : Past Θ X} (hr : Belongs st.S p r) (hb : Bearer Θ st r) (hc : Course r h (some q))
    (hq : ¬ Charged g t st'.S q) : ¬ Relinquished B g t p st .failure h st' := fun hR => hq ((hR.returned rfl).1 r q hr hb hc)

/-- A history without launch hands nothing over. -/
theorem Handed.none {r d q : Nat} {h : Past Θ X} (hn : ∀ x ∈ h, ∀ d, ¬ x.Creates d) : ¬ Handed r h d q := by
  rintro ⟨h₀, x, h₁, q₀, rfl, -, hd, -⟩
  exact hn x (by simp) d hd

/-- **A duty that is neither borne, nor discharged, nor handed over is refused** (B5.6.4: "Mutation is not proof of discharge"), for every outcome and every bound. -/
theorem loss_refused {B : Allowance} {g : Sig} {t : Entering} {p r : Nat} {st st' : Shared} {i : Reply} {h : Past Θ X} (hr : Belongs st.S p r) (hb : Bearer Θ st r) (hc : ∀ o, ¬ Course r h o)
    (hn : ∀ d q, ¬ Handed r h d q) : ¬ Relinquished B g t p st i h st' := fun hR => (hR.settled r hr hb).elim (fun ⟨o, ho, _⟩ => hc o ho) fun ⟨d, q, hd, _⟩ => hn d q hd

end Ern.ControlFlow
