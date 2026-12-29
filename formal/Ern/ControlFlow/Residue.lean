import Ern.ControlFlow.Contract

/-!
# What a call leaves to its caller, and the duties of a consumed receiver (B4.7.2, B5.6.4, B6.8.3)

`specs/ERN_Control_Flow_Specification_v0.md`, B4.7.2, B5.6.4 and B6.8.3; S1 §63, §79.

* `Belongs`, `Actual`, `Exposed`, `Covers`: the actual dependences of a survivor in a state, the survivors that a call exposes, and the coverage by a declared bound;
* `Owing`, `Bearer`: a value whose termination contract refuses some end, and the least parts that bear such a duty;
* `Rec.Bears`, `Course`: the duty followed on the actual operations, from its bearer: with the value through an O4, in place otherwise, up to an operation that the protocol of the resource declares as its discharge. A value that is replaced, ended or changed without
  this discharge has no course: the duty is lost;
* `Relinquished`: the three requirements on an `end self` receiver at a resumption (T1).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The survivors of a call (B4.7.2) -/

/-- `r` is a part of the place `q`, or a storage that such a part owns, transitively (S1 §40, §41). -/
def Belongs (S : SC) (q r : Nat) : Prop := partOf S.P r q ∨ OwnedIn S.P q r

/-- **The actual dependences** of a survivor in the state `st` (B4.7.2). For a place: the active authorities that it or its storages hold, their origins, the leaves that they cover, with those that only a
storage gives apart; the storages; the anchors of its dependences (S1 §44); the values with a due duty, those that some boundary could not end (`EndAdmissible`); and the active pins on its leaves. For a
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
  | .place q, .duty r => Belongs S q r ∧ S.flat.Usable r ∧ ∃ c k, ¬ Θ.EndAdmissible ⟨c, st⟩ (partAt st r) k
  | .place q, .pin o => ∃ ob, S.pins[o]? = some ob ∧ ob.active = true ∧ ∃ l ∈ ob.leaves, ∃ r, Belongs S q r ∧ l ∈ region S r
  | .place _, .parent _ => False
  | .context d, .parent f => S.ctxParent d = some f
  | .context d, .holds a => ∃ y f, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d
  | .context d, .origin x => ∃ a y f, S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d ∧ x ∈ S.flat.ancs a
  | .context d, .direct l => ∃ (a : Nat) (y : Authority) (f : Nat), S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk d ∧ l ∈ y.footprint
  | .context _, _ => False

/-- The survivors that a call exposes to its caller (B4.7.2): the destination, each place that a yielded `Modify` designates, and each live context that was not live before. -/
def Exposed (g : Sig) (t : Entering) (st st' : Shared) : Survivor → Prop
  | .place q => ∃ b ∈ t.bindings g, b.mode = .modify ∧ b.place = q
  | .context d => st'.S.Live d ∧ ¬ st.S.Live d

/-- **The bound covers the actual dependences** (B4.7.2): each dependence of an exposed survivor after the call was there before it, or is declared. -/
def Covers (Θ : Contracts) (B : Allowance) (g : Sig) (t : Entering) (st st' : Shared) : Prop :=
  ∀ s, Exposed g t st st' s → ∀ x, Actual Θ st' s x → Actual Θ st s x ∨ B s x

/-! ## The duties of a receiver (B5.6.4; B2.3.2) -/

/-- The value at `r` has a due duty (B2.3.2, B5.6.4): it is usable, and its termination contract refuses its end at some boundary. -/
def Owing (Θ : Contracts) (st : Shared) (r : Nat) : Prop := st.S.flat.Usable r ∧ ∃ c k, ¬ Θ.EndAdmissible ⟨c, st⟩ (partAt st r) k

/-- `r` bears a duty itself: it is due, and no proper part of it is (B2.3.2: "partial aggregates"). -/
def Bearer (Θ : Contracts) (st : Shared) (r : Nat) : Prop := Owing Θ st r ∧ ∀ q, partOf st.S.P q r → q ≠ r → ¬ Owing Θ st q

/-- The operation keeps the duty of the value that was at `r` before it, and this value is at `r'` after it (S1 §63; B5.6.4): an O4 moves it with its source; any other operation leaves it in place, unless it writes a part of it. The duty is still due there. -/
def Rec.Bears (x : Rec Θ X) (r r' : Nat) : Prop := Owing Θ x.post r' ∧ match x.act with
  | .op _ (.core (.transfer _ src _ dst)) _ _ _ => partOf x.pre.S.P r src ∧ corr x.pre.S.P src dst r = some r' ∨ ¬ partOf x.pre.S.P r src ∧ r' = r
  | .op _ (.core (.write _ p _)) _ _ _ | .op _ (.core (.store _ p _ _)) _ _ _ | .op _ (.core (.rmw _ p _ _ _)) _ _ _ | .op _ (.core (.cas _ p _ _ _ _ _)) _ _ _ => r' = r ∧ ¬ overlap x.pre.S.P p r
  | _ => r' = r

/-- **What has become of the duty of the value at `r`**, along the operations `h` (B5.6.4; B6.8.3): it is borne by the value now at `q` (`some q`), or it has been discharged (`none`), by an operation that the protocol of the resource declares for the place where the
value then was, and after which nothing is due there. There is no other case: a duty that is neither borne nor discharged has no course. -/
inductive Course (discharges : Rec Θ X → Nat → Prop) (r : Nat) : Past Θ X → Option Nat → Prop where
  | start : Course discharges r [] (some r)
  | borne {h : Past Θ X} {x : Rec Θ X} {q q' : Nat} : Course discharges r h (some q) → x.Bears q q' → Course discharges r (h ++ [x]) (some q')
  | discharged {h : Past Θ X} {x : Rec Θ X} {q : Nat} : Course discharges r h (some q) → discharges x q → ¬ Owing Θ x.post q → Course discharges r (h ++ [x]) none
  | after {h : Past Θ X} {x : Rec Θ X} : Course discharges r h none → Course discharges r (h ++ [x]) none

/-- The receiver of a call (B4.3; B6.8.3): the place of the first parameter. -/
def Entering.receiver (t : Entering) : Option Nat := ((t.args.find? fun v => decide (v.1 = 0)).bind fun v => v.2.desig?).map (·.2)

/-- `q` is in the charge of the error that the destination of the call holds (B5.1.1; B5.6.4): a part of a value of the payload of the failure, or a storage that it owns. -/
def Charged (g : Sig) (t : Entering) (S : SC) (q : Nat) : Prop := ∃ h ∈ g.channel, ∃ d ∈ t.dest, ∃ s ∈ g.result, ∃ k ∈ h.failureParts, ∃ l, s.locate S.P d.2 k = some l ∧ Belongs S l q

/-- **T1 at a resumption** (B5.6.4, first paragraph; B6.8.3), for the receiver `p` of the operands `t`, between the state `st` before the O6 and the state `st'` after the O7, on the actual operations `h`, for the outcome `i` and its declared bound `B`:

* `consumed`: no duty remains on the receiver, and its former value is not there any more;
* `settled`: each duty that it bore has been discharged by the protocol of the resource, or is due in a survivor of the caller for which the bound declares it;
* `returned`: on an error the value that bears it is in the charge that is delivered, and so is each right that the receiver held and that is still active: a place of the caller that would receive it otherwise is refused, even declared. -/
structure Relinquished (discharges : Rec Θ X → Nat → Prop) (B : Allowance) (g : Sig) (t : Entering) (p : Nat) (st : Shared) (i : Reply) (h : Past Θ X) (st' : Shared) : Prop where
  consumed : (∀ r, Belongs st'.S p r → ¬ Owing Θ st' r) ∧ ∀ l ∈ region st'.S p, st'.S.I l ≠ .init
  settled : ∀ r, Belongs st.S p r → Bearer Θ st r → ∃ o, Course discharges r h o ∧ ∀ q, o = some q → ∃ s, Exposed g t st st' (.place s) ∧ Actual Θ st' (.place s) (.duty q) ∧ B (.place s) (.duty q)
  returned : i = .failure → (∀ r q, Belongs st.S p r → Bearer Θ st r → Course discharges r h (some q) → Charged g t st'.S q) ∧
    ∀ (a : Nat) (y y' : Authority) (u : Nat), st.S.A[a]? = some y → y.active = true → y.holder = .place u → Belongs st.S p u → st'.S.A[a]? = some y' → y'.active = true → ∃ u', y'.holder = .place u' ∧ Charged g t st'.S u'

/-- What a contract owes for an `end self` receiver, at each outcome (B5.6.4): it declares the discharge and a bound, the bound of this outcome covers what the call leaves, and the receiver is relinquished. Nothing for another signature: a `move` keeps its own contract. -/
def Pact.Settles (K : Pact Θ X) (lam : K.Param) (c : Nat) (t : Entering) (st : Shared) (i : Reply) (h : Past Θ X) (st' : Shared) : Prop := K.sig.endSelf = true →
  ∃ e, K.ending = some e ∧ ∃ p, t.receiver = some p ∧ Covers Θ (e.bound i lam c t st) K.sig t st st' ∧ Relinquished e.discharges (e.bound i lam c t st) K.sig t p st i h st'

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

/-- The duty of a value has one course (B5.6.4), if no operation is both its discharge and a move of it. -/
theorem Course.unique {d : Rec Θ X → Nat → Prop} {r : Nat} (hd : ∀ x q q', d x q → ¬ Owing Θ x.post q → ¬ x.Bears q q') {h : Past Θ X} {o : Option Nat} (h₁ : Course d r h o) : ∀ {o' : Option Nat}, Course d r h o' → o = o' := by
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
    | discharged h₂ hd' hn =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases hx; cases ih h₂
      exact absurd hb (hd _ _ _ hd' hn)
    | after h₂ =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases ih h₂
  | discharged h₁ hd' hn ih =>
    intro o' h₂
    generalize hl : _ ++ [_] = l at h₂
    cases h₂ with
    | start => simp at hl
    | borne h₂ hb =>
      obtain ⟨rfl, hx⟩ := List.append_inj' hl rfl
      cases hx; cases ih h₂
      exact absurd hb (hd _ _ _ hd' hn)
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
theorem residue_refused {d : Rec Θ X → Nat → Prop} {B : Allowance} {g : Sig} {t : Entering} {p r q : Nat} {st st' : Shared} {h : Past Θ X} (hr : Belongs st.S p r) (hb : Bearer Θ st r) (hc : Course d r h (some q))
    (hq : ¬ Charged g t st'.S q) : ¬ Relinquished d B g t p st .failure h st' := fun hR => hq ((hR.returned rfl).1 r q hr hb hc)

/-- **A duty that is neither borne nor discharged is refused** (B5.6.4: "Mutation is not proof of discharge"), for every outcome and every bound. -/
theorem loss_refused {d : Rec Θ X → Nat → Prop} {B : Allowance} {g : Sig} {t : Entering} {p r : Nat} {st st' : Shared} {i : Reply} {h : Past Θ X} (hr : Belongs st.S p r) (hb : Bearer Θ st r) (hc : ∀ o, ¬ Course d r h o) :
    ¬ Relinquished d B g t p st i h st' := fun hR => let ⟨o, ho, _⟩ := hR.settled r hr hb; hc o ho

end Ern.ControlFlow
