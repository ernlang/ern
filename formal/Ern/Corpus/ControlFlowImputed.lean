import Ern.Corpus.ControlFlowTransmitted
import Ern.Corpus.ControlFlowEndings
import Ern.Corpus.ControlFlowRetained
import Ern.ControlFlow.Attributed

/-!
# Control flow corpus: whose effect a surviving dependence is (test module)

The attribution of a dependence to the operations of a call, or to another context, is evaluated on the actual operations of the call (B4.7.2; B7.1; B7.9–12):

* `alien`: the occurrences that no operation of the call has made (`Untouched`), listed; `alien_iff`;
* `imputed`, `escaped`: the coverage by a bound, and its failure for the empty bound;
* the pairs: a task that attaches a dependence during a call that it does not belong to; the same operation by the call; a transfer of a right from a place of the caller to another one.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles
open Ern.Corpus.ControlFlow.Points (Limit ownDeps mem_ownDeps)

/-- The places whose end is owed, evaluated. -/
def owes (st : Shared) (r : Nat) : Bool := decide (st.S.flat.Usable r ∧ ∃ l ∈ region st.S r, st.V l = some 49)

theorem owes_iff (st : Shared) (r : Nat) : Owing Θf st r ↔ owes st r = true := owing_iff.trans decide_eq_true_iff.symm

/-- The occurrences at `r`, which belongs to `q` (`Seat`), listed. -/
def seats (q r : Nat) (st : Shared) : List Dependence := if Belongs st.S q r then (ownDeps owes st r).filter fun x => match x with | .anchor a => decide (st.S.flat.Active a) | _ => true else []

theorem mem_seats {q r : Nat} {st : Shared} {x : Dependence} : x ∈ seats q r st ↔ Seat Θf st q r x := by
  unfold seats
  split
  · rename_i hb
    rw [List.mem_filter, mem_ownDeps owes owes_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨hb, h₁, fun a e => ?_⟩
      subst e; exact of_decide_eq_true h₂
    · rintro ⟨-, h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      cases x with
      | anchor a => exact decide_eq_true (h₂ a rfl)
      | _ => rfl
  · rename_i hb; exact ⟨nofun, fun h => absurd h.belongs hb⟩

/-- The condition of `Rec.Passes` on the two occurrences. -/
def samePass (y : Rec Θf Empty) (x x' : Dependence) : Bool := decide (x' = x) || (decide y.Pops && match x, x' with | .anchor a, .anchor a' => decide (Renewed y.pre y.post a a') | _, _ => false)

theorem passes_iff {q r : Nat} {y : Rec Θf Empty} {x x' : Dependence} : y.Passes q r x x' ↔ x ∈ seats q r y.pre ∧ x' ∈ seats q r y.post ∧ samePass y x x' = true := by
  rw [mem_seats, mem_seats]
  have key : samePass y x x' = true ↔ (x' = x ∨ y.Pops ∧ ∃ a a', x = .anchor a ∧ x' = .anchor a' ∧ Renewed y.pre y.post a a') := by
    unfold samePass
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq]
    refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
    constructor
    · intro h
      split at h
      · exact ⟨_, _, rfl, rfl, of_decide_eq_true h⟩
      · cases h
    · rintro ⟨a, a', rfl, rfl, h⟩; exact decide_eq_true h
  rw [key]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- The last state, and the occurrences that no operation has made, after one more operation. -/
def passing₁ (q r : Nat) (s : Shared × List Dependence) (y : Rec Θf Empty) : Shared × List Dependence :=
  (y.post, (seats q r y.post).filter fun x' => (seats q r y.pre).any fun x => samePass y x x' && (decide (x ∈ s.2) || !decide (x ∈ seats q r s.1)))

/-- **The occurrences that no operation of `h` has made** (`Untouched`; B4.7.2), at `r`, which belongs to `q`. -/
def alien (st : Shared) (q r : Nat) (h : Past Θf Empty) : List Dependence := (h.foldl (passing₁ q r) (st, seats q r st)).2

theorem untouched_nil {st : Shared} {q r : Nat} {x : Dependence} : Untouched Θf st q r ([] : Past Θf Empty) x ↔ Seat Θf st q r x := by
  refine ⟨fun h => ?_, .start⟩
  generalize e : ([] : Past Θf Empty) = h' at h
  cases h with
  | start hs => exact hs
  | kept | found => simp at e

theorem untouched_snoc {st : Shared} {q r : Nat} {h : Past Θf Empty} {y : Rec Θf Empty} {x' : Dependence} : Untouched Θf st q r (h ++ [y]) x' ↔ ∃ x, y.Passes q r x x' ∧ (Untouched Θf st q r h x ∨ ¬ Seat Θf (lastOf st h) q r x) := by
  refine ⟨fun hu => ?_, fun ⟨x, hp, hx⟩ => hx.elim (fun h => .kept h hp) fun h => .found h hp⟩
  generalize e : h ++ [y] = h' at hu
  cases hu with
  | start hs => simp at e
  | kept hu hp => obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl; cases List.cons.inj e₂ |>.1; subst e₁; exact ⟨_, hp, .inl hu⟩
  | found hu hp => obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl; cases List.cons.inj e₂ |>.1; subst e₁; exact ⟨_, hp, .inr hu⟩

theorem alien_iff {st : Shared} {q r : Nat} : ∀ (n : Nat) (h : Past Θf Empty), h.length = n → (h.foldl (passing₁ q r) (st, seats q r st)).1 = lastOf st h ∧ ∀ x, x ∈ alien st q r h ↔ Untouched Θf st q r h x
  | 0, h, e => by
    cases List.length_eq_zero_iff.1 e
    exact ⟨rfl, fun x => by rw [untouched_nil, ← mem_seats]; rfl⟩
  | n + 1, h, e => by
    rcases List.eq_nil_or_concat h with rfl | ⟨h₀, y, rfl⟩
    · cases e
    · rw [List.concat_eq_append] at e ⊢
      have hn : h₀.length = n := by simpa using e
      obtain ⟨h₁, h₂⟩ := alien_iff n h₀ hn
      refine ⟨by rw [List.foldl_append, lastOf_snoc]; rfl, fun x' => ?_⟩
      unfold alien
      rw [List.foldl_append]
      show x' ∈ (passing₁ q r (h₀.foldl (passing₁ q r) (st, seats q r st)) y).2 ↔ _
      rw [untouched_snoc]
      show x' ∈ (seats q r y.post).filter _ ↔ _
      rw [List.mem_filter, h₁]
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨h₃, x, h₄, h₅, h₆⟩
        exact ⟨x, passes_iff.2 ⟨h₄, h₃, h₅⟩, h₆.imp (h₂ x).1 fun h => mt mem_seats.2 h⟩
      · rintro ⟨x, hp, hx⟩
        obtain ⟨g₁, g₂, g₃⟩ := passes_iff.1 hp
        exact ⟨g₂, x, g₁, g₃, hx.imp (h₂ x).2 fun h => mt mem_seats.1 h⟩

/-! ## The coverage -/

/-- The occurrence `x` at `r`, for the survivor `q`, was there before the call, or is not one that the call has made. -/
def innocent (st : Shared) (h : Past Θf Empty) (st' : Shared) (q r : Nat) (x : Dependence) : Bool := (decide (x ∈ seats q r st) && match x with | .anchor a => decide (st'.S.flat.Active a) | _ => true) || decide (x ∈ alien st q r h)

theorem innocent_iff {st st' : Shared} {h : Past Θf Empty} {q r : Nat} {x : Dependence} : innocent st h st' q r x = true ↔ (Seat Θf st q r x ∧ ∀ a, x = .anchor a → st'.S.flat.Active a) ∨ Untouched Θf st q r h x := by
  unfold innocent
  rw [Bool.or_eq_true, decide_eq_true_eq, (alien_iff h.length h rfl).2, Bool.and_eq_true, decide_eq_true_eq, mem_seats]
  refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
  cases x with
  | anchor a => exact ⟨fun h _ e => by cases e; exact of_decide_eq_true h, fun h => decide_eq_true (h a rfl)⟩
  | _ => exact ⟨nofun, fun _ => rfl⟩

/-- The coverage of what the call leaves by its bound `B`, evaluated, for a call that creates no context: `B` declares a dependence at the place that bears it. -/
def imputing (B : Limit) (st : Shared) (h : Past Θf Empty) (st' : Shared) : Bool :=
  ((List.range st'.S.P.length).all fun r => (ownDeps owes st' r).all fun x => (List.range st.S.P.length).all fun q => !(decide (Belongs st'.S q r) && decide (st'.S.flat.Usable q)) || innocent st h st' q r x || B (.place r) x) &&
    (List.range st'.S.C.length).all fun d => !decide (st'.S.Live d) || decide (st.S.Live d)

theorem imputed {B : Limit} {st st' : Shared} {h : Past Θf Empty} (hi : imputing B st h st' = true) : CoversOwn Θf (fun s x => B s x = true) st h st' := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 hi
  refine ⟨fun q r x hs hb hx => ?_, fun d x hs _ _ => ?_⟩
  · have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h₁ r (List.mem_range.2 hb.lt)) x ((mem_ownDeps owes owes_iff).2 hx)) q (List.mem_range.2 hs.1)
    rw [decide_eq_true hb, decide_eq_true hs.2] at this
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
    rcases this with h | h
    · exact (innocent_iff.1 h).imp_right .inl
    · have self : partOf st'.S.P r r := ⟨hb.lt, .inl rfl⟩
      refine .inr (.inr ⟨r, hb, .inl self, x, ?_, h⟩)
      cases x with
      | direct l => exact .inl ⟨self, rfl⟩
      | _ => rfl
  · have hlt : d < st'.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hs.1]; nofun)
    have := List.all_eq_true.1 h₂ d (List.mem_range.2 hlt)
    rw [decide_eq_true hs.1, Bool.not_true, Bool.false_or] at this
    exact absurd (of_decide_eq_true this) hs.2

/-- A dependence of a survivor that the call has made, and that an empty bound does not declare. -/
def Escapes (st : Shared) (h : Past Θf Empty) (st' : Shared) (q r : Nat) (x : Dependence) : Prop := (q < st.S.P.length ∧ st'.S.flat.Usable q) ∧ Belongs st'.S q r ∧ x ∈ ownDeps owes st' r ∧ innocent st h st' q r x = false

instance (st : Shared) (h : Past Θf Empty) (st' : Shared) (q r : Nat) (x : Dependence) : Decidable (Escapes st h st' q r x) := by unfold Escapes; infer_instance

theorem Escapes.uncovered {st st' : Shared} {h : Past Θf Empty} {q r : Nat} {x : Dependence} (he : Escapes st h st' q r x) : ¬ CoversOwn Θf (fun _ _ => False) st h st' := fun hC => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := he
  rcases hC.place q r x h₁ h₂ ((mem_ownDeps owes owes_iff).1 h₃) with h | h | ⟨_, _, _, _, _, h⟩
  · rw [innocent_iff.2 (.inl h)] at h₄; cases h₄
  · rw [innocent_iff.2 (.inr h)] at h₄; cases h₄
  · exact h

/-! ## The pairs (B4.7.2; B6.9.4; B7.1; B7.9–12) -/

/-- The operations of the context 0 from the one of number `k` on, which is the O6 of a call, and the state before it. -/
def callOf (k : Nat) (h : Past Θf Empty) (φ : Shared → Past Θf Empty → Prop) : Prop := OptP (h[k]?) (fun y => φ y.pre ((h.drop k).filter (·.ownOp 0))) False

theorem callOf.imp {k : Nat} {h : Past Θf Empty} {φ ψ : Shared → Past Θf Empty → Prop} (hi : ∀ st l, φ st l → ψ st l) (hc : callOf k h φ) : callOf k h ψ := by
  unfold callOf at hc ⊢
  cases hy : h[k]? with
  | none => rw [hy] at hc; exact hc
  | some y => rw [hy] at hc; exact hi _ _ hc

instance (k : Nat) (h : Past Θf Empty) (φ : Shared → Past Θf Empty → Prop) [∀ st l, Decidable (φ st l)] : Decidable (callOf k h φ) := by
  unfold callOf
  cases h[k]? with
  | none => exact .isFalse id
  | some y => exact inferInstanceAs (Decidable (φ _ _))

theorem Told.imp {l : List Move} {φ ψ : Past Θf Empty → Shared → Prop} (hi : ∀ h st, φ h st → ψ h st) (h : Told l φ) : Told l ψ := let ⟨h, st, h₁, h₂, h₃, h₄⟩ := h; ⟨h, st, h₁, h₂, h₃, hi _ _ h₄⟩

/-- Y and Z are the places 0 and 1. W, the context 1, has an observation of Y, the authority 2, and `Modify` on Z, the authority 3. Then the entry calls a function without parameter; W attaches Z to its access to Y during the call, and the function returns. -/
def besides : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 1 .modify, .none), (0, .launch [2, 3] [] [], .none), (0, .enter [] [], .none), (1, .depend 3 1 2, .none), (0, .exit, .none)]

/-- The same access, but the function has it, and makes the O5 itself. -/
def attaching : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 1 .modify, .none), (0, .enter [2, 3] [], .none), (0, .depend 3 1 2, .none), (0, .exit, .none)]

/-- What declares that Z can depend on an anchor. -/
def tiesZ : Limit
  | .place 1, .anchor _ => true
  | _, _ => false

/-- **An independent effect during a call** (B4.7.2; B7.1): the caller finds a new dependence of Z after the return. When W has made it, the empty bound of the function covers what the call leaves: no operation of the call has made it, and the contract of W answers for it. When the function has made it, the empty bound does not cover it, and a bound that declares it does. The final anchors of Z
are of the same kind in both cases: it is the operations that decide. -/
theorem effect_of_other : Told besides (fun h st => st.S.D 1 = [2] ∧ callOf 6 h fun st₀ l => l.length = 2 ∧ CoversOwn Θf (fun _ _ => False) st₀ l st) ∧
    Told attaching (fun h st => st.S.D 1 = [0] ∧ callOf 5 h fun st₀ l => ¬ CoversOwn Θf (fun _ _ => False) st₀ l st ∧ CoversOwn Θf (fun s x => tiesZ s x = true) st₀ l st) := by
  have H₁ : Told besides (fun h st => st.S.D 1 = [2] ∧ callOf 6 h fun st₀ l => l.length = 2 ∧ imputing (fun _ _ => false) st₀ l st = true) := told (by decide +kernel)
  have H₂ : Told attaching (fun h st => st.S.D 1 = [0] ∧ callOf 5 h fun st₀ l => Escapes st₀ l st 1 1 (.anchor 0) ∧ imputing tiesZ st₀ l st = true) := told (by decide +kernel)
  exact ⟨H₁.imp fun h st ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp fun _ _ ⟨g₁, g₂⟩ => ⟨g₁, (imputed g₂).larger fun _ _ e => by cases e⟩⟩, H₂.imp fun h st ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp fun _ _ ⟨g₁, g₂⟩ => ⟨g₁.uncovered, imputed g₂⟩⟩⟩

/-- Y, A and B are the places 0, 1 and 2. A stores the right 3 on Y. The function has received `Modify` on A and on B, the authorities 4 and 5, and moves A to B by an O4. -/
def carrying : List Move := [(0, .bootEnter [] [cell, cell, cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .install 3 1 1, .none), (0, .derive 1 1 .modify, .none), (0, .derive 2 2 .modify, .none), (0, .enter [4, 5] [], .none), (0, .transfer 4 1 5 2, .none), (0, .exit, .none)]

/-- What declares that B can hold the right 3 on Y, which comes from the owner of Y, and that it is its anchor. -/
def carriesB : Limit
  | .place 2, .holds 3 | .place 2, .origin 0 | .place 2, .direct 0 | .place 2, .anchor 3 => true
  | _, _ => false

/-- **A relation that is older than the call, and that goes to another survivor** (B4.7.2; B6.9.4): the right 3 was there before the call, in A. The O4 of the function brings it to B without any O5 nor any O1: an empty bound does not cover it, and a bound that declares it for B does. -/
theorem carried_to_third : Told carrying fun h st => OptP (st.S.A[3]?) (fun y => y.active = true ∧ y.holder = .place 2) False ∧ callOf 6 h fun st₀ l => OptP (st₀.S.A[3]?) (fun y => y.active = true ∧ y.holder = .place 1) False ∧
    ¬ CoversOwn Θf (fun _ _ => False) st₀ l st ∧ CoversOwn Θf (fun s x => carriesB s x = true) st₀ l st := by
  have H : Told carrying fun h st => OptP (st.S.A[3]?) (fun y => y.active = true ∧ y.holder = .place 2) False ∧ callOf 6 h fun st₀ l => OptP (st₀.S.A[3]?) (fun y => y.active = true ∧ y.holder = .place 1) False ∧
      Escapes st₀ l st 2 2 (.holds 3) ∧ imputing carriesB st₀ l st = true := told (by decide +kernel)
  exact H.imp fun h st ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp fun _ _ ⟨g₁, g₂, g₃⟩ => ⟨g₁, g₂.uncovered, imputed g₃⟩⟩

end Ern.Corpus.ControlFlow.Scripts
