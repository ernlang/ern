import Ern.Corpus.ControlFlowTrial
import Ern.Corpus.ControlFlowAssign

/-!
# Control flow corpus: the evaluation of a bound and of the end of a receiver (test module)

What a contract owes besides its relation (`Extra`), evaluated on two states and on the operations between them, for the contracts of the witnesses:

* `covering`: the bound of an outcome covers what the call leaves to each survivor (`Covers`, B4.7.2; B6.9.4);
* `course`: the operation after which a duty of the receiver is discharged, or the place that bears it at the end (`Course`, B5.6.4);
* `relinquishing`: the three requirements of T1 (`Relinquished`); `violating`: what refutes them, whatever the bound is;
* `Stated.more`, `Stated.extra`: both together, for the declared bounds of a program;
* `emptied`: the discharge that the contracts of the witnesses declare (`zeroed`), evaluated.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Points

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts}

instance (S : SC) (q r : Nat) : Decidable (Belongs S q r) := by unfold Belongs; infer_instance

/-- The parts of the place `q`, and the storages that it owns. -/
def belongs (st : Shared) (q : Nat) : List Nat := (List.range st.S.P.length).filter fun r => decide (Belongs st.S q r)

theorem mem_belongs {st : Shared} {q r : Nat} (h : Belongs st.S q r) : r ∈ belongs st q :=
  List.mem_filter.2 ⟨List.mem_range.2 (h.elim (·.1) (·.lt)), decide_eq_true h⟩

/-- An evaluated bound. -/
abbrev Limit := Survivor → Dependence → Bool

section
variable (due : Shared → Nat → Bool)

/-- The least parts that bear a duty (`Bearer`), evaluated. -/
def bearing (st : Shared) (r : Nat) : Bool := due st r && (List.range st.S.P.length).all fun q => !decide (partOf st.S.P q r ∧ q ≠ r) || !due st q

theorem bearing_iff (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {st : Shared} {r : Nat} : bearing due st r = true ↔ Bearer Θ st r := by
  simp only [bearing, Bool.and_eq_true, List.all_eq_true]
  refine and_congr (hdue _ _).symm ⟨fun h q hq hne ho => ?_, fun h q _ => ?_⟩
  · have h₁ := h q (List.mem_range.2 hq.1)
    rw [decide_eq_true ⟨hq, hne⟩, (hdue _ _).1 ho] at h₁; cases h₁
  · by_cases hq : partOf st.S.P q r ∧ q ≠ r
    · have : due st q = false := by
        cases hd : due st q with
        | false => rfl
        | true => exact absurd ((hdue _ _).2 hd) (h q hq.1 hq.2)
      rw [this]; simp
    · rw [decide_eq_false hq]; rfl

theorem bearing_of (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {st : Shared} {r : Nat} (h : Bearer Θ st r) : bearing due st r = true := (bearing_iff due hdue).2 h

/-- The dependences that the place `r` bears itself (`OwnDep`), listed. -/
def ownDeps (st : Shared) (r : Nat) : List Dependence :=
  (st.S.D r).map .anchor ++ (if bearing due st r then [.duty r] else []) ++
    ((List.range st.S.P.length).filter fun u => OptB (st.S.P[u]?) (fun pl => decide (pl.owner = .place r)) && decide (st.S.flat.Usable u)).map .owns ++
    (st.S.A.zipIdx.flatMap fun y => if y.1.active && decide (y.1.holder = .place r) then .holds y.2 :: ((st.S.flat.ancs y.2).map .origin ++ y.1.footprint.map .direct) else []) ++
    (st.S.pins.zipIdx.filter fun o => o.1.active && decide (isLeaf st.S.P r ∧ r ∈ o.1.leaves)).map fun o => .pin o.2
where
  OptB {α : Type} (o : Option α) (f : α → Bool) : Bool := match o with
    | some a => f a
    | none => false

theorem mem_ownDeps (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {st : Shared} {r : Nat} {x : Dependence} : x ∈ ownDeps due st r ↔ OwnDep Θ st r x := by
  have auth : ∀ x : Dependence, x ∈ (st.S.A.zipIdx.flatMap fun y => if y.1.active && decide (y.1.holder = .place r) then Dependence.holds y.2 :: ((st.S.flat.ancs y.2).map Dependence.origin ++ y.1.footprint.map Dependence.direct) else []) ↔
      ∃ a y, st.S.A[a]? = some y ∧ y.active = true ∧ y.holder = .place r ∧ (x = .holds a ∨ (∃ o ∈ st.S.flat.ancs a, x = .origin o) ∨ ∃ l ∈ y.footprint, x = .direct l) := by
    intro x
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨y, a⟩, hy, h⟩
      have hy := List.mem_zipIdx_iff_getElem?.1 hy
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨a, y, hy, hc.1, hc.2, ?_⟩
        simp only [List.mem_cons, List.mem_append, List.mem_map] at h
        rcases h with rfl | ⟨o, h, rfl⟩ | ⟨l, h, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨o, h, rfl⟩)
        · exact .inr (.inr ⟨l, h, rfl⟩)
      · cases h
    · rintro ⟨a, y, hy, ha, hh, h⟩
      refine ⟨(y, a), List.mem_zipIdx_iff_getElem?.2 hy, ?_⟩
      rw [ite_eq_left (by simp [ha, hh])]
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      rcases h with rfl | ⟨o, h, rfl⟩ | ⟨l, h, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨o, h, rfl⟩)
      · exact .inr (.inr ⟨l, h, rfl⟩)
  have pins : ∀ x : Dependence, x ∈ ((st.S.pins.zipIdx.filter fun o => o.1.active && decide (isLeaf st.S.P r ∧ r ∈ o.1.leaves)).map fun o => Dependence.pin o.2) ↔
      ∃ o ob, st.S.pins[o]? = some ob ∧ ob.active = true ∧ isLeaf st.S.P r ∧ r ∈ ob.leaves ∧ x = .pin o := by
    intro x
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ob, o⟩, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩; exact ⟨o, ob, List.mem_zipIdx_iff_getElem?.1 h₁, h₂, h₃, h₄, rfl⟩
    · rintro ⟨o, ob, h₁, h₂, h₃, h₄, rfl⟩; exact ⟨(ob, o), ⟨List.mem_zipIdx_iff_getElem?.2 h₁, h₂, h₃, h₄⟩, rfl⟩
  have owns : ∀ x : Dependence, x ∈ (((List.range st.S.P.length).filter fun u => ownDeps.OptB (st.S.P[u]?) (fun pl => decide (pl.owner = .place r)) && decide (st.S.flat.Usable u)).map Dependence.owns) ↔
      ∃ u, (∃ pl, st.S.P[u]? = some pl ∧ pl.owner = .place r) ∧ st.S.flat.Usable u ∧ x = .owns u := by
    intro x
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, ⟨h₁, h₂, h₃⟩, rfl⟩
      cases hu : st.S.P[u]? with
      | none => rw [hu] at h₂; cases h₂
      | some pl => rw [hu] at h₂; exact ⟨u, ⟨pl, hu, of_decide_eq_true h₂⟩, h₃, rfl⟩
    · rintro ⟨u, ⟨pl, h₁, h₂⟩, h₃, rfl⟩
      exact ⟨u, ⟨List.mem_range.2 (lt_of_getElem? h₁), by rw [h₁]; exact decide_eq_true h₂, h₃⟩, rfl⟩
  have duty : x ∈ (if bearing due st r then [Dependence.duty r] else []) ↔ x = .duty r ∧ Bearer Θ st r := by
    split
    · rename_i h; rw [List.mem_singleton]; exact ⟨fun e => ⟨e, (bearing_iff due hdue).1 h⟩, (·.1)⟩
    · rename_i h; exact ⟨nofun, fun ⟨_, hb⟩ => absurd ((bearing_iff due hdue).2 hb) h⟩
  unfold ownDeps
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, auth, pins, owns, duty, List.mem_map]
  cases x <;> simp [OwnDep]
  · exact ⟨fun ⟨_, y, h₁, h₂, h₃, e⟩ => e ▸ ⟨y, h₁, h₂, h₃⟩, fun ⟨y, h₁, h₂, h₃⟩ => ⟨_, y, h₁, h₂, h₃, rfl⟩⟩
  · exact ⟨fun ⟨_, ob, h₁, h₂, h₃, h₄, e⟩ => e ▸ ⟨ob, h₁, h₂, h₃, h₄⟩, fun ⟨ob, h₁, h₂, h₃, h₄⟩ => ⟨_, ob, h₁, h₂, h₃, h₄, rfl⟩⟩

instance (st st' : Shared) (x₀ x : Nat) : Decidable (Renewed st st' x₀ x) := by unfold Renewed; infer_instance

variable (B : Limit)

/-- `SameDep`, evaluated. -/
def sameDep (st st' : Shared) (r : Nat) : Dependence → Bool
  | .anchor x => (st.S.D r).any fun x₀ => decide (Renewed st st' x₀ x)
  | x => decide (x ∈ ownDeps due st r)

/-- The first case of `CoversOwn`, evaluated: the same dependence at the same place, whose anchor has not ended. -/
def staysDep (st st' : Shared) (r : Nat) : Dependence → Bool
  | .anchor x => decide (x ∈ st.S.D r ∧ st.S.flat.Active x ∧ st'.S.flat.Active x)
  | x => decide (x ∈ ownDeps due st r)

/-- `Allowed`, evaluated. -/
def allowing (S : SC) (q r : Nat) (x : Dependence) : Bool := (List.range S.P.length).any fun u => decide (Belongs S q u) && decide (Belongs S u r) && match x with
  | .direct l => (decide (partOf S.P r u) && B (.place u) (.direct l)) || (decide (OwnedIn S.P u r) && B (.place u) (.indirect l))
  | x => B (.place u) x

/-- Each dependence that a place bears after the call is one that it had before, or is declared, for each survivor to which this place belongs. -/
def within (st st' : Shared) : Bool := (List.range st'.S.P.length).all fun r => (ownDeps due st' r).all fun x => (List.range st.S.P.length).all fun q =>
  !(decide (Belongs st'.S q r) && decide (st'.S.flat.Usable q)) || (staysDep due st st' r x && decide (Belongs st.S q r)) || allowing B st'.S q r x

theorem within_actual (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {st st' : Shared} (h : within due B st st' = true) {q r : Nat} {x : Dependence} (hs : Outlives st st' (.place q)) (hb : Belongs st'.S q r) (hx : OwnDep Θ st' r x) :
    (Seat Θ st q r x ∧ ∀ a, x = .anchor a → st'.S.flat.Active a) ∨ Allowed (fun s x => B s x = true) st'.S q r x := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h r (List.mem_range.2 hb.lt)) x ((mem_ownDeps due hdue).2 hx)) q (List.mem_range.2 hs.1)
  rw [decide_eq_true hb, decide_eq_true hs.2] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h₁, h₂⟩ | h
  · refine .inl ?_
    cases x with
    | anchor x =>
      obtain ⟨h₃, h₄, h₅⟩ := of_decide_eq_true h₁
      exact ⟨⟨h₂, h₃, fun _ e => by cases e; exact h₄⟩, fun _ e => by cases e; exact h₅⟩
    | _ => exact ⟨⟨h₂, (mem_ownDeps due hdue).1 (of_decide_eq_true h₁), nofun⟩, nofun⟩
  · obtain ⟨u, -, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine .inr ⟨u, h.1.1, h.1.2, ?_⟩
    replace h := h.2
    cases x with
    | direct l =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨_, .inl ⟨h₁, rfl⟩, h₂⟩
      · exact ⟨_, .inr ⟨h₁, rfl⟩, h₂⟩
    | _ => exact ⟨_, rfl, h⟩

/-- The coverage of what a call leaves by its bound. -/
def covering (st st' : Shared) : Bool := within due B st st' && (List.range st'.S.C.length).all fun d => !decide (st'.S.Live d) || decide (st.S.Live d)

theorem covering_live {st st' : Shared} (h : covering due B st st' = true) (d : Nat) (hd : st'.S.Live d) : st.S.Live d := by
  simp only [covering, Bool.and_eq_true, List.all_eq_true] at h
  have hlt : d < st'.S.C.length := by
    have := hd; unfold SC.Live at this
    cases hc : st'.S.C[d]? with
    | none => rw [hc] at this; exact this.elim
    | some z => exact lt_of_getElem? hc
  have := h.2 d (List.mem_range.2 hlt)
  rw [decide_eq_true hd, Bool.not_true, Bool.false_or] at this
  exact of_decide_eq_true this

/-- The evaluated coverage is that of the operations of the call, whatever they are: each dependence stays, or is declared. -/
theorem covering_own {X : Type} (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {A : Allowance} (hB : ∀ s x, B s x = true → A s x) {st st' : Shared} (h : covering due B st st' = true) {l : Past Θ X} : CoversOwn Θ A st l st' :=
  ⟨fun _ _ _ hs hb hx => (within_actual due B hdue (Bool.and_eq_true_iff.1 h).1 hs hb hx).imp_right fun ⟨u, h₁, h₂, x', h₃, h₄⟩ => .inr ⟨u, h₁, h₂, x', h₃, hB _ _ h₄⟩, fun d _ hs _ _ => absurd (covering_live due B h d hs.1) hs.2⟩

theorem covering_covers (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {A : Allowance} (hB : ∀ s x, B s x = true → A s x) {st st' : Shared} (h : covering due B st st' = true) : Covers Θ A st st' := by
  refine ⟨fun q r x hs hb hx => ?_, fun d x hs _ => absurd (covering_live due B h d hs.1) hs.2⟩
  rcases within_actual due B hdue (Bool.and_eq_true_iff.1 h).1 hs hb hx with ⟨h₁, h₂⟩ | ⟨u, h₁, h₂, x', h₃, h₄⟩
  · refine .inl ⟨h₁.belongs, ?_⟩
    cases x with
    | anchor a => exact ⟨a, h₁.own, by unfold Renewed; rw [List.find?_cons_of_pos (by simpa using h₂ a rfl)]⟩
    | _ => exact h₁.own
  · exact .inr ⟨u, h₁, h₂, x', h₃, hB _ _ h₄⟩

end

/-! ## The duties of a receiver -/

section
variable (due : Shared → Nat → Bool) (dis : Rec Θ Empty → Nat → Bool)

/-- `dis` evaluates the declared discharges, on the operations without their observed values. -/
abbrev Evaluates : Prop := ∀ (x : Rec Θ Empty) q, dis x.bare q = true ↔ ¬ x.Moves q ∧ Θ.Discharges x.performed x.pre x.post q

/-- The place of the value that was at `q` before the operation (`Rec.Bears`), if it is kept. -/
def next (x : Rec Θ Empty) (q : Nat) : Option Nat := match x.act with
  | .op _ (.core (.transfer _ src _ dst)) _ _ _ => if partOf x.pre.S.P q src then corr x.pre.S.P src dst q else some q
  | .op _ (.core (.write _ p _)) _ _ _ | .op _ (.core (.store _ p _ _)) _ _ _ | .op _ (.core (.rmw _ p _ _ _)) _ _ _ | .op _ (.core (.cas _ p _ _ _ _ _)) _ _ _ => if overlap x.pre.S.P p q then none else some q
  | .op _ (.core (.launch _ _ vs)) _ _ _ => if ∀ v ∈ vs, ¬ partOf x.pre.S.P q v.2.1 then some q else none
  | _ => some q

theorem next_bears {x : Rec Θ Empty} {q q' : Nat} (h : next x.bare q = some q') (hq : Owing Θ x.post q') : x.Bears q q' := by
  obtain ⟨a, st, st'⟩ := x
  refine ⟨hq, ?_⟩
  cases a with
  | op c d o ls n =>
    cases d with
    | ext => cases h; rfl
    | core d =>
      by_cases hl : ∃ ps s vs, d = .launch ps s vs
      · obtain ⟨ps, s, vs, rfl⟩ := hl
        have h : (if ∀ v ∈ vs, ¬ partOf st.S.P q v.2.1 then some q else none) = some q' := h
        split at h
        · rename_i ho; cases h; exact ⟨rfl, ho⟩
        · cases h
      cases d <;> first
        | exact absurd ⟨_, _, _, rfl⟩ hl
        | (cases h; exact rfl)
        | (have h : (if overlap st.S.P _ q then none else some q) = some q' := h
           split at h
           · cases h
           · rename_i ho; cases h; exact ⟨rfl, ho⟩)
        | (have h : (if partOf st.S.P q _ then corr st.S.P _ _ q else some q) = some q' := h
           split at h
           · rename_i ho; exact .inl ⟨ho, h⟩
           · rename_i ho; cases h; exact .inr ⟨ho, rfl⟩)
  | _ => cases h; exact rfl

def advanceDuty (o : Option (Option Nat)) (x : Rec Θ Empty) : Option (Option Nat) := match o with
  | some (some q) => if dis x q && !due x.post q then some none else (next x q).bind fun q' => if due x.post q' then some (some q') else none
  | o => o

/-- What has become of the duty of the value at `r` (`Course`), evaluated: discharged (`some none`), at `q` (`some (some q)`), or lost. -/
def course (h : Past Θ Empty) (r : Nat) : Option (Option Nat) := h.foldl (advanceDuty due dis) (some (some r))

theorem course_course (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : Evaluates dis) {r : Nat} (h : Past Θ Empty) : ∀ o, course due dis (h.map .bare) r = some o → Course r h o := by
  have step : ∀ {h : Past Θ Empty} {o₀ : Option (Option Nat)} {x : Rec Θ Empty}, (∀ o, o₀ = some o → Course r h o) → ∀ o, advanceDuty due dis o₀ x.bare = some o → Course r (h ++ [x]) o := by
    intro h o₀ x ih o ho
    have post : (Rec.bare x).post = x.post := by obtain ⟨a, st, st'⟩ := x; cases a <;> rfl
    match o₀, ho with
    | some none, ho => cases ho; exact .after (ih _ rfl)
    | some (some q), ho =>
      simp only [advanceDuty, post] at ho
      split at ho
      · rename_i hd
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
        cases ho
        obtain ⟨g₁, g₂⟩ := (hD _ _).1 hd.1
        exact .discharged (ih _ rfl) ⟨g₁, g₂, fun h => by rw [(hdue _ _).1 h] at hd; exact absurd hd.2 nofun⟩
      · obtain ⟨q', hq, ho⟩ := Option.bind_eq_some_iff.1 ho
        split at ho
        · rename_i hd
          cases ho; exact .borne (ih _ rfl) (next_bears hq ((hdue _ _).2 hd))
        · cases ho
  have key : ∀ (l h : Past Θ Empty) (o₀ : Option (Option Nat)), (∀ o, o₀ = some o → Course r h o) → ∀ o, (l.map .bare).foldl (advanceDuty due dis) o₀ = some o → Course r (h ++ l) o := by
    intro l
    induction l with
    | nil => intro h o₀ ih o ho; rw [List.append_nil]; exact ih o ho
    | cons x l ihl =>
      intro h o₀ ih o ho
      have := ihl (h ++ [x]) _ (step ih) o ho
      rwa [List.append_assoc] at this
  exact fun o ho => key h [] _ (fun o ho => by cases ho; exact .start) o ho

/-- `Charged`, evaluated. -/
def charged (g : Sig) (t : Entering) (S : SC) (q : Nat) : Bool := match g.channel, t.dest, g.result with
  | some h, some d, some s => h.failureParts.any fun k => (s.locate S.P d.2 k).any fun l => decide (Belongs S l q)
  | _, _, _ => false

theorem charged_charged {g : Sig} {t : Entering} {S : SC} {q : Nat} (h : charged g t S q = true) : Charged g t S q := by
  unfold charged at h
  split at h
  · rename_i c d s hc hd hs
    obtain ⟨k, hk, h⟩ := List.any_eq_true.1 h
    obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h
    exact ⟨c, hc, d, hd, s, hs, k, hk, l, hl, of_decide_eq_true h⟩
  · cases h

/-- **T1 at a resumption** (`Relinquished`), evaluated. -/
def relinquishing (B : Limit) (g : Sig) (t : Entering) (p : Nat) (st : Shared) (i : Reply) (h : Past Θ Empty) (st' : Shared) : Bool :=
  (belongs st' p).all (fun r => !due st' r) && (region st'.S p).all (fun l => decide (st'.S.I l ≠ .init)) &&
  (belongs st p).all (fun r => !bearing due st r || match course due dis h r with
    | none => false
    | some none => true
    | some (some q) => due st' q && ((List.range st.S.P.length).any fun s => B (.place s) (.duty q) && decide (Belongs st'.S s q) && decide (st'.S.flat.Usable s)) && (!decide (i = .failure) || charged g t st'.S q)) &&
  (!decide (i = .failure) || st.S.A.zipIdx.all fun y => !y.1.active || match y.1.holder with
    | .frame _ => true
    | .place u => !decide (Belongs st.S p u) || match st'.S.A[y.2]? with
      | none => true
      | some y' => !y'.active || match y'.holder with
        | .frame _ => false
        | .place u' => charged g t st'.S u')

theorem relinquishing_relinquished (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : Evaluates dis) {B : Limit} {A : Allowance}
    (hB : ∀ s x, B s x = true → A s x) {g : Sig} {t : Entering} {p : Nat} {st st' : Shared} {i : Reply} {h : Past Θ Empty} (hr : relinquishing due dis B g t p st i (h.map .bare) st' = true) : Relinquished A g t p st i h st' := by
  simp only [relinquishing, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hr
  have follow : ∀ r, Belongs st.S p r → Bearer Θ st r → ∃ o, Course r h o ∧ ∀ q, o = some q → (∃ s, Outlives st st' (.place s) ∧ Belongs st'.S s q ∧ Owing Θ st' q ∧ A (.place s) (.duty q)) ∧ (i = .failure → Charged g t st'.S q) := fun r hb hbr => by
    have := h₃ r (mem_belongs hb)
    rw [bearing_of due hdue hbr, Bool.not_true, Bool.false_or] at this
    split at this
    · cases this
    · rename_i hc; exact ⟨none, course_course due dis hdue hD h _ hc, nofun⟩
    · rename_i q hc
      refine ⟨some q, course_course due dis hdue hD h _ hc, fun q' hq => ?_⟩
      cases hq
      simp only [Bool.and_eq_true] at this
      obtain ⟨s, hs, h⟩ := List.any_eq_true.1 this.1.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨⟨s, ⟨List.mem_range.1 hs, h.2⟩, h.1.2, (hdue _ _).2 this.1.1, hB _ _ h.1.1⟩, fun hi => ?_⟩
      have := this.2
      rw [decide_eq_true hi, Bool.not_true, Bool.false_or] at this
      exact charged_charged this
  refine ⟨⟨fun r hb ho => ?_, fun l hl => of_decide_eq_true (h₂ l hl)⟩, fun r hb hbr => ?_, fun hi => ⟨fun r q hb hbr hc => ?_, fun a y y' u ha hy hu hb ha' hy' => ?_⟩⟩
  · have := h₁ r (mem_belongs hb)
    rw [(hdue _ _).1 ho] at this; cases this
  · obtain ⟨o, ho, h⟩ := follow r hb hbr
    exact .inl ⟨o, ho, fun q hq => (h q hq).1⟩
  · obtain ⟨o, ho, h⟩ := follow r hb hbr
    exact (h q (Course.unique ho hc)).2 hi
  · rw [decide_eq_true hi, Bool.not_true, Bool.false_or, List.all_eq_true] at h₄
    have := h₄ (y, a) (List.mem_zipIdx_iff_getElem?.2 ha)
    simp only [hy, hu, ha', hy', decide_eq_true hb, Bool.not_true, Bool.false_or] at this
    split at this
    · cases this
    · rename_i u' hu'; exact ⟨u', hu', charged_charged this⟩

/-! ## What refutes T1 -/

/-- The evaluation of the course of a duty finds each of its courses, if the declared discharges are those evaluated. -/
theorem course_complete (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : Evaluates dis) {r : Nat} {h : Past Θ Empty} {o : Option Nat}
    (hc : Course r h o) : course due dis (h.map .bare) r = some o := by
  have post : ∀ x : Rec Θ Empty, x.bare.post = x.post := fun x => by obtain ⟨a, st, st'⟩ := x; cases a <;> rfl
  have forth : ∀ {x : Rec Θ Empty} {q q' : Nat}, x.Bears q q' → next x.bare q = some q' := fun {x q q'} hb => by
    obtain ⟨-, hb⟩ := hb
    obtain ⟨a, st, st'⟩ := x
    cases a with
    | op c d o ls n =>
      cases d with
      | ext => exact congrArg some hb.symm
      | core d =>
        cases d <;> first
          | exact congrArg some (show q = q' from Eq.symm hb)
          | (obtain ⟨rfl, hn⟩ := hb; exact ite_eq_right hn)
          | (obtain ⟨rfl, hn⟩ := hb; exact ite_eq_left hn)
          | (rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, rfl⟩
             · show (if _ then _ else _) = _; exact (ite_eq_left h₁).trans h₂
             · show (if _ then _ else _) = _; exact ite_eq_right h₁)
    | _ => exact congrArg some hb.symm
  induction hc with
  | start => rfl
  | @borne h x q q' hc hb ih =>
    unfold course at ih ⊢
    rw [List.map_append, List.foldl_append, ih]
    show advanceDuty due dis (some (some q)) x.bare = _
    have hq' : due x.post q' = true := (hdue _ _).1 hb.1
    have hnd : (dis x.bare q && !due x.post q) = false := by
      cases hdq : dis x.bare q with
      | false => rfl
      | true =>
        cases hd' : due x.post q with
        | true => rfl
        | false =>
          obtain ⟨g₁, g₂⟩ := (hD _ _).1 hdq
          exact absurd hb (Rec.Discharges.apart ⟨g₁, g₂, fun ho => by rw [(hdue _ _).1 ho] at hd'; cases hd'⟩)
    simp only [advanceDuty, forth hb, post, hq', Option.bind_some, ite_true, hnd]
    rfl
  | @discharged h x q hc hd ih =>
    obtain ⟨hm, hd, hn⟩ := hd
    unfold course at ih ⊢
    rw [List.map_append, List.foldl_append, ih]
    show advanceDuty due dis (some (some q)) x.bare = _
    have : due x.post q = false := by
      cases hd' : due x.post q with
      | false => rfl
      | true => exact absurd ((hdue _ _).2 hd') hn
    simp [advanceDuty, (hD _ _).2 ⟨hm, hd⟩, post, this]
  | after hc ih =>
    unfold course at ih ⊢
    rw [List.map_append, List.foldl_append, ih]; rfl

theorem charged_complete {g : Sig} {t : Entering} {S : SC} {q : Nat} (h : Charged g t S q) : charged g t S q = true := by
  obtain ⟨c, hc, d, hd, s, hs, k, hk, l, hl, h⟩ := h
  unfold charged
  rw [Option.mem_def.1 hc, Option.mem_def.1 hd, Option.mem_def.1 hs]
  exact List.any_eq_true.2 ⟨k, hk, (Option.any_eq_true _ _).2 ⟨l, hl, decide_eq_true h⟩⟩

/-- No operation of the history is a creation. -/
def uncreating (h : Past Θ Empty) : Bool := h.all fun x => match x.act with
  | .op _ _ _ _ (some _) => false
  | _ => true

theorem uncreating_none {h : Past Θ Empty} (hu : uncreating (h.map .bare) = true) : ∀ x ∈ h, ∀ d, ¬ x.Creates d := by
  intro x hx d hd
  have := List.all_eq_true.1 hu x.bare (List.mem_map_of_mem hx)
  obtain ⟨a, st, st'⟩ := x
  cases a with
  | op c r o ls n => cases (show n = some d from hd); cases this
  | _ => exact hd

/-- A duty of the receiver has no course, on a history without creation, or is outside the charge of the error that is delivered. -/
def violating (g : Sig) (t : Entering) (p : Nat) (st : Shared) (i : Reply) (h : Past Θ Empty) (st' : Shared) : Bool := (belongs st p).any fun r => bearing due st r && match course due dis h r with
  | none => uncreating h
  | some (some q) => decide (i = .failure) && !charged g t st'.S q
  | some none => false

/-- **Then T1 does not hold, whatever the declared bound is** (B5.6.4). -/
theorem violating_refutes (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : Evaluates dis) {g : Sig} {t : Entering} {p : Nat} {st st' : Shared}
    {i : Reply} {h : Past Θ Empty} (hv : violating due dis g t p st i (h.map .bare) st' = true) (A : Allowance) : ¬ Relinquished A g t p st i h st' := by
  obtain ⟨r, hr, hv⟩ := List.any_eq_true.1 hv
  simp only [Bool.and_eq_true] at hv
  have hb : Belongs st.S p r := of_decide_eq_true (List.mem_filter.1 hr).2
  have hbr : Bearer Θ st r := (bearing_iff due hdue).1 hv.1
  replace hv := hv.2
  split at hv
  · rename_i hc
    exact loss_refused hb hbr (fun o ho => by rw [course_complete due dis hdue hD ho] at hc; cases hc) fun _ _ => Handed.none (uncreating_none hv)
  · rename_i q hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    obtain ⟨rfl, hv'⟩ := hv
    exact residue_refused hb hbr (course_course due dis hdue hD h _ hc) fun hch => by rw [charged_complete hch] at hv'; cases hv'
  · cases hv

end

/-! ## The discharge that the contracts declare -/

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- The declared discharge (`zeroed`), evaluated: the O10 of 0 on each leaf of the value. Another O10, and another operation, discharge nothing. -/
def emptied (x : Rec (capΘ at4 sat ends) Empty) (q : Nat) : Bool := match x.act with
  | .op _ (.core (.write _ p v)) _ _ _ => decide (region x.pre.S p = region x.pre.S q ∧ region x.pre.S p ≠ [] ∧ (region x.pre.S p).zip v = (region x.pre.S p).map fun l => (l, 0))
  | _ => false

theorem emptied_iff : Evaluates (emptied (at4 := at4) (sat := sat) (ends := ends)) := by
  rintro ⟨a, st, st'⟩ q
  cases a with
  | op c d o ls n =>
    cases d with
    | ext y => exact y.elim
    | core d =>
      cases d with
      | write a p v => exact decide_eq_true_iff.trans ⟨fun h => ⟨id, h⟩, (·.2)⟩
      | observe a p ord =>
        refine ⟨nofun, fun ⟨_, h⟩ => ?_⟩
        cases o <;> first
          | exact h.elim
          | (revert h; show zeroed ⟨(unitOf _).toList.map _, _⟩ _ _ _ → _; cases unitOf (region st.S p) <;> exact False.elim)
      | cas a p s f k e r =>
        refine ⟨nofun, fun ⟨_, h⟩ => ?_⟩
        cases o <;> first
          | exact h.elim
          | (revert h; show zeroed ⟨(unitOf _).toList.map _, _⟩ _ _ _ → _; cases unitOf (region st.S p) <;> exact False.elim)
      | rmw => refine ⟨nofun, fun ⟨_, h⟩ => ?_⟩; cases o <;> exact h.elim
      | launch ps s vs => refine ⟨nofun, fun ⟨_, h⟩ => ?_⟩; cases vs <;> exact h.elim
      | mutex o' =>
        refine ⟨nofun, fun ⟨_, h⟩ => ?_⟩
        cases o' with
        | create k => revert h; show zeroed ⟨(guardOf (capΘ at4 sat ends).L st.S k.2).toList.map _, _⟩ _ _ _ → _; cases guardOf (capΘ at4 sat ends).L st.S k.2 <;> exact False.elim
        | _ k => revert h; show zeroed ⟨(lockAt (capΘ at4 sat ends).L st.S st.L.reg k.2).toList.map _, _⟩ _ _ _ → _; cases lockAt (capΘ at4 sat ends).L st.S st.L.reg k.2 <;> exact False.elim
      | _ => exact ⟨nofun, fun ⟨_, h⟩ => h.elim⟩
  | _ => exact ⟨nofun, fun ⟨_, h⟩ => h.elim⟩

/-- A discharge is no transport (B5.6.4). -/
theorem emptied_ends (x : Rec (capΘ at4 sat ends) Empty) (q q' : Nat) (hd : emptied x.bare q = true) (hn : ¬ Owing (capΘ at4 sat ends) x.post q) : ¬ x.Bears q q' :=
  let ⟨h₁, h₂⟩ := (emptied_iff _ _).1 hd
  Rec.Discharges.apart ⟨h₁, h₂, hn⟩

end

/-! ## The declared bounds of a program -/

/-- What is declared of the functions of a program, evaluated: the duties of the contracts, and the bound of each outcome, none by default. -/
structure Stated where
  due : Shared → Nat → Bool
  bounds : Nat → Reply → Nat → Entering → Shared → Limit := fun _ _ _ _ _ _ _ => false

/-- The declaration `Δ` with the bounds of `E`. -/
def Declared.with (Δ : Declared Θ) (E : Stated) : Declared Θ := { Δ with bounds := fun f i _ c t st s x => E.bounds f i c t st s x = true }

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

theorem Declared.with_uniform {Δ : Declared (capΘ at4 sat ends)} {E : Stated} (h : Δ.Uniform) : (Δ.with E).Uniform := h

/-- `Extra`, evaluated. -/
def Stated.more (E : Stated) : More at4 sat ends := fun F t st i h st' => covering E.due (E.bounds F.name i 0 t st) st st' &&
  (!F.sig.endSelf || t.receiver.any fun p => relinquishing E.due emptied (E.bounds F.name i 0 t st) F.sig t p st i h st')

/-- **What a return owes besides its relation holds** if the evaluation accepts it, for a declaration whose bounds include those of `E` (B4.7.2; B5.6.4; B6.9.4). -/
theorem Stated.extra_of {E : Stated} {Δ : Declared (capΘ at4 sat ends)} (hΔ : ∀ f i u c t st s x, E.bounds f i c t st s x = true → Δ.bounds f i u c t st s x) (hdue : ∀ st r, Owing (capΘ at4 sat ends) st r ↔ E.due st r = true)
    (F : Func (capΘ at4 sat ends) Empty) (t : Entering) (st : Shared) (i : Reply)
    (h : Past (capΘ at4 sat ends) Empty) (st' : Shared) (hm : E.more F t st i (h.map .bare) st' = true) : Extra Δ F t st i h st' := by
  simp only [Stated.more, Bool.and_eq_true] at hm
  obtain ⟨h₁, h₂⟩ := hm
  refine ⟨covering_own _ _ hdue (hΔ _ _ _ _ _ _) h₁, fun hs => ?_⟩
  rw [hs, Bool.not_true, Bool.false_or] at h₂
  obtain ⟨p, hp, h₂⟩ := (Option.any_eq_true _ _).1 h₂
  exact ⟨p, hp, relinquishing_relinquished _ _ hdue emptied_iff (hΔ _ _ _ _ _ _) h₂⟩

theorem Stated.extra {E : Stated} {Δ : Declared (capΘ at4 sat ends)} (hdue : ∀ st r, Owing (capΘ at4 sat ends) st r ↔ E.due st r = true) (F : Func (capΘ at4 sat ends) Empty) (t : Entering) (st : Shared) (i : Reply)
    (h : Past (capΘ at4 sat ends) Empty) (st' : Shared) (hm : E.more F t st i (h.map .bare) st' = true) : Extra (Δ.with E) F t st i h st' :=
  Stated.extra_of (fun _ _ _ _ _ _ _ _ => id) hdue F t st i h st' hm

end

/-! ## The duty of a value that contains 99 -/

section
variable {at4 : List Nat} {sat : Sat}

/-- A value has a due duty: it is usable, and `owed` refuses its end. -/
def dueAt (st : Shared) (r : Nat) : Bool := decide (st.S.flat.Usable r) && !decide (owed ⟨0, st⟩ (partAt st r) .exit)

theorem dueAt_iff (st : Shared) (r : Nat) : Owing (capΘ at4 sat owed) st r ↔ dueAt st r = true := by
  simp only [dueAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨fun ⟨c, k, h⟩ hn => h ?_, fun h => ⟨0, .exit, h⟩⟩
  cases k <;> first | exact hn | exact trivial

/-- Without a duty, nothing is due. -/
theorem undue_iff (st : Shared) (r : Nat) : Owing (wΘ at4) st r ↔ (fun _ _ => false : Shared → Nat → Bool) st r = true := ⟨fun h => absurd h (undue r), nofun⟩

end

end Ern.Corpus.ControlFlow.Points
