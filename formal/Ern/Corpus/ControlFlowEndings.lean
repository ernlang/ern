import Ern.Corpus.ControlFlowTrial
import Ern.Corpus.ControlFlowAssign

/-!
# Control flow corpus: the evaluation of a bound and of the end of a receiver (test module)

What a contract owes besides its relation (`Extra`), evaluated on two states and on the operations between them, for the contracts of the witnesses:

* `covering`: the bound of an outcome covers the actual dependences of each survivor (`Covers`, B4.7.2);
* `course`: the operation after which a duty of the receiver is discharged, or the place that bears it at the end (`Course`, B5.6.4);
* `relinquishing`: the three requirements of T1 (`Relinquished`); `violating`: what refutes them, whatever the bound is;
* `Stated.more`, `Stated.extra`: both together, for the declared bounds and endings of a program.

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
variable (due : Shared → Nat → Bool) (B : Limit)

/-- Each actual dependence of the place `q` is declared by `B`. `due` evaluates the duties. -/
def within (st : Shared) (q : Nat) : Bool :=
  (belongs st q).all (fun r => (st.S.D r).all (fun x => B (.place q) (.anchor x)) && (!due st r || B (.place q) (.duty r)) && (!decide (OwnedIn st.S.P q r ∧ st.S.flat.Usable r) || B (.place q) (.owns r))) &&
  st.S.A.zipIdx.all (fun y => !y.1.active || match y.1.holder with
    | .frame _ => true
    | .place r => !decide (r ∈ belongs st q) || (B (.place q) (.holds y.2) && (st.S.flat.ancs y.2).all (fun x => B (.place q) (.origin x)) &&
        y.1.footprint.all fun l => (!decide (partOf st.S.P r q) || B (.place q) (.direct l)) && (!decide (OwnedIn st.S.P q r) || B (.place q) (.indirect l)))) &&
  st.S.pins.zipIdx.all fun o => !o.1.active || (belongs st q).all fun r => o.1.leaves.all fun l => !decide (l ∈ region st.S r) || B (.place q) (.pin o.2)

theorem within_actual (hdue : ∀ st r, Owing Θ st r → due st r = true) {st : Shared} {q : Nat} (h : within due B st q = true) {x : Dependence} (hx : Actual Θ st (.place q) x) : B (.place q) x = true := by
  simp only [within, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have held : ∀ {a : Nat} {y : Authority} {r : Nat}, st.S.A[a]? = some y → y.active = true → y.holder = .place r → Belongs st.S q r → B (.place q) (.holds a) = true ∧ (∀ x ∈ st.S.flat.ancs a, B (.place q) (.origin x) = true) ∧
      ∀ l ∈ y.footprint, (partOf st.S.P r q → B (.place q) (.direct l) = true) ∧ (OwnedIn st.S.P q r → B (.place q) (.indirect l) = true) := fun {a y r} ha hy hr hb => by
    have := h₂ (y, a) (List.mem_zipIdx_iff_getElem?.2 ha)
    simp only [hy, hr, Bool.not_true, Bool.false_or, decide_eq_true (mem_belongs hb), Bool.and_eq_true, List.all_eq_true] at this
    refine ⟨this.1.1, this.1.2, fun l hl => ⟨fun hp => ?_, fun ho => ?_⟩⟩
    · have := (this.2 l hl).1; rwa [decide_eq_true hp, Bool.not_true, Bool.false_or] at this
    · have := (this.2 l hl).2; rwa [decide_eq_true ho, Bool.not_true, Bool.false_or] at this
  cases x with
  | holds a => obtain ⟨y, r, k₁, k₂, k₃, k₄⟩ := hx; exact (held k₁ k₂ k₃ k₄).1
  | origin x => obtain ⟨a, y, r, k₁, k₂, k₃, k₄, k₅⟩ := hx; exact (held k₁ k₂ k₃ k₄).2.1 x k₅
  | direct l => obtain ⟨a, y, r, k₁, k₂, k₃, k₄, k₅⟩ := hx; exact ((held k₁ k₂ k₃ (.inl k₄)).2.2 l k₅).1 k₄
  | indirect l => obtain ⟨a, y, r, k₁, k₂, k₃, k₄, k₅⟩ := hx; exact ((held k₁ k₂ k₃ (.inr k₄)).2.2 l k₅).2 k₄
  | owns r =>
    have := (h₁ r (mem_belongs (.inr hx.1))).2
    rwa [decide_eq_true (show OwnedIn st.S.P q r ∧ st.S.flat.Usable r from hx), Bool.not_true, Bool.false_or] at this
  | anchor x => obtain ⟨r, k₁, k₂⟩ := hx; exact (h₁ r (mem_belongs k₁)).1.1 x k₂
  | duty r =>
    have := (h₁ r (mem_belongs hx.1)).1.2
    rwa [hdue st r hx.2, Bool.not_true, Bool.false_or] at this
  | pin o =>
    obtain ⟨ob, k₁, k₂, l, k₃, r, k₄, k₅⟩ := hx
    have := h₃ (ob, o) (List.mem_zipIdx_iff_getElem?.2 k₁)
    simp only [k₂, Bool.not_true, Bool.false_or, List.all_eq_true] at this
    have := this r (mem_belongs k₄) l k₃
    rwa [decide_eq_true k₅, Bool.not_true, Bool.false_or] at this
  | parent => exact hx.elim

/-- The survivors that a call exposes, and its bound. -/
def covering (g : Sig) (t : Entering) (st st' : Shared) : Bool := (t.bindings g).all (fun b => !decide (b.mode = .modify) || within due B st' b.place) && (List.range st'.S.C.length).all fun d => !decide (st'.S.Live d) || decide (st.S.Live d)

theorem covering_covers (hdue : ∀ st r, Owing Θ st r → due st r = true) {A : Allowance} (hB : ∀ s x, B s x = true → A s x) {g : Sig} {t : Entering} {st st' : Shared} (h : covering due B g t st st' = true) : Covers Θ A g t st st' := by
  simp only [covering, Bool.and_eq_true, List.all_eq_true] at h
  intro s hs x hx
  cases s with
  | place q =>
    obtain ⟨b, hb, hm, rfl⟩ := hs
    have := h.1 b hb
    rw [decide_eq_true hm, Bool.not_true, Bool.false_or] at this
    exact .inr (hB _ _ (within_actual due B hdue this hx))
  | context d =>
    refine absurd ?_ hs.2
    have hlt : d < st'.S.C.length := by
      have := hs.1; unfold SC.Live at this
      cases hc : st'.S.C[d]? with
      | none => rw [hc] at this; exact this.elim
      | some z => exact lt_of_getElem? hc
    have := h.2 d (List.mem_range.2 hlt)
    rw [decide_eq_true hs.1, Bool.not_true, Bool.false_or] at this
    exact of_decide_eq_true this

end

/-! ## The duties of a receiver -/

section
variable (due : Shared → Nat → Bool) (dis : Rec Θ Empty → Nat → Bool)

/-- The place of the value that was at `q` before the operation (`Rec.Bears`), if it is kept. -/
def next (x : Rec Θ Empty) (q : Nat) : Option Nat := match x.act with
  | .op _ (.core (.transfer _ src _ dst)) _ _ _ => if partOf x.pre.S.P q src then corr x.pre.S.P src dst q else some q
  | .op _ (.core (.write _ p _)) _ _ _ | .op _ (.core (.store _ p _ _)) _ _ _ | .op _ (.core (.rmw _ p _ _ _)) _ _ _ | .op _ (.core (.cas _ p _ _ _ _ _)) _ _ _ => if overlap x.pre.S.P p q then none else some q
  | _ => some q

theorem next_bears {x : Rec Θ Empty} {q q' : Nat} (h : next x.bare q = some q') (hq : Owing Θ x.post q') : x.Bears q q' := by
  obtain ⟨a, st, st'⟩ := x
  refine ⟨hq, ?_⟩
  cases a with
  | op c d o ls n =>
    cases d with
    | ext => cases h; rfl
    | core d =>
      cases d <;> first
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

theorem course_course {D : Rec Θ Empty → Nat → Prop} (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : ∀ x q, dis x.bare q = true → D x q) {r : Nat} (h : Past Θ Empty) : ∀ o, course due dis (h.map .bare) r = some o → Course D r h o := by
  have step : ∀ {h : Past Θ Empty} {o₀ : Option (Option Nat)} {x : Rec Θ Empty}, (∀ o, o₀ = some o → Course D r h o) → ∀ o, advanceDuty due dis o₀ x.bare = some o → Course D r (h ++ [x]) o := by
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
        exact .discharged (ih _ rfl) (hD _ _ hd.1) fun h => by rw [(hdue _ _).1 h] at hd; exact absurd hd.2 nofun
      · obtain ⟨q', hq, ho⟩ := Option.bind_eq_some_iff.1 ho
        split at ho
        · rename_i hd
          cases ho; exact .borne (ih _ rfl) (next_bears hq ((hdue _ _).2 hd))
        · cases ho
  have key : ∀ (l h : Past Θ Empty) (o₀ : Option (Option Nat)), (∀ o, o₀ = some o → Course D r h o) → ∀ o, (l.map .bare).foldl (advanceDuty due dis) o₀ = some o → Course D r (h ++ l) o := by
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

/-- The least parts that bear a duty (`Bearer`), evaluated. -/
def bearing (st : Shared) (r : Nat) : Bool := due st r && (List.range st.S.P.length).all fun q => !decide (partOf st.S.P q r ∧ q ≠ r) || !due st q

theorem bearing_of (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) {st : Shared} {r : Nat} (h : Bearer Θ st r) : bearing due st r = true := by
  simp only [bearing, Bool.and_eq_true, List.all_eq_true]
  refine ⟨(hdue _ _).1 h.1, fun q _ => ?_⟩
  by_cases hq : partOf st.S.P q r ∧ q ≠ r
  · have : due st q = false := by
      cases hd : due st q with
      | false => rfl
      | true => exact absurd ((hdue _ _).2 hd) (h.2 q hq.1 hq.2)
    rw [this]; simp
  · rw [decide_eq_false hq]; rfl

/-- **T1 at a resumption** (`Relinquished`), evaluated. -/
def relinquishing (B : Limit) (g : Sig) (t : Entering) (p : Nat) (st : Shared) (i : Reply) (h : Past Θ Empty) (st' : Shared) : Bool :=
  (belongs st' p).all (fun r => !due st' r) && (region st'.S p).all (fun l => decide (st'.S.I l ≠ .init)) &&
  (belongs st p).all (fun r => !bearing due st r || match course due dis h r with
    | none => false
    | some none => true
    | some (some q) => ((t.bindings g).any fun b => decide (b.mode = .modify ∧ Belongs st'.S b.place q) && due st' q && B (.place b.place) (.duty q)) && (!decide (i = .failure) || charged g t st'.S q)) &&
  (!decide (i = .failure) || st.S.A.zipIdx.all fun y => !y.1.active || match y.1.holder with
    | .frame _ => true
    | .place u => !decide (Belongs st.S p u) || match st'.S.A[y.2]? with
      | none => true
      | some y' => !y'.active || match y'.holder with
        | .frame _ => false
        | .place u' => charged g t st'.S u')

theorem relinquishing_relinquished {D : Rec Θ Empty → Nat → Prop} (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : ∀ x q, dis x.bare q = true → D x q) (hdis : ∀ x q q', D x q → ¬ Owing Θ x.post q → ¬ x.Bears q q') {B : Limit} {A : Allowance}
    (hB : ∀ s x, B s x = true → A s x) {g : Sig} {t : Entering} {p : Nat} {st st' : Shared} {i : Reply} {h : Past Θ Empty} (hr : relinquishing due dis B g t p st i (h.map .bare) st' = true) : Relinquished D A g t p st i h st' := by
  simp only [relinquishing, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hr
  have follow : ∀ r, Belongs st.S p r → Bearer Θ st r → ∃ o, Course D r h o ∧ ∀ q, o = some q → (∃ s, Exposed g t st st' (.place s) ∧ Actual Θ st' (.place s) (.duty q) ∧ A (.place s) (.duty q)) ∧ (i = .failure → Charged g t st'.S q) := fun r hb hbr => by
    have := h₃ r (mem_belongs hb)
    rw [bearing_of due hdue hbr, Bool.not_true, Bool.false_or] at this
    split at this
    · cases this
    · rename_i hc; exact ⟨none, course_course due dis hdue hD h _ hc, nofun⟩
    · rename_i q hc
      refine ⟨some q, course_course due dis hdue hD h _ hc, fun q' hq => ?_⟩
      cases hq
      simp only [Bool.and_eq_true] at this
      obtain ⟨b, hb, h⟩ := List.any_eq_true.1 this.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have how := (hdue _ _).2 h.1.2
      refine ⟨⟨b.place, ⟨b, hb, h.1.1.1, rfl⟩, ⟨h.1.1.2, how.1, how.2⟩, hB _ _ h.2⟩, fun hi => ?_⟩
      have := this.2
      rw [decide_eq_true hi, Bool.not_true, Bool.false_or] at this
      exact charged_charged this
  refine ⟨⟨fun r hb ho => ?_, fun l hl => of_decide_eq_true (h₂ l hl)⟩, fun r hb hbr => ?_, fun hi => ⟨fun r q hb hbr hc => ?_, fun a y y' u ha hy hu hb ha' hy' => ?_⟩⟩
  · have := h₁ r (mem_belongs hb)
    rw [(hdue _ _).1 ho] at this; cases this
  · obtain ⟨o, ho, h⟩ := follow r hb hbr
    exact ⟨o, ho, fun q hq => (h q hq).1⟩
  · obtain ⟨o, ho, h⟩ := follow r hb hbr
    exact (h q (Course.unique hdis ho hc)).2 hi
  · rw [decide_eq_true hi, Bool.not_true, Bool.false_or, List.all_eq_true] at h₄
    have := h₄ (y, a) (List.mem_zipIdx_iff_getElem?.2 ha)
    simp only [hy, hu, ha', hy', decide_eq_true hb, Bool.not_true, Bool.false_or] at this
    split at this
    · cases this
    · rename_i u' hu'; exact ⟨u', hu', charged_charged this⟩

/-! ## What refutes T1 -/

/-- The evaluation of the course of a duty finds each of its courses, if the declared discharges are those evaluated, and none of them is a move of the duty. -/
theorem course_complete {D : Rec Θ Empty → Nat → Prop} (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : ∀ x q, D x q ↔ dis x.bare q = true) (hdis : ∀ x q q', D x q → ¬ Owing Θ x.post q → ¬ x.Bears q q') {r : Nat} {h : Past Θ Empty} {o : Option Nat}
    (hc : Course D r h o) : course due dis (h.map .bare) r = some o := by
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
        | false => exact absurd hb (hdis x q q' ((hD _ _).2 hdq) fun ho => by rw [(hdue _ _).1 ho] at hd'; cases hd')
    simp only [advanceDuty, forth hb, post, hq', Option.bind_some, ite_true, hnd]
    rfl
  | @discharged h x q hc hd hn ih =>
    unfold course at ih ⊢
    rw [List.map_append, List.foldl_append, ih]
    show advanceDuty due dis (some (some q)) x.bare = _
    have : due x.post q = false := by
      cases hd' : due x.post q with
      | false => rfl
      | true => exact absurd ((hdue _ _).2 hd') hn
    simp [advanceDuty, (hD _ _).1 hd, post, this]
  | after hc ih =>
    unfold course at ih ⊢
    rw [List.map_append, List.foldl_append, ih]; rfl

theorem charged_complete {g : Sig} {t : Entering} {S : SC} {q : Nat} (h : Charged g t S q) : charged g t S q = true := by
  obtain ⟨c, hc, d, hd, s, hs, k, hk, l, hl, h⟩ := h
  unfold charged
  rw [Option.mem_def.1 hc, Option.mem_def.1 hd, Option.mem_def.1 hs]
  exact List.any_eq_true.2 ⟨k, hk, (Option.any_eq_true _ _).2 ⟨l, hl, decide_eq_true h⟩⟩

/-- A duty of the receiver has no course, or is outside the charge of the error that is delivered. -/
def violating (g : Sig) (t : Entering) (p : Nat) (st : Shared) (i : Reply) (h : Past Θ Empty) (st' : Shared) : Bool := (belongs st p).any fun r => bearing due st r && match course due dis h r with
  | none => true
  | some (some q) => decide (i = .failure) && !charged g t st'.S q
  | some none => false

/-- **Then T1 does not hold, whatever the declared bound is** (B5.6.4). -/
theorem violating_refutes {D : Rec Θ Empty → Nat → Prop} (hdue : ∀ st r, Owing Θ st r ↔ due st r = true) (hD : ∀ x q, D x q ↔ dis x.bare q = true) (hdis : ∀ x q q', D x q → ¬ Owing Θ x.post q → ¬ x.Bears q q') {g : Sig} {t : Entering} {p : Nat} {st st' : Shared}
    {i : Reply} {h : Past Θ Empty} (hv : violating due dis g t p st i (h.map .bare) st' = true) (A : Allowance) : ¬ Relinquished D A g t p st i h st' := by
  obtain ⟨r, hr, hv⟩ := List.any_eq_true.1 hv
  simp only [Bool.and_eq_true] at hv
  have hb : Belongs st.S p r := of_decide_eq_true (List.mem_filter.1 hr).2
  have hbr : Bearer Θ st r := by
    have := hv.1
    simp only [bearing, Bool.and_eq_true, List.all_eq_true] at this
    refine ⟨(hdue _ _).2 this.1, fun q hq hne ho => ?_⟩
    have h₁ := this.2 q (List.mem_range.2 hq.1)
    rw [decide_eq_true ⟨hq, hne⟩, (hdue _ _).1 ho] at h₁; cases h₁
  replace hv := hv.2
  split at hv
  · rename_i hc
    exact loss_refused hb hbr fun o ho => by rw [course_complete due dis hdue hD hdis ho] at hc; cases hc
  · rename_i q hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    obtain ⟨rfl, hv'⟩ := hv
    exact residue_refused hb hbr (course_course due dis hdue (fun x q => (hD x q).2) h _ hc) fun hch => by rw [charged_complete hch] at hv'; cases hv'
  · cases hv

end

/-! ## The declared bounds and endings of a program -/

/-- An evaluated ending: the operations that discharge a duty, and the bound of each outcome. -/
structure Closing (Θ : Contracts) where
  dis : Rec Θ Empty → Nat → Bool
  bound : Reply → Nat → Entering → Shared → Limit

/-- What is declared of a function, evaluated. -/
structure Stated (Θ : Contracts) where
  due : Shared → Nat → Bool
  bounds : Nat → Option (Reply → Nat → Entering → Shared → Limit) := fun _ => none
  endings : Nat → Option (Closing Θ) := fun _ => none

/-- The declaration `Δ` with the bounds and the endings of `E`. The discharge reads the operations without their observed values. -/
def Declared.with (Δ : Declared Θ) (E : Stated Θ) : Declared Θ := { Δ with
  bounds := fun f => (E.bounds f).map fun B i _ c t st s x => B i c t st s x = true
  endings := fun f => (E.endings f).map fun e => ⟨fun x q => e.dis x.bare q = true, fun i _ c t st s x => e.bound i c t st s x = true⟩ }

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

theorem Declared.with_uniform {Δ : Declared (capΘ at4 sat ends)} {E : Stated (capΘ at4 sat ends)} (h : Δ.Uniform) : (Δ.with E).Uniform := h

/-- `Extra`, evaluated. -/
def Stated.more (E : Stated (capΘ at4 sat ends)) : More at4 sat ends := fun F t st i h st' => (E.bounds F.name).all (fun B => covering E.due (B i 0 t st) F.sig t st st') &&
  (!F.sig.endSelf || (E.endings F.name).any fun e => t.receiver.any fun p => covering E.due (e.bound i 0 t st) F.sig t st st' && relinquishing E.due e.dis (e.bound i 0 t st) F.sig t p st i h st')

/-- **What a return owes besides its relation holds** if the evaluation accepts it (B4.7.2; B5.6.4). -/
theorem Stated.extra {E : Stated (capΘ at4 sat ends)} {Δ : Declared (capΘ at4 sat ends)} (hdue : ∀ st r, Owing (capΘ at4 sat ends) st r ↔ E.due st r = true)
    (hdis : ∀ f, ∀ e ∈ E.endings f, ∀ (x : Rec (capΘ at4 sat ends) Empty) q q', e.dis x.bare q = true → ¬ Owing (capΘ at4 sat ends) x.post q → ¬ x.Bears q q') (F : Func (capΘ at4 sat ends) Empty) (t : Entering) (st : Shared) (i : Reply)
    (h : Past (capΘ at4 sat ends) Empty) (st' : Shared) (hm : E.more F t st i (h.map .bare) st' = true) : Extra (Δ.with E) F t st i h st' := by
  simp only [Stated.more, Bool.and_eq_true] at hm
  obtain ⟨h₁, h₂⟩ := hm
  refine ⟨fun B hB => ?_, fun hs => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 (show (E.bounds F.name).map _ = some B from hB)
    rw [hb] at h₁
    exact covering_covers _ _ (fun st r => (hdue st r).1) (fun _ _ => id) h₁
  · rw [hs, Bool.not_true, Bool.false_or] at h₂
    obtain ⟨e, he, h₂⟩ := (Option.any_eq_true _ _).1 h₂
    obtain ⟨p, hp, h₂⟩ := (Option.any_eq_true _ _).1 h₂
    simp only [Bool.and_eq_true] at h₂
    exact ⟨_, congrArg (Option.map _) he, p, hp, covering_covers _ _ (fun st r => (hdue st r).1) (fun _ _ => id) h₂.1, relinquishing_relinquished _ _ hdue (fun _ _ => id) (hdis _ e he) (fun _ _ => id) h₂.2⟩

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

/-- The protocol of the resource: the O10 of 0 on the place that contains it discharges its duty. Another O10 discharges nothing. -/
def emptied (x : Rec (capΘ at4 sat owed) Empty) (q : Nat) : Bool := match x.act with
  | .op _ (.core (.write _ p v)) _ _ _ => decide (p = q ∧ v = [0] ∧ footprint x.pre.S.P q ≠ [])
  | _ => false

theorem emptied_ends (x : Rec (capΘ at4 sat owed) Empty) (q q' : Nat) (hd : emptied x.bare q = true) (_ : ¬ Owing (capΘ at4 sat owed) x.post q) : ¬ x.Bears q q' := by
  intro hb
  obtain ⟨a, st, st'⟩ := x
  cases a with
  | op c d o ls n =>
    cases d with
    | ext y => exact y.elim
    | core d =>
      cases d with
      | write a p v =>
        obtain ⟨rfl, -, hf⟩ := of_decide_eq_true (show decide (p = q ∧ v = [0] ∧ footprint st.S.P q ≠ []) = true from hd)
        obtain ⟨-, -, hn⟩ := hb
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hf
        exact hn ⟨l, hl, hl⟩
      | _ => cases hd
  | _ => cases hd

end

end Ern.Corpus.ControlFlow.Points
