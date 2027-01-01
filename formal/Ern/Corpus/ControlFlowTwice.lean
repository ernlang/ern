import Ern.Corpus.ControlFlowCrossed
import Ern.Corpus.ControlFlowTries
import Ern.Corpus.ControlFlowPaths

/-!
# Control flow corpus: an automatic unit crossed by an error (test module)

`crosses(v)` creates an automatic unit, reads `v`, and returns an error from the region of the unit if `v` is not 0; otherwise the region ends, and it returns a success (B2.1.4–5; B5.6.1).

* `crossing`: its contract, which reads the state of the caller through public conditions only: this state is at rest, the destination is a leaf that is not initialized, and nothing derives from the result authority. Its relation says the public effect and the outcome;
* `crosses_verified`: the function is verified for every such state, on both machines, whatever units the caller or a previous call has ended;
* `twice_accepted`: the entry calls it twice, with an error then with a success, against this contract: the second call starts from the state that the first one has left. `twice_runs` is the execution.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Crossed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points
open Quiet (Cell Grip local_grip grip_enter cell_enter disciplined_one)
open Items (Θc ordinary Leaf)

/-! ## The function -/

/-- The channel of a result of one leaf: the discriminant itself, without payload. -/
abbrev bare1 : Channel := { disc := 0, success := 7, failure := 2 }

/-- The place of the result: the fourth place of the frame. -/
abbrev slot3 : ResultSlot Θc := ⟨90, 11, some (.below 5), 3, 3⟩

/-- The return of the alternative `x`. -/
def codes (x : Alternative) (e : Nat) : Returning Θc Empty := { payload := [(.write (slot3.out 0) (datum (bare1.code x)), none)], select := .known x e }

def crosses : Func Θc Empty where
  name := 41
  sig := { params := [⟨.copy, leaf⟩], result := some leaf, channel := some bare1 }
  schema := { slots := 1, params := [10], result := 11, ret := 90 }
  decode := some (.below 5)
  body := .seq (.scope { id := 1, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), leaf, [(60, 0)]⟩ } (.seq (once (.readV (.var 10)) (some 30)) (.cond (.var 30) ((codes .failure 1).plan slot3 bare1) .skip))) ((codes .success 0).plan slot3 bare1)

theorem codes_formed (x : Alternative) (e : Nat) : (codes x e).Formed slot3 bare1 leaf := by
  have hcov : ((codes x e).asks slot3).flatMap (fun a => Returning.covers slot3 leaf a.1) = [0] := by
    show Returning.covers slot3 leaf (.write (slot3.out 0) _) ++ [] = _
    rw [Returning.covers_write (by decide)]; decide
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) (fun _ h => (nomatch h)) (by rw [hcov]; decide) (by rw [hcov]; decide) ?_
  · rw [List.mem_singleton.1 ha]; exact ⟨fun _ _ => nofun, nofun, nofun⟩
  · exact ⟨.head _, fun k hk => by cases x <;> cases hk⟩

theorem crosses_formed : crosses.Formed := by decide +kernel

theorem crosses_channeled : crosses.Channeled bare1 leaf := by
  have hvar : ∀ {x : Nat}, ∀ o ∈ (Head.readV (.var x) : Head Θc Empty).opds, ∀ k < leaf.length, o ≠ slot3.out k := fun o ho _ _ => by rw [List.mem_singleton.1 ho]; nofun
  exact ⟨rfl, rfl, by decide, by decide, .seq (.scope (.seq (.op hvar (fun y => y.elim) trivial (.skip trivial) (.skip trivial)) (.cond (.ret (codes_formed .failure 1) fun _ h => (nomatch h)) (.skip trivial))))
    (.ret (codes_formed .success 0) fun _ h => (nomatch h))⟩

/-! ## The contract -/

/-- The outcome for the value `v`. -/
def outcomeOf (v : Nat) : Alternative := if v = 0 then .success else .failure

/-- The public contract: before the O6, the caller is at rest, the destination is a leaf without a value, and nothing derives from the authority of the result; after the O7, the public effect on the destination alone, and its code. -/
def crossing : Pact Θc Empty where
  sig := crosses.sig
  Param := Nat
  pre v c t st := ∃ r D, t = ⟨[(0, .data [v])], [], some (r, D)⟩ ∧ v < 100 ∧ Rested st ∧ st.S.stk c ≠ [] ∧ Cell st.S D ∧ st.S.I D ≠ .init ∧ Idle st.S [r]
  during _ _ _ _ _ := True
  halts _ _ _ _ _ _ := False
  post v c t st i _ st' := i = (outcomeOf v).reply ∧ ∀ d ∈ t.dest, Left st c [d.1] (· = d.2) st' ∧ Leaf st' d.2 (some (bare1.code (outcomeOf v)))

/-! ## What the activation has -/

section
variable {st₀ st st' : Shared} {c r D : Nat}

/-- What the activation has at each point: its four places, with their authorities, and a destination without a value. -/
structure Own (st₀ : Shared) (c r D : Nat) (st : Shared) : Prop where
  near : Near st₀ c [r] (· = D) st
  grips : ∀ k < 4, Grip st.S st₀.S.nF (st₀.S.A.length + k) .modify (st₀.S.P.length + k)
  cells : ∀ k < 4, Cell st.S (st₀.S.P.length + k)
  blank : Leaf st D none

/-- Outside the unit: the place of the result can be moved to the destination. -/
structure Apart (st₀ : Shared) (r D : Nat) (st : Shared) : Prop where
  clear : Clear st₀ st
  result : Lodged st.S st₀.S.nF (st₀.S.A.length + 3) (st₀.S.P.length + 3)
  dest : Destined st.S r st₀.S.nF D
  holders : ∀ (j : Nat) (y : Authority) (q : Nat), st.S.A[j]? = some y → y.holder = .place q → q < st₀.S.P.length ∨ q = st₀.S.P.length + 1
  owners : ∀ (q : Nat) (pl : Place) (o : Nat), st.S.P[q]? = some pl → pl.owner = .place o → o < st₀.S.P.length ∨ o = st₀.S.P.length + 1

/-- What is given to the activation. -/
structure Given (st₀ : Shared) (c r D : Nat) : Prop where
  rested : Rested st₀
  stack : st₀.S.stk c ≠ []
  cell : Cell st₀.S D
  usable : st₀.S.flat.Usable D
  idle : Idle st₀.S [r]
  auth : r < st₀.S.A.length

theorem Apart.same (h : Apart st₀ r D st) (hA : st'.S.A = st.S.A) (hP : st'.S.P = st.S.P) (hd : st'.S.dead = st.S.dead) : Apart st₀ r D st' := by
  refine ⟨h.clear.same hA hP hd, ?_, ?_, by rw [hA]; exact h.holders, by rw [hP]; exact h.owners⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.result
    exact ⟨by rw [hP]; exact h₁, by rw [hd]; exact h₂, by unfold region; rw [hA, hP]; exact h₃⟩
  · obtain ⟨⟨ls, ⟨h₁⟩, h₂⟩, h₃, h₄⟩ := h.dest
    exact ⟨⟨ls, ⟨by rw [hA]; exact h₁⟩, by unfold region; rw [hP]; exact h₂⟩, by unfold Childless; rw [hA]; exact h₃, by rw [hP]; exact h₄⟩

variable (hG : Given st₀ c r D)
include hG

/-- An O10 or an O9 on one of the four places. -/
theorem Own.same (h : Own st₀ c r D st) {d : Demand Θc} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {k : Nat} (hk : k < 4) (hd : (∃ v, d = .write (st₀.S.A.length + k) (st₀.S.P.length + k) v) ∨ d = .readV (st₀.S.A.length + k) (st₀.S.P.length + k)) :
    Own st₀ c r D st' ∧ st'.S.A = st.S.A ∧ st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead ∧ (∀ d, st'.S.stk d = st.S.stk d) ∧ st'.S.nF = st.S.nF ∧
      ∀ i < 4, i ≠ k → ∀ u, Leaf st (st₀.S.P.length + i) u → Leaf st' (st₀.S.P.length + i) u := by
  have hacts : ∀ l, ActsOn st.S d l → l = st₀.S.P.length + k := fun l ha => by
    rcases hd with ⟨v, rfl⟩ | rfl
    · exact (h.cells k hk).mem.1 ha
    · exact ha.elim
  have hDl := hG.cell.lt
  obtain ⟨n, eA, eP, ed, es, ef⟩ := same_step hG.rested h.near hs (hd.elim (fun ⟨v, h⟩ => .inl ⟨_, _, v, h⟩) fun h => .inr ⟨_, _, h⟩) fun l hl ha => by have := hacts l ha; omega
  have hgr : ∀ i < 4, Grip st'.S st₀.S.nF (st₀.S.A.length + i) .modify (st₀.S.P.length + i) := fun i hi => (h.grips i hi).same eA
  have hc : ∀ i < 4, Cell st'.S (st₀.S.P.length + i) := fun i hi => by have := h.cells i hi; unfold Cell region at *; rw [eP]; exact this
  refine ⟨⟨n, hgr, hc, h.blank.keep h.near.tidy.kernel hs (hG.cell.grown h.near.grown) (n.usable hG.rested hG.usable) fun ha => by have := hacts D ha; omega⟩, eA, eP, ed, es, ef, fun i hi hne u hu => ?_⟩
  exact hu.keep h.near.tidy.kernel hs (h.cells i hi) ((hgr i hi).usable n.tidy.kernel (hc i hi)) fun ha => hne (by have := hacts _ ha; omega)

omit hG in
/-- An O10 of the value `v` on one of the four places: it is legal, and it leaves this value. -/
theorem Own.write (h : Own st₀ c r D st) {k v : Nat} (hk : k < 4) (hv : v < 100) (hh : ∀ (b : Nat) (y : Authority), st.S.A[b]? = some y → y.active = true → y.holder ≠ .place (st₀.S.P.length + k)) :
    Legal c (.write (st₀.S.A.length + k) (st₀.S.P.length + k) [v] : Demand Θc) st ∧ ∀ o w st', Succ c (.write (st₀.S.A.length + k) (st₀.S.P.length + k) [v] : Demand Θc) st o w st' → w = (.normal, none) ∧ Leaf st' (st₀.S.P.length + k) (some v) := by
  refine ⟨write_legal h.near.tidy h.near.top h.near.inFrames (h.cells k hk) (h.grips k hk) hv hh, fun o w st' hs => ?_⟩
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  have hc := (h.cells k hk)
  refine ⟨rfl, ?_, ?_⟩
  · show (if _ ∈ region st.S _ then InitSt.init else _) = _
    exact ite_eq_left (hc.mem.2 rfl)
  · show setContents Θc st.V (region st.S _) [v] _ = _
    rw [show region st.S (st₀.S.P.length + k) = [st₀.S.P.length + k] from hc]
    unfold setContents
    simp [assoc, Items.ordinary]

/-- After the O6 (S1 §72; B4.5.1): the four places are those of the new frame, and nothing is initialized. -/
theorem own_enter (hd : Destined st₀.S r (st₀.S.view c).top D) (hb : st₀.S.I D ≠ .init) {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.enter [r] crosses.frame : Demand Θc) st₀ o w st) : Own st₀ c r D st ∧ Apart st₀ r D st := by
  have h₀ := hG.rested
  obtain ⟨hn, hcl⟩ := near_enter (T := (· = D)) h₀ hs
  have hpre : EnterPreC st₀.S c [r] (crosses.frame.at st₀.S.P.length) := (kout_ok hs.1 hs.2.2.1).1
  have hS : st.S = enterEffC st₀.S c [r] (crosses.frame.at st₀.S.P.length) := by rw [(succ_effect hs).2.2.2]; rfl
  have placed := fun k (hk : k < 4) => frame_placed (F := crosses) crosses_formed h₀.kernel hpre (k := k) hk
  rw [← hS] at placed
  have hpl : ∀ k < 4, crosses.place k = k := by decide
  have hloc : ∀ k < 4, Local st.S st₀.S.nF (st₀.S.A.length + k) (st₀.S.P.length + k) := fun k hk => by have := (placed k hk).1; rwa [hpl k hk] at this
  have hcell : ∀ k < 4, Cell st.S (st₀.S.P.length + k) := fun k hk => cell_enter (st := st) h₀.kernel (ls := crosses.frame.at st₀.S.P.length) (by
    intro e he
    have : crosses.frame.at st₀.S.P.length = [(none, 0), (none, 0), (none, 0), (none, 0)] := rfl
    rw [this] at he
    simp at he; rw [he]) hS (i := k) hk
  have he := enterEffC_effect hpre
  rw [← hS] at he
  have hDl := hG.cell.lt
  refine ⟨⟨hn, fun k hk => local_grip (hloc k hk) (hcell k hk), hcell, ?_⟩, ⟨hcl, (hloc 3 (by decide)).lodged, destined_enter h₀.kernel hs (.head _) hd, fun j y q hy hq => ?_, fun q pl o hpl ho => ?_⟩⟩
  · have : st.S.I D = st₀.S.I D := by rw [hS]; show (if st₀.S.P.length ≤ D then .uninit else st₀.S.I D) = _; exact ite_eq_right (by omega)
    exact fun h => hb (this ▸ h)
  · rcases Nat.lt_or_ge j st₀.S.A.length with hj | hj
    · by_cases hm : j ∈ [r]
      · obtain ⟨z, -, hz⟩ := hn.ceded j hm
        rw [hy] at hz; cases hz; cases hq
      · rw [hn.old j hj hm] at hy; exact .inl (h₀.bound j y q hy hq)
    · rw [(he.roots j y hj hy).2.2.1] at hq; cases hq
  · rcases Nat.lt_or_ge q st₀.S.P.length with hj | hj
    · rw [hn.places q hj] at hpl; exact .inl (h₀.kernel.1.1.2.owners.2.1 q pl o hpl ho)
    · have hP : st.S.P = st₀.S.P ++ (List.range 4).map fun i => ⟨((crosses.frame.at st₀.S.P.length).toShape[i]?).bind (·.1), shapeOwner (crosses.frame.at st₀.S.P.length).toShape (.frame st₀.S.nF) i, (((crosses.frame.at st₀.S.P.length).toShape[i]?).map (·.2.2)).getD 0⟩ := by rw [hS]; rfl
      rw [hP, List.getElem?_append_right hj] at hpl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hpl)
      have hi : i < 4 := List.mem_range.1 hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => cases ho

/-- After the O13 of the unit that the second place owns, the activation has what it had before the O14 (S1 §70). -/
theorem Own.closed {st₁ : Shared} (h : Own st₀ c r D st) (h' : Own st₀ c r D st₁) (ha : Apart st₀ r D st₁) (hu : Opened st₁ st (st₀.S.P.length + 1)) {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.free st₁.S.P.length st₁.S.A.length : Demand Θc) st o w st') :
    Own st₀ c r D st' ∧ Apart st₀ r D st' ∧ ∀ i < 4, ∀ u, Leaf st (st₀.S.P.length + i) u → Leaf st' (st₀.S.P.length + i) u := by
  have h₁ := h'.near.rested ha.clear hG.rested
  have how := (h'.cells 1 (by decide)).lt
  obtain ⟨hn, hz⟩ := unit_closed h₁ hu hG.rested h.near h'.near.grown.len h'.near.auths how hs
  have hgr : ∀ i < 4, Grip st'.S st₀.S.nF (st₀.S.A.length + i) .modify (st₀.S.P.length + i) := fun i hi => hz.grip (h'.grips i hi)
  have hx := succ_extends hs
  have hc : ∀ i < 4, Cell st'.S (st₀.S.P.length + i) := fun i hi => (h.cells i hi).grown hx
  have hget : ∀ {q : Nat}, q < st₁.S.P.length → st'.S.P[q]? = st₁.S.P[q]? := fun hq => by rw [hz.places, List.getElem?_append_left hq]
  have hreg : ∀ {q : Nat}, q < st₁.S.P.length → region st'.S q = region st₁.S q := fun {q} hq => by
    refine Extends.region_eq (P := st₁.S.P) (P' := st'.S.P) ⟨by rw [hz.places]; simp, fun q hq => by unfold parentOf; rw [hget hq], fun q r hq hr => ?_⟩ hq
    unfold parentOf at hr; rw [hz.places, List.getElem?_append_right hq] at hr
    obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hr
    rw [List.mem_singleton.1 (List.mem_of_getElem? hpl)] at hpp; cases hpp
  have hauth : ∀ {j : Nat} {y : Authority}, st₁.S.A[j]? = some y → st'.S.A[j]? = some y := fun hy => by rw [hz.auths, List.getElem?_append_left (lt_of_getElem? hy)]; exact hy
  refine ⟨⟨hn, hgr, hc, h.blank.keep h.near.tidy.kernel hs (hG.cell.grown h.near.grown) (hn.usable hG.rested hG.usable) id⟩, ⟨hz.clear ha.clear how, ?_, ?_, fun j y q hy hq => ?_, fun q pl o hpl ho => ?_⟩,
    fun i hi u hu => hu.keep h.near.tidy.kernel hs (h.cells i hi) ((hgr i hi).usable hn.tidy.kernel (hc i hi)) id⟩
  · obtain ⟨⟨pl, k₁, k₂⟩, k₃, ⟨y, k₄, k₅⟩⟩ := ha.result
    have hp := lt_of_getElem? k₁
    exact ⟨⟨pl, (hget hp).trans k₁, k₂⟩, (hz.dead _ hp).trans k₃, ⟨y, hauth k₄, by rw [hreg hp]; exact k₅⟩⟩
  · obtain ⟨⟨ls, ⟨⟨y, k₁, k₂⟩⟩, k₃⟩, k₄, k₅⟩ := ha.dest
    refine ⟨⟨ls, ⟨⟨y, hauth k₁, k₂⟩⟩, by rw [hreg k₅]; exact k₃⟩, fun j z hz' ho => ?_, by rw [hz.places, List.length_append]; exact Nat.lt_of_lt_of_le k₅ (Nat.le_add_right _ _)⟩
    rw [hz.auths] at hz'
    rcases Nat.lt_or_ge j st₁.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hz'; exact k₄ j z hz' ho
    · rw [List.getElem?_append_right hj] at hz'
      rw [List.mem_singleton.1 (List.mem_of_getElem? hz')] at ho; cases ho
  · rw [hz.auths] at hy
    rcases Nat.lt_or_ge j st₁.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hy; exact ha.holders j y q hy hq
    · rw [List.getElem?_append_right hj] at hy
      rw [List.mem_singleton.1 (List.mem_of_getElem? hy)] at hq; cases hq; exact .inr rfl
  · rw [hz.places] at hpl
    rcases Nat.lt_or_ge q st₁.S.P.length with hj | hj
    · rw [List.getElem?_append_left hj] at hpl; exact ha.owners q pl o hpl ho
    · rw [List.getElem?_append_right hj] at hpl
      rw [List.mem_singleton.1 (List.mem_of_getElem? hpl)] at ho; cases ho; exact .inr rfl

end

/-! ## The verification -/

section
variable {st₀ : Shared} {c r D v : Nat} {m : Mach}

/-- The operands of the call. -/
abbrev given (r D v : Nat) : Entering := ⟨[(0, .data [v])], [], some (r, D)⟩

/-- The declared routes: the frame holds what it uses, but the root authority of the unit, which its owner holds. -/
def ways (st₀ : Shared) (r : Nat) : Watching Θc := ⟨some r, routed fun _ => [], fun _ => [[.lit (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1))]]⟩

theorem ways_one {st : Shared} (h : Own st₀ c r D st) (hr : r < st₀.S.A.length) {k : Nat} (hk : k < 4) {hd : Head Θc Empty} {env : Env} {m' : Mode} (hm : m'.le .modify) (hn : hd.needs env = some [.access (st₀.S.A.length + k) [st₀.S.P.length + k] m'])
    (hw : (ways st₀ r).routes (.head hd) = [[]]) (hcite : ∀ d, hd.request env = some (.core d) → ¬ d.Cites r) {pay : Option LVal} : (ways st₀ r).ok c (.head hd) ((ways st₀ r).routes (.head hd)) ⟨env, pay, st⟩ := by
  intro r' hr'
  cases hr'
  rw [hw]
  exact disciplined_one h.near.tidy.kernel (h.cells k hk) (h.grips k hk) h.near.top hm hn (by omega) hcite

/-- An O9 of a leaf gives its contents. -/
theorem read_value {st st' : Shared} {a p : Nat} (hc : Cell st.S p) (hv : st.V p = some v) {o : Obs} {w : Edge × Option LVal} (ho : Adm m (.readV a p : Demand Θc) st o) (hs : Succ c (.readV a p : Demand Θc) st o w st') : w = (.normal, some (.data [v])) := by
  obtain ⟨-, -, rfl, -⟩ := succ_effect hs
  obtain ⟨h₁, h₂⟩ := ho
  cases o with
  | content vs =>
    have h₁ : vs.length = (region st.S p).length := h₁
    have h₂ := (h₂ p (hc.mem.2 rfl)).1 (Items.ordinary p)
    rw [show region st.S p = [p] from hc] at h₁ h₂
    match vs, h₁ with
    | [x], _ =>
      rw [hv] at h₂
      simp [assoc] at h₂
      rw [h₂]; rfl
  | _ => exact h₁.elim

theorem Left.usable {st₀ st : Shared} {ps : List Nat} {T : Nat → Prop} (h : Left st₀ c ps T st) (h₀ : Rested st₀) {q : Nat} (hu : st₀.S.flat.Usable q) : st.S.flat.Usable q := by
  obtain ⟨pl, g, h₁, h₂, h₃, h₄⟩ := h₀.usable.1 hu
  have hq := lt_of_getElem? h₁
  refine .frame (show st.S.P[q]? = some pl by rw [h.places q hq]; exact h₁) (show st.S.dead q = false by rw [h.dead q hq]; exact h₂) h₃ ?_
  obtain ⟨d, hd⟩ := SC.mem_frames.1 h₄
  exact SC.mem_frames.2 ⟨d, by rw [h.stack]; exact hd⟩

/-- The end of the activation, once its result is in its place (B4.6.1, steps 3 to 5): the delivery and the O7 are legal, and the outcome has the relation of the contract. -/
theorem crosses_ends (hG : Given st₀ c r D) {st : Shared} (h : Own st₀ c r D st) (ha : Apart st₀ r D st) (hl : Leaf st (st₀.S.P.length + 3) (some (bare1.code (outcomeOf v)))) (h₀ : Past Θc Empty) (env : Env) (pay : Option LVal) :
    ends crosses ⟨crossing, v, c, given r D v, st₀⟩ m none [.entered h₀] ⟨env, pay, st⟩ := by
  refine ⟨h₀, rfl, fun hpc => ?_⟩
  have hpr : st₀.S.P.length ≤ st₀.S.P.length + 3 := Nat.le_add_right _ _
  obtain ⟨l₁, k₁⟩ := delivers hG.rested h.near ha.clear ha.result (h.grips 3 (by decide)) (h.cells 3 (by decide)) hl.1 hl.2 hpr (fun j y hy hh => by have := ha.holders j y _ hy hh; omega) (fun q pl hpl ho => by have := ha.owners q pl _ hpl ho; omega) ha.dest hG.cell h.blank rfl
  refine ⟨l₁, fun o w st₁ _ hs₁ => ?_⟩
  have hpc₁ := hpc.op hs₁
  obtain ⟨n₁, c₁, i₁, v₁⟩ := k₁ o w st₁ hs₁
  refine ⟨near_exit_legal hG.rested n₁ c₁ hG.idle hG.stack, fun o w st₂ hs₂ => ?_⟩
  have hleft := left_exit hG.rested n₁ c₁ hG.idle hs₂
  have hD : Leaf st₂ D (some (bare1.code (outcomeOf v))) := Leaf.keep n₁.tidy.kernel hs₂ (u := some _) ⟨i₁, v₁⟩ (hG.cell.grown n₁.grown) (hleft.usable hG.rested hG.usable) id
  exact ⟨(outcomeOf v).reply, ⟨outcomeOf v, rfl, _, rfl, _, rfl, D, rfl, _, hD.2, rfl⟩, ⟨rfl, fun d hd => by cases hd; exact ⟨hleft, hD⟩⟩, Quiet.Quiet.settles (fun _ => rfl) rfl (hpc₁.op hs₂) hleft.rested.kernel hleft.bare hleft.stack⟩

/-- A return prepares the code of its alternative, then leaves by the edge of its reason (B5.1.3; B5.2.2), in the region of a live unit or not. -/
theorem returns (hG : Given st₀ c r D) {pacts : Nat → Option (Pact Θc Empty)} (x : Alternative) (e : Nat) {n : Nat} {q : Option Way → Fact Θc} {L : List (Layer Θc Empty)} {env : Env} {pay : Option LVal} {st : Shared} (h : Own st₀ c r D st)
    (hh : ∀ (b : Nat) (y : Authority), st.S.A[b]? = some y → y.active = true → y.holder ≠ .place (st₀.S.P.length + 3))
    (H : ∀ (h : Past Θc Empty) env' st', Own st₀ c r D st' → st'.S.A = st.S.A → st'.S.P = st.S.P → st'.S.dead = st.S.dead → (∀ d, st'.S.stk d = st.S.stk d) → st'.S.nF = st.S.nF → Leaf st' (st₀.S.P.length + 3) (some (bare1.code x)) →
      q (some (Returning.way slot3 x e)) (extend h L) ⟨env', none, st'⟩) :
    wp (byPact pacts (ways st₀ r) c) (ways st₀ r) m c (Known pacts) (n + 6) (.run (((codes x e).plan slot3 bare1).rebase st₀.S.A.length st₀.S.P.length)) q L ⟨env, pay, st⟩ := by
  intro i
  obtain ⟨l₁, k₁⟩ := h.write (k := 3) (v := bare1.code x) (by decide) (by cases x <;> decide) hh
  refine ⟨_, rfl, l₁, ways_one h hG.auth (k := 3) (by decide) (by decide) rfl rfl (fun d hd => by cases hd; exact fun h => h.elim id id), fun o w st' _ hs => ⟨trivial, ?_⟩⟩
  obtain ⟨rfl, f⟩ := k₁ o w st' hs
  obtain ⟨o', eA, eP, ed, es, ef, -⟩ := h.same hG hs (k := 3) (by decide) (.inl ⟨_, rfl⟩)
  exact ⟨none, nofun, fun _ => rfl, _, _, rfl, rfl, nofun, _, _, rfl, rfl, H _ _ _ o' eA eP ed es ef f⟩

/-- **From each state that the O6 gives, the code of `crosses` asks for legal and disciplined requests only, and returns with its relation** (B4.3; B4.6.1; B5.6.1). -/
theorem crosses_code (hG : Given st₀ c r D) (hv : v < 100) (hdst : Destined st₀.S r (st₀.S.view c).top D) (hb : st₀.S.I D ≠ .init) {pacts : Nat → Option (Pact Θc Empty)} {o₀ : Obs} {w₀ : Edge × Option LVal} {st : Shared}
    (hs₀ : Succ c (.enter [r] crosses.frame : Demand Θc) st₀ o₀ w₀ st) :
    wp (byPact pacts (ways st₀ r) c) (ways st₀ r) m c (Known pacts) 30 (.run (crosses.code st₀.S.A.length st₀.S.P.length (given r D v))) (ends crosses ⟨crossing, v, c, given r D v, st₀⟩ m)
      [.entered [Rec.of c (.enter [r] crosses.frame) o₀ st₀ st]] ⟨crosses.env st₀.S.A.length st₀.S.P.length (given r D v), none, st⟩ := by
  obtain ⟨ho, ha⟩ := own_enter hG hdst hb hs₀
  have hrest := ho.near.rested ha.clear hG.rested
  have free₁ : ∀ {st : Shared}, Rested st → ∀ (b : Nat) (y : Authority) (q : Nat), st.S.A[b]? = some y → y.active = true → y.holder ≠ .place q := fun h b y q hy ya hq => by
    obtain ⟨g, hg⟩ := h.held b y hy ya; rw [hg] at hq; cases hq
  -- the prologue
  obtain ⟨l₁, k₁⟩ := ho.write (k := 0) (v := 0) (by decide) (by decide) fun b y => free₁ hrest b y _
  refine ⟨_, rfl, l₁, ways_one ho hG.auth (k := 0) (by decide) (by decide) rfl rfl (fun d hd => by cases hd; exact fun h => h.elim id id), fun o w st₁ _ hs₁ => ⟨trivial, ?_⟩⟩
  obtain ⟨rfl, f₁⟩ := k₁ o w st₁ hs₁
  obtain ⟨o₁, eA, eP, ed, -, -, -⟩ := ho.same hG hs₁ (k := 0) (by decide) (.inl ⟨_, rfl⟩)
  have a₁ := ha.same eA eP ed
  have r₁ := o₁.near.rested a₁.clear hG.rested
  obtain ⟨l₂, k₂⟩ := o₁.write (k := 2) (v := v) (by decide) hv fun b y => free₁ r₁ b y _
  refine ⟨_, rfl, l₂, ways_one o₁ hG.auth (k := 2) (by decide) (by decide) rfl rfl (fun d hd => by cases hd; exact fun h => h.elim id id), fun o w st₂ _ hs₂ => ⟨trivial, ?_⟩⟩
  obtain ⟨rfl, f₂⟩ := k₂ o w st₂ hs₂
  obtain ⟨o₂, eA, eP, ed, -, -, kp⟩ := o₁.same hG hs₂ (k := 2) (by decide) (.inl ⟨_, rfl⟩)
  have a₂ := a₁.same eA eP ed
  have r₂ := o₂.near.rested a₂.clear hG.rested
  have f₂₀ := kp 0 (by decide) (by decide) _ f₁
  -- the unit
  obtain ⟨l₃, n₃⟩ := unit_legal o₂.near.tidy o₂.near.top o₂.near.inFrames (o₂.cells 0 (by decide)) (o₂.grips 0 (by decide)) f₂₀.1 (o₂.cells 1 (by decide)) (o₂.grips 1 (by decide))
  have two : ∀ {env : Env} {pay : Option LVal}, (ways st₀ r).ok c (.unit ⟨.lit (.desig (st₀.S.A.length + 0) (st₀.S.P.length + 0)), .lit (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1)), leaf, [(60, 0)]⟩) [[], []] ⟨env, pay, st₂⟩ := by
    intro env pay r' hr'
    cases hr'
    have use : ∀ k < 4, Use.Agrees (st₂.S.view c) ⟨.access (st₀.S.A.length + k) [st₀.S.P.length + k] .modify, []⟩ := fun k hk => by
      obtain ⟨y, hy, ya, ym, yh, -⟩ := (o₂.grips k hk).get
      refine ⟨.base hy ya (by rw [ym]; decide) (by rw [yh, o₂.near.top]), fun q hq l hl => ?_⟩
      rw [List.mem_singleton.1 hq] at hl
      rw [(o₂.cells k hk).mem.1 hl, show effective (st₂.S.view c) _ _ = _ from (o₂.grips k hk).eff o₂.near.tidy.kernel]; decide
    have hr := hG.auth
    refine ⟨[⟨.access (st₀.S.A.length + 0) [st₀.S.P.length + 0] .modify, []⟩, ⟨.access (st₀.S.A.length + 1) [st₀.S.P.length + 1] .modify, []⟩], rfl, fun d hd => ⟨fun u hu => ?_, fun u hu => ?_, by cases hd; exact fun h => h.elim id id⟩⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact use 0 (by decide)
      · rw [List.mem_singleton.1 hu]; exact use 1 (by decide)
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact fun h => by have : r = st₀.S.A.length + 0 := List.mem_singleton.1 h; omega
      · rw [List.mem_singleton.1 hu]; exact fun h => by have : r = st₀.S.A.length + 1 := List.mem_singleton.1 h; omega
  refine ⟨two, _, rfl, l₃, n₃, fun o w st₃ _ hs₃ i env a hc => ?_⟩
  obtain ⟨n₃', u₃, rfl⟩ := unit_opened hG.rested o₂.near hs₃
  cases hc
  have hx₃ := succ_extends hs₃
  have g₃ : ∀ k < 4, Grip st₃.S st₀.S.nF (st₀.S.A.length + k) .modify (st₀.S.P.length + k) := fun k hk => u₃.grip r₂ (o₂.grips k hk)
  have o₃ : Own st₀ c r D st₃ := ⟨n₃', g₃, fun k hk => (o₂.cells k hk).grown hx₃, o₂.blank.keep o₂.near.tidy.kernel hs₃ (hG.cell.grown o₂.near.grown) (n₃'.usable hG.rested hG.usable) id⟩
  have f₃ : Leaf st₃ (st₀.S.P.length + 2) (some v) := f₂.keep o₂.near.tidy.kernel hs₃ (o₂.cells 2 (by decide)) ((g₃ 2 (by decide)).usable n₃'.tidy.kernel (o₃.cells 2 (by decide))) id
  -- the operand is read in the region of the unit
  have l₄ : Legal c (.readV (st₀.S.A.length + 2) (st₀.S.P.length + 2) : Demand Θc) st₃ := read_legal n₃'.tidy n₃'.top n₃'.inFrames (o₃.cells 2 (by decide)) (g₃ 2 (by decide)) f₃.1 (by rw [f₃.2]; exact hv)
  refine ⟨_, rfl, l₄, ways_one o₃ hG.auth (k := 2) (by decide) (by decide) rfl rfl (fun d hd => by cases hd; exact fun h => h.elim id id), fun o w st₄ ho₄ hs₄ => ⟨trivial, ?_⟩⟩
  obtain rfl := read_value (o₃.cells 2 (by decide)) f₃.2 ho₄ hs₄
  obtain ⟨o₄, eA, eP, ed, es, ef, -⟩ := o₃.same hG hs₄ (k := 2) (by decide) (.inr rfl)
  have u₄ : Opened st₂ st₄ (st₀.S.P.length + 1) := ⟨eP.trans u₃.places, eA.trans u₃.auths, by rw [ed]; exact u₃.live, by rw [ed]; exact u₃.dead, fun d => (es d).trans (u₃.stacks d), ef.trans u₃.frame⟩
  have closing : ∀ {st : Shared} {env : Env} {pay : Option LVal}, Own st₀ c r D st → Opened st₂ st (st₀.S.P.length + 1) →
      (ways st₀ r).ok c (.free ⟨st₂.S.P.length, st₂.S.A.length, st₀.S.P.length + 1⟩) [[.lit (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1))]] ⟨env, pay, st⟩ ∧ Legal c (.free st₂.S.P.length st₂.S.A.length : Demand Θc) st := by
    intro st env pay h hu
    refine ⟨fun r' hr' => ?_, free_legal r₂ hu h.near.tidy h.near.top h.near.inFrames (o₂.cells 1 (by decide)) (o₂.grips 1 (by decide))⟩
    cases hr'
    obtain ⟨e₁, e₂⟩ := hu.right r₂ h.near.top h.near.tidy.kernel (o₂.cells 1 (by decide)) (o₂.grips 1 (by decide))
    refine ⟨[⟨.access st₂.S.A.length [st₂.S.P.length] .modify, [st₀.S.A.length + 1]⟩], rfl, fun d hd => ⟨fun u hu' => ?_, fun u hu' => ?_, by cases hd; exact fun h => h.elim id id⟩⟩
    · rw [List.mem_singleton.1 hu']
      refine ⟨e₁, fun q hq l hl => ?_⟩
      rw [List.mem_singleton.1 hq] at hl
      rw [(hu.cell r₂).mem.1 hl, e₂]; decide
    · rw [List.mem_singleton.1 hu']
      have h₁ := hG.auth
      have h₂ := o₂.near.auths
      intro h
      rcases List.mem_cons.1 h with h | h
      · have h : r = st₂.S.A.length := h; omega
      · have h : r = st₀.S.A.length + 1 := List.mem_singleton.1 h; omega
  by_cases hv0 : v = 0
  · -- the region ends normally, then the success is prepared
    refine ⟨false, by subst hv0; rfl, ?_⟩
    obtain ⟨w₅, l₅⟩ := closing (env := _) (pay := _) o₄ u₄
    refine ⟨_, _, rfl, rfl, nofun, _, _, rfl, rfl, w₅, l₅, fun o w st₅ hs₅ => ?_⟩
    obtain ⟨o₅, a₅, -⟩ := o₄.closed hG o₂ a₂ u₄ hs₅
    refine returns hG .success 0 o₅ (fun b y => free₁ (o₅.near.rested a₅.clear hG.rested) b y _) fun h env' st' o' eA eP ed _ _ f => ?_
    exact crosses_ends hG o' (a₅.same eA eP ed) (by unfold outcomeOf; rw [ite_eq_left hv0]; exact f) _ _ _
  · -- the error is prepared in the region of the unit, which its return leaves
    refine ⟨true, congrArg some (decide_eq_true hv0), ?_⟩
    refine returns hG .failure 1 o₄ (fun b y hy ya hh => ?_) fun h env' st' o' eA eP ed es ef f => ?_
    · rcases u₄.get r₂ hy with ⟨-, hy', -⟩ | ⟨-, rfl⟩
      · exact free₁ r₂ b y _ hy' ya hh
      · have hh : st₀.S.P.length + 1 = st₀.S.P.length + 3 := Holder.place.inj hh
        omega
    · have u' : Opened st₂ st' (st₀.S.P.length + 1) := ⟨eP.trans u₄.places, eA.trans u₄.auths, by rw [ed]; exact u₄.live, by rw [ed]; exact u₄.dead, fun d => (es d).trans (u₄.stacks d), ef.trans u₄.frame⟩
      obtain ⟨w₅, l₅⟩ := closing (env := env') (pay := none) o' u'
      refine ⟨_, _, rfl, rfl, nofun, _, _, rfl, rfl, w₅, l₅, fun o w st₅ hs₅ => ?_⟩
      obtain ⟨o₅, a₅, kp₅⟩ := o'.closed hG o₂ a₂ u' hs₅
      exact crosses_ends hG o₅ a₅ (by unfold outcomeOf; rw [ite_eq_right hv0]; exact kp₅ 3 (by decide) _ f) _ _ _

/-- **`crosses` is verified against its contract** (B4.3; B5.6.1), for every state of the caller that the contract accepts, on both machines. -/
theorem crosses_verified {pacts : Nat → Option (Pact Θc Empty)} : Verified { pacts := pacts, rely := fun _ s s' => s' = s } (Ext.empty Θc) m crossing crosses := by
  refine ⟨rfl, crosses_formed, Plan.CallFree.sited (by decide), fun h hh => by cases hh; exact ⟨_, crosses_channeled⟩, fun c v t st had hpre _ hk => ?_⟩
  obtain ⟨r, D, rfl, hv, hr, hstk, hc, hb, hi⟩ := hpre
  have hd := had.result _ rfl
  have hG : Given st c r D := ⟨hr, hstk, hc, (hd.usable hr.kernel).1, hi, by obtain ⟨_, ⟨⟨y, hy, -⟩⟩, -⟩ := hd.auth; exact lt_of_getElem? hy⟩
  exact implements_of_wp (W := ways st r) 30 (fun d hd => by cases hd; rfl) (fun _ => trivial) (fits_code (fitting_fits (S := fun _ => false) (fun _ h => (nomatch h)) _ (by decide)) _ _ _) fun o w st' _ hs => crosses_code hG hv hd hb hs

end

/-! ## The entry -/

section
variable {st₀ st st' : Shared} {ps : List Nat} {T : Nat → Prop} {c f a p r D : Nat} {m' : Mode}

/-- After a call the frame has its authorities again, without the derivatives that it has yielded (S1 §73; B4.5.4). -/
theorem Left.lent {L : List Nat} (hs : Left st c ps T st') (h : Quiet.Lent st.S f a m' p L) (ha : a ∉ ps) : Quiet.Lent st'.S f a m' p (L.filter (· ∉ ps)) := by
  obtain ⟨y, hy, hy'⟩ := h.get
  have hlt := lt_of_getElem? hy
  refine ⟨⟨y, (hs.old a hlt ha).trans hy, hy'⟩, fun j z hz za ho => ?_⟩
  rcases Nat.lt_or_ge j st.S.A.length with hj | hj
  · by_cases hm : j ∈ ps
    · obtain ⟨_, z', -, hz', hza, -⟩ := hs.ceded j hm
      rw [hz] at hz'; cases hz'; rw [za] at hza; cases hza
    · rw [hs.old j hj hm] at hz
      exact List.mem_filter.2 ⟨h.lent j z hz za ho, by simpa using hm⟩
  · have := (hs.news j z hj hz).2; rw [za] at this; cases this

/-- The public check of an O6 that yields one fresh authority (S1 §72). -/
theorem rested_check {o : Nat} (hs : Rested st) (hc : st.S.stk c ≠ []) (ht : (st.S.view c).top = f) {y : Authority} (hy : st.S.A[r]? = some y) (ya : y.active = true) (yh : y.holder = .frame f) (yo : y.origin = some o) (hne : o ≠ r) : EnterCheck st.S c [r] := by
  have hpar : ∀ a ∈ [r], OptP ((st.S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (st.S.view c).top ∧ y.origin ≠ none) False := fun a ha => by
    rw [List.mem_singleton.1 ha, show (st.S.view c).A[r]? = some y from hy]
    exact ⟨ya, by rw [ht]; exact yh, by rw [yo]; nofun⟩
  refine ⟨hc, hpar, (by intro i hi; cases hi), fun a ha => origin_hidden hs.kernel hc ha ?_ ?_, enter_anchored hs.kernel hc hpar⟩
  · rw [List.mem_singleton.1 ha]
    unfold Shielded
    rw [hy]
    intro _
    rw [yo]
    refine ⟨fun h => hne (List.mem_singleton.1 h), ?_⟩
    obtain ⟨z, hz, -, -, hza⟩ := hs.kernel.1.2.1.1.2.1 r y o hy yo
    have hz : st.S.A[o]? = some z := hz
    obtain ⟨g, hg⟩ := hs.held o z hz (hza ya)
    rw [hz]
    show match z.holder with | .frame _ => True | .place q => _
    rw [hg]; trivial
  · rw [List.mem_singleton.1 ha, hy]; exact ⟨ya, by rw [yo]; nofun⟩

/-- What the entry has between two of its operations: its two places, whose leaves contain `u`. -/
structure Between (st : Shared) (u : Nat → Option Nat) : Prop where
  rested : Rested st
  stack : st.S.stk 0 = [1, 0]
  grips : ∀ k < 2, Grip st.S 1 k .modify k
  cells : ∀ k < 2, Cell st.S k
  leaves : ∀ k < 2, Leaf st k (u k)
  mine : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → y.active = true → y.holder = .frame 1
  frames : ∀ g ∈ st.S.frames, g ≤ 1

theorem Between.top {u : Nat → Option Nat} (h : Between st u) : (st.S.view 0).top = 1 ∧ 1 ∈ st.S.frames := ⟨SC.view_top h.stack, SC.mem_frames.2 ⟨0, by rw [h.stack]; exact .head _⟩⟩

/-- **A round of the entry** (B4.4.2, phases 5 and 6; B4.6.1): the O1 of the destination is legal; after it, the call has the precondition of the contract; and after the call, the entry has what it had, with the code of the outcome in the destination. -/
theorem round {u : Nat → Option Nat} (h : Between st u) {D v : Nat} (hD : D < 2) (hu : u D = none) (hv : v < 100) : Legal 0 (.derive D D .modify : Demand Θc) st ∧ ∀ o w st₁, Succ 0 (.derive D D .modify : Demand Θc) st o w st₁ →
    w = (.normal, some (.desig st.S.A.length D)) ∧ Admits (Θ := Θc) crosses.sig 0 (given st.S.A.length D v) st₁ ∧ crossing.pre v 0 (given st.S.A.length D v) st₁ ∧
      ∀ i hs st₂, crossing.post v 0 (given st.S.A.length D v) st₁ i hs st₂ → Between st₂ fun k => if k = D then some (bare1.code (outcomeOf v)) else u k := by
  obtain ⟨ht, hf⟩ := h.top
  refine ⟨derive_legal h.rested.toTidy ht hf (h.cells D hD) (h.grips D hD) (by decide), fun o w st₁ hs => ?_⟩
  have hk := Quiet.succ_kernel (wΘ_dd _) h.rested.kernel hs
  have hstk : ∀ d, st₁.S.stk d = st.S.stk d := succ_stk h.rested.kernel hs
  obtain ⟨rfl, hg⟩ := Quiet.grip_derive h.rested.kernel hs (h.cells D hD) ht
  have hA := Quiet.record_derive hs (h.cells D hD) ht
  have hlend := fun k (hk : k < 2) => Quiet.lent_derive hs (h.grips k hk).lent
  have hs' := hs
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have hroot : (effect 0 (.derive D D .modify : Demand Θc) o st).S.A[st.S.A.length]? = some ⟨.modify, some D, [D], .frame 1, true⟩ := by rw [hA]; simp
  have hlt : D < st.S.A.length := by obtain ⟨y, hy, -⟩ := (h.grips D hD).get; exact lt_of_getElem? hy
  have hnone : ∀ (j : Nat) (z : Authority), (effect 0 (.derive D D .modify : Demand Θc) o st).S.A[j]? = some z → z.origin ≠ some st.S.A.length := fun j z hz ho => by
    rw [hA] at hz
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hz
      have : st.S.A.length < j := h.rested.kernel.1.1.2.origins j z _ hz ho
      omega
    · rw [List.getElem?_append_right hj] at hz
      rw [List.mem_singleton.1 (List.mem_of_getElem? hz)] at ho
      have : D = st.S.A.length := Option.some.inj ho; omega
  have hr : Rested (effect 0 (.derive D D .modify : Demand Θc) o st) := by
    refine ⟨⟨hk, h.rested.lib, h.rested.deps, h.rested.pins⟩, fun j y hy ya => ?_, h.rested.owned, fun j y q hy hq => ?_⟩ <;> rw [hA] at hy <;> rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hy; exact h.rested.held j y hy ya
    · rw [List.getElem?_append_right hj] at hy; rw [List.mem_singleton.1 (List.mem_of_getElem? hy)]; exact ⟨1, rfl⟩
    · rw [List.getElem?_append_left hj] at hy; exact h.rested.bound j y q hy hq
    · rw [List.getElem?_append_right hj] at hy; rw [List.mem_singleton.1 (List.mem_of_getElem? hy)] at hq; cases hq
  have hne : (effect 0 (.derive D D .modify : Demand Θc) o st).S.stk 0 ≠ [] := by rw [hstk, h.stack]; nofun
  have ht₁ : ((effect 0 (.derive D D .modify : Demand Θc) o st).S.view 0).top = 1 := SC.view_top (by rw [hstk]; exact h.stack)
  have hc : ∀ k < 2, Cell (effect 0 (.derive D D .modify : Demand Θc) o st).S k := h.cells
  have hb : (effect 0 (.derive D D .modify : Demand Θc) o st).S.I D ≠ .init := by have := h.leaves D hD; rw [hu] at this; exact this
  have hdest : Destined (effect 0 (.derive D D .modify : Demand Θc) o st).S st.S.A.length 1 D := ⟨⟨[D], ⟨⟨_, hroot, rfl, nofun, rfl, rfl, rfl⟩⟩, fun l => by rw [(hc D hD).mem]; simp⟩, hnone, (hc D hD).lt⟩
  refine ⟨rfl, ⟨⟨.refl _, fun x hx => by rw [List.mem_singleton.1 hx]; rfl, rfl, rfl⟩, fun b hb' => ?_, fun d hd => by cases hd; rw [ht₁]; exact hdest, rested_check hr hne ht₁ hroot rfl rfl rfl (Nat.ne_of_lt hlt), fun s hp => encap_of_no_entry hr.lib hp⟩,
    ⟨_, _, rfl, hv, hr, hne, hc D hD, hb, fun p hp j z hz _ => by rw [List.mem_singleton.1 hp]; exact hnone j z hz⟩, fun i hs₂ st₂ hpost => ?_⟩
  · rw [List.mem_singleton.1 (show b ∈ [(⟨st.S.A.length, D, .modify, some leaf⟩ : ReborrowBinding)] from hb')]
    exact ⟨by rw [ht₁]; exact hdest.auth, (hc D hD).lt, fun s hs => by cases hs; exact shaped_leaf (hc D hD).leaf (hc D hD).lt⟩
  · obtain ⟨-, hpost⟩ := hpost
    obtain ⟨hl, hlf⟩ := hpost _ rfl
    have husable : ∀ k < 2, (effect 0 (.derive D D .modify : Demand Θc) o st).S.flat.Usable k := fun k hk' => by
      obtain ⟨y, hy, hy'⟩ := (hlend k hk').1.get
      exact Decidable.byContradiction fun hn => hk.1.2.1.2.2 k y hy hy'.1 k hn k ((hc k hk').mem.2 rfl) hy'.2.2.2
    refine ⟨hl.rested, (hl.stack 0).trans ((hstk 0).trans h.stack), fun k hk' => ?_, fun k hk' => (hc k hk').grown hl.grown, fun k hk' => ?_, fun j y hy ya => ?_, fun g hg' => h.frames g ?_⟩
    · have hka : k ∉ [st.S.A.length] := fun hm => by
        obtain ⟨y, hy, -⟩ := (h.grips k hk').get
        have := lt_of_getElem? hy; rw [List.mem_singleton.1 hm] at this; exact Nat.lt_irrefl _ this
      have := hl.lent (hlend k hk').1 hka
      simp at this
      exact this.grip
    · by_cases hkD : k = D
      · subst hkD; rw [ite_eq_left rfl]; exact hlf
      · rw [ite_eq_right hkD]
        obtain ⟨g₁, g₂⟩ := hl.cells k (hc k hk').lt (hc k hk').leaf (husable k hk') hkD
        have := h.leaves k hk'
        cases hx : u k with
        | none => rw [hx] at this; exact fun e => this (g₁ ▸ e)
        | some x => rw [hx] at this; exact ⟨g₁.trans this.1, g₂.trans this.2⟩
    · rcases Nat.lt_or_ge j (effect 0 (.derive D D .modify : Demand Θc) o st).S.A.length with hj | hj
      · by_cases hm : j ∈ [st.S.A.length]
        · obtain ⟨_, y', -, hy', hya, -⟩ := hl.ceded j hm
          rw [hy] at hy'; cases hy'; rw [ya] at hya; cases hya
        · rw [hl.old j hj hm, hA] at hy
          rcases Nat.lt_or_ge j st.S.A.length with hj' | hj'
          · rw [List.getElem?_append_left hj'] at hy; exact h.mine j y hy ya
          · rw [List.getElem?_append_right hj'] at hy; rw [List.mem_singleton.1 (List.mem_of_getElem? hy)]
      · have := (hl.news j y hj hy).2; rw [ya] at this; cases this
    · obtain ⟨d, hd⟩ := SC.mem_frames.1 hg'
      exact SC.mem_frames.2 ⟨d, by rw [← hstk, ← hl.stack]; exact hd⟩

/-- The entry reads one of its places. -/
theorem Between.reads {u : Nat → Option Nat} (h : Between st u) {k v : Nat} (hk : k < 2) (hu : u k = some v) (hv : v < 100) : Legal 0 (.readV k k : Demand Θc) st ∧ ∀ o w st', Succ 0 (.readV k k : Demand Θc) st o w st' → Adm m (.readV k k : Demand Θc) st o →
    w = (.normal, some (.data [v])) ∧ st' = st := by
  have hl := h.leaves k hk
  rw [hu] at hl
  obtain ⟨ht, hf⟩ := h.top
  refine ⟨read_legal h.rested.toTidy ht hf (h.cells k hk) (h.grips k hk) hl.1 (by rw [hl.2]; exact hv), fun o w st' hs ho => ⟨read_value (h.cells k hk) hl.2 ho hs, ?_⟩⟩
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  rfl

/-- The O7 of the entry is legal (B1.6). -/
theorem Between.ends {u : Nat → Option Nat} (h : Between st u) : Legal 0 (.bootExit : Demand Θc) st := by
  have hx : Legal 0 (.exit : Demand Θc) st := exit_legal (rest := []) h.rested.kernel h.rested.lib h.stack (last_of_greatest h.frames)
    (fun j z g hz za _ hg hne => by rw [h.mine j z hz za] at hg; exact absurd (Holder.frame.inj hg).symm hne) (fun q _ _ l _ => ⟨h.rested.pin l, id⟩) fun q _ _ => trivial
  exact ⟨hx.1, encap_of_no_entry h.rested.lib hx.1, fun q _ _ => trivial⟩

/-- `crosses(v)` with the destination `D`. -/
def crossed (v D x : Nat) : Site Θc Empty := { fn := 41, site := D, args := [{ param := 0, opd := datum v, held := 50, taken := 51 }], dest := some ⟨.var D, x⟩ }

/-- The entry has two places; it calls `crosses` with 1 then with 0, and reads each result. -/
def twice : Program Θc Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := fun n => if n < 2 then some (.desig n n) else none
  entry := .seq ((crossed 1 0 20).plan crosses.sig) (.seq (once (.readV (.var 0)) (some 21)) (.seq ((crossed 0 1 22).plan crosses.sig) (once (.readV (.var 1)) (some 23))))
  funs := [crosses]

theorem twice_resolves : twice.resolve 41 = some crosses := resolves (P := twice) (F := crosses) rfl crosses_formed

theorem twice_sited : twice.Sited := by
  have h : twice.sigs 41 = some crosses.sig := congrArg (Option.map Func.sig) twice_resolves
  exact ⟨.seq (.site h (by decide) (by decide) (silent_sited rfl)) (.seq (.op .skip .skip) (.seq (.site h (by decide) (by decide) (silent_sited rfl)) (.op .skip .skip))), fun g hg => by rw [List.mem_singleton.1 hg]; exact Plan.CallFree.sited (by decide)⟩

theorem twice_grounded : twice.Grounded := by
  have hle : (upTo 2 2).Le twice.scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨fun g hg => by rw [List.mem_singleton.1 hg]; decide, Plan.Inside.mono hle (show twice.entry.Inside (upTo 2 2) .none by decide), fun y v hv => ?_⟩
  have hv : (if y < 2 then some (LVal.desig y y) else none) = some v := hv
  split at hv
  · rename_i hy; cases hv; exact LVal.Inside.mono hle ⟨hy, hy⟩
  · cases hv

/-- The table: the contract of `crosses`. -/
def table (f : Nat) : Option (Pact Θc Empty) := if f = 41 then some crossing else none

/-- The entry owes no result. -/
def noResult : Watching Θc := ⟨none, fun _ => [], fun _ => []⟩

/-- **An automatic unit crossed by an error, in a function called twice** (B1.7; B2.1.4–5; B4.3; B5.6.1): the program is accepted, on both machines, against the general contract of `crosses`. The first call returns an error from the region of its unit; the second one starts from
the state that it has left, with one ended unit more, and returns a success. -/
theorem twice_accepted (m : Mach) : SafeAccepted (dom table noResult) (Ext.empty Θc) m twice := by
  have ok : ∀ {k : Ask Θc Empty} {Rs : Routes} {pt : Point}, noResult.ok 0 k Rs pt := fun _ h => nomatch h
  refine accepted_by (n := 30) nofun (init_of rfl fun _ => rfl) twice_sited (fun f K hK => ?_) nofun (fitting_fits (S := fun f => decide (f = 41)) (fun f h => by cases of_decide_eq_true h; rfl) _ (by decide)) ?_
  · unfold table at hK
    split at hK
    · rename_i hf; subst hf; cases hK; exact ⟨crosses, twice_resolves, crosses_verified⟩
    · cases hK
  · refine ⟨legal_of_check rfl (by decide +kernel), fun o w st hs => ?_⟩
    have h₀ : Between st fun _ => none := by
      have hk : KInvCA st.S := Quiet.succ_kernel (wΘ_dd _) (init_contentInv (init_of (P := twice) rfl fun _ => rfl)).1.kernel hs
      cases (show o = .none from hs.1)
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      have hA : (effect 0 (.bootEnter twice.params twice.locals : Demand Θc) .none twice.initShared).S.A = [⟨.modify, none, [0], .frame 1, true⟩, ⟨.modify, none, [1], .frame 1, true⟩] := by decide
      have hP : (effect 0 (.bootEnter twice.params twice.locals : Demand Θc) .none twice.initShared).S.P = [⟨none, .frame 1, 0⟩, ⟨none, .frame 1, 0⟩] := by decide
      have hc : ∀ k < 2, Cell (effect 0 (.bootEnter twice.params twice.locals : Demand Θc) .none twice.initShared).S k := by unfold Cell region; rw [hP]; decide
      refine ⟨⟨⟨hk, rfl, fun q => ?_, rfl⟩, fun j y hy _ => ?_, fun q pl hq _ => ?_, fun j y q hy hq => ?_⟩, by decide, fun k hk' => ⟨?_, fun j z hz _ => ?_⟩, hc, fun k hk' => ?_, fun j y hy _ => ?_, fun g hg => ?_⟩
      · show (if 0 ≤ q then ([] : List Nat) else twice.initShared.S.D q) = []; exact ite_eq_left (Nat.zero_le q)
      · rw [hA] at hy; have := List.mem_of_getElem? hy; simp at this; rcases this with rfl | rfl <;> exact ⟨1, rfl⟩
      · rw [hP] at hq; have := List.mem_of_getElem? hq; simp at this; rw [this]; exact ⟨1, rfl⟩
      · rw [hA] at hy; have := List.mem_of_getElem? hy; simp at this; rcases this with rfl | rfl <;> cases hq
      · rw [hA]; match k, hk' with
          | 0, _ => exact ⟨_, rfl, rfl, rfl, rfl, .head _⟩
          | 1, _ => exact ⟨_, rfl, rfl, rfl, rfl, .head _⟩
      · rw [hA] at hz; have := List.mem_of_getElem? hz; simp at this; rcases this with rfl | rfl <;> exact nofun
      · match k, hk' with
          | 0, _ => exact (show (effect 0 (.bootEnter twice.params twice.locals : Demand Θc) .none twice.initShared).S.I 0 ≠ .init by decide)
          | 1, _ => exact (show (effect 0 (.bootEnter twice.params twice.locals : Demand Θc) .none twice.initShared).S.I 1 ≠ .init by decide)
      · rw [hA] at hy; have := List.mem_of_getElem? hy; simp at this; rcases this with rfl | rfl <;> rfl
      · have : (effect 0 (.bootEnter twice.params twice.locals : Demand Θc) .none twice.initShared).S.frames = [1, 0] := by decide
        rw [this] at hg; simp at hg; omega
    obtain ⟨l₁, k₁⟩ := round h₀ (D := 0) (v := 1) (by decide) rfl (by decide)
    refine ⟨_, rfl, l₁, ok, fun o w st₁ _ hs₁ => ⟨trivial, ?_⟩⟩
    obtain ⟨rfl, a₁, p₁, f₁⟩ := k₁ o w st₁ hs₁
    refine ⟨crossing, _, ⟨_, rfl, rfl⟩, rfl, a₁, fun _ => ok, (show crossing.Param from (1 : Nat)), p₁, fun _ => id, fun i h st₂ _ hpost _ _ => ?_⟩
    have b₁ := f₁ i h st₂ hpost
    obtain ⟨l₂, k₂⟩ := b₁.reads (m := m) (k := 0) (v := 2) (by decide) rfl (by decide)
    refine ⟨_, rfl, l₂, ok, fun o w st₃ ho₃ hs₃ => ⟨trivial, ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := k₂ o w st₃ hs₃ ho₃
    obtain ⟨l₃, k₃⟩ := round b₁ (D := 1) (v := 0) (by decide) rfl (by decide)
    refine ⟨_, rfl, l₃, ok, fun o w st₄ _ hs₄ => ⟨trivial, ?_⟩⟩
    obtain ⟨rfl, a₄, p₄, f₄⟩ := k₃ o w st₄ hs₄
    refine ⟨crossing, _, ⟨_, rfl, rfl⟩, rfl, a₄, fun _ => ok, (show crossing.Param from (0 : Nat)), p₄, fun _ => id, fun i h st₅ _ hpost _ _ => ?_⟩
    have b₂ := f₄ i h st₅ hpost
    obtain ⟨l₅, k₅⟩ := b₂.reads (m := m) (k := 1) (v := 7) (by decide) rfl (by decide)
    refine ⟨_, rfl, l₅, ok, fun o w st₆ ho₆ hs₆ => ⟨trivial, ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := k₅ o w st₆ hs₆ ho₆
    exact b₂.ends

/-- Its execution, on both machines: the first call prepares the error in the place 5 while its unit 6 is live, then the O13 follows, then the delivery to the place 0; the second one ends its unit 11 at the normal end of the region, then prepares the success. -/
theorem twice_runs (m : Mach) : Paths.Walked twice m [.enter [] 2, .derive 0 0 .modify, .enter [2] 4, .write 3 2 [0], .write 5 4 [1], .open 1, .read 5 4, .write 6 5 [2], .free 6, .move 6 5 2 0, .exit, .read 0 0, .derive 1 1 .modify, .enter [8] 4, .write 9 7 [0],
      .write 11 9 [0], .open 1, .read 11 9, .free 11, .write 12 10 [7], .move 12 10 8 1, .exit, .read 1 1, .exit]
    fun σ => Paths.standing σ = some (.completed, [0], 0) ∧ Paths.seenAt σ 21 = some (.data [2]) ∧ Paths.seenAt σ 23 = some (.data [7]) := by
  refine Paths.walked 93 [] ?_
  decide +kernel

end

end Ern.Corpus.ControlFlow.Crossed
