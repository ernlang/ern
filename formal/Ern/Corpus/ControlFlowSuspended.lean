import Ern.Corpus.ControlFlowManned

/-!
# Control flow corpus: a call beside other contexts (test module)

The O6 and the O7 of a direct call of a context that has created others, on patterns: the pattern of the callee contains what its caller holds and owns, as what the current frame suspends (`Pat.nest`).

* `Pat.calls`, `Among.called`: the pattern of the caller seen from the callee, after the O6 (S1 §72; B4.4.2);
* `Among.called_aside`: this O6 touches the own things of the context only (B7.1);
* `Pat.returns₁`, `Among.returned`: the pattern that the caller has again after the O7 (S1 §73; B4.6.1, step 5);
* `Among.leaves_call`: this O7 is legal, and touches the own things of the context only.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {p q : Pat} {α π κ : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal} {ys : List Nat} {sh : UnitShape}

/-- What an O6 changes (S1 §72): the yielded authorities change holder, the private frame is there, and nothing else. -/
structure Stepped (S S' : SC) (c : Nat) (ps : List Nat) (sh : UnitShape) : Prop where
  old : ∀ b < S.A.length, S'.A[b]? = (S.A[b]?).map fun y => if b ∈ ps then { y with holder := .frame S.nF } else y
  new : ∀ (b : Nat) (y : Authority), S.A.length ≤ b → S'.A[b]? = some y → y.origin = none ∧ y.holder = .frame S.nF
  places : S'.P = grafts S.P (.frame S.nF) sh
  init : ∀ l, S'.I l = if S.P.length ≤ l then .uninit else S.I l
  deps : ∀ l, S'.D l = if S.P.length ≤ l then [] else S.D l
  dead : ∀ l, S'.dead l = if S.P.length ≤ l then false else S.dead l
  pins : S'.pins = S.pins
  stk : ∀ b, S'.stk b = if b = c then S.nF :: S.stk c else S.stk b
  life : ∀ b, lifeOf S' b = lifeOf S b
  len : S'.C.length = S.C.length

theorem enter_steps {ps : List Nat} (hs : Succ c (.enter ps sh : Demand Θf) st o w st') : Stepped st.S st'.S c ps sh := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = enterEffC st.S c ps (sh.at st.S.P.length) := hS
  have hpre : EnterPreC st.S c ps (sh.at st.S.P.length) := hpre
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := enter_grafts st.S c ps sh
  have hAl : (entry st.S c ps).A.length = st.S.A.length := by show (mapI _ 0 st.S.A ++ []).length = _; simp [length_mapI]
  have hC : ∀ {l}, l < st.S.P.length → (entry st.S c ps).I l = st.S.I l ∧ (entry st.S c ps).D l = st.S.D l ∧ (entry st.S c ps).dead l = st.S.dead l := fun {l} hl =>
    ⟨ite_eq_right (show ¬ st.S.P.length ≤ l by omega), ite_eq_right (show ¬ st.S.P.length ≤ l by omega), ite_eq_right (show ¬ st.S.P.length ≤ l by omega)⟩
  refine ⟨fun b hb => ?_, fun b y hb hy => ?_, by rw [hS, h₁, h₂], fun l => ?_, fun l => ?_, fun l => ?_, by rw [hS]; rfl, fun b => by rw [hS]; exact PreservationAux.enter_stk hpre.callerLive b, fun b => ?_, ?_⟩
  · rw [hS, h₃, List.getElem?_append_left (by rw [hAl]; exact hb)]; exact entered_get hb
  · rw [hS, h₃] at hy
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [List.getElem?_append_right (by rw [hAl]; exact hb), List.getElem?_map] at hy
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨rfl, rfl⟩
  · rw [hS, h₄, h₂]; split
    · rfl
    · rename_i h; exact (hC (Nat.not_le.1 h)).1
  · rw [hS, h₅, h₂]; split
    · rfl
    · rename_i h; exact (hC (Nat.not_le.1 h)).2.1
  · rw [hS, h₆, h₂]; split
    · rfl
    · rename_i h; exact (hC (Nat.not_le.1 h)).2.2
  · rw [hS]; unfold lifeOf
    show ((st.S.C.modify c _)[b]?).map _ = _
    rw [List.getElem?_modify]
    cases st.S.C[b]? with
    | none => rfl
    | some x => by_cases e : c = b <;> simp [e]
  · rw [hS]; exact List.length_modify ..

/-- What the caller says of the authority `o` that its frame holds, for the callee: the root that stays in the suspended frame. -/
def Pat.remits (p q : Pat) (ys : List Nat) (o : Nat) : Prop := o ∉ ys ∧ ∃ y ∈ p.A[o]?, (y.active = true ∧ y.origin = none ∧ y.holder = .frame 1) ∧ ∃ y' ∈ q.A[o]?, y'.mode = y.mode ∧ y'.footprint = y.footprint

instance (p q : Pat) (ys : List Nat) (o : Nat) : Decidable (p.remits q ys o) := by unfold Pat.remits; infer_instance

/-- An active authority of the current frame is one that it keeps as a root, or is yielded; and what another context holds is not yielded. -/
def Pat.parts (q : Pat) (ys : List Nat) (i : Nat) (y : Authority) : Prop := (y.holder = .frame 1 → i < q.ext ∨ i ∈ ys) ∧ ((∃ t ∈ y.origin, t < q.ext) → q.ext ≤ i)

instance (q : Pat) (ys : List Nat) (i : Nat) (y : Authority) : Decidable (q.parts ys i y) := by unfold Pat.parts; infer_instance

/-- **The pattern `q` is what the callee sees of the caller, whose pattern is `p`, with the authorities `ys`** (S1 §72; B4.4.2): the same roles, where the current frame of `p` is the suspended one of `q`. -/
def Pat.calls (p q : Pat) (ys : List Nat) : Prop := (p.ext = 0 ∧ p.solo = false ∧ q.solo = false ∧ q.nest = true ∧ q.A.length = p.A.length ∧ q.P.length = p.P.length) ∧ p.cedes q ys (List.range p.A.length) (List.range p.P.length) ∧ q.neat ∧
  (∀ k < p.P.length, OptP (p.P[k]?) (fun y => y.owner = .frame 1 ∧ OptP (q.P[k]?) (fun z => y.parent = z.parent) False) False) ∧ (∀ o < q.ext, p.remits q ys o) ∧ (∀ i < p.A.length, ∀ y ∈ p.A[i]?, y.active = true → q.parts ys i y) ∧ ∀ i ∈ ys, p.holds i

set_option synthInstance.maxSize 1000 in
instance (p q : Pat) (ys : List Nat) : Decidable (p.calls q ys) := by unfold Pat.calls; infer_instance

theorem range_at {n i : Nat} (h : i < n) : (List.range n).getD i 0 = i := by rw [List.getD_eq_getElem?_getD, List.getElem?_range h]; rfl

/-- **After the O6 of a direct call, the callee sees the pattern of its caller as what it suspends** (S1 §72; B4.4.2; B4.5.1), beside the other contexts. -/
theorem Among.called (h : Among p α π κ st c) (hp : p.calls q ys) (hu : Upward sh) (hmono : ∀ i j, i < j → j < p.A.length → α i < α j) (hκ : ∀ (i : Nat) (y : Authority) (n : Nat), p.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n ≠ c) (hs : Succ c (.enter (ys.map α) sh : Demand Θf) st o w st') :
    Among (q.extend (.frame 1) sh) (onto α p.A.length st.S.A.length) (onto π p.P.length st.S.P.length) κ st' c ∧ st'.V = st.V := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hced, hn, hown, hrem, hpar, hys⟩ := hp
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  have F := enter_steps hs
  obtain ⟨B, hB⟩ := running_stack hk h.here.live
  have hq : Fit q α π (entry st.S c (ys.map α)) c := (h.here.cede hced).congr (fun i hi => (congrArg α (range_at (h₅ ▸ hi))).symm) (fun k hk => (congrArg π (range_at (h₆ ▸ hk))).symm)
  obtain ⟨hH, hV, hstk⟩ := Here.entered hs hq hn hu hk h.here.lib h.here.stored (fun e => by rw [h₃] at e; cases e) ⟨h.here.pinned.1, fun e => by rw [h₃] at e; cases e⟩ h.here.known
  rw [h₅, h₆] at hH
  have hfl : (st.S.view c).top < st.S.nF := hk.1.1.1.bound _ h.here.live
  have htop' : (st'.S.view c).top = st.S.nF := SC.view_top hstk
  have hcq : ∀ (k : Nat) (hk₀ : k < p.P.length), (p.P[k]).owner = .frame 1 ∧ (p.P[k]).parent = (q.P[k]'(h₆ ▸ hk₀)).parent := fun k hk₀ => by
    have ho := hown k hk₀
    rw [List.getElem?_eq_getElem hk₀] at ho
    obtain ⟨o₁, o₂⟩ := ho
    rw [List.getElem?_eq_getElem (h₆ ▸ hk₀)] at o₂
    exact ⟨o₁, o₂⟩
  -- the places of the caller are those of its frame
  have own : ∀ k < p.P.length, ∃ z, st.S.P[π k]? = some z ∧ z.owner = .frame (st.S.view c).top ∧ z.parent = (parentOf p.P k).map π := fun k hk₀ => by
    have ho := (hcq k hk₀).1
    obtain ⟨z, hz, hst, hi, -⟩ := hf.spot k _ (List.getElem?_eq_getElem hk₀)
    rw [show (p.P[k]).owner = .frame 1 from ho] at hi
    refine ⟨z, hz, hi, ?_⟩
    rw [show parentOf p.P k = (p.P[k]).parent by unfold parentOf; rw [List.getElem?_eq_getElem hk₀]; rfl]
    exact hst.resolve_right fun ⟨_, ⟨_, n, h₁, h₂⟩, _⟩ => by rw [show (p.P[k]).owner = .frame 1 from ho] at h₁; cases h₁; exact h₂ rfl
  have hold : ∀ {r}, r < st.S.P.length → st'.S.P[r]? = st.S.P[r]? := fun hr => by rw [F.places]; exact grafts_old hr
  have lent : ∀ o < q.ext, p.Inner o ∧ ¬ p.Lent o ∧ ∃ y, p.A[o]? = some y ∧ (y.active = true ∧ y.origin = none ∧ y.holder = .frame 1) ∧ ∃ y', q.A[o]? = some y' ∧ y'.mode = y.mode ∧ y'.footprint = y.footprint := fun o ho => by
    obtain ⟨-, y, hy, hy₁, y', hy', e₁, e₂⟩ := hrem o ho
    refine ⟨⟨by rw [h₁]; exact Nat.zero_le _, lt_of_getElem? hy⟩, fun ⟨_, hl⟩ => ?_, y, hy, hy₁, y', hy', e₁, e₂⟩
    rw [show p.A[o]? = some y from hy] at hl
    obtain ⟨-, n, hn, hne⟩ := hl
    rw [hy₁.2.2] at hn; cases hn; exact hne rfl
  have onA : ∀ {i}, i < p.A.length → onto α p.A.length st.S.A.length i = α i := fun h => onto_old h
  have onP : ∀ {k}, k < p.P.length → onto π p.P.length st.S.P.length k = π k := fun h => onto_old h
  have lA : (q.extend (.frame 1) sh).A.length = p.A.length + (tops sh).length := by simp [Pat.extend, h₅]
  have lP : (q.extend (.frame 1) sh).P.length = p.P.length + sh.length := by rw [← h₆]; exact grafts_len
  have oldA : ∀ {i}, i < p.A.length → (q.extend (.frame 1) sh).A[i]? = q.A[i]? := fun h => List.getElem?_append_left (h₅ ▸ h)
  have innerq : ∀ {i}, q.ext ≤ i → i < p.A.length → (q.extend (.frame 1) sh).Inner i := fun h₁ h₂ => ⟨h₁, by rw [lA]; omega⟩
  -- what the state before had, for an active authority after
  have back : ∀ {b : Nat} {y : Authority}, st'.S.A[b]? = some y → y.active = true → (∃ y₀ : Authority, st.S.A[b]? = some y₀ ∧ y₀.active = true ∧ y₀.origin = y.origin ∧ (b ∉ ys.map α ∧ y.holder = y₀.holder ∨ y.holder = .frame st.S.nF)) ∨ y.origin = none ∧ y.holder = .frame st.S.nF := fun {b y} hy ya => by
    rcases Nat.lt_or_ge b st.S.A.length with hb | hb
    · rw [F.old b hb] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
      refine .inl ⟨y₀, hy₀, ?_⟩
      by_cases hm : b ∈ ys.map α
      · rw [ite_eq_left hm] at ya ⊢; exact ⟨ya, rfl, .inr rfl⟩
      · rw [ite_eq_right hm] at ya ⊢; exact ⟨ya, rfl, .inl ⟨hm, rfl⟩⟩
    · exact .inr (F.new b y hb hy)
  refine ⟨⟨hH, fun i y n hi hy ya hh => ?_, fun k hk₀ hne => ?_, fun o ho i hi => ?_, fun r hr hu' => ?_, fun _ => ?_⟩, hV⟩
  · -- a role that another context holds
    have hil : i < p.A.length := Nat.lt_of_not_le fun hge => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [show (q.extend (.frame 1) sh).A[p.A.length + j]? = _ from List.getElem?_append_right (by rw [h₅]; exact hge), List.getElem?_map] at hy
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hy
      rw [← e] at hh
      have := Holder.frame.inj (show Holder.frame 1 = .frame (n + 2) from hh); omega
    rw [oldA hil] at hy
    obtain ⟨z, hz⟩ : ∃ z, p.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hil⟩
    have hrow := (hced.2.2.2.1.2.1 i (h₅ ▸ hil) hi).2 y hy z (by rw [range_at hil]; exact hz)
    obtain ⟨m₁, -, -, -, -, -, m₇⟩ := hrow
    rw [hh, range_at hil] at m₇
    obtain ⟨-, e, hiy⟩ := (m₇ ya).resolve_left fun h => by have := h.1; omega
    obtain ⟨f, hf₁, zS, hzS, hzf⟩ := h.yielded i z n (by rw [h₁]; exact Nat.zero_le _) hz (m₁.trans ya) e
    have hni : α i ∉ ys.map α := fun hm => by
      obtain ⟨i', hi', e⟩ := List.mem_map.1 hm
      exact hiy (hf.injA i' (hys i' hi').1.2 i hil e ▸ hi')
    refine ⟨f, by rw [F.stk, ite_eq_right (hκ i z n hz (m₁.trans ya) e)]; exact hf₁, zS, ?_, hzf⟩
    rw [onA hil, F.old _ (lt_of_getElem? hzS), hzS]; exact congrArg some (ite_eq_right hni)
  · have hkl : k < p.P.length := Nat.lt_of_not_le fun hge => hne (by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hj : j < sh.length := by rw [lP] at hk₀; omega
      refine pframe_iff.2 (.frame (pl := ⟨(sh[j]).1.map (q.P.length + ·), .frame 1, (sh[j]).2⟩) ?_ rfl)
      show (grafts q.P (.frame 1) sh)[_]? = _
      rw [← h₆, grafts_new, List.getElem?_eq_getElem hj]; rfl)
    obtain ⟨z, hz, hzo, -⟩ := own k hkl
    exact ⟨z, _, by rw [onP hkl, hold (hf.lenP k hkl)]; exact hz, hzo⟩
  · have ho : o < q.ext := ho
    have hol := (lent o ho).1.2
    rw [onA hol]
    rcases old_or_new p.A.length i with hil | ⟨j, rfl⟩
    · rw [onA hil]; exact hmono o i (Nat.lt_of_lt_of_le ho hi.1) hil
    · rw [onto_new]; exact Nat.lt_of_lt_of_le (hf.lenA o hol) (Nat.le_add_right ..)
  · rw [F.deps]; split
    · rfl
    · rename_i hlt
      have hlt := Nat.not_le.1 hlt
      refine h.clean r hlt fun hu₀ => hu' ?_
      exact grown_usable (fun q hq => hold hq) (fun q hq => by rw [F.dead, ite_eq_right (Nat.not_le.2 hq)]) (fun f hf₀ => by
        obtain ⟨d, hd⟩ := SC.mem_frames.1 hf₀
        refine SC.mem_frames.2 ⟨d, ?_⟩
        rw [F.stk]; split
        · rename_i e; subst e; exact .tail _ hd
        · exact hd) hu₀
  · refine ⟨(st.S.view c).top, B, by rw [htop', hstk, hB], fun k hk₀ hne => ?_, fun o ho => ?_, ⟨fun b y hy ya hh => ?_, fun b y hy ya o ho hyo => ?_, fun r z hz hzo => ?_, fun r _ o ho hx => ?_⟩⟩
    · have hkl : k < p.P.length := Nat.lt_of_not_le fun hge => hne (by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
        have hj : j < sh.length := by rw [lP] at hk₀; omega
        refine pframe_iff.2 (.frame (pl := ⟨(sh[j]).1.map (q.P.length + ·), .frame 1, (sh[j]).2⟩) ?_ rfl)
        show (grafts q.P (.frame 1) sh)[_]? = _
        rw [← h₆, grafts_new, List.getElem?_eq_getElem hj]; rfl)
      obtain ⟨z, hz, hzo, hzp⟩ := own k hkl
      refine ⟨z, by rw [onP hkl, hold (hf.lenP k hkl)]; exact hz, hzo, ?_⟩
      have hqp : parentOf (q.extend (.frame 1) sh).P k = parentOf p.P k := by
        rw [show parentOf (q.extend (.frame 1) sh).P k = parentOf q.P k from grafts_parent_old (h₆ ▸ hkl)]
        have e₁ : parentOf q.P k = (q.P[k]'(h₆ ▸ hkl)).parent := by unfold parentOf; rw [List.getElem?_eq_getElem (h₆ ▸ hkl)]; rfl
        have e₂ : parentOf p.P k = (p.P[k]).parent := by unfold parentOf; rw [List.getElem?_eq_getElem hkl]; rfl
        rw [e₁, e₂]
        exact (hcq k hkl).2.symm
      rw [hqp, hzp]
      cases hpp : parentOf p.P k with
      | none => rfl
      | some t => exact congrArg some (onP (Nat.lt_trans (hf.down.2 k t hpp) hkl)).symm
    · have ho : o < q.ext := ho
      obtain ⟨hio, -, y, hy, ⟨ya, yo, yh⟩, y', hy', e₁, e₂⟩ := lent o ho
      obtain ⟨z, hz, hza, hr⟩ := hf.row o y hio.1 hy
      obtain ⟨k₁, k₂, -, k₄, -, k₆⟩ := hr ya
      rw [yh] at k₄; rw [yo] at k₂
      have hno : α o ∉ ys.map α := fun hm => by
        obtain ⟨i', hi', e⟩ := List.mem_map.1 hm
        exact (hrem o ho).1 (hf.injA i' (hys i' hi').1.2 o hio.2 e ▸ hi')
      refine ⟨z, by rw [onA hio.2, F.old _ (lt_of_getElem? hz), hz]; exact congrArg some (ite_eq_right hno), ⟨hza.trans ya, k₄, k₂⟩, fun y₂ hy₂ => ?_⟩
      rw [oldA hio.2] at hy₂
      cases hy'.symm.trans hy₂
      refine ⟨k₁.trans e₁.symm, fun l => (k₆ l).trans ?_⟩
      rw [e₂]
      exact ⟨fun ⟨k, a₁, a₂, a₃⟩ => ⟨k, a₁, by rw [lP]; omega, by rw [onP a₂]; exact a₃⟩, fun ⟨k, a₁, a₂, a₃⟩ => by
        have hkl : k < p.P.length := by
          have := hn.2.2.2 y' (List.mem_of_getElem? hy') k (by rw [e₂]; exact a₁)
          rwa [h₆] at this
        exact ⟨k, a₁, hkl, by rw [← onP hkl]; exact a₃⟩⟩
    · have hno : y.holder ≠ .frame st.S.nF := fun e => by rw [hh] at e; have := Holder.frame.inj e; omega
      rcases back hy ya with ⟨y₀, hy₀, ya₀, -, e₃⟩ | ⟨-, e₃⟩
      · obtain ⟨hni, e⟩ := e₃.resolve_right hno
        clear e₃
        rcases inside_or p α b with ⟨i, hi, rfl⟩ | hout
        · obtain ⟨v, hv⟩ : ∃ v, p.A[i]? = some v := ⟨_, List.getElem?_eq_getElem hi.2⟩
          obtain ⟨z, hz, hza, hr⟩ := hf.row i v hi.1 hv
          cases hy₀.symm.trans hz
          have va := hza.symm.trans ya₀
          obtain ⟨-, -, -, k₄, -⟩ := hr va
          rw [← e, hh] at k₄
          have hvh : v.holder = .frame 1 := by
            cases hvh : v.holder with
            | place t => rw [hvh] at k₄; cases (show Holder.frame _ = .place _ from k₄)
            | frame n =>
              by_cases hn1 : n = 1
              · rw [hn1]
              · rw [hvh] at k₄; simp [Image, hn1] at k₄
          have := (hpar i hi.2 v hv va).1 hvh
          exact ⟨i, this.resolve_right fun hm => hni (List.mem_map_of_mem hm), (onA hi.2).symm⟩
        · exact absurd (e.symm.trans hh) (hf.shut b y₀ hy₀ ya₀ hout).2.1
      · exact absurd e₃ hno
    · have ho : o < q.ext := ho
      obtain ⟨hio, hnl, -⟩ := lent o ho
      rw [onA hio.2] at hyo
      rcases back hy ya with ⟨y₀, hy₀, ya₀, e, -⟩ | ⟨e, -⟩
      · rcases inside_or p α b with ⟨i, hi, rfl⟩ | hout
        · obtain ⟨v, hv⟩ : ∃ v, p.A[i]? = some v := ⟨_, List.getElem?_eq_getElem hi.2⟩
          obtain ⟨z, hz, hza, hr⟩ := hf.row i v hi.1 hv
          cases hy₀.symm.trans hz
          have va := hza.symm.trans ya₀
          obtain ⟨-, k₂, -, -, k₅, -⟩ := hr va
          rw [show y₀.origin = _ from e.trans hyo] at k₂
          obtain ⟨t, ht, e'⟩ := Option.map_eq_some_iff.1 k₂.symm
          have : t = o := hf.injA t (k₅ t ht) o hio.2 e'
          subst this
          exact ⟨i, innerq ((hpar i hi.2 v hv va).2 ⟨t, ht, ho⟩) hi.2, (onA hi.2).symm⟩
        · exact absurd ((hf.shut b y₀ hy₀ ya₀ hout).1 _ (e.trans hyo) o hio rfl) hnl
      · rw [e] at hyo; cases hyo
    · rcases old_or_new st.S.P.length r with hr | ⟨j, rfl⟩
      · by_cases hin : ∃ k < p.P.length, r = π k
        · obtain ⟨k, hk₀, rfl⟩ := hin
          exact ⟨k, by rw [lP]; omega, (onP hk₀).symm⟩
        · exact absurd hzo (hf.apart r z ((hold hr).symm.trans hz) fun k hk₀ e => hin ⟨k, hk₀, e⟩).1
      · rw [F.places, grafts_new] at hz
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hz
        have := Holder.frame.inj (show Holder.frame st.S.nF = .frame _ from hzo); omega
    · have ho : o < q.ext := ho
      obtain ⟨hio, hnl, -⟩ := lent o ho
      rw [onA hio.2, F.deps] at hx
      split at hx
      · cases hx
      · rename_i hr
        have hr := Nat.not_le.1 hr
        by_cases hin : ∃ k < p.P.length, r = π k
        · obtain ⟨k, hk₀, rfl⟩ := hin
          exact ⟨k, by rw [lP]; omega, (onP hk₀).symm⟩
        · exact absurd ((hf.apart r _ (List.getElem?_eq_getElem hr) fun k hk₀ e => hin ⟨k, hk₀, e⟩).2.2 _ hx o hio rfl) hnl

/-- **The O6 of a direct call touches the own things of its context only** (B7.1): it yields authorities to its own new frame. -/
theorem Among.called_aside (h : Among p α π κ st c) (hys : ∀ i ∈ ys, p.holds i) (hs : Succ c (.enter (ys.map α) sh : Demand Θf) st o w st') : Aside c [] [] st st' := by
  have hk := h.here.kernel
  have hf := h.here.fit
  have F := enter_steps hs
  obtain ⟨B, hB⟩ := running_stack hk h.here.live
  have htc : (st.S.view c).top ∈ st.S.stk c := by rw [hB]; exact .head _
  have hold : ∀ {q}, q < st.S.P.length → st'.S.P[q]? = st.S.P[q]? := fun hq => by rw [F.places]; exact grafts_old hq
  have ours : ∀ (i : Nat) (z : Authority), i ∈ ys → st.S.A[α i]? = some z → z.active = true → z.holder = .frame (st.S.view c).top := fun i z hi hz za => by
    obtain ⟨y, hy, ya, hh⟩ := (hys i hi).row
    obtain ⟨z', hz', -, hr⟩ := hf.row i y (hys i hi).1.1 hy
    cases hz.symm.trans hz'
    have := (hr ya).2.2.2.1
    rw [hh] at this; exact this
  refine ⟨fun b y hy ya hno => ?_, fun b y hy ya => ?_, fun r z hz => ?_, fun r hr _ => ?_, fun r _ x hx => ?_, F.pins, hs.2.2.2.2.1, nofun, fun b _ _ => F.life b, fun hcl r _ hu => ?_, nofun⟩
  · rw [F.old b (lt_of_getElem? hy), hy]
    refine congrArg some (ite_eq_right fun hm => hno ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    rw [ours i y hi hy ya]; exact htc
  · rcases Nat.lt_or_ge b st.S.A.length with hb | hb
    · rw [F.old b hb] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
      by_cases hm : b ∈ ys.map α
      · rw [ite_eq_left hm] at ya ⊢
        exact .inr ⟨fun x e => .inr (.inr ⟨y₀, hy₀, ya, e⟩), .inr (Nat.le_refl _)⟩
      · rw [ite_eq_right hm]; exact .inl hy₀
    · obtain ⟨g₁, g₂⟩ := F.new b y hb hy
      exact .inr ⟨fun x e => (by rw [g₁] at e; cases e), by rw [g₂]; exact .inr (Nat.le_refl _)⟩
  · rcases old_or_new st.S.P.length r with hr | ⟨j, rfl⟩
    · exact .inl ((hold hr).symm.trans hz)
    · rw [F.places, grafts_new] at hz
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact .inr ⟨fun hlt => absurd hlt (Nat.not_lt.2 (Nat.le_add_right ..)), .inr (Nat.le_refl _)⟩
  · have hr' := Nat.not_le.2 hr
    refine ⟨by rw [F.dead, ite_eq_right hr'], fun x => by rw [F.deps, ite_eq_right hr'], fun _ => ?_⟩
    rw [F.init, ite_eq_right hr', hs.2.2.2.1]
    exact ⟨id, id, fun _ => ⟨rfl, rfl⟩⟩
  · rw [F.deps] at hx
    split at hx
    · cases hx
    · rename_i hr; exact .inl ⟨Nat.not_le.1 hr, hx⟩
  · rw [F.deps]; split
    · rfl
    · rename_i hlt
      have hlt := Nat.not_le.1 hlt
      refine hcl r hlt fun hu₀ => hu ?_
      exact grown_usable (fun q hq => hold hq) (fun q hq => by rw [F.dead, ite_eq_right (Nat.not_le.2 hq)]) (fun f hf₀ => by
        obtain ⟨d, hd⟩ := SC.mem_frames.1 hf₀
        refine SC.mem_frames.2 ⟨d, ?_⟩
        rw [F.stk]; split
        · rename_i e; subst e; exact .tail _ hd
        · exact hd) hu₀

end

/-! ## The end of the frame of the callee (S1 §73; S2 C6) -/

/-- The holder is one that the end of the current frame leaves: a yielded one, or one of the first `n` places. -/
def Kept (n : Nat) : Holder → Prop
  | .frame m => m ≠ 1
  | .place t => t < n

instance (n : Nat) (h : Holder) : Decidable (Kept n h) := by cases h <;> unfold Kept <;> infer_instance

/-- The origin `o'` of a role of the caller is the first one of the role `i` of the callee, whose origin is `o`, that the O7 leaves (S1 §73.4). -/
def Pat.regainsOrg (q p : Pat) (ia : List Nat) (i : Nat) (o o' : Option Nat) : Prop := match o, o' with
  | some _, some t => t < p.A.length ∧ (q.s.ancs i).find? (fun x => decide (q.outlasts x)) = some (ia.getD t 0)
  | _, _ => False

instance (q p : Pat) (ia : List Nat) (i : Nat) (o o' : Option Nat) : Decidable (q.regainsOrg p ia i o o') := by unfold Pat.regainsOrg; split <;> infer_instance

/-- The record `y` of the role `j` of the caller is what the O7 leaves of the role `ia[j]` of the callee, whose record is `z`: a root that the suspended frame held is again one of the current frame. -/
def Pat.regains (q p : Pat) (ia : List Nat) (j : Nat) (y z : Authority) : Prop := ((y.active = true ↔ q.outlasts (ia.getD j 0)) ∧ (∀ t ∈ y.origin, t < j) ∧ heldBelow p.P.length y.holder = true) ∧ (y.active = true → (y.mode = z.mode ∧ ∀ k < q.P.length, k ∈ z.footprint ↔ k ∈ y.footprint ∧ k < p.P.length) ∧
  (ia.getD j 0 < q.ext → y.holder = .frame 1 ∧ y.origin = none) ∧ (q.ext ≤ ia.getD j 0 → (y.holder = z.holder ∧ Kept p.P.length y.holder) ∧ q.regainsOrg p ia (ia.getD j 0) z.origin y.origin))

instance (q p : Pat) (ia : List Nat) (j : Nat) (y z : Authority) : Decidable (q.regains p ia j y z) := by unfold Pat.regains; infer_instance

/-- The place `k` of the caller, which its frame owns, as the callee saw it. -/
def Pat.regainsSite (q p : Pat) (k : Nat) : Prop := (∃ y ∈ q.P[k]?, y.owner = .frame 0 ∧ p.P[k]? = some { y with owner := .frame 1 }) ∧ p.s.dead k = q.s.dead k ∧ p.s.I k = q.s.I k

instance (q p : Pat) (k : Nat) : Decidable (q.regainsSite p k) := by unfold Pat.regainsSite; infer_instance

/-- The place `k` is one of the frame of the callee: no place depends on what follows it, and it has no part among those of the caller. -/
def Pat.losesSite (q p : Pat) (k : Nat) : Prop := (∃ y ∈ q.P[k]?, y.owner = .frame 1 ∧ ∀ t ∈ y.parent, p.P.length ≤ t) ∧ q.s.D k = []

instance (q p : Pat) (k : Nat) : Decidable (q.losesSite p k) := by unfold Pat.losesSite; infer_instance

/-- **What the caller has again after the O7, from the pattern `q` of the callee** (S1 §73; B4.6.1, step 5): its places are the first ones, its roles are the roles `ia` of the callee, and nothing that survives is hidden. -/
def Pat.returns₁ (q p : Pat) (ia : List Nat) : Prop := (q.nest = true ∧ q.solo = false ∧ p.ext = 0 ∧ p.solo = false ∧ p.nest = false ∧ p.P.length ≤ q.P.length) ∧ ((∀ k < p.P.length, q.regainsSite p k) ∧ ∀ k < q.P.length, p.P.length ≤ k → q.losesSite p k) ∧
  (∀ j < p.A.length, ia.getD j 0 < q.A.length ∧ ∀ j' < p.A.length, ia.getD j 0 = ia.getD j' 0 → j = j') ∧ (∀ j < p.A.length, ∀ y ∈ p.A[j]?, ∀ z ∈ q.A[ia.getD j 0]?, q.regains p ia j y z) ∧ (∀ i < q.A.length, q.outlasts i → ∃ j < p.A.length, ia.getD j 0 = i) ∧
  (∀ k < p.P.length, (∀ x ∈ q.s.D k, q.outlasts x ∧ ∃ j ∈ p.s.D k, ia.getD j 0 = x) ∧ ∀ j ∈ p.s.D k, j < p.A.length ∧ ia.getD j 0 ∈ q.s.D k) ∧ ∀ i < q.A.length, q.ext ≤ i → ∀ y ∈ q.A[i]?, y.active = true → q.lodges 1000 y.holder

set_option synthInstance.maxSize 1000 in
instance (q p : Pat) (ia : List Nat) : Decidable (q.returns₁ p ia) := by unfold Pat.returns₁; infer_instance

section
variable {p q : Pat} {α π κ : Nat → Nat} {s s' : Shared} {c f g : Nat} {ia : List Nat}

/-- What survives the end of the frame of the callee: each active authority that is no role, each external role and each yielded one; and what the state had, an active one keeps its record, but for an origin that has ended. -/
theorem Among.survivors {S' : SC} (h : Among q α π κ s c) (hn : q.nest = true) (htop : (s.S.view c).top = f) (hP : ReparentAux.Pop s.S S' c f g) (hκ : ∀ (i n : Nat) (y : Authority), q.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n ≠ c) (hl : ∀ i < q.A.length, q.ext ≤ i → ∀ y ∈ q.A[i]?, y.active = true → q.lodges 1000 y.holder) :
    (∀ b, s.S.flat.Active b → Outside q α b → Survives (s.S.view c) (s.S.view c).F.tail b) ∧ (∀ i, q.Inner i → s.S.flat.Active (α i) → (Survives (s.S.view c) (s.S.view c).F.tail (α i) ↔ q.outlasts i)) ∧ ∀ i, q.Inner i → q.Lent i → q.outlasts i := by
  have hk := h.here.kernel
  have hf := h.here.fit
  have hnd := hk.1.1.1.nodup
  obtain ⟨g', rest, hstk, hfar, hroots, hz₀⟩ := h.nested hn
  have hfc : f ∈ s.S.stk c := by rw [hstk, htop]; exact .head _
  refine ⟨fun b ⟨z, hz, za⟩ ho => ?_, fun i hi ⟨z, hz, za⟩ => ?_, fun i hi ⟨hsl, hl'⟩ => ?_⟩
  · obtain ⟨-, h₂, h₃⟩ := hf.shut b z hz za ho
    refine (survives_end hk hP hz za).2 fun hh => ?_
    cases hzh : z.holder with
    | frame n => rw [hzh] at hh; exact h₂ (by rw [hzh, htop, show n = f from hh])
    | place r =>
      rw [hzh] at hh
      obtain ⟨k, hk', rfl, -⟩ := hf.framed (by rw [htop]; exact pframe_iff.1 hh)
      exact h₃ k hk' hzh
  · obtain ⟨y, hy⟩ : ∃ y, q.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
    obtain ⟨z', hz', hza, hr⟩ := hf.row i y hi.1 hy
    cases (show s.S.A[α i]? = some z from hz).symm.trans hz'
    have ya := hza.symm.trans za
    obtain ⟨-, -, -, h₄, -⟩ := hr ya
    have hlo := hl i hi.2 hi.1 y hy ya
    refine (survives_end hk hP hz za).trans ?_
    have hol : q.outlasts i ↔ match y.holder with
      | .place k => q.s.pframe k ≠ some 1
      | .frame n => q.solo = false ∧ n ≠ 1 := by
      unfold Pat.outlasts
      rw [hy]
      exact ⟨fun h => h.elim (fun e => absurd e (Nat.not_lt.2 hi.1)) fun ⟨_, e, _, h'⟩ => by cases e; exact h', fun h => .inr ⟨y, rfl, ya, h⟩⟩
    rw [hol]
    cases hh : y.holder with
    | place k =>
      rw [hh] at h₄
      rw [show z.holder = .place (π k) from h₄]
      exact not_congr ⟨fun e => (hf.framed_role (hf.holders i k y hi.1 hy hh)).1 (by rw [htop]; exact pframe_iff.1 e), fun e => by rw [← htop]; exact hf.frame (pframe_iff.1 e)⟩
    | frame n =>
      rw [hh] at h₄ hlo
      match n, hh, h₄, hlo with
      | 0, _, _, hlo => exact hlo.elim
      | 1, _, h₄, _ => exact ⟨fun e => absurd (show Under s.S f z.holder by rw [show z.holder = .frame (s.S.view c).top from h₄]; exact htop) e, fun e => absurd rfl e.2⟩
      | n + 2, hh, _, _ =>
        obtain ⟨f', hf', z', hz', hzf⟩ := h.yielded i y n hi.1 hy ya hh
        cases (show s.S.A[α i]? = some z from hz).symm.trans hz'
        have hsolo : q.solo = false := by
          obtain ⟨-, -, h₃, -⟩ := hr ya
          exact ((h₃ _ hh).resolve_left (by omega)).1
        refine ⟨fun _ => ⟨hsolo, by omega⟩, fun _ e => ?_⟩
        rw [hzf] at e
        exact hκ i n y hy ya hh (ReparentAux.stk_unique hnd hf' (show f' ∈ s.S.stk c by rw [show f' = f from e]; exact hfc))
  · unfold Pat.outlasts
    cases hy : q.A[i]? with
    | none => rw [hy] at hl'; exact hl'.elim
    | some y =>
      rw [hy] at hl'
      obtain ⟨ya, n, hn', hne⟩ := hl'
      refine .inr ⟨y, rfl, ya, ?_⟩
      cases hh : y.holder with
      | place => rw [hh] at hn'; cases hn'
      | frame m => rw [hh] at hn'; cases hn'; exact ⟨hsl, hne⟩

/-- The O7 of a callee ends its frame, and nothing else (S1 §73; S2 C6). -/
theorem call_pops (hk : KInvCA s.S) (hs : Succ c (.exit : Demand Θf) s o w s') {l : List Nat} (hstk : s.S.stk c = f :: g :: l) : Popped s s' c f g ∧ s'.S.stk c = g :: l := by
  have hS : s'.S = exitEffC s.S c := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hpop := exitEffC_pop hk.1.1.1.nodup (c := c) (by rw [hstk]; nofun)
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl, show (s.S.stk c).tail.headD 0 = g by rw [hstk]; rfl, ← hS] at hpop
  have hPd : s'.S.P = s.S.P ∧ s'.S.dead = s.S.dead := by rw [hS]; exact ⟨rfl, rfl⟩
  refine ⟨⟨hpop, hPd, ⟨by rw [hS]; rfl, by rw [hS]; rfl, hs.2.2.2.2.1⟩, fun q => by rw [hS]; rfl, fun b => by rw [hS]; exact Frames.exit_A_get _ _, fun l hl => ?_, fun b hb => ?_⟩, by rw [hpop.stk, ite_eq_left rfl, hstk]; rfl⟩
  · refine (congrFun hs.2.2.2.1 l).trans (ite_eq_right ?_)
    rintro (hm | ⟨h₁, h₂, h₃⟩)
    · cases hm
    · have h₃ : ¬ (exitEffC s.S c).flat.Usable l := h₃
      rw [← hS] at h₃
      exact h₃ ((died hk hpop hPd).2 ⟨h₂, hl h₁ h₂⟩)
  · unfold lifeOf
    rw [hS, exitEffC_C_get]
    cases s.S.C[b]? with
    | none => rfl
    | some x => simp only [Option.map_some, ite_eq_right (Ne.symm hb)]; split <;> rfl

/-- **After the O7 of a direct call the caller has its pattern again** (S1 §73; B4.6.1, step 5), with what the callee has left, beside the other contexts. -/
theorem Among.returned (h : Among q α π κ s c) (hr : q.returns₁ p ia) (hκ : ∀ (i n : Nat) (y : Authority), q.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n ≠ c) (hs : Succ c (.exit : Demand Θf) s o w s') :
    Among p (fun j => α (ia.getD j 0)) π κ s' c ∧ (∀ k < p.P.length, isLeaf p.P k → s'.V (π k) = s.V (π k)) := by
  obtain ⟨⟨hn, hsolo, he, hps, hpn, hle⟩, ⟨hs₁, hs₂⟩, hch, hrows, hcov, hdeps, hlo⟩ := hr
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 s.S.flat := hk.1.1.2
  have hnd := hk.1.1.1.nodup
  have hk' : KInvCA s'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have hw' : WF3 s'.S.flat := hk'.1.1.2
  obtain ⟨g, rest, hstk, hfar, hroots, hz₀⟩ := h.nested hn
  obtain ⟨⟨hpop, ⟨hP, hdd⟩, ⟨hI, hpnn, hL⟩, hD, hA, hV, hlife⟩, hstk'⟩ := call_pops hk hs hstk
  obtain ⟨sv₁, sv₂, sv₃⟩ := h.survivors hn rfl hpop hκ hlo
  have htop : (s'.S.view c).top = g := SC.view_top hstk'
  have hgt : g ≠ (s.S.view c).top := fun e => by
    have := SC.stk_nodup hnd c; rw [hstk, ← e] at this; exact (List.nodup_cons.1 this).1 (.head _)
  have hgm : g ∈ s.S.stk c := by rw [hstk]; exact .tail _ (.head _)
  have hus : ∀ r, s'.S.flat.Usable r ↔ s.S.flat.Usable r ∧ s.S.flat.pframe r ≠ some (s.S.view c).top := fun r => died hk hpop ⟨hP, hdd⟩
  have hlen : ∀ {k}, k < p.P.length → k < q.P.length := fun h => Nat.lt_of_lt_of_le h hle
  have site : ∀ k (hk₀ : k < p.P.length), ∃ y, q.P[k]? = some y ∧ y.owner = .frame 0 ∧ p.P[k]? = some { y with owner := .frame 1 } := fun k hk₀ => let ⟨y, h₁, h₂⟩ := (hs₁ k hk₀).1; ⟨y, h₁, h₂⟩
  have hpar : ∀ {k}, k < p.P.length → parentOf p.P k = parentOf q.P k := fun hk₀ => by
    obtain ⟨y, e₁, -, e₂⟩ := site _ hk₀; unfold parentOf; rw [e₁, e₂]; rfl
  have farq : ∀ {k}, k < p.P.length → q.s.pframe k ≠ some 1 := fun hk₀ e => by
    obtain ⟨y, e₁, e₂, -⟩ := site _ hk₀
    have := pframe_iff.2 (.frame (s := q.s) e₁ e₂); rw [this] at e; cases e
  have lost : ∀ {k}, k < q.P.length → p.P.length ≤ k → ∃ y, q.P[k]? = some y ∧ y.owner = .frame 1 ∧ (∀ t, y.parent = some t → p.P.length ≤ t) ∧ q.s.D k = [] := fun h₁ h₂ => by
    obtain ⟨⟨y, e₁, e₂, e₃⟩, e₄⟩ := hs₂ _ h₁ h₂; exact ⟨y, e₁, e₂, e₃, e₄⟩
  have hlf : ∀ {k}, k < p.P.length → (isLeaf p.P k ↔ isLeaf q.P k) := fun {k} hk₀ => by
    constructor
    · intro hl r hr' e
      rcases Nat.lt_or_ge r p.P.length with h' | h'
      · exact hl r h' ((hpar h').trans e)
      · obtain ⟨y, e₁, -, e₃, -⟩ := lost hr' h'
        have := e₃ k (by unfold parentOf at e; rw [e₁] at e; exact e); omega
    · intro hl r hr' e; exact hl r (hlen hr') ((hpar hr').symm.trans e)
  -- the record of a surviving authority
  have act : ∀ {b y'}, s'.S.A[b]? = some y' → y'.active = true → ∃ y, s.S.A[b]? = some y ∧ y.active = true ∧ Survives (s.S.view c) (s.S.view c).F.tail b ∧ y'.holder = y.holder ∧ (y.origin = none → y'.origin = none) ∧ ∀ t, y.origin = some t → y'.origin = firstSurv (s.S.view c) (s.S.view c).F.tail (s.S.flat.ancs b) := fun {b y'} hy' ya' => by
    rw [hA] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    have hsv : Survives (s.S.view c) (s.S.view c).F.tail b := Classical.byContradiction fun hn => by unfold exitG at ya'; rw [ite_eq_right hn] at ya'; cases ya'
    unfold exitG at ya' ⊢
    rw [ite_eq_left hsv] at ya' ⊢
    cases hyo : y.origin with
    | none => rw [hyo] at ya'; exact ⟨y, hy, ya', hsv, rfl, fun _ => hyo, fun t e => by rw [hyo] at e; cases e⟩
    | some t => rw [hyo] at ya'; exact ⟨y, hy, ya', hsv, rfl, fun e => (by rw [hyo] at e; cases e), fun _ _ => rfl⟩
  have inn : ∀ {j}, j < p.A.length → q.ext ≤ ia.getD j 0 → q.Inner (ia.getD j 0) := fun hj h₁ => ⟨h₁, (hch _ hj).1⟩
  -- a yielded role of the callee is one of the caller
  have lent : ∀ {j}, j < p.A.length → q.ext ≤ ia.getD j 0 → q.Lent (ia.getD j 0) → p.Lent j := fun {j} hj hx hl => by
    have ho := sv₃ _ (inn hj hx) hl
    obtain ⟨-, hl⟩ := hl
    refine ⟨hps, ?_⟩
    have hr := hrows j hj _ (List.getElem?_eq_getElem hj) _ (List.getElem?_eq_getElem (hch j hj).1)
    rw [List.getElem?_eq_getElem (hch j hj).1] at hl
    rw [List.getElem?_eq_getElem hj]
    obtain ⟨-, n, hn', hne⟩ := hl
    have ya := hr.1.1.2 ho
    exact ⟨ya, n, by rw [((hr.2 ya).2.2 hx).1.1]; exact hn', hne⟩
  -- the origin of what survives, if it is no role
  have orig : ∀ {b : Nat} {y : Authority}, s.S.A[b]? = some y → y.active = true → Outside q α b → ∀ t, y.origin = some t → Survives (s.S.view c) (s.S.view c).F.tail t ∧ firstSurv (s.S.view c) (s.S.view c).F.tail (s.S.flat.ancs b) = some t := fun {b y} hy ya ho t ht => by
    have hat : s.S.flat.Active t := (hk.1.2.1.1.2.1 b y t hy ht).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩
    have hst : Survives (s.S.view c) (s.S.view c).F.tail t := by
      rcases inside_or q α t with ⟨i, hi, rfl⟩ | hout
      · exact (sv₂ i hi hat).2 (sv₃ i hi ((hf.shut b y hy ya ho).1 _ ht i hi rfl))
      · exact sv₁ t hat hout
    refine ⟨hst, ?_⟩
    have hso : s.S.flat.org b = some t := by unfold S3.org; rw [show s.S.flat.A[b]? = some y from hy]; exact ht
    rw [show s.S.flat.ancs b = t :: s.S.flat.ancs t from chain_cons hso (hw.origins b y t hy ht)]
    unfold firstSurv; rw [List.find?_cons_of_pos (by simpa using hst)]
  have hfit : Fit p (fun j => α (ia.getD j 0)) π s'.S c := {
    base := fun _ o ho => absurd (show o < 0 from he ▸ ho) (Nat.not_lt_zero _)
    down := ⟨fun j x hx => by
      have hj : j < p.A.length := by unfold S3.org at hx; obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hx; exact lt_of_getElem? hy
      refine (hrows j hj _ (List.getElem?_eq_getElem hj) _ (List.getElem?_eq_getElem (hch j hj).1)).1.2.1 x ?_
      unfold S3.org at hx; rw [show p.s.A[j]? = some p.A[j] from List.getElem?_eq_getElem hj] at hx; exact hx, fun r t e => hf.down.2 r t (by rw [← hpar (parent_in e)]; exact e)⟩
    lenA := fun j hj => by
      have : s'.S.A.length = s.S.A.length := (exit_facts hk hs hstk).2.2.2.2.2.1
      rw [this]; exact hf.lenA _ (hch j hj).1
    injA := fun j hj j' hj' e => (hch j hj).2 j' hj' (hf.injA _ (hch j hj).1 _ (hch j' hj').1 e)
    lenP := fun k hk₀ => by rw [hP]; exact hf.lenP k (hlen hk₀)
    injP := fun k hk₀ k' hk' e => hf.injP k (hlen hk₀) k' (hlen hk') e
    extern := fun o ho => absurd (show o < 0 from he ▸ ho) (Nat.not_lt_zero _)
    row := fun j y _ hy => by
      have hj := lt_of_getElem? hy
      obtain ⟨z, hz⟩ : ∃ z, q.A[ia.getD j 0]? = some z := ⟨_, List.getElem?_eq_getElem (hch j hj).1⟩
      obtain ⟨⟨m₁, m₂, m₃⟩, m₄⟩ := hrows j hj y hy z hz
      by_cases hx : ia.getD j 0 < q.ext
      · -- a root of the caller
        obtain ⟨zS, hzS, ⟨za, zh, zo⟩, hzy⟩ := hroots _ hx
        obtain ⟨n₁, n₂⟩ := hzy z hz
        have ya : y.active = true := m₁.2 (.inl hx)
        obtain ⟨⟨k₁, k₂⟩, k₃, -⟩ := m₄ ya
        obtain ⟨e₁, e₂⟩ := k₃ hx
        have hsv := sv₁ _ ⟨zS, hzS, za⟩ (hf.outside_ext hx)
        refine ⟨zS, ?_, za.trans ya.symm, fun _ => ⟨n₁.trans k₁.symm, by rw [zo, e₂]; rfl, fun n e => .inl (by rw [e₁] at e; cases e; rfl), by rw [e₁, htop]; exact zh, fun t e => (by rw [e₂] at e; cases e), fun l => (n₂ l).trans ⟨fun ⟨k, a₁, a₂, a₃⟩ => (let a := (k₂ k a₂).1 a₁; ⟨k, a.1, a.2, a₃⟩), fun ⟨k, a₁, a₂, a₃⟩ => ⟨k, (k₂ k (hlen a₂)).2 ⟨a₁, a₂⟩, hlen a₂, a₃⟩⟩⟩⟩
        show s'.S.A[α (ia.getD j 0)]? = _
        rw [hA, hzS]; unfold exitG
        rw [Option.map_some, ite_eq_left hsv, zo]
      · have hx := Nat.le_of_not_lt hx
        have hin := inn hj hx
        obtain ⟨zS, hzS, hza, hrow⟩ := hf.row _ z hx hz
        refine ⟨_, by show s'.S.A[α (ia.getD j 0)]? = _; rw [hA, hzS]; rfl, ?_, fun ya => ?_⟩
        · by_cases za : z.active = true
          · have hiff := sv₂ _ hin ⟨zS, hzS, hza.trans za⟩
            unfold exitG
            by_cases ho : q.outlasts (ia.getD j 0)
            · rw [ite_eq_left (hiff.2 ho), m₁.2 ho]; split <;> exact hza.trans za
            · rw [ite_eq_right fun e => ho (hiff.1 e)]
              cases e : y.active with
              | true => exact absurd (m₁.1 e) ho
              | false => rfl
          · have hn : ¬ q.outlasts (ia.getD j 0) := fun ho => ho.elim (fun e => by omega) fun ⟨y', e, h', _⟩ => by cases hz.symm.trans e; exact za h'
            have : y.active = false := by cases e : y.active with
              | true => exact absurd (m₁.1 e) hn
              | false => rfl
            rw [this]; unfold exitG; split
            · have := hza; split <;> simp_all
            · rfl
        · have ho := m₁.1 ya
          have za : z.active = true := ho.elim (fun e => by omega) fun ⟨y', e, h', _⟩ => by cases hz.symm.trans e; exact h'
          have hsv := (sv₂ _ hin ⟨zS, hzS, hza.trans za⟩).2 ho
          obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hrow za
          obtain ⟨⟨n₁, n₂⟩, -, n₃⟩ := m₄ ya
          obtain ⟨⟨n₃, n₄⟩, n₅⟩ := n₃ hx
          rw [show exitG (s.S.view c) (s.S.view c).F.tail (α (ia.getD j 0)) zS = match zS.origin with
            | none => zS
            | some _ => { zS with origin := firstSurv (s.S.view c) (s.S.view c).F.tail ((s.S.view c).ancs (α (ia.getD j 0))) } from ite_eq_left hsv]
          have himg : Image π (s'.S.view c).top y.holder zS.holder := by
            rw [n₃]
            cases hh : z.holder with
            | place k => rw [hh] at k₄; exact k₄
            | frame n =>
              rw [n₃, hh] at n₄
              have n₄ : n ≠ 1 := n₄
              simp only [Image, n₄, ite_false]
              rw [htop]
              have hl := hlo _ hin.2 hx z hz za
              rw [hh] at hl
              match n, hh, n₄, hl with
              | 0, _, _, hl => exact hl.elim
              | 1, _, hne, _ => exact absurd rfl hne
              | n + 2, hh, _, _ =>
                obtain ⟨f', hf', z', hz', hzf⟩ := h.yielded _ z n hx hz za hh
                cases hzS.symm.trans hz'
                rw [hzf]
                exact fun e => hκ _ n z hz za hh (ReparentAux.stk_unique hnd hf' (Holder.frame.inj e ▸ hgm))
          have hfp : ∀ l, l ∈ zS.footprint ↔ ∃ k ∈ y.footprint, k < p.P.length ∧ π k = l := fun l => (k₆ l).trans
            ⟨fun ⟨k, a₁, a₂, a₃⟩ => (let a := (n₂ k a₂).1 a₁; ⟨k, a.1, a.2, a₃⟩), fun ⟨k, a₁, a₂, a₃⟩ => ⟨k, (n₂ k (hlen a₂)).2 ⟨a₁, a₂⟩, hlen a₂, a₃⟩⟩
          have hfr : ∀ n, y.holder = .frame n → n = 1 ∨ p.solo = false ∧ ∃ f, zS.holder = .frame f := fun n e => by
            rw [n₃] at e
            exact (k₃ n e).imp id fun h => ⟨hps, h.2⟩
          cases hzo : z.origin with
          | none => rw [hzo] at n₅; exact n₅.elim
          | some t₀ =>
            rw [hzo] at n₅ k₂
            have k₂ : zS.origin = some (α t₀) := k₂
            cases hyo : y.origin with
            | none => rw [hyo] at n₅; exact n₅.elim
            | some t =>
              rw [hyo] at n₅
              obtain ⟨a₁, a₂⟩ := n₅
              obtain ⟨a₃, -⟩ := hf.first hk hstk nofun _ _ (Nat.lt_succ_self _) hx ⟨z, hz, za⟩ _ a₂
              rw [k₂]
              exact ⟨k₁.trans n₁.symm, a₃, hfr, himg, fun o' e => by cases e; exact a₁, hfp⟩
    spot := fun k r hr => by
      have hk₀ := lt_of_getElem? hr
      obtain ⟨y, e₁, e₂, e₃⟩ := site k hk₀
      cases e₃.symm.trans hr
      obtain ⟨z, hz, hzo, hzp⟩ := hfar k (hlen hk₀) (farq hk₀)
      obtain ⟨z', hz', -, -, g₄, -⟩ := hf.spot k y e₁
      cases hz.symm.trans hz'
      refine ⟨z, by rw [hP]; exact hz, .inl ?_, by rw [htop]; exact hzo, by rw [hdd, g₄, (hs₁ k hk₀).2.1], fun ⟨n, h₁, h₂⟩ => absurd (Holder.frame.inj h₁).symm h₂⟩
      rw [hzp]; unfold parentOf; rw [e₁]; rfl
    owners := fun k t r hr ho => by
      obtain ⟨y, -, -, e₃⟩ := site k (lt_of_getElem? hr)
      cases e₃.symm.trans hr; cases ho
    holders := fun j k y _ hy hh => by
      have hj := lt_of_getElem? hy
      have := (hrows j hj y hy _ (List.getElem?_eq_getElem (hch j hj).1)).1.2.2
      rw [hh] at this; exact of_decide_eq_true this
    kids := fun r k hk₀ e => by
      rw [hP] at e
      obtain ⟨k', hk', rfl⟩ := hf.kids r k (hlen hk₀) e
      refine ⟨k', Nat.lt_of_not_le fun hge => ?_, rfl⟩
      obtain ⟨y, e₁, -, e₃, -⟩ := lost hk' hge
      have := e₃ k (by have := (hf.sites.parent_iff hk' (hlen hk₀)).1 e; unfold parentOf at this; rw [e₁] at this; exact this)
      omega
    order := fun a b t e e' => hf.order a b t (by rw [← hpar (parent_in e)]; exact e) (by rw [← hpar (parent_in e')]; exact e')
    init := fun k hk₀ hl => by rw [hI, (hs₁ k hk₀).2.2]; exact hf.init k (hlen hk₀) ((hlf hk₀).1 hl)
    deps := fun k hk₀ => by
      obtain ⟨g₁, g₂⟩ := hdeps k hk₀
      obtain ⟨d₁, d₂⟩ := hf.deps k (hlen hk₀)
      refine ⟨fun x => ?_, fun j hj => (g₂ j hj).1⟩
      rw [hD]
      have hid : ((s.S.D (π k)).map fun x => (firstSurv (s.S.view c) (s.S.view c).F.tail (x :: (s.S.view c).ancs x)).getD x) = s.S.D (π k) := (List.map_congr_left fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (d₁ x).1 hx
        have ho := (g₁ i hi).1
        have hsv : Survives (s.S.view c) (s.S.view c).F.tail (α i) := by
          by_cases hie : i < q.ext
          · exact sv₁ _ (hf.extern i hie).2 (hf.outside_ext hie)
          · have hin : q.Inner i := ⟨Nat.le_of_not_lt hie, d₂ i hi⟩
            obtain ⟨y, hy, ya, -⟩ := ho.resolve_left hie
            obtain ⟨z, hz, hza, -⟩ := hf.row i y hin.1 hy
            exact (sv₂ i hin ⟨z, hz, hza.trans ya⟩).2 ho
        unfold firstSurv
        rw [List.find?_cons_of_pos (by simpa using hsv)]; rfl).trans (List.map_id' _)
      rw [hid, d₁]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨-, j, hj, rfl⟩ := g₁ i hi
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (g₂ j hj).2, rfl⟩
    pins := fun k hk₀ => by
      have : s'.S.flat.pin (π k) = s.S.flat.pin (π k) := by unfold S3.pin; show s'.S.pins.any _ = s.S.pins.any _; rw [hpnn]
      rw [this]; exact hf.pins k (hlen hk₀)
    shut := fun b y' hy' ya' ho => by
      obtain ⟨y, hy, ya, hsv, e₃, e₄, e₅⟩ := act hy' ya'
      have hcovd : ∀ i < q.A.length, b = α i → ¬ q.outlasts i := fun i hi e h' => by
        obtain ⟨j, hj, e'⟩ := hcov i hi h'
        exact ho j ⟨he ▸ Nat.zero_le _, hj⟩ (by rw [e', e])
      have hout : Outside q α b := fun i hi e => hcovd i hi.2 e ((sv₂ i hi ⟨y, e ▸ hy, ya⟩).1 (e ▸ hsv))
      obtain ⟨n₁, n₂, n₃⟩ := hf.shut b y hy ya hout
      refine ⟨fun t ht j hj e => ?_, fun e => ?_, fun k hk₀ => by rw [e₃]; exact n₃ k (hlen hk₀)⟩
      · cases hyo : y.origin with
        | none => rw [e₄ hyo] at ht; cases ht
        | some t₀ =>
          rw [e₅ t₀ hyo, (orig hy ya hout t₀ hyo).2] at ht
          cases ht
          by_cases hx : ia.getD j 0 < q.ext
          · obtain ⟨i, hi, e'⟩ := hz₀.born b y hy ya _ hx (hyo.trans (congrArg some e))
            exact absurd e' (hout i hi)
          · exact lent hj.2 (Nat.le_of_not_lt hx) (n₁ t hyo _ (inn hj.2 (Nat.le_of_not_lt hx)) e)
      · rw [e₃, htop] at e
        obtain ⟨i, hi, e'⟩ := hz₀.held b y hy ya e
        exact hcovd i (hf.extern i hi).1 e' (.inl hi)
    apart := fun r z hz hn => by
      rw [hP] at hz
      have hr := lt_of_getElem? hz
      have own : ∀ k < q.P.length, r = π k → z.owner = .frame (s.S.view c).top := fun k hk₀ e => by
        subst e
        have hge : p.P.length ≤ k := Nat.le_of_not_lt fun hlt => hn k hlt rfl
        obtain ⟨y, e₁, e₂, -⟩ := lost hk₀ hge
        obtain ⟨z', hz', -, hi, -⟩ := hf.spot k y e₁
        cases hz.symm.trans hz'
        rw [e₂] at hi; exact hi
      refine ⟨fun e => ?_, fun k hk₀ e => ?_, fun x hx j hj e => ?_⟩
      · rw [htop] at e
        obtain ⟨k, hk₀, e'⟩ := hz₀.owned r z hz e
        rw [own k hk₀ e'] at e; exact hgt (Holder.frame.inj e).symm
      · by_cases hin : ∃ k < q.P.length, r = π k
        · obtain ⟨k', hk', e'⟩ := hin; rw [own k' hk' e'] at e; cases e
        · exact (hf.apart r z hz fun k hk₀ e => hin ⟨k, hk₀, e⟩).2.1 k (hlen hk₀) e
      · rw [hD] at hx
        obtain ⟨x₀, hx₀, hx'⟩ := List.mem_map.1 hx
        by_cases hin : ∃ k < q.P.length, r = π k
        · obtain ⟨k, hk₀, rfl⟩ := hin
          have hge : p.P.length ≤ k := Nat.le_of_not_lt fun hlt => hn k hlt rfl
          obtain ⟨i, hi, -⟩ := ((hf.deps k hk₀).1 _).1 hx₀
          rw [(lost hk₀ hge).choose_spec.2.2.2] at hi; cases hi
        · have hap := (hf.apart r z hz fun k hk₀ e => hin ⟨k, hk₀, e⟩).2.2 x₀ hx₀
          have hur : s.S.flat.Usable r := Classical.byContradiction fun hu => by rw [h.clean r hr hu] at hx₀; cases hx₀
          have hax : s.S.flat.Active x₀ := hk.1.2.1.1.2.2.1 r hur x₀ hx₀
          have hst : Survives (s.S.view c) (s.S.view c).F.tail x₀ := by
            rcases inside_or q α x₀ with ⟨i, hi, rfl⟩ | hout
            · exact (sv₂ i hi hax).2 (sv₃ i hi (hap i hi rfl))
            · exact sv₁ x₀ hax hout
          have : x₀ = x := by rw [← hx']; unfold firstSurv; rw [List.find?_cons_of_pos (by simpa using hst)]; rfl
          subst this
          by_cases hxe : ia.getD j 0 < q.ext
          · obtain ⟨k, hk₀, e'⟩ := hz₀.tied r hr _ hxe (e ▸ hx₀); exact absurd ⟨k, hk₀, e'⟩ hin
          · exact lent hj.2 (Nat.le_of_not_lt hxe) (hap _ (inn hj.2 (Nat.le_of_not_lt hxe)) e) }
  have hown : ∀ k < p.P.length, p.s.pframe k = some 1 := fun k hk₀ => by
    obtain ⟨y, -, -, e₃⟩ := site k hk₀; exact pframe_iff.2 (.frame (s := p.s) e₃ rfl)
  refine ⟨⟨⟨hfit, hk', hL.trans h.here.lib, by rw [htop]; exact SC.mem_frames.2 ⟨c, by rw [hstk']; exact .head _⟩, fun e => (by rw [hps] at e; cases e), storedInv_preserved hk h.here.stored.2 h.here.stored.1 hs, ⟨fun x hx l hl => by rw [hP]; exact h.here.pinned.1 x (hpnn ▸ hx) l hl, fun e => (by rw [hps] at e; cases e)⟩, fun r hr x hx => ?_⟩, fun j y n _ hy ya hh => ?_, fun k hk₀ hne => absurd (hown k hk₀) hne, fun o ho => absurd (show o < 0 from he ▸ ho) (Nat.not_lt_zero _), fun r hr hur => ?_, fun e => (by rw [hpn] at e; cases e)⟩, fun k hk₀ _ => hV _ fun _ _ e => farq hk₀ ((hf.framed_role (hlen hk₀)).1 (pframe_iff.1 e))⟩
  · rw [hD] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    have hlt := h.here.known r (hP ▸ hr) x₀ hx₀
    rw [(exit_facts hk hs hstk).2.2.2.2.2.1]
    cases hfs : firstSurv (s.S.view c) (s.S.view c).F.tail (x₀ :: (s.S.view c).ancs x₀) with
    | none => exact hlt
    | some x₁ =>
      rcases List.mem_cons.1 (firstSurv_some hfs).1 with e | hm
      · rw [e]; exact hlt
      · exact Nat.lt_trans (chain_lt hm) hlt
  · have hj := lt_of_getElem? hy
    obtain ⟨z, hz⟩ : ∃ z, q.A[ia.getD j 0]? = some z := ⟨_, List.getElem?_eq_getElem (hch j hj).1⟩
    obtain ⟨⟨m₁, -, -⟩, m₄⟩ := hrows j hj y hy z hz
    obtain ⟨-, k₃, k₄⟩ := m₄ ya
    have hx : q.ext ≤ ia.getD j 0 := Nat.le_of_not_lt fun hx => by rw [(k₃ hx).1] at hh; cases hh
    have hzh : z.holder = .frame (n + 2) := (k₄ hx).1.1.symm.trans hh
    have ho := m₁.1 ya
    have za : z.active = true := ho.elim (fun e => by omega) fun ⟨y', e, h', _⟩ => by cases hz.symm.trans e; exact h'
    obtain ⟨f', hf', zS, hzS, hzf⟩ := h.yielded _ z n hx hz za hzh
    have hne := hκ _ n z hz za hzh
    refine ⟨f', by rw [hpop.stk, ite_eq_right hne]; exact hf', _, by show s'.S.A[α (ia.getD j 0)]? = _; rw [hA, hzS]; rfl, ?_⟩
    unfold exitG; split
    · split <;> exact hzf
    · exact hzf
  · rw [hP] at hr
    rw [hD]
    by_cases hu₀ : s.S.flat.Usable r
    · have hfr : s.S.flat.pframe r = some (s.S.view c).top := Classical.byContradiction fun hne => hur ((hus r).2 ⟨hu₀, hne⟩)
      obtain ⟨k, hk₀, rfl, hp₁⟩ := hf.framed (pframe_iff.1 hfr)
      have hge : p.P.length ≤ k := Nat.le_of_not_lt fun hlt => farq hlt (pframe_iff.2 hp₁)
      have : s.S.D (π k) = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        obtain ⟨i, hi, -⟩ := ((hf.deps k hk₀).1 _).1 hx
        rw [(lost hk₀ hge).choose_spec.2.2.2] at hi; cases hi
      rw [this]; rfl
    · rw [h.clean r hr hu₀]; rfl

/-- What the O7 of the callee leaves to another context keeps its origin; and what it leaves to a place of the caller, if its origin ends, is in a place that the callee can modify; no role derives, after it, from what another context holds in the place of an origin that has ended. -/
def Pat.bequeaths (q : Pat) (i : Nat) (y : Authority) : Prop := ((q.Lent i → ∀ t ∈ y.origin, q.outlasts t) ∧ ∀ t ∈ (q.s.ancs i).find? (fun x => decide (q.outlasts x)), t < q.ext ∨ ¬ q.Lent t) ∧ match y.holder with
  | .place k => (∀ t ∈ y.origin, q.outlasts t) ∨ q.s.pframe k = some 1 ∨ HasRight q.s .modify k
  | .frame _ => True

instance (q : Pat) (i : Nat) (y : Authority) : Decidable (q.bequeaths i y) := by
  unfold Pat.bequeaths
  refine @instDecidableAnd _ _ _ ?_
  split <;> infer_instance

/-- The condition of the O7 on the pattern of the callee. -/
def Pat.departs₁ (q : Pat) : Prop := (∀ i < q.A.length, q.ext ≤ i → ∀ y ∈ q.A[i]?, y.active = true → q.bequeaths i y) ∧ ∀ b < q.A.length, q.s.ExercisableAt b .modify → q.ext ≤ b

instance (q : Pat) : Decidable q.departs₁ := by unfold Pat.departs₁; infer_instance

/-- **The O7 of a direct call is legal beside the other contexts** (S1 §73; S2 C6), and it touches the own things of its context only (B7.1). -/
theorem Among.leaves_call (h : Among q α π κ s c) (hr : q.returns₁ p ia) (hq : q.departs₁) (hκ : ∀ (i n : Nat) (y : Authority), q.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n ≠ c)
    (hd : ∀ k < q.P.length, q.s.pframe k = some 1 → isLeaf q.P k → s.V (π k) ≠ some 49) :
    Legal c (.exit : Demand Θf) s ∧ ∀ o w s', Succ c (.exit : Demand Θf) s o w s' → Aside c [] [] s s' := by
  obtain ⟨⟨hn, hsolo, he, hps, hpn, hle⟩, ⟨hs₁, hs₂⟩, hch, hrows, hcov, hdeps, hlo⟩ := hr
  obtain ⟨hbq, hin⟩ := hq
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 s.S.flat := hk.1.1.2
  have hnd := hk.1.1.1.nodup
  obtain ⟨g, rest, hstk, hfar, hroots, hz₀⟩ := h.nested hn
  have hcall : (s.S.stk c).tail ≠ [] := by rw [hstk]; nofun
  have hpop := exitEffC_pop hnd hcall
  rw [show (s.S.stk c).headD 0 = (s.S.view c).top by rw [hstk]; rfl, show (s.S.stk c).tail.headD 0 = g by rw [hstk]; rfl] at hpop
  obtain ⟨sv₁, sv₂, sv₃⟩ := h.survivors hn rfl hpop hκ hlo
  have hgm : g ∈ s.S.stk c := by rw [hstk]; exact .tail _ (.head _)
  have htc : (s.S.view c).top ∈ s.S.stk c := by rw [hstk]; exact .head _
  have lost : ∀ {k}, k < q.P.length → q.s.pframe k = some 1 → q.s.D k = [] := fun {k} hk₀ e => by
    refine (hs₂ k hk₀ (Nat.le_of_not_lt fun hlt => ?_)).2
    obtain ⟨y, e₁, e₂, -⟩ := (hs₁ k hlt).1
    have := pframe_iff.2 (.frame (s := q.s) (show q.P[k]? = some y from e₁) e₂); rw [this] at e; cases e
  -- a surviving role
  have role : ∀ i, i < q.A.length → q.outlasts i → s.S.flat.Active (α i) → Survives (s.S.view c) (s.S.view c).F.tail (α i) := fun i hi ho ha => by
    by_cases hie : i < q.ext
    · exact sv₁ _ ha (hf.outside_ext hie)
    · exact (sv₂ i ⟨Nat.le_of_not_lt hie, hi⟩ ha).2 ho
  -- the anchors of a usable place that is not of the frame
  have anc : ∀ r, s.S.flat.Usable r → s.S.flat.pframe r ≠ some (s.S.view c).top → ∀ x ∈ s.S.D r, Survives (s.S.view c) (s.S.view c).F.tail x := fun r hu hne x hx => by
    have hax : s.S.flat.Active x := hk.1.2.1.1.2.2.1 r hu x hx
    by_cases hin' : ∃ k < q.P.length, r = π k
    · obtain ⟨k, hk₀, rfl⟩ := hin'
      obtain ⟨d₁, d₂⟩ := hf.deps k hk₀
      obtain ⟨i, hi, rfl⟩ := (d₁ x).1 hx
      have hkp : k < p.P.length := Nat.lt_of_not_le fun hge => by
        rw [(hs₂ k hk₀ hge).2] at hi; cases hi
      exact role i (d₂ i hi) ((hdeps k hkp).1 i hi).1 hax
    · rcases inside_or q α x with ⟨i, hi, rfl⟩ | hout
      · exact role i hi.2 (sv₃ i hi ((hf.apart r _ (List.getElem?_eq_getElem hu.lt) fun k hk₀ e => hin' ⟨k, hk₀, e⟩).2.2 _ hx i hi rfl)) hax
      · exact sv₁ x hax hout
  have orig : ∀ {b : Nat} {y : Authority}, s.S.A[b]? = some y → y.active = true → Outside q α b → ∀ t, y.origin = some t → Survives (s.S.view c) (s.S.view c).F.tail t := fun {b y} hy ya ho t ht => by
    have hat : s.S.flat.Active t := (hk.1.2.1.1.2.1 b y t hy ht).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩
    rcases inside_or q α t with ⟨i, hi, rfl⟩ | hout
    · exact (sv₂ i hi hat).2 (sv₃ i hi ((hf.shut b y hy ya ho).1 _ ht i hi rfl))
    · exact sv₁ t hat hout
  have above : ∀ {b t : Nat} {y : Authority}, s.S.A[b]? = some y → y.origin = some t → s.S.flat.ancs b = t :: s.S.flat.ancs t := fun {b t y} hy ht => by
    have : s.S.flat.org b = some t := by unfold S3.org; rw [show s.S.flat.A[b]? = some y from hy]; exact ht
    exact chain_cons this (hw.origins b y t hy ht)
  -- the first origin that survives
  have first : ∀ (b : Nat) (y : Authority), s.S.A[b]? = some y → y.active = true → y.origin ≠ none → Survives (s.S.view c) (s.S.view c).F.tail b → ∃ x ∈ s.S.flat.ancs b, Survives (s.S.view c) (s.S.view c).F.tail x := fun b y hy ya hyo hsv => by
    rcases inside_or q α b with ⟨i, hi, rfl⟩ | hout
    · obtain ⟨z, hz⟩ : ∃ z, q.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨zS, hzS, hza, hrow⟩ := hf.row i z hi.1 hz
      cases hy.symm.trans hzS
      have za := hza.symm.trans ya
      have ho := (sv₂ i hi ⟨y, hy, ya⟩).1 hsv
      obtain ⟨j, hj, rfl⟩ := hcov i hi.2 ho
      obtain ⟨m₁, m₄⟩ := hrows j hj _ (List.getElem?_eq_getElem hj) z hz
      have n₅ := ((m₄ (m₁.1.2 ho)).2.2 hi.1).2
      unfold Pat.regainsOrg at n₅
      split at n₅
      · obtain ⟨a₃, -⟩ := hf.first hk hstk nofun _ _ (Nat.lt_succ_self _) hi.1 ⟨z, hz, za⟩ _ n₅.2
        obtain ⟨hm, hs⟩ := firstSurv_some a₃
        exact ⟨_, hm, hs⟩
      · exact n₅.elim
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hyo
      exact ⟨t, by rw [above hy ht]; exact .head _, orig hy ya hout t ht⟩
  have hdue : ∀ r, s.S.flat.pframe r = some (s.S.view c).top → ∀ l ∈ region s.S r, s.S.flat.pin l = false ∧ s.V l ≠ some 49 := fun r hr l hl => by
    have hfq := pframe_iff.1 hr
    obtain ⟨k, hk', rfl, -⟩ := hf.framed hfq
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hk').1 hl
    refine ⟨hf.pins t (region_lt ht), hd t (region_lt ht) ((hf.framed_role (region_lt ht)).1 ?_) (mem_footprint.1 ht).2.1⟩
    obtain ⟨a', b', h₂, h₃, h₄⟩ := hw.ownerOf (mem_footprint.1 hl).2.2
    cases hfq with
    | frame hz ho => cases (show s.S.P[π k]? = some b' from h₃).symm.trans hz; exact .frame h₂ (h₄.trans ho)
    | place hz ho hfo => cases (show s.S.P[π k]? = some b' from h₃).symm.trans hz; exact .place h₂ (h₄.trans ho) hfo
  have act : ∀ {j : Nat} {z : Authority}, s.S.A[j]? = some z → Survives (s.S.view c) (s.S.view c).F.tail j → z.active = true := fun hz hs => by unfold Survives at hs; rw [show (s.S.view c).A[_]? = some _ from hz] at hs; exact hs.1
  refine ⟨exit_legal_beside hk h.here.lib hstk ⟨fun r hu hne x hx => ⟨x, .head _, anc r hu hne x hx⟩, fun j z hz zo hs => first j z hz (act hz hs) zo hs, fun r _ hr l hl => ⟨(hdue r hr l hl).1, unpinnedF _⟩⟩ fun r _ hr => ?_, fun o w s' hs => ?_⟩
  · obtain ⟨hu, hn⟩ : s.S.flat.Usable r ∧ ¬ (exitEffC s.S c).flat.Usable r := hr.resolve_left id
    have hfq : s.S.flat.pframe r = some (s.S.view c).top := Classical.byContradiction fun hne => hn ((died hk hpop ⟨rfl, rfl⟩).2 ⟨hu, hne⟩)
    show ∀ v ∈ ((region s.S r).map fun l => (l, s.V l)).map (·.2), v ≠ some 49
    intro v hv
    obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact (hdue r hfq l hl).2
  · clear hpop
    obtain ⟨⟨hpop, ⟨hP, hdd⟩, ⟨hI, hpnn, hL⟩, hD, hA, hV, hlife⟩, -⟩ := call_pops hk hs hstk
    have hus : ∀ r, s'.S.flat.Usable r ↔ s.S.flat.Usable r ∧ s.S.flat.pframe r ≠ some (s.S.view c).top := fun r => died hk hpop ⟨hP, hdd⟩
    -- the record is the same if the origin survives
    have goes : ∀ {b : Nat} {y : Authority}, s.S.A[b]? = some y → Survives (s.S.view c) (s.S.view c).F.tail b → (∀ t, y.origin = some t → Survives (s.S.view c) (s.S.view c).F.tail t) → s'.S.A[b]? = some y := fun {b y} hy hs ho => by
      rw [hA, hy]
      show some (exitG _ _ b y) = _
      unfold exitG
      rw [ite_eq_left hs]
      cases hyo : y.origin with
      | none => rfl
      | some t =>
        show some { y with origin := firstSurv _ _ ((s.S.view c).ancs b) } = some y
        rw [show (s.S.view c).ancs b = t :: s.S.flat.ancs t from above hy hyo]; unfold firstSurv
        rw [List.find?_cons_of_pos (by simpa using ho t hyo), ← hyo]
    have same : ∀ r < s.S.P.length, s'.S.D r = s.S.D r := fun r hr => by
      rw [hD]
      by_cases hu : s.S.flat.Usable r
      · by_cases hne : s.S.flat.pframe r = some (s.S.view c).top
        · obtain ⟨k, hk', rfl, hp⟩ := hf.framed (pframe_iff.1 hne)
          have : s.S.D (π k) = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
            obtain ⟨j, hj, -⟩ := ((hf.deps k hk').1 x).1 hx
            rw [lost hk' (pframe_iff.2 hp)] at hj; cases hj
          rw [this]; rfl
        · refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
          unfold firstSurv
          rw [List.find?_cons_of_pos (by simpa using anc r hu hne x hx)]; rfl
      · rw [h.clean r hr hu]; rfl
    have nof : ∀ {r}, ¬ Ours s.S c (.place r) → s.S.flat.pframe r ≠ some (s.S.view c).top := fun hno e => hno ⟨_, htc, e⟩
    refine ⟨fun b y hy ya hno => ?_, fun b y' hy' ya' => ?_, fun r z hz => .inl (by rw [← hP]; exact hz), fun r hr hno => ⟨by rw [hdd], fun x => by rw [same r hr], fun _ => ?_⟩, fun r hr x hx => .inl ⟨hP ▸ hr, by rw [← same r (hP ▸ hr)]; exact hx⟩, hpnn, hL, nofun, fun b hb _ => hlife b hb, fun hcl r hr hu => ?_, nofun⟩
    · -- what another context holds
      have hsv : Survives (s.S.view c) (s.S.view c).F.tail b := (survives_end hk hpop hy ya).2 fun hu => hno (hu.ours htc)
      refine goes hy hsv fun t ht => ?_
      rcases inside_or q α b with ⟨i, hi, rfl⟩ | hout
      · obtain ⟨z, hz⟩ : ∃ z, q.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hi.2⟩
        obtain ⟨zS, hzS, hza, hrow⟩ := hf.row i z hi.1 hz
        cases hy.symm.trans hzS
        have za := hza.symm.trans ya
        obtain ⟨-, k₂, -, k₄, k₅, -⟩ := hrow za
        have hl : q.Lent i := by
          refine ⟨hsolo, ?_⟩
          rw [hz]
          have hll := hlo i hi.2 hi.1 z hz za
          cases hh : z.holder with
          | frame n =>
            rw [hh] at k₄
            refine ⟨za, n, by rw [hh]; rfl, fun e => ?_⟩
            subst e
            exact hno (by rw [show y.holder = .frame (s.S.view c).top from k₄]; exact htc)
          | place k =>
            rw [hh] at hll k₄
            exact absurd (by rw [show y.holder = .place (π k) from k₄]; exact h.homes (hf.holders i k z hi.1 hz hh) hll) hno
        rw [k₂] at ht
        obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.1 ht
        exact role t₀ (k₅ t₀ ht₀) ((hbq i hi.2 hi.1 z hz za).1.1 hl t₀ ht₀) ((hk.1.2.1.1.2.1 _ y _ hy (k₂.trans (by rw [ht₀]; rfl))).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩)
      · exact orig hy ya hout t ht
    · -- what is active after it
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((hA b).symm.trans hy')
      have hsv := exitG_active ya'
      have ya := act hy hsv
      by_cases hall : ∀ t, y.origin = some t → Survives (s.S.view c) (s.S.view c).F.tail t
      · have := goes hy hsv hall
        rw [hy'] at this; rw [hy, Option.some.inj this]; exact .inl rfl
      · refine .inr ?_
        rcases inside_or q α b with ⟨i, hi, rfl⟩ | hout
        rotate_left
        · exact absurd (fun t ht => orig hy ya hout t ht) hall
        obtain ⟨z, hz⟩ : ∃ z, q.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hi.2⟩
        obtain ⟨zS, hzS, hza, hrow⟩ := hf.row i z hi.1 hz
        cases hy.symm.trans hzS
        have za := hza.symm.trans ya
        obtain ⟨-, k₂, -, k₄, k₅, -⟩ := hrow za
        have hno : ¬ ∀ t ∈ z.origin, q.outlasts t := fun h' => hall fun t ht => by
          rw [k₂] at ht
          obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.1 ht
          exact role t₀ (k₅ t₀ ht₀) (h' t₀ ht₀) ((hk.1.2.1.1.2.1 _ y _ hy (k₂.trans (by rw [ht₀]; rfl))).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩)
        have hb := hbq i hi.2 hi.1 z hz za
        have ho := (sv₂ i hi ⟨y, hy, ya⟩).1 hsv
        obtain ⟨j, hj, e⟩ := hcov i hi.2 ho
        have hhold : (exitG (s.S.view c) (s.S.view c).F.tail (α i) y).holder = y.holder := by unfold exitG; split <;> (try split) <;> rfl
        have horg : ∀ x, (exitG (s.S.view c) (s.S.view c).F.tail (α i) y).origin = some x → ∃ t₁ < q.A.length, x = α t₁ ∧ (t₁ < q.ext ∨ ¬ q.Lent t₁) ∧ (t₁ < q.ext ∨ q.Inner t₁) := fun x hx => by
          obtain ⟨m₁, m₄⟩ := hrows j hj _ (List.getElem?_eq_getElem hj) z (e ▸ hz)
          have n₅ := ((m₄ (m₁.1.2 (e ▸ ho))).2.2 (e ▸ hi.1)).2
          unfold Pat.regainsOrg at n₅
          split at n₅
          · rename_i t₀ t₁ hzo _
            obtain ⟨a₁, a₂⟩ := n₅
            rw [e] at a₂
            obtain ⟨a₃, -⟩ := hf.first hk hstk nofun _ _ (Nat.lt_succ_self _) hi.1 ⟨z, hz, za⟩ _ a₂
            unfold exitG at hx
            rw [ite_eq_left hsv, k₂, hzo] at hx
            have hx : firstSurv (s.S.view c) (s.S.view c).F.tail ((s.S.view c).ancs (α i)) = some x := hx
            have hx := a₃.symm.trans hx
            refine ⟨ia.getD t₁ 0, (hch t₁ a₁).1, (Option.some.inj hx).symm, hb.1.2 _ a₂, ?_⟩
            rcases Nat.lt_or_ge (ia.getD t₁ 0) q.ext with h' | h'
            · exact .inl h'
            · exact .inr ⟨h', (hch t₁ a₁).1⟩
          · exact n₅.elim
        refine ⟨fun x hx => .inl ?_, ?_⟩
        · obtain ⟨t₁, ht₁, rfl, hnl, h₁⟩ := horg x hx
          have hx₁ : s'.S.flat.Active (α t₁) := (Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs).1.2.1.1.2.1 _ _ _ hy' hx |>.elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya'⟩
          obtain ⟨v, hv, va⟩ := hx₁
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ((hA _).symm.trans (show s'.S.A[α t₁]? = some v from hv))
          have hsu := exitG_active va
          have ua := act hu hsu
          refine ⟨u, hu, ua, ?_⟩
          rcases h₁ with h₁ | h₁
          · obtain ⟨u', hu', ⟨-, uh, -⟩, -⟩ := hroots t₁ h₁
            cases hu.symm.trans hu'
            rw [uh]; exact hgm
          · -- an inner role that survives and is an origin of a role of the caller
            exact Classical.byContradiction fun hno' => by
              obtain ⟨v₁, hv₁⟩ : ∃ z, q.A[t₁]? = some z := ⟨_, List.getElem?_eq_getElem ht₁⟩
              obtain ⟨u', hu', hua, hr'⟩ := hf.row t₁ v₁ h₁.1 hv₁
              cases hu.symm.trans hu'
              have va₁ := hua.symm.trans ua
              obtain ⟨-, -, -, q₄, -⟩ := hr' va₁
              have hll := hlo t₁ ht₁ h₁.1 v₁ hv₁ va₁
              cases hh : v₁.holder with
              | place k => rw [hh] at hll q₄; exact hno' (by rw [show u.holder = .place (π k) from q₄]; exact h.homes (hf.holders t₁ k v₁ h₁.1 hv₁ hh) hll)
              | frame n =>
                exact hnl.resolve_left (Nat.not_lt.2 h₁.1) ⟨hsolo, by rw [hv₁]; exact ⟨va₁, n, by rw [hh]; rfl, fun e => by subst e; rw [hh] at q₄; exact hno' (by rw [show u.holder = .frame (s.S.view c).top from q₄]; exact htc)⟩⟩
        · rw [hhold]
          have hno₂ := hb.2
          cases hh : z.holder with
          | place k =>
            rw [hh] at hno₂ k₄
            rw [show y.holder = .place (π k) from k₄]
            have hk₀ := hf.holders i k z hi.1 hz hh
            have hll := hlo i hi.2 hi.1 z hz za
            rw [hh] at hll
            refine .inl ⟨h.homes hk₀ hll, hf.right hk (in_ext hin) hk₀ ((hno₂.resolve_left hno).resolve_left fun e => ?_)⟩
            exact ho.elim (fun e' => absurd e' (Nat.not_lt.2 hi.1)) fun ⟨y₁, e₁, _, h₁⟩ => by cases hz.symm.trans e₁; rw [hh] at h₁; exact h₁ e
          | frame n =>
            exact absurd (fun t ht => hb.1.1 ⟨hsolo, by rw [hz]; exact ⟨za, n, by rw [hh]; rfl, ho.elim (fun e' => absurd e' (Nat.not_lt.2 hi.1)) fun ⟨y₁, e₁, _, h₁⟩ => by cases hz.symm.trans e₁; rw [hh] at h₁; exact h₁.2⟩⟩ t ht) hno
    · have hv := hV r fun _ _ => nof hno
      exact ⟨fun e => by rw [hI]; exact e, fun e => by rw [hv]; exact e, fun _ => ⟨by rw [hI], hv⟩⟩
    · have hr₀ : r < s.S.P.length := hP ▸ hr
      by_cases hu₀ : s.S.flat.Usable r
      · have hne : s.S.flat.pframe r = some (s.S.view c).top := Classical.byContradiction fun hne => hu ((hus r).2 ⟨hu₀, hne⟩)
        obtain ⟨k, hk', rfl, hp⟩ := hf.framed (pframe_iff.1 hne)
        rw [same _ hr₀]
        exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          obtain ⟨j, hj, -⟩ := ((hf.deps k hk').1 x).1 hx
          rw [lost hk' (pframe_iff.2 hp)] at hj; cases hj
      · rw [same r hr₀]; exact hcl r hr₀ hu₀

end

end Ern.Corpus.ControlFlow.Roles
