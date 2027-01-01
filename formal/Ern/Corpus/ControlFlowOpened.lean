import Ern.Corpus.ControlFlowCarried

/-!
# Control flow corpus: a shape added to a pattern of roles (test module)

An O6 and an O14 create places and root authorities (S1 §71, §72). `Fit.extend`: the state after it contains the pattern with the same shape added, whose places and roots take the next roles.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-! ## The added places -/

/-- The places `P`, then the shape `s`, owned by `hd`. -/
def grafts (P : List Place) (hd : Holder) (s : UnitShape) : List Place := P ++ s.map fun e => ⟨e.1.map (P.length + ·), hd, e.2⟩

/-- The elements of the shape without parent, in order. -/
def tops (s : UnitShape) : List Nat := (List.range s.length).filter fun i => (s.up i).isNone

/-- Each parent of the shape is an earlier element. -/
def Upward (s : UnitShape) : Prop := ∀ i < s.length, ∀ j ∈ s.up i, j < i

instance (s : UnitShape) : Decidable (Upward s) := by unfold Upward; infer_instance

section
variable {P : List Place} {hd : Holder} {s : UnitShape}

theorem grafts_len : (grafts P hd s).length = P.length + s.length := by simp [grafts]

theorem grafts_old {q : Nat} (hq : q < P.length) : (grafts P hd s)[q]? = P[q]? := List.getElem?_append_left hq

theorem grafts_new {i : Nat} : (grafts P hd s)[P.length + i]? = (s[i]?).map fun e => ⟨e.1.map (P.length + ·), hd, e.2⟩ := by
  unfold grafts; rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map]

theorem grafts_parent_old {q : Nat} (hq : q < P.length) : parentOf (grafts P hd s) q = parentOf P q := by unfold parentOf; rw [grafts_old hq]

theorem grafts_parent_new {i : Nat} : parentOf (grafts P hd s) (P.length + i) = (s.up i).map (P.length + ·) := by
  unfold parentOf UnitShape.up; rw [grafts_new]; cases s[i]? <;> rfl

theorem grafts_down (hP : ∀ q r, parentOf P q = some r → r < q) (hs : Upward s) : ∀ q r, parentOf (grafts P hd s) q = some r → r < q := by
  intro q r h
  rcases Nat.lt_or_ge q P.length with hq | hq
  · exact hP q r (by rwa [grafts_parent_old hq] at h)
  · obtain ⟨i, rfl⟩ : ∃ i, q = P.length + i := ⟨q - P.length, by omega⟩
    rw [grafts_parent_new] at h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    have hi : i < s.length := by unfold UnitShape.up at hj; obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hj; exact lt_of_getElem? hx
    have := hs i hi j hj; omega

/-- The next roles take the next identities. -/
def onto (α : Nat → Nat) (n a : Nat) : Nat → Nat := fun i => if i < n then α i else a + (i - n)

theorem onto_old {α : Nat → Nat} {n a i : Nat} (h : i < n) : onto α n a i = α i := ite_eq_left h
theorem onto_new {α : Nat → Nat} {n a i : Nat} : onto α n a (n + i) = a + i := by unfold onto; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem old_or_new (n i : Nat) : i < n ∨ ∃ j, i = n + j := by
  rcases Nat.lt_or_ge i n with h | h
  · exact .inl h
  · exact .inr ⟨i - n, by omega⟩

/-- The places of the pattern with the shape are those of the state with the shape. -/
theorem Sites.extend {P Q : List Place} {π : Nat → Nat} (h : Sites P π Q) (hb : ∀ q r, parentOf Q q = some r → r < q) (hd hd' : Holder) (hs : Upward s) : Sites (grafts P hd s) (onto π P.length Q.length) (grafts Q hd' s) where
  len q hq := by
    rw [grafts_len] at hq ⊢
    rcases old_or_new P.length q with h' | ⟨i, rfl⟩
    · rw [onto_old h']; have := h.len q h'; omega
    · rw [onto_new]; omega
  inj q hq r hr e := by
    rcases old_or_new P.length q with h₁ | ⟨i, rfl⟩ <;> rcases old_or_new P.length r with h₂ | ⟨j, rfl⟩
    · rw [onto_old h₁, onto_old h₂] at e; exact h.inj q h₁ r h₂ e
    · rw [onto_old h₁, onto_new] at e; have := h.len q h₁; omega
    · rw [onto_old h₂, onto_new] at e; have := h.len r h₂; omega
    · rw [onto_new, onto_new] at e; omega
  down := grafts_down h.down hs
  parent q hq t hp := by
    rcases old_or_new P.length q with h₁ | ⟨i, rfl⟩
    · rw [grafts_parent_old h₁] at hp
      rw [onto_old h₁, grafts_parent_old (h.len q h₁), h.parent q h₁ t hp, onto_old (Nat.lt_trans (h.down q t hp) h₁)]
    · rw [grafts_parent_new] at hp
      rw [onto_new, grafts_parent_new]
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
      rw [hj, onto_new]; rfl
  roots q hq hp k hk e := by
    rcases old_or_new P.length q with h₁ | ⟨i, rfl⟩
    · rw [grafts_parent_old h₁] at hp
      rw [onto_old h₁, grafts_parent_old (h.len q h₁)] at e
      rcases old_or_new P.length k with h₂ | ⟨j, rfl⟩
      · rw [onto_old h₂] at e; exact h.roots q h₁ hp k h₂ e
      · rw [onto_new] at e; have := hb _ _ e; have := h.len q h₁; omega
    · rw [grafts_parent_new] at hp
      rw [onto_new, grafts_parent_new, Option.map_eq_none_iff.1 hp] at e; cases e
  kids r q hq hr := by
    have hlr := parent_in hr
    rw [grafts_len] at hlr hq
    rcases old_or_new Q.length r with h₁ | ⟨i, rfl⟩
    · rw [grafts_parent_old h₁] at hr
      rcases old_or_new P.length q with h₂ | ⟨j, rfl⟩
      · rw [onto_old h₂] at hr
        obtain ⟨k, hk, rfl⟩ := h.kids r q h₂ hr
        exact ⟨k, by rw [grafts_len]; omega, (onto_old hk).symm⟩
      · -- an old place has no new parent
        exfalso
        rw [onto_new] at hr
        have := hb _ _ hr; omega
    · exact ⟨P.length + i, by rw [grafts_len]; omega, onto_new.symm⟩

/-! ## The pattern with the shape -/

/-- The pattern with the shape `s`, owned by `hd`: its places are `Uninit`, and each of its tops has a root authority with `hd`. -/
def Pat.extend (p : Pat) (hd : Holder) (s : UnitShape) : Pat := { p with
  A := p.A ++ (tops s).map fun i => ⟨.modify, none, footprint (grafts p.P hd s) (p.P.length + i), hd, true⟩
  P := grafts p.P hd s
  I := p.I ++ List.replicate s.length .uninit
  D := p.D ++ List.replicate s.length []
  dead := p.dead ++ List.replicate s.length false }

/-- The lists of the pattern have one entry for each place, and its authorities cover places of the pattern. -/
def Pat.neat (p : Pat) : Prop := p.I.length = p.P.length ∧ p.D.length = p.P.length ∧ p.dead.length = p.P.length ∧ ∀ y ∈ p.A, ∀ k ∈ y.footprint, k < p.P.length

instance (p : Pat) : Decidable p.neat := by unfold Pat.neat; infer_instance

theorem getD_grown {β : Type} {l : List β} {n m q : Nat} {d : β} (hl : l.length = n) : (l ++ List.replicate m d).getD q d = if q < n then l.getD q d else d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left (hl ▸ h)]
  · rename_i h
    rw [List.getElem?_append_right (by omega)]
    by_cases hq : q - l.length < m
    · rw [List.getElem?_replicate]; simp [hq]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- **A shape added to the state is added to the pattern** (S1 §71–§72, effects). -/
theorem Fit.extend {p : Pat} {α π : Nat → Nat} {S S' : SC} {c : Nat} (h : Fit p α π S c) (hk : KInvCA S) (hn : p.neat) {hd hd' : Holder} {s : UnitShape} (hs : Upward s) (hi : Image π (S.view c).top hd hd') (h₁ : ∀ n, hd = .frame n → n = 1) (h₂ : ∀ q, hd = .place q → q < p.P.length)
    (hP : S'.P = grafts S.P hd' s) (hA : S'.A = S.A ++ (tops s).map fun i => ⟨.modify, none, footprint (grafts S.P hd' s) (S.P.length + i), hd', true⟩)
    (hI : ∀ l, S'.I l = if S.P.length ≤ l then .uninit else S.I l) (hD : ∀ l, S'.D l = if S.P.length ≤ l then [] else S.D l) (hdd : ∀ l, S'.dead l = if S.P.length ≤ l then false else S.dead l)
    (hfr : S'.frames = S.frames) (htop : (S'.view c).top = (S.view c).top) (hpn : S'.pins = S.pins) (hpl : ∀ x ∈ S.pins, ∀ l ∈ x.leaves, l < S.P.length) (hlow : ∀ r < S.P.length, ∀ x ∈ S.D r, x < S.A.length) :
    Fit (p.extend hd s) (onto α p.A.length S.A.length) (onto π p.P.length S.P.length) S' c := by
  have hw : WF3 S.flat := hk.1.1.2
  have hsites := h.sites.extend (parents_before hw) hd hd' hs
  have hdown := grafts_down (hd := hd') (parents_before hw) hs
  have lP : (p.extend hd s).P.length = p.P.length + s.length := grafts_len
  have lA : (p.extend hd s).A.length = p.A.length + (tops s).length := by simp [Pat.extend]
  have lSA : S'.A.length = S.A.length + (tops s).length := by rw [hA]; simp
  have oldP : ∀ {q : Nat}, q < S.P.length → S'.P[q]? = S.P[q]? := fun hq => by rw [hP]; exact grafts_old hq
  have oldA : ∀ {b : Nat}, b < S.A.length → S'.A[b]? = S.A[b]? := fun hb => by rw [hA]; exact List.getElem?_append_left hb
  have oldp : ∀ {q : Nat}, q < p.P.length → (p.extend hd s).P[q]? = p.P[q]? := fun hq => grafts_old hq
  have olda : ∀ {i : Nat}, i < p.A.length → (p.extend hd s).A[i]? = p.A[i]? := fun hi => List.getElem?_append_left hi
  have newA : ∀ {j : Nat}, S'.A[S.A.length + j]? = ((tops s)[j]?).map fun i => ⟨.modify, none, footprint (grafts S.P hd' s) (S.P.length + i), hd', true⟩ := fun {j} => by
    rw [hA, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map]
  have newa : ∀ {j : Nat}, (p.extend hd s).A[p.A.length + j]? = ((tops s)[j]?).map fun i => ⟨.modify, none, footprint (grafts p.P hd s) (p.P.length + i), hd, true⟩ := fun {j} => by
    show (p.A ++ _)[_]? = _
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map]
  have uf : ∀ {q}, S.flat.Usable q → S'.flat.Usable q := fun {q} hu => by
    induction hu with
    | frame hp hd ho hf => exact .frame ((oldP (lt_of_getElem? hp)).trans hp) ((hdd _).trans ((ite_eq_right (Nat.not_le.2 (lt_of_getElem? hp))).trans hd)) ho (by show _ ∈ S'.frames; rw [hfr]; exact hf)
    | place hp hd ho _ ih => exact .place ((oldP (lt_of_getElem? hp)).trans hp) ((hdd _).trans ((ite_eq_right (Nat.not_le.2 (lt_of_getElem? hp))).trans hd)) ho ih
  have ub : ∀ {q}, q < S.P.length → S'.flat.Usable q → S.flat.Usable q := fun {q} hq hu => Ern.MemoryModel.Refinement.usable_old hw (fun _ h => oldP h) (fun q h => (hdd q).trans (ite_eq_right (Nat.not_le.2 h))) (fun f _ hf => by rw [show S'.flat.F = S'.frames from rfl, hfr] at hf; exact hf) q hq hu
  have fr : ∀ {q}, S.flat.Usable q → S'.flat.pframe q = S.flat.pframe q := fun {q} hu => by
    obtain ⟨g, hg, -⟩ := hu.frameOf
    have : FrameOf S'.flat q g := by
      induction hg with
      | frame hp ho => exact .frame ((oldP (lt_of_getElem? hp)).trans hp) ho
      | place hp ho _ ih =>
        refine .place ((oldP (lt_of_getElem? hp)).trans hp) ho (ih ?_)
        cases hu with
        | frame hp' _ ho' => cases (show S.P[_]? = _ from hp).symm.trans hp'; rw [ho] at ho'; cases ho'
        | place hp' _ ho' hu' => cases (show S.P[_]? = _ from hp).symm.trans hp'; rw [ho] at ho'; cases ho'; exact hu'
    exact (pframe_iff.2 this).trans (pframe_iff.2 hg).symm
  have act : ∀ {b}, S.flat.Active b → S'.flat.Active b := fun ⟨y, hy, ya⟩ => ⟨y, (oldA (lt_of_getElem? hy)).trans hy, ya⟩
  have im : ∀ {x x' : Holder}, (∀ q, x = .place q → q < p.P.length) → Image π (S.view c).top x x' → Image (onto π p.P.length S.P.length) (S'.view c).top x x' := fun {x x'} hx hi => by
    rw [htop]
    cases x with
    | frame => exact hi
    | place q => show x' = .place (onto _ _ _ q); rw [onto_old (hx q rfl)]; exact hi
  have hil : ∀ q, hd' = .place q → q < S.P.length := fun q e => by
    cases hh : hd with
    | frame n => obtain rfl := h₁ n hh; rw [hh] at hi; have hi : hd' = .frame _ := hi; rw [hi] at e; cases e
    | place r => rw [hh] at hi; have hi : hd' = .place (π r) := hi; rw [hi] at e; cases e; exact h.lenP r (h₂ r hh)
  have inn : ∀ {i}, p.Inner i → (p.extend hd s).Inner i := fun hi => ⟨hi.1, by rw [lA]; have := hi.2; omega⟩
  -- an outside authority is an old one, outside before
  have out : ∀ {b}, b < S'.A.length → (∀ i, (p.extend hd s).Inner i → b ≠ onto α p.A.length S.A.length i) → p.ext ≤ p.A.length → b < S.A.length ∧ ∀ i, p.Inner i → b ≠ α i := fun {b} hb hn he => by
    have hlt : b < S.A.length := by
      rcases old_or_new S.A.length b with h | ⟨j, rfl⟩
      · exact h
      · exact absurd onto_new.symm (hn (p.A.length + j) ⟨show p.ext ≤ _ by omega, by rw [lA]; omega⟩)
    exact ⟨hlt, fun i hi e => hn i (inn hi) (by rw [onto_old hi.2]; exact e)⟩
  have hext : p.ext ≤ p.A.length := by
    rcases Nat.lt_or_ge p.A.length p.ext with h' | h'
    · exact absurd (h.extern p.A.length h').1 (Nat.lt_irrefl _)
    · exact h'
  have lent : ∀ {i}, i < p.A.length → p.Lent i → (p.extend hd s).Lent i := fun hi hl => ⟨hl.1, by rw [olda hi]; exact hl.2⟩
  have anc : ∀ {b}, b < S.A.length → S'.flat.ancs b = S.flat.ancs b := fun hb =>
    ancs_prefix (t := S.flat) (t' := S'.flat) (fun i hi => by unfold S3.org; rw [show S'.flat.A[i]? = S.flat.A[i]? from oldA hi]) hb
  exact {
    base := fun hb o ho i hi => by
      obtain ⟨h₃, -⟩ := h.extern o ho
      rw [onto_old h₃, anc (h.lenA o h₃)]
      rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
      · rw [onto_old h']; exact h.base hb o ho i ⟨hi.1, h'⟩
      · rw [onto_new]; intro hm; have := chain_lt hm; have := h.lenA o h₃; omega
    down := ⟨fun i x hx => (by
        unfold S3.org at hx
        obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
        have hy : (p.extend hd s).A[i]? = some y := hy
        rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
        · rw [olda h'] at hy
          exact h.down.1 i x (by unfold S3.org; rw [show p.s.A[i]? = some y from hy]; exact hx)
        · rw [newa] at hy
          obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hy
          cases hx), hsites.down⟩
    lenA := fun i hi => by
      rw [lA] at hi; rw [lSA]
      rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
      · rw [onto_old h']; have := h.lenA i h'; omega
      · rw [onto_new]; omega
    injA := fun i hi j hj e => by
      rcases old_or_new p.A.length i with h₃ | ⟨x, rfl⟩ <;> rcases old_or_new p.A.length j with h₄ | ⟨y, rfl⟩
      · rw [onto_old h₃, onto_old h₄] at e; exact h.injA i h₃ j h₄ e
      · rw [onto_old h₃, onto_new] at e; have := h.lenA i h₃; omega
      · rw [onto_old h₄, onto_new] at e; have := h.lenA j h₄; omega
      · rw [onto_new, onto_new] at e; omega
    lenP := by rw [hP]; exact hsites.len
    injP := hsites.inj
    extern := fun i hi => by
      obtain ⟨h₃, h₄⟩ := h.extern i hi
      exact ⟨by rw [lA]; omega, by rw [onto_old h₃]; exact act h₄⟩
    row := by
      intro i y hx hy
      rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
      · rw [olda h'] at hy
        obtain ⟨z, hz, hza, hr⟩ := h.row i y hx hy
        refine ⟨z, by rw [onto_old h', oldA (lt_of_getElem? hz)]; exact hz, hza, fun ya => ?_⟩
        obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hr ya
        refine ⟨k₁, k₂.trans ?_, k₃, im (fun q e => h.holders i q y hx hy e) k₄, fun o ho => by rw [lA]; have := k₅ o ho; omega, fun l => (k₆ l).trans ⟨?_, ?_⟩⟩
        · cases ho : y.origin with
          | none => rfl
          | some o => show some _ = some _; rw [onto_old (k₅ o ho)]
        · rintro ⟨k, m₁, m₂, m₃⟩; exact ⟨k, m₁, by rw [lP]; omega, by rw [onto_old m₂]; exact m₃⟩
        · rintro ⟨k, m₁, m₂, m₃⟩
          have m₄ : k < p.P.length := hn.2.2.2 y (List.mem_of_getElem? hy) k m₁
          exact ⟨k, m₁, m₄, by rw [onto_old m₄] at m₃; exact m₃⟩
      · rw [newa] at hy
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
        have htl : t < s.length := by have := List.mem_of_getElem? ht; unfold tops at this; exact List.mem_range.1 (List.mem_filter.1 this).1
        refine ⟨⟨.modify, none, footprint (grafts S.P hd' s) (S.P.length + t), hd', true⟩, by rw [onto_new, newA, ht]; rfl, rfl, fun _ => ⟨rfl, rfl, fun n e => .inl (h₁ n e), im h₂ hi, nofun, fun l => ?_⟩⟩
        have := hsites.region hdown (q := p.P.length + t) (by rw [grafts_len]; omega) (l := l)
        rw [onto_new] at this
        exact this.trans ⟨fun ⟨k, m₁, m₂⟩ => ⟨k, m₁, region_lt m₁, m₂⟩, fun ⟨k, m₁, _, m₂⟩ => ⟨k, m₁, m₂⟩⟩
    spot := by
      intro q r hr
      rcases old_or_new p.P.length q with h' | ⟨i, rfl⟩
      · rw [oldp h'] at hr
        obtain ⟨z, hz, k₁, k₂, k₃, k₄⟩ := h.spot q r hr
        have hl := lt_of_getElem? hz
        refine ⟨z, by rw [onto_old h', oldP hl]; exact hz, ?_, im (fun o e => h.owners q o r hr e) k₂, ?_, fun hx => ?_⟩
        · rcases k₁ with k₁ | ⟨k₀, k₁, k₅⟩
          · refine .inl (k₁.trans ?_)
            cases hp : r.parent with
            | none => rfl
            | some t =>
              have : t < q := h.down.2 q t (by unfold parentOf; rw [hr]; exact hp)
              show some _ = some _; rw [onto_old (by omega)]
          · refine .inr ⟨k₀, k₁, fun k hk' e => ?_⟩
            rcases old_or_new p.P.length k with h₂ | ⟨j, rfl⟩
            · rw [onto_old h₂] at e; exact k₅ k h₂ e
            · rw [onto_new] at e
              have := parents_before hw _ _ (show parentOf S.P (π q) = some (S.P.length + j) by unfold parentOf; rw [hz]; exact e)
              omega
        · rw [onto_old h', hdd, ite_eq_right (by omega), k₃]
          show p.dead.getD q false = (p.dead ++ _).getD q false
          rw [getD_grown hn.2.2.1, ite_eq_left h']
        · obtain ⟨m₁, m₂, m₃⟩ := k₄ hx
          rw [onto_old h', htop]
          refine ⟨uf m₁, by rw [fr m₁]; exact m₂, fun k hk' e => ?_⟩
          rcases old_or_new p.P.length k with h'' | ⟨t, rfl⟩
          · rw [onto_old h''] at e; exact m₃ k h'' e
          · rw [onto_new] at e
            have := hw.owners.2.1 _ _ _ hz e
            have : S.P.length + t < S.P.length := this
            omega
      · have hr : (grafts p.P hd s)[p.P.length + i]? = some r := hr
        rw [grafts_new] at hr
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hr
        refine ⟨⟨e.1.map (S.P.length + ·), hd', e.2⟩, by rw [onto_new, hP, grafts_new, he]; rfl, ?_, im h₂ hi, ?_, fun ⟨n, e₁, e₂⟩ => absurd (h₁ n e₁) e₂⟩
        · refine .inl ?_
          show e.1.map _ = (e.1.map _).map _
          cases e.1 with
          | none => rfl
          | some j => show some _ = some _; rw [onto_new]
        · rw [onto_new, hdd, ite_eq_left (Nat.le_add_right ..)]
          show false = (p.dead ++ _).getD _ false
          rw [getD_grown hn.2.2.1, ite_eq_right (by omega)]
    owners := fun q o r hr ho => by
      rw [lP]
      rcases old_or_new p.P.length q with h' | ⟨i, rfl⟩
      · rw [oldp h'] at hr; have := h.owners q o r hr ho; omega
      · have hr : (grafts p.P hd s)[p.P.length + i]? = some r := hr
        rw [grafts_new] at hr
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hr
        have := h₂ o ho; omega
    holders := fun i q y hx hy hh => by
      rw [lP]
      rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
      · rw [olda h'] at hy; have := h.holders i q y hx hy hh; omega
      · rw [newa] at hy
        obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hy
        have := h₂ q hh; omega
    kids := by rw [hP]; exact hsites.kids
    order := fun q r t hq hr hlt => by
      have hq : parentOf (grafts p.P hd s) q = some t := hq
      have hr : parentOf (grafts p.P hd s) r = some t := hr
      rcases old_or_new p.P.length q with h₃ | ⟨i, rfl⟩ <;> rcases old_or_new p.P.length r with h₄ | ⟨j, rfl⟩
      · rw [onto_old h₃, onto_old h₄]; rw [grafts_parent_old h₃] at hq; rw [grafts_parent_old h₄] at hr; exact h.order q r t hq hr hlt
      · rw [onto_old h₃, onto_new]; have := h.lenP q h₃; omega
      · omega
      · rw [onto_new, onto_new]; omega
    init := fun q hq hl => by
      have hv : (p.extend hd s).s.I q = if q < p.P.length then p.s.I q else .uninit := getD_grown hn.1
      rw [hv, hI]
      rcases old_or_new p.P.length q with h' | ⟨i, rfl⟩
      · have := h.lenP q h'
        rw [onto_old h', ite_eq_left h', ite_eq_right (by omega)]
        refine h.init q h' fun r hr hp => hl r ?_ ?_
        · rw [lP]; omega
        · show parentOf (grafts p.P hd s) r = _; rw [grafts_parent_old hr]; exact hp
      · rw [onto_new, ite_eq_right (show ¬ p.P.length + i < p.P.length by omega), ite_eq_left (Nat.le_add_right ..)]
    deps := fun q hq => by
      have hv : (p.extend hd s).s.D q = if q < p.P.length then p.s.D q else [] := getD_grown hn.2.1
      rw [hv, hD, lA]
      rcases old_or_new p.P.length q with h' | ⟨i, rfl⟩
      · have := h.lenP q h'
        rw [onto_old h', ite_eq_left h', ite_eq_right (by omega)]
        obtain ⟨m₁, m₂⟩ := h.deps q h'
        exact ⟨fun x => (m₁ x).trans ⟨fun ⟨k, hk', e⟩ => ⟨k, hk', (onto_old (m₂ k hk')).trans e⟩, fun ⟨k, hk', e⟩ => ⟨k, hk', (onto_old (m₂ k hk')).symm.trans e⟩⟩, fun k hk' => by have := m₂ k hk'; omega⟩
      · rw [onto_new, ite_eq_right (show ¬ p.P.length + i < p.P.length by omega), ite_eq_left (Nat.le_add_right ..)]
        exact ⟨fun x => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩, nofun⟩
    pins := fun q hq => by
      show S'.pins.any _ = false
      rw [hpn]
      rcases old_or_new p.P.length q with h' | ⟨i, rfl⟩
      · rw [onto_old h']; exact h.pins q h'
      · rw [onto_new]
        refine List.any_eq_false.2 fun x hx hc => ?_
        simp only [Bool.and_eq_true] at hc
        have := hpl x hx (S.P.length + i) (by simpa using hc.2)
        omega
    shut := fun b y hy ya hn' => by
      obtain ⟨hlt, ho⟩ := out (lt_of_getElem? hy) hn' hext
      rw [oldA hlt] at hy
      obtain ⟨k₁, k₂, k₃⟩ := h.shut b y hy ya ho
      refine ⟨fun x hx i hi e => ?_, by rw [htop]; exact k₂, fun q hq e => ?_⟩
      · rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
        · rw [onto_old h'] at e; exact lent h' (k₁ x hx i ⟨hi.1, h'⟩ e)
        · rw [onto_new] at e; have := hw.origins b y x hy hx; omega
      · rcases old_or_new p.P.length q with h' | ⟨j, rfl⟩
        · rw [onto_old h'] at e; exact k₃ q h' e
        · rw [onto_new] at e
          have := hw.holders b y hy ya
          rw [e] at this
          have := this.lt
          have : S.P.length + j < S.P.length := this
          omega
    apart := fun r z hz hn' => by
      have hlt : r < S.P.length := by
        rcases old_or_new S.P.length r with h' | ⟨j, rfl⟩
        · exact h'
        · have := lt_of_getElem? hz
          rw [hP, grafts_len] at this
          exact absurd onto_new.symm (hn' (p.P.length + j) (by rw [lP]; omega))
      rw [oldP hlt] at hz
      obtain ⟨k₁, k₂, k₃⟩ := h.apart r z hz fun q hq e => hn' q (by rw [lP]; omega) (by rw [onto_old hq]; exact e)
      refine ⟨by rw [htop]; exact k₁, fun q hq e => ?_, fun x hx i hi e => ?_⟩
      · rcases old_or_new p.P.length q with h' | ⟨j, rfl⟩
        · rw [onto_old h'] at e; exact k₂ q h' e
        · rw [onto_new] at e
          have := hw.owners.2.1 _ _ _ hz e
          have : S.P.length + j < S.P.length := this
          omega
      · rw [hD, ite_eq_right (by omega)] at hx
        rcases old_or_new p.A.length i with h' | ⟨j, rfl⟩
        · rw [onto_old h'] at e; exact lent h' (k₃ x hx i ⟨hi.1, h'⟩ e)
        · rw [onto_new] at e
          have := hlow r hlt x hx
          omega }

end

end Ern.Corpus.ControlFlow.Roles
