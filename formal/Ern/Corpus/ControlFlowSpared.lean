import Ern.Corpus.ControlFlowEntered
import Ern.Corpus.ControlFlowCarried

/-!
# Control flow corpus: what an operation on roles leaves as it is (test module)

`Spares`: the authorities and the places that are no role are the same after it, with their contents. It is what a public contract says of the rest of the state of its caller (B4.3, "Outcome relations"; B4.7.2): its own relations are on roles only.

* `Spares.trans`: along several operations, for patterns that grow with new identities only;
* `Here.derive_spares`, `Here.release_spares`, `Here.write_spares`, `Here.stow_spares`, `Here.shift_spares`: the operations of the bodies.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- **What is no role is the same** in `st'` as in `st`: each authority, if it is active, with its record; the owner and the parent of each place; and, for a place that is no role, its dependences, its initialization and its content. -/
structure Spares (p : Pat) (α π : Nat → Nat) (st st' : Shared) : Prop where
  rows : ∀ b y, st.S.A[b]? = some y → Outside p α b → ∃ y', st'.S.A[b]? = some y' ∧ y'.active = y.active ∧ (y.active = true → y' = y)
  spots : ∀ r < st.S.P.length, st'.S.P[r]? = st.S.P[r]?
  cells : ∀ r < st.S.P.length, (∀ k < p.P.length, r ≠ π k) → st'.S.D r = st.S.D r ∧ st'.S.dead r = st.S.dead r ∧ st'.S.I r = st.S.I r ∧ st'.V r = st.V r
  pins : st'.S.pins = st.S.pins

section
variable {p p' : Pat} {α π α' π' : Nat → Nat} {st st' st'' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

theorem Spares.refl : Spares p α π st st := ⟨fun _ y hy _ => ⟨y, hy, rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The roles of `p'` are those of `p`, and identities that `st` does not have. -/
structure Widens (p : Pat) (α π : Nat → Nat) (p' : Pat) (α' π' : Nat → Nat) (st : Shared) : Prop where
  auths : ∀ i, p'.Inner i → (∃ j, p.Inner j ∧ α' i = α j) ∨ st.S.A.length ≤ α' i
  places : ∀ q < p'.P.length, (∃ k < p.P.length, π' q = π k) ∨ st.S.P.length ≤ π' q

theorem Widens.refl : Widens p α π p α π st := ⟨fun i hi => .inl ⟨i, hi, rfl⟩, fun q hq => .inl ⟨q, hq, rfl⟩⟩

theorem Widens.outside (h : Widens p α π p' α' π' st) {b : Nat} (hb : b < st.S.A.length) (ho : Outside p α b) : Outside p' α' b := fun i hi e => by
  rcases h.auths i hi with ⟨j, hj, e'⟩ | hge
  · exact ho j hj (e.trans e')
  · omega

theorem Widens.away (h : Widens p α π p' α' π' st) {r : Nat} (hr : r < st.S.P.length) (ho : ∀ k < p.P.length, r ≠ π k) : ∀ k < p'.P.length, r ≠ π' k := fun q hq e => by
  rcases h.places q hq with ⟨k, hk, e'⟩ | hge
  · exact ho k hk (e.trans e')
  · omega

/-- What two operations leave as it is, one after the other. -/
theorem Spares.trans (h : Spares p α π st st') (h' : Spares p' α' π' st' st'') (hw : Widens p α π p' α' π' st) (hP : st.S.P.length ≤ st'.S.P.length) : Spares p α π st st'' where
  rows b y hy hb := by
    obtain ⟨y₁, h₁, h₂, h₃⟩ := h.rows b y hy hb
    obtain ⟨y₂, h₄, h₅, h₆⟩ := h'.rows b y₁ h₁ (hw.outside (lt_of_getElem? hy) hb)
    exact ⟨y₂, h₄, h₅.trans h₂, fun ya => (h₆ (h₂.trans ya)).trans (h₃ ya)⟩
  spots r hr := (h'.spots r (Nat.lt_of_lt_of_le hr hP)).trans (h.spots r hr)
  cells r hr hn := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.cells r hr hn
    obtain ⟨h₅, h₆, h₇, h₈⟩ := h'.cells r (Nat.lt_of_lt_of_le hr hP) (hw.away hr hn)
    exact ⟨h₅.trans h₁, h₆.trans h₂, h₇.trans h₃, h₈.trans h₄⟩
  pins := h'.pins.trans h.pins

/-- The change of one role in place. -/
theorem spares_set {i : Nat} (hi : p.Inner i) {z : Authority} (hA : st'.S.A = st.S.A.set (α i) z) (hP : st'.S.P = st.S.P) (hdd : st'.S.dead = st.S.dead) (hpn : st'.S.pins = st.S.pins)
    (hc : ∀ r, (∀ k < p.P.length, r ≠ π k) → st'.S.D r = st.S.D r ∧ st'.S.I r = st.S.I r ∧ st'.V r = st.V r) : Spares p α π st st' where
  rows b y hy hb := ⟨y, by rw [hA, List.getElem?_set_ne (Ne.symm (hb i hi))]; exact hy, rfl, fun _ => rfl⟩
  spots r _ := by rw [hP]
  cells r _ hn := have ⟨h₁, h₂, h₃⟩ := hc r hn; ⟨h₁, by rw [hdd], h₂, h₃⟩
  pins := hpn

theorem derive_spares {a q : Nat} {m : Mode} (hs : Succ c (.derive a q m : Demand Θf) st o w st') : Spares p α π st st' := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (deriveEff (st.S.view c) a (region st.S q) m) := hS
  refine ⟨fun b y hy _ => ⟨y, ?_, rfl, fun _ => rfl⟩, fun r _ => by rw [hS]; rfl, fun r _ _ => ⟨by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, congrFun hs.2.2.2.1 r⟩, by rw [hS]; rfl⟩
  rw [hS]; show (st.S.A ++ _)[b]? = _; rw [List.getElem?_append_left (lt_of_getElem? hy)]; exact hy

/-- An O14 changes nothing of what exists (S1 §71). -/
theorem alloc_spares {pr ow : Nat} {s : UnitShape} (hs : Succ c (.alloc pr ow s : Demand Θf) st o w st') : Spares p α π st st' := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (allocEff (st.S.view c) ow (s.at st.S.P.length)) := hS
  have hP : st'.S.P = grafts st.S.P (.place ow) s := by rw [hS]; exact shapeP_grafts _ _ _
  refine ⟨fun b y hy _ => ⟨y, ?_, rfl, fun _ => rfl⟩, fun r hr => by rw [hP]; exact grafts_old hr, fun r hr _ => ⟨?_, ?_, ?_, congrFun hs.2.2.2.1 r⟩, by rw [hS]; rfl⟩
  · rw [hS]; show (st.S.A ++ _)[b]? = _; rw [List.getElem?_append_left (lt_of_getElem? hy)]; exact hy
  all_goals rw [hS]; exact ite_eq_right (show ¬ st.S.P.length ≤ r by omega)

theorem Here.release_spares (h : Here p α π st c) {i : Nat} (hi : p.Inner i) (ha : p.s.Active i) (hs : Succ c (.release (α i) : Demand Θf) st o w st') : Spares p α π st st' := by
  obtain ⟨y, hy, ya⟩ := ha
  obtain ⟨z, hz, hza, hr⟩ := h.fit.row i y hi.1 hy
  obtain ⟨-, -, h₃, h₄, -⟩ := hr ya
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (releaseEff (st.S.view c) (α i)) := hS
  rw [releaseEff_eq (show (st.S.view c).A[α i]? = some z from hz)] at hS
  refine spares_set hi (z := { z with active := false }) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) fun r hn => ⟨?_, by rw [hS]; rfl, congrFun hs.2.2.2.1 r⟩
  rw [hS]
  refine ite_eq_right (show ¬ z.holder = .place r from fun e => ?_)
  cases hh : y.holder with
  | frame n =>
    rcases h₃ n hh with rfl | ⟨-, f, e'⟩
    · rw [hh, e] at h₄; cases (show Holder.place r = .frame _ from h₄)
    · rw [e] at e'; cases e'
  | place q => rw [hh, e] at h₄; cases (show Holder.place r = .place (π q) from h₄); exact hn q (h.fit.holders i q y hi.1 hy hh) rfl

theorem Here.write_spares (h : Here p α π st c) {a q v : Nat} (hq : q < p.P.length) (hl : footprint p.P q = [q]) (hs : Succ c (.write a (π q) [v] : Demand Θf) st o w st') : Spares p α π st st' := by
  have hc := fit_cell h.fit hq hl
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (write3Eff (st.S.view c) (region st.S (π q))) := hS
  refine ⟨fun b y hy _ => ⟨y, by rw [hS]; exact hy, rfl, fun _ => rfl⟩, fun r _ => by rw [hS]; rfl, fun r _ hn => ⟨by rw [hS]; rfl, by rw [hS]; rfl, ?_, ?_⟩, by rw [hS]; rfl⟩
  · rw [hS]; refine ite_eq_right fun hm => ?_
    rw [hc] at hm; exact hn q hq (List.mem_singleton.1 hm)
  · rw [show st'.V r = setContents Θf st.V (region st.S (π q)) [v] r from congrFun hs.2.2.2.1 r, hc]
    simp [setContents, assoc, hn q hq]

theorem Here.stow_spares (h : Here p α π st c) {x a q : Nat} (hx : p.Inner x) (hq : q < p.P.length) (hs : Succ c (.install (α x) a (π q) : Demand Θf) st o w st') : Spares p α π st st' := by
  obtain ⟨z, hz⟩ : ∃ z, st.S.A[α x]? = some z := ⟨_, List.getElem?_eq_getElem (h.fit.lenA x hx.2)⟩
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (storeEff (st.S.view c) (α x) (π q)) := hS
  rw [PreservationAux.storeEff_eq (show (st.S.view c).A[α x]? = some z from hz)] at hS
  refine spares_set hx (z := { z with holder := .place (π q) }) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) fun r hn => ⟨?_, ?_, (succ_install h.stored.1 hs).2.2.2 r (hn q hq)⟩
  · rw [hS]; exact ite_eq_right (hn q hq)
  · rw [hS]; exact ite_eq_right (hn q hq)

/-- An O4 between two roles, if the parts of the first one own no storage. -/
theorem Here.shift_spares (h : Here p α π st c) {i a j b : Nat} (hp : p.shifts i a j b) (hown : ∀ q < p.P.length, ∀ r ∈ p.P[q]?, ¬ heldIn p.P a r.owner) (hs : Succ c (.transfer (α i) (π a) (α j) (π b) : Demand Θf) st o w st') : Spares p α π st st' := by
  obtain ⟨-, -, -, -, h₅⟩ := h.shift hp hs
  obtain ⟨⟨ha, hb, -, -⟩, -⟩ := hp
  have hf := h.fit
  have hk := h.kernel
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (transferEff (st.S.view c) (π a) (π b)) := hS
  -- a place that is held in the source is a role
  have still : ∀ {h' : Holder}, (∀ q < p.P.length, h' ≠ .place (π q)) → ¬ heldIn st.S.P (π a) h' := fun {h'} hn hm => by
    cases h' with
    | frame => exact hm
    | place r => obtain ⟨k, rfl, hk'⟩ := (hf.part hk ha).1 hm; exact hn k hk'.1 rfl
  have part : ∀ {r t}, t < p.P.length → (∀ k < p.P.length, r ≠ π k) → ¬ partOf st.S.P r (π t) := fun ht hn hm => by
    obtain ⟨k, rfl, hk'⟩ := (hf.part hk ht).1 hm; exact hn k hk'.1 rfl
  refine ⟨fun b' y hy hb' => ?_, fun r hr => ?_, fun r hr hn => ⟨?_, by rw [hS]; rfl, ?_, h₅ r (fun k hk' => hn k (region_lt hk')) fun k hk' => hn k (region_lt hk')⟩, by rw [hS]; rfl⟩
  · refine ⟨_, by rw [hS]; exact (transfer_A_get (st.S.view c) _ _ b').trans (by rw [show (st.S.view c).A[b']? = some y from hy]; rfl), by dsimp only; split <;> rfl, fun ya => ?_⟩
    exact ite_eq_right (still (hf.shut b' y hy ya hb').2.2)
  · rw [hS]
    refine (transfer_P_get (st.S.view c) _ _ r).trans ?_
    show ((st.S.P[r]?).map _) = _
    rw [List.getElem?_eq_getElem hr]
    refine congrArg some (ite_eq_right fun hm => ?_)
    by_cases hin : ∃ k < p.P.length, r = π k
    · obtain ⟨k, hk', rfl⟩ := hin
      obtain ⟨z, hz, -, hi, -, hx⟩ := hf.spot k _ (List.getElem?_eq_getElem hk')
      cases (List.getElem?_eq_getElem hr).symm.trans hz
      rcases (image_moves hf hk ha hb (fun t e => hf.owners k t _ (List.getElem?_eq_getElem hk') e) hi).1.1 hm with h₁ | ⟨n, h₁, h₂, -⟩
      · exact hown k hk' _ (List.getElem?_eq_getElem hk') h₁
      · exact still (hx ⟨n, h₁, h₂⟩).2.2 hm
    · exact still (fun q hq e => (hf.apart r _ (List.getElem?_eq_getElem hr) fun k hk' e => hin ⟨k, hk', e⟩).2.1 q hq e) hm
  · rw [hS]
    show (if partOf st.S.P r (π a) then [] else st.S.D r ++ movedTo (st.S.view c) (π a) (π b) r) = _
    rw [ite_eq_right (part ha hn)]
    refine (congrArg (st.S.D r ++ ·) (List.flatMap_eq_nil_iff.2 fun t ht => ?_)).trans (List.append_nil _)
    have := (List.mem_filter.1 ht).2
    simp only [decide_eq_true_eq] at this
    obtain ⟨h₁, h₂⟩ := this
    exfalso
    obtain ⟨t, rfl, hp⟩ := (hf.part hk ha).1 h₁
    have h₂ : Access.corr st.S.P (π a) (π b) (π t) = some r := h₂
    rw [(hf.corr hk ha hb _ t (Nat.lt_succ_self _) hp.1).1] at h₂
    obtain ⟨u, hu', e⟩ := Option.map_eq_some_iff.1 h₂
    exact hn u ((hf.corr hk ha hb _ t (Nat.lt_succ_self _) hp.1).2 u hu') e.symm
  · rw [hS]
    show (if r ∈ footprint st.S.P (π b) then InitSt.init else if r ∈ footprint st.S.P (π a) then .moved else st.S.I r) = _
    rw [ite_eq_right fun hm => part hb hn (mem_footprint.1 hm).2.2, ite_eq_right fun hm => part ha hn (mem_footprint.1 hm).2.2]

end

end Ern.Corpus.ControlFlow.Roles
