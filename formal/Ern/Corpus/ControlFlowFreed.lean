import Ern.Corpus.ControlFlowSpared

/-!
# Control flow corpus: the O13 on a pattern of roles (test module)

The end of a storage that a place of the pattern owns (S1 §70): the condition is read on the pattern, and after it the places of the unit are dead roles.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {p : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- The place `q` belongs to the unit `u`. -/
def Pat.unit (p : Pat) (u q : Nat) : Prop := partOf p.P q u ∨ OwnedIn p.P u q

instance (p : Pat) (u q : Nat) : Decidable (p.unit u q) := by unfold Pat.unit; infer_instance

/-- The condition of the O13 of the unit `u`, whose root authority is the role `r`, held by its owner: no other active authority covers a place of the unit or is held by one, no active one derives from `r`, and no place outside the unit depends on it. -/
def Pat.releasesUnit (p : Pat) (u r : Nat) : Prop := (p.Inner r ∧ u < p.P.length ∧ p.s.Usable u ∧ OwnedRoot p.s u ∧ p.neat) ∧ Grounds p.s .modify u r ∧ (match p.A[r]? with
    | some y => y.active = true ∧ y.mode = .modify ∧ y.origin = none ∧ (∀ k < p.P.length, p.unit u k ∧ isLeaf p.P k ∧ p.s.dead k = false → k ∈ y.footprint) ∧ (match y.holder with
      | .place k => ¬ p.unit u k
      | .frame _ => True)
    | none => False) ∧ (∀ j < p.A.length, p.ext ≤ j → j ≠ r → ∀ y ∈ p.A[j]?, y.active = true → r ∉ p.s.ancs j ∧ (∀ l ∈ y.footprint, ¬ p.unit u l) ∧ (match y.holder with
      | .place k => ¬ p.unit u k
      | .frame _ => True)) ∧ (∀ q < p.P.length, r ∉ p.s.D q) ∧ ∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b

instance (p : Pat) (u r : Nat) : Decidable (p.releasesUnit u r) := by
  unfold Pat.releasesUnit
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ _)))
  · split
    · rename_i y _
      refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)))
      split <;> infer_instance
    · infer_instance
  · refine @Nat.decidableBallLT _ _ fun j _ => @instDecidableForall _ _ _ (@instDecidableForall _ _ _ ?_)
    cases h : p.A[j]? with
    | none => exact isTrue nofun
    | some y =>
      refine @decidable_of_iff _ (y.active = true → r ∉ p.s.ancs j ∧ (∀ l ∈ y.footprint, ¬ p.unit u l) ∧ (match y.holder with
        | .place k => ¬ p.unit u k
        | .frame _ => True)) ⟨fun h _ e => by cases e; exact h, fun h => h y rfl⟩ (@instDecidableForall _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)))
      split <;> infer_instance

/-- The pattern after the O13. -/
def Pat.free (p : Pat) (u r : Nat) : Pat := match p.A[r]? with
  | some y => { p with A := p.A.set r { y with active := false }, dead := (List.range p.P.length).map fun q => p.s.dead q || decide (p.unit u q) }
  | none => p

/-- What a role owns in the pattern, its image owns in the state. -/
theorem Fit.owned_image (h : Fit p α π st.S c) (hk : KInvCA st.S) {u : Nat} (hu : u < p.P.length) {k : Nat} (hp : OwnedIn p.P u k) : OwnedIn st.S.P (π u) (π k) := by
  induction hp with
  | direct h₁ h₂ h₃ =>
    obtain ⟨z, hz, -, hi, -⟩ := h.spot _ _ h₁
    rw [h₂] at hi
    exact .direct hz hi ((h.part hk hu).2 ⟨_, rfl, h₃⟩)
  | step h₁ h₂ _ ih =>
    obtain ⟨z, hz, -, hi, -⟩ := h.spot _ _ h₁
    rw [h₂] at hi
    exact .step hz hi ih

theorem Fit.unit (h : Fit p α π st.S c) (hk : KInvCA st.S) {u : Nat} (hu : u < p.P.length) {q : Nat} (hq : st.S.flat.Usable q) : FreedPlace st.S.P (π u) q ↔ ∃ k < p.P.length, q = π k ∧ p.unit u k := by
  constructor
  · exact fun hf => h.goes hk hu hq hf
  · rintro ⟨k, hk', rfl, hp | hp⟩
    · exact .inl ((h.part hk hu).2 ⟨k, rfl, hp⟩)
    · exact .inr (h.owned_image hk hu hp)

/-- What a role owns among the roles is what it owns in the pattern, usable or not. -/
theorem Fit.owned_role (h : Fit p α π st.S c) (hk : KInvCA st.S) {u : Nat} (hu : u < p.P.length) {x : Nat} (hx : OwnedIn st.S.P (π u) x) : ∀ q < p.P.length, x = π q → OwnedIn p.P u q := by
  -- the owner of a role that is a place is a role, unless the role is external; then the role is usable
  have key : ∀ {q o' : Nat} {z : Place}, q < p.P.length → st.S.P[π q]? = some z → z.owner = .place o' → (∃ o'' < p.P.length, o' = π o'' ∧ ∃ r, p.P[q]? = some r ∧ r.owner = .place o'') ∨ st.S.flat.Usable (π q) := by
    intro q o' z hq hz ho
    obtain ⟨z', hz', -, hi, -, hx⟩ := h.spot q _ (List.getElem?_eq_getElem hq)
    cases hz.symm.trans hz'
    cases ho' : (p.P[q]).owner with
    | frame n =>
      by_cases hn : n = 1
      · subst hn; rw [ho', ho] at hi; have hi : Holder.place o' = .frame _ := hi; cases hi
      · exact .inr (hx ⟨n, ho', hn⟩).1
    | place o'' =>
      rw [ho', ho] at hi
      have hi : Holder.place o' = .place (π o'') := hi
      cases hi
      exact .inl ⟨o'', h.owners q o'' _ (List.getElem?_eq_getElem hq) ho', rfl, _, List.getElem?_eq_getElem hq, ho'⟩
  have used : ∀ {q : Nat}, q < p.P.length → st.S.flat.Usable (π q) → OwnedIn st.S.P (π u) (π q) → OwnedIn p.P u q := fun {q} hq hus ho => by
    obtain ⟨k, hk', e, hp⟩ := h.ownedIn hk hu hus ho
    exact h.injP q hq k hk' e ▸ hp
  induction hx with
  | direct h₁ h₂ h₃ =>
    rintro q hq rfl
    rcases key hq h₁ h₂ with ⟨o'', ho'', rfl, r, hr, hro⟩ | hus
    · obtain ⟨t, e, hp⟩ := (h.part hk hu).1 h₃
      exact .direct hr hro (h.injP o'' ho'' t hp.1 e ▸ hp)
    · exact used hq hus (.direct h₁ h₂ h₃)
  | step h₁ h₂ h₃ ih =>
    rintro q hq rfl
    rcases key hq h₁ h₂ with ⟨o'', ho'', rfl, r, hr, hro⟩ | hus
    · exact .step hr hro (ih o'' ho'' rfl)
    · exact used hq hus (.step h₁ h₂ h₃)

/-- What a role owns, transitively, is a role, usable or not (S1 §40). -/
theorem Fit.owned_in (h : Fit p α π st.S c) (hk : KInvCA st.S) {u : Nat} (hu : u < p.P.length) {x : Nat} (hx : OwnedIn st.S.P (π u) x) : ∃ q < p.P.length, x = π q := by
  induction hx with
  | @direct x o z h₁ h₂ h₃ =>
    obtain ⟨t, rfl, ht⟩ := (h.part hk hu).1 h₃
    exact Classical.byContradiction fun hn => (h.apart x z h₁ fun q hq e => hn ⟨q, hq, e⟩).2.1 t ht.1 h₂
  | @step x o z h₁ h₂ _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact Classical.byContradiction fun hn => (h.apart x z h₁ fun q hq e => hn ⟨q, hq, e⟩).2.1 t ht h₂

/-- **An O13 on roles** (S1 §70): it is legal if no content of the unit owes its end, and the state after it contains the pattern where the unit is dead; nothing else changes, and no content is new. -/
theorem Here.free (h : Here p α π st c) {u r : Nat} (hp : p.releasesUnit u r) (hd : ∀ k < p.P.length, p.unit u k → isLeaf p.P k → st.V (π k) ≠ some 49) : Legal c (.free (π u) (α r) : Demand Θf) st ∧
    ∀ o w st', Succ c (.free (π u) (α r) : Demand Θf) st o w st' → Here (p.free u r) α π st' c ∧ (∀ k < p.P.length, ¬ p.unit u k → st'.V (π k) = st.V (π k)) ∧ Spares p α π st st' ∧ (st'.S.P = st.S.P ∧ st'.S.A.length = st.S.A.length) ∧ ∀ l, st'.V l = none ∨ st'.V l = st.V l := by
  obtain ⟨⟨hr, hu, huu, hor, hn⟩, hg, hm, hoth, hdep, hin⟩ := hp
  have hf := h.fit
  have hk := h.kernel
  have hw : WF3 st.S.flat := hk.1.1.2
  have hlive := live_top h.live
  obtain ⟨y, hy⟩ : ∃ y, p.A[r]? = some y := ⟨_, List.getElem?_eq_getElem hr.2⟩
  rw [hy] at hm
  obtain ⟨ya, ym, yo, yc, yh⟩ := hm
  obtain ⟨z, hz, hza, hr'⟩ := hf.row r y hr.1 hy
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hr' ya
  -- no other active authority covers a leaf of the unit
  have cov : ∀ (b : Nat) (x : Authority), st.S.A[b]? = some x → x.active = true → b ≠ α r → (∀ l ∈ x.footprint, ¬ FreedPlace st.S.P (π u) l) ∧ ¬ heldIn st.S.P (π u) x.holder ∧ (∀ k, x.holder = .place k → ¬ FreedPlace st.S.P (π u) k) ∧ α r ∉ st.S.flat.ancs b := by
    intro b x hx xa hb
    have hlv := hw.holders b x hx xa
    rcases inside_or p α b with ⟨j, hj, rfl⟩ | hout
    · have hjr : j ≠ r := fun e => hb (e ▸ rfl)
      obtain ⟨y', hy'⟩ : ∃ y, p.A[j]? = some y := ⟨_, List.getElem?_eq_getElem hj.2⟩
      obtain ⟨z', hz', hza', hrow⟩ := hf.row j y' hj.1 hy'
      cases hx.symm.trans hz'
      have ya' := hza'.symm.trans xa
      obtain ⟨-, -, m₃, m₄, -, m₆⟩ := hrow ya'
      obtain ⟨n₁, n₂, n₃⟩ := hoth j hj.2 hj.1 hjr y' hy' ya'
      have hplace : ∀ k, x.holder = .place k → ¬ FreedPlace st.S.P (π u) k := fun k hk' hfr => by
        rw [hk'] at hlv
        obtain ⟨t, ht, rfl, hut⟩ := (hf.unit hk hu hlv).1 hfr
        have := (image_place m₄ hf ht (fun r e => hf.holders j r y' hj.1 hy' e) m₃).1 hk'
        rw [this] at n₃; exact n₃ hut
      refine ⟨fun l hl hfr => ?_, fun hh => ?_, hplace, fun hanc => n₁ ((hf.ancs hk _ j (Nat.lt_succ_self _) hj.1 y' hy' ya' r hr).1 hanc)⟩
      · obtain ⟨t, ht, ht', rfl⟩ := (m₆ l).1 hl
        obtain ⟨t', _, e, hut⟩ := (hf.unit hk hu (covered_usable hk hx xa hl).2.2).1 hfr
        exact n₂ t ht (hf.injP t ht' t' ‹_› e ▸ hut)
      · cases hh' : x.holder with
        | frame => rw [hh'] at hh; exact hh
        | place k => rw [hh'] at hh; exact hplace k hh' (.inl hh)
    · have hsh := hf.shut b x hx xa hout
      have hplace : ∀ k, x.holder = .place k → ¬ FreedPlace st.S.P (π u) k := fun k hk' hfr => by
        rw [hk'] at hlv
        obtain ⟨t, ht, rfl, -⟩ := (hf.unit hk hu hlv).1 hfr
        exact hsh.2.2 t ht hk'
      have hanc : α r ∉ st.S.flat.ancs b := fun hm => by
        obtain ⟨j, hj, hl, hjr⟩ := hf.outside_open hk ⟨x, hx, xa⟩ hout hr hm
        have hne : j ≠ r := fun e => Pat.exercised_own hg.2.1 (e ▸ hl)
        have h₁ := hl.2
        cases hy' : p.A[j]? with
        | none => rw [hy'] at h₁; exact h₁
        | some y' =>
          rw [hy'] at h₁
          have hje : p.ext ≤ j := Nat.le_trans hr.1 (Nat.le_of_lt (chain_lt (hjr.resolve_left hne)))
          exact (hoth j hj hje hne y' hy' h₁.1).1 (hjr.resolve_left hne)
      refine ⟨fun l hl hfr => ?_, fun hh => ?_, hplace, hanc⟩
      · obtain ⟨hl₁, hl₂, hl₃⟩ := covered_usable hk hx xa hl
        obtain ⟨t, ht, rfl, hut⟩ := (hf.unit hk hu hl₃).1 hfr
        have htl : isLeaf p.P t := (hf.leaf ht).1 hl₂
        have hdt : p.s.dead t = false := by
          obtain ⟨_, _, -, -, e, -⟩ := hf.spot t _ (List.getElem?_eq_getElem ht)
          rw [← e]; cases hl₃ <;> assumption
        have hrl : π t ∈ z.footprint := (k₆ _).2 ⟨t, yc t ht ⟨hut, htl, hdt⟩, ht, rfl⟩
        have := (hk.1.2.1.1.1 b (α r) x z (π t) hb hx hz xa (hza.trans ya) hl hrl (fun hm => ?_) hanc).2
        · rw [k₁, ym] at this; cases this
        · obtain ⟨o', ho', -⟩ := mem_chain hm
          unfold S3.org at ho'; rw [show st.S.flat.A[α r]? = some z from hz] at ho'
          have : z.origin = some o' := ho'
          rw [k₂, yo] at this; cases this
      · cases hh' : x.holder with
        | frame => rw [hh'] at hh; exact hh
        | place k => rw [hh'] at hh; exact hplace k hh' (.inl hh)
  -- the root authority covers the unit, and is held outside it
  have hyh : ∀ k, y.holder = .place k → ¬ p.unit u k := fun k e => by rw [e] at yh; exact yh
  have hzh : ∀ k, z.holder = .place k → ¬ FreedPlace st.S.P (π u) k := fun k e hfr => by
    have hlv := hw.holders _ z hz (hza.trans ya)
    rw [e] at hlv
    obtain ⟨t, ht, rfl, hut⟩ := (hf.unit hk hu hlv).1 hfr
    exact hyh t ((image_place k₄ hf ht (fun q e => hf.holders r q y hr.1 hy e) k₃).1 e) hut
  have hus := fun {q : Nat} => free_usable (S := st.S) (p := π u) (q := q) hlive
  have huv : ∀ {q}, (st.S.view c).Usable q ↔ st.S.flat.Usable q := fun {q} => usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive
  have huu' := hf.usable h.live huu
  have hfl : FreedPlace st.S.P (π u) (π u) := .inl ⟨hf.lenP u hu, .inl rfl⟩
  -- the holder of a live authority stays live
  have hol : ∀ {b : Nat} {x : Authority}, st.S.A[b]? = some x → x.active = true → (∀ k, x.holder = .place k → ¬ FreedPlace st.S.P (π u) k) → HolderLive (freeS (st.S.view c) (π u)) x.holder := fun {b x} hx xa hn => by
    have hlv := hw.holders b x hx xa
    cases hh : x.holder with
    | frame g => rw [hh] at hlv; exact (SC.mem_view_F hlive).2 hlv
    | place k =>
      rw [hh] at hlv
      have : (st.S.set (freeEff (st.S.view c) (π u))).flat.Usable k := hus.2 ⟨huv.2 hlv, hn k hh⟩
      have := (PreservationAux.set_usable (s := st.S) (t := freeEff (st.S.view c) (π u)) fun f => SC.mem_view_F hlive).1 this
      exact (EndFree.cleanup_usable _ _).1 this
  have eff : ∀ (b : Nat) (x : Authority), st.S.A[b]? = some x → x.active = true → b ≠ α r → (st.S.set (freeEff (st.S.view c) (π u))).A[b]? = some x := fun b x hx xa hb => by
    obtain ⟨m₁, m₂, m₃, -⟩ := cov b x hx xa hb
    show ((st.S.A.map _).map _)[b]? = _
    rw [List.getElem?_map, List.getElem?_map, hx]
    simp only [Option.map_some]
    rw [ite_eq_right (show ¬ ((∃ l ∈ x.footprint, FreedPlace (st.S.view c).P (π u) l) ∨ heldIn (st.S.view c).P (π u) x.holder) from fun e => e.elim (fun ⟨l, h₁, h₂⟩ => m₁ l h₁ h₂) m₂)]
    exact congrArg some (ite_eq_left (hol hx xa m₃))
  have effr : ∃ x, (st.S.set (freeEff (st.S.view c) (π u))).A[α r]? = some x ∧ x.active = false := by
    refine ⟨_, by show ((st.S.A.map _).map _)[α r]? = _; rw [List.getElem?_map, List.getElem?_map, hz]; rfl, ?_⟩
    obtain ⟨l, hl⟩ := footprint_ne (parents_before hw) _ (π u) (Nat.le_refl _) (hf.lenP u hu)
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hu).1 hl
    have hut : p.unit u t := .inl (mem_footprint.1 ht).2.2
    have hcov : (∃ l ∈ z.footprint, FreedPlace (st.S.view c).P (π u) l) ∨ heldIn (st.S.view c).P (π u) z.holder := .inl ⟨π t, by
      obtain ⟨-, -, h₃⟩ := hg
      have := h₃ t ht
      cases he : effective p.s r t with
      | none => rw [he] at this; exact this.elim
      | some e =>
        obtain ⟨y', hy', -, hyt, -⟩ := effective_some he
        cases (show p.s.A[r]? = some y from hy).symm.trans hy'
        exact (k₆ _).2 ⟨t, hyt, region_lt ht, rfl⟩, .inl (mem_footprint.1 hl).2.2⟩
    dsimp only
    rw [ite_eq_left hcov]
    split <;> rfl
  have dead : ∀ (b : Nat) (x : Authority), st.S.A[b]? = some x → x.active ≠ true → ∃ x', (st.S.set (freeEff (st.S.view c) (π u))).A[b]? = some x' ∧ x'.active ≠ true := fun b x hx xa => by
    refine ⟨_, by show ((st.S.A.map _).map _)[b]? = _; rw [List.getElem?_map, List.getElem?_map, hx]; rfl, ?_⟩
    dsimp only
    split <;> split <;> first | exact xa | nofun
  have back : ∀ {b : Nat}, (st.S.set (freeEff (st.S.view c) (π u))).flat.Active b → b ≠ α r ∧ ∃ x, st.S.A[b]? = some x ∧ x.active = true ∧ (st.S.set (freeEff (st.S.view c) (π u))).A[b]? = some x := fun {b} ⟨x', hx', xa'⟩ => by
    have hne : b ≠ α r := fun e => by
      obtain ⟨x, hx, xa⟩ := effr
      rw [← e] at hx; cases (show (st.S.set (freeEff (st.S.view c) (π u))).A[b]? = some x' from hx').symm.trans hx
      rw [xa'] at xa; cases xa
    have hlt : b < st.S.A.length := by have := lt_of_getElem? (show ((st.S.A.map _).map _)[b]? = some x' from hx'); simpa using this
    by_cases xa : (st.S.A[b]).active = true
    · exact ⟨hne, _, List.getElem?_eq_getElem hlt, xa, eff b _ (List.getElem?_eq_getElem hlt) xa hne⟩
    · obtain ⟨x'', h₁, h₂⟩ := dead b _ (List.getElem?_eq_getElem hlt) xa
      cases (show (st.S.set (freeEff (st.S.view c) (π u))).A[b]? = some x' from hx').symm.trans h₁
      exact absurd xa' h₂
  have fl : ∀ {l}, FreedLeaf (st.S.view c) (π u) l → st.S.flat.Usable l ∧ FreedPlace st.S.P (π u) l := fun {l} hl => by
    rcases hl with hl | ⟨-, h₁, h₂⟩
    · exact ⟨usable_leaf hk huu' hl, .inl (mem_footprint.1 hl).2.2⟩
    · refine ⟨huv.1 h₁, Classical.byContradiction fun hn => h₂ ?_⟩
      have := (PreservationAux.set_usable (s := st.S) (t := freeEff (st.S.view c) (π u)) fun f => SC.mem_view_F hlive).1 (hus.2 ⟨h₁, hn⟩)
      exact (EndFree.cleanup_usable _ _).1 this
  have hpre : KPre c (.free (π u) (α r) : Demand Θf) st := by
    have hgr := hf.grounds hk (in_ext hin) hu hg
    refine ⟨?_, trivial, trivial, ⟨α r, hgr.1, hgr.2.1, hgr.2.2⟩, ⟨α r, hgr.1, hgr, fun j _ => ?_⟩, fun a _ j _ ha hna haj hj => ?_, fun q _ hq x hx => ?_, fun l _ hl => ?_⟩
    · unfold OwnedRoot at hor ⊢
      obtain ⟨ru, hru⟩ : ∃ ru, p.P[u]? = some ru := ⟨_, List.getElem?_eq_getElem hu⟩
      rw [show p.s.P[u]? = some ru from hru] at hor
      obtain ⟨h₁, h₂⟩ := hor
      obtain ⟨z', hz', h₃, h₄, -⟩ := hf.spot u ru hru
      rw [show (st.S.view c).P[π u]? = some z' from hz']
      have h₃ : z'.parent = ru.parent.map π := h₃.resolve_right fun ⟨_, ⟨_, n, hn, _⟩, _⟩ => by rw [hn] at h₂; cases h₂
      refine ⟨by rw [h₃, h₁]; rfl, ?_⟩
      cases ho : ru.owner with
      | frame => rw [ho] at h₂; cases h₂
      | place t => rw [ho] at h₄; have h₄ : z'.owner = .place (π t) := h₄; rw [h₄]; rfl
    · by_cases e : j = α r
      · exact .inl (.inl e)
      · refine .inr ?_
        unfold FreeAccessOK
        cases hj : (st.S.view c).A[j]? with
        | none => trivial
        | some x => exact fun xa _ ⟨l, hl, hfl⟩ => absurd (fl hfl).2 ((cov j x hj xa e).1 l hl)
    · obtain ⟨x, hx, xa⟩ := ha
      have : a = α r := Classical.byContradiction fun e => hna ⟨x, eff a x hx xa e, xa⟩
      subst this
      obtain ⟨hne, x', hx', xa', -⟩ := back hj
      exact (cov j x' hx' xa' hne).2.2.2 haj
    · have hq' : (st.S.set (freeEff (st.S.view c) (π u))).flat.Usable q := (PreservationAux.set_usable (s := st.S) (t := freeEff (st.S.view c) (π u)) fun f => SC.mem_view_F hlive).2 ((EndFree.cleanup_usable _ _).2 hq)
      obtain ⟨h₁, h₂⟩ := hus.1 hq'
      have h₁ := huv.1 h₁
      obtain ⟨x', hx', xa'⟩ := hk.1.2.1.1.2.2.1 q h₁ x hx
      have hne : x ≠ α r := fun e => by
        by_cases hin' : ∃ t < p.P.length, q = π t
        · obtain ⟨t, ht, rfl⟩ := hin'
          obtain ⟨k, hk', e'⟩ := ((hf.deps t ht).1 x).1 hx
          have := hf.injA k ((hf.deps t ht).2 k hk') r hr.2 (e'.trans e)
          exact hdep t ht (this ▸ hk')
        · exact Pat.exercised_own hg.2.1 ((hf.apart q _ (List.getElem?_eq_getElem h₁.lt) fun t ht e => hin' ⟨t, ht, e⟩).2.2 x hx r hr e)
      unfold FreeAnchorOK
      rw [show (st.S.view c).A[x]? = some x' from hx']
      obtain ⟨m₁, m₂, m₃, -⟩ := cov x x' hx' xa' hne
      exact ⟨fun ⟨l, h₁, h₂⟩ => m₁ l h₁ h₂, m₂, hol hx' xa' m₃⟩
    · obtain ⟨h₁, h₂⟩ := fl hl
      obtain ⟨t, ht, rfl, -⟩ := (hf.unit hk hu h₁).1 h₂
      exact ⟨hf.pins t ht, fun h => h⟩
  refine ⟨⟨hpre, encap_of_no_entry h.lib hpre, fun q _ hq => ?_⟩, fun o w st' hs => ?_⟩
  · have hq' : st.S.flat.Usable q ∧ FreedPlace st.S.P (π u) q := by
      rcases hq with hq | ⟨h₁, h₂⟩
      · exact ⟨usable_of_partOf hw _ q (π u) (Nat.lt_succ_self q) hq huu', .inl hq⟩
      · exact ⟨h₁, Classical.byContradiction fun hn => h₂ (hus.2 ⟨huv.2 h₁, hn⟩)⟩
    show ∀ v ∈ ((region st.S q).map fun l => (l, st.V l)).map (·.2), v ≠ some 49
    intro v hv
    obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have hlu := usable_leaf hk hq'.1 hl
    have hlf : FreedPlace st.S.P (π u) l := by
      have hlp := (mem_footprint.1 hl).2.2
      rcases hq'.2 with h₁ | h₁
      · exact .inl (SyncInitAux.partOf_trans hw hlp h₁)
      · obtain ⟨a', b', h₂, h₃, h₄⟩ := hw.ownerOf hlp
        exact .inr (EndFree.ownedIn_of_owner h₃ h₂ h₄ h₁)
    obtain ⟨t, ht, rfl, hut⟩ := (hf.unit hk hu hlu).1 hlf
    exact hd t ht hut ((hf.leaf ht).1 (mem_footprint.1 hl).2.1)
  · obtain ⟨hk', hL', htop, hfr, hlv, hab, hst⟩ := h.next hs trivial
    obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hS : st'.S = st.S.set (freeEff (st.S.view c) (π u)) := hS
    have hpr : p.free u r = { p with A := p.A.set r { y with active := false }, dead := (List.range p.P.length).map fun q => p.s.dead q || decide (p.unit u q) } := by unfold Pat.free; rw [hy]
    have hut : ∀ {q}, st'.S.flat.Usable q ↔ st.S.flat.Usable q ∧ ¬ FreedPlace st.S.P (π u) q := fun {q} => by rw [hS, hus, huv]
    have hP : st'.S.P = st.S.P := by rw [hS]; rfl
    have hD : st'.S.D = st.S.D := by rw [hS]; rfl
    have hI : st'.S.I = st.S.I := by rw [hS]; rfl
    have hlen : (p.free u r).A.length = p.A.length := by rw [hpr]; simp
    have hlS : st'.S.A.length = st.S.A.length := by rw [hS]; show ((st.S.A.map _).map _).length = _; simp
    have hPP : (p.free u r).P = p.P := by rw [hpr]
    have hext : (p.free u r).ext = p.ext := by rw [hpr]
    have oldP : ∀ {j}, j ≠ r → (p.free u r).A[j]? = p.A[j]? := fun hj => by rw [hpr]; exact List.getElem?_set_ne (Ne.symm hj)
    have newP : (p.free u r).A[r]? = some { y with active := false } := by rw [hpr]; exact List.getElem?_set_self hr.2
    have hdd : ∀ q < p.P.length, (p.free u r).s.dead q = (p.s.dead q || decide (p.unit u q)) := fun q hq => by rw [hpr]; exact getD_range hq
    have hαr : ∀ {j}, j < p.A.length → j ≠ r → α j ≠ α r := fun hj hne e => hne (hf.injA _ hj r hr.2 e)
    have inn : ∀ {j}, (p.free u r).Inner j ↔ p.Inner j := fun {j} => by unfold Pat.Inner; rw [hext, hlen]
    have hsl : (p.free u r).solo = p.solo := by rw [hpr]
    have hnr : ¬ p.Lent r := Pat.exercised_own hg.2.1
    have lent : ∀ {j}, p.Lent j → (p.free u r).Lent j := fun {j} hl => ⟨hsl.trans hl.1, by rw [oldP fun e => hnr (e ▸ hl)]; exact hl.2⟩
    have cl : p.solo = true → ∀ q < st'.S.P.length, ∀ x ∈ st'.S.D q, st'.S.flat.Active x := fun hb q hq x hx => by
      obtain ⟨y', hy', ya'⟩ := hst.2.1.2 hb q hq x hx
      rw [hD] at hx
      have hne : x ≠ α r := fun e => by
        subst e
        by_cases hin' : ∃ t < p.P.length, q = π t
        · obtain ⟨t, ht, rfl⟩ := hin'
          obtain ⟨k, hk', e'⟩ := ((hf.deps t ht).1 _).1 hx
          exact hdep t ht (hf.injA k ((hf.deps t ht).2 k hk') r hr.2 e' ▸ hk')
        · exact hnr ((hf.apart q _ (List.getElem?_eq_getElem (show q < st.S.P.length from by rw [hP] at hq; exact hq)) fun t ht e => hin' ⟨t, ht, e⟩).2.2 _ hx r hr rfl)
      exact ⟨y', by rw [hS]; exact eff x y' hy' ya' hne, ya'⟩
    have away : ∀ {r'}, (∀ k < p.P.length, r' ≠ π k) → ¬ FreedPlace st.S.P (π u) r' := fun hn hfr => by
      rcases hfr with hx | hx
      · obtain ⟨t, e, ht⟩ := (hf.part hk hu).1 hx; exact hn t ht.1 e
      · obtain ⟨t, ht, e⟩ := hf.owned_in hk hu hx; exact hn t ht e
    have hV : ∀ l, ¬ FreedPlace st.S.P (π u) l → st'.V l = st.V l := fun l hn => by
      rw [hs.2.2.2.1]
      refine ite_eq_right fun hx => ?_
      rcases hx with hx | ⟨-, h₁, h₂⟩
      · cases hx
      · exact hn (Classical.byContradiction fun hn' => h₂ (hus.2 ⟨huv.2 h₁, hn'⟩))
    refine ⟨⟨?_, hk', hL', hlv, by rw [hsl]; exact hab, hst.1, ⟨hst.2.1.1, by rw [hsl]; exact cl⟩, hst.2.2⟩, fun k hk₁ hn => ?_, ⟨fun b x hx ho => ?_, fun _ _ => by rw [hP], fun r' hr' hn => ⟨by rw [hD], ?_, by rw [hI], hV r' (away hn)⟩, by rw [hS]; rfl⟩, ⟨hP, hlS⟩, fun l => ?_⟩
    rotate_left 2
    · by_cases xa : x.active = true
      · exact ⟨x, by rw [hS]; exact eff b x hx xa (ho r hr), rfl, fun _ => rfl⟩
      · obtain ⟨x', h₁, h₂⟩ := dead b x hx xa
        exact ⟨x', by rw [hS]; exact h₁, by simp_all, fun e => absurd e xa⟩
    · rw [hS]
      show (st.S.dead r' || decide (FreedPlace st.S.P (π u) r')) = _
      rw [decide_eq_false (away hn), Bool.or_false]
    · rw [hs.2.2.2.1]
      show (if _ then none else st.V l) = none ∨ (if _ then none else st.V l) = _
      split <;> simp
    · exact {
        down := ⟨fun i x hx => hf.down.1 i x (by
            by_cases e : i = r
            · subst e; unfold S3.org at hx ⊢
              rw [show (p.free u i).s.A[i]? = _ from newP] at hx
              rw [show p.s.A[i]? = some y from hy]; exact hx
            · unfold S3.org at hx ⊢; rwa [show (p.free u r).s.A[i]? = p.s.A[i]? from oldP e] at hx), by rw [hPP]; exact hf.down.2⟩
        lenA := by rw [hlen, hlS]; exact hf.lenA
        injA := by rw [hlen]; exact hf.injA
        lenP := by rw [hPP, hP]; exact hf.lenP
        injP := by rw [hPP]; exact hf.injP
        extern := fun i hi => by
          rw [hext] at hi; rw [hlen]
          obtain ⟨h₁, x, hx, xa⟩ := hf.extern i hi
          exact ⟨h₁, x, by rw [hS]; exact eff _ x hx xa (hαr h₁ fun e => by have := hr.1; omega), xa⟩
        base := fun hb o ho i hi => by
          have e : st'.S.flat.ancs = st.S.flat.ancs := ancs_same fun b => by
            show (st'.S.A[b]?).bind _ = (st.S.A[b]?).bind _
            rw [hS]
            show (((st.S.A.map _).map _)[b]?).bind _ = _
            rw [List.getElem?_map, List.getElem?_map]
            cases st.S.A[b]? with
            | none => rfl
            | some y => simp only [Option.map_some, Option.bind_some]; split <;> split <;> rfl
          rw [e]; exact hf.base (hsl ▸ hb) o (hext ▸ ho) i (inn.1 hi)
        row := fun j x hj hx => by
          rw [hsl]
          rw [hext] at hj; rw [hlen, hPP, htop]
          by_cases e : j = r
          · subst e; rw [newP] at hx; cases hx
            obtain ⟨x', h₁, h₂⟩ := effr
            exact ⟨x', by rw [hS]; exact h₁, h₂, nofun⟩
          · rw [oldP e] at hx
            obtain ⟨x', h₁, h₂, h₃⟩ := hf.row j x hj hx
            by_cases xa : x.active = true
            · exact ⟨x', by rw [hS]; exact eff _ x' h₁ (h₂.trans xa) (hαr (lt_of_getElem? hx) e), h₂, h₃⟩
            · obtain ⟨x'', h₄, h₅⟩ := dead _ x' h₁ (fun e => xa (h₂.symm.trans e))
              exact ⟨x'', by rw [hS]; exact h₄, by simp_all, fun e => absurd e xa⟩
        spot := fun q rr hq => by
          rw [hPP] at hq ⊢; rw [hP, htop]
          obtain ⟨z', h₁, h₂, h₃, h₄, h₅⟩ := hf.spot q rr hq
          have hql := lt_of_getElem? hq
          refine ⟨z', h₁, by rw [show (p.free u r).solo = p.solo by rw [hpr]]; exact h₂, h₃, ?_, fun hx => ?_⟩
          · rw [hdd q hql, ← h₄, hS]
            show (st.S.dead (π q) || decide (FreedPlace st.S.P (π u) (π q))) = _
            refine congrArg (_ || ·) (decide_eq_decide.2 ⟨fun hx => ?_, fun hx => ?_⟩)
            · rcases hx with hx | hx
              · obtain ⟨t, e, ht⟩ := (hf.part hk hu).1 hx; exact .inl (hf.injP q hql t ht.1 e ▸ ht)
              · exact .inr (hf.owned_role hk hu hx q hql rfl)
            · rcases hx with hx | hx
              · exact .inl ((hf.part hk hu).2 ⟨q, rfl, hx⟩)
              · exact .inr (hf.owned_image hk hu hx)
          · obtain ⟨m₁, m₂, m₃⟩ := h₅ hx
            have hnf : ¬ FreedPlace st.S.P (π u) (π q) := fun hfr => by
              obtain ⟨t, ht, e, hut'⟩ := (hf.unit hk hu m₁).1 hfr
              have := hf.injP q hql t ht e
              subst this
              obtain ⟨n, hn, -⟩ := hx
              rcases hut' with hp | hp
              · obtain ⟨zq, zu, n₁, n₂, n₃⟩ := hw.ownerOf ((hf.part hk hu).2 ⟨q, rfl, hp⟩)
                cases (show st.S.P[π q]? = some zq from n₁).symm.trans h₁
                obtain ⟨ru, hru⟩ : ∃ ru, p.P[u]? = some ru := ⟨_, List.getElem?_eq_getElem hu⟩
                obtain ⟨zu', n₄, -, n₅, -⟩ := hf.spot u ru hru
                cases (show st.S.P[π u]? = some zu from n₂).symm.trans n₄
                unfold OwnedRoot at hor
                rw [show p.s.P[u]? = some ru from hru] at hor
                have hor : ru.parent = none ∧ ru.owner.isPlace = true := hor
                cases ho : ru.owner with
                | frame => rw [ho] at hor; cases hor.2
                | place t =>
                  rw [ho] at n₅
                  have n₅ : zu.owner = .place (π t) := n₅
                  exact m₃ t (hf.owners u t ru hru ho) (n₃.trans n₅)
              · cases hp with
                | direct q₁ q₂ | step q₁ q₂ => cases hq.symm.trans q₁; rw [hn] at q₂; cases q₂
            refine ⟨hut.2 ⟨m₁, hnf⟩, ?_, m₃⟩
            rw [S3.pframe_congr (s := st.S.flat) (s' := st'.S.flat) hP]; exact m₂
        owners := by rw [hPP]; exact hf.owners
        holders := fun i q x hi hx hh => by
          rw [hext] at hi; rw [hPP]
          by_cases e : i = r
          · subst e; rw [newP] at hx; cases hx; exact hf.holders i q y hi hy hh
          · rw [oldP e] at hx; exact hf.holders i q x hi hx hh
        kids := by rw [hPP, hP]; exact hf.kids
        order := by rw [hPP]; exact hf.order
        init := by rw [hPP, hI]; intro q hq hl; rw [hf.init q hq hl, hpr]; rfl
        deps := by rw [hPP, hD, hlen]; intro q hq; have := hf.deps q hq; rw [hpr]; exact this
        pins := fun q hq => by rw [hPP] at hq; rw [show st'.S.flat.pin (π q) = st.S.flat.pin (π q) by rw [hS]; rfl]; exact hf.pins q hq
        shut := fun b x hx xa hn' => by
          rw [hS] at hx
          obtain ⟨hne, x', h₁, h₂, h₃⟩ := back ⟨x, hx, xa⟩
          cases h₃.symm.trans hx
          obtain ⟨m₁, m₂, m₃⟩ := hf.shut b x h₁ h₂ fun i hi => hn' i (inn.2 hi)
          exact ⟨fun o' ho i hi e => lent (m₁ o' ho i (inn.1 hi) e), by rw [htop]; exact m₂, by rw [hPP]; exact m₃⟩
        apart := fun q z' hz' hn' => by
          rw [hP] at hz'; rw [hPP] at hn' ⊢; rw [htop, hD]
          obtain ⟨m₁, m₂, m₃⟩ := hf.apart q z' hz' hn'
          exact ⟨m₁, m₂, fun x hx i hi e => lent (m₃ x hx i (inn.1 hi) e)⟩ }
    · refine hV _ fun hfr => hn ?_
      rcases hfr with hx | hx
      · obtain ⟨t, e, ht⟩ := (hf.part hk hu).1 hx; exact .inl (hf.injP k hk₁ t ht.1 e ▸ ht)
      · exact .inr (hf.owned_role hk hu hx k hk₁ rfl)

end

end Ern.Corpus.ControlFlow.Roles
