import Ern.ControlFlow.Machine
import Ern.ConcurrencyModel.Reachable

/-!
# Preservation of the content components (B1.1.5, B1.4.2–5)

Each successful transition of a represented operation preserves the four components of
`StoredInv` (`storedInv_preserved`). The premises are the invariant before the transition, the
inherited invariant `KInvCA` of the concurrency model, and `HeldAtLeaf`: a stored authority is held by
a leaf. The stored access is installed at a leaf (S1 §65; B3.3.1, row O8), and the represented
operations preserve this fact.

The effect on the contents is that of the operation (`Eval.effV`). The coherence of the written
contents with the kept authorities is a requirement checked before the operation (`Eval.WriteOK`).

Not covered, see `Obligations`: the relocation of O4 and of the C5 transfer phases (`HXfer`), the
installation of O8, `issue`, the other effects without a separately classified write, and the
content of Atomic and Synchronized leaves.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

variable (Θ) in
/-- Every stored authority is held by a leaf (module docstring; S1 §65,
B3.3.1 row O8). -/
def HeldAtLeaf (S : SC) : Prop := ∀ a q, HeldBy S a q → isLeaf S.P q

/-! ## Written contents -/

theorem assoc_some {ls vs : List Nat} (h : vs.length = ls.length) {l : Nat} (hl : l ∈ ls) :
    ∃ v, assoc ls vs l = some v := by
  induction ls generalizing vs with
  | nil => cases hl
  | cons x ls ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      by_cases hx : l = x
      · exact ⟨v, by simp [assoc, hx]⟩
      · obtain ⟨w, hw⟩ := ih (Nat.succ.inj h) ((List.mem_cons.1 hl).resolve_left hx)
        exact ⟨w, by simp [assoc, hx, hw]⟩

theorem assoc_none {ls vs : List Nat} {l : Nat} (hl : l ∉ ls) : assoc ls vs l = none := by
  induction ls generalizing vs with
  | nil => cases vs <;> rfl
  | cons x ls ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have hx : l ≠ x := fun e => hl (e ▸ List.mem_cons_self ..)
      simp [assoc, hx, ih fun h => hl (List.mem_cons_of_mem _ h)]

/-- B1.4.2–5: the entries of `V` change only on the ordinary leaves written, which receive the
value established for them. -/
theorem setContents_eq {V : Content} {ls vs : List Nat} (h : vs.length = ls.length) (l : Nat) :
    (l ∈ ls → Ordinary Θ l → setContents Θ V ls vs l = assoc ls vs l) ∧
    (l ∉ ls ∨ ¬ Ordinary Θ l → setContents Θ V ls vs l = V l) := by
  unfold setContents
  refine ⟨fun hl ho => ?_, fun hn => ?_⟩
  · obtain ⟨v, hv⟩ := assoc_some h hl
    simp [ho, hv]
  · rcases hn with hn | hn
    · simp [assoc_none hn]
    · simp [hn]

/-! ## The three kinds of effects -/

/-- A step that keeps the content leaves and adds no stored authority (B1.1.5). -/
theorem storedInv_same {st st' : Shared} (hV : st'.V = st.V)
    (hC : ∀ l, ContentLeaf Θ st'.S l ↔ ContentLeaf Θ st.S l)
    (hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q)
    (hI : ∀ a q, HeldBy st.S a q → ∀ l ∈ footprint st'.S.P q,
      l ∈ footprint st.S.P q ∧ (st.S.I l = .init → st'.S.I l = .init))
    (h : StoredInv Θ st) : StoredInv Θ st' where
  vInvO l := by rw [hV, hC]; exact h.vInvO l
  storedRepr a l ha hl := by rw [hV]; exact h.storedRepr a l (hH a l ha) ((hC l).1 hl)
  storedUnique a b q ha hb := h.storedUnique a b q (hH a q ha) (hH b q hb)
  holderInit a q ha l hl :=
    let ⟨hl', hi⟩ := hI a q (hH a q ha) l hl
    hi (h.holderInit a q (hH a q ha) l hl')

/-- A step that only ends leaves (B1.4.5): the leaves of `ended` become `Uninit`, places may die, and
authorities are released. -/
theorem storedInv_drop {st st' : Shared} {ended : List Nat}
    (hV : st'.V = dropContents st.S st'.S ended st.V) (hP : st'.S.P = st.S.P)
    (hU : ∀ q, st'.S.flat.Usable q → st.S.flat.Usable q)
    (hI : ∀ l, st'.S.I l = if l ∈ ended then .uninit else st.S.I l)
    (hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q ∧ ∀ l ∈ footprint st.S.P q, l ∉ ended)
    (h : StoredInv Θ st) : StoredInv Θ st' := by
  have hC : ∀ l, ContentLeaf Θ st'.S l ↔
      ContentLeaf Θ st.S l ∧ ¬ (l ∈ ended ∨ Dying st.S st'.S l) := by
    intro l
    unfold ContentLeaf Dying
    rw [hP, hI l]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hne : l ∉ ended := fun he => by simp [he] at h3
      simp only [hne, ite_false] at h3
      exact ⟨⟨h1, hU l h2, h3, h4⟩, fun hn => hn.elim hne fun hd => hd.2.2 h2⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hn⟩
      have hne : l ∉ ended := fun he => hn (.inl he)
      exact ⟨h1, Decidable.byContradiction fun hu => hn (.inr ⟨h1, h2, hu⟩), by simp [hne, h3], h4⟩
  constructor
  · intro l
    rw [hV, hC l]
    unfold dropContents
    by_cases hd : l ∈ ended ∨ Dying st.S st'.S l
    · simp [hd]
    · simp only [hd, ite_false, not_false_eq_true, and_true]; exact h.vInvO l
  · intro a l ha hl
    obtain ⟨hl₀, hnd⟩ := (hC l).1 hl
    rw [hV]; unfold dropContents
    simp only [hnd, ite_false]
    exact h.storedRepr a l (hH a l ha).1 hl₀
  · exact fun a b q ha hb => h.storedUnique a b q (hH a q ha).1 (hH b q hb).1
  · intro a q ha l hl
    rw [hP] at hl
    obtain ⟨ha₀, hn⟩ := hH a q ha
    rw [hI l]; simp only [hn l hl, ite_false]
    exact h.holderInit a q ha₀ l hl

/-- A step that writes the leaves `ls` of usable places (B1.4.2–5, rows of O10 and O11), with contents
that satisfy `WriteOK`. -/
theorem storedInv_write {st st' : Shared} {c : Nat} {ls vs : List Nat}
    (hS : st'.S = st.S.set (write3Eff (st.S.view c) ls)) (hV : st'.V = setContents Θ st.V ls vs)
    (hw : WriteOK (Θ := Θ) st.S ls vs) (hu : ∀ l ∈ ls, isLeaf st.S.P l ∧ st.S.flat.Usable l)
    (h : StoredInv Θ st) : StoredInv Θ st' := by
  obtain ⟨hlen, -, hcompat⟩ := hw
  have hI : ∀ l, st'.S.I l = if l ∈ ls then .init else st.S.I l := by intro l; rw [hS]; rfl
  have hP : st'.S.P = st.S.P := by rw [hS]; rfl
  have hUs : ∀ q, st'.S.flat.Usable q ↔ st.S.flat.Usable q := by
    intro q; rw [hS]
    exact S3.Usable.congr (s := st.S.flat) (s' := (st.S.set (write3Eff (st.S.view c) ls)).flat) rfl rfl rfl
  have hH : ∀ a q, HeldBy st'.S a q ↔ HeldBy st.S a q := by
    intro a q; unfold HeldBy; rw [hS]; exact Iff.rfl
  have hC : ∀ l, ContentLeaf Θ st'.S l ↔
      isLeaf st.S.P l ∧ st.S.flat.Usable l ∧ (l ∈ ls ∨ st.S.I l = .init) ∧ Ordinary Θ l := by
    intro l; unfold ContentLeaf; rw [hP, hUs, hI l]
    by_cases hl : l ∈ ls <;> simp [hl]
  constructor
  · intro l
    rw [hC l, hV]
    obtain ⟨h1, h2⟩ := setContents_eq (Θ := Θ) (V := st.V) hlen l
    by_cases ho : Ordinary Θ l
    · by_cases hl : l ∈ ls
      · obtain ⟨v, hv⟩ := assoc_some hlen hl
        rw [h1 hl ho, hv]
        exact ⟨fun _ => ⟨(hu l hl).1, (hu l hl).2, .inl hl, ho⟩, fun _ => by simp⟩
      · rw [h2 (.inl hl), h.vInvO l]
        unfold ContentLeaf; simp [hl]
    · rw [h2 (.inr ho), h.vInvO l]
      unfold ContentLeaf; simp [ho]
  · intro a l ha hl
    have ha₀ := (hH a l).1 ha
    obtain ⟨h1, h2, h3, ho⟩ := (hC l).1 hl
    obtain ⟨e1, e2⟩ := setContents_eq (Θ := Θ) (V := st.V) hlen l
    rw [hV]
    by_cases hm : l ∈ ls
    · rw [e1 hm ho]
      obtain ⟨y, hy, -⟩ := ha₀
      exact hcompat l hm ho a (List.mem_range.2 (lt_of_getElem? hy)) ((hH a l).1 ha)
    · rw [e2 (.inl hm)]
      exact h.storedRepr a l ha₀ ⟨h1, h2, h3.resolve_left hm, ho⟩
  · exact fun a b q ha hb => h.storedUnique a b q ((hH a q).1 ha) ((hH b q).1 hb)
  · intro a q ha l hl
    rw [hP] at hl; rw [hI l]
    split
    · rfl
    · exact h.holderInit a q ((hH a q).1 ha) l hl

/-! ## The effect of a write on leaves outside `V` -/

/-- A step that writes leaves outside the ordinary class (B1.1.5, B1.4.6–8) leaves the content domain
unchanged. -/
theorem storedInv_shared {st st' : Shared} {c : Nat} {ls : List Nat}
    (hS : st'.S = st.S.set (write3Eff (st.S.view c) ls)) (hV : st'.V = st.V)
    (hn : ∀ l ∈ ls, ¬ Ordinary Θ l) (h : StoredInv Θ st) : StoredInv Θ st' := by
  refine storedInv_same hV (fun l => ?_) (fun a q => ?_) (fun a q _ l hl => ?_) h
  · have hU : st'.S.flat.Usable l ↔ st.S.flat.Usable l := by
      rw [hS]
      exact S3.Usable.congr (s := st.S.flat) (s' := (st.S.set (write3Eff (st.S.view c) ls)).flat) rfl rfl rfl
    have hI : st'.S.I l = if l ∈ ls then .init else st.S.I l := by rw [hS]; rfl
    have hP : st'.S.P = st.S.P := by rw [hS]; rfl
    unfold ContentLeaf; rw [hU, hI, hP]
    by_cases hl : l ∈ ls
    · simp [hn l hl]
    · simp [hl]
  · unfold HeldBy; rw [hS]; exact id
  · have hI : st'.S.I l = if l ∈ ls then .init else st.S.I l := by rw [hS]; rfl
    have hP : st'.S.P = st.S.P := by rw [hS]; rfl
    rw [hP] at hl
    refine ⟨hl, fun hi => ?_⟩
    rw [hI]; split
    · rfl
    · exact hi

/-! ## The logical end O12 (S1 §69; B1.4.5) -/

/-- The usability after O12, read on the state of the context that executes it (S1 §69, S2 C2). -/
theorem endV_usable {S : SC} {c p q : Nat} (hc : S.Live c) :
    (S.set (endUseEff (S.view c) p)).flat.Usable q ↔ (endUseS (S.view c) p).Usable q := by
  refine Iff.trans ?_ (EndFree.cleanup_usable (endUseS (S.view c) p) q)
  exact PreservationAux.set_usable (t := endUseEff (S.view c) p) fun f => SC.mem_view_F hc

/-- The stored authorities after O12 (S1 §69): held before, outside the ended place and by a place that
does not die. -/
theorem endV_held {S : SC} {c p a q : Nat} (h : HeldBy (S.set (endUseEff (S.view c) p)) a q) :
    HeldBy S a q ∧ ¬ partOf S.P q p := by
  obtain ⟨y, hy, ya, ho, hh⟩ := h
  obtain ⟨hy₀, hn, -⟩ := EndFree.endUse_active (s := S.view c) (p := p) hy ya
  rw [hh] at hn
  exact ⟨⟨y, hy₀, ya, ho, hh⟩, hn⟩

/-- A leaf that is a part of a leaf is this leaf (S1 §40). -/
theorem partOf_leaf {P : List Place} {l q : Nat} (hq : isLeaf P q) (h : partOf P l q) : l = q := by
  obtain ⟨hl, h | h⟩ := h
  · exact h
  · exfalso
    have key : ∀ k i, q ∈ chainF (parentOf P) k i → i < P.length → False := by
      intro k
      induction k with
      | zero => intro i hi _; simp [chainF] at hi
      | succ k ih =>
        intro i hi hlt
        rw [chainF] at hi
        cases hp : parentOf P i with
        | none => simp [hp] at hi
        | some o =>
          simp only [hp] at hi
          by_cases ho : o < i
          · simp only [ho, ite_true, List.mem_cons] at hi
            rcases hi with rfl | hi
            · exact hq i hlt hp
            · exact ih o hi (Nat.lt_trans ho hlt)
          · simp [ho] at hi
    exact key l l h hl

/-! ## The free of an automatic unit O13 (S1 §70; B2.1.5) -/

/-- The usability after O13, read on the state of the context that executes it (S1 §70, S2 C2): the places
usable before and outside the freed unit and the storage that it owns transitively. -/
theorem free_usable {S : SC} {c p q : Nat} (hc : S.Live c) :
    (S.set (freeEff (S.view c) p)).flat.Usable q ↔
      (S.view c).Usable q ∧ ¬ FreedPlace S.P p q := by
  have back : (S.view c).Usable q → ¬ FreedPlace S.P p q → (freeS (S.view c) p).Usable q := by
    intro h
    induction h with
    | frame hp hd ho hF =>
      exact fun hn => .frame hp
        (by simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hd, hn⟩) ho hF
    | place hp hd ho _ ih =>
      exact fun hn => .place hp
        (by simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hd, hn⟩) ho
        (ih fun h => hn (.inr (h.elim (.direct hp ho) (.step hp ho))))
  refine (PreservationAux.set_usable (t := freeEff (S.view c) p) fun f => SC.mem_view_F hc).trans
    ((EndFree.cleanup_usable (freeS (S.view c) p) q).trans
      ⟨fun h => ⟨EndFree.freeS_usable h, fun hf => ?_⟩, fun ⟨h, hn⟩ => back h hn⟩)
  cases h with
    | frame _ hd _ _ => simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hd; exact hd.2 hf
    | place _ hd _ _ => simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hd; exact hd.2 hf

/-! ## Boot derivation, entry and exit (S1 §60, §72, §73; S2 C6) -/

/-- The frames after O7 executed by `c` are live before it (S2 C6). -/
theorem exit_frames_sub {S : SC} {c f : Nat} (hnd : S.frames.Nodup) (hcall : (S.stk c).tail ≠ [])
    (h : f ∈ (exitEffC S c).frames) : f ∈ S.frames := by
  have hp := exitEffC_pop hnd hcall
  obtain ⟨d, hd⟩ := SC.mem_frames.1 h
  rw [hp.stk d] at hd
  split at hd
  · exact SC.mem_frames.2 ⟨c, List.mem_of_mem_tail hd⟩
  · exact SC.mem_frames.2 ⟨d, hd⟩

/-! ## Preservation (B1.1.5, B1.4.5) -/

/-- B1.1.5, B1.4.5: every successful transition of a represented operation preserves the four
components of `StoredInv` and `HeldAtLeaf`. The conclusion is not a premise under another form: the
requirements of `Succ` are those of the request before the transition. -/
theorem storedInv_preserved {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs}
    {w : Edge × Option LVal} (hk : KInvCA st.S) (hL : HeldAtLeaf st.S) (hs : StoredInv Θ st)
    (h : Succ c r st o w st') : StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
  obtain ⟨hsh, hc, hout, hV, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have hfr := hk.1.1.1
  have hw : WF3 st.S.flat := hk.1.1.2
  have hregion : ∀ p, st.S.flat.Usable p → ∀ l ∈ region st.S p,
      isLeaf st.S.P l ∧ st.S.flat.Usable l := fun p hp l hl =>
    let ⟨_, h1, h2⟩ := mem_footprint.1 hl
    ⟨h1, usable_of_partOf hw _ l p (Nat.lt_succ_self l) h2 hp⟩
  have unchanged : st'.S = st.S → st'.V = st.V → StoredInv Θ st' ∧ HeldAtLeaf st'.S :=
    fun e e' => ⟨storedInv_same e' (fun _ => by rw [e]) (fun _ _ => by rw [e]; exact id)
      (fun _ _ _ _ hl => by rw [e] at hl ⊢; exact ⟨hl, id⟩) hs, by rw [e]; exact hL⟩
  have writtenLeaf : ∀ {ls : List Nat}, st'.S = st.S.set (write3Eff (st.S.view c) ls) →
      HeldAtLeaf st'.S := fun e a q ha => by rw [e] at ha ⊢; exact hL a q ha
  have unitCase : ∀ {l : Nat} {p : Nat} {ord : MemOrder} {a : Nat},
      region st.S p = [l] → ReadSharedPre Θ.ks st.S c a l ord →
      ∀ l' ∈ region st.S p, ¬ Ordinary Θ l' := fun hr hp l' hl' => by
    rw [hr, List.mem_singleton] at hl'; subst hl'; exact readShared_not_ordinary hp
  have derived : ∀ {src : Nat} {rg : List Nat} {md : Mode},
      st'.S = st.S.set (deriveEff (st.S.view c) src rg md) → st'.V = st.V →
      StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
    intro src rg m hS' hV
    have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
      rintro a q ⟨y, hy, ya, ho, hh⟩
      rw [hS'] at hy
      rcases addAuth_get (s := st.S.view c) hy with ⟨-, hy₀⟩ | ⟨-, rfl⟩
      · exact ⟨y, hy₀, ya, ho, hh⟩
      · cases hh
    refine ⟨storedInv_same hV (fun l => ?_) hH (fun a q _ l hl => ?_) hs, fun a q ha => ?_⟩
    · rw [hS']; unfold ContentLeaf
      have : (st.S.set (deriveEff (st.S.view c) src rg m)).flat.Usable l ↔ st.S.flat.Usable l :=
        S3.Usable.congr (s := st.S.flat)
          (s' := (st.S.set (deriveEff (st.S.view c) src rg m)).flat) rfl rfl rfl
      rw [this]; exact Iff.rfl
    · rw [hS'] at hl ⊢; exact ⟨hl, id⟩
    · have := hL a q (hH a q ha); rw [hS']; exact this
  cases r with
  | value τ v => exact unchanged hS hV
  | pure f args => exact unchanged hS hV
  | readV a p => exact unchanged hS hV
  | observe a p ord => exact unchanged hS hV
  | join d => exact unchanged hS hV
  | write a p vs =>
    exact ⟨storedInv_write hS hV hc.2.2.2 (hregion p hc.2.1) hs, writtenLeaf hS⟩
  | store a p ord vs =>
    exact ⟨storedInv_write hS hV hc.2.2.2 (hregion p hc.2.1) hs, writtenLeaf hS⟩
  | rmw a p ord f args =>
    obtain ⟨l, sz, al, hreg, hd, -, -⟩ := (hpre 0).discipline
    refine ⟨storedInv_shared hS hV (fun l' hl' ho => ?_) hs, writtenLeaf hS⟩
    rw [hreg, List.mem_singleton] at hl'; subst hl'
    exact ho.1 (by simp [AtomicLeaf, hd, Discipline.cls])
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      cases b with
      | false => exact unchanged hS hV
      | true =>
        have hp := hpre.2
        cases hu : unitOf (region st.S p) with
        | none => simp [hu, OptP] at hp
        | some l =>
          simp only [hu, OptP] at hp
          exact ⟨storedInv_shared hS hV (unitCase (unitOf_eq hu) hp) hs, writtenLeaf hS⟩
    | _ => exact hsh.elim
  | endV p =>
    have hlive : st.S.Live c := SC.live_of_hasRight hpre.right
    have hS' : st'.S = st.S.set (endUseEff (st.S.view c) p) := hS
    refine ⟨storedInv_drop (ended := region st.S p) (by rw [hV, hS]; rfl) (by rw [hS']; rfl)
      (fun q hq => ?_) (fun l => by rw [hS']; rfl) (fun a q ha => ?_) hs, fun a q ha => ?_⟩
    · rw [hS'] at hq
      exact PreservationAux.view_usable_flat hlive
        (EndFree.endUseS_usable ((endV_usable hlive).1 hq))
    · rw [hS'] at ha
      obtain ⟨ha₀, hn⟩ := endV_held ha
      refine ⟨ha₀, fun l hl hl' => hn ?_⟩
      obtain ⟨-, -, hlq⟩ := mem_footprint.1 hl
      obtain ⟨-, -, hlp⟩ := mem_footprint.1 hl'
      rwa [partOf_leaf (hL a q ha₀) hlq] at hlp
    · rw [hS'] at ha ⊢; exact hL a q (endV_held ha).1
  | bootDerive src rg m => exact derived hS hV
  | derive a p m => exact derived hS hV
  | release a =>
    have hS' : st'.S = st.S.set (releaseEff (st.S.view c) a) := hS
    obtain ⟨x, hx, -⟩ := hpre.active
    have hH : ∀ b q, HeldBy st'.S b q → HeldBy st.S b q := by
      rintro b q ⟨y, hy, ya, ho, hh⟩
      rw [hS', releaseEff_eq hx] at hy
      rcases (set_get (lt_of_getElem? hx)).symm.trans hy |> fun e => (by
        split at e
        · cases e; cases ya
        · exact e : (st.S.view c).A[b]? = some y) with hy₀
      exact ⟨y, hy₀, ya, ho, hh⟩
    refine ⟨storedInv_same hV (fun l => ?_) hH (fun b q _ l hl => ?_) hs, fun b q hb => ?_⟩
    · have hu : st'.S.flat.Usable l ↔ st.S.flat.Usable l := by
        rw [hS', releaseEff_eq hx]; refine S3.Usable.congr ?_ ?_ ?_ <;> rfl
      unfold ContentLeaf; rw [hu, hS', releaseEff_eq hx]; exact Iff.rfl
    · rw [hS', releaseEff_eq hx] at hl ⊢; exact ⟨hl, id⟩
    · have := hL b q (hH b q hb); rw [hS', releaseEff_eq hx]; exact this
  | alloc pr ow s =>
    have hS' : st'.S = st.S.set (allocEff (st.S.view c) ow (s.at st.S.P.length)) := hS
    have hlive : st.S.Live c := SC.live_of_hasRight hpre.ownerRight
    have hwv : WF3 (st.S.view c) := (PreservationAux.view_facts hk hlive).1
    have hsh' := hpre.shapeOK
    have hU : ∀ q, st'.S.flat.Usable q ↔
        (allocEff (st.S.view c) ow (s.at st.S.P.length)).Usable q := fun q => by
      rw [hS']
      exact PreservationAux.set_usable (t := allocEff (st.S.view c) ow (s.at st.S.P.length))
        fun f => SC.mem_view_F hlive
    have hP : st'.S.P = allocP (st.S.view c) ow (s.at st.S.P.length) := by rw [hS']; rfl
    have hI : ∀ l, st'.S.I l = if st.S.P.length ≤ l then .uninit else st.S.I l := by
      intro l; rw [hS']; rfl
    have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
      rintro a q ⟨y, hy, ya, ho, hh⟩
      rw [hS'] at hy
      rcases Alloc.allocA_get hpre hy with ⟨-, hy₀⟩ | ⟨-, rfl⟩
      · exact ⟨y, hy₀, ya, ho, hh⟩
      · exact absurd rfl ho
    have hold : ∀ a q, HeldBy st.S a q → q < st.S.P.length := by
      rintro a q ⟨y, hy, ya, -, hh⟩
      have := hw.holders a y hy ya
      rw [hh] at this; exact this.lt
    refine ⟨storedInv_same hV (fun l => ?_) hH (fun a q ha l hl => ?_) hs, fun a q ha => ?_⟩
    · unfold ContentLeaf
      rw [hP, hU l, hI l]
      by_cases hl : st.S.P.length ≤ l
      · simp only [hl, ite_true]
        exact ⟨fun h => by simp at h, fun h => absurd h.2.1.lt (Nat.not_lt.2 hl)⟩
      · have hl' : l < (st.S.view c).P.length := Nat.lt_of_not_le hl
        simp only [hl, ite_false]
        rw [Alloc.isLeaf_old hsh' hl']
        have : (allocEff (st.S.view c) ow (s.at st.S.P.length)).Usable l ↔ st.S.flat.Usable l :=
          ⟨fun h => PreservationAux.view_usable_flat hlive (Alloc.usable_back hwv h hl'),
            fun h => Alloc.usable_old ((usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F)
              fun _ => SC.mem_view_F hlive).2 h)⟩
        rw [this]; exact Iff.rfl
    · rw [hP] at hl
      have hl₀ := (Alloc.footprint_old (s := st.S.view c) hsh' (hold a q ha) l).1 hl
      refine ⟨hl₀, fun hi => ?_⟩
      have hn : ¬ st.S.P.length ≤ l := Nat.not_le.2 (mem_footprint.1 hl₀).1
      rw [hI l]; simp only [hn, ite_false]; exact hi
    · have ha₀ := hH a q ha
      rw [hP]; exact (Alloc.isLeaf_old (s := st.S.view c) hsh' (hold a q ha₀)).2 (hL a q ha₀)
  | free p a =>
    have hlive : st.S.Live c := SC.live_of_hasRight hpre.right
    have hS' : st'.S = st.S.set (freeEff (st.S.view c) p) := hS
    have hH : ∀ b q, HeldBy st'.S b q → HeldBy st.S b q := by
      rintro b q ⟨y, hy, ya, ho, hh⟩
      rw [hS'] at hy
      exact ⟨y, (EndFree.free_active (s := st.S.view c) hy ya).1, ya, ho, hh⟩
    refine ⟨storedInv_drop (ended := []) (by rw [hV, hS]; rfl) (by rw [hS']; rfl)
      (fun q hq => ?_) (fun l => by rw [hS']; rfl) (fun b q hb => ⟨hH b q hb, by simp⟩) hs,
      fun b q hb => ?_⟩
    · rw [hS'] at hq
      exact PreservationAux.view_usable_flat hlive ((free_usable hlive).1 hq).1
    · have := hL b q (hH b q hb); rw [hS']; exact this
  | bootEnter ps ls =>
    have hS' : st'.S = enterEffC st.S c ps ls := hS
    have hlive : st.S.Live c := SC.live_of_stk hpre.callerLive
    have hwv : WF3 (st.S.view c) := (PreservationAux.view_facts hk hlive).1
    have hpush := PreservationAux.enter_push (ps := ps) (ls := ls) hfr hpre.callerLive
    have hlen : st.S.P.length = (st.S.view c).P.length := rfl
    have hU : ∀ q, st'.S.flat.Usable q ↔ (enterEff (st.S.view c) ps ls).Usable q := by
      intro q; rw [hS']
      refine usable_mem_congr (t := enterEff (st.S.view c) ps ls)
        (F' := (enterEffC st.S c ps ls).frames) fun f => ?_
      rw [hpush.mem f]
      show _ ↔ f ∈ st.S.nF :: (st.S.view c).F
      rw [List.mem_cons, SC.mem_view_F hlive]
    have hP : st'.S.P = enterP (st.S.view c) ls := by rw [hS']; rfl
    have hI : ∀ l, st'.S.I l = if st.S.P.length ≤ l then .uninit else st.S.I l := by
      intro l; rw [hS']; rfl
    have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
      rintro a q ⟨y, hy, ya, ho, hh⟩
      rw [hS'] at hy
      rcases enter_get (s := st.S.view c) (ps := ps) (ls := ls) hy with
        ⟨-, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
      · split at hh
        · cases hh
        · rename_i hn; simp only [hn, ite_false] at ya ho; exact ⟨y₀, hy₀, ya, ho, hh⟩
      · cases hh
    have hold : ∀ a q, HeldBy st.S a q → q < st.S.P.length := by
      rintro a q ⟨y, hy, ya, -, hh⟩
      have := hw.holders a y hy ya
      rw [hh] at this; exact this.lt
    refine ⟨storedInv_same hV (fun l => ?_) hH (fun a q ha l hl => ?_) hs, fun a q ha => ?_⟩
    · unfold ContentLeaf
      rw [hP, hU l, hI l]
      by_cases hl : st.S.P.length ≤ l
      · simp only [hl, ite_true]
        refine ⟨fun h => by simp at h, fun h => ?_⟩
        have := h.2.1.lt
        exact absurd this (Nat.not_lt.2 hl)
      · have hl' : l < (st.S.view c).P.length := Nat.lt_of_not_le hl
        simp only [hl, ite_false]
        rw [enter_isLeaf_old hpre.localsOK hl']
        have : (enterEff (st.S.view c) ps ls).Usable l ↔ st.S.flat.Usable l :=
          ⟨fun h => PreservationAux.view_usable_flat hlive (enter_usable_back hwv h hl'),
            fun h => enter_usable_old ((usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F)
              fun _ => SC.mem_view_F hlive).2 h)⟩
        rw [this]; exact Iff.rfl
    · rw [hP] at hl
      have hl₀ := (enter_footprint_old (s := st.S.view c) hpre.localsOK (hold a q ha) l).1 hl
      refine ⟨hl₀, fun hi => ?_⟩
      have := (mem_footprint.1 hl₀).1
      have hn : ¬ st.S.P.length ≤ l := Nat.not_le.2 this
      rw [hI l]; simp only [hn, ite_false]; exact hi
    · have ha₀ := hH a q ha
      rw [hP]; exact (enter_isLeaf_old (s := st.S.view c) hpre.localsOK (hold a q ha₀)).2
        (hL a q ha₀)
  | bootExit =>
    have hS' : st'.S = exitEffC st.S c := hS
    have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
      rintro a q ⟨y, hy, ya, ho, hh⟩
      rw [hS'] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := exit_get (s := st.S.view c) hy
      refine ⟨y₀, hy₀, exitG_active' hy₀ ya, ?_, ?_⟩
      · refine fun hn => ho ?_
        rcases exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := a) (y := y₀)
          with e | ⟨-, hne, -⟩
        · rw [e]; exact hn
        · exact absurd hn hne
      · rw [← hh]; exact (exitG_same _ _ _ _).2.2.symm
    refine ⟨storedInv_drop (ended := []) (by rw [hV, hS]; rfl) (by rw [hS']; rfl)
      (fun q hq => ?_) (fun l => by rw [hS']; rfl) (fun a q ha => ⟨hH a q ha, by simp⟩) hs,
      fun a q ha => ?_⟩
    · rw [hS'] at hq
      exact S3.Usable.mono (s' := (exitEffC st.S c).flat) (s := st.S.flat) rfl
        (fun f hf => exit_frames_sub hfr.nodup hpre.hasCaller hf) (fun _ h => h) hq
    · have := hL a q (hH a q ha); rw [hS']; exact this

/-- O9 (B1.4.2–5, row Read): a successful ordinary read changes no shared component, and its
result is, on each ordinary leaf of the region, the content of `V` at this transition. -/
theorem readV_binds {m : Mach} {c a p : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (ho : Adm m (.readV a p : Demand Θ) st o) (h : Succ c (.readV a p : Demand Θ) st o w st') :
    st' = st ∧ ∃ vs, o = .content vs ∧ vs.length = (region st.S p).length ∧
      w = (.normal, some (.data vs)) ∧ ∀ l ∈ region st.S p, Ordinary Θ l →
        assoc (region st.S p) vs l = st.V l := by
  obtain ⟨hsh, -, hout, hV, hl, rfl⟩ := h
  obtain ⟨-, -, -, hS⟩ := kout_ok hsh hout
  have : st' = ⟨st'.S, st'.V, st'.L⟩ := rfl
  refine ⟨by rw [this, hS, hV, hl]; rfl, ?_⟩
  cases o with
  | content vs => exact ⟨vs, rfl, hsh, rfl, fun l hl ho' => (ho.2 l hl).1 ho'⟩
  | _ => exact hsh.elim

/-- O12 (B1.4.5; S1 §69): the entries of the ended leaves and of the leaves whose storage dies
are removed, the other entries are kept, and the ended place itself stays usable. The loss of the
content of a leaf is distinct from the end of its identity: an ended leaf that does not die stays
usable. -/
theorem endV_contents {c p : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (h : Succ c (.endV p : Demand Θ) st o w st') :
    (∀ l, l ∈ region st.S p ∨ Dying st.S st'.S l → st'.V l = none) ∧
    (∀ l, l ∉ region st.S p → ¬ Dying st.S st'.S l → st'.V l = st.V l) ∧
    st'.S.flat.Usable p ∧ ∀ l ∈ region st.S p, st'.S.flat.Usable l ∧ st'.S.I l = .uninit := by
  obtain ⟨hsh, -, hout, hV, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have hlive : st.S.Live c := SC.live_of_hasRight hpre.right
  have hS' : st'.S = st.S.set (endUseEff (st.S.view c) p) := hS
  have hV' : st'.V = dropContents st.S st'.S (region st.S p) st.V := by rw [hV, hS]; rfl
  have hwv : WF3 (st.S.view c) := (PreservationAux.view_facts hk hlive).1
  have hnow : ∀ q, partOf st.S.P q p → st'.S.flat.Usable q := by
    intro q hq
    rw [hS', endV_usable hlive]
    have hp := hpre.usable
    refine Decidable.byContradiction fun hn => ?_
    have huq : (st.S.view c).Usable q :=
      usable_of_partOf hwv _ q p (Nat.lt_succ_self q) hq hp
    have hown := EndFree.owned_of_endUseS huq hn
    -- a part of `p` has the owner of `p`, so it would make `p` owned through itself
    obtain ⟨plq, plp, hplq, hplp, ho⟩ := hwv.ownerOf hq
    refine EndFree.not_ownedIn_chain hwv hp (.inl rfl) ?_
    cases hown with
    | direct hpl hpo hpart =>
      rw [hplq] at hpl; cases hpl
      exact .direct hplp (ho.symm.trans hpo) hpart
    | step hpl hpo hs =>
      rw [hplq] at hpl; cases hpl
      exact .step hplp (ho.symm.trans hpo) hs
  refine ⟨fun l hl => ?_, fun l hl hd => ?_, hnow p ⟨hpre.usable.lt, .inl rfl⟩, fun l hl => ?_⟩
  · rw [hV']; unfold dropContents; simp only [hl, ite_true]
  · rw [hV']; unfold dropContents; simp only [hl, hd, or_self, ite_false]
  · refine ⟨hnow l (mem_footprint.1 hl).2.2, ?_⟩
    rw [hS']; show (if l ∈ footprint st.S.P p then InitSt.uninit else _) = _
    simp only [show l ∈ footprint st.S.P p from hl, ite_true]

/-! ## Along an execution -/

variable (Θ) in
/-- The invariant carried along an execution (B1.1.5; B3.9.1; `B1-R02`): the inherited invariant of the concurrency
model, the premise `HeldAtLeaf` and the four components of `StoredInv`. -/
structure ContentInv (st : Shared) : Prop where
  kernel : KInvCA st.S
  heldAtLeaf : HeldAtLeaf st.S
  stored : StoredInv Θ st

/-- The inherited invariant is preserved by a run of inherited transitions (S2 C23, C51). -/
theorem lrun_kInvCA {st st' : SC × SyncReg × ArenaReg} {lbls : List Label}
    (hdd : DDSound Θ.ks.toK) (h : LRun Θ.ks Θ.L st lbls st') : KInvCA st.1 → KInvCA st'.1 := by
  induction h with
  | nil => exact id
  | cons hs _ ih => exact fun hk => ih (lstep_kInvCA hdd hs hk)

/-- The content obligation of the provider of an extension (`B1-R02`, `B1-R07`; B1.4.2–5: `HXfer`, O8, `issue` and the other
effects of the compound forms; B1.7, last row): its transitions preserve `ContentInv`. It is owed by
each instance and established by none here (`Obligations`). -/
def Ext.KeepsContent {X : Type} (E : Ext Θ X) : Prop :=
  (∀ c x args st o out, ContentInv Θ st → E.Succ c x args st o out → ContentInv Θ out.st) ∧
    ∀ c x args st lbls st', ContentInv Θ st → E.FailTo c x args st lbls st' → ContentInv Θ st'

/-- Along the machine (B1.1.5, B1.4.5): every transition preserves the content invariant, the
transitions of an extension by the obligation of its provider. -/
theorem contentInv_step {X : Type} {P : Program Θ X} {E : Ext Θ X} {m : Mach}
    (hdd : DDSound Θ.ks.toK) (hX : E.KeepsContent) {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) (hi : ContentInv Θ σ.st) :
    ∀ σ', s = .running σ' ∨ s = .stopped σ' → ContentInv Θ σ'.st := by
  intro σ' hs
  cases h with
  | tau => rcases hs with hs | hs <;> cases hs; exact hi
  | complete => rcases hs with hs | hs <;> cases hs; exact hi
  | trap => rcases hs with hs | hs <;> cases hs; exact hi
  | failed _ _ hf => rcases hs with hs | hs <;> cases hs; exact hX.2 _ _ _ _ _ _ hi hf
  | @op c q r o out _ _ _ hout =>
    rcases hs with hs | hs <;> cases hs
    cases r with
    | core d =>
      obtain ⟨res, hs, -⟩ := hout
      obtain ⟨h₁, h₂⟩ := storedInv_preserved hi.kernel hi.heldAtLeaf hi.stored hs
      exact ⟨lrun_kInvCA hdd (succ_trace hs).restricted.run hi.kernel, h₂, h₁⟩
    | ext x args => exact hX.1 _ _ _ _ _ _ hi hout

/-- On every prefix: the content invariant holds in every configuration that an execution
traverses, a stop included. -/
theorem contentInv_run {X : Type} {P : Program Θ X} {E : Ext Θ X} {m : Mach}
    (hdd : DDSound Θ.ks.toK) (hX : E.KeepsContent) {σ : Config (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.running σ) h s) (hi : ContentInv Θ σ.st) :
    (∀ p ∈ h, ContentInv Θ p.1.st) ∧
      ∀ σ', s = .running σ' ∨ s = .stopped σ' → ContentInv Θ σ'.st :=
  Run.invariant (Inv := fun σ => ContentInv Θ σ.st)
    (fun _ _ σ' hi hs => hs.elim (fun h => contentInv_step hdd hX h hi σ' (.inl rfl))
      fun h => contentInv_step hdd hX h hi σ' (.inr rfl)) hr
    fun σ' hs => by rcases hs with hs | hs <;> cases hs; exact hi

/-- The extension without any form owes nothing (B1.7). -/
theorem Ext.empty_keepsContent : (Ext.empty Θ).KeepsContent :=
  ⟨fun _ x => x.elim, fun _ x => x.elim⟩

end Ern.ControlFlow
