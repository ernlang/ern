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

An O4 moves the entries of `V` with the value (`storedInv_transfer`), under the `HXfer` that its legality
requires; an O8 establishes the passive representation of the stored authority (`storedInv_install`).

The transfers of a C5 move the entries of `V` one after the other, each one as an O4 (`storedInv_transfers`, `storedInv_launch`).

Not covered, see `Obligations`: `issue`, the other effects without a separately
classified write, and the content of Atomic and Synchronized leaves.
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

/-! ## The transfer O4 (S1 §63; B3.9.1) -/

/-- A leaf put on `l` by an O4 is a leaf of the source that corresponds to `l` (S1 §63.2). -/
theorem sourceOf_some {S : SC} {src dst l l₀ : Nat} (h : sourceOf S src dst l = some l₀) :
    l₀ ∈ region S src ∧ corr S.P src dst l₀ = some l :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The source of the leaf that corresponds to a leaf of the source is this leaf (S1 §63.2: the
correspondence is positional). -/
theorem sourceOf_corr {S : SC} (hw : WF3 S.flat) {src dst l l₀ : Nat} (hd : dst < S.P.length)
    (hl : l₀ ∈ region S src) (hc : corr S.P src dst l₀ = some l) : sourceOf S src dst l = some l₀ := by
  cases h : sourceOf S src dst l with
  | none => exact absurd hc (by simpa using List.find?_eq_none.1 h l₀ hl)
  | some l₁ =>
    obtain ⟨h₁, h₂⟩ := sourceOf_some h
    rw [SyncInitAux.corr_inj (t := S.flat) hw hd (l₀ + l₁ + 1) l₁ l₀ (by omega) (by omega) h₂ hc
      (mem_footprint.1 h₁).2.2 (mem_footprint.1 hl).2.2]

/-- Under the same shape, each leaf of the destination has a source leaf (S1 §63.2). -/
theorem sourceOf_dst {S : SC} (hw : WF3 S.flat) {src dst l : Nat} (hsh : SameShape S.P src dst)
    (hd : dst < S.P.length) (hl : l ∈ region S dst) : ∃ l₀, sourceOf S src dst l = some l₀ := by
  obtain ⟨hlt, hlf, hp⟩ := mem_footprint.1 hl
  obtain ⟨r, hr, hrs, hc⟩ := hsh.2 l (List.mem_range.2 hlt) hp
  have hk := hsh.1 r hr hrs
  rw [hc] at hk
  simp only [OptP, kids_nil_iff.2 hlf, List.length_nil] at hk
  have hrl := kids_nil_iff.1 (List.eq_nil_of_length_eq_zero hk.symm)
  exact ⟨r, sourceOf_corr hw hd (mem_footprint.2 ⟨List.mem_range.1 hr, hrl, hrs⟩) hc⟩

/-- What the effect of an O4 on the contents needs, apart from the rights that legalize it (S1 §63): it is what an O4 and a transfer phase of C5 have in common (S2 C5.2). -/
structure Conveys (S : SC) (c src dst : Nat) : Prop where
  live : S.Live c
  srcUsable : (S.view c).Usable src
  dstUsable : (S.view c).Usable dst
  sameShape : SameShape S.P src dst
  srcInit : ∀ l ∈ region S src, S.I l = .init
  dstNotInit : ∀ l ∈ region S dst, S.I l ≠ .init
  disjoint : ¬ overlap S.P src dst
  dstUsableAfter : (transferEff (S.view c) src dst).Usable dst

theorem transferPre_conveys {k : K} {S : SC} {c src dst : Nat} (hp : TransferPreC k S c src dst) : Conveys S c src dst :=
  ⟨SC.live_of_hasRight hp.srcRight, hp.srcUsable, hp.dstUsable, hp.sameShape, hp.srcInit, hp.dstNotInit, hp.disjoint, hp.dstUsableAfter⟩

/-- The effect of an O4 on the leaves, the holders and the usability (S1 §63; S2 C2), in terms of the state of
all contexts. -/
theorem conveyed_facts {S : SC} {c src dst : Nat} (hw : WF3 (S.view c))
    (hp : Conveys S c src dst) :
    (transferEffC S c src dst).P.length = S.P.length ∧
    (∀ l, isLeaf (transferEffC S c src dst).P l ↔ isLeaf S.P l) ∧
    (∀ q l, l ∈ region (transferEffC S c src dst) q ↔ l ∈ region S q) ∧
    (∀ q, (transferEffC S c src dst).flat.Usable q ↔ S.flat.Usable q) ∧
    (∀ l, (transferEffC S c src dst).I l =
      if l ∈ region S dst then .init else if l ∈ region S src then .moved else S.I l) ∧
    ∀ a q, HeldBy (transferEffC S c src dst) a q ↔
      (HeldBy S a q ∧ ¬ partOf S.P q src) ∨
        ∃ r, HeldBy S a r ∧ partOf S.P r src ∧ corr S.P src dst r = some q := by
  have hlive : S.Live c := hp.live
  have hP : ∀ l, isLeaf (transferEffC S c src dst).P l ↔ isLeaf S.P l := fun l => by
    show isLeaf (transferEff (S.view c) src dst).P l ↔ isLeaf (S.view c).P l
    simp only [isLeaf, transfer_len, transfer_parentOf]
  refine ⟨transfer_len (S.view c) src dst, hP, fun q l => ?_, fun q => ?_, fun l => rfl, fun a q => ?_⟩
  · simp only [region, mem_footprint, hP]
    show (l < (transferEff (S.view c) src dst).P.length ∧ _ ∧
      partOf (transferEff (S.view c) src dst).P l q) ↔ _
    rw [transfer_len, transfer_partOf]; exact Iff.rfl
  · refine (PreservationAux.set_usable (t := transferEff (S.view c) src dst)
      fun f => SC.mem_view_F hlive).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact PreservationAux.view_usable_flat hlive (transfer_usable_back hw hp.srcUsable h)
    · exact transfer_usable_fwd hw hp.dstUsableAfter
        ((usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).2 h)
  · have hA : (transferEffC S c src dst).A[a]? = (S.A[a]?).map fun y =>
        if heldIn S.P src y.holder then { y with holder := mvTo S.P src dst y.holder } else y :=
      transfer_A_get (S.view c) src dst a
    unfold HeldBy
    rw [hA]
    cases hy : S.A[a]? with
    | none => simp
    | some y =>
      simp only [Option.map_some, Option.some.injEq, exists_eq_left']
      cases hh : y.holder with
      | frame f => simp [heldIn, hh]
      | place r =>
        by_cases hr : partOf S.P r src
        · have hc := hp.sameShape.1 r (List.mem_range.2 hr.1) hr
          obtain ⟨r', hr'⟩ : ∃ r', corr S.P src dst r = some r' := by
            cases h : corr S.P src dst r with
            | none => rw [h] at hc; exact hc.elim
            | some r' => exact ⟨r', rfl⟩
          simp only [heldIn, hr, ite_true, mvTo, hr', Option.getD_some, Holder.place.injEq]
          constructor
          · rintro ⟨h₁, h₂, rfl⟩; exact .inr ⟨r, ⟨h₁, h₂, rfl⟩, hr, hr'⟩
          · rintro (⟨⟨-, -, rfl⟩, hn⟩ | ⟨r₂, ⟨h₁, h₂, rfl⟩, -, hc'⟩)
            · exact absurd hr hn
            · rw [hr'] at hc'; exact ⟨h₁, h₂, Option.some.inj hc'⟩
        · simp only [heldIn, hr, ite_false, hh, Holder.place.injEq]
          constructor
          · rintro ⟨h₁, h₂, rfl⟩; exact .inl ⟨⟨h₁, h₂, rfl⟩, hr⟩
          · rintro (⟨h, -⟩ | ⟨r₂, ⟨-, -, rfl⟩, hr₂, -⟩)
            · exact h
            · exact absurd hr₂ hr

theorem transfer_facts {k : K} {S : SC} {c src dst : Nat} (hk : KInvCA S)
    (hp : TransferPreC k S c src dst) :
    (transferEffC S c src dst).P.length = S.P.length ∧
    (∀ l, isLeaf (transferEffC S c src dst).P l ↔ isLeaf S.P l) ∧
    (∀ q l, l ∈ region (transferEffC S c src dst) q ↔ l ∈ region S q) ∧
    (∀ q, (transferEffC S c src dst).flat.Usable q ↔ S.flat.Usable q) ∧
    (∀ l, (transferEffC S c src dst).I l =
      if l ∈ region S dst then .init else if l ∈ region S src then .moved else S.I l) ∧
    ∀ a q, HeldBy (transferEffC S c src dst) a q ↔
      (HeldBy S a q ∧ ¬ partOf S.P q src) ∨
        ∃ r, HeldBy S a r ∧ partOf S.P r src ∧ corr S.P src dst r = some q :=
  conveyed_facts (PreservationAux.view_facts hk (SC.live_of_hasRight hp.srcRight)).1 (transferPre_conveys hp)

/-- B3.9.1, row of O4: with `HXfer`, a transfer moves the entries of `V` with the value and keeps the four
components of `StoredInv`. -/
theorem storedInv_conveyed {st st' : Shared} {c src dst : Nat} (hw : WF3 st.S.flat) (hwv : WF3 (st.S.view c))
    (hp : Conveys st.S c src dst) (hx : HXfer Θ st.S.P src dst)
    (hS : st'.S = transferEffC st.S c src dst) (hV : st'.V = moveContents st.S src dst st.V)
    (hL : HeldAtLeaf st.S) (h : StoredInv Θ st) : StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
  have hlive : st.S.Live c := hp.live
  obtain ⟨-, fL, fR, fU, fI, fH⟩ := conveyed_facts hwv hp
  have hd : dst < st.S.P.length := hp.dstUsable.lt
  have hdf : st.S.flat.Usable dst := PreservationAux.view_usable_flat hlive hp.dstUsable
  have hsf : st.S.flat.Usable src := PreservationAux.view_usable_flat hlive hp.srcUsable
  have hsd : ∀ {l}, l ∈ region st.S src → l ∉ region st.S dst := fun h₁ h₂ => hp.disjoint ⟨_, h₁, h₂⟩
  have under : ∀ {q l}, st.S.flat.Usable q → l ∈ region st.S q → st.S.flat.Usable l := fun hq hl =>
    usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hl).2.2 hq
  have onDst : ∀ {l₀ l}, l₀ ∈ region st.S src → corr st.S.P src dst l₀ = some l → l ∈ region st.S dst :=
    fun h₁ h₂ => (SyncInitAux.corr_leaf' (t := st.S.flat) hw hd hp.sameShape h₁ h₂).1
  have regime : ∀ {l₀ l}, l₀ ∈ region st.S src → corr st.S.P src dst l₀ = some l →
      (Ordinary Θ l₀ ↔ Ordinary Θ l) := fun h₁ h₂ => by
    have := hx _ h₁; rw [h₂] at this; exact Decidable.not_iff_not.1 this.1
  have noneS : ∀ {l}, l ∉ region st.S dst → sourceOf st.S src dst l = none := fun {l} hl => by
    cases e : sourceOf st.S src dst l with
    | none => rfl
    | some l₀ => obtain ⟨h₁, h₂⟩ := sourceOf_some e; exact absurd (onDst h₁ h₂) hl
  have cont : ∀ {l}, ContentLeaf Θ st'.S l ↔ isLeaf st.S.P l ∧ st.S.flat.Usable l ∧
      (l ∈ region st.S dst ∨ l ∉ region st.S src ∧ st.S.I l = .init) ∧ Ordinary Θ l := fun {l} => by
    unfold ContentLeaf
    rw [hS, fL, fU, fI]
    by_cases h₁ : l ∈ region st.S dst
    · simp [h₁]
    · by_cases h₂ : l ∈ region st.S src <;> simp [h₁, h₂]
  have srcLeaf : ∀ {l₀}, l₀ ∈ region st.S src → Ordinary Θ l₀ → ContentLeaf Θ st.S l₀ := fun h₁ ho =>
    ⟨(mem_footprint.1 h₁).2.1, under hsf h₁, hp.srcInit _ h₁, ho⟩
  have heldPart : ∀ {a q}, HeldBy st.S a q → ∀ l ∈ region st.S q, l = q := fun ha l hl =>
    Ern.ControlFlow.partOf_leaf (hL _ _ ha) (mem_footprint.1 hl).2.2
  have leafAt : ∀ {a q}, HeldBy st.S a q → q ∈ region st.S q := fun {a q} ha => by
    have hlf := hL a q ha
    obtain ⟨y, hy, ya, -, hh⟩ := ha
    have := hw.holders a y hy ya
    rw [hh] at this
    exact mem_footprint.2 ⟨this.lt, hlf, this.lt, .inl rfl⟩
  have srcHeld : ∀ {a r}, HeldBy st.S a r → partOf st.S.P r src → r ∈ region st.S src := fun ha hr =>
    mem_footprint.2 ⟨hr.1, hL _ _ ha, hr⟩
  have noDst : ∀ {a q}, HeldBy st.S a q → q ∉ region st.S dst := fun {a q} ha hq =>
    hp.dstNotInit q hq (h.holderInit a q ha q (leafAt ha))
  refine ⟨⟨fun l => ?_, fun a l ha hl => ?_, fun a b q ha hb => ?_, fun a q ha l hl => ?_⟩, fun a q ha => ?_⟩
  · rw [cont, hV]
    unfold moveContents
    by_cases h₁ : l ∈ region st.S dst
    · obtain ⟨l₀, e⟩ := sourceOf_dst hw hp.sameShape hd h₁
      obtain ⟨h₂, h₃⟩ := sourceOf_some e
      rw [e]
      show st.V l₀ ≠ none ↔ _
      rw [h.vInvO l₀]
      exact ⟨fun hc => ⟨(mem_footprint.1 h₁).2.1, under hdf h₁, .inl h₁, (regime h₂ h₃).1 hc.2.2.2⟩,
        fun hc => srcLeaf h₂ ((regime h₂ h₃).2 hc.2.2.2)⟩
    · rw [noneS h₁]
      by_cases h₂ : l ∈ region st.S src
      · simp [h₁, h₂]
      · simp only [h₂, ite_false, h₁, false_or, not_false_eq_true, true_and]; exact h.vInvO l
  · rw [hS, fH] at ha
    obtain ⟨-, -, -, ho⟩ := cont.1 hl
    rw [hV]; unfold moveContents
    rcases ha with ⟨ha, hn⟩ | ⟨r, ha, hr, hc⟩
    · have hl' : l ∉ region st.S src := fun hs => hn (mem_footprint.1 hs).2.2
      rw [noneS (noDst ha)]
      simp only [hl', ite_false]
      obtain ⟨h₁, h₂, h₃, -⟩ := cont.1 hl
      exact h.storedRepr a l ha ⟨h₁, h₂, h₃.elim (fun hd' => absurd hd' (noDst ha)) (·.2), ho⟩
    · have hrs := srcHeld ha hr
      rw [sourceOf_corr hw hd hrs hc]
      exact h.storedRepr a r ha (srcLeaf hrs ((regime hrs hc).2 ho))
  · rw [hS, fH] at ha hb
    rcases ha with ⟨ha, hn⟩ | ⟨r, ha, hr, hc⟩ <;> rcases hb with ⟨hb, hn'⟩ | ⟨r', hb, hr', hc'⟩
    · exact h.storedUnique a b q ha hb
    · exact absurd (onDst (srcHeld hb hr') hc') (noDst ha)
    · exact absurd (onDst (srcHeld ha hr) hc) (noDst hb)
    · have : r = r' := SyncInitAux.corr_inj (t := st.S.flat) hw hd (r + r' + 1) r r' (by omega) (by omega) hc hc' hr hr'
      subst this; exact h.storedUnique a b r ha hb
  · rw [hS] at ha hl ⊢
    replace hl := (fR q l).1 hl
    rw [fH] at ha
    rw [fI]
    rcases ha with ⟨ha, hn⟩ | ⟨r, ha, hr, hc⟩
    · obtain rfl := heldPart ha l hl
      have : l ∉ region st.S src := fun hs => hn (mem_footprint.1 hs).2.2
      simp only [noDst ha, this, ite_false]
      exact h.holderInit a l ha l hl
    · have hq := onDst (srcHeld ha hr) hc
      obtain rfl := Ern.ControlFlow.partOf_leaf (mem_footprint.1 hq).2.1 (mem_footprint.1 hl).2.2
      simp [hq]
  · rw [hS] at ha ⊢
    rw [fH] at ha
    rw [fL]
    rcases ha with ⟨ha, -⟩ | ⟨r, ha, hr, hc⟩
    · exact hL a q ha
    · exact (mem_footprint.1 (onDst (srcHeld ha hr) hc)).2.1

theorem storedInv_transfer {k : K} {st st' : Shared} {c src dst : Nat} (hk : KInvCA st.S)
    (hp : TransferPreC k st.S c src dst) (hx : HXfer Θ st.S.P src dst)
    (hS : st'.S = transferEffC st.S c src dst) (hV : st'.V = moveContents st.S src dst st.V)
    (hL : HeldAtLeaf st.S) (h : StoredInv Θ st) : StoredInv Θ st' ∧ HeldAtLeaf st'.S :=
  storedInv_conveyed hk.1.1.2 (PreservationAux.view_facts hk (SC.live_of_hasRight hp.srcRight)).1 (transferPre_conveys hp) hx hS hV hL h

/-! ## The transfers of a creation C5 (B7.5; S2 C5) -/

/-- The correspondence of two places reads the parts only (S1 §40, §63.2). -/
theorem corr_congr {P P' : List Place} (hl : P'.length = P.length) (hp : parentOf P' = parentOf P) (src dst r : Nat) : corr P' src dst r = corr P src dst r := by
  have hk : ∀ x, kids P' x = kids P x := fun x => by unfold kids; rw [hl, hp]
  have key : ∀ n r, corrF P' src dst n r = corrF P src dst n r := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro r; simp only [corrF, hp, ih, hk]
  exact key r r

/-- `HXfer` reads the parts of the places only (S1 §40, §63.2). -/
theorem HXfer.congr {P P' : List Place} (hl : P'.length = P.length) (hp : parentOf P' = parentOf P) {src dst : Nat} (h : HXfer Θ P src dst) : HXfer Θ P' src dst := by
  intro l hl'
  rw [corr_congr hl hp]
  exact h l ((footprint_congr hl hp src) ▸ hl')

/-- Each transfer phase of a C5 conveys its value, its destination being storage of the new frame (S2 C5, items 1 to 4). -/
theorem valTransfer_conveys {k : K} {fin : S3} {S : SC} {c src dst : Nat} (hp : ValTransferPre k fin S c src dst) (hown : TransferPreserveAux.FrameOwned S.P dst) : Conveys S c src dst :=
  ⟨SC.live_of_hasRight hp.srcRight, hp.srcUsable, hp.dstUsable, hp.sameShape, hp.srcInit, hp.dstNotInit, hp.disjoint, TransferPreserveAux.transfer_usable_frameOwned hp.dstUsable hown⟩

/-- What a transfer phase of a C5 leaves is again a state where the next one takes place (S2 C5.2). -/
theorem valTransfer_base {k : K} {fin : S3} {S : SC} {c src dst : Nat} (hk : TransferPreserveAux.KBase S) (hp : ValTransferPre k fin S c src dst) (hown : TransferPreserveAux.FrameOwned S.P dst) :
    TransferPreserveAux.KBase (transferEffC S c src dst) :=
  have hc := valTransfer_conveys hp hown
  TransferPreserveAux.transfer_base hk hc.live hc.srcUsable hc.dstUsable hp.depsValid hc.sameShape hc.disjoint hc.dstUsableAfter

/-- The transfers of a C5 end no storage and revive none (S2 C5; S1 §63). -/
theorem transfers_usable {k : K} {fin : S3} {c q : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, ValTransfersPre k fin c S vs → TransferPreserveAux.KBase S →
    (∀ v ∈ vs, TransferPreserveAux.FrameOwned S.P v.2) → ((transfersEff c S vs).flat.Usable q ↔ S.flat.Usable q)
  | [], _, _, _, _ => Iff.rfl
  | v :: vs, S, ⟨hp, hrest⟩, hk, hown => by
    have hc := valTransfer_conveys hp (hown v (.head _))
    exact (transfers_usable (S := transferEffC S c v.1 v.2) hrest (valTransfer_base hk hp (hown v (.head _))) fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))).trans
      ((conveyed_facts (TransferPreserveAux.view_facts_base hk hc.live).1 hc).2.2.2.1 q)

/-- **The transfers of a C5 keep the contents and the stored authorities coherent** (B1-R02; B3.9.1; B7.5, phase 2), one after the other, each one in the state that the earlier ones have left. -/
theorem storedInv_transfers {k : K} {fin : S3} {c : Nat} : ∀ {vs : List (Nat × Nat)} {st : Shared}, ValTransfersPre k fin c st.S vs → TransferPreserveAux.KBase st.S →
    (∀ v ∈ vs, TransferPreserveAux.FrameOwned st.S.P v.2) → (∀ v ∈ vs, HXfer Θ st.S.P v.1 v.2) → HeldAtLeaf st.S → StoredInv Θ st →
    StoredInv Θ ⟨transfersEff c st.S vs, carryContents c st.S vs st.V, st.L⟩ ∧ HeldAtLeaf (transfersEff c st.S vs)
  | [], _, _, _, _, _, hL, h => ⟨h, hL⟩
  | v :: vs, st, ⟨hp, hrest⟩, hk, hown, hx, hL, h => by
    have hc := valTransfer_conveys hp (hown v (.head _))
    obtain ⟨h₁, h₂⟩ := storedInv_conveyed (st' := ⟨transferEffC st.S c v.1 v.2, moveContents st.S v.1 v.2 st.V, st.L⟩) hk.2.1 (TransferPreserveAux.view_facts_base hk hc.live).1 hc (hx v (.head _)) rfl rfl hL h
    have hlen : (transferEffC st.S c v.1 v.2).P.length = st.S.P.length := transfer_len (st.S.view c) v.1 v.2
    have hpar : parentOf (transferEffC st.S c v.1 v.2).P = parentOf st.S.P := transfer_parentOf (st.S.view c) v.1 v.2
    exact storedInv_transfers (st := ⟨transferEffC st.S c v.1 v.2, moveContents st.S v.1 v.2 st.V, st.L⟩) hrest
      (valTransfer_base hk hp (hown v (.head _)))
      (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (fun w hw => (hx w (.tail _ hw)).congr hlen hpar) h₂ h₁

/-! ## The installation O8 (S1 §65; B3.9.1) -/

/-- B3.9.1, row of O8: the installation of the authority `x` in the leaf `p` establishes its passive
representation there if the leaf is ordinary, and keeps the four components of `StoredInv`. -/
theorem storedInv_install {st st' : Shared} {c x p : Nat} (hk : KInvCA st.S) (hp : StorePreC st.S c x p)
    (hS : st'.S = storeEffC st.S c x p) (hV : st'.V = setContents Θ st.V [p] [Θ.repr x])
    (hL : HeldAtLeaf st.S) (h : StoredInv Θ st) : StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
  have hlive : st.S.Live c := SC.live_of_hasRight hp.right
  have hw : WF3 st.S.flat := hk.1.1.2
  have hdh := hp.derivedHeld
  obtain ⟨y, hy, ya, yo, -⟩ : ∃ y, st.S.A[x]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧
      y.holder = .frame (st.S.view c).top := by
    cases e : (st.S.view c).A[x]? with
    | none => rw [e] at hdh; exact hdh.elim
    | some y => rw [e] at hdh; exact ⟨y, e, hdh⟩
  have hv : (st.S.view c).A[x]? = some y := hy
  have hE : st'.S = st.S.set { st.S.view c with
      A := (st.S.view c).A.set x { y with holder := .place p }
      D := fun q => if q = p then (st.S.view c).D p ++ [x] else (st.S.view c).D q
      I := fun l => if l = p then .init else (st.S.view c).I l } := by
    rw [hS]; unfold storeEffC storeEff; rw [hv]
  have hP : st'.S.P = st.S.P := by rw [hE]; rfl
  have hI : ∀ l, st'.S.I l = if l = p then .init else st.S.I l := fun l => by rw [hE]; rfl
  have hU : ∀ q, st'.S.flat.Usable q ↔ st.S.flat.Usable q := fun q => by
    rw [hE]; exact PreservationAux.set_usable_iff rfl rfl
  have hA : ∀ b, st'.S.A[b]? = if b = x then some { y with holder := .place p } else st.S.A[b]? := fun b => by
    rw [hE]
    show ((st.S.view c).A.set x { y with holder := .place p })[b]? = _
    rw [List.getElem?_set]
    by_cases e : b = x
    · subst e; simp [lt_of_getElem? hv]
    · simp only [Ne.symm e, e, ite_false]; rfl
  have hH : ∀ a q, HeldBy st'.S a q ↔ (a = x ∧ q = p) ∨ (a ≠ x ∧ HeldBy st.S a q) := fun a q => by
    unfold HeldBy; rw [hA]
    by_cases e : a = x
    · subst e
      simp only [ite_true, Option.some.injEq, exists_eq_left', ya, Holder.place.injEq, true_and, ne_eq,
        not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h.2.symm, fun h => ⟨yo, h.symm⟩⟩
    · simp [e]
  have noP : ∀ {a}, ¬ HeldBy st.S a p := fun {a} hz => by
    obtain ⟨z, hz, za, -, zh⟩ := hz
    have := hp.free a (List.mem_range.2 (lt_of_getElem? hz))
    rw [show (st.S.view c).A[a]? = some z from hz] at this
    exact this za zh
  have hpl : isLeaf st.S.P p := hp.leaf
  have hpu : st.S.flat.Usable p := PreservationAux.view_usable_flat hlive hp.usable
  have hset : ∀ l, setContents Θ st.V [p] [Θ.repr x] l =
      if l = p ∧ Ordinary Θ l then some (Θ.repr x) else st.V l := fun l => by
    unfold setContents
    by_cases ho : Ordinary Θ l <;> by_cases e : l = p <;> simp [assoc, ho, e]
  have hC : ∀ l, ContentLeaf Θ st'.S l ↔ (l = p ∧ Ordinary Θ l) ∨ ContentLeaf Θ st.S l := fun l => by
    unfold ContentLeaf; rw [hP, hU, hI]
    by_cases e : l = p
    · subst e; simp only [ite_true, true_and]
      exact ⟨fun h => .inl h.2.2, fun h => ⟨hpl, hpu, h.elim id (·.2.2.2)⟩⟩
    · simp [e]
  refine ⟨⟨fun l => ?_, fun a l ha hl => ?_, fun a b q ha hb => ?_, fun a q ha l hl => ?_⟩, fun a q ha => ?_⟩
  · rw [hV, hset, hC]
    by_cases e : l = p ∧ Ordinary Θ l
    · rw [ite_eq_left e]; exact ⟨fun _ => .inl e, fun _ => by simp⟩
    · rw [ite_eq_right e]; exact (h.vInvO l).trans ⟨.inr, fun h' => h'.resolve_left e⟩
  · rw [hV, hset]
    rcases (hH a l).1 ha with ⟨rfl, rfl⟩ | ⟨hn, ha⟩
    · simp [hl.2.2.2]
    · have e : l ≠ p := fun e => noP (e ▸ ha)
      simp only [e, false_and, ite_false]
      exact h.storedRepr a l ha (((hC l).1 hl).resolve_left fun h => e h.1)
  · rcases (hH a q).1 ha with ⟨rfl, rfl⟩ | ⟨-, ha⟩ <;> rcases (hH b q).1 hb with ⟨rfl, e⟩ | ⟨-, hb⟩
    · rfl
    · exact absurd hb noP
    · exact absurd (e ▸ ha) noP
    · exact h.storedUnique a b q ha hb
  · rw [hP] at hl; rw [hI]
    rcases (hH a q).1 ha with ⟨rfl, rfl⟩ | ⟨-, ha⟩
    · simp [Ern.ControlFlow.partOf_leaf hpl (mem_footprint.1 hl).2.2]
    · split
      · rfl
      · exact h.holderInit a q ha l hl
  · rw [hP]
    rcases (hH a q).1 ha with ⟨rfl, rfl⟩ | ⟨-, ha⟩
    · exact hpl
    · exact hL a q ha

/-- A step that adds the locals of a fresh frame (S1 §72; S2 C4): what it adds has neither content nor stored authority, and what exists is kept. -/
theorem storedInv_fresh {st st' : Shared} {c : Nat} {ps : List Nat} {ls : LocalShape} (hk : KInvCA st.S) (hlive : st.S.Live c) (hsh : ShapeOK st.S.P.length ls.toShape)
    (hP : st'.S.P = enterP (st.S.view c) ls) (hI : ∀ l, st'.S.I l = if st.S.P.length ≤ l then .uninit else st.S.I l) (hA : st'.S.A = (enterEff (st.S.view c) ps ls).A)
    (hU : ∀ q, st'.S.flat.Usable q ↔ (enterEff (st.S.view c) ps ls).Usable q) (hV : st'.V = st.V) (hL : HeldAtLeaf st.S) (hs : StoredInv Θ st) :
    StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
  have hw : WF3 st.S.flat := hk.1.1.2
  have hwv : WF3 (st.S.view c) := (PreservationAux.view_facts hk hlive).1
  have hlen : st.S.P.length = (st.S.view c).P.length := rfl
  have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
    rintro a q ⟨y, hy, ya, ho, hh⟩
    rw [hA] at hy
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
      rw [enter_isLeaf_old hsh hl']
      have : (enterEff (st.S.view c) ps ls).Usable l ↔ st.S.flat.Usable l :=
        ⟨fun h => PreservationAux.view_usable_flat hlive (enter_usable_back hwv h hl'),
          fun h => enter_usable_old ((usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F)
            fun _ => SC.mem_view_F hlive).2 h)⟩
      rw [this]; exact Iff.rfl
  · rw [hP] at hl
    have hl₀ := (enter_footprint_old (s := st.S.view c) hsh (hold a q ha) l).1 hl
    refine ⟨hl₀, fun hi => ?_⟩
    have := (mem_footprint.1 hl₀).1
    have hn : ¬ st.S.P.length ≤ l := Nat.not_le.2 this
    rw [hI l]; simp only [hn, ite_false]; exact hi
  · have ha₀ := hH a q ha
    rw [hP]; exact (enter_isLeaf_old (s := st.S.view c) hsh (hold a q ha₀)).2
      (hL a q ha₀)

/-- A step that ends the frame of a context (S1 §73; S2 C6, C7): the leaves that die lose their entries, the authorities of the frame are released and the others are reanchored. -/
theorem storedInv_leave {st st' : Shared} {c : Nat} (hP : st'.S.P = st.S.P) (hI : st'.S.I = st.S.I) (hdd : st'.S.dead = st.S.dead) (hA : st'.S.A = (exitEff (st.S.view c)).A)
    (hF : ∀ f ∈ st'.S.frames, f ∈ st.S.frames) (hV : st'.V = dropContents st.S st'.S [] st.V) (hL : HeldAtLeaf st.S) (hs : StoredInv Θ st) :
    StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
  have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
    rintro a q ⟨y, hy, ya, ho, hh⟩
    rw [hA] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := exit_get (s := st.S.view c) hy
    refine ⟨y₀, hy₀, exitG_active' hy₀ ya, ?_, ?_⟩
    · refine fun hn => ho ?_
      rcases exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := a) (y := y₀)
        with e | ⟨-, hne, -⟩
      · rw [e]; exact hn
      · exact absurd hn hne
    · rw [← hh]; exact (exitG_same _ _ _ _).2.2.symm
  refine ⟨storedInv_drop (ended := []) hV hP (fun q hq => ?_) (fun l => by rw [hI]; rfl) (fun a q ha => ⟨hH a q ha, by simp⟩) hs, fun a q ha => ?_⟩
  · exact S3.Usable.mono (s' := st'.S.flat) (s := st.S.flat) hP hF (fun q h => (congrFun hdd q).symm.trans h) hq
  · have := hL a q (hH a q ha); rw [hP]; exact this

/-! ## Preservation (B1.1.5, B1.4.5) -/

/-- The usable places after a C4 (S2 C4; S1 §72): those of the state of the creation, seen from the creator. -/
theorem spawn_usable {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} (hk : KInvCA S) (hcl : S.stk c ≠ []) (q : Nat) :
    (spawnEff S c ps ls).flat.Usable q ↔ (enterEff (S.view c) ps ls).Usable q := by
  refine usable_mem_congr (t := enterEff (S.view c) ps ls) (F' := (spawnEff S c ps ls).frames) fun f => ?_
  rw [(PreservationAux.spawn_push (ps := ps) (ls := ls) hk.1.1.1 hcl).mem f]
  show _ ↔ f ∈ S.nF :: (S.view c).F
  rw [List.mem_cons, SC.mem_view_F (SC.live_of_stk hcl)]

/-- What the phases of a C5 start from (S2 C5.1–2): the state of the creation, and destinations that are storage of the new frame. -/
theorem launch_base {k : K} {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} (hk : KInvCA S) (hp : SpawnValPre k S c ps ls vs) :
    TransferPreserveAux.KBase (spawnCreate S c ls) ∧ ∀ v ∈ vs, TransferPreserveAux.FrameOwned (spawnCreate S c ls).P v.2 :=
  ⟨TransferPreserveAux.spawn_base hk hp.creatorLive (fun _ h => absurd h List.not_mem_nil) hp.localsOK, fun w hw => TransferPreserveAux.spawn_frameOwned (hp.freshDst w hw)⟩

/-- **A launch ends no storage and revives none** (B7.5; S2 C4, C5): the existing places keep their usability. -/
theorem launch_usable {k : K} {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} (hk : KInvCA S) (hp : LaunchPre k S c ps ls vs) {q : Nat} (hq : q < S.P.length) :
    (launchEff S c ps ls vs).flat.Usable q ↔ S.flat.Usable q := by
  have made : ∀ ps, S.stk c ≠ [] → ((spawnEff S c ps ls).flat.Usable q ↔ S.flat.Usable q) := fun ps hcl => by
    have hl := SC.live_of_stk hcl
    have view : (S.view c).Usable q ↔ S.flat.Usable q := usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hl
    rw [spawn_usable hk hcl, ← view]
    exact ⟨fun h => enter_usable_back (PreservationAux.view_facts hk hl).1 h hq, enter_usable_old⟩
  cases vs with
  | nil => exact made ps hp.creatorLive
  | cons v vs =>
    have hp : SpawnValPre k S c ps ls (v :: vs) := hp
    obtain ⟨h₁, h₂⟩ := launch_base hk hp
    have hy : (yieldEff (transfersEff c (spawnCreate S c ls) (v :: vs)) ps S.nF).flat.Usable q ↔ (transfersEff c (spawnCreate S c ls) (v :: vs)).flat.Usable q :=
      S3.Usable.congr (s := (transfersEff c (spawnCreate S c ls) (v :: vs)).flat) (s' := (yieldEff (transfersEff c (spawnCreate S c ls) (v :: vs)) ps S.nF).flat) rfl rfl rfl
    exact hy.trans ((transfers_usable hp.transfers h₁ h₂).trans (made [] hp.creatorLive))

/-- **The creation of a context keeps the contents coherent** (B1-R02; B7.5; S2 C4, C5): the fresh locals have no content, each transfer moves its entries with the value, the yielded authorities
change their holder, which was a frame, and no stored authority moves but with its place. -/
theorem storedInv_launch {st st' : Shared} {c : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S)
    (hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs)) (hx : ∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2)
    (hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) (hV : st'.V = carryContents c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs) st.V)
    (hL : HeldAtLeaf st.S) (hs : StoredInv Θ st) : StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
  generalize s.at st.S.P.length = ls at hp hx hS hV
  -- the creation alone
  have created : ∀ (ps : List Nat) {st₁ : Shared}, st.S.stk c ≠ [] → ShapeOK st.S.P.length ls.toShape → st₁.S = spawnEff st.S c ps ls → st₁.V = st.V → StoredInv Θ st₁ ∧ HeldAtLeaf st₁.S := by
    intro ps st₁ hcl hsh hS' hV
    have hlive : st.S.Live c := SC.live_of_stk hcl
    exact storedInv_fresh (ps := ps) hk hlive hsh (by rw [hS']; rfl) (fun l => by rw [hS']; rfl) (by rw [hS']; rfl) (fun q => by rw [hS']; exact spawn_usable hk hcl q) hV hL hs
  cases hb : boards st.S vs with
  | nil => rw [hb] at hp hS hV; exact created ps hp.creatorLive hp.localsOK hS hV
  | cons v l =>
    rw [hb] at hp hS hV hx
    have hp : SpawnValPre Θ.ks.toK st.S c ps ls (v :: l) := hp
    have hS : st'.S = yieldEff (transfersEff c (spawnCreate st.S c ls) (v :: l)) ps st.S.nF := hS
    obtain ⟨h₁, h₂⟩ := created [] (st₁ := ⟨spawnCreate st.S c ls, st.V, st.L⟩) hp.creatorLive hp.localsOK rfl rfl
    obtain ⟨hb₀, hown⟩ := launch_base hk hp
    obtain ⟨h₃, h₄⟩ := storedInv_transfers (st := ⟨spawnCreate st.S c ls, st.V, st.L⟩) hp.transfers hb₀ hown hx h₂ h₁
    -- the yield
    have hH : ∀ a q, HeldBy st'.S a q → HeldBy (transfersEff c (spawnCreate st.S c ls) (v :: l)) a q := by
      rintro a q ⟨y, hy, ya, ho, hh⟩
      rw [hS] at hy
      have hy : (mapI (TransferPreserveAux.yieldF ps st.S.nF) 0 (transfersEff c (spawnCreate st.S c ls) (v :: l)).A)[a]? = some y := hy
      rw [getElem?_mapI] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
      unfold TransferPreserveAux.yieldF at ya ho hh
      split at hh
      · cases hh
      · rename_i hn; simp only [hn, ite_false] at ya ho; exact ⟨y₀, hy₀, ya, ho, hh⟩
    refine ⟨storedInv_same (hV.trans rfl) (fun q => ?_) hH (fun a q _ l hl => ?_) h₃, fun a q ha => ?_⟩
    · have hu : st'.S.flat.Usable q ↔ (transfersEff c (spawnCreate st.S c ls) (v :: l)).flat.Usable q := by rw [hS]; exact S3.Usable.congr (s := (transfersEff c (spawnCreate st.S c ls) (v :: l)).flat) (s' := (yieldEff (transfersEff c (spawnCreate st.S c ls) (v :: l)) ps st.S.nF).flat) rfl rfl rfl
      unfold ContentLeaf; rw [hu, hS]; exact Iff.rfl
    · rw [hS] at hl ⊢; exact ⟨hl, id⟩
    · have := h₄ a q (hH a q ha); rw [hS]; exact this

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
  have quiet : ∀ {t : S3}, t.P = st.S.P → t.A = st.S.A → t.I = st.S.I → t.dead = st.S.dead →
      st'.S = st.S.set t → st'.V = st.V → StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
    intro t e₁ e₂ e₃ e₄ hS' hV
    have hH : ∀ a q, HeldBy st'.S a q ↔ HeldBy st.S a q := fun a q => by
      unfold HeldBy; rw [hS']; show (∃ y, t.A[a]? = _ ∧ _) ↔ _; rw [e₂]
    refine ⟨storedInv_same hV (fun l => ?_) (fun a q => (hH a q).1) (fun a q _ l hl => ?_) hs,
      fun a q ha => ?_⟩
    · have hu : st'.S.flat.Usable l ↔ st.S.flat.Usable l := by
        rw [hS']; exact PreservationAux.set_usable_iff e₁ e₄
      unfold ContentLeaf; rw [hu, hS']; show isLeaf t.P l ∧ _ ∧ t.I l = _ ∧ _ ↔ _; rw [e₁, e₃]
    · rw [hS'] at hl ⊢
      exact ⟨by rw [← e₁]; exact hl, by show _ → t.I l = _; rw [e₃]; exact id⟩
    · have := hL a q ((hH a q).1 ha); rw [hS']; show isLeaf t.P q; rw [e₁]; exact this
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, EnterPreC st.S c ps ls → st'.S = enterEffC st.S c ps ls → st'.V = st.V →
      StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
    intro ps ls hpre hS' hV
    have hlive : st.S.Live c := SC.live_of_stk hpre.callerLive
    have hpush := PreservationAux.enter_push (ps := ps) (ls := ls) hfr hpre.callerLive
    refine storedInv_fresh (ps := ps) hk hlive hpre.localsOK (by rw [hS']; rfl) (fun l => by rw [hS']; rfl) (by rw [hS']; rfl) (fun q => ?_) hV hL hs
    rw [hS']
    refine usable_mem_congr (t := enterEff (st.S.view c) ps ls) (F' := (enterEffC st.S c ps ls).frames) fun f => ?_
    rw [hpush.mem f]
    show _ ↔ f ∈ st.S.nF :: (st.S.view c).F
    rw [List.mem_cons, SC.mem_view_F hlive]
  have ended : st'.S = exitEffC st.S c → (st.S.stk c).tail ≠ [] → st'.V = dropContents st.S st'.S [] st.V → StoredInv Θ st' ∧ HeldAtLeaf st'.S := fun hS' hcall hV =>
    storedInv_leave (c := c) (by rw [hS']; rfl) (by rw [hS']; rfl) (by rw [hS']; rfl) (by rw [hS']; rfl) (fun f hf => exit_frames_sub hfr.nodup hcall (by rw [← hS']; exact hf)) hV hL hs
  have released : ∀ a : Nat, st'.S = st.S.set (releaseEff (st.S.view c) a) → st'.V = st.V → StoredInv Θ st' ∧ HeldAtLeaf st'.S := by
    intro a hS' hV
    cases hx : (st.S.view c).A[a]? with
    | none => exact unchanged (hS'.trans (by unfold releaseEff; rw [hx]; rfl)) hV
    | some x =>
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
  cases r with
  | value τ v => exact unchanged hS hV
  | pure f args => exact unchanged hS hV
  | readV a p => exact unchanged hS hV
  | follow a p s => exact unchanged hS hV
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
  | release a => exact released a hS hV
  | split a p rs =>
    have hS' : st'.S = st.S.set (splitEff (st.S.view c) a (splitRegions st.S rs)) := hS
    have hH : ∀ b q, HeldBy st'.S b q → HeldBy st.S b q := by
      rintro b q ⟨y, hy, ya, ho, hh⟩
      rw [hS'] at hy
      have hy : ((st.S.view c).A ++ (splitRegions st.S rs).map fun r =>
        ⟨.modify, some a, r, .frame (st.S.view c).top, true⟩)[b]? = some y := hy
      rcases Nat.lt_or_ge b (st.S.view c).A.length with hb | hb
      · rw [List.getElem?_append_left hb] at hy; exact ⟨y, hy, ya, ho, hh⟩
      · rw [List.getElem?_append_right hb] at hy
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
        cases hh
    refine ⟨storedInv_same hV (fun l => ?_) hH (fun b q _ l hl => ?_) hs, fun b q hb => ?_⟩
    · have hu : st'.S.flat.Usable l ↔ st.S.flat.Usable l := by
        rw [hS']; exact PreservationAux.set_usable_iff rfl rfl
      unfold ContentLeaf; rw [hu, hS']; exact Iff.rfl
    · rw [hS'] at hl ⊢; exact ⟨hl, id⟩
    · have := hL b q (hH b q hb); rw [hS']; exact this
  | transfer a src a' dst => exact storedInv_transfer hk hpre hc.2.1 hS hV hL hs
  | install x a p => exact storedInv_install hk hpre hS hV hL hs
  | depend a q x =>
    exact quiet rfl rfl rfl rfl (show st'.S = st.S.set (dependEff (st.S.view c) q x) from hS) hV
  | pin a p => exact quiet rfl rfl rfl rfl (show st'.S = st.S.set (pinEff (st.S.view c) p) from hS) hV
  | unpin a p t => exact quiet rfl rfl rfl rfl (show st'.S = st.S.set (unpinEff (st.S.view c) t) from hS) hV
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
  | bootEnter ps ls => exact entered hpre hS hV
  | enter ps s => exact entered hpre hS hV
  | bootExit | exit => exact ended hS hpre.hasCaller (by rw [hV, hS]; rfl)
  | finish =>
    have hS' : st'.S = termEffC st.S c := hS
    refine storedInv_leave (c := c) (by rw [hS']; rfl) (by rw [hS']; rfl) (by rw [hS']; rfl) (by rw [hS']; rfl) (fun f hf => ?_) (by rw [hV, hS]; rfl) hL hs
    rw [hS'] at hf
    have hpar : st.S.ctxParent c ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
    exact (((termEffC_pop hfr.nodup hpre.initialOnly hpar).mem_frames hfr.nodup).1 hf).1
  | launch ps s vs => exact storedInv_launch hk hpre hc.2.1 hS hV hL hs
  | mutex op =>
    cases op with
    | create m | recover m => exact unchanged hS hV
    | unlock m g => exact released g.1 hS hV
    | acquire m sh =>
      simp only [effS] at hS
      split at hS
      · exact derived hS hV
      · exact unchanged hS hV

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

/-! ## The effects of the authority operations (B3.9.1) -/

/-- The actual effects of an O4 (S1 §63; B3.9.1). Contents: each corresponding leaf of the destination receives
the entry of its source leaf, the source leaves lose theirs, the others keep it. Holders: an authority stored
in a part of the source is stored in the corresponding part. Owners: the storage owned by a part of the
source is owned by the corresponding part. Dependencies: the anchors of a part of the source are added to those
of the corresponding part, and the source keeps none. -/
theorem succ_transfer {c a src a' dst : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (h : Succ c (.transfer a src a' dst : Demand Θ) st o w st') :
    ((∀ l₀ ∈ region st.S src, ∀ l, corr st.S.P src dst l₀ = some l → st'.V l = st.V l₀) ∧
      (∀ l ∈ region st.S src, st'.V l = none) ∧
      ∀ l, l ∉ region st.S src → l ∉ region st.S dst → st'.V l = st.V l) ∧
    (∀ b q, HeldBy st'.S b q ↔ (HeldBy st.S b q ∧ ¬ partOf st.S.P q src) ∨
      ∃ r, HeldBy st.S b r ∧ partOf st.S.P r src ∧ corr st.S.P src dst r = some q) ∧
    (∀ q : Nat, st'.S.P[q]? = (st.S.P[q]?).map fun pl : Place =>
      if heldIn st.S.P src pl.owner then { pl with owner := mvTo st.S.P src dst pl.owner } else pl) ∧
    ∀ q x, x ∈ st'.S.D q ↔ ¬ partOf st.S.P q src ∧ (x ∈ st.S.D q ∨
      ∃ r, partOf st.S.P r src ∧ corr st.S.P src dst r = some q ∧ x ∈ st.S.D r) := by
  obtain ⟨hsh, -, hout, hV, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have hw : WF3 st.S.flat := hk.1.1.2
  have hd : dst < st.S.P.length := hpre.dstUsable.lt
  have hS' : st'.S = st.S.set (transferEff (st.S.view c) src dst) := hS
  have hV' : st'.V = moveContents st.S src dst st.V := hV
  have dstOf : ∀ {l l₀}, sourceOf st.S src dst l = some l₀ → partOf st.S.P l dst := fun h =>
    corr_partOf (s := st.S.flat) hw hd _ _ _ (Nat.lt_succ_self _) (sourceOf_some h).2
  refine ⟨⟨fun l₀ hl₀ l hc => ?_, fun l hl => ?_, fun l h₁ h₂ => ?_⟩, fun b q => ?_, fun q => ?_, fun q x => ?_⟩
  · rw [hV']; unfold moveContents; rw [sourceOf_corr hw hd hl₀ hc]
  · rw [hV']; unfold moveContents
    cases e : sourceOf st.S src dst l with
    | none => simp [hl]
    | some l₀ =>
      obtain ⟨h₁, h₂, -⟩ := mem_footprint.1 hl
      exact absurd (hpre.srcInit l hl) (hpre.dstNotInit l (mem_footprint.2 ⟨h₁, h₂, dstOf e⟩))
  · rw [hV']; unfold moveContents
    cases e : sourceOf st.S src dst l with
    | none => simp [h₁]
    | some l₀ =>
      obtain ⟨h₃, h₄⟩ := sourceOf_some e
      have hkids : (kids st.S.P l).length = (kids st.S.P l₀).length := by
        have : OptP (corr st.S.P src dst l₀) (fun r' => (kids st.S.P r').length = (kids st.S.P l₀).length)
          False := hpre.sameShape.1 l₀ (List.mem_range.2 (mem_footprint.1 h₃).1) (mem_footprint.1 h₃).2.2
        rw [h₄] at this; exact this
      rw [show (kids st.S.P l₀) = [] from kids_nil_iff.2 (mem_footprint.1 h₃).2.1] at hkids
      exact absurd (mem_footprint.2 ⟨(dstOf e).1, kids_nil_iff.1 (List.eq_nil_of_length_eq_zero hkids),
        dstOf e⟩) h₂
  · rw [hS]; exact (transfer_facts hk hpre).2.2.2.2.2 b q
  · rw [hS']; exact transfer_P_get (st.S.view c) src dst q
  · rw [hS']
    show (x ∈ if partOf st.S.P q src then [] else st.S.D q ++ movedTo (st.S.view c) src dst q) ↔ _
    by_cases hq : partOf st.S.P q src
    · simp [hq]
    · simp only [hq, ite_false, List.mem_append, not_false_eq_true, true_and]
      refine or_congr Iff.rfl ?_
      unfold movedTo
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_iff]
      exact ⟨fun ⟨r, ⟨_, h₁, h₂⟩, h₃⟩ => ⟨r, h₁, h₂, h₃⟩, fun ⟨r, h₁, h₂, h₃⟩ => ⟨r, ⟨h₁.1, h₁, h₂⟩, h₃⟩⟩

/-- The actual effect of an O8 (S1 §65; B3.9.1): the authority is stored in the target; the target alone receives
its passive representation, if it is ordinary. An observed target has no entry in `V`, before or after. -/
theorem succ_install {c x a p : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hs : StoredInv Θ st) (h : Succ c (.install x a p : Demand Θ) st o w st') :
    HeldBy st'.S x p ∧ (Ordinary Θ p → st'.V p = some (Θ.repr x)) ∧
      (¬ Ordinary Θ p → st.V p = none ∧ st'.V p = none) ∧ ∀ l, l ≠ p → st'.V l = st.V l := by
  obtain ⟨hsh, -, hout, hV, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have hV' : ∀ l, st'.V l = setContents Θ st.V [p] [Θ.repr x] l := fun l => congrFun hV l
  refine ⟨?_, fun ho => ?_, fun ho => ?_, fun l hl => ?_⟩
  · have hdh := hpre.derivedHeld
    cases e : (st.S.view c).A[x]? with
    | none => rw [e] at hdh; exact hdh.elim
    | some y =>
      rw [e] at hdh
      refine ⟨{ y with holder := .place p }, ?_, hdh.1, hdh.2.1, rfl⟩
      rw [show st'.S = st.S.set (storeEff (st.S.view c) x p) from hS]
      unfold storeEff; rw [e]
      show ((st.S.view c).A.set x { y with holder := .place p })[x]? = _
      rw [List.getElem?_set]; simp [lt_of_getElem? e]
  · rw [hV']; simp [setContents, assoc, ho]
  · have : st.V p = none := Decidable.not_not.1 fun hn => ho ((hs.vInvO p).1 hn).2.2.2
    exact ⟨this, by rw [hV']; simp [setContents, ho, this]⟩
  · rw [hV']; simp [setContents, assoc, hl]

/-- The actual effect of an O3 (S1 §62; B1.1.5; B3.9.1): the contents, the initialization and the eligible leaves
are unchanged, the holder of a stored authority included. The authority is no longer active, so no later
exercise of it is legal whatever the content that remains. -/
theorem succ_release {c a : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c (.release a : Demand Θ) st o w st') :
    st'.V = st.V ∧ st'.S.I = st.S.I ∧ (∀ l, ContentLeaf Θ st'.S l ↔ ContentLeaf Θ st.S l) ∧
      (∀ q, ¬ HeldBy st'.S a q) ∧ ∀ d, ¬ (st'.S.view d).Active a := by
  obtain ⟨hsh, -, hout, hV, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  obtain ⟨x, hx, -⟩ := hpre.active
  have hS' : st'.S = st.S.set (releaseEff (st.S.view c) a) := hS
  rw [releaseEff_eq hx] at hS'
  have hA : st'.S.A[a]? = some { x with active := false } := by
    rw [hS']; show ((st.S.view c).A.set a _)[a]? = _
    rw [List.getElem?_set]; simp [lt_of_getElem? hx]
  refine ⟨hV, by rw [hS']; rfl, fun l => ?_, ?_, ?_⟩
  · have : st'.S.flat.Usable l ↔ st.S.flat.Usable l := by
      rw [hS']; exact PreservationAux.set_usable_iff rfl rfl
    unfold ContentLeaf; rw [this, hS']; exact Iff.rfl
  · rintro q ⟨y, hy, ya, -⟩; rw [hA] at hy; cases hy; cases ya
  · rintro d ⟨y, hy, ya⟩
    have hy : st'.S.A[a]? = some y := hy
    rw [hA] at hy; cases hy; cases ya

/-- O2, O5, O15 and O16 change no content (S1 §61, §64, §74, §75; B3.9.1). -/
theorem succ_quiet {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') (hr : match r with
      | .split _ _ _ | .depend _ _ _ | .pin _ _ | .unpin _ _ _ => True
      | _ => False) : st'.V = st.V := by
  have hV := h.2.2.2.1
  cases r <;> first | exact hr.elim | exact hV

/-! ## Coverage of the observed contents (B3.9.1) -/

variable (Θ) in
/-- The check of the coverage of a request (B3.9.1; B1 E37): the target of an O8 and every leaf of the source and
of the destination of an O4, or of a transfer of a C5, are ordinary. An O4 or an O8 on an observed leaf would give it a content without
an actual write observation, which `V` does not represent. The other represented operations need no check:
`covered_effect` shows that they give no content to an observed leaf, except by an actual write. -/
def Covered (S : SC) : Demand Θ → Prop
  | .install _ _ p => Ordinary Θ p
  | .transfer _ src _ dst => ∀ l ∈ region S src ++ region S dst, Ordinary Θ l
  | .launch _ s vs => ∀ v ∈ boards S vs, ∀ l ∈ footprint (enterP S.flat (s.at S.P.length)) v.1 ++ footprint (enterP S.flat (s.at S.P.length)) v.2, Ordinary Θ l
  | _ => True

instance (S : SC) (r : Demand Θ) : Decidable (Covered Θ S r) := by
  cases r <;> unfold Covered <;> infer_instance

/-- `NoUncoveredAt` (B3.9.1; `B1-R02`): at a demand point whose represented environments and states are `A`, every
actual transition of the request that `h` forms there passes the coverage check. It is an obligation of the
judgment on its facts: it is neither a condition of `Legal` nor a filter of transitions. -/
def NoUncoveredAt {X : Type} (m : Mach) (c : Nat) (A : Env → Shared → Prop) (h : Head Θ X) : Prop :=
  ∀ env st, A env st → ∀ r, h.request env = some (.core r) → ∀ o w st', Adm m r st o →
    Succ c r st o w st' → Covered Θ st.S r

/-- The transfers of a C5 change the initialization of their sources and destinations only (S2 C5.2). -/
theorem transfers_init {c l : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, (∀ v ∈ vs, l ∉ region S v.1 ∧ l ∉ region S v.2) → (transfersEff c S vs).I l = S.I l
  | [], _, _ => rfl
  | v :: vs, S, h => by
    obtain ⟨h₁, h₂⟩ := h v (.head _)
    have hlen : (transferEffC S c v.1 v.2).P.length = S.P.length := transfer_len (S.view c) v.1 v.2
    have hpar : parentOf (transferEffC S c v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view c) v.1 v.2
    have ih := transfers_init (c := c) (l := l) (vs := vs) (S := transferEffC S c v.1 v.2) fun w hw => by
      unfold region; rw [footprint_congr hlen hpar, footprint_congr hlen hpar]; exact h w (.tail _ hw)
    show (transfersEff c (transferEffC S c v.1 v.2) vs).I l = _
    rw [ih]
    show (if l ∈ footprint S.P v.2 then InitSt.init else if l ∈ footprint S.P v.1 then .moved else S.I l) = _
    simp [show l ∉ footprint S.P v.1 from h₁, show l ∉ footprint S.P v.2 from h₂]

/-- A covered step gives a content to an observed leaf, or moves one away, only by an actual write observation
on it (B3.9.1): O10, O11 or a successful comparison. An O3, an O9, an O12, an O13 and an O7 establish none. -/
theorem covered_effect {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') (hc : Covered Θ st.S r) {l : Nat} (hl : ¬ Ordinary Θ l) :
    (st'.S.I l = .moved → st.S.I l = .moved) ∧
    (st'.S.I l = .init → st.S.I l = .init ∨ match r, o with
      | .write _ p _, _ | .store _ p _ _, _ | .rmw _ p _ _ _, _ | .cas _ p _ _ _ _ _, .cas _ true =>
          l ∈ region st.S p
      | _, _ => False) := by
  obtain ⟨hsh, -, hout, -, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have wr : ∀ {ls : List Nat}, st'.S = st.S.set (write3Eff (st.S.view c) ls) →
      (st'.S.I l = .moved → st.S.I l = .moved) ∧ (st'.S.I l = .init → st.S.I l = .init ∨ l ∈ ls) := fun {ls} e => by
    have : st'.S.I l = if l ∈ ls then .init else st.S.I l := by rw [e]; rfl
    rw [this]; by_cases h : l ∈ ls <;> simp [h]
  have same : st'.S.I l = st.S.I l → ∀ {p : Prop},
      (st'.S.I l = .moved → st.S.I l = .moved) ∧ (st'.S.I l = .init → st.S.I l = .init ∨ p) := fun e _ => by
    rw [e]; exact ⟨id, .inl⟩
  have lost : ∀ {q : Prop} [Decidable q], st'.S.I l = (if q then .uninit else st.S.I l) → ∀ {p : Prop},
      (st'.S.I l = .moved → st.S.I l = .moved) ∧ (st'.S.I l = .init → st.S.I l = .init ∨ p) := fun e _ => by
    rw [e]; split <;> simp_all
  cases r with
  | write | store | rmw => exact wr hS
  | cas a p sc fl q e n =>
    cases o with
    | cas v b => cases b with
      | false => exact same (by rw [hS]; rfl)
      | true => exact wr hS
    | _ => exact hsh.elim
  | release a =>
    refine same ?_
    rw [show st'.S = st.S.set (releaseEff (st.S.view c) a) from hS]
    show (releaseEff (st.S.view c) a).I l = _
    unfold releaseEff; split <;> rfl
  | install x a p =>
    refine same ?_
    rw [show st'.S = st.S.set (storeEff (st.S.view c) x p) from hS]
    show (storeEff (st.S.view c) x p).I l = _
    unfold storeEff; split
    · show (if l = p then InitSt.init else st.S.I l) = _
      rw [ite_eq_right (fun e : l = p => hl (by rw [e]; exact hc))]
    · rfl
  | transfer a src a' dst =>
    refine same ?_
    rw [show st'.S = st.S.set (transferEff (st.S.view c) src dst) from hS]
    show (if l ∈ region st.S dst then InitSt.init else if l ∈ region st.S src then .moved else st.S.I l) = _
    have h₁ : l ∉ region st.S dst := fun h => hl (hc l (List.mem_append_right _ h))
    have h₂ : l ∉ region st.S src := fun h => hl (hc l (List.mem_append_left _ h))
    simp [h₁, h₂]
  | endV p => exact lost (q := l ∈ footprint st.S.P p) (by rw [hS]; rfl)
  | alloc pr ow s => exact lost (q := st.S.P.length ≤ l) (by rw [hS]; rfl)
  | bootEnter ps ls | enter ps s => exact lost (q := st.S.P.length ≤ l) (by rw [hS]; rfl)
  | launch ps s vs =>
    refine lost (q := st.S.P.length ≤ l) ?_
    have hc : ∀ v ∈ boards st.S vs, ∀ l ∈ footprint (enterP st.S.flat (s.at st.S.P.length)) v.1 ++ footprint (enterP st.S.flat (s.at st.S.P.length)) v.2, Ordinary Θ l := hc
    rw [show st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) from hS]
    cases hb : boards st.S vs with
    | nil => rfl
    | cons v w =>
      rw [hb] at hc
      show (transfersEff c (spawnCreate st.S c (s.at st.S.P.length)) (v :: w)).I l = _
      rw [transfers_init (fun x hx => ⟨fun h => hl (hc x hx l (List.mem_append_left _ h)), fun h => hl (hc x hx l (List.mem_append_right _ h))⟩)]
      rfl
  | mutex op =>
    refine same ?_
    rw [hS]
    cases op with
    | create | recover => rfl
    | acquire => simp only [effS]; split <;> rfl
    | unlock m g => show (releaseEff (st.S.view c) g.1).I l = _; unfold releaseEff; split <;> rfl
  | _ => exact same (by rw [hS]; rfl)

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
  | trap | exhausted => rcases hs with hs | hs <;> cases hs; exact hi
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
