import Ern.Corpus.ControlFlowTracked

/-!
# Control flow corpus: what a created context leaves to the others (test module)

* `Aside.seats`: a step that touches the own things of its context only makes no dependence at a place of the others (B4.7.2; B7.1);
* `covers_seats`: a history of such steps is covered by every bound, the empty one included (B7.9–12).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {s s' : Shared} {a : Nat} {L Y : List Nat} {d : Demand (Θo Φ)} {o : Obs} {w : Edge × Option LVal}

/-- What a place of the others owns, or contains, is of the others. -/
theorem owner_apart {S : SC} {r t : Nat} {pl : Place} (hr : S.P[r]? = some pl) (ho : pl.owner = .place t) (h : ¬ Ours S a (.place t)) : ¬ Ours S a (.place r) := fun ⟨f, hf, e⟩ => by
  cases pframe_iff.1 e with
  | frame h₁ h₂ => cases (show S.P[r]? = _ from h₁).symm.trans hr; rw [ho] at h₂; cases h₂
  | place h₁ h₂ h₃ =>
    cases (show S.P[r]? = _ from h₁).symm.trans hr
    cases ho.symm.trans h₂
    exact h ⟨f, hf, pframe_iff.2 h₃⟩

theorem part_apart {S : SC} (hw : WF3 S.flat) {r t : Nat} (hp : partOf S.P r t) (h : ¬ Ours S a (.place t)) : ¬ Ours S a (.place r) := fun ⟨f, hf, e⟩ => by
  obtain ⟨pr, pt, h₁, h₂, h₃⟩ := hw.ownerOf hp
  refine h ⟨f, hf, pframe_iff.2 ?_⟩
  cases pframe_iff.1 e with
  | frame k₁ k₂ => cases (show S.P[r]? = _ from k₁).symm.trans h₁; exact .frame h₂ (h₃ ▸ k₂)
  | place k₁ k₂ k₃ => cases (show S.P[r]? = _ from k₁).symm.trans h₁; exact .place h₂ (h₃ ▸ k₂) k₃

/-- **A step that touches the own things of its context only makes no dependence at a place of the others**: each one that a storage of theirs bears after the step was there before it, on the same support. -/
theorem Aside.seats (h : Aside a L Y s s') (hk : KInvCA s.S) (hk' : KInvCA s'.S) (hs : Succ a d s o w s') (hkn : ∀ r < s.S.P.length, ∀ x ∈ s.S.D r, x < s.S.A.length) {q r : Nat} {x : Dependence} (hq : q < s.S.P.length) (hno : ¬ Ours s.S a (.place q)) (hx : Seat (Θo Φ) s' q r x) : Seat (Θo Φ) s q r x := by
  have hw : WF3 s.S.flat := hk.1.1.2
  have hw' : WF3 s'.S.flat := hk'.1.1.2
  have hE := succ_extends hs
  -- the record of a place of the others is the same, and what is put in it is not new
  have back : ∀ {t u : Nat} {pl : Place}, t < s.S.P.length → ¬ Ours s.S a (.place t) → s'.S.P[u]? = some pl → pl.owner = .place t → s.S.P[u]? = some pl := fun {t u pl} ht hnt hu ho => by
    rcases h.sites u pl hu with e | ⟨-, e⟩
    · exact e
    · rw [ho] at e
      rcases e with ⟨e, -⟩ | e
      · exact absurd e hnt
      · exact absurd ht (Nat.not_lt.2 e)
  have parts : ∀ {t u : Nat}, t < s.S.P.length → (partOf s'.S.P u t ↔ partOf s.S.P u t) := fun {t u} ht => ⟨fun hp => (hE.partOf (hE.old ht _ u (Nat.lt_succ_self _) hp)).1 hp, fun hp => (hE.partOf hp.1).2 hp⟩
  have owned : ∀ {u}, OwnedIn s'.S.P q u → OwnedIn s.S.P q u ∧ ¬ Ours s.S a (.place u) ∧ u < s.S.P.length := fun {u} hu => by
    induction hu with
    | direct h₁ h₂ h₃ =>
      have h₃ := (parts hq).1 h₃
      have hn := part_apart hw h₃ hno
      have h₁ := back h₃.1 hn h₁ h₂
      exact ⟨.direct h₁ h₂ h₃, owner_apart h₁ h₂ hn, lt_of_getElem? h₁⟩
    | step h₁ h₂ _ ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have h₁ := back i₃ i₂ h₁ h₂
      exact ⟨.step h₁ h₂ i₁, owner_apart h₁ h₂ i₂, lt_of_getElem? h₁⟩
  have bel : Belongs s.S q r ∧ ¬ Ours s.S a (.place r) ∧ r < s.S.P.length := by
    rcases hx.belongs with hp | hp
    · have hp := (parts hq).1 hp
      exact ⟨.inl hp, part_apart hw hp hno, hp.1⟩
    · obtain ⟨h₁, h₂, h₃⟩ := owned hp
      exact ⟨.inr h₁, h₂, h₃⟩
  obtain ⟨hb, hnr, hr⟩ := bel
  -- the authority that `r` holds is the same
  have holds : ∀ {b : Nat} {y : Authority}, s'.S.A[b]? = some y → y.active = true → y.holder = .place r → s.S.A[b]? = some y := fun {b y} hy ya hh => by
    rcases h.made b y hy ya with e | ⟨-, e⟩
    · exact e
    · rw [hh] at e
      rcases e with ⟨e, -⟩ | e
      · exact absurd e hnr
      · exact absurd hr (Nat.not_lt.2 e)
  -- a usable place of the others was usable
  have usable : ∀ {u}, u < s.S.P.length → s'.S.flat.Usable u → s.S.flat.Usable u := fun {u} hu hus => ((succ_usable hk hs hu).1 hus).1
  refine ⟨hb, ?_, fun x₀ e => ?_⟩
  · have ho := hx.own
    cases x with
    | holds b => obtain ⟨y, hy, ya, hh⟩ := ho; exact ⟨y, holds hy ya hh, ya, hh⟩
    | origin z =>
      obtain ⟨b, y, hy, ya, hh, hz⟩ := ho
      have hy₀ := holds hy ya hh
      refine ⟨b, y, hy₀, ya, hh, ?_⟩
      rw [ancs_survive hk hk' hs (lt_of_getElem? hy₀) ⟨y, hy, ya⟩] at hz
      exact (List.mem_filter.1 hz).1
    | direct l => obtain ⟨b, y, hy, ya, hh, hl⟩ := ho; exact ⟨b, y, holds hy ya hh, ya, hh, hl⟩
    | owns u =>
      obtain ⟨⟨pl, hu, hpo⟩, hus⟩ := ho
      have hu := back hr hnr hu hpo
      exact ⟨⟨pl, hu, hpo⟩, usable (lt_of_getElem? hu) hus⟩
    | anchor z => exact ((h.cells r hr hnr).2.1 z).1 ho
    | duty u =>
      obtain ⟨rfl, how, hmin⟩ := ho
      refine ⟨rfl, ?_⟩
      obtain ⟨hus, l, hl, e⟩ := owing_iff.1 how
      obtain ⟨hll, hlf, hpl⟩ := mem_footprint.1 hl
      by_cases hlr : l = u
      · subst hlr
        have hlf₀ := (hE.leaf hr).1 hlf
        refine ⟨owing_iff.2 ⟨usable hr hus, l, by rw [show region s.S l = _ from footprint_leaf hlf₀ hr]; exact .head _, ?_⟩, fun q' hq' hne => absurd (partOf_leaf hlf₀ hq') hne⟩
        exact Classical.byContradiction fun hn => ((h.cells l hr hnr).2.2 hlf₀).2.1 hn e
      · exact absurd (owing_iff.2 ⟨usable_of_partOf hw' _ l u (Nat.lt_succ_self _) hpl hus, l, by rw [show region s'.S l = _ from footprint_leaf hlf hll]; exact .head _, e⟩) (hmin l hpl hlr)
    | pin b =>
      obtain ⟨ob, h₁, h₂, h₃, h₄⟩ := ho
      exact ⟨ob, by rw [← h.pins]; exact h₁, h₂, (hE.leaf hr).1 h₃, h₄⟩
    | indirect | parent => exact ho.elim
  · subst e
    exact active_before hs (hkn r hr x₀ (((h.cells r hr hnr).2.1 x₀).1 hx.own)) (hx.active x₀ rfl)

/-- The operation makes no dependence at a place that existed among the first `N` ones. -/
def Mild (N : Nat) (y : Rec (Θo Φ) Empty) : Prop := ∀ q r x, q < N → Seat (Θo Φ) y.post q r x → Seat (Θo Φ) y.pre q r x

/-- **A history of such operations is covered by every bound** (B4.7.2; B7.9–12): no operation of it has made what a survivor bears. -/
theorem covers_seats {B : Allowance} {st : Shared} {h : Past (Θo Φ) Empty} (hm : ∀ y ∈ h, Mild st.S.P.length y) (hn : ∀ y ∈ h, ∀ e, ¬ y.Creates e) (ha : ∀ q r x, Outlives st (lastOf st h) (.place q) → Belongs (lastOf st h).S q r → x ∈ (lastOf st h).S.D r → (lastOf st h).S.flat.Active x) :
    CoversOwn (Θo Φ) B st h (lastOf st h) := by
  have key : ∀ (n : Nat) (h : Past (Θo Φ) Empty), h.length = n → (∀ y ∈ h, Mild st.S.P.length y) → ∀ q r x, q < st.S.P.length → Seat (Θo Φ) (lastOf st h) q r x → Untouched (Θo Φ) st q r h x := fun n => by
    induction n with
    | zero => intro h hl _ q r x _ hs; cases List.length_eq_zero_iff.1 hl; exact .start hs
    | succ n ih =>
      intro h hl hm q r x hq hs
      rcases List.eq_nil_or_concat h with rfl | ⟨h₀, y, rfl⟩
      · cases hl
      · rw [List.concat_eq_append] at hs hm ⊢
        rw [lastOf_snoc] at hs
        have hp : y.Passes q r x x := ⟨hm y (List.mem_append_right _ (.head _)) q r x hq hs, hs, .inl rfl⟩
        by_cases hb : Seat (Θo Φ) (lastOf st h₀) q r x
        · exact .kept (ih h₀ (by simpa using hl) (fun y hy => hm y (List.mem_append_left _ hy)) q r x hq hb) hp
        · exact .found hb hp
  refine ⟨fun q r x hq hb ho => .inr (.inl (key _ h rfl hm q r x hq.1 ⟨hb, ho, fun a e => ?_⟩)), fun d x _ ⟨y, hy, hc⟩ => absurd hc (hn y hy d)⟩
  subst e; exact ha q r a hq hb ho

end

end Ern.Corpus.ControlFlow.Roles
