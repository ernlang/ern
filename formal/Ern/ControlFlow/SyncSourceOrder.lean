import Ern.ControlFlow.SyncSource
import Ern.ControlFlow.Propagation

/-!
# The order of the sources of `Synchronized` observations

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, on the
objects of `SyncSource`. The design text is not normative; the frozen specifications prevail.

* `SrcRel`, `srcRel_hb`, `wf_causal_with`: the relation from the event of a source to the event
  of the step that observes it is included in `hb` (C33); the closure of `po ∪ sw ∪ rf` augmented
  with any relation included in `hb` is well founded under `NoThinAir_ERN` and a finite causal
  past (C34).
* `justified_exists`: on a finite list of steps, a step has a justified value for a
  `Synchronized` leaf as soon as the initial content is eligible or a fixing step has its event
  before for `hb`; the source is a maximal fixing step.
* `srcStep_unique`, `justified_unique`: when the fixing steps before a step are pairwise
  comparable for `hb`, its source and its justified value are unique.
* `fixersClassified_of_inherited`, `fixers_comparable`, `fixersComparable_of_safe`: on a safe
  concurrent trace, the fixing steps of a `Synchronized` leaf have a classified non-atomic write
  access to it, and two of them that have an event are comparable for `hb` (C44, C51 item 2(d),
  2(e)).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {ks : KShared} {K : TyContract}

/-! ## The source relation is included in `hb` (C33, C34) -/

section Order

variable {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)}

/-- The relation from the event of a source to the event of the step that observes it
(B1.4.1.4): `a` is the event of a step that is a source of the step of event `d`, for some
`Synchronized` leaf. -/
def SrcRel (ks : KShared) (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S)
    (ρ : StepEvents E) (a d : E) : Prop :=
  ∃ k j l, ρ.ev k = some a ∧ ρ.ev j = some d ∧ SrcStep ks steps G ρ j l k

/-- **C33; B1.4.1.4**: the source relation is included in `hb`. -/
theorem srcRel_hb {a d : E} (h : SrcRel ks steps G ρ a d) : G.HB a d := by
  obtain ⟨k, j, l, ha, hd, -, ⟨a', d', ha', hd', hhb⟩, -⟩ := h
  rw [ha] at ha'
  rw [hd] at hd'
  cases ha'
  cases hd'
  exact hhb

/-- `hb` is included in the closure of `po ∪ sw ∪ rf` (C33, C34). -/
theorem hb_causal {a b : E} (h : G.HB a b) : Relation.TransGen G.PoSwRf a b :=
  G.tg_poSwRf (R := G.PoSw)
    (fun _ _ (h : G.PoSw _ _) => Or.elim h Or.inl fun h => Or.inr (Or.inl h)) h

/-- **C34**: the closure of `po ∪ sw ∪ rf` augmented with a relation included in `hb` is the
closure of `po ∪ sw ∪ rf`. Generic on the graphs. -/
theorem causal_with {R : E → E → Prop} (hR : ∀ a b, R a b → G.HB a b) {a b : E}
    (h : Relation.TransGen (fun a b => G.PoSwRf a b ∨ R a b) a b) :
    Relation.TransGen G.PoSwRf a b := by
  induction h with
  | single h => exact h.elim .single fun h => hb_causal (hR _ _ h)
  | tail _ h ih => exact ih.trans (h.elim .single fun h => hb_causal (hR _ _ h))

/-- **C34**: under `NoThinAir_ERN` and a finite causal past, the closure of `po ∪ sw ∪ rf`
augmented with a relation included in `hb` is well founded. Generic on the graphs. -/
theorem wf_causal_with {R : E → E → Prop} (hR : ∀ a b, R a b → G.HB a b)
    (h6 : G.NoThinAirERN) (hf : G.FiniteCausalPast) :
    WellFounded (Relation.TransGen fun a b => G.PoSwRf a b ∨ R a b) :=
  Subrelation.wf (fun h => causal_with hR h) (G.wf_causal h6 hf)

/-- **C33, C34; B1.4.1.4**: under `EventConsistent` and a finite causal past, the closure of
`po ∪ sw ∪ rf` augmented with the source relation is well founded. -/
theorem wf_causal_src (hc : G.EventConsistent) (hf : G.FiniteCausalPast) :
    WellFounded (Relation.TransGen fun a b => G.PoSwRf a b ∨ SrcRel ks steps G ρ a b) :=
  wf_causal_with (fun _ _ h => srcRel_hb h) hc.2.2.2.2.2.1 hf

/-! ## Existence of a justified value (B1.4.1.4) -/

/-- `StepPrec` is transitive. -/
theorem stepPrec_trans {i j k : Nat} (h : StepPrec G ρ i j) (h' : StepPrec G ρ j k) :
    StepPrec G ρ i k := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨b', c, hb', hc, hbc⟩ := h'
  rw [hb] at hb'
  cases hb'
  exact ⟨a, c, ha, hc, hab.trans hbc⟩

/-- `StepPrec` is irreflexive when `hb` is (C34.5). -/
theorem stepPrec_irrefl (hirr : G.HbIrrefl) (i : Nat) : ¬ StepPrec G ρ i i := by
  rintro ⟨a, b, ha, hb, hab⟩
  rw [ha] at hb
  cases hb
  exact hirr a hab

/-- A nonempty list has a maximal element for a decidable transitive irreflexive relation. -/
theorem exists_maximal {α : Type} {R : α → α → Prop} [DecidableRel R]
    (htr : ∀ a b c, R a b → R b c → R a c) (hirr : ∀ a, ¬ R a a) :
    ∀ F : List α, F ≠ [] → ∃ m ∈ F, ∀ x ∈ F, ¬ R m x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton.2 rfl, fun x hx => by
      rw [List.mem_singleton.1 hx]; exact hirr a⟩
  | a :: b :: F, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_maximal htr hirr (b :: F) (fun e => by cases e)
    by_cases h : R m a
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hirr _
      · exact fun hax => hmax x hx (htr _ _ _ h hax)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact hmax x hx

/-- **B1.4.1.4; B1.6, P29**: existence of a justified value. On a finite list of steps and a
graph whose `hb` is irreflexive (C34.5) and decidable, if the initial content of the
`Synchronized` leaf `l` is eligible at the step `j`, or if a step that fixes `l` has its event
before the event of `j` for `hb`, then `j` has a justified value for `l`. When a fixing step is
before `j`, the source is a maximal one among the finitely many fixing steps before `j`, and the
value is the content that it fixes; otherwise the value is the declared initial content. -/
theorem justified_exists [DecidableRel G.HB] (hirr : G.HbIrrefl) {st₀ : EState}
    {init0 : Nat → Nat} {j l : Nat}
    (h : InitEligible st₀ steps j l ∨
      ∃ k, (fixS ks steps l k).isSome = true ∧ StepPrec G ρ k j) :
    ∃ v, Justified ks st₀ steps G ρ init0 j l v := by
  have hF : ∀ k, k ∈ (List.range steps.length).filter (fun k =>
      decide ((fixS ks steps l k).isSome = true ∧ StepPrec G ρ k j)) ↔
      ((fixS ks steps l k).isSome = true ∧ StepPrec G ρ k j) := fun k => by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨fixS_lt h.1, h⟩⟩
  by_cases hne : (List.range steps.length).filter (fun k =>
      decide ((fixS ks steps l k).isSome = true ∧ StepPrec G ρ k j)) = []
  · have hno : ∀ k, (fixS ks steps l k).isSome = true → ¬ StepPrec G ρ k j := fun k hk hp => by
      have hm := (hF k).2 ⟨hk, hp⟩
      rw [hne] at hm
      cases hm
    rcases h with he | ⟨k, hk, hp⟩
    · exact ⟨init0 l, .inr ⟨⟨hno, he⟩, rfl⟩⟩
    · exact absurd hp (hno k hk)
  · obtain ⟨m, hm, hmax⟩ := exists_maximal (R := StepPrec G ρ)
      (fun _ _ _ => stepPrec_trans) (stepPrec_irrefl hirr) _ hne
    obtain ⟨hfm, hpm⟩ := (hF m).1 hm
    cases hv : fixS ks steps l m with
    | none => rw [hv] at hfm; cases hfm
    | some v =>
      exact ⟨v, .inl ⟨m, ⟨hfm, hpm, fun k' hk' h12 => hmax k' ((hF k').2 ⟨hk', h12.2⟩) h12.1⟩,
        hv⟩⟩

/-! ## Conditional uniqueness (B1.4.1.4) -/

/-- The steps that fix the leaf `l` and have their event before the event of `j` for `hb` are
pairwise comparable for `hb`. -/
def FixersComparable (ks : KShared) (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S)
    (ρ : StepEvents E) (j l : Nat) : Prop :=
  ∀ k k', (fixS ks steps l k).isSome = true → (fixS ks steps l k').isSome = true →
    StepPrec G ρ k j → StepPrec G ρ k' j → k = k' ∨ StepPrec G ρ k k' ∨ StepPrec G ρ k' k

/-- **B1.4.1.4**: when the fixing steps before `j` are pairwise comparable for `hb`, the source
of `j` for the leaf `l` is unique. -/
theorem srcStep_unique {j l k k' : Nat} (hc : FixersComparable ks steps G ρ j l)
    (h : SrcStep ks steps G ρ j l k) (h' : SrcStep ks steps G ρ j l k') : k = k' := by
  rcases hc k k' h.1 h'.1 h.2.1 h'.2.1 with e | hkk | hkk
  · exact e
  · exact absurd ⟨hkk, h'.2.1⟩ (h.2.2 k' h'.1)
  · exact absurd ⟨hkk, h.2.1⟩ (h'.2.2 k h.1)

/-- **B1.4.1.4**: when the fixing steps before `j` are pairwise comparable for `hb`, the
justified value of `j` for the leaf `l` is unique. -/
theorem justified_unique {st₀ : EState} {init0 : Nat → Nat} {j l v v' : Nat}
    (hc : FixersComparable ks steps G ρ j l) (h : Justified ks st₀ steps G ρ init0 j l v)
    (h' : Justified ks st₀ steps G ρ init0 j l v') : v = v' := by
  rcases h with ⟨k, hk, hv⟩ | ⟨hi, hv⟩
  · rcases h' with ⟨k', hk', hv'⟩ | ⟨hi', -⟩
    · rw [srcStep_unique hc hk hk', hv'] at hv
      exact (Option.some.inj hv).symm
    · exact absurd hk.2.1 (hi'.1 k hk.1)
  · rcases h' with ⟨k', hk', -⟩ | ⟨-, hv'⟩
    · exact absurd hk'.2.1 (hi.1 k' hk'.1)
    · exact hv.symm.trans hv'

end Order

/-! ## Comparability on a safe concurrent trace (C44, C51 item 2(d)) -/

section Safe

variable {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {L : MutexLayout}

/-- The projected labels of a list of steps of the instance. -/
abbrev olabels (steps : List (ObsRec ks K)) : List Label :=
  steps.map fun x => eLabel x.req x.ctx x.obs.1

/-- The projected labels are those of the steps with their `Atomic` observations. -/
theorem olabels_toE (steps : List (ObsRec ks K)) :
    ((steps.map ObsRec.toE).map fun x => eLabel x.req x.ctx x.obs) = olabels steps := by
  rw [List.map_map]
  rfl

/-- The fixing steps of the `Synchronized` leaf `l` are classified (C36, C38, C39; B1.4.1.4): a
step that fixes `l` has, among its classified accesses, a non-atomic write access to `l`. It
holds when the inherited `writeShared` steps are legal (`fixersClassified_of_inherited`). -/
def FixersClassified (ks : KShared) (L : MutexLayout) (R₀ : CtlOrders) (σ : Nat → RefState)
    (steps : List (ObsRec ks K)) (l : Nat) : Prop :=
  ∀ k, (fixS ks steps l k).isSome = true →
    ∃ x, StepAccess ks L R₀ σ (olabels steps) k x ∧ x.leaf = l ∧ x.kind.Writes ∧ x.order = none

/-- **C36, C38, C39, C51 item 2(e); B1.4.1.4**: the fixing steps of a `Synchronized` leaf are
classified as soon as the inherited `writeShared` steps satisfy the table of C51 item 2(e)
(`InheritedLegal`, a field of the safe concurrent traces). An ordinary write and a concurrent
`writeShared` of kind `store` always have a non-atomic write access to each leaf of their region
that is not `Atomic`; an inherited `writeShared` is classified exactly when it satisfies the
discipline acceptance. -/
theorem fixersClassified_of_inherited {R₀ : CtlOrders} {σ : Nat → RefState} {l : Nat}
    (hin : InheritedLegal ks (olabels steps)) : FixersClassified ks L R₀ σ steps l := by
  intro k hk
  have hs : SyncLeaf ks l := fixS_sync hk
  have hna : ¬ AtomicLeaf ks l := fun ha => by
    unfold AtomicLeaf at ha
    rw [hs] at ha
    cases ha
  have hlt : k < steps.length := fixS_lt hk
  have hkl : k < (olabels steps).length := by rw [List.length_map]; exact hlt
  have hin' := hin k hkl
  have hlab : (olabels steps)[k] = eLabel (steps[k]'hlt).req (steps[k]'hlt).ctx
      (steps[k]'hlt).obs.1 := List.getElem_map ..
  have hw : ((steps[k]'hlt).req.plainW l).isSome = true := by
    unfold fixS at hk
    simp only [hs, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.bind_some] at hk
    exact hk
  rw [hlab] at hin'
  generalize steps[k]'hlt = y at hlab hw hin'
  obtain ⟨c, r, o, pre, post⟩ := y
  have key : ∃ acc, classify ks L R₀ (σ k) (eLabel r c o.1) = some acc ∧
      ∃ x ∈ acc, x.leaf = l ∧ x.kind.Writes ∧ x.order = none := by
    cases r with
    | kernel op w =>
      cases op with
      | write a ls =>
        have hl : l ∈ ls := by
          by_cases hl : l ∈ ls
          · exact hl
          · simp [EReq.plainW, hl] at hw
        exact ⟨_, rfl, ⟨l, .write, none, .modify⟩, List.mem_map.2 ⟨l, hl, rfl⟩, rfl, trivial,
          rfl⟩
      | writeShared a ls =>
        have hl : l ∈ ls := by
          by_cases hl : l ∈ ls
          · exact hl
          · simp [EReq.plainW, hl] at hw
        have hd : WriteDisciplineOK ks ls none .store := hin'
        have hc : classify ks L R₀ (σ k) (.kernel c (.writeShared a ls)) =
            some (sharedWrites ks ls none .store) := by
          simp only [classify, hd, ↓reduceIte]
        refine ⟨sharedWrites ks ls none .store, hc, ⟨l, .write, none, .observe⟩,
          List.mem_map.2 ⟨l, hl, by simp only [hna, ↓reduceIte]⟩, rfl, trivial, rfl⟩
      | _ => cases hw
    | store a region ord w =>
      have hl : l ∈ region := by
        by_cases hl : l ∈ region
        · exact hl
        · simp [EReq.plainW, hl] at hw
      exact ⟨sharedWrites ks region ord .store, rfl, ⟨l, .write, none, .observe⟩,
        List.mem_map.2 ⟨l, hl, by simp only [hna, ↓reduceIte]⟩, rfl, trivial, rfl⟩
    | _ => cases hw
  obtain ⟨acc, hc, x, hx, h1, h2, h3⟩ := key
  exact ⟨x, ⟨hkl, acc, hlab ▸ hc, hx⟩, h1, h2, h3⟩

/-- **C44, C51 item 2(d); B1.4.1.4**: on a safe concurrent trace, two distinct steps that fix the
`Synchronized` leaf `l`, have a classified non-atomic write access to it and have an event, are
comparable for `hb`. Two steps of one context are ordered by `po` (C28); two steps of distinct
contexts form a pair in conflict, ordered by its handoff when it is exclusive (`pair_exclusive`)
and by the field of the `Synchronized` leaves otherwise (`pair_synchronized`). -/
theorem fixers_comparable {pm : ProviderMeta} {R₀ : CtlOrders} {σ : Nat → RefState}
    {statics : Statics} {D : AccessData G (olabels steps) ρ} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hK : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L R₀ σ (olabels steps) G ρ D) {l : Nat}
    (hacc : FixersClassified ks L R₀ σ steps l) {k k' : Nat}
    (hk : (fixS ks steps l k).isSome = true) (hk' : (fixS ks steps l k').isSome = true)
    {a a' : E} (ha : ρ.ev k = some a) (ha' : ρ.ev k' = some a') (hne : k ≠ k') :
    G.HB a a' ∨ G.HB a' a := by
  have key : ∀ {i j : Nat} {b d : E}, (fixS ks steps l i).isSome = true →
      (fixS ks steps l j).isSome = true → ρ.ev i = some b → ρ.ev j = some d → i < j →
      G.HB b d ∨ G.HB d b := by
    intro i j b d hi hj hb hd hij
    obtain ⟨y, hy⟩ : ∃ y, steps[i]? = some y :=
      ⟨steps[i]'(fixS_lt hi), List.getElem?_eq_getElem (fixS_lt hi)⟩
    obtain ⟨x, hx⟩ : ∃ x, steps[j]? = some x :=
      ⟨steps[j]'(fixS_lt hj), List.getElem?_eq_getElem (fixS_lt hj)⟩
    have hyE : (steps.map ObsRec.toE)[i]? = some y.toE := by rw [List.getElem?_map, hy]; rfl
    have hxE : (steps.map ObsRec.toE)[j]? = some x.toE := by rw [List.getElem?_map, hx]; rfl
    have hKE : Corresponds G σ ((steps.map ObsRec.toE).map fun x => eLabel x.req x.ctx x.obs)
        ρ := by rw [olabels_toE]; exact hK
    by_cases hc : y.ctx = x.ctx
    · exact .inl (.single (.inl (steps_po hKE hyE hxE hij hc hb hd)))
    · obtain ⟨xa, hxa, hxl, hxw, hxo⟩ := hacc i hi
      obtain ⟨ya, hya, hyl, -, -⟩ := hacc j hj
      have hil : i < (olabels steps).length := by rw [List.length_map]; exact fixS_lt hi
      have hjl : j < (olabels steps).length := by rw [List.length_map]; exact fixS_lt hj
      have hci : ctxAt (olabels steps) i = y.ctx := by
        rw [ctxAt_eq hil, List.getElem_map]
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hy
        exact refLabel_requester _ _ _
      have hcj : ctxAt (olabels steps) j = x.ctx := by
        rw [ctxAt_eq hjl, List.getElem_map]
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
        exact refLabel_requester _ _ _
      have hp : ConflictPair ks L R₀ σ (olabels steps) i j xa ya :=
        ⟨hij, hxa, hya, hxl.trans hyl.symm, by rw [hci, hcj]; exact hc, .inl hxw, .inl hxo⟩
      have hsl : SyncLeaf ks xa.leaf := by rw [hxl]; exact fixS_sync hi
      have hdec : Decidable (ExclusivePair ks σ (olabels steps) i j xa ya) := by
        unfold ExclusivePair
        infer_instance
      cases hdec with
      | isTrue hx' =>
        refine .inl (pair_exclusive hdd hst h0 hK hS hp hx' (fun hcf => ?_) hb hd)
        have e : some Discipline.synchronized = some Discipline.confined := hsl.symm.trans hcf
        cases e
      | isFalse hx' => exact pair_synchronized hS hp hx' hsl hb hd
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact key hk hk' ha ha' hlt
  · exact (key hk' hk ha' ha hgt).symm

/-- **C44, C51 item 2(d), 2(e); B1.4.1.4**: on a safe concurrent trace, the steps that fix a
`Synchronized` leaf `l` before any step are pairwise comparable for `hb`: the source and the
justified value of every step for `l` are unique (`srcStep_unique`, `justified_unique`). The
fixing steps are classified by the field of the inherited accesses. -/
theorem fixersComparable_of_safe {pm : ProviderMeta} {R₀ : CtlOrders} {σ : Nat → RefState}
    {statics : Statics} {D : AccessData G (olabels steps) ρ} (hdd : DDSound ks.toK)
    (hst : StaticsOK statics) (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hK : Corresponds G σ (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L R₀ σ (olabels steps) G ρ D) (l j : Nat) :
    FixersComparable ks steps G ρ j l := by
  have hacc : FixersClassified ks L R₀ σ steps l := fixersClassified_of_inherited hS.inherited
  intro k k' hk hk' hp hp'
  by_cases hne : k = k'
  · exact .inl hne
  · obtain ⟨a, d, ha, hd, -⟩ := hp
    obtain ⟨a', d', ha', -, -⟩ := hp'
    rcases fixers_comparable hdd hst h0 hK hS hacc hk hk' ha ha' hne with h | h
    · exact .inr (.inl ⟨a, a', ha, ha', h⟩)
    · exact .inr (.inr ⟨a', a, ha', ha, h⟩)

end Safe

end Ern.ControlFlow
