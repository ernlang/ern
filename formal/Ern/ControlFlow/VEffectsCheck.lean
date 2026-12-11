import Ern.ControlFlow.VValidity
import Ern.ConcurrencyModel.WitnessSafeExec

/-!
# Checks of the premises on the effects of content

Decision support for the witnesses of the design text of the evaluation model, section
B1.4.1.4. The premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `ValidityCorr`
quantify over every leaf. A step has an effect only on a leaf of the places of its states or of the operands of its
request (`touch_lt`): under that bound each premise follows from a decidable check on the leaves
below it. The checks are stronger than the premises: they read an upper approximation of the
leaves a step reads. They establish nothing by themselves.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract}

/-! ## The leaves of the effects of a request -/

/-- The leaves a request may read (Spec 1 §63, §66; C5): those of an ordinary read, the leaves of
the source of a transfer, the leaves of the sources of a by-value context creation. -/
def EReq.rsupp : EReq → RefState → RefState → List Nat
  | .kernel (.read _ ls) _, _, _ => ls
  | .kernel (.transfer src _) _, s, _ => footprint s.1.P src
  | .spawnVal _ _ vs, _, s' => vs.flatMap fun v => footprint s'.1.P v.1
  | _, _, _ => []

/-- The leaves in which a request may write, move or store a content (Spec 1 §63, §65, §67, §68,
§77; C5, C39). -/
def EReq.fsupp : EReq → RefState → RefState → List Nat
  | .kernel (.write _ ls) _, _, _ => ls
  | .kernel (.writeShared _ ls) _, _, _ => ls
  | .kernel (.transfer src dst) _, s, _ => (footprint s.1.P src).filterMap (corr s.1.P src dst)
  | .kernel (.store _ p) _, _, _ => [p]
  | .store _ region _ _, _, _ => region
  | .rmw _ l' _ _, _, _ => [l']
  | .cas _ l' _ _ _ _, _, _ => [l']
  | .issue _ _ dst, _, _ => [dst]
  | .spawnVal _ _ vs, _, s' =>
    vs.flatMap fun v => (footprint s'.1.P v.1).filterMap (corr s'.1.P v.1 v.2)
  | _, _, _ => []

/-- An upper approximation of `ObsRec.ReadsVO`, decidable. -/
def ObsRec.ReadsB (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.pre.1.1 l ∧ l ∈ x.req.rsupp x.pre.1 x.post.1

instance (x : ObsRec ks K) (l : Nat) : Decidable (x.ReadsB ks l) := by
  unfold ObsRec.ReadsB; infer_instance

/-- An upper approximation of `ObsRec.Touches`, decidable. -/
abbrev ObsRec.TouchesB (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  x.FixesV ks l ∨ x.ReadsB ks l ∨ x.InvalidatesV ks l

/-- An upper approximation of `VConflictAt`, decidable. -/
def VConflictB (ks : KShared) (x y : ObsRec ks K) (l : Nat) : Prop :=
  ((x.FixesV ks l ∨ x.InvalidatesV ks l) ∧ y.TouchesB ks l) ∨
    ((y.FixesV ks l ∨ y.InvalidatesV ks l) ∧ x.TouchesB ks l)

instance (x y : ObsRec ks K) (l : Nat) : Decidable (VConflictB ks x y l) := by
  unfold VConflictB; infer_instance

section Supp

variable {x y : ObsRec ks K} {l : Nat}

theorem readsB_of_reads (h : x.ReadsVO ks l) : x.ReadsB ks l := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨a, ls, w, e, hl⟩ | ⟨l', hl'⟩
  · obtain ⟨c, r, o, pre, post⟩ := x
    subst e
    exact hl
  · obtain ⟨c, r, o, pre, post⟩ := x
    cases r with
    | kernel op w =>
      cases op with
      | transfer src dst => exact List.mem_of_find?_eq_some hl'
      | _ => cases hl'
    | spawnVal ps ls vs =>
      obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some hl'
      exact List.mem_flatMap.2 ⟨v, hv, List.mem_of_find?_eq_some hf⟩
    | _ => cases hl'

theorem touchesB_of_touches (h : x.Touches ks l) : x.TouchesB ks l :=
  Or.imp id (Or.imp readsB_of_reads id) h

theorem vconflictB_of (h : VConflictAt ks x y l) : VConflictB ks x y l := by
  obtain ⟨hx, hy⟩ := h.touches
  rcases h with ⟨hu, -⟩ | ⟨hu, -⟩
  · exact .inl ⟨hu, touchesB_of_touches hy⟩
  · exact .inr ⟨hu, touchesB_of_touches hx⟩

/-- A leaf a step fixes is a leaf of `EReq.fsupp` or a leaf of the domain after the step. -/
theorem fixesV_supp (h : x.FixesV ks l) :
    l ∈ x.req.fsupp x.pre.1 x.post.1 ∨ VDomO ks x.post.1.1 l := by
  obtain ⟨c, r, o, pre, post⟩ := x
  rcases h.2 with h | h | h | h
  · left
    cases r with
    | kernel op w =>
      cases op with
      | write a ls =>
        refine Decidable.byContradiction fun hn => h ?_
        have hn' : ¬ l ∈ ls := hn
        simp only [EReq.written, hn', ↓reduceIte]
      | writeShared a ls =>
        refine Decidable.byContradiction fun hn => h ?_
        have hn' : ¬ l ∈ ls := hn
        simp only [EReq.written, hn', ↓reduceIte]
      | _ => exact absurd rfl h
    | store a region ord w =>
      refine Decidable.byContradiction fun hn => h ?_
      have hn' : ¬ l ∈ region := hn
      simp only [EReq.written, hn', ↓reduceIte]
    | rmw a l' ord f =>
      refine Decidable.byContradiction fun hn => h ?_
      have hne : ¬ l = l' := fun e => hn (List.mem_singleton.2 e)
      simp only [EReq.written, hne, ↓reduceIte]
    | cas a l' s f e rep =>
      refine Decidable.byContradiction fun hn => h ?_
      have hne : ¬ (l = l' ∧ o.1.1.2 = true) := fun e => hn (List.mem_singleton.2 e.1)
      simp only [EReq.written, hne, ↓reduceIte]
    | _ => exact absurd rfl h
  · left
    cases r with
    | kernel op w =>
      cases op with
      | transfer src dst =>
        cases hf : (footprint pre.1.1.P src).find? fun l' =>
            decide (corr pre.1.1.P src dst l' = some l) with
        | none => exact absurd hf h
        | some l₀ =>
          exact List.mem_filterMap.2 ⟨l₀, List.mem_of_find?_eq_some hf,
            of_decide_eq_true (List.find?_some
              (p := fun l' => decide (corr pre.1.1.P src dst l' = some l)) hf)⟩
      | _ => exact absurd rfl h
    | spawnVal ps ls vs =>
      cases hf : (vs.findSome? fun v => (footprint post.1.1.P v.1).find? fun l' =>
          decide (corr post.1.1.P v.1 v.2 l' = some l)) with
      | none => exact absurd hf h
      | some l₀ =>
        obtain ⟨v, hv, hf'⟩ := List.exists_of_findSome?_eq_some hf
        exact List.mem_flatMap.2 ⟨v, hv, List.mem_filterMap.2 ⟨l₀,
          List.mem_of_find?_eq_some hf', of_decide_eq_true (List.find?_some
            (p := fun l' => decide (corr post.1.1.P v.1 v.2 l' = some l)) hf')⟩⟩
    | _ => exact absurd rfl h
  · left
    cases r with
    | kernel op w =>
      cases op with
      | store a p =>
        refine Decidable.byContradiction fun hn => h ?_
        have hne : ¬ l = p := fun e => hn (List.mem_singleton.2 e)
        simp only [storedIn, hne, ↓reduceIte]
      | _ => exact absurd rfl h
    | issue a region dst =>
      refine Decidable.byContradiction fun hn => h ?_
      have hne : ¬ l = dst := fun e => hn (List.mem_singleton.2 e)
      simp only [storedIn, hne, ↓reduceIte]
    | _ => exact absurd rfl h
  · exact .inr h.1

end Supp

/-- A bound on the leaves of the effects of the steps: the places of the states and the leaves
of `EReq.fsupp` are below `B`. -/
def TouchBound (ks : KShared) (steps : List (ObsRec ks K)) (B : Nat) : Prop :=
  ∀ x ∈ steps, x.pre.1.1.P.length ≤ B ∧ x.post.1.1.P.length ≤ B ∧
    ∀ l ∈ x.req.fsupp x.pre.1 x.post.1, l < B

instance (steps : List (ObsRec ks K)) (B : Nat) : Decidable (TouchBound ks steps B) := by
  unfold TouchBound; infer_instance

/-- A leaf on which a step has an effect is below the bound. -/
theorem touch_lt {steps : List (ObsRec ks K)} {B : Nat} (hB : TouchBound ks steps B)
    {x : ObsRec ks K} (hx : x ∈ steps) {l : Nat} (ht : x.TouchesB ks l) : l < B := by
  obtain ⟨h1, h2, h3⟩ := hB x hx
  rcases ht with h | h | h
  · rcases fixesV_supp h with h' | h'
    · exact h3 l h'
    · exact Nat.lt_of_lt_of_le h'.2.1.lt h2
  · exact Nat.lt_of_lt_of_le h.1.2.1.lt h1
  · exact Nat.lt_of_lt_of_le h.1.2.1.lt h1

/-! ## The checks -/

section Check

variable {E U V S : Type} (ks) (L) (Rc : CtlOrders) (σ : Nat → RefState)
  (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (B : Nat)

/-- The check of the classified accesses of `VEffectCorr` for the step `x` of rank `i` and the
leaf `l`. -/
def VEffectAccAt (x : ObsRec ks K) (i l : Nat) : Prop :=
  (x.FixesV ks l → x.vClass ks l = .classified →
    ∃ ax ∈ stepAcc ks L Rc σ (olabels steps) i,
      ax.leaf = l ∧ ax.kind.Writes ∧ ax.order = none) ∧
  (x.ReadsB ks l → x.vClass ks l = .classified →
    ∃ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf = l ∧ ax.order = none)

instance (x : ObsRec ks K) (i l : Nat) : Decidable (VEffectAccAt ks L Rc σ steps x i l) := by
  unfold VEffectAccAt; infer_instance

/-- The check of the other classes of `VEffectCorr` for the step `x` of rank `i` and the leaf
`l`. -/
def VEffectCapAt (x : ObsRec ks K) (i l : Nat) : Prop :=
  (x.TouchesB ks l → x.vClass ks l = .realized → x.req.IsTransfer = false →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧ (x.FixesV ks l ∨ x.InvalidatesV ks l)) ∧
  (x.vClass ks l = .logical →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧
      ∀ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf ≠ l) ∧
  (x.EndsValidityV ks l → ∀ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf ≠ l)

instance (x : ObsRec ks K) (i l : Nat) : Decidable (VEffectCapAt ks L Rc σ steps x i l) := by
  unfold VEffectCapAt; infer_instance

/-- The check of `VEffectCorr` on the leaves below `B`; every step has an event. -/
def VEffectCheck : Prop :=
  ∀ i (h : i < steps.length), (ρ.ev i).isSome = true ∧ ∀ l, l < B →
    VEffectAccAt ks L Rc σ steps steps[i] i l ∧ VEffectCapAt ks L Rc σ steps steps[i] i l

instance : Decidable (VEffectCheck ks L Rc σ steps ρ B) := by
  unfold VEffectCheck; infer_instance

instance [Events.Enum E] [DecidableEq E] [DecidableRel G.HB] (lbls : List Label)
    (i j l : Nat) (m : Mode) : Decidable (EffHandoff σ lbls G ρ i j l m) := by
  unfold EffHandoff; infer_instance

/-- The check of `EffectHandoff` for the steps `x` and `y` of ranks `i` and `j` and the leaf
`l`. -/
def EffectHandoffAt (x y : ObsRec ks K) (i j l : Nat) : Prop :=
  x.ctx ≠ y.ctx → VConflictB ks x y l →
    ((∀ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf ≠ l) ∨
      (∀ ax ∈ stepAcc ks L Rc σ (olabels steps) j, ax.leaf ≠ l)) →
    IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l) →
    EffHandoff σ (olabels steps) G ρ i j l (y.vMode ks l)

instance [Events.Enum E] [DecidableEq E] [DecidableRel G.HB] (x y : ObsRec ks K)
    (i j l : Nat) : Decidable (EffectHandoffAt ks L Rc σ steps G ρ x y i j l) := by
  unfold EffectHandoffAt; infer_instance

/-- The check of `EffectHandoff` on the leaves below `B`. -/
def EffectHandoffCheck : Prop :=
  ∀ j (hj : j < steps.length), ∀ i (hi : i < j), ∀ l, l < B →
    EffectHandoffAt ks L Rc σ steps G ρ (steps[i]'(Nat.lt_trans hi hj)) steps[j] i j l

instance [Events.Enum E] [DecidableEq E] [DecidableRel G.HB] :
    Decidable (EffectHandoffCheck ks L Rc σ steps G ρ B) := by
  unfold EffectHandoffCheck; infer_instance

/-- The check of `ValidityOnce` on the leaves below `B`. -/
def ValidityOnceCheck : Prop :=
  ∀ i (hi : i < steps.length), ∀ l, l < B →
    (steps[i].EndsValidityV ks l →
      ∀ j (hj : j < steps.length), i < j → ¬ steps[j].TouchesB ks l) ∧
    (steps[i].BeginsValidityV ks l →
      ∀ j (hj : j < steps.length), steps[j].TouchesB ks l → steps[i].ctx = steps[j].ctx)

instance : Decidable (ValidityOnceCheck ks steps B) := by
  unfold ValidityOnceCheck; infer_instance

/-- The check of `ValidityCorr` for the step `x`, its event `a` and the leaf `l`. -/
def ValidityCorrAt (sid : E → S) (ι : Nat → S) (x : ObsRec ks K) (l : Nat) (a : E) : Prop :=
  ((x.FixesV ks l ∨ x.ReadsB ks l) → x.vClass ks l = .classified → G.IsAcc a ∧ sid a = ι l) ∧
    (x.EndsValidityV ks l → G.EndOf a (ι l))

instance [DecidableEq U] [DecidableEq V] [DecidableEq S] (sid : E → S) (ι : Nat → S)
    (x : ObsRec ks K) (l : Nat) : DecidablePred (ValidityCorrAt ks G sid ι x l) := fun a => by
  unfold ValidityCorrAt; infer_instance

/-- The check of `ValidityCorr` on the leaves below `B`. -/
def ValidityCorrCheck (sid : E → S) (ι : Nat → S) : Prop :=
  ∀ i (h : i < steps.length), ∀ l, l < B →
    OptP (ρ.ev i) (ValidityCorrAt ks G sid ι steps[i] l) True

instance [DecidableEq U] [DecidableEq V] [DecidableEq S] (sid : E → S) (ι : Nat → S) :
    Decidable (ValidityCorrCheck ks steps G ρ B sid ι) := by
  unfold ValidityCorrCheck; infer_instance

variable {ks L Rc σ steps G ρ B}

/-- `ValidityCorr` from its check under the bound. -/
theorem validityCorr_of_check {sid : E → S} {ι : Nat → S} (hB : TouchBound ks steps B)
    (h : ValidityCorrCheck ks steps G ρ B sid ι) : ValidityCorr ks steps G ρ sid ι := by
  refine ⟨fun i x l a hx hfr hcl ha => ?_, fun i x l a hx he ha => ?_⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have ht : steps[i].TouchesB ks l := hfr.elim .inl fun hr => .inr (.inl (readsB_of_reads hr))
    have hc := h i hi l (touch_lt hB (List.getElem_mem hi) ht)
    rw [ha] at hc
    exact hc.1 (hfr.imp_right readsB_of_reads) hcl
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have ht : steps[i].TouchesB ks l :=
      .inr (.inr ((invalidatesV_iff (ks := ks)).2 (.inl he)))
    have hc := h i hi l (touch_lt hB (List.getElem_mem hi) ht)
    rw [ha] at hc
    exact hc.2 he

/-- `VEffectCorr` from its check under the bound. -/
theorem veffectCorr_of_check (hB : TouchBound ks steps B)
    (h : VEffectCheck ks L Rc σ steps ρ B) : VEffectCorr ks L Rc σ steps ρ := by
  have key : ∀ {i : Nat} {x : ObsRec ks K} {l : Nat}, steps[i]? = some x → x.TouchesB ks l →
      ∃ hi : i < steps.length, steps[i] = x ∧ l < B := by
    intro i x l hx ht
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hx
    exact ⟨hi, e, touch_lt hB (e ▸ List.getElem_mem hi) ht⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx _
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hx
    exact Option.isSome_iff_exists.1 (h i hi).1
  · intro i x l hx hf hc
    obtain ⟨hi, rfl, hl⟩ := key hx (Or.inl hf)
    obtain ⟨ax, hax, h1, h2, h3⟩ := ((h i hi).2 l hl).1.1 hf hc
    exact ⟨ax, stepAccess_of_mem hax, h1, h2, h3⟩
  · intro i x l hx hr hc
    have hrb := readsB_of_reads hr
    obtain ⟨hi, rfl, hl⟩ := key hx (Or.inr (Or.inl hrb))
    obtain ⟨ax, hax, h1, h2⟩ := ((h i hi).2 l hl).1.2 hrb hc
    exact ⟨ax, stepAccess_of_mem hax, h1, h2⟩
  · intro i x l hx ht hc hnt
    have htb := touchesB_of_touches ht
    obtain ⟨hi, rfl, hl⟩ := key hx htb
    exact ((h i hi).2 l hl).2.1 htb hc hnt
  · intro i x l hx hc
    obtain ⟨hi, rfl, hl⟩ := key hx (Or.inr (Or.inr (vClass_logical hc)))
    obtain ⟨h1, h2⟩ := ((h i hi).2 l hl).2.2.1 hc
    exact ⟨h1, fun ax hax => h2 ax (mem_stepAcc hax)⟩
  · intro i x l hx he
    obtain ⟨hi, rfl, hl⟩ := key hx (Or.inr (Or.inr (invalidatesV_iff.2 (.inl he))))
    exact fun ax hax => ((h i hi).2 l hl).2.2.2 he ax (mem_stepAcc hax)

/-- `EffectHandoff` from its check under the bound. -/
theorem effectHandoff_of_check [Events.Enum E] [DecidableEq E] [DecidableRel G.HB]
    (hB : TouchBound ks steps B) (h : EffectHandoffCheck ks L Rc σ steps G ρ B) :
    EffectHandoff ks L Rc σ steps G ρ := by
  intro i j x y l hij hx hy hctx hc hna hinc
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have hl := touch_lt hB (List.getElem_mem hi) (touchesB_of_touches hc.touches.1)
  exact h j hj i hij l hl hctx (vconflictB_of hc)
    (hna.imp (fun h ax hax => h ax (stepAccess_of_mem hax))
      fun h ax hax => h ax (stepAccess_of_mem hax)) hinc

/-- `ValidityOnce` from its check under the bound. -/
theorem validityOnce_of_check (hB : TouchBound ks steps B)
    (h : ValidityOnceCheck ks steps B) : ValidityOnce ks steps := by
  refine ⟨fun i j x y l hij hx hy he ht => ?_, fun i j x y l hx hy hb ht => ?_⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    have htb := touchesB_of_touches ht
    exact (h i hi l (touch_lt hB (List.getElem_mem hj) htb)).1 he j hj hij htb
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    have htb := touchesB_of_touches ht
    exact (h i hi l (touch_lt hB (List.getElem_mem hj) htb)).2 hb j hj htb

end Check

/-! ## The requests of a step, read on a decidable test -/

/-- The operands of an ordinary read. -/
def EReq.readOf : EReq → Option (Nat × List Nat)
  | .kernel (.read a ls) _ => some (a, ls)
  | _ => none

/-- The operands of a transfer. -/
def EReq.transferOf : EReq → Option (Nat × Nat)
  | .kernel (.transfer src dst) _ => some (src, dst)
  | _ => none

theorem readOf_eq {r : EReq} {a : Nat} {ls : List Nat} (h : r.readOf = some (a, ls)) :
    ∃ w, r = .kernel (.read a ls) w := by
  cases r with
  | kernel op w =>
    cases op with
    | read a' ls' => cases h; exact ⟨w, rfl⟩
    | _ => cases h
  | _ => cases h

theorem transferOf_eq {r : EReq} {src dst : Nat} (h : r.transferOf = some (src, dst)) :
    ∃ w, r = .kernel (.transfer src dst) w := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src' dst' => cases h; exact ⟨w, rfl⟩
    | _ => cases h
  | _ => cases h

end Ern.ControlFlow
