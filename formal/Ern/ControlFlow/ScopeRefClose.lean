import Ern.ControlFlow.ScopeRefInv

/-!
# Structured control on the reference instance: the postcondition of the closing of a unit

Exploratory formalization of B2.8.3 of the control flow design text (the projection of
`ScopeClosed` on the fragment), on the reference instance (Spec 1 §57, §70; Spec 2, C2):
`close_post` states what holds after the successful step of the terminal request `free r auth`
of a context.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.EndFree Ern.ConcurrencyModel B2

variable {ks : KShared} {L : MutexLayout}

/-- The successful step of `free r auth` by `c`: `c` is live and the effect of §70 on the view of
`c` is written back (C2). -/
theorem free_step_view {r auth c : Nat} {o : RefObs (.kernel (.free r auth))} {st st' : RefState}
    (h : (refInterface ks L).step (.kernel (.free r auth)) c o st st') :
    st.1.Live c ∧ FreeStep ks.toK r auth (st.1.view c) (.ok (freeEff (st.1.view c) r)) ∧
      st' = (st.1.set (freeEff (st.1.view c) r), st.2.1, st.2.2) ∧
      st'.1.view c = freeEff (st.1.view c) r := by
  obtain ⟨s', hops, rfl⟩ := ref_kernel_step h
  have hcl := opStepC_live hops
  obtain ⟨o₃, hR, ho⟩ := (hops : ViewStep (FreeStep ks.toK r auth) c st.1 (.ok s'))
  cases o₃ with
  | reject => cases ho
  | fail => cases ho
  | ok t =>
    cases ho
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hR
    exact ⟨hcl, hR, rfl, view_set_eq hcl rfl⟩

/-- An authority after `free`, with its fate (§70, `ok` effect): it is the authority of the state
before, made inactive by `freeS` when it covers a released place or is held within the root, then
by the release of the authorities whose holder died. -/
theorem freeEff_A_get_eq {s : S3} {u j : Nat} {y' : Authority} (h : (freeEff s u).A[j]? = some y') :
    ∃ y, s.A[j]? = some y ∧ y'.footprint = y.footprint ∧ y'.holder = y.holder ∧
      (((∃ l ∈ y.footprint, FreedPlace s.P u l) ∨ heldIn s.P u y.holder ∨
        ¬ HolderLive (freeS s u) y.holder) → y'.active = false) := by
  have hA : (freeEff s u).A = (s.A.map fun y =>
      if (∃ l ∈ y.footprint, FreedPlace s.P u l) ∨ heldIn s.P u y.holder then
        { y with active := false } else y).map fun y =>
      if HolderLive (freeS s u) y.holder then y else { y with active := false } := rfl
  rw [hA, List.getElem?_map, List.getElem?_map] at h
  cases hj : s.A[j]? with
  | none => rw [hj] at h; cases h
  | some y =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨y, rfl, ?_⟩
    subst h
    by_cases h1 : (∃ l ∈ y.footprint, FreedPlace s.P u l) ∨ heldIn s.P u y.holder
    · simp only [h1, ↓reduceIte]
      split <;> exact ⟨rfl, rfl, fun _ => rfl⟩
    · simp only [h1, ↓reduceIte]
      split
      · rename_i hl
        refine ⟨rfl, rfl, fun hc => ?_⟩
        rcases hc with hc | hc | hc
        · exact absurd (.inl hc) h1
        · exact absurd (.inr hc) h1
        · exact absurd hl hc
      · exact ⟨rfl, rfl, fun _ => rfl⟩

/-- The postcondition of the closing of the unit of root `r` by the context `c`, from `st` to `st'`
(S1 §70 effect, §57; B2.8.3): the content of `close_post`. -/
def ClosePost (ks : KShared) (L : MutexLayout) (r c : Nat) (st st' : RefState) : Prop :=
    (∀ q ∈ unitPlaces (st.1.view c) r, (st'.1.view c).dead q = true ∧ ¬ (st'.1.view c).Usable q) ∧
    (∀ (j : Nat) (y : Authority), (st'.1.view c).A[j]? = some y →
      ((∃ l ∈ y.footprint, l ∈ unitLeaves (st.1.view c) r) ∨
        ∃ q ∈ unitPlaces (st.1.view c) r, y.holder = .place q) → y.active = false) ∧
    (∀ q, (st'.1.view c).Usable q → ∀ x ∈ (st'.1.view c).D q, ∀ y, (st'.1.view c).A[x]? = some y →
      (∀ l ∈ y.footprint, l ∉ unitPlaces (st.1.view c) r) ∧
        ∀ q' ∈ unitPlaces (st.1.view c) r, y.holder ≠ .place q') ∧
    (KInv (st.1.view c) → KInv (st'.1.view c)) ∧
    (DDSound ks.toK → KInvCA st.1 → KInvCA st'.1) ∧
    (∀ d q, q ∈ unitPlaces (st.1.view c) r →
      (∀ (src : Nat) (o' : RefObs (.kernel (.transfer src q))),
        (refInterface ks L).reject (.kernel (.transfer src q)) d o' st') ∧
      (∀ (dst : Nat) (o' : RefObs (.kernel (.transfer q dst))),
        (refInterface ks L).reject (.kernel (.transfer q dst)) d o' st') ∧
      (∀ (a : Nat) (o' : RefObs (.kernel (.store a q))),
        (refInterface ks L).reject (.kernel (.store a q)) d o' st') ∧
      (∀ o' : RefObs (.kernel (.endUse q)),
        (refInterface ks L).reject (.kernel (.endUse q)) d o' st'))

/-- **Postcondition of the closing of a unit** (B2.8.3; Spec 1 §70 `ok` effect, §57). After the
successful step of `free r auth` by `c`, from `st` to `st'`, with `V` and `V'` the views of `c`
before and after:
* (a) every place of `unitPlaces V r` is dead and not usable in `V'`;
* (b) every authority of `V'` that covers a leaf of these places or is held by one of them is
  inactive;
* (c) no usable place of `V'` has in `D` an authority that covers one of these places or is held by
  one of them;
* (d) the invariant of the kernel (`KInv`: `WF3`, `Inv3` and the anchor clauses of §57) passes from
  `V` to `V'` (`free_preserves`), and, under a sound declared disjointness, the invariant of the
  reference passes from `st` to `st'` (`lstep_kInvCA`);
* (e) in `st'`, for every context `d`, `transfer` from or to, `store` into and `endUse` of a place
  of `unitPlaces V r` are of class `reject`. -/
theorem close_post {r auth c : Nat} {o : RefObs (.kernel (.free r auth))} {st st' : RefState}
    (h : (refInterface ks L).step (.kernel (.free r auth)) c o st st') :
    ClosePost ks L r c st st' := by
  obtain ⟨hcl, hR, hst', hV⟩ := free_step_view h
  have hpre : FreePre ks.toK (st.1.view c) r auth := (Guarded.ok_iff.1 hR).1
  have hmem : ∀ q, q ∈ unitPlaces (st.1.view c) r ↔
      q < (st.1.view c).P.length ∧ FreedPlace (st.1.view c).P r q := by
    intro q
    simp only [unitPlaces, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hdead : ∀ q ∈ unitPlaces (st.1.view c) r, (st'.1.view c).dead q = true := by
    intro q hq
    rw [hV]
    show ((st.1.view c).dead q || decide (FreedPlace (st.1.view c).P r q)) = true
    rw [Bool.or_eq_true, decide_eq_true_iff]
    exact .inr ((hmem q).1 hq).2
  -- a place of the unit is not usable in the view of any context
  have hnu : ∀ d q, q ∈ unitPlaces (st.1.view c) r → ¬ (st'.1.view d).Usable q := by
    intro d q hq hu
    have h1 := dead_false hu
    have h2 := hdead q hq
    have : (st'.1.view d).dead q = (st'.1.view c).dead q := rfl
    rw [this, h2] at h1; cases h1
  refine ⟨fun q hq => ⟨hdead q hq, hnu c q hq⟩, ?_, ?_, fun hk => ?_, fun hdd hk => ?_,
    fun d q hq => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (b)
    intro j y hy hc
    rw [hV] at hy
    obtain ⟨y₀, -, hfp, hh, hdeact⟩ := freeEff_A_get_eq hy
    apply hdeact
    rcases hc with ⟨l, hl, hlu⟩ | ⟨q, hq, hyq⟩
    · rw [hfp] at hl
      have hlu' : l ∈ unitPlaces (st.1.view c) r := (List.mem_filter.1 hlu).1
      exact .inl ⟨l, hl, ((hmem l).1 hlu').2⟩
    · rw [hh] at hyq
      rw [hyq]
      rcases ((hmem q).1 hq).2 with hpo | hown
      · exact .inr (.inl hpo)
      · refine .inr (.inr fun hl => ?_)
        have h1 := dead_false (hl : (freeS (st.1.view c) r).Usable q)
        simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
        exact h1.2 (.inr hown)
  · -- (c)
    intro q hq x hx y hy
    rw [hV] at hq hx hy
    have hq' : (freeS (st.1.view c) r).Usable q := (cleanup_usable _ q).1 hq
    have hok := hpre.anchors q (List.mem_range.2 hq'.lt) hq' x hx
    obtain ⟨y₀, hy₀, hfp, hh, -⟩ := freeEff_A_get_eq hy
    unfold FreeAnchorOK at hok
    rw [hy₀] at hok
    obtain ⟨hnf, hnh, hlive⟩ := (hok : ¬ (∃ l ∈ y₀.footprint, FreedPlace (st.1.view c).P r l) ∧
      ¬ heldIn (st.1.view c).P r y₀.holder ∧ HolderLive (freeS (st.1.view c) r) y₀.holder)
    refine ⟨fun l hl hlu => hnf ⟨l, hfp ▸ hl, ((hmem l).1 hlu).2⟩, fun q' hq' hyq => ?_⟩
    rw [hh] at hyq
    rw [hyq] at hlive
    have h1 := dead_false (hlive : (freeS (st.1.view c) r).Usable q')
    simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
    exact h1.2 ((hmem q').1 hq').2
  · -- (d), kernel
    rw [hV]; exact free_preserves hk hR
  · -- (d), reference
    exact lstep_kInvCA hdd h hk
  · intro src _
    exact (Guarded.reject (fun hp => hnu d q hq hp.dstUsable) :
      Guarded (TransferPreC ks.toK st'.1 d src q) (transferEffC st'.1 d src q) .reject)
  · intro dst _
    exact (Guarded.reject (fun hp => hnu d q hq hp.srcUsable) :
      Guarded (TransferPreC ks.toK st'.1 d q dst) (transferEffC st'.1 d q dst) .reject)
  · intro a _
    exact (Guarded.reject (fun hp => hnu d q hq hp.usable) :
      Guarded (StorePreC st'.1 d a q) (storeEffC st'.1 d a q) .reject)
  · intro _
    exact (⟨.reject, Guarded.reject (fun hp => hnu d q hq hp.usable), rfl⟩ :
      ViewStep (EndUseStep ks.toK q) d st'.1 .reject)

/-- The states that follow a state of the reference by successful steps of any contexts and any
requests (Spec 2, C4 to C51). -/
inductive RefAfter (ks : KShared) (L : MutexLayout) : RefState → RefState → Prop where
  | refl {st : RefState} : RefAfter ks L st st
  | step {st st₁ st₂ : RefState} {lbl : Label} :
      LStep ks L lbl st st₁ → RefAfter ks L st₁ st₂ → RefAfter ks L st st₂

/-- **The released unit stays out of reach** (B2.8.3; Spec 1 §63, §65, §66, §67, §69, §70): after
the successful step of `free r auth` by `c` from `st` to `st'`, in `st'` and in every state that
follows it, `read` and `write` of a leaf of `unitLeaves V r`, and `store` into, `endUse` of,
`free` of and `transfer` from or to a place of `unitPlaces V r`, by any context, are of class
`reject` (`V` the view of `c` in `st`). -/
def DeadUnitRejects (ks : KShared) (L : MutexLayout) : Prop :=
  ∀ (r auth c : Nat) (o : RefObs (.kernel (.free r auth))) (st st' st'' : RefState),
    (refInterface ks L).step (.kernel (.free r auth)) c o st st' → RefAfter ks L st' st'' →
    ∀ d, (∀ l ∈ unitLeaves (st.1.view c) r, ∀ (a : Nat) (ls : List Nat), l ∈ ls →
        (∀ o', (refInterface ks L).reject (.kernel (.read a ls)) d o' st'') ∧
        ∀ o', (refInterface ks L).reject (.kernel (.write a ls)) d o' st'') ∧
      ∀ q ∈ unitPlaces (st.1.view c) r,
        (∀ src o', (refInterface ks L).reject (.kernel (.transfer src q)) d o' st'') ∧
        (∀ dst o', (refInterface ks L).reject (.kernel (.transfer q dst)) d o' st'') ∧
        (∀ a o', (refInterface ks L).reject (.kernel (.store a q)) d o' st'') ∧
        (∀ o', (refInterface ks L).reject (.kernel (.endUse q)) d o' st'') ∧
        ∀ au o', (refInterface ks L).reject (.kernel (.free q au)) d o' st''

end Ern.ControlFlow
