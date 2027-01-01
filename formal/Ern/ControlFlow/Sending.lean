import Ern.ControlFlow.Protection

/-!
# The public condition of a creation without transfer (B7.3–5; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.3, B7.5; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C4. The clauses of C4 are those of S1 §72 read again from the new context.

* `spawn_anchored`: the order of the anchors holds in the state after the creation: the parent of the new frame is that of its creator;
* `spawn_checks`: for each well-formed private frame, the creation is legal exactly when the public check `EnterCheck` of the yielded set holds. The creator reads neither the frame nor the body of the function.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape}

/-- The state after a creation has the authorities, the places and the current frame of the state after the O6 of the same set (S2 C4, effect). -/
theorem spawned_view (hc : S.stk c ≠ []) : ((spawnEff S c ps ls).view S.C.length).top = ((enterEffC S c ps ls).view c).top := by
  rw [SC.view_top (show (spawnEff S c ps ls).stk S.C.length = S.nF :: [] by rw [PreservationAux.spawn_stk]; simp), entered_top hc]

/-- An authority is exercised from the new context exactly if it is from the frame of an O6 with the same yielded set (S1 §43; S2 C4). -/
theorem spawned_exercises (hc : S.stk c ≠ []) {a : Nat} {m : Mode} : ((spawnEff S c ps ls).view S.C.length).ExercisableAt a m ↔ ((enterEffC S c ps ls).view c).ExercisableAt a m := by
  have ht := spawned_view (ps := ps) (ls := ls) hc
  constructor
  · intro h
    induction h with
    | base h₁ h₂ h₃ h₄ => exact .base h₁ h₂ h₃ (h₄.trans (congrArg Holder.frame ht))
    | held h₁ h₂ h₃ h₄ _ h₅ ih => exact .held h₁ h₂ h₃ h₄ ih h₅
  · intro h
    induction h with
    | base h₁ h₂ h₃ h₄ => exact .base h₁ h₂ h₃ (h₄.trans (congrArg Holder.frame ht.symm))
    | held h₁ h₂ h₃ h₄ _ h₅ ih => exact .held h₁ h₂ h₃ h₄ ih h₅

/-- **The authorities that the usable places hold are ordered after the creation** (S1 §72.4; S2 C4.5). -/
theorem spawn_anchored (hk : KInvCA S) (hc : S.stk c ≠ [])
    (hps : ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False) : AnchorOrderHeldC (spawnEff S c ps ls) := by
  have hlive : S.Live c := SC.live_of_stk hc
  have hw : WF3 (S.view c) := (PreservationAux.view_facts hk hlive).1
  have hfr := hk.1.1.1
  have hpush := PreservationAux.spawn_push (ps := ps) (ls := ls) hfr hc
  intro q hq x y hy ya hh
  have hqt : (enterEff (S.view c) ps ls).Usable q := (usable_mem_congr (t := enterEff (S.view c) ps ls)
    (F' := (spawnEff S c ps ls).frames) fun f => by
      rw [hpush.mem f]; show _ ↔ f ∈ S.nF :: (S.view c).F; rw [List.mem_cons, SC.mem_view_F hlive]).1 hq
  rcases enter_get (s := S.view c) hy with ⟨hx, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
  · have hxp : x ∉ ps := fun h => by rw [ite_eq_left h] at hh; cases hh
    simp only [hxp, ite_false] at ya hh
    have hyS : S.A[x]? = some y₀ := hy₀
    have hql : q < (S.view c).P.length := by have := hk.1.1.2.holders x y₀ hyS ya; rw [hh] at this; exact this.lt
    have hqf := PreservationAux.view_usable_flat hlive (enter_usable_back hw hqt hql)
    have hok := hk.1.2.2.1 q hqf x y₀ hyS ya hh
    obtain ⟨z, hz⟩ := PreservationAux.effAnchorOKC_get hok
    have he : (enterEff (S.view c) ps ls).effAnchor x = (S.view c).effAnchor x := effAnchor_congr (enter_ancs_lt hx)
    have hrl : (S.view c).effAnchor x < (S.view c).A.length := Nat.lt_of_le_of_lt (effAnchor_le _ x) hx
    have hz₀ : (S.view c).A[(S.view c).effAnchor x]? = some z := hz
    have hro := effAnchor_root hw x
    have hnp : (S.view c).effAnchor x ∉ ps := fun hp => by
      have := hps _ hp; simp only [OptP, hz₀] at this
      exact this.2.2 (by simpa [S3.org, hz₀] using hro)
    have hz' : (spawnEff S c ps ls).A[(spawnEff S c ps ls).flat.effAnchor x]? = some z := by
      show (enterEff (S.view c) ps ls).A[(enterEff (S.view c) ps ls).effAnchor x]? = some z
      rw [he, enter_lt hrl, hz₀]; simp [hnp]
    rw [S3.pframe_congr (s' := (spawnEff S c ps ls).flat) (s := enterEff (S.view c) ps ls) rfl q, enter_pframe_old hw hql,
      S3.pframe_congr (s' := S.view c) (s := S.flat) rfl q]
    refine PreservationAux.effAnchorOKC_of_same hz hz' ?_ (fun g f _ hg => hpush.ancestorC hfr hg) hok
    cases hzh : z.holder with
    | frame f => rfl
    | place p =>
      cases hg : S.flat.pframe p with
      | none =>
        exfalso; unfold EffAnchorOKC at hok; rw [hz] at hok
        simp [OptP, hzh, S3.hframe, hg] at hok
      | some g =>
        show (spawnEff S c ps ls).flat.pframe p = S.flat.pframe p
        rw [S3.pframe_congr (s' := (spawnEff S c ps ls).flat) (s := enterEff (S.view c) ps ls) rfl p,
          enter_pframe_old hw (q := p) (pframe_iff.1 hg).lt, S3.pframe_congr (s' := S.view c) (s := S.flat) rfl p]
  · cases hh

/-- The protection of the origins (S1 §72.3) is read in the same way from the new context. -/
theorem spawned_hidden (hc : S.stk c ≠ []) {p : Nat} : ParamOriginHidden ((spawnEff S c ps ls).view S.C.length) p ↔ ParamOriginHidden ((enterEffC S c ps ls).view c) p := by
  unfold ParamOriginHidden
  show OptP ((enterEffC S c ps ls).A[p]?) _ True ↔ OptP ((enterEffC S c ps ls).A[p]?) _ True
  cases (enterEffC S c ps ls).A[p]? with
  | none => exact Iff.rfl
  | some y =>
    refine forall_congr' fun _ => ?_
    cases y.origin with
    | none => exact Iff.rfl
    | some o => exact and_congr (not_congr (spawned_exercises hc)) (not_congr (spawned_exercises hc))

/-- **A creation without transfer is legal exactly when the public check of its yielded set holds** (B7.3; B7.5; S2 C4.1–C4.5), for every well-formed private frame. The creator needs neither the frame nor the body of the function that it starts. -/
theorem spawn_checks (hk : KInvCA S) (hls : ShapeOK S.P.length ls.toShape) : SpawnPre S c ps ls ↔ EnterCheck S c ps := by
  rw [← enter_checks hk hls]
  exact ⟨fun h => ⟨h.creatorLive, h.params, h.localsOK, fun p hp => (spawned_hidden h.creatorLive).1 (h.originHidden p hp), enter_anchored hk h.creatorLive h.params⟩,
    fun h => ⟨h.callerLive, h.params, h.localsOK, fun p hp => (spawned_hidden h.callerLive).2 (h.originHidden p hp), spawn_anchored hk h.callerLive h.params⟩⟩

end Ern.ControlFlow
