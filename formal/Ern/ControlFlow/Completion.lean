import Ern.ControlFlow.Delivery

/-!
# The legality of the end of a frame beside other contexts (B4.6.1; B7.9–11; S2 C6, C7; S1 §73)

`exit_legal` gives the legality of an O7 whose frame has no live descendant. A frame that has created a context can have one: C6 and C7 give a new parent to the initial frames that it has created, and the order of the anchors follows. What remains to establish is what S1 §73 asks for: a surviving authority for
each anchor of a place that survives, and a surviving origin for each derived authority that survives; no pin on a leaf that dies; and no content that may not end.

* `Vacates`: these conditions, on the state before the request, for the current frame of a context;
* `exit_legal_beside`: the O7 of a nested call (C6);
* `finish_legal`: the C7 of a created context, whose initial frame is alone (B7.11).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **What survives the current frame `f` of `c` keeps an anchor and an origin** (S1 §73.2, §73.4), and no leaf of a place that dies is pinned (S1 §73.3). -/
structure Vacates (Θ : Contracts) (S : SC) (c f : Nat) : Prop where
  anchors : ∀ q, S.flat.Usable q → S.flat.pframe q ≠ some f → ∀ x ∈ S.D q, ∃ b ∈ x :: S.flat.ancs x, Survives (S.view c) (S.view c).F.tail b
  origins : ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.origin ≠ none → Survives (S.view c) (S.view c).F.tail j → ∃ b ∈ S.flat.ancs j, Survives (S.view c) (S.view c).F.tail b
  pins : ∀ q, S.flat.Usable q → S.flat.pframe q = some f → ∀ l ∈ footprint S.P q, S.flat.pin l = false ∧ ¬ Θ.ks.toK.Pinned l

section
variable {S S' : SC} {c f p : Nat}

/-- The clauses of S1 §73 on the surviving part of the state, for the end of a frame by C6 or by C7. -/
theorem Vacates.clauses (h : Vacates Θ S c f) (hk : KInvCA S) (hp : ReparentAux.Pop S S' c f p) (hf : S'.flat = { exitEff (S.view c) with F := S'.frames }) :
    (∀ q ∈ List.range S.P.length, ({ S.view c with F := (S.view c).F.tail } : S3).Usable q → ∀ x ∈ S.D q, firstSurv (S.view c) (S.view c).F.tail (x :: (S.view c).ancs x) ≠ none) ∧
    (∀ a ∈ List.range S.A.length, Survives (S.view c) (S.view c).F.tail a → (S.view c).org a ≠ none → firstSurv (S.view c) (S.view c).F.tail ((S.view c).ancs a) ≠ none) ∧
    (∀ q ∈ List.range S.P.length, (S.view c).Usable q → ¬ ({ S.view c with F := (S.view c).F.tail } : S3).Usable q → ∀ l ∈ footprint S.P q, (S.view c).pin l = false ∧ ¬ Θ.ks.toK.Pinned l) ∧ AnchorOrderHeldC S' := by
  have hnd := hk.1.1.1.nodup
  have hlive := hp.cLive
  have hw : WF3 S.flat := hk.1.1.2
  have htail : ∀ {h}, h ∈ (S.view c).F.tail ↔ h ∈ S.frames ∧ h ≠ f := fun {h} => (ReparentAux.Pop.view_tail hnd hp).trans (ReparentAux.Pop.mem_frames hnd hp)
  have hflat : ∀ {q}, ({ S.view c with F := (S.view c).F.tail } : S3).Usable q → S.flat.Usable q ∧ S.flat.pframe q ≠ some f := fun {q} h => by
    obtain ⟨h', h₁, h₂⟩ := h.frameOf
    have hq : (S.view c).Usable q := usable_of_tail h
    refine ⟨(usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).1 hq, fun e => (htail.1 h₂).2 ?_⟩
    have h₁ : FrameOf S.flat q h' := (FrameOf.congr (s := S.flat) (s' := { S.view c with F := (S.view c).F.tail }) rfl).1 h₁
    rw [pframe_iff.2 h₁] at e; exact Option.some.inj e
  have found : ∀ {l : List Nat}, (∃ z ∈ l, Survives (S.view c) (S.view c).F.tail z) → firstSurv (S.view c) (S.view c).F.tail l ≠ none := fun ⟨_, hz, hs⟩ e => firstSurv_none e _ hz hs
  have anchors := fun q (_ : q ∈ List.range S.P.length) (hq : ({ S.view c with F := (S.view c).F.tail } : S3).Usable q) x hx => found (h.anchors q (hflat hq).1 (hflat hq).2 x hx)
  have origins : ∀ a ∈ List.range S.A.length, Survives (S.view c) (S.view c).F.tail a → (S.view c).org a ≠ none → firstSurv (S.view c) (S.view c).F.tail ((S.view c).ancs a) ≠ none := fun a _ hs ho => by
    cases hz : S.A[a]? with
    | none => unfold Survives at hs; rw [show (S.view c).A[a]? = none from hz] at hs; exact hs.elim
    | some z => exact found (h.origins a z hz (fun e => ho (by simp [S3.org, show (S.view c).A[a]? = some z from hz, e])) hs)
  refine ⟨anchors, origins, fun q _ hq hnq l hl => ?_, held_of_order (ReparentAux.Pop.anchorOrderC hk.1.1.1 hw hk.1.2.1.2.1 hp hf anchors origins) (ReparentAux.Pop.aux hk.1.1.1 hk.2.1 hk.2.2 hp hf origins).2⟩
  have hu : S.flat.Usable q := (usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F hlive).1 hq
  refine h.pins q hu (Classical.byContradiction fun hne => hnq ?_) l hl
  obtain ⟨g, k₁, k₂⟩ := hq.frameOf
  have k₁' : FrameOf S.flat q g := (FrameOf.congr (s := S.flat) (s' := S.view c) rfl).1 k₁
  exact usable_in hq k₁ (htail.2 ⟨(SC.mem_view_F hlive).1 k₂, fun e => hne (e ▸ pframe_iff.2 k₁')⟩)

end

section
variable {st : Shared} {c f : Nat}

/-- **The O7 of a nested call is legal beside other contexts** (S1 §73.1–5; S2 C6; B7.9): the contexts that the frame has created get its caller as parent. -/
theorem exit_legal_beside (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) {g : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: g :: rest) (h : Vacates Θ st.S c f) (hends : EndsOK c (.exit : Demand Θ) st .exit) : Legal c (.exit : Demand Θ) st := by
  have hcall : (st.S.stk c).tail ≠ [] := by rw [hstk]; nofun
  have hp := exitEffC_pop hk.1.1.1.nodup hcall
  rw [show (st.S.stk c).headD 0 = f by rw [hstk]; rfl] at hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.clauses hk hp rfl
  have hpre : KPre c (.exit : Demand Θ) st := ⟨hcall, h₁, h₂, h₃, h₄⟩
  exact ⟨hpre, encap_of_no_entry hL hpre, hends⟩

/-- **The C7 of a created context is legal** (B7.11; S2 C7) once its nested calls have ended: its initial frame has a live parent, by the invariants. The completion waits for no descendant and gives back no right by itself. -/
theorem finish_legal (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hc : c ≠ 0) (hstk : st.S.stk c = [f]) (h : Vacates Θ st.S c f) (hends : EndsOK c (.finish : Demand Θ) st .exit) : Legal c (.finish : Demand Θ) st := by
  have hlive : st.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hpar := hk.1.1.1.rooted c hc hlive
  have hp := termEffC_pop hk.1.1.1.nodup (by rw [hstk]; rfl) hpar
  rw [show (st.S.stk c).headD 0 = f by rw [hstk]; rfl] at hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.clauses hk hp rfl
  have hparent : OptP (st.S.ctxParent c) (fun p => p ∈ st.S.frames ∧ p ∉ st.S.stk c) False := by
    cases e : st.S.ctxParent c with
    | none => exact absurd e hpar
    | some p =>
      have hpf := hp.pf
      rw [e] at hpf
      have hfm : f ∈ st.S.frames := SC.mem_frames.2 ⟨c, by rw [hstk]; exact .head _⟩
      obtain ⟨m₁, m₂⟩ := hk.1.1.1.parent f hfm p hpf
      exact ⟨m₁, fun hm => by rw [hstk] at hm; have := List.mem_singleton.1 hm; omega⟩
  have hpre : KPre c (.finish : Demand Θ) st := ⟨hc, by rw [hstk]; rfl, hparent, h₁, h₂, h₃, h₄⟩
  exact ⟨hpre, encap_of_no_entry hL hpre, hends⟩

end

end Ern.ControlFlow
