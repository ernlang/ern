import Ern.Corpus.TypeSystemInstances

/-!
# Type system corpus: the three guarantees on the instances (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-033, TS-036 to TS-038 and TS-055, on the contracts and the plans of `Ern.Corpus.TypeSystemInstances`, for both flavors.

* `published`: what the types of the frame publish: `Selection { target, locked }` at 4 has no own protocol and no invariant, so the residual of its pointer 5 is derived; `View { at }` at 7, with its pointer 8, has an invariant on its pointer, which opposes the residual, and is declared independently endable as a whole; the boolean 6 has an invariant that stays required at both ends;
* `faithful`: **the guarantees `settles`, `residual` and `valued` together**, for each of the four designated plans, each context, each represented state and each successful realization. A represented state has the content invariant and the ownership of the frame: nothing more is assumed;
* `complete`: each permission that the types publish is in the declarations (TS-038);
* `closing_reached`, `release_reached`, `end_reached`: the guarantees are about executions that exist: an accepted program reaches the closing write, whose carrier is due, and its states are represented.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-! ## The published contracts -/

variable (m : Bool)

/-- The represented states: the content invariant of the control flow reference (S3 B3.9.1), and no storage is owned by the view 7 (TS-015: the units belong to the slot). -/
def Represented (st : Shared) : Prop := ContentInv (stage.Θ m) st ∧ ∀ q, ¬ OwnedIn st.S.P 7 q

/-- The declared invariant of the boolean 6: its content is a boolean code. It reads no pointer. -/
def lockedOK (st : Shared) : Prop := ∀ v, st.V 6 = some v → v < 2

/-- What the types publish for the roles of the frame. -/
def published : Published (stage.Θ m) where
  ctx := carrierCtx
  role h := if h.site = 0 ∧ h.ix = 5 then some (selection, [0]) else if h.site = 0 ∧ h.ix = 7 then some (view, []) else if h.site = 0 ∧ h.ix = 8 then some (view, [0]) else none
  place h l := h.site = 0 ∧ l = h.ix
  state := Represented m
  invs _ := [lockedOK]

/-- The residual of `Selection.target` is derived (TS-036): no contract covers it. That of `View.at` is opposed by the invariant, which traverses the pointer; the view is independently endable. -/
theorem selection_residual : Residual carrierCtx selection [0] ∧ ¬ Residual carrierCtx view [0] ∧ Endable carrierCtx view [] := by
  refine ⟨.part (fun s hs => by cases hs) (.field (D := carriers[0]) rfl rfl rfl) .here, fun h => ?_, .here (D := carriers[1]) (q := []) rfl (List.mem_singleton_self _) (List.nil_prefix)⟩
  cases h with
  | part hn _ _ => exact hn (.paths [[.part 0, .deref]]) (List.mem_singleton_self _) (by decide)
  | alias hD hb _ => cases hD; cases hb

/-! ## The guarantees -/

/-- No leaf of the stage has the type 5. -/
theorem no_sealed (l : Nat) : stage.types.getD l 0 ≠ 5 := by
  by_cases h : l < 14
  · exact (by decide : ∀ l < 14, stage.types.getD l 0 ≠ 5) l h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show stage.types.length ≤ l by show 14 ≤ l; omega)]; decide

/-- The counter is not followed by the contents, so no duty is borne there (S3 B1.1.5). -/
theorem counter_bears_nothing {st : Shared} (hi : ContentInv (stage.Θ m) st) {r : Nat} (hr : Bearer (stage.Θ m) st r) : stage.types.getD r 0 ≠ 4 := fun h => by
  obtain ⟨hreg, v, hv, -⟩ := bearer_leaf hi.kernel.1.1.2 hr
  have hlt : r < 14 := by
    by_cases h' : r < 14
    · exact h'
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show stage.types.length ≤ r by show 14 ≤ r; omega)] at h; cases h
  have hc : r ∈ stage.counters := (stage_sane.counters r (List.mem_range.2 hlt)).1 h
  have ho := ((hi.stored.vInvO r).1 (by rw [hv]; nofun)).2.2.2
  exact ho.1 (by simp [AtomicLeaf, testKS, hc]; rfl)

/-- **The first guarantee** (TS-033), for any plan of the stage whose declared discharges are those of `settling`: at each position that declares one, for each context, each binding of the names, each represented state and each successful realization, the overwritten carriers are discharged. -/
theorem settles_faithful {b d : stage.Body m} (hd : Designated (Γs m b) b d) : SettlesFaithful (fun _ st => Represented m st) (Γs m b) (Gs m b) d := by
  rintro i hs x hx ⟨h, env, c, r, o, w, hh, hr, he, hsucc⟩ q hq
  -- the head is that of a position of the source that declares a discharge
  have hset : settling m h = true := by
    cases ht : (d.trace 0)[i]? with
    | none => simp [Rules.on, ht] at hs
    | some t => cases t with
      | none => simp [Rules.on, ht] at hs
      | some j =>
        obtain ⟨hj, -, -, -, -, -, -, h₃⟩ := Rules.on_kept (G := Gs m b) hd ht (headAt_heads hh)
        rw [h₃] at hs
        have hs : byHead b (fun h => if settling m h then some true else none) none j = some true := hs
        unfold byHead at hs; rw [hj] at hs
        by_cases hc : settling m h = true
        · exact hc
        · have hs : (if settling m h then some true else none) = some true := hs
          rw [ite_eq_right hc] at hs; cases hs
  rw [he] at hq ⊢
  unfold settling at hset
  split at hset
  · obtain ⟨t, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hr
    exact closing_discharges no_sealed hx.1 hsucc hq
  · -- the last write in the counter overwrites no carrier that is due
    exfalso
    obtain ⟨t, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hr
    obtain ⟨hb, l, hl, hw⟩ := hq
    have hb : Bearer (stage.Θ m) x.pre q := hb
    obtain ⟨hreg, v, hv, -⟩ := bearer_leaf hx.1.kernel.1.1.2 hb
    have hl : l ∈ region x.pre.S q := hl
    rw [hreg, List.mem_singleton] at hl; subst hl
    have hw : l ∈ ((region x.pre.S t.2).zip [31]).map (·.1) := hw
    obtain ⟨⟨l', v'⟩, hz, rfl⟩ := List.mem_map.1 hw
    have hm := List.of_mem_zip hz
    have hval := hsucc.2.1.2.2.2.2.1 l' hm.1 31 (by
      have hlen : [31].length = (region x.pre.S t.2).length := hsucc.2.1.2.2.2.1
      cases hp : region x.pre.S t.2 with
      | nil => rw [hp] at hlen; cases hlen
      | cons y ys =>
        rw [hp] at hlen hm
        have : ys = [] := List.length_eq_zero_iff.1 (by simpa using hlen.symm)
        subst this; simp at hm; simp [assoc, hm.1])
    have hval : validAt m (stage.types.getD l' 0) 31 = true := hval
    refine counter_bears_nothing m hx.1 hb ?_
    generalize stage.types.getD l' 0 = t at hval
    unfold validAt at hval
    split at hval <;> first | rfl | (exfalso; simp only [decide_eq_true_eq] at hval; first | omega | (cases m <;> simp [δ] at hval))
  · cases hset

section general
variable {E : Stage} {m : Bool}

theorem ordinary_of {x : Nat} (hx : x ∉ E.counters) : Ordinary (E.Θ m) x := by constructor <;> simp [AtomicLeaf, testKS, hx]

/-- **The second guarantee for a stage** (TS-036, TS-038): each residual that it declares has the published permission, its leaf has the pointer type, and the invariants still required read the contents only. -/
theorem residual_of {B : Published (E.Θ m)} {b : E.Body m} (hp : ∀ h : Ref, h.site = 0 → h.ix ∈ E.residual → ∃ t p, B.role h = some (t, p) ∧ Residual B.ctx t p) (hl : ∀ h l, B.place h l → l = h.ix) (hi : ∀ st, B.state st → ContentInv (E.Θ m) st)
    (ht : ∀ x ∈ E.residual, E.types.getD x 0 = 2 ∧ x ∉ E.counters) (hJ : ∀ h, ∀ J ∈ B.invs h, ∀ st st' : Shared, st'.V = st.V → J st → J st') : ResidualFaithful B (E.decls m b) := by
  intro h hr
  have hr : h.site = 0 ∧ h.ix ∈ E.residual := of_decide_eq_true hr
  refine ⟨hp h hr.1 hr.2, fun l c a st st' o w hp hst hh hs => ?_⟩
  obtain rfl := hl h l hp
  have hi := hi st hst
  have hleaf : isLeaf st.S.P h.ix := hi.heldAtLeaf a _ hh
  have husable : st.S.flat.Usable h.ix := by
    obtain ⟨y, hy, ya, -, yh⟩ := hh
    have := hi.kernel.1.1.2.holders a y hy ya
    rw [yh] at this; exact this
  have hinit : st.S.I h.ix = .init := hi.stored.holderInit a _ hh _ (by rw [footprint_leaf hleaf husable.lt]; exact List.mem_singleton_self _)
  refine ⟨residue_of hi.stored ⟨hleaf, husable, hinit, ordinary_of (ht _ hr.2).2⟩ (fun a => ?_) hh hs, fun J hj => hJ h J hj st st' (succ_release hs).1⟩
  show validAt m (E.types.getD h.ix 0) (passive a) = true
  rw [(ht _ hr.2).1]; have := passive_range a; simpa [validAt] using this

/-- **The third guarantee for a stage** (TS-037): each value that it declares endable is published so, owns no storage in the represented states, is coupled to no other carrier, and the invariants still required are kept when contents disappear. -/
theorem valued_of {B : Published (E.Θ m)} {b : E.Body m} (hp : ∀ h : Ref, h.site = 0 → h.ix ∈ E.valued → ∃ t p, B.role h = some (t, p) ∧ Endable B.ctx t p) (hl : ∀ h l, B.place h l → l = h.ix) (ho : ∀ st, B.state st → ∀ x ∈ E.valued, ∀ q, ¬ OwnedIn st.S.P x q)
    (hc : ∀ h r, ¬ B.coupled h r) (hJ : ∀ h, ∀ J ∈ B.invs h, ∀ st st' : Shared, (∀ l v, st'.V l = some v → st.V l = some v) → J st → J st') : ValuedFaithful B (E.decls m b) := by
  intro h hv
  have hv : h.site = 0 ∧ h.ix ∈ E.valued := of_decide_eq_true hv
  refine ⟨hp h hv.1 hv.2, fun l c st st' o w hp hst hs => ⟨?_, fun r hr hr' => ?_, fun J hj => hJ h J hj st st' fun x v hx => ?_⟩⟩
  · obtain rfl := hl h l hp; exact end_spares hs (ho st hst _ hv.2)
  · -- each part that the O12 ends was admissible at this boundary, hence at each one
    rcases hr with hr | hr
    · exact hc h r hr
    · obtain ⟨-, c', k, hn⟩ := hr'
      exact hn (evenEnds c c' st r (.endV l) k trivial (hs.2.1.2 r (List.mem_range.2 hr.1) (.inl hr)))
  · have hV : st'.V x = if x ∈ region st.S l ∨ Dying st.S (effS st.S c (.endV l : Demand (E.Θ m)) o) x then none else st.V x := by rw [hs.2.2.2.1]; rfl
    rw [hV] at hx
    split at hx
    · cases hx
    · exact hx

end general

/-- **The second guarantee** (TS-036, TS-038), for any plan of the stage: the only residual declared is that of `Selection.target`, which has the published permission; after each successful O3 of the authority stored there, in any represented state, the residue is passive and decodes, and the invariant of the boolean still holds. -/
theorem residual_faithful (b : stage.Body m) : ResidualFaithful (published m) (Γs m b) :=
  residual_of (fun h h₀ h₅ => ⟨selection, [0], ite_eq_left ⟨h₀, List.mem_singleton.1 h₅⟩, selection_residual.1⟩) (fun _ _ h => h.2) (fun _ h => h.1) (by decide) fun _ J hJ st st' hV hj => by
    rw [List.mem_singleton.1 hJ] at hj ⊢; intro v hv; rw [hV] at hv; exact hj v hv

/-- **The third guarantee** (TS-037), for any plan of the stage: the only value declared independently endable is the view, which its type designates; each successful O12 of it, in any represented state, kills no storage, ends no part that was due, and keeps the invariant of the boolean. -/
theorem valued_faithful (b : stage.Body m) : ValuedFaithful (published m) (Γs m b) :=
  valued_of (fun h h₀ h₇ => ⟨view, [], (ite_eq_right fun h => absurd ((List.mem_singleton.1 h₇).symm.trans h.2) (by decide)).trans (ite_eq_left ⟨h₀, List.mem_singleton.1 h₇⟩), selection_residual.2.2⟩) (fun _ _ h => h.2)
    (fun _ h x hx => by rw [List.mem_singleton.1 hx]; exact h.2) (fun _ _ => id) fun _ J hJ st st' hV hj => by rw [List.mem_singleton.1 hJ] at hj ⊢; intro v hv; exact hj v (hV 6 v hv)

/-- **Each published permission is declared** (TS-038: "Establish that elaboration includes every required published permission"): of the two stored pointers, that of the selection has the permission and is declared, and that of the view has none. -/
theorem complete (b : stage.Body m) (h : Ref) (t : Ty) (p : List Nat) (hr : (published m).role h = some (t, p)) (hp : Residual carrierCtx t p) : (Γs m b).residual h = true := by
  have hr : (if h.site = 0 ∧ h.ix = 5 then some (selection, [0]) else if h.site = 0 ∧ h.ix = 7 then some (view, []) else if h.site = 0 ∧ h.ix = 8 then some (view, [0]) else none) = some (t, p) := hr
  split at hr
  · rename_i h'; exact decide_eq_true ⟨h'.1, by rw [h'.2]; exact List.mem_singleton_self _⟩
  · split at hr
    · cases hr; exfalso
      cases hp with
      | alias hD hb _ => cases hD; cases hb
    · split at hr
      · cases hr; exact absurd hp selection_residual.2.1
      · cases hr

/-- **The three guarantees of TS-055, together**, on the four designated plans and for both flavors. -/
theorem faithful : Faithful (published m) (Γs m (lending m)) (Gs m (lending m)) (lent m) ∧ Faithful (published m) (Γs m (handing m)) (Gs m (handing m)) (handed m) ∧
    Faithful (published m) (Γs m (counting m)) (Gs m (counting m)) (counted m) ∧ Faithful (published m) (Γs m (choosing m)) (Gs m (choosing m)) (chosen m) :=
  ⟨⟨settles_faithful m (lending_verdict m).plan, residual_faithful m _, valued_faithful m _⟩, ⟨settles_faithful m (handing_verdict m).plan, residual_faithful m _, valued_faithful m _⟩, ⟨settles_faithful m (counting_verdict m).plan, residual_faithful m _, valued_faithful m _⟩, ⟨settles_faithful m (choosing_verdict m).plan, residual_faithful m _, valued_faithful m _⟩⟩

/-- **The mixed instance, whole** (TS-031, TS-055, TS-056): its laws and the three guarantees hold together, on the four designated plans. -/
theorem mixed_instance : (EvenEnds (stage.Θ true) ∧ ByTypedContents (stage.Θ true) ∧ ReservationsEnd (stage.Θ true) ∧ ObsInhabited (stage.Θ true) .raw ∧ ObsInhabited (stage.Θ true) .typed) ∧
    ∀ bd ∈ [(lending true, lent true), (handing true, handed true), (counting true, counted true), (choosing true, chosen true)], ((Gs true bd.1).on (Γs true bd.1) bd.2).Declares (stage.Θ true) bd.2 ∧ Faithful (published true) (Γs true bd.1) (Gs true bd.1) bd.2 := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -, h₅, h₆, h₇, h₈, h₉, -⟩ := mixed_laws
  obtain ⟨f₁, f₂, f₃, f₄⟩ := faithful true
  refine ⟨⟨h₅, h₆, h₇, h₈, h₉⟩, fun bd hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨h₁, f₁⟩
  · exact ⟨h₂, f₂⟩
  · exact ⟨h₃, f₃⟩
  · exact ⟨h₄, f₄⟩

/-! ## The guarantees are about executions (TS-050) -/

/-- **The closing write of an accepted program**: after 10 transitions of `handed`, the phase 12 bears the duty that the O4 has moved from 10, the state is represented, the write of 0 succeeds and overwrites this carrier, and nothing is due there afterwards. -/
theorem closing_reached : ∃ st st' w, Succ 0 (.write 7 12 [0] : Demand (stage.Θ m)) st .none w st' ∧ Represented m st ∧ (st.V 10 = none ∧ st.V 12 = some (δ m)) ∧ st'.V 12 = some 0 := by
  have key : ∀ m, ∃ st st' w, Succ 0 (.write 7 12 [0] : Demand (stage.Θ m)) st .none w st' ∧ ContentInv (stage.Θ m) st ∧ ((st.V 10 = none ∧ st.V 12 = some (δ m)) ∧ ∀ q ∈ List.range st.S.P.length, ¬ OwnedIn st.S.P 7 q) ∧ st'.V 12 = some 0 := by
    intro m; cases m <;> exact performs stage_sane (handing_verdict _) 10 (.write 7 12 [0]) (by decide +kernel)
  obtain ⟨st, st', w, h₁, h₂, ⟨h₃, h₄⟩, h₅⟩ := key m
  exact ⟨st, st', w, h₁, ⟨h₂, fun q hq => h₄ q (List.mem_range.2 hq.lt) hq⟩, h₃, h₅⟩

/-- **The inserted O3 of an accepted program**: after 20 transitions of `lent`, the authority 9 is stored in the pointer 5, the state is represented, and the O3 succeeds; the pointer keeps its passive code, `Init`, and no authority is stored there. -/
theorem release_reached : ∃ st st' w, Succ 0 (.release 9 : Demand (stage.Θ m)) st .none w st' ∧ Represented m st ∧ HeldBy st.S 9 5 ∧ (st'.V 5 = some (passive 9) ∧ st'.S.I 5 = .init ∧ stored st'.S 5 = none) := by
  have key : ∀ m, ∃ st st' w, Succ 0 (.release 9 : Demand (stage.Θ m)) st .none w st' ∧ ContentInv (stage.Θ m) st ∧ (HeldBy st.S 9 5 ∧ ∀ q ∈ List.range st.S.P.length, ¬ OwnedIn st.S.P 7 q) ∧ (st'.V 5 = some (passive 9) ∧ st'.S.I 5 = .init ∧ stored st'.S 5 = none) := by
    intro m; cases m <;> exact performs stage_sane (lending_verdict _) 20 (.release 9) (by decide +kernel)
  obtain ⟨st, st', w, h₁, h₂, ⟨h₃, h₄⟩, h₅⟩ := key m
  exact ⟨st, st', w, h₁, ⟨h₂, fun q hq => h₄ q (List.mem_range.2 hq.lt) hq⟩, h₃, h₅⟩

/-- **The inserted O12 of an accepted program**: after 17 transitions of `counted`, the view 7 stores an authority in its pointer 8, the state is represented, and the O12 succeeds; the pointer is `Uninit`, without content. -/
theorem end_reached : ∃ st st' w, Succ 0 (.endV 7 : Demand (stage.Θ m)) st .none w st' ∧ Represented m st ∧ HeldBy st.S 9 8 ∧ (st'.V 8 = none ∧ st'.S.I 8 = .uninit ∧ st'.V 2 = some 5) := by
  have key : ∀ m, ∃ st st' w, Succ 0 (.endV 7 : Demand (stage.Θ m)) st .none w st' ∧ ContentInv (stage.Θ m) st ∧ (HeldBy st.S 9 8 ∧ ∀ q ∈ List.range st.S.P.length, ¬ OwnedIn st.S.P 7 q) ∧ (st'.V 8 = none ∧ st'.S.I 8 = .uninit ∧ st'.V 2 = some 5) := by
    intro m; cases m <;> exact performs stage_sane (counting_verdict _) 17 (.endV 7) (by decide +kernel)
  obtain ⟨st, st', w, h₁, h₂, ⟨h₃, h₄⟩, h₅⟩ := key m
  exact ⟨st, st', w, h₁, ⟨h₂, fun q hq => h₄ q (List.mem_range.2 hq.lt) hq⟩, h₃, h₅⟩

end Ern.Corpus.TypeSystem
