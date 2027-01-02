import Ern.Corpus.TypeSystemInstances

/-!
# Type system corpus: the three guarantees on the instances (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-033, TS-036 to TS-038 and TS-055, on the contracts and the plans of `Ern.Corpus.TypeSystemInstances`, for both flavors.

* `published`, `stage_roles`: what the types of the carriers publish. `Selection { target, locked }` at 4 has an invariant confined to `locked`, so the residual of its pointer is derived, and the role of this pointer is computed: the place 5. `View { at }` at 7 has an invariant that goes through its pointer 8, which opposes the residual; it is
  declared independently endable as a whole, and this invariant ceases with that end;
* `faithful`: **the guarantees `settles`, `residual` and `valued` together**, for each of the four designated plans, each represented state with its bindings and each successful realization;
* `complete`: each permission that the types publish for a stored pointer of the frame is in the declarations (TS-038);
* `stage_covered`: every reached configuration is represented. `closing_reached`, `release_reached`, `end_reached`: accepted programs reach the operations that the guarantees are about.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-! ## The published contracts -/

variable (m : Bool)

/-- What the types of the carriers publish for a plan of the stage: their declarations, and the frame that is the sequence of their forms. -/
def published (b : stage.Body m) : Published (Γs m b) where
  ctx := carrierCtx
  inv := plain
  carriers := carrierTypes
  forms := carrierForms
  formed := frame_forms.1
  kind := kindCode
  placed := frame_forms.2

theorem selection_form : FormOf carrierCtx plain selection (.node [.leaf (.ptr .observe (.prim .f32)), .leaf (.scalar .bool)]) := .struct (as := .nil) (D := carriers[0]) rfl rfl trivial (.cons (.ptr (.prim _)) (.cons (scalar_form .bool) .nil))
theorem view_form : FormOf carrierCtx plain view (.node [.leaf (.ptr .observe (.prim .f32))]) := .struct (as := .nil) (D := carriers[1]) rfl rfl trivial (.cons (.ptr (.prim _)) .nil)

/-- **The roles of the stored pointers, computed from the forms** (TS-036): `Selection.target` is the place 5, in the carrier at 4; the view is the place 7, and its pointer the place 8. -/
theorem stage_roles (b : stage.Body m) : (published m b).Role 4 selection [0] 5 ∧ (published m b).Role 7 view [] 7 ∧ (published m b).Role 7 view [0] 8 :=
  ⟨⟨⟨4, rfl, rfl⟩, 1, (spot_field (D := carriers[0]) rfl rfl rfl selection_form).2 rfl, rfl⟩, ⟨⟨5, rfl, rfl⟩, 0, ⟨_, [], view_form, .here, rfl⟩, rfl⟩, ⟨⟨5, rfl, rfl⟩, 1, (spot_field (D := carriers[1]) rfl rfl rfl view_form).2 rfl, rfl⟩⟩

/-- The residual of `Selection.target` is derived (TS-036): its invariant is confined to the other field. That of `View.at` is opposed by the invariant, which goes through the pointer; the view is designated as independently endable. -/
theorem selection_residual : Residual carrierCtx selection [0] ∧ ¬ Residual carrierCtx view [0] ∧ EndsAt carrierCtx view [] := by
  refine ⟨.part (fun s hs => ?_) (.field (D := carriers[0]) rfl rfl rfl) .here, fun h => ?_, [], 1, .nil, [], carriers[1], .here (D := carriers[1]) rfl nofun, rfl, _, List.mem_singleton_self _, rfl⟩
  · obtain rfl := List.mem_singleton.1 (show s ∈ [Scope.paths [[.part 1]]] from hs); decide
  · cases h with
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

/-- **The first guarantee** (TS-033), for any plan of the stage whose declared discharges are those of `settling`: at each position that declares one, for each context, each represented state with its bindings and each successful realization, the overwritten carriers are discharged. -/
theorem settles_faithful {b d : stage.Body m} (hd : Designated (Γs m b) b d) : SettlesFaithful (Γs m b) (Gs m b) d := by
  rintro i hs env x hpt ⟨h, c, r, o, w, hh, hr, he, hsucc⟩ q hq
  have hx : ContentInv (stage.Θ m) x.pre := hpt.state.content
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
    exact closing_discharges (fun l _ => no_sealed l) hx hsucc hq
  · -- the last write in the counter overwrites no carrier that is due
    exfalso
    obtain ⟨t, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hr
    obtain ⟨hb, l, hl, hw⟩ := hq
    have hb : Bearer (stage.Θ m) x.pre q := hb
    obtain ⟨hreg, v, hv, -⟩ := bearer_leaf hx.kernel.1.1.2 hb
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
    refine counter_bears_nothing m hx hb ?_
    generalize stage.types.getD l' 0 = t at hval
    unfold validAt at hval
    split at hval <;> first | rfl | (exfalso; simp only [decide_eq_true_eq] at hval; first | omega | (cases m <;> simp [δ] at hval))
  · cases hset

section general
variable {E : Stage} {m : Bool}

theorem ordinary_of {x : Nat} (hx : x ∉ E.counters) : Ordinary (E.Θ m) x := by constructor <;> simp [AtomicLeaf, testKS, hx]

/-- **The second guarantee for a stage** (TS-036, TS-038): each residual that it declares has a computed role with the published permission, its leaf has the pointer type, and the crossed invariants are justified and read the contents only. -/
theorem residual_of {b d : E.Body m} {G : Rules} {B : Published (E.decls m b)} (ht : ∀ x ∈ E.residual, E.types.getD x 0 = 2 ∧ x ∉ E.counters)
    (hr : ∀ x ∈ E.residual, ∃ b₀ t p, B.Role b₀ t p x ∧ Residual B.ctx t p ∧ ∀ J v c n D rest, B.Binds b₀ t p J v c n D rest → J.Justified B.ctx B.inv v ∧ ∀ (at_ : Spots) (st st' : Shared), st'.V = st.V → J.holds at_ st → J.holds at_ st') : ResidualFaithful B G d := by
  intro h hh
  have hh : h.site = 0 ∧ h.ix ∈ E.residual := of_decide_eq_true hh
  obtain ⟨b₀, t, p, hR, hp, hJ⟩ := hr h.ix hh.2
  refine ⟨⟨hh.1, b₀, t, p, hR⟩, fun b₁ t₁ p₁ hR₁ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := Published.role_det hR hR₁
  refine ⟨hp, fun J v c n D rest hB => (hJ J v c n D rest hB).1, fun c a st st' o w hst hheld hs => ?_⟩
  have hi := hst.content
  have hleaf : isLeaf st.S.P h.ix := hi.heldAtLeaf a _ hheld
  have husable : st.S.flat.Usable h.ix := by
    obtain ⟨y, hy, ya, -, yh⟩ := hheld
    have := hi.kernel.1.1.2.holders a y hy ya
    rw [yh] at this; exact this
  have hinit : st.S.I h.ix = .init := hi.stored.holderInit a _ hheld _ (by rw [footprint_leaf hleaf husable.lt]; exact List.mem_singleton_self _)
  refine ⟨residue_of hi.stored ⟨hleaf, husable, hinit, ordinary_of (ht _ hh.2).2⟩ (fun a => ?_) hheld hs, fun J v c' n D rest hB => (hJ J v c' n D rest hB).2 _ st st' (succ_release hs).1⟩
  show validAt m (E.types.getD h.ix 0) (passive a) = true
  rw [(ht _ hh.2).1]; have := passive_range a; simpa [validAt] using this

/-- **The third guarantee for a stage** (TS-037): each value that it declares endable has a computed role that a crossed contract designates exactly, it owns no usable storage in the represented states, no protocol couples it, and the invariants still required are kept when contents disappear. -/
theorem valued_of {b d : E.Body m} {G : Rules} {B : Published (E.decls m b)} (ho : ∀ st, StateOf (E.decls m b) (G.on (E.decls m b) d) d st → ∀ x ∈ E.valued, ∀ q, st.S.flat.Usable q → ¬ OwnedIn st.S.P x q)
    (hr : ∀ x ∈ E.valued, ∃ b₀ t p, B.Role b₀ t p x ∧ EndsAt B.ctx t p ∧ (∀ J v c n D rest, B.Binds b₀ t p J v c n D rest → J.Justified B.ctx B.inv v) ∧ (∀ r, ¬ B.Coupled b₀ t p r) ∧
      ∀ J v c, B.Requires b₀ t p J v c → ∀ (at_ : Spots) (st st' : Shared), (∀ l v, st'.V l = some v → st.V l = some v) → J.holds at_ st → J.holds at_ st') : ValuedFaithful B G d := by
  intro h hh
  have hh : h.site = 0 ∧ h.ix ∈ E.valued := of_decide_eq_true hh
  obtain ⟨b₀, t, p, hR, hp, hJ, hc, hk⟩ := hr h.ix hh.2
  refine ⟨⟨hh.1, b₀, t, p, hR⟩, fun b₁ t₁ p₁ hR₁ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := Published.role_det hR hR₁
  refine ⟨hp, hJ, fun c st st' o w hst hs => ⟨end_spares hs (ho st hst _ hh.2), fun r hr hr' => ?_, fun J v c' hq => hk J v c' hq _ st st' fun x v hx => ?_⟩⟩
  · -- each part that the O12 ends was admissible at this boundary, hence at each one
    rcases hr with hr | hr
    · exact hc r hr
    · obtain ⟨-, c', k, hn⟩ := hr'
      exact hn (evenEnds c c' st r (.endV h.ix) k trivial (hs.2.1.2 r (List.mem_range.2 hr.1) (.inl hr)))
  · have hV : st'.V x = if x ∈ region st.S h.ix ∨ Dying st.S (effS st.S c (.endV h.ix : Demand (E.Θ m)) o) x then none else st.V x := by rw [hs.2.2.2.1]; rfl
    rw [hV] at hx
    split at hx
    · cases hx
    · exact hx

end general

/-- **The second guarantee** (TS-036, TS-038), for any plan of the stage: the only residual declared is that of `Selection.target`, whose computed role has the published permission; after each successful O3 of the authority stored there, in any represented state, the residue is passive and decodes, and the invariant of the selection still holds. -/
theorem residual_faithful (b d : stage.Body m) (G : Rules) : ResidualFaithful (published m b) G d :=
  residual_of (by decide) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    refine ⟨4, selection, [0], (stage_roles m b).1, selection_residual.1, fun J v c n D rest hB => ?_⟩
    obtain ⟨-, -, rfl, hJ⟩ := Published.binds_field (D := carriers[0]) (B := published m b) rfl rfl (i := 0) rfl nofun hB
    obtain ⟨rfl, -⟩ : J = coded 1 ∧ n = 0 := by cases n with | zero => cases hJ; exact ⟨rfl, rfl⟩ | succ n => cases hJ
    exact ⟨coded_justified (.field (D := carriers[0]) (i := 1) rfl rfl rfl) (scalar_form .bool), fun at_ st st' hV hj l hl v hv => hj l hl v (by rw [← hV]; exact hv)⟩

/-- The solution gives the slot 1 to every unit: the plan `choosing` is the only one with a unit. -/
theorem slot_owns : ∀ b d, (b, d) ∈ [(lending m, lent m), (handing m, handed m), (counting m, counted m), (choosing m, chosen m)] → ∀ n t, (d.flow (Γs m b) ((Gs m b).on (Γs m b) d)).Reached n → ((d.flow (Γs m b) ((Gs m b).on (Γs m b) d)).Flows n).Has t →
    ∀ i ∈ unitSites d.skel, ∀ r ∈ store (Γs m b) d.skel, t (.own i r) = true → r = ⟨0, 1, false⟩ := by
  intro b d hb n t hn ht i hi r hr h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show unitSites (lent m).skel = [] by cases m <;> decide +kernel] at hi; cases hi
  · rw [show unitSites (handed m).skel = [] by cases m <;> decide +kernel] at hi; cases hi
  · rw [show unitSites (counted m).skel = [] by cases m <;> decide +kernel] at hi; cases hi
  · have key := always_of (m := 3000) (φ := fun _ => Query.all (unitSites (chosen m).skel) fun i => Query.all (store (Γs m (choosing m)) (chosen m).skel) fun r => .imp (.fact (.own i r)) (.when (r = ⟨0, 1, false⟩))) (by cases m <;> decide +kernel) hn ht
    exact Query.true_when.1 (Query.true_imp.1 (Query.true_all.1 (Query.true_all.1 key i hi) r hr) (Query.true_fact.2 h))

/-- **The third guarantee** (TS-037), for the four plans: the only value declared independently endable is the view, which its type designates; each successful O12 of it, in any represented state, kills no storage and ends no part that was due. Its invariant goes through the pointer that ends, and its type names it as ceasing with this end. -/
theorem valued_faithful {b d : stage.Body m} (hb : (b, d) ∈ [(lending m, lent m), (handing m, handed m), (counting m, counted m), (choosing m, chosen m)]) : ValuedFaithful (published m b) (Gs m b) d :=
  valued_of (fun st hst x hx q hq => by rw [List.mem_singleton.1 hx]; exact unowned stage_sane rfl (by decide) (slot_owns m b d hb) hst (by decide) hq) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    have only : ∀ {J v c n D rest}, (published m b).Binds 7 view [] J v c n D rest → D = carriers[1] ∧ rest = [] ∧ v = view ∧ J = nonneg 0 ∧ n = 0 := fun {J v c n D rest} hB => by
      obtain ⟨rfl, rfl, rfl, hJ⟩ := Published.binds_self (D := carriers[1]) (B := published m b) rfl rfl hB
      refine ⟨rfl, rfl, rfl, ?_⟩
      cases n with | zero => cases hJ; exact ⟨rfl, rfl⟩ | succ n => cases hJ
    refine ⟨7, view, [], (stage_roles m b).2.1, selection_residual.2.2, fun J v c n D rest hB => ?_, fun r hr => ?_, fun J v c hq => ?_⟩
    · obtain ⟨-, -, rfl, rfl, -⟩ := only hB
      exact nonneg_justified (.field (D := carriers[1]) (i := 0) rfl rfl rfl) (scalar_form .f32)
    · exact absurd (Published.coupled_self (D := carriers[1]) (B := published m b) rfl rfl hr) (by decide)
    · obtain ⟨n, D, rest, hB, hn⟩ := hq
      obtain ⟨rfl, rfl, -, -, rfl⟩ := only hB
      exact absurd ⟨_, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩ hn

theorem scalar_sealed {Γ : TypeCtx} {q : Prim} {p : List Nat} : ¬ Residual Γ (.prim q) p := fun h => by cases h with | part _ hc _ => cases hc

theorem pointer_only {Γ : TypeCtx} {k : Mode} {t : Ty} {p : List Nat} (h : Residual Γ (.ptr k t) p) : p = [] := by
  cases h with
  | here => rfl
  | part _ hc _ => cases hc

/-- The only permission of the two structures with a pointer is that of `Selection.target`. -/
theorem permitted {d : Nat} {p : List Nat} (h : Residual carrierCtx (.app d .nil) p) : d = 0 ∧ p = [0] := by
  cases h with
  | alias hD hb _ => match d, hD with
    | 0, hD | 1, hD | 2, hD | 3, hD => cases hD; cases hb
  | @part _ _ i _ hn hc hr =>
    cases hc with
    | payload hD hb _ => match d, hD with
      | 0, hD | 1, hD | 2, hD | 3, hD => cases hD; cases hb
    | field hD hb hf => match d, hD with
      | 2, hD => cases hD; cases hb; cases hf
      | 3, hD => cases hD; cases hb
      | 1, hD =>
        cases hD; cases hb
        match i, hf with
        | 0, hf => cases hf; obtain rfl := pointer_only hr; exact absurd (.part hn (.field (D := carriers[1]) rfl rfl rfl) hr) selection_residual.2.1
      | 0, hD =>
        cases hD; cases hb
        match i, hf with
        | 0, hf => cases hf; obtain rfl := pointer_only hr; exact ⟨rfl, rfl⟩
        | 1, hf => cases hf; exact absurd hr scalar_sealed

/-- **Each published permission is declared** (TS-038: "Establish that elaboration includes every required published permission"), for every stored pointer of the frame (`Published.pointer_role`): that of the selection has the permission and is declared, and that of the view has none. -/
theorem complete (b : stage.Body m) : (published m b).Complete := by
  rintro b₀ t p x ⟨⟨j, hj, rfl⟩, k, hk, rfl⟩ hp
  have hj' : carrierTypes[j]? = some t := hj
  match j, hj' with
  | 0, h | 1, h | 2, h | 3, h => cases h; exact absurd hp scalar_sealed
  | 4, h =>
    cases h
    obtain ⟨-, rfl⟩ := permitted hp
    have := (spot_field (D := carriers[0]) (i := 0) rfl rfl rfl selection_form).1 hk
    cases this; rfl
  | 5, h | 6, h | 7, h | 8, h => cases h; exact absurd (permitted hp).1 (by decide)
  | _ + 9, h => cases h

/-- **The three guarantees of TS-055, together**, on the four designated plans and for both flavors. -/
theorem faithful : Faithful (published m (lending m)) (Gs m (lending m)) (lent m) ∧ Faithful (published m (handing m)) (Gs m (handing m)) (handed m) ∧
    Faithful (published m (counting m)) (Gs m (counting m)) (counted m) ∧ Faithful (published m (choosing m)) (Gs m (choosing m)) (chosen m) :=
  ⟨⟨settles_faithful m (lending_verdict m).plan, residual_faithful m _ _ _, valued_faithful m (by simp)⟩, ⟨settles_faithful m (handing_verdict m).plan, residual_faithful m _ _ _, valued_faithful m (by simp)⟩, ⟨settles_faithful m (counting_verdict m).plan, residual_faithful m _ _ _, valued_faithful m (by simp)⟩,
    ⟨settles_faithful m (choosing_verdict m).plan, residual_faithful m _ _ _, valued_faithful m (by simp)⟩⟩

/-- **The mixed instance, whole** (TS-031, TS-055, TS-056): its laws and the three guarantees hold together, on the four designated plans. -/
theorem mixed_instance : (EvenEnds (stage.Θ true) ∧ ByTypedContents (stage.Θ true) ∧ ReservationsEnd (stage.Θ true) ∧ ObsInhabited (stage.Θ true) .raw ∧ ObsInhabited (stage.Θ true) .typed) ∧
    ∀ bd ∈ [(lending true, lent true), (handing true, handed true), (counting true, counted true), (choosing true, chosen true)], ((Gs true bd.1).on (Γs true bd.1) bd.2).Declares (stage.Θ true) bd.2 ∧ Faithful (published true bd.1) (Gs true bd.1) bd.2 := by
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

/-- **Every configuration that an accepted program of the four plans reaches in the code of the plan is represented** (TS-033): at its position, with the bindings of the names there; and so is each state where an O3 or an O12 is asked. The states of the guarantees are not fewer than the reached ones. -/
theorem stage_covered {b d : stage.Body m} (hb : (b, d) ∈ [(lending m, lent m), (handing m, handed m), (counting m, counted m), (choosing m, chosen m)]) {σ : Config (Ctl (stage.Θ m) Empty)} (hr : Reached d σ) {q : Ctl (stage.Θ m) Empty} (hq : σ.Q 0 = some q) :
    (q.phase.User → ∀ n i, At d n q → n.cur = .run i → PointAt (Γs m b) ((Gs m b).on (Γs m b) d) d i q.env σ.st) ∧
      ∀ r, request (prog d) q = some (.core r) → ((∃ x, r = .release x) ∨ ∃ p, r = .endV p) → StateOf (Γs m b) ((Gs m b).on (Γs m b) d) d σ.st := by
  have hv : Verdict b d (settling m) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lending_verdict m
    · exact handing_verdict m
    · exact counting_verdict m
    · exact choosing_verdict m
  exact ⟨fun hu n i hn hi => hv.point stage_sane hr hq hu hn hi, fun r hreq hk => hv.state stage_sane hr hq hreq hk⟩

/-- **The closing write of an accepted program**: after 10 transitions of `handed`, the phase 12 bears the duty that the O4 has moved from 10; the state is represented at the position of this write, with the bindings of its control; the write of 0 is realized there and overwrites this carrier, and nothing is due there afterwards. -/
theorem closing_reached : ∃ i env st st', PointAt (Γs m (handing m)) ((Gs m (handing m)).on (Γs m (handing m)) (handed m)) (handed m) i env st ∧ Realizes (handed m) i env (Rec.of 0 (.write 7 12 [0]) .none st st' : Rec (stage.Θ m) Empty) ∧ (st.V 10 = none ∧ st.V 12 = some (δ m)) ∧ st'.V 12 = some 0 := by
  have key : ∀ m, ∃ i env st st', PointAt (Γs m (handing m)) ((Gs m (handing m)).on (Γs m (handing m)) (handed m)) (handed m) i env st ∧ Realizes (handed m) i env (Rec.of 0 (.write 7 12 [0]) .none st st' : Rec (stage.Θ m) Empty) ∧ (∃ o, (handed m).headAt i = some o ∧ o.request env = some (.core (.write 7 12 [0]))) ∧
      (st.V 10 = none ∧ st.V 12 = some (δ m)) ∧ st'.V 12 = some 0 := by
    intro m; cases m <;> exact performs_at stage_sane (handing_verdict _) 10 (by decide) (by decide +kernel)
  obtain ⟨i, env, st, st', h₁, h₂, -, h₃, h₄⟩ := key m
  exact ⟨i, env, st, st', h₁, h₂, h₃, h₄⟩

/-- **The inserted O3 of an accepted program**: after 20 transitions of `lent`, the authority 9 is stored in the pointer 5, the state is represented, and the O3 succeeds; the pointer keeps its passive code, `Init`, and no authority is stored there. -/
theorem release_reached : ∃ st st' w, Succ 0 (.release 9 : Demand (stage.Θ m)) st .none w st' ∧ StateOf (Γs m (lending m)) ((Gs m (lending m)).on (Γs m (lending m)) (lent m)) (lent m) st ∧ HeldBy st.S 9 5 ∧ (st'.V 5 = some (passive 9) ∧ st'.S.I 5 = .init ∧ stored st'.S 5 = none) := by
  have key : ∀ m, ∃ st st' w, Succ 0 (.release 9 : Demand (stage.Θ m)) st .none w st' ∧ StateOf (Γs m (lending m)) ((Gs m (lending m)).on (Γs m (lending m)) (lent m)) (lent m) st ∧ HeldBy st.S 9 5 ∧ (st'.V 5 = some (passive 9) ∧ st'.S.I 5 = .init ∧ stored st'.S 5 = none) := by
    intro m; cases m <;> exact performs stage_sane (lending_verdict _) 20 (.release 9) (.inl ⟨9, rfl⟩) (by decide +kernel)
  exact key m

/-- **The inserted O12 of an accepted program**: after 17 transitions of `counted`, the view 7 stores an authority in its pointer 8, the state is represented, and the O12 succeeds; the pointer is `Uninit`, without content. -/
theorem end_reached : ∃ st st' w, Succ 0 (.endV 7 : Demand (stage.Θ m)) st .none w st' ∧ StateOf (Γs m (counting m)) ((Gs m (counting m)).on (Γs m (counting m)) (counted m)) (counted m) st ∧ HeldBy st.S 9 8 ∧ (st'.V 8 = none ∧ st'.S.I 8 = .uninit ∧ st'.V 2 = some 5) := by
  have key : ∀ m, ∃ st st' w, Succ 0 (.endV 7 : Demand (stage.Θ m)) st .none w st' ∧ StateOf (Γs m (counting m)) ((Gs m (counting m)).on (Γs m (counting m)) (counted m)) (counted m) st ∧ HeldBy st.S 9 8 ∧ (st'.V 8 = none ∧ st'.S.I 8 = .uninit ∧ st'.V 2 = some 5) := by
    intro m; cases m <;> exact performs stage_sane (counting_verdict _) 17 (.endV 7) (.inr ⟨7, rfl⟩) (by decide +kernel)
  exact key m

end Ern.Corpus.TypeSystem
