import Ern.Corpus.ControlFlowPlayed

/-!
# Control flow corpus: the public condition of a call on roles (test module)

* `Sites.locate`: the elements of a role are those of the pattern (S1 §63.2);
* `Fit.reached`: what the callee can exercise is a role, and the pattern says so (S1 §43): the origin of a parameter is hidden if the pattern hides it (S1 §72.3);
* `Fit.admits`: the operands of a site satisfy the public condition of the O6 (`Admits`), if the pattern of the site does.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.PreservationAux Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {P Q : List Place} {π : Nat → Nat} {s : UnitShape}

/-! ## The shapes -/

/-- The element `i` of a role is the image of that of the pattern (S1 §40). -/
theorem Sites.locate (h : Sites P π Q) (ho : ∀ q r t, parentOf P q = some t → parentOf P r = some t → q < r → π q < π r) {d : Nat} (hd : d < P.length) : ∀ n i, i < n → s.locate Q (π d) i = (s.locate P d i).map π ∧ ∀ x, s.locate P d i = some x → x < P.length
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, i, hn => by
    by_cases h0 : i = 0
    · subst h0; rw [UnitShape.locate_root, UnitShape.locate_root]; exact ⟨rfl, fun x hx => by cases hx; exact hd⟩
    · cases hj : s.up i with
      | none =>
        have : ∀ P' p', s.locate P' p' i = none := fun P' p' => by
          unfold UnitShape.locate
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          simp [UnitShape.locateF, hj]
        rw [this, this]; exact ⟨rfl, nofun⟩
      | some j =>
        by_cases hlt : j < i
        · obtain ⟨h₁, h₂⟩ := h.locate ho hd n j (by omega)
          rw [UnitShape.locate_step h0 hj hlt, UnitShape.locate_step h0 hj hlt, h₁]
          cases hc : s.locate P d j with
          | none => exact ⟨rfl, nofun⟩
          | some t =>
            simp only [Option.map_some, Option.bind_some]
            rw [h.kids_eq ho (h₂ t hc), List.getElem?_map]
            exact ⟨rfl, fun x hx => parent_in (mem_kids'.1 (List.mem_of_getElem? hx))⟩
        · have : ∀ P' p', s.locate P' p' i = none := fun P' p' => by
            unfold UnitShape.locate
            obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
            simp [UnitShape.locateF, hj, hlt]
          rw [this, this]; exact ⟨rfl, nofun⟩

end

section
variable {p : Pat} {α π : Nat → Nat} {st : Shared} {S : SC} {c : Nat}

/-! ## What a frame can exercise -/

/-- An authority that the current frame can exercise is a role, and the pattern says so (S1 §43): the frame holds roles only, and what it covers is in the pattern. -/
theorem Fit.reached (h : Fit p α π S c) (hk : KInvCA S) (hrt : p.solo = false → ∀ q < p.P.length, parentOf p.P q = none → parentOf S.P (π q) = none) {m : Mode} {x : Nat} (hx : (S.view c).ExercisableAt x m) : ∃ i, p.Inner i ∧ x = α i ∧ p.s.ExercisableAt i m := by
  have hw : WF3 S.flat := hk.1.1.2
  induction hx with
  | @base x m y hy ya hm hh =>
    rcases inside_or p α x with ⟨i, hi, rfl⟩ | ho
    · refine ⟨i, hi, rfl, ?_⟩
      obtain ⟨z, hz⟩ : ∃ z, p.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨y', h₁, h₂, h₃⟩ := h.row i z hi.1 hz
      cases (show S.A[α i]? = some y from hy).symm.trans h₁
      obtain ⟨k₁, -, k₃, k₄, -⟩ := h₃ (h₂.symm.trans ya)
      cases hzh : z.holder with
      | frame n =>
        obtain rfl : n = 1 := Decidable.byContradiction fun hn => by
          rw [hzh] at k₄
          have k₄ : y.holder ≠ .frame (S.view c).top := by simpa [Image, hn] using k₄
          exact k₄ hh
        exact .base hz (h₂.symm.trans ya) (k₁ ▸ hm) hzh
      | place q => rw [hzh, hh] at k₄; cases (show Holder.frame _ = .place _ from k₄)
    · exact absurd hh (h.shut x y hy ya ho).2.1
  | @held x r b m y hy ya hm hh _ hl ih =>
    obtain ⟨j, hj, rfl, hej⟩ := ih
    have hhl := hw.holders x y hy ya
    rw [hh] at hhl
    -- the place that holds it is a role
    obtain ⟨l, hlr⟩ : ∃ l, l ∈ footprint S.P r := footprint_ne (parents_before hw) _ r (Nat.le_refl _) hhl.lt
    have hcov : l ∈ footprint S.P r := hlr
    have hrole : ∃ k < p.P.length, r = π k := by
      have he : Access.Allows (effective S.flat (α j) l) m := hl l hcov
      cases hef : effective S.flat (α j) l with
      | none => rw [hef] at he; exact he.elim
      | some e =>
        obtain ⟨yj, hyj, hya, hyl, -⟩ := effective_some hef
        obtain ⟨z, hz⟩ : ∃ z, p.A[j]? = some z := ⟨_, List.getElem?_eq_getElem hj.2⟩
        obtain ⟨y', h₁, h₂, h₃⟩ := h.row j z hj.1 hz
        cases (show S.A[α j]? = some yj from hyj).symm.trans h₁
        obtain ⟨-, -, -, -, -, k₆⟩ := h₃ (h₂.symm.trans hya)
        obtain ⟨t, -, ht, rfl⟩ := (k₆ l).1 hyl
        rcases (mem_footprint.1 hcov).2.2.2 with e | hm'
        · exact ⟨t, ht, e.symm⟩
        · have hr : ∀ q < p.P.length, parentOf p.P q = none → parentOf S.P (π q) = none := fun q hq hp => by
            cases hs : p.solo with
            | true => exact h.roots hs hq hp
            | false => exact hrt hs q hq hp
          obtain ⟨u, hu, rfl⟩ := (h.sites.above (parents_before hw) hr _ t (Nat.lt_succ_self _) ht r).1 hm'
          exact ⟨u, Nat.lt_trans (chain_lt hu) ht, rfl⟩
    obtain ⟨k, hk', rfl⟩ := hrole
    rcases inside_or p α x with ⟨i, hi, rfl⟩ | ho
    · refine ⟨i, hi, rfl, ?_⟩
      obtain ⟨z, hz⟩ : ∃ z, p.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨y', h₁, h₂, h₃⟩ := h.row i z hi.1 hz
      cases (show S.A[α i]? = some y from hy).symm.trans h₁
      obtain ⟨k₁, -, k₃, k₄, -⟩ := h₃ (h₂.symm.trans ya)
      have hzh : z.holder = .place k := (image_place (st := ⟨S, fun _ => none, ⟨[], []⟩⟩) k₄ h hk' (fun r e => h.holders i r z hi.1 hz e) k₃).1 hh
      refine .held hz (h₂.symm.trans ya) (k₁ ▸ hm) hzh hej fun l hl' => ?_
      have := hl (π l) ((h.region hk hk').2 ⟨l, hl', rfl⟩)
      rw [show effective (S.view c) (α j) (π l) = effective S.flat (α j) (π l) from rfl, h.eff_own hk hej hj (region_lt hl')] at this
      exact this
    · exact absurd hh ((h.shut x y hy ya ho).2.2 k hk')

/-! ## The public condition of the O6 (B4.3; B4.5.1) -/

/-- The operand `b` of a site is a binding on the roles of the caller (B4.7.1): an active derived authority that the frame holds, in the mode of the parameter, on the leaves of its place, which has the shape of the parameter. -/
def Pat.binds (p : Pat) (b : ReborrowBinding) : Prop := (p.Inner b.auth ∧ b.place < p.P.length) ∧ (∀ s ∈ b.shape, HasShape p.P b.place s) ∧ match p.A[b.auth]? with
  | some y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame 1 ∧ y.mode = b.mode ∧ (∀ l < p.P.length, l ∈ y.footprint ↔ l ∈ footprint p.P b.place)
  | none => False

instance (p : Pat) (b : ReborrowBinding) : Decidable (p.binds b) := by
  unfold Pat.binds
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)
  split <;> infer_instance

/-- The parameter `j` of the pattern `q` of a callee has a hidden origin (S1 §72.3): an external one, or a role that the callee cannot exercise. -/
def Pat.hides (q : Pat) (j : Nat) : Prop := q.Inner j ∧ match q.A[j]? with
  | some y => y.mode = .modify → ∀ t ∈ y.origin, t < q.A.length ∧ (t < q.ext ∨ (¬ q.s.ExercisableAt t .observe ∧ ¬ q.s.ExercisableAt t .modify))
  | none => False

instance (q : Pat) (j : Nat) : Decidable (q.hides j) := by
  unfold Pat.hides
  refine @instDecidableAnd _ _ _ ?_
  split <;> infer_instance

theorem filterMap_same {A B : Type} {f g : A → Option B} {l : List A} (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem _root_.Ern.ControlFlow.Entering.ceded_on {t : Entering} {g : Sig} {r : Sense} : (t.on r).ceded g = (t.ceded g).map r.a := by
  have : ∀ v : Nat × LVal, g.yields (v.1, v.2.on r) = (g.yields v).map r.a := fun v => by
    unfold Sig.yields
    cases g.params[v.1]? with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      split
      · rfl
      · obtain ⟨n, v⟩ := v; cases v <;> rfl
  unfold Entering.ceded Entering.on
  simp only [List.map_append, List.map_map, List.filterMap_map, List.map_filterMap]
  congr 1
  · congr 1
    exact filterMap_same fun v _ => this v
  · cases t.dest <;> rfl

theorem _root_.Ern.ControlFlow.Entering.bindings_on {t : Entering} {g : Sig} {r : Sense} : (t.on r).bindings g = (t.bindings g).map fun b => { b with auth := r.a b.auth, place := r.q b.place } := by
  unfold Entering.bindings Entering.on
  simp only [List.map_append, List.map_map, List.filterMap_map, List.map_filterMap, List.zip_map_left]
  congr 1
  · congr 1
    · refine filterMap_same fun v _ => ?_
      obtain ⟨n, v⟩ := v
      simp only [Function.comp]
      cases g.params[n]? with
      | none => rfl
      | some q =>
        simp only [Option.bind_some]
        cases q.mode.yielded with
        | none => rfl
        | some m => cases v <;> rfl
  · cases t.dest <;> rfl

theorem _root_.Ern.ControlFlow.Entering.fits_on {t : Entering} {g : Sig} {r : Sense} (h : t.Fits g) : (t.on r).Fits g := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by simpa [Entering.on, Function.comp_def] using h₁, fun v hv => ?_, by simpa [Entering.on] using h₃, by simpa [Entering.on] using h₄⟩
  obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
  have := h₂ v hv'
  obtain ⟨n, v⟩ := v
  revert this
  show OptP (g.params[n]?) _ False → OptP (g.params[n]?) _ False
  cases g.params[n]? with
  | none => exact id
  | some q => cases v <;> exact id

/-- **The operands of the site satisfy the public condition of the O6** (B4.3; S1 §72). -/
theorem Here.admits (h : Here p α π st c) {q : Pat} {ia iq : List Nat} {ν : Nat → Nat} {g : Sig} {t : Entering} (hfit : t.Fits g) (hb : ∀ b ∈ t.bindings g, p.binds b) (hceded : ∀ a ∈ t.ceded g, ∃ b ∈ t.bindings g, b.auth = a)
    (hd : ∀ d ∈ t.dest, ∃ b ∈ t.bindings g, b.auth = d.1 ∧ b.place = d.2 ∧ b.mode = .modify) (hlast : ∀ d ∈ t.dest, α d.1 + 1 = st.S.A.length) (hc : p.cedes q (t.ceded g) ia iq) (hh : ∀ a ∈ t.ceded g, ∃ j, ia.getD j 0 = a ∧ q.hides j)
    (hrt : q.solo = false → ∀ k < q.P.length, parentOf q.P k = none → parentOf st.S.P (π (iq.getD k 0)) = none) :
    Admits (Θ := Θf) g c (t.on ⟨α, π, ν⟩) st := by
  have hk := h.kernel
  have hf := h.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨B, hB⟩ := running_stack h.kernel h.live
  have hstk : st.S.stk c ≠ [] := by rw [hB]; nofun
  -- each binding in the state
  have bind : ∀ b ∈ t.bindings g, (HeldAuth st.S (α b.auth) (st.S.view c).top b.mode ((st.S.A[α b.auth]?).elim [] (·.footprint)) ∧ ∀ l, l ∈ (st.S.A[α b.auth]?).elim [] (·.footprint) ↔ l ∈ region st.S (π b.place)) ∧ b.place < p.P.length ∧ ∀ s ∈ b.shape, HasShape st.S.P (π b.place) s := fun b hm => by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hb b hm
    obtain ⟨y, hy⟩ : ∃ y, p.A[b.auth]? = some y := ⟨_, List.getElem?_eq_getElem h₁.2⟩
    rw [hy] at h₄
    obtain ⟨ya, yo, yh, ym, yf⟩ := h₄
    obtain ⟨z, hz, hza, hr⟩ := hf.row _ y h₁.1 hy
    obtain ⟨k₁, k₂, k₃, k₄, -, k₆⟩ := hr ya
    rw [yh] at k₄
    rw [hz]
    refine ⟨⟨⟨z, hz, hza.trans ya, fun e => yo (Option.map_eq_none_iff.1 (k₂.symm.trans e)), k₄, k₁.trans ym, rfl⟩, fun l => ?_⟩, h₂, fun s hs => hf.sites.hasShape (parents_before hw) hf.order h₂ (h₃ s hs)⟩
    show l ∈ z.footprint ↔ _
    rw [k₆, show region st.S (π b.place) = footprint st.S.P (π b.place) from rfl, hf.region hk h₂]
    exact ⟨fun ⟨k, a₁, a₂, a₃⟩ => ⟨k, (yf k a₂).1 a₁, a₃⟩, fun ⟨k, a₁, a₃⟩ => ⟨k, (yf k (region_lt a₁)).2 a₁, region_lt a₁, a₃⟩⟩
  have hpar : ParamsOK (st.S.view c) ((t.on ⟨α, π, ν⟩).ceded g) := fun a ha => by
    rw [Entering.ceded_on] at ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hm, rfl⟩ := hceded a ha'
    obtain ⟨⟨⟨y, hy, ya, yo, yh, -⟩⟩, -⟩ := (bind b hm).1
    rw [show (st.S.view c).A[(⟨α, π, ν⟩ : Sense).a b.auth]? = some y from hy]; exact ⟨ya, yh, yo⟩
  have hanch := enter_anchored (ls := []) hk hstk hpar
  -- the state that the callee sees
  have hk' : KInvCA (entry st.S c ((t.ceded g).map α)) := by
    have := push_preserves hk (SC.live_of_stk hstk) hpar (show ShapeOK _ (LocalShape.toShape []) from by intro i hi; cases hi) (PreservationAux.enter_push hk.1.1.1 hstk) hanch
    rw [Entering.ceded_on] at this; exact this
  have hq := h.cede hc
  refine ⟨Entering.fits_on hfit, fun b hm => ?_, fun d hd' => ?_, ⟨hstk, hpar, (by intro i hi; cases hi), fun a ha => ?_, hanch⟩, fun s hp => encap_of_no_entry h.lib hp⟩
  · rw [Entering.bindings_on] at hm
    obtain ⟨b, hm', rfl⟩ := List.mem_map.1 hm
    obtain ⟨h₁, h₂, h₃⟩ := bind b hm'
    exact ⟨⟨_, h₁⟩, hf.lenP _ h₂, fun s hs => ((hasShape_iff (parents_before hw) (hf.lenP _ h₂)).1 (h₃ s hs)).2⟩
  · obtain ⟨d, hd₁, rfl⟩ := Option.map_eq_some_iff.1 (show t.dest.map _ = some _ from hd')
    obtain ⟨b, hm, e₁, e₂, e₃⟩ := hd d hd₁
    obtain ⟨h₁, h₂, -⟩ := bind b hm
    rw [e₁, e₂, e₃] at h₁; rw [e₂] at h₂
    refine ⟨⟨_, h₁⟩, fun j z hz e => ?_, hf.lenP _ h₂⟩
    have := lt_of_getElem? hz
    have := hlast d hd₁
    have h₅ : α d.1 < j := hw.origins j z _ hz e
    omega
  · rw [Entering.ceded_on] at ha ⊢
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, rfl, hj, hm⟩ := hh a ha'
    obtain ⟨y, hy⟩ : ∃ y, q.A[j]? = some y := ⟨_, List.getElem?_eq_getElem hj.2⟩
    rw [hy] at hm
    show OptP ((entry st.S c ((t.ceded g).map α)).A[α (ia.getD j 0)]?) _ True
    obtain ⟨z, hz, hza, hr⟩ := hq.row j y hj.1 hy
    rw [hz]
    intro zm
    have za : z.active = true := by
      obtain ⟨b, hmb, e⟩ := hceded _ ha'
      obtain ⟨⟨⟨y', hy', ya', -⟩⟩, -⟩ := (bind b hmb).1
      have : (entry st.S c ((t.ceded g).map α)).flat.Active (α (ia.getD j 0)) := entered_active ⟨y', by rw [← e]; exact hy', ya'⟩
      obtain ⟨v, hv, va⟩ := this
      cases (show (entry st.S c ((t.ceded g).map α)).A[α (ia.getD j 0)]? = some v from hv).symm.trans hz; exact va
    obtain ⟨k₁, k₂, -⟩ := hr (hza.symm.trans za)
    rw [k₂]
    cases ho : y.origin with
    | none => trivial
    | some o' =>
      obtain ⟨hol, ho'⟩ := hm (k₁ ▸ zm) o' ho
      have key : ∀ m, ((entry st.S c ((t.ceded g).map α)).view c).ExercisableAt (α (ia.getD o' 0)) m → ¬ o' < q.ext ∧ q.s.ExercisableAt o' m := fun m hx => by
        obtain ⟨i, hi, e, hx⟩ := hq.reached hk' (fun hs k hk₀ hp => by rw [show (entry st.S c ((t.ceded g).map α)).P = st.S.P from List.append_nil _]; exact hrt hs k hk₀ hp) hx
        have := hq.injA o' hol i hi.2 e
        subst this; exact ⟨Nat.not_lt.2 hi.1, hx⟩
      exact ⟨fun hx => ho'.elim (key _ hx).1 fun h => h.1 (key _ hx).2, fun hx => ho'.elim (key _ hx).1 fun h => h.2 (key _ hx).2⟩

end

end Ern.Corpus.ControlFlow.Roles
