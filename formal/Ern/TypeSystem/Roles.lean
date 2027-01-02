import Ern.ControlFlow.Interface
import Ern.ControlFlow.Request
import Ern.TypeSystem.Forms
import Ern.TypeSystem.Residual

/-!
# The places of the parts, the reading of a scope, and the published contracts of a frame (TS-007, TS-036, TS-037)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-005, TS-007, TS-030, TS-036, TS-037 and TS-041.

* `Lies`, `Spot`: the position of a component path in the form of its type: the phase leaf, the discriminant and the payloads that are left out are accounted for, and the rest is `Form.pos`. An index that is not below the length of an array has none;
* `pointer_lies`: every pointer leaf of a form is that of a component path;
* `Reach`, `Scope.Reads`, `Inv.Justified`: the places that a scope reads in a state, and the proof obligation of a declared invariant: its property depends on them only;
* `Published`: what the contracts of the carriers of a frame publish. Its data are the declarations, the types of the carriers and their forms; the frame of the plan is the sequence of the shapes of these forms. The place of a role (`Role`), the invariants to keep (`Binds`, `Requires`) and the carriers of a protocol that an end
  would touch (`Coupled`) are computed from the declarations that the path crosses. None of them is supplied.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Γ : TypeCtx} {I : Invariants}

/-! ## The position of a path (TS-007) -/

/-- The parts of the node of a declaration that come before its components: the phase leaf of its protocol (TS-031). -/
def Decl.lead (D : Decl) : Nat := if D.duty then 1 else 0

/-- The component of rank `i` among the payloads of the alternatives, in the order of the declaration, is the one of rank `j` among those that have positions (TS-009: a payload without value is left out). -/
inductive Kept (Γ : TypeCtx) (I : Invariants) : List (List Ty) → Nat → Nat → Prop where
  | here {ts : List Ty} {alts : List (List Ty)} {i : Nat} : (∀ t ∈ ts, ¬ Uninhabited Γ I t) → i < ts.length → Kept Γ I (ts :: alts) i i
  | keep {ts : List Ty} {alts : List (List Ty)} {i j : Nat} : (∀ t ∈ ts, ¬ Uninhabited Γ I t) → Kept Γ I alts i j → Kept Γ I (ts :: alts) (ts.length + i) (ts.length + j)
  | drop {ts : List Ty} {alts : List (List Ty)} {i j : Nat} : (∃ t ∈ ts, Uninhabited Γ I t) → Kept Γ I alts i j → Kept Γ I (ts :: alts) (ts.length + i) j

/-- **The component path `p` of the type `t` is the path `q` of its form** (TS-007): the phase leaf and the discriminant shift the ranks. An element exists below the resolved length only (TS-005). -/
inductive Lies (Γ : TypeCtx) (I : Invariants) : Ty → List Nat → List Nat → Prop where
  | here {t : Ty} : Lies Γ I t [] []
  | element {n k : Nat} {t : Ty} {p q : List Nat} : k < n → Lies Γ I t p q → Lies Γ I (.array (.val .usize (.int (n : Nat))) t) (k :: p) (k :: q)
  | field {d i : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {f : String × Ty} {p q : List Nat} : Γ.decls[d]? = some D → D.body = .struct fs → fs[i]? = some f → Lies Γ I (f.2.subst as) p q → Lies Γ I (.app d as) (i :: p) ((i + D.lead) :: q)
  | payload {d i j : Nat} {as : Args} {D : Decl} {alts : List (String × List Ty)} {u : Ty} {p q : List Nat} : Γ.decls[d]? = some D → D.body = .enum alts → (alts.flatMap (·.2))[i]? = some u → Kept Γ I (alts.map fun a => a.2.map (·.subst as)) i j → Lies Γ I (u.subst as) p q →
      Lies Γ I (.app d as) (i :: p) ((j + 1 + D.lead) :: q)
  | alias {d : Nat} {as : Args} {D : Decl} {t : Ty} {p q : List Nat} : Γ.decls[d]? = some D → D.body = .alias t → Lies Γ I (t.subst as) p q → Lies Γ I (.app d as) p q

/-- **The position of the part at the component path `p`** of a value of the type `t` (TS-007, TS-014): that of its path in the resolved form (`Form.pos`). -/
def Spot (Γ : TypeCtx) (I : Invariants) (t : Ty) (p : List Nat) (k : Nat) : Prop := ∃ f q, FormOf Γ I t f ∧ Lies Γ I t p q ∧ f.pos q = some k

theorem Kept.inj {alts : List (List Ty)} {i i' j : Nat} (h : Kept Γ I alts i j) (h' : Kept Γ I alts i' j) : i = i' := by
  induction h generalizing i' with
  | here hv hi => cases h' with
    | here => rfl
    | keep => omega
    | drop hu => obtain ⟨t, ht, hu⟩ := hu; exact absurd hu (hv t ht)
  | @keep ts alts i j hv h ih =>
    generalize hk : ts.length + j = k at h'
    cases h' with
    | here _ hi => omega
    | keep _ h' => rw [ih (by rw [Nat.add_left_cancel hk]; exact h')]
    | drop hu => obtain ⟨t, ht, hu⟩ := hu; exact absurd hu (hv t ht)
  | drop hu h ih => cases h' with
    | here hv _ | keep hv _ => obtain ⟨t, ht, hu⟩ := hu; exact absurd hu (hv t ht)
    | drop _ h' => rw [ih h']

/-- One path of a form is that of one component path. -/
theorem Lies.inj {t : Ty} {p p' q : List Nat} (h : Lies Γ I t p q) (h' : Lies Γ I t p' q) : p = p' := by
  induction h generalizing p' with
  | here =>
    generalize hq : ([] : List Nat) = q at h'
    induction h' with
    | here => rfl
    | alias _ _ _ ih => exact ih hq
    | _ => cases hq
  | @element n k t p q _ _ ih =>
    generalize hc : Ty.array (.val .usize (.int ((n : Nat) : Int))) t = c at h'
    cases h' with
    | element _ h' => cases hc; rw [ih h']
    | _ => cases hc
  | @field d i as D fs f p q hD hb hf _ ih =>
    generalize hr : i + D.lead = r at h'
    cases h' with
    | field hD' hb' hf' h' =>
      rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
      obtain rfl := Nat.add_right_cancel hr
      rw [hf] at hf'; cases hf'; rw [ih h']
    | payload hD' hb' _ _ _ | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | @payload d i j as D alts u p q hD hb hu hk _ ih =>
    generalize hr : j + 1 + D.lead = r at h'
    cases h' with
    | payload hD' hb' hu' hk' h' =>
      rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
      obtain rfl := Nat.succ.inj (Nat.add_right_cancel hr)
      obtain rfl := hk.inj hk'
      rw [hu] at hu'; cases hu'; rw [ih h']
    | field hD' hb' _ _ | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | @alias d as D t p q hD hb hl ih =>
    cases h' with
    | here =>
      exact ih .here
    | alias hD' hb' h' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact ih h'
    | field hD' hb' _ _ | payload hD' hb' _ _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'

/-- **One position is that of one component path** (TS-007, TS-014). -/
theorem Spot.inj {t : Ty} {p p' : List Nat} {k : Nat} (h : Spot Γ I t p k) (h' : Spot Γ I t p' k) : p = p' := by
  obtain ⟨f, q, hf, hl, hk⟩ := h
  obtain ⟨f', q', hf', hl', hk'⟩ := h'
  obtain rfl := form_det hf hf'
  obtain rfl := f.pos_inj _ _ _ hk hk'
  exact hl.inj hl'

/-- A position is inside the form. -/
theorem Spot.lt {t : Ty} {p : List Nat} {k : Nat} {f : Form} (h : Spot Γ I t p k) (hf : FormOf Γ I t f) : k < f.size := by
  obtain ⟨f', q, hf', -, hk⟩ := h
  rw [form_det hf hf']; exact f'.pos_lt _ _ hk

/-- **No element at an index that is not below the length** (TS-005: "Index N is outside the array"), for every length, zero included: it has no position. -/
theorem no_element {t : Ty} {n i k : Nat} {p : List Nat} (hi : n ≤ i) : ¬ Spot Γ I (.array (.val .usize (.int ((n : Nat) : Int))) t) (i :: p) k := by
  rintro ⟨f, q, -, hl, -⟩
  generalize hc : Ty.array (.val .usize (.int ((n : Nat) : Int))) t = c at hl
  cases hl with
  | element hk _ => cases hc; omega
  | _ => cases hc

/-- Each element below the length has one, the last one included. -/
theorem element_spot {t : Ty} {f : Form} {n i : Nat} (hn : (Const.val .usize (.int ((n + 1 : Nat) : Int))).Ok Γ .usize) (hf : FormOf Γ I t f) (hi : i < n + 1) : ∃ k, Spot Γ I (.array (.val .usize (.int ((n + 1 : Nat) : Int))) t) [i] k := by
  have key : ∀ (m j : Nat), j < m → ∃ k, Form.poss (List.replicate m f) j [] = some k := by
    intro m
    induction m with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro j hj
      cases j with
      | zero => exact ⟨0, by simp [List.replicate_succ, Form.poss, Form.pos_nil]⟩
      | succ j => obtain ⟨k, hk⟩ := ih j (Nat.lt_of_succ_lt_succ hj); exact ⟨f.size + k, by simp [List.replicate_succ, Form.poss, hk]⟩
  obtain ⟨k, hk⟩ := key (n + 1) i hi
  exact ⟨k + 1, _, [i], .array hn hf, .element hi .here, by simp only [Form.pos, hk, Option.map_some]⟩

/-! ### Every pointer leaf is at a component path -/

theorem ats_cons {f : Form} {fs : List Form} {j : Nat} {q : List Nat} : Form.ats (f :: fs) (j + 1) q = Form.ats fs j q := by simp only [Form.ats]

theorem ats_append {fs gs : List Form} {j : Nat} {q : List Nat} : Form.ats (fs ++ gs) j q = if j < fs.length then Form.ats fs j q else Form.ats gs (j - fs.length) q := by
  induction fs generalizing j with
  | nil => simp
  | cons f fs ih =>
    cases j with
    | zero => simp [Form.ats]
    | succ j => simp only [List.cons_append, Form.ats, ih, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

theorem ats_replicate {f : Form} {q : List Nat} : ∀ {n j : Nat} {g : Form}, Form.ats (List.replicate n f) j q = some g → j < n ∧ f.at q = some g
  | 0, _, _, h => by simp [Form.ats] at h
  | n + 1, 0, _, h => ⟨Nat.succ_pos _, by simpa [List.replicate_succ, Form.ats] using h⟩
  | n + 1, j + 1, _, h => by
    obtain ⟨h₁, h₂⟩ := ats_replicate (n := n) (j := j) (by simpa [List.replicate_succ, Form.ats] using h)
    exact ⟨Nat.succ_lt_succ h₁, h₂⟩

theorem FormsOf.length_eq : ∀ {ts : List Ty} {fs : List Form}, FormsOf Γ I ts fs → fs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg Nat.succ h.length_eq

/-- The parts of a declared node: the phase leaf, then the forms of the components. -/
theorem assemble_at {d : Nat} {duty : Bool} {gs : List Form} {q : List Nat} {m : Mode} {r : Ty} (h : (assemble d duty gs).at q = some (.leaf (.ptr m r))) :
    ∃ j q', q = (j + if duty then 1 else 0) :: q' ∧ Form.ats gs j q' = some (.leaf (.ptr m r)) := by
  unfold assemble at h
  cases duty with
  | true =>
    simp only [ite_true, List.cons_append, List.nil_append] at h
    cases q with
    | nil => simp [Form.at] at h
    | cons i q =>
      simp only [Form.at] at h
      cases i with
      | zero => simp only [Form.ats] at h; cases q <;> simp [Form.at] at h
      | succ i => exact ⟨i, q, rfl, by simpa only [Form.ats] using h⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.nil_append] at h
    cases gs with
    | nil => cases q <;> simp [Form.at] at h
    | cons g gs => cases q with
      | nil => simp [Form.at] at h
      | cons i q => exact ⟨i, q, rfl, by simpa only [Form.at] using h⟩

mutual
/-- **Every pointer leaf of a form is at a component path that leads to it** (TS-007, TS-036): no stored pointer of a carrier is left out of the published roles. -/
theorem pointer_lies : ∀ {t : Ty} {f : Form} {q : List Nat} {m : Mode} {r : Ty}, FormOf Γ I t f → f.at q = some (.leaf (.ptr m r)) → ∃ p, Lies Γ I t p q ∧ Leads Γ t p
  | _, _, q, _, _, .scalar _ _, h => by cases q <;> simp [Form.at] at h
  | _, _, q, _, _, .void, h => by cases q <;> simp [Form.at] at h
  | _, _, q, _, _, .ptr _, h => by
    cases q with
    | nil => exact ⟨[], .here, .here⟩
    | cons => simp [Form.at] at h
  | _, _, q, _, _, .empty _ _, h => by cases q <;> simp [Form.at] at h
  | _, _, q, _, _, .array _ hf, h => by
    cases q with
    | nil => simp [Form.at] at h
    | cons i q =>
      obtain ⟨hi, h⟩ := ats_replicate (by simpa only [Form.at] using h)
      obtain ⟨p, h₁, h₂⟩ := pointer_lies hf h
      exact ⟨i :: p, .element hi h₁, .part (.element hi) h₂⟩
  | _, _, _, _, _, .alias hD hb _ hf, h => by
    obtain ⟨p, h₁, h₂⟩ := pointer_lies hf h
    exact ⟨p, .alias hD hb h₁, .alias hD hb h₂⟩
  | _, _, _, _, _, .struct (fs := fs) hD hb _ hs, h => by
    obtain ⟨j, q', rfl, h'⟩ := assemble_at h
    obtain ⟨u, hu, p, h₁, h₂⟩ := pointers_lie hs h'
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hu)
    exact ⟨j :: p, .field hD hb hf h₁, .part (.field hD hb hf) h₂⟩
  | _, _, _, _, _, .enum (as := as) (alts := alts) hD hb _ hs, h => by
    obtain ⟨j, q', rfl, h'⟩ := assemble_at h
    cases j with
    | zero => simp only [Form.ats] at h'; cases q' <;> simp [Form.at] at h'
    | succ j =>
      obtain ⟨i, u, hu, hk, p, h₁, h₂⟩ := payloads_lie hs (by simpa only [Form.ats] using h')
      have e : (alts.map fun a => a.2.map (·.subst as)).flatten = (alts.flatMap (·.2)).map (·.subst as) := by
        rw [List.map_flatMap, List.flatMap_def]
      rw [e, List.getElem?_map] at hu
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨i :: p, .payload hD hb hv hk h₁, .part (.payload hD hb hv) h₂⟩
  | _, _, q, _, _, .box (D := D) _ _ _ _, h => by
    unfold single at h
    split at h
    · cases q with
      | nil => simp [Form.at] at h
      | cons i q => match i, q with
        | 0, [] | 0, _ :: _ | 1, [] | 1, _ :: _ | _ + 2, _ => simp [Form.at, Form.ats] at h
    · cases q <;> simp [Form.at] at h
  | _, _, q, _, _, .cell (D := D) _ _ _ _, h => by
    unfold single at h
    split at h
    · cases q with
      | nil => simp [Form.at] at h
      | cons i q => match i, q with
        | 0, [] | 0, _ :: _ | 1, [] | 1, _ :: _ | _ + 2, _ => simp [Form.at, Form.ats] at h
    · cases q <;> simp [Form.at] at h
theorem pointers_lie : ∀ {ts : List Ty} {fs : List Form} {j : Nat} {q : List Nat} {m : Mode} {r : Ty}, FormsOf Γ I ts fs → Form.ats fs j q = some (.leaf (.ptr m r)) → ∃ u, ts[j]? = some u ∧ ∃ p, Lies Γ I u p q ∧ Leads Γ u p
  | _, _, _, _, _, _, .nil, h => by simp [Form.ats] at h
  | _, _, 0, _, _, _, .cons hf _, h => ⟨_, rfl, pointer_lies hf (by simpa only [Form.ats] using h)⟩
  | _, _, j + 1, _, _, _, .cons _ hs, h => pointers_lie (j := j) hs (by simpa only [Form.ats] using h)
theorem payloads_lie : ∀ {alts : List (List Ty)} {gs : List Form} {j : Nat} {q : List Nat} {m : Mode} {r : Ty}, PayloadsOf Γ I alts gs → Form.ats gs j q = some (.leaf (.ptr m r)) → ∃ i u, alts.flatten[i]? = some u ∧ Kept Γ I alts i j ∧ ∃ p, Lies Γ I u p q ∧ Leads Γ u p
  | _, _, _, _, _, _, .nil, h => by simp [Form.ats] at h
  | _, _, j, _, _, _, .keep (ts := ts) hv hf hs, h => by
    have hlen := hf.length_eq
    rw [ats_append] at h
    split at h
    · rename_i hj
      obtain ⟨u, hu, hp⟩ := pointers_lie hf h
      exact ⟨j, u, by rw [List.flatten_cons, List.getElem?_append_left (hlen ▸ hj)]; exact hu, .here hv (hlen ▸ hj), hp⟩
    · rename_i hj
      obtain ⟨i, u, hu, hk, hp⟩ := payloads_lie hs h
      refine ⟨ts.length + i, u, by rw [List.flatten_cons, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hu, ?_, hp⟩
      have := Kept.keep hv hk
      rwa [show ts.length + (j - _) = j by omega] at this
  | _, _, _, _, _, _, .omit (ts := ts) hu hs, h => by
    obtain ⟨i, u, hu', hk, hp⟩ := payloads_lie hs h
    exact ⟨ts.length + i, u, by rw [List.flatten_cons, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hu', .drop hu hk, hp⟩
end

/-! ## What a scope reads, and the justification of an invariant (TS-036) -/

/-- The places of the parts of a value of the type `t` at the base `b`. -/
def spots (Γ : TypeCtx) (I : Invariants) (t : Ty) (b : Nat) : Spots := fun p l => ∃ k, Spot Γ I t p k ∧ l = b + k

/-- **The designated path `q` of a value of the type `t` at the base `b` reads the place `l` in the state `st`** (TS-036: "its explicitly designated paths, their subparts and every pointer traversed to reach them"): every part below the end of the path, each pointer that it traverses with the place that the access stored there
designates, and the parts of this place along the rest of the path. -/
inductive Reach (Γ : TypeCtx) (I : Invariants) (st : Shared) : Ty → Nat → List PathStep → Nat → Prop where
  | sub {t : Ty} {b k : Nat} {f : Form} : FormOf Γ I t f → k < f.size → Reach Γ I st t b [] (b + k)
  | part {t u : Ty} {b i k l : Nat} {q : List PathStep} : Component Γ t i u → Spot Γ I t [i] k → Reach Γ I st u (b + k) q l → Reach Γ I st t b (.part i :: q) l
  | held {m : Mode} {t : Ty} {b : Nat} {q : List PathStep} : Reach Γ I st (.ptr m t) b (.deref :: q) b
  | aim {m : Mode} {t : Ty} {b a r : Nat} {q : List PathStep} : HeldBy st.S a b → region st.S r = st.S.flat.afp a → Reach Γ I st (.ptr m t) b (.deref :: q) r
  | target {m : Mode} {t : Ty} {b a r l : Nat} {q : List PathStep} : HeldBy st.S a b → region st.S r = st.S.flat.afp a → Reach Γ I st t r q l → Reach Γ I st (.ptr m t) b (.deref :: q) l
  | alias {d b l : Nat} {as : Args} {D : Decl} {t : Ty} {q : List PathStep} : Γ.decls[d]? = some D → D.body = .alias t → Reach Γ I st (t.subst as) b q l → Reach Γ I st (.app d as) b q l

/-- The places that a scope reads. The whole value is every path of it; an unknown scope may read anything. -/
def Scope.Reads (Γ : TypeCtx) (I : Invariants) (st : Shared) (t : Ty) (b : Nat) : Scope → Nat → Prop
  | .paths ps, l => ∃ q ∈ ps, Reach Γ I st t b q l
  | .whole, l => ∃ q, Reach Γ I st t b q l
  | .unknown, _ => True

/-- Two states agree at a place: on its content, its initialization, its leaves, and the accesses stored there with what they cover. -/
structure SameAt (st st' : Shared) (l : Nat) : Prop where
  content : st'.V l = st.V l
  init : st'.S.I l = st.S.I l
  parts : region st'.S l = region st.S l
  held : ∀ a, HeldBy st'.S a l ↔ HeldBy st.S a l
  extent : ∀ a, HeldBy st.S a l → st'.S.flat.afp a = st.S.flat.afp a

/-- **The justification of a declared invariant** of a type `t` (TS-036: "Verify these dependencies at definition"): its property depends on what its scope reads and on nothing else, at each place and in each pair of states. A scope that leaves out a place that the property reads has no justification. An unknown scope claims
nothing here, and permits nothing either (`Scope.Blocks`). -/
def Inv.Justified (Γ : TypeCtx) (I : Invariants) (t : Ty) (J : Inv) : Prop := ∀ (b : Nat) (st st' : Shared), (∀ l, J.scope.Reads Γ I st t b l → SameAt st st' l) → J.holds (spots Γ I t b) st → J.holds (spots Γ I t b) st'

/-! ## The published contracts of the carriers of a frame (TS-036, TS-037) -/

/-- **What the contracts of the types publish for the frame of a plan**: the declarations, and the types of the carriers of the frame with their forms, in order. The frame that the plan declares is the sequence of the shapes of these forms, so the place of each part is determined. No role, no place, no invariant
and no carrier of a protocol is supplied. `inv` has the intrinsic invariants of TS-006, which the forms read only to leave out a payload without value, and `kind` the number of each class of leaf in the frame. -/
structure Published (Δ : Decls) where
  ctx : TypeCtx
  inv : Invariants
  carriers : List Ty
  forms : List Form
  formed : FormsOf ctx inv carriers forms
  kind : Option LeafTy → Nat
  placed : Δ.places = Func.joined 0 (forms.map (Form.shape kind))

namespace Published
variable {Δ : Decls} (B : Published Δ)

/-- The carrier of rank `j`, of the type `t`, has the base `b`: the carriers before it come first. -/
def Carrier (b : Nat) (t : Ty) : Prop := ∃ j, B.carriers[j]? = some t ∧ b = Form.sizes (B.forms.take j)

/-- **The place `x` is the part at the path `p` of the carrier of the type `t` at the base `b`** (TS-036): its base, and the position of the path in its resolved form. -/
def Role (b : Nat) (t : Ty) (p : List Nat) (x : Nat) : Prop := B.Carrier b t ∧ spots B.ctx B.inv t b p x

/-- The invariant `J` of a declaration that the path `p` crosses, with the value `v` that it is about and the place `c` of this value; `n` is its rank in this declaration, and `rest` the rest of the path there. -/
def Binds (b : Nat) (t : Ty) (p : List Nat) (J : Inv) (v : Ty) (c n : Nat) (D : Decl) (rest : List Nat) : Prop :=
  ∃ pre d as, Crosses B.ctx t p pre d as rest ∧ B.ctx.decls[d]? = some D ∧ D.invs[n]? = some J ∧ v = .app d as ∧ B.Role b t pre c

/-- **The invariants that an independent end of the part at `p` has to keep** (TS-037: "every declared invariant still required"): each invariant of each crossed declaration, except those that the same declaration names as ceasing with the end of exactly this part. -/
def Requires (b : Nat) (t : Ty) (p : List Nat) (J : Inv) (v : Ty) (c : Nat) : Prop := ∃ n D rest, B.Binds b t p J v c n D rest ∧ ¬ ∃ e ∈ D.endable, e.path = rest ∧ n ∈ e.ceases

/-- **The carriers of a protocol that the part at `p` belongs to** (TS-037: "no duty, including one borne by a neighboring part"): the phase leaf, which is the first part (TS-031), of each crossed producer of duty whose protocol engages the rest of the path (`Scope.Meets`), or does not say what it covers. -/
def Coupled (b : Nat) (t : Ty) (p : List Nat) (r : Nat) : Prop := ∃ pre d as rest D s c, Crosses B.ctx t p pre d as rest ∧ B.ctx.decls[d]? = some D ∧ D.duty = true ∧ D.protocol = some s ∧ s.Meets rest ∧ B.Role b t pre c ∧ r = c + 1

/-- A pointer leaf of the frame: a leaf of this class in the form of a carrier, at its position. -/
def Pointer (x : Nat) : Prop := ∃ j f q m r k, B.forms[j]? = some f ∧ f.at q = some (.leaf (.ptr m r)) ∧ f.pos q = some k ∧ x = Form.sizes (B.forms.take j) + k

/-- Each published permission is declared (TS-038: "Establish that elaboration includes every required published permission"), for every pointer leaf of the frame (`pointer_role`). -/
def Complete : Prop := ∀ b t p x, B.Role b t p x → Residual B.ctx t p → Δ.residual ⟨0, x, false⟩ = true

end Published

theorem FormsOf.get : ∀ {ts : List Ty} {fs : List Form} {j : Nat} {f : Form}, FormsOf Γ I ts fs → fs[j]? = some f → ∃ t, ts[j]? = some t ∧ FormOf Γ I t f
  | _, _, _, _, .nil, h => by cases h
  | _, _, 0, _, .cons hf _, h => by cases h; exact ⟨_, rfl, hf⟩
  | _, _, j + 1, _, .cons _ hs, h => hs.get (j := j) h

theorem sizes_take {fs : List Form} {j : Nat} {f : Form} (h : fs[j]? = some f) {i : Nat} (hi : j < i) : Form.sizes (fs.take j) + f.size ≤ Form.sizes (fs.take i) := by
  induction fs generalizing i j with
  | nil => cases h
  | cons g fs ih =>
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    cases j with
    | zero => cases h; simp only [List.take_zero, Form.sizes, List.take_succ_cons]; omega
    | succ j => have := ih (i := i) (j := j) h (by omega); simp only [List.take_succ_cons, Form.sizes]; omega

section
variable {Δ : Decls} {B : Published Δ}

/-- **Every pointer leaf of the frame has a role**, at a component path that leads to it: none is left out of what the contracts publish (TS-036, TS-038). -/
theorem Published.pointer_role {x : Nat} (h : B.Pointer x) : ∃ b t p, B.Role b t p x ∧ Leads B.ctx t p := by
  obtain ⟨j, f, q, m, r, k, hf, hq, hk, rfl⟩ := h
  obtain ⟨t, ht, hF⟩ := B.formed.get hf
  obtain ⟨p, hl, hp⟩ := pointer_lies hF hq
  exact ⟨_, t, p, ⟨⟨j, ht, rfl⟩, k, ⟨f, q, hF, hl, hk⟩, rfl⟩, hp⟩

/-- **A place of the frame has at most one role** (TS-038, "every resolution of that holder role"): one carrier, and one path in it. -/
theorem Published.role_det {x b b' : Nat} {t t' : Ty} {p p' : List Nat} (h : B.Role b t p x) (h' : B.Role b' t' p' x) : b = b' ∧ t = t' ∧ p = p' := by
  obtain ⟨⟨j, hj, rfl⟩, k, hk, rfl⟩ := h
  obtain ⟨⟨j', hj', rfl⟩, k', hk', e⟩ := h'
  have form : ∀ {j : Nat} {t : Ty}, B.carriers[j]? = some t → ∃ f, B.forms[j]? = some f ∧ FormOf B.ctx B.inv t f := fun {j t} hj => by
    obtain ⟨f, hf⟩ : ∃ f, B.forms[j]? = some f := ⟨_, List.getElem?_eq_getElem (by rw [B.formed.length_eq]; exact (List.getElem?_eq_some_iff.1 hj).1)⟩
    obtain ⟨t', ht', hF⟩ := B.formed.get hf
    rw [hj] at ht'; cases ht'; exact ⟨f, hf, hF⟩
  obtain ⟨f, hf, hF⟩ := form hj
  obtain ⟨f', hf', hF'⟩ := form hj'
  have h₁ := hk.lt hF
  have h₂ := hk'.lt hF'
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
  · have := sizes_take hf hlt; omega
  · rw [hj] at hj'; cases hj'
    obtain rfl : k = k' := by omega
    exact ⟨rfl, rfl, hk.inj hk'⟩
  · have := sizes_take hf' hlt; omega

end

/-! ## The direct components of a structure -/

section
variable {d i : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {f : String × Ty} (hD : Γ.decls[d]? = some D) (hb : D.body = .struct fs)
include hD hb

/-- The position of a field: that of its rank in the form, after the phase leaf if there is one. -/
theorem spot_field (hf : fs[i]? = some f) {F : Form} (hF : FormOf Γ I (.app d as) F) {k : Nat} : Spot Γ I (.app d as) [i] k ↔ F.pos [i + D.lead] = some k := by
  constructor
  · rintro ⟨F', q, hF', hl, hk⟩
    rw [form_det hF hF']
    cases hl with
    | field hD' hb' _ hl =>
      rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
      have nil : ∀ {t : Ty} {p q : List Nat}, Lies Γ I t p q → p = [] → q = [] := fun h => by
        induction h with
        | here => exact id
        | alias _ _ _ ih => exact ih
        | _ => exact nofun
      rw [nil hl rfl] at hk; exact hk
    | payload hD' hb' _ _ _ | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · exact fun hk => ⟨F, _, hF, .field hD hb hf .here, hk⟩

/-- The path of a structure itself, and that of a field which is no declared type, cross this structure alone. -/
theorem crosses_self {pre rest : List Nat} {e : Nat} {bs : Args} (h : Crosses Γ (.app d as) [] pre e bs rest) : pre = [] ∧ e = d ∧ bs = as ∧ rest = [] := by
  cases h with
  | here => exact ⟨rfl, rfl, rfl, rfl⟩
  | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'

theorem crosses_field (hf : fs[i]? = some f) (hn : ∀ e bs, f.2.subst as ≠ .app e bs) {pre rest : List Nat} {e : Nat} {bs : Args} (h : Crosses Γ (.app d as) [i] pre e bs rest) : pre = [] ∧ e = d ∧ bs = as ∧ rest = [i] := by
  cases h with
  | here => exact ⟨rfl, rfl, rfl, rfl⟩
  | part hc h =>
    exfalso
    have := (Component.field (as := as) hD hb hf).det hc
    cases h with
    | here | alias => exact hn _ _ this
  | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'

end

section
variable {Δ : Decls} {B : Published Δ} {b c d i n : Nat} {as : Args} {D D' : Decl} {fs : List (String × Ty)} {f : String × Ty} {J : Inv} {v : Ty} {rest : List Nat} (hD : B.ctx.decls[d]? = some D) (hb : D.body = .struct fs)
include hD hb

/-- The invariants that bind a structure itself are its own, and so are those that bind a field which is no declared type. -/
theorem Published.binds_self (h : B.Binds b (.app d as) [] J v c n D' rest) : D' = D ∧ rest = [] ∧ v = .app d as ∧ D.invs[n]? = some J := by
  obtain ⟨pre, e, bs, hx, hD', hJ, rfl, -⟩ := h
  obtain ⟨-, rfl, rfl, rfl⟩ := crosses_self hD hb hx
  rw [hD] at hD'; cases hD'; exact ⟨rfl, rfl, rfl, hJ⟩

theorem Published.binds_field (hf : fs[i]? = some f) (hn : ∀ e bs, f.2.subst as ≠ .app e bs) (h : B.Binds b (.app d as) [i] J v c n D' rest) : D' = D ∧ rest = [i] ∧ v = .app d as ∧ D.invs[n]? = some J := by
  obtain ⟨pre, e, bs, hx, hD', hJ, rfl, -⟩ := h
  obtain ⟨-, rfl, rfl, rfl⟩ := crosses_field hD hb hf hn hx
  rw [hD] at hD'; cases hD'; exact ⟨rfl, rfl, rfl, hJ⟩

/-- Only a producer of duty couples a neighbor. -/
theorem Published.coupled_self (h : B.Coupled b (.app d as) [] c) : D.duty = true := by
  obtain ⟨pre, e, bs, rest, D', s, c', hx, hD', hd, -⟩ := h
  obtain ⟨-, rfl, rfl, rfl⟩ := crosses_self hD hb hx
  rw [hD] at hD'; cases hD'; exact hd

theorem Published.coupled_field (hf : fs[i]? = some f) (hn : ∀ e bs, f.2.subst as ≠ .app e bs) (h : B.Coupled b (.app d as) [i] c) : D.duty = true := by
  obtain ⟨pre, e, bs, rest, D', s, c', hx, hD', hd, -⟩ := h
  obtain ⟨-, rfl, rfl, rfl⟩ := crosses_field hD hb hf hn hx
  rw [hD] at hD'; cases hD'; exact hd

end

/-! ## Scopes that reach a field, or what a pointer field designates -/

/-- Each part of a value is read by the scope of the whole value. -/
theorem spots_inside {t : Ty} {p : List Nat} {b l : Nat} {st : Shared} (hl : spots Γ I t b p l) : Scope.whole.Reads Γ I st t b l := by
  obtain ⟨k, ⟨f, q, hf, hq, hk⟩, rfl⟩ := hl
  exact ⟨[], .sub hf (f.pos_lt _ _ hk)⟩

theorem spots_read {t u : Ty} {i b l : Nat} {f : Form} {st : Shared} (hc : Component Γ t i u) (hf : FormOf Γ I u f) (hl : spots Γ I t b [i] l) : Reach Γ I st t b [.part i] l := by
  obtain ⟨k, hk, rfl⟩ := hl
  exact .part hc hk (.sub (k := 0) hf f.size_pos)

theorem spots_held {t u : Ty} {m : Mode} {i b l : Nat} {st : Shared} (hc : Component Γ t i (.ptr m u)) (hl : spots Γ I t b [i] l) : Reach Γ I st t b [.part i, .deref] l := by
  obtain ⟨k, hk, rfl⟩ := hl
  exact .part hc hk .held

theorem spots_target {t u : Ty} {m : Mode} {i b l a r : Nat} {f : Form} {st : Shared} (hc : Component Γ t i (.ptr m u)) (hf : FormOf Γ I u f) (hl : spots Γ I t b [i] l) (ha : HeldBy st.S a l) (hr : region st.S r = st.S.flat.afp a) : Reach Γ I st t b [.part i, .deref] r := by
  obtain ⟨k, hk, rfl⟩ := hl
  exact .part hc hk (.target ha hr (.sub (k := 0) hf f.size_pos))

end Ern.TypeSystem
