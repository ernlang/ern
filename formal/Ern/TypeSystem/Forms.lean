import Ern.TypeSystem.Layout
import Ern.TypeSystem.Values

/-!
# The form of a type (TS-007, TS-009, TS-031)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-005, TS-007, TS-009 and TS-031.

* `FormOf`: the form of a resolved type, by the expansion of the components that it contains in place. The expansion must be finite: a derivation is. A pointer, a shared cell and the owner of a separate storage are one leaf in place and stop it;
* the positions of a sum are fixed by its resolved form, arguments included, and not by a tag (TS-009): its discriminant, then the payload of each alternative that has a value. The payload of an alternative is left out only if one of its types has no value;
* a declaration with a protocol has the phase leaf of this protocol first (TS-031);
* `form_det`: a type has one form; `direct_cycle`: a declaration that contains itself in place has none; `seq_formless`, `never_formless`: a sequence and `never` have no form by value.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access

variable {Γ : TypeCtx} {I : Invariants}

/-- The form of a declaration from those of its components: a node, with the phase leaf first if it has a protocol (TS-031). A value without component keeps one traceable position (TS-007). -/
def assemble (d : Nat) (duty : Bool) (fs : List Form) : Form := match (if duty then [Form.leaf (.phase d)] else []) ++ fs with
  | [] => .leaf .mark
  | gs => .node gs

/-- The form of a declaration whose in-place part is one leaf: this leaf, after the phase leaf if the declaration has a protocol (TS-031). -/
def single (d : Nat) (duty : Bool) (l : LeafTy) : Form := if duty then .node [.leaf (.phase d), .leaf l] else .leaf l

mutual
/-- **`f` is the form of the type `t`** (TS-007): the ordered tree of its in-place parts. -/
inductive FormOf (Γ : TypeCtx) (I : Invariants) : Ty → Form → Prop where
  | scalar {p : Prim} : p ≠ .void → p ≠ .never → FormOf Γ I (.prim p) (.leaf (.scalar p))
  | void : FormOf Γ I (.prim .void) (.leaf .mark)
  | ptr {m : Mode} {t r : Ty} : Resolves Γ t r → FormOf Γ I (.ptr m t) (.leaf (.ptr m r))
  | empty {t : Ty} : Formed Γ t → (Const.val .usize (.int (0 : Nat))).Ok Γ .usize → FormOf Γ I (.array (.val .usize (.int (0 : Nat))) t) (.leaf .mark)
  | array {k : Nat} {t : Ty} {f : Form} : (Const.val .usize (.int ((k + 1 : Nat) : Int))).Ok Γ .usize → FormOf Γ I t f → FormOf Γ I (.array (.val .usize (.int ((k + 1 : Nat) : Int))) t) (.node (List.replicate (k + 1) f))
  | alias {d : Nat} {as : Args} {D : Decl} {t : Ty} {f : Form} : Γ.decls[d]? = some D → D.body = .alias t → as.Fit Γ D.kinds → FormOf Γ I (t.subst as) f → FormOf Γ I (.app d as) f
  | struct {d : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {gs : List Form} : Γ.decls[d]? = some D → D.body = .struct fs → as.Fit Γ D.kinds → FormsOf Γ I (fs.map (·.2.subst as)) gs → FormOf Γ I (.app d as) (assemble d D.duty gs)
  | enum {d : Nat} {as : Args} {D : Decl} {alts : List (String × List Ty)} {gs : List Form} : Γ.decls[d]? = some D → D.body = .enum alts → as.Fit Γ D.kinds → PayloadsOf Γ I (alts.map fun a => a.2.map (·.subst as)) gs →
      FormOf Γ I (.app d as) (assemble d D.duty (.leaf (.tag alts.length) :: gs))
  | box {d : Nat} {as bs : Args} {D : Decl} {t : Ty} : Γ.decls[d]? = some D → D.body = .box t → as.Fit Γ D.kinds → ResolvesArgs Γ as bs → FormOf Γ I (.app d as) (single d D.duty (.owner d bs))
  | cell {d : Nat} {as : Args} {D : Decl} {k : Sharing} {t r : Ty} : Γ.decls[d]? = some D → D.body = .cell k t → as.Fit Γ D.kinds → Resolves Γ (t.subst as) r → FormOf Γ I (.app d as) (single d D.duty (.cell k r))
/-- The forms of ordered components. -/
inductive FormsOf (Γ : TypeCtx) (I : Invariants) : List Ty → List Form → Prop where
  | nil : FormsOf Γ I [] []
  | cons {t : Ty} {f : Form} {ts : List Ty} {fs : List Form} : FormOf Γ I t f → FormsOf Γ I ts fs → FormsOf Γ I (t :: ts) (f :: fs)
/-- The forms of the payloads of the alternatives, one after the other: those of each alternative, or none if one of its types has no value (TS-009: "Omit an impossible payload only on proof of uninhabitedness for that form"). -/
inductive PayloadsOf (Γ : TypeCtx) (I : Invariants) : List (List Ty) → List Form → Prop where
  | nil : PayloadsOf Γ I [] []
  | keep {ts : List Ty} {alts : List (List Ty)} {fs gs : List Form} : (∀ t ∈ ts, ¬ Uninhabited Γ I t) → FormsOf Γ I ts fs → PayloadsOf Γ I alts gs → PayloadsOf Γ I (ts :: alts) (fs ++ gs)
  | omit {ts : List Ty} {alts : List (List Ty)} {gs : List Form} : (∃ t ∈ ts, Uninhabited Γ I t) → PayloadsOf Γ I alts gs → PayloadsOf Γ I (ts :: alts) gs
end

mutual
/-- **A type has one form** (TS-007, TS-009): nothing else than the resolved declarations and arguments chooses a position. -/
theorem form_det : ∀ {t : Ty} {f g : Form}, FormOf Γ I t f → FormOf Γ I t g → f = g
  | _, _, _, .scalar _ _, .scalar _ _ | _, _, _, .void, .void => rfl
  | _, _, _, .scalar h _, .void | _, _, _, .void, .scalar h _ => absurd rfl h
  | _, _, _, .ptr h, .ptr h' => by rw [h.det h']
  | _, _, _, .array _ h, h' => by
    generalize hk : Const.val .usize (.int ((_ : Nat) : Int)) = c at h'
    cases h' with
    | empty => cases hk
    | array _ h' => cases hk; rw [form_det h h']
  | _, _, _, .empty _ _, h' => by
    generalize hk : Const.val .usize (.int ((0 : Nat) : Int)) = c at h'
    cases h' with
    | empty => rfl
    | array => cases hk
  | _, _, _, .alias hD hb _ h, h' => by
    cases h' with
    | alias hD' hb' _ h' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact form_det h h'
    | struct hD' hb' _ _ | enum hD' hb' _ _ | box hD' hb' _ _ | cell hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | _, _, _, .struct hD hb _ h, h' => by
    cases h' with
    | struct hD' hb' _ h' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [forms_det h h']
    | alias hD' hb' _ _ | enum hD' hb' _ _ | box hD' hb' _ _ | cell hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | _, _, _, .enum hD hb _ h, h' => by
    cases h' with
    | enum hD' hb' _ h' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [payloads_det h h']
    | alias hD' hb' _ _ | struct hD' hb' _ _ | box hD' hb' _ _ | cell hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | _, _, _, .box hD hb _ h, h' => by
    cases h' with
    | box hD' hb' _ h' => rw [hD] at hD'; cases hD'; rw [h.det h']
    | alias hD' hb' _ _ | struct hD' hb' _ _ | enum hD' hb' _ _ | cell hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | _, _, _, .cell hD hb _ h, h' => by
    cases h' with
    | cell hD' hb' _ h' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [h.det h']
    | alias hD' hb' _ _ | struct hD' hb' _ _ | enum hD' hb' _ _ | box hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
theorem forms_det : ∀ {ts : List Ty} {fs gs : List Form}, FormsOf Γ I ts fs → FormsOf Γ I ts gs → fs = gs
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by rw [form_det h h', forms_det hs hs']
theorem payloads_det : ∀ {alts : List (List Ty)} {fs gs : List Form}, PayloadsOf Γ I alts fs → PayloadsOf Γ I alts gs → fs = gs
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .keep _ h hs, .keep _ h' hs' => by rw [forms_det h h', payloads_det hs hs']
  | _, _, _, .omit _ hs, .omit _ hs' => payloads_det hs hs'
  | _, _, _, .keep h _ _, .omit ⟨t, ht, hu⟩ _ | _, _, _, .omit ⟨t, ht, hu⟩ _, .keep h _ _ => absurd hu (h t ht)
end

/-- A sequence has no form by value: it occurs through an access (TS-005). -/
theorem seq_formless {t : Ty} {f : Form} : ¬ FormOf Γ I (.seq t) f := nofun

/-- `never` has no form by value: there is nothing to materialize (TS-004, TS-007). -/
theorem never_formless {f : Form} : ¬ FormOf Γ I (.prim .never) f := fun h => by
  cases h with | scalar _ h => exact h rfl

/-- The synonym and its body have one form (TS-002, TS-007). -/
theorem alias_form {d : Nat} {as : Args} {D : Decl} {t : Ty} (hD : Γ.decls[d]? = some D) (hb : D.body = .alias t) (hf : as.Fit Γ D.kinds) {f : Form} : FormOf Γ I (.app d as) f ↔ FormOf Γ I (t.subst as) f := by
  refine ⟨fun h => ?_, .alias hD hb hf⟩
  cases h with
  | alias hD' hb' _ h => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact h
  | struct hD' hb' _ _ | enum hD' hb' _ _ | box hD' hb' _ _ | cell hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'

/-! ## A recursion in place has no form (TS-007) -/

/-- `u` is a component that a value of the type `t` contains in place (TS-007): an element of an array with elements, the body of a synonym, a field of a structure, or a part of the payload of an alternative that has a value. Neither the target of a pointer nor the content of an owner is one. -/
inductive InPlace (Γ : TypeCtx) (I : Invariants) : Ty → Ty → Prop where
  | element {k : Nat} {t : Ty} : InPlace Γ I (.array (.val .usize (.int ((k + 1 : Nat) : Int))) t) t
  | body {d : Nat} {as : Args} {D : Decl} {t : Ty} : Γ.decls[d]? = some D → D.body = .alias t → InPlace Γ I (.app d as) (t.subst as)
  | field {d : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {u : Ty} : Γ.decls[d]? = some D → D.body = .struct fs → u ∈ fs.map (·.2.subst as) → InPlace Γ I (.app d as) u
  | payload {d : Nat} {as : Args} {D : Decl} {alts : List (String × List Ty)} {ts : List Ty} {u : Ty} : Γ.decls[d]? = some D → D.body = .enum alts → ts ∈ alts.map (fun a => a.2.map (·.subst as)) → (∀ t ∈ ts, ¬ Uninhabited Γ I t) → u ∈ ts → InPlace Γ I (.app d as) u

/-- **A recursion in place has no form** (TS-007: "Expansion of components physically contained in the form must terminate"): if each type of `C` contains in place a type of `C`, none of them has one. -/
theorem recursion_formless {C : Ty → Prop} (hC : ∀ t, C t → ∃ u, InPlace Γ I t u ∧ C u) {t : Ty} (ht : C t) (f : Form) : ¬ FormOf Γ I t f := fun h => by
  refine FormOf.rec (motive_1 := fun t _ _ => ¬ C t) (motive_2 := fun ts _ _ => ∀ t ∈ ts, ¬ C t) (motive_3 := fun alts _ _ => ∀ ts ∈ alts, (∀ t ∈ ts, ¬ Uninhabited Γ I t) → ∀ t ∈ ts, ¬ C t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h ht
  · intro _ _ _ h; obtain ⟨_, hi, _⟩ := hC _ h; cases hi
  · intro h; obtain ⟨_, hi, _⟩ := hC _ h; cases hi
  · intro _ _ _ _ h; obtain ⟨_, hi, _⟩ := hC _ h; cases hi
  · intro u _ _ h
    obtain ⟨_, hi, _⟩ := hC _ h
    generalize hk : Ty.array (.val .usize (.int ((0 : Nat) : Int))) u = t at hi
    cases hi <;> cases hk
  · intro k u _ _ _ ih h
    obtain ⟨_, hi, hu⟩ := hC _ h
    generalize hk : Ty.array (.val .usize (.int ((k + 1 : Nat) : Int))) u = t at hi
    cases hi with
    | element => cases hk; exact ih hu
    | _ => cases hk
  · intro _ _ _ _ _ hD hb _ _ ih h
    obtain ⟨_, hi, hu⟩ := hC _ h
    cases hi with
    | body hD' hb' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact ih hu
    | field hD' hb' _ | payload hD' hb' _ _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · intro _ _ _ _ _ hD hb _ _ ih h
    obtain ⟨_, hi, hu⟩ := hC _ h
    cases hi with
    | field hD' hb' hm => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact ih _ hm hu
    | body hD' hb' | payload hD' hb' _ _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · intro _ _ _ _ _ hD hb _ _ ih h
    obtain ⟨_, hi, hu⟩ := hC _ h
    cases hi with
    | payload hD' hb' hm hv ht => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact ih _ hm hv _ ht hu
    | body hD' hb' | field hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · intro _ _ _ _ _ hD hb _ _ h
    obtain ⟨_, hi, _⟩ := hC _ h
    cases hi with
    | body hD' hb' | field hD' hb' _ | payload hD' hb' _ _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · intro _ _ _ _ _ _ hD hb _ _ h
    obtain ⟨_, hi, _⟩ := hC _ h
    cases hi with
    | body hD' hb' | field hD' hb' _ | payload hD' hb' _ _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · intro _ h; cases h
  · intro _ _ _ _ _ _ ih ihs t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ih
    · exact ihs t ht
  · intro _ h; cases h
  · intro _ _ _ _ _ _ _ ih ihs ts hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact fun _ => ih
    · exact ihs ts hm
  · intro _ _ _ hu _ ihs ts hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact fun hv => absurd hu fun ⟨t, ht, hu⟩ => hv t ht hu
    · exact ihs ts hm

/-- So a structure with a field of its own type has no form (TS-007: "A direct unreduced recursive field fails this requirement"). -/
theorem direct_cycle {d : Nat} {D : Decl} {fs : List (String × Ty)} (hD : Γ.decls[d]? = some D) (hb : D.body = .struct fs) {as : Args} (hr : .app d as ∈ fs.map (·.2.subst as)) (f : Form) : ¬ FormOf Γ I (.app d as) f :=
  recursion_formless (C := (· = .app d as)) (fun _ h => ⟨.app d as, by cases h; exact .field hD hb hr, rfl⟩) rfl f

end Ern.TypeSystem
