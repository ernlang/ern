import Ern.ControlFlow.Flow
import Ern.TypeSystem.Types

/-!
# The published residual permission and the end class of a stored pointer (TS-036, TS-037, TS-041)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-036, TS-037 (first paragraph) and TS-041; S3 B3.5.1.

* `Scope.Blocks`: a protocol or an invariant covers a pointer leaf: a designated path, its subparts and each pointer traversed to reach it; the whole value; or an unknown part, which is no permission;
* `Component`: a declared component of a type, by its rank among the declared ones;
* `Residual`: the permission of the ordinary pointer at a path, derived without annotation: no contract of an enclosing declaration on the path opposes it. `Leads`: the path leads to a pointer of the type's own syntax;
* `Crosses`, `residual_iff`: the declarations that a path crosses, with the rest of the path in each one; the permission is a condition on them;
* `residual_instance`: the permission is that of the definition at every instance;
* `Endable`, `EndsAt`: the two relations of the independent ends. The first one finds the value to end for the class of a pointer; the second one tells that a crossed declaration designates exactly this part;
* `endClass`: the class of S3 B3.5.1 from the published contracts, in its order; `endClass_same`: it is the same at every instance; `classOf_published`: it is the class that the designation computes, when its declarations are those published.

A special permission proved compatible at every enclosing level is not represented: the relation gives the ordinary one only.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access Ern.ControlFlow

variable {Γ : TypeCtx}

/-- The part of a designated path that is in place, and whether the path goes on through a pointer there (TS-036). -/
def inPlace : List PathStep → List Nat × Bool
  | [] => ([], false)
  | .part i :: q => (i :: (inPlace q).1, (inPlace q).2)
  | .deref :: _ => ([], true)

/-- **The contract covers the pointer at the path `p`** (TS-036: "its explicitly designated paths, their subparts and every pointer traversed to reach them. An invariant receiving the whole value covers all fields … Unknown coverage is insufficient for permission"). -/
def Scope.Blocks : Scope → List Nat → Prop
  | .whole, _ | .unknown, _ => True
  | .paths ps, p => ∃ q ∈ ps, if (inPlace q).2 then p = (inPlace q).1 else (inPlace q).1 <+: p

instance (s : Scope) (p : List Nat) : Decidable (s.Blocks p) := by cases s <;> unfold Scope.Blocks <;> infer_instance

/-- **The contract engages the part at the path `p`** (TS-037: "abandon no duty, including one borne by a neighboring part"): one of its designated paths goes through this part, or ends above it. The end of a part that contains a designated one touches it too. -/
def Scope.Meets : Scope → List Nat → Prop
  | .whole, _ | .unknown, _ => True
  | .paths ps, p => ∃ q ∈ ps, (inPlace q).1 <+: p ∨ p <+: (inPlace q).1

instance (s : Scope) (p : List Nat) : Decidable (s.Meets p) := by cases s <;> unfold Scope.Meets <;> infer_instance

/-- What covers a pointer engages it. -/
theorem Scope.Blocks.meets {s : Scope} {p : List Nat} (h : s.Blocks p) : s.Meets p := by
  cases s with
  | paths ps =>
    obtain ⟨q, hq, h⟩ := h
    refine ⟨q, hq, .inl ?_⟩
    split at h
    · rw [h]; exact List.prefix_refl _
    · exact h
  | _ => trivial

/-- The declared component of rank `i` of a type (TS-006): a field, a component of the payload of an alternative in the order of the declaration, or an element. An array has the elements that its resolved length gives and no other (TS-005: "Index N is outside the array"): a formal length guarantees no index, so it
gives none here. The phase leaf and the discriminant are no declared components. -/
inductive Component (Γ : TypeCtx) : Ty → Nat → Ty → Prop where
  | element {n k : Nat} {t : Ty} : k < n → Component Γ (.array (.val .usize (.int (n : Nat))) t) k t
  | field {d i : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {f : String × Ty} : Γ.decls[d]? = some D → D.body = .struct fs → fs[i]? = some f → Component Γ (.app d as) i (f.2.subst as)
  | payload {d i : Nat} {as : Args} {D : Decl} {alts : List (String × List Ty)} {u : Ty} : Γ.decls[d]? = some D → D.body = .enum alts → (alts.flatMap (·.2))[i]? = some u → Component Γ (.app d as) i (u.subst as)

/-- What the declaration of an applied type covers; an array has no contract of its own. -/
def coversOf (Γ : TypeCtx) : Ty → List Scope
  | .app d _ => (Γ.decls[d]?).elim [] (·.covers)
  | _ => []

/-- The path leads to an ordinary pointer leaf in the syntax of the type itself: through a parameter, it leads nowhere. -/
inductive Leads (Γ : TypeCtx) : Ty → List Nat → Prop where
  | here {m : Mode} {t : Ty} : Leads Γ (.ptr m t) []
  | part {t u : Ty} {i : Nat} {p : List Nat} : Component Γ t i u → Leads Γ u p → Leads Γ t (i :: p)
  | alias {d : Nat} {as : Args} {D : Decl} {t : Ty} {p : List Nat} : Γ.decls[d]? = some D → D.body = .alias t → Leads Γ (t.subst as) p → Leads Γ (.app d as) p

/-- **The published residual permission of the pointer at the path `p` of the type `t`** (TS-036): the path leads to an ordinary pointer leaf, and no protocol and no declared invariant of an enclosing declaration covers it. No annotation is in it: it is derived from the declarations. A duty of an unrelated sibling
opposes nothing by itself: what counts is the coverage. -/
inductive Residual (Γ : TypeCtx) : Ty → List Nat → Prop where
  | here {m : Mode} {t : Ty} : Residual Γ (.ptr m t) []
  | part {t u : Ty} {i : Nat} {p : List Nat} : (∀ s ∈ coversOf Γ t, ¬ s.Blocks (i :: p)) → Component Γ t i u → Residual Γ u p → Residual Γ t (i :: p)
  | alias {d : Nat} {as : Args} {D : Decl} {t : Ty} {p : List Nat} : Γ.decls[d]? = some D → D.body = .alias t → Residual Γ (t.subst as) p → Residual Γ (.app d as) p

theorem Residual.leads {t : Ty} {p : List Nat} (h : Residual Γ t p) : Leads Γ t p := by
  induction h with
  | here => exact .here
  | part _ hc _ ih => exact .part hc ih
  | alias hD hb _ ih => exact .alias hD hb ih

/-- A component of an instance is the instance of the component. -/
theorem Component.subst {t u : Ty} {i : Nat} (h : Component Γ t i u) (σ : Args) : Component Γ (t.subst σ) i (u.subst σ) := by
  cases h with
  | element hk => exact .element hk
  | field hD hb hf => rw [Ty.subst_subst]; exact .field hD hb hf
  | payload hD hb hu => rw [Ty.subst_subst]; exact .payload hD hb hu

theorem Component.det {t u v : Ty} {i : Nat} (h : Component Γ t i u) (h' : Component Γ t i v) : u = v := by
  cases h with
  | element => cases h'; rfl
  | field hD hb hf => cases h' with
    | field hD' hb' hf' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [hf] at hf'; cases hf'; rfl
    | payload hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | payload hD hb hf => cases h' with
    | payload hD' hb' hf' => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [hf] at hf'; cases hf'; rfl
    | field hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'

theorem coversOf_subst {t u : Ty} {i : Nat} (h : Component Γ t i u) (σ : Args) : coversOf Γ (t.subst σ) = coversOf Γ t := by cases h <;> rfl

/-- A synonym has no component of its own. -/
theorem alias_no_component {d i : Nat} {as : Args} {D : Decl} {t u : Ty} (hD : Γ.decls[d]? = some D) (hb : D.body = .alias t) : ¬ Component Γ (.app d as) i u := fun h => by
  cases h with
  | field hD' hb' _ | payload hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'

/-! ## The declarations that a path crosses -/

/-- **The path `p` of the type `t` crosses the application `.app d as`**, whose value is at the path `pre`, and goes on in it along `rest` (TS-036: "the type declaring the carrier and every enclosing protocol"). A synonym is its body, and has no contract of its own. Everything that an end or a release has to respect is
read on these declarations. -/
inductive Crosses (Γ : TypeCtx) : Ty → List Nat → List Nat → Nat → Args → List Nat → Prop where
  | here {d : Nat} {as : Args} {D : Decl} {p : List Nat} : Γ.decls[d]? = some D → (∀ t, D.body ≠ .alias t) → Crosses Γ (.app d as) p [] d as p
  | part {t u : Ty} {i d : Nat} {as : Args} {p pre rest : List Nat} : Component Γ t i u → Crosses Γ u p pre d as rest → Crosses Γ t (i :: p) (i :: pre) d as rest
  | alias {e d : Nat} {bs as : Args} {D : Decl} {t : Ty} {p pre rest : List Nat} : Γ.decls[e]? = some D → D.body = .alias t → Crosses Γ (t.subst bs) p pre d as rest → Crosses Γ (.app e bs) p pre d as rest

theorem Crosses.path {t : Ty} {p pre rest : List Nat} {d : Nat} {as : Args} (h : Crosses Γ t p pre d as rest) : p = pre ++ rest := by
  induction h with
  | here => rfl
  | part _ _ ih => rw [ih]; rfl
  | alias _ _ _ ih => exact ih

/-- **The permission, read on the crossed declarations** (TS-036): the path leads to an ordinary pointer, and nothing that a crossed declaration covers, its protocol included, blocks the rest of the path. -/
theorem residual_iff {t : Ty} {p : List Nat} : Residual Γ t p ↔ Leads Γ t p ∧ ∀ pre d as rest D, Crosses Γ t p pre d as rest → Γ.decls[d]? = some D → ∀ s ∈ D.covers, ¬ s.Blocks rest := by
  constructor
  · intro h
    refine ⟨h.leads, ?_⟩
    induction h with
    | here => intro _ _ _ _ _ hc; cases hc
    | @part t u i p hn hc _ ih =>
      intro pre d as rest D h hD s hs
      cases h with
      | here hD' _ => exact hn s (by simp only [coversOf]; rw [hD]; exact hs)
      | part hc' h => exact ih _ _ _ _ _ (hc.det hc' ▸ h) hD s hs
      | alias hD' hb _ => exact absurd hc (alias_no_component hD' hb)
    | alias hD hb _ ih =>
      intro pre d as rest D' h hD' s hs
      cases h with
      | here hD₂ hn => rw [hD] at hD₂; cases hD₂; exact absurd hb (hn _)
      | part hc _ => exact absurd hc (alias_no_component hD hb)
      | alias hD₂ hb₂ h => rw [hD] at hD₂; cases hD₂; rw [hb] at hb₂; cases hb₂; exact ih _ _ _ _ _ h hD' s hs
  · rintro ⟨hl, h⟩
    induction hl with
    | here => exact .here
    | @part t u i p hc hl ih =>
      refine .part (fun s hs => ?_) hc (ih fun pre d as rest D hx => h _ _ _ _ _ (.part hc hx))
      cases hc with
      | element => cases hs
      | field hD hb _ | payload hD hb _ =>
        simp only [coversOf] at hs; rw [hD] at hs
        exact h _ _ _ _ _ (.here hD (by rw [hb]; nofun)) hD s hs
    | alias hD hb _ ih => exact .alias hD hb (ih fun pre d as rest D' hx => h _ _ _ _ _ (.alias hD hb hx))

/-- **The permission of an element** (TS-005, TS-036): the pointer at the index `k` of an array of length `n` has it exactly when `k < n`. So `[0]*f32` gives none, the index `n` of `[n]*f32` has none, and the index `n - 1` has it if there is one. -/
theorem element_permission {n k : Nat} {m : Mode} {t : Ty} : Residual Γ (.array (.val .usize (.int ((n : Nat) : Int))) (.ptr m t)) [k] ↔ k < n := by
  constructor
  · intro h
    generalize hc : Ty.array (.val .usize (.int ((n : Nat) : Int))) (.ptr m t) = c at h
    cases h with
    | part _ hx _ => cases hx with
      | element hk => cases hc; exact hk
      | field | payload => cases hc
    | alias => cases hc
  · exact fun hk => .part (fun _ hs => nomatch hs) (.element hk) .here

/-- A formal length permits nothing on any index: the definition does not guarantee it (TS-005, TS-036). -/
theorem formal_permission {j k : Nat} {t : Ty} {p : List Nat} : ¬ Residual Γ (.array (.param j) t) (k :: p) := fun h => by
  cases h with | part _ hx _ => cases hx

/-! ## The instances -/

/-- **The permission is resolved at the definition** (TS-036: "resolve the class once"): where the path leads to a pointer of the declaration's own syntax, an instance has the permission exactly when the definition has it, whatever the arguments are. -/
theorem residual_instance {t : Ty} {p : List Nat} (h : Leads Γ t p) (σ : Args) : Residual Γ (t.subst σ) p ↔ Residual Γ t p := by
  induction h with
  | here => exact ⟨fun _ => .here, fun _ => .here⟩
  | @part t u i p hc hl ih =>
    constructor
    · intro h
      generalize hs : t.subst σ = s at h
      cases h with
      | part hn hc' hr =>
        subst hs
        rw [coversOf_subst hc] at hn
        exact .part hn hc (ih.1 ((hc.subst σ).det hc' ▸ hr))
      | alias hD hb _ => exact absurd (hs ▸ hc.subst σ) (alias_no_component hD hb)
    · intro h
      cases h with
      | part hn hc' hr => exact .part (by rw [coversOf_subst hc]; exact hn) (hc.subst σ) (ih.2 (hc.det hc' ▸ hr))
      | alias hD hb _ => exact absurd hc (alias_no_component hD hb)
  | @alias d as D t p hD hb hl ih =>
    rw [Ty.subst_subst] at ih
    have key : ∀ as', (Residual Γ (.app d as') p ↔ Residual Γ (t.subst as') p) := fun as' => by
      refine ⟨fun h => ?_, .alias hD hb⟩
      cases h with
      | part _ hc _ => exact absurd hc (alias_no_component hD hb)
      | alias hD' hb' h => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact h
    exact (key (as.subst σ)).trans (ih.trans (key as).symm)

/-! ## The independent ends and the class (TS-037; S3 B3.5.1) -/

/-- A declaration on the path designates a part that contains the pointer as independently endable (TS-037; S3 B3.5.1). It finds the value to end for the class of a stored pointer; it does not tell that the path itself is designated, which is `EndsAt`. -/
inductive Endable (Γ : TypeCtx) : Ty → List Nat → Prop where
  | here {d : Nat} {as : Args} {D : Decl} {e : PartEnd} {p : List Nat} : Γ.decls[d]? = some D → e ∈ D.endable → e.path <+: p → Endable Γ (.app d as) p
  | part {t u : Ty} {i : Nat} {p : List Nat} : Component Γ t i u → Endable Γ u p → Endable Γ t (i :: p)
  | alias {d : Nat} {as : Args} {D : Decl} {t : Ty} {p : List Nat} : Γ.decls[d]? = some D → D.body = .alias t → Endable Γ (t.subst as) p → Endable Γ (.app d as) p

/-- **A crossed declaration designates exactly the part at the path `p` as independently endable** (TS-037: "prove that the published enclosing contract designates p as independently endable"). A part of a designated part is not designated by it. -/
def EndsAt (Γ : TypeCtx) (t : Ty) (p : List Nat) : Prop := ∃ pre d as rest D, Crosses Γ t p pre d as rest ∧ Γ.decls[d]? = some D ∧ ∃ e ∈ D.endable, e.path = rest

/-- The value that the class of a pointer ends is the part that contains it and that a declaration on the path designates exactly. -/
theorem endable_iff {t : Ty} {p : List Nat} (hs : ∀ (d : Nat) (D : Decl) (u : Ty), Γ.decls[d]? = some D → D.body = .alias u → D.endable = []) : Endable Γ t p ↔ ∃ q, q <+: p ∧ EndsAt Γ t q := by
  constructor
  · intro h
    induction h with
    | @here d as D e p hD he hp =>
      refine ⟨e.path, hp, [], d, as, e.path, D, .here hD fun u hb => ?_, hD, e, he, rfl⟩
      rw [hs d D u hD hb] at he; cases he
    | part hc _ ih =>
      obtain ⟨q, hq, pre, d, as, rest, D, hx, hD, he⟩ := ih
      exact ⟨_ :: q, List.cons_prefix_cons.2 ⟨rfl, hq⟩, _, d, as, rest, D, .part hc hx, hD, he⟩
    | alias hD hb _ ih =>
      obtain ⟨q, hq, pre, d, as, rest, D', hx, hD', he⟩ := ih
      exact ⟨q, hq, pre, d, as, rest, D', .alias hD hb hx, hD', he⟩
  · rintro ⟨q, hq, pre, d, as, rest, D, hx, hD, e, he, rfl⟩
    clear hs
    generalize hr : e.path = rest at hx
    induction hx generalizing p with
    | here => subst hr; exact .here hD he hq
    | part hc _ ih => obtain ⟨z, rfl⟩ := hq; exact .part hc (ih ⟨z, rfl⟩ hD hr)
    | alias hD' hb _ ih => exact .alias hD' hb (ih hq hD hr)

open Classical in
/-- **The end class of a stored ordinary pointer** (TS-037; S3 B3.5.1): the passive residual if the contracts permit it; otherwise an independent value that they declare; otherwise none. The class reads the declarations only, and no failure of a request chooses another one. -/
noncomputable def endClass (Γ : TypeCtx) (t : Ty) (p : List Nat) : EndClass := if Residual Γ t p then .storedAlias else if Endable Γ t p then .independent else .structural

theorem endClass_residual {t : Ty} {p : List Nat} (h : Residual Γ t p) : endClass Γ t p = .storedAlias := by unfold endClass; rw [ite_eq_left h]
theorem endClass_independent {t : Ty} {p : List Nat} (h : ¬ Residual Γ t p) (h' : Endable Γ t p) : endClass Γ t p = .independent := by unfold endClass; rw [ite_eq_right h, ite_eq_left h']
theorem endClass_structural {t : Ty} {p : List Nat} (h : ¬ Residual Γ t p) (h' : ¬ Endable Γ t p) : endClass Γ t p = .structural := by unfold endClass; rw [ite_eq_right h, ite_eq_right h']

/-- **The class of the passive residual, at every instance** (TS-036, `Tagged[B]`): where the definition resolves the class to the passive residual, each instance has it, and where no contract of the definition permits the residual, no instance does. -/
theorem endClass_instance {t : Ty} {p : List Nat} (h : Leads Γ t p) (σ : Args) : endClass Γ (t.subst σ) p = .storedAlias ↔ endClass Γ t p = .storedAlias := by
  have key : ∀ u, endClass Γ u p = .storedAlias ↔ Residual Γ u p := fun u => by
    unfold endClass; split
    · rename_i hr; exact ⟨fun _ => hr, fun _ => rfl⟩
    · rename_i hr; split <;> exact ⟨nofun, fun h => absurd h hr⟩
  rw [key, key]; exact residual_instance h σ

/-- The value to end for the class of a pointer is found at the definition too: where the path leads to a pointer of the declaration's own syntax, no argument adds a designation. -/
theorem endable_instance {t : Ty} {p : List Nat} (h : Leads Γ t p) (σ : Args) : Endable Γ (t.subst σ) p ↔ Endable Γ t p := by
  induction h with
  | here => exact ⟨fun h => (by simp only [Ty.subst] at h; cases h), fun h => (by cases h)⟩
  | @part t u i p hc hl ih =>
    constructor
    · intro h
      generalize hs : t.subst σ = s at h
      cases h with
      | @here d as D e _ hD he hp =>
        cases hc with
        | element => simp only [Ty.subst] at hs; cases hs
        | field _ _ _ | payload _ _ _ => simp only [Ty.subst] at hs; cases hs; exact .here hD he hp
      | part hc' h => subst hs; exact .part hc (ih.1 ((hc.subst σ).det hc' ▸ h))
      | alias hD hb _ => exact absurd (hs ▸ hc.subst σ) (alias_no_component hD hb)
    · intro h
      cases h with
      | here hD he hp => simp only [Ty.subst]; exact .here hD he hp
      | part hc' h => exact .part (hc.subst σ) (ih.2 (hc.det hc' ▸ h))
      | alias hD hb _ => exact absurd hc (alias_no_component hD hb)
  | @alias d as D t p hD hb hl ih =>
    rw [Ty.subst_subst] at ih
    have key : ∀ as', (Endable Γ (.app d as') p ↔ (∃ e ∈ D.endable, e.path <+: p) ∨ Endable Γ (t.subst as') p) := fun as' => by
      constructor
      · intro h
        cases h with
        | here hD' he hp => rw [hD] at hD'; cases hD'; exact .inl ⟨_, he, hp⟩
        | part hc _ => exact absurd hc (alias_no_component hD hb)
        | alias hD' hb' h => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact .inr h
      · rintro (⟨e, he, hp⟩ | h)
        · exact .here hD he hp
        · exact .alias hD hb h
    exact (key (as.subst σ)).trans ((or_congr Iff.rfl ih).trans (key as).symm)

/-- **One class for every instance, whichever it is** (TS-036: "resolve the class once"; S3 B3.5.1): where the path leads to a pointer of the declaration's own syntax, each instance has the class of the definition. -/
theorem endClass_same {t : Ty} {p : List Nat} (h : Leads Γ t p) (σ : Args) : endClass Γ (t.subst σ) p = endClass Γ t p := by
  unfold endClass
  rw [propext (residual_instance h σ), propext (endable_instance h σ)]

/-- **The class that the designation computes is the published one** (TS-037; S3 B3.5.1), for a stored ordinary authority whose holder is the pointer at the path `p` of a value of the type `t`, if the two entries that the designation reads are those of the published contracts. -/
theorem classOf_published {Δ : Decls} {P : Skel} {y : SAuth} {o h : Ref} {t : Ty} {p : List Nat} (ho : y.org = some o) (hh : y.hold = some h) (hr : Δ.residual h = true ↔ Residual Γ t p) (hv : (Δ.over P h).isEmpty = false ↔ Endable Γ t p) :
    Δ.classOf P y = endClass Γ t p := by
  unfold Decls.classOf
  rw [ho, hh]
  by_cases h₁ : Residual Γ t p
  · rw [endClass_residual h₁]; simp [hr.2 h₁]
  · have : Δ.residual h = false := Bool.eq_false_iff.2 fun h => h₁ (hr.1 h)
    by_cases h₂ : Endable Γ t p
    · rw [endClass_independent h₁ h₂]; simp [this, hv.2 h₂]
    · rw [endClass_structural h₁ h₂]
      have he : (Δ.over P h).isEmpty = true := Bool.not_eq_false _ ▸ fun h => h₂ (hv.1 h)
      simp [this, he]

end Ern.TypeSystem
