/-!
# B6 — resolution of the captures of a construction site (B6.2.1–B6.2.3, B6.3.1, B6.3.2)

Level 1 of block B6 of the control flow design text (callable values and captures). This module
imports nothing: no kernel step, no precondition, no judgment of block B3 and no executor is in
its dependency closure.

* `BInst`: a binding instance, a declaration and an activation of it (B6.2.1, [H]).
* `Init`: the five initializers of B6.3.2 (admissible copy, direct move, `&x`, `&mut x`, nested
  production).
* `Occ`, `Body`: the occurrences of outer binding instances referenced by a body, read or written,
  and the opaque expressions of the body, which no construction evaluates (B6.2.3).
* `Site`: the written initializers of a construction site in writing order, and the outer binding
  instances in scope in a deterministic structural order.
* `resolve`: the schema of the environment: the written initializers in writing order, then one
  observation per referenced instance that no initializer names, in the structural order of the
  site (B6.2.2 [P]). The structural order is a representative chosen by the formalization and
  transported with the renaming (`resolve_rename`); it fixes no rule of the language.
* `resolvedOK`, `writeOK`, `recvFits`, `formOK`: the formation checks of B6.2.2: every referenced
  outer instance is resolved (B6-T02), a body does not write through an observation capture, and a
  writing body needs a receiver that can modify.

Not represented: the resolution of names itself (the occurrences are given resolved), parameters,
locals, code designations and implicit requirements (B6.2.1 distinguishes them; they are not
outer binding instances here), projections and the minimisation of footprints (B6.2.3 [P]), any
notation (B6.2.4), the types of Spec 4.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

/-- A binding instance (B6.2.1, [H]): a declaration and an activation of it. Two activations of
the same declaration are distinct instances. -/
structure BInst where
  decl : Nat
  act : Nat
deriving DecidableEq, Repr

/-- The five initializers of B6.3.2: an admissible copy, a direct move, an observation access
`&x`, a modification access `&mut x`, a nested production (its own plan, named here by an
index). -/
inductive Init where
  | copy (b : BInst)
  | move (b : BInst)
  | obs (b : BInst)
  | mut (b : BInst)
  | nested (p : Nat)
deriving DecidableEq, Repr

/-- The binding instance an initializer names (B6.3.2); a nested production names none. -/
def Init.src : Init → Option BInst
  | .copy b => some b
  | .move b => some b
  | .obs b => some b
  | .mut b => some b
  | .nested _ => none

/-- An occurrence in a body of a reference to an outer binding instance, a read or a write
(B6.2.1, B6.2.2). -/
structure Occ where
  b : BInst
  write : Bool
deriving DecidableEq, Repr

/-- A body (B6.2.3): the occurrences of outer instances, with duplicates and in any order, and
its expressions, opaque (an index each), which construction never evaluates. -/
structure Body where
  occs : List Occ
  exprs : List Nat
deriving DecidableEq, Repr

/-- A construction site (B6.2.2): its written initializers in writing order, and the outer
binding instances in scope in the deterministic structural order of the formalization (a
representative, B6.2.2 [P]). -/
structure Site where
  written : List Init
  scope : List BInst
deriving DecidableEq, Repr

/-- The instance `b` is referenced by one of the occurrences (B6.2.1). -/
def referenced (occs : List Occ) (b : BInst) : Bool := occs.any (·.b == b)

/-- The instance `b` is named by a written initializer of the site (B6.2.2). -/
def writtenSrc (s : Site) (b : BInst) : Bool := s.written.any (·.src == some b)

/-- The implicit observations of a site (B6.2.2): the instances in scope, in structural order,
that are referenced and named by no written initializer. -/
def implicitObs (s : Site) (occs : List Occ) : List BInst :=
  s.scope.filter fun b => referenced occs b && !writtenSrc s b

/-- **The schema of the environment** (B6.2.2, B6.3.1, B6.3.2): the written initializers in
writing order, then one observation per implicit instance in structural order (B6.2.2 [P]). -/
def resolve (s : Site) (occs : List Occ) : List Init :=
  s.written ++ (implicitObs s occs).map Init.obs

/-- **Resolution depends on the occurrences only through the set of referenced instances**
(B6.2.2, B6.2.3): two occurrence lists that reference the same instances give the same schema,
whatever their order, their multiplicity and their read or write flags. -/
theorem resolve_congr (s : Site) {o₁ o₂ : List Occ}
    (h : ∀ b, referenced o₁ b = referenced o₂ b) : resolve s o₁ = resolve s o₂ := by
  unfold resolve implicitObs
  congr 2
  exact List.filter_congr fun b _ => by rw [h b]

theorem referenced_append (o₁ o₂ : List Occ) (b : BInst) :
    referenced (o₁ ++ o₂) b = (referenced o₁ b || referenced o₂ b) := by
  simp [referenced, List.any_append]

/-- **Order of the occurrences** (B6.2.2): exchanging two blocks of occurrences gives the same
schema. -/
theorem resolve_swap (s : Site) (o₁ o₂ : List Occ) :
    resolve s (o₁ ++ o₂) = resolve s (o₂ ++ o₁) :=
  resolve_congr s fun b => by rw [referenced_append, referenced_append, Bool.or_comm]

/-- **Permutation of the occurrences** (B6.2.2). -/
theorem resolve_perm (s : Site) {o₁ o₂ : List Occ} (h : o₁.Perm o₂) :
    resolve s o₁ = resolve s o₂ :=
  resolve_congr s fun b => by
    unfold referenced
    exact List.Perm.any_eq h

/-- **Duplicated occurrences** (B6.2.2): repeating an occurrence, or replacing it by an occurrence
of the same instance with another flag, gives the same schema. -/
theorem resolve_dup (s : Site) (x y : Occ) (o : List Occ) (hxy : x.b = y.b) :
    resolve s (x :: y :: o) = resolve s (x :: o) :=
  resolve_congr s fun b => by
    simp only [referenced, List.any_cons]
    rw [hxy]; cases (y.b == b) <;> simp

/-- **Construction does not evaluate the body** (B6.2.3): the schema of a site with a body is a
function of the referenced instances only; the expressions of the body do not occur in it. -/
theorem resolve_body (s : Site) (b₁ b₂ : Body)
    (h : ∀ b, referenced b₁.occs b = referenced b₂.occs b) :
    resolve s b₁.occs = resolve s b₂.occs := resolve_congr s h

/-! ## Renaming (B6.2.1; P26 as reused by B3) -/

/-- Renaming of binding instances. -/
def Init.rename (σ : BInst → BInst) : Init → Init
  | .copy b => .copy (σ b)
  | .move b => .move (σ b)
  | .obs b => .obs (σ b)
  | .mut b => .mut (σ b)
  | .nested p => .nested p

/-- Renaming of a site. -/
def Site.rename (σ : BInst → BInst) (s : Site) : Site :=
  ⟨s.written.map (Init.rename σ), s.scope.map σ⟩

/-- Renaming of occurrences. -/
def Occ.rename (σ : BInst → BInst) (o : Occ) : Occ := ⟨σ o.b, o.write⟩

theorem src_rename (σ : BInst → BInst) (i : Init) : (i.rename σ).src = i.src.map σ := by
  cases i <;> rfl

theorem beq_rename {σ : BInst → BInst} (hσ : ∀ a b, σ a = σ b → a = b) (a b : BInst) :
    (σ a == σ b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨hσ _ _, congrArg σ⟩

theorem referenced_rename {σ : BInst → BInst} (hσ : ∀ a b, σ a = σ b → a = b) (o : List Occ)
    (b : BInst) : referenced (o.map (Occ.rename σ)) (σ b) = referenced o b := by
  simp only [referenced, List.any_map]
  congr 1
  funext x
  exact beq_rename hσ x.b b

theorem writtenSrc_rename {σ : BInst → BInst} (hσ : ∀ a b, σ a = σ b → a = b) (s : Site)
    (b : BInst) : writtenSrc (s.rename σ) (σ b) = writtenSrc s b := by
  simp only [writtenSrc, Site.rename, List.any_map]
  congr 1
  funext i
  simp only [Function.comp, src_rename]
  cases i.src with
  | none => rfl
  | some a =>
    show (some (σ a) == some (σ b)) = (some a == some b)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq, Option.some.injEq]
    exact ⟨hσ _ _, congrArg σ⟩

theorem implicitObs_rename {σ : BInst → BInst} (hσ : ∀ a b, σ a = σ b → a = b) (s : Site)
    (o : List Occ) : implicitObs (s.rename σ) (o.map (Occ.rename σ)) = (implicitObs s o).map σ := by
  unfold implicitObs
  show (s.scope.map σ).filter _ = _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b _
  simp only [Function.comp_apply]
  rw [referenced_rename hσ, writtenSrc_rename hσ]

/-- **Resolution commutes with an injective renaming of the binding instances** (B6.2.1; P26):
the structural order is transported with the renaming, so no raw identifier is sorted. -/
theorem resolve_rename {σ : BInst → BInst} (hσ : ∀ a b, σ a = σ b → a = b) (s : Site)
    (o : List Occ) :
    resolve (s.rename σ) (o.map (Occ.rename σ)) = (resolve s o).map (Init.rename σ) := by
  simp only [resolve, List.map_append, List.map_map, implicitObs_rename hσ]
  rfl

/-! ## Formation (B6.2.2) -/

/-- The mode of receiver of an invocation (B6.6.1). -/
inductive RecvMode where
  | observe
  | modify
  | moveValue
deriving DecidableEq, Repr

/-- Every referenced instance is in scope or named by a written initializer (B6.2.1; B6-T02: an
outer binding used with neither capture nor parameter is refused). -/
def resolvedOK (s : Site) (occs : List Occ) : Bool :=
  occs.all fun o => s.scope.contains o.b || writtenSrc s o.b

/-- The schema gives the instance `b` an observation capture: an explicit `&x` or an implicit
observation (B6.2.2). -/
def obsCapture (schema : List Init) (b : BInst) : Bool :=
  schema.contains (.obs b) && !(schema.contains (.mut b) || schema.contains (.move b) ||
    schema.contains (.copy b))

/-- **A body does not write through an observation capture** (B6.2.2): no modification is
inferred from a write in the body; a write of an instance whose only capture is an observation is
refused. -/
def writeOK (schema : List Init) (occs : List Occ) : Bool :=
  occs.all fun o => !o.write || !obsCapture schema o.b

/-- **A writing body needs a receiver that can modify** (B6.2.2, B6.6.1, B6.6.3): under an
`Observe` receiver no write of the body is admitted. -/
def recvFits (r : RecvMode) (occs : List Occ) : Bool :=
  r != .observe || occs.all (!·.write)

/-- **Formation of a construction site and of an invocation of its value** (B6.2.2): resolution
succeeds, no write goes through an observation capture, and the receiver mode admits the writes.
Not represented: the rights on the chain of holders, which the kernel checks at each exercise
(B6.6.3). -/
def formOK (s : Site) (b : Body) (r : RecvMode) : Bool :=
  resolvedOK s b.occs && writeOK (resolve s b.occs) b.occs && recvFits r b.occs

end Ern.ControlFlow.B6
