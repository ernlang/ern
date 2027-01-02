import Ern.ControlFlow.State
import Ern.TypeSystem.Domains

/-!
# Types, declarations and identity (TS-002, TS-005, TS-006)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-002, TS-004 (type parameters), TS-005 and TS-006.

* `Ty`, `Args`, `Const`: type occurrences, with the parameters of the declaration in which they stand;
* `Decl`, `Body`: a resolved declaration. Its position in the list is its identity (TS-002), and no name is compared;
* `Inv`, `PartEnd`, `Decl.covers`: the contract of a declaration, each invariant with its property and its scope (TS-036, TS-037). What it covers is computed from them;
* `Resolves`: the resolved type of an occurrence: arity, kinds and constant domains are checked, and transparent synonyms are expanded everywhere. An occurrence without resolved type is not formed;
* `Same`: two occurrences have one resolved type. It is an equivalence on the formed occurrences (`same_refl`, `Same.symm`, `Same.trans`), decided on the resolved types (`same_iff`), and invariant by the expansion of a synonym at any position (`expands_resolves`);
* `cycle_unformed`: synonyms that lead only to one another determine no type.

`resolve` computes a resolved type. Running out of fuel is no answer, and each answer is that of the relation (`resolve_sound`, `resolve_complete`).
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access

/-! ## Type occurrences -/

/-- A constant argument (TS-002): a typed value, or a constant parameter of the declaration. Specification 5 computes the value. -/
inductive Const where
  | val (p : Prim) (v : Scalar)
  | param (i : Nat)
deriving DecidableEq, Repr

mutual
/-- A type occurrence (TS-002 to TS-006): a scalar, a type parameter (TS-004), an array, a sequence `[]T`, a pointer with its mode, or the application of a declaration to its ordered arguments. -/
inductive Ty where
  | prim (p : Prim)
  | param (i : Nat)
  | array (n : Const) (t : Ty)
  | seq (t : Ty)
  | ptr (m : Mode) (t : Ty)
  | app (d : Nat) (as : Args)
deriving DecidableEq, Repr
/-- The ordered arguments of an application, each one with its kind. -/
inductive Args where
  | nil
  | ty (t : Ty) (as : Args)
  | const (c : Const) (as : Args)
deriving DecidableEq, Repr
end

/-- The type argument at a position, and the constant one. -/
def Args.tyAt : Args → Nat → Option Ty
  | .nil, _ => none
  | .ty t _, 0 => some t
  | .const _ _, 0 => none
  | .ty _ as, n + 1 | .const _ as, n + 1 => as.tyAt n
def Args.constAt : Args → Nat → Option Const
  | .nil, _ => none
  | .const c _, 0 => some c
  | .ty _ _, 0 => none
  | .ty _ as, n + 1 | .const _ as, n + 1 => as.constAt n

/-- The substitution of the arguments for the parameters. The formation of a declaration excludes a parameter that is not one of its own (`Decl.Closed`); the value given to one here is arbitrary. -/
def Const.subst : Const → Args → Const
  | .val p v, _ => .val p v
  | .param i, σ => (σ.constAt i).getD (.val .void (.int 0))
mutual
def Ty.subst : Ty → Args → Ty
  | .prim p, _ => .prim p
  | .param i, σ => (σ.tyAt i).getD (.prim .never)
  | .array n t, σ => .array (n.subst σ) (t.subst σ)
  | .seq t, σ => .seq (t.subst σ)
  | .ptr m t, σ => .ptr m (t.subst σ)
  | .app d as, σ => .app d (as.subst σ)
def Args.subst : Args → Args → Args
  | .nil, _ => .nil
  | .ty t as, σ => .ty (t.subst σ) (as.subst σ)
  | .const c as, σ => .const (c.subst σ) (as.subst σ)
end

theorem Args.tyAt_subst {σ : Args} : ∀ (as : Args) (i : Nat), (as.subst σ).tyAt i = (as.tyAt i).map (·.subst σ)
  | .nil, _ | .ty _ _, 0 | .const _ _, 0 => by simp [Args.subst, Args.tyAt]
  | .ty _ as, n + 1 | .const _ as, n + 1 => by simpa [Args.subst, Args.tyAt] using Args.tyAt_subst as n
theorem Args.constAt_subst {σ : Args} : ∀ (as : Args) (i : Nat), (as.subst σ).constAt i = (as.constAt i).map (·.subst σ)
  | .nil, _ | .ty _ _, 0 | .const _ _, 0 => by simp [Args.subst, Args.constAt]
  | .ty _ as, n + 1 | .const _ as, n + 1 => by simpa [Args.subst, Args.constAt] using Args.constAt_subst as n

/-- A substitution after another one is one substitution. -/
theorem Const.subst_subst {σ τ : Args} : ∀ c : Const, (c.subst σ).subst τ = c.subst (σ.subst τ)
  | .val _ _ => rfl
  | .param i => by simp only [Const.subst, Args.constAt_subst]; cases σ.constAt i <;> rfl
mutual
theorem Ty.subst_subst {σ τ : Args} : ∀ t : Ty, (t.subst σ).subst τ = t.subst (σ.subst τ)
  | .prim _ => by simp [Ty.subst]
  | .param i => by simp only [Ty.subst, Args.tyAt_subst]; cases σ.tyAt i <;> simp [Ty.subst]
  | .array n t => by simp [Ty.subst, Const.subst_subst, Ty.subst_subst t]
  | .seq t => by simp [Ty.subst, Ty.subst_subst t]
  | .ptr m t => by simp [Ty.subst, Ty.subst_subst t]
  | .app d as => by simp [Ty.subst, Args.subst_subst as]
theorem Args.subst_subst {σ τ : Args} : ∀ as : Args, (as.subst σ).subst τ = as.subst (σ.subst τ)
  | .nil => by simp [Args.subst]
  | .ty t as => by simp [Args.subst, Ty.subst_subst t, Args.subst_subst as]
  | .const c as => by simp [Args.subst, Const.subst_subst, Args.subst_subst as]
end

/-! ## Declarations -/

/-- The kind of a parameter (TS-002, TS-004): `type`, or a constant of a scalar type. -/
inductive Kind where
  | type
  | const (p : Prim)
deriving DecidableEq, Repr

/-- The discipline of an in-place `SharedMutable` leaf (S2 C35). -/
inductive Sharing where
  | atomic
  | synchronized
  | confined
deriving DecidableEq, Repr

/-- What a declaration defines (TS-002, TS-006): a transparent synonym, a structure or an enumeration, with their ordered components and the names of these; or one of the two constructors with a contract of their own that this block needs for its cases: the owner of a separate storage (`Box`), and a
shared cell (`Cell`, `Atomic`). -/
inductive Body where
  | alias (t : Ty)
  | struct (fields : List (String × Ty))
  | enum (alts : List (String × List Ty))
  | box (t : Ty)
  | cell (k : Sharing) (t : Ty)
deriving DecidableEq, Repr

/-- A step of a designated path (TS-036): a component in place, or the traversal of a pointer. -/
inductive PathStep where
  | part (i : Nat)
  | deref
deriving DecidableEq, Repr

/-- What a protocol or a declared invariant covers (TS-036): designated paths, the whole value, or an unknown part. -/
inductive Scope where
  | paths (ps : List (List PathStep))
  | whole
  | unknown
deriving DecidableEq, Repr

/-- What the own contract of a declaration permits, beside its components (TS-017, TS-019, TS-020): its private restrictions, its protocol and its provider included. -/
structure Permits where
  copy : Bool := true
  ends : Bool := true
  transfer : Bool := true
  share : Bool := true
deriving DecidableEq, Repr

/-- Where the parts of a value are: `at_ p l` tells that the part at the component path `p` is the place `l`. -/
abbrev Spots := List Nat → Nat → Prop

/-- **A declared invariant** (TS-036): its property, on the places of the parts of the value and on the state, together with what it covers. That the property depends on this scope only is a proof obligation (`Inv.Justified`), and the scope alone is no evidence of it. -/
structure Inv where
  scope : Scope
  holds : Spots → Ern.ControlFlow.Shared → Prop

/-- A part that a declaration designates as independently endable (TS-037), with the ranks of its own invariants that stop being required with this end. By default, none does. -/
structure PartEnd where
  path : List Nat
  ceases : List Nat := []
deriving DecidableEq, Repr

/-- A resolved declaration (TS-002): the ordered kinds of its parameters and its body, then its contract, which has no other source: whether it is a producer of duty, in which case its first position is the phase leaf of its protocol (TS-030, TS-031); what it permits; what its protocol covers, its declared
invariants (TS-036) and the parts that it declares independently endable (TS-037). -/
structure Decl where
  kinds : List Kind := []
  body : Body
  duty : Bool := false
  permits : Permits := {}
  proto : Option Scope := none
  invs : List Inv := []
  endable : List PartEnd := []

/-- What the protocol of a declaration covers. A producer of duty that does not say it has an unknown coverage (TS-036: "Unknown coverage is insufficient for permission"). -/
def Decl.protocol (D : Decl) : Option Scope := match D.proto with
  | some s => some s
  | none => if D.duty then some .unknown else none

/-- What the protocol and the invariants of a declaration cover (TS-036), read on the declaration itself. -/
def Decl.covers (D : Decl) : List Scope := D.protocol.toList ++ D.invs.map (·.scope)

/-- What the formation of a type reads: the declarations, the target, and the parameters of the declaration in which the occurrence stands. -/
structure TypeCtx where
  decls : List Decl
  target : Target
  kinds : List Kind := []

variable {Γ : TypeCtx}

/-- The constant is admissible at the scalar type `p` (TS-002, "constant domains"). -/
def Const.Ok (Γ : TypeCtx) (p : Prim) : Const → Prop
  | .val q v => q = p ∧ p.Dom Γ.target v
  | .param i => Γ.kinds[i]? = some (.const p)

/-- The arguments have the arity and the kinds of the parameters (TS-002). -/
def Args.Fit (Γ : TypeCtx) : List Kind → Args → Prop
  | [], .nil => True
  | .type :: ks, .ty _ as => as.Fit Γ ks
  | .const p :: ks, .const c as => c.Ok Γ p ∧ as.Fit Γ ks
  | _, _ => False

/-! ## Resolution -/

mutual
/-- **`r` is the resolved type of the occurrence `t`** (TS-002, TS-005): each constructor resolves its components, a nominal application keeps its declaration, and a synonym is its body under its arguments. A length is an admissible constant of `usize`. -/
inductive Resolves (Γ : TypeCtx) : Ty → Ty → Prop where
  | prim (p : Prim) : Resolves Γ (.prim p) (.prim p)
  | param {i : Nat} : Γ.kinds[i]? = some .type → Resolves Γ (.param i) (.param i)
  | array {n : Const} {t r : Ty} : n.Ok Γ .usize → Resolves Γ t r → Resolves Γ (.array n t) (.array n r)
  | seq {t r : Ty} : Resolves Γ t r → Resolves Γ (.seq t) (.seq r)
  | ptr {m : Mode} {t r : Ty} : Resolves Γ t r → Resolves Γ (.ptr m t) (.ptr m r)
  | nominal {d : Nat} {as bs : Args} {D : Decl} : Γ.decls[d]? = some D → (∀ t, D.body ≠ .alias t) → as.Fit Γ D.kinds → ResolvesArgs Γ as bs → Resolves Γ (.app d as) (.app d bs)
  | alias {d : Nat} {as bs : Args} {D : Decl} {t r : Ty} : Γ.decls[d]? = some D → D.body = .alias t → as.Fit Γ D.kinds → ResolvesArgs Γ as bs → Resolves Γ (t.subst as) r → Resolves Γ (.app d as) r
/-- The resolved arguments, position by position. -/
inductive ResolvesArgs (Γ : TypeCtx) : Args → Args → Prop where
  | nil : ResolvesArgs Γ .nil .nil
  | ty {t r : Ty} {as bs : Args} : Resolves Γ t r → ResolvesArgs Γ as bs → ResolvesArgs Γ (.ty t as) (.ty r bs)
  | const {c : Const} {as bs : Args} : ResolvesArgs Γ as bs → ResolvesArgs Γ (.const c as) (.const c bs)
end

/-- The occurrence is formed (TS-002). -/
def Formed (Γ : TypeCtx) (t : Ty) : Prop := ∃ r, Resolves Γ t r

mutual
/-- An occurrence has one resolved type. -/
theorem Resolves.det : ∀ {t r r' : Ty}, Resolves Γ t r → Resolves Γ t r' → r = r'
  | _, _, _, .prim _, .prim _ => rfl
  | _, _, _, .param _, .param _ => rfl
  | _, _, _, .array _ h, .array _ h' => by rw [h.det h']
  | _, _, _, .seq h, .seq h' => by rw [h.det h']
  | _, _, _, .ptr h, .ptr h' => by rw [h.det h']
  | _, _, _, .nominal _ _ _ h, .nominal _ _ _ h' => by rw [h.det h']
  | _, _, _, .nominal hD hn _ _, .alias hD' hb _ _ _ => by rw [hD] at hD'; cases hD'; exact absurd hb (hn _)
  | _, _, _, .alias hD hb _ _ _, .nominal hD' hn _ _ => by rw [hD] at hD'; cases hD'; exact absurd hb (hn _)
  | _, _, _, .alias hD hb _ _ h, .alias hD' hb' _ _ h' => by rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact h.det h'
theorem ResolvesArgs.det : ∀ {as bs bs' : Args}, ResolvesArgs Γ as bs → ResolvesArgs Γ as bs' → bs = bs'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .ty h hs, .ty h' hs' => by rw [h.det h', hs.det hs']
  | _, _, _, .const hs, .const hs' => by rw [hs.det hs']
end

/-- The resolved arguments have the kinds of the written ones. -/
theorem ResolvesArgs.fit : ∀ {ks : List Kind} {as bs : Args}, ResolvesArgs Γ as bs → as.Fit Γ ks → bs.Fit Γ ks
  | [], _, _, .nil, _ => trivial
  | .type :: _, _, _, .ty _ hs, h => hs.fit (ks := _) h
  | .const _ :: _, _, _, .const hs, h => ⟨h.1, hs.fit h.2⟩
  | [], _, _, .ty _ _, h | [], _, _, .const _, h | .type :: _, _, _, .nil, h | .type :: _, _, _, .const _, h | .const _ :: _, _, _, .nil, h | .const _ :: _, _, _, .ty _ _, h => by simp [Args.Fit] at h

mutual
/-- A resolved type is its own resolved type: no synonym is left in it. -/
theorem Resolves.idem : ∀ {t r : Ty}, Resolves Γ t r → Resolves Γ r r
  | _, _, .prim p => .prim p
  | _, _, .param h => .param h
  | _, _, .array hn h => .array hn h.idem
  | _, _, .seq h => .seq h.idem
  | _, _, .ptr h => .ptr h.idem
  | _, _, .nominal hD hb hf h => .nominal hD hb (h.fit hf) h.idem
  | _, _, .alias _ _ _ _ h => h.idem
theorem ResolvesArgs.idem : ∀ {as bs : Args}, ResolvesArgs Γ as bs → ResolvesArgs Γ bs bs
  | _, _, .nil => .nil
  | _, _, .ty h hs => .ty h.idem hs.idem
  | _, _, .const hs => .const hs.idem
end

/-! ## Identity (TS-002) -/

/-- **Two occurrences denote the same type**: they have one resolved type. -/
def Same (Γ : TypeCtx) (t u : Ty) : Prop := ∃ r, Resolves Γ t r ∧ Resolves Γ u r

theorem same_refl {t : Ty} (h : Formed Γ t) : Same Γ t t := h.elim fun r h => ⟨r, h, h⟩
theorem Same.symm {t u : Ty} (h : Same Γ t u) : Same Γ u t := h.elim fun r h => ⟨r, h.2, h.1⟩
theorem Same.trans {t u v : Ty} (h : Same Γ t u) (h' : Same Γ u v) : Same Γ t v := by
  obtain ⟨r, h₁, h₂⟩ := h
  obtain ⟨r', h₃, h₄⟩ := h'
  exact ⟨r, h₁, h₂.det h₃ ▸ h₄⟩

/-- **The identity is the equality of the resolved types** (TS-002), which is decided: the constructors and their ordered arguments, with the modes, the lengths and the constant values. -/
theorem same_iff {t u r r' : Ty} (h : Resolves Γ t r) (h' : Resolves Γ u r') : Same Γ t u ↔ r = r' :=
  ⟨fun ⟨_, h₁, h₂⟩ => (h.det h₁).trans (h₂.det h'), fun e => ⟨r, h, e ▸ h'⟩⟩

/-- The identity of two formed occurrences is decidable, from their resolved types. -/
def Same.decide {t u r r' : Ty} (h : Resolves Γ t r) (h' : Resolves Γ u r') : Decidable (Same Γ t u) := decidable_of_iff _ (same_iff h h').symm

/-- **Two nominal applications are the same type exactly when they resolve to one declaration with equal resolved arguments** (TS-002). -/
theorem nominal_same {d e : Nat} {as bs as' bs' : Args} {D E : Decl} (hD : Γ.decls[d]? = some D) (hE : Γ.decls[e]? = some E) (nD : ∀ t, D.body ≠ .alias t) (nE : ∀ t, E.body ≠ .alias t) (fD : as.Fit Γ D.kinds) (fE : bs.Fit Γ E.kinds) (h : ResolvesArgs Γ as as')
    (h' : ResolvesArgs Γ bs bs') : Same Γ (.app d as) (.app e bs) ↔ d = e ∧ as' = bs' := by
  rw [same_iff (.nominal hD nD fD h) (.nominal hE nE fE h')]
  exact ⟨fun e => by cases e; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => by rw [e, e']⟩

/-- A synonym is its body under its arguments (TS-002). -/
theorem alias_same {d : Nat} {as bs : Args} {D : Decl} {t : Ty} (hD : Γ.decls[d]? = some D) (hb : D.body = .alias t) (hf : as.Fit Γ D.kinds) (ha : ResolvesArgs Γ as bs) (h : Formed Γ (t.subst as)) : Same Γ (.app d as) (t.subst as) :=
  h.elim fun r h => ⟨r, .alias hD hb hf ha h, h⟩

/-! ### The expansion of a synonym at any position -/

mutual
/-- `u` is `t` with one synonym replaced by its body, at any position. Its arguments fit, and have resolved types. -/
inductive Expands (Γ : TypeCtx) : Ty → Ty → Prop where
  | here {d : Nat} {as bs : Args} {D : Decl} {t : Ty} : Γ.decls[d]? = some D → D.body = .alias t → as.Fit Γ D.kinds → ResolvesArgs Γ as bs → Expands Γ (.app d as) (t.subst as)
  | array {n : Const} {t u : Ty} : Expands Γ t u → Expands Γ (.array n t) (.array n u)
  | seq {t u : Ty} : Expands Γ t u → Expands Γ (.seq t) (.seq u)
  | ptr {m : Mode} {t u : Ty} : Expands Γ t u → Expands Γ (.ptr m t) (.ptr m u)
  | arg {d : Nat} {as bs : Args} {D : Decl} : Γ.decls[d]? = some D → (∀ t, D.body ≠ .alias t) → ExpandsArgs Γ as bs → Expands Γ (.app d as) (.app d bs)
inductive ExpandsArgs (Γ : TypeCtx) : Args → Args → Prop where
  | here {t u : Ty} {as : Args} : Expands Γ t u → ExpandsArgs Γ (.ty t as) (.ty u as)
  | ty {t : Ty} {as bs : Args} : ExpandsArgs Γ as bs → ExpandsArgs Γ (.ty t as) (.ty t bs)
  | const {c : Const} {as bs : Args} : ExpandsArgs Γ as bs → ExpandsArgs Γ (.const c as) (.const c bs)
end

/-- The arguments keep their kinds. -/
theorem ExpandsArgs.fit : ∀ {ks : List Kind} {as bs : Args}, ExpandsArgs Γ as bs → (as.Fit Γ ks ↔ bs.Fit Γ ks)
  | [], _, _, .here _ | [], _, _, .ty _ | [], _, _, .const _ => by simp [Args.Fit]
  | .type :: ks, _, _, .here _ => by simp [Args.Fit]
  | .type :: ks, _, _, .ty h => by simp only [Args.Fit]; exact h.fit
  | .const _ :: _, _, _, .here _ | .const _ :: _, _, _, .ty _ | .type :: _, _, _, .const _ => by simp [Args.Fit]
  | .const _ :: ks, _, _, .const h => by simp only [Args.Fit]; exact and_congr Iff.rfl h.fit

mutual
/-- **The expansion of a synonym changes no resolved type** (TS-002), wherever the synonym stands. -/
theorem expands_resolves : ∀ {t u r : Ty}, Expands Γ t u → (Resolves Γ t r ↔ Resolves Γ u r)
  | _, _, _, .here hD hb hf ha => ⟨fun h => by
      cases h with
      | nominal hD' hn _ _ => rw [hD] at hD'; cases hD'; exact absurd hb (hn _)
      | alias hD' hb' _ _ h => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; exact h, .alias hD hb hf ha⟩
  | _, _, _, .array h => ⟨fun | .array hn h' => .array hn ((expands_resolves h).1 h'), fun | .array hn h' => .array hn ((expands_resolves h).2 h')⟩
  | _, _, _, .seq h => ⟨fun | .seq h' => .seq ((expands_resolves h).1 h'), fun | .seq h' => .seq ((expands_resolves h).2 h')⟩
  | _, _, _, .ptr h => ⟨fun | .ptr h' => .ptr ((expands_resolves h).1 h'), fun | .ptr h' => .ptr ((expands_resolves h).2 h')⟩
  | _, _, _, .arg hD hn h => ⟨fun h' => by
      cases h' with
      | nominal hD' hn' hf ha => rw [hD] at hD'; cases hD'; exact .nominal hD hn (h.fit.1 hf) ((expandsArgs_resolves h).1 ha)
      | alias hD' hb _ _ _ => rw [hD] at hD'; cases hD'; exact absurd hb (hn _), fun h' => by
      cases h' with
      | nominal hD' hn' hf ha => rw [hD] at hD'; cases hD'; exact .nominal hD hn (h.fit.2 hf) ((expandsArgs_resolves h).2 ha)
      | alias hD' hb _ _ _ => rw [hD] at hD'; cases hD'; exact absurd hb (hn _)⟩
theorem expandsArgs_resolves : ∀ {as bs cs : Args}, ExpandsArgs Γ as bs → (ResolvesArgs Γ as cs ↔ ResolvesArgs Γ bs cs)
  | _, _, _, .here h => ⟨fun | .ty h' hs => .ty ((expands_resolves h).1 h') hs, fun | .ty h' hs => .ty ((expands_resolves h).2 h') hs⟩
  | _, _, _, .ty h => ⟨fun | .ty h' hs => .ty h' ((expandsArgs_resolves h).1 hs), fun | .ty h' hs => .ty h' ((expandsArgs_resolves h).2 hs)⟩
  | _, _, _, .const h => ⟨fun | .const hs => .const ((expandsArgs_resolves h).1 hs), fun | .const hs => .const ((expandsArgs_resolves h).2 hs)⟩
end

/-- So the identity is invariant by this expansion. -/
theorem expands_same {t u v : Ty} (h : Expands Γ t u) : Same Γ t v ↔ Same Γ u v := ⟨fun ⟨r, h₁, h₂⟩ => ⟨r, (expands_resolves h).1 h₁, h₂⟩, fun ⟨r, h₁, h₂⟩ => ⟨r, (expands_resolves h).2 h₁, h₂⟩⟩

/-! ### Cycles of synonyms -/

theorem unformed_of_cycle {C : Nat → Prop} (hC : ∀ d, C d → ∀ D, Γ.decls[d]? = some D → ∃ e as, D.body = .alias (.app e as) ∧ C e) : ∀ {t r : Ty}, Resolves Γ t r → ∀ d as, t = .app d as → ¬ C d
  | _, _, .nominal hD hn _ _, d, as, e, h => by cases e; obtain ⟨_, _, hb, _⟩ := hC _ h _ hD; exact hn _ hb
  | _, _, .alias (as := σ) hD hb _ _ h', d, as, e, h =>
    have ⟨e', as', hb', he⟩ := hC _ (by cases e; exact h) _ hD
    unformed_of_cycle hC h' e' (as'.subst σ) (by rw [Body.alias.inj (hb.symm.trans hb')]; rfl) he

/-- **A cycle of synonyms without a constructor determines no type** (TS-002): if each declaration of `C` is a synonym of an application of a declaration of `C`, whatever its arguments are, then no application of one of them is formed. -/
theorem cycle_unformed {C : Nat → Prop} (hC : ∀ d, C d → ∀ D, Γ.decls[d]? = some D → ∃ e as, D.body = .alias (.app e as) ∧ C e) {d : Nat} (hd : C d) (as : Args) : ¬ Formed Γ (.app d as) :=
  fun ⟨_, h⟩ => unformed_of_cycle hC h d as rfl hd

/-! ## The computation of a resolved type -/

instance [DecidablePred Γ.target.f16] [DecidablePred Γ.target.f32] [DecidablePred Γ.target.f64] (p : Prim) : (c : Const) → Decidable (c.Ok Γ p)
  | .val _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .param _ => inferInstanceAs (Decidable (_ = _))

instance instDecidableFit [DecidablePred Γ.target.f16] [DecidablePred Γ.target.f32] [DecidablePred Γ.target.f64] : (ks : List Kind) → (as : Args) → Decidable (as.Fit Γ ks)
  | [], .nil => isTrue trivial
  | .type :: ks, .ty _ as => instDecidableFit ks as
  | .const _ :: ks, .const _ as => haveI := instDecidableFit ks as; inferInstanceAs (Decidable (_ ∧ _))
  | [], .ty _ _ | [], .const _ _ | .type :: _, .nil | .type :: _, .const _ _ | .const _ :: _, .nil | .const _ :: _, .ty _ _ => isFalse id

section
variable [DecidablePred Γ.target.f16] [DecidablePred Γ.target.f32] [DecidablePred Γ.target.f64]

variable (Γ) in
mutual
/-- The resolved type, computed with `n` nested steps. An absence is no verdict. -/
def resolve : Nat → Ty → Option Ty
  | 0, _ => none
  | _ + 1, .prim p => some (.prim p)
  | _ + 1, .param i => if Γ.kinds[i]? = some .type then some (.param i) else none
  | n + 1, .array c t => if c.Ok Γ .usize then (resolve n t).map (.array c) else none
  | n + 1, .seq t => (resolve n t).map .seq
  | n + 1, .ptr m t => (resolve n t).map (.ptr m)
  | n + 1, .app d as => match Γ.decls[d]? with
    | none => none
    | some D => if as.Fit Γ D.kinds then (resolveArgs n as).bind fun bs => match D.body with
        | .alias t => resolve n (t.subst as)
        | _ => some (.app d bs)
      else none
def resolveArgs : Nat → Args → Option Args
  | 0, _ => none
  | _ + 1, .nil => some .nil
  | n + 1, .ty t as => (resolve n t).bind fun r => (resolveArgs n as).map (.ty r)
  | n + 1, .const c as => (resolveArgs n as).map (.const c)
end

/-- Each answer is the resolved type. -/
theorem resolve_sound : ∀ n, (∀ t r, resolve Γ n t = some r → Resolves Γ t r) ∧ ∀ as bs, resolveArgs Γ n as = some bs → ResolvesArgs Γ as bs
  | 0 => ⟨fun _ _ h => by simp [resolve] at h, fun _ _ h => by simp [resolveArgs] at h⟩
  | n + 1 => by
    obtain ⟨h₁, h₂⟩ := resolve_sound n
    refine ⟨fun t r h => ?_, fun as bs h => ?_⟩
    · cases t with
      | prim p => simp only [resolve, Option.some.injEq] at h; exact h ▸ .prim p
      | param i => simp only [resolve] at h; split at h
                   · rename_i hi; cases h; exact .param hi
                   · cases h
      | array c t => simp only [resolve] at h; split at h
                     · rename_i hc; obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h; exact .array hc (h₁ _ _ h')
                     · cases h
      | seq t => simp only [resolve] at h; obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h; exact .seq (h₁ _ _ h')
      | ptr m t => simp only [resolve] at h; obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h; exact .ptr (h₁ _ _ h')
      | app d as =>
        simp only [resolve] at h; split at h
        · cases h
        · rename_i D hD
          split at h
          · rename_i hf
            obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.1 h
            split at h
            · rename_i t ht; exact .alias hD ht hf (h₂ _ _ hb) (h₁ _ _ h)
            · rename_i hn; cases h; exact .nominal hD hn hf (h₂ _ _ hb)
          · cases h
    · cases as with
      | nil => simp only [resolveArgs, Option.some.injEq] at h; exact h ▸ .nil
      | ty t as => simp only [resolveArgs] at h; obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨bs', h', rfl⟩ := Option.map_eq_some_iff.1 h; exact .ty (h₁ _ _ hr) (h₂ _ _ h')
      | const c as => simp only [resolveArgs] at h; obtain ⟨bs', h', rfl⟩ := Option.map_eq_some_iff.1 h; exact .const (h₂ _ _ h')

/-- More steps give the same answer. -/
theorem resolve_mono : ∀ n, (∀ t r, resolve Γ n t = some r → resolve Γ (n + 1) t = some r) ∧ ∀ as bs, resolveArgs Γ n as = some bs → resolveArgs Γ (n + 1) as = some bs
  | 0 => ⟨fun _ _ h => by simp [resolve] at h, fun _ _ h => by simp [resolveArgs] at h⟩
  | n + 1 => by
    obtain ⟨h₁, h₂⟩ := resolve_mono n
    refine ⟨fun t r h => ?_, fun as bs h => ?_⟩
    · cases t with
      | prim p => simpa only [resolve] using h
      | param i => simpa only [resolve] using h
      | array c t => simp only [resolve] at h ⊢; split at h
                     · rename_i hc; obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h
                       rw [ite_eq_left hc, h₁ _ _ h']; rfl
                     · cases h
      | seq t => simp only [resolve] at h; obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h; rw [resolve, h₁ _ _ h']; rfl
      | ptr m t => simp only [resolve] at h; obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h; rw [resolve, h₁ _ _ h']; rfl
      | app d as =>
        simp only [resolve] at h ⊢
        cases hD : Γ.decls[d]? with
        | none => simp [hD] at h
        | some D =>
          simp only [hD] at h ⊢
          by_cases hf : as.Fit Γ D.kinds
          · rw [ite_eq_left hf] at h ⊢
            obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.1 h
            rw [h₂ _ _ hb, Option.bind_some]
            cases hB : D.body <;> simp only [hB] at h ⊢ <;> first | exact h | exact h₁ _ _ h
          · rw [ite_eq_right hf] at h; cases h
    · cases as with
      | nil => simpa only [resolveArgs] using h
      | ty t as => rw [resolveArgs] at h ⊢; obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨bs', h', rfl⟩ := Option.map_eq_some_iff.1 h; rw [h₁ _ _ hr, h₂ _ _ h']; rfl
      | const c as => rw [resolveArgs] at h ⊢; obtain ⟨bs', h', rfl⟩ := Option.map_eq_some_iff.1 h; rw [h₂ _ _ h']; rfl

theorem resolve_le {n m : Nat} (hle : n ≤ m) {t r : Ty} (h : resolve Γ n t = some r) : resolve Γ m t = some r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (resolve_mono _).1 _ _ ih
theorem resolveArgs_le {n m : Nat} (hle : n ≤ m) {t r : Args} (h : resolveArgs Γ n t = some r) : resolveArgs Γ m t = some r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (resolve_mono _).2 _ _ ih

mutual
/-- Each resolved type is computed by enough steps. -/
theorem resolve_complete : ∀ {t r : Ty}, Resolves Γ t r → ∃ n, resolve Γ n t = some r
  | _, _, .prim p => ⟨1, by simp [resolve]⟩
  | _, _, .param h => ⟨1, by simp [resolve, h]⟩
  | _, _, .array hc h => (resolve_complete h).elim fun n hn => ⟨n + 1, by simp [resolve, hc, hn]⟩
  | _, _, .seq h => (resolve_complete h).elim fun n hn => ⟨n + 1, by simp [resolve, hn]⟩
  | _, _, .ptr h => (resolve_complete h).elim fun n hn => ⟨n + 1, by simp [resolve, hn]⟩
  | _, _, .nominal hD hb hf ha => (resolveArgs_complete ha).elim fun n hn => ⟨n + 1, by
      rw [resolve, hD]; simp only [hf, ite_true, hn, Option.bind_some]⟩
  | _, _, .alias hD hb hf ha h => (resolveArgs_complete ha).elim fun n hn => (resolve_complete h).elim fun m hm => ⟨max n m + 1, by
      rw [resolve, hD]; simp only [hf, ite_true, resolveArgs_le (Nat.le_max_left n m) hn, Option.bind_some, hb]
      exact resolve_le (Nat.le_max_right n m) hm⟩
theorem resolveArgs_complete : ∀ {as bs : Args}, ResolvesArgs Γ as bs → ∃ n, resolveArgs Γ n as = some bs
  | _, _, .nil => ⟨1, by simp [resolveArgs]⟩
  | _, _, .ty h hs => (resolve_complete h).elim fun n hn => (resolveArgs_complete hs).elim fun m hm => ⟨max n m + 1, by
      rw [resolveArgs, resolve_le (Nat.le_max_left n m) hn, resolveArgs_le (Nat.le_max_right n m) hm]; rfl⟩
  | _, _, .const hs => (resolveArgs_complete hs).elim fun m hm => ⟨m + 1, by rw [resolveArgs, hm]; rfl⟩
end

/-- The computation of the identity of two occurrences. -/
theorem same_of_resolve {n m : Nat} {t u r r' : Ty} (h : resolve Γ n t = some r) (h' : resolve Γ m u = some r') : Same Γ t u ↔ r = r' := same_iff ((resolve_sound n).1 _ _ h) ((resolve_sound m).1 _ _ h')

end

end Ern.TypeSystem
