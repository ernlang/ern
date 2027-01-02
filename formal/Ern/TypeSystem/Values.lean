import Ern.TypeSystem.Types

/-!
# Intrinsic values (TS-004, TS-006, TS-009, TS-023)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-004, TS-006, TS-009 and TS-023.

* `Val`: finite values, as semantic contents (S1 §8): no place, no authority and no identity is in them;
* `HasVal`: the intrinsic domain of a type. A product gives each ordered component, a sum selects one declared alternative with its ordered payload, and a declared invariant is asked beside the domain, which it does not enlarge. The content of an owner is a value of its own, so a complete value under strict
  ownership is a finite construction (TS-023);
* `never_empty`, `void_unit`, `none_formed`, `option_never`: `never` has no value, `void` has the trivial one, `::None` is a value of `?T` without any premise on `T`, and it is the only one of `?never`.

The initialization of a place, the representation of a value and the right to perform an operation are other tests (TS-001), and none of them is in this module.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access

/-- A finite value (S1 §8; TS-006). A pointer is known here by a passive code only: a code is no designation (TS-035). -/
inductive Val where
  | unit
  | scalar (v : Scalar)
  | code (n : Nat)
  | tuple (vs : List Val)
  | alt (i : Nat) (vs : List Val)
  | owner (v : Val)
  | cell (v : Val)

/-- The declared invariants of the declarations (TS-006), each one on the value of its type. They are supplied by the declarations. -/
abbrev Invariants := Nat → Args → Val → Prop

variable {Γ : TypeCtx} {I : Invariants}

mutual
/-- **The value belongs to the intrinsic domain of the type** (TS-003 to TS-006). A sequence has no value of its own: its extent and its elements are carried by an access (TS-005). -/
inductive HasVal (Γ : TypeCtx) (I : Invariants) : Ty → Val → Prop where
  | void : HasVal Γ I (.prim .void) .unit
  | scalar {p : Prim} {v : Scalar} : p.Dom Γ.target v → HasVal Γ I (.prim p) (.scalar v)
  | ptr {m : Mode} {t : Ty} (n : Nat) : HasVal Γ I (.ptr m t) (.code n)
  | array {k : Nat} {t : Ty} {vs : List Val} : vs.length = k → (Const.val .usize (.int k)).Ok Γ .usize → HasVals Γ I (List.replicate k t) vs → HasVal Γ I (.array (.val .usize (.int k)) t) (.tuple vs)
  | alias {d : Nat} {as : Args} {D : Decl} {t : Ty} {v : Val} : Γ.decls[d]? = some D → D.body = .alias t → as.Fit Γ D.kinds → HasVal Γ I (t.subst as) v → HasVal Γ I (.app d as) v
  | struct {d : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {vs : List Val} : Γ.decls[d]? = some D → D.body = .struct fs → as.Fit Γ D.kinds → HasVals Γ I (fs.map (·.2.subst as)) vs → I d as (.tuple vs) → HasVal Γ I (.app d as) (.tuple vs)
  | enum {d : Nat} {as : Args} {D : Decl} {alts : List (String × List Ty)} {i : Nat} {a : String × List Ty} {vs : List Val} : Γ.decls[d]? = some D → D.body = .enum alts → as.Fit Γ D.kinds → alts[i]? = some a → HasVals Γ I (a.2.map (·.subst as)) vs → I d as (.alt i vs) →
      HasVal Γ I (.app d as) (.alt i vs)
  | box {d : Nat} {as : Args} {D : Decl} {t : Ty} {v : Val} : Γ.decls[d]? = some D → D.body = .box t → as.Fit Γ D.kinds → HasVal Γ I (t.subst as) v → I d as (.owner v) → HasVal Γ I (.app d as) (.owner v)
  | cell {d : Nat} {as : Args} {D : Decl} {k : Sharing} {t : Ty} {v : Val} : Γ.decls[d]? = some D → D.body = .cell k t → as.Fit Γ D.kinds → HasVal Γ I (t.subst as) v → I d as (.cell v) → HasVal Γ I (.app d as) (.cell v)
/-- The values belong to the types, in order and without a remainder. -/
inductive HasVals (Γ : TypeCtx) (I : Invariants) : List Ty → List Val → Prop where
  | nil : HasVals Γ I [] []
  | cons {t : Ty} {v : Val} {ts : List Ty} {vs : List Val} : HasVal Γ I t v → HasVals Γ I ts vs → HasVals Γ I (t :: ts) (v :: vs)
end

/-- The type has no value (TS-004): the argument that its domain is empty. An empty observation domain or a request without successor is no such argument. -/
def Uninhabited (Γ : TypeCtx) (I : Invariants) (t : Ty) : Prop := ∀ v, ¬ HasVal Γ I t v

/-- `never` has no value (TS-004). -/
theorem never_empty : Uninhabited Γ I (.prim .never) := fun v h => by
  cases h with
  | scalar h => exact (no_scalar _ _).2 h

/-- `void` has one value, the trivial one (TS-004). -/
theorem void_unit {v : Val} : HasVal Γ I (.prim .void) v ↔ v = .unit := by
  constructor
  · intro h
    cases h with
    | void => rfl
    | scalar h => exact absurd h (no_scalar _ _).1
  · rintro rfl; exact .void

/-- The values of a scalar type are those of its domain (TS-003). -/
theorem scalar_val {p : Prim} {v : Scalar} : HasVal Γ I (.prim p) (.scalar v) ↔ p.Dom Γ.target v := ⟨fun | .scalar h => h, .scalar⟩

/-- An index that is not below the number of the alternatives selects none (TS-006, TS-008): whatever the declared invariant says, it gives no value. -/
theorem invalid_tag {d : Nat} {as : Args} {D : Decl} {alts : List (String × List Ty)} (hD : Γ.decls[d]? = some D) (hb : D.body = .enum alts) {i : Nat} (hi : alts.length ≤ i) (vs : List Val) : ¬ HasVal Γ I (.app d as) (.alt i vs) := fun h => by
  cases h with
  | alias hD' hb' _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  | enum hD' hb' _ ha _ _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [List.getElem?_eq_none hi] at ha; cases ha

/-- The array of length zero has one value, without element (TS-005), even if its element type has none. -/
theorem empty_array {t : Ty} (hu : (Const.val .usize (.int (0 : Nat))).Ok Γ .usize) {v : Val} : HasVal Γ I (.array (.val .usize (.int (0 : Nat))) t) v ↔ v = .tuple [] := by
  constructor
  · intro h
    cases h with
    | @array _ _ vs h _ _ => rw [List.length_eq_zero_iff.1 (show vs.length = 0 by omega)]
  · rintro rfl; exact .array rfl hu .nil

/-! ## `Option` (TS-006, TS-009) -/

/-- The declaration of `Option[T]`, which `?T` abbreviates, with its alternatives `::None` and `::Some(t)` (TS-006). -/
def optionDecl : Decl := { kinds := [.type], body := .enum [("None", []), ("Some", [.param 0])] }

/-- The declaration of `Result[T, E]`, which `E!T` abbreviates, with its alternatives `::Ok(t)` and `::Err(e)` (TS-006). -/
def resultDecl : Decl := { kinds := [.type, .type], body := .enum [("Ok", [.param 0]), ("Err", [.param 1])] }

/-- **`::None` is a value of `?T` for every `T`** (TS-009: "forms the absent value unconditionally with respect to `T`"). There is no premise on `T`: neither a value, nor a filler, nor a copy. The own invariant of the declaration is that of `Option`, which has none. -/
theorem none_formed {d : Nat} (hd : Γ.decls[d]? = some optionDecl) (hI : I d = fun _ _ => True) (T : Ty) : HasVal Γ I (.app d (.ty T .nil)) (.alt 0 []) :=
  .enum hd rfl trivial rfl .nil (by rw [hI]; trivial)

/-- The values of `?T`: the absent one, and one for each value of `T`. -/
theorem option_vals {d : Nat} (hd : Γ.decls[d]? = some optionDecl) (hI : I d = fun _ _ => True) {T : Ty} {v : Val} : HasVal Γ I (.app d (.ty T .nil)) v ↔ v = .alt 0 [] ∨ ∃ u, v = .alt 1 [u] ∧ HasVal Γ I T u := by
  constructor
  · intro h
    cases h with
    | alias hD' hb' _ _ => rw [hd] at hD'; cases hD'; cases hb'
    | struct hD' hb' _ _ _ => rw [hd] at hD'; cases hD'; cases hb'
    | box hD' hb' _ _ _ => rw [hd] at hD'; cases hD'; cases hb'
    | cell hD' hb' _ _ _ => rw [hd] at hD'; cases hD'; cases hb'
    | @enum _ _ _ _ i _ _ hD' hb' _ ha hs _ =>
      rw [hd] at hD'; cases hD'; cases hb'
      match i, ha with
      | 0, ha => cases ha; cases hs; exact .inl rfl
      | 1, ha => cases ha; cases hs with | cons h hs => cases hs; exact .inr ⟨_, rfl, h⟩
  · rintro (rfl | ⟨u, rfl, h⟩)
    · exact none_formed hd hI T
    · exact .enum hd rfl trivial rfl (.cons h .nil) (by rw [hI]; trivial)

/-- **`?never` has the absent value only** (TS-006). -/
theorem option_never {d : Nat} (hd : Γ.decls[d]? = some optionDecl) (hI : I d = fun _ _ => True) {v : Val} : HasVal Γ I (.app d (.ty (.prim .never) .nil)) v ↔ v = .alt 0 [] := by
  rw [option_vals hd hI]
  exact ⟨fun h => h.elim id fun ⟨u, _, h⟩ => absurd h (never_empty u), .inl⟩

/-- The absent value is no present one, whatever the payload is (TS-006: "The alternatives remain distinct when their payload types agree"). -/
theorem none_ne_some (u : Val) : Val.alt 0 [] ≠ .alt 1 [u] := fun h => by cases h

/-! ## Strict ownership without a base case (TS-023) -/

/-- **A declaration whose only component is the owner of itself has no finite complete value** (TS-023, `Loop { next: Box[Loop] }`): each value would contain a smaller one. Its form is finite: an owner is one leaf in place. -/
theorem owned_cycle_empty {d e : Nat} {n : String} {E : Decl} (hd : Γ.decls[d]? = some { body := .struct [(n, .app e (.ty (.app d .nil) .nil))] }) (he : Γ.decls[e]? = some E) (hb : E.body = .box (.param 0)) : ∀ v, ¬ HasVal Γ I (.app d .nil) v := by
  have key : ∀ k v, sizeOf v < k → ¬ HasVal Γ I (.app d .nil) v := by
    intro k
    induction k with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro v hv h
      cases h with
      | alias hD hb' _ _ => rw [hd] at hD; cases hD; cases hb'
      | enum hD hb' _ _ _ _ => rw [hd] at hD; cases hD; cases hb'
      | box hD hb' _ _ _ => rw [hd] at hD; cases hD; cases hb'
      | cell hD hb' _ _ _ => rw [hd] at hD; cases hD; cases hb'
      | struct hD hb' _ hs _ =>
        rw [hd] at hD; cases hD; cases hb'
        cases hs with | cons h hs =>
        cases h with
        | alias hE hb' _ _ => rw [he] at hE; cases hE; rw [hb] at hb'; cases hb'
        | struct hE hb' _ _ _ => rw [he] at hE; cases hE; rw [hb] at hb'; cases hb'
        | enum hE hb' _ _ _ _ => rw [he] at hE; cases hE; rw [hb] at hb'; cases hb'
        | cell hE hb' _ _ _ => rw [he] at hE; cases hE; rw [hb] at hb'; cases hb'
        | box hE hb' _ h _ =>
          rw [he] at hE; cases hE; rw [hb] at hb'; cases hb'
          exact ih _ (by simp only [Val.tuple.sizeOf_spec, List.cons.sizeOf_spec, Val.owner.sizeOf_spec] at hv; omega) h
  exact fun v => key _ v (Nat.lt_succ_self _)

end Ern.TypeSystem
